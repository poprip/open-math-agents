import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R1_H2_R1_H2_R2
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.GCD.BigOperators

-- Credit: @poprip
/-! Each row is capped by a gcd. For a divisor supported on a chosen set of
primes, only transfers internal to that set appear in the square bound. -/
namespace OddPerfect.Capacity
open Finset ArithmeticFunction

def G (p k : ℕ) := ∑ i ∈ range k, p^i

theorem split (p d t : ℕ) : G p (d*t) = G p d * G (p^d) t := by
  unfold G
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]
    simp only [pow_add, pow_mul, ← mul_sum]
    rw [mul_comm ((p ^ d) ^ t)]


lemma lower (x m : ℕ) (hm : 0 < m) : x^(m-1) ≤ G x m := by
  exact single_le_sum (f := fun i => x^i) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (by omega : m-1 < m))

def L (n p : ℕ) := n.factorization p + 1

lemma sigma_prod {n : ℕ} (nz : n ≠ 0) :
    sigma 1 n = ∏ p ∈ n.primeFactors, G p (L n p) := by
  rw [sigma_one_apply, Nat.sum_divisors nz]
  rfl

end OddPerfect.Capacity

namespace OddPerfect.Small
open Finset OddPerfect.Capacity

/-- B prescribes the maximum number of levels to keep in each column. -/
def mass (n B : ℕ) (S : Finset ℕ) : ℕ :=
  ∏ p ∈ S, Nat.gcd (G p (L n p)) B

lemma no_self (n p : ℕ) (hp : p.Prime) : ¬p ∣ G p (L n p) := by
  unfold G L
  rw [geom_sum_succ]
  intro h
  exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right _ _)).mp h)

lemma discard_diagonal {n B : ℕ} (bh : Odd B) (S : Finset ℕ)
    (sub : (mass n B S).primeFactors ⊆ S) :
    mass n B S ∣ B^(S.card - 1) := by
  let f (p : ℕ) := Nat.gcd (G p (L n p)) B
  have pos (p : ℕ) : 0 < f p := Nat.gcd_pos_of_pos_right _ bh.pos
  have nz : mass n B S ≠ 0 := (prod_pos (fun p _ => pos p)).ne'
  apply (Nat.factorization_le_iff_dvd nz (pow_ne_zero _ bh.pos.ne')).mp
  intro r
  by_cases z : (mass n B S).factorization r = 0
  · rw [z]; exact Nat.zero_le _
  have mem : r ∈ (mass n B S).primeFactors := Finsupp.mem_support_iff.mpr z
  have h := sub mem
  have no : ¬ r ∣ f r := fun hv => no_self n r (Nat.prime_of_mem_primeFactors mem)
    (hv.trans (Nat.gcd_dvd_left _ _))
  change (∏ p ∈ S, f p).factorization r ≤ _
  rw [Nat.factorization_prod_apply (fun p _ => (pos p).ne'), ← add_sum_erase _ _ h,
    Nat.factorization_eq_zero_of_not_dvd no, zero_add, Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul, ← card_erase_of_mem h, ← Nat.nsmul_eq_mul,
    ← sum_const]
  exact sum_le_sum fun p _ => (Nat.factorization_le_iff_dvd (pos p).ne' bh.pos.ne').mpr
    (Nat.gcd_dvd_right _ _) r

/-- All suppliers, all lengths and all chosen levels simultaneously.
The last term charges only contributions from within the chosen support. -/
theorem budget {n B : ℕ} (hn : n.Perfect) (bh : Odd B) :
    let S := n.primeFactors
    let R := S ∩ B.primeFactors
    let M := mass n B S
    M ∣ n ∧ M ∣ B^(S.card-1) ∧ mass n B R ∣ B^(R.card-1) ∧
      M^2 ≤ 2*n * mass n B R := by
  intro S R M
  have sub : R ⊆ S := inter_subset_left
  let g (p : ℕ) := G p (L n p)
  have total : ∏ p ∈ S, g p = 2*n := by
    rw [← (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn,
      ← ArithmeticFunction.sigma_one_apply, sigma_prod hn.2.ne']
  have div (T : Finset ℕ) : mass n B T ∣ ∏ p ∈ T, g p :=
    prod_dvd_prod_of_dvd _ _ fun _ _ => Nat.gcd_dvd_left _ _
  have mn : M ∣ n := by
    have mo : Odd M := prod_induction _ Odd (fun _ _ h k => h.mul k) odd_one
      (fun p _ => bh.of_dvd_nat (Nat.gcd_dvd_right _ _))
    exact (Nat.coprime_two_right.mpr mo).dvd_of_dvd_mul_left ((div S).trans total.dvd)
  have ms : M.primeFactors ⊆ S := Nat.primeFactors_mono mn hn.2.ne'
  have mb : M ∣ B^S.card := by
    rw [← prod_const]
    exact prod_dvd_prod_of_dvd _ _ fun _ _ => Nat.gcd_dvd_right _ _
  have mr : M.primeFactors ⊆ R := by
    intro r hr
    have e := (Nat.dvd_of_mem_primeFactors hr).trans mb
    exact mem_inter.mpr ⟨ms hr, (Nat.prime_of_mem_primeFactors hr).mem_primeFactors
      ((Nat.prime_of_mem_primeFactors hr).dvd_of_dvd_pow e) bh.pos.ne'⟩
  have mz := (Nat.pos_of_dvd_of_pos mn hn.2).ne'
  have inside : mass n B R ∣ M := prod_dvd_prod_of_subset _ _
    (fun p => Nat.gcd (G p (L n p)) B) sub
  refine ⟨mn, discard_diagonal bh S ms, discard_diagonal bh R
    ((Nat.primeFactors_mono inside mz).trans mr), ?_⟩
  have lowerM : M ≤ ∏ p ∈ R, g p := by
    calc
      _ = ∏ r ∈ M.primeFactors, r^M.factorization r :=
        Nat.prod_primeFactors_pow_factorization mz
      _ ≤ ∏ r ∈ R, r^M.factorization r := by
        exact Nat.le_of_dvd (prod_pos fun r h =>
          pow_pos (Nat.pos_of_mem_primeFactors (sub h)) _)
          (prod_dvd_prod_of_subset _ _ _ mr)
      _ ≤ ∏ p ∈ R, g p := by
        apply prod_le_prod'
        intro p hp
        exact le_trans (Nat.pow_le_pow_right (Nat.pos_of_mem_primeFactors (sub hp))
          ((Nat.factorization_le_iff_dvd mz hn.2.ne').mpr mn p))
          (lower p (L n p) (Nat.succ_pos _))
  have rest : mass n B (S \ R) ≤ ∏ p ∈ S \ R, g p :=
    Nat.le_of_dvd (prod_pos fun p hp => lt_of_lt_of_le
      (pow_pos (Nat.pos_of_mem_primeFactors (mem_sdiff.mp hp).1) _)
      (lower p (L n p) (Nat.succ_pos _))) (div _)
  have split : mass n B (S \ R) * mass n B R = M := prod_sdiff sub
  have both := Nat.mul_le_mul rest lowerM
  rw [prod_sdiff sub,total] at both
  calc
    M^2 = (mass n B (S \ R) * M) * mass n B R := by
      rw [mul_right_comm,split,sq]
    _ ≤ _ := Nat.mul_le_mul_right _ both

/-- The factor depending on p and r is independent of every exponent of n. -/
def constant (p r : ℕ) := r ^ (G p (r-1)).factorization r

private lemma lift {p r m : ℕ} (hp : p.Prime) (hr : r.Prime) (ro : Odd r)
    (hm : 0 < m) :
    (G p m).factorization r ≤ (G p (r-1)).factorization r + m.factorization r := by
  by_cases ne : r = p
  · subst r
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have h : ¬p ∣ G p (i+1) := by
      unfold G
      rw [geom_sum_succ]
      exact fun hv => hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right _ _)).mp hv)
    rw [Nat.factorization_eq_zero_of_not_dvd h]
    exact Nat.zero_le _
  let : Fact r.Prime := ⟨hr⟩
  have hd : 0 < r-1 := Nat.sub_pos_of_lt hr.one_lt
  have nz (i : ℕ) (hi : 0 < i) : G p i ≠ 0 :=
    (lt_of_lt_of_le (pow_pos hp.pos _) (lower p i hi)).ne'
  have nod : ¬r ∣ p := fun h => ne ((Nat.prime_dvd_prime_iff_eq hr hp).mp h)
  have no : ¬r ∣ p^(r-1) := fun h => nod (hr.dvd_of_dvd_pow h)
  have gt := Nat.one_lt_pow hd.ne' hp.one_lt
  have root : r ∣ p^(r-1)-1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub gt.le, Nat.cast_pow, Nat.cast_one,sub_eq_zero]
    exact ZMod.pow_card_sub_one_eq_one (fun e => nod ((ZMod.natCast_eq_zero_iff _ _).mp e))
  have h := padicValNat.pow_sub_pow ro gt root no hm.ne'
  rw [one_pow, ← pow_mul] at h
  have geom (i : ℕ) : G p i * (p-1) = p^i-1 := geom_sum_mul_of_one_le hp.one_lt.le i
  have pn : p-1 ≠ 0 := (Nat.sub_pos_of_lt hp.one_lt).ne'
  rw [← geom, ← geom, padicValNat.mul (nz _ (Nat.mul_pos hd hm)) pn,
    padicValNat.mul (nz _ hd) pn] at h
  have dv : G p m ∣ G p ((r-1)*m) := by
    rw [mul_comm,split]
    exact dvd_mul_right _ _
  apply le_trans ((Nat.factorization_le_iff_dvd (nz _ hm) (nz _ (Nat.mul_pos hd hm))).mpr dv r)
  simp only [Nat.factorization_def _ hr]
  omega

lemma row {p n B : ℕ} (hp : p.Prime) (bh : Odd B) :
    Nat.gcd (G p (L n p)) B ∣ (L n p) * ∏ r ∈ B.primeFactors, constant p r := by
  let D := Nat.gcd (G p (L n p)) B
  have dn : D ≠ 0 := (Nat.gcd_pos_of_pos_right _ bh.pos).ne'
  have sub : D.primeFactors ⊆ B.primeFactors :=
    Nat.primeFactors_mono (Nat.gcd_dvd_right _ _) bh.pos.ne'
  have dl : ∏ r ∈ D.primeFactors, r^(L n p).factorization r ∣ L n p := by
    have e : ∏ r ∈ D.primeFactors, r^(L n p).factorization r =
        ∏ r ∈ D.primeFactors ∩ (L n p).primeFactors, r^(L n p).factorization r := by
      symm
      apply prod_subset inter_subset_left
      intro r hr h
      have z : (L n p).factorization r = 0 := by
        by_contra v
        exact h (mem_inter.mpr ⟨hr,Finsupp.mem_support_iff.mpr v⟩)
      simp [z]
    rw [e]
    exact (prod_dvd_prod_of_subset _ _ _ inter_subset_right).trans
      (Nat.prod_primeFactors_pow_factorization (show L n p ≠ 0 from Nat.succ_ne_zero _)).symm.dvd
  apply (Nat.prod_primeFactors_pow_factorization dn).dvd.trans
  refine dvd_trans ?_ (mul_dvd_mul dl
    (prod_dvd_prod_of_subset _ _ (constant p) sub))
  rw [← prod_mul_distrib]
  apply prod_dvd_prod_of_dvd
  intro r hr
  have z : G p (L n p) ≠ 0 :=
    (lt_of_lt_of_le (pow_pos hp.pos _) (lower p (L n p) (Nat.succ_pos _))).ne'
  have bd := (Nat.factorization_le_iff_dvd dn z).mpr (Nat.gcd_dvd_left _ _) r
  have u := lift hp (Nat.prime_of_mem_primeFactors hr)
    (bh.of_dvd_nat (Nat.dvd_of_mem_primeFactors (sub hr))) (show 0 < L n p from Nat.succ_pos _)
  unfold constant
  rw [← pow_add,add_comm]
  exact pow_dvd_pow _ (bd.trans u)

theorem all_depths {n B : ℕ} (hn : n.Perfect) (bh : Odd B) :
    (mass n B n.primeFactors)^2 ≤ 2*n *
      ∏ p ∈ n.primeFactors ∩ B.primeFactors,
        ((L n p) * ∏ r ∈ B.primeFactors, constant p r) := by
  apply le_trans (budget hn bh).2.2.2
  apply Nat.mul_le_mul_left
  apply Nat.le_of_dvd
  · exact prod_pos fun p _ => Nat.mul_pos (Nat.succ_pos _)
      (prod_pos fun r h => pow_pos (Nat.pos_of_mem_primeFactors h) _)
  exact prod_dvd_prod_of_dvd _ _ fun p h =>
    row (Nat.prime_of_mem_primeFactors (mem_inter.mp h).1) bh

private lemma common {B : ℕ} (f : ℕ → ℕ) (S : Finset ℕ) :
    Nat.gcd B (∏ p ∈ S, f p) ∣ ∏ p ∈ S, Nat.gcd (f p) B := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S h ih =>
    rw [prod_insert h,prod_insert h,Nat.gcd_comm (f p) B]
    exact (gcd_mul_dvd_mul_gcd B (f p) (∏ i ∈ S, f i)).trans (mul_dvd_mul_left _ ih)

/-- Any odd divisor, with no bound on its prime powers or on the number
of primes outside it. All the constants use only the indicated primes. -/
theorem divisor {n B : ℕ} (hn : n.Perfect) (bh : Odd B) (dv : B ∣ n) :
    B^2 ≤ 2*n * ∏ p ∈ B.primeFactors, ((L n p) * ∏ r ∈ B.primeFactors, constant p r) ∧
    B ∣ ∏ p ∈ n.primeFactors, ((L n p) * ∏ r ∈ B.primeFactors, constant p r) := by
  have hits : B ∣ mass n B n.primeFactors := by
    refine dvd_trans ?_ (common (B := B) (fun p => G p (L n p)) n.primeFactors)
    rw [← sigma_prod hn.2.ne', ArithmeticFunction.sigma_one_apply,
      (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn]
    exact Nat.dvd_gcd dvd_rfl (dv.trans (dvd_mul_left _ _))
  have b := all_depths hn bh
  rw [inter_eq_right.mpr (Nat.primeFactors_mono dv hn.2.ne')] at b
  have pos := Nat.pos_of_dvd_of_pos (budget hn bh).1 hn.2
  exact ⟨le_trans (Nat.pow_le_pow_left (Nat.le_of_dvd pos hits) _) b,
    hits.trans (prod_dvd_prod_of_dvd _ _ fun p h => row (Nat.prime_of_mem_primeFactors h) bh)⟩

end OddPerfect.Small

open OddPerfect.Small

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R1_H2_R1_H2_R2.H2 := by
  intro n hn S len row D odd R M C
  obtain ⟨a,b,c,h⟩ := budget hn odd
  exact ⟨a,b,c,h,fun dvd => divisor hn odd dvd⟩
