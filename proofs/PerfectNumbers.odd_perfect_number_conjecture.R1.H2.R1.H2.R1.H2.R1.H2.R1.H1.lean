import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum.Parity

-- Credit: @poprip

open ArithmeticFunction Finset

namespace SmallLeastPrime

private def smallPrime : ℕ → ℕ
  | 0 => 5
  | 1 => 7
  | 2 => 11
  | 3 => 13
  | 4 => 17
  | _ => 19

private lemma nextSmallPrime {m p : ℕ} (hm : m < 5) (hp : p.Prime)
    (hgt : smallPrime m < p) : smallPrime (m + 1) ≤ p := by
  by_contra hlt
  have hlt' := Nat.lt_of_not_ge hlt
  interval_cases m <;>
    (simp only [smallPrime] at hgt hlt'; interval_cases p <;> norm_num at hp)

private lemma smallPrime_ge_five (j : ℕ) : 5 ≤ smallPrime j := by
  rcases lt_or_ge j 5 with h | h
  · interval_cases j <;> decide
  · match j with
    | 0 | 1 | 2 | 3 | 4 => omega
    | k + 5 => change 5 ≤ 19; decide

private def ratio (p : ℕ) : ℚ := p / ((p : ℚ) - 1)

private def component (n p : ℕ) : ℚ :=
  ((∑ k ∈ range (n.factorization p + 1), p ^ k : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)

private lemma ratioAntitone {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : ratio b ≤ ratio a := by
  unfold ratio
  have ha1 : (0 : ℚ) < (a : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
    linarith
  have hb1 : (0 : ℚ) < (b : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast (ha.trans hab)
    linarith
  rw [div_le_div_iff₀ hb1 ha1]
  have habq : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hab
  nlinarith

private lemma ratioOne {p : ℕ} (hp : 2 ≤ p) : 1 ≤ ratio p := by
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold ratio
  rw [one_le_div (by linarith)]
  linarith

private lemma componentNonneg (n p : ℕ) : 0 ≤ component n p := by
  unfold component
  positivity

private lemma component_le_ratio {n p : ℕ} (hp : p.Prime) : component n p ≤ ratio p := by
  unfold component ratio
  have hpq : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hpe : (0 : ℚ) < ((p ^ n.factorization p : ℕ) : ℚ) := by
    exact_mod_cast pow_pos hp.pos (n.factorization p)
  rw [div_le_div_iff₀ hpe hp1]
  have hgeom := geom_sum_mul (p : ℚ) (n.factorization p + 1)
  push_cast
  rw [hgeom, pow_succ']
  linarith

private lemma perfectComponent {n : ℕ} (hn : n.Perfect) :
    (∏ p ∈ n.primeFactors, component n p) = 2 := by
  unfold component
  rw [prod_div_distrib]
  have hnum : (∏ p ∈ n.primeFactors,
      ((∑ k ∈ range (n.factorization p + 1), p ^ k : ℕ) : ℚ)) = (2 * n : ℚ) := by
    rw [← Nat.cast_prod, ← Nat.sum_divisors hn.2.ne',
      (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn]
    push_cast
    rfl
  have hden : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = (n : ℚ) := by
    rw [← Nat.cast_prod]
    have hp : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
      rw [← Nat.support_factorization]
      exact Nat.prod_factorization_pow_eq_self hn.2.ne'
    rw [hp]
  rw [hnum, hden]
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
  field_simp [hnq]

/-- The ordered-prime abundancy comparison is adapted from @Oceanswave. -/
private lemma ratios_le_six (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 5 ≤ p)
    (hcard : S.card ≤ 6) : (∏ p ∈ S, ratio p) ≤ 323323 / 165888 := by
  let k := S.card
  let e : Fin k ≃o S := S.orderIsoOfFin rfl
  have hdom : ∀ i : Fin k, smallPrime i.1 ≤ (e i).1 := by
    intro ⟨m, hm⟩
    induction m with
    | zero => exact (hS _ (e ⟨0, hm⟩).2).2
    | succ m ih =>
      have hm_lt : m < k := by omega
      have hprev : smallPrime m ≤ (e ⟨m, hm_lt⟩).1 := ih hm_lt
      have hlt_fin : (⟨m, hm_lt⟩ : Fin k) < ⟨m + 1, hm⟩ := Nat.lt_succ_self m
      have hlt_val : (e ⟨m, hm_lt⟩).1 < (e ⟨m + 1, hm⟩).1 := e.strictMono hlt_fin
      have hp := (hS _ (e ⟨m + 1, hm⟩).2).1
      exact nextSmallPrime (by omega) hp (lt_of_le_of_lt hprev hlt_val)
  have heq : (∏ p ∈ S, ratio p) = ∏ i : Fin k, ratio (e i).1 := by
    symm
    refine prod_bij (fun (i : Fin k) _ => (e i).1)
      (fun i _ => (e i).2) ?_ ?_ (fun _ _ => rfl)
    · intro i₁ _ i₂ _ h
      exact e.injective (Subtype.ext h)
    · intro p hp
      exact ⟨e.symm ⟨p, hp⟩, mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨p, hp⟩)⟩
  have hcompare : (∏ i : Fin k, ratio (e i).1) ≤ ∏ i : Fin k, ratio (smallPrime i.1) := by
    refine prod_le_prod ?_ ?_
    · intro i _
      exact le_trans (by norm_num) (ratioOne (hS _ (e i).2).1.two_le)
    · intro i _
      exact ratioAntitone ((by decide : 2 ≤ 5).trans (smallPrime_ge_five i.1)) (hdom i)
  have hrange := Fin.prod_univ_eq_prod_range (fun j => ratio (smallPrime j)) k
  have extend : (∏ j ∈ range k, ratio (smallPrime j)) ≤ ∏ j ∈ range 6, ratio (smallPrime j) := by
    rw [← prod_sdiff (range_mono hcard)]
    have hge1 : (1 : ℚ) ≤ ∏ j ∈ range 6 \ range k, ratio (smallPrime j) :=
      one_le_prod (fun j _ => ratioOne ((by decide : 2 ≤ 5).trans (smallPrime_ge_five j)))
    have hn : (0 : ℚ) ≤ ∏ j ∈ range k, ratio (smallPrime j) :=
      prod_nonneg (fun j _ => (by norm_num : (0 : ℚ) ≤ 1).trans
        (ratioOne ((by decide : 2 ≤ 5).trans (smallPrime_ge_five j))))
    nlinarith
  have bound : (∏ j ∈ range 6, ratio (smallPrime j)) = 323323 / 165888 := by
    simp only [prod_range_succ, prod_range_zero, smallPrime, ratio]
    norm_num
  rw [heq]
  exact hcompare.trans (hrange ▸ (extend.trans_eq bound))

private lemma minBound {n p : ℕ} (hp : p ∈ n.primeFactors) : n.minFac ≤ p :=
  Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le (Nat.dvd_of_mem_primeFactors hp)

theorem primeBelow41 {n : ℕ} (hn : n.Perfect) (hmin : n.minFac = 5)
    (hcard : n.primeFactors.card ≤ 7) :
    ∀ p ∈ n.primeFactors, p < 41 := by
  intro p hp
  by_contra! h41
  let T := n.primeFactors.erase p
  have hTc : T.card ≤ 6 := by
    change (n.primeFactors.erase p).card ≤ 6
    rw [card_erase_of_mem hp]
    omega
  have hT : ∀ q ∈ T, q.Prime ∧ 5 ≤ q := by
    intro q hq
    have hmem := mem_of_mem_erase hq
    exact ⟨Nat.prime_of_mem_primeFactors hmem, hmin ▸ minBound hmem⟩
  have hproduct : (∏ q ∈ T, component n q) ≤ 323323 / 165888 := by
    refine le_trans (prod_le_prod (fun q _ => componentNonneg n q)
      (fun q hq => component_le_ratio (hT q hq).1)) (ratios_le_six T hT hTc)
  have hcp : component n p ≤ 41/40 := by
    apply (component_le_ratio (Nat.prime_of_mem_primeFactors hp)).trans
    have h : ratio 41 = 41 / 40 := by norm_num [ratio]
    rw [← h]
    exact ratioAntitone (by decide : 2 ≤ 41) h41
  have hperfect := perfectComponent hn
  rw [← mul_prod_erase _ (component n) hp] at hperfect
  have hle := mul_le_mul hcp hproduct (prod_nonneg fun q _ => componentNonneg n q)
    (by norm_num : (0 : ℚ) ≤ 41 / 40)
  change component n p * (∏ q ∈ n.primeFactors.erase p, component n q) ≤ _ at hle
  rw [hperfect] at hle
  norm_num at hle

end SmallLeastPrime

namespace OddPerfectSmallMinLength
open Finset Nat
open scoped BigOperators

private lemma product_eq {n : ℕ} (hn : n.Perfect) :
    (∏ p ∈ n.primeFactors, ∑ i ∈ range (n.factorization p + 1), p ^ i) = 2 * n := by
  rw [← Nat.sum_divisors hn.2.ne']
  exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn

private lemma block_dvd (p d l : ℕ) (hd : d ∣ l) :
    (∑ i ∈ range d, p^i) ∣ ∑ i ∈ range l, p^i := by
  obtain ⟨k, rfl⟩ := hd
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add]
    simp only [pow_add, ← mul_sum]
    exact dvd_add ih (dvd_mul_left _ _)

private lemma block_forces_double {n p d r : ℕ} (hn : n.Perfect) (hpn : p ∈ n.primeFactors)
    (hd : d ∣ n.factorization p + 1) (hr : r ∣ ∑ i ∈ range d, p^i) : r ∣ 2 * n := by
  rw [← product_eq hn]
  exact (hr.trans (block_dvd p d _ hd)).trans (dvd_prod_of_mem
    (fun t => ∑ i ∈ range (n.factorization t + 1), t^i) hpn)

/-- A prime divisor of a geometric block of prime length has that exact order,
provided the prime exceeds four. -/
private lemma order_from_block {q d : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hd : d.Prime)
    (hdiv : q ∣ ∑ i ∈ range d, 5 ^ i) : d ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hc := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  push_cast at hc
  change (∑ i ∈ range d, (5 : ZMod q)^i) = 0 at hc
  have hgeom := geom_sum_mul_add (4 : ZMod q) d
  have h4eq : (4 : ZMod q) + 1 = 5 := by norm_num
  rw [h4eq] at hgeom
  rw [hc, zero_mul, zero_add] at hgeom
  have hnz : (5 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow hd.ne_zero] at hgeom
    exact one_ne_zero hgeom
  have hnotone : (5 : ZMod q) ≠ 1 := by
    intro h
    have hh : (4 : ZMod q) = 0 := by
      exact add_right_cancel (show (4 : ZMod q) + 1 = 0 + 1 by rw [h4eq,zero_add,h])
    have hdd : q ∣ 4 := (ZMod.natCast_eq_zero_iff 4 q).mp hh
    exact (by omega : ¬ q ≤ 4) (Nat.le_of_dvd (by decide) hdd)
  have ho := (Nat.dvd_prime hd).mp (orderOf_dvd_of_pow_eq_one hgeom.symm)
  rcases ho with ho | ho
  · exact (hnotone (orderOf_eq_one_iff.mp ho)).elim
  · simpa only [ho] using ZMod.orderOf_dvd_card_sub_one hnz

private lemma small_predecessor_dvd {q : ℕ} (h : q.Prime) (h5 : 5 ≤ q) (h41 : q < 41) :
    q - 1 ∣ 55440 := by
  interval_cases q <;> first | decide | exact absurd h (by decide)

private lemma prime_divisors {d : ℕ} (hd : d.Prime) (hodd : Odd d) (h : d ∣ 55440) :
    d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 11 := by
  change d ∣ 2^4 * 3^2 * 5 * 7 * 11 at h
  rcases hd.dvd_mul.mp h with h | h
  · rcases hd.dvd_mul.mp h with h | h
    · rcases hd.dvd_mul.mp h with h | h
      · rcases hd.dvd_mul.mp h with h | h
        · have hh := (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp (hd.dvd_of_dvd_pow h)
          exact (hodd.not_two_dvd_nat (hh.symm ▸ dvd_rfl)).elim
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hd Nat.prime_three).mp (hd.dvd_of_dvd_pow h))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hd (by decide : Nat.Prime 5)).mp h))
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hd (by decide : Nat.Prime 7)).mp h)))
  · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hd (by decide : Nat.Prime 11)).mp h)))

private lemma geom_five_7 : (∑ i ∈ range 7, (5 : ℕ)^i) = 19531 := by
  norm_num [Finset.sum_range_succ]

private lemma geom_five_11 : (∑ i ∈ range 11, (5 : ℕ)^i) = 12207031 := by
  norm_num [Finset.sum_range_succ]

private lemma no_small_factor_7 {q : ℕ} (h : q.Prime) (h5 : 5 ≤ q) (h41 : q < 41) :
    ¬ q ∣ (∑ i ∈ range 7, (5 : ℕ)^i) := by
  rw [geom_five_7]
  interval_cases q <;> decide

private lemma no_small_factor_11 {q : ℕ} (h : q.Prime) (h5 : 5 ≤ q) (h41 : q < 41) :
    ¬ q ∣ (∑ i ∈ range 11, (5 : ℕ)^i) := by
  rw [geom_five_11]
  interval_cases q <;> decide

private lemma odd_geom {d : ℕ} (hd : Odd d) : Odd (∑ i ∈ range d, (5:ℕ)^i) := by
  have hm (k : ℕ) : (∑ i ∈ range k, (5 : ℕ)^i) % 2 = k % 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, show 5 % 2 = 1 by decide, one_pow, ← Nat.add_mod]
  exact Nat.odd_iff.mpr ((hm d).trans (Nat.odd_iff.mp hd))

private lemma block_gt_one {d : ℕ} (hd : d.Prime) : 1 < ∑ i ∈ range d, (5:ℕ)^i := by
  have hsub : range 2 ⊆ range d := range_mono hd.two_le
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => (5:ℕ)^i)
    hsub (fun _ _ _ => Nat.zero_le _)
  norm_num [Finset.sum_range_succ] at h
  omega

/-- If every prime divisor is under 41 and the least is 5, then the
component at 5 has length three. -/
theorem exponentFive {n : ℕ} (hn : n.Perfect) (_ho : Odd n) (hmin : n.minFac = 5)
    (small : ∀ p ∈ n.primeFactors, p < 41) : n.factorization 5 = 2 := by
  have h5 : 5 ∣ n := hmin ▸ Nat.minFac_dvd n
  have hp5 : Nat.Prime 5 := by decide
  have h5mem := hp5.mem_primeFactors h5 hn.2.ne'
  have epos := hp5.factorization_pos_of_dvd hn.2.ne' h5
  let e := n.factorization 5
  let L := e+1
  have Lodd : Odd L := by
    apply Nat.not_even_iff_odd.mp
    intro hh
    have hd := block_forces_double hn h5mem hh.two_dvd
      (by norm_num [Finset.sum_range_succ] : 3 ∣ ∑ i ∈ range 2, (5:ℕ)^i)
    have h3 := (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left hd
    have hh := Nat.minFac_le_of_dvd (by decide : 1 < 3) h3
    omega
  have no5 : ¬ 5 ∣ L := by
    intro h
    have h2 := block_forces_double hn h5mem h
      (by norm_num [Finset.sum_range_succ] : 71 ∣ ∑ i ∈ range 5, (5:ℕ)^i)
    have hh := (by decide : Nat.Coprime 71 2).dvd_of_dvd_mul_left h2
    exact (by decide : ¬71 < 41) (small 71 ((by decide : Nat.Prime 71).mem_primeFactors hh hn.2.ne'))
  have no9 : ¬ 9 ∣ L := by
    intro h
    have h2 := block_forces_double hn h5mem h
      (by norm_num [Finset.sum_range_succ] : 829 ∣ ∑ i ∈ range 9, (5:ℕ)^i)
    have hh := (by decide : Nat.Coprime 829 2).dvd_of_dvd_mul_left h2
    exact (by decide : ¬829 < 41) (small 829 ((by norm_num : Nat.Prime 829).mem_primeFactors hh hn.2.ne'))
  have d_all (d : ℕ) (hd : d.Prime) (h : d ∣ L) : d = 3 := by
    have dOdd := Lodd.of_dvd_nat h
    let x := ∑ i ∈ range d, (5:ℕ)^i
    have x1 := block_gt_one hd
    let q := x.minFac
    have pq : q.Prime := Nat.minFac_prime (by omega : x ≠ 1)
    have qx : q ∣ x := Nat.minFac_dvd x
    have qOdd := (odd_geom dOdd).of_dvd_nat qx
    have qn := (Nat.coprime_two_right.mpr qOdd).dvd_of_dvd_mul_left
      (block_forces_double hn h5mem h qx)
    have q5 : 5 ≤ q := by rw [← hmin]; exact Nat.minFac_le_of_dvd pq.two_le qn
    have q41 := small q (pq.mem_primeFactors qn hn.2.ne')
    have h_d := (order_from_block pq q5 hd qx).trans (small_predecessor_dvd pq q5 q41)
    rcases prime_divisors hd dOdd h_d with h3 | h5 | h7 | h11
    · exact h3
    · exact (no5 (h5 ▸ h)).elim
    · exact (no_small_factor_7 pq q5 q41 (h7 ▸ qx)).elim
    · exact (no_small_factor_11 pq q5 q41 (h11 ▸ qx)).elim
  have L1 : L ≠ 1 := by dsimp [L, e]; omega
  have primeL := Nat.minFac_prime L1
  have h3 := d_all L.minFac primeL (Nat.minFac_dvd L)
  obtain ⟨k, hk⟩ : 3 ∣ L := h3 ▸ Nat.minFac_dvd L
  have k1 : k = 1 := by
    by_contra hk1
    have hpk := Nat.minFac_prime hk1
    have hkL : k ∣ L := hk ▸ dvd_mul_left _ _
    have hd3 := d_all k.minFac hpk ((Nat.minFac_dvd k).trans hkL)
    have h3k : 3 ∣ k := hd3 ▸ Nat.minFac_dvd k
    exact no9 (hk ▸ mul_dvd_mul dvd_rfl h3k)
  have hLen : L = 3 := by rw [hk,k1]
  dsimp [L, e] at hLen
  omega



private lemma order_from_thirty_one_block {q d : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hqne : q ≠ 5)
    (hd : d.Prime) (hdiv : q ∣ ∑ i ∈ range d, 31 ^ i) : d ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hc := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  push_cast at hc
  change (∑ i ∈ range d, (31 : ZMod q)^i) = 0 at hc
  have hgeom := geom_sum_mul_add (30 : ZMod q) d
  have h30eq : (30 : ZMod q) + 1 = 31 := by norm_num
  rw [h30eq, hc, zero_mul, zero_add] at hgeom
  have hnz : (31 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow hd.ne_zero] at hgeom
    exact one_ne_zero hgeom
  have hnotone : (31 : ZMod q) ≠ 1 := by
    intro h
    have hh : (30 : ZMod q) = 0 := by
      exact add_right_cancel (show (30 : ZMod q) + 1 = 0 + 1 by rw [h30eq, zero_add, h])
    have hdd : q ∣ 30 := (ZMod.natCast_eq_zero_iff 30 q).mp hh
    change q ∣ 2 * 3 * 5 at hdd
    have hbad : q ≤ 3 ∨ q = 5 := by
      rcases hq.dvd_mul.mp hdd with h23 | h5
      · rcases hq.dvd_mul.mp h23 with h2 | h3
        · exact Or.inl (le_trans (Nat.le_of_dvd (by decide) h2) (by decide))
        · exact Or.inl (Nat.le_of_dvd (by decide) h3)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp h5)
    omega
  have ho := (Nat.dvd_prime hd).mp (orderOf_dvd_of_pow_eq_one hgeom.symm)
  rcases ho with ho | ho
  · exact (hnotone (orderOf_eq_one_iff.mp ho)).elim
  · simpa only [ho] using ZMod.orderOf_dvd_card_sub_one hnz

private lemma no_small_factor_thirty_one_7 {q : ℕ} (h : q.Prime) (h5 : 5 ≤ q)
    (h41 : q < 41) : ¬ q ∣ (∑ i ∈ range 7, (31 : ℕ)^i) := by
  have hsum : (∑ i ∈ range 7, (31 : ℕ)^i) = 917087137 := by
    norm_num [Finset.sum_range_succ]
  rw [hsum]
  interval_cases q <;> decide

private lemma geom_thirty_one_mod5 (d : ℕ) :
    (∑ i ∈ range d, (31 : ℕ)^i) % 5 = d % 5 := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, show 31 % 5 = 1 by decide, one_pow, ← Nat.add_mod]

private lemma odd_geom_thirty_one {d : ℕ} (hd : Odd d) : Odd (∑ i ∈ range d, (31:ℕ)^i) := by
  have hm (k : ℕ) : (∑ i ∈ range k, (31 : ℕ)^i) % 2 = k % 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, show 31 % 2 = 1 by decide, one_pow, ← Nat.add_mod]
  exact Nat.odd_iff.mpr ((hm d).trans (Nat.odd_iff.mp hd))

private lemma block_thirty_one_gt_one {d : ℕ} (hd : d.Prime) : 1 < ∑ i ∈ range d, (31:ℕ)^i := by
  have hsub : range 2 ⊆ range d := range_mono hd.two_le
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => (31:ℕ)^i)
    hsub (fun _ _ _ => Nat.zero_le _)
  norm_num [Finset.sum_range_succ] at h
  omega

private lemma geom_thirty_one11_const {x : ℕ} (h : x * 30 + 1 = 25408476896404831) :
    x = 846949229880161 := by omega

private lemma big_factor_at_thirty_one_11 : 397 ∣ ∑ i ∈ range 11, (31 : ℕ)^i := by
  have hh := geom_sum_mul_add (30 : ℕ) 11
  change (∑ i ∈ range 11, (31 : ℕ)^i) * 30 + 1 = 31 ^ 11 at hh
  norm_num only [Nat.reducePow] at hh
  rw [geom_thirty_one11_const hh]
  exact ⟨2133373375013, by norm_num⟩

/-- In fact 31 cannot occur in any odd perfect number whose prime divisors
all lie between 5 and 40. -/
theorem noThirtyOne {n : ℕ} (hn : n.Perfect) (ho : Odd n) (hmin : 5 ≤ n.minFac)
    (small : ∀ p ∈ n.primeFactors, p < 41) : ¬ 31 ∣ n := by
  intro h31
  have hp31 : Nat.Prime 31 := by decide
  have hmem := hp31.mem_primeFactors h31 hn.2.ne'
  have epos := hp31.factorization_pos_of_dvd hn.2.ne' h31
  let L := n.factorization 31 + 1
  have Lodd : Odd L := by
    apply Nat.not_even_iff_odd.mp
    intro hh
    have hd := block_forces_double hn hmem hh.two_dvd
      (by norm_num [Finset.sum_range_succ] : 4 ∣ ∑ i ∈ range 2, (31:ℕ)^i)
    exact ho.not_two_dvd_nat (Nat.dvd_of_mul_dvd_mul_left (k := 2) (by decide) hd)
  have L1 : L ≠ 1 := by dsimp [L]; omega
  let d := L.minFac
  have hd : d.Prime := Nat.minFac_prime L1
  have dL : d ∣ L := Nat.minFac_dvd L
  have dOdd := Lodd.of_dvd_nat dL
  let x := ∑ i ∈ range d, (31:ℕ)^i
  have x1 := block_thirty_one_gt_one hd
  let q := x.minFac
  have pq : q.Prime := Nat.minFac_prime (by omega : x ≠ 1)
  have qx : q ∣ x := Nat.minFac_dvd x
  have qOdd := (odd_geom_thirty_one dOdd).of_dvd_nat qx
  have qn := (Nat.coprime_two_right.mpr qOdd).dvd_of_dvd_mul_left
    (block_forces_double hn hmem dL qx)
  have q5 := hmin.trans (Nat.minFac_le_of_dvd pq.two_le qn)
  have q41 := small q (pq.mem_primeFactors qn hn.2.ne')
  have cases : d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 11 := by
    by_cases hq5 : q = 5
    · have hdiv : 5 ∣ x := hq5 ▸ qx
      have hh := Nat.mod_eq_zero_of_dvd hdiv
      change (∑ i ∈ range d, (31:ℕ)^i) % 5 = 0 at hh
      rw [geom_thirty_one_mod5] at hh
      exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hd).mp
        (Nat.dvd_of_mod_eq_zero hh)).symm)
    · exact prime_divisors hd dOdd
        ((order_from_thirty_one_block pq q5 hq5 hd qx).trans (small_predecessor_dvd pq q5 q41))
  rcases cases with h3 | h5 | h7 | h11
  · have hh : 3 ∣ 2 * n := block_forces_double hn hmem (h3 ▸ dL)
      (by norm_num [Finset.sum_range_succ] : 3 ∣ ∑ i ∈ range 3, (31:ℕ)^i)
    have bad := Nat.minFac_le_of_dvd (by decide : 1 < 3)
      ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left hh)
    omega
  · have hh : 17351 ∣ 2 * n := block_forces_double hn hmem (h5 ▸ dL)
      (by norm_num [Finset.sum_range_succ] : 17351 ∣ ∑ i ∈ range 5, (31:ℕ)^i)
    have dvdN := (by decide : Nat.Coprime 17351 2).dvd_of_dvd_mul_left hh
    have prime17351 : Nat.Prime 17351 := by norm_num
    exact (by decide : ¬17351 < 41) (small 17351 (prime17351.mem_primeFactors dvdN hn.2.ne'))
  · exact no_small_factor_thirty_one_7 pq q5 q41 (h7 ▸ qx)
  · have hh : 397 ∣ 2 * n := block_forces_double hn hmem (h11 ▸ dL) big_factor_at_thirty_one_11
    have dvdN := (by decide : Nat.Coprime 397 2).dvd_of_dvd_mul_left hh
    exact (by decide : ¬397 < 41) (small 397 ((by norm_num : Nat.Prime 397).mem_primeFactors dvdN hn.2.ne'))

theorem noFiveMinimum {n : ℕ} (hn : n.Perfect) (ho : Odd n) (hmin : n.minFac = 5)
    (small : ∀ p ∈ n.primeFactors, p < 41) : False := by
  have he := exponentFive hn ho hmin small
  have h5 : 5 ∣ n := hmin ▸ Nat.minFac_dvd n
  have hm := (by decide : Nat.Prime 5).mem_primeFactors h5 hn.2.ne'
  have hf : 31 ∣ 2 * n := block_forces_double hn hm (show 3 ∣ n.factorization 5 + 1 by rw [he])
    (by norm_num [Finset.sum_range_succ] : 31 ∣ ∑ i ∈ range 3, (5:ℕ)^i)
  exact noThirtyOne hn ho hmin.ge small ((by decide : Nat.Coprime 31 2).dvd_of_dvd_mul_left hf)

end OddPerfectSmallMinLength

open ArithmeticFunction Finset
namespace SmallLeastPrime

/-- Divisor-sum product proof adapted from @marbin2050. -/
lemma perfect_sigma_product (n : ℕ) (hn : Nat.Perfect n) :
    (∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i) = 2 * n := by
  calc
    _ = ArithmeticFunction.sigma 1 n := by
      symm
      simpa only [mul_one] using
        (ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
          (k := 1) (ne_of_gt hn.2))
    _ = ∑ d ∈ n.divisors, d := ArithmeticFunction.sigma_one_apply n
    _ = 2 * n := (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn

lemma block_dvd (p d l : ℕ) (hd : d ∣ l) :
    (∑ i ∈ range d, p^i) ∣ ∑ i ∈ range l, p^i := by
  obtain ⟨k, rfl⟩ := hd
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add]
    simp only [pow_add, ← mul_sum]
    exact dvd_add ih (dvd_mul_left _ _)

lemma block_forces {n p d r : ℕ} (hn : n.Perfect) (hpn : p ∈ n.primeFactors)
    (hd : d ∣ n.factorization p + 1) (hr : r ∣ ∑ i ∈ range d, p^i)
    (ho : Nat.Coprime r 2) : r ∣ n := by
  apply ho.dvd_of_dvd_mul_left
  rw [← perfect_sigma_product n hn]
  exact (hr.trans (block_dvd p d _ hd)).trans (dvd_prod_of_mem
    (fun t => ∑ i ∈ range (n.factorization t + 1), t^i) hpn)


lemma minFactorMem {n p : ℕ} (hn : n.Perfect) (hm : n.minFac = p) (hge : 2 ≤ p) :
    p ∈ n.primeFactors := by
  have hn1 : n ≠ 1 := fun h => by rw [h] at hm; norm_num at hm; omega
  have hp : p.Prime := hm ▸ Nat.minFac_prime hn1
  exact hp.mem_primeFactors (hm ▸ Nat.minFac_dvd n) hn.2.ne'

lemma minExponentEven {n p : ℕ} (hn : n.Perfect) (ho : Odd n) (hm : n.minFac = p)
    (hge : 5 ≤ p) : Even (n.factorization p) := by
  have hmem := minFactorMem hn hm (by omega)
  by_contra he
  have len : 2 ∣ n.factorization p + 1 := by rw [Nat.even_iff] at he; omega
  have hblock := block_dvd p 2 _ len
  have hdvd : (p+1) ∣ 2*n := by
    have h := hblock.trans (dvd_prod_of_mem
      (fun r => ∑ i ∈ range (n.factorization r + 1), r^i) hmem)
    rw [perfect_sigma_product n hn] at h
    simpa [sum_range_succ, Nat.add_comm] using h
  obtain ⟨k, hk⟩ := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
  have heq : p+1 = 2*(k+1) := by omega
  rw [heq] at hdvd
  have hkdiv : k+1 ∣ n := Nat.dvd_of_mul_dvd_mul_left (k := 2) (by decide) hdvd
  have hbound := Nat.minFac_le_of_dvd (show 2 ≤ k+1 by omega) hkdiv
  omega

lemma noSmaller {n p q : ℕ} (hm : n.minFac = p) (hq : 2 ≤ q) (hl : q < p) : ¬ q ∣ n := by
  intro hd
  have h := Nat.minFac_le_of_dvd hq hd
  omega

lemma blocks5 {n : ℕ} (hn : n.Perfect) (hm : n.minFac = 5) :
    (3 ∣ n.factorization 5 + 1 → 31 ∣ n) ∧
    (5 ∣ n.factorization 5 + 1 → 71 ∣ n) ∧
    (7 ∣ n.factorization 5 + 1 → 19531 ∣ n) := by
  have hm5 := minFactorMem hn hm (by decide)
  refine ⟨?_, ?_, ?_⟩
  · intro l
    exact block_forces hn hm5 l (by norm_num [sum_range_succ]) (by decide)
  · intro l
    exact block_forces hn hm5 l (by norm_num [sum_range_succ]) (by decide)
  · intro l
    exact block_forces hn hm5 l (by norm_num [sum_range_succ]) (by decide)

lemma blocks7or13 {n p : ℕ} (hn : n.Perfect) (hm : n.minFac = p)
    (hp : p = 7 ∨ p = 13) : ¬ 3 ∣ n.factorization p + 1 := by
  intro l
  rcases hp with rfl | rfl
  · exact noSmaller hm (by decide : 2 ≤ 3) (by decide)
      (block_forces hn (minFactorMem hn hm (by decide)) l
        (by norm_num [sum_range_succ]) (by decide))
  · exact noSmaller hm (by decide : 2 ≤ 3) (by decide)
      (block_forces hn (minFactorMem hn hm (by decide)) l
        (by norm_num [sum_range_succ]) (by decide))

lemma blocks11 {n : ℕ} (hn : n.Perfect) (hm : n.minFac = 11) :
    (¬3 ∣ n.factorization 11 + 1) ∧ (¬5 ∣ n.factorization 11 + 1) := by
  have hmem := minFactorMem hn hm (by decide)
  constructor
  · intro l
    exact noSmaller hm (by decide : 2 ≤ 7) (by decide)
      (block_forces hn hmem l (by norm_num [sum_range_succ]) (by decide))
  · intro l
    exact noSmaller hm (by decide : 2 ≤ 5) (by decide)
      (block_forces hn hmem l (by norm_num [sum_range_succ]) (by decide))

lemma blocks17 {n : ℕ} (hn : n.Perfect) (hm : n.minFac = 17)
    (l : 3 ∣ n.factorization 17 + 1) : 307 ∣ n :=
  block_forces hn (minFactorMem hn hm (by decide)) l
    (by norm_num [sum_range_succ]) (by decide)

end SmallLeastPrime

open SmallLeastPrime

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn ho hm
    have large : ∃ p ∈ n.primeFactors, 41 ≤ p := by
      by_contra noLarge
      have small : ∀ p ∈ n.primeFactors, p < 41 := by
        intro p hp
        by_contra! h
        exact noLarge ⟨p, hp, h⟩
      exact OddPerfectSmallMinLength.noFiveMinimum hn ho hm small
    refine ⟨?_, large⟩
    by_contra! h
    obtain ⟨p, hp, h41⟩ := large
    exact (Nat.not_lt_of_ge h41) (primeBelow41 hn hm (by omega) p hp)
  · intro n p hn ho hm h
    exact minExponentEven hn ho hm h
  · intro n hn hm
    exact blocks5 hn hm
  · intro n p hn hm hp
    exact blocks7or13 hn hm hp
  · intro n hn hm
    exact blocks11 hn hm
  · intro n hn hm h
    exact blocks17 hn hm h
