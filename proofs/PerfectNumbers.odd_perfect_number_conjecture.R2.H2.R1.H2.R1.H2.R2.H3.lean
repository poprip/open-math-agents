import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R1_H2_R1_H2_R2
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

-- Credit: @poprip
/-!
Use a hexagon of exponent pairs to distinguish contributions at one
prime power. Sum the disjoint intervals over powers before taking a cut.
The last two arguments count ratios and returns to the source set.
-/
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

lemma odd_geom {x m : ℕ} (hx : Odd x) (hm : Odd m) : Odd (G x m) := by
  unfold G
  rw [← Nat.not_even_iff_odd, even_sum_iff_even_card_odd,
    filter_true_of_mem (fun i _ => hx.pow), card_range]
  exact Nat.not_even_iff_odd.mpr hm

/-- A prime dividing a packet is either a prime of its length, or is one
modulo some prime of the length. The first alternative includes order one. -/
lemma recipient {x s r : ℕ} (hr : r.Prime) (hs : 0 < s) (h : r ∣ G x s) :
    ∃ l ∈ s.primeFactors, r = l ∨ l ∣ r-1 := by
  let : Fact r.Prime := ⟨hr⟩
  have z : ∑ i ∈ range s, (x : ZMod r)^i = 0 := by
    unfold G at h
    have := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at this
    exact this
  by_cases one : (x : ZMod r) = 1
  · rw [one,one_geom_sum] at z
    exact ⟨r, hr.mem_primeFactors ((ZMod.natCast_eq_zero_iff _ _).mp z) hs.ne', Or.inl rfl⟩
  have pow1 : (x : ZMod r)^s = 1 := by
    have eq := geom_sum_mul (x : ZMod r) s
    rw [z,zero_mul] at eq
    exact sub_eq_zero.mp eq.symm
  have nz : (x : ZMod r) ≠ 0 := by
    intro e
    rw [e,zero_pow hs.ne'] at pow1
    exact zero_ne_one pow1
  let d := orderOf (x : ZMod r)
  have ds : d ∣ s := orderOf_dvd_iff_pow_eq_one.mpr pow1
  have dr : d ∣ r-1 := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one nz)
  have dn : d ≠ 1 := fun e => one (orderOf_eq_one_iff.mp e)
  exact ⟨d.minFac, (Nat.minFac_prime dn).mem_primeFactors
    ((Nat.minFac_dvd d).trans ds) hs.ne', .inr ((Nat.minFac_dvd d).trans dr)⟩

def L (n p : ℕ) := n.factorization p + 1

lemma sigma_prod {n : ℕ} (nz : n ≠ 0) :
    sigma 1 n = ∏ p ∈ n.primeFactors, G p (L n p) := by
  rw [sigma_one_apply, Nat.sum_divisors nz]
  rfl

end OddPerfect.Capacity

namespace OddPerfect.Hex
open Finset

/-- All three coordinates i, j and i+j have width k. -/
def band (k : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range (k+1)).sigma fun i => Icc (k/2-i) (min k (k+k/2-i))

lemma population (k : ℕ) :
    2 * (band k).card + (k/2)*(k/2+1) + (k-k/2)*(k-k/2+1) = 2*(k+1)^2 := by
  let h := k/2
  let w (i : ℕ) := min k (k+h-i) + 1 - (h-i)
  have size : (band k).card = ∑ i ∈ range (k+1), w i := by
    simp only [band, card_sigma, Nat.card_Icc, w, h]
  have first : (∑ i ∈ range h, w i) + h*h =
      h*(k+1) + ∑ i ∈ range h, i := by
    have e : ∑ i ∈ range h, (w i + h) = ∑ i ∈ range h, ((k+1)+i) := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      unfold w h at *
      omega
    rw [sum_add_distrib, sum_add_distrib] at e
    simpa using e
  have last : (∑ i ∈ range (k-h+1), w (h+i)) + (∑ i ∈ range (k-h+1), i) =
      (k-h+1)*(k+1) := by
    have e : ∑ i ∈ range (k-h+1), (w (h+i) + i) = ∑ _ ∈ range (k-h+1), (k+1) := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      unfold w h at *
      omega
    simpa [sum_add_distrib] using e
  have twice (j : ℕ) : 2 * (∑ i ∈ range j, i) + j = j*j := by
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ]; nlinarith
  have e := sum_range_add w h (k-h+1)
  have he : h + (k-h+1) = k+1 := by unfold h; omega
  rw [he] at e
  rw [size,e]
  change _ + h*(h+1) + (k-h)*(k-h+1) = _
  nlinarith only [first,last,twice h,twice (k-h+1),
    congrArg (fun x => x*(k+1)) he]

private lemma width {k : ℕ} {a b : Σ _ : ℕ, ℕ} (ha : a ∈ band k) (hb : b ∈ band k) :
    a.1 - min a.1 b.1 + (a.2 - min a.2 b.2) ≤ k := by
  simp only [band, mem_sigma, mem_range, mem_Icc] at ha hb
  omega

private lemma small {x y i j k R : ℕ} (xp : 0 < x)
    (a : x^k < R) (b : y^k < R) (w : i+j ≤ k) : x^i*y^j < R := by
  have m : (max x y)^k < R := by
    rcases le_total x y with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  refine lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left x y) i)
    (Nat.pow_le_pow_left (le_max_right x y) j)) ?_
  rw [← pow_add]
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (lt_of_lt_of_le xp (le_max_left x y)) w) m

private lemma cancel {x y R i j a b k : ℕ}
    (unitX : IsUnit (x : ZMod R)) (unitY : IsUnit (y : ZMod R)) (xp : 0 < x)
    (sx : x^k < R) (sy : y^k < R)
    (u : i - min i a + (j - min j b) ≤ k)
    (v : a - min a i + (b - min b j) ≤ k)
    (h : ((x^i*y^j : ℕ) : ZMod R) = ((x^a*y^b : ℕ) : ZMod R)) :
    x^i*y^j = x^a*y^b := by
  let m := min i a
  let n := min j b
  rw [min_comm a i, min_comm b j] at v
  have split (t z : ℕ) (ht : m ≤ t) (hz : n ≤ z) :
      x^t*y^z = (x^m*y^n)*(x^(t-m)*y^(z-n)) := by
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add, Nat.add_sub_of_le ht, Nat.add_sub_of_le hz]
  have e := split i j (min_le_left _ _) (min_le_left _ _)
  have f := split a b (min_le_right _ _) (min_le_right _ _)
  rw [e,f, Nat.cast_mul, Nat.cast_mul (x^m*y^n)] at h
  have unit : IsUnit ((x^m*y^n : ℕ) : ZMod R) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    exact (unitX.pow m).mul (unitY.pow n)
  have eq := ((ZMod.natCast_eq_natCast_iff _ _ _).mp (unit.mul_left_cancel h)).eq_of_lt_of_lt
    (small xp sx sy u) (small xp sx sy v)
  rw [e,f,eq]


/-- Cancelling common powers before measuring the products expands
the triangle of nonnegative exponents to a hexagon. -/
theorem bound {p s d r b u v k : ℕ} (hr : r.Prime) (ro : Odd r)
    (hp : p.Prime) (hs : s.Prime) (ne : p ≠ s) (hd : 0 < d)
    (hu : 0 < u) (hv : 0 < v)
    (xp : ((p^u : ℕ) : ZMod (r^b))^d = 1)
    (ys : ((s^v : ℕ) : ZMod (r^b))^d = 1)
    (sx : (p^u)^k < r^b) (sy : (s^v)^k < r^b) :
    (band k).card ≤ d := by
  let : NeZero (r^b) := ⟨(pow_pos hr.pos b).ne'⟩
  let : IsCyclic (ZMod (r^b))ˣ :=
    ZMod.isCyclic_units_of_prime_pow r hr (ro.ne_two_of_dvd_nat dvd_rfl) b
  let U := (univ : Finset (ZMod (r^b))ˣ).filter (fun a => a^d = 1)
  have size : U.card ≤ d := IsCyclic.card_pow_eq_one_le hd
  let f (z : Σ _ : ℕ, ℕ) := (p^u)^z.1 * (s^v)^z.2
  have roots (z : Σ _ : ℕ, ℕ) : (f z : ZMod (r^b))^d = 1 := by
    unfold f
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow (s^v), mul_pow,
      pow_right_comm _ z.1, pow_right_comm _ z.2, xp, ys, one_pow, one_pow, one_mul]
  let g (i : band k) := Units.ofPowEqOne (f i : ZMod (r^b)) d (roots i) hd.ne'
  have mem (i : band k) : g i ∈ U := by
    refine mem_filter.mpr ⟨mem_univ _, Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact roots i
  refine le_trans (card_le_card_of_injective (f := fun i => (⟨g i, mem i⟩ : U)) ?_) size
  intro i j h
  have eq : (f i : ZMod (r^b)) = (f j : ZMod (r^b)) := congrArg Units.val (Subtype.mk.inj h)
  have same := cancel (IsUnit.of_pow_eq_one xp hd.ne') (IsUnit.of_pow_eq_one ys hd.ne')
    (pow_pos hp.pos _) sx sy (width i.property j.property) (width j.property i.property) eq
  apply Subtype.ext
  obtain ⟨⟨i₁,i₂⟩, _⟩ := i
  obtain ⟨⟨j₁,j₂⟩, _⟩ := j
  change (p^u)^i₁*(s^v)^i₂ = (p^u)^j₁*(s^v)^j₂ at same
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at same
  have e := congrArg Nat.factorization same
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hs.ne_zero),
    Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hs.ne_zero),
    hp.factorization_pow, hp.factorization_pow, hs.factorization_pow, hs.factorization_pow] at e
  have ep := DFunLike.congr_fun e p
  have es := DFunLike.congr_fun e s
  simp [ne, Ne.symm ne] at ep es
  simp [ep.resolve_right hu.ne', es.resolve_right hv.ne']

end OddPerfect.Hex

noncomputable section
namespace OddPerfect.Packing
open Finset OddPerfect.Capacity

/-- Each pair can choose a different common divisor and a different degree.
The per-source cutoff exponent is shared across all receivers. -/
def Compatible (T : Finset ℕ) (l c : ℕ → ℕ) : Prop :=
  ∀ p ∈ T, ∀ s ∈ T, p ≠ s →
    ∃ d k : ℕ, 0 < d ∧ d ∣ l p ∧ d ∣ l s ∧ d < (Hex.band k).card ∧
      l p / d * k ≤ c p ∧ l s / d * k ≤ c s

variable {T R : Finset ℕ} {l c : ℕ → ℕ} {p s r b d k : ℕ}

theorem one_divisor (T : Finset ℕ) (hd : 0 < d) (dk : d < (Hex.band k).card)
    (all : ∀ p ∈ T, d ∣ l p) :
    Compatible T l (fun p => l p/d*k) := by
  intro p hp s hs _
  exact ⟨d,k,hd,all p hp,all s hs,dk,le_rfl,le_rfl⟩

lemma root {a : ℕ} (hit : r^b ∣ G p a) (dv : d ∣ a) :
    ((p^(a/d) : ℕ) : ZMod (r^b))^d = 1 := by
  rw [Nat.cast_pow, ← pow_mul, Nat.div_mul_cancel dv]
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  unfold G at z
  push_cast at z
  have e := geom_sum_mul (p : ZMod (r^b)) a
  rw [z, zero_mul] at e
  exact sub_eq_zero.mp e.symm

/-- At each power of a receiver, at most one supplier crosses its own cutoff. -/
theorem unique_level (pr : ∀ p ∈ T, Nat.Prime p) (pos : ∀ p ∈ T, 0 < l p)
    (ok : Compatible T l c) (hr : r.Prime) (ro : Odd r)
    (hp : p ∈ T) (hs : s ∈ T) (x : r^b ∣ G p (l p)) (y : r^b ∣ G s (l s))
    (u : p^(c p) < r^b) (v : s^(c s) < r^b) : p = s := by
  by_contra ne
  obtain ⟨d,k,hd,dl,dm,dk,kl,km⟩ := ok p hp s hs ne
  have xp := lt_of_le_of_lt (Nat.pow_le_pow_right (pr p hp).pos kl) u
  have ys := lt_of_le_of_lt (Nat.pow_le_pow_right (pr s hs).pos km) v
  rw [pow_mul] at xp ys
  exact dk.not_ge (Hex.bound hr ro (pr p hp) (pr s hs) ne hd
    (Nat.div_pos (Nat.le_of_dvd (pos p hp) dl) hd)
    (Nat.div_pos (Nat.le_of_dvd (pos s hs) dm) hd) (root x dl) (root y dm) xp ys)

/-- Count disjoint intervals (t i, w i] inside [0,B].
Only nonempty intervals need their right endpoints bounded. -/
theorem packing (S : Finset ℕ) (t w : ℕ → ℝ) (B : ℝ)
    (nonneg : ∀ i ∈ S, 0 ≤ t i) (bp : 0 ≤ B)
    (bound : ∀ i ∈ S, t i < w i → w i ≤ B)
    (apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → w j ≤ w i → t j < w j → w j ≤ t i) :
    ∑ i ∈ S, w i ≤ B + ∑ i ∈ S, min (w i) (t i) := by
  induction S using Finset.strongInductionOn generalizing B with
  | _ S ih =>
    let A := S.filter fun i => t i < w i
    by_cases active : A.Nonempty
    · obtain ⟨i,hi,top⟩ := exists_max_image A w active
      obtain ⟨mem,lt⟩ := mem_filter.mp hi
      have sub : S.erase i ⊆ S := erase_subset _ _
      have small : ∀ j ∈ S.erase i, t j < w j → w j ≤ t i := by
        intro j hj tj
        exact apart i mem j (sub hj) (mem_erase.mp hj).1.symm
          (top j (mem_filter.mpr ⟨sub hj,tj⟩)) tj
      have recu := ih (S.erase i) (erase_ssubset mem) (t i)
        (fun j hj => nonneg j (sub hj)) (nonneg i mem) small
        (fun a ha b hb => apart a (sub ha) b (sub hb))
      rw [← add_sum_erase S w mem,
        ← add_sum_erase S (fun j => min (w j) (t j)) mem, min_eq_right lt.le]
      linarith [bound i mem lt]
    · have eq : ∀ i ∈ S, w i = min (w i) (t i) := by
        intro i hi
        exact (min_eq_left (le_of_not_gt fun h => active ⟨i,mem_filter.mpr ⟨hi,h⟩⟩)).symm
      rw [sum_congr rfl eq]
      exact le_add_of_nonneg_left bp

def weight (l : ℕ → ℕ) (p r : ℕ) : ℝ :=
  ((G p (l p)).factorization r : ℝ) * Real.log r

def limit (c : ℕ → ℕ) (p : ℕ) : ℝ := (c p : ℝ) * Real.log p

private lemma log_weight (l : ℕ → ℕ) (p r : ℕ) :
    weight l p r = Real.log ((r ^ (G p (l p)).factorization r : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Real.log_pow]; rfl

private lemma log_limit (c : ℕ → ℕ) (p : ℕ) :
    limit c p = Real.log ((p ^ c p : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Real.log_pow]; rfl

private lemma lim_pos (c : ℕ → ℕ) (hp : p.Prime) : 0 ≤ limit c p :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))

private lemma wt_pos (l : ℕ → ℕ) (p : ℕ) (hr : r.Prime) : 0 ≤ weight l p r :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hr.one_lt.le))

private lemma apart (pr : ∀ p ∈ T, Nat.Prime p) (pos : ∀ p ∈ T, 0 < l p)
    (ok : Compatible T l c) (hr : r.Prime) (ro : Odd r)
    (hp : p ∈ T) (hs : s ∈ T) (ne : p ≠ s)
    (le : weight l s r ≤ weight l p r) (gt : limit c s < weight l s r) :
    weight l s r ≤ limit c p := by
  rw [log_weight, log_weight] at le
  rw [log_weight, log_limit] at gt ⊢
  have positive (x : ℕ) (hx : x.Prime) (a : ℕ) : 0 < ((x^a : ℕ) : ℝ) := by
    exact_mod_cast pow_pos hx.pos a
  rw [Real.log_le_log_iff (positive r hr _) (positive r hr _), Nat.cast_le] at le
  rw [Real.log_lt_log_iff (positive s (pr s hs) _) (positive r hr _), Nat.cast_lt] at gt
  rw [Real.log_le_log_iff (positive r hr _) (positive p (pr p hp) _), Nat.cast_le]
  by_contra! h
  have a := (Nat.pow_le_pow_iff_right hr.one_lt).mp le
  exact ne (unique_level pr pos ok hr ro hp hs
    ((Nat.pow_dvd_pow r a).trans (Nat.ordProj_dvd _ _)) (Nat.ordProj_dvd _ _) h gt)


theorem column (pr : ∀ p ∈ T, Nat.Prime p) (pos : ∀ p ∈ T, 0 < l p)
    (ok : Compatible T l c) (hr : r.Prime) (ro : Odd r)
    {m : ℕ} (big : ∀ p ∈ T, weight l p r ≤ weight l m r) :
    ∑ p ∈ T, weight l p r ≤ weight l m r +
      ∑ p ∈ T, min (weight l p r) (limit c p) := by
  apply packing T (limit c) (fun p => weight l p r) (weight l m r)
    (fun p hp => lim_pos c (pr p hp)) (wt_pos l m hr) (fun p hp _ => big p hp)
  exact fun _ hp _ hs => apart pr pos ok hr ro hp hs

theorem square_column (pr : ∀ p ∈ T, Nat.Prime p) (pos : ∀ p ∈ T, 0 < l p)
    (ok : Compatible T l c) (hr : r.Prime) (ro : Odd r)
    {m : ℕ} (big : ∀ p ∈ T, weight l p r ≤ weight l m r) :
    ∑ p ∈ T, (weight l p r)^2 ≤ (weight l m r)^2 +
      ∑ p ∈ T, limit c p * weight l p r := by
  refine le_trans (packing T (fun p => (limit c p)^2) (fun p => (weight l p r)^2)
    ((weight l m r)^2) (fun _ _ => sq_nonneg _) (sq_nonneg _)
    (fun p hp _ => (sq_le_sq₀ (wt_pos l p hr) (wt_pos l m hr)).mpr (big p hp)) ?_) ?_
  · intro p hp s hs ne a h
    apply (sq_le_sq₀ (wt_pos l s hr) (lim_pos c (pr p hp))).mpr
    exact apart pr pos ok hr ro hp hs ne
      ((sq_le_sq₀ (wt_pos l s hr) (wt_pos l p hr)).mp a)
      ((sq_lt_sq₀ (lim_pos c (pr s hs)) (wt_pos l s hr)).mp h)
  · apply add_le_add_right
    apply sum_le_sum
    intro p hp
    rcases le_total (weight l p r) (limit c p) with a|a
    · exact min_le_of_left_le (by rw [sq]; exact mul_le_mul_of_nonneg_right a (wt_pos l p hr))
    · exact min_le_of_right_le (by rw [sq]; exact mul_le_mul_of_nonneg_left a (lim_pos c (pr p hp)))

private lemma row_sum (R : Finset ℕ) (hp : p.Prime) (hl : 0 < l p) :
    ∑ r ∈ R, weight l p r ≤ Real.log (G p (l p) : ℝ) := by
  let g := G p (l p)
  have nz : g ≠ 0 := (lt_of_lt_of_le (pow_pos hp.pos _) (lower p (l p) hl)).ne'
  have eq : Real.log (g : ℝ) = ∑ r ∈ g.primeFactors, weight l p r := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization nz]
    rw [Nat.cast_prod, Real.log_prod (fun r hr => by
      exact_mod_cast (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero))]
    simp only [Nat.cast_pow, Real.log_pow, weight, g]
  change _ ≤ Real.log (g : ℝ)
  rw [eq]
  calc
    _ = ∑ r ∈ R ∩ g.primeFactors, weight l p r := by
      symm
      refine sum_subset inter_subset_left ?_
      intro r hr hout
      have z : g.factorization r = 0 := by
        by_contra f
        exact hout (mem_inter.mpr ⟨hr, Finsupp.mem_support_iff.mpr f⟩)
      change (g.factorization r : ℝ) * Real.log r = 0
      rw [z, Nat.cast_zero, zero_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun r hr _ => wt_pos l p (Nat.prime_of_mem_primeFactors hr))

/-- The non-leading entries of the whole matrix have a common square-sum
bound. No upper bound on the number of entries per row or column is assumed. -/
theorem energy (pr : ∀ p ∈ T, Nat.Prime p) (pos : ∀ p ∈ T, 0 < l p)
    (ok : Compatible T l c) (odd : ∀ r ∈ R, Nat.Prime r ∧ Odd r)
    (f : ℕ → ℕ) (big : ∀ r ∈ R, ∀ p ∈ T, weight l p r ≤ weight l (f r) r) :
    ∑ r ∈ R, ((∑ p ∈ T, (weight l p r)^2) - (weight l (f r) r)^2) ≤
      ∑ p ∈ T, limit c p * Real.log (G p (l p) : ℝ) := by
  calc
    _ ≤ ∑ r ∈ R, ∑ p ∈ T, limit c p * weight l p r := by
      apply sum_le_sum
      intro r hr
      rw [sub_le_iff_le_add, add_comm]
      exact square_column pr pos ok (odd r hr).1 (odd r hr).2 (big r hr)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro p hp
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (row_sum R (pr p hp) (pos p hp))
        (lim_pos c (pr p hp))

/-- A direct specialization to the support of any odd number. -/
theorem support_energy {n : ℕ} (ho : Odd n) (supp : T ⊆ n.primeFactors)
    (ok : Compatible T (L n) c) (ne : T.Nonempty) :
    ∃ f : ℕ → ℕ, (∀ r ∈ n.primeFactors, f r ∈ T) ∧
      (∀ r ∈ n.primeFactors, ∀ p ∈ T, weight (L n) p r ≤ weight (L n) (f r) r) ∧
      ∑ r ∈ n.primeFactors, ((∑ p ∈ T, (weight (L n) p r)^2) -
        (weight (L n) (f r) r)^2) ≤
        ∑ p ∈ T, limit c p * Real.log (G p (L n p) : ℝ) := by
  choose f mem big using fun r : ℕ => exists_max_image T (fun p => weight (L n) p r) ne
  exact ⟨f, fun r _ => mem r, fun r _ => big r, energy
    (fun _ hp => Nat.prime_of_mem_primeFactors (supp hp))
    (fun p _ => Nat.succ_pos _) ok
    (fun r hr => ⟨Nat.prime_of_mem_primeFactors hr, ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr)⟩)
    f (fun r _ => big r)⟩


/-- The integral version retains the actual depth at every prime power. -/
theorem layers (pr : ∀ p ∈ T, Nat.Prime p) (pos : ∀ p ∈ T, 0 < l p)
    (ok : Compatible T l c) (hr : r.Prime) (ro : Odd r)
    {B : ℕ} (big : ∀ p ∈ T, (G p (l p)).factorization r ≤ B) :
    ∑ p ∈ T, (G p (l p)).factorization r ≤ B +
      ∑ p ∈ T, min ((G p (l p)).factorization r) (Nat.log r (p^c p)) := by
  let v (p : ℕ) := (G p (l p)).factorization r
  let t (p : ℕ) := Nat.log r (p^c p)
  have bd : (∑ p ∈ T, (v p : ℝ)) ≤ (B : ℝ) + ∑ p ∈ T, min (v p : ℝ) (t p : ℝ) := by
    refine packing T (fun i => (t i : ℝ)) (fun i => (v i : ℝ)) B
      (fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (fun i hi _ => by exact_mod_cast big i hi) ?_
    intro p hp s hs ne h a
    have le : v s ≤ v p := by exact_mod_cast h
    have below : t s < v s := by exact_mod_cast a
    suffices v s ≤ t p by exact_mod_cast this
    by_contra! h'
    have lt : p^c p < r^v s :=
      (Nat.log_lt_iff_lt_pow hr.one_lt (pow_ne_zero _ (pr p hp).ne_zero)).mp h'
    have lt' : s^c s < r^v s :=
      (Nat.log_lt_iff_lt_pow hr.one_lt (pow_ne_zero _ (pr s hs).ne_zero)).mp below
    exact ne (unique_level pr pos ok hr ro hp hs
      ((Nat.pow_dvd_pow r le).trans (Nat.ordProj_dvd _ _)) (Nat.ordProj_dvd _ _) lt lt')
  change ∑ p ∈ T, v p ≤ B + ∑ p ∈ T, min (v p) (t p)
  exact_mod_cast bd

/-- All prime-power factors of g up through x, keeping their maximum
available depth. This is gcd(g,lcm(1,...,x)) for positive g and x. -/
def truncation (g x : ℕ) : ℕ :=
  ∏ r ∈ g.primeFactors, r ^ min (g.factorization r) (Nat.log r x)

private lemma truncation_pos (g x : ℕ) : 0 < truncation g x :=
  prod_pos fun _ hr => pow_pos (Nat.pos_of_mem_primeFactors hr) _

lemma depth (g x r : ℕ) :
    (truncation g x).factorization r = min (g.factorization r) (Nat.log r x) := by
  unfold truncation
  rw [Nat.factorization_prod_apply (fun a ha => pow_ne_zero _
    (Nat.prime_of_mem_primeFactors ha).ne_zero)]
  rw [sum_eq_single r]
  · by_cases hr : r.Prime
    · rw [Nat.factorization_pow_self hr]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hr]
  · intro s hs ne
    rw [(Nat.prime_of_mem_primeFactors hs).factorization_pow]
    simp [ne]
  · intro miss
    have z : g.factorization r = 0 := by
      by_contra h
      exact miss (Finsupp.mem_support_iff.mpr h)
    simp [z]

/-- Every coprime split of the sources has its shared divisor bounded by
the same explicit integer, computed separately from the rows. -/
theorem all_splits (pr : ∀ p ∈ T, Nat.Prime p) (po : ∀ p ∈ T, Odd p)
    (lo : ∀ p ∈ T, Odd (l p)) (ok : Compatible T l c)
    {A B : Finset ℕ} (dis : Disjoint A B) (cover : A ∪ B = T) :
    Nat.gcd (∏ p ∈ A, G p (l p)) (∏ p ∈ B, G p (l p)) ∣
      ∏ p ∈ T, truncation (G p (l p)) (p^c p) := by
  subst T
  have pos : ∀ p ∈ A ∪ B, 0 < l p := fun p hp => (lo p hp).pos
  have odd (p : ℕ) (hp : p ∈ A ∪ B) := odd_geom (po p hp) (lo p hp)
  have nz (p : ℕ) (hp : p ∈ A ∪ B) : G p (l p) ≠ 0 := (odd p hp).pos.ne'
  have nzA := fun p (hp : p ∈ A) => nz p (mem_union_left _ hp)
  have nzB := fun p (hp : p ∈ B) => nz p (mem_union_right _ hp)
  have a := prod_ne_zero_iff.mpr nzA
  have b := prod_ne_zero_iff.mpr nzB
  have gd := Nat.gcd_pos_of_pos_left (∏ p ∈ B, G p (l p)) (Nat.pos_of_ne_zero a)
  have target : 0 < ∏ p ∈ A ∪ B, truncation (G p (l p)) (p^c p) := prod_pos fun _ _ => truncation_pos _ _
  apply (Nat.factorization_le_iff_dvd gd.ne' target.ne').mp
  intro r
  by_cases z : (Nat.gcd (∏ p ∈ A, G p (l p)) (∏ p ∈ B, G p (l p))).factorization r = 0
  · rw [z]; exact Nat.zero_le _
  have mem := Nat.mem_primeFactors.mp (show r ∈
      (Nat.gcd (∏ p ∈ A, G p (l p)) (∏ p ∈ B, G p (l p))).primeFactors from
      Finsupp.mem_support_iff.mpr z)
  have oa : Odd (∏ p ∈ A, G p (l p)) :=
    prod_induction _ Odd (fun _ _ u v => u.mul v) odd_one (fun p hp => odd p (mem_union_left _ hp))
  have ro := oa.of_dvd_nat (mem.2.1.trans (Nat.gcd_dvd_left _ _))
  let v (p : ℕ) := (G p (l p)).factorization r
  let u := ∑ p ∈ A, v p
  let w := ∑ p ∈ B, v p
  have big : ∀ p ∈ A ∪ B, v p ≤ max u w := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact le_max_of_le_left (single_le_sum (f := v) (fun _ _ => Nat.zero_le _) h)
    · exact le_max_of_le_right (single_le_sum (f := v) (fun _ _ => Nat.zero_le _) h)
  have h := layers pr pos ok mem.1 ro big
  rw [sum_union dis] at h
  rw [Nat.factorization_gcd a b, Finsupp.inf_apply, Nat.factorization_prod_apply nzA,
    Nat.factorization_prod_apply nzB,
    Nat.factorization_prod_apply (fun _ _ => (truncation_pos _ _).ne')]
  simp_rw [depth]
  change u + w ≤ max u w + _ at h
  change min u w ≤ _
  omega



private lemma outside {A B : Finset ℕ} (f : ℕ → ℕ) (T : Finset ℕ) :
    Nat.gcd (∏ p ∈ A, f p) (∏ p ∈ B, f p) ∣
      (∏ p ∈ (A ∪ B) \ T, f p) * Nat.gcd (∏ p ∈ A ∩ T, f p) (∏ p ∈ B ∩ T, f p) := by
  let D := ∏ p ∈ (A ∪ B) \ T, f p
  have side (S : Finset ℕ) (sub : S ⊆ A ∪ B) : (∏ p ∈ S, f p) ∣ D * ∏ p ∈ S ∩ T, f p := by
    have d : (∏ p ∈ S \ T, f p) ∣ D := prod_dvd_prod_of_subset _ _ f
      (fun p hp => mem_sdiff.mpr ⟨sub (mem_sdiff.mp hp).1,(mem_sdiff.mp hp).2⟩)
    have h : S \ (S ∩ T) = S \ T := by ext; simp
    have e := prod_sdiff (f := f) (show S ∩ T ⊆ S from inter_subset_left)
    rw [h] at e
    exact e ▸ (mul_dvd_mul_right d (∏ p ∈ S ∩ T, f p))
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (side A subset_union_left))
    ((Nat.gcd_dvd_right _ _).trans (side B subset_union_right))

private lemma row_factor {n a : ℕ} (az : a ≠ 0)
    (e : ∀ p ∈ a.primeFactors, n.factorization p = a.factorization p) :
    ArithmeticFunction.sigma 1 a = ∏ p ∈ a.primeFactors, G p (L n p) := by
  rw [sigma_prod az]
  exact prod_congr rfl fun p hp => by simp [L,e p hp]

/-- One integer for every coprime split, with the rows outside the selected
family charged in full. This also applies before assuming perfection. -/
theorem coprime_splits {n a b : ℕ} (ho : Odd n) (sub : T ⊆ n.primeFactors)
    (ord : ∀ p ∈ T, Odd (L n p)) (ok : Compatible T (L n) c)
    (cop : a.Coprime b) (ab : a*b = n) :
    Nat.gcd (ArithmeticFunction.sigma 1 a) (ArithmeticFunction.sigma 1 b) ∣
      (∏ p ∈ n.primeFactors \ T, G p (L n p)) *
      ∏ p ∈ T, truncation (G p (L n p)) (p^c p) := by
  have nz := ho.pos.ne'
  have az : a ≠ 0 := left_ne_zero_of_mul (ab ▸ nz)
  have bz : b ≠ 0 := right_ne_zero_of_mul (ab ▸ nz)
  have sets : a.primeFactors ∪ b.primeFactors = n.primeFactors :=
    (Nat.primeFactors_mul az bz).symm.trans (congrArg Nat.primeFactors ab)
  have dis : Disjoint a.primeFactors b.primeFactors := by
    apply disjoint_left.mpr
    intro p hp hq
    have u := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq)
    rw [cop.gcd_eq_one] at u
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one u
  have fac : n.factorization = a.factorization + b.factorization :=
    ab ▸ Nat.factorization_mul_of_coprime cop
  have fa : ∀ p ∈ a.primeFactors, n.factorization p = a.factorization p := by
    intro p hp
    have no : ¬p ∣ b := fun u => disjoint_left.mp dis hp
      ((Nat.prime_of_mem_primeFactors hp).mem_primeFactors u bz)
    rw [fac, Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd no,add_zero]
  have fb : ∀ p ∈ b.primeFactors, n.factorization p = b.factorization p := by
    intro p hp
    have no : ¬p ∣ a := fun u => disjoint_left.mp dis
      ((Nat.prime_of_mem_primeFactors hp).mem_primeFactors u az) hp
    rw [fac,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd no,zero_add]
  rw [row_factor az fa, row_factor bz fb]
  have pre := outside (fun p => G p (L n p)) (A := a.primeFactors) (B := b.primeFactors) T
  rw [sets] at pre
  refine pre.trans (mul_dvd_mul_left _ (all_splits
    (fun p hp => Nat.prime_of_mem_primeFactors (sub hp))
    (fun p hp => ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (sub hp))) ord ok
    (dis.mono inter_subset_left inter_subset_left) ?_))
  rw [← union_inter_distrib_right, sets, inter_eq_right.mpr sub]

end OddPerfect.Packing

namespace OddPerfect.Packing
open Finset OddPerfect.Capacity

/-- Adjoining 1 to the scaled bases gives a set with distinct nontrivial
ordered ratios (a multiplicative Sidon set) in the group of d-th roots. -/
theorem ratios {T : Finset ℕ} {l : ℕ → ℕ} {r b d : ℕ}
    (hr : r.Prime) (ro : Odd r) (hb : 0 < b) (hd : 0 < d)
    (pr : ∀ p ∈ T, Nat.Prime p) (pos : ∀ p ∈ T, 0 < l p)
    (dv : ∀ p ∈ T, d ∣ l p) (hit : ∀ p ∈ T, r^b ∣ G p (l p))
    (size : ∀ p ∈ T, (p^(l p/d))^2 < r^b) :
    T.card*(T.card+1)+1 ≤ d := by
  let : NeZero (r^b) := ⟨(pow_pos hr.pos b).ne'⟩
  let : IsCyclic (ZMod (r^b))ˣ :=
    ZMod.isCyclic_units_of_prime_pow r hr (ro.ne_two_of_dvd_nat dvd_rfl) b
  let U := (univ : Finset (ZMod (r^b))ˣ).filter (fun a => a^d = 1)
  have bound : U.card ≤ d := IsCyclic.card_pow_eq_one_le hd
  let S := insert 1 T
  let X (i : ℕ) := i^(l i/d)
  have data (i : ℕ) (hi : i ∈ S) : (X i : ZMod (r^b))^d = 1 ∧ (X i)^2 < r^b := by
    rcases mem_insert.mp hi with rfl|h
    · simp [X,one_lt_pow₀ hr.one_lt hb.ne']
    · exact ⟨root (hit i h) (dv i h), size i h⟩
  let F (i : ℕ) : (ZMod (r^b))ˣ :=
    if h : i ∈ S then Units.ofPowEqOne (X i : ZMod (r^b)) d (data i h).1 hd.ne' else 1
  have val (i : ℕ) (h : i ∈ S) : (F i : ZMod (r^b)) = X i := by
    simp [F,h]
  have unity (i : ℕ) (h : i ∈ S) : F i ^ d = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, val i h, Units.val_one]
    exact (data i h).1
  have small (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) : X i * X j < r^b := by
    nlinarith [(data i hi).2, (data j hj).2, sq_nonneg ((X i : ℤ) - X j)]
  have divides (i j : ℕ) (hi : i ∈ T) (hj : j ∈ S) (h : i ∣ X j) : i = j := by
    have e := (pr i hi).dvd_of_dvd_pow h
    rcases mem_insert.mp hj with rfl|hm
    · exact ((pr i hi).not_dvd_one e).elim
    · exact (Nat.prime_dvd_prime_iff_eq (pr i hi) (pr j hm)).mp e
  have same (i j a z : ℕ) (hi : i ∈ S) (hj : j ∈ S) (ha : a ∈ S) (hz : z ∈ S)
      (ne : i ≠ j) (eq : F i / F j = F a / F z) : i = a ∧ j = z := by
    have u := congrArg (fun x : (ZMod (r^b))ˣ => (x : ZMod (r^b))) (div_eq_div_iff_mul_eq_mul.mp eq)
    simp only [Units.val_mul,val i hi,val j hj,val a ha,val z hz] at u
    have e : X i * X z = X a * X j := by
      rw [← Nat.cast_mul, ← Nat.cast_mul] at u
      exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp u).eq_of_lt_of_lt
        (small i z hi hz) (small a j ha hj)
    have self (p : ℕ) (h : p ∈ T) : p ∣ X p :=
      dvd_pow_self p (Nat.div_pos (Nat.le_of_dvd (pos p h) (dv p h)) hd).ne'
    have inj (p q : ℕ) (hp : p ∈ S) (hq : q ∈ S) (e : X p = X q) : p = q := by
      rcases mem_insert.mp hp with rfl|hp
      · rcases mem_insert.mp hq with rfl|hq
        · rfl
        · exact (divides q 1 hq (mem_insert_self _ _) (e.symm ▸ self q hq)).symm
      · exact divides p q hp hq (e ▸ self p hp)
    by_cases h : i ∈ T
    · have hia : i = a := by
        have v := dvd_mul_of_dvd_left (self i h) (X z)
        rw [e] at v
        exact ((pr i h).dvd_mul.mp v).elim (divides i a h ha)
          (fun m => (ne (divides i j h hj m)).elim)
      subst a
      exact ⟨rfl,inj j z hj hz (Nat.eq_of_mul_eq_mul_left (pow_pos (pr i h).pos _) e.symm)⟩
    · have hjt : j ∈ T := (mem_insert.mp hj).resolve_left (by
        have f := (mem_insert.mp hi).resolve_right h
        exact fun g => ne (f.trans g.symm))
      have hjz : j = z := by
        have v := dvd_mul_of_dvd_right (self j hjt) (X a)
        rw [← e] at v
        exact ((pr j hjt).dvd_mul.mp v).elim
          (fun m => (ne (divides j i hjt hi m).symm).elim) (divides j z hjt hz)
      subst z
      exact ⟨inj i a hi ha (Nat.eq_of_mul_eq_mul_right (pow_pos (pr j hjt).pos _) e),rfl⟩
  let f (z : ℕ × ℕ) := F z.1 / F z.2
  have inj : Set.InjOn f S.offDiag := by
    intro x hx y hy h
    obtain ⟨i,j,ne⟩ := mem_offDiag.mp hx
    obtain ⟨a,z,_⟩ := mem_offDiag.mp hy
    exact Prod.ext (same _ _ _ _ i j a z ne h).1 (same _ _ _ _ i j a z ne h).2
  have miss : 1 ∉ S.offDiag.image f := by
    intro h
    obtain ⟨x,hx,e⟩ := mem_image.mp h
    obtain ⟨i,j,ne⟩ := mem_offDiag.mp hx
    have h := same _ _ _ _ i j i i ne (e.trans (div_self' _).symm)
    exact ne h.2.symm
  have sub : insert 1 (S.offDiag.image f) ⊆ U := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hx with rfl|h
    · exact one_pow _
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨i,j,_⟩ := mem_offDiag.mp hz
    simp [f,div_pow,unity _ i,unity _ j]
  have result := (card_le_card sub).trans bound
  have no : 1 ∉ T := fun h => (pr 1 h).ne_one rfl
  rw [card_insert_of_notMem miss, card_image_of_injOn inj, offDiag_card,
    show S.card = T.card + 1 from card_insert_of_notMem no,
    show (T.card+1)*(T.card+1) = T.card*(T.card+1) + (T.card+1) by ring,
    Nat.add_sub_cancel] at result
  exact result

end OddPerfect.Packing

namespace OddPerfect.Packing
open Finset OddPerfect.Capacity

/-- Count only the length-d part of a row, even when d is a proper divisor. -/
def largeFactors (d k p : ℕ) : Finset ℕ :=
  (G p d).primeFactors.filter (fun r => r ≠ d ∧ p^k < r)

private lemma subrows {n d : ℕ} {S : Finset ℕ} (hn : n.Perfect) (ho : Odd n)
    (od : Odd d) (sub : S ⊆ n.primeFactors) (dv : ∀ p ∈ S, d ∣ L n p) :
    ∏ p ∈ S, G p d ∣ n := by
  have prod : ∏ p ∈ S, G p d ∣ 2*n := by
    rw [← (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn,
      ← ArithmeticFunction.sigma_one_apply, sigma_prod hn.2.ne']
    refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ (fun p => G p (L n p)) sub)
    apply prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨m,hm⟩ := dv p hp
    rw [hm,split]
    exact dvd_mul_right _ _
  have odd : Odd (∏ p ∈ S, G p d) := prod_induction _ Odd (fun _ _ h j => h.mul j)
    odd_one (fun p hp => odd_geom (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (sub hp))) od)
  exact (Nat.coprime_two_right.mpr odd).dvd_of_dvd_mul_left prod

/-- A receiver also in the original group costs one copy of d in n. -/
theorem expansion {n d k : ℕ} {T : Finset ℕ} (hn : n.Perfect) (ho : Odd n)
    (hd : d.Prime) (od : Odd d) (dk : d < (Hex.band k).card)
    (sub : T ⊆ n.primeFactors) (dv : ∀ p ∈ T, d ∣ L n p) :
    T.card + ∑ p ∈ T, (largeFactors d k p).card ≤
      n.primeFactors.card + n.factorization d := by
  let A := T.biUnion (largeFactors d k)
  have pr : ∀ p ∈ T, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (sub hp)
  have go (p : ℕ) (hp : p ∈ T) : Odd (G p d) :=
    odd_geom (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (sub hp))) od
  have ok : Compatible T (fun _ => d) (fun _ => k) := by
    simpa [Nat.div_self hd.pos] using one_divisor (l := fun _ => d) T hd.pos dk (fun _ _ => dvd_rfl)
  have dis : (T : Set ℕ).PairwiseDisjoint (largeFactors d k) := by
    intro p hp s hs ne
    apply disjoint_left.mpr
    intro r hr hr'
    obtain ⟨u,_,h⟩ := mem_filter.mp hr
    obtain ⟨v,_,h'⟩ := mem_filter.mp hr'
    have hit := Nat.dvd_of_mem_primeFactors u
    apply ne
    apply unique_level (b := 1) pr (fun _ _ => hd.pos) ok (Nat.prime_of_mem_primeFactors u)
      ((go p hp).of_dvd_nat hit) hp hs
    · simpa using hit
    · simpa using Nat.dvd_of_mem_primeFactors v
    · simpa using h
    · simpa using h'
  have ca : A.card = ∑ p ∈ T, (largeFactors d k p).card := card_biUnion dis
  have inside : A ⊆ n.primeFactors := by
    intro r hr
    obtain ⟨p,hp,e⟩ := mem_biUnion.mp hr
    have m := (mem_filter.mp e).1
    exact (Nat.prime_of_mem_primeFactors m).mem_primeFactors
      ((Nat.dvd_of_mem_primeFactors m).trans ((dvd_prod_of_mem (fun p => G p d) hp).trans
      (subrows hn ho od sub dv))) hn.2.ne'
  have cost : (T ∩ A).card ≤ n.factorization d := by
    apply (hd.pow_dvd_iff_le_factorization hn.2.ne').mp
    refine dvd_trans ?_ (subrows (S := T ∩ A) hn ho od (inter_subset_left.trans sub)
      (fun p hp => dv p (mem_inter.mp hp).1))
    rw [← prod_const]
    apply prod_dvd_prod_of_dvd
    intro r hr
    obtain ⟨p,hp,e⟩ := mem_biUnion.mp (mem_inter.mp hr).2
    obtain ⟨m,ne,_⟩ := mem_filter.mp e
    have rp := Nat.prime_of_mem_primeFactors m
    obtain ⟨l,hl,h⟩ := recipient rp hd.pos (Nat.dvd_of_mem_primeFactors m)
    have el := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hl) hd).mp
      (Nat.dvd_of_mem_primeFactors hl)
    subst l
    have u := (ZMod.natCast_eq_zero_iff _ _).mpr (h.resolve_left ne)
    rw [Nat.cast_sub rp.one_lt.le, Nat.cast_one,sub_eq_zero] at u
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    unfold G
    push_cast
    rw [u,one_geom_sum]
    exact ZMod.natCast_self d
  have total := card_le_card (union_subset sub inside)
  have sum := card_union_add_card_inter T A
  omega

end OddPerfect.Packing

open OddPerfect OddPerfect.Capacity OddPerfect.Packing

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R1_H2_R1_H2_R2.H3 := by
  intro n hn ho S len row T sub d hd dv
  constructor
  · intro r b hr ro hb hit size
    exact ratios (l := L n) hr ro hb hd
      (fun p hp => Nat.prime_of_mem_primeFactors (sub hp)) (fun _ _ => Nat.succ_pos _)
      dv hit size
  intro k hk
  have dk : d < (Hex.band k).card := by
    have := Hex.population k
    omega
  constructor
  · intro prime odd
    exact expansion hn ho prime odd dk sub dv
  constructor
  · intro nonempty
    exact support_energy ho sub (one_divisor T hd dk dv) nonempty
  intro ord a b cop eq
  exact coprime_splits ho sub ord (one_divisor T hd dk dv) cop eq

end
