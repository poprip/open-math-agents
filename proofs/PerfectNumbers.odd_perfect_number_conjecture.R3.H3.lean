import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R3
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace OMA.OddCost
open ArithmeticFunction Finset

private theorem localGeom {p e : ℕ} (hp : p.Prime) :
    (0 < (p : ℚ)^e) ∧ (p : ℚ)^e ≤ (sigma 1 (p^e) : ℚ) ∧
    (sigma 1 (p^e) : ℚ) * ((p : ℚ)-1) + 1 = (p : ℚ) * (p : ℚ)^e := by
  have pos : 0 < (p : ℚ) := by exact_mod_cast hp.pos
  have S : (sigma 1 (p^e) : ℚ) = ∑ i ∈ range (e+1), (p : ℚ)^i := by
    rw [sigma_one_apply_prime_pow hp]
    push_cast
    rfl
  rw [S]
  refine ⟨pow_pos pos _, single_le_sum (fun i _ => (pow_pos pos i).le) (mem_range.mpr (by omega)), ?_⟩
  have h := geom_sum_mul (p : ℚ) (e+1)
  rw [pow_succ] at h
  linarith

private theorem localCost {p e : ℕ} (hp : p.Prime) :
    let c := (sigma 1 (p^e) : ℚ)/(p : ℚ)^e - 1
    0 ≤ c ∧ c < 1 / ((p : ℚ)-1) := by
  obtain ⟨pos, le, eq⟩ := localGeom (e := e) hp
  have hp1 : (1:ℚ) < p := by exact_mod_cast hp.one_lt
  dsimp only
  constructor
  · rw [sub_nonneg, le_div_iff₀ pos]
    simpa using le
  · apply (lt_div_iff₀ (sub_pos.mpr hp1)).mpr
    have H : ((sigma 1 (p^e) : ℚ)/(p : ℚ)^e - 1) * ((p : ℚ)-1) =
        ((sigma 1 (p^e) : ℚ) * ((p : ℚ)-1) - (p : ℚ)^e * ((p : ℚ)-1)) / (p : ℚ)^e := by
      field_simp
    rw [H, div_lt_iff₀ pos]
    nlinarith only [eq]

private theorem localDeficit {p e : ℕ} (hp : p.Prime) :
    let d := 1 - (p : ℚ)^e/(sigma 1 (p^e) : ℚ)
    0 ≤ d ∧ d < 1/(p : ℚ) := by
  obtain ⟨pos, le, eq⟩ := localGeom (e := e) hp
  have hσ := pos.trans_le le
  have hP : (0:ℚ) < p := by exact_mod_cast hp.pos
  dsimp only
  constructor
  · rw [sub_nonneg, div_le_iff₀ hσ]
    simpa using le
  · apply (lt_div_iff₀ hP).mpr
    have H : (1 - (p : ℚ)^e/(sigma 1 (p^e) : ℚ)) * (p : ℚ) =
        ((sigma 1 (p^e) : ℚ) * (p : ℚ) - (p : ℚ)^e * (p : ℚ)) / (sigma 1 (p^e) : ℚ) := by
      field_simp
    rw [H, div_lt_iff₀ hσ]
    nlinarith only [eq]

private theorem telescopeRange (f : ℕ → ℚ) (P n : ℕ) :
    (∑ i ∈ range n, (f (P+i) - f (P+i+1))) = f P - f (P+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.add_succ, Nat.succ_eq_add_one]
    rw [← Nat.add_assoc P n 1]
    ring

private theorem squareTail {S : Finset ℕ} {P b : ℕ} {f : ℕ → ℚ}
    (hP : b < P) (hmin : ∀ p ∈ S, P ≤ p)
    (bounds : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ 1 / ((p : ℚ)-(b : ℚ)+1)) :
    (∑ p ∈ S, (f p)^2) ≤ 1/((P : ℚ)-(b : ℚ)) := by
  let g (p : ℕ) : ℚ := 1 / ((p : ℚ)-(b : ℚ))
  let M := P+S.sup id+1
  have subSet : S ⊆ Ico P M := by
    intro p hp
    have le : p ≤ S.sup id := Finset.le_sup (f := id) hp
    exact mem_Ico.mpr ⟨hmin p hp, by dsimp [M]; omega⟩
  have hpos (p : ℕ) (hp : P ≤ p) : 0 < (p : ℚ)-(b : ℚ) := by
    exact sub_pos.mpr (by exact_mod_cast hP.trans_le hp)
  have decrease (p : ℕ) (hp : P ≤ p) :
      1 / ((p : ℚ)-(b : ℚ)+1)^2 ≤ g p-g (p+1) := by
    let x := (p : ℚ)-(b : ℚ)
    have hx : 0 < x := hpos p hp
    have hx1 : 0 < x+1 := by linarith
    have form : g p - g (p+1) = 1/(x*(x+1)) := by
      simp only [g, Nat.cast_add, Nat.cast_one, x]
      rw [show (p : ℚ)+1-b = (p : ℚ)-b+1 by ring]
      change 1/x - 1/(x+1) = 1/(x*(x+1))
      field_simp [hx.ne', hx1.ne']
      ring
    rw [form]
    exact one_div_le_one_div_of_le (mul_pos hx hx1) (by nlinarith only [hx1])
  have sum1 : (∑ p ∈ S, (f p)^2) ≤ ∑ p ∈ S, (g p - g (p+1)) := by
    apply sum_le_sum
    intro i hi
    have w := bounds i hi
    have hp' : 0 ≤ 1 / ((i : ℚ)-(b : ℚ)+1) := by
      have := hpos i (hmin i hi)
      positivity
    have h := pow_le_pow_left₀ w.1 w.2 2
    exact h.trans (by simpa only [one_div_pow] using decrease i (hmin i hi))
  have sum2 : (∑ p ∈ S, (g p-g (p+1))) ≤ ∑ p ∈ Ico P M, (g p-g (p+1)) :=
    sum_le_sum_of_subset_of_nonneg subSet (fun p hp _ =>
      (by positivity : 0 ≤ 1 / ((p : ℚ)-(b : ℚ)+1)^2).trans (decrease p (mem_Ico.mp hp).1))
  have telescope : (∑ p ∈ Ico P M, (g p-g (p+1))) = g P-g M := by
    rw [sum_Ico_eq_sum_range]
    simpa [Nat.add_comm _ P, show P+(M-P) = M by dsimp [M]; omega] using telescopeRange g P (M-P)
  have gPos : 0 ≤ g M := one_div_nonneg.mpr (hpos M (by dsimp [M]; omega)).le
  exact sum1.trans (sum2.trans (telescope ▸ sub_le_self _ gPos))

theorem squaredTail {a P : ℕ} (hP : 3 ≤ P) (hmin : ∀ p ∈ a.primeFactors, P ≤ p) :
    (∑ p ∈ a.primeFactors, ((sigma 1 (p^a.factorization p) : ℚ) / (p : ℚ)^a.factorization p - 1)^2) ≤
      1/((P : ℚ)-2) := by
  apply squareTail (b := 2) (by omega) hmin
  intro p hp
  have h := localCost (e := a.factorization p) (Nat.prime_of_mem_primeFactors hp)
  dsimp only at h
  refine ⟨h.1, ?_⟩
  simpa only [show ((p : ℚ)-(2:ℕ)+1) = (p : ℚ)-1 by norm_num; ring] using h.2.le


private theorem prodDeficit {S : Finset ℕ} {u : ℕ → ℚ}
    (hu : ∀ i ∈ S, 0 ≤ u i ∧ u i ≤ 1) :
    1 - (∏ i ∈ S, u i) ≤ ∑ i ∈ S, (1-u i) := by
  induction S using Finset.induction with
  | empty => simp
  | insert p S hp ih =>
    have huS (i : ℕ) (hi : i ∈ S) : 0 ≤ u i ∧ u i ≤ 1 := hu i (mem_insert_of_mem hi)
    have hup := hu p (mem_insert_self _ _)
    have leOne : (∏ i ∈ S, u i) ≤ 1 :=
      Finset.prod_le_one (fun i hi => (huS i hi).1) (fun i hi => (huS i hi).2)
    rw [prod_insert hp, sum_insert hp]
    have w := mul_le_of_le_one_left (sub_nonneg.mpr leOne) hup.2
    linarith only [ih huS, show
      u p * (1-(∏ i ∈ S, u i)) ≤ 1-(∏ i ∈ S, u i) from w,
      show 1 - u p * (∏ i ∈ S, u i) = 1-u p + u p*(1-∏ i ∈ S, u i) by ring]

private theorem ratioDeficit {a : ℕ} (ha : 0 < a) :
    let d (p : ℕ) := 1-(p : ℚ)^a.factorization p/(sigma 1 (p^a.factorization p) : ℚ)
    (0 ≤ 1-(a : ℚ)/(sigma 1 a : ℚ)) ∧
      1-(a : ℚ)/(sigma 1 a : ℚ) ≤ ∑ p ∈ a.primeFactors, d p := by
  let u (p : ℕ) := (p : ℚ)^a.factorization p/(sigma 1 (p^a.factorization p) : ℚ)
  have hσ : sigma 1 a = ∏ p ∈ a.primeFactors, sigma 1 (p ^ a.factorization p) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul ha.ne']
    apply prod_congr rfl
    intro p hp
    rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
    simp
  have product : (∏ p ∈ a.primeFactors, u p) = (a : ℚ)/(sigma 1 a : ℚ) := by
    dsimp only [u]
    have hNum : (∏ x ∈ a.primeFactors, (x : ℚ)^a.factorization x) = (a : ℚ) := by
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization ha.ne').symm
    have hDen : (∏ x ∈ a.primeFactors, (sigma 1 (x^a.factorization x) : ℚ)) =
        (sigma 1 a : ℚ) := by
      exact_mod_cast hσ.symm
    rw [prod_div_distrib, hNum, hDen]
  have hu (i : ℕ) (hi : i ∈ a.primeFactors) : 0 ≤ u i ∧ u i ≤ 1 := by
    obtain ⟨pos, le, _⟩ := localGeom (e := a.factorization i) (Nat.prime_of_mem_primeFactors hi)
    exact ⟨div_nonneg pos.le (pos.trans_le le).le,
      (div_le_iff₀ (pos.trans_le le)).mpr (by simpa using le)⟩
  have bound := prodDeficit hu
  have leOne := Finset.prod_le_one (fun i hi => (hu i hi).1) (fun i hi => (hu i hi).2)
  rw [product] at bound leOne
  exact ⟨sub_nonneg.mpr leOne, bound⟩

/-- A universal Cauchy bound for the deficit. -/
theorem cutSquared {a P : ℕ} (ha : 0 < a) (hP : 3 ≤ P) (hmin : ∀ p ∈ a.primeFactors, P ≤ p) :
    (1-(a : ℚ)/(sigma 1 a : ℚ))^2 ≤ (a.primeFactors.card : ℚ)/((P : ℚ)-1) := by
  let d (p : ℕ) := 1-(p : ℚ)^a.factorization p/(sigma 1 (p^a.factorization p) : ℚ)
  obtain ⟨h0, hd⟩ := ratioDeficit ha
  change _ ≤ ∑ p ∈ a.primeFactors, d p at hd
  have tail : (∑ p ∈ a.primeFactors, (d p)^2) ≤ 1/((P : ℚ)-1) := by
    apply squareTail (b := 1) (by omega) hmin
    intro p hp
    have h := localDeficit (e := a.factorization p) (Nat.prime_of_mem_primeFactors hp)
    dsimp only at h
    refine ⟨h.1, ?_⟩
    simpa only [show ((p : ℚ)-(1:ℕ)+1) = (p : ℚ) by norm_num] using h.2.le
  have cauchy := sum_mul_sq_le_sq_mul_sq a.primeFactors (fun _ => (1 : ℚ)) d
  simp at cauchy
  calc
    _ ≤ (∑ p ∈ a.primeFactors, d p)^2 := pow_le_pow_left₀ h0 hd 2
    _ ≤ (a.primeFactors.card : ℚ) * ∑ p ∈ a.primeFactors, (d p)^2 := cauchy
    _ ≤ _ := by
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg (α := ℚ) _)

/-- The deficit times the prime cutoff is strictly less than the number of primes. -/
theorem cutStrict {a P : ℕ} (ha : 1 < a) (hP : 3 ≤ P) (hmin : ∀ p ∈ a.primeFactors, P ≤ p) :
    (1-(a : ℚ)/(sigma 1 a : ℚ)) * (P : ℚ) < (a.primeFactors.card : ℚ) := by
  let d (p : ℕ) := 1-(p : ℚ)^a.factorization p/(sigma 1 (p^a.factorization p) : ℚ)
  have hd := (ratioDeficit (by omega : 0 < a)).2
  change _ ≤ ∑ p ∈ a.primeFactors, d p at hd
  have hP0 : (0:ℚ) < P := by exact_mod_cast (show 0 < P by omega)
  have nonempty : a.primeFactors.Nonempty :=
    ⟨a.minFac, (Nat.minFac_prime ha.ne').mem_primeFactors (Nat.minFac_dvd a) (by omega)⟩
  calc
    _ ≤ (∑ p ∈ a.primeFactors, d p) * (P : ℚ) := mul_le_mul_of_nonneg_right hd hP0.le
    _ = ∑ p ∈ a.primeFactors, d p * (P : ℚ) := sum_mul ..
    _ < ∑ _ ∈ a.primeFactors, (1 : ℚ) := by
      apply sum_lt_sum_of_nonempty nonempty
      intro p hp
      have h := localDeficit (e := a.factorization p) (Nat.prime_of_mem_primeFactors hp)
      have hle : (P : ℚ) ≤ (p : ℚ) := by exact_mod_cast hmin p hp
      dsimp only at h
      have bound : 1 / (p : ℚ) ≤ 1/(P : ℚ) := one_div_le_one_div_of_le hP0 hle
      exact (lt_div_iff₀ hP0).mp (h.2.trans_le bound)
    _ = _ := by simp



/-- Separate prices for primes below and above the threshold. -/
theorem twoScale {a P T : ℕ} (ha : 1 < a) (hP : 3 ≤ P)
    (hmin : ∀ p ∈ a.primeFactors, P ≤ p) (hT : P ≤ T) :
    1-(a : ℚ)/(sigma 1 a : ℚ) <
      (((Finset.range T).filter Nat.Prime).card : ℚ) / P +
      (a.primeFactors.card : ℚ) / T := by
  let d (p : ℕ) := 1-(p : ℚ)^a.factorization p/(sigma 1 (p^a.factorization p) : ℚ)
  have hd := (ratioDeficit (by omega : 0 < a)).2
  change _ ≤ ∑ p ∈ a.primeFactors, d p at hd
  have hP0 : (0:ℚ) < P := by exact_mod_cast (show 0 < P by omega)
  have hT0 : (0:ℚ) < T := by exact_mod_cast (show 0 < T by omega)
  have nonempty : a.primeFactors.Nonempty :=
    ⟨a.minFac, (Nat.minFac_prime ha.ne').mem_primeFactors (Nat.minFac_dvd a) (by omega)⟩
  have lowerSet : a.primeFactors.filter (fun p => p < T) ⊆ (range T).filter Nat.Prime := by
    intro p hp
    exact mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp hp).2,
      Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1⟩
  have upperSet : a.primeFactors.filter (fun p => ¬ p < T) ⊆ a.primeFactors :=
    filter_subset _ _
  have smallCard : ((a.primeFactors.filter (fun p => p<T)).card : ℚ) ≤
      (((range T).filter Nat.Prime).card : ℚ) := by
    exact_mod_cast card_le_card lowerSet
  have largeCard : ((a.primeFactors.filter (fun p => ¬p<T)).card : ℚ) ≤
      (a.primeFactors.card : ℚ) := by
    exact_mod_cast card_le_card upperSet
  calc
    _ ≤ ∑ p ∈ a.primeFactors, d p := hd
    _ < ∑ p ∈ a.primeFactors, (if p<T then (1:ℚ)/P else (1:ℚ)/T) := by
      apply sum_lt_sum_of_nonempty nonempty
      intro p hp
      have h := localDeficit (e := a.factorization p) (Nat.prime_of_mem_primeFactors hp)
      dsimp only at h
      by_cases small : p < T
      · rw [if_pos small]
        exact h.2.trans_le (one_div_le_one_div_of_le hP0 (by exact_mod_cast hmin p hp))
      · rw [if_neg small]
        exact h.2.trans_le (one_div_le_one_div_of_le hT0 (by exact_mod_cast Nat.le_of_not_gt small))
    _ = ((a.primeFactors.filter (fun p => p<T)).card : ℚ)/P +
        ((a.primeFactors.filter (fun p => ¬p<T)).card : ℚ)/T := by
      rw [sum_ite]
      simp only [sum_const, nsmul_eq_mul, div_eq_mul_inv, one_mul]
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right smallCard hP0.le)
      (div_le_div_of_nonneg_right largeCard hT0.le)

end OMA.OddCost

namespace OMA.OddSparse

open Filter

theorem sparsePrimes (ε : ℚ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ T : ℕ, N ≤ T → (((Finset.range T).filter Nat.Prime).card : ℚ) < ε * T := by
  have heR : (0 : ℝ) < ε := by exact_mod_cast he
  let C : ℝ := Real.log 4 + 1
  have hlog : ∀ᶠ x : ℝ in atTop, C / (ε : ℝ) < Real.log x :=
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop _)
  have hc := Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num)
  have hReal : ∀ᶠ x : ℝ in atTop, 2 ≤ x ∧ C / (ε : ℝ) < Real.log x ∧
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ C * x / Real.log x := by
    filter_upwards [eventually_ge_atTop (2 : ℝ), hlog, hc] with x hx hxl hxc
    exact ⟨hx, hxl, hxc⟩
  obtain ⟨A, hA⟩ := hReal.exists_forall_of_atTop
  obtain ⟨N, hN⟩ := exists_nat_ge A
  refine ⟨N, ?_⟩
  intro T hNT
  obtain ⟨hT2, hTl, hTb⟩ := hA (T : ℝ) (hN.trans (by exact_mod_cast hNT))
  have hbound : (Nat.primeCounting T : ℝ) ≤ C * T / Real.log (T : ℝ) := by
    simpa only [Nat.floor_natCast] using hTb
  have hlogpos := Real.log_pos (show (1 : ℝ) < T by linarith)
  have hTpos : (0 : ℝ) < T := by linarith
  have hCl : C < Real.log (T : ℝ) * (ε : ℝ) := (div_lt_iff₀ heR).mp hTl
  have hstrict : C * T / Real.log (T : ℝ) < (ε : ℝ) * T := by
    apply (div_lt_iff₀ hlogpos).mpr
    convert mul_lt_mul_of_pos_right hCl hTpos using 1; ring
  have hcount : ((Finset.range T).filter Nat.Prime).card ≤ Nat.primeCounting T := by
    rw [← Nat.count_eq_card_filter_range]
    exact Nat.monotone_primeCounting' (by omega : T ≤ T + 1)
  have hfinal : (((Finset.range T).filter Nat.Prime).card : ℝ) < (ε : ℝ) * T :=
    (show (((Finset.range T).filter Nat.Prime).card : ℝ) ≤ Nat.primeCounting T by exact_mod_cast hcount).trans_lt
      (hbound.trans_lt hstrict)
  exact_mod_cast hfinal

end OMA.OddSparse

namespace OMA.OddCost
open ArithmeticFunction Finset

/-- Uniformly over all exponents, the deficit tends to zero when the number
of primes is at most any fixed multiple of the moving lower cutoff. -/
theorem uniformDecay (M : ℕ) (ε : ℚ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ P a : ℕ, N ≤ P → 1 < a → (∀ p ∈ a.primeFactors, P ≤ p) →
      a.primeFactors.card ≤ M * P → 1 - (a : ℚ) / (sigma 1 a : ℚ) < ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 * (M : ℚ)) / ε)
  have kpos : (0 : ℚ) < K := lt_of_le_of_lt (by positivity) hK
  have kNat : 0 < K := by exact_mod_cast kpos
  have large := (div_lt_iff₀ he).mp hK
  obtain ⟨N, hN⟩ := OMA.OddSparse.sparsePrimes (ε / (2 * K)) (by positivity)
  refine ⟨max 3 N, ?_⟩
  intro P a hP ha hmin hsize
  have hp : (0 : ℚ) < P := by exact_mod_cast (show 0 < P by omega)
  have le : P ≤ K*P := by simpa using Nat.mul_le_mul_right P kNat
  have hc := hN (K*P) (by omega)
  have hs : (a.primeFactors.card : ℚ) ≤ (M : ℚ)*P := by exact_mod_cast hsize
  have split := twoScale ha (by omega : 3 ≤ P) hmin le
  rw [Nat.cast_mul] at hc split
  have left : (((range (K*P)).filter Nat.Prime).card : ℚ) / P < ε/2 := by
    rw [div_lt_iff₀ hp]
    exact hc.trans_eq (by field_simp)
  have right : (a.primeFactors.card : ℚ) / ((K : ℚ)*P) < ε/2 := by
    rw [div_lt_iff₀ (by positivity)]
    exact hs.trans_lt (by linarith only [mul_lt_mul_of_pos_right large hp])
  exact split.trans (by linarith only [left, right])

/-- Even when the complementary part varies, any fixed positive lower bound
on its deficit forces more than M times the cutoff in distinct primes. -/
theorem movingHead (M : ℕ) (ε : ℚ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ P a b : ℕ, N ≤ P → 1 < a → 0 < b → (∀ p ∈ a.primeFactors, P ≤ p) →
      a.Coprime b → Nat.Perfect (a*b) → ε ≤ 1 - (sigma 1 b : ℚ)/(2*(b : ℚ)) →
      M * P < a.primeFactors.card := by
  obtain ⟨N,hN⟩ := uniformDecay M ε he
  refine ⟨N, ?_⟩
  intro P a b hP ha hb hmin hc hn hgap
  by_contra! hsize
  have lt := hN P a hP ha hmin hsize
  have eq := (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
  rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime hc] at eq
  have sa : 0 < (sigma 1 a : ℚ) := by
    exact_mod_cast sigma_pos 1 a (by omega)
  have bp : (0 : ℚ) < b := by exact_mod_cast hb
  have eqQ : (sigma 1 a : ℚ) * (sigma 1 b : ℚ) = 2*((a : ℚ)*b) := by exact_mod_cast eq
  have ratio : (a : ℚ) / (sigma 1 a : ℚ) = (sigma 1 b : ℚ) / (2*(b : ℚ)) := by
    rw [div_eq_div_iff sa.ne' (by positivity)]
    linarith
  rw [ratio] at lt
  exact (not_lt_of_ge hgap) lt

/-- Setting b to one gives the unrestricted least-prime growth statement. -/
theorem leastPrimeGrowth (M : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, Nat.Perfect n → N ≤ n.minFac →
      M * n.minFac < n.primeFactors.card := by
  obtain ⟨N, hN⟩ := movingHead M (1/2) (by norm_num)
  refine ⟨N, ?_⟩
  intro n hn hmin
  have h1 : 1 < n := by
    have := hn.2
    by_contra h
    have h1 : n = 1 := by omega
    subst n
    norm_num [Nat.Perfect, Nat.properDivisors] at hn
  exact hN n.minFac n 1 hmin h1 (by decide)
    (fun p hp => Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
      (Nat.dvd_of_mem_primeFactors hp)) (by simp) (by simpa) (by norm_num)

end OMA.OddCost

-- Credit: @poprip
theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R3.H3 := by
  intro a P ha hP hmin
  exact ⟨OMA.OddCost.squaredTail hP hmin, OMA.OddCost.cutSquared (by omega) hP hmin,
    OMA.OddCost.cutStrict ha hP hmin, fun _ hT => OMA.OddCost.twoScale ha hP hmin hT⟩
