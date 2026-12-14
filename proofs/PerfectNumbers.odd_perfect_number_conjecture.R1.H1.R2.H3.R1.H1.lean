import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H3_R1
import Mathlib.NumberTheory.FactorisationProperties

open ArithmeticFunction Finset
open OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H3_R1

namespace HigherCofactorProof

-- The following three lemmas are adapted from @marbin2050.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/PerfectNumbers.odd_perfect_number_conjecture.R2.H2.R2.lean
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

lemma divisor_sum_le_two_mul {D n : ℕ} (hn : Nat.Perfect n) (hD : D ∣ n) :
    ∑ d ∈ D.divisors, d ≤ 2 * D := by
  by_contra hc
  have hAbD : Nat.Abundant D := Nat.abundant_iff_sum_divisors.mpr (by omega)
  have hAbn : Nat.Abundant n := hAbD.of_dvd hD (ne_of_gt hn.2)
  have hcontra : n < ∑ d ∈ n.properDivisors, d := hAbn
  rw [hn.1] at hcontra
  omega

lemma sigma_prime (p : ℕ) (hp : p.Prime) : ArithmeticFunction.sigma 1 p = p + 1 := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
  simpa [Finset.sum_range_succ, Nat.add_comm] using h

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


private lemma combine {a b x y : ℕ} (co : a.Coprime b) (ha : sigma 1 a = x)
    (hb : sigma 1 b = y) : sigma 1 (a * b) = x*y := by
  rw [isMultiplicative_sigma.map_mul_of_coprime co, ha, hb]

private lemma sigma_3_6 : sigma 1 (3^6) = 1093 := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
  norm_num [Finset.sum_range_succ]

private lemma sigma_5_1 : sigma 1 (5^1) = 6 := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
  norm_num [Finset.sum_range_succ]

private lemma sigma_5_2 : sigma 1 (5^2) = 31 := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
  norm_num [Finset.sum_range_succ]

private lemma sigma_11_2 : sigma 1 (11^2) = 133 := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 11)]
  norm_num [Finset.sum_range_succ]

lemma noTwentyFive {n : ℕ} (hn : n.Perfect) (h3 : 3^6 ∣ n)
    (h11 : 11^2 ∣ n) : ¬ 25 ∣ n := by
  intro h25
  have ha : 5^2 ∣ n := h25
  have cop35 : Nat.Coprime (3^6) (5^2) := by decide
  have cop3511 : Nat.Coprime (3^6*5^2) (11^2) := by decide
  have d := cop3511.mul_dvd_of_dvd_of_dvd (cop35.mul_dvd_of_dvd_of_dvd h3 ha) h11
  have h := divisor_sum_le_two_mul hn d
  rw [← sigma_one_apply, combine cop3511 (combine cop35 sigma_3_6 sigma_5_2) sigma_11_2] at h
  norm_num at h
lemma coreSigma :
    sigma 1 (3^8 * 5 * 11^4) = 9841 * 6 * 16105 := by
  have h3 : sigma 1 (3^8) = 9841 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    norm_num [Finset.sum_range_succ]
  have h11 : sigma 1 (11^4) = 16105 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 5 = 6 := sigma_prime 5 (by decide)
  have hc35 := (by decide : Nat.Coprime 3 5).pow_left 8
  have hc3511 := (((by decide : Nat.Coprime 3 11).pow_left 8).mul_left
    (by decide : Nat.Coprime 5 11)).pow_right 4
  have combine {a b x y : ℕ} (co : a.Coprime b) (ha : sigma 1 a = x)
      (hb : sigma 1 b = y) : sigma 1 (a * b) = x * y := by
    rw [isMultiplicative_sigma.map_mul_of_coprime co, ha, hb]
  exact combine hc3511 (combine hc35 h3 h5) h11


lemma gapBound {r : ℕ} (h : 9841 * 6 * 16105 * (r + 1) ≤
    2 * (3^8 * 5 * 11^4 * r)) : 98 < r := by
  norm_num at h
  omega

theorem gap {n r : ℕ} (hn : n.Perfect)
    (h3 : 3^8 ∣ n) (h5 : 5 ∣ n) (h11 : 11^4 ∣ n)
    (hr : r.Prime) (hd : r ∣ n) (ne3 : r ≠ 3) (ne5 : r ≠ 5) (ne11 : r ≠ 11) :
    98 < r := by
  have cop (p : ℕ) (hp : p.Prime) (hne : r ≠ p) : Nat.Coprime p r :=
    (hr.coprime_iff_not_dvd.mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq hr hp).mp h))).symm
  have hc : Nat.Coprime (3^8 * 5 * 11^4) r :=
    (((cop 3 (by decide) ne3).pow_left 8).mul_left (cop 5 (by decide) ne5)).mul_left
      ((cop 11 (by decide) ne11).pow_left 4)
  have d1 := ((by decide : Nat.Coprime 3 5).pow_left 8).mul_dvd_of_dvd_of_dvd h3 h5
  have d2 := ((((by decide : Nat.Coprime 3 11).pow_left 8).mul_left (by decide : Nat.Coprime 5 11)).pow_right 4).mul_dvd_of_dvd_of_dvd d1 h11
  have h := divisor_sum_le_two_mul hn (hc.mul_dvd_of_dvd_of_dvd d2 hd)
  rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime hc, coreSigma, sigma_prime r hr] at h
  exact gapBound h


private lemma lowerExponent {e : ℕ} (he : Even e) (lo : 6 ≤ e)
    (hd : 5 ∣ e + 1) (nd : ¬3 ∣ e + 1) : 24 ≤ e := by
  have ne14 : e ≠ 14 := fun h => nd (by rw [h]; decide)
  have ev := Nat.even_iff.mp he
  omega

private lemma splitExponent {e : ℕ} (he : Even e) (lo : 24 ≤ e)
    (hd : 5 ∣ e + 1) (ne34 : e ≠ 34) (ne44 : e ≠ 44) (ne54 : e ≠ 54) :
    e = 24 ∨ 64 ≤ e := by
  have ev := Nat.even_iff.mp he
  omega

private lemma cancelPowers {x : ℕ} (h : x * 2 + 1 = 50031545098999707) :
    x = 25015772549499853 := by omega

private lemma dvd71Sum : 71 ∣ ∑ i ∈ range 35, (3 : ℕ)^i := by
  have hh := geom_sum_mul_add (2 : ℕ) 35
  change (∑ i ∈ range 35, (3 : ℕ)^i) * 2 + 1 = 3 ^ 35 at hh
  norm_num only [Nat.reducePow] at hh
  exact ⟨352334824640843, cancelPowers hh⟩


lemma firstCoreSigma : sigma 1 (3^6 * 5 * 11^2) = 1093*6*133 := by
  have h5 : sigma 1 5 = 6 := sigma_prime 5 (by decide)
  exact combine (by decide : Nat.Coprime (3^6*5) (11^2))
    (combine (by decide : Nat.Coprime (3^6) 5) sigma_3_6 h5) sigma_11_2

lemma firstGapBound {r : ℕ} (h : 1093 * 6 * 133 * (r + 1) ≤
    2 * (3^6 * 5 * 11^2 * r)) : 88 < r := by
  norm_num at h
  omega

theorem firstGap {n r : ℕ} (hn : n.Perfect)
    (h3 : 3^6 ∣ n) (h5 : 5 ∣ n) (h11 : 11^2 ∣ n)
    (hr : r.Prime) (hd : r ∣ n) (ne3 : r ≠ 3) (ne5 : r ≠ 5) (ne11 : r ≠ 11) :
    88 < r := by
  have cop (p : ℕ) (hp : p.Prime) (hne : r ≠ p) : Nat.Coprime p r :=
    (hr.coprime_iff_not_dvd.mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq hr hp).mp h))).symm
  have hc : Nat.Coprime (3^6 * 5 * 11^2) r :=
    (((cop 3 (by decide) ne3).pow_left 6).mul_left (cop 5 (by decide) ne5)).mul_left
      ((cop 11 (by decide) ne11).pow_left 2)
  have d1 := ((by decide : Nat.Coprime 3 5).pow_left 6).mul_dvd_of_dvd_of_dvd h3 h5
  have d2 := ((((by decide : Nat.Coprime 3 11).pow_left 6).mul_left (by decide : Nat.Coprime 5 11)).pow_right 2).mul_dvd_of_dvd_of_dvd d1 h11
  have h := divisor_sum_le_two_mul hn (hc.mul_dvd_of_dvd_of_dvd d2 hd)
  rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime hc, firstCoreSigma, sigma_prime r hr] at h
  exact firstGapBound h



theorem restrictions : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H3_R1.H1 := by
  intro n hn ho ev3 ge3 len5
  have d3 := (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mpr ge3
  have mem3 := Nat.prime_three.mem_primeFactors
    ((dvd_pow_self _ (by decide : 6 ≠ 0)).trans d3) hn.2.ne'
  have d11 : 11^2 ∣ n := block_forces hn mem3 len5
    (by norm_num [Finset.sum_range_succ]) (by decide)
  have p11 : Nat.Prime 11 := by decide
  have hd11 : 11 ∣ n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans d11
  have mem11 := p11.mem_primeFactors hd11 hn.2.ne'
  have ev11 : Even (n.factorization 11) := by
    by_contra he11
    have len : 2 ∣ n.factorization 11 + 1 := by rw [Nat.even_iff] at he11; omega
    have d4 : 4 ∣ 2 * n := by
      rw [← perfect_sigma_product n hn]
      exact dvd_trans ((by norm_num [Finset.sum_range_succ] : 4 ∣ ∑ i ∈ range 2, 11^i).trans
        (block_dvd 11 2 _ len)) (dvd_prod_of_mem _ mem11)
    exact ho.not_two_dvd_nat (Nat.dvd_of_mul_dvd_mul_left (k := 2) (by decide) d4)
  refine ⟨d11, ev11, ?_, ?_⟩
  · intro no5 len
    exact no5 (block_forces hn mem11 len (by norm_num [Finset.sum_range_succ]) (by decide))
  · intro h5
    have exclude (r : ℕ) (pr : r.Prime) (a : r ≠ 3) (b : r ≠ 5)
        (c : r ≠ 11) (hr : r ≤ 88) : ¬ r ∣ n := by
      intro d
      have := firstGap hn d3 h5 d11 pr d a b c
      omega
    have no13 := exclude 13 (by decide) (by decide) (by decide) (by decide) (by decide)
    have no7 := exclude 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have no43 := exclude 43 (by decide) (by decide) (by decide) (by decide) (by decide)
    have no3len : ¬ 3 ∣ n.factorization 3 + 1 := fun h =>
      no13 (block_forces hn mem3 h (by norm_num [Finset.sum_range_succ]) (by decide))
    have no3at11 : ¬ 3 ∣ n.factorization 11 + 1 := fun h =>
      no7 (block_forces hn mem11 h (by norm_num [Finset.sum_range_succ]) (by decide))
    have no7at11 : ¬ 7 ∣ n.factorization 11 + 1 := fun h =>
      no43 (block_forces hn mem11 h (by norm_num [Finset.sum_range_succ]) (by decide))
    have ne2 : n.factorization 11 ≠ 2 := fun h => no3at11 (by rw [h])
    have lo11 := (p11.pow_dvd_iff_le_factorization hn.2.ne').mp d11
    have ev := Nat.even_iff.mp ev11
    have ge11 : 4 ≤ n.factorization 11 := by omega
    have shape11 : n.factorization 11 = 4 ∨ 10 ≤ n.factorization 11 := by
      have ne6 : n.factorization 11 ≠ 6 := fun h => no7at11 (by rw [h])
      have ne8 : n.factorization 11 ≠ 8 := fun h => no3at11 (by rw [h]; decide)
      omega
    have have24 := lowerExponent ev3 ge3 len5 no3len
    have d8 := (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mpr
      (have24.trans' (by decide : 8 ≤ 24))
    have d114 := (p11.pow_dvd_iff_le_factorization hn.2.ne').mpr ge11
    have ne34 : n.factorization 3 ≠ 34 := by
      intro he
      have len : 35 ∣ n.factorization 3 + 1 := by rw [he]
      have h71 := block_forces hn mem3 len dvd71Sum (by decide)
      exact (by decide : ¬98 < 71)
        (gap hn d8 h5 d114 (by decide) h71 (by decide) (by decide) (by decide))
    have ne44 : n.factorization 3 ≠ 44 := fun h => no3len (by rw [h]; decide)
    have ne54 : n.factorization 3 ≠ 54 := by
      intro he
      have len : 11 ∣ n.factorization 3 + 1 := by rw [he]; decide
      have h23 : 23 ∣ n := block_forces hn mem3 len
        (by norm_num [Finset.sum_range_succ]) (by decide)
      exact (by decide : ¬98 < 23)
        (gap hn d8 h5 d114 (by decide) h23 (by decide) (by decide) (by decide))
    exact ⟨noTwentyFive hn d3 d11, no3len, shape11,
      splitExponent ev3 have24 len5 ne34 ne44 ne54⟩

end HigherCofactorProof

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H3_R1.H1 := HigherCofactorProof.restrictions
