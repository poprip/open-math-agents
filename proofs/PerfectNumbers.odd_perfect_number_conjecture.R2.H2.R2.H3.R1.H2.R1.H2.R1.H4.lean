import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H3_R1_H2_R1_H2_R1
import Mathlib.Tactic.NormNum.Prime

-- Credit: @poprip
namespace OddPerfectExponentFour
open ArithmeticFunction Finset OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2
open OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H3_R1_H2_R1_H2_R1

set_option maxRecDepth 4096 in
lemma core :
    sigma 1 (3^4 * 5 * 11^4) =
    121 * 6 * 16105 := by
  have h3 : sigma 1 (3^4) = 121 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    norm_num [Finset.sum_range_succ]
  have h11 : sigma 1 (11^4) = 16105 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^4 * 5) (11^4)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^4) 5),
    h3, sigma_prime 5 (by decide), h11]

lemma bound {r : ℕ} (h : 121 * 6 * 16105 * (r + 1) ≤
    2 * (3^4 * 5 * 11^4 * r)) : 70 < r := by
  norm_num at h
  omega

theorem gap {n r : ℕ} (hn : n.Perfect)
    (h3 : 3^4 ∣ n) (h5 : 5 ∣ n) (h11 : 11^4 ∣ n)
    (hr : r.Prime) (hd : r ∣ n) (ne3 : r ≠ 3) (ne5 : r ≠ 5) (ne11 : r ≠ 11) :
    70 < r := by
  have cop (p : ℕ) (hp : p.Prime) (hne : r ≠ p) : Nat.Coprime p r :=
    (hr.coprime_iff_not_dvd.mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq hr hp).mp h))).symm
  have hc : Nat.Coprime (3^4 * 5 * 11^4) r :=
    (((cop 3 (by decide) ne3).pow_left 4).mul_left (cop 5 (by decide) ne5)).mul_left
      ((cop 11 (by decide) ne11).pow_left 4)
  have d1 := (by decide : Nat.Coprime (3^4) 5).mul_dvd_of_dvd_of_dvd h3 h5
  have d2 := (by decide : Nat.Coprime (3^4 * 5) (11^4)).mul_dvd_of_dvd_of_dvd d1 h11
  have h := divisor_sum_le_two_mul hn (hc.mul_dvd_of_dvd_of_dvd d2 hd)
  rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime hc, core, sigma_prime r hr] at h
  exact bound h


theorem outside {n : ℕ} (hn : n.Perfect) (e3 : n.factorization 3 = 4)
    (e5 : n.factorization 5 = 1) (e11 : Even (n.factorization 11))
    (lo11 : 4 ≤ n.factorization 11) :
    let T := n.primeFactors \ {3, 5, 11}
    (∀ p ∈ T, 70 < p) ∧
    (27 * 11^(n.factorization 11 - 2)) ∣ (∏ p ∈ T, ∑ i ∈ range (n.factorization p + 1), p ^ i) ∧
    (n.factorization 11 = 4 →
      3221 * (∏ p ∈ T, ∑ i ∈ range (n.factorization p + 1), p ^ i) =
      3267 * ∏ p ∈ T, p ^ n.factorization p) := by
  let S : Finset ℕ := {3, 5, 11}
  let f (p : ℕ) := ∑ i ∈ range (n.factorization p + 1), p ^ i
  have p11 : Nat.Prime 11 := by decide
  have p5 : Nat.Prime 5 := by decide
  have h3 := (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mpr e3.ge
  have h5 : 5 ∣ n := by
    have := (p5.pow_dvd_iff_le_factorization hn.2.ne').mpr e5.ge
    simpa using this
  have h11 := (p11.pow_dvd_iff_le_factorization hn.2.ne').mpr lo11
  have sub : S ⊆ n.primeFactors := by
    intro p hp
    simp only [S, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Nat.prime_three.mem_primeFactors ((dvd_pow_self _ (by decide : 4 ≠ 0)).trans h3) hn.2.ne'
    · exact p5.mem_primeFactors h5 hn.2.ne'
    · exact p11.mem_primeFactors ((dvd_pow_self _ (by decide : 4 ≠ 0)).trans h11) hn.2.ne'
  constructor
  · intro p hp
    obtain ⟨hm, hx⟩ := Finset.mem_sdiff.mp hp
    simp only [mem_insert, mem_singleton, not_or] at hx
    exact gap hn h3 h5 h11 (Nat.prime_of_mem_primeFactors hm)
      (Nat.dvd_of_mem_primeFactors hm) hx.1 hx.2.1 hx.2.2
  have oddlen : Odd (n.factorization 11 + 1) := e11.add_one
  have cop11 : Nat.Coprime 27 (f 11) := by
    refine (Nat.prime_three.coprime_iff_not_dvd.mpr ?_).pow_left 3
    intro h
    have hh := ((prime_dvd_geometric_sum_iff 3 11 _ Nat.prime_three p11).mp h).2
    have hord : orderOf ((11 : ℕ) : ZMod 3) = 2 :=
      orderOf_eq_prime_pow (p := 2) (n := 0) (by decide) (by decide)
    rw [if_neg (by decide : ¬ 11 % 3 = 1), hord] at hh
    exact oddlen.not_two_dvd_nat hh
  have hv : f 3 = 121 := by norm_num [f, e3, Finset.sum_range_succ]
  have hw : f 5 = 6 := by norm_num [f, e5, Finset.sum_range_succ]
  have hprod := perfect_sigma_product n hn
  change (∏ p ∈ n.primeFactors, f p) = 2 * n at hprod
  have hsplit := prod_sdiff (f := f) sub
  rw [hprod] at hsplit
  have hcore : (∏ p ∈ S, f p) = 726 * f 11 := by
    dsimp only [S]
    rw [prod_insert (by decide), prod_insert (by decide), prod_singleton, hv, hw, ← mul_assoc]
    rfl
  rw [hcore] at hsplit
  let x := ∏ p ∈ n.primeFactors \ S, f p
  have dvd81 : 81 ∣ x * (726 * f 11) := hsplit.symm ▸ dvd_mul_of_dvd_right h3 2
  have dvd27 : 27 ∣ x * (242 * f 11) := by
    apply Nat.dvd_of_mul_dvd_mul_left (k := 3) (by decide)
    convert dvd81 using 1; ring
  have d27 := ((by decide : Nat.Coprime 27 242).mul_right cop11).dvd_of_dvd_mul_right dvd27
  constructor
  · have no : ¬ 11 ∣ f 11 :=
      fun h => ((prime_dvd_geometric_sum_iff 11 11 _ p11 p11).mp h).1 rfl
    have cop : Nat.Coprime 11 (6 * f 11) :=
      (by decide : Nat.Coprime 11 6).mul_right (p11.coprime_iff_not_dvd.mpr no)
    have full := (p11.pow_dvd_iff_le_factorization hn.2.ne').mpr (le_refl (n.factorization 11))
    have d : 11^(n.factorization 11) ∣ x * (726 * f 11) :=
      hsplit.symm ▸ dvd_mul_of_dvd_right full 2
    have left : 11^(n.factorization 11 - 2) ∣ x * (6 * f 11) := by
      apply Nat.dvd_of_mul_dvd_mul_left (k := 11^2) (by decide)
      rw [← pow_add, Nat.add_sub_of_le (show 2 ≤ n.factorization 11 by omega)]
      convert d using 1
      ring
    exact ((by decide : Nat.Coprime 27 11).pow_right _).mul_dvd_of_dvd_of_dvd d27
      ((cop.pow_left _).dvd_of_dvd_mul_right left)
  · intro four
    let g (p : ℕ) := p ^ n.factorization p
    have fac := prod_sdiff (f := g) sub
    rw [show (∏ p ∈ n.primeFactors, g p) = n from
      (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm] at fac
    have v : (∏ p ∈ S, g p) = 3^4*5*11^4 := by
      dsimp only [S]
      rw [prod_insert (by decide), prod_insert (by decide), prod_singleton]
      simp only [g, e3, e5, four, pow_one, mul_assoc]
    rw [v] at fac
    have w : f 11 = 16105 := by norm_num [f, four, Finset.sum_range_succ]
    rw [w] at hsplit
    change 3221 * x = 3267 * ∏ p ∈ n.primeFactors \ S, g p
    change x * (726 * 16105) = 2 * n at hsplit
    linarith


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

/-- A length divisible by seven at eleven would force the extra prime 43. -/
theorem noSevenLengthAtEleven {n : ℕ} (hn : n.Perfect)
    (h3 : 3^4 ∣ n) (h5 : 5 ∣ n) (h11 : 11^4 ∣ n) :
    ¬ 7 ∣ n.factorization 11 + 1 := by
  intro hd
  have hm := (by decide : Nat.Prime 11).mem_primeFactors
    ((dvd_pow_self _ (by decide : 4 ≠ 0)).trans h11) hn.2.ne'
  have hf : 43 ∣ n := block_forces hn hm hd
    (by norm_num [Finset.sum_range_succ]) (by decide)
  exact (by decide : ¬70 < 43)
    (gap hn h3 h5 h11 (by decide) hf (by decide) (by decide) (by decide))

/-- If the sum at eleven supplies a five, no other component can supply one. -/
theorem fiveSourceAtEleven {n : ℕ} (hn : n.Perfect) (e5 : n.factorization 5 = 1)
    (h11 : 11 ∣ n) (hd : 5 ∣ n.factorization 11 + 1) :
    3221 ∣ n ∧ ∀ p ∈ n.primeFactors.erase 11,
      ¬ 5 ∣ ∑ i ∈ range (n.factorization p + 1), p ^ i := by
  have hm := (by decide : Nat.Prime 11).mem_primeFactors h11 hn.2.ne'
  constructor
  · exact block_forces hn hm hd (by norm_num [Finset.sum_range_succ]) (by decide)
  intro p hp bad
  let f (t : ℕ) := ∑ i ∈ range (n.factorization t + 1), t ^ i
  have a : 5 ∣ f 11 :=
    dvd_trans (by norm_num [Finset.sum_range_succ]) (block_dvd 11 5 _ hd)
  have b : 5 ∣ ∏ t ∈ n.primeFactors.erase 11, f t :=
    bad.trans (dvd_prod_of_mem f hp)
  have h : 25 ∣ 2 * n := by
    rw [← perfect_sigma_product n hn, ← mul_prod_erase _ f hm]
    exact mul_dvd_mul a b
  have h' := (by decide : Nat.Coprime 25 2).dvd_of_dvd_mul_left h
  have he := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hn.2.ne').mp (show 5^2 ∣ n from h')
  omega


theorem noTwentyFiveLengthAtEleven {n : ℕ} (hn : n.Perfect)
    (e5 : n.factorization 5 = 1) (h11 : 11 ∣ n) :
    ¬ 25 ∣ n.factorization 11 + 1 := by
  intro hd
  have hm := (by decide : Nat.Prime 11).mem_primeFactors h11 hn.2.ne'
  have hf : 5^2 ∣ n := block_forces hn hm hd
    (by norm_num [Finset.sum_range_succ]) (by decide)
  have he := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hn.2.ne').mp hf
  omega

theorem elevenExponentCases {n : ℕ} (hn : n.Perfect) (h3 : 3^4 ∣ n)
    (h5 : 5 ∣ n) (h11 : 11 ∣ n) (he : Even (n.factorization 11))
    (lo : 4 ≤ n.factorization 11) (no7 : ¬7 ∣ n) :
    n.factorization 11 = 4 ∨ 10 ≤ n.factorization 11 := by
  have no3len : ¬3 ∣ n.factorization 11 + 1 := fun h =>
    no7 (forcedSeven hn h11 h)
  have no7len := noSevenLengthAtEleven hn h3 h5
    ((by decide : Nat.Prime 11).pow_dvd_iff_le_factorization hn.2.ne' |>.mpr lo)
  have ne6 : n.factorization 11 ≠ 6 := fun h => no7len (by rw [h])
  have ne8 : n.factorization 11 ≠ 8 := fun h => no3len (by rw [h]; decide)
  have := Nat.even_iff.mp he
  omega


set_option maxRecDepth 4096 in
theorem lengthsAt3221 {n : ℕ} (hn : n.Perfect) (h3 : 3^4 ∣ n)
    (e5 : n.factorization 5 = 1) (e11 : n.factorization 11 = 4) (no7 : ¬7 ∣ n) :
    ¬ 5 ∣ n.factorization 3221 + 1 ∧ ¬ 7 ∣ n.factorization 3221 + 1 ∧
    ¬ 23 ∣ n.factorization 3221 + 1 ∧ ¬ 29 ∣ n.factorization 3221 + 1 := by
  have hp : Nat.Prime 3221 := by norm_num
  have h5 : 5 ∣ n := by
    simpa using ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hn.2.ne').mpr e5.ge
  have h11 := ((by decide : Nat.Prime 11).pow_dvd_iff_le_factorization hn.2.ne').mpr e11.ge
  have h11dvd : 11 ∣ n := (dvd_pow_self _ (by decide : 4 ≠ 0)).trans h11
  have facts := fiveSourceAtEleven hn e5 h11dvd (by rw [e11])
  have hm := hp.mem_primeFactors facts.1 hn.2.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    apply facts.2 3221 (Finset.mem_erase.mpr ⟨by decide, hm⟩)
    exact dvd_trans (by norm_num [Finset.sum_range_succ]) (block_dvd 3221 5 _ h)
  · intro h
    exact no7 (block_forces hn hm h (by norm_num [Finset.sum_range_succ]) (by decide))
  · intro h
    have d : 47 ∣ n := block_forces hn hm h (by norm_num [Finset.sum_range_succ]) (by decide)
    exact (by decide : ¬70 < 47) (gap hn h3 h5 h11 (by decide) d (by decide) (by decide) (by decide))
  · intro h
    have d : 59 ∣ n := block_forces hn hm h (by norm_num [Finset.sum_range_succ]) (by decide)
    exact (by decide : ¬70 < 59) (gap hn h3 h5 h11 (by decide) d (by decide) (by decide) (by decide))

end OddPerfectExponentFour

open OddPerfectExponentFour

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H3_R1_H2_R1_H2_R1.H4 := by
  intro n hn e3 e5 he lo no7
  have h3 := (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mpr e3.ge
  have h5 : 5 ∣ n := by
    simpa using ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hn.2.ne').mpr e5.ge
  have h11 := ((by decide : Nat.Prime 11).pow_dvd_iff_le_factorization hn.2.ne').mpr lo
  have h11' : 11 ∣ n := (dvd_pow_self _ (by decide : 4 ≠ 0)).trans h11
  obtain ⟨outsidePrimes, missing, equation⟩ := outside hn e3 e5 he lo
  refine ⟨outsidePrimes, missing, noSevenLengthAtEleven hn h3 h5 h11,
    noTwentyFiveLengthAtEleven hn e5 h11', elevenExponentCases hn h3 h5 h11' he lo no7, ?_⟩
  intro four
  exact ⟨(fiveSourceAtEleven hn e5 h11' (by rw [four])).1, equation four,
    lengthsAt3221 hn h3 e5 four no7⟩
