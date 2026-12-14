import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H3_R1_H2_R1_H1_R1

-- Credit: @poprip
open ArithmeticFunction Finset OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2
open OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H3_R1_H2_R1_H1_R1

namespace OMA.Chain1361

set_option maxRecDepth 4096 in
lemma largeThree {n : ℕ} (hn : n.Perfect)
    (h3 : 3^6 ∣ n) (h5 : 5^1 ∣ n) (h13 : 13^2 ∣ n) (h61 : 61^2 ∣ n) (h97 : 97^1 ∣ n) : False := by
  have d1 := (by decide : Nat.Coprime (3^6) (5^1)).mul_dvd_of_dvd_of_dvd h3 h5
  have d2 := (by decide : Nat.Coprime (3^6 * 5^1) (13^2)).mul_dvd_of_dvd_of_dvd d1 h13
  have d3 := (by decide : Nat.Coprime (3^6 * 5^1 * 13^2) (61^2)).mul_dvd_of_dvd_of_dvd d2 h61
  have d4 := (by decide : Nat.Coprime (3^6 * 5^1 * 13^2 * 61^2) (97^1)).mul_dvd_of_dvd_of_dvd d3 h97
  have h := divisor_sum_le_two_mul hn d4
  rw [← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^6 * 5^1 * 13^2 * 61^2) (97^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^6 * 5^1 * 13^2) (61^2)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^6 * 5^1) (13^2)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^6) (5^1)),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 13),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 61),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 97)] at h
  norm_num [Finset.sum_range_succ] at h

set_option maxRecDepth 4096 in
lemma largeFive {n : ℕ} (hn : n.Perfect)
    (h3 : 3^2 ∣ n) (h5 : 5^3 ∣ n) (h13 : 13^2 ∣ n) (h61 : 61^2 ∣ n) (h97 : 97^1 ∣ n) : False := by
  have d1 := (by decide : Nat.Coprime (3^2) (5^3)).mul_dvd_of_dvd_of_dvd h3 h5
  have d2 := (by decide : Nat.Coprime (3^2 * 5^3) (13^2)).mul_dvd_of_dvd_of_dvd d1 h13
  have d3 := (by decide : Nat.Coprime (3^2 * 5^3 * 13^2) (61^2)).mul_dvd_of_dvd_of_dvd d2 h61
  have d4 := (by decide : Nat.Coprime (3^2 * 5^3 * 13^2 * 61^2) (97^1)).mul_dvd_of_dvd_of_dvd d3 h97
  have h := divisor_sum_le_two_mul hn d4
  rw [← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2 * 5^3 * 13^2 * 61^2) (97^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2 * 5^3 * 13^2) (61^2)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2 * 5^3) (13^2)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2) (5^3)),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 13),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 61),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 97)] at h
  norm_num [Finset.sum_range_succ] at h

/-- The factors at 5, 13 and 61 would each contribute a factor of three. -/
lemma threeSources {n : ℕ} (hn : n.Perfect) (h5 : 5 ∣ n) (h13 : 13 ∣ n) (h61 : 61 ∣ n)
    (e5 : n.factorization 5 = 1) (d13 : 3 ∣ n.factorization 13 + 1)
    (d61 : 3 ∣ n.factorization 61 + 1) : 3 ≤ n.factorization 3 := by
  let f (p : ℕ) := ∑ i ∈ range (n.factorization p + 1), p ^ i
  have sub : ({5, 13, 61} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact (by decide : Nat.Prime 5).mem_primeFactors h5 hn.2.ne'
    · exact (by decide : Nat.Prime 13).mem_primeFactors h13 hn.2.ne'
    · exact (by decide : Nat.Prime 61).mem_primeFactors h61 hn.2.ne'
  have a : 3 ∣ f 5 := by norm_num [f, e5, Finset.sum_range_succ]
  have b : 3 ∣ f 13 := dvd_trans (by norm_num [Finset.sum_range_succ]) (block_dvd 13 3 _ d13)
  have c : 3 ∣ f 61 := dvd_trans (by norm_num [Finset.sum_range_succ]) (block_dvd 61 3 _ d61)
  have h : 27 ∣ 2 * n := by
    rw [← perfect_sigma_product n hn]
    apply dvd_trans _ (prod_dvd_prod_of_subset _ _ f sub)
    rw [prod_insert (by decide), prod_insert (by decide), prod_singleton]
    exact mul_dvd_mul a (mul_dvd_mul b c)
  exact (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp
    ((by decide : Nat.Coprime 27 2).dvd_of_dvd_mul_left h)

end OMA.Chain1361
open OMA.Chain1361

private lemma lengthMin {e : ℕ} (h : 3 ∣ e + 1) : 2 ≤ e := by omega

private lemma belowSix {e : ℕ} (h : 3 ∣ e + 1) (ev : Even e) (lo : 3 ≤ e) (hi : ¬ 6 ≤ e) :
    False := by
  rw [Nat.even_iff] at ev
  omega

private lemma atLeastThree {e : ℕ} (h : 0 < e) (h1 : e ≠ 1) (h2 : e ≠ 2) :
    3 ≤ e := by omega

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H3_R1_H2_R1_H1_R1.H1 := by
  intro n hn h5 h13 even3 lo3 d3 d13 d61
  have p5 : Nat.Prime 5 := by decide
  have p13 : Nat.Prime 13 := by decide
  have p61 : Nat.Prime 61 := by decide
  have h61 : 61 ∣ n := component_factor hn p13 h13 d13
    (by norm_num [Finset.sum_range_succ]) (by decide)
  have h97 : 97 ∣ n := component_factor hn p61 h61 d61
    (by norm_num [Finset.sum_range_succ]) (by decide)
  have sq13 : 13^2 ∣ n := (p13.pow_dvd_iff_le_factorization hn.2.ne').mpr (lengthMin d13)
  have sq61 : 61^2 ∣ n := (p61.pow_dvd_iff_le_factorization hn.2.ne').mpr (lengthMin d61)
  by_cases high : 6 ≤ n.factorization 3
  · exact largeThree hn ((Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mpr high)
      (by simpa using h5) sq13 sq61 (by simpa using h97)
  have nine := (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mpr lo3
  have pos5 := p5.factorization_pos_of_dvd hn.2.ne' h5
  by_cases e5 : n.factorization 5 = 1
  · have := threeSources hn h5 h13 h61 e5 d13 d61
    exact belowSix d3 even3 this high
  by_cases two : n.factorization 5 = 2
  · have d5 : 3 ∣ n.factorization 5 + 1 := by rw [two]
    have h31 : 31 ∣ n := component_factor hn p5 h5 d5
      (by norm_num [Finset.sum_range_succ]) (by decide)
    exact exclude31 hn nine ((p5.pow_dvd_iff_le_factorization hn.2.ne').mpr two.ge)
      sq13 (by simpa using h31)
  exact largeFive hn nine ((p5.pow_dvd_iff_le_factorization hn.2.ne').mpr (atLeastThree pos5 e5 two))
    sq13 sq61 (by simpa using h97)
