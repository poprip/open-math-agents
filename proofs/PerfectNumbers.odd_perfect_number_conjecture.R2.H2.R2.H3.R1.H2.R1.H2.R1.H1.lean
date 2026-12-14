import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H3_R1_H2_R1_H2_R1

-- Credit: @poprip
open ArithmeticFunction Finset OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2
open OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H3_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hn ho h5 no7 e3 cases
  have eleven := forcedEleven hn e3
  rcases cases with ge5 | len
  · have d3 := (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mpr e3.ge
    have d5 := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hn.2.ne').mpr ge5
    have d11 : 11^2 ∣ n :=
      three_mod_four_prime_square_dvd n 11 hn ho (by decide) (by decide) eleven
    have d35 := (by decide : Nat.Coprime (3^4) (5^2)).mul_dvd_of_dvd_of_dvd d3 d5
    have d := (by decide : Nat.Coprime (3^4 * 5^2) (11^2)).mul_dvd_of_dvd_of_dvd d35 d11
    have h := divisor_sum_le_two_mul hn d
    rw [← sigma_one_apply,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^4 * 5^2) (11^2)),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^4) (5^2)),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 11)] at h
    norm_num [Finset.sum_range_succ] at h
  · exact no7 (forcedSeven hn eleven len)
