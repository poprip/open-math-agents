import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R2

-- Credit: @poprip
namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R2_H1_R1
open ArithmeticFunction Finset

/-- Two restrictions on the separated divisor-sum equation.
The first excludes an entire progression of exponents above two.
The second forces a square cofactor except at exponent four. -/
def H1 : Prop :=
  ∀ e k : ℕ, let s := sigma 1 (3^e)
    0 < e → Even e → Odd k → sigma 1 s * sigma 1 k = 2 * 3^e * k →
    (3 ∣ e+1 → e = 2) ∧ (e ≠ 4 → IsSquare k)

/-- At exponent two the forced 13 has divisor sum 14. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → ¬ 3 ∣ m → ¬ 13 ∣ m → 7 ∣ m →
    7 * sigma 1 (m^2) ≠ 9 * m^2

/-- At exponent four the forced square 121 has divisor sum 133. -/
def H3 : Prop :=
  ∀ k : ℕ, Odd k → ¬ 3 ∣ k → ¬ 11 ∣ k → 133 ∣ k →
    133 * sigma 1 k ≠ 162 * k

/-- All higher exponents have a square cofactor and length prime to three. -/
def H4 : Prop :=
  ∀ e m : ℕ, let s := sigma 1 (3^e)
    6 ≤ e → Even e → ¬ 3 ∣ e+1 → Odd m → ¬ 3 ∣ m → s.Coprime m →
    2 ≤ s.primeFactors.card + m.primeFactors.card →
    sigma 1 s * sigma 1 (m^2) ≠ 2 * 3^e * m^2

theorem main : H1 → H2 → H3 → H4 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R2.H1 := by
  intro restrictions low exceptional high e k s hpos he hk hk3 hc hcard eqn
  obtain ⟨len, sq⟩ := restrictions e k hpos he hk eqn
  by_cases h4 : e = 4
  · have hs : s = 11^2 := by
      unfold s
      rw [h4, sigma_one_apply_prime_pow Nat.prime_three]
      norm_num [sum_range_succ]
    have h11 : ¬ 11 ∣ k := by
      rw [hs] at hc
      exact (by decide : Nat.Prime 11).coprime_iff_not_dvd.mp
        (hc.of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)))
    have hh : sigma 1 s = 133 := by
      rw [hs, sigma_one_apply_prime_pow (by decide : Nat.Prime 11)]
      norm_num [sum_range_succ]
    rw [hh, h4] at eqn
    have d : 133 ∣ k := (by decide : Nat.Coprime 133 162).dvd_of_dvd_mul_left
      ⟨sigma 1 k, eqn.symm⟩
    exact exceptional k hk hk3 h11 d eqn
  obtain ⟨m, hm⟩ := sq h4
  rw [← pow_two] at hm
  subst k
  have dm : m ∣ m^2 := dvd_pow_self m (by decide)
  have ho := hk.of_dvd_nat dm
  have h3 : ¬ 3 ∣ m := fun h => hk3 (h.trans dm)
  have hcm := hc.of_dvd_right dm
  by_cases h2 : e = 2
  · have hs : s = 13 := by
      unfold s
      rw [h2, sigma_one_apply_prime_pow Nat.prime_three]
      norm_num [sum_range_succ]
    rw [hs] at hcm eqn
    have h13 := (by decide : Nat.Prime 13).coprime_iff_not_dvd.mp hcm
    have hh : sigma 1 13 = 14 := by
      simpa [sum_range_succ] using sigma_one_apply_prime_pow (i := 1) (by decide : Nat.Prime 13)
    rw [hh, h2] at eqn
    have eq : 7 * sigma 1 (m^2) = 9 * m^2 := by linarith
    have d : 7 ∣ m^2 := (by decide : Nat.Coprime 7 9).dvd_of_dvd_mul_left
      ⟨sigma 1 (m^2), eq.symm⟩
    exact low m ho h3 h13 ((by decide : Nat.Prime 7).dvd_of_dvd_pow d) eq
  have ge : 6 ≤ e := by have := Nat.even_iff.mp he; omega
  rw [Nat.primeFactors_pow m (by decide : 2 ≠ 0)] at hcard
  exact high e m ge he (fun h => h2 (len h)) ho h3 hcm hcard eqn

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R2_H1_R1
