import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H3_R1
open ArithmeticFunction Finset

lemma sigmaThreeSucc (e : ℕ) :
    sigma 1 (3 ^ (e + 1)) = 3 * sigma 1 (3 ^ e) + 1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_three, sigma_one_apply_prime_pow Nat.prime_three,
    sum_range_succ', mul_sum]
  simp [pow_succ']

lemma sigmaThreeNotDVD (e : ℕ) : ¬ 3 ∣ sigma 1 (3 ^ e) := by
  cases e with
  | zero => norm_num
  | succ e => rw [sigmaThreeSucc]; omega

lemma sigmaThreeEvenLength (a : ℕ) : Odd (sigma 1 (3 ^ (2*a))) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show 2 * (a+1) = (2*a+1)+1 by omega, sigmaThreeSucc, sigmaThreeSucc]
    rw [Nat.odd_iff] at ih ⊢
    omega

lemma sigmaThreeNoFive (a : ℕ) : ¬ 5 ∣ sigma 1 (3 ^ (2*a)) := by
  suffices h : sigma 1 (3 ^ (2*a)) % 5 = 1 ∨ sigma 1 (3 ^ (2*a)) % 5 = 3 by omega
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show 2*(a+1) = (2*a+1)+1 by omega, sigmaThreeSucc, sigmaThreeSucc]
    omega

lemma reconstruct (a k : ℕ) (hk : Odd k) (nk : ¬ 3 ∣ k)
    (heq : sigma 1 (sigma 1 (3 ^ (2*a)) * k) = (2 * 3^(2*a)) * k) :
    let n := 3^(2*a) * (sigma 1 (3^(2*a)) * k)
    Nat.Perfect n ∧ Odd n ∧ n.factorization 3 = 2*a ∧ (5 ∣ n ↔ 5 ∣ k) := by
  let s := sigma 1 (3^(2*a))
  have hs : Odd s := sigmaThreeEvenLength a
  have hn3 : ¬ 3 ∣ s*k :=
    fun d => (Nat.prime_three.dvd_mul.mp d).elim (sigmaThreeNotDVD (2*a)) nk
  have hcp : (3^(2*a)).Coprime (s*k) := (Nat.prime_three.coprime_iff_not_dvd.mpr hn3).pow_left _
  have hodd : Odd (3^(2*a) * (s*k)) := (show Odd (3 : ℕ) by decide).pow.mul (hs.mul hk)
  have hp : 0 < 3^(2*a) * (s*k) := Nat.pos_of_ne_zero (fun h => by rw [h] at hodd; norm_num at hodd)
  have hperf : Nat.Perfect (3^(2*a) * (s*k)) := by
    refine (Nat.perfect_iff_sum_divisors_eq_two_mul hp).mpr ?_
    rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime hcp]
    change s * sigma 1 (s*k) = _
    rw [heq]
    ring
  refine ⟨hperf, hodd, ?_, ?_⟩
  · rw [Nat.factorization_mul (by positivity) (fun h => by have hh := hs.mul hk; rw [h] at hh; norm_num at hh),
      Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_three,
      Nat.factorization_eq_zero_of_not_dvd hn3, add_zero]
  · have p5 : Nat.Prime 5 := by decide
    have ndpow : ¬ 5 ∣ 3^(2*a) :=
      fun h => (by decide : ¬ 5 ∣ 3) (p5.dvd_of_dvd_pow h)
    constructor
    · intro h
      exact (p5.dvd_mul.mp ((p5.dvd_mul.mp h).resolve_left ndpow)).resolve_left (sigmaThreeNoFive a)
    · intro h
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h s) _

/-- The factor 121 forced by length five restricts both cases at 5. -/
def H1 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n → Even (n.factorization 3) →
    6 ≤ n.factorization 3 → 5 ∣ n.factorization 3 + 1 →
    11^2 ∣ n ∧ Even (n.factorization 11) ∧
    (¬ 5 ∣ n → ¬ 5 ∣ n.factorization 11 + 1) ∧
    (5 ∣ n → ¬ 25 ∣ n ∧ ¬ 3 ∣ n.factorization 3 + 1 ∧
      (n.factorization 11 = 4 ∨ 10 ≤ n.factorization 11) ∧
      (n.factorization 3 = 24 ∨ 64 ≤ n.factorization 3))

/-- The length at 3 is a multiple of five and the number avoids 5. -/
def H2 : Prop :=
  ∀ a k : ℕ, 3 ≤ a → Odd k → (¬ 3 ∣ k) → 5 ∣ 2*a+1 → (¬ 5 ∣ k) →
    let s := sigma 1 (3^(2*a))
    let n := 3^(2*a) * (s*k)
    11^2 ∣ n → Even (n.factorization 11) → (¬ 5 ∣ n.factorization 11 + 1) →
    sigma 1 (s*k) ≠ (2*3^(2*a))*k

/-- The length at 3 is a multiple of five and 5 occurs exactly once. -/
def H3 : Prop :=
  ∀ a k : ℕ, 3 ≤ a → Odd k → (¬ 3 ∣ k) → 5 ∣ 2*a+1 → 5 ∣ k →
    (¬ 25 ∣ k) → (¬ 3 ∣ 2*a+1) → (a = 12 ∨ 32 ≤ a) →
    let s := sigma 1 (3^(2*a))
    let n := 3^(2*a) * (s*k)
    Even (n.factorization 11) →
    (n.factorization 11 = 4 ∨ 10 ≤ n.factorization 11) →
    sigma 1 (s*k) ≠ (2*3^(2*a))*k

/-- The length at 3 is prime to five. -/
def H4 : Prop :=
  ∀ a k : ℕ, 3 ≤ a → Odd k → (¬ 3 ∣ k) → (¬ 5 ∣ 2*a+1) →
    sigma 1 (sigma 1 (3^(2*a))*k) ≠ (2*3^(2*a))*k

theorem main : H1 → H2 → H3 → H4 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2.H3 := by
  intro restrictions absent present other a k ha hk nk heq
  by_cases hL : 5 ∣ 2*a+1
  · obtain ⟨hn, ho, e3, five⟩ := reconstruct a k hk nk heq
    have even3 : Even ((3^(2*a) * (sigma 1 (3^(2*a))*k)).factorization 3) := by
      rw [e3]
      exact ⟨a, by omega⟩
    obtain ⟨d11, ev11, noFive, hasFive⟩ := restrictions _ hn ho even3 (by rw [e3]; omega)
      (by rw [e3]; exact hL)
    by_cases h5 : 5 ∣ k
    · obtain ⟨n25, n3, shape11, shape3⟩ := hasFive (five.mpr h5)
      have nk25 : ¬ 25 ∣ k := fun h =>
        n25 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _)
      have nl3 : ¬ 3 ∣ 2*a+1 := by rw [e3] at n3; exact n3
      have asplit : a = 12 ∨ 32 ≤ a := by rw [e3] at shape3; omega
      exact present a k ha hk nk hL h5 nk25 nl3 asplit ev11 shape11 heq
    · exact absent a k ha hk nk hL h5 d11 ev11 (noFive fun h => h5 (five.mp h)) heq
  · exact other a k ha hk nk hL heq

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H3_R1
