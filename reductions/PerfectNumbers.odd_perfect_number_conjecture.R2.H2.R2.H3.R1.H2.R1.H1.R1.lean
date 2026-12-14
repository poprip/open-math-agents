import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H3_R1_H2_R1

/-!
When 15 divides N and the component at 3 forces 13, the two successive
length-three factors at 13 and 61 cannot both occur. The proof of H1 uses
the incoming factors of 3 together with three abundant divisors.
The surviving cases distinguish where the first length fails and constrain
the exponents at 3 and 5. All prime supports and cofactors are unbounded.
Credit: @poprip.
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H3_R1_H2_R1_H1_R1
open ArithmeticFunction Finset OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2

lemma block_dvd (p d l : ℕ) (hd : d ∣ l) :
    (∑ i ∈ range d, p^i) ∣ ∑ i ∈ range l, p^i := by
  obtain ⟨k, rfl⟩ := hd
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add]
    simp only [pow_add, ← mul_sum]
    exact dvd_add ih (dvd_mul_left _ _)

lemma component_factor {n p d r : ℕ} (hn : n.Perfect) (hp : p.Prime) (hpn : p ∣ n)
    (hd : d ∣ n.factorization p + 1) (hr : r ∣ ∑ i ∈ range d, p^i)
    (ho : Nat.Coprime r 2) : r ∣ n := by
  apply ho.dvd_of_dvd_mul_left
  rw [← perfect_sigma_product n hn]
  exact (hr.trans (block_dvd p d _ hd)).trans (dvd_prod_of_mem
    (fun t => ∑ i ∈ range (n.factorization t + 1), t^i) (hp.mem_primeFactors hpn hn.2.ne'))

lemma exclude31 {n : ℕ} (hn : n.Perfect)
    (h3 : 3^2 ∣ n) (h5 : 5^2 ∣ n) (h13 : 13^2 ∣ n) (h31 : 31^1 ∣ n) : False := by
  have d1 := (by decide : Nat.Coprime (3^2) (5^2)).mul_dvd_of_dvd_of_dvd h3 h5
  have d2 := (by decide : Nat.Coprime (3^2 * 5^2) (13^2)).mul_dvd_of_dvd_of_dvd d1 h13
  have d3 := (by decide : Nat.Coprime (3^2 * 5^2 * 13^2) (31^1)).mul_dvd_of_dvd_of_dvd d2 h31
  have h := divisor_sum_le_two_mul hn d3
  rw [← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2 * 5^2 * 13^2) (31^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2 * 5^2) (13^2)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2) (5^2)),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 13),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 31)] at h
  norm_num [Finset.sum_range_succ] at h

set_option maxRecDepth 4096 in
lemma exclude25 {n : ℕ} (hn : n.Perfect)
    (h3 : 3^6 ∣ n) (h5 : 5^2 ∣ n) (h13 : 13^1 ∣ n) : False := by
  have d1 := (by decide : Nat.Coprime (3^6) (5^2)).mul_dvd_of_dvd_of_dvd h3 h5
  have d2 := (by decide : Nat.Coprime (3^6 * 5^2) (13^1)).mul_dvd_of_dvd_of_dvd d1 h13
  have h := divisor_sum_le_two_mul hn d2
  rw [← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^6 * 5^2) (13^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^6) (5^2)),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 13)] at h
  norm_num [Finset.sum_range_succ] at h

/-- Both length-three factors occur. -/
def H1 : Prop :=
  ∀ n : ℕ, n.Perfect → 5 ∣ n → 13 ∣ n →
    Even (n.factorization 3) → 2 ≤ n.factorization 3 → 3 ∣ n.factorization 3 + 1 →
    3 ∣ n.factorization 13 + 1 → 3 ∣ n.factorization 61 + 1 → False

/-- The factor at 13 fails. -/
def H2 : Prop :=
  ∀ n q : ℕ, Nat.Perfect n → Odd n → 3 ∣ n → 5 ∣ n →
    q ∈ n.primeFactors → q % 4 = 1 → n.factorization q % 4 = 1 →
    (∀ p ∈ n.primeFactors, p ≠ q → Even (n.factorization p)) →
    Even (n.factorization 3) → 2 ≤ n.factorization 3 →
    (∀ p ∈ n.primeFactors, p ≠ 7 ∧
      ¬(if p % 7 = 1 then 7 ∣ n.factorization p + 1
        else orderOf (p : ZMod 7) ∣ n.factorization p + 1)) →
    3 ∣ n.factorization 3 + 1 → 13 ∣ n → ¬11 ∣ n →
    ¬5 ∣ n.factorization 3 + 1 → ¬5 ∣ n.factorization 5 + 1 →
    ¬(17 ∣ n ∧ 19 ∣ n) →
    (n.factorization 5 = 1 ∧ q = 5 ∨
      n.factorization 3 = 2 ∧ 6 ≤ n.factorization 5 ∧ ¬ 3 ∣ n.factorization 5 + 1) →
    Even (n.factorization 13) →
    4 ≤ n.factorization 13 → ¬ 3 ∣ n.factorization 13 + 1 → False

/-- The factor at 13 occurs, but the one at 61 fails. -/
def H3 : Prop :=
  ∀ n q : ℕ, Nat.Perfect n → Odd n → 3 ∣ n → 5 ∣ n →
    q ∈ n.primeFactors → q % 4 = 1 → n.factorization q % 4 = 1 →
    (∀ p ∈ n.primeFactors, p ≠ q → Even (n.factorization p)) →
    Even (n.factorization 3) → 2 ≤ n.factorization 3 →
    (∀ p ∈ n.primeFactors, p ≠ 7 ∧
      ¬(if p % 7 = 1 then 7 ∣ n.factorization p + 1
        else orderOf (p : ZMod 7) ∣ n.factorization p + 1)) →
    3 ∣ n.factorization 3 + 1 → 13 ∣ n → ¬11 ∣ n →
    ¬5 ∣ n.factorization 3 + 1 → ¬5 ∣ n.factorization 5 + 1 →
    ¬(17 ∣ n ∧ 19 ∣ n) →
    (n.factorization 5 = 1 ∧ q = 5 ∨
      n.factorization 3 = 2 ∧ 6 ≤ n.factorization 5 ∧ ¬ 3 ∣ n.factorization 5 + 1) →
    Even (n.factorization 13) →
    3 ∣ n.factorization 13 + 1 → 61 ∣ n → Even (n.factorization 61) →
    4 ≤ n.factorization 61 → ¬ 3 ∣ n.factorization 61 + 1 → False

theorem main : H1 → H2 → H3 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H3_R1_H2_R1.H1 := by
  intro closed first second n q hn ho h3 h5 hq hq4 heq regular even3 lo3 h7 d3 h13 no11 nd3 nd5 extra
  have p5 : Nat.Prime 5 := by decide
  have p13 : Nat.Prime 13 := by decide
  have p61 : Nat.Prime 61 := by decide
  have lo5 := p5.factorization_pos_of_dvd hn.2.ne' h5
  have lo13 := p13.factorization_pos_of_dvd hn.2.ne' h13
  have nine := (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mpr lo3
  have even13 : Even (n.factorization 13) := by
    by_contra he
    have d : 2 ∣ n.factorization 13 + 1 := by rw [Nat.even_iff] at he; omega
    have seven : 7 ∣ n := component_factor hn p13 h13 d
      (by norm_num [Finset.sum_range_succ]) (by decide)
    exact (h7 7 ((by decide : Nat.Prime 7).mem_primeFactors seven hn.2.ne')).1 rfl
  have sq13 : 13^2 ∣ n := by
    apply (p13.pow_dvd_iff_le_factorization hn.2.ne').mpr
    rw [Nat.even_iff] at even13
    omega
  have no31 (h : 2 ≤ n.factorization 5) (d : 31 ∣ n) : False :=
    exclude31 hn nine ((p5.pow_dvd_iff_le_factorization hn.2.ne').mpr h) sq13 (by simpa)
  have shape : n.factorization 5 = 1 ∧ q = 5 ∨
      n.factorization 3 = 2 ∧ 6 ≤ n.factorization 5 ∧ ¬ 3 ∣ n.factorization 5 + 1 := by
    by_cases h : n.factorization 5 = 1
    · refine Or.inl ⟨h, ?_⟩
      by_contra hq5
      have he := regular 5 (p5.mem_primeFactors h5 hn.2.ne') (Ne.symm hq5)
      rw [Nat.even_iff] at he
      omega
    have ge : 2 ≤ n.factorization 5 := by omega
    have nd : ¬ 3 ∣ n.factorization 5 + 1 := fun d =>
      no31 ge (component_factor hn p5 h5 d (by norm_num [Finset.sum_range_succ]) (by decide))
    have small : n.factorization 3 = 2 := by
      by_contra ne
      have e := Nat.even_iff.mp even3
      exact exclude25 hn ((Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega))
        ((p5.pow_dvd_iff_le_factorization hn.2.ne').mpr ge) (by simpa)
    refine Or.inr ⟨small, ?_, nd⟩
    by_cases eq : 5 = q
    · subst q
      omega
    · have he := Nat.even_iff.mp (regular 5 (p5.mem_primeFactors h5 hn.2.ne') eq)
      have ne2 : n.factorization 5 ≠ 2 := fun h2 => nd (by rw [h2])
      have ne4 : n.factorization 5 ≠ 4 := fun h4 => nd5 (by rw [h4])
      omega
  by_cases d13 : 3 ∣ n.factorization 13 + 1
  · have h61 : 61 ∣ n := component_factor hn p13 h13 d13
      (by norm_num [Finset.sum_range_succ]) (by decide)
    by_cases d61 : 3 ∣ n.factorization 61 + 1
    · exact closed n hn h5 h13 even3 lo3 d3 d13 d61
    have even61 : Even (n.factorization 61) := by
      by_cases eq : 61 = q
      · subst q
        have d : 2 ∣ n.factorization 61 + 1 := by omega
        exact (no31 (by omega) (component_factor hn p61 h61 d
          (by norm_num [Finset.sum_range_succ]) (by decide))).elim
      exact regular 61 (p61.mem_primeFactors h61 hn.2.ne') eq
    refine second n q hn ho h3 h5 hq hq4 heq regular even3 lo3 h7 d3 h13 no11 nd3 nd5 extra
      shape even13 d13 h61 even61 ?_ d61
    have := p61.factorization_pos_of_dvd hn.2.ne' h61
    rw [Nat.even_iff] at even61
    omega
  · refine first n q hn ho h3 h5 hq hq4 heq regular even3 lo3 h7 d3 h13 no11 nd3 nd5 extra
      shape even13 ?_ d13
    rw [Nat.even_iff] at even13
    omega

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H3_R1_H2_R1_H1_R1
