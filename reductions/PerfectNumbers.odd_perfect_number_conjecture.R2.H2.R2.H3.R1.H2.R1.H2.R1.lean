import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H3_R1_H2_R1

-- Credit: @poprip

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H3_R1_H2_R1_H2_R1
open ArithmeticFunction Finset OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2

lemma forcedEleven {n : ℕ} (hn : n.Perfect) (e3 : n.factorization 3 = 4) : 11 ∣ n := by
  have hn3 : 3 ∣ n := (dvd_pow_self 3 (by decide : 4 ≠ 0)).trans
    ((Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mpr e3.ge)
  have h := Finset.dvd_prod_of_mem
    (fun p => ∑ i ∈ range (n.factorization p + 1), p ^ i)
    (Nat.prime_three.mem_primeFactors hn3 hn.2.ne')
  rw [perfect_sigma_product n hn] at h
  rw [e3] at h
  exact (by decide : Nat.Coprime 11 2).dvd_of_dvd_mul_left
    (dvd_trans (by norm_num [Finset.sum_range_succ]) h)

lemma forcedSeven {n : ℕ} (hn : n.Perfect) (h11 : 11 ∣ n)
    (len : 3 ∣ n.factorization 11 + 1) : 7 ∣ n := by
  have hp : Nat.Prime 11 := by decide
  have hr : Nat.Prime 7 := by decide
  apply (perfect_prime_factor_criterion n 7 hn hr (by decide)).mpr
  refine ⟨11, hp.mem_primeFactors h11 hn.2.ne', by decide, ?_⟩
  have h : orderOf ((11 : ℕ) : ZMod 7) = 3 :=
    orderOf_eq_prime_pow (p := 3) (n := 0) (by decide) (by decide)
  rw [if_neg (by decide : ¬ 11 % 7 = 1), h]
  exact len

/-- At exponent four, either the abundancy bound or the forced prime seven
excludes these possibilities. -/
def H1 : Prop :=
  ∀ n : ℕ, n.Perfect → Odd n → 5 ∣ n → ¬ 7 ∣ n → n.factorization 3 = 4 →
    (2 ≤ n.factorization 5 ∨ 3 ∣ n.factorization 11 + 1) → False

/-- The remaining exponent-four case has special prime five and a constrained
component at eleven. -/
def H2 : Prop :=
  ∀ n q : ℕ, Nat.Perfect n → Odd n → 3 ∣ n → 5 ∣ n →
    q ∈ n.primeFactors → q % 4 = 1 → n.factorization q % 4 = 1 →
    (∀ p ∈ n.primeFactors, p ≠ q → Even (n.factorization p)) →
    Even (n.factorization 3) → 4 ≤ n.factorization 3 →
    (∀ p ∈ n.primeFactors, p ≠ 7 ∧
      ¬(if p % 7 = 1 then 7 ∣ n.factorization p + 1
        else orderOf (p : ZMod 7) ∣ n.factorization p + 1)) →
    ¬3 ∣ n.factorization 3 + 1 →
    (11 ∣ n → ¬13 ∣ n ∧ ¬17 ∣ n ∧ ¬19 ∣ n) →
    ¬(13 ∣ n ∧ 17 ∣ n ∧ 19 ∣ n) →
    n.factorization 3 = 4 → q = 5 → n.factorization 5 = 1 → 11 ∣ n →
    Even (n.factorization 11) → 4 ≤ n.factorization 11 →
    ¬ 3 ∣ n.factorization 11 + 1 →
    (let T := n.primeFactors \ {3, 5, 11}
     let V := ∏ p ∈ T, ∑ i ∈ range (n.factorization p + 1), p ^ i
     (∀ p ∈ T, 70 < p) ∧ (27 * 11^(n.factorization 11 - 2)) ∣ V ∧
     (¬ 7 ∣ n.factorization 11 + 1) ∧ (¬ 25 ∣ n.factorization 11 + 1) ∧
     (n.factorization 11 = 4 ∨ 10 ≤ n.factorization 11) ∧
     (n.factorization 11 = 4 →
       3221 ∣ n ∧ 3221 * V = 3267 * ∏ p ∈ T, p ^ n.factorization p ∧
       (¬ 5 ∣ n.factorization 3221 + 1) ∧ (¬ 7 ∣ n.factorization 3221 + 1) ∧
       (¬ 23 ∣ n.factorization 3221 + 1) ∧ (¬ 29 ∣ n.factorization 3221 + 1))) → False

def H3 : Prop :=
  ∀ n q : ℕ, Nat.Perfect n → Odd n → 3 ∣ n → 5 ∣ n →
    q ∈ n.primeFactors → q % 4 = 1 → n.factorization q % 4 = 1 →
    (∀ p ∈ n.primeFactors, p ≠ q → Even (n.factorization p)) →
    Even (n.factorization 3) → 4 ≤ n.factorization 3 →
    (∀ p ∈ n.primeFactors, p ≠ 7 ∧
      ¬(if p % 7 = 1 then 7 ∣ n.factorization p + 1
        else orderOf (p : ZMod 7) ∣ n.factorization p + 1)) →
    ¬3 ∣ n.factorization 3 + 1 →
    (11 ∣ n → ¬13 ∣ n ∧ ¬17 ∣ n ∧ ¬19 ∣ n) →
    ¬(13 ∣ n ∧ 17 ∣ n ∧ 19 ∣ n) → 6 ≤ n.factorization 3 → False

/-- The remaining primes exceed 70 and jointly supply three missing powers
of 3 and all but two powers of 11. At exponent four at 11 they also satisfy
an exact cofactor equation and four exclusions at the forced prime 3221. -/
def H4 : Prop :=
  ∀ n : ℕ, n.Perfect → n.factorization 3 = 4 → n.factorization 5 = 1 →
    Even (n.factorization 11) → 4 ≤ n.factorization 11 → ¬ 7 ∣ n →
    (let T := n.primeFactors \ {3, 5, 11}
     let V := ∏ p ∈ T, ∑ i ∈ range (n.factorization p + 1), p ^ i
     (∀ p ∈ T, 70 < p) ∧ (27 * 11^(n.factorization 11 - 2)) ∣ V ∧
     (¬ 7 ∣ n.factorization 11 + 1) ∧ (¬ 25 ∣ n.factorization 11 + 1) ∧
     (n.factorization 11 = 4 ∨ 10 ≤ n.factorization 11) ∧
     (n.factorization 11 = 4 →
       3221 ∣ n ∧ 3221 * V = 3267 * ∏ p ∈ T, p ^ n.factorization p ∧
       (¬ 5 ∣ n.factorization 3221 + 1) ∧ (¬ 7 ∣ n.factorization 3221 + 1) ∧
       (¬ 23 ∣ n.factorization 3221 + 1) ∧ (¬ 29 ∣ n.factorization 3221 + 1)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H3_R1_H2_R1.H2 := by
  intro closed low high refineFour n q hn ho h3 h5 hq hq4 heq regular even3 ge3 h7 nd3 hex hex'
  by_cases e3 : n.factorization 3 = 4
  · have no7 : ¬ 7 ∣ n := fun h =>
      (h7 7 ((by decide : Nat.Prime 7).mem_primeFactors h hn.2.ne')).1 rfl
    have e5 : n.factorization 5 = 1 := by
      have pos := (by decide : Nat.Prime 5).factorization_pos_of_dvd hn.2.ne' h5
      by_contra he
      exact closed n hn ho h5 no7 e3 (Or.inl (by omega))
    have q5 : q = 5 := by
      by_contra hq5
      have h := Nat.even_iff.mp
        (regular 5 ((by decide : Nat.Prime 5).mem_primeFactors h5 hn.2.ne') (fun h => hq5 h.symm))
      omega
    have h11 := forcedEleven hn e3
    have p11 : Nat.Prime 11 := by decide
    have he11 := regular 11 (p11.mem_primeFactors h11 hn.2.ne') (by omega)
    have nd11 : ¬3 ∣ n.factorization 11 + 1 :=
      fun h => closed n hn ho h5 no7 e3 (Or.inr h)
    have ge11 : 4 ≤ n.factorization 11 := by
      have pos := p11.factorization_pos_of_dvd hn.2.ne' h11
      have ne : n.factorization 11 ≠ 2 := fun h => nd11 (by rw [h])
      have h := Nat.even_iff.mp he11
      omega
    exact low n q hn ho h3 h5 hq hq4 heq regular even3 ge3 h7 nd3 hex hex'
      e3 q5 e5 h11 he11 ge11 nd11 (refineFour n hn e3 e5 he11 ge11 no7)
  · have ge6 : 6 ≤ n.factorization 3 := by
      have h := Nat.even_iff.mp even3
      omega
    exact high n q hn ho h3 h5 hq hq4 heq regular even3 ge3 h7 nd3 hex hex' ge6

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H3_R1_H2_R1_H2_R1
