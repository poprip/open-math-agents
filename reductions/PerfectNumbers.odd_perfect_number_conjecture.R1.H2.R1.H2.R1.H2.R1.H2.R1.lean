import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1

-- Credit: @poprip

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- Least prime five forces a prime factor at least 41, which rules out
seven or fewer prime factors by abundancy.
The component at the least prime has even exponent, and small factors of
geometric blocks constrain its length. -/
def H1 : Prop :=
  (∀ n : ℕ, Nat.Perfect n → Odd n → n.minFac = 5 →
    8 ≤ n.primeFactors.card ∧ (∃ p ∈ n.primeFactors, 41 ≤ p)) ∧
  (∀ n p : ℕ, Nat.Perfect n → Odd n → n.minFac = p → 5 ≤ p →
    Even (n.factorization p)) ∧
  (∀ n : ℕ, Nat.Perfect n → n.minFac = 5 →
    (3 ∣ n.factorization 5 + 1 → 31 ∣ n) ∧
    (5 ∣ n.factorization 5 + 1 → 71 ∣ n) ∧
    (7 ∣ n.factorization 5 + 1 → 19531 ∣ n)) ∧
  (∀ n p : ℕ, Nat.Perfect n → n.minFac = p → (p = 7 ∨ p = 13) →
    ¬ 3 ∣ n.factorization p + 1) ∧
  (∀ n : ℕ, Nat.Perfect n → n.minFac = 11 →
    (¬ 3 ∣ n.factorization 11 + 1) ∧ (¬ 5 ∣ n.factorization 11 + 1)) ∧
  (∀ n : ℕ, Nat.Perfect n → n.minFac = 17 → 3 ∣ n.factorization 17 + 1 → 307 ∣ n)

/-- Least prime five with the strengthened support bound. -/
def H2 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n → n.minFac = 5 → 8 ≤ n.primeFactors.card →
    (∃ p ∈ n.primeFactors, 41 ≤ p) →
    Even (n.factorization 5) →
    (3 ∣ n.factorization 5 + 1 → 31 ∣ n) →
    (5 ∣ n.factorization 5 + 1 → 71 ∣ n) →
    (7 ∣ n.factorization 5 + 1 → 19531 ∣ n) → False

/-- For least prime seven or thirteen, the length-three block is impossible. -/
def H3 : Prop :=
  ∀ n p : ℕ, Nat.Perfect n → Odd n → n.minFac = p → (p = 7 ∨ p = 13) →
    15 ≤ n.primeFactors.card → Even (n.factorization p) →
    (¬ 3 ∣ n.factorization p + 1) → False

/-- Least prime eleven or seventeen with their respective block constraints. -/
def H4 : Prop :=
  ∀ n p : ℕ, Nat.Perfect n → Odd n → n.minFac = p → (p = 11 ∨ p = 17) →
    15 ≤ n.primeFactors.card → Even (n.factorization p) →
    (p = 11 → (¬ 3 ∣ n.factorization 11 + 1) ∧ (¬ 5 ∣ n.factorization 11 + 1)) →
    (p = 17 → 3 ∣ n.factorization 17 + 1 → 307 ∣ n) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro restricted five sevenThirteen elevenSeventeen n hn ho _
  obtain ⟨hcard, parity, blocks5, blocks7or13, blocks11, blocks17⟩ := restricted
  refine ⟨?_, ?_⟩
  · intro hm
    obtain ⟨a, b, c⟩ := blocks5 n hn hm
    obtain ⟨hc, large⟩ := hcard n hn ho hm
    exact five n hn ho hm hc large (parity n 5 hn ho hm (by decide)) a b c
  · intro hc hm
    have mem : n.minFac = 7 ∨ n.minFac = 11 ∨ n.minFac = 13 ∨ n.minFac = 17 := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
    rcases mem with e | e | e | e
    · exact sevenThirteen n 7 hn ho e (Or.inl rfl) hc
        (parity n 7 hn ho e (by decide)) (blocks7or13 n 7 hn e (Or.inl rfl))
    · exact elevenSeventeen n 11 hn ho e (Or.inl rfl) hc
        (parity n 11 hn ho e (by decide)) (fun _ => blocks11 n hn e)
        (fun h => (by decide : (11 : ℕ) ≠ 17) h |>.elim)
    · exact sevenThirteen n 13 hn ho e (Or.inr rfl) hc
        (parity n 13 hn ho e (by decide)) (blocks7or13 n 13 hn e (Or.inr rfl))
    · exact elevenSeventeen n 17 hn ho e (Or.inr rfl) hc
        (parity n 17 hn ho e (by decide)) (fun h => (by decide : (17 : ℕ) ≠ 11) h |>.elim)
        (fun _ => blocks17 n hn e)

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
