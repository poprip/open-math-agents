import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1

-- Credit: @poprip

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R1

/-- The square-part components that are minus one modulo three determine the
special exponent modulo three. -/
def H1 : Prop :=
  ∀ q α m : ℕ, q.Prime → q % 3 = 1 → α % 3 ≠ 2 →
    ¬ q ∣ m → ¬ 3 ∣ m → Nat.Perfect (q ^ α * m ^ 2) →
    ((m.primeFactors.filter (fun p => p % 3 = 1 ∧ m.factorization p % 3 = 2)).card % 2 = 0 ↔ α % 3 = 1)

/-- The special exponent is zero modulo three, so the set of regular
components that contribute minus one modulo three has odd cardinality. -/
def H2 : Prop :=
  ∀ n q α m : ℕ, Nat.Perfect n → q.Prime → q % 12 = 1 → α % 4 = 1 → α % 3 ≠ 2 →
    ¬ q ∣ m → Odd m → ¬ 3 ∣ m → n = q ^ α * m ^ 2 → n % 12 = 1 →
    (∀ p ∈ n.primeFactors,
      (p % 3 = 2 → Even (n.factorization p)) ∧
      (p % 3 = 1 → ¬ 3 ∣ n.factorization p + 1)) →
    α % 3 = 0 → (m.primeFactors.filter (fun p => p % 3 = 1 ∧ m.factorization p % 3 = 2)).card % 2 = 1 → False

/-- The special exponent is one modulo three, so the same set has even
cardinality. -/
def H3 : Prop :=
  ∀ n q α m : ℕ, Nat.Perfect n → q.Prime → q % 12 = 1 → α % 4 = 1 → α % 3 ≠ 2 →
    ¬ q ∣ m → Odd m → ¬ 3 ∣ m → n = q ^ α * m ^ 2 → n % 12 = 1 →
    (∀ p ∈ n.primeFactors,
      (p % 3 = 2 → Even (n.factorization p)) ∧
      (p % 3 = 1 → ¬ 3 ∣ n.factorization p + 1)) →
    α % 3 = 1 → (m.primeFactors.filter (fun p => p % 3 = 1 ∧ m.factorization p % 3 = 2)).card % 2 = 0 → False

theorem main : H1 → H2 → H3 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1.H2 := by
  intro signature zeroCase oneCase n q α m hn hp hq he hα hqm odd hm form residue restrictions
  have perfect : Nat.Perfect (q ^ α * m ^ 2) := form ▸ hn
  have parity := signature q α m hp (by omega) hα hqm hm perfect
  by_cases caseOne : α % 3 = 1
  · exact oneCase n q α m hn hp hq he hα hqm odd hm form residue restrictions caseOne
      (parity.mpr caseOne)
  · apply zeroCase n q α m hn hp hq he hα hqm odd hm form residue restrictions (by omega)
    have failure := fun h => caseOne (parity.mp h)
    omega

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R1
