import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R2
import Mathlib.FieldTheory.Finite.Basic

-- Credit: @poprip

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R2_H2_R1
open scoped BigOperators

/-- Prime-power divisors of the component length create exact multiplicative
orders for the prime factors of their geometric blocks. -/
def H1 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n →
    let p := n.minFac
    let e := n.factorization p
    19 ≤ p → 4 ≤ e → Even e → (∑ i ∈ Finset.range (e + 1), p ^ i) ∣ n →
    Nat.Coprime (e + 1) (p - 1) ∧
    (∑ t ∈ (e + 1).primeFactors, (e+1).factorization t) + 1 ≤ n.primeFactors.card ∧
    (∀ t a : ℕ, t.Prime → t ^ (a+1) ∣ e+1 →
      let B := ∑ i ∈ Finset.range t, (p ^ (t^a)) ^ i
      1 < B ∧ B ∣ n ∧
      ∀ r : ℕ, r.Prime → r ∣ B →
        p < r ∧ orderOf (p : ZMod r) = t ^ (a+1) ∧ 2 * t ^ (a+1) ∣ r - 1)

/-- The length has a single distinct prime divisor. -/
def H2 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n →
    let p := n.minFac
    let e := n.factorization p
    19 ≤ p → 4 ≤ e → Even e → (∑ i ∈ Finset.range (e + 1), p ^ i) ∣ n →
    (Nat.Coprime (e + 1) (p - 1) ∧
    (∑ t ∈ (e + 1).primeFactors, (e+1).factorization t) + 1 ≤ n.primeFactors.card ∧
    (∀ t a : ℕ, t.Prime → t ^ (a+1) ∣ e+1 →
      let B := ∑ i ∈ Finset.range t, (p ^ (t^a)) ^ i
      1 < B ∧ B ∣ n ∧
      ∀ r : ℕ, r.Prime → r ∣ B →
        p < r ∧ orderOf (p : ZMod r) = t ^ (a+1) ∧ 2 * t ^ (a+1) ∣ r - 1)) →
    (e + 1).primeFactors.card ≤ 1 → False

/-- The length has at least two distinct prime divisors. Their order
requirements force disjoint sets of primes in the support. -/
def H3 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n →
    let p := n.minFac
    let e := n.factorization p
    19 ≤ p → 4 ≤ e → Even e → (∑ i ∈ Finset.range (e + 1), p ^ i) ∣ n →
    (Nat.Coprime (e + 1) (p - 1) ∧
    (∑ t ∈ (e + 1).primeFactors, (e+1).factorization t) + 1 ≤ n.primeFactors.card ∧
    (∀ t a : ℕ, t.Prime → t ^ (a+1) ∣ e+1 →
      let B := ∑ i ∈ Finset.range t, (p ^ (t^a)) ^ i
      1 < B ∧ B ∣ n ∧
      ∀ r : ℕ, r.Prime → r ∣ B →
        p < r ∧ orderOf (p : ZMod r) = t ^ (a+1) ∧ 2 * t ^ (a+1) ∣ r - 1)) →
    2 ≤ (e + 1).primeFactors.card → False

theorem main : H1 → H2 → H3 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R2.H2 := by
  intro obtainInvariant single multiple n hn ho least exponent hp he even geom
  have invariant := obtainInvariant n hn ho hp he even geom
  by_cases h : (n.factorization n.minFac + 1).primeFactors.card ≤ 1
  · exact single n hn ho hp he even geom invariant h
  · exact multiple n hn ho hp he even geom invariant (by omega)

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R2_H2_R1
