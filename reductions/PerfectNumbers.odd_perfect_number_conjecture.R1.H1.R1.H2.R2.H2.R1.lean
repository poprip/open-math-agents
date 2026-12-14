import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R2
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.FieldTheory.Finite.Basic

-- Credit: @poprip

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R2_H2_R1
open ArithmeticFunction

/-- At most one cubic block can avoid overlap with the cofactor, irrespective of the
length. Every other cubic block requires its own prime congruent to one mod three. -/
def H1 : Prop :=
  ∀ e k : ℕ, let s := sigma 1 (3 ^ e)
    Even e → Odd k → sigma 1 (s*k) = 2*3^e*k →
      (e+1).factorization 3 ≤
      (s.primeFactors.filter (fun r => r % 3 = 1 ∧ r ∣ k)).card + 1

/-- The length has at most one factor of three. -/
def H2 : Prop :=
  ∀ e k : ℕ, let s := sigma 1 (3 ^ e)
    0 < e → Even e → Odd k → (¬ 3 ∣ k) → (¬ s.Coprime k) →
    2 ≤ (s * k).primeFactors.card →
    (e+1).factorization 3 ≤ 1 →
    sigma 1 (s*k) ≠ 2*3^e*k

/-- At least two factors of three require a prime overlap with the cofactor, for the
blocks obtained by successively dividing the length by three. -/
def H3 : Prop :=
  ∀ e k : ℕ, let s := sigma 1 (3 ^ e)
    0 < e → Even e → Odd k → (¬ 3 ∣ k) → (¬ s.Coprime k) →
    2 ≤ (s * k).primeFactors.card →
    2 ≤ (e+1).factorization 3 → (e+1).factorization 3 ≤
      (s.primeFactors.filter (fun r => r % 3 = 1 ∧ r ∣ k)).card + 1 →
    sigma 1 (s*k) ≠ 2*3^e*k

theorem main : H1 → H2 → H3 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R2.H2 := by
  intro count low high e k s hpos he hk h3 hc hcard
  by_cases h : (e+1).factorization 3 ≤ 1
  · exact low e k hpos he hk h3 hc hcard h
  · intro equality
    exact high e k hpos he hk h3 hc hcard (by omega) (count e k he hk equality) equality

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R2_H2_R1
