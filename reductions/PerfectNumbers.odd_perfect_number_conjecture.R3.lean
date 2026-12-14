import FormalConjectures.Wikipedia.PerfectNumbers
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Global necessary conditions for odd perfect numbers.
The order equations count every incoming valuation, including valuations at
primes outside the support. Each coprime split has an integer constraint on
the transfer in both directions. The tail estimates hold uniformly in the
exponents and number of primes. The last hypothesis is the open exclusion.
Credit: @poprip.
-/
namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R3
open ArithmeticFunction Finset

private theorem positive_excess {a : ℕ} (ha : 1 < a) : a < sigma 1 a := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have h1 : 1 ∈ a.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr ha
  have hp := single_le_sum (f := fun d : ℕ => d) (fun d _ => Nat.zero_le d) h1
  omega

/-- An exact balance at every odd prime, by lifting the exponent. -/
def H1 : Prop :=
  ∀ n : ℕ, n.Perfect → ∀ r : ℕ, r.Prime → Odd r →
    n.factorization r = ∑ p ∈ n.primeFactors,
      let L := n.factorization p + 1
      let d := orderOf (p : ZMod r)
      if d ∣ L then (p^d - 1).factorization r + (L / d).factorization r -
        (p-1).factorization r else 0

/-- Exact transfers, size by support, and a deficit bound for recursive coprime splits.
For each prime, discard the largest contribution to its exponent. The remaining
logarithmic weight bounds every shared divisor-sum gcd from above on the log scale.
One split attains at least a quarter of that weight.
The final block is prime exactly when the current deficit divides the divisor sum. -/
def H2 : Prop :=
  (∀ n : ℕ, n.Perfect → Odd n →
    let e := fun p r : ℕ => (sigma 1 (p ^ n.factorization p)).factorization r
    ∃ f : ℕ → ℕ, (∀ r ∈ n.primeFactors, f r ∈ n.primeFactors) ∧
      (∀ r ∈ n.primeFactors, ∀ p ∈ n.primeFactors, e p r ≤ e (f r) r) ∧
      let F := ∑ r ∈ n.primeFactors, ((n.factorization r : ℝ) - e (f r) r) * Real.log r
      (∀ a b : ℕ, a.Coprime b → a*b = n →
        Real.log (Nat.gcd (sigma 1 a) (sigma 1 b)) ≤ F) ∧
      ∃ a b : ℕ, a.Coprime b ∧ a*b = n ∧
        F ≤ 4 * Real.log (Nat.gcd (sigma 1 a) (sigma 1 b))) ∧
  (∀ a b : ℕ, 1 < a → 1 < b → a.Coprime b → Odd (a*b) → Nat.Perfect (a*b) →
    Odd (sigma 1 a) →
    let A := Nat.gcd (sigma 1 a) b
    let B := Nat.gcd (sigma 1 b) a
    1 < B ∧ B + 2 ≤ A ∧ A < 2 * B ∧
      sigma 1 a * B = a * A ∧ sigma 1 b * A = 2 * b * B) ∧
  (∀ n : ℕ, Odd n → Nat.Perfect n → n ≤ (8*(n.primeFactors.card+1))^(2^(2*n.primeFactors.card))) ∧
  (∀ a b : ℕ, 1 < a → a.Coprime b → Odd (a*b) → Nat.Perfect (a*b) →
    let K : ℕ := (8*(b.primeFactors.card+1))^(2^(2*b.primeFactors.card))
    1 < 2*(K:ℚ)*(∑ p ∈ a.primeFactors, 1/(p:ℚ)) ∧
    (1 < b → ((2*b - sigma 1 b) ∣ sigma 1 b ↔ a.Prime)) ∧
    ∀ u v : ℕ, b = u*v → u.Coprime v →
      b + K * (sigma 1 u * (sigma 1 v - v)) ≤ K * (v * (2*u - sigma 1 u)))

/-- Uniform decay of the squared component costs and the normalized deficit. -/
def H3 : Prop :=
  ∀ a P : ℕ, 1 < a → 3 ≤ P → (∀ p ∈ a.primeFactors, P ≤ p) →
    (∑ p ∈ a.primeFactors,
      ((sigma 1 (p^a.factorization p) : ℚ) / (p : ℚ)^a.factorization p - 1)^2) ≤
        1/((P : ℚ)-2) ∧
    (1 - (a : ℚ) / (sigma 1 a : ℚ))^2 ≤ (a.primeFactors.card : ℚ) / ((P : ℚ)-1) ∧
    (1 - (a : ℚ) / (sigma 1 a : ℚ)) * (P : ℚ) < (a.primeFactors.card : ℚ) ∧
    ∀ T : ℕ, P ≤ T → 1 - (a : ℚ) / (sigma 1 a : ℚ) <
      (((range T).filter Nat.Prime).card : ℚ) / P + (a.primeFactors.card : ℚ) / T

/-- Rule out odd supports with all order balances and all cut constraints.
A deficit bounded below by a positive constant forces more than any
fixed multiple of the cutoff in distinct primes for large cutoffs. -/
def H4 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ¬ 4 ∣ sigma 1 n →
    (∀ r : ℕ, r.Prime → Odd r →
      n.factorization r = ∑ p ∈ n.primeFactors,
        let L := n.factorization p + 1
        let d := orderOf (p : ZMod r)
        if d ∣ L then (p^d - 1).factorization r + (L / d).factorization r -
          (p-1).factorization r else 0) →
    (let e := fun p r : ℕ => (sigma 1 (p ^ n.factorization p)).factorization r
    ∃ f : ℕ → ℕ, (∀ r ∈ n.primeFactors, f r ∈ n.primeFactors) ∧
      (∀ r ∈ n.primeFactors, ∀ p ∈ n.primeFactors, e p r ≤ e (f r) r) ∧
      let F := ∑ r ∈ n.primeFactors, ((n.factorization r : ℝ) - e (f r) r) * Real.log r
      (∀ a b : ℕ, a.Coprime b → a*b = n →
        Real.log (Nat.gcd (sigma 1 a) (sigma 1 b)) ≤ F) ∧
      ∃ a b : ℕ, a.Coprime b ∧ a*b = n ∧
        F ≤ 4 * Real.log (Nat.gcd (sigma 1 a) (sigma 1 b))) →
    n ≤ (8*(n.primeFactors.card+1))^(2^(2*n.primeFactors.card)) →
    (∀ a b : ℕ, n = a*b → 1 < a → a.Coprime b →
    let K : ℕ := (8*(b.primeFactors.card+1))^(2^(2*b.primeFactors.card))
    1 < 2*(K:ℚ)*(∑ p ∈ a.primeFactors, 1/(p:ℚ)) ∧
    (1 < b → ((2*b - sigma 1 b) ∣ sigma 1 b ↔ a.Prime)) ∧
    ∀ u v : ℕ, b = u*v → u.Coprime v →
      b + K * (sigma 1 u * (sigma 1 v - v)) ≤ K * (v * (2*u - sigma 1 u))) →
    (∀ a b P : ℕ, n = a*b → 1 < a → 0 < b → a.Coprime b →
      3 ≤ P → (∀ p ∈ a.primeFactors, P ≤ p) →
      let A := Nat.gcd (sigma 1 a) b
      let B := Nat.gcd (sigma 1 b) a
      let gap := 1 - (sigma 1 b : ℚ) / (2 * (b : ℚ))
      0 < gap ∧ gap * P < a.primeFactors.card ∧
      gap^2 ≤ (a.primeFactors.card : ℚ) / ((P : ℚ)-1) ∧
      (∑ p ∈ a.primeFactors,
        ((sigma 1 (p^a.factorization p) : ℚ) / (p : ℚ)^a.factorization p - 1)^2)
        ≤ 1/((P : ℚ)-2) ∧
      (∀ T : ℕ, P ≤ T → gap < (((range T).filter Nat.Prime).card : ℚ) / P +
        (a.primeFactors.card : ℚ) / T) ∧
      (1 < b → Odd (sigma 1 a) → 1 < B ∧ B+2 ≤ A ∧ A < 2*B ∧
        (A-B) * P < A * a.primeFactors.card)) → False

theorem main : H1 → H2 → H3 → H4 → type_of% @PerfectNumbers.odd_perfect_number_conjecture := by
  intro balance cut tail exclude n hn
  by_contra heven
  have ho := Nat.not_even_iff_odd.mp heven
  have hs : sigma 1 n = 2*n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
  have gt : 1 < n := by
    have := hn.2
    by_contra h
    have h1 : n = 1 := by omega
    rw [h1] at hs
    norm_num at hs
  have h4 : ¬ 4 ∣ sigma 1 n := by
    rw [hs]
    have := Nat.odd_iff.mp ho
    omega
  obtain ⟨shared, cut, size, recurse⟩ := cut
  apply exclude n gt ho h4 (balance n hn) (shared n hn ho) (size n ho hn)
  · intro a b hab ha hc
    subst n
    exact recurse a b ha hc ho hn
  intro a b P hab ha hb hc hP hmin A B gap
  subst n
  have ab := hs
  rw [isMultiplicative_sigma.map_mul_of_coprime hc] at ab
  have sa := positive_excess ha
  have apos : 0 < (a : ℚ) := by exact_mod_cast (show 0 < a by omega)
  have bpos : 0 < (b : ℚ) := by exact_mod_cast (show 0 < b by omega)
  have hsa : (a : ℚ) < (sigma 1 a : ℚ) := by exact_mod_cast sa
  have spos := apos.trans hsa
  have hgap : gap = 1 - (a : ℚ)/(sigma 1 a : ℚ) := by
    have abQ : (sigma 1 a : ℚ) * (sigma 1 b : ℚ) = 2*((a : ℚ)*b) := by exact_mod_cast ab
    dsimp only [gap]
    congr 1
    rw [div_eq_div_iff (by positivity) spos.ne']
    linarith
  obtain ⟨energy, square, linear, splitBound⟩ := tail a P ha hP hmin
  rw [hgap]
  refine ⟨sub_pos.mpr ((div_lt_one spos).mpr hsa), linear, square, energy, splitBound, ?_⟩
  intro hbig odd
  obtain ⟨blo, dist, ahi, pair, _⟩ := cut a b ha hbig hc ho hn odd
  change B + 2 ≤ A at dist
  change sigma 1 a * B = a * A at pair
  have pa : 0 < (A : ℚ) := by exact_mod_cast (show 0 < A by omega)
  have rep : (a : ℚ) / (sigma 1 a : ℚ) = (B : ℚ) / A := by
    rw [div_eq_div_iff spos.ne' pa.ne', mul_comm (B : ℚ)]
    exact_mod_cast pair.symm
  rw [rep] at linear
  have gapBound : ((A : ℚ) - B) * P < A * (a.primeFactors.card : ℚ) := by
    field_simp at linear
    linarith
  refine ⟨blo, dist, ahi, ?_⟩
  rw [← Nat.cast_sub (show B ≤ A by omega)] at gapBound
  exact_mod_cast gapBound

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R3
