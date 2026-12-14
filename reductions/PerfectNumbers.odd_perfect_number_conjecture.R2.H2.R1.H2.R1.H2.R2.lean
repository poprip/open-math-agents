import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Credit: @poprip
/-!
Recover the entire Euler component from the square. For a fixed odd m
the last step has no free choice of a prime or an exponent. It must
exclude the arithmetic identities under the two families of inequalities.
-/
namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R1_H2_R1_H2_R2
open ArithmeticFunction Finset

/-- Cancel the index of the square and recover the base by integer division. -/
def H1 : Prop :=
  ∀ p a m : ℕ, p.Prime → p%4 = 1 → a%4 = 1 → Odd m → ¬ p ∣ m →
  Nat.Perfect (p^a*m^2) →
  let g := Nat.gcd (sigma 1 (m^2)) (m^2)
  let A := sigma 1 (m^2) / g
  let B := m^2 / g
  let q := (2*B-1)/(2*B-A)
  let e := A.factorization q
  A = p^a ∧ sigma 1 A = 2*B ∧ q = p ∧ e = a

/-- Cap the contributions to each prime at its exponent in D. The last two
bounds control any odd divisor using constants independent of the exponents. -/
def H2 : Prop :=
  ∀ n : ℕ, n.Perfect →
  let S := n.primeFactors
  let L := fun p => n.factorization p + 1
  let G := fun p j : ℕ => ∑ i ∈ range j, p^i
  (∀ D : ℕ, Odd D →
    let R := S ∩ D.primeFactors
    let M := fun T : Finset ℕ => ∏ p ∈ T, Nat.gcd (G p (L p)) D
    let C := fun p => L p * ∏ r ∈ D.primeFactors, r^((G p (r-1)).factorization r)
    M S ∣ n ∧ M S ∣ D^(S.card-1) ∧ M R ∣ D^(R.card-1) ∧ (M S)^2 ≤ 2*n*M R ∧
    (D ∣ n → D^2 ≤ 2*n*(∏ p ∈ D.primeFactors, C p) ∧ D ∣ ∏ p ∈ S, C p))

/-- Count distinct ratios at a single power. Count the large receivers
across a group, bound the sum of squares after removing each column maximum,
and bound the gcd for every coprime split. -/
def H3 : Prop :=
  ∀ n : ℕ, n.Perfect → Odd n →
  let S := n.primeFactors
  let L := fun p => n.factorization p + 1
  let G := fun p j : ℕ => ∑ i ∈ range j, p^i
  (∀ T : Finset ℕ, T ⊆ S → ∀ d : ℕ, 0 < d → (∀ p ∈ T, d ∣ L p) →
    (∀ r b : ℕ, r.Prime → Odd r → 0 < b → (∀ p ∈ T, r^b ∣ G p (L p)) →
      (∀ p ∈ T, (p^(L p/d))^2 < r^b) → T.card*(T.card+1)+1 ≤ d) ∧
    ∀ k : ℕ, 2*d + (k/2)*(k/2+1) + (k-k/2)*(k-k/2+1) < 2*(k+1)^2 →
    (d.Prime → Odd d → T.card +
      (∑ p ∈ T, ((G p d).primeFactors.filter (fun r => r ≠ d ∧ p^k < r)).card)
        ≤ S.card + n.factorization d) ∧
    (T.Nonempty →
      let w := fun p r : ℕ => ((G p (L p)).factorization r : ℝ) * Real.log r
      ∃ f : ℕ → ℕ, (∀ r ∈ S, f r ∈ T) ∧ (∀ r ∈ S, ∀ p ∈ T, w p r ≤ w (f r) r) ∧
        ∑ r ∈ S, ((∑ p ∈ T, (w p r)^2) - (w (f r) r)^2) ≤
          ∑ p ∈ T, ((L p/d*k : ℕ) : ℝ) * Real.log p * Real.log (G p (L p))) ∧
    ((∀ p ∈ T, Odd (L p)) → ∀ a b : ℕ, a.Coprime b → a*b=n →
      Nat.gcd (sigma 1 a) (sigma 1 b) ∣
        (∏ p ∈ S \ T, G p (L p)) * ∏ p ∈ T,
          let g := G p (L p)
          ∏ r ∈ g.primeFactors, r^min (g.factorization r) (Nat.log r (p^(L p/d*k)))))

/-- The outstanding exclusion, parametrized only by the odd square root. -/
def H4 : Prop :=
  ∀ m : ℕ, Odd m → 1 < m →
  let g := Nat.gcd (sigma 1 (m^2)) (m^2)
  let A := sigma 1 (m^2) / g
  let B := m^2 / g
  let q := (2*B-1)/(2*B-A)
  let e := A.factorization q
  let n := A*m^2
  q.Prime → q%4=1 → e%4=1 → ¬ q ∣ m → ¬ 105 ∣ n → A=q^e →
  let S := n.primeFactors
  let L := fun p => n.factorization p + 1
  let G := fun p j : ℕ => ∑ i ∈ range j, p^i
  (∀ D : ℕ, Odd D →
    let R := S ∩ D.primeFactors
    let M := fun T : Finset ℕ => ∏ p ∈ T, Nat.gcd (G p (L p)) D
    let C := fun p => L p * ∏ r ∈ D.primeFactors, r^((G p (r-1)).factorization r)
    M S ∣ n ∧ M S ∣ D^(S.card-1) ∧ M R ∣ D^(R.card-1) ∧ (M S)^2 ≤ 2*n*M R ∧
    (D ∣ n → D^2 ≤ 2*n*(∏ p ∈ D.primeFactors, C p) ∧ D ∣ ∏ p ∈ S, C p)) →
  (∀ T : Finset ℕ, T ⊆ S → ∀ d : ℕ, 0 < d → (∀ p ∈ T, d ∣ L p) →
    (∀ r b : ℕ, r.Prime → Odd r → 0 < b → (∀ p ∈ T, r^b ∣ G p (L p)) →
      (∀ p ∈ T, (p^(L p/d))^2 < r^b) → T.card*(T.card+1)+1 ≤ d) ∧
    ∀ k : ℕ, 2*d + (k/2)*(k/2+1) + (k-k/2)*(k-k/2+1) < 2*(k+1)^2 →
    (d.Prime → Odd d → T.card +
      (∑ p ∈ T, ((G p d).primeFactors.filter (fun r => r ≠ d ∧ p^k < r)).card)
        ≤ S.card + n.factorization d) ∧
    (T.Nonempty →
      let w := fun p r : ℕ => ((G p (L p)).factorization r : ℝ) * Real.log r
      ∃ f : ℕ → ℕ, (∀ r ∈ S, f r ∈ T) ∧ (∀ r ∈ S, ∀ p ∈ T, w p r ≤ w (f r) r) ∧
        ∑ r ∈ S, ((∑ p ∈ T, (w p r)^2) - (w (f r) r)^2) ≤
          ∑ p ∈ T, ((L p/d*k : ℕ) : ℝ) * Real.log p * Real.log (G p (L p))) ∧
    ((∀ p ∈ T, Odd (L p)) → ∀ a b : ℕ, a.Coprime b → a*b=n →
      Nat.gcd (sigma 1 a) (sigma 1 b) ∣
        (∏ p ∈ S \ T, G p (L p)) * ∏ p ∈ T,
          let g := G p (L p)
          ∏ r ∈ g.primeFactors, r^min (g.factorization r) (Nat.log r (p^(L p/d*k))))) →
  sigma 1 A ≠ 2*B

theorem main : H1 → H2 → H3 → H4 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R1_H2_R1.H2 := by
  intro recover caps groups exclude p a m hp hp4 ha4 hm hgt hpm avoid perfect
  obtain ⟨eq, sum, base, exp⟩ := recover p a m hp hp4 ha4 hm hpm perfect
  have po : Odd p := Nat.odd_iff.mpr (by omega)
  have no : Odd (p^a*m^2) := po.pow.mul hm.pow
  have ex := exclude m hm hgt
  dsimp only at ex eq sum base exp
  rw [exp, base, eq] at ex
  rw [eq] at sum
  exact ex hp hp4 ha4 hpm avoid rfl (caps _ perfect) (groups _ perfect no) sum

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R1_H2_R1_H2_R2
