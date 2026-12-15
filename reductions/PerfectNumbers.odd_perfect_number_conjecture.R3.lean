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

/-- If the sum of proper divisors is at most two, only one can occur. -/
private theorem short_excess {m : ℕ} (hm : 1 < m) (hs : sigma 1 m ≤ m + 2) :
    m.Prime := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  have one := Nat.one_mem_properDivisors_iff_one_lt.mpr hm
  apply Nat.properDivisors_eq_singleton_one_iff_prime.mp
  ext d
  rw [mem_singleton]
  refine ⟨fun hd => ?_, fun h => h.symm ▸ one⟩
  by_contra ne
  have dp := Nat.pos_of_mem_properDivisors hd
  have sub : {1, d} ⊆ m.properDivisors :=
    insert_subset one (singleton_subset_iff.mpr hd)
  have h := sum_le_sum_of_subset_of_nonneg sub (f := fun i : ℕ => i)
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair (Ne.symm ne)] at h
  omega

/-- For an integral transfer σ(n)/n = k/m with m dividing n, the multiples
of n/m inside the divisors of n already contribute (n/m)σ(m). They miss
one whenever m is a proper divisor. -/
private theorem transfer {m n k : ℕ} (hm : 1 < m) (hn : 0 < n) (hd : m ∣ n)
    (eq : sigma 1 n * m = n * k) :
    sigma 1 m ≤ k ∧ (sigma 1 m = k ↔ m = n) ∧ (m + 1 = k ↔ n.Prime) := by
  have tight : m = n → sigma 1 m = k := by
    rintro rfl
    rw [mul_comm m k] at eq
    exact Nat.eq_of_mul_eq_mul_right hn eq
  have strict : m ≠ n → sigma 1 m < k := by
    intro ne
    obtain ⟨t, ht⟩ := hd
    have ht0 : t ≠ 0 := by intro h; rw [ht, h, mul_zero] at hn; omega
    have ht1 : t ≠ 1 := by intro h; exact ne (by rw [ht, h, mul_one])
    have e : sigma 1 n = k*t := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < m by omega)
      rw [eq, ht]
      ring
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le t)
    rw [← e, sigma_one_apply, sigma_one_apply, sum_mul]
    have im : (∑ i ∈ m.divisors.image (fun i => i*t), i) = ∑ i ∈ m.divisors, i*t :=
      sum_image (f := fun i => i) (mul_left_injective₀ ht0).injOn
    rw [← im]
    refine sum_lt_sum_of_subset (i := 1) ?_ (Nat.one_mem_divisors.mpr hn.ne') ?_
      (by decide) (fun _ _ _ => Nat.zero_le _)
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      exact Nat.mem_divisors.mpr ⟨ht.symm ▸ Nat.mul_dvd_mul_right (Nat.mem_divisors.mp hi).1 t, hn.ne'⟩
    · intro h
      obtain ⟨i, _, he⟩ := mem_image.mp h
      exact ht1 (Nat.dvd_one.mp (he ▸ dvd_mul_left t i))
  have bound : sigma 1 m ≤ k := by
    by_cases h : m = n
    · exact (tight h).le
    · exact (strict h).le
  have iff_eq : sigma 1 m = k ↔ m = n :=
    ⟨fun h => by_contra fun ne => (strict ne).ne h, tight⟩
  refine ⟨bound, iff_eq, ?_, ?_⟩
  · intro h
    have := positive_excess hm
    rw [← iff_eq.mp (by omega)]
    exact short_excess hm (by omega)
  · intro hp
    have mn := ((Nat.dvd_prime hp).mp hd).resolve_left hm.ne'
    have h := tight mn
    have ps := Nat.sum_properDivisors_eq_one_iff_prime.mpr (show m.Prime by rw [mn]; exact hp)
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, ps, add_comm] at h
    exact h

/-- Exact order balances and joint restrictions on large contributions.
For ordinary rows of length L, large means strictly exceeding p^((L-1)/2).
The product test uses a common power. The count uses each full valuation. -/
def H1 : Prop :=
  (∀ n : ℕ, n.Perfect → ∀ r : ℕ, r.Prime → Odd r →
    n.factorization r = ∑ p ∈ n.primeFactors,
      let L := n.factorization p + 1
      let d := orderOf (p : ZMod r)
      if d ∣ L then (p^d - 1).factorization r + (L / d).factorization r -
        (p-1).factorization r else 0) ∧
  ∀ n : ℕ, n.Perfect → Odd n →
    (let L := fun p : ℕ => n.factorization p + 1
     let G := fun p : ℕ => ∑ i ∈ range (L p), p^i
     ∀ r : ℕ, r.Prime → Odd r → ∀ T : Finset ℕ, T ⊆ n.primeFactors →
       (∀ p ∈ T, Odd (L p)) →
       (∀ b : ℕ, 0 < b → (∀ p ∈ T, r^b ∣ G p) → (∀ p ∈ T, p^(L p/2) < r^b) →
         (∏ p ∈ T, L p) ∣ (if 3 ∣ n then 3 else 1) * ((r-1)/2)) ∧
       (∀ d : ℕ, 3 ≤ d → (∀ p ∈ T, d ∣ L p) →
         (d = 3 → (¬3 ∣ n) ∨ ∀ p ∈ T, 3 < L p) →
         (∀ p ∈ T, p^(L p/2) < r^((G p).factorization r)) →
         T.card * (T.card+1) ≤ 2 * n.factorization r))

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
  let S := n.primeFactors
  let v := n.factorization
  let L := fun p => v p+1
  let G := fun p => ∑ i ∈ range (L p), p^i
  let σ := sigma 1
  let K := fun a : ℕ => (8*(a.primeFactors.card+1) : ℕ)^(2^(2*a.primeFactors.card))
  (∀ r : ℕ, r.Prime → Odd r →
    v r = ∑ p ∈ S, let d := orderOf (p : ZMod r);
      if d ∣ L p then (p^d-1).factorization r + (L p/d).factorization r -
        (p-1).factorization r else 0) →
  (∀ r : ℕ, r.Prime → Odd r → ∀ T ⊆ S, (∀ p ∈ T, Odd (L p)) →
    (∀ b, 0 < b → (∀ p ∈ T, r^b ∣ G p) → (∀ p ∈ T, p^(L p/2) < r^b) →
      (∏ p ∈ T, L p) ∣ (if 3 ∣ n then 3 else 1)*((r-1)/2)) ∧
    (∀ d, 3 ≤ d → (∀ p ∈ T, d ∣ L p) → (d=3 → (¬3 ∣ n) ∨ ∀ p ∈ T, 3 < L p) →
      (∀ p ∈ T, p^(L p/2) < r^((G p).factorization r)) → T.card*(T.card+1) ≤ 2*v r)) →
  (let e := fun p r => (σ (p^v p)).factorization r
   let g := fun a b => Real.log (Nat.gcd (σ a) (σ b))
   ∃ f : ℕ → ℕ, (∀ r ∈ S, f r ∈ S) ∧ (∀ r ∈ S, ∀ p ∈ S, e p r ≤ e (f r) r) ∧
     let F := ∑ r ∈ S, ((v r : ℝ)-e (f r) r)*Real.log r
     (∀ a b, a.Coprime b → a*b=n → g a b ≤ F) ∧
     ∃ a b, a.Coprime b ∧ a*b=n ∧ F ≤ 4*g a b) →
  n ≤ K n →
  (∀ a b, n=a*b → 1<a → a.Coprime b →
    1<2*(K b:ℚ)*(∑ p ∈ a.primeFactors, 1/(p:ℚ)) ∧
    (1<b → ((2*b-σ b) ∣ σ b ↔ a.Prime)) ∧
    ∀ u v, b=u*v → u.Coprime v →
      b+K b*(σ u*(σ v-v)) ≤ K b*(v*(2*u-σ u))) →
  (∀ a b P, n=a*b → 1<a → 0<b → a.Coprime b → 3≤P → (∀ p ∈ a.primeFactors, P≤p) →
    let A := Nat.gcd (σ a) b
    let B := Nat.gcd (σ b) a
    let D := 1-(σ b:ℚ)/(2*b)
    let k := a.primeFactors.card
    0<D ∧ D*P<k ∧ D^2≤(k:ℚ)/(P-1:ℚ) ∧
    (∑ p ∈ a.primeFactors, ((σ (p^a.factorization p):ℚ)/(p:ℚ)^a.factorization p-1)^2) ≤ 1/(P-2:ℚ) ∧
    (∀ T, P≤T → D < (((range T).filter Nat.Prime).card:ℚ)/P+(k:ℚ)/T) ∧
    (1<b → Odd (σ a) → 1<B ∧ B+2≤A ∧ A<2*B ∧ (A-B)*P<A*k ∧
      A.Coprime B ∧ σ B ≤ A ∧ σ A ≤ 2*B ∧
      (σ B = A ↔ B = a) ∧ (σ A = 2*B ↔ A = b) ∧
      (B+2=A → B.Prime) ∧ (A+1=2*B ↔ b.Prime))) → False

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
  apply exclude n gt ho h4 (balance.1 n hn) (balance.2 n hn ho) (shared n hn ho) (size n ho hn)
  · intro a b hab ha hc
    subst n
    exact recurse a b ha hc ho hn
  intro a b P hab ha hb hc hP hmin A B gap k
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
  obtain ⟨blo, dist, ahi, pair, back⟩ := cut a b ha hbig hc ho hn odd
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
  have hA : A ∣ b := Nat.gcd_dvd_right _ _
  have hB : B ∣ a := Nat.gcd_dvd_right _ _
  change 1 < B at blo
  change sigma 1 b * A = 2 * b * B at back
  rw [mul_comm 2 b, mul_assoc] at back
  obtain ⟨sB, eqB, _⟩ := transfer blo (show 0 < a by omega) hB pair
  obtain ⟨sA, eqA, endpoint⟩ := transfer (show 1 < A by omega) hb hA back
  refine ⟨blo, dist, ahi, ?_, hc.symm.of_dvd hA hB, sB, sA, eqB, eqA,
    fun h => short_excess blo (sB.trans_eq h.symm), endpoint⟩
  rw [← Nat.cast_sub (show B ≤ A by omega)] at gapBound
  exact_mod_cast gapBound

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R3
