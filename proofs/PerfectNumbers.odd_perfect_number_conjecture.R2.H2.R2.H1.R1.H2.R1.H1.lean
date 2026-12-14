import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R1

-- Credit: @poprip
open ArithmeticFunction Finset

private theorem alternatingGeom (k : ℕ) :
    (∑ i ∈ range (2*k+1), (-1 : ZMod 3)^i) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega, sum_range_succ, sum_range_succ, ih, pow_succ]
    ring

private theorem componentValue (p k : ℕ) (hp : ¬ 3 ∣ p)
    (hnz : ((∑ i ∈ range (2*k+1), p^i : ℕ) : ZMod 3) ≠ 0) :
    ((∑ i ∈ range (2*k+1), p^i : ℕ) : ZMod 3) =
      if p % 3 = 1 ∧ k % 3 = 2 then -1 else 1 := by
  have hp0 : p % 3 ≠ 0 := by omega
  by_cases hp1 : p % 3 = 1
  · have cast1 : (p : ZMod 3) = 1 := by
      rw [← ZMod.natCast_mod p 3, hp1]
      rfl
    have val : ((∑ i ∈ range (2*k+1), p^i : ℕ) : ZMod 3) =
        ((2*k+1 : ℕ) : ZMod 3) := by
      push_cast
      simp [cast1]
    have hn0 : (2*k+1) % 3 ≠ 0 := by
      intro h
      apply hnz
      rw [val, ← ZMod.natCast_mod (2*k+1) 3, h]
      rfl
    by_cases hk2 : k % 3 = 2
    · have hmod : (2*k+1) % 3 = 2 := by omega
      rw [if_pos ⟨hp1, hk2⟩, val, ← ZMod.natCast_mod (2*k+1) 3, hmod]
      decide
    · have hmod : (2*k+1) % 3 = 1 := by omega
      rw [if_neg (fun h => hk2 h.2), val, ← ZMod.natCast_mod (2*k+1) 3, hmod]
      rfl
  · have hp2 : p % 3 = 2 := by omega
    have cast2 : (p : ZMod 3) = -1 := by
      rw [← ZMod.natCast_mod p 3, hp2]
      decide
    rw [if_neg (fun h => hp1 h.1)]
    push_cast
    simpa only [cast2] using alternatingGeom k

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R1.H1 := by
  intro q α m hq hq3 hα hqm hm hn
  have hmn : m ≠ 0 := by
    intro hz
    subst m
    exact hm (dvd_zero _)
  have hc : Nat.Coprime (q ^ α) (m^2) :=
    ((hq.coprime_iff_not_dvd.mpr hqm).pow_left _).pow_right _
  have natural := (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
  rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime hc,
    sigma_one_apply_prime_pow hq, sigma_one_apply,
    Nat.sum_divisors (pow_ne_zero _ hmn), Nat.primeFactors_pow m (by decide)] at natural
  have qOne : (q : ZMod 3) = 1 := by
    rw [← ZMod.natCast_mod q 3, hq3]
    rfl
  have mSquare : (m : ZMod 3)^2 = 1 := by
    have h : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rw [← ZMod.natCast_mod m 3]
    rcases h with h | h <;> rw [h] <;> decide
  let f (p : ℕ) : ZMod 3 := ((∑ i ∈ range (2*m.factorization p+1), p^i : ℕ) : ZMod 3)
  have squareExp (p : ℕ) : (m^2).factorization p = 2*m.factorization p := by
    simp [Nat.factorization_pow, Finsupp.smul_apply]
  have zEq : ((α+1 : ℕ) : ZMod 3) * (∏ p ∈ m.primeFactors, f p) = (2 : ZMod 3) := by
    have hz := congrArg (fun x : ℕ => (x : ZMod 3)) natural
    push_cast at hz
    simp only [qOne, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, mSquare, squareExp] at hz
    simpa only [f, Nat.cast_sum, Nat.cast_pow] using hz
  have oneComponent (p : ℕ) (hp : p ∈ m.primeFactors) :
      f p = if p % 3 = 1 ∧ m.factorization p % 3 = 2 then -1 else 1 := by
    apply componentValue
    · exact fun h => hm (h.trans (Nat.dvd_of_mem_primeFactors hp))
    · intro hz
      have prodZero := Finset.prod_eq_zero hp (show f p = 0 from hz)
      rw [prodZero, mul_zero] at zEq
      exact (by decide : (0 : ZMod 3) ≠ 2) zEq
  let S := m.primeFactors.filter (fun p => p % 3 = 1 ∧ m.factorization p % 3 = 2)
  have total : (∏ p ∈ m.primeFactors, f p) = (-1 : ZMod 3)^ S.card := by
    calc
      _ = ∏ p ∈ m.primeFactors, if p % 3 = 1 ∧ m.factorization p % 3 = 2
        then (-1 : ZMod 3) else 1 := Finset.prod_congr rfl oneComponent
      _ = ∏ _ ∈ S, (-1 : ZMod 3) := (Finset.prod_filter _ _).symm
      _ = _ := Finset.prod_const _
  rw [total, ← ZMod.natCast_mod (α+1) 3] at zEq
  change S.card % 2 = 0 ↔ α % 3 = 1
  by_cases e : S.card % 2 = 0
  · have hpow : (-1 : ZMod 3)^S.card = 1 := (Nat.even_iff.mpr e).neg_one_pow
    rw [hpow, mul_one] at zEq
    constructor
    · intro _
      by_contra hn1
      have hr : (α+1) % 3 = 1 := by omega
      rw [hr] at zEq
      exact (by decide : (1 : ZMod 3) ≠ 2) zEq
    · exact fun _ => e
  · have hpow : (-1 : ZMod 3)^S.card = -1 := (Nat.odd_iff.mpr (by omega)).neg_one_pow
    rw [hpow] at zEq
    constructor
    · exact fun h => (e h).elim
    · intro hn1
      exfalso
      have hr : (α+1) % 3 = 2 := by omega
      rw [hr] at zEq
      exact (by decide : ((2 : ℕ) : ZMod 3) * (-1) ≠ 2) zEq
