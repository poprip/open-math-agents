import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum

-- Credit: @poprip
open Finset

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro q t k hq hq8 ht ho hd
  let : Fact q.Prime := ⟨hq⟩
  have htZ : (2 : ZMod q) * (t : ZMod q) = 1 := by
    have hh := congrArg (fun x : ℕ => (x : ZMod q)) ht
    push_cast at hh
    simpa using hh
  have hz : (∑ i ∈ range k, (t : ZMod q)^i) = 0 := by
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hh
    exact hh
  have geom := geom_sum_mul_add ((t : ZMod q) - 1) k
  rw [sub_add_cancel, hz, zero_mul, zero_add] at geom
  have hpow : (2 : ZMod q)^k = 1 := by
    have hh := congrArg (fun x : ZMod q => x^k) htZ
    rw [mul_pow, ← geom, mul_one, one_pow] at hh
    exact hh
  have hs : IsSquare (2 : ZMod q) := by
    obtain ⟨a, ha⟩ := ho
    refine ⟨(2 : ZMod q)^(a+1), ?_⟩
    rw [← pow_add, show a+1+(a+1)=k+1 by omega, pow_succ, hpow, one_mul]
  have hh := FiniteField.isSquare_two_iff.mp hs
  rw [ZMod.card q] at hh
  exact hh.2 hq8
