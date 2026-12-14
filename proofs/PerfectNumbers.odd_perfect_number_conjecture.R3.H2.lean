import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R3
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring

namespace OMA.OddCut
open ArithmeticFunction Finset

private lemma lt_sigma {n : ℕ} (h : 1 < n) : n < sigma 1 n := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have h1 : 1 ∈ n.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr h
  have hp : 1 ≤ ∑ d ∈ n.properDivisors, d :=
    single_le_sum (f := fun d : ℕ => d) (fun d _ => Nat.zero_le d) h1
  omega

/-- Two coprime components of an odd perfect number exchange the reduced numerator
and denominator of their abundancies. -/
theorem cut {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hc : a.Coprime b)
    (ho : Odd (a*b)) (hn : Nat.Perfect (a*b)) (hs : Odd (sigma 1 a)) :
    let A := Nat.gcd (sigma 1 a) b
    let B := Nat.gcd (sigma 1 b) a
    1 < B ∧ B + 2 ≤ A ∧ A < 2 * B ∧
      sigma 1 a * B = a * A ∧ sigma 1 b * A = 2 * b * B := by
  let s := sigma 1 a
  let t := sigma 1 b
  let g := Nat.gcd s a
  have sat : a < s := lt_sigma ha
  have sbt : b < t := lt_sigma hb
  have eq : s*t = 2*(a*b) := by
    change sigma 1 a * sigma 1 b = _
    rw [← isMultiplicative_sigma.map_mul_of_coprime hc, sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
  have hga : g ∣ a := Nat.gcd_dvd_right _ _
  have hgs : g ∣ s := Nat.gcd_dvd_left _ _
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  obtain ⟨x, ex⟩ := hgs
  obtain ⟨y, ey⟩ := hga
  have hxy : x.Coprime y := by
    have hh : g * 1 = g * Nat.gcd x y := by
      calc
        g * 1 = g := Nat.mul_one _
        _ = Nat.gcd (g*x) (g*y) := by change Nat.gcd s a = _; rw [← ex, ← ey]
        _ = _ := Nat.gcd_mul_left _ _ _
    exact (Nat.mul_left_cancel hg hh).symm
  have eq' : x*t = (2*y)*b := by
    apply Nat.mul_left_cancel hg
    calc
      g*(x*t) = s*t := by rw [← Nat.mul_assoc, ← ex]
      _ = 2*(a*b) := eq
      _ = g*((2*y)*b) := by rw [ey]; ring
  have hx2 := Nat.coprime_two_right.mpr (hs.of_dvd_nat (show x ∣ s from ex ▸ dvd_mul_left _ _))
  have xb : x ∣ b := (hx2.mul_right hxy).dvd_of_dvd_mul_left
    (eq' ▸ dvd_mul_right x t)
  have yt : y ∣ t := hxy.symm.dvd_of_dvd_mul_left
    (eq'.symm ▸ (show y ∣ (2*y)*b from (dvd_mul_left y 2).trans (dvd_mul_right _ _)))
  obtain ⟨z, ez⟩ := yt
  have hy : 0 < y := by
    by_contra! h
    have hz : y = 0 := by omega
    rw [hz, Nat.mul_zero] at ey
    omega
  have ezb : x*z = 2*b := by
    apply Nat.mul_left_cancel hy
    calc
      y*(x*z) = x*t := by rw [ez]; ring
      _ = (2*y)*b := eq'
      _ = y*(2*b) := by ring
  have hgda : g ∣ a := Nat.gcd_dvd_right s a
  have hgb : g.Coprime b := hc.of_dvd_left hgda
  have hg2 : g.Coprime 2 :=
    Nat.coprime_two_right.mpr (ho.of_dvd_nat (hgda.trans (dvd_mul_right a b)))
  have hgz : g.Coprime z := (hg2.mul_right hgb).of_dvd_right (ezb ▸ dvd_mul_left z x)
  have eA : Nat.gcd s b = x := by
    rw [ex]
    exact Nat.gcd_mul_of_coprime_of_dvd hgb xb
  have eB : Nat.gcd t a = y := by
    rw [ez, ey, Nat.mul_comm y z, Nat.gcd_mul_right, hgz.symm.gcd_eq_one, one_mul]
  have exy : y < x := by
    have h := sat
    rw [ey, ex] at h
    exact Nat.lt_of_mul_lt_mul_left h
  have ex2y : x < 2*y := by
    have h := Nat.mul_lt_mul_of_pos_left sbt (by omega : 0 < x)
    rw [eq'] at h
    exact Nat.lt_of_mul_lt_mul_right (by simpa only [Nat.mul_comm x b] using h : x*b < (2*y)*b)
  have xOdd : Odd x := ho.of_dvd_nat (xb.trans (dvd_mul_left b a))
  have yOdd : Odd y := ho.of_dvd_nat
    ((show y ∣ a from ey ▸ dvd_mul_left y g).trans (dvd_mul_right a b))
  have hyx : y+2 ≤ x := by
    rw [Nat.odd_iff] at xOdd yOdd
    omega
  have hy1 : 1 < y := by omega
  change 1 < Nat.gcd t a ∧ Nat.gcd t a + 2 ≤ Nat.gcd s b ∧
    Nat.gcd s b < 2 * Nat.gcd t a ∧
    s * Nat.gcd t a = a * Nat.gcd s b ∧ t * Nat.gcd s b = 2*b*Nat.gcd t a
  rw [eA, eB]
  refine ⟨hy1, hyx, ex2y, ?_, ?_⟩
  · rw [ex, ey]
    ring
  · rw [Nat.mul_comm t x, eq']
    ring

end OMA.OddCut

-- Credit: @poprip
theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R3.H2 := by
  intro a b ha hb hc ho hn hs
  exact OMA.OddCut.cut ha hb hc ho hn hs
