import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R1_H2_R1_H2_R2
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

-- Credit: @poprip
/-! For the Euler component, half the divisor sum and the component
are coprime. Cancelling the square's index therefore recovers both.
The last quotient recovers the base even when its exponent exceeds one. -/

namespace OMA.EulerRecovery
open Finset ArithmeticFunction

lemma recover {p a m : ℕ} (hp : p.Prime) (hp4 : p%4 = 1) (ha4 : a%4 = 1)
    (hm : Odd m) (hpm : ¬ p ∣ m) (hn : Nat.Perfect (p^a*m^2)) :
    let g := Nat.gcd (sigma 1 (m^2)) (m^2)
    let A := sigma 1 (m^2) / g
    let B := m^2 / g
    A = p^a ∧ sigma 1 A = 2*B := by
  have po : Odd p := Nat.odd_iff.mpr (by omega)
  have he : Even (sigma 1 (p^a)) := by
    rw [sigma_one_apply_prime_pow hp, even_sum_iff_even_card_odd,
      filter_true_of_mem (fun i _ => po.pow), card_range, Nat.even_iff]
    omega
  obtain ⟨c,hc⟩ := even_iff_two_dvd.mp he
  have cp : (p^a).Coprime c := by
    apply Nat.Coprime.pow_left
    apply hp.coprime_iff_not_dvd.mpr
    intro bad
    have d : p ∣ sigma 1 (p^a) := hc.symm ▸ (bad.trans (dvd_mul_left _ _))
    rw [sigma_one_apply_prime_pow hp, geom_sum_succ] at d
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right _ _)).mp d)
  have co : (p^a).Coprime (m^2) :=
    ((hp.coprime_iff_not_dvd.mpr hpm).pow_left _).pow_right _
  have h := (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
  rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime co, hc, mul_assoc] at h
  have eq := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
  have dv : p^a ∣ sigma 1 (m^2) :=
    cp.dvd_of_dvd_mul_left (eq.symm ▸ (dvd_mul_right _ _))
  obtain ⟨t,ht⟩ := dv
  have mt : m^2 = c * t := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a)
    rw [← eq, ht, mul_left_comm]
  have pos : 0 < t := Nat.pos_of_dvd_of_pos (mt.symm ▸ dvd_mul_left _ _) (pow_pos hm.pos 2)
  have gc : Nat.gcd (sigma 1 (m^2)) (m^2) = t := by
    rw [ht, mt, Nat.gcd_mul_right, cp.gcd_eq_one, one_mul]
  intro g A B
  have ea : A = p^a := by
    unfold A g
    rw [gc,ht,Nat.mul_div_cancel _ pos]
  have eb : B = c := by
    unfold B g
    rw [gc,mt,Nat.mul_div_cancel _ pos]
  exact ⟨ea,by rw [ea,eb,hc]⟩

lemma base {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    (sigma 1 (p^a)-1)/(sigma 1 (p^a)-p^a) = p := by
  let S := ∑ i ∈ range a, p^i
  have pos : 0 < S := lt_of_lt_of_le (by simp : 0 < p^0)
    (single_le_sum (f := fun i => p^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr ha))
  have top : sigma 1 (p^a) = p*S+1 := by rw [sigma_one_apply_prime_pow hp,geom_sum_succ]
  have bot : sigma 1 (p^a) = S+p^a := by rw [sigma_one_apply_prime_pow hp,sum_range_succ]
  rw [show sigma 1 (p^a) - 1 = p*S by omega,
      show sigma 1 (p^a) - p^a = S by omega, Nat.mul_div_cancel _ pos]

end OMA.EulerRecovery

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R1_H2_R1_H2_R2.H1 := by
  intro p a m hp hp4 ha4 hm hpm hn g A B q e
  obtain ⟨ea,eb⟩ := OMA.EulerRecovery.recover hp hp4 ha4 hm hpm hn
  change A = p^a at ea
  change ArithmeticFunction.sigma 1 A = 2*B at eb
  have eq : q = p := by
    unfold q
    rw [← eb, ea]
    exact OMA.EulerRecovery.base hp (by omega)
  exact ⟨ea, eb, eq, by unfold e; rw [eq, ea, Nat.factorization_pow_self hp]⟩
