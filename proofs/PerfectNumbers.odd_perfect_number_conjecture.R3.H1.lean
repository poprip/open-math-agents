import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R3
namespace OMA.OddValuations
open ArithmeticFunction Finset

private theorem component {p r L : ℕ} (hp : p.Prime) (hr : r.Prime) (ho : Odd r)
    (hL : 0 < L) :
    let d := orderOf (p : ZMod r)
    (∑ i ∈ range L, p^i).factorization r =
      if d ∣ L then (p^d - 1).factorization r + (L / d).factorization r -
        (p-1).factorization r else 0 := by
  let : Fact r.Prime := ⟨hr⟩
  let d := orderOf (p : ZMod r)
  have equivalence (k : ℕ) : d ∣ k ↔ r ∣ p^k - 1 := by
    have pos : 1 ≤ p^k := Nat.one_le_pow _ _ hp.pos
    rw [← Nat.modEq_iff_dvd' pos, ← ZMod.natCast_eq_natCast_iff]
    simp only [d, orderOf_dvd_iff_pow_eq_one, Nat.cast_one, Nat.cast_pow, eq_comm]
  have hgeom := geom_sum_mul_of_one_le hp.one_lt.le L
  have hn : p^L - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hL.ne' hp.one_lt)
  dsimp only
  by_cases hd : d ∣ L
  · rw [if_pos hd]
    have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd hL
    have hbase := (equivalence d).mp dvd_rfl
    have hgt := Nat.one_lt_pow hdp.ne' hp.one_lt
    have hnot : ¬r ∣ p^d := by
      intro h
      exact hr.not_dvd_one ((Nat.dvd_sub_iff_right hgt.le h).mp hbase)
    have hquot : L / d ≠ 0 := by
      intro hz
      have hh := Nat.mul_div_cancel' hd
      rw [hz, mul_zero] at hh
      omega
    have hlte := padicValNat.pow_sub_pow ho hgt hbase hnot hquot
    rw [one_pow, ← pow_mul, Nat.mul_div_cancel' hd] at hlte
    have hsum : (∑ i ∈ range L, p^i) ≠ 0 := by
      intro h; rw [h, zero_mul] at hgeom; exact hn hgeom.symm
    rw [← hgeom, padicValNat.mul hsum (Nat.sub_ne_zero_of_lt hp.one_lt)] at hlte
    simp only [Nat.factorization_def _ hr]
    exact (Nat.eq_sub_of_add_eq hlte)
  · rw [if_neg hd]
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    exact hd ((equivalence L).mpr (hgeom ▸ dvd_mul_of_dvd_left h (p-1)))

theorem balance (n : ℕ) (hn : n.Perfect) (r : ℕ) (hr : r.Prime) (ho : Odd r) :
    n.factorization r = ∑ p ∈ n.primeFactors,
      let L := n.factorization p + 1
      let d := orderOf (p : ZMod r)
      if d ∣ L then (p^d - 1).factorization r + (L / d).factorization r -
        (p-1).factorization r else 0 := by
  have sum := (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
  rw [Nat.sum_divisors hn.2.ne'] at sum
  have hne : ¬ r ∣ 2 := fun hd => ho.not_two_dvd_nat
    (by rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd])
  have eq := congrArg (fun x : ℕ => x.factorization r) sum
  have nonzero (p : ℕ) (_ : p ∈ n.primeFactors) :
      (∑ i ∈ range (n.factorization p + 1), p^i) ≠ 0 := by
    apply ne_of_gt
    exact lt_of_lt_of_le (by simp : 0 < p^0)
      (single_le_sum (f := fun i => p^i) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.succ_pos _)))
  rw [Nat.factorization_prod_apply nonzero, Nat.factorization_mul (by decide) hn.2.ne',
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hne, zero_add] at eq
  exact eq.symm.trans (sum_congr rfl fun p hp =>
    component (Nat.prime_of_mem_primeFactors hp) hr ho (Nat.succ_pos _))

end OMA.OddValuations

-- Credit: @poprip
theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R3.H1 := by
  exact OMA.OddValuations.balance
