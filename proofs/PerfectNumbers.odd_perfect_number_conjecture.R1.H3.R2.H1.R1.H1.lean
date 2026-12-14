import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R2_H1_R1

-- Credit: @poprip
theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R2_H1_R1.H1 := by
  intro n hn p r h19 hprime hd hresidue hlen
  have hm := hprime.mem_primeFactors hd hn.2.ne'
  exact OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R2_H1_R1.noSmallLength hn hm
    (by decide : 1 < 3) (by omega) (by decide) hresidue hlen
