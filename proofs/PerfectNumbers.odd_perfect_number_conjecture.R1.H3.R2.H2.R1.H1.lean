import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R2_H2_R1

-- Credit: @poprip
open Finset

private theorem splitGeom (p d t : ℕ) :
    (∑ i ∈ range (d*t), p^i) =
      (∑ i ∈ range d, p^i) * ∑ i ∈ range t, (p^d)^i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]
    simp only [pow_add, pow_mul, ← mul_sum]
    rw [mul_comm ((p ^ d) ^ t)]

private theorem lengthDvd (p d l : ℕ) (h : d ∣ l) :
    (∑ i ∈ range d, p^i) ∣ ∑ i ∈ range l, p^i := by
  obtain ⟨t, rfl⟩ := h
  rw [splitGeom]
  exact dvd_mul_right _ _

private theorem castGeom {p r d : ℕ} (h : r ∣ ∑ i ∈ range d, p^i) :
    ∑ i ∈ range d, (p : ZMod r)^i = 0 := by
  have hc := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hc
  exact hc

private theorem minLengthCoprime {n l : ℕ} (hp : 2 ≤ n.minFac)
    (hs : (∑ i ∈ range l, n.minFac^i) ∣ n) :
    Nat.Coprime l (n.minFac - 1) := by
  let p := n.minFac
  by_contra no
  have hg1 : l.gcd (p-1) ≠ 1 := no
  let r := (l.gcd (p-1)).minFac
  have hr : r.Prime := Nat.minFac_prime hg1
  have hrg : r ∣ l.gcd (p-1) := Nat.minFac_dvd _
  have hrl := hrg.trans (Nat.gcd_dvd_left l (p-1))
  have hrp := hrg.trans (Nat.gcd_dvd_right l (p-1))
  have hlt : r < p := by
    have := Nat.le_of_dvd (show 0 < p-1 by omega) hrp
    omega
  have hd : r ∣ ∑ i ∈ range r, p^i := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have hx : (p : ZMod r) = 1 := by
      obtain ⟨k, hk⟩ := hrp
      have hpk : p = r*k+1 := by omega
      rw [hpk]
      push_cast
      simp
    push_cast
    simp [hx]
  exact (not_le_of_gt hlt) (Nat.minFac_le_of_dvd hr.two_le (hd.trans ((lengthDvd p r l hrl).trans hs)))

private theorem primePowerBlocks {n l : ℕ} (hp : 2 ≤ n.minFac) (ho : Odd n) (hl : Odd l)
    (hs : (∑ i ∈ range l, n.minFac^i) ∣ n)
    (t a : ℕ) (ht : t.Prime) (hd : t^(a+1) ∣ l) :
    let p := n.minFac
    let B := ∑ i ∈ range t, (p^(t^a))^i
    1 < B ∧ B ∣ n ∧
    ∀ r : ℕ, r.Prime → r ∣ B →
      p < r ∧ orderOf (p : ZMod r) = t^(a+1) ∧ 2*t^(a+1) ∣ r-1 := by
  let p := n.minFac
  let d := t^a
  let B := ∑ i ∈ range t, (p^d)^i
  have hdpos : 0 < d := pow_pos ht.pos _
  have hB : B ∣ n := by
    have h := lengthDvd p _ l hd
    rw [pow_succ t a, splitGeom] at h
    exact (dvd_mul_left B _).trans (h.trans hs)
  have hBpos : 1 < B := by
    have hle : (p^d)^1 ≤ B := single_le_sum (fun i _ => Nat.zero_le _)
      (mem_range.mpr ht.one_lt)
    have hbase : p ≤ p^d := by
      simpa using pow_le_pow_right' (show 1 ≤ p by omega) hdpos
    simp at hle
    omega
  refine ⟨hBpos, hB, ?_⟩
  intro r hr hrB
  let : Fact (Nat.Prime r) := ⟨hr⟩
  let : Fact (Nat.Prime t) := ⟨ht⟩
  have hrn := hrB.trans hB
  have hpr : p ≤ r := Nat.minFac_le_of_dvd hr.two_le hrn
  have z : ∑ i ∈ range t, ((p : ZMod r)^d)^i = 0 := by
    have h := castGeom hrB
    push_cast at h
    exact h
  have hzero : (p : ZMod r) ≠ 0 := by
    intro hz
    rw [hz, zero_pow hdpos.ne', zero_geom_sum, if_neg ht.ne_zero] at z
    exact one_ne_zero z
  have hlt : p < r := by
    refine lt_of_le_of_ne hpr ?_
    intro heq
    exact hzero ((ZMod.natCast_eq_zero_iff _ _).mpr (heq ▸ dvd_rfl))
  have hone : (p : ZMod r) ≠ 1 := by
    intro h
    have hm := (ZMod.natCast_eq_natCast_iff' p 1 r).mp (by simpa using h)
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hr.one_lt] at hm
    omega
  have hnot : (p : ZMod r)^d ≠ 1 := by
    intro h
    rw [h, one_geom_sum] at z
    have rt : r = t := (Nat.prime_dvd_prime_iff_eq hr ht).mp ((ZMod.natCast_eq_zero_iff _ _).mp z)
    subst t
    have hpow (k : ℕ) : (p : ZMod r)^(r^k) = p := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ r, pow_mul, ih, ZMod.pow_card]
    exact hone ((hpow a).symm.trans h)
  have hall : (p : ZMod r)^(t^(a+1)) = 1 := by
    have hz := geom_sum_mul ((p : ZMod r)^d) t
    rw [z, zero_mul] at hz
    rw [pow_succ t, pow_mul]
    exact sub_eq_zero.mp hz.symm
  have horder := orderOf_eq_prime_pow (p := t) (n := a) hnot hall
  have hodd : Odd (t^(a+1)) := hl.of_dvd_nat hd
  refine ⟨hlt, horder, (Nat.coprime_two_left.mpr hodd).mul_dvd_of_dvd_of_dvd ?_ ?_⟩
  · obtain ⟨k, hk⟩ := ho.of_dvd_nat hrn
    refine ⟨k, ?_⟩
    omega
  · rw [← horder, orderOf_dvd_iff_pow_eq_one]
    exact ZMod.pow_card_sub_one_eq_one hzero

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R2_H2_R1.H1 := by
  intro n hn ho least exponent hp he heven hs
  let p := n.minFac
  let e := n.factorization p
  let l := e+1
  have hpp : 2 ≤ p := by omega
  have allBlocks := primePowerBlocks hpp ho heven.add_one hs
  refine ⟨minLengthCoprime hpp hs, ?_, allBlocks⟩
  let S : Finset (Σ _ : ℕ, ℕ) := l.primeFactors.sigma fun t => range (l.factorization t)
  let f (s : Σ _ : ℕ, ℕ) := (∑ i ∈ range s.1, (p ^ (s.1^s.2))^i).minFac
  have fProp (s : Σ _ : ℕ, ℕ) (hs : s ∈ S) :
      f s ∈ n.primeFactors.erase p ∧ orderOf (p : ZMod (f s)) = s.1^(s.2+1) := by
    have mem := mem_sigma.mp hs
    have prime := Nat.prime_of_mem_primeFactors mem.1
    have dvd : s.1^(s.2+1) ∣ l :=
      (prime.pow_dvd_iff_le_factorization (by omega : l ≠ 0)).mpr
        (mem_range.mp mem.2)
    have block := allBlocks s.1 s.2 prime dvd
    have fr : (f s).Prime := Nat.minFac_prime (by exact block.1.ne')
    have frd : f s ∣ ∑ i ∈ range s.1, (p ^ (s.1^s.2))^i := Nat.minFac_dvd _
    have fact := block.2.2 (f s) fr frd
    exact ⟨mem_erase.mpr ⟨fact.1.ne', fr.mem_primeFactors (frd.trans block.2.1) hn.2.ne'⟩,
      fact.2.1⟩
  have hcard := card_le_card_of_injOn f
    (fun s hs => (fProp s hs).1)
    (fun s hs u hu h => by
      have hpowers : s.1^(s.2+1) = u.1^(u.2+1) := by
        have hleft := (fProp s hs).2
        rw [h] at hleft
        exact hleft.symm.trans (fProp u hu).2
      have ps := Nat.prime_of_mem_primeFactors (mem_sigma.mp hs).1
      have pu := Nat.prime_of_mem_primeFactors (mem_sigma.mp hu).1
      have baseDiv : s.1 ∣ u.1 := ps.dvd_of_dvd_pow
        (hpowers ▸ dvd_pow_self s.1 (by omega : s.2 + 1 ≠ 0))
      have baseEq := (Nat.prime_dvd_prime_iff_eq ps pu).mp baseDiv
      rcases s with ⟨s, a⟩
      rcases u with ⟨u, b⟩
      dsimp only at baseEq hpowers
      subst u
      have expEq := Nat.pow_right_injective ps.two_le hpowers
      have hab : a = b := by omega
      subst b
      rfl)
  have hnP : p ∈ n.primeFactors := by
    have hn1 : n ≠ 1 := by intro h; simp [h, p] at hpp
    exact (Nat.minFac_prime hn1).mem_primeFactors (Nat.minFac_dvd _) hn.2.ne'
  rw [card_erase_of_mem hnP] at hcard
  have hnCard := card_pos.mpr ⟨p, hnP⟩
  change (∑ t ∈ l.primeFactors, l.factorization t) + 1 ≤ n.primeFactors.card
  have hS : S.card = ∑ t ∈ l.primeFactors, l.factorization t := by
    simp [S, card_sigma]
  rw [← hS]
  omega
