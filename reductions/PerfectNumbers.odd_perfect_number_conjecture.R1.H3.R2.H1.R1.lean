import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R2

-- Credit: @poprip

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R2_H1_R1
open Finset Nat
open scoped BigOperators

private lemma product_eq {n : ℕ} (hn : n.Perfect) :
    (∏ p ∈ n.primeFactors, ∑ i ∈ range (n.factorization p + 1), p ^ i) = 2 * n := by
  rw [← Nat.sum_divisors hn.2.ne']
  exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn

private lemma block_dvd (p d l : ℕ) (hd : d ∣ l) :
    (∑ i ∈ range d, p^i) ∣ ∑ i ∈ range l, p^i := by
  obtain ⟨k, rfl⟩ := hd
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add]
    simp only [pow_add, ← mul_sum]
    exact dvd_add ih (dvd_mul_left _ _)

lemma block_forces_double {n p d r : ℕ} (hn : n.Perfect) (hpn : p ∈ n.primeFactors)
    (hd : d ∣ n.factorization p + 1) (hr : r ∣ ∑ i ∈ range d, p^i) : r ∣ 2 * n := by
  rw [← product_eq hn]
  exact (hr.trans (block_dvd p d _ hd)).trans (dvd_prod_of_mem
    (fun t => ∑ i ∈ range (n.factorization t + 1), t^i) hpn)

lemma large_min_avoids {n d : ℕ} (hd : 1 < d) (hlt : d < n.minFac) : ¬ d ∣ n := by
  intro h
  exact (not_le_of_gt hlt) (Nat.minFac_le_of_dvd hd h)

private lemma geom_residue (r d : ℕ) (hr : r % d = 1) (k : ℕ) :
    (∑ i ∈ range k, r ^ i) % d = k % d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hr, one_pow, ← Nat.add_mod]

lemma noSmallLength {n r d : ℕ} (hn : n.Perfect) (hmem : r ∈ n.primeFactors)
    (hd : 1 < d) (hsmall : d < n.minFac) (hc : Nat.Coprime d 2) (hr : r % d = 1) :
    ¬ d ∣ n.factorization r + 1 := by
  intro hlen
  have hdiv : d ∣ ∑ i ∈ range d, r ^ i :=
    Nat.dvd_of_mod_eq_zero (by rw [geom_residue r d hr, Nat.mod_self])
  exact large_min_avoids hd hsmall (hc.dvd_of_dvd_mul_left (block_forces_double hn hmem hlen hdiv))

private lemma residue_poly (p d : ℕ) :
    (p ^ 2 + p + 1) % d = ((p % d) ^ 2 + (p % d) + 1) % d := by
  have hh : (p^2 + p) % d = (((p % d)^2) + (p%d)) % d := by
    calc
      _ = (p^2 % d + p % d) % d := Nat.add_mod _ _ _
      _ = (((p%d)^2) % d + p%d) % d := by rw [Nat.pow_mod]
      _ = _ := Nat.mod_add_mod _ _ _
  calc
    _ = ((p^2 + p) % d + 1) % d := (Nat.mod_add_mod _ _ _).symm
    _ = _ := by rw [hh, Nat.mod_add_mod]


lemma residue_three {n p : ℕ} (hp : p.Prime) (hleast : p = n.minFac) (h19 : 19 ≤ p)
    (hr : p^2 + p + 1 ∣ n) : p % 3 = 2 ∧ (p^2 + p + 1) % 3 = 1 := by
  have h0 : p % 3 ≠ 0 := by
    intro he
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero he)
    omega
  have h1 : p % 3 ≠ 1 := by
    intro he
    have hrmod := residue_poly p 3
    rw [he] at hrmod
    have hd : 3 ∣ p^2 + p + 1 := Nat.dvd_of_mod_eq_zero (hrmod.trans (by decide))
    apply large_min_avoids (d := 3) (by decide) _ (hd.trans hr)
    omega
  have h2 : p % 3 = 2 := by omega
  refine ⟨h2, ?_⟩
  rw [residue_poly, h2]
  decide

private lemma odd_factor_half {n r : ℕ} (hn : n.Perfect) (hmem : r ∈ n.primeFactors)
    (he : Odd (n.factorization r)) (hr : Odd r) : (r + 1) / 2 ∣ n := by
  have hlen : 2 ∣ n.factorization r + 1 := (he.add_one).two_dvd
  have hd : r + 1 ∣ 2 * n := block_forces_double hn hmem hlen (by
    simp [Finset.sum_range_succ, add_comm])
  exact Nat.dvd_of_mul_dvd_mul_left (k := 2) (by decide)
    (show 2 * ((r + 1) / 2) ∣ 2 * n by
      have hh := Nat.odd_iff.mp hr
      rwa [show 2 * ((r + 1) / 2) = r + 1 by omega])

private lemma half_below_square {p : ℕ} (hp : 19 ≤ p) :
    1 < (p^2 + p + 2) / 2 ∧ (p^2 + p + 2) / 2 < p^2 := by
  have h1 : 4 ≤ p^2 + p + 2 := by nlinarith
  have h2 : p^2 + p + 2 < 2 * p^2 := by nlinarith
  omega

private lemma prime_of_small_factor {n s : ℕ} (h1 : 1 < s) (h2 : s < n.minFac^2)
    (hd : s ∣ n) : s.Prime := by
  by_contra hpr
  have hm := Nat.minFac_prime (show s ≠ 1 by omega)
  have hlo := Nat.minFac_le_of_dvd hm.two_le ((s.minFac_dvd).trans hd)
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < s) hpr
  exact (not_le_of_gt h2) ((pow_le_pow_left' hlo 2).trans hsq)

private lemma one_odd_component {n r s : ℕ} (hn : n.Perfect) (ho : Odd n)
    (hr : r ∈ n.primeFactors) (hs : s ∈ n.primeFactors) (hne : s ≠ r)
    (her : Odd (n.factorization r)) : Even (n.factorization s) := by
  by_contra! h
  have hes := Nat.not_even_iff_odd.mp h
  let f (p : ℕ) := ∑ i ∈ range (n.factorization p + 1), p ^ i
  have even_of (p : ℕ) (hp : p ∈ n.primeFactors) (he : Odd (n.factorization p)) : 2 ∣ f p := by
    have hpo : Odd p := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    apply dvd_trans _ (block_dvd p 2 _ (he.add_one).two_dvd)
    simpa [sum_range_succ, add_comm] using (hpo.add_one).two_dvd
  have hsErase : s ∈ n.primeFactors.erase r := mem_erase.mpr ⟨hne, hs⟩
  have hds := (even_of s hs hes).trans (dvd_prod_of_mem f hsErase)
  have hfour : 4 ∣ 2 * n := by
    rw [← product_eq hn, ← mul_prod_erase _ f hr]
    exact mul_dvd_mul (even_of r hr her) hds
  exact ho.not_two_dvd_nat (Nat.dvd_of_mul_dvd_mul_left (k := 2) (by decide) hfour)

private lemma odd_shape {n p : ℕ} (hn : n.Perfect) (ho : Odd n) (hp : p = n.minFac)
    (h19 : 19 ≤ p) (hr : (p^2+p+1).Prime) (hd : p^2+p+1 ∣ n)
    (he : Odd (n.factorization (p^2+p+1))) (hmod : (p^2+p+1) % 3 = 1) :
    let s := (p^2+p+2)/2
    p % 4 = 3 ∧ n.factorization (p^2+p+1) % 4 = 1 ∧ s.Prime ∧ s ∣ n ∧ s % 3 = 1 ∧
      Even (n.factorization s) ∧ 4 ≤ n.factorization s ∧ ¬3 ∣ n.factorization s + 1 := by
  let r := p^2+p+1
  let s := (p^2+p+2)/2
  have hrOdd := ho.of_dvd_nat hd
  have hrmem := hr.mem_primeFactors hd hn.2.ne'
  have hds : s ∣ n := odd_factor_half hn hrmem he hrOdd
  have hssq := half_below_square h19
  have hsp : s.Prime := prime_of_small_factor hssq.1 (by rw [← hp]; exact hssq.2) hds
  have hsmem := hsp.mem_primeFactors hds hn.2.ne'
  have hneq : s ≠ r := by
    have ht : p^2 < r := by dsimp [r]; omega
    exact (hssq.2.trans ht).ne
  have hsev := one_odd_component hn ho hrmem hsmem hneq he
  have hrod := Nat.odd_iff.mp hrOdd
  have hso := Nat.odd_iff.mp (ho.of_dvd_nat hds)
  have hs_eq : 2 * s = r + 1 := by dsimp [s, r] at *; omega
  have hr4 : r % 4 = 1 := by omega
  have her4 : n.factorization r % 4 = 1 := by
    have nd4 : ¬4 ∣ n.factorization r + 1 := by
      intro hlen
      have hd4 : 4 ∣ ∑ i ∈ range 4, r ^ i :=
        Nat.dvd_of_mod_eq_zero (by rw [geom_residue r 4 hr4, Nat.mod_self])
      exact ho.not_two_dvd_nat (Nat.dvd_of_mul_dvd_mul_left (k := 2) (by decide)
        (block_forces_double hn hrmem hlen hd4))
    have hro := Nat.odd_iff.mp he
    change n.factorization r % 2 = 1 at hro
    omega
  have hpp : Odd p := hp ▸ ho.of_dvd_nat (Nat.minFac_dvd n)
  have hppmod := Nat.odd_iff.mp hpp
  have hpm : p % 4 = 3 := by
    have hpoly := residue_poly p 4
    change r % 4 = _ at hpoly
    by_contra hfail
    have h1 : p % 4 = 1 := by omega
    rw [h1, hr4] at hpoly
    norm_num at hpoly
  have hs3 : s % 3 = 1 := by change r % 3 = 1 at hmod; omega
  have hsn := noSmallLength hn hsmem (by decide : 1 < 3) (by omega) (by decide) hs3
  have hspPos := hsp.factorization_pos_of_dvd hn.2.ne' hds
  have hne2 : n.factorization s ≠ 2 := fun h => hsn (by rw [h])
  have hsge : 4 ≤ n.factorization s := by
    have hh := Nat.even_iff.mp hsev
    omega
  exact ⟨hpm,her4,hsp,hds,hs3,hsev,hsge,hsn⟩

/-- The order-one obstruction at the forced quadratic prime. -/
def H1 : Prop :=
  ∀ n : ℕ, Nat.Perfect n →
    let p := n.minFac
    let r := p^2+p+1
    19 ≤ p → r.Prime → r ∣ n → r % 3 = 1 → 3 ∣ n.factorization r + 1 → False

/-- The quadratic prime has even exponent, so it occurs at least to the fourth power. -/
def H2 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n →
    let p := n.minFac
    let r := p^2+p+1
    19 ≤ p → n.factorization p = 2 → r.Prime → r ∣ n →
      p % 3 = 2 → r % 3 = 1 → Even (n.factorization r) →
      4 ≤ n.factorization r → ¬ 3 ∣ n.factorization r + 1 →
      (r % 5 = 1 → ¬ 5 ∣ n.factorization r + 1) → False

/-- The odd exponent forces the prime half of r + 1 and constrains both exponents. -/
def H3 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n →
    let p := n.minFac
    let r := p^2+p+1
    let s := (p^2+p+2)/2
    19 ≤ p → n.factorization p = 2 → r.Prime → r ∣ n →
      p % 3 = 2 → p % 4 = 3 → r % 3 = 1 → n.factorization r % 4 = 1 →
      ¬ 3 ∣ n.factorization r + 1 → s.Prime → s ∣ n → s % 3 = 1 →
      Even (n.factorization s) → 4 ≤ n.factorization s → ¬ 3 ∣ n.factorization s + 1 →
      (r % 5 = 1 → ¬ 5 ∣ n.factorization r + 1) →
      (s % 5 = 1 → ¬ 5 ∣ n.factorization s + 1) → False

theorem main : H1 → H2 → H3 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R2.H1 := by
  intro closed evenCase oddCase n hn ho p h19 he2 hr hd
  have hp0 : n ≠ 1 := by
    intro h
    subst n
    norm_num [p] at h19
  have hp : p.Prime := Nat.minFac_prime hp0
  obtain ⟨hp3, hr3⟩ := residue_three hp rfl h19 hd
  have hrmem := hr.mem_primeFactors hd hn.2.ne'
  have nd : ¬ 3 ∣ n.factorization (p^2+p+1) + 1 := fun h =>
    closed n hn h19 hr hd hr3 h
  have nd5 : (p^2+p+1) % 5 = 1 → ¬ 5 ∣ n.factorization (p^2+p+1) + 1 :=
    noSmallLength hn hrmem (by decide) (by omega) (by decide)
  by_cases he : Even (n.factorization (p^2+p+1))
  · have hpos := hr.factorization_pos_of_dvd hn.2.ne' hd
    have hne2 : n.factorization (p^2+p+1) ≠ 2 := fun h => nd (by rw [h])
    have hh := Nat.even_iff.mp he
    have ge4 : 4 ≤ n.factorization (p^2+p+1) := by
      clear * - hpos hne2 hh
      omega
    exact evenCase n hn ho h19 he2 hr hd hp3 hr3 he ge4 nd nd5
  · have heodd := Nat.not_even_iff_odd.mp he
    obtain ⟨hp4, her4, hsp, hs, hs3, hse, hs4, hsnd⟩ := odd_shape hn ho rfl h19 hr hd heodd hr3
    have hsMem := hsp.mem_primeFactors hs hn.2.ne'
    have hns5 := noSmallLength hn hsMem (d := 5) (by decide) (by omega) (by decide)
    exact oddCase n hn ho h19 he2 hr hd hp3 hp4 hr3 her4 nd hsp hs hs3 hse hs4 hsnd nd5 hns5

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R2_H1_R1
