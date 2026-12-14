import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R1_H2_R1_H2_R1

-- Credit: @poprip

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R1_H2_R1_H2_R1_H2_R1
open Finset Nat
open scoped BigOperators

lemma product_eq {n : ℕ} (hn : n.Perfect) :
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

private lemma geom_residue (r d : ℕ) (hr : r % d = 1) (k : ℕ) :
    (∑ i ∈ range k, r ^ i) % d = k % d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hr, one_pow, ← Nat.add_mod]

/-- At q congruent to five modulo eight, an odd-length component at half
of q + 1 cannot supply a factor q. -/
def H1 : Prop :=
  ∀ q t k : ℕ, q.Prime → q % 8 = 5 → 2 * t = q + 1 → Odd k →
    ¬ q ∣ ∑ i ∈ range k, t^i

/-- The half of q + 1 is prime and has an even exponent at least four. -/
def H2 : Prop :=
  ∀ q e m : ℕ, q.Prime → q % 4 = 1 → e % 4 = 1 → ¬ q ∣ m → Odd m → 29 ≤ q →
    let n := q^e * m^2
    let t := (q+1)/2
    Nat.Perfect n → 85 ≤ n.primeFactors.card → 19 ≤ n.minFac →
      q % 3 = 1 → t % 3 = 1 → t.Prime → t ∣ m^2 →
      Even (n.factorization t) → 4 ≤ n.factorization t → ¬3 ∣ n.factorization t + 1 →
      (q % 8 = 5 → q^e ∣ ∏ r ∈ (n.primeFactors.erase q).erase t,
        ∑ i ∈ range (n.factorization r + 1), r^i) → False

/-- The half of q + 1 is composite and q is at least twice the square
of the least prime divisor minus one. -/
def H3 : Prop :=
  ∀ q e m : ℕ, q.Prime → q % 4 = 1 → e % 4 = 1 → ¬ q ∣ m → Odd m → 29 ≤ q →
    let n := q^e * m^2
    let t := (q+1)/2
    Nat.Perfect n → 85 ≤ n.primeFactors.card → 19 ≤ n.minFac →
      q % 3 = 1 → t % 3 = 1 → ¬ t.Prime → t ∣ m^2 →
      2 * n.minFac^2 ≤ q + 1 → False

theorem main : H1 → H2 → H3 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro closed primeCase compCase q e m hq hq4 he4 hnot ho h29 hn hcard
  by_contra! hmin
  let n := q^e * m^2
  let t := (q+1)/2
  change n.Perfect at hn
  change 85 ≤ n.primeFactors.card at hcard
  change 19 ≤ n.minFac at hmin
  have hePos : 0 < e := by omega
  have hqOdd : Odd q := Nat.odd_iff.mpr (by omega)
  have heOdd : Odd e := Nat.odd_iff.mpr (by omega)
  have hqDvd : q ∣ n := dvd_mul_of_dvd_left (dvd_pow_self _ hePos.ne') _
  have hqmem := hq.mem_primeFactors hqDvd hn.2.ne'
  have htEq : 2 * t = q + 1 := by dsimp [t]; omega
  have htOne : 1 < t := by omega
  have htlt : t < q := by omega
  have hqco := hq.coprime_iff_not_dvd.mpr hnot
  have co : (q^e).Coprime (m^2) := (hqco.pow_left e).pow_right 2
  have qFact : n.factorization q = e := by
    change (q^e * m^2).factorization q = e
    rw [Nat.factorization_mul_apply_of_coprime co, Nat.factorization_pow_self hq,
      Nat.factorization_pow, Finsupp.smul_apply, Nat.factorization_eq_zero_of_not_dvd hnot]
    simp
  have htDvd : t ∣ n := by
    have dLen : 2 ∣ n.factorization q + 1 := qFact.symm ▸ heOdd.add_one.two_dvd
    have hh : q+1 ∣ 2*n := by
      rw [← product_eq hn]
      have h := (block_dvd q 2 _ dLen).trans (dvd_prod_of_mem
        (fun r => ∑ i ∈ range (n.factorization r + 1), r ^ i) hqmem)
      simpa [sum_range_succ, add_comm] using h
    exact Nat.dvd_of_mul_dvd_mul_left (k := 2) (by decide)
      (show 2*t ∣ 2*n by rwa [htEq])
  have htSquare : t ∣ m^2 :=
    (((hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) htlt)).symm).pow_right e).dvd_of_dvd_mul_left htDvd
  have noThree : ¬3 ∣ n :=
    fun d => (by omega : ¬ n.minFac ≤ 3) (Nat.minFac_le_of_dvd (by decide) d)
  have htNoThree : t % 3 ≠ 0 := fun h => noThree ((Nat.dvd_of_mod_eq_zero h).trans htDvd)
  have hqNoThree : q % 3 ≠ 0 := fun h => noThree ((Nat.dvd_of_mod_eq_zero h).trans hqDvd)
  have ht3 : t % 3 = 1 := by omega
  have hq3 : q % 3 = 1 := by omega
  by_cases hp : t.Prime
  · have htmem := hp.mem_primeFactors htDvd hn.2.ne'
    have htev : Even (n.factorization t) := by
      have ndqt : ¬t ∣ q := by
        intro h
        exact htlt.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
      have hz := Nat.factorization_eq_zero_of_not_dvd
        (show ¬t ∣ q^e from fun h => ndqt (hp.dvd_of_dvd_pow h))
      change Even ((q^e * m^2).factorization t)
      rw [Nat.factorization_mul_apply_of_coprime co, hz, zero_add, Nat.factorization_pow, Finsupp.smul_apply]
      exact even_two_mul _
    have htnd : ¬3 ∣ n.factorization t + 1 := by
      intro hh
      have hgeom : 3 ∣ ∑ i ∈ range 3, t^i :=
        Nat.dvd_of_mod_eq_zero (by rw [geom_residue t 3 ht3, Nat.mod_self])
      have h := hgeom.trans ((block_dvd t 3 _ hh).trans (dvd_prod_of_mem
        (fun r => ∑ i ∈ range (n.factorization r + 1), r ^ i) htmem))
      rw [product_eq hn] at h
      exact noThree ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h)
    have htge : 4 ≤ n.factorization t := by
      have hpos := hp.factorization_pos_of_dvd hn.2.ne' htDvd
      have hev := Nat.even_iff.mp htev
      have hne2 : n.factorization t ≠ 2 := fun hh => htnd (by rw [hh])
      clear * - hpos hev hne2
      omega
    refine primeCase q e m hq hq4 he4 hnot ho h29 hn hcard hmin
      hq3 ht3 hp htSquare htev htge htnd ?_
    intro hq8
    let f (r : ℕ) := ∑ i ∈ range (n.factorization r + 1), r^i
    have htd : ¬q ∣ f t := closed q t _ hq hq8 htEq htev.add_one
    have hqd : ¬q ∣ f q := by
      have hh (k : ℕ) : (∑ i ∈ range (k+1), q^i) % q = 1 := by
        induction k with
        | zero => simp [Nat.mod_eq_of_lt hq.one_lt]
        | succ k ih =>
          rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, Nat.mod_self, zero_pow (by omega)]
          simp [Nat.mod_eq_of_lt hq.one_lt]
      exact fun h => by have heq := Nat.mod_eq_zero_of_dvd h; rw [show f q % q = 1 from hh _] at heq; contradiction
    have hqProd := (hq.coprime_iff_not_dvd.mpr hqd).pow_left e
    have htProd := (hq.coprime_iff_not_dvd.mpr htd).pow_left e
    have htErase : t ∈ n.primeFactors.erase q := mem_erase.mpr ⟨htlt.ne, htmem⟩
    apply htProd.dvd_of_dvd_mul_left
    rw [mul_prod_erase _ f htErase]
    apply hqProd.dvd_of_dvd_mul_left
    rw [mul_prod_erase _ f hqmem, show ∏ r ∈ n.primeFactors, f r = 2 * n from product_eq hn]
    exact dvd_mul_of_dvd_right (dvd_mul_right (q^e) (m^2)) 2
  · have hpm := Nat.minFac_prime (by omega : t ≠ 1)
    have htlower : n.minFac ≤ t.minFac := Nat.minFac_le_of_dvd hpm.two_le
      ((Nat.minFac_dvd t).trans htDvd)
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < t) hp
    have hh := Nat.mul_le_mul_left 2 ((pow_le_pow_left' htlower 2).trans hsq)
    rw [htEq] at hh
    exact compCase q e m hq hq4 he4 hnot ho h29 hn hcard hmin hq3 ht3 hp htSquare hh

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R1_H2_R1_H2_R1_H2_R1
