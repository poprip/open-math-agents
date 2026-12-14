import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R2_H2_R1

-- Credit: @poprip
open ArithmeticFunction Finset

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

private theorem blockOrder {i r p : ℕ} (hr : r.Prime) (hp : 3 ∣ p)
    (hd : r ∣ ∑ j ∈ range 3, (p ^ (3^i)) ^ j) :
    orderOf (p : ZMod r) = 3^(i+1) := by
  let : Fact (Nat.Prime r) := ⟨hr⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have z := castGeom hd
  push_cast at z
  have hnot : (p : ZMod r)^(3^i) ≠ 1 := by
    intro h
    rw [h, one_geom_sum] at z
    have hr3 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp z)
    subst r
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hp, zero_pow (by positivity : 3^i ≠ 0)] at h
    exact zero_ne_one h
  have hz := geom_sum_mul ((p : ZMod r)^(3^i)) 3
  rw [z, zero_mul] at hz
  have hpow : (p : ZMod r)^(3^(i+1)) = 1 := by
    rw [pow_succ 3, pow_mul]
    exact sub_eq_zero.mp hz.symm
  exact orderOf_eq_prime_pow (p := 3) (n := i) hnot hpow

private theorem blockResidue {i r p : ℕ} (hr : r.Prime) (hp : 3 ∣ p)
    (hd : r ∣ ∑ j ∈ range 3, (p ^ (3^i)) ^ j) :
    r % 3 = 1 := by
  let : Fact (Nat.Prime r) := ⟨hr⟩
  have ord := blockOrder hr hp hd
  have hzero : (p : ZMod r) ≠ 0 := by
    intro hz
    rw [hz, orderOf_zero] at ord
    have hpos : 0 < (3:ℕ)^(i+1) := by positivity
    omega
  have orderDvd : orderOf (p : ZMod r) ∣ r-1 :=
    orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hzero)
  rw [ord] at orderDvd
  have := (dvd_pow_self 3 (by omega : i+1 ≠ 0)).trans orderDvd
  have := hr.two_le
  omega

private theorem coprimeBlocks {i j p : ℕ} (hne : i ≠ j) (hp : 3 ∣ p) :
    Nat.Coprime (∑ a ∈ range 3, (p ^ (3^i)) ^ a)
      (∑ a ∈ range 3, (p ^ (3^j)) ^ a) := by
  by_contra hc
  let b := ∑ a ∈ range 3, (p ^ (3^i)) ^ a
  let c := ∑ a ∈ range 3, (p ^ (3^j)) ^ a
  let r := (b.gcd c).minFac
  have hg : b.gcd c ≠ 1 := hc
  have hr : r.Prime := Nat.minFac_prime hg
  have hrd : r ∣ b.gcd c := Nat.minFac_dvd _
  have x := blockOrder hr hp (hrd.trans (Nat.gcd_dvd_left b c))
  have y := blockOrder hr hp (hrd.trans (Nat.gcd_dvd_right b c))
  have he := Nat.pow_right_injective (by decide : 2 ≤ 3) (x.symm.trans y)
  exact hne (by omega)

private theorem blockDvd {i v c : ℕ} (hi : i < v) :
    (∑ a ∈ range 3, ((3^c) ^ (3^i)) ^ a) ∣ ∑ a ∈ range (c*3^v), (3:ℕ)^a := by
  have h := lengthDvd (3^c) (3^(i+1)) (3^v) (pow_dvd_pow 3 (by omega))
  rw [pow_succ 3 i, splitGeom] at h
  rw [splitGeom]
  exact ((dvd_mul_left _ _).trans h).trans (dvd_mul_left _ _)

private theorem blockPositive {p : ℕ} (hp : 0 < p) (i : ℕ) :
    0 < ∑ a ∈ range 3, (p ^ (3^i)) ^ a := by
  rw [show (3:ℕ) = 2+1 by decide, sum_range_succ]
  positivity

private theorem blockExact {i v c k : ℕ} (hi : i < v) (hc : 0 < c)
    (avoid : Nat.Coprime (∑ a ∈ range 3, ((3^c) ^ (3^i)) ^ a) k) :
    ∃ u : ℕ, (∑ a ∈ range (c*3^v), (3:ℕ)^a) * k =
      (∑ a ∈ range 3, ((3^c) ^ (3^i)) ^ a)*u ∧
      (∑ a ∈ range 3, ((3^c) ^ (3^i)) ^ a).Coprime u := by
  let d := c*3^i
  let j := v-(i+1)
  let B := ∑ a ∈ range 3, ((3^c) ^ (3^i)) ^ a
  let A := ∑ a ∈ range d, (3:ℕ)^a
  let C := ∑ a ∈ range (3^j), (3 ^ (d*3)) ^ a
  have hpow : c*3^v = (d*3)*3^j := by
    change c*3^v = (c*3^i*3)*3^j
    rw [mul_assoc c, ← pow_succ 3 i, mul_assoc c, ← pow_add]
    congr 2
    omega
  have split : (∑ a ∈ range (c*3^v), (3:ℕ)^a) = A*B*C := by
    rw [hpow, splitGeom 3 (d*3), splitGeom 3 d]
    simp only [A, B, C, d, pow_mul]
  have hbase : 3 ∣ 3^c := dvd_pow_self 3 hc.ne'
  have copA : B.Coprime A := by
    by_contra h
    let r := (B.gcd A).minFac
    have hr : r.Prime := Nat.minFac_prime h
    let : Fact (Nat.Prime r) := ⟨hr⟩
    have hrB : r ∣ B := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left B A)
    have hrA : r ∣ A := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right B A)
    have z : (∑ i ∈ range d, (3 : ZMod r)^i) = 0 := by
      exact_mod_cast castGeom hrA
    have hz := geom_sum_mul (3 : ZMod r) d
    rw [z, zero_mul] at hz
    have h1 := sub_eq_zero.mp hz.symm
    rw [show d = c*3^i from rfl, pow_mul] at h1
    have ord := blockOrder hr hbase hrB
    push_cast at ord
    have dd := (orderOf_dvd_iff_pow_eq_one.mpr h1 :
      orderOf ((3 : ZMod r)^c) ∣ 3^i)
    rw [ord] at dd
    have le := Nat.le_of_dvd (by positivity) dd
    rw [pow_succ] at le
    have pos : 0 < (3:ℕ)^i := by positivity
    omega
  have copC : B.Coprime C := by
    by_contra h
    let r := (B.gcd C).minFac
    have hr : r.Prime := Nat.minFac_prime h
    let : Fact (Nat.Prime r) := ⟨hr⟩
    have hrB : r ∣ B := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left B C)
    have hrC : r ∣ C := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right B C)
    have ord := blockOrder hr hbase hrB
    push_cast at ord
    have hp : (3 : ZMod r)^(d*3) = 1 := by
      have hp' :
        ((3 : ZMod r)^c) ^ (3^(i+1)) = 1 := by
        apply orderOf_dvd_iff_pow_eq_one.mp
        rw [ord]

      simpa only [d, pow_succ 3 i, ← pow_mul, mul_assoc] using hp'
    have castC := castGeom hrC
    push_cast at castC
    rw [hp, one_geom_sum] at castC
    have rd := (ZMod.natCast_eq_zero_iff _ _).mp castC
    have hr3 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow rd)
    have rm := blockResidue hr hbase hrB
    omega
  exact ⟨A*C*k, by rw [split]; change (A*B*C)*k = B*(A*C*k); ac_rfl, (copA.mul_right copC).mul_right avoid⟩

lemma squareOfOddSum {a : ℕ} (ha : Odd a) (hs : Odd (sigma 1 a)) : IsSquare a := by
  have hcard : Odd a.divisors.card := by
    have equiv : sigma 1 a % 2 = a.divisors.card % 2 := by
      rw [sigma_one_apply, Finset.sum_nat_mod, Finset.card_eq_sum_ones,
        Finset.sum_nat_mod (f := fun _ => 1)]
      congr 1
      exact Finset.sum_congr rfl fun d hd =>
        Nat.odd_iff.mp (ha.of_dvd_nat (Nat.dvd_of_mem_divisors hd))
    exact Nat.odd_iff.mpr (equiv.symm.trans (Nat.odd_iff.mp hs))
  rw [Nat.card_divisors ha.pos.ne'] at hcard
  refine ⟨∏ p ∈ a.primeFactors, p ^ (a.factorization p / 2), ?_⟩
  rw [← Finset.prod_mul_distrib]
  refine (Nat.prod_primeFactors_pow_factorization ha.pos.ne').trans ?_
  apply Finset.prod_congr rfl
  intro p hp
  have odd := Nat.odd_iff.mp (hcard.of_dvd_nat (Finset.dvd_prod_of_mem _ hp))
  rw [← pow_add]
  congr 1
  omega

private theorem blockEvenSigma {p : ℕ} (oddp : Odd p) (i : ℕ) : 2 ∣ sigma 1 (∑ a ∈ range 3, (p ^ (3^i)) ^ a) := by
  let x : ℕ := p ^ (3^i)
  have hx : 0 < x := pow_pos oddp.pos _
  have oddx : Odd x := oddp.pow
  have form : (∑ a ∈ range 3, (p ^ (3^i)) ^ a) = x^2+x+1 := by
    norm_num [Finset.sum_range_succ, x, add_comm, add_left_comm, add_assoc]
  rw [form]
  by_contra h
  have oddBlock : Odd (x^2+x+1) := by
    have h := Nat.odd_iff.mp oddx
    rw [Nat.odd_iff, Nat.add_mod, Nat.add_mod (x^2) x, Nat.pow_mod, h]
  obtain ⟨y, eq⟩ := squareOfOddSum oddBlock (Nat.odd_iff.mpr (by omega))
  rcases le_or_gt y x with hlow | hhigh
  · have := Nat.mul_le_mul hlow hlow
    nlinarith
  · have hl : x+1 ≤ y := by omega
    have := Nat.mul_le_mul hl hl
    nlinarith

private theorem twoExact {B D M : ℕ} (hD : 0 < D)
    (cop : B.Coprime D)
    (exactB : ∃ u, M = B*u ∧ B.Coprime u)
    (exactD : ∃ u, M = D*u ∧ D.Coprime u)
    (evenB : 2 ∣ sigma 1 B) (evenD : 2 ∣ sigma 1 D) :
    4 ∣ sigma 1 M := by
  obtain ⟨u, hBu, hcBu⟩ := exactB
  obtain ⟨w, hDw, hcDw⟩ := exactD
  have dD : D ∣ M := hDw ▸ dvd_mul_right _ _
  rw [hBu] at dD
  obtain ⟨v, hv⟩ := cop.symm.dvd_of_dvd_mul_left dD
  have hw : w = B*v := by
    apply Nat.mul_left_cancel hD
    rw [← hDw, hBu, hv]
    ac_rfl
  have hcDv : D.Coprime v := hcDw.coprime_dvd_right (hw ▸ dvd_mul_left _ _)
  rw [hBu, isMultiplicative_sigma.map_mul_of_coprime hcBu, hv,
    isMultiplicative_sigma.map_mul_of_coprime hcDv, ← mul_assoc]
  exact (mul_dvd_mul evenB evenD).trans (dvd_mul_right _ _)

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R2_H2_R1.H1 := by
  classical
  intro e k s he hk heq
  let L := e+1
  let v := L.factorization 3
  let c := L/3^v
  let p := 3^c
  let B (i : ℕ) := ∑ a ∈ range 3, (p ^ (3^i)) ^ a
  have hL : c*3^v = L := (mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self L 3)
  have hc : 0 < c := by
    apply Nat.pos_of_ne_zero
    intro hc0

    rw [hc0, zero_mul] at hL
    omega
  have pOdd : Odd p := (by decide : Odd (3:ℕ)).pow
  have pBase : 3 ∣ p := dvd_pow_self 3 hc.ne'
  have hs : s = ∑ a ∈ range (c*3^v), (3:ℕ)^a := by
    dsimp only [s]
    rw [sigma_one_apply_prime_pow Nat.prime_three, hL]
  have sPos : 0 < s := sigma_pos 1 _ (by positivity)
  have noFour : ¬4 ∣ sigma 1 (s*k) := by
    rw [heq, mul_assoc]
    intro h
    exact (((by decide : Odd (3:ℕ)).pow.mul hk).not_two_dvd_nat
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h))
  let good := (range v).filter (fun i => (B i).Coprime k)
  let bad := (range v).filter (fun i => ¬(B i).Coprime k)
  have goodSmall : good.card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    by_contra distinct
    have hi' := mem_filter.mp hi
    have hj' := mem_filter.mp hj
    have bi := blockExact (mem_range.mp hi'.1) hc hi'.2
    have bj := blockExact (mem_range.mp hj'.1) hc hj'.2
    rw [← hs] at bi bj
    exact noFour (twoExact (blockPositive pOdd.pos j)
      (coprimeBlocks distinct pBase) bi bj (blockEvenSigma pOdd i) (blockEvenSigma pOdd j))
  let f (i : ℕ) := ((B i).gcd k).minFac
  let overlap := s.primeFactors.filter (fun r => r%3=1 ∧ r∣k)
  have fProp (i : ℕ) (hi : i ∈ bad) :
      f i ∈ overlap ∧ orderOf (p : ZMod (f i)) = 3^(i+1) := by
    have hi' := mem_filter.mp hi
    have fp : (f i).Prime := Nat.minFac_prime hi'.2
    have fg : f i ∣ (B i).gcd k := Nat.minFac_dvd _
    have fB := fg.trans (Nat.gcd_dvd_left (B i) k)
    have fk := fg.trans (Nat.gcd_dvd_right (B i) k)
    have fs := fB.trans (hs.symm ▸ blockDvd (mem_range.mp hi'.1))
    exact ⟨mem_filter.mpr ⟨fp.mem_primeFactors fs sPos.ne', blockResidue fp pBase fB, fk⟩,
      blockOrder fp pBase fB⟩
  have badBound := card_le_card_of_injOn f
    (fun i hi => (fProp i hi).1)
    (fun i hi j hj eq => by
      have h := (fProp i hi).2
      rw [eq] at h
      have same := Nat.pow_right_injective (by decide : 2 ≤ 3) (h.symm.trans (fProp j hj).2)
      omega)
  have parts : good.card + bad.card = v := by
    simpa [good, bad] using card_filter_add_card_filter_not
      (fun i => (B i).Coprime k) (s := range v)
  change v ≤ overlap.card + 1
  omega
