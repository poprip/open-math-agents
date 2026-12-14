import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R3
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.RingTheory.ZMod.UnitsCyclic

-- Credit: @poprip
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

/-! Compare two suppliers at the same prime power. Each common divisor
of their lengths gives roots in the same cyclic group. Counting products of
their small representatives controls that divisor, including the case of
unequal lengths. -/
namespace OMA.LargeSuppliers
open ArithmeticFunction Finset

def G (p k : ℕ) := ∑ i ∈ range k, p^i

theorem split (p d t : ℕ) : G p (d*t) = G p d * G (p^d) t := by
  unfold G
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]
    simp only [pow_add, pow_mul, ← mul_sum]
    rw [mul_comm ((p ^ d) ^ t)]


lemma lower (x m : ℕ) (hm : 0 < m) : x^(m-1) ≤ G x m := by
  exact single_le_sum (f := fun i => x^i) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (by omega : m-1 < m))

def L (n p : ℕ) := n.factorization p + 1
def piece (x l s : ℕ) := G (x^(l/s)) s

lemma piece_eq {p l s : ℕ} (div : s ∣ l) : G p l = G p (l/s) * piece p l s := by
  exact (congrArg (G p) (Nat.div_mul_cancel div).symm).trans (split p (l/s) s)

lemma sigma_prod {n : ℕ} (nz : n ≠ 0) :
    sigma 1 n = ∏ p ∈ n.primeFactors, G p (L n p) := by
  rw [sigma_one_apply, Nat.sum_divisors nz]
  rfl

/-- All suppliers are compared at the SAME prime power R. -/
structure Large (R p l : ℕ) : Prop where
  prime : p.Prime
  base : 3 ≤ p
  len : 3 ≤ l
  odd : Odd l
  hit : R ∣ G p l
  size : p^(l/2) < R

variable {p s l m r b d R : ℕ}

private lemma small_mul (hp : 3 ≤ p) (k : ℕ) : 2*k+1 ≤ p^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    nlinarith

private lemma short (hp : 3 ≤ p) (hd : 0 < d) (hk : 0 < m) :
    G p d * (2*m+1) ≤ p^(d*(2*m+1)/2) := by
  have pos : 0 < p := by omega
  by_cases h : d = 1
  · subst d
    simpa [G, show (2*m+1)/2 = m by omega] using small_mul hp m
  have bound : G p d ≤ p^d := by
    have e : G p d * (p-1) = p^d-1 := geom_sum_mul_of_one_le (by omega) d
    exact (Nat.le_mul_of_pos_right _ (by omega : 0 < p-1)).trans
      (e.le.trans (Nat.sub_le _ _))
  refine (Nat.mul_le_mul bound (small_mul hp m)).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right pos
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  nlinarith [Nat.mul_le_mul_right m (show 2 ≤ d by omega),
    Nat.mul_le_mul_left (d-1) hk]

private lemma shrink (hr : r.Prime) (ro : Odd r) (hp : 3 ≤ p)
    (hd : 0 < d) (hm : 0 < m) (root : r ∣ p^d-1) (hit : r^b ∣ G p (d*m)) :
    r^b ∣ G p d * m := by
  let : Fact r.Prime := ⟨hr⟩
  have gt := Nat.one_lt_pow hd.ne' (show 1 < p by omega)
  have no : ¬r ∣ p^d := fun w => hr.not_dvd_one ((Nat.dvd_sub_iff_right gt.le w).mp root)
  have h := padicValNat.pow_sub_pow ro gt root no hm.ne'
  rw [one_pow, ← pow_mul] at h
  have nz (i : ℕ) (hi : 0 < i) : G p i ≠ 0 :=
    (lt_of_lt_of_le (pow_pos (show p > 0 by omega) _) (lower p i hi)).ne'
  have geom (i : ℕ) : G p i * (p-1) = p^i-1 := geom_sum_mul_of_one_le (by omega) i
  have pn : p-1 ≠ 0 := by omega
  rw [← geom, ← geom, padicValNat.mul (nz _ (Nat.mul_pos hd hm)) pn,
    padicValNat.mul (nz _ hd) pn] at h
  rw [hr.pow_dvd_iff_le_factorization (nz _ (Nat.mul_pos hd hm)),
    Nat.factorization_def _ hr] at hit
  rw [hr.pow_dvd_iff_le_factorization (mul_ne_zero (nz _ hd) hm.ne'),
    Nat.factorization_def _ hr, padicValNat.mul (nz _ hd) hm.ne']
  omega

lemma pow_root (h : Large R p l) : (p : ZMod R)^l = 1 := by
  have e := (ZMod.natCast_eq_zero_iff _ _).mpr h.hit
  unfold G at e
  push_cast at e
  have eq := geom_sum_mul (p : ZMod R) l
  rw [e, zero_mul] at eq
  exact sub_eq_zero.mp eq.symm

/-- An oversized common power forces the full order already modulo r.
The geometric sum denominator is retained in the lifting estimate. -/
theorem full_order (hr : r.Prime) (ro : Odd r) (hb : 0 < b)
    (h : Large (r^b) p l) : orderOf (p : ZMod r) = l := by
  have root : r ∣ G p l := (dvd_pow_self _ hb.ne').trans h.hit
  have eq := (ZMod.natCast_eq_zero_iff _ _).mpr root
  unfold G at eq
  push_cast at eq
  have e := geom_sum_mul (p : ZMod r) l
  rw [eq, zero_mul] at e
  let d := orderOf (p : ZMod r)
  have dv : d ∣ l := orderOf_dvd_iff_pow_eq_one.mpr (sub_eq_zero.mp e.symm)
  have hl : 0 < l := lt_of_lt_of_le (by decide) h.len
  have hd := Nat.pos_of_dvd_of_pos dv hl
  obtain ⟨k, hk⟩ := h.odd.of_dvd_nat (show l/d ∣ l from Nat.div_dvd_of_dvd dv)
  have dec : d*(2*k+1) = l := hk ▸ Nat.mul_div_cancel' dv
  by_cases z : k = 0
  · simpa [z, d] using dec
  have a : r ∣ p^d-1 := by
    rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ h.prime.pos), ← ZMod.natCast_eq_natCast_iff]
    simp [d, pow_orderOf_eq_one]
  have hit : r^b ∣ G p (d*(2*k+1)) := dec.symm ▸ h.hit
  have sub := shrink hr ro h.base hd (by omega : 0 < 2*k+1) a hit
  have pos : 0 < G p d := lt_of_lt_of_le (pow_pos h.prime.pos _) (lower p d hd)
  have bd := (Nat.le_of_dvd (Nat.mul_pos pos (by omega)) sub).trans
    (short h.base hd (Nat.pos_of_ne_zero z))
  rw [dec] at bd
  exact (h.size.not_ge bd).elim

lemma length_dvd (hr : r.Prime) (ro : Odd r) (hb : 0 < b)
    (h : Large (r^b) p l) : l ∣ r-1 := by
  let : Fact r.Prime := ⟨hr⟩
  have e := full_order hr ro hb h
  have nz : (p : ZMod r) ≠ 0 := by
    intro z
    have bad : (p : ZMod r)^l = 1 := e ▸ pow_orderOf_eq_one _
    rw [z, zero_pow (show l ≠ 0 from (lt_of_lt_of_le (by decide) h.len).ne')] at bad
    exact zero_ne_one bad
  exact e ▸ (orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one nz))


private lemma separate (hp : p.Prime) (hs : s.Prime) (ne : p ≠ s)
    {i j u v : ℕ} (e : p^i*s^j = p^u*s^v) : i = u ∧ j = v := by
  have cop := (Nat.coprime_primes hp hs).mpr ne
  have f : p^i ∣ p^u*s^v := e ▸ dvd_mul_right _ _
  have g : p^u ∣ p^i*s^j := e.symm ▸ dvd_mul_right _ _
  have a := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp ((cop.pow i v).dvd_of_dvd_mul_right f)
  have c := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp ((cop.pow u j).dvd_of_dvd_mul_right g)
  have eq := le_antisymm a c
  rw [eq] at e
  exact ⟨eq, Nat.pow_right_injective hs.two_le (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos u) e)⟩

private lemma root_bound {α : Type} (hr : r.Prime) (ro : Odd r)
    (hd : 0 < d) (T : Finset α) (f : α → ℕ)
    (small : ∀ i ∈ T, f i < r^b) (inj : Set.InjOn f T)
    (roots : ∀ i ∈ T, (f i : ZMod (r^b))^d = 1) : T.card ≤ d := by
  let : NeZero (r^b) := ⟨(pow_pos hr.pos b).ne'⟩
  let : IsCyclic (ZMod (r^b))ˣ :=
    ZMod.isCyclic_units_of_prime_pow r hr (ro.ne_two_of_dvd_nat dvd_rfl) b
  let U := (univ : Finset (ZMod (r^b))ˣ).filter (fun a => a^d = 1)
  have bound : U.card ≤ d := IsCyclic.card_pow_eq_one_le hd
  let g (i : T) := Units.ofPowEqOne (f i : ZMod (r^b)) d (roots i i.property) hd.ne'
  have mem (i : T) : g i ∈ U := by
    refine mem_filter.mpr ⟨mem_univ _, Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact roots i i.property
  refine le_trans (card_le_card_of_injective (f := fun i => (⟨g i, mem i⟩ : U)) ?_) bound
  intro i j h
  have eq : (f i : ZMod (r^b)) = (f j : ZMod (r^b)) :=
    congrArg Units.val (Subtype.mk.inj h)
  exact Subtype.ext (inj i.property j.property
    (((ZMod.natCast_eq_natCast_iff _ _ _).mp eq).eq_of_lt_of_lt
    (small i i.property) (small j j.property)))

/-- Joint order bound for two distinct bases. The modulus may divide d. -/
theorem triangle (hr : r.Prime) (ro : Odd r)
    (hp : p.Prime) (hs : s.Prime) (ne : p ≠ s) (hd : 0 < d)
    {u v k : ℕ} (hu : 0 < u) (hv : 0 < v)
    (xp : ((p^u : ℕ) : ZMod (r^b))^d = 1)
    (ys : ((s^v : ℕ) : ZMod (r^b))^d = 1)
    (xp' : (p^u)^k < r^b) (ys' : (s^v)^k < r^b) :
    (k+1)*(k+2) ≤ 2*d := by
  let T : Finset (Σ _ : ℕ, ℕ) := (range (k+1)).sigma fun i => range (i+1)
  let f (z : Σ _ : ℕ, ℕ) := (p^u)^z.2 * (s^v)^(z.1-z.2)
  have small : ∀ z ∈ T, f z < r^b := by
    rintro ⟨i,j⟩ h
    simp [T] at h
    let a := max (p^u) (s^v)
    have pos : 0 < a := lt_of_lt_of_le (pow_pos hp.pos _) (le_max_left _ _)
    have less : a^k < r^b := by
      unfold a
      rcases le_total (p^u) (s^v) with h|h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h]
    refine lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left (p^u) (s^v)) j)
      (Nat.pow_le_pow_left (le_max_right (p^u) (s^v)) (i-j))) ?_
    rw [← pow_add]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right pos (by omega)) less
  have inj : Set.InjOn f T := by
    rintro ⟨i,j⟩ h ⟨a,c⟩ h' eq
    simp [T] at h h'
    simp only [f, ← pow_mul] at eq
    obtain ⟨e,g⟩ := separate hp hs ne eq
    have := Nat.eq_of_mul_eq_mul_left hu e
    have := Nat.eq_of_mul_eq_mul_left hv g
    simp [show i = a by omega, show j = c by omega]
  have roots : ∀ z ∈ T, (f z : ZMod (r^b))^d = 1 := by
    intro z _
    unfold f
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow (s^v), mul_pow,
      pow_right_comm _ z.2, pow_right_comm _ (z.1-z.2), xp, ys, one_pow, one_pow, one_mul]
  have count := root_bound hr ro hd T f small inj roots
  simp only [T, card_sigma, card_range] at count
  have formula (n : ℕ) : 2 * ∑ i ∈ range n, (i+1) = n*(n+1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, mul_add, ih]; ring
  exact (formula (k+1)).symm.le.trans (Nat.mul_le_mul_left 2 count)


private lemma scale {d : ℕ} (h : Large R p l) (dv : d ∣ l) :
    0 < l/d ∧ ((p^(l/d) : ℕ) : ZMod R)^d = 1 ∧
    (p^(l/d))^(d/2) < R := by
  have pos := Nat.pos_of_dvd_of_pos dv (lt_of_lt_of_le (by decide) h.len)
  refine ⟨Nat.div_pos (Nat.le_of_dvd (lt_of_lt_of_le (by decide) h.len) dv) pos, ?_, ?_⟩
  · rw [Nat.cast_pow, ← pow_mul, Nat.div_mul_cancel dv, pow_root h]
  · rw [← pow_mul]
    apply lt_of_le_of_lt (Nat.pow_le_pow_right h.prime.pos _) h.size
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left (l/d) (Nat.div_mul_le_self d 2)).trans (Nat.div_mul_cancel dv).le

/-- Two different large suppliers cannot share any odd length divisor above three. -/
theorem common (hr : r.Prime) (ro : Odd r) (ne : p ≠ s)
    (x : Large (r^b) p l) (y : Large (r^b) s m) (dl : d ∣ l) (dm : d ∣ m) : d ≤ 3 := by
  obtain ⟨u,xp,xk⟩ := scale x dl
  obtain ⟨v,ys,yk⟩ := scale y dm
  have hd := Nat.pos_of_dvd_of_pos dl (lt_of_lt_of_le (by decide) x.len)
  have bd := triangle hr ro x.prime y.prime ne hd u v xp ys xk yk
  obtain ⟨k, hk⟩ := x.odd.of_dvd_nat dl
  rw [hk, show (2*k+1)/2 = k by omega] at bd
  by_contra! h
  have big : 2 ≤ k := by omega
  nlinarith


private lemma cubic (hr : r.Prime) (ro : Odd r) (hb : 0 < b)
    (x : Large (r^b) p l) (dv : 3 ∣ l) :
    r^b ∣ (p^(l/3))^2 + p^(l/3) + 1 := by
  let X := p^(l/3)
  have no : ¬r ∣ X-1 := by
    intro w
    have e : (p : ZMod r)^(l/3) = 1 := by
      rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ x.prime.pos),
        ← ZMod.natCast_eq_natCast_iff] at w
      simpa [X] using w.symm
    have dvd := orderOf_dvd_iff_pow_eq_one.mpr e
    rw [full_order hr ro hb x] at dvd
    have := Nat.le_of_dvd (show 0 < l/3 by have := x.len; omega) dvd
    have := x.len
    omega
  have div : r^b ∣ X^3-1 := by
    rw [show X^3 = p^l by unfold X; rw [← pow_mul, Nat.div_mul_cancel dv]]
    rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ x.prime.pos),
      ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, pow_root x, Nat.cast_one]
  have z : 1 ≤ X := Nat.one_le_pow _ _ x.prime.pos
  have e : (X-1)*(X^2+X+1) = X^3-1 := by
    apply Nat.eq_sub_of_add_eq
    nlinarith [congrArg (fun t => t * (X^2+X+1)) (Nat.sub_add_cancel z)]
  exact ((hr.coprime_iff_not_dvd.mpr no).pow_left b).dvd_of_dvd_mul_left (e.symm ▸ div)

private lemma complement {X Y : ℕ} (hr : r.Prime) (big : 3 < r) (hb : 0 < b)
    (lt : Y < X) (x : X < r^b) (a : r^b ∣ X^2+X+1) (c : r^b ∣ Y^2+Y+1) :
    X+Y+1 = r^b := by
  have prod : r^b ∣ (X-Y)*(X+Y+1) := by
    have e : (X-Y)*(X+Y+1) = (X^2+X+1)-(Y^2+Y+1) := by
      apply Nat.eq_sub_of_add_eq
      nlinarith [congrArg (fun t => t * (X+Y+1)) (Nat.sub_add_cancel lt.le)]
    rw [e]
    exact Nat.dvd_sub a c
  have no : ¬ r ∣ X-Y := by
    intro h
    have j : ¬ r ∣ X+Y+1 := by
      intro k
      have u : r ∣ 2*X+1 := by
        have := Nat.dvd_add h k
        rwa [show X-Y+(X+Y+1)=2*X+1 by omega] at this
      have v : r ∣ 4*(X^2+X+1) := dvd_mul_of_dvd_right
        ((dvd_pow_self _ hb.ne').trans a) _
      have z : r ∣ 3 := by
        rw [show 3 = 4*(X^2+X+1)-(2*X+1)^2 by
          symm; apply Nat.sub_eq_of_eq_add; ring]
        exact Nat.dvd_sub v (u.trans (dvd_pow_self _ (by decide)))
      exact big.not_ge (Nat.le_of_dvd (by decide) z)
    have w := ((hr.coprime_iff_not_dvd.mpr j).pow_left b).dvd_of_dvd_mul_right prod
    have := Nat.le_of_dvd (by omega) w
    omega
  obtain ⟨k, hk⟩ := ((hr.coprime_iff_not_dvd.mpr no).pow_left b).dvd_of_dvd_mul_left prod
  have : k < 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left (r^b) h
    omega
  rcases (show k=0 ∨ k=1 by omega) with h|h <;> rw [h] at hk <;> simp at hk; omega

private lemma different (ne : p ≠ s) (x : Large R p l) (y : Large R s m)
    (dl : 3 ∣ l) (_dm : 3 ∣ m) : p^(l/3) ≠ s^(m/3) := by
  intro eq
  have dv := dvd_pow_self p (scale x dl).1.ne'
  rw [eq] at dv
  exact ne ((Nat.prime_dvd_prime_iff_eq x.prime y.prime).mp (x.prime.dvd_of_dvd_pow dv))

theorem cubic_pair (hr : r.Prime) (ro : Odd r) (hb : 0 < b) (ne : p ≠ s)
    (x : Large (r^b) p l) (y : Large (r^b) s m) (dl : 3 ∣ l) (dm : 3 ∣ m) :
    p^(l/3) + s^(m/3) + 1 = r^b := by
  have big := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) (dl.trans (length_dvd hr ro hb x))
  have a := (scale x dl).2.2
  have c := (scale y dm).2.2
  simp at a c
  rcases lt_or_gt_of_ne (different ne x y dl dm) with lt|lt
  · rw [add_comm (p^(l/3))]
    exact complement hr (by omega) hb lt c (cubic hr ro hb y dm) (cubic hr ro hb x dl)
  · exact complement hr (by omega) hb lt a (cubic hr ro hb x dl) (cubic hr ro hb y dm)


private lemma cubic_small (x : Large R p l) (dv : 3 ∣ l) (long : l ≠ 3) :
    3 * p^(l/3) < R := by
  have large := x.len
  have e := Nat.div_mul_cancel dv
  have o := Nat.odd_iff.mp x.odd
  have bound : l/3 + 1 ≤ l/2 := by omega
  calc
    _ ≤ p * p^(l/3) := Nat.mul_le_mul_right _ x.base
    _ = p^(l/3+1) := (pow_succ' _ _).symm
    _ ≤ p^(l/2) := Nat.pow_le_pow_right x.prime.pos bound
    _ < R := x.size

theorem exception (hr : r.Prime) (ro : Odd r) (hb : 0 < b) (ne : p ≠ s)
    (x : Large (r^b) p l) (y : Large (r^b) s m) (dl : 3 ∣ l) (dm : 3 ∣ m) :
    l = 3 ∨ m = 3 := by
  by_contra! h
  have a := cubic_small x dl h.1
  have c := cubic_small y dm h.2
  have e := cubic_pair hr ro hb ne x y dl dm
  have := Nat.one_le_pow (l/3) p x.prime.pos
  omega

private lemma prime_to (hr : r.Prime) (ro : Odd r) (ne : p ≠ s)
    (x : Large (r^b) p l) (y : Large (r^b) s m) (no : ¬(3 ∣ l ∧ 3 ∣ m)) :
    l.Coprime m := by
  have a := Nat.gcd_dvd_left l m
  have c := Nat.gcd_dvd_right l m
  have bound := common hr ro ne x y a c
  have := Nat.odd_iff.mp (x.odd.of_dvd_nat a)
  change l.gcd m = 1
  by_contra h
  have e : l.gcd m = 3 := by omega
  exact no ⟨e ▸ a, e ▸ c⟩

private lemma at_most_two (hr : r.Prime) (ro : Odd r) (hb : 0 < b)
    {t n : ℕ} (x : Large (r^b) p l) (y : Large (r^b) s m) (z : Large (r^b) t n)
    (dl : 3 ∣ l) (dm : 3 ∣ m) (dn : 3 ∣ n) (a : s ≠ p) (c : t ≠ p) : s = t := by
  have u := cubic_pair hr ro hb a.symm x y dl dm
  have v := cubic_pair hr ro hb c.symm x z dl dn
  by_contra ne
  exact different ne y z dm dn (by omega)

variable {T : Finset ℕ} {L' : ℕ → ℕ}

theorem distinct_product (hr : r.Prime) (ro : Odd r) (hb : 0 < b)
    (all : ∀ p ∈ T, Large (r^b) p (L' p))
    (one : ∀ p ∈ T, ∀ s ∈ T, 3 ∣ L' p → 3 ∣ L' s → p = s) :
    (∏ p ∈ T, L' p) ∣ (r-1)/2 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T out ih =>
    rw [prod_insert out]
    have x := all p (mem_insert_self _ _)
    have h : ∀ s ∈ T, Large (r^b) s (L' s) :=
      fun s hs => all s (mem_insert_of_mem hs)
    have cop : (L' p).Coprime (∏ s ∈ T, L' s) := by
      apply Nat.Coprime.prod_right
      intro s hs
      have ne : p ≠ s := fun e => out (e.symm ▸ hs)
      exact prime_to hr ro ne x (h s hs) fun k =>
        ne (one p (mem_insert_self _ _) s (mem_insert_of_mem hs) k.1 k.2)
    apply cop.mul_dvd_of_dvd_of_dvd _ (ih h (fun u hu v hv =>
      one u (mem_insert_of_mem hu) v (mem_insert_of_mem hv)))
    have two : 2 ∣ r-1 := by
      obtain ⟨k, hk⟩ := ro
      exact ⟨k, by omega⟩
    exact (Nat.dvd_div_iff_mul_dvd two).mpr
      ((Nat.coprime_two_left.mpr x.odd).mul_dvd_of_dvd_of_dvd two (length_dvd hr ro hb x))

private lemma remove_one (hr : r.Prime) (ro : Odd r) (hb : 0 < b)
    (all : ∀ p ∈ T, Large (r^b) p (L' p)) (hp : p ∈ T) (len : L' p = 3) :
    (∏ p ∈ T, L' p) ∣ 3*((r-1)/2) := by
  rw [← mul_prod_erase T L' hp, len]
  apply mul_dvd_mul_left
  refine distinct_product (T := T.erase p) hr ro hb (fun s hs => all s (mem_erase.mp hs).2) ?_
  intro s hs t ht ds dt
  exact at_most_two hr ro hb (all p hp) (all s (mem_erase.mp hs).2)
    (all t (mem_erase.mp ht).2) (by rw [len]) ds dt (mem_erase.mp hs).1 (mem_erase.mp ht).1

/-- All lengths divide one budget jointly, with at most one extra factor 3. -/
theorem joint (hr : r.Prime) (ro : Odd r) (hb : 0 < b)
    (all : ∀ p ∈ T, Large (r^b) p (L' p)) :
    (∏ p ∈ T, L' p) ∣ 3*((r-1)/2) := by
  by_cases one : ∀ p ∈ T, ∀ s ∈ T, 3 ∣ L' p → 3 ∣ L' s → p = s
  · exact dvd_mul_of_dvd_right (distinct_product hr ro hb all one) _
  push Not at one
  obtain ⟨p,hp,s,hs,dp,ds,ne⟩ := one
  rcases exception hr ro hb ne (all p hp) (all s hs) dp ds with h | h
  · exact remove_one hr ro hb all hp h
  · exact remove_one hr ro hb all hs h


private lemma two_mod (dl : 3 ∣ l) (base : ¬3 ∣ p) (row : ¬3 ∣ G p l) :
    p^(l/3) % 3 = 2 := by
  let X := p^(l/3)
  have nonzero : X % 3 ≠ 0 :=
    fun e => base (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero e))
  have no : X % 3 ≠ 1 := by
    intro w
    have div : 3 ∣ G X 3 := by
      apply Nat.dvd_of_mod_eq_zero
      simp only [G, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one]
      rw [Nat.add_mod (1+X) (X^2), Nat.add_mod 1 X, Nat.pow_mod X, w]
    apply row
    rw [piece_eq dl]
    exact dvd_mul_of_dvd_right div _
  change X % 3 = 2
  omega

private lemma unique_three (hr : r.Prime) (ro : Odd r) (hb : 0 < b)
    (x : Large (r^b) p l) (y : Large (r^b) s m)
    (a₁ : ¬3 ∣ p ∧ ¬3 ∣ G p l) (a₂ : ¬3 ∣ s ∧ ¬3 ∣ G s m)
    (dl : 3 ∣ l) (dm : 3 ∣ m) : p = s := by
  by_contra ne
  have e := cubic_pair hr ro hb ne x y dl dm
  have eq := congrArg (fun t : ℕ => t % 3) e
  have dr := dl.trans (length_dvd hr ro hb x)
  have a : r % 3 = 1 := by have := hr.one_lt; omega
  rw [Nat.add_mod _ 1, Nat.add_mod (p^(l/3)) (s^(m/3)), two_mod dl a₁.1 a₁.2,
    two_mod dm a₂.1 a₂.2, Nat.pow_mod r, a, one_pow] at eq
  omega

/-- A duplicated cubic order requires an actual factor of three. -/
theorem no_three (hr : r.Prime) (ro : Odd r) (hb : 0 < b)
    (all : ∀ p ∈ T, Large (r^b) p (L' p))
    (clean : ∀ p ∈ T, ¬3 ∣ p ∧ ¬3 ∣ G p (L' p)) :
    (∏ p ∈ T, L' p) ∣ (r-1)/2 := by
  apply distinct_product hr ro hb all
  intro p hp s hs dl dm
  exact unique_three hr ro hb (all p hp) (all s hs) (clean p hp) (clean s hs) dl dm

private lemma clean_row {n : ℕ} (hn : n.Perfect) (h : ¬3 ∣ n) (hp : p ∈ n.primeFactors) :
    ¬3 ∣ p ∧ ¬3 ∣ G p (L n p) := by
  refine ⟨fun d => h (d.trans (Nat.dvd_of_mem_primeFactors hp)), ?_⟩
  intro d
  have z : 3 ∣ 2*n := by
    rw [← (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn,
      ← ArithmeticFunction.sigma_one_apply, sigma_prod hn.2.ne']
    exact d.trans (dvd_prod_of_mem _ hp)
  exact h ((Nat.prime_three.dvd_mul.mp z).resolve_left (by decide))


/-- An arbitrary group of actual ordinary rows in an odd perfect number. -/
theorem opn {n : ℕ} (hn : n.Perfect) (ho : Odd n) (hr : r.Prime) (ro : Odd r)
    (hb : 0 < b) (supp : T ⊆ n.primeFactors)
    (ordinary : ∀ p ∈ T, Odd (L n p))
    (hit : ∀ p ∈ T, r^b ∣ G p (L n p))
    (size : ∀ p ∈ T, p^(L n p/2) < r^b) :
    (∏ p ∈ T, L n p) ∣ (if 3 ∣ n then 3 else 1) * ((r-1)/2) := by
  have all : ∀ p ∈ T, Large (r^b) p (L n p) := by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors (supp hp)
    have a := pr.two_le
    have c := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (supp hp)))
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (supp hp))
    have len := Nat.odd_iff.mp (ordinary p hp)
    refine ⟨pr,by omega,?_,ordinary p hp, hit p hp, size p hp⟩
    unfold L at *
    omega
  split
  · exact joint hr ro hb all
  · rename_i h
    rw [one_mul]
    apply no_three hr ro hb all
    exact fun _ hp => clean_row hn h (supp hp)


private lemma distinct_sum (S : Finset ℕ) (pos : ∀ a ∈ S, 0 < a) :
    S.card*(S.card+1) ≤ 2*∑ a ∈ S, a := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]
    let m := S.max' h
    have mem : m ∈ S := S.max'_mem h
    have sub : S ⊆ Icc 1 m := fun a ha => mem_Icc.mpr ⟨pos a ha, S.le_max' a ha⟩
    have bound := card_le_card sub
    rw [Nat.card_Icc] at bound
    have step := ih (S.erase m) (erase_ssubset mem)
      (fun a ha => pos a (mem_of_mem_erase ha))
    have c : S.card = (S.erase m).card+1 := by
      have := card_pos.mpr h
      rw [card_erase_of_mem mem]
      omega
    rw [← add_sum_erase S (fun a => a) mem, c]
    have : (S.erase m).card+1 ≤ m := by omega
    nlinarith

def incoming (n r p : ℕ) := (G p (L n p)).factorization r

private lemma sum_incoming {n : ℕ} (hn : n.Perfect) (hr : r.Prime) (ro : Odd r) :
    ∑ p ∈ n.primeFactors, incoming n r p = n.factorization r := by
  have eq := (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
  rw [← ArithmeticFunction.sigma_one_apply, sigma_prod hn.2.ne'] at eq
  have w := congrArg (fun u : ℕ => u.factorization r) eq
  have nz : ∀ p ∈ n.primeFactors, G p (L n p) ≠ 0 := by
    intro p hp
    exact (lt_of_lt_of_le (pow_pos (Nat.pos_of_mem_primeFactors hp) _)
      (lower p (L n p) (Nat.succ_pos _))).ne'
  simp only [Nat.factorization_prod_apply nz, Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne',
    Finsupp.add_apply] at w
  unfold incoming
  have no : ¬r ∣ 2 := by
    intro hv
    exact ro.ne_two_of_dvd_nat dvd_rfl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hv)
  rwa [Nat.factorization_eq_zero_of_not_dvd no, zero_add] at w

/-- Different powers at a common receiver still consume a triangular number
of valuation units if all lengths share a divisor above three. For divisor
three it suffices that every length is greater than three or 3 is absent. -/
theorem valuation_count {n : ℕ} (hn : n.Perfect) (hr : r.Prime) (ro : Odd r)
    (supp : T ⊆ n.primeFactors) (hd : 3 ≤ d)
    (label : ∀ p ∈ T, d ∣ L n p)
    (long : d = 3 → (¬3 ∣ n) ∨ ∀ p ∈ T, 3 < L n p)
    (all : ∀ p ∈ T, Large (r^(incoming n r p)) p (L n p)) :
    T.card*(T.card+1) ≤ 2*n.factorization r := by
  have pos : ∀ p ∈ T, 0 < incoming n r p := by
    intro p hp
    by_contra! h
    have small := (all p hp).size
    rw [show incoming n r p = 0 by omega, pow_zero] at small
    exact small.not_ge (Nat.one_le_pow _ _ (all p hp).prime.pos)
  have inj : Set.InjOn (incoming n r) T := by
    intro p hp s hs eq
    by_contra ne
    have y := all s hs
    rw [← eq] at y
    have c := common hr ro ne (all p hp) y (label p hp) (label s hs)
    have e : d = 3 := by omega
    have dp := label p hp
    have ds := label s hs
    rw [e] at dp ds
    rcases long e with free|big
    · exact ne (unique_three hr ro (pos p hp) (all p hp) y
        (clean_row hn free (supp hp)) (clean_row hn free (supp hs)) dp ds)
    have a := big p hp
    have b := big s hs
    rcases exception hr ro (pos p hp) ne (all p hp) y dp ds with h|h <;> omega
  have bd := distinct_sum (T.image (incoming n r)) (by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact pos p hp)
  rw [card_image_of_injOn inj, sum_image inj] at bd
  rw [← sum_incoming hn hr ro]
  exact bd.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset supp))

end OMA.LargeSuppliers

open OMA.LargeSuppliers

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R3.H1 := by
  refine ⟨OMA.OddValuations.balance, ?_⟩
  intro n hn ho len row r hr ro T supp ordinary
  refine ⟨fun b hb hit size => opn hn ho hr ro hb supp ordinary hit size, ?_⟩
  intro d hd label long size
  refine valuation_count hn hr ro supp hd label long ?_
  intro p hp
  have pr := Nat.prime_of_mem_primeFactors (supp hp)
  have a := pr.two_le
  have c := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (supp hp)))
  have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (supp hp))
  have odd := Nat.odd_iff.mp (ordinary p hp)
  refine ⟨pr,by omega,?_,ordinary p hp, Nat.ordProj_dvd _ _, size p hp⟩
  change 3 ≤ n.factorization p + 1
  change (n.factorization p + 1) % 2 = 1 at odd
  omega
