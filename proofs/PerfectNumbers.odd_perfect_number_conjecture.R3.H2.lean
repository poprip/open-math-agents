import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R3
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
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

namespace OMA.OddLimit
open Finset ArithmeticFunction

/-- 🤓 Include small entries, increasing the threshold by the included factor. -/
theorem select {ι : Type} [DecidableEq ι] (f : ι → ℕ) (S : Finset ι)
    (hf : ∀ i ∈ S, 1 ≤ f i) (d : ℕ) (hd : 1 ≤ d) :
    ∃ t : ℕ, d ≤ t ∧ t ≤ d^(2^S.card) ∧
      d * (∏ i ∈ S, if f i ≤ t then f i else 1) ≤ t := by
  induction S using Finset.strongInductionOn generalizing d with
  | _ S ih =>
    by_cases h : ∃ i ∈ S, f i ≤ d
    · obtain ⟨i, hi, hi'⟩ := h
      have hh := hf i hi
      have step : d ≤ d * f i := by simpa using Nat.mul_le_mul_left d hh
      obtain ⟨t, ht, hpow, hp⟩ := ih (S.erase i) (erase_ssubset hi)
        (fun j hj => hf j (mem_erase.mp hj).2) _ (hd.trans step)
      refine ⟨t, step.trans ht, hpow.trans ?_, ?_⟩
      · have hc : S.card = (S.erase i).card + 1 := (card_erase_add_one hi).symm
        conv_rhs => rw [hc, pow_succ', pow_mul, sq]
        exact Nat.pow_le_pow_left (Nat.mul_le_mul_left d hi') _
      · rw [← mul_prod_erase _ _ hi, if_pos (hi'.trans (step.trans ht)), ← mul_assoc]
        exact hp
    · push Not at h
      refine ⟨d, le_rfl, Nat.le_self_pow (by positivity) _, ?_⟩
      rw [prod_eq_one (fun i hi => if_neg (not_le.mpr (h i hi))), mul_one]

def bound (j : ℕ) := (8*(j+1))^(2^(2*j))

private def num (t p h s : ℕ) :=
  if p*h ≤ t then s else if p ≤ t then p else 1

private def den (t p h : ℕ) :=
  if p*h ≤ t then h else if p ≤ t then p-1 else 1


private theorem approx {p h s : ℕ} (hp : 1 < p) (hh : 1 ≤ h) (hs : h < s)
    (hg : (s:ℚ)*(p-1:ℚ)+1 = p*(h:ℚ)) {t : ℕ} (ht : 0 < t) :
    let w := 1-1/(t:ℚ)
    (num t p h s : ℚ)*w*h ≤ (den t p h : ℚ)*s ∧
    (den t p h : ℚ)*w*s ≤ (num t p h s : ℚ)*h := by
  have ht' : 0 < (t:ℚ) := by exact_mod_cast ht
  have hp' : 1 < (p:ℚ) := by exact_mod_cast hp
  have hs' : (h:ℚ) < s := by exact_mod_cast hs
  have w : 1-1/(t:ℚ) ≤ 1 := sub_le_self _ (by positivity)
  have simple (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) : x*(1-1/(t:ℚ))*y ≤ x*y :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hx w) hy
  dsimp only [num,den]
  split
  · exact ⟨(simple _ _ (by positivity) (by positivity)).trans_eq (mul_comm _ _),
      (simple _ _ (by positivity) (by positivity)).trans_eq (mul_comm _ _)⟩
  next hlarge =>
    have hbig : (t:ℚ) < (p:ℚ)*h := by exact_mod_cast (not_le.mp hlarge)
    split
    · rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      constructor
      · have : 1 ≤ (p:ℚ)*h/t := (one_le_div ht').mpr hbig.le
        linarith only [hg, this, show (p:ℚ)*(1-1/(t:ℚ))*h = p*(h:ℚ)-p*(h:ℚ)/t by ring]
      · linarith only [hg, simple (p-1) s (by linarith) (by positivity)]
    next hpt =>
      have hpt' : (t:ℚ) ≤ p-1 := by
        have : (t:ℚ)+1 ≤ p := by exact_mod_cast (not_le.mp hpt)
        linarith
      simp only [Nat.cast_one, one_mul]
      constructor
      · exact (mul_le_of_le_one_left (by positivity) w).trans hs'.le
      · have : (s:ℚ)-h ≤ s/(t:ℚ) := by
          apply (le_div_iff₀ ht').mpr
          have aux := mul_le_mul_of_nonneg_left hpt' (sub_nonneg.mpr hs'.le)
          nlinarith only [aux,hg,hs']
        linarith only [this, show (1-1/(t:ℚ))*s = s-(s:ℚ)/t by ring]

private lemma shrink (x : ℚ) (hx : 0 ≤ x) (h1 : x ≤ 1) (j : ℕ) :
    1-j*x ≤ (1-x)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr h1)
    nlinarith only [h, show 0 ≤ (j:ℚ)*x*x by positivity]


private theorem squeeze {A B b s t j K : ℕ} (ht : 8*(j+1)*B ≤ t)
    (htK : t ≤ K) (hB : 0 < B) (hb : 0 < b) (hs : s ≤ 2*b)
    (low : (A:ℚ)*(1-1/(t:ℚ))^j*b ≤ B*(s:ℚ))
    (upp : (B:ℚ)*(1-1/(t:ℚ))^j*s ≤ A*(b:ℚ)) :
    A = 2*B ∨ (b:ℚ) ≤ K*(2*(b:ℚ)-s) := by
  have ht' : 8*((j:ℚ)+1)*B ≤ t := by exact_mod_cast ht
  have hb' : (0:ℚ) < b := by exact_mod_cast hb
  have hB' : (1:ℚ) ≤ B := by exact_mod_cast hB
  have hs' : (s:ℚ) ≤ 2*b := by exact_mod_cast hs
  have ht1 : (1:ℚ) ≤ t := by nlinarith
  have ht0 : (0:ℚ) < t := by linarith
  have sh := shrink (1/(t:ℚ)) (by positivity) ((div_le_iff₀ ht0).mpr (by linarith)) j
  have small : 8*(B:ℚ)*(j*(1/(t:ℚ))) ≤ 1 := by
    rw [← mul_assoc, ← mul_div_assoc, div_le_iff₀ ht0]
    linarith
  have w : 0 ≤ (1-1/(t:ℚ))^j := pow_nonneg (sub_nonneg.mpr
    ((div_le_iff₀ ht0).mpr (by linarith))) _
  rcases lt_trichotomy A (2*B) with h|h|h
  · right
    have ha : (A:ℚ)+1 ≤ 2*B := by exact_mod_cast h
    have u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sh (Nat.cast_nonneg B)) (Nat.cast_nonneg s)
    have aux : (b:ℚ) ≤ 2*B*(2*(b:ℚ)-s) := by
      linarith only [upp,u,mul_le_mul_of_nonneg_right ha hb'.le,
        mul_le_mul_of_nonneg_right small (Nat.cast_nonneg s),hs']
    have tk : (t:ℚ) ≤ K := by exact_mod_cast htK
    exact aux.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sub_nonneg.mpr hs'))
  · exact Or.inl h
  · have ha : 2*(B:ℚ)+1 ≤ A := by exact_mod_cast h
    have l := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha w) hb'.le
    have e : 2*(B:ℚ) < (2*B+1)*(1-1/(t:ℚ))^j := by
      have aux := mul_le_mul_of_nonneg_right hB' (show 0 ≤ (j:ℚ)*(1/(t:ℚ)) by positivity)
      linarith only [mul_le_mul_of_nonneg_left sh (show 0 ≤ 2*(B:ℚ)+1 by positivity),
        small,aux, show 0 ≤ (j:ℚ)*(1/(t:ℚ)) by positivity]
    linarith only [low,l,mul_lt_mul_of_pos_right e hb',mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg B)]

private theorem component {b p : ℕ} (hp : p ∈ b.primeFactors) :
    let h := p^b.factorization p
    let s := sigma 1 h
    1 < p ∧ 1 ≤ h ∧ p ∣ h ∧ h < s ∧ (s:ℚ)*(p-1:ℚ)+1 = p*(h:ℚ) := by
  have prime := Nat.prime_of_mem_primeFactors hp
  have e : b.factorization p ≠ 0 := by
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp
  have pd := dvd_pow_self p e
  have hh : 1 < p^b.factorization p := prime.one_lt.trans_le (Nat.le_self_pow e p)
  refine ⟨prime.one_lt, hh.le, pd, ?_, ?_⟩
  · rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have aux : 1 ≤ ∑ d ∈ (p^b.factorization p).properDivisors, d :=
      single_le_sum (f := fun d : ℕ => d) (fun d _ => Nat.zero_le _)
        (Nat.one_mem_properDivisors_iff_one_lt.mpr hh)
    omega
  · rw [sigma_one_apply_prime_pow prime]
    push_cast
    have g := geom_sum_mul (p:ℚ) (b.factorization p+1)
    rw [pow_succ] at g
    linarith


set_option maxHeartbeats 1500000 in
/-- Uniform separation for a deficient head. Equality forces a bounded integer. -/
theorem separation {b : ℕ} (ho : Odd b) (h4 : ¬ 4 ∣ sigma 1 b)
    (hs : sigma 1 b ≤ 2*b) :
    (sigma 1 b = 2*b ∧ b ≤ bound b.primeFactors.card) ∨
    (b:ℚ) ≤ bound b.primeFactors.card * (2*(b:ℚ)-(sigma 1 b:ℚ)) := by
  let S := b.primeFactors
  let j := S.card
  let h (p : ℕ) := p^b.factorization p
  let s (p : ℕ) := sigma 1 (h p)
  have hb : 0 < b := by obtain ⟨u, hu⟩ := ho; omega
  have H : ∏ p ∈ S, h p = b := (Nat.prod_primeFactors_pow_factorization hb.ne').symm
  have G : ∏ p ∈ S, s p = sigma 1 b := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hb.ne']
    apply prod_congr rfl
    intro p hp
    dsimp only [s,h]
    rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
    simp
  let f (z : ℕ × Bool) := if z.2 then z.1 * h z.1 else z.1
  let T := S ×ˢ ({true,false} : Finset Bool)
  have hc : T.card = 2*j := by simp [T, j, mul_comm]
  have hf : ∀ i ∈ T, 1 ≤ f i := by
    rintro ⟨p,v⟩ hi
    have pr := (component (mem_product.mp hi).1)
    have hh : 1 ≤ h p := pr.2.1
    have pp := pr.1
    dsimp only [f]
    split <;> nlinarith
  obtain ⟨t, ht, hK, hd⟩ := select f T hf (8*(j+1)) (by omega)
  rw [hc] at hK
  have ht0 : 0 < t := by omega
  let a p := num t p (h p) (s p)
  let d p := den t p (h p)
  let A := ∏ p ∈ S, a p
  let B := ∏ p ∈ S, d p
  have dpos (p : ℕ) (hp : p ∈ S) : 0 < d p := by
    have pp := (component hp).1
    have hh : 1 ≤ h p := (component hp).2.1
    dsimp only [d,den]
    split_ifs <;> omega
  have Bpos : 0 < B := prod_pos dpos
  have dt : 8*(j+1)*B ≤ t := by
    apply le_trans _ hd
    apply Nat.mul_le_mul_left
    unfold T
    rw [prod_product]
    refine prod_le_prod' ?_
    intro p hp
    simp only [prod_insert (by decide : true ∉ ({false} : Finset Bool)), prod_singleton, f,
      Bool.false_eq_true, if_false, if_true, d, den]
    have pp := (component hp).1
    have hh : 1 ≤ h p := (component hp).2.1
    have pp' : p ≤ p*h p := by nlinarith only [hh]
    split_ifs <;> first | omega | nlinarith only [pp,hh,pp']
  let w := 1-1/(t:ℚ)
  have wp : 0 ≤ w := sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℚ)<1)
    (by exact_mod_cast ht0) |>.trans (by norm_num))
  have loc (p : ℕ) (hp : p ∈ S) :
      (a p:ℚ)*w*h p ≤ d p*(s p:ℚ) ∧ (d p:ℚ)*w*s p ≤ a p*(h p:ℚ) := by
    obtain ⟨pp,hh,_,ss,gg⟩ := component hp
    exact approx pp hh ss gg ht0
  have low := prod_le_prod (s:=S) (f:=fun p => (a p:ℚ)*w*h p)
    (g:=fun p => d p*(s p:ℚ)) (fun p _ => by positivity) (fun p hp => (loc p hp).1)
  have upp := prod_le_prod (s:=S) (f:=fun p => (d p:ℚ)*w*s p)
    (g:=fun p => a p*(h p:ℚ)) (fun p _ => by positivity) (fun p hp => (loc p hp).2)
  simp only [prod_mul_distrib, prod_const, ← Nat.cast_prod, H,G] at low upp
  rcases squeeze dt hK Bpos hb hs low upp with eq|sep
  · left
    change A = 2*B at eq
    have ad : A ∣ sigma 1 b * b := by
      rw [← G, ← H, ← prod_mul_distrib]
      refine prod_dvd_prod_of_dvd _ _ ?_
      intro p hp
      dsimp only [a,num]
      split_ifs
      · exact dvd_mul_right _ _
      · exact dvd_mul_of_dvd_right (component hp).2.2.1 _
      · exact one_dvd _
    have closed (p : ℕ) (hp : p ∈ S) (pt : p ≤ t) : p*h p ≤ t := by
      by_contra op
      have odd := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
      have even : 2 ∣ d p := by simp only [d,den,if_neg op,if_pos pt]; omega
      have two : 2 ∣ B := even.trans (dvd_prod_of_mem d hp)
      have four : 4 ∣ A := by rw [eq]; exact Nat.mul_dvd_mul_left 2 two
      exact h4 (((Nat.coprime_two_left.mpr ho).pow_left 2).dvd_of_dvd_mul_right (four.trans ad))
    -- 🤓 No free skips. Every omitted factor would increase the ratio.
    have noMiss (p : ℕ) (hp : p ∈ S) : p ≤ t := by
      have le (r : ℕ) (hr : r ∈ S) : 0 < a r*h r ∧ a r*h r ≤ d r*s r := by
        have hh : 1 ≤ h r := (component hr).2.1
        have ss : h r < s r := (component hr).2.2.2.1
        by_cases small : r ≤ t
        · simp only [a,d,num,den,if_pos (closed r hr small)]
          exact ⟨by positivity, (mul_comm _ _).le⟩
        · have op : ¬ r*h r ≤ t := by nlinarith only [hh,small]
          simp only [a,d,num,den,if_neg op,if_neg small,one_mul]
          omega
      by_contra miss
      have strict : a p*h p < d p*s p := by
        have hh : 1 ≤ h p := (component hp).2.1
        have op : ¬ p*h p ≤ t := by nlinarith only [hh,miss]
        simp only [a,d,num,den,if_neg op,if_neg miss,one_mul]
        exact (component hp).2.2.2.1
      have lt := prod_lt_prod (s:=S) (f:=fun r => a r*h r) (g:=fun r => d r*s r)
        (fun r hr => (le r hr).1) (fun r hr => (le r hr).2) ⟨p,hp,strict⟩
      rw [prod_mul_distrib,prod_mul_distrib,H,G] at lt
      change A*b < B*sigma 1 b at lt
      rw [eq] at lt
      nlinarith only [lt,Nat.mul_le_mul_left B hs]
    have eA : A = sigma 1 b := by
      apply Eq.trans _ G
      exact prod_congr rfl fun p hp => by simp only [a,num,if_pos (closed p hp (noMiss p hp))]
    have eB : B = b := by
      apply Eq.trans _ H
      exact prod_congr rfl fun p hp => by simp only [d,den,if_pos (closed p hp (noMiss p hp))]
    rw [eA,eB] at eq
    have bt : B ≤ t := by nlinarith only [dt]
    exact ⟨eq, eB.symm.le.trans (bt.trans hK)⟩
  · exact Or.inr sep

-- Product estimates shared with the proof of R3.H3.

private theorem localGeom {p e : ℕ} (hp : p.Prime) :
    (0 < (p : ℚ)^e) ∧ (p : ℚ)^e ≤ (sigma 1 (p^e) : ℚ) ∧
    (sigma 1 (p^e) : ℚ) * ((p : ℚ)-1) + 1 = (p : ℚ) * (p : ℚ)^e := by
  have pos : 0 < (p : ℚ) := by exact_mod_cast hp.pos
  have S : (sigma 1 (p^e) : ℚ) = ∑ i ∈ range (e+1), (p : ℚ)^i := by
    rw [sigma_one_apply_prime_pow hp]
    push_cast
    rfl
  rw [S]
  refine ⟨pow_pos pos _, single_le_sum (fun i _ => (pow_pos pos i).le) (mem_range.mpr (by omega)), ?_⟩
  have h := geom_sum_mul (p : ℚ) (e+1)
  rw [pow_succ] at h
  linarith

private theorem localDeficit {p e : ℕ} (hp : p.Prime) :
    let d := 1 - (p : ℚ)^e/(sigma 1 (p^e) : ℚ)
    0 ≤ d ∧ d < 1/(p : ℚ) := by
  obtain ⟨pos, le, eq⟩ := localGeom (e := e) hp
  have hσ := pos.trans_le le
  have hP : (0:ℚ) < p := by exact_mod_cast hp.pos
  dsimp only
  constructor
  · rw [sub_nonneg, div_le_iff₀ hσ]
    simpa using le
  · apply (lt_div_iff₀ hP).mpr
    have H : (1 - (p : ℚ)^e/(sigma 1 (p^e) : ℚ)) * (p : ℚ) =
        ((sigma 1 (p^e) : ℚ) * (p : ℚ) - (p : ℚ)^e * (p : ℚ)) / (sigma 1 (p^e) : ℚ) := by
      field_simp
    rw [H, div_lt_iff₀ hσ]
    nlinarith only [eq]
private theorem prodDeficit {S : Finset ℕ} {u : ℕ → ℚ}
    (hu : ∀ i ∈ S, 0 ≤ u i ∧ u i ≤ 1) :
    1 - (∏ i ∈ S, u i) ≤ ∑ i ∈ S, (1-u i) := by
  induction S using Finset.induction with
  | empty => simp
  | insert p S hp ih =>
    have huS (i : ℕ) (hi : i ∈ S) : 0 ≤ u i ∧ u i ≤ 1 := hu i (mem_insert_of_mem hi)
    have hup := hu p (mem_insert_self _ _)
    have leOne : (∏ i ∈ S, u i) ≤ 1 :=
      Finset.prod_le_one (fun i hi => (huS i hi).1) (fun i hi => (huS i hi).2)
    rw [prod_insert hp, sum_insert hp]
    have w := mul_le_of_le_one_left (sub_nonneg.mpr leOne) hup.2
    linarith only [ih huS, show
      u p * (1-(∏ i ∈ S, u i)) ≤ 1-(∏ i ∈ S, u i) from w,
      show 1 - u p * (∏ i ∈ S, u i) = 1-u p + u p*(1-∏ i ∈ S, u i) by ring]

private theorem ratioDeficit {a : ℕ} (ha : 0 < a) :
    let d (p : ℕ) := 1-(p : ℚ)^a.factorization p/(sigma 1 (p^a.factorization p) : ℚ)
    (0 ≤ 1-(a : ℚ)/(sigma 1 a : ℚ)) ∧
      1-(a : ℚ)/(sigma 1 a : ℚ) ≤ ∑ p ∈ a.primeFactors, d p := by
  let u (p : ℕ) := (p : ℚ)^a.factorization p/(sigma 1 (p^a.factorization p) : ℚ)
  have hσ : sigma 1 a = ∏ p ∈ a.primeFactors, sigma 1 (p ^ a.factorization p) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul ha.ne']
    apply prod_congr rfl
    intro p hp
    rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
    simp
  have product : (∏ p ∈ a.primeFactors, u p) = (a : ℚ)/(sigma 1 a : ℚ) := by
    dsimp only [u]
    have hNum : (∏ x ∈ a.primeFactors, (x : ℚ)^a.factorization x) = (a : ℚ) := by
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization ha.ne').symm
    have hDen : (∏ x ∈ a.primeFactors, (sigma 1 (x^a.factorization x) : ℚ)) =
        (sigma 1 a : ℚ) := by
      exact_mod_cast hσ.symm
    rw [prod_div_distrib, hNum, hDen]
  have hu (i : ℕ) (hi : i ∈ a.primeFactors) : 0 ≤ u i ∧ u i ≤ 1 := by
    obtain ⟨pos, le, _⟩ := localGeom (e := a.factorization i) (Nat.prime_of_mem_primeFactors hi)
    exact ⟨div_nonneg pos.le (pos.trans_le le).le,
      (div_le_iff₀ (pos.trans_le le)).mpr (by simpa using le)⟩
  have bound := prodDeficit hu
  have leOne := Finset.prod_le_one (fun i hi => (hu i hi).1) (fun i hi => (hu i hi).2)
  rw [product] at bound leOne
  exact ⟨sub_nonneg.mpr leOne, bound⟩


private theorem more {a : ℕ} (ha : 1 < a) : a < sigma 1 a := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have aux : 1 ≤ ∑ d ∈ a.properDivisors, d :=
    single_le_sum (f := fun d : ℕ => d) (fun d _ => Nat.zero_le _)
      (Nat.one_mem_properDivisors_iff_one_lt.mpr ha)
  omega

/-- Setting aside any j complete components leaves a uniform reciprocal sum. -/
theorem tailMass {a b : ℕ} (ho : Odd (a*b)) (hn : Nat.Perfect (a*b))
    (hc : a.Coprime b) (ha : 1 < a) :
    1 < 2*(bound b.primeFactors.card : ℚ)*(∑ p ∈ a.primeFactors, 1/(p:ℚ)) := by
  have hb : 0 < b := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn.2.ne')
  have eq : sigma 1 a * sigma 1 b = 2*(a*b) := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime hc, sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
  have h4 : ¬ 4 ∣ sigma 1 b := by
    intro h
    have d := h.trans (dvd_mul_left (sigma 1 b) (sigma 1 a))
    rw [eq] at d
    exact ho.not_two_dvd_nat (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) d)
  have ss := more ha
  have sb : sigma 1 b < 2*b := by
    by_contra! h
    have aux := Nat.mul_lt_mul_of_pos_right ss (by omega : 0 < 2*b)
    nlinarith only [eq,aux,Nat.mul_le_mul_left (sigma 1 a) h]
  have hodd : Odd b := ho.of_dvd_nat (dvd_mul_left b a)
  obtain he|sep := separation hodd h4 sb.le
  · exact (sb.ne he.1).elim
  have hbp : (0:ℚ) < b := by exact_mod_cast hb
  have hsp : (0:ℚ) < sigma 1 a := by exact_mod_cast (show 0 < sigma 1 a by omega)
  have ratio : (a:ℚ)/(sigma 1 a:ℚ) = (sigma 1 b:ℚ)/(2*(b:ℚ)) := by
    rw [div_eq_div_iff hsp.ne' (by positivity)]
    have eq' : (sigma 1 a:ℚ) * (sigma 1 b:ℚ) = 2*((a:ℚ)*b) := by exact_mod_cast eq
    linarith only [eq']
  let k := bound b.primeFactors.card
  have kp : (0:ℚ) < k := by unfold k bound; positivity
  have lo : 1 ≤ 2*(k:ℚ)*(1-(a:ℚ)/(sigma 1 a:ℚ)) := by
    rw [ratio]
    field_simp
    change (b:ℚ) ≤ (k:ℚ)*(2*(b:ℚ)-(sigma 1 b:ℚ)) at sep
    linarith only [sep]
  have hd := (ratioDeficit (by omega : 0 < a)).2
  have nonempty : a.primeFactors.Nonempty :=
    ⟨a.minFac, (Nat.minFac_prime ha.ne').mem_primeFactors (Nat.minFac_dvd a) (by omega)⟩
  apply lt_of_le_of_lt lo
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply lt_of_le_of_lt hd
  apply sum_lt_sum_of_nonempty nonempty
  intro p hp
  exact (localDeficit (e := a.factorization p) (Nat.prime_of_mem_primeFactors hp)).2

theorem boundedSupport {n : ℕ} (ho : Odd n) (hn : n.Perfect) :
    n ≤ bound n.primeFactors.card := by
  have eq : sigma 1 n = 2*n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
  have h4 : ¬ 4 ∣ sigma 1 n := by
    rw [eq]
    exact fun h => ho.not_two_dvd_nat (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h)
  rcases separation ho h4 eq.le with h|h
  · exact h.2
  · rw [eq] at h
    push_cast at h
    have : (0:ℚ) < n := by exact_mod_cast hn.2
    linarith


/-- 🤓 Exact final-block check. A composite cofactor cannot finish from an
integral ratio of the divisor sum to the deficit. -/
theorem finish {a b : ℕ} (hn : Nat.Perfect (a*b)) (hc : a.Coprime b)
    (ha : 1 < a) (hb : 1 < b) :
    (2*b - sigma 1 b) ∣ sigma 1 b ↔ a.Prime := by
  have eq : sigma 1 a * sigma 1 b = 2*(a*b) := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime hc, sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
  have sa := more ha
  have sb := more hb
  have lt : sigma 1 b < 2*b := by
    by_contra! h
    nlinarith only [eq, Nat.mul_lt_mul_of_pos_right sa (by omega : 0 < 2*b),
      Nat.mul_le_mul_left (sigma 1 a) h]
  let s := ∑ d ∈ a.properDivisors, d
  have se : sigma 1 a = s+a := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have pay : s * sigma 1 b = (2*b - sigma 1 b) * a := by
    rw [Nat.sub_mul]
    apply Nat.eq_sub_of_add_eq
    rw [se] at eq
    linarith only [eq]
  constructor
  · rintro ⟨k, hk⟩
    have div : s ∣ a := by
      refine ⟨k, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt lt)
      rw [← pay, show s * sigma 1 b = s * ((2*b - sigma 1 b) * k) from congrArg (s * ·) hk]
      ring
    rcases Nat.sum_properDivisors_dvd div with one|perfect
    · exact Nat.sum_properDivisors_eq_one_iff_prime.mp one
    · -- 💀 A perfect cofactor already spends the entire abundancy budget.
      change s = a at perfect
      rw [perfect] at se
      rw [se] at eq
      nlinarith only [eq, Nat.mul_lt_mul_of_pos_left sb (by omega : 0 < a)]
  · intro pr
    have one : s = 1 := Nat.sum_properDivisors_eq_one_iff_prime.mpr pr
    rw [one, one_mul] at pay
    exact ⟨a, pay⟩

/-- 🤓 A coprime block may itself be composite. If the remaining factor is
nontrivial, the new deficit must still cover the separation bound. -/
theorem recurse {a b : ℕ} (ho : Odd (a*b)) (hn : Nat.Perfect (a*b))
    (hc : a.Coprime b) (ha : 1 < a) (u v : ℕ) (huv : b = u*v) (cop : u.Coprime v) :
    let K := bound b.primeFactors.card
    b + K * (sigma 1 u * (sigma 1 v - v)) ≤ K * (v * (2*u - sigma 1 u)) := by
  have hb : 0 < b := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn.2.ne')
  have eq : sigma 1 a * sigma 1 b = 2*(a*b) := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime hc, sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
  have h4 : ¬ 4 ∣ sigma 1 b := by
    intro h
    have d := h.trans (dvd_mul_left (sigma 1 b) (sigma 1 a))
    rw [eq] at d
    exact ho.not_two_dvd_nat (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) d)
  have ss := more ha
  have sb : sigma 1 b < 2*b := by
    by_contra! h
    have aux := Nat.mul_lt_mul_of_pos_right ss (by omega : 0 < 2*b)
    nlinarith only [eq,aux,Nat.mul_le_mul_left (sigma 1 a) h]
  have hodd : Odd b := ho.of_dvd_nat (dvd_mul_left b a)
  obtain he|sep := separation hodd h4 sb.le
  · exact (sb.ne he.1).elim

  let K := bound b.primeFactors.card
  have lo : b ≤ K * (2*b - sigma 1 b) := by
    have aux : (b:ℚ) ≤ (K:ℚ)*((2*b - sigma 1 b : ℕ):ℚ) := by
      rw [Nat.cast_sub sb.le, Nat.cast_mul, Nat.cast_ofNat]
      exact sep
    exact_mod_cast aux
  have vv : v ≤ sigma 1 v := by
    have pos : 0 < v := Nat.pos_of_ne_zero (right_ne_zero_of_mul (huv ▸ hb.ne' : u*v ≠ 0))
    rcases eq_or_lt_of_le (show 1 ≤ v by omega) with h|h
    · rw [← h]
      norm_num
    · exact (more h).le
  have bridge : 2*b - sigma 1 b + sigma 1 u * (sigma 1 v - v) =
      v * (2*u - sigma 1 u) := by
    rw [Nat.mul_sub, Nat.mul_sub, ← isMultiplicative_sigma.map_mul_of_coprime cop, ← huv]
    have cost : sigma 1 u * v ≤ sigma 1 b := by
      rw [huv,isMultiplicative_sigma.map_mul_of_coprime cop]
      exact Nat.mul_le_mul_left _ vv
    rw [show v*(2*u) = 2*b by rw [huv]; ring, mul_comm v (sigma 1 u)]
    omega
  dsimp only
  rw [← bridge, mul_add]
  exact Nat.add_le_add_right lo _

end OMA.OddLimit

-- Credit: @poprip
theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R3.H2 := by
  refine ⟨?_, fun _ ho hn => OMA.OddLimit.boundedSupport ho hn, ?_⟩
  · intro a b ha hb hc ho hn hs
    exact OMA.OddCut.cut ha hb hc ho hn hs
  · intro a b ha hc ho hn
    exact ⟨OMA.OddLimit.tailMass ho hn hc ha, OMA.OddLimit.finish hn hc ha,
      OMA.OddLimit.recurse ho hn hc ha⟩
