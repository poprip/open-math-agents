import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R2_H1_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @poprip
open ArithmeticFunction Finset
namespace OMA.ThreeRepunit

/- Each positive solution of 3y² − 2x² = 1 is at most one Pell step from
a cube. The three alternatives keep track of the offset from that cube. -/
set_option maxHeartbeats 1600000 in
lemma pellOffsets (b : ℕ) (x y : ℤ) (hx : 0 < x) (hy : 0 < y)
    (hb : y ≤ b) (h : 3*y^2 = 2*x^2 + 1) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ 3*v^2 = 2*u^2 + 1 ∧
      let X := 2*u^3 + 9*u*v^2
      let Y := 6*u^2*v + 3*v^3
      (x = 5*X - 6*Y ∧ y = 5*Y - 4*X) ∨ (x = X ∧ y = Y) ∨
      (x = 5*X + 6*Y ∧ y = 5*Y + 4*X) := by
  induction b generalizing x y with
  | zero => omega
  | succ b ih =>
    by_cases small : y = 1
    · have h1 : x = 1 := by nlinarith
      subst x
      subst y
      exact ⟨1, 1, by decide, by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩
    have big : 3 ≤ y := by
      by_contra hb'
      have h2 : y = 2 := by omega
      rw [h2] at h
      omega
    have hxp : 0 < 5*x - 6*y := by
      by_contra hh
      have hh' : (5*x)^2 ≤ (6*y)^2 := by
        apply pow_le_pow_left₀ <;> omega
      nlinarith
    have hyp : 0 < 5*y - 4*x := by
      by_contra hh
      have hh' : (5*y)^2 ≤ (4*x)^2 := by
        apply pow_le_pow_left₀ <;> omega
      nlinarith
    have hlt : 5*y - 4*x ≤ b := by omega
    obtain ⟨u,v,hu,hv,he,hcase⟩ :=
      ih (5*x - 6*y) (5*y - 4*x) hxp hyp hlt (by nlinarith)
    dsimp only at hcase
    rcases hcase with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact ⟨u,v,hu,hv,he,Or.inr (Or.inl ⟨by linarith, by linarith⟩)⟩
    · exact ⟨u,v,hu,hv,he,Or.inr (Or.inr ⟨by linarith, by linarith⟩)⟩
    · refine ⟨5*u + 6*v, 4*u + 5*v, by omega, by omega, by nlinarith, Or.inl ⟨?_,?_⟩⟩
      · linarith
      · linarith

lemma pellThree (x y : ℤ) (hx : 0 < x) (hy : 0 < y)
    (h : 3*y^2 = 2*x^2 + 1) (hd : 3 ∣ y) :
    ∃ v : ℕ, 0 < v ∧ y = 3 * (v : ℤ) * (4*(v : ℤ)^2 - 1) := by
  obtain ⟨u,v,hu,hv,he,hcase⟩ := pellOffsets y.toNat x y hx hy (by omega) h
  have hn : ¬ 3 ∣ x := by
    rintro ⟨t, rfl⟩
    have heq : 3 * (y^2 - 6*t^2) = 1 := by linarith
    omega
  have hY : 3 ∣ 6*u^2*v + 3*v^3 := ⟨2*u^2*v + v^3, by ring⟩
  dsimp only at hcase
  rcases hcase with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  · omega
  · refine ⟨v.toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg hv.le]
    linarith [congrArg (fun z : ℤ => z * (3*v)) he]
  · omega

lemma powThreeDivisor {m a : ℕ} (h : a ∣ 3^m) : a = 1 ∨ 3 ∣ a := by
  obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp h
  cases k with
  | zero => exact Or.inl rfl
  | succ k => exact Or.inr (dvd_pow_self _ (by omega))

lemma pellPower (m x : ℕ) (h : 3*(3^m)^2 = 2*x^2+1) : m = 0 ∨ m = 2 := by
  by_cases hm : m = 0
  · exact Or.inl hm
  have hx : 0 < x := by
    have hp : 0 < (3:ℕ)^m := by positivity
    nlinarith
  obtain ⟨v,hv,he⟩ := pellThree x ((3:ℕ)^m : ℕ) (by exact_mod_cast hx)
    (by positivity) (by exact_mod_cast h) (by exact_mod_cast (dvd_pow_self 3 hm))
  have hs : 1 ≤ 4*v^2 := by nlinarith
  have hnat : 3^m = 3 * v * (4*v^2-1) := by
    zify [hs]
    exact he
  have hv1 : v = 1 := by
    rcases powThreeDivisor (m := m) (a := v) (by rw [hnat]; exact dvd_mul_of_dvd_left (dvd_mul_left v 3) _) with h1 | h3
    · exact h1
    rcases powThreeDivisor (m := m) (a := 4*v^2-1)
      (by rw [hnat]; exact dvd_mul_left _ _) with h1 | h3'
    · exfalso
      have : 3 ≤ 4*v^2-1 := by
        have : 4 ≤ 4*v^2 := by nlinarith
        omega
      omega
    have : 3 ∣ 4*v^2 := dvd_mul_of_dvd_right (dvd_pow h3 (by decide : 2 ≠ 0)) 4
    omega
  subst v
  right
  exact Nat.pow_right_injective (by decide : 1 < 3) (show 3^m = 3^2 by simpa using hnat)

theorem squareThree {e : ℕ} (he : Even e) (hs : IsSquare (sigma 1 (3^e))) :
    e = 0 ∨ e = 4 := by
  obtain ⟨m, hm⟩ := he
  obtain ⟨x, hx⟩ := hs
  rw [sigma_one_apply_prime_pow Nat.prime_three] at hx
  have h := geom_sum_mul_add (2 : ℕ) (e + 1)
  change (∑ i ∈ range (e+1), (3 : ℕ)^i) * 2 + 1 = 3^(e+1) at h
  rw [hx, pow_succ, show e = m*2 by omega, pow_mul] at h
  have := pellPower m x (by nlinarith)
  omega

-- For odd inputs each divisor contributes one modulo two.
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

lemma repunit (e : ℕ) : sigma 1 (3^e) * 2 + 1 = 3^(e+1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_three]
  exact geom_sum_mul_add (2 : ℕ) (e+1)

lemma oddRepunit {e : ℕ} (he : Even e) : Odd (sigma 1 (3^e)) := by
  have h := repunit e
  obtain ⟨m, hm⟩ := he
  have hm4 : 3^(e+1) % 4 = 3 := by
    rw [show e+1 = 2*m+1 by omega, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  rw [Nat.odd_iff]
  omega

lemma oneSquare {a b k e : ℕ} (ho : Odd (a*b)) (hk : Odd k)
    (h : sigma 1 a * sigma 1 b ∣ 2 * 3^e * k) :
    IsSquare a ∨ IsSquare b := by
  by_cases ha : Odd (sigma 1 a)
  · exact Or.inl (squareOfOddSum (ho.of_dvd_nat (dvd_mul_right _ _)) ha)
  by_cases hb : Odd (sigma 1 b)
  · exact Or.inr (squareOfOddSum (ho.of_dvd_nat (dvd_mul_left _ _)) hb)
  have ha2 : 2 ∣ sigma 1 a := by rw [Nat.odd_iff] at ha; omega
  have hb2 : 2 ∣ sigma 1 b := by rw [Nat.odd_iff] at hb; omega
  have bad := (mul_dvd_mul ha2 hb2).trans h
  rw [mul_assoc 2] at bad
  exact False.elim (((by decide : Odd (3:ℕ)).pow.mul hk).not_two_dvd_nat
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) bad))

lemma splitSquare {a b k e : ℕ} (he : Even e) (hk : Odd k)
    (hs : sigma 1 (3^e) = a*b) (hc : Nat.Coprime a b)
    (h : sigma 1 (sigma 1 (3^e)) * sigma 1 k = 2 * 3^e * k) :
    IsSquare a ∨ IsSquare b := by
  have ho := oddRepunit he
  rw [hs] at ho h
  rw [isMultiplicative_sigma.map_mul_of_coprime hc] at h
  exact oneSquare ho hk ⟨_, h.symm⟩

lemma betweenSquares {a t : ℕ} (h1 : t^2 < a) (h2 : a < (t+1)^2) :
    ¬ IsSquare a := by
  rintro ⟨x, rfl⟩
  rcases le_or_gt x t with h | h
  · nlinarith
  · have := pow_le_pow_left' (show t+1 ≤ x by omega) 2
    nlinarith

lemma threeLength {e k : ℕ} (he : Even e) (hk : Odd k) (hl : 3 ∣ e+1)
    (h : sigma 1 (sigma 1 (3^e)) * sigma 1 k = 2 * 3^e * k) : e = 2 := by
  obtain ⟨d,hd⟩ := hl
  obtain ⟨f,rfl⟩ : ∃ f, d = f+1 := ⟨d-1, by omega⟩
  have hf : Even f := by rw [Nat.even_iff] at he ⊢; omega
  let a := sigma 1 (3^f)
  let x := 3^(f+1)
  have hx : x = a*2+1 := (repunit f).symm
  have hs : sigma 1 (3^e) = a * (x^2+x+1) := by
    have hh := repunit e
    rw [hd, mul_comm 3, pow_mul] at hh
    change sigma 1 (3^e) * 2 + 1 = x^3 at hh
    rw [hx] at hh ⊢
    linarith
  have hc : Nat.Coprime a (x^2+x+1) := by
    have ha3 : ¬3 ∣ a := by
      have hh : 3 ∣ x := dvd_pow_self 3 (by omega)
      omega
    rw [hx, show (a*2+1)^2 + (a*2+1)+1 = 3 + (4*a+6)*a by ring,
      Nat.coprime_add_mul_right_right]
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr ha3).symm
  have hx0 : 0 < x := by unfold x; positivity
  have ha := (splitSquare he hk hs hc h).resolve_right
    (betweenSquares (t := x) (by omega) (by nlinarith))
  rcases squareThree hf ha with hf0 | hf4
  · omega
  have he14 : e = 14 := by omega
  subst e
  have h14 : sigma 1 (3^14) = 13 * 551881 := by
    have hr := repunit 14
    norm_num at hr ⊢
    omega
  rcases splitSquare he hk h14 (by decide) h with h1 | h2
  · exact False.elim (betweenSquares (t := 3) (by decide) (by decide) h1)
  · exact False.elim (betweenSquares (t := 742) (by decide) (by decide) h2)

end OMA.ThreeRepunit

open OMA.ThreeRepunit
theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R2_H1_R1.H1 := by
  intro e k s hpos he hk h
  refine ⟨fun hl => threeLength he hk hl h, ?_⟩
  intro h4
  have hs : Odd s := oddRepunit he
  have alt := oneSquare (hs.mul hk) hk (e := e) (dvd_of_eq h)
  exact alt.resolve_left (fun hsq => (squareThree he hsq).elim hpos.ne' h4)

