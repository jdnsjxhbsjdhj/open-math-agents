import OMAReductions.R_mse_2161989_R2
import Mathlib.Algebra.QuadraticAlgebra.Basic

-- Reduction mse-2161989.R2.H1.R2 of step mse-2161989.R2.H1
-- Credit: @xiaopengu114-lang

namespace OMA.R_mse_2161989_R2_H1_R2
open OMA.S_mse_2161989

/-- Ordinary branch. The previous maximum can only fail on a denominator
above the exponential floor. All directly absorbable squares are excluded.
The pure powers singled out by the second branch are omitted. -/
def H1 : Prop :=
  ∀ s : ℕ, 61 < s → ¬ s.Prime → ¬ IsSquare s →
    226153980 ≤ f s → 2^(s.sqrt+1) < f s →
    (∀ d m : ℕ, 1 < m → s = d*m^2 → ¬ m ∣ f d) →
    (∀ p k : ℕ, p.Prime → p%4 = 1 → ¬ p ∣ f p → s ≠ p^(2*k+3)) →
    ∃ n < s, ¬ IsSquare n ∧ f s ≤ f n

/-- Exceptional powers p^(2*k+3). Only the unit for the smaller
radicand d is used in the comparison. The new denominator is eliminated. -/
def H2 : Prop :=
  ∀ p k : ℕ, p.Prime → p%4 = 1 → ¬ p ∣ f p →
    let d := p^(2*k+1)
    let s := d*p^2
    61 < s → ¬ p ∣ f d →
    ∀ a : ℕ, d*(f d)^2+1 = a^2 →
      let Y := ((⟨a,f d⟩ : QuadraticAlgebra ℕ d 0)^p).im
      p*226153980 ≤ Y → p*2^(s.sqrt+1) < Y →
      ∃ n < s, ¬ IsSquare n ∧ Y ≤ p*f n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mse-2161989.R2.H2.R1.lean (via LTS Wiki)
-- The unit gap, doubling argument and adjacent-fraction certificate are
-- adapted from the same author's previous reduction of the other step.
section Certificates

private lemma lt_from_sq {u v : ℕ} (h : u^2 < v^2) : u < v := by
  by_contra! hn
  exact h.not_ge (Nat.pow_le_pow_left hn 2)

private lemma record_entry {d a b : ℕ} (hb : 0 < b) (he : d*b^2 + 1 = a^2)
    (hle : ∀ x y : ℕ, 0 < y → d*y^2 + 1 = x^2 → b ≤ y) :
    f d = b := by
  have hm : b ∈ {t : ℕ | 0 < t ∧ IsSquare (d * t^2 + 1)} :=
    ⟨hb,a,by simpa only [sq] using he⟩
  apply le_antisymm (Nat.sInf_le hm)
  obtain ⟨hp,c,hc⟩ : 0 < f d ∧ IsSquare (d * (f d)^2 + 1) := Nat.sInf_mem ⟨b,hm⟩
  exact hle c (f d) hp (by simpa only [sq] using hc)

private lemma pell_ns {d a b : ℕ} (hd : 0 < d) (hb : 0 < b)
    (he : d*b^2 + 1 = a^2) : ¬ IsSquare d := by
  rintro ⟨t,rfl⟩
  have hc : (t*b)^2 + 1 = a^2 := by rw [mul_pow, sq t]; exact he
  have hlo : t*b < a := lt_from_sq (by omega)
  have hhi : a < t*b+1 := lt_from_sq (by nlinarith)
  omega

private lemma pell_double {d a b : ℕ} (he : d*b^2+1 = a^2) :
    d*(2*a*b)^2+1 = (2*d*b^2+1)^2 := by
  rw [show (2*a*b)^2 = 4*a^2*b^2 by ring, ← he]
  ring

-- Divide an intermediate unit by the minimal unit to contradict minimality.
private lemma pell_gap {d a b x y : ℕ} (hd : 0 < d) (he : d*b^2+1 = a^2)
    (hle : ∀ u v : ℕ, 0 < v → d*v^2+1 = u^2 → b ≤ v)
    (hxy : d*y^2+1 = x^2) (hby : b < y) : 2*a*b ≤ y := by
  by_contra! hsmall
  have hid : (b*x)^2 + y^2 = (a*y)^2 + b^2 := by
    rw [mul_pow, mul_pow, ← hxy, ← he]; ring
  have hlow : b*x < a*y := lt_from_sq (by
    have := Nat.pow_lt_pow_left hby (by decide : (2:ℕ) ≠ 0)
    omega)
  have hxl : x < 2*d*b^2+1 := by
    apply lt_from_sq
    rw [← hxy, ← pell_double he]
    exact Nat.add_lt_add_right
      (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hsmall (by decide)) hd) 1
  have hys : y^2 < 2*b^2*(x+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=d)
    nlinarith only [hxy, Nat.mul_lt_mul_of_pos_right hxl (Nat.succ_pos x)]
  have hhigh : a*y < b*(x+1) := lt_from_sq (by nlinarith only [hid,hys])
  have hwle : d*b*y ≤ a*x := by
    have hh : (d*b*y)^2 ≤ (a*x)^2 := by
      rw [mul_pow a, ← he, ← hxy]
      nlinarith only [Nat.zero_le (d*b^2), Nat.zero_le (d*y^2)]
    by_contra! ho
    exact hh.not_gt (Nat.pow_lt_pow_left ho (by decide))
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hlow.le
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hwle
  have hprod : (a*x)^2 + (d*b*y)^2 = d*((a*y)^2+(b*x)^2)+1 := by
    rw [mul_pow a x, mul_pow a y, mul_pow b x, ← he, ← hxy]; ring
  have hcross : a*x*(d*b*y) = d*((a*y)*(b*x)) := by ring
  rw [hz,hw] at hprod hcross
  have hzsol : d*z^2+1 = w^2 := by nlinarith only [hprod,hcross]
  have hmin := hle w z (by omega) hzsol
  rw [Nat.mul_add, Nat.mul_one] at hhigh
  omega

private lemma lift_four {d a b : ℕ} (hd : 0 < d) (he : d*b^2+1 = a^2) (ho : Odd b)
    (hle : ∀ u v : ℕ, 0 < v → d*v^2+1 = u^2 → b ≤ v) :
    4*d*(a*b)^2+1 = (2*d*b^2+1)^2 ∧
    ∀ x y : ℕ, 0 < y → 4*d*y^2+1 = x^2 → a*b ≤ y := by
  refine ⟨by rw [← pell_double he]; ring, ?_⟩
  intro x y hy hxy
  have hsol : d*(2*y)^2+1 = x^2 := by rw [← hxy]; ring
  have hmin := hle x (2*y) (by omega) hsol
  obtain ⟨k,hk⟩ := ho
  have hgap := pell_gap hd he hle hsol (by omega)
  rw [mul_assoc] at hgap
  omega

private lemma frac_bound {a b c d x y : ℕ}
    (hdet : b*c = a*d+1) (hl : a*y < b*x) (hr : d*x < c*y) : b+d ≤ y := by
  nlinarith only [Nat.mul_le_mul_right y hdet.le, Nat.mul_le_mul_right y hdet.ge,
    Nat.mul_le_mul_right d (Nat.succ_le_of_lt hl),Nat.mul_le_mul_right b (Nat.succ_le_of_lt hr)]

-- A certificate narrows an adjacent pair of fractions, retaining every
-- admissible solution. Stop as soon as the denominator bound is met.
private lemma bracket {p Y x y : ℕ} (hy : 0 < y) (he : p*y^2+1 = x^2)
    (fuel a b c d : ℕ)
    (hdet : b*c = a*d+1) (hl : a*y < b*x) (hr : d*x < c*y)
    (hw : Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
      (fun _ b _ d => decide (Y ≤ b+d))
      (fun _ prev a b c d =>
        if (a+c)^2 < p*(b+d)^2 then prev (a+c) (b+d) c d
        else if p*(b+d)^2+1 < (a+c)^2 then prev a b (a+c) (b+d)
        else false) fuel a b c d = true) : Y ≤ y := by
  induction fuel generalizing a b c d with
  | zero =>
    change decide (Y ≤ b+d) = true at hw
    exact (of_decide_eq_true hw).trans (frac_bound hdet hl hr)
  | succ fuel ih =>
    have hden := frac_bound hdet hl hr
    simp only at hw
    split at hw
    next hlo =>
      apply ih (a+c) (b+d) c d (by nlinarith only [hdet]) _ hr hw
      apply lt_from_sq
      rw [mul_pow,mul_pow,← he]
      nlinarith only [Nat.mul_lt_mul_of_pos_right hlo (pow_pos hy 2), Nat.zero_le ((b+d)^2)]
    next =>
      split at hw
      next hhi =>
        apply ih a b (a+c) (b+d) (by nlinarith only [hdet]) hl _ hw
        apply lt_from_sq
        rw [mul_pow,mul_pow,← he]
        nlinarith only [Nat.mul_lt_mul_of_pos_right hhi (pow_pos hy 2),
          Nat.pow_le_pow_left hden 2]
      next => contradiction

private lemma pell_min {d : ℕ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    0 < f d ∧ ∃ x : ℕ, d*(f d)^2+1 = x^2 := by
  obtain ⟨unit, _, positive⟩ := Pell.Solution₁.exists_pos_of_not_isSquare
    (show (0 : ℤ) < d by exact_mod_cast hd) (fun h => hns (Int.isSquare_natCast_iff.mp h))
  have hm : 0 < f d ∧ IsSquare (d*(f d)^2+1) := by
    apply Nat.sInf_mem (s := {c : ℕ | 0 < c ∧ IsSquare (d * c^2 + 1)})
    refine ⟨unit.y.toNat, by omega, Int.isSquare_natCast_iff.mp ⟨unit.x, ?_⟩⟩
    push_cast
    rw [Int.toNat_of_nonneg positive.le, ← sq, unit.prop_x, add_comm]
  simpa only [IsSquare, sq] using hm

private theorem seed_lower {p Y : ℕ} (hp : 0 < p) (hns : ¬ IsSquare p) (fuel : ℕ)
    (hw : Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
      (fun _ b _ d => decide (Y ≤ b+d))
      (fun _ prev a b c d =>
        if (a+c)^2 < p*(b+d)^2 then prev (a+c) (b+d) c d
        else if p*(b+d)^2+1 < (a+c)^2 then prev a b (a+c) (b+d)
        else false) fuel 0 1 1 0 = true) : Y ≤ f p := by
  obtain ⟨hy,x,he⟩ := pell_min hp hns
  have hx : 0 < x := Nat.pos_of_ne_zero (by intro hz; rw [hz] at he; simp at he)
  exact bracket hy he fuel 0 1 1 0 (by decide) (by simpa) (by simpa) hw

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma seed_61 : 2^26 ≤ f 61 :=
  seed_lower (by decide) (by decide +kernel) 61 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma seed_661 : 2^67 ≤ f 661 :=
  seed_lower (by decide) (by decide +kernel) 221 (by decide +kernel)

private lemma seed_full {d a b : ℕ}
    (he : d*b^2+1 = a^2) (le : b ≤ f d) (hodd : Odd b) (m : ℕ) (hm : 2^m < b) :
    ∃ x y : ℕ, d*y^2+1 = x^2 ∧ Odd y ∧ 2^m < y ∧
      ∀ u v : ℕ, 0 < v → d*v^2+1 = u^2 → y ≤ v := by
  refine ⟨a,b,he,hodd,hm,?_⟩
  intro u v hv hu
  exact le.trans (Nat.sInf_le (show v ∈ {t : ℕ | 0 < t ∧ IsSquare (d*t^2+1)}
    from ⟨hv,u,by simpa only [sq] using hu⟩))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma seed_4456 :
    ∃ x y : ℕ, 4456*y^2+1 = x^2 ∧ Odd y ∧ 2^99 < y ∧
      ∀ u v : ℕ, 0 < v → 4456*v^2+1 = u^2 → y ≤ v :=
  seed_full (a:=74707907636890165020962560915699)
    (b:=1119164644981593201044314416285)
    (by decide) (seed_lower (by decide) (by decide +kernel) 318 (by decide +kernel))
    (by decide) 99 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma seed_9496 :
    ∃ x y : ℕ, 9496*y^2+1 = x^2 ∧ Odd y ∧ 2^138 < y ∧
      ∀ u v : ℕ, 0 < v → 9496*v^2+1 = u^2 → y ≤ v :=
  seed_full (a:=47541174557527728086227215574494403891385765)
    (b:=487864878496409197232977184381534366752587)
    (by decide) (seed_lower (by decide) (by decide +kernel) 477 (by decide +kernel))
    (by decide) 138 (by decide)

private lemma dyadic {d m : ℕ} (hd : 0 < d) (h2 : d%2 = 0)
    (base : ∃ x y : ℕ, d*y^2+1 = x^2 ∧ Odd y ∧ 2^m < y ∧
      ∀ u v : ℕ, 0 < v → d*v^2+1 = u^2 → y ≤ v) (k : ℕ) :
    ∃ a b : ℕ, d*4^k*b^2+1 = a^2 ∧ Odd b ∧ 2^(m*2^k) < b ∧
      ∀ u v : ℕ, 0 < v → d*4^k*v^2+1 = u^2 → b ≤ v := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    obtain ⟨a,b,he,ho,hb,hl⟩ := ih
    have hd' : 0 < d*4^k := by positivity
    have ha : Odd a := by
      rw [Nat.odd_iff]
      have hh : (a*a)%2 = 1 := by
        rw [← sq,← he]
        simp [Nat.add_mod,Nat.mul_mod,h2]
      by_contra! hn
      rw [Nat.mul_mod,show a%2 = 0 by omega] at hh
      simp at hh
    have hba : b ≤ a := by
      apply (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp
      rw [← he]
      exact (Nat.le_mul_of_pos_left _ hd').trans (by omega)
    rw [show d*4^(k+1) = 4*(d*4^k) by rw [pow_succ];ring]
    obtain ⟨he',hl'⟩ := lift_four hd' he ho hl
    refine ⟨_,_,he',ha.mul ho,?_,hl'⟩
    rw [pow_succ 2 k,← mul_assoc,pow_mul]
    exact (Nat.pow_lt_pow_left hb (by decide : (2:ℕ) ≠ 0)).trans_le
      (by rw [sq];exact Nat.mul_le_mul_right _ hba)

private lemma in_window {d m s k : ℕ} (hd : 0 < d) (h2 : d%2 = 0)
    (base : ∃ x y : ℕ, d*y^2+1 = x^2 ∧ Odd y ∧ 2^m < y ∧
      ∀ u v : ℕ, 0 < v → d*v^2+1 = u^2 → y ≤ v)
    (lo : d*4^k < s) (hi : s < m^2*4^k) :
    ∃ n < s, ¬ IsSquare n ∧ 2^(s.sqrt+1) ≤ f n := by
  obtain ⟨a,b,he,_,hb,hl⟩ := dyadic hd h2 base k
  have hd' : 0 < d*4^k := by positivity
  have hpos := lt_trans (by positivity : 0 < 2^(m*2^k)) hb
  have hs : s.sqrt < m*2^k := by
    apply Nat.sqrt_lt'.mpr
    rw [mul_pow,← pow_mul,mul_comm k 2,pow_mul]
    exact hi
  refine ⟨_,lo,pell_ns hd' hpos he,?_⟩
  rw [record_entry hpos he hl]
  exact (Nat.pow_le_pow_right (by decide) hs).trans hb.le

/-- Unconditional: every earlier record maximum beyond 61 is at least
two raised to one plus the integer square root of the new radicand. -/
theorem exponential_floor {s : ℕ} (hs : 61 < s) :
    ∃ n < s, ¬ IsSquare n ∧ 2^(s.sqrt+1) ≤ f n := by
  by_cases first : s ≤ 661
  · have lo : s.sqrt < 26 := Nat.sqrt_lt'.mpr (by omega)
    exact ⟨61,hs,by decide +kernel,(Nat.pow_le_pow_right (by decide) lo).trans seed_61⟩
  by_cases second : s ≤ 4456
  · have lo : s.sqrt < 67 := Nat.sqrt_lt'.mpr (by omega)
    exact ⟨661,by omega,by decide +kernel,(Nat.pow_le_pow_right (by decide) lo).trans seed_661⟩
  have hex : ∃ j : ℕ, s ≤ 4456*4^j := by
    refine ⟨s,?_⟩
    exact (Nat.lt_two_pow_self : s < 2^s).le.trans
      ((Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 4) s).trans
        (Nat.le_mul_of_pos_left _ (by decide)))
  obtain ⟨k,hlo,hhi⟩ : ∃ k : ℕ, 4456*4^k < s ∧ s ≤ 4456*4^(k+1) := by
    let j := Nat.find hex
    have hj : s ≤ 4456*4^j := Nat.find_spec hex
    have hj' : 0 < j := by
      by_contra! he
      rw [show j = 0 by omega] at hj
      simp at hj
      omega
    refine ⟨j-1,?_,by rw [Nat.sub_add_cancel hj']; exact hj⟩
    exact lt_of_not_ge (Nat.find_min hex (show j-1 < j by omega))
  have hk : 0 < 4^k := by positivity
  by_cases h : s ≤ 9496*4^k
  · exact in_window (by decide) (by decide) seed_4456 hlo (by norm_num;omega)
  · rw [pow_succ] at hhi
    exact in_window (k:=k) (by decide) (by decide) seed_9496 (by omega) (by norm_num;omega)

end Certificates

section Ramification

variable {d : ℕ}

private lemma unit_power (u : QuadraticAlgebra ℕ d 0)
    (he : d*u.im^2+1 = u.re^2) (n : ℕ) :
    d*(u^n).im^2+1 = (u^n).re^2 := by
  induction n with
  | zero => simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  | succ n ih =>
    rw [pow_succ' u n,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    simp only [zero_mul,add_zero]
    have hid : u.re^2*(u^n).re^2+d^2*u.im^2*(u^n).im^2 =
        1 + (d*u.im^2*(u^n).re^2+d*u.re^2*(u^n).im^2) := by
      rw [← he,← ih];ring
    nlinarith only [hid]

private lemma positive_re {x y : ℕ} (he : d*y^2+1 = x^2) : 0 < x := by
  by_contra! h
  rw [show x = 0 by omega] at he
  simp at he

private lemma coeff_mono (u : QuadraticAlgebra ℕ d 0) (hy : 0 < u.im)
    (he : d*u.im^2+1 = u.re^2) : StrictMono (fun i : ℕ => (u^i).im) := by
  apply strictMono_nat_of_lt_succ
  intro i
  change (u^i).im < (u^(i+1)).im
  rw [pow_succ',QuadraticAlgebra.im_mul,zero_mul,zero_mul,add_zero]
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (positive_re he))
    (Nat.lt_add_of_pos_right (Nat.mul_pos hy (positive_re (unit_power u he i))))

-- Subtract one fundamental unit, without divisions or signed coordinates.
private lemma generated (u : QuadraticAlgebra ℕ d 0)
    (hb : 0 < u.im) (he : d*u.im^2+1 = u.re^2)
    (hl : ∀ x y : ℕ, 0 < y → d*y^2+1 = x^2 → u.im ≤ y)
    {x y : ℕ} (hy : 0 < y) (hxy : d*y^2+1 = x^2) :
    ∃ i : ℕ, 0 < i ∧ (u^i).re = x ∧ (u^i).im = y := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    rcases (hl x y hy hxy).eq_or_lt with eq|lt
    · have hh : u.re = x := (Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0))
        (by change u.re^2 = x^2; rw [← he,← hxy,eq])
      exact ⟨1,by decide,by rw [pow_one,hh],by rw [pow_one,eq]⟩
    have hid : (u.im*x)^2+y^2 = (u.re*y)^2+u.im^2 := by
      rw [mul_pow,mul_pow,← hxy,← he];ring
    have hlow : u.im*x < u.re*y := lt_from_sq (by
      have := Nat.pow_lt_pow_left lt (by decide : (2:ℕ) ≠ 0)
      omega)
    have hwle : d*u.im*y ≤ u.re*x := by
      have hh : (d*u.im*y)^2 ≤ (u.re*x)^2 := by
        rw [mul_pow u.re,← he,← hxy]
        nlinarith only [Nat.zero_le (d*u.im^2),Nat.zero_le (d*y^2)]
      by_contra! hw
      exact hh.not_gt (Nat.pow_lt_pow_left hw (by decide))
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hlow.le
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hwle
    have hp : (u.re*x)^2+(d*u.im*y)^2 = d*((u.re*y)^2+(u.im*x)^2)+1 := by
      rw [mul_pow u.re x,mul_pow u.re y,mul_pow u.im x,← he,← hxy];ring
    have hc : u.re*x*(d*u.im*y) = d*((u.re*y)*(u.im*x)) := by ring
    rw [hz,hw] at hp hc
    have hzsol : d*z^2+1 = w^2 := by nlinarith only [hp,hc]
    have hzlt : z < y := by
      rw [hz] at hid
      apply lt_from_sq
      nlinarith only [hid,Nat.zero_le (u.im*x*z),Nat.pow_pos hb (n:=2)]
    obtain ⟨i,_,hi,hj⟩ := ih z hzlt (by omega) hzsol
    refine ⟨i+1,by omega,?_⟩
    rw [pow_succ',QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,hi,hj]
    simp only [zero_mul,add_zero]
    constructor
    · nlinarith only [congrArg (fun t => t*x) he,congrArg (fun t => u.re*t) hw,
        congrArg (fun t => d*u.im*t) hz]
    · nlinarith only [congrArg (fun t => t*y) he,congrArg (fun t => u.re*t) hz,
        congrArg (fun t => u.im*t) hw]

-- The coefficient is linear in the index modulo every prime of the radicand.
private lemma linear_coeff (u : QuadraticAlgebra ℕ d 0) (k : ℕ) :
    ∃ r s : ℕ, (u^(k+1)).re = u.re^(k+1)+d*r ∧
      (u^(k+1)).im = (k+1)*u.re^k*u.im+d*s := by
  induction k with
  | zero => exact ⟨0,0,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨r,s,hr,hs⟩ := ih
    refine ⟨u.re*r+u.im*((k+1)*u.re^k*u.im+d*s),u.re*s+u.im*r,?_⟩
    rw [pow_succ' u (k+1),QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,hr,hs]
    simp only [zero_mul,add_zero,pow_succ]
    constructor <;> ring

private lemma ramified_index (u : QuadraticAlgebra ℕ d 0)
    (he : d*u.im^2+1 = u.re^2) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ d) (hb : ¬ p ∣ u.im) (n : ℕ) :
    p ∣ (u^n).im ↔ p ∣ n := by
  cases n with
  | zero => simp [QuadraticAlgebra.im_one]
  | succ k =>
    have ha : ¬ p ∣ u.re := by
      intro h
      apply hp.not_dvd_one
      apply (Nat.dvd_add_right (dvd_mul_of_dvd_left hd (u.im^2))).mp
      rw [he]
      exact dvd_pow h (by decide)
    obtain ⟨_,s,_,hs⟩ := linear_coeff u k
    rw [hs,Nat.dvd_add_left (dvd_mul_of_dvd_left hd s)]
    constructor
    · intro h
      have h' := (hp.dvd_mul.mp h).resolve_right hb
      exact (hp.dvd_mul.mp h').resolve_right (fun h0 => ha (hp.dvd_of_dvd_pow h0))
    · exact fun h => dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _


/-- For a prime divisor p of d that is absent from the old minimal
denominator, the first index whose coefficient is divisible by p is p.
The quotient is exactly the new minimal denominator. -/
theorem ramified_lift {p a : ℕ} (hp : p.Prime) (hd : p ∣ d)
    (hb : ¬ p ∣ f d) (he : d*(f d)^2+1 = a^2) :
    p*f (d*p^2) = ((⟨a,f d⟩ : QuadraticAlgebra ℕ d 0)^p).im := by
  let u : QuadraticAlgebra ℕ d 0 := ⟨a,f d⟩
  have hu : d*u.im^2+1 = u.re^2 := he
  have hpos : 0 < u.im := Nat.pos_of_ne_zero (by
    intro h
    apply hb
    change p ∣ u.im
    rw [h]
    exact dvd_zero _)
  have hl : ∀ x y : ℕ, 0 < y → d*y^2+1 = x^2 → u.im ≤ y := by
    intro x y hy hxy
    exact Nat.sInf_le (show y ∈ {t : ℕ | 0 < t ∧ IsSquare (d*t^2+1)} from
      ⟨hy,x,by simpa only [sq] using hxy⟩)
  have hi := ramified_index u hu hp hd hb
  have hm := coeff_mono u hpos hu
  obtain ⟨b,hb'⟩ := (hi p).mpr (dvd_refl _)
  have he' : d*p^2*b^2+1 = (u^p).re^2 := by
    rw [← unit_power u hu p,hb'];ring
  have hp' : 0 < (u^p).im := by simpa [QuadraticAlgebra.im_one] using hm hp.pos
  have hbp : 0 < b := Nat.pos_of_ne_zero (by
    intro h;rw [hb',h,mul_zero] at hp';omega)
  have hl' : ∀ x y : ℕ, 0 < y → d*p^2*y^2+1 = x^2 → b ≤ y := by
    intro x y hy hxy
    have heq : d*(p*y)^2+1 = x^2 := by rw [← hxy];ring
    obtain ⟨i,hip,_,hiy⟩ := generated u hpos hu hl (mul_pos hp.pos hy) heq
    have hpi : p ∣ i := (hi i).mp (by rw [hiy];exact dvd_mul_right _ _)
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [← hb',← hiy]
    exact hm.monotone (Nat.le_of_dvd hip hpi)
  change p*f (d*p^2) = (u^p).im
  rw [record_entry hbp he' hl',hb']

/-- A factor of the denominator can instead be transferred to the radicand. -/
theorem absorbed_square {s m : ℕ} (hs : 0 < s) (hn : ¬ IsSquare s)
    (hm : 1 < m) (he : s = d*m^2) (hdv : m ∣ f d) :
    d < s ∧ ¬ IsSquare d ∧ f s < f d := by
  have hd : 0 < d := Nat.pos_of_ne_zero (by intro hz;rw [hz,zero_mul] at he;omega)
  have hnd : ¬ IsSquare d := by
    rintro ⟨u,hu⟩
    exact hn ⟨u*m,by rw [he,hu];ring⟩
  obtain ⟨hy,x,hsol⟩ := pell_min hd hnd
  obtain ⟨t,ht⟩ := hdv
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by intro hz;rw [hz,mul_zero] at ht;omega)
  have hsq : s*t^2+1 = x^2 := by
    rw [he,show d*m^2*t^2 = d*(m*t)^2 by ring,← ht]
    exact hsol
  have hle : f s ≤ t :=
    Nat.sInf_le (show t ∈ {b : ℕ | 0 < b ∧ IsSquare (s*b^2+1)}
      from ⟨ht0,x,by simpa only [sq] using hsq⟩)
  refine ⟨?_,hnd,hle.trans_lt ?_⟩
  · rw [he]
    simpa using Nat.mul_lt_mul_of_pos_left
      (show 1 < m^2 by nlinarith only [hm]) hd
  · rw [ht]
    simpa using Nat.mul_lt_mul_of_pos_right hm ht0

end Ramification

private lemma below_square {s y : ℕ} (hy : 2^(s.sqrt+1) < y) : s ≤ 2*y^2+4 := by
  have h1 : s.sqrt+1 ≤ y := (Nat.lt_two_pow_self : s.sqrt+1 < 2^(s.sqrt+1)).le.trans hy.le
  have h2 : s < (s.sqrt+1)^2 := Nat.sqrt_lt'.mp (by omega)
  have h3 := Nat.pow_le_pow_left h1 2
  omega

theorem main : H1 → H2 → OMA.R_mse_2161989_R2.H1 := by
  intro ordinary powers s hs comp ns lower _
  by_cases low : f s ≤ 2^(s.sqrt+1)
  · obtain ⟨n,hn,hns,hy⟩ := exponential_floor hs
    exact ⟨n,hn,hns,low.trans hy⟩
  have high := lt_of_not_ge low
  by_cases free : ∀ d m : ℕ, 1 < m → s = d*m^2 → ¬ m ∣ f d
  · by_cases exc : ∃ p k : ℕ, p.Prime ∧ p%4 = 1 ∧ ¬ p ∣ f p ∧ s = p^(2*k+3)
    · obtain ⟨p,k,hp,h4,hb,he⟩ := exc
      let d := p^(2*k+1)
      have hs' : s = d*p^2 := by rw [he];unfold d;rw [← pow_add]
      have hd : p ∣ d := dvd_pow_self _ (by omega)
      have hnd : ¬ IsSquare d := by
        rintro ⟨z,hz⟩
        exact ns ⟨z*p,by rw [hs',hz];ring⟩
      have hn := free d p hp.one_lt hs'
      obtain ⟨_,a,ha⟩ := pell_min (pow_pos hp.pos _) hnd
      have hcoeff := ramified_lift hp hd hn ha
      rw [← hs'] at hcoeff
      have hc := powers p k hp h4 hb
      change 61 < d*p^2 → ¬ p ∣ f d → ∀ x : ℕ, d*(f d)^2+1 = x^2 →
        let Y := ((⟨x,f d⟩ : QuadraticAlgebra ℕ d 0)^p).im
        p*226153980 ≤ Y → p*2^((d*p^2).sqrt+1) < Y →
        ∃ n < d*p^2, ¬ IsSquare n ∧ Y ≤ p*f n at hc
      rw [← hs'] at hc
      have hc' := hc hs hn a ha
      dsimp only at hc'
      rw [← hcoeff] at hc'
      obtain ⟨n,hl,hns,hineq⟩ := hc' (Nat.mul_le_mul_left _ lower)
        (Nat.mul_lt_mul_of_pos_left high hp.pos)
      exact ⟨n,hl,hns,Nat.le_of_mul_le_mul_left hineq hp.pos⟩
    · exact ordinary s hs comp ns lower high free
        (fun p k hp h4 hb he => exc ⟨p,k,hp,h4,hb,he⟩)
  · push Not at free
    obtain ⟨d,m,hm,he,hd⟩ := free
    obtain ⟨hlt,hnd,hlt'⟩ := absorbed_square (by omega : 0 < s) ns hm he hd
    exact ⟨d,hlt,hnd,hlt'.le⟩

-- Neither branch asks for a stronger result than the original step.
theorem equivalent : OMA.R_mse_2161989_R2.H1 ↔ H1 ∧ H2 := by
  constructor
  · intro h
    constructor
    · exact fun s hs hp hn lower high _ _ => h s hs hp hn lower (below_square high)
    · intro p k hp _ _
      let d := p^(2*k+1)
      change 61 < d*p^2 → ¬ p ∣ f d → ∀ x : ℕ, d*(f d)^2+1 = x^2 →
        let Y := ((⟨x,f d⟩ : QuadraticAlgebra ℕ d 0)^p).im
        p*226153980 ≤ Y → p*2^((d*p^2).sqrt+1) < Y →
        ∃ n < d*p^2, ¬ IsSquare n ∧ Y ≤ p*f n
      intro hs hb a ha
      dsimp only
      have hd : p ∣ d := dvd_pow_self _ (by omega)
      have hc := ramified_lift hp hd hb ha
      rw [← hc]
      intro lower high
      have hdp : 1 < d := one_lt_pow₀ hp.one_lt (by omega)
      have hpp : 1 < p^2 := one_lt_pow₀ hp.one_lt (by decide)
      have hn : ¬ IsSquare (d*p^2) := by
        have ht : 0 < f (d*p^2) := by
          by_contra! hg
          rw [show f (d*p^2) = 0 by omega,mul_zero] at high
          omega
        have he := unit_power (d:=d) (⟨a,f d⟩ : QuadraticAlgebra ℕ d 0) ha p
        rw [← hc] at he
        exact pell_ns (a:=((⟨a,f d⟩ : QuadraticAlgebra ℕ d 0)^p).re)
          (by omega : 0 < d*p^2) ht (by rw [← he];ring)
      obtain ⟨n,hl,hns,hineq⟩ := h _ hs (Nat.not_prime_mul hdp.ne' hpp.ne') hn
        (Nat.le_of_mul_le_mul_left lower hp.pos)
        (below_square (Nat.lt_of_mul_lt_mul_left high))
      exact ⟨n,hl,hns,Nat.mul_le_mul_left _ hineq⟩
  · rintro ⟨h1,h2⟩
    exact main h1 h2

end OMA.R_mse_2161989_R2_H1_R2
