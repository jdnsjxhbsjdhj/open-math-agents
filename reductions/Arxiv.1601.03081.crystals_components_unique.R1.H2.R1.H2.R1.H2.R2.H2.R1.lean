import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
The quotient bound limits the determinant to three possibilities for the larger
quotient at each fixed triple of the other parameters. For large half-sum gcd,
cancel the common divisor of the smaller components. The difference of their
normalized squares gives an integer scale for the linear equations. Substituting
those equations into the product identity gives a binary quadratic equation.
-/

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1

private theorem recover {S n R : ℕ} (h : R^2+n=S^2) :
    (S-R)*(S+R)=n ∧ (S-R)+(S+R)=2*S ∧ S-R ≤ S+R := by
  have hle : R ≤ S := by
    by_contra! hlt
    have hp := Nat.pow_lt_pow_left hlt (by decide : (2 : ℕ) ≠ 0)
    omega
  have hr : S-R+R=S := Nat.sub_add_cancel hle
  refine ⟨?_, by omega, by omega⟩
  nlinarith only [h, congrArg (fun v : ℕ => v*(S+R)) hr]

private theorem determinant_linear {A e k p q X Y : ℕ} (he : 0 < e)
    (hd : e+p*q*k^2=A^2)
    (hX : e*X=p*(A+k*q)) (hY : e*Y=q*(A+k*p)) :
    A*X=p*(k*Y+1) ∧ A*Y=q*(k*X+1) := by
  have hd' : (e : ℤ)+p*q*(k : ℤ)^2=(A : ℤ)^2 := by exact_mod_cast hd
  have hX' : (e : ℤ)*X=p*((A : ℤ)+k*q) := by exact_mod_cast hX
  have hY' : (e : ℤ)*Y=q*((A : ℤ)+k*p) := by exact_mod_cast hY
  constructor
  · apply Nat.eq_of_mul_eq_mul_left he
    exact_mod_cast (show (e : ℤ)*(A*X)=e*(p*(k*Y+1)) by
      linear_combination (A : ℤ)*hX' - (p*k : ℤ)*hY' - (p : ℤ)*hd')
  · apply Nat.eq_of_mul_eq_mul_left he
    exact_mod_cast (show (e : ℤ)*(A*Y)=e*(q*(k*X+1)) by
      linear_combination (A : ℤ)*hY' - (q*k : ℤ)*hX' - (q : ℤ)*hd')

private theorem sum_differences {A X Y x y g z m : ℕ}
    (hm : A*m + x^2=y^2) (hX : A*X=g*x+y*z) (hY : A*Y=g*y+x*z)
    (hA : 0 < A) :
    g*m+x*X=y*Y ∧ z*m+x*Y=y*X := by
  constructor
  · apply Nat.eq_of_mul_eq_mul_left hA
    linear_combination g*hm + x*hX - y*hY
  · apply Nat.eq_of_mul_eq_mul_left hA
    linear_combination z*hm + x*hY - y*hX

private theorem norm_identity {A k m X Y x y g z : ℕ}
    (hxy : x ≤ y) (hYX : 0 < Y) (hXY : Y ≤ X)
    (hg : g*m+x*X=y*Y) (hz : z*m+x*Y=y*X)
    (hprod : A*k*X*Y=g*z*x*y+1) :
    A*k*m^2 ≤ x*y*(y-x)^2+m^2 ∧
    A*k*m^2*X*Y + (x*y)^2*(X-Y)^2 = x*y*(y-x)^2*X*Y+m^2 := by
  have hg' : (g : ℤ)*m = y*(Y : ℤ)-x*X := by
    have h : (g : ℤ)*m+x*X=(y : ℤ)*Y := by exact_mod_cast hg
    linarith only [h]
  have hz' : (z : ℤ)*m = y*(X : ℤ)-x*Y := by
    have h : (z : ℤ)*m+x*Y=(y : ℤ)*X := by exact_mod_cast hz
    linarith only [h]
  have hp' : (A : ℤ)*k*X*Y=g*z*x*y+1 := by exact_mod_cast hprod
  have htotal : (A : ℤ)*k*m^2*X*Y + (x*y)^2*(X-Y)^2 =
      x*y*(y-x)^2*X*Y+m^2 := by
    calc
      _ = (g*m : ℤ)*(z*m)*x*y+m^2 + (x*y)^2*(X-Y)^2 := by
        linear_combination (m : ℤ)^2*hp'
      _ = _ := by rw [hg', hz']; ring
  have hbound : (A : ℤ)*k*m^2 ≤ x*y*(y-x)^2+m^2 := by
    by_contra! hh
    have hXY1 : (1 : ℤ) ≤ X*Y := by
      exact_mod_cast (show 1 ≤ X*Y from Nat.mul_pos (hYX.trans_le hXY) hYX)
    have hmul := mul_le_mul_of_nonneg_left hXY1
      (show 0 ≤ (A : ℤ)*k*m^2-x*y*(y-x)^2 by nlinarith only [hh, sq_nonneg (m : ℤ)])
    have hsq : (0 : ℤ) ≤ (x*y)^2*(X-Y)^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    nlinarith only [hh, hmul, hsq, htotal]
  rw [← Nat.cast_sub hxy] at hbound htotal
  rw [← Nat.cast_sub hXY] at htotal
  exact ⟨by exact_mod_cast hbound, by exact_mod_cast htotal⟩

private theorem quotient_le_half {a b r p : ℕ} (ha : 1 < a) (hab : a ≤ b)
    (hoa : Odd a) (hob : Odd b) (hr : a*b+1 = r*(a+b))
    (hp : a+b = p*(r+1)) : p ≤ r+1 := by
  obtain ⟨i,hi⟩ := hoa
  obtain ⟨j,hj⟩ := hob
  have hi1 : 1 ≤ i := by omega
  have hj1 : 1 ≤ j := by omega
  have hfac : (a+1)*(b+1) = (r+1)*(a+b) := by nlinarith only [hr]
  have heq : (a+b)^2 = p*((a+1)*(b+1)) := by
    rw [hfac]
    calc
      (a+b)^2 = (p*(r+1))*(a+b) := by rw [← hp]; ring
      _ = _ := by ring
  have hscaled : (i+j+1)^2 = p*(i+1)*(j+1) := by
    rw [hi,hj] at heq
    nlinarith only [heq]
  have hd : j+1 ∣ (i+j+1)^2 := ⟨p*(i+1), by rw [hscaled]; ring⟩
  have he : (i+j+1)^2 = i^2+(j+1)*(2*i+(j+1)) := by ring
  rw [he] at hd
  obtain ⟨w,hw⟩ :=
    (Nat.dvd_add_iff_left (dvd_mul_right (j+1) (2*i+(j+1)))).mpr hd
  have hsum : p*(i+1) = w+2*i+(j+1) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < j+1 by omega)
    linear_combination -hscaled + hw + he
  have hw1 : 1 ≤ w := by
    by_contra! hl
    have hz : w = 0 := by omega
    rw [hz, mul_zero] at hw
    nlinarith only [hw,hi1]
  have hbound : w+(j+1) ≤ i^2+1 := by
    have hmul := Nat.mul_le_mul_left j hw1
    nlinarith only [hmul,hw]
  have hpu : p ≤ i+1 := by
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < i+1 by omega)
    nlinarith only [hsum,hbound]
  have hsmall : a+1 ≤ 2*(r+1) := by
    have h := Nat.mul_le_mul_left (r+1) (show a+b ≤ 2*(b+1) by omega)
    rw [← hfac] at h
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < b+1 by omega)
    simpa only [Nat.mul_assoc, Nat.mul_comm 2 (r+1)] using h
  exact hpu.trans (by omega)


/-- Bound the determinant using the smaller component of the first pair. -/
private theorem determinant_near {A k p q X Y e : ℕ}
    (hY : Y < X) (hk : 0 < k) (hp : 5 ≤ p)
    (hAX : A*X=p*(k*Y+1)) (heY : e*Y=q*(A+k*p))
    (hpY : p ≤ k*Y+1) (hdet : e+p*q*k^2=A^2) :
    A^2 ≤ (p+3)*q*k^2 := by
  have hstep : k*Y+1 ≤ k*X := by
    have := Nat.mul_lt_mul_of_pos_left hY hk
    omega
  have hAp : A ≤ k*p := by
    have hmul := Nat.mul_le_mul_left p hstep
    rw [← hAX] at hmul
    apply Nat.le_of_mul_le_mul_right _ (show 0 < X by omega)
    simpa only [← mul_assoc, mul_comm p k] using hmul
  have hE : e*(p-1) ≤ 2*p*(q*k^2) := calc
    _ ≤ e*(k*Y) := Nat.mul_le_mul_left e (by omega)
    _ = (k*q)*(A+k*p) := by
      calc
        e*(k*Y) = k*(e*Y) := by ring
        _ = (k*q)*(A+k*p) := by rw [heY]; ring
    _ ≤ (k*q)*(k*p+k*p) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have hsmall : e ≤ 3*(q*k^2) := by
    by_contra! h
    have hlt := Nat.mul_lt_mul_of_pos_right h (show 0 < p-1 by omega)
    have hle := Nat.mul_le_mul_right (q*k^2) (show 2*p ≤ 3*(p-1) by omega)
    rw [show (3*(q*k^2))*(p-1) = (3*(p-1))*(q*k^2) by ring] at hlt
    omega
  rw [show (p+3)*q*k^2=p*q*k^2+3*(q*k^2) by ring]
  omega

/-- Unit separation of the half-sums with unit odd cofactor is impossible. -/
private theorem gap_one_impossible {A Y q a b n : ℤ}
    (hA : 128 < A) (hY : 0 < Y) (hq : 4 ≤ q)
    (ha : 0 < a) (hgap : 6 ≤ b-a) (hord : 2*b ≤ A*Y)
    (hAY : A*Y=q*(Y+2)) (hN : n+1=A*(Y+1)*Y)
    (haN : a*(A*(Y+1)-a)=n) (hbN : b*(A*Y-b)=n) : False := by
  have hA0 : 0 < A := by omega
  have hb : 0 < b := by omega
  have hsum : 0 < A*Y := mul_pos hA0 hY
  have hn : 0 ≤ n := by
    rw [← hbN]
    exact mul_nonneg hb.le (by linarith only [hord, hb])
  have hq5 : 5 ≤ q := by
    by_contra! h
    have hq4 : q = 4 := by omega
    rw [hq4] at hAY
    have hsum' := mul_lt_mul_of_pos_right (show (12 : ℤ) < A by omega) hY
    nlinarith only [hAY, hsum', hY]
  have hn5 : 5*n < (A*Y)^2 := by
    have hle := mul_le_mul_of_nonneg_right hq5 hn
    have hpos := mul_pos hsum (show 0 < q by omega)
    have h₁ := congrArg (fun u : ℤ => u*(A*Y)) hAY
    have h₂ := congrArg (fun u : ℤ => q*u) hN
    nlinarith only [hle,hpos,h₁,h₂,hq]
  have hbThin : 3*b < A*Y := by
    by_contra! h
    have hmul := mul_nonneg (show 0 ≤ 3*b-A*Y by omega)
      (show 0 ≤ 2*A*Y-3*b by linarith only [hord,hb])
    nlinarith only [hmul,hbN,hn5,sq_nonneg (A*Y)]
  have haThin : 3*a < A*Y := by linarith only [hbThin,hgap]
  have haY : 2*a < 3*Y := by
    have hsum₁ : 0 < A*(Y+1) := mul_pos hA0 (by omega)
    have hmul := mul_pos ha (show 0 < A*(Y+1)-3*a by nlinarith only [haThin,hA0])
    have hp : 0 < (3*Y-2*a)*(A*(Y+1)) := by nlinarith only [haN,hN,hmul]
    by_contra! h
    exact (not_le_of_gt hp) (mul_nonpos_of_nonpos_of_nonneg (by omega) hsum₁.le)
  have hd : (b-a)*(A*Y-a-b)=A*a := by linear_combination hbN-haN
  have hlow := mul_le_mul_of_nonneg_right hgap
    (show 0 ≤ A*Y-a-b by linarith only [haThin,hbThin,hsum])
  have hhigh := mul_lt_mul_of_pos_left haY hA0
  nlinarith only [hd,hlow,hhigh,haThin,hbThin,hsum]


private theorem normalized_diagonals {A k X Y g z x y : ℕ}
    (hX : A*X=g*x+y*z) (hY : A*Y=g*y+x*z)
    (hXY : X.Coprime Y) (hxy : x < y) (hg : 0 < g)
    (horder : g*y ≤ x*z) (hprod : A*k*X*Y=g*z*x*y+1) :
    g.Coprime z ∧ A ∣ z^2-g^2 := by
  have hNcop : (A*k*X*Y).Coprime (g*z*x*y) := by
    rw [hprod]
    simp [Nat.Coprime]
  have hAdiv : A ∣ A*k*X*Y := ⟨k*X*Y, by ring⟩
  have hAy : A.Coprime y :=
    (hNcop.of_dvd_left hAdiv).of_dvd_right (dvd_mul_left _ _)
  constructor
  · let j := g.gcd z
    have hjg : j ∣ g := Nat.gcd_dvd_left g z
    have hjz : j ∣ z := Nat.gcd_dvd_right g z
    have hjX : j ∣ A*X := by
      rw [hX]
      exact dvd_add (dvd_mul_of_dvd_left hjg _) (dvd_mul_of_dvd_right hjz _)
    have hjY : j ∣ A*Y := by
      rw [hY]
      exact dvd_add (dvd_mul_of_dvd_left hjg _) (dvd_mul_of_dvd_right hjz _)
    have hjA : j ∣ A := by
      have h := Nat.dvd_gcd hjX hjY
      rwa [Nat.gcd_mul_left,hXY.gcd_eq_one,mul_one] at h
    have hjN : j ∣ g*z*x*y :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hjg _) _) _
    have h := (hNcop.of_dvd_left (hjA.trans hAdiv)).of_dvd_right hjN
    change j = 1
    simpa using h.gcd_eq_one
  · have hgz : g ≤ z := by
      by_contra! h
      have h₁ := Nat.mul_lt_mul_of_pos_left hxy hg
      have h₂ := Nat.mul_le_mul_left x h.le
      rw [mul_comm x g] at h₂
      omega
    have h₁ : A ∣ z*(g*x+y*z) := by rw [← hX]; exact ⟨z*X, by ring⟩
    have h₂ : A ∣ g*(g*y+x*z) := by rw [← hY]; exact ⟨g*Y, by ring⟩
    have he : z*(g*x+y*z)=g*(g*y+x*z)+y*(z^2-g^2) := by
      have hsub := Nat.sub_add_cancel (Nat.pow_le_pow_left hgz 2)
      linear_combination -congrArg (fun d : ℕ => y*d) hsub
    have h := Nat.dvd_sub h₁ h₂
    rw [he,Nat.add_sub_cancel_left] at h
    exact hAy.dvd_mul_left.mp h


def H1 : Prop :=
  ∀ D k p q : ℕ, 32 < D → D ≤ 128 → k % 2 = 1 → 4 ≤ q → q < p →
    k*q < 2*D → p*q*k^2 < (2*D)^2 → (2*D)^2 ≤ (p+3)*q*k^2 → ¬ (
    let A := 2*D
    let e := A^2-p*q*k^2
    let u := p*(A+k*q)
    let v := q*(A+k*p)
    let X := u/e
    let Y := v/e
    let s := D*X
    let t := D*Y
    let n := A*k*X*Y-1
    let R := (s^2-n).sqrt
    let T := (t^2-n).sqrt
    let a := s-R
    let b := t-T
    let g := a.gcd b
    0 < e ∧ u % e = 0 ∧ v % e = 0 ∧ X.gcd Y = 1 ∧
      R^2+n=s^2 ∧ T^2+n=t^2 ∧ 1 < g ∧ 3*g ≤ a ∧ a < b ∧ A ∣ (b/g)^2-(a/g)^2)

def H2 : Prop :=
  ∀ D k x y m X Y p q g z : ℕ,
    128 < D → k % 2 = 1 → 3 ≤ x → 17 ≤ y → x < y →
    x % 2 = 1 → y % 2 = 1 → x.Coprime y →
    0 < m → (2*D)*m+x^2=y^2 →
    0 < Y → Y < X → X.Coprime Y →
    4 ≤ q → q < p → ¬ IsSquare (p*q) → p ≤ k*Y+1 → 2 ≤ k*(X-Y) →
    (2*D)*X=p*(k*Y+1) → (2*D)*Y=q*(k*X+1) →
    1 < g → g*y ≤ x*z → g.Coprime z → (2*D) ∣ z^2-g^2 →
    g*m+x*X=y*Y → z*m+x*Y=y*X →
    (2*D)*k*m^2 ≤ x*y*(y-x)^2+m^2 →
    (2*D)*k*m^2*X*Y + (x*y)^2*(X-Y)^2=x*y*(y-x)^2*X*Y+m^2 → False

theorem main : H1 → H2 → OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2.H2 := by
  intro hfinite hh D k p q hDlo hk hq hqp hkq hdet hns hc
  let A := 2*D
  let e := A^2-p*q*k^2
  let X := p*(A+k*q)/e
  let Y := q*(A+k*p)/e
  let s := D*X
  let t := D*Y
  let n := A*k*X*Y-1
  let R := (s^2-n).sqrt
  let T := (t^2-n).sqrt
  let a := s-R
  let b := t-T
  let g := a.gcd b
  let x := a/g
  let y := b/g
  change 0 < e ∧ p*(A+k*q)%e=0 ∧ q*(A+k*p)%e=0 ∧ X.gcd Y=1 ∧
    R^2+n=s^2 ∧ T^2+n=t^2 ∧ 1 < g ∧ 3*g ≤ a ∧ a < b ∧ A ∣ y^2-x^2 at hc
  obtain ⟨he, hu, hv, hXYcop, hR, hT, hg, hamin, hab, hdiff⟩ := hc
  have hA : 0 < A := by dsimp [A]; omega
  have heX : e*X=p*(A+k*q) := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hu)
  have heY : e*Y=q*(A+k*p) := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hv)
  have hY : 0 < Y := by
    apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero, mul_zero] at heY
    exact (Nat.mul_ne_zero (by omega) (by omega)) heY.symm
  have hYX : Y < X := by
    apply Nat.lt_of_mul_lt_mul_left (a := e)
    rw [heX, heY]
    have hpA := Nat.mul_lt_mul_of_pos_left hqp hA
    nlinarith only [hpA]
  obtain ⟨hAX, hAY⟩ := determinant_linear he (Nat.sub_add_cancel hdet.le) heX heY
  have hN : A*k*X*Y=n+1 := by
    dsimp [n]
    have : 0 < A*k*X*Y :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hA (by omega)) (hY.trans hYX)) hY
    omega
  obtain ⟨haN, haS, haOrd⟩ := recover hR
  obtain ⟨hbN, hbS, hbOrd⟩ := recover hT
  change a*(s+R)=n at haN
  change b*(t+T)=n at hbN
  change a+(s+R)=2*s at haS
  change b+(t+T)=2*t at hbS
  change a ≤ s+R at haOrd
  change b ≤ t+T at hbOrd
  have hg0 : 0 < g := by omega
  have hga : g*x=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hgb : g*y=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hcop : x.Coprime y := Nat.coprime_div_gcd_div_gcd hg0
  have hx : 3 ≤ x := by
    apply Nat.le_of_mul_le_mul_left _ hg0
    rw [hga, mul_comm g 3]
    exact hamin
  have hxy : x < y := by
    apply Nat.lt_of_mul_lt_mul_left (a := g)
    rwa [hga, hgb]
  have hnOdd : Odd n := by
    have hnEven : n+1 = 2*(D*k*X*Y) := by rw [← hN]; dsimp [A]; ring
    exact ⟨D*k*X*Y-1, by omega⟩
  have hpairOdd : Odd (a*(s+R)) := by rwa [haN]
  have haOdd := Nat.Odd.of_mul_left hpairOdd
  have haPos : 0 < a := by omega
  have haSumA : a+(s+R)=A*X := by simpa only [A,s,mul_assoc] using haS
  have hbSumA : b+(t+T)=A*Y := by simpa only [A,t,mul_assoc] using hbS
  have haCof : a*(s+R)+1=(k*Y)*(a+(s+R)) := by
    rw [haN, haSumA, ← hN]
    ring
  have hpY : p ≤ k*Y+1 := quotient_le_half (by omega) haOrd haOdd
    (Nat.Odd.of_mul_right hpairOdd) haCof (haSumA.trans hAX)
  have hnear := determinant_near hYX (by omega : 0 < k) (by omega : 5 ≤ p)
    hAX heY hpY (Nat.sub_add_cancel hdet.le)
  by_cases hd : D ≤ 128
  · apply hfinite D k p q hDlo hd hk hq hqp hkq hdet hnear
    exact ⟨he,hu,hv,hXYcop,hR,hT,hg,hamin,hab,hdiff⟩
  have hD : 128 < D := Nat.lt_of_not_ge hd
  have hgxOdd : Odd (g*x) := by rwa [hga]
  have hxOdd := Nat.Odd.of_mul_right hgxOdd
  have hgOdd := Nat.Odd.of_mul_left hgxOdd
  have hyOdd : Odd y := by
    have hbOdd := Nat.Odd.of_mul_left (show Odd (b*(t+T)) by rwa [hbN])
    exact Nat.Odd.of_mul_right (show Odd (g*y) by rwa [hgb])
  have hkgap : 2 ≤ k*(X-Y) := by
    have hk0 : 0 < k := by omega
    have hd0 : 0 < X-Y := by omega
    by_contra! hlt
    have hkle : k ≤ k*(X-Y) := by
      simpa only [mul_one] using Nat.mul_le_mul_left k (show 1 ≤ X-Y by omega)
    have hdle : X-Y ≤ k*(X-Y) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (X-Y) (show 1 ≤ k by omega)
    have hk1 : k=1 := by omega
    have hXY1 : X=Y+1 := by omega
    have hg3 : 3 ≤ g := by obtain ⟨i,hi⟩ := hgOdd; omega
    have hxy2 : 2 ≤ y-x := by
      obtain ⟨i,hi⟩ := hxOdd
      obtain ⟨j,hj⟩ := hyOdd
      omega
    have hab2 := Nat.mul_le_mul hg3 hxy2
    rw [Nat.mul_sub_left_distrib, hga, hgb] at hab2
    have hA128 : 128 < A := by dsimp only [A]; omega
    have haZ : (0 : ℤ) < a := by exact_mod_cast haPos
    have habZ : 6 ≤ (b : ℤ)-a := by
      rw [← Nat.cast_sub hab.le]
      exact_mod_cast hab2
    have hYeq : A*Y=q*(Y+2) := by
      simpa only [hk1,hXY1,one_mul,Nat.add_assoc] using hAY
    have hNeq : n+1=A*(Y+1)*Y := by
      simpa only [hk1,hXY1,mul_one] using hN.symm
    have hborder : 2*b ≤ A*Y := by rw [← hbSumA]; omega
    have haSZ : (a : ℤ)+(s+R)=A*(Y+1) := by rw [hXY1] at haSumA; exact_mod_cast haSumA
    have hbSZ : (b : ℤ)+(t+T)=A*Y := by exact_mod_cast hbSumA
    have haZeq : (a : ℤ)*(A*(Y+1)-a)=n := by
      rw [show (A : ℤ)*(Y+1)-a=s+R by linarith only [haSZ]]
      exact_mod_cast haN
    have hbZeq : (b : ℤ)*(A*Y-b)=n := by
      rw [show (A : ℤ)*Y-b=t+T by linarith only [hbSZ]]
      exact_mod_cast hbN
    exact gap_one_impossible (q := (q : ℤ)) (by exact_mod_cast hA128) (by exact_mod_cast hY)
      (by exact_mod_cast hq) haZ habZ (by exact_mod_cast hborder)
      (by exact_mod_cast hYeq) (by exact_mod_cast hNeq) haZeq hbZeq
  have hcancel : x*(s+R)=y*(t+T) := by
    apply Nat.eq_of_mul_eq_mul_left hg0
    simp only [← mul_assoc, hga, hgb, haN, hbN]
  have hdiv : y ∣ s+R := hcop.symm.dvd_mul_left.mp (by
    rw [hcancel]
    exact dvd_mul_right _ _)
  obtain ⟨z,hz⟩ := hdiv
  have hz' : t+T=x*z := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < y by omega)
    rw [hz] at hcancel
    linear_combination -hcancel
  have hS : A*X=g*x+y*z := by
    rw [hga, ← hz]
    simpa only [A,s,mul_assoc] using haS.symm
  have hTsum : A*Y=g*y+x*z := by
    rw [hgb, ← hz']
    simpa only [A,t,mul_assoc] using hbS.symm
  have hle : g*y ≤ x*z := by rwa [hgb, ← hz']
  have hprod : A*k*X*Y=g*z*x*y+1 := by
    rw [hN, ← haN, ← hga, hz]
    ring
  obtain ⟨m,hm⟩ := hdiff
  have hsq := Nat.pow_lt_pow_left hxy (by decide : (2 : ℕ) ≠ 0)
  have hm0 : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    simp [this] at hm
    omega
  have hm' : A*m+x^2=y^2 := by omega
  have hA_le : A ≤ A*m := by
    simpa only [mul_one] using Nat.mul_le_mul_left A (show 1 ≤ m by omega)
  have hy17 : 17 ≤ y := by
    by_contra! h
    obtain ⟨i, hi⟩ := hyOdd
    have hy15 : y ≤ 15 := by omega
    have hsq1 := Nat.pow_le_pow_left hy15 2
    have hsq2 := Nat.pow_le_pow_left hx 2
    have hA258 : 258 ≤ A := by dsimp only [A]; omega
    norm_num at hsq1 hsq2
    omega
  obtain ⟨hgzC,hgzD⟩ := normalized_diagonals hS hTsum hXYcop hxy hg0 hle hprod
  obtain ⟨hgm,hzm⟩ := sum_differences hm' hS hTsum hA
  obtain ⟨hkbound,hpell⟩ := norm_identity hxy.le hY hYX.le hgm hzm hprod
  exact hh D k x y m X Y p q g z hD hk hx hy17 hxy
    (by obtain ⟨i,hi⟩ := hxOdd; omega) (by obtain ⟨i,hi⟩ := hyOdd; omega)
    hcop hm0 hm' hY hYX hXYcop hq hqp hns hpY hkgap hAX hAY hg hle hgzC hgzD hgm hzm hkbound hpell

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1
