import OMAStatements.S_mo_296153
import Mathlib

open OMA.S_mo_296153
open scoped ComplexConjugate

private lemma circleIdentity (p q w : ℂ) :
    let s := (1-Complex.normSq q : ℝ)
    Complex.normSq (w-(s:ℂ)) - Complex.normSq (w*q-(s:ℂ)*p) =
      s*(Complex.normSq (w-center p q)-radiusSq p q) := by
  simp [center, radiusSq, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

private lemma image_circle {p q : ℂ} (hq : Complex.normSq q < 1) (hne : p ≠ q) (w : ℂ) :
    visible p q w ↔ Complex.normSq (w-center p q)=radiusSq p q := by
  let s : ℝ := 1-Complex.normSq q
  have hs : s≠0 := by dsimp [s]; linarith
  have idn := circleIdentity p q w
  change Complex.normSq (w-(s:ℂ))-Complex.normSq (w*q-(s:ℂ)*p) =
    s*(Complex.normSq (w-center p q)-radiusSq p q) at idn
  constructor
  · rintro ⟨z,hz,relation⟩
    change w*(z-q)=(s:ℂ)*(z-p) at relation
    have cross : (w-(s:ℂ))*z=w*q-(s:ℂ)*p := by linear_combination relation
    have equal := congrArg Complex.normSq cross
    rw [Complex.normSq_mul,hz,mul_one] at equal
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : s*(Complex.normSq (w-center p q)-radiusSq p q)=0)).resolve_left hs)
  · intro circle
    rw [circle,sub_self,mul_zero,sub_eq_zero] at idn
    have den : w-(s:ℂ)≠0 := by
      intro e
      have we := sub_eq_zero.mp e
      have z : w*q-(s:ℂ)*p=0 := Complex.normSq_eq_zero.mp (by rw [←idn,e]; simp)
      rw [we,← mul_sub] at z
      exact hne (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (by exact_mod_cast hs))).symm
    let z := (w*q-(s:ℂ)*p)/(w-(s:ℂ))
    have cross : (w-(s:ℂ))*z = w*q-(s:ℂ)*p := by dsimp [z]; field_simp
    have equal := congrArg Complex.normSq cross
    rw [Complex.normSq_mul,←idn] at equal
    have unit : Complex.normSq z=1 := by
      have pos := Complex.normSq_pos.mpr den
      nlinarith
    refine ⟨z,unit,?_⟩
    change w*(z-q)=(s:ℂ)*(z-p)
    linear_combination cross

private lemma cotangent_angle {w : ℂ} (hi : w.im ≠ 0) :
    |w.arg| = Real.pi/2 - Real.arctan (w.re/|w.im|) := by
  have nw : w ≠ 0 := fun h => hi (by rw [h]; rfl)
  have positive := norm_pos_iff.mpr nw
  have ai := abs_pos.mpr hi
  have len : ‖w‖^2 = w.re^2 + w.im^2 := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]; ring
  have den : Real.sqrt (1+(w.re/|w.im|)^2) = ‖w‖/|w.im| := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    field_simp
    nlinarith [sq_abs w.im]
  have bound1 := Real.arctan_lt_pi_div_two (w.re/|w.im|)
  have bound2 := Real.neg_pi_div_two_lt_arctan (w.re/|w.im|)
  calc
    _ = Real.arccos (Real.cos |w.arg|) :=
      (Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi _)).symm
    _ = Real.arccos (Real.cos (Real.pi/2-Real.arctan (w.re/|w.im|))) := by
      congr 1
      rw [Real.cos_abs,Complex.cos_arg nw,Real.cos_pi_div_two_sub,Real.sin_arctan,den]
      field_simp
    _ = _ := Real.arccos_cos (by linarith) (by linarith)

private lemma viewing_angle {p q z w : ℂ} (hp : Complex.normSq p<1) (hq : Complex.normSq q<1)
    (hz : Complex.normSq z=1) (hw : w*(z-q)=((1-Complex.normSq q : ℝ):ℂ)*(z-p))
    (hi : w.im ≠ 0) : InnerProductGeometry.angle (p-z) (q-z) =
        Real.pi/2-Real.arctan (w.re/|w.im|) := by
  have pz : p-z≠0 := sub_ne_zero.mpr (fun e => by rw [e,hz] at hp; exact lt_irrefl _ hp)
  have qz : q-z≠0 := sub_ne_zero.mpr (fun e => by rw [e,hz] at hq; exact lt_irrefl _ hq)
  let s : ℝ := 1-Complex.normSq q
  have eq : w=(s:ℂ)*((p-z)/(q-z)) := by
    rw [←mul_div_assoc,eq_div_iff qz]
    change w*(z-q)=(s:ℂ)*(z-p) at hw
    linear_combination -hw
  rw [Complex.angle_eq_abs_arg pz qz,←cotangent_angle hi,eq,Complex.arg_real_mul _ (sub_pos.mpr hq)]

private lemma parameters {p q : ℂ} (hp : Complex.normSq p<1) (hq : Complex.normSq q<1) (ne : p≠q) :
    0<(center p q).re ∧ 0<radiusSq p q-(center p q).im^2 ∧
      0<(center p q).re^2+(center p q).im^2-radiusSq p q := by
  have rd : 0<radiusSq p q := Complex.normSq_pos.mpr (sub_ne_zero.mpr ne)
  have hdist : 0 ≤ (p.re-q.re)^2+(p.im-q.im)^2 := by positivity
  have hh : (center p q).re^2+(center p q).im^2-radiusSq p q =
      (1-Complex.normSq p)*(1-Complex.normSq q) := by
    simp [center,radiusSq,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]; ring
  have ss : radiusSq p q-(center p q).im^2 =
      radiusSq p q*(1-Complex.normSq q) + ((p.re-q.re)*q.re+(p.im-q.im)*q.im)^2 := by
    simp [center,radiusSq,Complex.normSq_apply,Complex.mul_im]; ring
  refine ⟨?_,by rw [ss]; positivity,by rw [hh]; exact mul_pos (sub_pos.mpr hp) (sub_pos.mpr hq)⟩
  simp [Complex.normSq_apply] at hp hq
  simp [center, Complex.mul_re]
  nlinarith

private lemma lt_using_square {a b : ℝ} (ha : 0<a) (h : b^2<a^2) : b<a := by
  have H := sq_lt_sq.mp h
  rw [abs_of_pos ha] at H
  exact (le_abs_self b).trans_lt H

/-- The upper tangent gives a support line and an explicit point of contact. -/
private lemma upper_tangent {A B D : ℝ} (ha : 0<A) (hs : 0<D-B^2) (hh : 0<A^2+B^2-D) :
    let c := edgeCot A B D
    (∃ X Y : ℝ, 0<Y ∧ (X-A)^2+(Y-B)^2=D ∧ X/Y=c) ∧
    ∀ X Y : ℝ, 0<Y → (X-A)^2+(Y-B)^2=D → c≤X/Y := by
  let S := D-B^2
  let H := A^2+B^2-D
  let r := Real.sqrt (D*H)
  have hd : 0<D := by nlinarith [sq_nonneg B]
  have hr : 0<r := Real.sqrt_pos.mpr (mul_pos hd hh)
  have rr : r^2=D*H := Real.sq_sqrt (mul_pos hd hh).le
  have sum : 0<A^2+B^2 := by positivity
  have n1 : B*r < A*D := by
    apply lt_using_square (mul_pos ha hd)
    have e : (A*D)^2-(B*r)^2 = D*S*(A^2+B^2) := by
      dsimp [S,H] at *; linear_combination -B^2*rr
    have pos : 0<D*S*(A^2+B^2) := mul_pos (mul_pos hd hs) sum
    linarith
  have n2 : B*H < A*r := by
    apply lt_using_square (mul_pos ha hr)
    have e : (A*r)^2-(B*H)^2 = H*S*(A^2+B^2) := by
      dsimp [S,H] at *; linear_combination A^2*rr
    have pos : 0<H*S*(A^2+B^2) := mul_pos (mul_pos hh hs) sum
    linarith
  let c := (r-A*B)/S
  have cS : c*S=r-A*B := div_mul_cancel₀ _ (ne_of_gt hs)
  have top : 0<A-c*B := by
    apply pos_of_mul_pos_left (b:=S) _ hs.le
    have e : (A-c*B)*S=A*D-B*r := by
      dsimp [S] at *; linear_combination -B*cS
    linarith
  have contact : 0<A*c+B := by
    apply pos_of_mul_pos_left (b:=S) _ hs.le
    have e : (A*c+B)*S=A*r-B*H := by
      dsimp [S,H] at *; linear_combination A*cS
    linarith
  have tangent : (A-c*B)^2 = D*(1+c^2) := by
    have quadratic : S*c^2+2*A*B*c+(D-A^2)=0 := by
      apply (mul_eq_zero.mp (show (S*c^2+2*A*B*c+(D-A^2))*S=0 from ?_)).resolve_right (ne_of_gt hs)
      calc
        _ = (c*S+A*B)^2 - D*H := by dsimp [H,S]; ring
        _ = 0 := by rw [cS]; linear_combination rr
    dsimp [S] at quadratic
    linear_combination -quadratic
  change (∃ X Y : ℝ, 0<Y ∧ (X-A)^2+(Y-B)^2=D ∧ X/Y=c) ∧ _
  constructor
  · let Y := (A*c+B)/(1+c^2)
    have dd : 0<1+c^2 := by positivity
    have y : 0<Y := div_pos contact dd
    refine ⟨c*Y,Y,y,?_,by field_simp⟩
    dsimp [Y]; field_simp
    linear_combination (1+c^2)*tangent
  · intro X Y y radius
    apply (le_div_iff₀ y).mpr
    change c*Y ≤ X
    have bound : ((X-A)-c*(Y-B))^2 ≤ (A-c*B)^2 := by
      rw [tangent,←radius]
      nlinarith only [sq_nonneg (c*(X-A)+(Y-B))]
    have absBound := sq_le_sq.mp bound
    rw [abs_of_pos top] at absBound
    have low := (abs_le.mp absBound).1
    nlinarith only [low]

private lemma side {p q : ℂ} (hp : Complex.normSq p<1) (hq : Complex.normSq q<1) (ne : p≠q)
    {s : ℝ} (hs : s=1 ∨ s= -1) :
    IsLeast (sideCots p q s) (edgeCot (center p q).re (s*(center p q).im) (radiusSq p q)) := by
  let C := center p q
  have ⟨ha,hb,hh⟩ := parameters hp hq ne
  have s2 : s^2=1 := by rcases hs with h|h <;> rw [h] <;> norm_num
  have bi : (s*C.im)^2=C.im^2 := by rw [mul_pow,s2,one_mul]
  obtain ⟨witness,lower⟩ := upper_tangent (A:=C.re) (B:=s*C.im) (D:=radiusSq p q) ha
    (by rwa [bi]) (by rwa [bi])
  have move (w : ℂ) : (w.re-C.re)^2+(s*w.im-s*C.im)^2 = Complex.normSq (w-C) := by
    rw [←mul_sub,mul_pow,s2]; simp [Complex.normSq_apply,pow_two]
  constructor
  · obtain ⟨X,Y,y,circle,slope⟩ := witness
    let w : ℂ := ⟨X,s*Y⟩
    have eqY : s*w.im=Y := by change s*(s*Y)=Y; nlinarith [congrArg (·*Y) s2]
    refine ⟨w,(image_circle hq ne w).mpr ?_,by rwa [eqY],?_⟩
    · rw [←move w,eqY]; exact circle
    · rw [eqY]; exact slope.symm
  · rintro c ⟨w,view,upper,rfl⟩
    exact lower _ _ upper ((move w).trans ((image_circle hq ne w).mp view))

private lemma weak_formula {p q : ℂ} (hp : Complex.normSq p<1) (hq : Complex.normSq q<1) (ne : p≠q) :
    0 < weakTan p q ∧ weakAngle p q = min
      (Real.pi/2-Real.arctan (edgeCot (center p q).re (center p q).im (radiusSq p q)))
      (Real.pi/2-Real.arctan (edgeCot (center p q).re (-(center p q).im) (radiusSq p q))) := by
  let A := (center p q).re
  let B := (center p q).im
  let D := radiusSq p q
  obtain ⟨ha,hs,hh⟩ := parameters hp hq ne
  have hd : 0<D := Complex.normSq_pos.mpr (sub_ne_zero.mpr ne)
  let r := Real.sqrt (D*(A^2+B^2-D))
  have hr : 0<r := Real.sqrt_pos.mpr (mul_pos hd hh)
  have den : 0<r+A*|B| := add_pos_of_pos_of_nonneg hr (mul_nonneg ha.le (abs_nonneg B))
  have pos : 0<weakTan p q := div_pos hs den
  have order : max (edgeCot A B D) (edgeCot A (-B) D) = (weakTan p q)⁻¹ := by
    change max _ _ = ((D-B^2)/(r+A*|B|))⁻¹
    simp only [edgeCot, neg_sq, mul_neg, sub_neg_eq_add, inv_div]
    change max ((r-A*B)/(D-B^2)) ((r+A*B)/(D-B^2)) = _
    rcases le_or_gt 0 B with hb|hb
    · rw [abs_of_nonneg hb,max_eq_right]; apply div_le_div_of_nonneg_right _ hs.le
      nlinarith [mul_nonneg ha.le hb]
    · rw [abs_of_neg hb,max_eq_left]
      · ring
      · apply div_le_div_of_nonneg_right _ hs.le; nlinarith [mul_neg_of_pos_of_neg ha hb]
  have decreasing : Antitone (fun x : ℝ => Real.pi/2-Real.arctan x) :=
    fun x y h => sub_le_sub_left (Real.arctan_strictMono.monotone h) _
  refine ⟨pos,?_⟩
  change Real.arctan (weakTan p q) = min _ _
  rw [←decreasing.map_max,order]
  rw [Real.arctan_inv_of_pos pos]; ring

private lemma triangle :
    weakAngle (1/4) corner + weakAngle corner (3/4) < weakAngle (1/4) (3/4) := by
  let a := weakTan (1/4) corner
  let b := weakTan corner (3/4)
  let c := weakTan (1/4) (3/4)
  have qrat : (3/4 : ℂ) = ⟨3/4,0⟩ := by apply Complex.ext <;> norm_num
  have av : a = (31/256)/(Real.sqrt (165/2048)+7/128) := by
    norm_num [a,weakTan,center,corner,radiusSq,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  have bv : b = (23/256)/(Real.sqrt (77/2048)+15/128) := by
    dsimp only [b]; rw [qrat]
    norm_num [weakTan,center,corner,radiusSq,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  have cv : c = (1/4)/(Real.sqrt (105/1024)) := by
    dsimp only [c]; rw [qrat]
    norm_num [weakTan,center,corner,radiusSq,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  have hA : 0<a := by rw [av]; positivity
  have hB : 0<b := by rw [bv]; positivity
  have h1 : a<36/100 := by
    rw [av]; apply (div_lt_iff₀ (by positivity)).mpr
    have r := Real.sq_sqrt (by norm_num : (0:ℝ)≤165/2048)
    have h := Real.sqrt_nonneg (165/2048)
    nlinarith
  have h2 : b<29/100 := by
    rw [bv]; apply (div_lt_iff₀ (by positivity)).mpr
    have r := Real.sq_sqrt (by norm_num : (0:ℝ)≤77/2048)
    have h := Real.sqrt_nonneg (77/2048)
    nlinarith
  have h3 : 77/100<c := by
    rw [cv]; apply (lt_div_iff₀ (by positivity)).mpr
    have r := Real.sq_sqrt (by norm_num : (0:ℝ)≤105/1024)
    nlinarith
  have prod : a*b < (36/100)*(29/100) := mul_lt_mul_of_pos_left h2 hA |>.trans_le
    (mul_le_mul_of_nonneg_right h1.le (by norm_num))
  change Real.arctan a + Real.arctan b < Real.arctan c
  rw [Real.arctan_add (by linarith : a*b<1),Real.arctan_lt_arctan_iff]
  apply lt_trans _ h3
  apply (div_lt_iff₀ (by linarith)).mpr
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_296153.main := by
  refine ⟨fun p q hp hq ne => ⟨image_circle hq ne,fun _ _ => viewing_angle hp hq,fun _ => side hp hq ne,weak_formula hp hq ne⟩,?_,?_,?_,triangle⟩ <;>
    norm_num [corner,Complex.normSq_apply]
