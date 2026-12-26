import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# Frobenius trace modulo three in the inert case

The four torsion lines determine an equianharmonic cross-ratio. Its
transformation under a linear automorphism detects the determinant.
For Frobenius itself this follows by raising coordinates to the pth power.

For Frobenius minus the identity, clear the denominator in the addition
law and factor the resulting polynomial. At each rational abscissa the
missing factors have multiplicity two minus the number of points above
it. The other factors run over the translates by rational points. Pair
opposite translates using the symmetric secant identity. In a cross-ratio
the four auxiliary factors cancel, so the exponent is the point count.
This gives the determinant of Frobenius minus the identity, and hence
the trace. Both polynomial calculations include characteristic two.
-/


open WeierstrassCurve Polynomial
open scoped Classical
noncomputable section
namespace HWDet



open scoped Classical in
/-- The tangent at a nonzero point killed by three meets the curve there
three times. Clearing its slope denominator also works in characteristic two. -/
private lemma torsion_quartic {k : Type} [Field k] {E : WeierstrassCurve k}
    (x y : k) (h : E.toAffine.Nonsingular x y)
    (ht : (3 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h : E.toAffine.Point) = 0) :
    3 * x ^ 4 + E.b₂ * x ^ 3 + 3 * E.b₄ * x ^ 2 + 3 * E.b₆ * x + E.b₈ = 0 := by
  let P : E.toAffine.Point := .some x y h
  have hPP : P + P = -P := by
    apply eq_neg_of_add_eq_zero_left
    simpa [three_nsmul, add_assoc] using ht
  have hy : y ≠ E.toAffine.negY x y := by
    intro he
    have hzero : P + P = 0 := WeierstrassCurve.Affine.Point.add_self_of_Y_eq he
    exact WeierstrassCurve.Affine.Point.some_ne_zero h (neg_eq_zero.mp (hPP.symm.trans hzero))
  dsimp only [P] at hPP
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne (h₁ := h) hy,
    WeierstrassCurve.Affine.Point.neg_some h] at hPP
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at hPP
  let ℓ := E.toAffine.slope x x y y
  let d := y - E.toAffine.negY x y
  let n := 3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y
  have hx : ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x - x = x := hPP.1
  have hs : ℓ * d = n := by
    dsimp only [ℓ, d, n]
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
  have htan : n ^ 2 + E.a₁ * n * d - (E.a₂ + 3 * x) * d ^ 2 = 0 := by
    linear_combination d ^ 2 * hx - (ℓ * d + n + E.a₁ * d) * hs
  have heq := h.left
  rw [WeierstrassCurve.Affine.equation_iff'] at heq
  dsimp only [d, n, WeierstrassCurve.Affine.negY] at htan
  unfold WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆ WeierstrassCurve.b₈
  linear_combination -htan - (E.a₁ ^ 2 + 4 * E.a₂ + 12 * x) * heq


-- Divided differences give the four coefficients without dividing by two.
set_option maxHeartbeats 1200000 in
private lemma cross_relation {k : Type} [Field k] (E : WeierstrassCurve k)
    (h3 : (3 : k) ≠ 0) (x : Fin 4 → k) (hi : Function.Injective x)
    (hr : ∀ i, 3 * (x i) ^ 4 + E.b₂ * (x i) ^ 3 + 3 * E.b₄ * (x i) ^ 2 +
      3 * E.b₆ * x i + E.b₈ = 0) :
    ((x 0 - x 1) * (x 2 - x 3)) ^ 2 +
      ((x 0 - x 1) * (x 2 - x 3)) * ((x 0 - x 2) * (x 3 - x 1)) +
      ((x 0 - x 2) * (x 3 - x 1)) ^ 2 = 0 := by
  have d₁ (i : Fin 4) (hi0 : i ≠ 0) :
      3 * ((x i) ^ 3 + (x i) ^ 2 * x 0 + x i * (x 0) ^ 2 + (x 0) ^ 3) +
        E.b₂ * ((x i) ^ 2 + x i * x 0 + (x 0) ^ 2) +
        3 * E.b₄ * (x i + x 0) + 3 * E.b₆ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hi.ne hi0))
    linear_combination hr i - hr 0
  have d₂ (i : Fin 4) (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
      3 * ((x i) ^ 2 + (x 1) ^ 2 + (x 0) ^ 2 + x i * x 1 + x i * x 0 + x 1 * x 0) +
        E.b₂ * (x i + x 1 + x 0) + 3 * E.b₄ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hi.ne hi1))
    linear_combination d₁ i hi0 - d₁ 1 (by decide)
  have hb₂ : E.b₂ = -3 * (x 0 + x 1 + x 2 + x 3) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hi.ne (show (3 : Fin 4) ≠ 2 by decide)))
    linear_combination d₂ 3 (by decide) (by decide) - d₂ 2 (by decide) (by decide)
  have hb₄ : E.b₄ = x 0 * x 1 + x 0 * x 2 + x 0 * x 3 +
      x 1 * x 2 + x 1 * x 3 + x 2 * x 3 := by
    have h := d₂ 2 (by decide) (by decide)
    rw [hb₂] at h
    apply mul_left_cancel₀ h3
    linear_combination h
  have hb₆ : E.b₆ = -(x 0 * x 1 * x 2 + x 0 * x 1 * x 3 +
      x 0 * x 2 * x 3 + x 1 * x 2 * x 3) := by
    have h := d₁ 1 (by decide)
    rw [hb₂, hb₄] at h
    apply mul_left_cancel₀ h3
    linear_combination h
  have hb₈ : E.b₈ = 3 * x 0 * x 1 * x 2 * x 3 := by
    have h := hr 0
    rw [hb₂, hb₄, hb₆] at h
    linear_combination h
  have h := E.b_relation
  rw [hb₂, hb₄, hb₆, hb₈] at h
  linear_combination h


private abbrev V := Fin 2 → ZMod 3

private def vec : Fin 4 → V :=
  ![![1, 0], ![0, 1], ![1, 1], ![1, -1]]

private def idx (a b : ZMod 3) : Fin 4 :=
  if a = 0 then 1 else if b = 0 then 0 else if a = b then 2 else 3

private lemma representative : ∀ a b : ZMod 3, a ≠ 0 ∨ b ≠ 0 →
    ![a,b] = vec (idx a b) ∨ ![a,b] = -vec (idx a b) := by decide

private lemma distinct : ∀ i j : Fin 4, vec i = vec j ∨ vec i = -vec j → i = j := by
  decide

private def images (a b c d : ZMod 3) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  (idx a c, idx b d, idx (a+b) (c+d), idx (a-b) (c-d))

-- The action of GL₂(𝔽₃) on the four lines has sign equal to its determinant.
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 8192 in
private lemma image_sign : ∀ a b c d : ZMod 3, a*d - b*c ≠ 0 →
    let q := images a b c d
    (a*d - b*c = 1 ∧
      (q = (0, 1, 2, 3) ∨
       q = (0, 2, 3, 1) ∨
       q = (0, 3, 1, 2) ∨
       q = (1, 0, 3, 2) ∨
       q = (1, 2, 0, 3) ∨
       q = (1, 3, 2, 0) ∨
       q = (2, 0, 1, 3) ∨
       q = (2, 1, 3, 0) ∨
       q = (2, 3, 0, 1) ∨
       q = (3, 0, 2, 1) ∨
       q = (3, 1, 0, 2) ∨
       q = (3, 2, 1, 0))) ∨
    (a*d - b*c = -1 ∧
      (q = (0, 1, 3, 2) ∨
       q = (0, 2, 1, 3) ∨
       q = (0, 3, 2, 1) ∨
       q = (1, 0, 2, 3) ∨
       q = (1, 2, 3, 0) ∨
       q = (1, 3, 0, 2) ∨
       q = (2, 0, 3, 1) ∨
       q = (2, 1, 0, 3) ∨
       q = (2, 3, 1, 0) ∨
       q = (3, 0, 1, 2) ∨
       q = (3, 1, 2, 0) ∨
       q = (3, 2, 0, 1))) := by
  dsimp only
  decide

private def A {k : Type} [Field k] (x : Fin 4 → k) := (x 0 - x 1) * (x 2 - x 3)
private def B {k : Type} [Field k] (x : Fin 4 → k) := (x 0 - x 2) * (x 3 - x 1)

set_option maxHeartbeats 2200000 in
private lemma image_products {k : Type} [Field k] (x y : Fin 4 → k)
    (a b c d : ZMod 3) (h : a*d - b*c ≠ 0)
    (hy : y 0 = x (idx a c) ∧ y 1 = x (idx b d) ∧
      y 2 = x (idx (a+b) (c+d)) ∧ y 3 = x (idx (a-b) (c-d)))
    (hr : A x ^ 2 + A x * B x + B x ^ 2 = 0) :
    (a*d - b*c = 1 ∧ A y * B x = B y * A x) ∨
    (a*d - b*c = -1 ∧ A y * A x = B y * B x) := by
  have him := image_sign a b c d h
  dsimp only [images] at him
  rcases hy with ⟨h0,h1,h2,h3⟩
  unfold A B at *
  rw [h0, h1, h2, h3]
  rcases him with ⟨hd, hp⟩ | ⟨hd, hp⟩
  · left
    refine ⟨hd, ?_⟩
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩
    all_goals rw [u,v,w,z]
    all_goals first | ring1 | linear_combination hr | linear_combination -hr
  · right
    refine ⟨hd, ?_⟩
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩
    all_goals rw [u,v,w,z]
    all_goals first | ring1 | linear_combination hr | linear_combination -hr


private lemma cubic_action {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hp3 : p ≠ 3) (h3 : (3 : k) ≠ 0) (x : Fin 4 → k) (hi : Function.Injective x)
    (hr : A x ^ 2 + A x * B x + B x ^ 2 = 0)
    (q : ZMod 3)
    (hs : (q = 1 ∧ A (fun i => x i ^ p) * B x = B (fun i => x i ^ p) * A x) ∨
          (q = -1 ∧ A (fun i => x i ^ p) * A x = B (fun i => x i ^ p) * B x)) :
    q = (p : ZMod 3) := by
  have hb : B x ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (hi.ne (by decide : (0 : Fin 4) ≠ 2)))
      (sub_ne_zero.mpr (hi.ne (by decide : (3 : Fin 4) ≠ 1)))
  let z := A x / B x
  have hz : z ^ 2 + z + 1 = 0 := by
    dsimp [z]
    field_simp
    linear_combination hr
  have hz3 : z ^ 3 = 1 := by linear_combination (z - 1) * hz
  have hz1 : z ≠ 1 := by
    intro h
    rw [h] at hz
    exact h3 (by linear_combination hz)
  have hp0 : p % 3 ≠ 0 := by
    intro h
    exact hp3 (((Nat.dvd_prime (Fact.out : p.Prime)).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left (by decide)).symm
  have hmod : (p : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := by
    conv_lhs => rw [← Nat.mod_add_div p 3]
    push_cast
    rw [show (3 : ZMod 3) = 0 by decide, zero_mul, add_zero]
  have hpow : z ^ p = z ^ (p % 3) := by
    conv_lhs => rw [← Nat.mod_add_div p 3, pow_add, pow_mul, hz3, one_pow, mul_one]
  have ha : A (fun i => x i ^ p) = A x ^ p := by
    simp only [A, mul_pow, sub_pow_char]
  have hb' : B (fun i => x i ^ p) = B x ^ p := by
    simp only [B, mul_pow, sub_pow_char]
  rw [ha, hb'] at hs
  have hrp : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rw [hmod]
  rcases hs with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · have hfix : z ^ p = z := by
      dsimp [z]
      rw [div_pow, div_eq_div_iff (pow_ne_zero _ hb) hb, mul_comm (A x)]
      exact h
    rw [hpow] at hfix
    rcases hrp with u | u
    · rw [u]; norm_num
    · rw [u] at hfix
      exact False.elim (hz1 (by linear_combination hz3 - (z+1) * hfix))
  · have hinv : z ^ p * z = 1 := by
      dsimp [z]
      rw [div_pow, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero _ hb) hb)]
      exact h
    rw [hpow] at hinv
    rcases hrp with u | u
    · rw [u, pow_one] at hinv
      exact False.elim (hz1 (by linear_combination hz3 - z * hinv))
    · rw [u]; decide


private lemma vec_ne : ∀ i : Fin 4, vec i ≠ 0 := by decide

open scoped Classical in
private lemma det_frob (p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3)
    (k : Type) [Field k] [CharP k p] (W : WeierstrassCurve k)
    (e : V → W.toAffine.Point) (M : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
    (he : Function.Injective e)
    (he_add : ∀ u v, e (u + v) = e u + e v)
    (he_tor : ∀ Q, (3 : ℕ) • Q = 0 ↔ ∃ v, e v = Q)
    (hf : ∀ v x y h, e v = .some x y h →
      ∃ h', e (M.1.mulVec v) = .some (x ^ p) (y ^ p) h') :
    Matrix.det M.1 = (p : ZMod 3) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h3 : (3 : k) ≠ 0 := by
    have hd : ¬ p ∣ 3 := fun h =>
      hp3 (((Nat.dvd_prime Nat.prime_three).mp h).resolve_left hp.ne_one)
    simpa using (show (↑(3 : ℕ) : k) ≠ 0 from mt (CharP.cast_eq_zero_iff k p 3).mp hd)
  have he0 : e 0 = 0 := by
    have h := he_add 0 0
    rw [add_zero] at h
    have h1 := congrArg (fun z => z - e 0) h
    simpa using h1.symm
  have hen (v) : e (-v) = -e v := by
    have h := he_add v (-v)
    rw [add_neg_cancel, he0] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have hex (i : Fin 4) : ∃ x y h, e (vec i) = .some x y h := by
    cases hv : e (vec i) with
    | zero => exact False.elim (vec_ne i (he (hv.trans he0.symm)))
    | some x y h => exact ⟨x,y,h,rfl⟩
  choose x y ns hxy using hex
  have hi : Function.Injective x := by
    intro i j hij
    have h := (Affine.Point.X_eq_iff (h₁ := ns i) (h₂ := ns j)).mp hij
    rw [← hxy i, ← hxy j, ← hen] at h
    exact distinct i j (h.imp (fun h => he h) (fun h => he h))
  have hr : A x ^ 2 + A x * B x + B x ^ 2 = 0 :=
    cross_relation W h3 x hi fun i =>
      torsion_quartic (x i) (y i) (ns i) ((he_tor _).mpr ⟨vec i,hxy i⟩)
  have hxp (i : Fin 4) (u v : ZMod 3) (hm : M.1.mulVec (vec i) = ![u,v]) :
      x i ^ p = x (idx u v) := by
    have hne : u ≠ 0 ∨ v ≠ 0 := by
      by_contra! h
      rw [h.1, h.2, show (![0,0] : V) = 0 by decide] at hm
      apply vec_ne i
      have h' := congrArg (fun z => (M⁻¹).1.mulVec z) hm
      have hm1 : (M⁻¹).1 * M.1 = 1 := M.inv_val
      simpa only [Matrix.mulVec_mulVec, hm1, Matrix.one_mulVec, Matrix.mulVec_zero] using h'
    obtain ⟨h', hf'⟩ := hf _ _ _ _ (hxy i)
    apply (Affine.Point.X_eq_iff (h₁ := h') (h₂ := ns (idx u v))).mpr
    rw [← hf', ← hxy, hm, ← hen]
    exact (representative u v hne).imp (congrArg e) (congrArg e)
  have hd := Matrix.GeneralLinearGroup.det_ne_zero M
  rw [Matrix.det_fin_two] at hd ⊢
  apply cubic_action hp3 h3 x hi hr
  refine image_products x _ _ _ _ _ hd ?_ hr
  refine ⟨hxp 0 _ _ ?_, hxp 1 _ _ ?_, hxp 2 _ _ ?_, hxp 3 _ _ ?_⟩
  all_goals
    ext i
    fin_cases i <;> simp [vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

end HWDet

namespace HWTrace

def absc {k : Type} [Field k] {W : WeierstrassCurve k} : W.toAffine.Point → k
  | .zero => 0
  | .some x _ _ => x

@[simp] lemma absc_some {k : Type} [Field k] {W : WeierstrassCurve k}
    {x y : k} (h : W.toAffine.Nonsingular x y) :
    absc (W := W) (.some x y h) = x := rfl

@[simp] lemma absc_neg {k : Type} [Field k] {W : WeierstrassCurve k} (P : W.toAffine.Point) :
    absc (W := W) (-P) = absc (W := W) P := by cases P <;> rfl

def fibres {p : ℕ} (E : WeierstrassCurve (ZMod p)) (a : ZMod p) : ℕ :=
  Nat.card {b : ZMod p // E.toAffine.Equation a b}

def tailPoly {k : Type} [Field k] (p : ℕ) : k[X] := (X ^ p - X)^2

def quart {k : Type} [Field k] (W : WeierstrassCurve k) : k[X] :=
  4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆

def oddNum {k : Type} [Field k] (W : WeierstrassCurve k) (p : ℕ) : k[X] :=
  C (4⁻¹ : k) * (quart W * (1 + quart W ^ ((p-1)/2)) ^ 2 -
    (4 * (X^p + X) + C W.b₂) * tailPoly p)

def numTwo {k : Type} [Field k] (W : WeierstrassCurve k) : k[X] :=
  let h := C W.a₁ * X + C W.a₃
  let f := X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆
  let u := 1 + h
  let v := f + h
  u^2 * f + u * v * h - v^2 - (X^2 + X + C W.a₂) * tailPoly 2

def numerator {k : Type} [Field k] (W : WeierstrassCurve k) (p : ℕ) : k[X] :=
  if p = 2 then numTwo W else oddNum W p

open HWDet
private lemma cubic_degree {k : Type} [Field k] (h3 : (3 : k) ≠ 0)
    (x y : Fin 4 → k) (hi : Function.Injective x) (hj : Function.Injective y)
    (hr : A x ^ 2 + A x * B x + B x ^ 2 = 0)
    (N : ℕ) (hn : ¬ 3 ∣ N)
    (hpow : (A y / B y) ^ 2 = ((A x / B x) ^ 2) ^ N)
    (q : ZMod 3)
    (hs : (q = 1 ∧ A y * B x = B y * A x) ∨ (q = -1 ∧ A y * A x = B y * B x)) :
    q = (N : ZMod 3) := by
  have hbx : B x ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (hi.ne (by decide : (0 : Fin 4) ≠ 2)))
      (sub_ne_zero.mpr (hi.ne (by decide : (3 : Fin 4) ≠ 1)))
  have hby : B y ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (hj.ne (by decide : (0 : Fin 4) ≠ 2)))
      (sub_ne_zero.mpr (hj.ne (by decide : (3 : Fin 4) ≠ 1)))
  let z := A x / B x
  have hz : z ^ 2 + z + 1 = 0 := by
    dsimp [z]
    field_simp
    linear_combination hr
  have hz3 : z ^ 3 = 1 := by linear_combination (z - 1) * hz
  have hz1 : z ≠ 1 := by
    intro h
    rw [h] at hz
    exact h3 (by linear_combination hz)
  let t := z ^ 2
  have ht3 : t ^ 3 = 1 := by
    change (z ^ 2) ^ 3 = 1
    rw [← pow_mul, show (2 : ℕ) * 3 = 3 * 2 by decide, pow_mul, hz3, one_pow]
  have ht1 : t ≠ 1 := by
    intro h
    change z ^ 2 = 1 at h
    exact hz1 (by linear_combination hz3 - z * h)
  have hn0 : N % 3 ≠ 0 := fun h => hn (Nat.dvd_of_mod_eq_zero h)
  have hmod : (N : ZMod 3) = ((N % 3 : ℕ) : ZMod 3) := by
    conv_lhs => rw [← Nat.mod_add_div N 3]
    push_cast
    rw [show (3 : ZMod 3) = 0 by decide, zero_mul, add_zero]
  have htN : t ^ N = t ^ (N % 3) := by
    conv_lhs => rw [← Nat.mod_add_div N 3, pow_add, pow_mul, ht3, one_pow, mul_one]
  have hrN : N % 3 = 1 ∨ N % 3 = 2 := by omega
  change (A y / B y) ^ 2 = t ^ N at hpow
  rw [hmod]
  rcases hs with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have hxy : A y / B y = A x / B x := by
      rw [div_eq_div_iff hby hbx, mul_comm (A x)]
      exact h
    have hfix : t ^ N = t := hpow.symm.trans (congrArg (fun r : k => r ^ 2) hxy)
    rw [htN] at hfix
    rcases hrN with u | u
    · rw [u]; norm_num
    · rw [u] at hfix
      exact False.elim (ht1 (by linear_combination ht3 - (t + 1) * hfix))
  · have hxy : A y / B y * (A x / B x) = 1 := by
      rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hby hbx)]
      exact h
    have hinv : t ^ N * t = 1 := by
      rw [← hpow]
      change (A y / B y) ^ 2 * (A x / B x) ^ 2 = 1
      rw [← mul_pow, hxy, one_pow]
    rw [htN] at hinv
    rcases hrN with u | u
    · rw [u, pow_one] at hinv
      exact False.elim (ht1 (by linear_combination ht3 - t * hinv))
    · rw [u]; decide

lemma fibres_card {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve (ZMod p)) (hd : E.Δ ≠ 0) :
    (∀ a : ZMod p, fibres E a ≤ 2) ∧
      Nat.card E.toAffine.Point = (∑ a : ZMod p, fibres E a) + 1 := by
  classical
  constructor
  · intro a
    rw [fibres, Nat.card_eq_fintype_card, Fintype.card_subtype]
    by_cases h : ∃ b, E.toAffine.Equation a b
    · obtain ⟨b,hb⟩ := h
      have hsub : (Finset.univ.filter fun y : ZMod p => E.toAffine.Equation a y) ⊆
          {b, E.toAffine.negY a b} := by
        intro y hy
        rw [Finset.mem_insert, Finset.mem_singleton]
        exact WeierstrassCurve.Affine.Y_eq_of_X_eq (Finset.mem_filter.mp hy).2 hb rfl
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · have hempty : (Finset.univ.filter fun y : ZMod p => E.toAffine.Equation a y) = ∅ := by
        ext y
        have hy : ¬ E.toAffine.Equation a y := fun h' => h ⟨y,h'⟩
        simp [hy]
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  · let e : {xy : ZMod p × ZMod p // E.toAffine.Nonsingular xy.1 xy.2} ≃
        (Σ a : ZMod p, {b : ZMod p // E.toAffine.Equation a b}) :=
      { toFun := fun xy => ⟨xy.1.1, xy.1.2, xy.2.1⟩
        invFun := fun ab => ⟨(ab.1, ab.2.1),
          (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp ab.2.2⟩
        left_inv := by rintro ⟨⟨a,b⟩,h⟩; rfl
        right_inv := by rintro ⟨a,⟨b,h⟩⟩; rfl }
    let e₀ : E.toAffine.Point ≃ Option {xy : ZMod p × ZMod p //
        E.toAffine.Nonsingular xy.1 xy.2} :=
      WeierstrassCurve.Affine.nonsingularPointEquiv E.toAffine
    rw [Nat.card_congr e₀,
      Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_congr e,
      Fintype.card_sigma]
    simp only [fibres, Nat.card_eq_fintype_card]

lemma matrices {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    (E : WeierstrassCurve (ZMod p)) (W : WeierstrassCurve k)
    (j : E.toAffine.Point →+ W.toAffine.Point) (F : W.toAffine.Point →+ W.toAffine.Point)
    (hj : Function.Injective j) (hfix : ∀ Q, F Q = Q → ∃ T, j T = Q)
    (hn : ¬ 3 ∣ Nat.card E.toAffine.Point)
    (e : (Fin 2 → ZMod 3) →+ W.toAffine.Point) (he : Function.Injective e)
    (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) (hM : M.det = -1)
    (hf : ∀ v, F (e v) = e (M.mulVec v)) :
    Function.Injective (M - 1).mulVec ∧ Function.Injective (M + 1).mulVec ∧
      (M - 1).det = -M.trace := by
  have hinj : Function.Injective (M - 1).mulVec := by
    intro v w hvw
    let u := v - w
    have hu : M.mulVec u = u := by
      have hu₀ : (M - 1).mulVec u = 0 := by
        unfold u
        rw [Matrix.mulVec_sub, hvw, sub_self]
      rwa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hu₀
    obtain ⟨T, hT⟩ := hfix (e u) (by rw [hf, hu])
    have h3u : (3 : ℕ) • u = 0 := by
      funext i
      change (3 : ℕ) • (u i) = (0 : ZMod 3)
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have h3T : (3 : ℕ) • T = 0 := by
      apply hj
      rw [j.map_nsmul, hT, ← e.map_nsmul, h3u, e.map_zero, j.map_zero]
    have hzero : T = 0 := by
      have hd : addOrderOf T ∣ 3 := addOrderOf_dvd_of_nsmul_eq_zero h3T
      rcases (Nat.dvd_prime Nat.prime_three).mp hd with h1 | h3
      · exact AddMonoid.addOrderOf_eq_one_iff.mp h1
      · exact (hn (h3 ▸ addOrderOf_dvd_natCard T)).elim
    apply sub_eq_zero.mp
    change u = 0
    apply he
    rw [← hT, hzero, j.map_zero, e.map_zero]
  rw [Matrix.det_fin_two] at hM
  have hminus : (M - 1).det = -M.trace := by
    simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.one_apply]
    linear_combination hM
  have hplus : (M + 1).det = -(M - 1).det := by
    rw [hminus, neg_neg]
    simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.one_apply]
    linear_combination hM
  refine ⟨hinj, ?_, hminus⟩
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hinj ⊢
  rwa [hplus, IsUnit.neg_iff]

lemma rational_frob {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    (E : WeierstrassCurve (ZMod p)) (ι : ZMod p →+* k) :
    ∃ (j : E.toAffine.Point →+ (E.map ι).toAffine.Point)
      (F : (E.map ι).toAffine.Point →+ (E.map ι).toAffine.Point),
      Function.Injective j ∧
      (∀ (x y : k) (h : (E.map ι).toAffine.Nonsingular x y),
        ∃ h', F (.some x y h) = .some (x ^ p) (y ^ p) h') ∧
      (∀ T, F (j T) = j T) ∧
      (∀ (Q : (E.map ι).toAffine.Point), F Q = Q → ∃ T, j T = Q) := by
  letI : Algebra (ZMod p) k := ι.toAlgebra
  let φ : k →ₐ[ZMod p] k := FiniteField.frobeniusAlgHom (ZMod p) k
  have hφ (z : k) : φ z = z ^ p := by
    change z ^ Fintype.card (ZMod p) = z ^ p
    rw [ZMod.card]
  let j : E.toAffine.Point →+ (E.map ι).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := E.toAffine) (Algebra.ofId (ZMod p) k)
  let F : (E.map ι).toAffine.Point →+ (E.map ι).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := E.toAffine) φ
  have hF (x y : k) (h : (E.map ι).toAffine.Nonsingular x y) :
      ∃ h', F (.some x y h) = .some (x ^ p) (y ^ p) h' := by
    rw [← hφ x, ← hφ y]
    exact ⟨(E.toAffine.baseChange_nonsingular (f := φ) φ.injective x y).mpr h, rfl⟩
  refine ⟨j, F, WeierstrassCurve.Affine.Point.map_injective
    (W' := E.toAffine) (Algebra.ofId (ZMod p) k), hF, ?_, ?_⟩
  · intro T
    exact WeierstrassCurve.Affine.Point.map_baseChange (W' := E.toAffine) φ T
  · have descend (z : k) (hz : z ^ p = z) : ∃ a : ZMod p, ι a = z := by
      have hb : z ∈ (⊥ : Subfield k) := (Subfield.mem_bot_iff_pow_eq_self k p).mpr hz
      have hi : z ∈ ι.fieldRange := (show (⊥ : Subfield k) ≤ ι.fieldRange from bot_le) hb
      exact hi
    intro Q hQ
    cases Q with
    | zero => exact ⟨0, rfl⟩
    | some x y h =>
      obtain ⟨h', hFxy⟩ := hF x y h
      rw [hFxy] at hQ
      simp only [WeierstrassCurve.Affine.Point.some.injEq] at hQ
      obtain ⟨x₀, rfl⟩ := descend x hQ.1
      obtain ⟨y₀, rfl⟩ := descend y hQ.2
      have h₀ : E.toAffine.Nonsingular x₀ y₀ :=
        (E.toAffine.map_nonsingular (f := ι) ι.injective x₀ y₀).mp h
      exact ⟨.some x₀ y₀ h₀, rfl⟩

private lemma num_degree_of_top {k : Type} [Field k] {f : k[X]} {n : ℕ}
    (r : k[X]) (he : f = X ^ n + r) (hr : r.natDegree < n) :
    f.Monic ∧ f.natDegree = n := by
  rw [he]
  refine ⟨monic_X_pow_add (lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hr)), ?_⟩
  have h : r.natDegree < (X ^ n : k[X]).natDegree := by simpa only [natDegree_X_pow] using hr
  rw [natDegree_add_eq_left_of_natDegree_lt h, natDegree_X_pow]

private lemma quart_frob {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    (E : WeierstrassCurve (ZMod p)) (ι : ZMod p →+* k) :
    quart (E.map ι) ^ p =
      4 * (X ^ p) ^ 3 + C (E.map ι).b₂ * (X ^ p) ^ 2 +
        C (2 * (E.map ι).b₄) * X ^ p + C (E.map ι).b₆ := by
  have hfix (z : ZMod p) : frobenius k[X] p (C (ι z)) = C (ι z) := by
    rw [frobenius_def, ← map_pow, ← map_pow, ZMod.pow_card]
  have hx : frobenius k[X] p X = X ^ p := rfl
  rw [← frobenius_def p (quart (E.map ι))]
  simp only [quart, map_b₂, map_b₄, map_b₆, map_add, map_mul, map_pow, map_ofNat, hfix, hx]

private lemma num_square_expand {k : Type} [Field k] (q : k[X]) (m p : ℕ)
    (hm : m * 2 + 1 = p) :
    q * (1 + q ^ m) ^ 2 = q + 2 * q ^ (m + 1) + q ^ p := by
  rw [← hm, pow_succ q m, pow_succ q (m * 2), pow_mul q m 2]
  ring

set_option maxHeartbeats 1400000 in
lemma numerator_degree {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    (E : WeierstrassCurve (ZMod p)) (ι : ZMod p →+* k) (b : k) :
    (numerator (E.map ι) p - C b * tailPoly p).Monic ∧
      (numerator (E.map ι) p - C b * tailPoly p).natDegree = 2 * p + 1 := by
  by_cases hp2 : p = 2
  · subst p
    let W := E.map ι
    let h := C W.a₁ * X + C W.a₃
    let g := C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆
    let r := (X ^ 3 + g) + (X ^ 3 + g) * h + h ^ 3 - g ^ 2 -
      (X ^ 2 + X + C W.a₂) * X ^ 2 - C W.a₂ * X ^ 4 - C b * tailPoly 2
    refine num_degree_of_top r ?_ ?_
    · change numerator W 2 - C b * tailPoly 2 = X ^ 5 + r
      rw [numerator, if_pos rfl]
      dsimp only [numTwo, r, h, g, tailPoly]
      linear_combination
        ((X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) *
          ((C W.a₁ * X + C W.a₃) ^ 2 - X ^ 3) + X ^ 4 + C W.a₂ * X ^ 3) *
          CharP.cast_eq_zero k[X] 2
    · dsimp only [r, h, g, tailPoly]
      compute_degree <;> omega
  · have hp := (Fact.out : p.Prime)
    have hpmin := hp.two_le
    have hm : (p - 1) / 2 * 2 + 1 = p := by
      obtain ⟨j, hj⟩ := hp.odd_of_ne_two hp2
      omega
    have ht : (2 : k) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using CharP.cast_ne_zero_of_ne_of_prime k Nat.prime_two hp2
    have h4 : (4 : k) ≠ 0 := by
      rw [show (4 : k) = 2 * 2 by ring]
      exact mul_ne_zero ht ht
    have hinv : C (4⁻¹ : k) * (4 : k[X]) = 1 := by
      simpa only [map_mul, map_ofNat, map_one] using
        congrArg (C : k →+* k[X]) (inv_mul_cancel₀ h4)
    have htop : (X : k[X]) ^ (2 * p + 1) = (X ^ p) ^ 2 * X := by
      rw [pow_succ, Nat.mul_comm 2 p, pow_mul]
    let W := E.map ι
    let r := C (4⁻¹ : k) *
      (2 * quart W ^ ((p - 1) / 2 + 1) + 4 * X ^ p * X ^ 2 +
        2 * C W.b₂ * X ^ p * X + C (2 * W.b₄) * (X + X ^ p) + 2 * C W.b₆) -
      C b * tailPoly p
    refine num_degree_of_top r ?_ ?_
    · rw [numerator, if_neg hp2, oddNum, num_square_expand _ _ _ hm, quart_frob E ι, htop]
      dsimp only [r, W, quart, tailPoly]
      linear_combination (X ^ p) ^ 2 * X * hinv
    · dsimp only [r, quart, tailPoly]
      compute_degree <;> omega

private lemma two_in_fibre {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve (ZMod p))
    (a : ZMod p) {y z : ZMod p} (hy : E.toAffine.Equation a y)
    (hz : E.toAffine.Equation a z) (hne : y ≠ z) : 2 ≤ fibres E a := by
  change 1 < Nat.card {b : ZMod p // E.toAffine.Equation a b}
  apply Finite.one_lt_card_iff_nontrivial.mpr
  exact ⟨⟨⟨y, hy⟩, ⟨z, hz⟩, fun e => hne (congrArg Subtype.val e)⟩⟩

private lemma one_in_fibre {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve (ZMod p))
    (a : ZMod p) {y : ZMod p} (hy : E.toAffine.Equation a y) : 1 ≤ fibres E a := by
  change 0 < Nat.card {b : ZMod p // E.toAffine.Equation a b}
  exact Finite.card_pos_iff.mpr ⟨⟨y, hy⟩⟩

private lemma fibre_tail {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    (E : WeierstrassCurve (ZMod p)) (ι : ZMod p →+* k) (a : ZMod p) :
    (X - C (ι a)) ^ (2 - fibres E a) ∣ tailPoly p := by
  have hd : X - C (ι a) ∣ X ^ p - X := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X,
      ← map_pow, ZMod.pow_card, sub_self]
  exact pow_dvd_pow_of_dvd_of_le hd (Nat.sub_le _ _)

-- In characteristic two the linear coefficient determines which fibres split.
set_option maxHeartbeats 600000 in
private lemma numerator_fibre_two {k : Type} [Field k] [CharP k 2]
    (E : WeierstrassCurve (ZMod 2)) (ι : ZMod 2 →+* k) (a : ZMod 2) :
    (X - C (ι a)) ^ (2 - fibres E a) ∣ numTwo (E.map ι) := by
  let h := E.a₁ * a + E.a₃
  let f := a ^ 3 + E.a₂ * a ^ 2 + E.a₄ * a + E.a₆
  let H : k[X] := C (ι E.a₁) * X + C (ι E.a₃)
  let F : k[X] := X ^ 3 + C (ι E.a₂) * X ^ 2 + C (ι E.a₄) * X + C (ι E.a₆)
  let U : k[X] := 1 + H
  let V : k[X] := F + H
  have hH : H.eval (ι a) = ι h := by simp [H, h]
  have hF : F.eval (ι a) = ι f := by
    simp only [F, f, eval_add, eval_mul, eval_pow, eval_X, eval_C, map_add, map_mul, map_pow]
  have hU : U.eval (ι a) = 1 + ι h := by simp only [U, eval_add, eval_one, hH]
  have hV : V.eval (ι a) = ι f + ι h := by simp only [V, eval_add, hF, hH]
  have hy (y : ZMod 2) (he : y ^ 2 + h * y = f) : E.toAffine.Equation a y := by
    rw [WeierstrassCurve.Affine.equation_iff]
    dsimp only [h, f] at he
    linear_combination he
  change (X - C (ι a)) ^ (2 - fibres E a) ∣
    U ^ 2 * F + U * V * H - V ^ 2 - (X ^ 2 + X + C (ι E.a₂)) * tailPoly 2
  refine dvd_sub ?_ (dvd_mul_of_dvd_right (fibre_tail E ι a) _)
  have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hcases h with h0 | h1
  · have hpos := one_in_fibre E a (hy f (by rw [h0, zero_mul, add_zero, ZMod.pow_card]))
    have hd : X - C (ι a) ∣ U ^ 2 * F + U * V * H - V ^ 2 := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp only [eval_sub, eval_add, eval_mul, eval_pow, hU, hF, hV, hH, h0, map_zero,
        add_zero, mul_zero, one_pow, one_mul, ← map_pow, ZMod.pow_card, sub_self]
    exact dvd_trans (pow_dvd_pow (X - C (ι a)) (show 2 - fibres E a ≤ 1 by omega))
      (by simpa only [pow_one] using hd)
  · rcases hcases f with f0 | f1
    · have hy0 := hy 0 (by simp [f0])
      have hy1 := hy 1 (by rw [h1, f0, one_pow, one_mul, CharTwo.add_self_eq_zero])
      have htwo := two_in_fibre E a hy0 hy1 zero_ne_one
      rw [Nat.sub_eq_zero_of_le htwo, pow_zero]
      exact one_dvd _
    · have hu : X - C (ι a) ∣ U := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, hU, h1, map_one,
          CharTwo.add_self_eq_zero]
      have hv : X - C (ι a) ∣ V := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, hV, h1, f1, map_one,
          CharTwo.add_self_eq_zero]
      refine dvd_trans (pow_dvd_pow (X - C (ι a)) (Nat.sub_le 2 (fibres E a))) ?_
      refine dvd_sub (dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hu 2) _) ?_)
        (pow_dvd_pow_of_dvd hv 2)
      rw [sq]
      exact dvd_mul_of_dvd_left (mul_dvd_mul hu hv) _

-- For odd p, completing the square identifies the fibre with the square roots of q.
set_option maxHeartbeats 900000 in
private lemma numerator_fibre_odd {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    (E : WeierstrassCurve (ZMod p)) (ι : ZMod p →+* k) (a : ZMod p) (hp2 : p ≠ 2) :
    (X - C (ι a)) ^ (2 - fibres E a) ∣ oddNum (E.map ι) p := by
  have hp : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hdiv) hp.two_le)
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  let h := E.a₁ * a + E.a₃
  let f := a ^ 3 + E.a₂ * a ^ 2 + E.a₄ * a + E.a₆
  let q := h ^ 2 + 4 * f
  have hq : (quart (E.map ι)).eval (ι a) = ι q := by
    simp only [quart, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat,
      WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, q, h, f,
      map_add, map_mul, map_pow, map_ofNat]
    ring
  let y := fun r : ZMod p => (r - h) / 2
  have hy (r : ZMod p) (hr : r ^ 2 = q) : E.toAffine.Equation a (y r) := by
    have hlin : 2 * y r + h = r := by
      dsimp only [y]
      rw [mul_div_cancel₀ _ h2, sub_add_cancel]
    have hs : (2 * y r + h) ^ 2 = h ^ 2 + 4 * f := by rw [hlin]; exact hr
    rw [WeierstrassCurve.Affine.equation_iff]
    apply mul_left_cancel₀ h4
    dsimp only [h, f] at hs
    linear_combination hs
  unfold oddNum
  refine dvd_mul_of_dvd_right (dvd_sub ?_ (dvd_mul_of_dvd_right (fibre_tail E ι a) _)) _
  by_cases hzero : q = 0
  · have hpos := one_in_fibre E a (hy 0 (by simp [hzero]))
    have hd : X - C (ι a) ∣ quart (E.map ι) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, hq, hzero, map_zero]
    refine dvd_mul_of_dvd_left ?_ _
    exact dvd_trans (pow_dvd_pow (X - C (ι a)) (show 2 - fibres E a ≤ 1 by omega))
      (by simpa only [pow_one] using hd)
  rcases ZMod.pow_div_two_eq_neg_one_or_one p hzero with hplus | hminus
  · obtain ⟨r, hr⟩ := (ZMod.euler_criterion p hzero).mpr hplus
    have hrs : r ^ 2 = q := by rw [sq]; exact hr.symm
    have hrr : y r ≠ y (-r) := by
      intro he
      have he' : r - h = -r - h := (div_left_inj' h2).mp he
      have hr0 : r = 0 :=
        (mul_eq_zero.mp (show (2 : ZMod p) * r = 0 by linear_combination he')).resolve_left h2
      exact hzero (by simp [← hrs, hr0])
    have htwo := two_in_fibre E a (hy r hrs) (hy (-r) (by rw [neg_sq, hrs])) hrr
    rw [Nat.sub_eq_zero_of_le htwo, pow_zero]
    exact one_dvd _
  · have hmod := hp.odd_of_ne_two hp2
    have hhalf : (p - 1) / 2 = p / 2 := by
      have := Nat.odd_iff.mp hmod
      omega
    have hd : X - C (ι a) ∣ 1 + quart (E.map ι) ^ ((p - 1) / 2) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, eval_add, eval_one, eval_pow,
        hq, hhalf, ← map_pow, hminus, map_neg, map_one, add_neg_cancel]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd_of_le hd (Nat.sub_le _ _)) _

lemma numerator_fibre {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    (E : WeierstrassCurve (ZMod p)) (ι : ZMod p →+* k) (a : ZMod p) :
    (X - C (ι a)) ^ (2 - fibres E a) ∣ numerator (E.map ι) p := by
  by_cases h : p = 2
  · subst p
    rw [numerator, if_pos rfl]
    exact numerator_fibre_two E ι a
  · rw [numerator, if_neg h]
    exact numerator_fibre_odd E ι a h


private lemma sub_absc_cleared {k : Type} [Field k] (W : WeierstrassCurve k)
    {x y z t : k} (h : W.toAffine.Nonsingular x y)
    (h' : W.toAffine.Nonsingular z t) (hx : z ≠ x) :
    absc (W := W) (.some z t h' - .some x y h) * (z - x)^2 =
      (t + y + W.a₁*x + W.a₃)^2 + W.a₁*(z - x)*(t + y + W.a₁*x + W.a₃) -
        (z + x + W.a₂)*(z - x)^2 := by
  rw [sub_eq_add_neg, Affine.Point.neg_some, Affine.Point.add_of_X_ne hx,
    absc_some, Affine.addX, Affine.slope_of_X_ne hx, Affine.negY]
  have hd : z - x ≠ 0 := sub_ne_zero.mpr hx
  field_simp
  ring

private lemma eval_quart_square {k : Type} [Field k] (W : WeierstrassCurve k)
    {x y : k} (h : W.toAffine.Nonsingular x y) :
    (quart W).eval x = (2*y + W.a₁*x + W.a₃)^2 := by
  have he : y^2 + W.a₁*x*y + W.a₃*y = x^3 + W.a₂*x^2 + W.a₄*x + W.a₆ :=
    (Affine.equation_iff x y).mp h.1
  simp only [quart, eval_add, eval_mul, eval_ofNat, eval_C, eval_pow, eval_X,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  linear_combination -4 * he

private lemma odd_frob_square {p : ℕ} (hp : p % 2 = 1)
    {k : Type} [Field k] (z : k) :
    z^2 * (1 + (z^2)^((p-1)/2))^2 = (z^p + z)^2 := by
  have hn : 2*((p-1)/2) + 1 = p := by omega
  rw [← mul_pow, mul_add, mul_one, ← pow_mul, ← pow_succ', hn, add_comm z]

private lemma eval_odd_numerator {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    (W : WeierstrassCurve k) {x y : k} (h : W.toAffine.Nonsingular x y)
    (h₁ : W.a₁^p = W.a₁) (h₃ : W.a₃^p = W.a₃) (hp : p ≠ 2) :
    (oddNum W p).eval x =
      (y^p + y + W.a₁*x + W.a₃)^2 + W.a₁*(x^p - x)*(y^p + y + W.a₁*x + W.a₃) -
        (x^p + x + W.a₂)*(x^p - x)^2 := by
  have hprime : p.Prime := Fact.out
  have htwo : (2 : k) ≠ 0 := by
    intro hz
    apply hp
    apply (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp
    exact (CharP.cast_eq_zero_iff k p 2).mp (by simpa only [Nat.cast_two] using hz)
  have hfour : (4 : k) ≠ 0 := by
    rw [show (4 : k) = 2*2 by ring]
    exact mul_ne_zero htwo htwo
  have ht : (2 : k)^p = 2 := by
    simpa only [one_add_one_eq_two, one_pow] using add_pow_char (1 : k) 1 p
  have hf : (2*y + W.a₁*x + W.a₃)^p = 2*y^p + W.a₁*x^p + W.a₃ := by
    rw [add_pow_char _ _ p, add_pow_char _ _ p, mul_pow, mul_pow, ht, h₁, h₃]
  simp only [oddNum, tailPoly, eval_mul, eval_sub, eval_add, eval_C, eval_one,
    eval_pow, eval_ofNat, eval_X]
  rw [eval_quart_square W h, odd_frob_square (hprime.eq_two_or_odd.resolve_left hp), hf,
    WeierstrassCurve.b₂]
  apply mul_left_cancel₀ hfour
  rw [← mul_assoc, mul_inv_cancel₀ hfour, one_mul]
  ring

private lemma char_two_norm {k : Type} [Field k] [CharP k 2] (y b f : k)
    (he : y^2 + b*y = f) :
    (1+b)^2*f + (1+b)*(f+b)*b - (f+b)^2 =
      (y^2+y+b)^2 + (1+b)*b*(y^2+y+b) := by
  have ht : (2 : k) = 0 := CharTwo.two_eq_zero
  have hn : y^2+y+b = (1+b)*y + (f+b) := by
    rw [← he]
    linear_combination -(b*y) * ht
  rw [hn, ← he]
  linear_combination -((y^2 + b*y + b) * ((1+b)*y + (y^2 + b*y + b))) * ht

private lemma eval_two_numerator {k : Type} [Field k] [CharP k 2]
    (W : WeierstrassCurve k) {x y : k} (h : W.toAffine.Nonsingular x y)
    (h₁ : W.a₁^2 = W.a₁) (h₃ : W.a₃^2 = W.a₃) :
    (numTwo W).eval x =
      (y^2 + y + W.a₁*x + W.a₃)^2 + W.a₁*(x^2 - x)*(y^2 + y + W.a₁*x + W.a₃) -
        (x^2 + x + W.a₂)*(x^2 - x)^2 := by
  have he : y^2 + (W.a₁*x + W.a₃)*y = x^3 + W.a₂*x^2 + W.a₄*x + W.a₆ := by
    rw [add_mul, ← add_assoc]
    exact (Affine.equation_iff x y).mp h.1
  have hu : (1 + (W.a₁*x + W.a₃)) * (W.a₁*x + W.a₃) = W.a₁*(x^2 - x) := by
    rw [add_mul, one_mul, ← sq (W.a₁*x + W.a₃), add_pow_char _ _ 2, mul_pow,
      h₁, h₃, CharTwo.sub_eq_add]
    have ht : (2 : k) = 0 := CharTwo.two_eq_zero
    linear_combination W.a₃ * ht
  simp only [numTwo, tailPoly, eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, eval_one]
  rw [char_two_norm _ _ _ he, hu]
  ring

lemma numerator_eval {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    (E : WeierstrassCurve (ZMod p)) (ι : ZMod p →+* k) {x y : k}
    (h : (E.map ι).toAffine.Nonsingular x y)
    (h' : (E.map ι).toAffine.Nonsingular (x^p) (y^p)) (hx : x^p ≠ x) :
    (numerator (E.map ι) p).eval x =
      absc (W := E.map ι) (.some (x^p) (y^p) h' - .some x y h) * (x^p - x)^2 := by
  have ha (a : ZMod p) : (ι a)^p = ι a := by rw [← map_pow, ZMod.pow_card]
  rw [sub_absc_cleared _ h h' hx, numerator]
  by_cases hp : p = 2
  · subst p
    rw [if_pos rfl]
    exact eval_two_numerator (E.map ι) h (ha E.a₁) (ha E.a₃)
  · rw [if_neg hp]
    exact eval_odd_numerator (E.map ι) h (ha E.a₁) (ha E.a₃) hp

def missingPoly {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    (E : WeierstrassCurve (ZMod p)) (ι : ZMod p →+* k) : k[X] :=
  ∏ a : ZMod p, (X - C (ι a)) ^ (2 - fibres E a)

lemma count_factor {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    (E : WeierstrassCurve (ZMod p)) (ι : ZMod p →+* k)
    (hd : E.Δ ≠ 0) (b : k) [Fintype E.toAffine.Point]
    (u : E.toAffine.Point → k) (hu : Function.Injective u)
    (hn : ∀ T, (u T) ^ p ≠ u T)
    (hr : ∀ T, (numerator (E.map ι) p).eval (u T) = b * ((u T)^p - u T)^2) :
    numerator (E.map ι) p - C b * tailPoly p =
      missingPoly E ι * ∏ T, (X - C (u T)) := by
  classical
  have hdeg := numerator_degree E ι b
  let P := numerator (E.map ι) p - C b * tailPoly p
  let L := ∏ T, (X - C (u T))
  have hfix (a : ZMod p) : (ι a)^p = ι a := by rw [← map_pow, ZMod.pow_card]
  have hmiss : missingPoly E ι ∣ P := by
    unfold missingPoly
    refine Fintype.prod_dvd_of_coprime (fun _ _ h => (pairwise_coprime_X_sub_C ι.injective h).pow) ?_
    intro a
    have ha : (X - C (ι a)) ∣ (X^p-X) :=
      dvd_iff_isRoot.mpr (by simp [IsRoot, hfix])
    have ha' : (X - C (ι a)) ^ (2 - fibres E a) ∣ tailPoly p :=
      pow_dvd_pow_of_dvd_of_le ha (Nat.sub_le _ _)
    exact dvd_sub (numerator_fibre E ι a) (dvd_mul_of_dvd_right ha' _)
  have hL : L ∣ P := by
    apply Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hu)
    intro T
    exact dvd_iff_isRoot.mpr (by simp [IsRoot, P, tailPoly, hr])
  have hc : IsCoprime (missingPoly E ι) L := by
    apply IsCoprime.prod_left
    intro a _
    apply IsCoprime.prod_right
    intro T _
    have h : ι a ≠ u T := fun he => hn T (by rw [← he, hfix])
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit).pow_left
  have hmo (a : ZMod p) : ((X - C (ι a)) ^ (2 - fibres E a)).Monic :=
    (monic_X_sub_C _).pow _
  have hm : (missingPoly E ι).Monic := monic_prod_of_monic _ _ (fun a _ => hmo a)
  have hl : L.Monic := monic_prod_X_sub_C u _
  refine eq_of_monic_of_dvd_of_natDegree_le (hm.mul hl) hdeg.1 (hc.mul_dvd hmiss hL) ?_
  rw [hdeg.2, natDegree_mul hm.ne_zero hl.ne_zero]
  obtain ⟨hbound,hsize⟩ := fibres_card E hd
  have hsum : (∑ a : ZMod p, (2 - fibres E a)) + (∑ a : ZMod p, fibres E a) = 2*p := by
    rw [← Finset.sum_add_distrib]
    simp [Nat.sub_add_cancel (hbound _), ZMod.card, mul_comm]
  have hdm : (missingPoly E ι).natDegree = ∑ a : ZMod p, (2 - fibres E a) := by
    unfold missingPoly
    rw [natDegree_prod_of_monic _ _ (fun a _ => hmo a)]
    simp [natDegree_pow]
  have hdl : L.natDegree = Nat.card E.toAffine.Point := by
    unfold L
    rw [natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C (u a))]
    simp [Nat.card_eq_fintype_card]
  change 2*p+1 ≤ _ + L.natDegree
  rw [hdm, hdl, hsize]
  omega

lemma absc_eq {k : Type} [Field k] {W : WeierstrassCurve k} {P Q : W.toAffine.Point}
    (hp : P ≠ 0) (hq : Q ≠ 0) : absc P = absc Q ↔ P = Q ∨ P = -Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some a b h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some c d h' => exact Affine.Point.X_eq_iff

lemma absc_nofix {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    {W : WeierstrassCurve k} (F : W.toAffine.Point →+ W.toAffine.Point)
    (hf : ∀ (x y : k) (h : W.toAffine.Nonsingular x y),
        ∃ h', F (.some x y h) = .some (x ^ p) (y ^ p) h')
    (Q : W.toAffine.Point) (hne : F (F Q) ≠ Q) :
    Q ≠ 0 ∧ (absc Q)^p ≠ absc Q := by
  have hn : Q ≠ 0 := fun h => hne (by rw [h, map_zero, map_zero])
  have hfn : F Q ≠ 0 := by
    intro h
    cases Q with
    | zero => exact hn rfl
    | some x y hq =>
      obtain ⟨_,h'⟩ := hf _ _ hq
      rw [h'] at h
      contradiction
  have hx : absc (F Q) = (absc Q)^p := by
    cases Q with
    | zero => exact (hn rfl).elim
    | some x y hq =>
      obtain ⟨_,h'⟩ := hf _ _ hq
      rw [h']; rfl
  refine ⟨hn, fun h => hne ?_⟩
  rcases (absc_eq hfn hn).mp (hx.trans h) with he|he
  · rw [he, he]
  · rw [he, map_neg, he, neg_neg]

lemma translated {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    (E : WeierstrassCurve (ZMod p)) (ι : ZMod p →+* k) (hd : E.Δ ≠ 0)
    [Fintype E.toAffine.Point]
    (j : E.toAffine.Point →+ (E.map ι).toAffine.Point)
    (F : (E.map ι).toAffine.Point →+ (E.map ι).toAffine.Point)
    (hj : Function.Injective j)
    (hf : ∀ (x y : k) (h : (E.map ι).toAffine.Nonsingular x y),
        ∃ h', F (.some x y h) = .some (x ^ p) (y ^ p) h')
    (hfj : ∀ T, F (j T) = j T)
    (Q : (E.map ι).toAffine.Point) (hne : F (F Q) ≠ Q)
    (hopp : F Q - Q ≠ -(F Q - Q)) :
    numerator (E.map ι) p - C (absc (F Q - Q)) * tailPoly p =
      missingPoly E ι * ∏ T, (X - C (absc (Q + j T))) := by
  have hprop (T : E.toAffine.Point) :
      Q + j T ≠ 0 ∧ (absc (Q + j T))^p ≠ absc (Q + j T) :=
    absc_nofix F hf _ (by rw [map_add, hfj, map_add, hfj]; exact fun h => hne (add_right_cancel h))
  apply count_factor E ι hd _ (fun T => absc (Q + j T)) _ (fun T => (hprop T).2)
  · intro T
    have he : F (Q+j T) - (Q+j T) = F Q - Q := by rw [map_add, hfj]; abel
    rw [← he]
    have ht := hprop T
    generalize Q+j T = R at ht ⊢
    cases R with
    | zero => exact (ht.1 rfl).elim
    | some x y h =>
      obtain ⟨h', hh⟩ := hf x y h
      rw [hh]
      exact numerator_eval E ι h h' ht.2
  · intro T S h
    rcases (absc_eq (hprop T).1 (hprop S).1).mp h with he|he
    · exact hj (add_left_cancel he)
    · exfalso
      apply hopp
      have eq (U : E.toAffine.Point) : F (Q+j U) - (Q+j U) = F Q - Q := by rw [map_add, hfj]; abel
      calc
        _ = F (Q+j T) - (Q+j T) := (eq T).symm
        _ = -(F (Q+j S) - (Q+j S)) := by rw [he, map_neg]; abel
        _ = _ := by rw [eq S]

lemma absc_rational_ne {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    {W : WeierstrassCurve k} (F : W.toAffine.Point →+ W.toAffine.Point)
    (hf : ∀ (x y : k) (h : W.toAffine.Nonsingular x y),
        ∃ h', F (.some x y h) = .some (x ^ p) (y ^ p) h')
    {P Q : W.toAffine.Point} (hp : P ≠ 0) (hfp : F P = P)
    (hne : F (F Q) ≠ Q) : absc P ≠ absc Q := by
  have hn := absc_nofix F hf Q hne
  intro heq
  rcases (absc_eq hp hn.1).mp heq with h|h
  · rw [h] at hfp
    exact hne (by rw [hfp, hfp])
  · rw [h,map_neg,neg_inj] at hfp
    exact hne (by rw [hfp, hfp])

private def secantPairPoly {k : Type} [Field k] (W : WeierstrassCurve k) (x t z : k) : k :=
  z ^ 2 * (x - t) ^ 2 -
    z * (2 * (x + t) * x * t + W.b₂ * x * t + W.b₄ * (x + t) + W.b₆) +
    (x * t) ^ 2 - W.b₄ * x * t - W.b₆ * (x + t) - W.b₈

private lemma secantPair_expand {k : Type} [Field k] (x t z a b l m s p : k)
    (hs : (l + m) * (x - t) = s) (hp : l * m * (x - t) = p) :
    (z - (l ^ 2 + a * l - b - x - t)) * (z - (m ^ 2 + a * m - b - x - t)) *
      (t - x) ^ 2 =
    (z + b + x + t) ^ 2 * (x - t) ^ 2 -
      (z + b + x + t) * (s ^ 2 - 2 * p * (x - t) + a * s * (x - t)) +
      p ^ 2 + a * s * p + a ^ 2 * (x - t) * p := by
  rw [← hs, ← hp]
  ring

set_option maxHeartbeats 600000 in
private lemma secantPair_eval {k : Type} [Field k] {W : WeierstrassCurve k}
    (Q T : W.toAffine.Point) (z : k) (hQ : Q ≠ 0) (hT : T ≠ 0)
    (hTQ : absc T ≠ absc Q) :
    (z - absc (Q + T)) * (z - absc (Q - T)) * (absc T - absc Q) ^ 2 =
      secantPairPoly W (absc Q) (absc T) z := by
  cases Q with
  | zero => exact (hQ rfl).elim
  | some x y h =>
    cases T with
    | zero => exact (hT rfl).elim
    | some t u j =>
      have hxt : x ≠ t := Ne.symm hTQ
      have hd : x - t ≠ 0 := sub_ne_zero.mpr hxt
      have he := h.left
      have hf := j.left
      rw [WeierstrassCurve.Affine.equation_iff'] at he hf
      let l := W.toAffine.slope x t y u
      let m := W.toAffine.slope x t y (W.toAffine.negY t u)
      have hl : l * (x - t) = y - u := by
        dsimp only [l]
        rw [WeierstrassCurve.Affine.slope_of_X_ne hxt, div_mul_cancel₀ _ hd]
      have hm : m * (x - t) = y - (-u - W.a₁ * t - W.a₃) := by
        dsimp only [m]
        rw [WeierstrassCurve.Affine.slope_of_X_ne hxt]
        exact div_mul_cancel₀ (y - W.toAffine.negY t u) hd
      have hs : (l + m) * (x - t) = 2 * y + W.a₁ * t + W.a₃ := by
        rw [add_mul, hl, hm]
        ring
      have hp : l * m * (x - t) =
          x ^ 2 + x * t + t ^ 2 + W.a₂ * (x + t) + W.a₄ - W.a₁ * y := by
        apply mul_right_cancel₀ hd
        rw [show l * m * (x - t) * (x - t) = l * (x - t) * (m * (x - t)) by ring, hl, hm]
        linear_combination he - hf
      rw [sub_eq_add_neg (WeierstrassCurve.Affine.Point.some x y h)
        (WeierstrassCurve.Affine.Point.some t u j), WeierstrassCurve.Affine.Point.neg_some j]
      simp only [WeierstrassCurve.Affine.Point.add_of_X_ne hxt, absc_some]
      change (z - (l ^ 2 + W.a₁ * l - W.a₂ - x - t)) *
        (z - (m ^ 2 + W.a₁ * m - W.a₂ - x - t)) * (t - x) ^ 2 =
          secantPairPoly W x t z
      rw [secantPair_expand x t z W.a₁ W.a₂ l m _ _ hs hp]
      unfold secantPairPoly WeierstrassCurve.b₂ WeierstrassCurve.b₄
        WeierstrassCurve.b₆ WeierstrassCurve.b₈
      linear_combination -(4 * (z + W.a₂ + x + t) + W.a₁ ^ 2) * he

/-- Symmetry of the two secant factors after clearing the squared differences. -/
lemma biquadratic {k : Type} [Field k] {W : WeierstrassCurve k}
    (P Q T : W.toAffine.Point) (hP : P ≠ 0) (hQ : Q ≠ 0) (hT : T ≠ 0)
    (hPQ : absc P ≠ absc Q) (hTQ : absc T ≠ absc Q) :
    (absc P - absc (Q + T)) * (absc P - absc (Q - T)) * (absc T - absc Q) ^ 2 =
      (absc P - absc Q) ^ 2 * (absc T - absc (Q + P)) * (absc T - absc (Q - P)) := by
  rw [secantPair_eval Q T (absc P) hQ hT hTQ]
  calc
    _ = secantPairPoly W (absc Q) (absc P) (absc T) := by unfold secantPairPoly; ring
    _ = _ := by
      rw [← secantPair_eval Q P (absc T) hQ hP hPQ]
      ring

def gap {k H : Type} [Field k] [AddCommGroup H] [Fintype H] {W : WeierstrassCurve k}
    (j : H →+ W.toAffine.Point) (x : k) : k :=
  ∏ T : H, if T = 0 then 1 else (absc (j T) - x)

lemma gap_ne {k H : Type} [Field k] [AddCommGroup H] [Fintype H] {W : WeierstrassCurve k}
    (j : H →+ W.toAffine.Point) (x : k) (h : ∀ T, T ≠ 0 → absc (j T) ≠ x) :
    gap j x ≠ 0 := by
  unfold gap
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro T _
  by_cases hT : T = 0
  · rw [if_pos hT]
    exact one_ne_zero
  · rw [if_neg hT]
    exact sub_ne_zero.mpr (h T hT)

lemma paired {k H : Type} [Field k] [AddCommGroup H] [Fintype H] {W : WeierstrassCurve k}
    (j : H →+ W.toAffine.Point) (hj : Function.Injective j) (P Q : W.toAffine.Point)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hPQ : absc P ≠ absc Q)
    (hTQ : ∀ T, T ≠ 0 → absc (j T) ≠ absc Q) :
    (∏ T, (absc P - absc (Q + j T))) ^ 2 * gap j (absc Q) ^ 2 =
      ((absc P - absc Q) ^ 2) ^ (Nat.card H) *
        gap j (absc (Q + P)) * gap j (absc (Q - P)) := by
  have hneg : (∏ T : H, (absc P - absc (Q - j T))) =
      ∏ T : H, (absc P - absc (Q + j T)) := by
    refine Fintype.prod_equiv (Equiv.neg H) _ _ ?_
    intro T
    rw [Equiv.neg_apply, map_neg, sub_eq_add_neg Q (j T)]
  let g (x : k) (T : H) := if T = 0 then 1 else (absc (j T) - x)
  have hprod :
      (∏ T : H, (absc P - absc (Q + j T)) * (absc P - absc (Q - j T)) *
        (g (absc Q) T * g (absc Q) T)) =
      ∏ T : H, (absc P - absc Q) ^ 2 * g (absc (Q + P)) T * g (absc (Q - P)) T := by
    refine Finset.prod_congr rfl ?_
    intro T _
    by_cases hT : T = 0
    · subst T
      simp [g, pow_two]
    · have hjT : j T ≠ 0 := fun he => hT (hj (he.trans (map_zero j).symm))
      simpa only [g, if_neg hT, pow_two] using
        biquadratic P Q (j T) hP hQ hjT hPQ (hTQ T hT)
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hneg] at hprod
  simpa only [gap, g, pow_two, Nat.card_eq_fintype_card] using hprod

/-- Evaluate the factorisation at another three-torsion point and multiply the
contributions of opposite translates. -/
lemma transform_pair {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    (E : WeierstrassCurve (ZMod p)) (ι : ZMod p →+* k) (hd : E.Δ ≠ 0)
    [Fintype E.toAffine.Point]
    (j : E.toAffine.Point →+ (E.map ι).toAffine.Point)
    (F : (E.map ι).toAffine.Point →+ (E.map ι).toAffine.Point)
    (hj : Function.Injective j)
    (hf : ∀ (x y : k) (h : (E.map ι).toAffine.Nonsingular x y),
        ∃ h', F (.some x y h) = .some (x ^ p) (y ^ p) h')
    (hfj : ∀ T, F (j T) = j T)
    (P Q : (E.map ι).toAffine.Point) (hP : F (F P) ≠ P) (hQ : F (F Q) ≠ Q)
    (hopp : F Q - Q ≠ -(F Q - Q)) (hpq : absc P ≠ absc Q) :
    (absc (F P-P)-absc (F Q-Q))^2 * gap j (absc Q)^2 =
      ((missingPoly E ι).eval (absc P) / ((absc P)^p - absc P)^2)^2 *
        ((absc P-absc Q)^2)^(Nat.card E.toAffine.Point) *
        gap j (absc (Q+P)) * gap j (absc (Q-P)) := by
  have hp := absc_nofix F hf P hP
  have hq := absc_nofix F hf Q hQ
  have evalP : (numerator (E.map ι) p).eval (absc P) =
      absc (F P-P) * ((absc P)^p - absc P)^2 := by
    cases P with
    | zero => exact (hp.1 rfl).elim
    | some x y h =>
      obtain ⟨h',he⟩ := hf x y h
      rw [he]; exact numerator_eval E ι h h' hp.2
  have he := congrArg (Polynomial.eval (absc P)) (translated E ι hd j F hj hf hfj Q hQ hopp)
  simp only [eval_sub, eval_mul, eval_C, tailPoly, eval_pow, eval_X, evalP, eval_prod] at he
  have hdiff : absc (F P-P) - absc (F Q-Q) =
      ((missingPoly E ι).eval (absc P) / ((absc P)^p - absc P)^2) *
        ∏ T, (absc P - absc (Q + j T)) := by
    rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr hp.2)), sub_mul]
    exact he
  have hg (T : E.toAffine.Point) (hT : T ≠ 0) : absc (j T) ≠ absc Q :=
    absc_rational_ne F hf (fun h => hT (hj (h.trans (map_zero j).symm))) (hfj T) hQ
  rw [hdiff, mul_pow, mul_assoc, paired j hj P Q hp.1 hq.1 hpq hg]
  ring

private lemma line_injective {k : Type} [Field k] {W : WeierstrassCurve k}
    (e : V →+ W.toAffine.Point) (he : Function.Injective e) :
    Function.Injective (fun i => absc (e (vec i))) := by
  have hn (i) : e (vec i) ≠ 0 := fun h => vec_ne i (he (h.trans e.map_zero.symm))
  intro i j h
  rcases (absc_eq (hn i) (hn j)).mp h with h|h
  · exact distinct i j (Or.inl (he h))
  · rw [← map_neg] at h
    exact distinct i j (Or.inr (he h))

private lemma matrix_degree {k : Type} [Field k] {W : WeierstrassCurve k}
    (h3 : (3 : k) ≠ 0) (e : V →+ W.toAffine.Point) (he : Function.Injective e)
    (ht : ∀ Q, (3 : ℕ) • Q = 0 ↔ ∃ v, e v = Q)
    (L : Matrix (Fin 2) (Fin 2) (ZMod 3)) (hinj : Function.Injective L.mulVec)
    (e' : V →+ W.toAffine.Point) (he' : ∀ v, e' v = e (L.mulVec v))
    (N : ℕ) (hn : ¬ 3 ∣ N)
    (hpow : let x := fun i => absc (e (vec i))
            let y := fun i => absc (e' (vec i))
            (A y / B y)^2 = ((A x / B x)^2)^N) :
    L.det = (N : ZMod 3) := by
  let x := fun i => absc (e (vec i))
  let y := fun i => absc (e' (vec i))
  have hx : Function.Injective x := line_injective e he
  have hy : Function.Injective y :=
    line_injective e' (fun v w h => hinj (he (by rw [← he', ← he', h])))
  have hr : A x ^ 2 + A x * B x + B x ^ 2 = 0 := by
    apply cross_relation W h3 x hx
    intro i
    have ht' := (ht (e (vec i))).mpr ⟨vec i, rfl⟩
    have hn' : e (vec i) ≠ 0 := fun h => vec_ne i (he (h.trans e.map_zero.symm))
    dsimp only [x]
    generalize e (vec i) = Q at ht' hn' ⊢
    cases Q with
    | zero => exact (hn' rfl).elim
    | some a b h => exact torsion_quartic a b h ht'
  have him (i : Fin 4) (a b : ZMod 3) (hm : L.mulVec (vec i) = ![a,b]) :
      y i = x (idx a b) := by
    have hne : a ≠ 0 ∨ b ≠ 0 := by
      by_contra! h
      rw [h.1, h.2, show (![0,0] : V) = 0 by decide] at hm
      exact vec_ne i (hinj (hm.trans (Matrix.mulVec_zero _).symm))
    dsimp only [y, x]
    rw [he', hm]
    rcases representative a b hne with hv|hv
    · rw [hv]
    · rw [hv, map_neg, absc_neg]
  have hd : L.det ≠ 0 := by
    rwa [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hinj
  rw [Matrix.det_fin_two] at hd ⊢
  apply cubic_degree h3 x y hx hy hr N hn hpow
  refine image_products x y _ _ _ _ hd ?_ hr
  refine ⟨him 0 _ _ ?_, him 1 _ _ ?_, him 2 _ _ ?_, him 3 _ _ ?_⟩
  all_goals
    ext i
    fin_cases i <;> simp [vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

/-- The two products of differences acquire exactly the same auxiliary factors. -/
lemma cancel_aux {k : Type} [Field k] (x y g b : Fin 4 → k)
    (hx : Function.Injective x) (hy : Function.Injective y) (hg : ∀ i, g i ≠ 0)
    (n : ℕ)
    (h01 : (y 0-y 1)^2 * (g 1)^2 = b 0 * ((x 0-x 1)^2)^n * g 2 * g 3)
    (h32 : (y 3-y 2)^2 * (g 2)^2 = b 3 * ((x 3-x 2)^2)^n * g 0 * g 1)
    (h02 : (y 0-y 2)^2 * (g 2)^2 = b 0 * ((x 0-x 2)^2)^n * g 3 * g 1)
    (h31 : (y 3-y 1)^2 * (g 1)^2 = b 3 * ((x 3-x 1)^2)^n * g 0 * g 2) :
    (A y / B y)^2 = ((A x / B x)^2)^n := by
  have hbx : B x ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (hx.ne (by decide : (0 : Fin 4) ≠ 2)))
      (sub_ne_zero.mpr (hx.ne (by decide : (3 : Fin 4) ≠ 1)))
  have hby : B y ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (hy.ne (by decide : (0 : Fin 4) ≠ 2)))
      (sub_ne_zero.mpr (hy.ne (by decide : (3 : Fin 4) ≠ 1)))
  rw [div_pow, div_pow, div_pow, div_eq_div_iff (pow_ne_zero _ hby) (pow_ne_zero _ (pow_ne_zero _ hbx))]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (hg 1)) (pow_ne_zero 2 (hg 2)))
  unfold A B
  simp only [mul_pow]
  rw [show (y 2-y 3)^2 = (y 3-y 2)^2 by ring,
      show (x 2-x 3)^2 = (x 3-x 2)^2 by ring]
  have hA := congrArg₂ (· * ·) h01 h32
  have hB := congrArg₂ (· * ·) h02 h31
  linear_combination ((x 0-x 2)^2)^n * ((x 3-x 1)^2)^n * hA -
    ((x 0-x 1)^2)^n * ((x 3-x 2)^2)^n * hB

set_option maxHeartbeats 1200000 in
/-- The cross-ratio changes by a power equal to the number of rational points. -/
private lemma norm_action {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    (E : WeierstrassCurve (ZMod p)) (ι : ZMod p →+* k) (hd : E.Δ ≠ 0)
    [Fintype E.toAffine.Point]
    (j : E.toAffine.Point →+ (E.map ι).toAffine.Point)
    (F : (E.map ι).toAffine.Point →+ (E.map ι).toAffine.Point)
    (hj : Function.Injective j)
    (hf : ∀ (x y : k) (h : (E.map ι).toAffine.Nonsingular x y),
        ∃ h', F (.some x y h) = .some (x ^ p) (y ^ p) h')
    (hfj : ∀ T, F (j T) = j T)
    (e : V →+ (E.map ι).toAffine.Point) (he : Function.Injective e)
    (e' : V →+ (E.map ι).toAffine.Point) (he' : Function.Injective e')
    (hdiff : ∀ v, F (e v) - e v = e' v)
    (hfree : ∀ i, F (F (e (vec i))) ≠ e (vec i)) :
    let x := fun i => absc (e (vec i))
    let y := fun i => absc (e' (vec i))
    (A y / B y)^2 = ((A x / B x)^2)^(Nat.card E.toAffine.Point) := by
  let x := fun i => absc (e (vec i))
  let y := fun i => absc (e' (vec i))
  let g := fun i => gap j (x i)
  let b := fun i => ((missingPoly E ι).eval (x i) / ((x i)^p - x i)^2)^2
  have hx : Function.Injective x := line_injective e he
  have hy : Function.Injective y := line_injective e' he'
  have hg (i) : g i ≠ 0 := by
    refine gap_ne j (x i) (fun T hT => ?_)
    exact absc_rational_ne F hf (fun h => hT (hj (h.trans (map_zero j).symm))) (hfj T) (hfree i)
  have hpair (a c : Fin 4) (hne : a ≠ c) :
      (y a-y c)^2 * (g c)^2 = b a * ((x a-x c)^2)^(Nat.card E.toAffine.Point) *
          gap j (absc (e (vec c + vec a))) * gap j (absc (e (vec c - vec a))) := by
    have hop : F (e (vec c)) - e (vec c) ≠ -(F (e (vec c)) - e (vec c)) := by
      rw [hdiff, ← e'.map_neg]
      exact fun h => (by decide : ∀ i, vec i ≠ -vec i) c (he' h)
    have h := transform_pair E ι hd j F hj hf hfj _ _ (hfree a) (hfree c) hop (hx.ne hne)
    rw [hdiff, hdiff, ← e.map_add, ← e.map_sub] at h
    exact h
  apply cancel_aux x y g b hx hy hg
  · have h := hpair 0 1 (by decide)
    rw [show vec 1 + vec 0 = vec 2 by decide, show vec 1 - vec 0 = -vec 3 by decide,
      map_neg, absc_neg] at h
    exact h
  · have h := hpair 3 2 (by decide)
    rw [show vec 2 + vec 3 = -vec 0 by decide, show vec 2 - vec 3 = -vec 1 by decide,
      map_neg, map_neg, absc_neg, absc_neg] at h
    exact h
  · have h := hpair 0 2 (by decide)
    rw [show vec 2 + vec 0 = -vec 3 by decide, show vec 2 - vec 0 = vec 1 by decide,
      map_neg, absc_neg] at h
    exact h
  · have h := hpair 3 1 (by decide)
    rw [show vec 1 + vec 3 = vec 0 by decide, show vec 1 - vec 3 = -vec 2 by decide,
      map_neg, absc_neg] at h
    exact h

set_option maxHeartbeats 1600000 in
private lemma inert_trace {p : ℕ} [Fact p.Prime] (hp2 : p % 3 = 2)
    (E : WeierstrassCurve (ZMod p)) (hd : E.Δ ≠ 0) (hn : ¬ 3 ∣ Nat.card E.toAffine.Point)
    (k : Type) [Field k] [CharP k p] (ι : ZMod p →+* k)
    (e : V →+ (E.map ι).toAffine.Point)
    (M : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
    (he : Function.Injective e)
    (ht : ∀ Q, (3 : ℕ) • Q = 0 ↔ ∃ v, e v = Q)
    (hf : ∀ v x y h, e v = .some x y h →
      ∃ h', e (M.1.mulVec v) = .some (x ^ p) (y ^ p) h') :
    M.1.trace = (((p : ℤ) + 1 - (Nat.card E.toAffine.Point : ℤ)) : ZMod 3) := by
  have hp : p.Prime := Fact.out
  have hp3 : p ≠ 3 := by omega
  have h3 : (3 : k) ≠ 0 := by
    have h : ¬ p ∣ 3 := fun hd' =>
      hp3 (((Nat.dvd_prime Nat.prime_three).mp hd').resolve_left hp.ne_one)
    simpa using (show (↑(3 : ℕ) : k) ≠ 0 from mt (CharP.cast_eq_zero_iff k p 3).mp h)
  have hpz : (p : ZMod 3) = -1 := by
    have heq : (p : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := by
      rw [← Nat.div_add_mod p 3]; push_cast; simp [show (3 : ZMod 3) = 0 by decide]
    rw [heq, hp2]
    decide
  have hM := det_frob p hp hp3 k (E.map ι) e M he (map_add e) ht hf
  rw [hpz] at hM
  obtain ⟨j,F,hj,hφ,hfj,hfix⟩ := rational_frob E ι
  have hFp (v : V) : F (e v) = e (M.1.mulVec v) := by
    cases hv : e v with
    | zero =>
      have hv0 : v = 0 := he (hv.trans e.map_zero.symm)
      rw [hv0, Matrix.mulVec_zero, e.map_zero]
      exact F.map_zero
    | some x y h =>
      obtain ⟨_, h1⟩ := hf _ _ _ _ hv
      obtain ⟨_, h2⟩ := hφ _ _ h
      exact h2.trans h1.symm
  obtain ⟨hm,hplus,htr⟩ := matrices E (E.map ι) j F hj hfix hn e he M.1 hM hFp
  let e' : V →+ (E.map ι).toAffine.Point := F.comp e - e
  have heq (v) : e' v = e ((M.1 - 1).mulVec v) := by
    change F (e v) - e v = _
    rw [hFp, Matrix.sub_mulVec, Matrix.one_mulVec, map_sub]
  have hinj : Function.Injective e' := fun v w h => hm (he (by rw [← heq, ← heq, h]))
  have hfree (i : Fin 4) : F (F (e (vec i))) ≠ e (vec i) := by
    intro h
    rw [hFp, hFp] at h
    have hh := he h
    apply vec_ne i
    apply hm
    apply hplus
    simp only [Matrix.mulVec_zero, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec,
      Matrix.mulVec_sub, hh]
    abel
  letI : Finite E.toAffine.Point := Nat.finite_of_card_ne_zero (fun h => hn (h.symm ▸ dvd_zero 3))
  letI : Fintype E.toAffine.Point := Fintype.ofFinite _
  have hpow := norm_action E ι hd j F hj hφ hfj e he e' hinj (fun _ => rfl) hfree
  have hdg := matrix_degree h3 e he ht (M.1-1) hm e' heq _ hn hpow
  rw [htr] at hdg
  push_cast
  rw [hpz, neg_add_cancel, zero_sub, ← hdg, neg_neg]

end HWTrace
end

open scoped Classical in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro p hp hp2 E hd hn k _ ι e M he ha ht hf
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP k p := (RingHom.charP_iff_charP ι p).mp (ZMod.charP p)
  let e₀ : (Fin 2 → ZMod 3) →+ (E.map ι).toAffine.Point :=
    { toFun := e
      map_zero' := by
        have h := ha 0 0
        rw [add_zero] at h
        exact (add_left_cancel (show e 0 + e 0 = e 0 + 0 by rw [← h, add_zero]))
      map_add' := ha }
  exact HWTrace.inert_trace hp2 E hd hn k ι e₀ M he ht hf
