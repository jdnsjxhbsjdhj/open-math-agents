import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
The four lines in the three-torsion have distinct x-coordinates. The quartic
for these coordinates forces their cross-ratio to be equianharmonic. Ordering
the lines therefore selects a primitive cube root of unity, which changes to
its inverse under an odd permutation. Comparing the two actions of Frobenius
gives the determinant, including in characteristic two.
-/

open WeierstrassCurve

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

open scoped Classical in
theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro p hp hp3 E _ k _ ι e M he ha ht hf
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP k p := (RingHom.charP_iff_charP ι p).mp (ZMod.charP p)
  exact HWDet.det_frob p hp hp3 k (E.map ι) e M he ha ht hf
