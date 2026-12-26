import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Proof of R1.H3: Velu 2-isogeny invariance of Mordell-Weil twist rank.
Given a rational 2-torsion point `(e, 0)` on `E : y^2 = x^3 + A x + B` and reduced model `E0`
with `g^4 * E0.A = -15 e^2 - 4 A`, `g^6 * E0.B = -22 e^3 - 8 A e`, for every nonzero integer
twist `d` we translate `E^d` and `E0^d` to quadratic models `W1 : y^2 = x^3 + a x^2 + b x` and
`W2 : y^2 = x^3 - 2 a x^2 + (a^2 - 4 b) x`, construct the explicit 2-isogeny `phi : W1 ->+ W2`
and its dual `psi : W2 ->+ W1` satisfying `psi (phi P) = 2 * P` and `phi (psi Q) = 2 * Q`,
and deduce `Module.finrank Z (E^d).Point = Module.finrank Z (E0^d).Point`. -/

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R2_H1_R1_H3

open EllipticCurveRank WeierstrassCurve WeierstrassCurve.Affine

private lemma rank_le_of_two_isogeny {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (g : B →+ A) (hgf : ∀ x : A, g (f x) = (2 : ℕ) • x) :
    Module.rank ℤ A ≤ Module.rank ℤ B := by
  rw [Module.rank_def]
  refine ciSup_le fun ⟨s, hs⟩ ↦ ?_
  have hli : LinearIndependent ℤ (fun x : s ↦ f x.1) := by
    have hs' : LinearIndependent ℤ (fun x : s ↦ x.1) := hs
    rw [linearIndependent_iff'] at hs' ⊢
    intro t c hsum i hi
    have hmap : ∑ j ∈ t, (2 * c j) • j.1 = 0 := by
      have h0 : g (∑ j ∈ t, c j • f j.1) = 0 := by rw [hsum, map_zero]
      rw [map_sum] at h0
      have hterm : ∀ j ∈ t, g (c j • f j.1) = (2 * c j) • j.1 := by
        intro j _
        rw [map_zsmul, hgf, ← natCast_zsmul, smul_smul, mul_comm]
        rfl
      rwa [Finset.sum_congr rfl hterm] at h0
    have h2c : (2 : ℤ) * c i = 0 := hs' t (fun j ↦ 2 * c j) hmap i hi
    omega
  exact hli.cardinal_le_rank

private lemma finrank_eq_of_two_isogeny {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (φ : G →+ H) (ψ : H →+ G)
    (hψφ : ∀ x : G, ψ (φ x) = (2 : ℕ) • x)
    (hφψ : ∀ y : H, φ (ψ y) = (2 : ℕ) • y) :
    Module.finrank ℤ G = Module.finrank ℤ H := by
  have hrk : Module.rank ℤ G = Module.rank ℤ H :=
    le_antisymm (rank_le_of_two_isogeny φ ψ hψφ) (rank_le_of_two_isogeny ψ φ hφψ)
  simp [Module.finrank, hrk]

private lemma point_some_eq {W : Affine ℚ} {x₁ y₁ x₂ y₂ : ℚ}
    {h₁ : W.Nonsingular x₁ y₁} {h₂ : W.Nonsingular x₂ y₂}
    (hx : x₁ = x₂) (hy : y₁ = y₂) : Point.some x₁ y₁ h₁ = Point.some x₂ y₂ h₂ := by
  subst hx; subst hy; rfl

private def shortModel (A B : ℚ) : Affine ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := A, a₆ := B }

private def quadModel (a b : ℚ) : Affine ℚ :=
  { a₁ := 0, a₂ := a, a₃ := 0, a₄ := b, a₆ := 0 }

private lemma quadModel_eq {a b x y : ℚ} (h : (quadModel a b).Nonsingular x y) :
    y ^ 2 = x ^ 3 + a * x ^ 2 + b * x := by
  have h1 := ((quadModel a b).equation_iff x y).mp h.1
  simpa [quadModel] using h1

private lemma quadModel_addY {a b x₁ x₂ y₁ L : ℚ} :
    (quadModel a b).addY x₁ x₂ y₁ L = -(L * ((quadModel a b).addX x₁ x₂ L - x₁) + y₁) := by
  simp [addY, negY, negAddY, quadModel]

private lemma quadModel_nonsingular_of_eq {a b x y : ℚ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (heq : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x) :
    (quadModel a b).Nonsingular x y := by
  rw [Affine.nonsingular_iff', Affine.equation_iff]
  simp only [quadModel, zero_mul, add_zero, zero_sub]
  refine ⟨heq, ?_⟩
  by_contra h
  push Not at h
  obtain ⟨hx, hy⟩ := h
  have hy0 : y = 0 := by linarith
  have h1 : x ^ 3 + a * x ^ 2 + b * x = 0 := by linear_combination -heq + y * hy0
  have h2 : 3 * x ^ 2 + 2 * a * x + b = 0 := by linarith
  by_cases hx0 : x = 0
  · rw [hx0] at h2
    apply hb
    linarith
  · have h3 : x ^ 2 + a * x + b = 0 := by
      have : x * (x ^ 2 + a * x + b) = 0 := by linear_combination h1
      exact (mul_eq_zero.mp this).resolve_left hx0
    have h4 : 2 * x ^ 2 + a * x = 0 := by linear_combination h2 - h3
    have h5 : 2 * x + a = 0 := by
      have : x * (2 * x + a) = 0 := by linear_combination h4
      exact (mul_eq_zero.mp this).resolve_left hx0
    apply hd
    linear_combination (a + 2 * x) * h5 - 4 * h3

private lemma short_scale_nonsing {A B u x y : ℚ} (hu : u ≠ 0) :
    (shortModel (u ^ 4 * A) (u ^ 6 * B)).Nonsingular (u ^ 2 * x) (u ^ 3 * y) ↔
      (shortModel A B).Nonsingular x y := by
  simp only [nonsingular_iff', equation_iff, shortModel, zero_mul, mul_zero, add_zero, zero_sub]
  have heq : (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 + u ^ 4 * A * (u ^ 2 * x) + u ^ 6 * B ↔
      y ^ 2 = x ^ 3 + A * x + B := by
    calc
      _ ↔ u ^ 6 * y ^ 2 = u ^ 6 * (x ^ 3 + A * x + B) := by ring_nf
      _ ↔ _ := mul_right_inj' (pow_ne_zero 6 hu)
  rw [heq]
  have hx : -(3 * (u ^ 2 * x) ^ 2 + u ^ 4 * A) = u ^ 4 * (-(3 * x ^ 2 + A)) := by ring
  have hy : 2 * (u ^ 3 * y) = u ^ 3 * (2 * y) := by ring
  rw [hx, hy]
  simp [pow_ne_zero _ hu]

private lemma short_scale_slope {A B u : ℚ} (hu : u ≠ 0) (x₁ x₂ y₁ y₂ : ℚ) :
    (shortModel (u ^ 4 * A) (u ^ 6 * B)).slope (u ^ 2 * x₁) (u ^ 2 * x₂)
        (u ^ 3 * y₁) (u ^ 3 * y₂) =
      u * (shortModel A B).slope x₁ x₂ y₁ y₂ := by
  simp only [Affine.slope, negY, shortModel, zero_mul, mul_zero, add_zero, sub_zero]
  have hy : u ^ 3 * y₁ = -(u ^ 3 * y₂) ↔ y₁ = -y₂ := by
    rw [← mul_neg, mul_right_inj' (pow_ne_zero 3 hu)]
  simp only [mul_right_inj' (pow_ne_zero 2 hu), hy]
  split_ifs
  · simp
  · calc
      _ = (u ^ 3 * (u * (3 * x₁ ^ 2 + A))) / (u ^ 3 * (y₁ - -y₁)) := by congr 1 <;> ring
      _ = _ := by rw [mul_div_mul_left _ _ (pow_ne_zero 3 hu), mul_div_assoc]
  · calc
      _ = (u ^ 2 * (u * (y₁ - y₂))) / (u ^ 2 * (x₁ - x₂)) := by congr 1 <;> ring
      _ = _ := by rw [mul_div_mul_left _ _ (pow_ne_zero 2 hu), mul_div_assoc]

private def shortScaleFun (A B u : ℚ) (hu : u ≠ 0) :
    (shortModel A B).Point → (shortModel (u ^ 4 * A) (u ^ 6 * B)).Point
  | .zero => 0
  | .some x y h => .some (u ^ 2 * x) (u ^ 3 * y) ((short_scale_nonsing hu).mpr h)

private noncomputable def shortScaleEquiv (A B u : ℚ) (hu : u ≠ 0) :
    (shortModel A B).Point ≃+ (shortModel (u ^ 4 * A) (u ^ 6 * B)).Point := by
  refine AddEquiv.ofBijective
    ({ toFun := shortScaleFun A B u hu
       map_zero' := rfl
       map_add' := fun P Q ↦ ?_ } :
      (shortModel A B).Point →+ (shortModel (u ^ 4 * A) (u ^ 6 * B)).Point) ?_
  · cases P with
    | zero => rfl
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => rfl
      | some x₂ y₂ h₂ =>
        have hv : (u ^ 2 * x₁ = u ^ 2 * x₂ ∧
            u ^ 3 * y₁ = (shortModel (u ^ 4 * A) (u ^ 6 * B)).negY (u ^ 2 * x₂) (u ^ 3 * y₂)) ↔
            (x₁ = x₂ ∧ y₁ = (shortModel A B).negY x₂ y₂) := by
          simp only [negY, shortModel, zero_mul, sub_zero, ← mul_neg,
            mul_right_inj' (pow_ne_zero 2 hu), mul_right_inj' (pow_ne_zero 3 hu)]
        by_cases hxy : x₁ = x₂ ∧ y₁ = (shortModel A B).negY x₂ y₂
        · rw [Point.add_of_Y_eq hxy.1 hxy.2]
          change 0 = Point.some _ _ _ + Point.some _ _ _
          rw [Point.add_of_Y_eq (hv.mpr hxy).1 (hv.mpr hxy).2]
        · have hxy' := mt hv.mp hxy
          rw [Point.add_some hxy]
          change Point.some _ _ _ = Point.some _ _ _ + Point.some _ _ _
          rw [Point.add_some hxy']
          apply point_some_eq
          · rw [short_scale_slope hu]; simp only [addX, shortModel]; ring
          · rw [short_scale_slope hu]; simp only [addY, negY, negAddY, addX, shortModel]; ring
  · constructor
    · intro P Q he
      cases P with
      | zero => cases Q <;> cases he; rfl
      | some x₁ y₁ h₁ =>
        cases Q with
        | zero => cases he
        | some x₂ y₂ h₂ =>
          have hh := Point.some.inj he
          exact point_some_eq ((mul_right_inj' (pow_ne_zero 2 hu)).mp hh.1)
            ((mul_right_inj' (pow_ne_zero 3 hu)).mp hh.2)
    · intro Q
      cases Q with
      | zero => exact ⟨0, rfl⟩
      | some x y h =>
        have hx : u ^ 2 * (x / u ^ 2) = x := by field_simp
        have hy : u ^ 3 * (y / u ^ 3) = y := by field_simp
        have hn : (shortModel A B).Nonsingular (x / u ^ 2) (y / u ^ 3) :=
          (short_scale_nonsing hu).mp (by simpa only [hx, hy] using h)
        refine ⟨.some _ _ hn, ?_⟩
        change Point.some (u ^ 2 * (x / u ^ 2)) (u ^ 3 * (y / u ^ 3)) _ = Point.some x y h
        exact point_some_eq hx hy

private lemma short_to_quad_nonsing {A B r x y : ℚ} (hr : r ^ 3 + A * r + B = 0) :
    (quadModel (3 * r) (3 * r ^ 2 + A)).Nonsingular (x - r) y ↔
      (shortModel A B).Nonsingular x y := by
  simp only [nonsingular_iff', equation_iff, quadModel, shortModel, zero_mul, mul_zero,
    add_zero, zero_sub]
  have hpoly : (x - r) ^ 3 + 3 * r * (x - r) ^ 2 + (3 * r ^ 2 + A) * (x - r) =
      x ^ 3 + A * x + B := by
    linear_combination -hr
  have hderiv : 3 * (x - r) ^ 2 + 2 * (3 * r) * (x - r) + (3 * r ^ 2 + A) =
      3 * x ^ 2 + A := by ring
  rw [hpoly, hderiv]

private lemma short_to_quad_slope {A B r : ℚ} (x₁ x₂ y₁ y₂ : ℚ) :
    (quadModel (3 * r) (3 * r ^ 2 + A)).slope (x₁ - r) (x₂ - r) y₁ y₂ =
      (shortModel A B).slope x₁ x₂ y₁ y₂ := by
  simp only [Affine.slope, negY, quadModel, shortModel, zero_mul, mul_zero, add_zero, sub_zero]
  have hx : x₁ - r = x₂ - r ↔ x₁ = x₂ := by constructor <;> intro h <;> linarith
  simp only [hx]
  split_ifs
  · rfl
  · congr 1; ring
  · congr 1; ring

private def shortToQuadFun (A B r : ℚ) (hr : r ^ 3 + A * r + B = 0) :
    (shortModel A B).Point → (quadModel (3 * r) (3 * r ^ 2 + A)).Point
  | .zero => 0
  | .some x y h => .some (x - r) y ((short_to_quad_nonsing hr).mpr h)

private noncomputable def shortToQuadEquiv (A B r : ℚ) (hr : r ^ 3 + A * r + B = 0) :
    (shortModel A B).Point ≃+ (quadModel (3 * r) (3 * r ^ 2 + A)).Point := by
  refine AddEquiv.ofBijective
    ({ toFun := shortToQuadFun A B r hr
       map_zero' := rfl
       map_add' := fun P Q ↦ ?_ } :
      (shortModel A B).Point →+ (quadModel (3 * r) (3 * r ^ 2 + A)).Point) ?_
  · cases P with
    | zero => rfl
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => rfl
      | some x₂ y₂ h₂ =>
        have hv : (x₁ - r = x₂ - r ∧
            y₁ = (quadModel (3 * r) (3 * r ^ 2 + A)).negY (x₂ - r) y₂) ↔
            (x₁ = x₂ ∧ y₁ = (shortModel A B).negY x₂ y₂) := by
          simp only [negY, quadModel, shortModel, zero_mul, sub_zero]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩
        by_cases hxy : x₁ = x₂ ∧ y₁ = (shortModel A B).negY x₂ y₂
        · rw [Point.add_of_Y_eq hxy.1 hxy.2]
          change 0 = Point.some _ _ _ + Point.some _ _ _
          rw [Point.add_of_Y_eq (hv.mpr hxy).1 (hv.mpr hxy).2]
        · have hxy' := mt hv.mp hxy
          rw [Point.add_some hxy]
          change Point.some _ _ _ = Point.some _ _ _ + Point.some _ _ _
          rw [Point.add_some hxy']
          apply point_some_eq
          · rw [short_to_quad_slope]; simp only [addX, quadModel, shortModel]; ring
          · rw [short_to_quad_slope]; simp only [addY, negY, negAddY, addX, quadModel, shortModel]; ring
  · constructor
    · intro P Q he
      cases P with
      | zero => cases Q <;> cases he; rfl
      | some x₁ y₁ h₁ =>
        cases Q with
        | zero => cases he
        | some x₂ y₂ h₂ =>
          have hh := Point.some.inj he
          exact point_some_eq (by linarith [hh.1]) hh.2
    · intro Q
      cases Q with
      | zero => exact ⟨0, rfl⟩
      | some x y h =>
        have hx : (x + r) - r = x := by ring
        have hn : (shortModel A B).Nonsingular (x + r) y :=
          (short_to_quad_nonsing hr).mp (by simpa only [hx] using h)
        refine ⟨.some _ _ hn, ?_⟩
        change Point.some ((x + r) - r) y _ = Point.some x y h
        exact point_some_eq hx rfl

private lemma quad_scale_nonsing {a b u x y : ℚ} (hu : u ≠ 0) :
    (quadModel (u ^ 2 * a) (u ^ 4 * b)).Nonsingular (u ^ 2 * x) (u ^ 3 * y) ↔
      (quadModel a b).Nonsingular x y := by
  simp only [nonsingular_iff', equation_iff, quadModel, zero_mul, add_zero, zero_sub]
  have heq : (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 + u ^ 2 * a * (u ^ 2 * x) ^ 2 +
        u ^ 4 * b * (u ^ 2 * x) ↔ y ^ 2 = x ^ 3 + a * x ^ 2 + b * x := by
    calc
      _ ↔ u ^ 6 * y ^ 2 = u ^ 6 * (x ^ 3 + a * x ^ 2 + b * x) := by ring_nf
      _ ↔ _ := mul_right_inj' (pow_ne_zero 6 hu)
  rw [heq]
  have hx : -(3 * (u ^ 2 * x) ^ 2 + 2 * (u ^ 2 * a) * (u ^ 2 * x) + u ^ 4 * b) =
      u ^ 4 * (-(3 * x ^ 2 + 2 * a * x + b)) := by ring
  have hy : 2 * (u ^ 3 * y) = u ^ 3 * (2 * y) := by ring
  rw [hx, hy]
  simp [pow_ne_zero _ hu]

private lemma quad_scale_nonsing' {a b a' b' u x y : ℚ} (hu : u ≠ 0)
    (ha : u ^ 2 * a = a') (hb : u ^ 4 * b = b')
    (h : (quadModel a b).Nonsingular x y) :
    (quadModel a' b').Nonsingular (u ^ 2 * x) (u ^ 3 * y) := by
  subst ha; subst hb; exact (quad_scale_nonsing hu).mpr h

private lemma quad_scale_slope {a b u : ℚ} (hu : u ≠ 0) (x₁ x₂ y₁ y₂ : ℚ) :
    (quadModel (u ^ 2 * a) (u ^ 4 * b)).slope (u ^ 2 * x₁) (u ^ 2 * x₂)
        (u ^ 3 * y₁) (u ^ 3 * y₂) =
      u * (quadModel a b).slope x₁ x₂ y₁ y₂ := by
  simp only [Affine.slope, negY, quadModel, zero_mul, sub_zero]
  have hy : u ^ 3 * y₁ = -(u ^ 3 * y₂) ↔ y₁ = -y₂ := by
    rw [← mul_neg, mul_right_inj' (pow_ne_zero 3 hu)]
  simp only [mul_right_inj' (pow_ne_zero 2 hu), hy]
  split_ifs
  · simp
  · calc
      _ = (u ^ 3 * (u * (3 * x₁ ^ 2 + 2 * a * x₁ + b))) / (u ^ 3 * (y₁ - -y₁)) := by
        congr 1 <;> ring
      _ = _ := by rw [mul_div_mul_left _ _ (pow_ne_zero 3 hu), mul_div_assoc]
  · calc
      _ = (u ^ 2 * (u * (y₁ - y₂))) / (u ^ 2 * (x₁ - x₂)) := by congr 1 <;> ring
      _ = _ := by rw [mul_div_mul_left _ _ (pow_ne_zero 2 hu), mul_div_assoc]

private def quadScaleFun {a b a' b' u : ℚ} (hu : u ≠ 0)
    (ha : u ^ 2 * a = a') (hb : u ^ 4 * b = b') :
    (quadModel a b).Point → (quadModel a' b').Point
  | .zero => 0
  | .some x y h => .some (u ^ 2 * x) (u ^ 3 * y) (quad_scale_nonsing' hu ha hb h)

private noncomputable def quadScaleHom {a b a' b' u : ℚ} (hu : u ≠ 0)
    (ha : u ^ 2 * a = a') (hb : u ^ 4 * b = b') :
    (quadModel a b).Point →+ (quadModel a' b').Point where
  toFun := quadScaleFun hu ha hb
  map_zero' := rfl
  map_add' P Q := by
    subst ha; subst hb
    cases P with
    | zero => rfl
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => rfl
      | some x₂ y₂ h₂ =>
        have hv : (u ^ 2 * x₁ = u ^ 2 * x₂ ∧
            u ^ 3 * y₁ = (quadModel (u ^ 2 * a) (u ^ 4 * b)).negY (u ^ 2 * x₂) (u ^ 3 * y₂)) ↔
            (x₁ = x₂ ∧ y₁ = (quadModel a b).negY x₂ y₂) := by
          simp only [negY, quadModel, zero_mul, sub_zero, ← mul_neg,
            mul_right_inj' (pow_ne_zero 2 hu), mul_right_inj' (pow_ne_zero 3 hu)]
        by_cases hxy : x₁ = x₂ ∧ y₁ = (quadModel a b).negY x₂ y₂
        · rw [Point.add_of_Y_eq hxy.1 hxy.2]
          change 0 = Point.some _ _ _ + Point.some _ _ _
          rw [Point.add_of_Y_eq (hv.mpr hxy).1 (hv.mpr hxy).2]
        · have hxy' := mt hv.mp hxy
          rw [Point.add_some hxy]
          change Point.some _ _ _ = Point.some _ _ _ + Point.some _ _ _
          rw [Point.add_some hxy']
          apply point_some_eq
          · rw [quad_scale_slope hu]; simp only [addX, quadModel]; ring
          · rw [quad_scale_slope hu]; simp only [addY, negY, negAddY, addX, quadModel]; ring

private lemma quadScaleHom_apply {a b a' b' u : ℚ} (hu : u ≠ 0)
    (ha : u ^ 2 * a = a') (hb : u ^ 4 * b = b') (P : (quadModel a b).Point) :
    quadScaleHom hu ha hb P = quadScaleFun hu ha hb P := rfl

private lemma phi_eq_on_W2 {a b x y : ℚ} (hx : x ≠ 0)
    (heq : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x) :
    (y * (1 - b / x ^ 2)) ^ 2 =
      (x + a + b / x) ^ 3 + (-2 * a) * (x + a + b / x) ^ 2 + (a ^ 2 - 4 * b) * (x + a + b / x) := by
  field_simp [hx]
  linear_combination (x ^ 2 - b) ^ 2 * heq

private lemma phi_nonsing {a b x y : ℚ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) (hx : x ≠ 0)
    (h : (quadModel a b).Nonsingular x y) :
    (quadModel (-2 * a) (a ^ 2 - 4 * b)).Nonsingular (x + a + b / x) (y * (1 - b / x ^ 2)) := by
  have heq := quadModel_eq h
  have hd2 : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    have : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = 16 * b := by ring
    rw [this]
    exact mul_ne_zero (by norm_num) hb
  exact quadModel_nonsingular_of_eq hd hd2 (phi_eq_on_W2 hx heq)

private def phiFun {a b : ℚ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    (quadModel a b).Point → (quadModel (-2 * a) (a ^ 2 - 4 * b)).Point
  | .zero => 0
  | .some x y h =>
      if hx : x = 0 then 0
      else .some (x + a + b / x) (y * (1 - b / x ^ 2)) (phi_nonsing hb hd hx h)

private lemma phiFun_zero {a b : ℚ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    phiFun hb hd 0 = 0 := rfl

private lemma phiFun_some_eq {a b x y : ℚ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (hx : x = 0) (h : (quadModel a b).Nonsingular x y) :
    phiFun hb hd (Point.some x y h) = 0 := by
  simp [phiFun, hx]

private lemma phiFun_some_ne {a b x y : ℚ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (hx : x ≠ 0) (h : (quadModel a b).Nonsingular x y) :
    phiFun hb hd (Point.some x y h) =
      Point.some (x + a + b / x) (y * (1 - b / x ^ 2)) (phi_nonsing hb hd hx h) := by
  simp [phiFun, hx]

private lemma phiFun_neg {a b : ℚ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (P : (quadModel a b).Point) :
    phiFun hb hd (-P) = -(phiFun hb hd P) := by
  cases P with
  | zero =>
    change phiFun hb hd (-0) = -(phiFun hb hd 0)
    rw [neg_zero, phiFun_zero, neg_zero]
  | some x y h =>
    rw [Point.neg_some]
    by_cases hx : x = 0
    · rw [phiFun_some_eq hb hd hx, phiFun_some_eq hb hd hx, neg_zero]
    · rw [phiFun_some_ne hb hd hx, phiFun_some_ne hb hd hx, Point.neg_some]
      apply point_some_eq rfl
      simp only [negY, quadModel, zero_mul, sub_zero]
      ring

private def Tpt {a b : ℚ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) : (quadModel a b).Point :=
  .some 0 0 (quadModel_nonsingular_of_eq hb hd (by ring))

private lemma Tpt_add_Tpt {a b : ℚ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    Tpt hb hd + Tpt hb hd = 0 := by
  unfold Tpt
  exact Point.add_of_Y_eq rfl (by simp [negY, quadModel])

private lemma phiFun_Tpt {a b : ℚ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    phiFun hb hd (Tpt hb hd) = 0 :=
  phiFun_some_eq hb hd rfl _

private lemma some_add_Tpt {a b x y : ℚ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (hx : x ≠ 0) (h : (quadModel a b).Nonsingular x y) :
    Point.some x y h + Tpt hb hd =
      Point.some (b / x) (-(b * y) / x ^ 2)
        (quadModel_nonsingular_of_eq hb hd (by
          have heq := quadModel_eq h
          field_simp [hx]
          linear_combination heq)) := by
  have heq := quadModel_eq h
  unfold Tpt
  rw [Point.add_of_X_ne hx]
  apply point_some_eq
  · simp only [addX, Affine.slope, quadModel, hx, ↓reduceIte, zero_mul, sub_zero, add_zero]
    field_simp [hx]; linear_combination heq
  · simp only [addY, negY, negAddY, addX, Affine.slope, quadModel, hx, ↓reduceIte,
      zero_mul, sub_zero, add_zero]
    field_simp [hx]; linear_combination -y * heq

private lemma phiFun_add_Tpt {a b : ℚ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (P : (quadModel a b).Point) :
    phiFun hb hd (P + Tpt hb hd) = phiFun hb hd P := by
  cases P with
  | zero =>
    change phiFun hb hd (0 + Tpt hb hd) = phiFun hb hd 0
    rw [zero_add, phiFun_Tpt, phiFun_zero]
  | some x y h =>
    by_cases hx : x = 0
    · subst hx
      have hy0 : y = 0 := sq_eq_zero_iff.mp (by simpa using quadModel_eq h)
      subst hy0
      have hP : Point.some 0 0 h = Tpt hb hd := rfl
      rw [hP, Tpt_add_Tpt, phiFun_zero, phiFun_Tpt]
    · rw [some_add_Tpt hb hd hx h]
      have hbx : b / x ≠ 0 := div_ne_zero hb hx
      rw [phiFun_some_ne hb hd hbx, phiFun_some_ne hb hd hx]
      apply point_some_eq
      · field_simp [hb, hx]; ring
      · field_simp [hb, hx]; ring

private lemma phiFun_double {a b x y : ℚ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (hx : x ≠ 0) (h : (quadModel a b).Nonsingular x y) :
    phiFun hb hd (Point.some x y h + Point.some x y h) =
      phiFun hb hd (Point.some x y h) + phiFun hb hd (Point.some x y h) := by
  have heq := quadModel_eq h
  by_cases hy : y = 0
  · subst hy
    have hneg : (0 : ℚ) = (quadModel a b).negY x 0 := by simp [negY, quadModel]
    rw [Point.add_self_of_Y_eq hneg, phiFun_zero, phiFun_some_ne hb hd hx]
    have hY0 : (0 : ℚ) * (1 - b / x ^ 2) = 0 := zero_mul _
    rw [Point.add_self_of_Y_eq (by simp [negY, quadModel, hY0])]
  · have hneg1 : y ≠ (quadModel a b).negY x y := by
      simp only [negY, quadModel, zero_mul, sub_zero]
      intro h0; apply hy; linarith
    have hL : (quadModel a b).slope x x y y = (3 * x ^ 2 + 2 * a * x + b) / (2 * y) := by
      simp only [Affine.slope, negY, quadModel, ↓reduceIte, zero_mul, sub_zero,
        show y ≠ -y from by intro h0; apply hy; linarith]
      congr 1; ring
    let x₃ : ℚ := (quadModel a b).addX x x ((quadModel a b).slope x x y y)
    let y₃ : ℚ := (quadModel a b).addY x x y ((quadModel a b).slope x x y y)
    have hsum : Point.some x y h + Point.some x y h =
        Point.some x₃ y₃ (Affine.nonsingular_add h h fun hxy ↦ hneg1 hxy.2) :=
      Point.add_self_of_Y_ne hneg1
    have hx₃_val : x₃ = (x ^ 2 - b) ^ 2 / (4 * y ^ 2) := by
      change (quadModel a b).addX x x ((quadModel a b).slope x x y y) = _
      rw [addX, hL]
      simp only [quadModel, zero_mul, add_zero]
      field_simp [hy]
      linear_combination -16 * (a + 2 * x) * heq
    have hy₃_val : y₃ = -((3 * x ^ 2 + 2 * a * x + b) / (2 * y) * (x₃ - x) + y) := by
      change (quadModel a b).addY x x y ((quadModel a b).slope x x y y) = _
      rw [quadModel_addY]
      change -((quadModel a b).slope x x y y * (x₃ - x) + y) = _
      rw [hL]
    rw [hsum, phiFun_some_ne hb hd hx]
    by_cases hxb : x ^ 2 = b
    · have hx₃_zero : x₃ = 0 := by rw [hx₃_val, hxb]; ring
      have hY_zero : y * (1 - b / x ^ 2) = 0 := by rw [← hxb]; field_simp [hx]; ring
      rw [phiFun_some_eq hb hd hx₃_zero]
      rw [Point.add_self_of_Y_eq (by simp [negY, quadModel, hY_zero])]
    · have hxb_ne : x ^ 2 - b ≠ 0 := sub_ne_zero.mpr hxb
      have hx₃_ne : x₃ ≠ 0 := by
        rw [hx₃_val]
        exact div_ne_zero (pow_ne_zero 2 hxb_ne) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy))
      have hY_ne : y * (1 - b / x ^ 2) ≠ 0 := by
        refine mul_ne_zero hy ?_
        intro h0
        apply hxb_ne
        have : 1 = b / x ^ 2 := by linarith
        have := (eq_div_iff (pow_ne_zero 2 hx)).mp this
        linarith
      have hneg2 : y * (1 - b / x ^ 2) ≠
          (quadModel (-2 * a) (a ^ 2 - 4 * b)).negY (x + a + b / x) (y * (1 - b / x ^ 2)) := by
        simp only [negY, quadModel, zero_mul, sub_zero]
        intro h0; apply hY_ne; linarith
      rw [phiFun_some_ne hb hd hx₃_ne, Point.add_self_of_Y_ne hneg2]
      have hL2 : (quadModel (-2 * a) (a ^ 2 - 4 * b)).slope (x + a + b / x) (x + a + b / x)
            (y * (1 - b / x ^ 2)) (y * (1 - b / x ^ 2)) =
          (3 * (x + a + b / x) ^ 2 + 2 * (-2 * a) * (x + a + b / x) + (a ^ 2 - 4 * b)) /
            (2 * (y * (1 - b / x ^ 2))) := by
        simp only [Affine.slope, negY, quadModel, ↓reduceIte, zero_mul, sub_zero,
          show y * (1 - b / x ^ 2) ≠ -(y * (1 - b / x ^ 2)) from by intro h0; apply hY_ne; linarith]
        congr 1; ring
      have hX_eq : x + a + b / x = y ^ 2 / x ^ 2 := by
        field_simp [hx]; linear_combination -heq
      have hY_eq : y * (1 - b / x ^ 2) = y * (x ^ 2 - b) / x ^ 2 := by
        field_simp [hx]
      apply point_some_eq
      · rw [addX, hL2, hX_eq, hY_eq, hx₃_val]
        simp only [quadModel, zero_mul, add_zero]
        field_simp [hx, hy, hxb_ne]
        clear hb hd hx h hy hneg1 hL hsum hx₃_val hy₃_val hxb hxb_ne hx₃_ne hY_ne hneg2 hL2 hX_eq hY_eq x₃ y₃
        grobner
      · rw [addY, negY, negAddY, addX, hL2, hX_eq, hY_eq, hy₃_val, hx₃_val]
        simp only [quadModel, zero_mul, add_zero, sub_zero]
        field_simp [hx, hy, hxb_ne]
        clear hb hd hx h hy hneg1 hL hsum hx₃_val hy₃_val hxb hxb_ne hx₃_ne hY_ne hneg2 hL2 hX_eq hY_eq x₃ y₃
        grobner

private lemma phiFun_add_generic {a b x₁ y₁ x₂ y₂ : ℚ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx12 : x₁ ≠ x₂) (hprod : x₁ * x₂ ≠ b)
    (h₁ : (quadModel a b).Nonsingular x₁ y₁) (h₂ : (quadModel a b).Nonsingular x₂ y₂) :
    phiFun hb hd (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) =
      phiFun hb hd (Point.some x₁ y₁ h₁) + phiFun hb hd (Point.some x₂ y₂ h₂) := by
  have heq₁ := quadModel_eq h₁
  have heq₂ := quadModel_eq h₂
  let x₃ : ℚ := (quadModel a b).addX x₁ x₂ ((quadModel a b).slope x₁ x₂ y₁ y₂)
  let y₃ : ℚ := (quadModel a b).addY x₁ x₂ y₁ ((quadModel a b).slope x₁ x₂ y₁ y₂)
  have hsum : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ =
      Point.some x₃ y₃ (Affine.nonsingular_add h₁ h₂ fun hxy ↦ hx12 hxy.1) :=
    Point.add_of_X_ne hx12
  have hx₃_ne : x₃ ≠ 0 := by
    intro hx₃0
    have hns3 : (quadModel a b).Nonsingular x₃ y₃ :=
      Affine.nonsingular_add h₁ h₂ fun hxy ↦ hx12 hxy.1
    have hy₃0 : y₃ = 0 := by
      have h3eq := quadModel_eq hns3
      rw [hx₃0] at h3eq
      simpa using h3eq
    have hsumT : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = Tpt hb hd := by
      rw [hsum]
      exact point_some_eq hx₃0 hy₃0
    have hQ : Point.some x₂ y₂ h₂ = -(Point.some x₁ y₁ h₁) + Tpt hb hd := by
      calc
        Point.some x₂ y₂ h₂ = -(Point.some x₁ y₁ h₁) + (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) := by
          abel
        _ = -(Point.some x₁ y₁ h₁) + Tpt hb hd := by rw [hsumT]
    rw [Point.neg_some, some_add_Tpt hb hd hx₁] at hQ
    have hx₂eq : x₂ = b / x₁ := (Point.some.inj hQ).1
    apply hprod
    rw [hx₂eq]
    field_simp [hx₁]
  have hsub12 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12
  have hsubp : x₁ * x₂ - b ≠ 0 := sub_ne_zero.mpr hprod
  have hXsub : (x₁ + a + b / x₁) - (x₂ + a + b / x₂) = (x₁ - x₂) * (x₁ * x₂ - b) / (x₁ * x₂) := by
    field_simp [hx₁, hx₂]; ring
  have hXne : x₁ + a + b / x₁ ≠ x₂ + a + b / x₂ := by
    intro heq
    have h0 : (x₁ - x₂) * (x₁ * x₂ - b) / (x₁ * x₂) = 0 := by rw [← hXsub, heq, sub_self]
    exact div_ne_zero (mul_ne_zero hsub12 hsubp) (mul_ne_zero hx₁ hx₂) h0
  rw [hsum, phiFun_some_ne hb hd hx₃_ne, phiFun_some_ne hb hd hx₁, phiFun_some_ne hb hd hx₂,
    Point.add_of_X_ne hXne]
  have hL1 : (quadModel a b).slope x₁ x₂ y₁ y₂ = (y₁ - y₂) / (x₁ - x₂) := by
    simp [Affine.slope, hx12]
  have hL2 : (quadModel (-2 * a) (a ^ 2 - 4 * b)).slope (x₁ + a + b / x₁) (x₂ + a + b / x₂)
        (y₁ * (1 - b / x₁ ^ 2)) (y₂ * (1 - b / x₂ ^ 2)) =
      (y₁ * (1 - b / x₁ ^ 2) - y₂ * (1 - b / x₂ ^ 2)) /
        ((x₁ - x₂) * (x₁ * x₂ - b) / (x₁ * x₂)) := by
    rw [← hXsub]
    simp [Affine.slope, hXne]
  have hx₃_eq : x₃ = ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - a - x₁ - x₂ := by
    change (quadModel a b).addX x₁ x₂ ((quadModel a b).slope x₁ x₂ y₁ y₂) = _
    rw [addX, hL1]; simp [quadModel]
  have hy₃_eq : y₃ = -((y₁ - y₂) / (x₁ - x₂) * (x₃ - x₁) + y₁) := by
    change (quadModel a b).addY x₁ x₂ y₁ ((quadModel a b).slope x₁ x₂ y₁ y₂) = _
    rw [quadModel_addY]
    change -((quadModel a b).slope x₁ x₂ y₁ y₂ * (x₃ - x₁) + y₁) = _
    rw [hL1]
  have hx₃_num : x₃ * (x₁ - x₂) ^ 2 = x₁ * x₂ * (x₁ + x₂) + 2 * a * x₁ * x₂ + b * (x₁ + x₂) - 2 * y₁ * y₂ := by
    rw [hx₃_eq]
    field_simp [hsub12]
    linear_combination heq₁ + heq₂
  set D : ℚ := x₁ * x₂ * (x₁ + x₂) + 2 * a * x₁ * x₂ + b * (x₁ + x₂) - 2 * y₁ * y₂ with hD_def
  have hx₃_val : x₃ = D / (x₁ - x₂) ^ 2 :=
    (eq_div_iff (pow_ne_zero 2 hsub12)).mpr hx₃_num
  have hD_ne : D ≠ 0 := by
    rw [← hx₃_num]
    exact mul_ne_zero hx₃_ne (pow_ne_zero 2 hsub12)
  have hX₃ : x₃ + a + b / x₃ =
      (quadModel (-2 * a) (a ^ 2 - 4 * b)).addX (x₁ + a + b / x₁) (x₂ + a + b / x₂)
        ((quadModel (-2 * a) (a ^ 2 - 4 * b)).slope (x₁ + a + b / x₁) (x₂ + a + b / x₂)
          (y₁ * (1 - b / x₁ ^ 2)) (y₂ * (1 - b / x₂ ^ 2))) := by
    rw [addX, hL2, hx₃_val]
    simp only [quadModel, zero_mul, add_zero]
    field_simp [hx₁, hx₂, hsub12, hsubp, hD_ne]
    rw [hD_def]
    clear hb hd hx₁ hx₂ hx12 hprod h₁ h₂ hsum hx₃_ne hsub12 hsubp hXsub hXne hL1 hL2 hx₃_eq hy₃_eq hx₃_num hx₃_val hD_ne hD_def D x₃ y₃
    grobner
  apply point_some_eq hX₃
  rw [quadModel_addY, ← hX₃, hL2, hy₃_eq, hx₃_val]
  field_simp [hx₁, hx₂, hsub12, hsubp, hD_ne]
  rw [hD_def]
  clear hb hd hx₁ hx₂ hx12 hprod h₁ h₂ hsum hx₃_ne hsub12 hsubp hXsub hXne hL1 hL2 hx₃_eq hy₃_eq hx₃_num hx₃_val hD_ne hD_def hX₃ D x₃ y₃
  grobner

private noncomputable def phiHom {a b : ℚ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    (quadModel a b).Point →+ (quadModel (-2 * a) (a ^ 2 - 4 * b)).Point where
  toFun := phiFun hb hd
  map_zero' := rfl
  map_add' P Q := by
    cases P with
    | zero =>
      change phiFun hb hd (0 + Q) = phiFun hb hd 0 + phiFun hb hd Q
      rw [zero_add, phiFun_zero, zero_add]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        change phiFun hb hd (Point.some x₁ y₁ h₁ + 0) = phiFun hb hd (Point.some x₁ y₁ h₁) + phiFun hb hd 0
        rw [add_zero, phiFun_zero, add_zero]
      | some x₂ y₂ h₂ =>
        by_cases hx₁ : x₁ = 0
        · subst hx₁
          have hy₁ : y₁ = 0 := sq_eq_zero_iff.mp (by simpa using quadModel_eq h₁)
          subst hy₁
          have hP : Point.some 0 0 h₁ = Tpt hb hd := rfl
          rw [hP, add_comm, phiFun_add_Tpt, phiFun_Tpt, zero_add]
        · by_cases hx₂ : x₂ = 0
          · subst hx₂
            have hy₂ : y₂ = 0 := sq_eq_zero_iff.mp (by simpa using quadModel_eq h₂)
            subst hy₂
            have hQ : Point.some 0 0 h₂ = Tpt hb hd := rfl
            rw [hQ, phiFun_add_Tpt, phiFun_Tpt, add_zero]
          · by_cases hx12 : x₁ = x₂
            · subst hx12
              have heq₁ := quadModel_eq h₁
              have heq₂ := quadModel_eq h₂
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq₁.trans heq₂.symm) with rfl | hyneg
              · exact phiFun_double hb hd hx₁ h₁
              · have hQ : Point.some x₁ y₂ h₂ = -(Point.some x₁ y₁ h₁) := by
                  rw [Point.neg_some]
                  exact point_some_eq rfl (by simp [negY, quadModel, hyneg])
                rw [hQ, add_neg_cancel, phiFun_neg, add_neg_cancel, phiFun_zero]
            · by_cases hprod : x₁ * x₂ = b
              · have hx₂eq : x₂ = b / x₁ := (eq_div_iff hx₁).mpr (by linarith)
                have heq₁ := quadModel_eq h₁
                have heq₂ := quadModel_eq h₂
                have hysq : y₂ ^ 2 = (-(b * y₁) / x₁ ^ 2) ^ 2 := by
                  rw [heq₂, hx₂eq]
                  field_simp [hx₁]
                  linear_combination -heq₁
                rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hy_eq | hy_neg
                · have hQ : Point.some x₂ y₂ h₂ = Point.some x₁ y₁ h₁ + Tpt hb hd := by
                    rw [some_add_Tpt hb hd hx₁ h₁]
                    exact point_some_eq hx₂eq hy_eq
                  rw [hQ, ← add_assoc, phiFun_add_Tpt, phiFun_add_Tpt]
                  exact phiFun_double hb hd hx₁ h₁
                · have hQ : Point.some x₂ y₂ h₂ = -(Point.some x₁ y₁ h₁) + Tpt hb hd := by
                    rw [Point.neg_some, some_add_Tpt hb hd hx₁]
                    apply point_some_eq hx₂eq
                    simp only [negY, quadModel, zero_mul, sub_zero]
                    rw [hy_neg]; ring
                  rw [hQ, ← add_assoc, add_neg_cancel, zero_add, phiFun_add_Tpt, phiFun_neg,
                    add_neg_cancel, phiFun_Tpt]
              · exact phiFun_add_generic hb hd hx₁ hx₂ hx12 hprod h₁ h₂

private lemma phiHom_apply {a b : ℚ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (P : (quadModel a b).Point) : phiHom hb hd P = phiFun hb hd P := rfl

private lemma quad_dual_disc (a : ℚ) {b : ℚ} (hb : b ≠ 0) :
    (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
  have : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = 16 * b := by ring
  rw [this]
  exact mul_ne_zero (by norm_num) hb

private noncomputable def psiHom {a b : ℚ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    (quadModel (-2 * a) (a ^ 2 - 4 * b)).Point →+ (quadModel a b).Point :=
  (quadScaleHom (u := (1 / 2 : ℚ)) (by norm_num) (by ring) (by ring)).comp
    (phiHom hd (quad_dual_disc a hb))

private lemma psiHom_comp_phiHom {a b : ℚ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (P : (quadModel a b).Point) :
    psiHom hb hd (phiHom hb hd P) = (2 : ℕ) • P := by
  rw [two_nsmul]
  change quadScaleFun (u := (1 / 2 : ℚ)) (by norm_num) (by ring) (by ring)
      (phiFun hd (quad_dual_disc a hb) (phiFun hb hd P)) = P + P
  cases P with
  | zero =>
    change quadScaleFun _ _ _ (phiFun _ _ (phiFun _ _ 0)) = 0 + 0
    rw [zero_add, phiFun_zero, phiFun_zero]; rfl
  | some x y h =>
    have heq := quadModel_eq h
    by_cases hx : x = 0
    · subst hx
      have hy0 : y = 0 := sq_eq_zero_iff.mp (by simpa using heq)
      subst hy0
      have hP : Point.some 0 0 h = Tpt hb hd := rfl
      rw [hP, Tpt_add_Tpt, phiFun_Tpt, phiFun_zero]; rfl
    · have hX_eq : x + a + b / x = y ^ 2 / x ^ 2 := by
        field_simp [hx]; linear_combination -heq
      by_cases hy : y = 0
      · subst hy
        have hX0 : x + a + b / x = 0 := by rw [hX_eq]; ring
        rw [Point.add_self_of_Y_eq (by simp [negY, quadModel]),
          phiFun_some_ne hb hd hx, phiFun_some_eq hd (quad_dual_disc a hb) hX0]
        rfl
      · have hX_ne : x + a + b / x ≠ 0 := by
          rw [hX_eq]
          exact div_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hx)
        have hneg : y ≠ (quadModel a b).negY x y := by
          simp only [negY, quadModel, zero_mul, sub_zero]
          intro h0; apply hy; linarith
        rw [Point.add_self_of_Y_ne hneg, phiFun_some_ne hb hd hx,
          phiFun_some_ne hd (quad_dual_disc a hb) hX_ne]
        change Point.some _ _ _ = Point.some _ _ _
        have hL : (quadModel a b).slope x x y y = (3 * x ^ 2 + 2 * a * x + b) / (2 * y) := by
          simp only [Affine.slope, negY, quadModel, ↓reduceIte, zero_mul, sub_zero,
            show y ≠ -y from by intro h0; apply hy; linarith]
          congr 1; ring
        apply point_some_eq
        · rw [hX_eq, addX, hL]
          simp only [quadModel, zero_mul, add_zero]
          field_simp [hx, hy]
          linear_combination (y ^ 2 + 9 * x ^ 3 + 3 * a * x ^ 2 + b * x) * heq
        · rw [hX_eq, addY, negY, negAddY, addX, hL]
          simp only [quadModel, zero_mul, add_zero, sub_zero]
          field_simp [hx, hy]
          clear hX_eq hX_ne hneg hL hb hd h hx hy
          grobner

private lemma phiHom_comp_quadScaleHom {a b a' b' u : ℚ} (hu : u ≠ 0)
    (ha : u ^ 2 * a = a') (hb' : u ^ 4 * b = b')
    (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (hb2 : b' ≠ 0) (hd2 : a' ^ 2 - 4 * b' ≠ 0)
    (P : (quadModel a b).Point) :
    phiHom hb2 hd2 (quadScaleHom hu ha hb' P) =
      quadScaleHom hu (by linear_combination -2 * ha)
        (by linear_combination (u ^ 2 * a + a') * ha - 4 * hb')
        (phiHom hb hd P) := by
  rw [phiHom_apply, phiHom_apply, quadScaleHom_apply, quadScaleHom_apply]
  cases P with
  | zero => rfl
  | some x y h =>
    by_cases hx : x = 0
    · subst hx
      change phiFun hb2 hd2 (Point.some (u ^ 2 * 0) (u ^ 3 * y) _) =
        quadScaleFun hu _ _ (phiFun hb hd (Point.some 0 y h))
      rw [phiFun_some_eq hb2 hd2 (by ring), phiFun_some_eq hb hd rfl]; rfl
    · have hux : u ^ 2 * x ≠ 0 := mul_ne_zero (pow_ne_zero 2 hu) hx
      change phiFun hb2 hd2 (Point.some (u ^ 2 * x) (u ^ 3 * y) _) =
        quadScaleFun hu _ _ (phiFun hb hd (Point.some x y h))
      rw [phiFun_some_ne hb2 hd2 hux, phiFun_some_ne hb hd hx]
      change Point.some _ _ _ = Point.some _ _ _
      subst ha; subst hb'
      apply point_some_eq
      · field_simp [hu, hx]
      · field_simp [hu, hx]

private lemma phiHom_comp_psiHom {a b : ℚ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (Q : (quadModel (-2 * a) (a ^ 2 - 4 * b)).Point) :
    phiHom hb hd (psiHom hb hd Q) = (2 : ℕ) • Q := by
  have hd2 := quad_dual_disc a hb
  have hd3 := quad_dual_disc (-2 * a) hd
  dsimp only [psiHom]
  rw [AddMonoidHom.comp_apply]
  have hnat := phiHom_comp_quadScaleHom (a := -2 * (-2 * a))
    (b := (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b)) (a' := a) (b' := b) (u := (1 / 2 : ℚ))
    (by norm_num) (by ring) (by ring) hd2 hd3 hb hd (phiHom hd hd2 Q)
  rw [hnat]
  exact psiHom_comp_phiHom hd hd2 Q

theorem velu_twistRank_eq
    (E E₀ : RatEllipticCurve) (e : ℤ) (g : ℕ) (hg : 0 < g)
    (he : e ^ 3 + E.A * e + E.B = 0)
    (hA₀ : (g : ℤ) ^ 4 * E₀.A = -15 * e ^ 2 - 4 * E.A)
    (hB₀ : (g : ℤ) ^ 6 * E₀.B = -22 * e ^ 3 - 8 * E.A * e)
    (d : ℤ) (hd0 : d ≠ 0) :
    E.twistRank d = E₀.twistRank d := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  set ed : ℚ := (d : ℚ) * (e : ℚ)
  set Ad : ℚ := (d : ℚ) ^ 2 * (E.A : ℚ)
  set Bd : ℚ := (d : ℚ) ^ 3 * (E.B : ℚ)
  set a : ℚ := 3 * ed
  set b : ℚ := 3 * ed ^ 2 + Ad
  have heq : (e : ℚ) ^ 3 + (E.A : ℚ) * (e : ℚ) + (E.B : ℚ) = 0 := by exact_mod_cast he
  have hed : ed ^ 3 + Ad * ed + Bd = 0 := by
    dsimp only [ed, Ad, Bd]
    linear_combination (d : ℚ) ^ 3 * heq
  have hΔd : 4 * Ad ^ 3 + 27 * Bd ^ 2 ≠ 0 := by
    have hΔE : (4 * E.A ^ 3 + 27 * E.B ^ 2 : ℚ) ≠ 0 := by exact_mod_cast E.Δ_ne_zero
    have hfac : 4 * Ad ^ 3 + 27 * Bd ^ 2 = (d : ℚ) ^ 6 * (4 * E.A ^ 3 + 27 * E.B ^ 2) := by
      dsimp only [Ad, Bd]; ring
    rw [hfac]
    exact mul_ne_zero (pow_ne_zero 6 hdq) hΔE
  have hΔfac : 4 * Ad ^ 3 + 27 * Bd ^ 2 = -(b ^ 2 * (a ^ 2 - 4 * b)) := by
    dsimp only [a, b]
    linear_combination (27 * Bd - 27 * ed ^ 3 - 27 * Ad * ed) * hed
  have hb : b ≠ 0 := by
    intro hb0; apply hΔd; rw [hΔfac, hb0]; ring
  have hd : a ^ 2 - 4 * b ≠ 0 := by
    intro hd0'; apply hΔd; rw [hΔfac, hd0']; ring
  have hE_eq : E.quadraticTwist d = shortModel Ad Bd := rfl
  have hE₀_eq : E₀.quadraticTwist d = shortModel ((d : ℚ) ^ 2 * (E₀.A : ℚ)) ((d : ℚ) ^ 3 * (E₀.B : ℚ)) := rfl
  have hA₀q : (g : ℚ) ^ 4 * ((d : ℚ) ^ 2 * (E₀.A : ℚ)) = -15 * ed ^ 2 - 4 * Ad := by
    have hq : (g : ℚ) ^ 4 * (E₀.A : ℚ) = -15 * (e : ℚ) ^ 2 - 4 * (E.A : ℚ) := by exact_mod_cast hA₀
    dsimp only [ed, Ad]
    linear_combination (d : ℚ) ^ 2 * hq
  have hB₀q : (g : ℚ) ^ 6 * ((d : ℚ) ^ 3 * (E₀.B : ℚ)) = -22 * ed ^ 3 - 8 * Ad * ed := by
    have hq : (g : ℚ) ^ 6 * (E₀.B : ℚ) = -22 * (e : ℚ) ^ 3 - 8 * (E.A : ℚ) * (e : ℚ) := by
      exact_mod_cast hB₀
    dsimp only [ed, Ad]
    linear_combination (d : ℚ) ^ 3 * hq
  have hr₀ : (-2 * ed) ^ 3 + (-15 * ed ^ 2 - 4 * Ad) * (-2 * ed) + (-22 * ed ^ 3 - 8 * Ad * ed) = 0 := by
    ring
  have e₁ : (E.quadraticTwist d).Point ≃+ (quadModel a b).Point := by
    rw [hE_eq]
    exact shortToQuadEquiv Ad Bd ed hed
  have e₂ : (E₀.quadraticTwist d).Point ≃+ (quadModel (-2 * a) (a ^ 2 - 4 * b)).Point := by
    rw [hE₀_eq]
    have hs := shortScaleEquiv ((d : ℚ) ^ 2 * (E₀.A : ℚ)) ((d : ℚ) ^ 3 * (E₀.B : ℚ)) (g : ℚ) hgq
    rw [hA₀q, hB₀q] at hs
    have hq := shortToQuadEquiv (-15 * ed ^ 2 - 4 * Ad) (-22 * ed ^ 3 - 8 * Ad * ed) (-2 * ed) hr₀
    have ha2 : 3 * (-2 * ed) = -2 * a := by dsimp only [a]; ring
    have hb2 : 3 * (-2 * ed) ^ 2 + (-15 * ed ^ 2 - 4 * Ad) = a ^ 2 - 4 * b := by
      dsimp only [a, b]; ring
    rw [ha2, hb2] at hq
    exact hs.trans hq
  change Module.finrank ℤ (E.quadraticTwist d).Point = Module.finrank ℤ (E₀.quadraticTwist d).Point
  rw [e₁.toIntLinearEquiv.finrank_eq, e₂.toIntLinearEquiv.finrank_eq]
  exact finrank_eq_of_two_isogeny (phiHom hb hd) (psiHom hb hd)
    (psiHom_comp_phiHom hb hd) (phiHom_comp_psiHom hb hd)

end OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R2_H1_R1_H3

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R2_H1_R1.H3 :=
  OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R2_H1_R1_H3.velu_twistRank_eq
