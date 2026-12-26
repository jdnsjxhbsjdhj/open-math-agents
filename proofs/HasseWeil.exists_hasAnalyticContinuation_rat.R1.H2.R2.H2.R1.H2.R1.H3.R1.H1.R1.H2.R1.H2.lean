import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

-- Proof of HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2
-- Credit: @drdedge

/-!
# Model glue from a rational change of variables

A rational change of variables moves the minimal model's reduction onto a
p-integral rational model, by approximating the p-adic change. It also induces
a Galois-equivariant isomorphism of point groups.
-/

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2.T

open scoped Classical
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum

/-- A rational change of variables gives a Galois-equivariant isomorphism of points. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ),
    ∃ φ : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point ≃+
        ((C • E).toAffine.baseChange (AlgebraicClosure ℚ)).Point,
      ∀ (τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) P,
        φ (Affine.Point.map (W' := E.toAffine) τ.toAlgHom P) =
          Affine.Point.map (W' := (C • E).toAffine) τ.toAlgHom (φ P)

/-- A rational change of variables gives a model, minimal at p, whose coefficients are p-integral
with residues those of D. -/
def H2 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (E : WeierstrassCurve ℚ), E.IsElliptic →
    let R := v.adicCompletionIntegers ℚ
    let k := IsLocalRing.ResidueField R
    let D := ((E.baseChange (v.adicCompletion ℚ)).minimal R).reduction R
    let cres := fun (z : ℚ) (u : k) =>
      ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ b * z = a ∧ (a : k) = b * u
    ∃ C : WeierstrassCurve.VariableChange ℚ, ((C • E).baseChange (v.adicCompletion ℚ)).IsMinimal R ∧
      cres (C • E).a₁ D.a₁ ∧ cres (C • E).a₂ D.a₂ ∧
      cres (C • E).a₃ D.a₃ ∧ cres (C • E).a₄ D.a₄ ∧ cres (C • E).a₆ D.a₆

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro iso approx v E hE R k D cres
  obtain ⟨C, hm, c1, c2, c3, c4, c6⟩ := approx v E hE
  obtain ⟨φ, hφ⟩ := iso E C
  exact ⟨C • E, inferInstance, hm, c1, c2, c3, c4, c6, φ, hφ⟩

end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2.T

/-!
# Points under a rational change of variables

The change of variables acts on coordinates by x' = u⁻²(x - r) and
y' = u⁻³(y - s(x - r) - t). This gives a bijection on points that is
additive. The coefficients are rational, so it commutes with Galois.
-/

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2.V

open scoped Classical
open WeierstrassCurve

/-- The coordinate formula defines a bijection on points. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ),
    let L := AlgebraicClosure ℚ
    let c := fun q : ℚ => algebraMap ℚ L q
    ∃ f : (E.toAffine.baseChange L).Point → ((C • E).toAffine.baseChange L).Point, Function.Bijective f ∧
    (f 0 = 0 ∧ ∀ x y (h : (E.toAffine.baseChange L).Nonsingular x y),
      let x' := c (C.u⁻¹ : ℚˣ) ^ 2 * (x - c C.r)
      let y' := c (C.u⁻¹ : ℚˣ) ^ 3 * (y - c C.s * (x - c C.r) - c C.t)
      ∃ h' : ((C • E).toAffine.baseChange L).Nonsingular x' y',
        f (Affine.Point.some x y h) = Affine.Point.some x' y' h')

/-- The coordinate map respects addition of points with distinct x-coordinates. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ),
    let L := AlgebraicClosure ℚ
    let c := fun q : ℚ => algebraMap ℚ L q
    ∀ f : (E.toAffine.baseChange L).Point → ((C • E).toAffine.baseChange L).Point,
    (f 0 = 0 ∧ ∀ x y (h : (E.toAffine.baseChange L).Nonsingular x y),
      let x' := c (C.u⁻¹ : ℚˣ) ^ 2 * (x - c C.r)
      let y' := c (C.u⁻¹ : ℚˣ) ^ 3 * (y - c C.s * (x - c C.r) - c C.t)
      ∃ h' : ((C • E).toAffine.baseChange L).Nonsingular x' y',
        f (Affine.Point.some x y h) = Affine.Point.some x' y' h') →
    ∀ (x₁ y₁ : L) (h₁ : (E.toAffine.baseChange L).Nonsingular x₁ y₁)
      (x₂ y₂ : L) (h₂ : (E.toAffine.baseChange L).Nonsingular x₂ y₂), x₁ ≠ x₂ →
      f (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂) =
        f (Affine.Point.some x₁ y₁ h₁) + f (Affine.Point.some x₂ y₂ h₂)

/-- The coordinate map respects addition of points with equal x-coordinates. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ),
    let L := AlgebraicClosure ℚ
    let c := fun q : ℚ => algebraMap ℚ L q
    ∀ f : (E.toAffine.baseChange L).Point → ((C • E).toAffine.baseChange L).Point,
    (f 0 = 0 ∧ ∀ x y (h : (E.toAffine.baseChange L).Nonsingular x y),
      let x' := c (C.u⁻¹ : ℚˣ) ^ 2 * (x - c C.r)
      let y' := c (C.u⁻¹ : ℚˣ) ^ 3 * (y - c C.s * (x - c C.r) - c C.t)
      ∃ h' : ((C • E).toAffine.baseChange L).Nonsingular x' y',
        f (Affine.Point.some x y h) = Affine.Point.some x' y' h') →
    ∀ (x₁ y₁ : L) (h₁ : (E.toAffine.baseChange L).Nonsingular x₁ y₁)
      (x₂ y₂ : L) (h₂ : (E.toAffine.baseChange L).Nonsingular x₂ y₂), x₁ = x₂ →
      f (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂) =
        f (Affine.Point.some x₁ y₁ h₁) + f (Affine.Point.some x₂ y₂ h₂)

theorem main : H1 → H2 → H3 → OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2.T.H1 := by
  intro bij add dbl E C
  obtain ⟨f, hb, h0, hs⟩ := bij E C
  have hadd : ∀ P Q, f (P + Q) = f P + f Q := by
    intro P Q
    cases P with
    | zero =>
      change f (0 + Q) = f 0 + f Q
      rw [zero_add, h0, zero_add]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        change f (Affine.Point.some x₁ y₁ h₁ + 0) = f _ + f 0
        rw [add_zero, h0, add_zero]
      | some x₂ y₂ h₂ =>
        by_cases hx : x₁ = x₂
        · exact dbl E C f ⟨h0, hs⟩ x₁ y₁ h₁ x₂ y₂ h₂ hx
        · exact add E C f ⟨h0, hs⟩ x₁ y₁ h₁ x₂ y₂ h₂ hx
  let g : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point →+
      ((C • E).toAffine.baseChange (AlgebraicClosure ℚ)).Point := ⟨⟨f, h0⟩, hadd⟩
  refine ⟨AddEquiv.ofBijective g hb, fun τ P => ?_⟩
  change f (Affine.Point.map τ.toAlgHom P) = Affine.Point.map τ.toAlgHom (f P)
  cases P with
  | zero =>
    change f 0 = Affine.Point.map τ.toAlgHom (f 0)
    rw [h0]
    rfl
  | some x y h =>
    obtain ⟨h', e1⟩ := hs x y h
    obtain ⟨h'', e2⟩ := hs (τ.toAlgHom x) (τ.toAlgHom y)
      ((E.toAffine.baseChange_nonsingular τ.toAlgHom.injective x y).mpr h)
    rw [Affine.Point.map_some, e2, e1, Affine.Point.map_some, Affine.Point.some.injEq]
    constructor <;> simp only [map_mul, map_sub, map_pow, AlgHom.commutes]
end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2.V

/-!
# The coordinate bijection under a change of variables

The Weierstrass polynomial scales by u⁻⁶. Its partial derivatives transform
by an invertible triangular matrix. So a point is nonsingular exactly when its
image is. Inverting the coordinate formula gives the inverse bijection.
-/

open scoped Classical
open WeierstrassCurve

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1

lemma key {F : Type} [Field F] (W : WeierstrassCurve F) (C : VariableChange F) (x' y' : F) :
    (C • W).toAffine.Nonsingular x' y' ↔ W.toAffine.Nonsingular ((C.u : F) ^ 2 * x' + C.r)
      ((C.u : F) ^ 3 * y' + C.s * (C.u : F) ^ 2 * x' + C.t) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rw [Affine.nonsingular_iff', Affine.nonsingular_iff', Affine.equation_iff', Affine.equation_iff']
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, Units.val_inv_eq_inv_val]
  set u := (C.u : F)
  set x := u ^ 2 * x' + C.r
  set y := u ^ 3 * y' + C.s * u ^ 2 * x' + C.t
  have eE : y' ^ 2 + u⁻¹ * (W.a₁ + 2 * C.s) * x' * y' + u⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) * y' -
      (x' ^ 3 + u⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) * x' ^ 2 +
        u⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 -
          2 * C.s * C.t) * x' +
        u⁻¹ ^ 6 * (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
          C.r * C.t * W.a₁)) =
      u⁻¹ ^ 6 * (y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) := by
    simp only [x, y]
    field_simp
    ring
  have eY : 2 * y' + u⁻¹ * (W.a₁ + 2 * C.s) * x' + u⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) =
      u⁻¹ ^ 3 * (2 * y + W.a₁ * x + W.a₃) := by
    simp only [x, y]
    field_simp
    ring
  have eX : u⁻¹ * (W.a₁ + 2 * C.s) * y' - (3 * x' ^ 2 + 2 * (u⁻¹ ^ 2 *
      (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2)) * x' + u⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ +
        2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t)) =
      u⁻¹ ^ 4 * ((W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) + C.s * (2 * y + W.a₁ * x + W.a₃)) := by
    simp only [x, y]
    field_simp
    ring
  have hv : u⁻¹ ≠ 0 := inv_ne_zero hu
  rw [eE, eY, eX]
  have key2 : ∀ (A X Y s v : F), v ≠ 0 → ((v ^ 6 * A = 0 ∧ (v ^ 4 * (X + s * Y) ≠ 0 ∨
      v ^ 3 * Y ≠ 0)) ↔ (A = 0 ∧ (X ≠ 0 ∨ Y ≠ 0))) := by
    intro A X Y s v hv
    simp only [mul_eq_zero, pow_ne_zero 6 hv, pow_ne_zero 4 hv, pow_ne_zero 3 hv, false_or, ne_eq]
    constructor
    · rintro ⟨hA, hXY⟩
      refine ⟨hA, ?_⟩
      by_contra hc
      push_neg at hc
      rcases hXY with h | h
      · exact h (by rw [hc.1, hc.2]; ring)
      · exact h hc.2
    · rintro ⟨hA, hXY⟩
      refine ⟨hA, ?_⟩
      by_contra hc
      push_neg at hc
      rcases hXY with h | h
      · exact h (by have h1 := hc.1; rw [hc.2, mul_zero, add_zero] at h1; exact h1)
      · exact h hc.2
  exact key2 _ _ _ _ _ hv
end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1

set_option maxHeartbeats 1600000 in
theorem OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2.v1 : OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2.V.H1 := by
  intro E C L c
  let φ : ℚ →+* L := algebraMap ℚ L
  have hW : (C • E).toAffine.baseChange L = ((C.map φ) • (E.map φ)).toAffine :=
    (map_variableChange E C φ).symm
  have hcu : c ((C.u⁻¹ : ℚˣ) : ℚ) = (c C.u)⁻¹ := by
    simp only [c, Units.val_inv_eq_inv_val, map_inv₀]
  have hu : c (C.u : ℚ) ≠ 0 := by
    simp only [c, ne_eq, map_eq_zero]
    exact C.u.ne_zero
  have hu' : algebraMap ℚ L (C.u : ℚ) ≠ 0 := hu
  have h2 : (algebraMap ℚ L (C.u : ℚ) * (algebraMap ℚ L (C.u : ℚ))⁻¹) ^ 2 = 1 := by
    rw [mul_inv_cancel₀ hu', one_pow]
  have h3 : (algebraMap ℚ L (C.u : ℚ) * (algebraMap ℚ L (C.u : ℚ))⁻¹) ^ 3 = 1 := by
    rw [mul_inv_cancel₀ hu', one_pow]
  let X' : L → L := fun x => c (C.u⁻¹ : ℚˣ) ^ 2 * (x - c C.r)
  let Y' : L → L → L := fun x y => c (C.u⁻¹ : ℚˣ) ^ 3 * (y - c C.s * (x - c C.r) - c C.t)
  have bx (x : L) : c C.u ^ 2 * X' x + c C.r = x := by
    simp only [X', c, Units.val_inv_eq_inv_val, map_inv₀]
    linear_combination (x - algebraMap ℚ L C.r) * h2
  have byy (x y : L) : c C.u ^ 3 * Y' x y + c C.s * c C.u ^ 2 * X' x + c C.t = y := by
    simp only [X', Y', c, Units.val_inv_eq_inv_val, map_inv₀]
    linear_combination (y - algebraMap ℚ L C.s * (x - algebraMap ℚ L C.r) - algebraMap ℚ L C.t) * h3 +
      algebraMap ℚ L C.s * (x - algebraMap ℚ L C.r) * h2
  have fx (x' : L) : X' (c C.u ^ 2 * x' + c C.r) = x' := by
    simp only [X', c, Units.val_inv_eq_inv_val, map_inv₀]
    linear_combination x' * h2
  have fy (x' y' : L) : Y' (c C.u ^ 2 * x' + c C.r)
      (c C.u ^ 3 * y' + c C.s * c C.u ^ 2 * x' + c C.t) = y' := by
    simp only [Y', c, Units.val_inv_eq_inv_val, map_inv₀]
    linear_combination y' * h3
  have kk (x' y' : L) : ((C • E).toAffine.baseChange L).Nonsingular x' y' ↔
      (E.toAffine.baseChange L).Nonsingular (c C.u ^ 2 * x' + c C.r)
        (c C.u ^ 3 * y' + c C.s * c C.u ^ 2 * x' + c C.t) := by
    rw [hW]
    exact OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1.key (E.map φ) (C.map φ) x' y'
  have pf (x y : L) (h : (E.toAffine.baseChange L).Nonsingular x y) :
      ((C • E).toAffine.baseChange L).Nonsingular (X' x) (Y' x y) := by
    rw [kk, bx, byy]
    exact h
  let f : (E.toAffine.baseChange L).Point → ((C • E).toAffine.baseChange L).Point := fun P =>
    match P with
    | .zero => .zero
    | .some x y h => .some (X' x) (Y' x y) (pf x y h)
  refine ⟨f, ⟨?_, ?_⟩, rfl, fun x y h => ⟨pf x y h, rfl⟩⟩
  · intro P Q hPQ
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some => simp [f] at hPQ
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => simp [f] at hPQ
      | some x₂ y₂ h₂ =>
        simp only [f, Affine.Point.some.injEq] at hPQ
        have e1 : x₁ = x₂ := by rw [← bx x₁, ← bx x₂, hPQ.1]
        have e2 : y₁ = y₂ := by rw [← byy x₁ y₁, ← byy x₂ y₂, hPQ.1, hPQ.2]
        subst e1
        subst e2
        rfl
  · intro P
    cases P with
    | zero => exact ⟨.zero, rfl⟩
    | some x' y' h' =>
      refine ⟨.some _ _ ((kk x' y').mp h'), ?_⟩
      simp only [f, Affine.Point.some.injEq]
      exact ⟨fx x', fy x' y'⟩

/-!
# The coordinate map respects chord addition

The transformed slope is u⁻¹(ℓ - s). The new coordinates of the sum then follow from
the old ones by polynomial identities.
-/

open scoped Classical
open WeierstrassCurve

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2

/-- Chord case: the transformed sum coordinates are the transforms of the sum coordinates. -/
lemma chord {F : Type} [Field F] (a₁ a₂ a₃ A₁ A₂ A₃ u r s t x₁ x₂ y₁ y₂ : F) (hu : u ≠ 0)
    (hx : x₁ ≠ x₂) (e₁ : A₁ = u⁻¹ * (a₁ + 2 * s))
    (e₂ : A₂ = u⁻¹ ^ 2 * (a₂ - s * a₁ + 3 * r - s ^ 2))
    (e₃ : A₃ = u⁻¹ ^ 3 * (a₃ + r * a₁ + 2 * t)) :
    let X := fun x => u⁻¹ ^ 2 * (x - r)
    let Y := fun x y => u⁻¹ ^ 3 * (y - s * (x - r) - t)
    let l := (y₁ - y₂) / (x₁ - x₂)
    let l' := (Y x₁ y₁ - Y x₂ y₂) / (X x₁ - X x₂)
    let ax := l ^ 2 + a₁ * l - a₂ - x₁ - x₂
    let ay := -(l * (ax - x₁) + y₁) - a₁ * ax - a₃
    let bx := l' ^ 2 + A₁ * l' - A₂ - X x₁ - X x₂
    bx = X ax ∧ -(l' * (bx - X x₁) + Y x₁ y₁) - A₁ * bx - A₃ = Y ax ay := by
  intro X Y l l' ax ay bx
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hX : X x₁ - X x₂ ≠ 0 := by
    have : X x₁ - X x₂ = u⁻¹ ^ 2 * (x₁ - x₂) := by simp only [X]; ring
    rw [this]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hu)) hd
  have hl : l * (x₁ - x₂) = y₁ - y₂ := div_mul_cancel₀ _ hd
  have hl' : l' = u⁻¹ * (l - s) := by
    simp only [l']
    rw [div_eq_iff hX]
    simp only [X, Y]
    linear_combination (-(u⁻¹ ^ 3)) * hl
  have hbx : bx = X ax := by
    simp only [bx, hl', X, ax, e₁, e₂]
    ring
  refine ⟨hbx, ?_⟩
  rw [hbx]
  simp only [hl', X, Y, ay, ax, e₁, e₃]
  ring

/-- Tangent case. -/
lemma tangent {F : Type} [Field F] (a₁ a₂ a₃ a₄ A₁ A₂ A₃ A₄ u r s t x₁ y₁ : F) (hu : u ≠ 0)
    (hy : y₁ - (-y₁ - a₁ * x₁ - a₃) ≠ 0) (e₁ : A₁ = u⁻¹ * (a₁ + 2 * s))
    (e₂ : A₂ = u⁻¹ ^ 2 * (a₂ - s * a₁ + 3 * r - s ^ 2))
    (e₃ : A₃ = u⁻¹ ^ 3 * (a₃ + r * a₁ + 2 * t))
    (e₄ : A₄ = u⁻¹ ^ 4 * (a₄ - s * a₃ + 2 * r * a₂ - (t + r * s) * a₁ + 3 * r ^ 2 - 2 * s * t)) :
    let X := fun x => u⁻¹ ^ 2 * (x - r)
    let Y := fun x y => u⁻¹ ^ 3 * (y - s * (x - r) - t)
    let l := (3 * x₁ ^ 2 + 2 * a₂ * x₁ + a₄ - a₁ * y₁) / (y₁ - (-y₁ - a₁ * x₁ - a₃))
    let l' := (3 * X x₁ ^ 2 + 2 * A₂ * X x₁ + A₄ - A₁ * Y x₁ y₁) /
      (Y x₁ y₁ - (-Y x₁ y₁ - A₁ * X x₁ - A₃))
    let ax := l ^ 2 + a₁ * l - a₂ - x₁ - x₁
    let ay := -(l * (ax - x₁) + y₁) - a₁ * ax - a₃
    let bx := l' ^ 2 + A₁ * l' - A₂ - X x₁ - X x₁
    Y x₁ y₁ - (-Y x₁ y₁ - A₁ * X x₁ - A₃) ≠ 0 ∧
    bx = X ax ∧ -(l' * (bx - X x₁) + Y x₁ y₁) - A₁ * bx - A₃ = Y ax ay := by
  intro X Y l l' ax ay bx
  have hY : Y x₁ y₁ - (-Y x₁ y₁ - A₁ * X x₁ - A₃) = u⁻¹ ^ 3 * (y₁ - (-y₁ - a₁ * x₁ - a₃)) := by
    simp only [X, Y, e₁, e₃]
    field_simp
    ring
  have hY0 : Y x₁ y₁ - (-Y x₁ y₁ - A₁ * X x₁ - A₃) ≠ 0 := by
    rw [hY]
    exact mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hu)) hy
  have hl : l * (y₁ - (-y₁ - a₁ * x₁ - a₃)) = 3 * x₁ ^ 2 + 2 * a₂ * x₁ + a₄ - a₁ * y₁ :=
    div_mul_cancel₀ _ hy
  have hl' : l' = u⁻¹ * (l - s) := by
    simp only [l']
    rw [div_eq_iff hY0, hY]
    simp only [X, Y, e₁, e₂, e₄]
    linear_combination (-(u⁻¹ ^ 4)) * hl
  have hbx : bx = X ax := by
    simp only [bx, hl', X, ax, e₁, e₂]
    ring
  refine ⟨hY0, hbx, ?_⟩
  rw [hbx]
  simp only [hl', X, Y, ay, ax, e₁, e₃]
  ring

/-- Opposite points stay opposite. -/
lemma opposite {F : Type} [Field F] (a₁ a₃ A₁ A₃ u r s t x y : F) (hu : u ≠ 0)
    (e₁ : A₁ = u⁻¹ * (a₁ + 2 * s)) (e₃ : A₃ = u⁻¹ ^ 3 * (a₃ + r * a₁ + 2 * t)) :
    u⁻¹ ^ 3 * ((-y - a₁ * x - a₃) - s * (x - r) - t) =
      -(u⁻¹ ^ 3 * (y - s * (x - r) - t)) - A₁ * (u⁻¹ ^ 2 * (x - r)) - A₃ := by
  rw [e₁, e₃]
  field_simp
  ring

end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2

set_option maxHeartbeats 3200000 in
theorem OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2.v2 : OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2.V.H2 := by
  intro E C L c f hf x₁ y₁ h₁ x₂ y₂ h₂ hx
  obtain ⟨h0, hs⟩ := hf
  have hu : algebraMap ℚ L (C.u : ℚ) ≠ 0 := by
    simp only [ne_eq, map_eq_zero]
    exact C.u.ne_zero
  have e₁ : ((C • E).toAffine.baseChange L).a₁ =
      (algebraMap ℚ L C.u)⁻¹ * (algebraMap ℚ L E.a₁ + 2 * algebraMap ℚ L C.s) := by
    simp only [Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
      variableChange_a₁, Units.val_inv_eq_inv_val, map_mul, map_add, map_inv₀, map_ofNat]
  have e₂ : ((C • E).toAffine.baseChange L).a₂ = (algebraMap ℚ L C.u)⁻¹ ^ 2 *
      (algebraMap ℚ L E.a₂ - algebraMap ℚ L C.s * algebraMap ℚ L E.a₁ + 3 * algebraMap ℚ L C.r -
        algebraMap ℚ L C.s ^ 2) := by
    simp only [Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₂,
      variableChange_a₂, Units.val_inv_eq_inv_val, map_mul, map_add, map_sub, map_pow,
      map_inv₀, map_ofNat]
  have e₃ : ((C • E).toAffine.baseChange L).a₃ = (algebraMap ℚ L C.u)⁻¹ ^ 3 *
      (algebraMap ℚ L E.a₃ + algebraMap ℚ L C.r * algebraMap ℚ L E.a₁ + 2 * algebraMap ℚ L C.t) := by
    simp only [Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₃,
      variableChange_a₃, Units.val_inv_eq_inv_val, map_mul, map_add, map_pow, map_inv₀, map_ofNat]
  obtain ⟨g₁, f₁⟩ := hs x₁ y₁ h₁
  obtain ⟨g₂, f₂⟩ := hs x₂ y₂ h₂
  obtain ⟨g, f₀⟩ := hs _ _ (Affine.nonsingular_add h₁ h₂ fun hxy => hx hxy.left)
  rw [Affine.Point.add_of_X_ne hx, f₀, f₁, f₂]
  simp only [c, Units.val_inv_eq_inv_val, map_inv₀]
  have hx' : (algebraMap ℚ L C.u)⁻¹ ^ 2 * (x₁ - algebraMap ℚ L C.r) ≠
      (algebraMap ℚ L C.u)⁻¹ ^ 2 * (x₂ - algebraMap ℚ L C.r) := by
    intro h
    apply hx
    have := mul_left_cancel₀ (pow_ne_zero 2 (inv_ne_zero hu)) h
    linear_combination this
  rw [Affine.Point.add_of_X_ne hx', Affine.Point.some.injEq]
  have ch := OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2.chord (algebraMap ℚ L E.a₁) (algebraMap ℚ L E.a₂) (algebraMap ℚ L E.a₃)
    _ _ _ (algebraMap ℚ L C.u) (algebraMap ℚ L C.r) (algebraMap ℚ L C.s) (algebraMap ℚ L C.t)
    x₁ x₂ y₁ y₂ hu hx e₁ e₂ e₃
  simp only [Affine.addX, Affine.addY, Affine.negY, Affine.negAddY, Affine.slope_of_X_ne hx,
    Affine.slope_of_X_ne hx'] at ch ⊢
  exact ⟨ch.1.symm, ch.2.symm⟩

/-!
# The coordinate map respects addition with equal x-coordinates

Opposite points stay opposite. Otherwise the points agree, and the tangent slope
transforms to u⁻¹(ℓ - s), so the doubled coordinates correspond.
-/

open scoped Classical
open WeierstrassCurve

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3

/-- Chord case: the transformed sum coordinates are the transforms of the sum coordinates. -/
lemma chord {F : Type} [Field F] (a₁ a₂ a₃ A₁ A₂ A₃ u r s t x₁ x₂ y₁ y₂ : F) (hu : u ≠ 0)
    (hx : x₁ ≠ x₂) (e₁ : A₁ = u⁻¹ * (a₁ + 2 * s))
    (e₂ : A₂ = u⁻¹ ^ 2 * (a₂ - s * a₁ + 3 * r - s ^ 2))
    (e₃ : A₃ = u⁻¹ ^ 3 * (a₃ + r * a₁ + 2 * t)) :
    let X := fun x => u⁻¹ ^ 2 * (x - r)
    let Y := fun x y => u⁻¹ ^ 3 * (y - s * (x - r) - t)
    let l := (y₁ - y₂) / (x₁ - x₂)
    let l' := (Y x₁ y₁ - Y x₂ y₂) / (X x₁ - X x₂)
    let ax := l ^ 2 + a₁ * l - a₂ - x₁ - x₂
    let ay := -(l * (ax - x₁) + y₁) - a₁ * ax - a₃
    let bx := l' ^ 2 + A₁ * l' - A₂ - X x₁ - X x₂
    bx = X ax ∧ -(l' * (bx - X x₁) + Y x₁ y₁) - A₁ * bx - A₃ = Y ax ay := by
  intro X Y l l' ax ay bx
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hX : X x₁ - X x₂ ≠ 0 := by
    have : X x₁ - X x₂ = u⁻¹ ^ 2 * (x₁ - x₂) := by simp only [X]; ring
    rw [this]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hu)) hd
  have hl : l * (x₁ - x₂) = y₁ - y₂ := div_mul_cancel₀ _ hd
  have hl' : l' = u⁻¹ * (l - s) := by
    simp only [l']
    rw [div_eq_iff hX]
    simp only [X, Y]
    linear_combination (-(u⁻¹ ^ 3)) * hl
  have hbx : bx = X ax := by
    simp only [bx, hl', X, ax, e₁, e₂]
    ring
  refine ⟨hbx, ?_⟩
  rw [hbx]
  simp only [hl', X, Y, ay, ax, e₁, e₃]
  ring

/-- Tangent case. -/
lemma tangent {F : Type} [Field F] (a₁ a₂ a₃ a₄ A₁ A₂ A₃ A₄ u r s t x₁ y₁ : F) (hu : u ≠ 0)
    (hy : y₁ - (-y₁ - a₁ * x₁ - a₃) ≠ 0) (e₁ : A₁ = u⁻¹ * (a₁ + 2 * s))
    (e₂ : A₂ = u⁻¹ ^ 2 * (a₂ - s * a₁ + 3 * r - s ^ 2))
    (e₃ : A₃ = u⁻¹ ^ 3 * (a₃ + r * a₁ + 2 * t))
    (e₄ : A₄ = u⁻¹ ^ 4 * (a₄ - s * a₃ + 2 * r * a₂ - (t + r * s) * a₁ + 3 * r ^ 2 - 2 * s * t)) :
    let X := fun x => u⁻¹ ^ 2 * (x - r)
    let Y := fun x y => u⁻¹ ^ 3 * (y - s * (x - r) - t)
    let l := (3 * x₁ ^ 2 + 2 * a₂ * x₁ + a₄ - a₁ * y₁) / (y₁ - (-y₁ - a₁ * x₁ - a₃))
    let l' := (3 * X x₁ ^ 2 + 2 * A₂ * X x₁ + A₄ - A₁ * Y x₁ y₁) /
      (Y x₁ y₁ - (-Y x₁ y₁ - A₁ * X x₁ - A₃))
    let ax := l ^ 2 + a₁ * l - a₂ - x₁ - x₁
    let ay := -(l * (ax - x₁) + y₁) - a₁ * ax - a₃
    let bx := l' ^ 2 + A₁ * l' - A₂ - X x₁ - X x₁
    Y x₁ y₁ - (-Y x₁ y₁ - A₁ * X x₁ - A₃) ≠ 0 ∧
    bx = X ax ∧ -(l' * (bx - X x₁) + Y x₁ y₁) - A₁ * bx - A₃ = Y ax ay := by
  intro X Y l l' ax ay bx
  have hY : Y x₁ y₁ - (-Y x₁ y₁ - A₁ * X x₁ - A₃) = u⁻¹ ^ 3 * (y₁ - (-y₁ - a₁ * x₁ - a₃)) := by
    simp only [X, Y, e₁, e₃]
    field_simp
    ring
  have hY0 : Y x₁ y₁ - (-Y x₁ y₁ - A₁ * X x₁ - A₃) ≠ 0 := by
    rw [hY]
    exact mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hu)) hy
  have hl : l * (y₁ - (-y₁ - a₁ * x₁ - a₃)) = 3 * x₁ ^ 2 + 2 * a₂ * x₁ + a₄ - a₁ * y₁ :=
    div_mul_cancel₀ _ hy
  have hl' : l' = u⁻¹ * (l - s) := by
    simp only [l']
    rw [div_eq_iff hY0, hY]
    simp only [X, Y, e₁, e₂, e₄]
    linear_combination (-(u⁻¹ ^ 4)) * hl
  have hbx : bx = X ax := by
    simp only [bx, hl', X, ax, e₁, e₂]
    ring
  refine ⟨hY0, hbx, ?_⟩
  rw [hbx]
  simp only [hl', X, Y, ay, ax, e₁, e₃]
  ring

/-- Opposite points stay opposite. -/
lemma opposite {F : Type} [Field F] (a₁ a₃ A₁ A₃ u r s t x y : F) (hu : u ≠ 0)
    (e₁ : A₁ = u⁻¹ * (a₁ + 2 * s)) (e₃ : A₃ = u⁻¹ ^ 3 * (a₃ + r * a₁ + 2 * t)) :
    u⁻¹ ^ 3 * ((-y - a₁ * x - a₃) - s * (x - r) - t) =
      -(u⁻¹ ^ 3 * (y - s * (x - r) - t)) - A₁ * (u⁻¹ ^ 2 * (x - r)) - A₃ := by
  rw [e₁, e₃]
  field_simp
  ring

end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3

set_option maxHeartbeats 3200000 in
theorem OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2.v3 : OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2.V.H3 := by
  intro E C L c f hf x₁ y₁ h₁ x₂ y₂ h₂ hx
  obtain ⟨h0, hs⟩ := hf
  have hu : algebraMap ℚ L (C.u : ℚ) ≠ 0 := by
    simp only [ne_eq, map_eq_zero]
    exact C.u.ne_zero
  have e₁ : ((C • E).toAffine.baseChange L).a₁ =
      (algebraMap ℚ L C.u)⁻¹ * (algebraMap ℚ L E.a₁ + 2 * algebraMap ℚ L C.s) := by
    simp only [Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
      variableChange_a₁, Units.val_inv_eq_inv_val, map_mul, map_add, map_inv₀, map_ofNat]
  have e₂ : ((C • E).toAffine.baseChange L).a₂ = (algebraMap ℚ L C.u)⁻¹ ^ 2 *
      (algebraMap ℚ L E.a₂ - algebraMap ℚ L C.s * algebraMap ℚ L E.a₁ + 3 * algebraMap ℚ L C.r -
        algebraMap ℚ L C.s ^ 2) := by
    simp only [Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₂,
      variableChange_a₂, Units.val_inv_eq_inv_val, map_mul, map_add, map_sub, map_pow,
      map_inv₀, map_ofNat]
  have e₃ : ((C • E).toAffine.baseChange L).a₃ = (algebraMap ℚ L C.u)⁻¹ ^ 3 *
      (algebraMap ℚ L E.a₃ + algebraMap ℚ L C.r * algebraMap ℚ L E.a₁ + 2 * algebraMap ℚ L C.t) := by
    simp only [Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₃,
      variableChange_a₃, Units.val_inv_eq_inv_val, map_mul, map_add, map_pow, map_inv₀, map_ofNat]
  have e₄ : ((C • E).toAffine.baseChange L).a₄ = (algebraMap ℚ L C.u)⁻¹ ^ 4 *
      (algebraMap ℚ L E.a₄ - algebraMap ℚ L C.s * algebraMap ℚ L E.a₃ +
        2 * algebraMap ℚ L C.r * algebraMap ℚ L E.a₂ -
        (algebraMap ℚ L C.t + algebraMap ℚ L C.r * algebraMap ℚ L C.s) * algebraMap ℚ L E.a₁ +
        3 * algebraMap ℚ L C.r ^ 2 - 2 * algebraMap ℚ L C.s * algebraMap ℚ L C.t) := by
    simp only [Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₄,
      variableChange_a₄, Units.val_inv_eq_inv_val, map_mul, map_add, map_sub, map_pow,
      map_inv₀, map_ofNat]
  subst hx
  obtain ⟨g₁, f₁⟩ := hs x₁ y₁ h₁
  obtain ⟨g₂, f₂⟩ := hs x₁ y₂ h₂
  by_cases hy : y₁ = (E.toAffine.baseChange L).negY x₁ y₂
  · rw [Affine.Point.add_of_Y_eq rfl hy, f₁, f₂]
    have hy' : c (C.u⁻¹ : ℚˣ) ^ 3 * (y₁ - c C.s * (x₁ - c C.r) - c C.t) =
        ((C • E).toAffine.baseChange L).negY (c (C.u⁻¹ : ℚˣ) ^ 2 * (x₁ - c C.r))
          (c (C.u⁻¹ : ℚˣ) ^ 3 * (y₂ - c C.s * (x₁ - c C.r) - c C.t)) := by
      rw [hy]
      simp only [c, Units.val_inv_eq_inv_val, map_inv₀, Affine.negY]
      exact OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3.opposite _ _ _ _ _ _ _ _ x₁ y₂ hu e₁ e₃
    rw [h0, Affine.Point.add_of_Y_eq rfl hy']
  · have hyy : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁.1 h₂.1 rfl hy
    subst hyy
    obtain ⟨g, f₀⟩ := hs _ _ (Affine.nonsingular_add h₁ h₂ fun hxy => hy hxy.right)
    rw [Affine.Point.add_of_Y_ne hy, f₀, f₁]
    simp only [c, Units.val_inv_eq_inv_val, map_inv₀]
    have tg := OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3.tangent (algebraMap ℚ L E.a₁) (algebraMap ℚ L E.a₂) (algebraMap ℚ L E.a₃)
      (algebraMap ℚ L E.a₄) _ _ _ _ (algebraMap ℚ L C.u) (algebraMap ℚ L C.r)
      (algebraMap ℚ L C.s) (algebraMap ℚ L C.t) x₁ y₁ hu
      (sub_ne_zero.mpr hy) e₁ e₂ e₃ e₄
    have hy' : (algebraMap ℚ L C.u)⁻¹ ^ 3 * (y₁ - algebraMap ℚ L C.s * (x₁ - algebraMap ℚ L C.r) -
        algebraMap ℚ L C.t) ≠ ((C • E).toAffine.baseChange L).negY
          ((algebraMap ℚ L C.u)⁻¹ ^ 2 * (x₁ - algebraMap ℚ L C.r))
          ((algebraMap ℚ L C.u)⁻¹ ^ 3 * (y₁ - algebraMap ℚ L C.s * (x₁ - algebraMap ℚ L C.r) -
            algebraMap ℚ L C.t)) := sub_ne_zero.mp tg.1
    rw [Affine.Point.add_of_Y_ne hy', Affine.Point.some.injEq]
    simp only [Affine.addX, Affine.addY, Affine.negY, Affine.negAddY, Affine.slope_of_Y_ne rfl hy,
      Affine.slope_of_Y_ne rfl hy'] at tg ⊢
    exact ⟨tg.2.1.symm, tg.2.2.symm⟩

/-!
# A rational change of variables with the minimal model's residues

The rationals are dense in the completion, so the change of variables to the minimal
model can be approximated by a rational one. The two differ by an integral change
with unit part congruent to 1 and translations in the maximal ideal, which leaves
the residues of the coefficients and the valuation of the discriminant unchanged, so
the rational model is again minimal.
-/

open scoped Classical
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2

open IsDedekindDomain.HeightOneSpectrum

lemma approx (v : HeightOneSpectrum (𝓞 ℚ)) (c x : v.adicCompletion ℚ) (hc : c ≠ 0) :
    ∃ q : ℚ, Valued.v (algebraMap ℚ (v.adicCompletion ℚ) q * c + x) < 1 := by
  have hd := denseRange_algebraMap (K := ℚ) v
  have ho : IsOpen {y : v.adicCompletion ℚ | Valued.v (y * c + x) < 1} := by
    have h1 := Valued.isOpen_ball (v.adicCompletion ℚ) 1
    have hf : Continuous (fun y : v.adicCompletion ℚ => y * c + x) :=
      (continuous_id.mul continuous_const).add continuous_const
    have h3 := h1.preimage hf
    simpa only [Set.preimage_ofPred_eq, Valuation.restrict_lt_one_iff] using h3
  obtain ⟨q, hq⟩ := hd.exists_mem_open ho ⟨-x / c, by simp [div_mul_cancel₀ _ hc]⟩
  exact ⟨q, hq⟩

end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2

open IsDedekindDomain.HeightOneSpectrum in
theorem OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2.approx : OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2.T.H2 := by
  intro v E hE R k D cres
  let K := v.adicCompletion ℚ
  let EK := E.baseChange K
  let p := primesEquiv v
  let fact : Fact p.val.Prime := ⟨p.property⟩
  let e := IsLocalRing.ResidueField.mapAlgEquiv
    (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv
  let e' := e.toRingEquiv.trans (PadicInt.residueField (p := p.val))
  have zk (n : ℤ) : (n : k) = 0 ↔ (p.val : ℤ) ∣ n := by
    rw [← map_eq_zero_iff e' e'.injective, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  -- residues of small elements
  have res0 (y : R) (hy : Valued.v (y : K) < 1) : IsLocalRing.residue R y = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro h
    rw [adicCompletionIntegers.isUnit_iff_valued_eq_one] at h
    exact (lt_irrefl _ (h ▸ hy))
  -- rational coefficients with a residue
  have cresOf (z : ℚ) (y : R) (h : (y : K) = algebraMap ℚ K z) :
      cres z (IsLocalRing.residue R y) := by
    have key : ((z.num : ℤ) : R) = ((z.den : ℤ) : R) * y := by
      apply Subtype.ext
      change ((z.num : R) : K) = (((z.den : ℤ) : R) : K) * (y : K)
      have hc (n : ℤ) : ((n : R) : K) = (n : K) := map_intCast R.subtype n
      rw [hc, hc, h, ← map_intCast (algebraMap ℚ K), ← map_intCast (algebraMap ℚ K) (z.den : ℤ),
        ← map_mul]
      congr 1
      push_cast
      rw [mul_comm]
      exact (Rat.mul_den_eq_num z).symm
    have hres : ((z.num : ℤ) : k) = ((z.den : ℤ) : k) * IsLocalRing.residue R y := by
      rw [← map_intCast (IsLocalRing.residue R), ← map_intCast (IsLocalRing.residue R),
        ← map_mul, key]
    refine ⟨z.num, z.den, ?_, ?_, hres⟩
    · intro hd
      have h1 : ((z.den : ℤ) : k) = 0 := (zk _).mpr hd
      have h2 : (p.val : ℤ) ∣ z.num := (zk _).mp (by rw [hres, h1, zero_mul])
      have hc : IsCoprime z.num (z.den : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        exact z.reduced
      have hu := hc.isUnit_of_dvd' h2 hd
      exact (Int.prime_iff_natAbs_prime.mpr (by simpa using fact.out)).not_isUnit hu
    · push_cast
      rw [mul_comm]
      exact Rat.mul_den_eq_num z
  -- the minimal model
  let C0 := (EK.exists_isMinimal R).choose
  have hM : EK.minimal R = C0 • EK := rfl
  let D0 := C0⁻¹
  let u0 : K := (D0.u : K)
  have hu0 : u0 ≠ 0 := Units.ne_zero _
  obtain ⟨qu, hqu⟩ := OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2.approx v u0 (-1) hu0
  obtain ⟨qr, hqr⟩ := OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2.approx v (u0 ^ 2) D0.r (pow_ne_zero _ hu0)
  obtain ⟨qs, hqs⟩ := OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2.approx v u0 D0.s hu0
  obtain ⟨qt, hqt⟩ := OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2.approx v (u0 ^ 3)
    (algebraMap ℚ K qr * D0.s * u0 ^ 2 + D0.t) (pow_ne_zero _ hu0)
  have hqu0 : qu ≠ 0 := by
    rintro rfl
    simp at hqu
  let C : VariableChange ℚ := ⟨Units.mk0 qu hqu0, qr, qs, qt⟩
  let CK := C.map (algebraMap ℚ K)
  let Cs := CK * D0
  have hsu : (Cs.u : K) = algebraMap ℚ K qu * u0 * 1 + 0 + 1 + -1 := by
    simp only [Cs, CK, VariableChange.mul_def, VariableChange.map, Units.val_mul,
      Units.coe_map, MonoidHom.coe_coe, Units.val_mk0, C, u0]
    ring
  have hvu : Valued.v ((Cs.u : K) - 1) < 1 := by
    rw [hsu]; convert hqu using 2; ring
  have hvu1 : Valued.v (Cs.u : K) = 1 := by
    have := Valuation.map_add_eq_of_lt_right Valued.v
      (x := (Cs.u : K) - 1) (y := 1) (by rw [map_one]; exact hvu)
    rwa [sub_add_cancel, map_one] at this
  have hvr : Valued.v Cs.r < 1 := by
    exact hqr
  have hvs : Valued.v Cs.s < 1 := by
    convert hqs using 2
    simp only [Cs, CK, VariableChange.mul_def, VariableChange.map, C, u0]
    ring
  have hvt : Valued.v Cs.t < 1 := by
    convert hqt using 2
    simp only [Cs, CK, VariableChange.mul_def, VariableChange.map, C, u0]
    ring
  have mem (x : K) (hx : Valued.v x < 1) : x ∈ R := by
    simp only [R]
    exact hx.le
  let uR : R := ⟨Cs.u, by simp only [R]; exact hvu1.le⟩
  have huR : IsUnit uR := adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hvu1
  let CsR : VariableChange R :=
    ⟨huR.unit, ⟨Cs.r, mem _ hvr⟩, ⟨Cs.s, mem _ hvs⟩, ⟨Cs.t, mem _ hvt⟩⟩
  have hmap : CsR.map (algebraMap R K) = Cs := by
    ext
    · rfl
    · rfl
    · rfl
    · rfl
  have hres1 : CsR.map (IsLocalRing.residue R) = 1 := by
    have hd : IsLocalRing.residue R uR = 1 := by
      have : IsLocalRing.residue R (uR - 1) = 0 := res0 _ (by simpa using hvu)
      rw [map_sub, map_one, sub_eq_zero] at this
      exact this
    ext
    · exact hd
    · exact res0 _ hvr
    · exact res0 _ hvs
    · exact res0 _ hvt
  let M := EK.minimal R
  let MR := integralModel R M
  have hMR : MR.baseChange K = M := baseChange_integralModel_eq R M
  have hD : D = MR.map (IsLocalRing.residue R) := rfl
  have h2 : (CsR • MR).baseChange K = Cs • M := by
    rw [← hmap, ← hMR]
    exact (map_variableChange _ _ _).symm
  have hbig : (C • E).baseChange K = (CsR • MR).baseChange K := by
    have h1 : (C • E).baseChange K = CK • EK := (map_variableChange _ _ _).symm
    rw [h1, h2]
    show CK • EK = Cs • (C0 • EK)
    rw [smul_smul]
    congr 1
    simp only [Cs, D0, mul_assoc, inv_mul_cancel, mul_one]
  have hMm : IsMinimal R M := inferInstance
  have hIN : IsIntegral R (Cs • M) := ⟨⟨CsR • MR, h2.symm⟩⟩
  have hunit : valuation K (IsDiscreteValuationRing.maximalIdeal R) ((Cs.u⁻¹ : Kˣ) : K) = 1 := by
    have e1 : ((Cs.u⁻¹ : Kˣ) : K) = algebraMap R K ((huR.unit⁻¹ : Rˣ) : R) := by
      rw [← hmap]; rfl
    have e2 : (1 : K) = algebraMap R K ((huR.unit⁻¹ : Rˣ) : R) * algebraMap R K (huR.unit : R) := by
      rw [← map_mul, Units.inv_mul, map_one]
    have l1 := valuation_le_one (K := K) (IsDiscreteValuationRing.maximalIdeal R) ((huR.unit⁻¹ : Rˣ) : R)
    have l2 := valuation_le_one (K := K) (IsDiscreteValuationRing.maximalIdeal R) (huR.unit : R)
    have l3 := congrArg (valuation K (IsDiscreteValuationRing.maximalIdeal R)) e2
    rw [map_one, map_mul] at l3
    rw [e1]
    refine le_antisymm l1 ?_
    calc (1 : _) = _ := l3
      _ ≤ _ := mul_le_of_le_one_right' l2
  have hval : valuation_Δ_aux R (Cs • M) = valuation_Δ_aux R M := by
    apply Subtype.ext
    rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral, variableChange_Δ,
      map_mul, map_pow, hunit, one_pow, one_mul]
  have hmin : ((C • E).baseChange K).IsMinimal R := by
    rw [hbig, h2]
    refine ⟨⟨?_, ?_⟩⟩
    · show IsIntegral R ((1 : VariableChange K) • Cs • M)
      rw [one_smul]
      exact hIN
    · intro j hj hle
      change IsIntegral R (j • Cs • M) at hj
      change valuation_Δ_aux R ((1 : VariableChange K) • Cs • M) ≤
        valuation_Δ_aux R (j • Cs • M) at hle
      show valuation_Δ_aux R (j • Cs • M) ≤ valuation_Δ_aux R ((1 : VariableChange K) • Cs • M)
      rw [one_smul] at hle ⊢
      rw [smul_smul] at hj hle ⊢
      rw [hval] at hle ⊢
      have hm := hMm.val_Δ_maximal.2 (j := j * Cs) hj
      change valuation_Δ_aux R ((1 : VariableChange K) • M) ≤ valuation_Δ_aux R ((j * Cs) • M) →
        valuation_Δ_aux R ((j * Cs) • M) ≤ valuation_Δ_aux R ((1 : VariableChange K) • M) at hm
      rw [one_smul] at hm
      exact hm hle
  have hred : (CsR • MR).map (IsLocalRing.residue R) = D := by
    rw [← map_variableChange, hres1, one_smul, hD]
  refine ⟨C, hmin, ?_, ?_, ?_, ?_, ?_⟩
  · exact hred ▸ cresOf (C • E).a₁ (CsR • MR).a₁ (congrArg WeierstrassCurve.a₁ hbig).symm
  · exact hred ▸ cresOf (C • E).a₂ (CsR • MR).a₂ (congrArg WeierstrassCurve.a₂ hbig).symm
  · exact hred ▸ cresOf (C • E).a₃ (CsR • MR).a₃ (congrArg WeierstrassCurve.a₃ hbig).symm
  · exact hred ▸ cresOf (C • E).a₄ (CsR • MR).a₄ (congrArg WeierstrassCurve.a₄ hbig).symm
  · exact hred ▸ cresOf (C • E).a₆ (CsR • MR).a₆ (congrArg WeierstrassCurve.a₆ hbig).symm

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 :=
  OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2.T.main (OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2.V.main OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2.v1 OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2.v2 OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2.v3) OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2.approx
