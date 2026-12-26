import Mathlib

/-!
# Algebraic Engines of Complex vs. Real Bott Periodicity and Harris's Group-Completion Mechanism

Source: https://mathoverflow.net/questions/451321

Bruno Harris (1980) proved complex Bott periodicity using the group completion theorem on
simplicial spaces. This formalization establishes the core algebraic theorems contrasting
2-fold complex Bott periodicity with 8-fold real Bott periodicity, together with the algebraic
group-completion localization mechanism:

1. **Complex 2-fold Clifford periodicity**:
   - `Cl(ℂ¹, -x²) ≃ₐ[ℂ] ℂ × ℂ`
   - `Cl(ℂ², -(x² + y²)) ≃ₐ[ℂ] M₂(ℂ)`

2. **Real 8-fold Clifford clock & quaternion-square engine**:
   - `Cl(ℝ¹, -x²) ≃ₐ[ℝ] ℂ`
   - `Cl(ℝ², -(x² + y²)) ≃ₐ[ℝ] ℍ`
   - `Cl(ℝ², x² + y²) ≃ₐ[ℝ] M₂(ℝ)`
   - **Real Bott period-8 engine**: `ℍ ⊗[ℝ] ℍ ≃ₐ[ℝ] M₄(ℝ)` (driving `Cl_{0,8} ≅ M₁₆(ℝ)`).
   - **Complexification collapse**: `ℂ ⊗[ℝ] ℍ ≃ₐ[ℂ] M₂(ℂ)` (explaining why complexification
     collapses the 8-fold real Bott clock to 2-fold complex periodicity).

3. **Grothendieck group completion and monoid-ring localization (Harris's group-completion core)**:
   For every commutative monoid `M`, the Grothendieck group completion `GrpCompletion M` is a
   commutative group with a canonical homomorphism `grpInc M : M →* GrpCompletion M` satisfying:
   - the universal property into every commutative group `G`,
   - injectivity of `grpInc M` iff `M` is cancellative (`∀ a b c, a * c = b * c → a = b`),
   - **monoid-ring localization**: every ring homomorphism `f : ℤ[M] →+* R` inverting the
     monoid elements `M` factors uniquely through `ℤ[GrpCompletion M]`.

4. **Real vs. complex vs. quaternionic structure dimension obstructions**:
   - Any finite-dimensional real vector space `V` admitting a complex structure `J² = -1`
     has even dimension `2 ∣ finrank ℝ V`.
   - Any finite-dimensional real vector space `V` admitting a quaternionic structure
     `I² = J² = -1, IJ = -JI` has dimension divisible by 4 (`4 ∣ finrank ℝ V`).
-/

namespace OMA.S_mo_451321

/-- Negative-definite quadratic form `x ↦ -x²` on `R`. -/
def negSqForm (R : Type*) [CommRing R] : QuadraticForm R R :=
  -QuadraticMap.sq (R := R)

/-- Negative-definite sum-of-squares quadratic form `(x, y) ↦ -(x² + y²)` on `R × R`. -/
def negSq2Form (R : Type*) [CommRing R] : QuadraticForm R (R × R) :=
  QuadraticMap.comp (negSqForm R) (LinearMap.fst R R R) +
  QuadraticMap.comp (negSqForm R) (LinearMap.snd R R R)

/-- Positive-definite sum-of-squares quadratic form `(x, y) ↦ x² + y²` on `R × R`. -/
def posSq2Form (R : Type*) [CommRing R] : QuadraticForm R (R × R) :=
  QuadraticMap.comp (QuadraticMap.sq (R := R)) (LinearMap.fst R R R) +
  QuadraticMap.comp (QuadraticMap.sq (R := R)) (LinearMap.snd R R R)

/-- Congruence on `M × M` defining the Grothendieck group completion of a commutative monoid `M`:
`(a, b) ~ (c, d) ↔ ∃ e, a * d * e = c * b * e`. -/
def grpCon (M : Type*) [CommMonoid M] : Con (M × M) where
  r x y := ∃ e : M, x.1 * y.2 * e = y.1 * x.2 * e
  iseqv :=
    { refl := fun x => ⟨1, by ac_rfl⟩
      symm := fun ⟨e, h⟩ => ⟨e, by simpa [mul_comm, mul_left_comm, mul_assoc] using h.symm⟩
      trans := by
        rintro x y z ⟨e₁, h₁⟩ ⟨e₂, h₂⟩
        refine ⟨y.1 * y.2 * e₁ * e₂, ?_⟩
        calc x.1 * z.2 * (y.1 * y.2 * e₁ * e₂)
            = (x.1 * y.2 * e₁) * (y.1 * z.2 * e₂) := by ac_rfl
          _ = (y.1 * x.2 * e₁) * (z.1 * y.2 * e₂) := by rw [h₁, h₂]
          _ = z.1 * x.2 * (y.1 * y.2 * e₁ * e₂) := by ac_rfl }
  mul' := by
    rintro x₁ y₁ x₂ y₂ ⟨e₁, h₁⟩ ⟨e₂, h₂⟩
    refine ⟨e₁ * e₂, ?_⟩
    change (x₁.1 * x₂.1) * (y₁.2 * y₂.2) * (e₁ * e₂) =
      (y₁.1 * y₂.1) * (x₁.2 * x₂.2) * (e₁ * e₂)
    calc (x₁.1 * x₂.1) * (y₁.2 * y₂.2) * (e₁ * e₂)
        = (x₁.1 * y₁.2 * e₁) * (x₂.1 * y₂.2 * e₂) := by ac_rfl
      _ = (y₁.1 * x₁.2 * e₁) * (y₂.1 * x₂.2 * e₂) := by rw [h₁, h₂]
      _ = (y₁.1 * y₂.1) * (x₁.2 * x₂.2) * (e₁ * e₂) := by ac_rfl

/-- The Grothendieck group completion of a commutative monoid `M`. -/
def GrpCompletion (M : Type*) [CommMonoid M] : Type _ :=
  (grpCon M).Quotient

/-- Inversion on `GrpCompletion M`, swapping numerator and denominator `[(a, b)]⁻¹ = [(b, a)]`. -/
def grpInv {M : Type*} [CommMonoid M] : GrpCompletion M → GrpCompletion M :=
  Quotient.lift (fun x : M × M => ((grpCon M).toQuotient (x.2, x.1) : GrpCompletion M)) (by
    rintro x y ⟨e, h⟩
    apply (grpCon M).eq.mpr
    exact ⟨e, by simpa [mul_comm, mul_left_comm, mul_assoc] using h.symm⟩)

instance {M : Type*} [CommMonoid M] : CommGroup (GrpCompletion M) :=
  { (grpCon M).commMonoid with
    inv := grpInv
    inv_mul_cancel := by
      intro x
      refine Quotient.inductionOn' x (fun p => ?_)
      apply (grpCon M).eq.mpr
      exact ⟨1, by simp [mul_comm]⟩ }

/-- Canonical monoid homomorphism `M →* GrpCompletion M`, `m ↦ [(m, 1)]`. -/
def grpInc (M : Type*) [CommMonoid M] : M →* GrpCompletion M where
  toFun m := (grpCon M).toQuotient (m, 1)
  map_one' := rfl
  map_mul' _ _ := by
    change (grpCon M).toQuotient (_ * _, 1) = (grpCon M).toQuotient (_, 1) * (grpCon M).toQuotient (_, 1)
    apply (grpCon M).eq.mpr
    exact ⟨1, by simp⟩

theorem main :
    -- Part 1: Complex 2-fold Clifford periodicity
    Nonempty (CliffordAlgebra (negSqForm ℂ) ≃ₐ[ℂ] ℂ × ℂ) ∧
    Nonempty (CliffordAlgebra (negSq2Form ℂ) ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) ∧
    -- Part 2: Real 8-fold Clifford clock, quaternion-square engine & complexification collapse
    Nonempty (CliffordAlgebra (negSqForm ℝ) ≃ₐ[ℝ] ℂ) ∧
    Nonempty (CliffordAlgebra (negSq2Form ℝ) ≃ₐ[ℝ] Quaternion ℝ) ∧
    Nonempty (CliffordAlgebra (posSq2Form ℝ) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) ∧
    Nonempty (TensorProduct ℝ (Quaternion ℝ) (Quaternion ℝ) ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ) ∧
    Nonempty (TensorProduct ℝ ℂ (Quaternion ℝ) ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) ∧
    -- Part 3: Grothendieck group completion & monoid-ring localization (Harris's engine)
    (∀ (M : Type) [CommMonoid M],
      (∀ (G : Type) [CommGroup G] (f : M →* G),
        ∃! g : GrpCompletion M →* G, ∀ m : M, g (grpInc M m) = f m) ∧
      (Function.Injective (grpInc M) ↔ ∀ a b c : M, a * c = b * c → a = b) ∧
      (∀ (R : Type) [CommRing R] (f : MonoidAlgebra ℤ M →+* R),
        (∀ m : M, IsUnit (f (MonoidAlgebra.of ℤ M m))) →
        ∃! g : MonoidAlgebra ℤ (GrpCompletion M) →+* R,
          ∀ m : M, g (MonoidAlgebra.of ℤ (GrpCompletion M) (grpInc M m)) =
            f (MonoidAlgebra.of ℤ M m))) ∧
    -- Part 4: Complex (2 ∣ dim) and quaternionic (4 ∣ dim) dimension obstructions
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (J : V →ₗ[ℝ] V), J.comp J = -LinearMap.id → 2 ∣ Module.finrank ℝ V) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (I J : V →ₗ[ℝ] V),
      I.comp I = -LinearMap.id → J.comp J = -LinearMap.id → I.comp J = -(J.comp I) →
      4 ∣ Module.finrank ℝ V) := by
  sorry

end OMA.S_mo_451321
