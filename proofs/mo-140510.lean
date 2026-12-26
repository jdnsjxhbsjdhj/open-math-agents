import OMAStatements.S_mo_140510
import Mathlib

open OMA.S_mo_140510

theorem OMA.solution : type_of% @OMA.S_mo_140510.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Quotient Lie algebra g / h
    intro R _ G _ _ H
    dsimp only
    refine ⟨Quot.mk_surjective, fun x y => LieHom.map_lie _ x y,
      fun a b => (lie_skew a b).symm, fun a b c => lie_jacobi a b c⟩
  · -- (2) Pullback preserves CE 2-cocycles
    intro R _ L K _ _ _ _ φ μ ⟨halt, hcoc⟩
    refine ⟨fun x => halt (φ x), fun x y z => ?_⟩
    change μ (φ ⁅x, y⁆) (φ z) + μ (φ ⁅y, z⁆) (φ x) + μ (φ ⁅z, x⁆) (φ y) = 0
    simp only [LieHom.map_lie]
    exact hcoc (φ x) (φ y) (φ z)
  · -- (3) Lie equivalence preserves CE 2-cocycles in both directions
    intro R _ L K _ _ _ _ φ μ
    constructor
    · rintro ⟨halt, hcoc⟩
      refine ⟨fun x => ?_, fun x y z => ?_⟩
      · have h := halt (φ.symm x)
        change μ (φ (φ.symm x)) (φ (φ.symm x)) = 0 at h
        simpa using h
      · have h := hcoc (φ.symm x) (φ.symm y) (φ.symm z)
        change μ (φ ⁅φ.symm x, φ.symm y⁆) (φ (φ.symm z)) +
               μ (φ ⁅φ.symm y, φ.symm z⁆) (φ (φ.symm x)) +
               μ (φ ⁅φ.symm z, φ.symm x⁆) (φ (φ.symm y)) = 0 at h
        simpa [LieEquiv.map_lie] using h
    · intro h
      refine ⟨fun x => h.1 (φ x), fun x y z => ?_⟩
      change μ (φ ⁅x, y⁆) (φ z) + μ (φ ⁅y, z⁆) (φ x) + μ (φ ⁅z, x⁆) (φ y) = 0
      simp only [LieEquiv.map_lie]
      exact h.2 (φ x) (φ y) (φ z)
  · -- (4) Descent of H-preserving Lie morphism to g / h
    intro R _ G _ _ H σ hpres
    let q : G →ₗ⁅R⁆ G ⧸ H := quotHom H
    let σlin : (G ⧸ H) →ₗ[R] (G ⧸ H) :=
      Submodule.mapQ H.toSubmodule H.toSubmodule σ.toLinearMap hpres
    let σbar : (G ⧸ H) →ₗ⁅R⁆ (G ⧸ H) :=
      { σlin with
        map_lie' := fun {a b} => by
          induction a using Submodule.Quotient.induction_on with | _ x
          induction b using Submodule.Quotient.induction_on with | _ y
          change q (σ ⁅x, y⁆) = ⁅q (σ x), q (σ y)⁆
          rw [LieHom.map_lie, LieHom.map_lie] }
    refine ⟨σbar, fun x => rfl, fun τ hτ => ?_⟩
    ext a
    induction a using Submodule.Quotient.induction_on with | _ x
    exact hτ x
  · -- (5) Equivariant pullback preserves invariance
    intro R _ L K _ _ _ _ φ τ σ μ heq hinv u v
    change μ (φ (τ u)) (φ (τ v)) = μ (φ u) (φ v)
    rw [heq u, heq v, hinv]
