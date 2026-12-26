import OMAStatements.S_mo_442157
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_442157

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]

theorem Rep_ext {F : Foliation k R} {M : Type} [AddCommGroup M] [Module R M]
    {a b : Rep F M} (h : ∀ X m, a.nabla X m = b.nabla X m) : a = b := by
  cases a; cases b
  congr
  funext X m
  exact h X m

noncomputable def bn (F : Foliation k R) (X : F.dist) (m : Derivation k R R ⧸ F.dist) :
    Derivation k R R ⧸ F.dist :=
  Submodule.Quotient.mk ⁅X.1, Quotient.out m⁆

theorem bn_mk (F : Foliation k R) (X : F.dist) (Y : Derivation k R R) :
    bn F X (Submodule.Quotient.mk Y) = Submodule.Quotient.mk ⁅X.1, Y⁆ := by
  unfold bn
  rw [Submodule.Quotient.eq, ← lie_sub]
  apply F.involutive _ X.2
  rw [← Submodule.Quotient.eq]
  exact Quotient.out_eq _

noncomputable def bott (F : Foliation k R) : Rep F (Derivation k R R ⧸ F.dist) where
  nabla := bn F
  add_left X Y m := by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    simp only [bn_mk, ← Submodule.Quotient.mk_add, Submodule.coe_add, add_lie]
  smul_left f X m := by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    simp only [bn_mk, ← Submodule.Quotient.mk_smul]
    rw [Submodule.Quotient.eq]
    have h : ⁅(f • X : F.dist).1, m⁆ - f • ⁅X.1, m⁆ = (-(m f)) • X.1 := by
      ext a
      simp [Derivation.commutator_apply]
      ring
    rw [h]
    exact F.dist.smul_mem _ X.2
  add_right X m n := by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ n
    simp only [bn_mk, ← Submodule.Quotient.mk_add, lie_add]
  leibniz X f m := by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    simp only [bn_mk, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
    congr 1
    ext a
    simp [Derivation.commutator_apply]
  flat X Y m := by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    simp only [bn_mk, ← Submodule.Quotient.mk_sub]
    congr 1
    exact lie_lie X.1 Y.1 m

theorem nabla_eq {F : Foliation k R} (ρ : Rep F R) (X : F.dist) (f : R) :
    ρ.nabla X f = X.1 f + ρ.nabla X 1 * f := by
  have h := ρ.leibniz X f 1
  simp only [smul_eq_mul, mul_one] at h
  rw [h]; ring

def formEquiv (F : Foliation k R) : Rep F R ≃ {ω : F.dist →ₗ[R] R // IsClosedForm F ω} where
  toFun ρ := ⟨{ toFun := fun X => ρ.nabla X 1
                map_add' := fun X Y => ρ.add_left X Y 1
                map_smul' := fun f X => ρ.smul_left f X 1 }, by
      intro X Y
      have h := ρ.flat X Y 1
      rw [nabla_eq ρ X (ρ.nabla Y 1), nabla_eq ρ Y (ρ.nabla X 1)] at h
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [h]; ring⟩
  invFun ω :=
    { nabla := fun X f => X.1 f + ω.1 X * f
      add_left := fun X Y m => by simp; ring
      smul_left := fun f X m => by simp; ring
      add_right := fun X m n => by simp; ring
      leibniz := fun X f m => by simp; ring
      flat := fun X Y m => by
        have h := ω.2 X Y
        have h2 : (F.br X Y).1 m = X.1 (Y.1 m) - Y.1 (X.1 m) :=
          Derivation.commutator_apply m
        rw [h2]
        simp only [map_add, Derivation.leibniz, smul_eq_mul]
        linear_combination (-m) * h }
  left_inv ρ := Rep_ext fun X m => (nabla_eq ρ X m).symm
  right_inv ω := by
    apply Subtype.ext
    ext X
    simp

end OMA_Helpers

open OMA_Helpers OMA.S_mo_442157 in
theorem OMA.solution : type_of% @OMA.S_mo_442157.main := by
  intro k R _ _ _ F
  refine ⟨⟨bott F, bn_mk F, ?_, ?_⟩, formEquiv F, nabla_eq, ?_⟩
  · intro τ h
    apply Rep_ext
    intro X m
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [h]
    exact (bn_mk F X m).symm
  · intro Y
    have h : ∀ X : F.dist, (bott F).nabla X (Submodule.Quotient.mk Y) = 0 ↔ ⁅X.1, Y⁆ ∈ F.dist := by
      intro X
      rw [← Submodule.Quotient.mk_eq_zero F.dist]
      exact Eq.congr_left (bn_mk F X Y)
    simp only [h, Subtype.forall]
  · intro ρ τ
    change _ ↔ ∃ u : Rˣ, ∀ X, ρ.nabla X 1 - τ.nabla X 1 = (↑u⁻¹ : R) * X.1 (u : R)
    constructor
    · rintro ⟨φ, h⟩
      have hφ : ∀ m, φ m = m * φ 1 := fun m => by
        have := φ.map_smul m 1
        simpa using this
      have h1 : φ 1 * φ.symm 1 = 1 := by
        rw [mul_comm, ← hφ, LinearEquiv.apply_symm_apply]
      refine ⟨⟨φ 1, φ.symm 1, h1, by rw [mul_comm]; exact h1⟩, fun X => ?_⟩
      have h2 := h X 1
      rw [hφ, nabla_eq τ X (φ 1)] at h2
      change _ = φ.symm 1 * X.1 (φ 1)
      linear_combination φ.symm 1 * h2 - (ρ.nabla X 1 - τ.nabla X 1) * h1
    · rintro ⟨u, h⟩
      refine ⟨LinearEquiv.smulOfUnit u, fun X m => ?_⟩
      change (u : R) * ρ.nabla X m = τ.nabla X ((u : R) * m)
      rw [nabla_eq ρ X m, nabla_eq τ X (u * m)]
      simp only [Derivation.leibniz, smul_eq_mul]
      linear_combination (u : R) * m * h X + m * X.1 (u : R) * u.mul_inv
