import OMAStatements.S_mo_501373
import Mathlib

namespace OMA.P_mo_501373
open CategoryTheory TensorProduct OMA.S_mo_501373

noncomputable def phi {C : Type} [SmallCategory C] {r : ℕ} (D : Charts C r) (i : C) :
    D.extended.obj i ≃+ D.topological.obj i :=
  (D.e i).symm.trans
    ((TensorProduct.piScalarRight (D.A i) (D.A i) (D.B i) (Fin r)).toAddEquiv.trans (D.t i))

theorem phi_tmul {C : Type} [SmallCategory C] {r : ℕ} (D : Charts C r) (i : C)
    (b : D.B i) (v : Fin r → D.A i) :
    phi D i (D.e i (b ⊗ₜ[D.A i] v)) = D.t i (fun l => algebraMap (D.A i) (D.B i) (v l) * b) := by
  simp [phi, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
    Algebra.smul_def]

noncomputable def iso {C : Type} [SmallCategory C] {r : ℕ} (D : Charts C r) :
    D.extended ≅ D.topological :=
  NatIso.ofComponents (fun i => AddEquiv.toAddCommGrpIso (phi D i)) (by
    intro i j f
    ext x
    obtain ⟨y, rfl⟩ := (D.e i).surjective x
    simp only [CategoryTheory.comp_apply, AddEquiv.toAddCommGrpIso_hom]
    change phi D j (D.extended.map f (D.e i y)) = D.topological.map f (phi D i (D.e i y))
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b v =>
      rw [D.changeE, phi_tmul, phi_tmul, D.changeT]
      congr 1
      funext l
      simp only [act, Function.comp_apply, map_mul, D.compat, map_sum, Finset.sum_mul, mul_assoc]
    | add y z hy hz => simp only [map_add, hy, hz])

end OMA.P_mo_501373

open CategoryTheory in
/-- Discrete + continuous ℂ-action forces y = 0 by connectedness; the comparison B ⊗_A A^r ≃ B^r (piScalarRight) is natural by the two change-of-frame formulas. -/
theorem OMA.solution : type_of% @OMA.S_mo_501373.main := by
  refine ⟨?_, ?_⟩
  · intro Y _ _ _ _ _
    have h0 : ∀ y : Y, y = 0 := by
      intro y
      have hc : Continuous (fun c : ℂ => c • y) := continuous_id.smul continuous_const
      have := PreconnectedSpace.constant inferInstance hc (x := (1:ℂ)) (y := 0)
      simpa using this
    exact ⟨fun a b => by rw [h0 a, h0 b]⟩
  · intro C _ r D
    refine ⟨OMA.P_mo_501373.iso D, ?_, ?_⟩
    · intro i b v
      exact OMA.P_mo_501373.phi_tmul D i b v
    · intro T _ F
      exact ⟨F.mapIso (OMA.P_mo_501373.iso D)⟩
