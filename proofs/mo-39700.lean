import OMAStatements.S_mo_39700
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_39700

noncomputable def posHomeo : PosReal ≃ₜ ℝ :=
  (Real.expOrderIso.toHomeomorph.symm : Set.Ioi (0 : ℝ) ≃ₜ ℝ)

noncomputable def cuffs (n : ℕ) : (Fin n → PosReal × ℝ) ≃ₜ (Fin n → ℝ × ℝ) :=
  Homeomorph.piCongrRight fun _ => posHomeo.prodCongr (Homeomorph.refl ℝ)

noncomputable def arcs (n : ℕ) : (Fin n → PosReal) ≃ₜ (Fin n → ℝ) :=
  Homeomorph.piCongrRight fun _ => posHomeo

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_39700.main := by
  intro g s r h d
  have hd : d = 6 * g + 2 * s + 4 * r - 6 := rfl
  clear_value d
  refine ⟨fun C hC => by omega, fun E F h1 h2 => by omega, ?_, ?_, ?_⟩
  · have e : ((Fin (3 * g + s + r - 3) → ℝ × ℝ) × (Fin r → ℝ × ℝ)) ≃L[ℝ]
        EuclideanSpace ℝ (Fin d) := ContinuousLinearEquiv.ofFinrankEq (by
      simp [Module.finrank_prod, Module.finrank_pi_fintype]
      omega)
    exact ⟨((cuffs _).prodCongr (cuffs _)).trans (e.toHomeomorph.trans Homeomorph.unitBall)⟩
  · have e : (Fin (6 * g + 3 * s + 4 * r - 6) → ℝ) ≃L[ℝ]
        (EuclideanSpace ℝ (Fin d) × (Fin s → ℝ)) := ContinuousLinearEquiv.ofFinrankEq (by
      simp [Module.finrank_prod]
      omega)
    exact ⟨(arcs _).trans (e.toHomeomorph.trans
      (Homeomorph.unitBall.prodCongr (arcs s).symm))⟩
  · have e : (Fin (6 * g + 3 * s + 4 * r - 6) → ℝ) ≃L[ℝ]
        EuclideanSpace ℝ (Fin (d + s)) := ContinuousLinearEquiv.ofFinrankEq (by
      simp
      omega)
    exact ⟨(arcs _).trans (e.toHomeomorph.trans Homeomorph.unitBall)⟩
