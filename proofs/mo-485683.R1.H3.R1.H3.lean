import OMAReductions.R_mo_485683_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_485683_R1_H3_R1.H3 := by
  intro E _ _ _ N a T hT
  let : IsClosed (N.toStarSubalgebra : Set (E →L[ℂ] E)) := by
    rw [VonNeumannAlgebra.coe_toStarSubalgebra, ← N.centralizer_centralizer]
    exact Set.isClosed_centralizer _
  have hNonneg := (ContinuousLinearMap.nonneg_iff_isPositive _).mpr hT
  have hMem : CFC.sqrt (T : E →L[ℂ] E) ∈ N.toStarSubalgebra := by
    rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ _ hNonneg]
    exact cfc_mem _ T.property
  let S : N.toStarSubalgebra := ⟨_, hMem⟩
  have hRoot : star S * S = T := by
    apply Subtype.ext
    change star (CFC.sqrt (T : E →L[ℂ] E)) * CFC.sqrt (T : E →L[ℂ] E) = T
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (T : E →L[ℂ] E))).star_eq]
    exact CFC.sqrt_mul_sqrt_self _ hNonneg
  have hMap : (a T : E →L[ℂ] E) = star (a S : E →L[ℂ] E) * (a S : E →L[ℂ] E) := by
    rw [← hRoot, map_mul, map_star]
    rfl
  rw [hMap]
  exact (ContinuousLinearMap.nonneg_iff_isPositive _).mp (star_mul_self_nonneg _)

