import OMAStatements.S_mo_338326
import Mathlib

open OMA.S_mo_338326

theorem OMA.solution : type_of% @OMA.S_mo_338326.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) 2-cocycle and 2-coboundary pullback functoriality and d^2 = 0
    intro G H A _ _ _ f c b
    refine ⟨fun hc h1 h2 h3 => ?_, fun h1 h2 => ?_, fun g1 g2 g3 => ?_⟩
    · have := hc (f h1) (f h2) (f h3)
      simpa only [map_mul] using this
    · simp only [cobound2, Function.comp_apply, map_mul]
    · unfold cobound2
      simp only [mul_assoc]
      abel
  · -- (2) Harer torsion arithmetic for g >= 5
    intro g hg
    exact ⟨by omega, ⟨g - 1, by omega⟩, Nat.card_zmod (2 * g - 2), by decide⟩
  · -- (3) Genus-1 solid-torus handlebody subgroup Mod(H_1) <= SL(2, Z)
    intro ε1 ε2 m1 m2 hε1 hε2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.det_fin_two]; simp [h1Mat]; linarith
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> (simp [h1Mat]; try ring)
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> simp [h1Mat] <;>
        first | linear_combination hε1 | ring
    · ext i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      fin_cases i <;> simp [h1Mat]
