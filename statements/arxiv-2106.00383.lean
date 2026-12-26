import Mathlib

/-!
# Vanishing normal momentum at a specular face

Dingqun Deng, *The Landau and Non-cutoff Boltzmann Equation in Union of Cubes*,
the normal momentum identity in Corollary 3.3, equation (3.12).
https://arxiv.org/abs/2106.00383

At an interior point of a face normal to the i-th coordinate, the boundary
trace satisfies specular symmetry (3.3). The normal component of the momentum
in (1.3), formed using the square root of the global Maxwellian, then vanishes.
-/

namespace OMA.S_arxiv_2106_00383

open MeasureTheory

def reflect (i : Fin 3) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j => if j = i then -v j else v j

noncomputable def speedSq (v : Fin 3 → ℝ) : ℝ := ∑ j, v j ^ 2

noncomputable def maxwell (v : Fin 3 → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-speedSq v / 2)

theorem main : ∀ (i : Fin 3) (f : (Fin 3 → ℝ) → ℝ),
    (∀ v, v i ≠ 0 → f (reflect i v) = f v) →
    Integrable (fun v => f v * (v i * Real.sqrt (maxwell v))) →
    (∫ v, f v * (v i * Real.sqrt (maxwell v))) = 0 := by
  sorry

end OMA.S_arxiv_2106_00383
