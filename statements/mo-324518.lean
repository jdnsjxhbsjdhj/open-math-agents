import Mathlib

/-!
# Handle slides cancel the algebra of a simply connected h-cobordism

Source: https://mathoverflow.net/questions/324518
Credit: @Kay0k1

The post asks what background, in particular what algebra, is needed for the proof of the
h-cobordism theorem. Advice on prerequisites is not a formal statement. What is stated here is the
algebraic step of that proof. After the handles are moved into two neighbouring dimensions, the
cobordism is described by a square integer matrix, the boundary map from the handles of index
k + 1 to the handles of index k. The relative homology vanishes exactly if this map is bijective,
and a handle slide adds a multiple of one row to another. Main states that the map is bijective
exactly if finitely many handle slides turn the matrix into a diagonal matrix with entries 1 and -1,
that is, into handles which cancel in pairs algebraically.
-/

namespace OMA.S_mo_324518

open Matrix

theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
      Function.Bijective (fun x : Fin n → ℤ => A *ᵥ x) ↔
        ∃ (L : List (TransvectionStruct (Fin n) ℤ)) (e : Fin n → ℤˣ),
          (L.map TransvectionStruct.toMatrix).prod * A = diagonal (fun i => ((e i : ℤˣ) : ℤ)) := by
  sorry

end OMA.S_mo_324518
