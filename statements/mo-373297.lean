import Mathlib

/- A lattice obstruction to projectivity of smooth fibrations with simply connected projective fibres. Take a Wehler K3 surface Y, a general (2,2,2) divisor in the triple product of projective lines. Its Neron Severi lattice has basis D1 D2 D3 with form Q and the three covering involutions act by M 0, M 1, M 2. Let g be their composite, B an elliptic curve and X the flat bundle over B with fibre Y and monodromy g and the identity. A projective X would carry an ample line bundle, whose restriction to a fibre is a class with positive self intersection fixed by g. The theorem says that no power g to the k with k at least 1 fixes any real class of positive self intersection, so no finite unramified base change helps either. -/
namespace OMA.S_mo_373297

open Matrix

def Q : Matrix (Fin 3) (Fin 3) ℝ := !![0, 2, 2; 2, 0, 2; 2, 2, 0]

def M : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![!![-1, 0, 0; 2, 1, 0; 2, 0, 1],
    !![1, 2, 0; 0, -1, 0; 0, 2, 1],
    !![1, 0, 2; 0, 1, 2; 0, 0, -1]]

def g : Matrix (Fin 3) (Fin 3) ℝ := M 0 * M 1 * M 2

def q (v : Fin 3 → ℝ) : ℝ := v ⬝ᵥ (Q *ᵥ v)

theorem main :
    (∀ i, M i * M i = 1 ∧ (M i)ᵀ * Q * M i = Q) ∧
    gᵀ * Q * g = Q ∧
    (∀ k : ℕ, 1 ≤ k → ∀ v : Fin 3 → ℝ, (g ^ k) *ᵥ v = v → q v ≤ 0) ∧
    (∀ v : Fin 3 → ℝ, g *ᵥ v = v → v = 0) ∧
    (∀ k : ℕ, 1 ≤ k → g ^ k ≠ 1) ∧
    0 < q ![1, 1, 1] := by
  sorry

end OMA.S_mo_373297
