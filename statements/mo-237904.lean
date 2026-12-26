import Mathlib

/- Algebraic core of the three dimensional Chern Simons form for spin three halves fields. The Chern Simons density is written in components with the derivative data as independent variables. It is additive with rank weights under tensor product of traceless connections, the so three vector connection carries four times the form of the su two spin connection, hence the spinor twisted by the tangent connection carries eleven times the spinor form. The degree four index density of the tangent twisted Dirac operator minus k Dirac operators in four dimensions equals minus twenty minus k times the Dirac density. The A roof factor, differential forms, eta invariants, spectral flow and the APS index formula are not formalized. -/
namespace OMA.S_mo_237904

open Matrix
open scoped Kronecker

noncomputable def eps (i j k : Fin 3) : ℂ :=
  ((((j : ℤ) - (i : ℤ)) * ((k : ℤ) - (i : ℤ)) * ((k : ℤ) - (j : ℤ)) : ℤ) : ℂ) / 2

noncomputable def cs {ι : Type} [Fintype ι] (A : Fin 3 → Matrix ι ι ℂ) (D : Fin 3 → Fin 3 → Matrix ι ι ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ k, eps i j k * ((A i * D j k).trace + (2 / 3) * (A i * A j * A k).trace)

noncomputable def spinGen : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, -Complex.I / 2; -Complex.I / 2, 0],
    !![0, -1 / 2; 1 / 2, 0],
    !![-Complex.I / 2, 0; 0, Complex.I / 2]]

noncomputable def vecGen : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![0, 0, 0; 0, 0, -1; 0, 1, 0],
    !![0, 0, 1; 0, 0, 0; -1, 0, 0],
    !![0, -1, 0; 1, 0, 0; 0, 0, 0]]

noncomputable def conn {ι : Type} (T : Fin 3 → Matrix ι ι ℂ) (w : Fin 3 → ℂ) : Matrix ι ι ℂ :=
  w 0 • T 0 + w 1 • T 1 + w 2 • T 2

theorem main :
    (∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (A : Fin 3 → Matrix ι ι ℂ) (DA : Fin 3 → Fin 3 → Matrix ι ι ℂ)
      (B : Fin 3 → Matrix κ κ ℂ) (DB : Fin 3 → Fin 3 → Matrix κ κ ℂ),
      (∀ i, (A i).trace = 0) → (∀ i j, (DA i j).trace = 0) →
      (∀ i, (B i).trace = 0) → (∀ i j, (DB i j).trace = 0) →
      cs (fun i => A i ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ B i)
          (fun i j => DA i j ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ DB i j)
        = (Fintype.card κ : ℂ) * cs A DA + (Fintype.card ι : ℂ) * cs B DB) ∧
    (∀ (w : Fin 3 → Fin 3 → ℂ) (dw : Fin 3 → Fin 3 → Fin 3 → ℂ),
      cs (fun i => conn vecGen (w i)) (fun i j => conn vecGen (dw i j))
        = 4 * cs (fun i => conn spinGen (w i)) (fun i j => conn spinGen (dw i j)) ∧
      cs (fun i => conn spinGen (w i) ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)
              + (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ conn vecGen (w i))
          (fun i j => conn spinGen (dw i j) ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)
              + (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ conn vecGen (dw i j))
        = 11 * cs (fun i => conn spinGen (w i)) (fun i j => conn spinGen (dw i j))) ∧
    (∀ p k : ℚ, (p + 4 * (-p / 24)) - k * (-p / 24) = (-20 - k) * (-p / 24)) := by
  sorry

end OMA.S_mo_237904
