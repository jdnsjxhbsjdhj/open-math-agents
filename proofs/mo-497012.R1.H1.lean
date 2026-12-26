import OMAReductions.R_mo_497012_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_497012

namespace OMA.P_mo_497012_R1_H1

private theorem edge_ne_one (d : AffineType) (i j : ℕ) :
    d.edgeLabel i j ≠ 1 := by
  cases d with
  | A k =>
    cases k <;> simp only [AffineType.edgeLabel] <;> first | decide | (split <;> decide)
  | B k => simp only [AffineType.edgeLabel]; split <;> first | decide | (split <;> decide)
  | C k => simp only [AffineType.edgeLabel]; split <;> first | decide | (split <;> decide)
  | D k => simp only [AffineType.edgeLabel]; split <;> decide
  | E6 => simp only [AffineType.edgeLabel, exceptionalELabel]; split <;> decide
  | E7 => simp only [AffineType.edgeLabel, exceptionalELabel]; split <;> decide
  | E8 => simp only [AffineType.edgeLabel, exceptionalELabel]; split <;> decide
  | F4 => simp only [AffineType.edgeLabel]; split <;> first | decide | (split <;> decide)
  | G2 => simp only [AffineType.edgeLabel]; split <;> first | decide | (split <;> decide)

end OMA.P_mo_497012_R1_H1

theorem OMA.solution : OMA.R_mo_497012_R1.H1 := by
  intro d
  refine ⟨{ M := d.exponent
            isSymm := ?_
            diagonal := fun i => if_pos rfl
            off_diagonal := ?_ }, fun _ _ => rfl⟩
  · apply Matrix.IsSymm.ext
    intro i j
    simp only [AffineType.exponent]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h, min_comm j.val i.val, max_comm j.val i.val]
  · intro i j hij
    rw [AffineType.exponent, if_neg hij]
    exact OMA.P_mo_497012_R1_H1.edge_ne_one d _ _
