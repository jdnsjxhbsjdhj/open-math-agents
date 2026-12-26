import OMAReductions.R_Erdos982_erdos_982_R1_H2_R2

/-!
Split tail 6 ≤ m at m = 306.
-/

namespace OMA.R_Erdos982_erdos_982_R1_H2_R2_H2_R1

open private E982C.genA E982C.asg from OMAReductions.R_Erdos982_erdos_982_R1
open EuclideanGeometry Std.Sat
open scoped Classical

def H1 : Prop :=
  ∀ m : ℕ, 6 ≤ m → m ≤ 306 → ∀ [NeZero (2*m)] (p : Fin (2*m) → ℝ²),
    Function.Injective p → IsCcwConvexPolygon p → p 0 = 0 →
    (∀ v, ∃ r : ℝ, 2 < ((Finset.univ.erase v).filter (fun j => dist (p v) (p j) = r)).card) →
    (E982C.genA (2*m) (m-1)).eval (E982C.asg p) = true →
    ∃ a b : Fin (2*m), a ≠ b ∧ (∀ i j, dist (p i) (p j) ≤ dist (p a) (p b)) ∧
      ∃ (w : ℝ²) (C : Finset (Fin (2*m))), inner ℝ w (p b - p a) = 0 ∧ C.Nonempty ∧
        (∀ j ∈ C, 0 < inner ℝ w (p j - p a)) ∧
        (C.image (fun j => dist (p a) (p j))).card +
          (C.image (fun j => dist (p b) (p j))).card ≤ C.card

def H2 : Prop :=
  ∀ m : ℕ, 306 < m → ∀ [NeZero (2*m)] (p : Fin (2*m) → ℝ²),
    Function.Injective p → IsCcwConvexPolygon p → p 0 = 0 →
    (∀ v, ∃ r : ℝ, 2 < ((Finset.univ.erase v).filter (fun j => dist (p v) (p j) = r)).card) →
    (E982C.genA (2*m) (m-1)).eval (E982C.asg p) = true →
    ∃ a b : Fin (2*m), a ≠ b ∧ (∀ i j, dist (p i) (p j) ≤ dist (p a) (p b)) ∧
      ∃ (w : ℝ²) (C : Finset (Fin (2*m))), inner ℝ w (p b - p a) = 0 ∧ C.Nonempty ∧
        (∀ j ∈ C, 0 < inner ℝ w (p j - p a)) ∧
        (C.image (fun j => dist (p a) (p j))).card +
          (C.image (fun j => dist (p b) (p j))).card ≤ C.card

theorem main : H1 → H2 → OMA.R_Erdos982_erdos_982_R1_H2_R2.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 306
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_Erdos982_erdos_982_R1_H2_R2_H2_R1
