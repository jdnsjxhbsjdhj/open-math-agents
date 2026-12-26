import OMAReductions.R_mo_407006_R1

/-!
Split tail 2 ≤ n at n = 302.
-/

namespace OMA.R_mo_407006_R1_H2_R1

open OMA.S_mo_407006 (Disk IsRMap)

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 302 → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ f : Disk n → EuclideanSpace ℝ (Fin n), IsRMap δ f →
      ∃ H : unitInterval × Disk n → EuclideanSpace ℝ (Fin n),
        Continuous H ∧ (∀ x, H (0, x) = f x) ∧
        (∀ t : unitInterval, IsRMap ε (fun x => H (t, x))) ∧
        Function.Injective (fun x => H (1, x))

/-- The sign cannot change along the segment from an ordered pair to the
pair of endpoints: the separation is an affine function on this segment. -/

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ f : Disk n → EuclideanSpace ℝ (Fin n), IsRMap δ f →
      ∃ H : unitInterval × Disk n → EuclideanSpace ℝ (Fin n),
        Continuous H ∧ (∀ x, H (0, x) = f x) ∧
        (∀ t : unitInterval, IsRMap ε (fun x => H (t, x))) ∧
        Function.Injective (fun x => H (1, x))

/-- The sign cannot change along the segment from an ordered pair to the
pair of endpoints: the separation is an affine function on this segment. -/

theorem main : H1 → H2 → OMA.R_mo_407006_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mo_407006_R1_H2_R1
