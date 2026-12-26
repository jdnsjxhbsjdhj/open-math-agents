import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_bounds_R1

namespace OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_bounds_R1_H2_R2

open Erdos1162

/-- The nilpotent enumeration estimate of Roney-Dougal and Tracey, Theorem 3,
with the change of logarithm base absorbed into the constant. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 1 ≤ n →
    (Nat.card {G : Subgroup (Equiv.Perm (Fin n)) // Group.IsNilpotent G} : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ)^2 / 16 + c * n * Real.log n)

/-- Transfer of a nondecreasing error envelope from nilpotent groups to all groups.
This specializes Proposition 8.7 at ε = 1/16 with unrestricted group property.
Counting in the full symmetric group dominates counting inside each block product. -/
def H2 : Prop :=
  ∃ k : ℝ, ∀ g : ℕ → ℝ, Monotone g →
    (∀ m : ℕ, 1 ≤ m →
      (Nat.card {G : Subgroup (Equiv.Perm (Fin m)) // Group.IsNilpotent G} : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ)^2 / 16 + g m)) →
    ∀ n : ℕ, 1 < n →
      (f n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ)^2 / 16 + g n + k * (n : ℝ)^((3 : ℝ)/2))

theorem main : H1 → H2 →
    OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_bounds_R1.H2 := by
  rintro ⟨c, hc, hnil⟩ ⟨k, htransfer⟩
  let g : ℕ → ℝ := fun n => 2 * c * (n : ℝ)^((3 : ℝ)/2)
  have hg : Monotone g := by
    intro m n h
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num))
      (by positivity)
  have hbound : ∀ m : ℕ, 1 ≤ m →
      (Nat.card {G : Subgroup (Equiv.Perm (Fin m)) // Group.IsNilpotent G} : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ)^2 / 16 + g m) := by
    intro m hm
    refine (hnil m hm).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    refine add_le_add_right ?_ _
    calc
      c * m * Real.log m ≤ c * m * ((m : ℝ)^((1 : ℝ)/2) / (1/2)) :=
        mul_le_mul_of_nonneg_left (Real.log_le_rpow_div (by positivity) (by norm_num))
          (by positivity)
      _ = g m := by
        unfold g
        rw [show (3 : ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add (by positivity : (0 : ℝ) < m),
          Real.rpow_one]
        ring
  refine ⟨2 * c + k, fun n hn => (htransfer g hg hbound n hn).trans ?_⟩
  unfold g
  rw [add_mul (2 * c) k, add_assoc]

end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_bounds_R1_H2_R2
