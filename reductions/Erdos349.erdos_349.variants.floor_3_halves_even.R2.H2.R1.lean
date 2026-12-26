import OMAReductions.R_Erdos349_erdos_349_variants_floor_3_halves_even_R2

namespace OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R2_H2_R1

/-- The exact carry identity obtained by splitting both reals into integer and
fractional parts in the relation 2y = 3x. -/
def H1 : Prop :=
  ∀ x y : ℝ, 2 * y = 3 * x →
    ((2 * ⌊y⌋ - 3 * ⌊x⌋ : ℤ) : ℝ) = 3 * Int.fract x - 2 * Int.fract y

/-- Joint recurrence in a triangle near the origin. This sufficient condition
asks only about fractional parts and imposes no parity condition. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ m : ℕ, N < m ∧
    Int.fract ((3 / 2 : ℝ) ^ m) + Int.fract ((3 / 2 : ℝ) ^ (m + 1)) < 1 / 3

theorem main : H1 → H2 → OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R2.H2 := by
  intro carry recurrence n _
  obtain ⟨m, hm, hsmall⟩ := recurrence n
  refine ⟨m, ?_, hm⟩
  let x : ℝ := (3 / 2 : ℝ) ^ m
  let y : ℝ := (3 / 2 : ℝ) ^ (m + 1)
  change Int.fract x + Int.fract y < 1 / 3 at hsmall
  have h := carry x y (by unfold y x; rw [pow_succ]; ring)
  have hx := Int.fract_nonneg x
  have hy := Int.fract_nonneg y
  -- The integral carry lies strictly between -1 and 1, so it vanishes.
  let d : ℤ := 2 * ⌊y⌋ - 3 * ⌊x⌋
  have hlo : (-1 : ℝ) < (d : ℝ) := by unfold d; rw [h]; linarith
  have hhi : (d : ℝ) < 1 := by unfold d; rw [h]; linarith
  have hl : -1 < d := by exact_mod_cast hlo
  have hu : d < 1 := by exact_mod_cast hhi
  change Even ⌊x⌋
  refine ⟨⌊y⌋ - ⌊x⌋, ?_⟩
  unfold d at hl hu
  omega

end OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R2_H2_R1
