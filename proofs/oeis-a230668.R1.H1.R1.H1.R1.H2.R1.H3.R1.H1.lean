import OMAReductions.R_oeis_a230668_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Step oeis-a230668.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a230668.R1.H1.R1.H1.R1.H2.R1.H3.R1
-- Credit: @mattdax
-- H1 := ∀ m : ℕ, 50040 ≤ m → m ≤ 51040 → m % 180 = 143 →     (∀ i < 5, ∀ po ∈ ([(7, 3), (9, 6), (11, 10), (13, 12), (17, 8), (19, 18), (23, 11),         (25, 20), (29, 28), (31, 5), (37, 36), (41, 20), (43, 14), (47, 23),         (49, 21), (53, 52), (59, 58), (61, 60), (67, 66), (71, 35), (73, 9),         (79, 39), (83, 82), (89, 11), (97, 48), (101, 100), (103, 51), (107, 106),         (109, 36), (113, 28), (121, 110), (125, 100), (127, 7)] : List (ℕ × ℕ)),       po.1 ∣ m + 2 * i → 2 ^ ((m + 2 * i - 1) % po.2) % po.1 = 1) →     ¬ ∀ i : ℕ, i < 5 → Good (m + 2 * i)

namespace FiveResidues

theorem cases_m (m : ℕ) (hl : 50040 ≤ m) (hu : m ≤ 51040) (hr : m % 180 = 143) :
    m = 50183 ∨ m = 50363 ∨ m = 50543 ∨ m = 50723 ∨ m = 50903 := by
  omega

end FiveResidues

theorem OMA.solution : OMA.R_oeis_a230668_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro m hl hu hr hf _
  rcases FiveResidues.cases_m m hl hu hr with rfl | rfl | rfl | rfl | rfl
  · have bad := hf 0 (by decide) (7, 3) (by decide +kernel) (by decide +kernel)
    exact (by decide +kernel : 2 ^ ((50183 + 2 * 0 - 1) % 3) % 7 ≠ 1) bad
  · have bad := hf 3 (by decide) (11, 10) (by decide +kernel) (by decide +kernel)
    exact (by decide +kernel : 2 ^ ((50363 + 2 * 3 - 1) % 10) % 11 ≠ 1) bad
  · have bad := hf 2 (by decide) (7, 3) (by decide +kernel) (by decide +kernel)
    exact (by decide +kernel : 2 ^ ((50543 + 2 * 2 - 1) % 3) % 7 ≠ 1) bad
  · have bad := hf 3 (by decide) (7, 3) (by decide +kernel) (by decide +kernel)
    exact (by decide +kernel : 2 ^ ((50723 + 2 * 3 - 1) % 3) % 7 ≠ 1) bad
  · have bad := hf 4 (by decide) (49, 21) (by decide +kernel) (by decide +kernel)
    exact (by decide +kernel : 2 ^ ((50903 + 2 * 4 - 1) % 21) % 49 ≠ 1) bad

