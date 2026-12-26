import OMAReductions.R_Erdos101_erdos_101_R54
/- References:
Open Math Agents, lineMap_coord and point_ne_coords in Erdos101.erdos_101.R40.H1, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos101.erdos_101.R40.H1.lean
-/

open EuclideanGeometry AffineSubspace

namespace Erdos101R54

lemma lineMap_coord (p q : ℝ²) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q t) i = p i + t * (q i - p i) := by
  simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, add_comm]

lemma point_ne_coords {p q : ℝ²} (h : p ≠ q) :
    q 0 - p 0 ≠ 0 ∨ q 1 - p 1 ≠ 0 := by
  by_contra! hn
  apply h
  ext i
  fin_cases i
  · exact (sub_eq_zero.mp hn.1).symm
  · exact (sub_eq_zero.mp hn.2).symm

end Erdos101R54

open Erdos101R54

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R54.H1 := by
  intro S B hB L hL p₀ p₁ p₂ p₃ r₁ r₂ hp hr hp₀ hp₃ hp₁ hp₂ g
  have hg : g ∈ L := by
    apply affineSpan_pair_le_of_mem_of_mem hp₀ hp₃
    exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨_, rfl⟩
  have hc (i : Fin 2) : 4 * g i = p₀ i + p₁ i + p₂ i + p₃ i := by
    simp only [g, hp₁, hp₂, lineMap_coord]
    ring
  let d (p q : ℝ²) := (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2
  let v := d p₀ g + d p₁ g + d p₂ g + d p₃ g
  let c := 2 + (r₁ + r₂ - 1) ^ 2 + 2 * (r₁ - r₂) ^ 2
  have hv : 4 * v = c * d p₃ p₀ := by
    simp only [v, c, d, g, hp₁, hp₂, lineMap_coord]
    ring
  have hd : 0 < d p₃ p₀ := by
    dsimp only [d]
    rcases point_ne_coords hp with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  have he : 2 < c := by
    dsimp only [c]
    linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hr.ne), sq_nonneg (r₁ + r₂ - 1)]
  have hf := mul_lt_mul_of_pos_right he hd
  rw [← hv] at hf
  refine ⟨hg, hc 0, hc 1, hv, ?_⟩
  intro Q
  let t := d Q p₀ + d Q p₁ + d Q p₂ + d Q p₃
  have ht : t = 4 * d Q g + v := by
    dsimp only [t, d, v]
    linear_combination 2 * (Q 0 - g 0) * hc 0 + 2 * (Q 1 - g 1) * hc 1
  refine ⟨ht, ?_⟩
  change d p₃ p₀ + 8 * d Q g < 2 * t
  linarith only [hf, ht]
