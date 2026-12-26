import OMAReductions.R_Erdos101_erdos_101_R58
import Mathlib

/-!
# Erdos101.erdos_101.R58.H1: Heron identity, its collinear degeneration, and Ptolemy on a line

Heron's identity is a polynomial identity. Points of a line `line[a, b]` are `lineMap a b x`, which
makes the degenerate Heron identity polynomial too. Distances along `lineMap p₀ p₃` are
`|r - s| * dist p₀ p₃`.
-/

namespace OMA.R58H1Proof

lemma lm (P Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap P Q t) i = P i + t * (Q i - P i) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

end OMA.R58H1Proof

open OMA.R58H1Proof in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R58.H1 := by
  refine ⟨fun A B C => by dsimp only; ring, ?_⟩
  intro S B hB L hL
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hB L hL
  constructor
  · intro X Y Z hX hY hZ
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hX hY hZ
    obtain ⟨x, rfl⟩ := hX
    obtain ⟨y, rfl⟩ := hY
    obtain ⟨z, rfl⟩ := hZ
    simp only [lm]
    ring
  · rintro p q s t x y _ _ hx hxy hy rfl rfl
    simp only [dist_left_lineMap, dist_lineMap_lineMap, dist_lineMap_right,
      Real.norm_eq_abs, Real.dist_eq]
    rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy), abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (sub_nonneg.mpr hy),
      abs_of_nonneg (sub_nonneg.mpr (hxy.trans hy))]
    constructor <;> ring
