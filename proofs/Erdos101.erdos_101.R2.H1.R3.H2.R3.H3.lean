import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3
import Mathlib

-- Credit: @DPS0340

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3.H3 := by
  intro η₀ hη₀ S T₀ hS1 hED hT₀
  have hsum : ∑ y : S, ((T₀.filter (fun e => e.2.1 = y)).card : ℝ) = (T₀.card : ℝ) := by
    exact_mod_cast (by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      simp)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : S, η₀ * S.card ≤ (T₀.filter (fun e => e.2.1 = y₀)).card := by
    by_contra! hlt
    have hsum_lt := Finset.sum_lt_sum_of_nonempty
      ⟨⟨(Finset.card_pos.mp (by omega : 0 < S.card)).choose,
        (Finset.card_pos.mp (by omega : 0 < S.card)).choose_spec⟩, Finset.mem_univ _⟩
      (fun y _ => hlt y)
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hsum_lt
    nlinarith
  refine ⟨y₀, hy₀, Finset.card_image_of_injOn ?_⟩
  intro e1 he1 e2 he2 heq
  obtain ⟨h1T, hy1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he1)
  obtain ⟨h2T, hy2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he2)
  rcases e1 with ⟨x1, y1, z1⟩
  rcases e2 with ⟨x2, y2, z2⟩
  dsimp only at heq hy1 hy2
  subst heq hy1 hy2
  obtain rfl := hED.inj₂ h1T h2T
  rfl
