import OMAReductions.R_mo_496032_R1
import Mathlib

-- Credit: @bigdegenenergy
open scoped Manifold ContDiff
open OMA.S_mo_496032 OMA.R_mo_496032_R1 Set

theorem OMA.solution : OMA.R_mo_496032_R1.H3 := by
  dsimp only [H3]
  intro S _ _ f g h hfg hgh
  obtain ⟨A, hA, rfl, hAg, hAe⟩ := hfg
  obtain ⟨B, hB, hBg, rfl, hBe⟩ := hgh
  let a (t : ℝ) := Real.smoothTransition (3 * t)
  let b (t : ℝ) := Real.smoothTransition (3 * t - 2)
  have ha (t : ℝ) : a t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hb (t : ℝ) : b t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have sa : ContDiff ℝ (⊤ : ℕ∞) a := Real.smoothTransition.contDiff.comp
    (contDiff_const.mul contDiff_id)
  have sb : ContDiff ℝ (⊤ : ℕ∞) b := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have smoothTime (c : ℝ → ℝ) (sc : ContDiff ℝ (⊤ : ℕ∞) c) :
      ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) ∞
        (fun p : ℝ × S => (c p.1, p.2)) :=
    (sc.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have sA : SmoothFamily (fun t => A (a t)) :=
    (hA.comp_contMDiff (smoothTime a sa) (fun p => ⟨ha p.1, mem_univ _⟩)).contMDiffOn
  have sB : SmoothFamily (fun t => B (b t)) :=
    (hB.comp_contMDiff (smoothTime b sb) (fun p => ⟨hb p.1, mem_univ _⟩)).contMDiffOn
  have sg : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) (𝓘(ℝ, E3)) ∞
      (fun p : ℝ × S => g p.2) := by
    rw [← hAg]
    exact ((hAe 1 (by simp)).1.1).comp contMDiff_snd
  let L (t : ℝ) (x : S) := A (a t) x + B (b t) x - g x
  have left (t : ℝ) (ht : t ≤ 2 / 3) : L t = A (a t) := by
    have ht' : b t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    funext x
    simp [L, ht', hBg]
  have right (t : ℝ) (ht : 1 / 3 ≤ t) : L t = B (b t) := by
    have ht' : a t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    funext x
    simp [L, ht', hAg]
  refine ⟨L, (sA.add sB).sub sg.contMDiffOn, ?_, ?_, ?_⟩
  · rw [left 0 (by norm_num)]
    simp [a]
  · rw [right 1 (by norm_num)]
    norm_num [b]
  · intro t _
    by_cases ht : t ≤ 2 / 3
    · rw [left t ht]
      exact hAe _ (ha t)
    · rw [right t (by linarith)]
      exact hBe _ (hb t)
