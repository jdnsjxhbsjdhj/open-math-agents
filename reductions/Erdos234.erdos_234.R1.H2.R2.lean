import OMAReductions.R_Erdos234_erdos_234_R1

namespace OMA.R_Erdos234_erdos_234_R1_H2_R2

open Real
open scoped Classical NNReal

/-- Convergence against continuous piecewise linear cutoffs. -/
def H1 : Prop :=
  ∀ q : ℚ, 0 ≤ q → ∀ m : ℕ, 1 ≤ m →
    CauchySeq (fun N : ℕ => (∑ n ∈ Finset.range N,
      min 1 (max 0 (1 + (m : ℝ) * ((q : ℝ) - (primeGap n : ℝ) / log n)))) / (N : ℝ))

/-- Vanishing mass near the diagonal of the empirical product measure. -/
def H2 : Prop :=
  let x := fun n : ℕ => (primeGap n : ℝ) / log n
  ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 1 ≤ m ∧ ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    (((Finset.range N ×ˢ Finset.range N).filter
      (fun p => |x p.1 - x p.2| ≤ 2 / (m : ℝ))).card : ℝ) / (N : ℝ)^2 ≤ ε

/-- Finite concentration inequality obtained by squaring an interval count. -/
def H3 : Prop :=
  ∀ (x : ℕ → ℝ) (N : ℕ) (a b d : ℝ), a ≤ b → b - a ≤ d →
    ((((Finset.range N).filter (fun n => x n < b)).card : ℝ) / N -
     (((Finset.range N).filter (fun n => x n < a)).card : ℝ) / N)^2 ≤
    (((Finset.range N ×ˢ Finset.range N).filter
      (fun p => |x p.1 - x p.2| ≤ d)).card : ℝ) / (N : ℝ)^2

theorem main : H1 → H2 → H3 → OMA.R_Erdos234_erdos_234_R1.H2 := by
  intro h1 h2 h3
  let x := fun n : ℕ => (primeGap n : ℝ) / log n
  let F := fun (N : ℕ) (a : ℝ) =>
    (((Finset.range N).filter (fun n => x n < a)).card : ℝ) / N
  have small : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 1 ≤ m ∧ ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
      ∀ a b : ℝ, a ≤ b → b - a ≤ 2 / (m : ℝ) → F N b - F N a ≤ ε := by
    intro ε he
    obtain ⟨m, hm, B, hB⟩ := h2 (ε^2) (by positivity)
    refine ⟨m, hm, B, fun N hN a b hab hd => ?_⟩
    have hs : (F N b - F N a)^2 ≤ ε^2 :=
      (h3 x N a b _ hab hd).trans (hB N hN)
    nlinarith
  constructor
  · intro q hq k hk
    let e := 1 / (k : ℝ) / 2
    have he : 0 < e := by unfold e; positivity
    obtain ⟨m, hm, B, hB⟩ := small e he
    let r := fun n : ℕ => min 1 (max 0 (1 + (m : ℝ) * ((q : ℝ) - x n)))
    let S := fun N : ℕ => (∑ n ∈ Finset.range N, r n) / (N : ℝ)
    have hc : CauchySeq S := h1 q hq m hm
    obtain ⟨L, hL⟩ := Metric.cauchySeq_iff.mp hc e he
    have mp : 0 < (m : ℝ) := by positivity
    let b := (q : ℝ) + 1 / (m : ℝ)
    have bound : ∀ N : ℕ, B ≤ N → F N q ≤ S N ∧ S N ≤ F N q + e := by
      intro N hN
      have gap := hB N hN q b (by unfold b; simp [mp.le])
        (by unfold b; rw [add_sub_cancel_left]; gcongr; norm_num)
      constructor
      · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
        rw [← Finset.sum_boole]
        apply Finset.sum_le_sum
        intro n _
        split
        · next hn =>
            exact le_min le_rfl (le_max_of_le_right (le_add_of_nonneg_right
              (mul_nonneg mp.le (sub_nonneg.mpr hn.le))))
        · exact le_min zero_le_one (le_max_left _ _)
      · apply le_trans (b := F N b) _ (by linarith)
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
        rw [← Finset.sum_boole]
        apply Finset.sum_le_sum
        intro n _
        split
        · exact min_le_left _ _
        · next hn =>
            have hh : 1 / (m : ℝ) ≤ x n - q := by unfold b at hn; linarith
            have ht := (div_le_iff₀ mp).mp hh
            exact min_le_of_right_le (max_le le_rfl (by nlinarith))
    refine ⟨max B L, fun M hM N hN => ?_⟩
    have hh := hL M (le_of_max_le_right hM) N (le_of_max_le_right hN)
    rw [Real.dist_eq, abs_lt] at hh
    have u := bound M (le_of_max_le_left hM)
    have v := bound N (le_of_max_le_left hN)
    change |F M q - F N q| ≤ 1 / (k : ℝ)
    unfold e at *
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro c k hk
    obtain ⟨m, hm, B, hB⟩ := small (1 / (k : ℝ)) (by positivity)
    refine ⟨m, hm, B, fun N hN => hB N hN _ _ ?_ ?_⟩
    · exact max_le (by positivity) (by linarith [show 0 < 1 / (m : ℝ) by positivity])
    · have hd : 2 / (m : ℝ) = 1 / (m : ℝ) + 1 / (m : ℝ) := by ring
      linarith [le_max_right (0 : ℝ) ((c : ℝ) - 1 / (m : ℝ))]

end OMA.R_Erdos234_erdos_234_R1_H2_R2
