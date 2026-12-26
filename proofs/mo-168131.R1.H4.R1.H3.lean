import OMAReductions.R_mo_168131_R1_H4_R1

/-!
The trace is the alternating sum of the listed eigenvalues. Apply the
polynomial coefficient formula and bound the sum by stripping its first term.
-/

-- Credit: @dzako (original proof)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/337308
-- Credit: @gaogentleman-beep (shortening)
open Finset Polynomial

private theorem altTrace (l : ℕ) (s : ℕ → ℝ)
    (hp : ∀ i < l, 0 ≤ s i) (hm : Antitone s) (h0 : 0 ≤ s 0) :
    0 ≤ ∑ i ∈ range l, (-1 : ℝ)^i * s i ∧
    (∑ i ∈ range l, (-1 : ℝ)^i * s i) ≤ s 0 := by
  induction l generalizing s with
  | zero => simp [h0]
  | succ l ih =>
    cases l with
    | zero => simp [h0]
    | succ l =>
      have t := ih (fun i => s (i+1)) (fun i hi => hp _ (by omega))
        (fun i j h => hm (Nat.add_le_add_right h 1)) (hp 1 (by omega))
      change 0 ≤ ∑ i ∈ range (l+1), (-1 : ℝ)^i * s (i+1) ∧
          (∑ i ∈ range (l+1), (-1 : ℝ)^i * s (i+1)) ≤ s 1 at t
      have z : (∑ i ∈ range (l+1+1), (-1 : ℝ)^i * s i) =
          s 0 - (∑ i ∈ range (l+1), (-1 : ℝ)^i * s (i+1)) := by
        rw [sum_range_succ',sub_eq_add_neg, ← sum_neg_distrib,add_comm]
        simp [pow_succ]
      rw [z]
      exact ⟨sub_nonneg.mpr (t.2.trans (hm (by decide))),sub_le_self _ t.1⟩

theorem OMA.solution : OMA.R_mo_168131_R1_H4_R1.H3 := by
  intro l M s hp ho hm he
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff,he,prod_X_sub_C_nextCoeff (fun i => (-1 : ℝ)^i * s i),neg_neg]
  by_cases h : l = 0
  · simp [h]
  obtain ⟨lo,hi⟩ := altTrace l s hp hm (hp 0 (by omega))
  exact ⟨lo,hi.trans ho⟩
