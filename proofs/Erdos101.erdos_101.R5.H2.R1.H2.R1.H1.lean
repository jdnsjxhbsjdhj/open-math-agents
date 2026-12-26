import OMAReductions.R_Erdos101_erdos_101_R5_H2_R1_H2_R1

-- Step Erdos101.erdos_101.R5.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R5.H2.R1.H2.R1
-- Credit: @futurum-dev

/-! Pigeonhole over the four open quadrants: every point of W has nonzero coordinates, so W is covered by the four
sets W(s0, s1) = {u in W : 0 < s0 u_0 and 0 < s1 u_1} with s0, s1 in {1, -1}, and one of them has at least
|W| / 4 >= (c / 4) |U| points. -/

open EuclideanGeometry in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1.H1 := by
  intro c hc U W hWU hnz hcard
  let Wf : ℝ → ℝ → Finset ℝ² := fun a b => W.filter (fun u => 0 < a * u 0 ∧ 0 < b * u 1)
  have hcov : W ⊆ Wf 1 1 ∪ (Wf 1 (-1) ∪ (Wf (-1) 1 ∪ Wf (-1) (-1))) := by
    intro u hu
    obtain ⟨h0, h1⟩ := hnz u hu
    simp only [Wf, Finset.mem_union, Finset.mem_filter]
    rcases lt_or_gt_of_ne h0 with a | a <;> rcases lt_or_gt_of_ne h1 with b | b <;> aesop
  have hle : W.card ≤ (Wf 1 1).card + ((Wf 1 (-1)).card + ((Wf (-1) 1).card + (Wf (-1) (-1)).card)) :=
    (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _))
  by_contra h
  have small : ∀ a b : ℝ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
      ((Wf a b).card : ℝ) < c / 4 * U.card := by
    intro a b ha hb
    exact lt_of_not_ge fun hab => h ⟨a, b, ha, hb, Wf a b, Finset.filter_subset _ _, hab,
      fun u hu => (Finset.mem_filter.mp hu).2⟩
  have hp : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hm : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have hle' := Nat.cast_le (α := ℝ) |>.mpr hle
  push_cast at hle'
  linarith [small 1 1 hp hp, small 1 (-1) hp hm, small (-1) 1 hm hp, small (-1) (-1) hm hm]
