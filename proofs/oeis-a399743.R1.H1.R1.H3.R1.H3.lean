import OMAReductions.R_oeis_a399743_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_oeis_a399743_R1_H1_R1_H3_R1.H3 :=
  by
  intro m hm
  let T (u : ℕ → ℤ) (c : ℤ) k := (∑ r ∈ Finset.Ico k m, (-1) ^ (r - k) * u r) + (-1) ^ (m - k) * (2 * c)
  have G : ∀ u c k, k < m → T u c k + T u c (k + 1) = u k := by
    intro u c k hk
    have : ∀ r ∈ Finset.Ico (k + 1) m, (-1) ^ (r - k) * u r = -((-1) ^ (r - (k + 1)) * u r) :=
      fun r hr => by rw [show r - k = r - (k + 1) + 1 by simp at hr; omega, pow_succ]; ring
    simp only [T]
    rw [Finset.sum_eq_sum_Ico_succ_bot hk, Finset.sum_congr rfl this, Finset.sum_neg_distrib, Nat.sub_self,
      show m - k = m - (k + 1) + 1 by omega, pow_succ]
    ring
  constructor
  · intro u c₀ e
    constructor
    simp [e]
    rw [show e (m / 3 + 1) = T u c₀ (m / 3 + 1) from if_pos (by omega)]
    obtain ⟨h0, h1⟩ : 0 < m / 3 + 1 ∧ m / 3 + 1 ≤ m := by omega
    generalize m / 3 + 1 = c at h0 h1 ⊢
    induction h1 using Nat.decreasingInduction with
    | self =>
      simp [e, T]
      rw [Nat.choose_eq_choose_pred_add (by omega : 0 < 2 * m) h0,
        Nat.choose_symm_of_eq_add (show 2 * m - 1 = m + (m - 1) by omega)]
      push_cast
      ring
    | of_succ c hc ih =>
      rw [Finset.sum_eq_sum_Ico_succ_bot (show c < m + 1 by omega), ih (by omega),
        Finset.sum_eq_sum_Ico_succ_bot hc, Nat.add_sub_cancel,
        Nat.choose_eq_choose_pred_add (by omega : 0 < 2 * m) h0, ← G u c₀ c hc,
        show e c = T u c₀ c from if_pos hc]
      push_cast
      ring
  · intro e₀ c₀ u k hk
    have : ∀ k ≤ m, T u c₀ k = if k = m then 2 * e₀ m else e₀ k := by
      intro k hk
      induction hk using Nat.decreasingInduction with
      | self => simp [T, c₀]
      | of_succ k hk ih =>
        rw [if_neg hk.ne, eq_sub_of_add_eq (G u c₀ k hk), ih]
        simp [u]
    split_ifs with h h'
    · exact (this k hk).trans (if_neg h.ne)
    · simp [c₀, h']
    · omega
