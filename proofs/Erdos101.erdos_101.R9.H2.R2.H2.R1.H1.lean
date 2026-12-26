import OMAReductions.R_Erdos101_erdos_101_R9_H2_R2_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R9.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R9.H2.R2.H2.R1
-- Credit: @futurum-dev

/-! Double counting over ordered pairs of distinct points of V: each x in B is joined to at least
d (d - 1) >= (c n)^2 / 2 pairs, where d >= c n >= 2, so some pair (u, v) is joined to at least
c^3 n / 2 elements of B. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R1.H1 := by
  intro c hc
  refine ⟨c ^ 3 / 2, by positivity, ⌈2 / c⌉₊ + 2, ?_⟩
  intro α V B C hN hBV hB hdeg
  classical
  have hn2 : 2 ≤ V.card := by omega
  have hcn : (2 : ℝ) ≤ c * V.card := by
    have hle : 2 / c ≤ V.card := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2 / c⌉₊ ≤ V.card by omega))
    rw [div_le_iff₀ hc] at hle
    linarith
  have e := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := B) (t := V.offDiag)
    (fun x p => C x p.1 ∧ C x p.2)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at e
  have eR : ∑ x ∈ B, ((V.offDiag.filter (fun p => C x p.1 ∧ C x p.2)).card : ℝ)
      = ∑ p ∈ V.offDiag, ((B.filter (fun x => C x p.1 ∧ C x p.2)).card : ℝ) := by
    exact_mod_cast e
  have hx : ∀ x ∈ B, c ^ 2 * (V.card : ℝ) ^ 2 / 2
      ≤ ((V.offDiag.filter (fun p => C x p.1 ∧ C x p.2)).card : ℝ) := by
    intro x hx
    have hsub : (V.filter (C x)).offDiag ⊆ V.offDiag.filter (fun p => C x p.1 ∧ C x p.2) := by
      intro p hp
      rw [Finset.mem_offDiag] at hp
      obtain ⟨h1, h2, h3⟩ := hp
      rw [Finset.mem_filter] at h1 h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h1.1, h2.1, h3⟩, h1.2, h2.2⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.offDiag_card] at hcard
    have hd := hdeg x hx
    obtain ⟨d, hdd⟩ : ∃ d, d = (V.filter (C x)).card := ⟨_, rfl⟩
    rw [← hdd] at hcard hd
    have hdR : ((d * d - d : ℕ) : ℝ) = (d : ℝ) * d - d := by
      rw [Nat.cast_sub (Nat.le_mul_self d), Nat.cast_mul]
    have h4 : (d : ℝ) * d - d ≤ ((V.offDiag.filter (fun p => C x p.1 ∧ C x p.2)).card : ℝ) := by
      rw [← hdR]
      exact_mod_cast hcard
    have h5 : c * (V.card : ℝ) * (c * (V.card : ℝ)) ≤ (d : ℝ) * d :=
      mul_le_mul hd hd (by positivity) (by linarith)
    have h6 : (0 : ℝ) ≤ (d : ℝ) * ((d : ℝ) - 2) := mul_nonneg (by linarith) (by linarith)
    nlinarith [h4, h5, h6]
  have hsum : (B.card : ℝ) * (c ^ 2 * (V.card : ℝ) ^ 2 / 2)
      ≤ ∑ p ∈ V.offDiag, ((B.filter (fun x => C x p.1 ∧ C x p.2)).card : ℝ) := by
    have h := Finset.sum_le_sum hx
    rw [Finset.sum_const, nsmul_eq_mul, eR] at h
    exact h
  have hne : V.offDiag.Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.offDiag_card]
    have := Nat.mul_le_mul_right V.card hn2
    omega
  obtain ⟨p, hp, hpge⟩ := Finset.exists_le_of_sum_le (s := V.offDiag)
    (f := fun _ => c ^ 3 * (V.card : ℝ) / 2)
    (g := fun p => ((B.filter (fun x => C x p.1 ∧ C x p.2)).card : ℝ)) hne (by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card]
      have h1 : ((V.card * V.card - V.card : ℕ) : ℝ) ≤ (V.card : ℝ) ^ 2 := by
        calc ((V.card * V.card - V.card : ℕ) : ℝ) ≤ ((V.card * V.card : ℕ) : ℝ) := by
                exact_mod_cast (Nat.sub_le (V.card * V.card) V.card)
          _ = (V.card : ℝ) ^ 2 := by push_cast; ring
      calc ((V.card * V.card - V.card : ℕ) : ℝ) * (c ^ 3 * (V.card : ℝ) / 2)
          ≤ (V.card : ℝ) ^ 2 * (c ^ 3 * (V.card : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = c * (V.card : ℝ) * (c ^ 2 * (V.card : ℝ) ^ 2 / 2) := by ring
        _ ≤ (B.card : ℝ) * (c ^ 2 * (V.card : ℝ) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right hB (by positivity)
        _ ≤ _ := hsum)
  have hpge' : c ^ 3 * (V.card : ℝ) / 2 ≤ ((B.filter (fun x => C x p.1 ∧ C x p.2)).card : ℝ) := hpge
  rw [Finset.mem_offDiag] at hp
  obtain ⟨hu, hv, huv⟩ := hp
  refine ⟨p.1, hu, p.2, hv, huv, B.filter (fun x => C x p.1 ∧ C x p.2), Finset.filter_subset _ _,
    by linarith, fun x hx => (Finset.mem_filter.mp hx).2⟩
