import OMAReductions.R_Erdos1029_erdos_1029_R2_H2_R2

namespace OMA.R_Erdos1029_erdos_1029_R2_H2_R2_H2_R1

open Finset SimpleGraph
open scoped Classical

/-- A finite alteration problem. Given any feasible order n at level k, find
a larger colouring whose order minus its monochromatic clique count reaches
the indicated threshold. No compatibility with the old colouring is required. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k n : ℕ, K ≤ k →
    (∃ F : SimpleGraph (Fin n), F.CliqueFree k ∧ Fᶜ.CliqueFree k) →
    ∃ (M B : ℕ) (G : SimpleGraph (Fin M)),
      ((univ.powersetCard (k + 1)).filter (fun s : Finset (Fin M) =>
        G.IsClique (s : Set (Fin M)) ∨ Gᶜ.IsClique (s : Set (Fin M)))).card ≤ B ∧
      ((k : ℝ) + 2) / (k + 1) * Real.sqrt 2 * (n + 1) ≤ ((M - B : ℕ) : ℝ) + 1

/-- Shifting the linear prefactor by one costs a telescoping log error. -/
def H2 : Prop :=
  ∀ x : ℝ, 0 < x →
    (x + 1) / x * Real.exp (-(1 / x - 1 / (x + 1))) ≤ (x + 2) / (x + 1)

lemma shift_bound : H2 := by
  intro x hx
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  field_simp
  nlinarith

lemma feasible_pred (k : ℕ) (hk : 1 ≤ k) :
    ∃ F : SimpleGraph (Fin (diagonalRamsey k - 1)), F.CliqueFree k ∧ Fᶜ.CliqueFree k := by
  by_cases h : diagonalRamsey k = 0
  · rw [h]
    have hf : ∀ F : SimpleGraph (Fin (0 - 1)), F.CliqueFree k := by
      intro F
      apply SimpleGraph.cliqueFree_of_card_lt
      simpa using (show 0 < k from hk)
    exact ⟨⊥, hf _, hf _⟩
  by_contra! hn
  have heq : diagonalRamsey k = sInf {m | ∀ G : SimpleGraph (Fin m),
      ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k)} := by
    simp only [diagonalRamsey, classicalRamsey, graphRamsey,
      not_and_or, not_cliqueFree_iff_top_isContained]
  have hl : diagonalRamsey k ≤ diagonalRamsey k - 1 := by
    conv => lhs; rw [heq]
    apply Nat.sInf_le
    exact fun G hg => hn G hg.1 hg.2
  omega

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R2_H2_R2.H2 := by
  rintro ⟨K, h⟩ hs
  let L := K + 1
  let f : ℕ → ℝ := fun j => 1 / (j : ℝ)
  refine ⟨fun j => f j - f (j + 1), L, f L, by unfold L; omega, ?_, ?_, ?_⟩
  · intro j hj
    have hj' : 0 < j := by unfold L at hj; omega
    apply sub_nonneg.mpr
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_succ j)
  · intro m hm
    have he := sum_Ico_sub f hm
    rw [sum_sub_distrib] at he ⊢
    rw [← neg_sub, he, neg_sub]
    exact sub_le_self _ (by unfold f; positivity)
  · intro k hk
    have hk' : 1 ≤ k := by unfold L at hk; omega
    obtain ⟨M, B, G, hb, ht⟩ := h k _ (by unfold L at hk; omega) (feasible_pred k hk')
    have hr := OMA.R_Erdos1029_erdos_1029_R2.lt_diagonalRamsey_of_cliqueFree
      (OMA.R_Erdos1029_erdos_1029_R2.exists_cliqueFree_of_bad_cliques
        (Nat.succ_pos k) G hb)
    have hn : (diagonalRamsey k : ℝ) ≤ ((diagonalRamsey k - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show diagonalRamsey k ≤ diagonalRamsey k - 1 + 1 by omega)
    apply le_trans _ (ht.trans (by exact_mod_cast Nat.succ_le_of_lt hr))
    unfold f
    push_cast
    rw [mul_right_comm _ (Real.sqrt 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hs k (by exact_mod_cast hk'))
      (by positivity)) hn (by positivity) (by positivity)

end OMA.R_Erdos1029_erdos_1029_R2_H2_R2_H2_R1
