import OMAReductions.R_Erdos23_erdos_23_R3

namespace OMA.R_Erdos23_erdos_23_R3_H1_R1

open SimpleGraph Finset OMA.R_Erdos23_erdos_23_R3
open scoped Classical

/-- Total ordered loss of the neighborhood cuts. Each edge incident to
a neighbor crosses the cut since neighborhoods are independent. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    (∑ x, ∑ u, ∑ v, if G.Adj u v ∧ decide (G.Adj x u) = decide (G.Adj x v)
      then 1 else 0) + 2 * (∑ u, G.degree u ^ 2) =
      Fintype.card V * (2 * G.edgeFinset.card)

/-- Remaining low-variance graphs. A vertex receives two labels, one
chosen by each outcome of a private fair coin. The objective is four
times the expected ordered loss. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ B : ℕ, ∀ m : ℕ, B ≤ m →
    ∀ (V : Type) [Fintype V], Fintype.card V = 5 * m →
    ∀ (G : SimpleGraph V), Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G →
      2 * m ^ 2 < G.edgeFinset.card → G.edgeFinset.card < 5 * m ^ 2 →
      (20000 * G.edgeFinset.card ≤ 2486 * (5 * m) ^ 2 ∨
        3197 * (5 * m) ^ 2 ≤ 20000 * G.edgeFinset.card) →
      (∑ u, G.degree u ^ 2) + 5 * m * m ^ 2 < 5 * m * G.edgeFinset.card →
      ∃ p : V × Bool → Bool, k * (∑ u : V × Bool, ∑ v : V × Bool,
        if G.Adj u.1 v.1 ∧ p u = p v then 1 else 0) ≤ 8 * (k + 1) * m ^ 2

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_R3.H1 := by
  intro hN hR k hk
  obtain ⟨B, hB⟩ := hR k hk
  refine ⟨B + 1, ?_⟩
  intro m hm V inst hv G hg ht
  let e := G.edgeFinset.card
  let S := ∑ u, G.degree u ^ 2
  by_cases high : 5 * m * e ≤ S + 5 * m * m ^ 2
  · let L (x : V) : ℕ := ∑ u, ∑ v, if G.Adj u v ∧
        decide (G.Adj x u) = decide (G.Adj x v) then 1 else 0
    have idn : (∑ x, L x) + 2 * S = 5 * m * (2 * e) := by
      rw [← hv]
      exact hN V G hg.1
    haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x, _, hx⟩ := exists_min_image univ L univ_nonempty
    have low : 5 * m * L x ≤ ∑ y, L y := by
      simpa [hv] using (sum_le_sum hx : (∑ _y : V, L x) ≤ ∑ y, L y)
    have bound : L x ≤ 2 * m ^ 2 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 5 * m by omega)
      nlinarith only [low, idn, high]
    refine ⟨fun v => decide (G.Adj x v), ?_⟩
    change k * L x ≤ _
    nlinarith only [Nat.mul_le_mul_left k bound, Nat.zero_le (m ^ 2)]
  have small : e < 5 * m ^ 2 := by
    have cs : (2 * e) ^ 2 ≤ 5 * m * S := by
      simpa only [card_univ, hv, Nat.cast_id, G.sum_degrees_eq_twice_card_edges] using
        (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun u => G.degree u))
    by_contra! he
    have b := Nat.mul_lt_mul_of_pos_left (lt_of_not_ge high) (show 0 < 5 * m by omega)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le he
    rw [hd] at cs b
    nlinarith only [cs, b, Nat.zero_le (m ^ 2 * d), Nat.zero_le (d ^ 2)]
  have cert : ∃ p : V × Bool → Bool, k * (∑ u : V × Bool, ∑ v : V × Bool,
      if G.Adj u.1 v.1 ∧ p u = p v then 1 else 0) ≤ 8 * (k + 1) * m ^ 2 := by
    by_cases sparse : e ≤ 2 * m ^ 2
    · refine ⟨Prod.snd, ?_⟩
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true,
        Bool.true_eq_false, and_false, and_true, if_false, add_zero, zero_add, sum_add_distrib, sum_const_zero, edge_sum]
      change k * (2 * e + 2 * e) ≤ _
      nlinarith only [Nat.mul_le_mul_left k sparse, Nat.zero_le (m ^ 2)]
    exact hB m (by omega) V hv G hg (lt_of_not_ge sparse) small ht (lt_of_not_ge high)
  obtain ⟨p, hp⟩ := cert
  obtain ⟨c, hc⟩ := round_cut G p
  refine ⟨c, ?_⟩
  rw [Fintype.card_bool] at hc
  nlinarith only [Nat.mul_le_mul_left k hc, hp]

end OMA.R_Erdos23_erdos_23_R3_H1_R1
