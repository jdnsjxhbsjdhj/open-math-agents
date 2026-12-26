import OMAReductions.R_Erdos147_erdos_147_variants_janzer_conjecture_R1

/-! Reduction of the odd-degree embedding problem to almost regular hosts. -/

namespace OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R1_H3_R1

open SimpleGraph Finset
open scoped Classical

/-- Erdős–Simonovits regularization at a fixed power density.
The constants are independent of the density coefficient A. -/
def H1 : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 → ∃ K c : ℝ, 1 ≤ K ∧ 0 < c ∧
    ∀ A : ℝ, 1 ≤ A → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.IsBipartite →
      A * (Fintype.card V : ℝ) ^ (a + 1) < G.edgeFinset.card →
      ∃ (W : Type) (_fw : Fintype W) (_nw : Nonempty W) (F : SimpleGraph W),
        F ⊑ G ∧ F.IsBipartite ∧ (∀ u v : W, (F.degree u : ℝ) ≤ K * F.degree v) ∧
        c * A * (Fintype.card W : ℝ) ^ (a + 1) ≤ F.edgeFinset.card

/-- The embedding problem restricted to almost regular bipartite hosts.
The witness may depend on the prescribed degree ratio. -/
def H2 : Prop :=
  ∀ (r : ℕ), 5 ≤ r → Odd r → ∀ ε : ℝ, 0 < ε →
    ε ≤ 2 / ((r : ℝ) * ((r : ℝ) + 1)) →
    ∀ K : ℝ, 1 ≤ K →
    ∃ (q : ℕ) (H : SimpleGraph (Fin q)) (D : ℝ), 0 < q ∧ H.IsRegularOfDegree r ∧ 0 ≤ D ∧
      ∀ (W : Type) [Fintype W] [Nonempty W] (F : SimpleGraph W),
        F.IsBipartite → (∀ u v : W, (F.degree u : ℝ) ≤ K * F.degree v) →
        (∀ v, D * (Fintype.card W : ℝ) ^ (1 - 2 / (r : ℝ) + ε) < F.degree v) → H ⊑ F

lemma handshake {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∑ v, (G.degree v : ℝ) = 2 * G.edgeFinset.card := by
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

theorem main : H1 → H2 → OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R1.H3 := by
  intro regularize embed r hr ho ε he hsmall
  have hr' : (5 : ℝ) ≤ r := by exact_mod_cast hr
  have hp : (0 : ℝ) < r := by linarith
  let a := 1 - 2 / (r : ℝ) + ε
  have ha : 0 < a := by
    have := (div_lt_one hp).2 (show (2 : ℝ) < r by linarith)
    unfold a
    linarith
  have ha' : a < 1 := by
    have h := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) hp
      (show (r : ℝ) < r * ((r : ℝ) + 1) by nlinarith)
    unfold a
    linarith
  obtain ⟨K, c, hk, hc, reg⟩ := regularize a ha ha'
  obtain ⟨q, H, D, hq, hd, hD, force⟩ := embed r hr ho ε he hsmall K hk
  let A := 1 + K * D / c
  have hk' : 0 < K := by linarith
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have gap : K * D < 2 * (c * A) := by
    have eq : c * A = c + K * D := by unfold A; field_simp
    nlinarith [mul_nonneg hk'.le hD]
  refine ⟨q, H, 2 * A, hq, hd, by linarith, ?_⟩
  intro V inst ne G hb hmin
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have dense : A * (Fintype.card V : ℝ) ^ (a + 1) < G.edgeFinset.card := by
    have hs := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun v _ => hmin v)
    rw [handshake, sum_const, card_univ, nsmul_eq_mul] at hs
    rw [Real.rpow_add hn, Real.rpow_one]
    unfold a
    linarith
  obtain ⟨W, fw, nw, F, sub, bip, bal, lower⟩ := reg A hA V G hb dense
  refine IsContained.trans (force W F bip bal ?_) sub
  intro v
  have hm : 0 < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos
  have upper := Finset.sum_le_sum (s := univ) (fun u _ => bal u v)
  rw [handshake, sum_const, card_univ, nsmul_eq_mul] at upper
  change D * (Fintype.card W : ℝ) ^ a < _
  apply lt_of_mul_lt_mul_left _ (mul_pos hm hk').le
  calc
    _ = K * D * (Fintype.card W : ℝ) ^ (a + 1) := by
      rw [Real.rpow_add hm a 1, Real.rpow_one]; ring
    _ < 2 * (c * A) * (Fintype.card W : ℝ) ^ (a + 1) :=
      mul_lt_mul_of_pos_right gap (by positivity)
    _ ≤ _ := by linarith

end OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R1_H3_R1
