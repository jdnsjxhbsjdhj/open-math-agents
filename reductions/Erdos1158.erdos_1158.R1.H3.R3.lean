import OMAReductions.R_Erdos1158_erdos_1158_R1

namespace OMA.R_Erdos1158_erdos_1158_R1_H3_R3

open Filter
open scoped Classical

/-- The construction problem in first moments. Samples may repeat and may contain
forbidden copies. The factor two leaves room for alteration. -/
def H1 : Prop :=
  ∀ t r : ℕ, 2 ≤ t → 2 ≤ r → (3 ≤ t ∨ 4 ≤ r) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ m : ℕ, 0 < m ∧ ∃ G : Fin m → Finset (Finset (Fin n)),
        (∀ i, (G i).IsUniform t) ∧
        2 * (m : ℝ) * (n : ℝ) ^ ((t : ℝ) - (r : ℝ) ^ (1 - (t : ℝ)) - ε) ≤
          ∑ i, ((G i).card : ℝ) ∧
        2 * (∑ i, ((Finset.univ.filter fun f : Fin t × Fin r ↪ Fin n =>
            ∀ a : Fin t → Fin r, (Finset.univ.image fun j => f (j, a j)) ∈ G i).card : ℝ)) ≤ ∑ i, ((G i).card : ℝ)

/-- Finite alteration lemma. Delete the all-zero transversal of each embedding.
The image of this choice has cardinality at most the number of embeddings. -/
def H2 : Prop :=
  ∀ n t r : ℕ, 0 < r → ∀ G : Finset (Finset (Fin n)), G.IsUniform t →
    ∃ F ⊆ G, ¬ F.ContainsCompletePartiteHypergraph t r ∧
      G.card ≤ F.card + (Finset.univ.filter fun f : Fin t × Fin r ↪ Fin n =>
        ∀ a : Fin t → Fin r, (Finset.univ.image fun j => f (j, a j)) ∈ G).card

lemma lowerBound (n t : ℕ) (P : Finset (Finset (Fin n)) → Prop)
    (F : Finset (Finset (Fin n))) (hu : F.IsUniform t) (hf : P F) :
    F.card ≤ Hypergraph.extremalNumber n t P := by
  unfold Hypergraph.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun e he => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hu e he⟩, hf⟩

theorem main : H1 → H2 → OMA.R_Erdos1158_erdos_1158_R1.H3 := by
  intro h1 h2 t r ht hr htr ε hε
  filter_upwards [h1 t r ht hr htr ε hε] with n hn
  obtain ⟨m, hm, G, hu, he, hc⟩ := hn
  let E := Hypergraph.partiteExtremalNumber n t r
  have bound (i : Fin m) : ((G i).card : ℝ) ≤ (E : ℝ) +
      (Finset.univ.filter fun f : Fin t × Fin r ↪ Fin n =>
        ∀ a : Fin t → Fin r, (Finset.univ.image fun j => f (j, a j)) ∈ G i).card := by
    obtain ⟨F, hF, hf, hcard⟩ := h2 n t r (by omega) (G i) (hu i)
    have hle : F.card ≤ E := by
      exact lowerBound n t (fun H => ¬ H.ContainsCompletePartiteHypergraph t r)
        F (fun e he => hu i e (hF he)) hf
    exact_mod_cast hcard.trans (Nat.add_le_add_right hle _)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hs
  change _ ≤ (E : ℝ)
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < m by exact_mod_cast hm)
  linarith

end OMA.R_Erdos1158_erdos_1158_R1_H3_R3
