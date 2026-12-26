import OMAReductions.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R1

namespace OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R1_H2_R1

open Filter SimpleGraph

/-- A sparse benchmark, obtainable by taking l edges of a balanced complete
bipartite graph and applying the complete bipartite extremal bound. -/
def H1 : Prop :=
  ∀ k l : ℕ, 5 ≤ k → k < l → l + 1 ≤ k ^ 2 / 4 →
    ∃ F : SimpleGraph (Fin k), F.edgeSet.ncard = l ∧
      ∀ᶠ n : ℕ in atTop, 5 * extremalNumber n F < n ^ 2

/-- The balanced bipartite host avoids every non-bipartite forbidden graph. -/
def H2 : Prop :=
  ∀ k : ℕ, ∀ G : SimpleGraph (Fin k), ¬ G.IsBipartite →
    ∀ᶠ n : ℕ in atTop, n ^ 2 ≤ 5 * extremalNumber n G

/-- For a single fixed bipartite obstruction, construct a host avoiding it
whose edge count forces some fixed smaller pattern at that order. -/
def H3 : Prop :=
  ∀ k l : ℕ, 5 ≤ k → k < l → l + 1 ≤ k ^ 2 / 4 →
    ∀ G : SimpleGraph (Fin k), G.edgeSet.ncard = l + 1 → G.IsBipartite →
      ∀ᶠ n : ℕ in atTop, ∃ F : SimpleGraph (Fin k), F.edgeSet.ncard = l ∧
        ∃ X : SimpleGraph (Fin n), G.Free X ∧ extremalNumber n F < X.edgeSet.ncard

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R1.H2 := by
  classical
  intro sparse dense bip k hk
  rw [← eventually_atTop]
  have h : ∀ᶠ n : ℕ in atTop, ∀ l ∈ Set.Ioc k (k ^ 2 / 4 - 1),
      ∃ F : SimpleGraph (Fin k), F.edgeSet.ncard = l ∧
        ∀ G : SimpleGraph (Fin k), G.edgeSet.ncard = l + 1 →
          extremalNumber n F < extremalNumber n G := by
    apply (eventually_all_finite (Set.finite_Ioc _ _)).mpr
    intro l hl
    obtain ⟨kl, lu⟩ := hl
    have hu : l + 1 ≤ k ^ 2 / 4 := by omega
    obtain ⟨B, hb, small⟩ := sparse k l hk kl hu
    have localGap : ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin k),
        G.edgeSet.ncard = l + 1 → ∃ F : SimpleGraph (Fin k),
          F.edgeSet.ncard = l ∧ extremalNumber n F < extremalNumber n G := by
      apply eventually_all.mpr
      intro G
      by_cases hg : G.edgeSet.ncard = l + 1
      · by_cases hc : G.IsBipartite
        · filter_upwards [bip k l hk kl hu G hg hc] with n hn
          obtain ⟨F, hf, X, hx, lt⟩ := hn
          have bound := card_edgeFinset_le_extremalNumber hx
          rw [Fintype.card_fin, ← Set.ncard_coe_finset, coe_edgeFinset] at bound
          exact fun _ => ⟨F, hf, lt.trans_le bound⟩
        · filter_upwards [small, dense k G hc] with n hs hd
          exact fun _ => ⟨B, hb, by omega⟩
      · exact Eventually.of_forall fun _ he => (hg he).elim
    filter_upwards [localGap] with n hn
    obtain ⟨F, hf, best⟩ := Set.exists_min_image
      {A : SimpleGraph (Fin k) | A.edgeSet.ncard = l}
      (fun A => extremalNumber n A) (Set.toFinite _) ⟨B, hb⟩
    refine ⟨F, hf, fun G hg => ?_⟩
    obtain ⟨A, ha, lt⟩ := hn G hg
    exact (best A ha).trans_lt lt
  filter_upwards [h] with n hn l kl lu
  exact hn l ⟨kl, by omega⟩

end OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R1_H2_R1
