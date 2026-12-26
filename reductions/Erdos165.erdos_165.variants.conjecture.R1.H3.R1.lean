import OMAReductions.R_Erdos165_erdos_165_variants_conjecture_R1

open Filter SimpleGraph

namespace OMA.R_Erdos165_erdos_165_variants_conjecture_R1_H3_R1

open scoped Classical

/-- Finite extraction by maximizing the reward for selected vertices plus unused order. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (c : ℝ),
    let rest := fun S I : Finset (Fin n) =>
      S.filter fun v => v ∉ I ∧ ∀ u ∈ I, ¬ G.Adj u v
    ∃ I : Finset (Fin n), G.IsIndepSet I ∧
      (n : ℝ) ≤ c * I.card + (rest Finset.univ I).card ∧
      ∀ T : Finset (Fin n), T ⊆ rest Finset.univ I → G.IsIndepSet T →
        c * T.card + (rest (rest Finset.univ I) T).card ≤ ((rest Finset.univ I).card : ℝ)

/-- The remaining Ramsey estimate only concerns induced sets with uniform expansion
for independent sets, including a minimum degree bound from singletons. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)),
      let rest := fun S I : Finset (Fin n) =>
        S.filter fun v => v ∉ I ∧ ∀ u ∈ I, ¬ G.Adj u v
      G.CliqueFree 3 →
      (∀ (m : ℕ) (e : Fin m ↪ Fin n), (∀ i, e i ∈ S) →
        (1 + ε) * ((k : ℝ) ^ 2 / (2 * Real.log k)) < m →
        m * k < 4 * (G.comap e).edgeSet.ncard) →
      (∀ T : Finset (Fin n), T ⊆ S → G.IsIndepSet T →
        ε * (k : ℝ) / (2 * Real.log k) * T.card + (rest S T).card ≤ (S.card : ℝ)) →
      (∀ T : Finset (Fin n), T ⊆ S → G.IsIndepSet T → T.card < k) →
      (S.card : ℝ) ≤ (1 + ε) * ((k : ℝ) ^ 2 / (2 * Real.log k))

lemma extraction : H1 := by
  classical
  intro n G c
  let rest := fun S I : Finset (Fin n) =>
      S.filter fun v => v ∉ I ∧ ∀ u ∈ I, ¬ G.Adj u v
  let F := Finset.univ.filter fun I : Finset (Fin n) => G.IsIndepSet I
  have he : ∅ ∈ F := by simp [F, SimpleGraph.IsIndepSet]
  let f := fun I : Finset (Fin n) => c * I.card + (rest Finset.univ I).card
  obtain ⟨I, hi, hmax⟩ := Finset.exists_max_image F f ⟨∅, he⟩
  have hI := (Finset.mem_filter.mp hi).2
  refine ⟨I, hI, ?_, ?_⟩
  · simpa [f, rest] using hmax ∅ he
  intro T ht hT
  have ha : ∀ v ∈ T, v ∉ I ∧ ∀ u ∈ I, ¬ G.Adj u v := by
    intro v hv
    exact (Finset.mem_filter.mp (ht hv)).2
  have hd : Disjoint I T := Finset.disjoint_left.mpr fun _ hu hv => (ha _ hv).1 hu
  have hu : G.IsIndepSet ↑(I ∪ T : Finset (Fin n)) := by
    rw [Finset.coe_union, SimpleGraph.IsIndepSet, Set.pairwise_union]
    refine ⟨hI, hT, ?_⟩
    intro u hui v hvt _
    have hn := (ha v hvt).2 u hui
    exact ⟨hn, fun h => hn h.symm⟩
  have hm := hmax (I ∪ T) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
  have hr : rest (rest Finset.univ I) T = rest Finset.univ (I ∪ T) := by
    ext v
    simp only [rest, Finset.mem_filter, Finset.mem_union]
    simp only [not_or, or_imp, forall_and]
    tauto
  dsimp [f] at hm
  rw [Finset.card_union_of_disjoint hd, Nat.cast_add] at hm
  change c * T.card + (rest (rest Finset.univ I) T).card ≤ ((rest Finset.univ I).card : ℝ)
  rw [hr]
  linarith only [hm]

theorem main : H1 → H2 → OMA.R_Erdos165_erdos_165_variants_conjecture_R1.H3 := by
  intro extract bound δ hδ
  filter_upwards [bound (δ / 2) (by positivity), eventually_ge_atTop (2 : ℕ)] with k hb hk
  intro n G hn hmax _ hdense hf
  have hl : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega) : (1 : ℝ) < k)
  let c := δ / 2 * (k : ℝ) / (2 * Real.log k)
  obtain ⟨I, hi, hsize, hex⟩ := extract n G c
  have small : ∀ T : Finset (Fin n), G.IsIndepSet T → T.card < k := by
    intro T ht
    by_contra! h
    obtain ⟨U, hu, he⟩ := Finset.exists_subset_card_eq h
    exact hf U ⟨Set.Pairwise.mono (Finset.coe_subset.mpr hu) ht, he⟩
  have hs := hb n G _ hmax.prop (fun m e _ => hdense m e) hex (fun T _ ht => small T ht)
  have hc : 0 ≤ c := by unfold c; positivity
  have hi' := mul_le_mul_of_nonneg_left
    (show (I.card : ℝ) ≤ k by exact_mod_cast (small I hi).le) hc
  have heq : c * k + (1 + δ / 2) * ((k : ℝ) ^ 2 / (2 * Real.log k)) =
      (1 + δ) * ((k : ℝ) ^ 2 / (2 * Real.log k)) := by unfold c; ring
  linarith

end OMA.R_Erdos165_erdos_165_variants_conjecture_R1_H3_R1
