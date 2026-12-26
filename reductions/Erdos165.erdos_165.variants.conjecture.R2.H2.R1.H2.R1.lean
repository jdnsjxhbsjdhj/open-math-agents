import OMAReductions.R_Erdos165_erdos_165_variants_conjecture_R2_H2_R1

namespace OMA.R_Erdos165_erdos_165_variants_conjecture_R2_H2_R1_H2_R1

open Filter SimpleGraph

/-- A neighborhood with at least the mean number of two-step walks. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 →
    ∃ S : Finset (Fin n), G.IsIndepSet S ∧
      ∑ v, (G.neighborSet v).ncard ^ 2 ≤ n * ∑ v ∈ S, (G.neighborSet v).ncard

lemma averaging : H1 := by
  classical
  intro n hn G ht
  let d := fun v ↦ (G.neighborSet v).ncard
  let w := fun u ↦ ∑ v ∈ G.neighborFinset u, d v
  have count : ∑ u, w u = ∑ v, d v ^ 2 := by
    unfold w
    simp_rw [G.neighborFinset_eq_filter, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    simp_rw [show ∀ u, G.Adj u v ↔ G.Adj v u from fun u ↦ G.adj_comm u v]
    rw [← Finset.sum_filter, ← G.neighborFinset_eq_filter, Finset.sum_const,
      smul_eq_mul, sq]
    have e : d v = (G.neighborFinset v).card := by
      rw [← Set.ncard_coe_finset, G.coe_neighborFinset]
    rw [e]
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ w
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨G.neighborFinset u, by
    rw [G.coe_neighborFinset]
    exact G.isIndepSet_neighborSet_of_triangleFree ht u, ?_⟩
  change ∑ v, d v ^ 2 ≤ n * w u
  rw [← count]
  simpa using (Finset.sum_le_sum hu : ∑ v, w v ≤ ∑ _v : Fin n, w u)

/-- In the remaining range, seek a large independent set in a single
upper degree level set. Only its cardinality enters the estimate. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 → G.IndepSetFree k →
    (n : ℝ) * (k / 2 : ℝ) < 2 * (G.edgeSet.ncard : ℝ) →
    (∀ u v, G.Adj u v → ∃ S : Finset (Fin n), u ∉ S ∧ v ∉ S ∧
      S.card = k - 2 ∧ G.IsNIndepSet (k - 1) (insert u S) ∧
      G.IsNIndepSet (k - 1) (insert v S)) →
    (∀ S : Finset (Fin n), G.IsIndepSet S →
      ∃ T : Finset (Fin n), Disjoint S T ∧ G.IsNIndepSet (k - 1) T) →
    (1 + ε) * (k : ℝ)^2 < 8 * n * Real.log k →
    (1 + ε) * (∑ v, ((G.neighborSet v).ncard : ℝ)^2) < 2 * n^2 * Real.log k →
    ∃ (t : ℕ) (S : Finset (Fin n)), G.IsIndepSet S ∧
      (∀ v ∈ S, t ≤ (G.neighborSet v).ncard) ∧
      2 * n * Real.log k ≤ (1 + ε) * (S.card : ℝ) * t

theorem main : H1 → H2 → OMA.R_Erdos165_erdos_165_variants_conjecture_R2_H2_R1.H2 := by
  intro avg level ε he
  filter_upwards [level ε he] with k h
  intro n G ht hi hd ex av
  classical
  have deg : ∑ v, ((G.neighborSet v).ncard : ℝ) = 2 * (G.edgeSet.ncard : ℝ) := by
    have e (v : Fin n) : (G.neighborSet v).ncard = G.degree v := by
      rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, G.coe_neighborFinset]
    simp_rw [e]
    rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset, G.coe_edgeFinset]
    norm_num
  rw [← deg] at hd
  have hn : 0 < n := by
    by_contra! z
    obtain rfl := Nat.eq_zero_of_le_zero z
    simp at hd
  have nr : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨A, ha, hw⟩ := avg n hn G ht
  have hw' : ∑ v, ((G.neighborSet v).ncard : ℝ)^2 ≤
      (n : ℝ) * (∑ v ∈ A, (G.neighborSet v).ncard : ℕ) := by exact_mod_cast hw
  by_cases good : 2 * n * Real.log k ≤
      (1 + ε) * (∑ v ∈ A, (G.neighborSet v).ncard : ℕ)
  · exact ⟨A, ha, good⟩
  have low : (1 + ε) * (∑ v, ((G.neighborSet v).ncard : ℝ)^2) <
      2 * n^2 * Real.log k := by
    linarith only [mul_le_mul_of_nonneg_left hw' (show 0 ≤ 1 + ε by positivity),
      mul_lt_mul_of_pos_left (lt_of_not_ge good) nr]
  have tangent := Finset.sum_le_sum (s := Finset.univ) (fun v (_ : v ∈ Finset.univ) ↦
    show (k : ℝ) * ((G.neighborSet v).ncard : ℝ) - (k : ℝ)^2 / 4 ≤
      ((G.neighborSet v).ncard : ℝ)^2 by
        nlinarith [sq_nonneg (((G.neighborSet v).ncard : ℝ) - k / 2)])
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at tangent
  have lower : (n : ℝ) * (k : ℝ)^2 / 4 ≤ ∑ v, ((G.neighborSet v).ncard : ℝ)^2 := by
    linarith only [tangent, mul_le_mul_of_nonneg_left hd.le (Nat.cast_nonneg (α := ℝ) k)]
  have big : (1 + ε) * (k : ℝ)^2 < 8 * n * Real.log k := by
    apply lt_of_mul_lt_mul_left _ nr.le
    linarith only [low, mul_le_mul_of_nonneg_left lower (show 0 ≤ 1 + ε by positivity)]
  obtain ⟨t, S, hs, bound, size⟩ := h n G ht hi (by rwa [← deg]) ex av big low
  refine ⟨S, hs, size.trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have wt : S.card * t ≤ ∑ v ∈ S, (G.neighborSet v).ncard := by
    simpa using (Finset.sum_le_sum bound : ∑ _v ∈ S, t ≤ ∑ v ∈ S, (G.neighborSet v).ncard)
  exact_mod_cast wt

end OMA.R_Erdos165_erdos_165_variants_conjecture_R2_H2_R1_H2_R1
