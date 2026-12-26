import OMAStatements.S_mo_179660

/-!
Source: https://mathoverflow.net/questions/179660
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Sum the hitting time equations over all vertices, swap the double sum
using symmetry of adjacency, and use the handshake lemma.
-/

theorem OMA.solution : type_of% @OMA.S_mo_179660.main := by
  intro V _ _ G _ e s h he h0 heq
  have hNe : G.neighborFinset e = {s} := by
    ext w
    simp [he]
  have hdeg : G.degree e = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hNe]
    simp
  have hall : ∀ v, (G.degree v : ℝ) * h v =
      ((G.degree v : ℝ) + ∑ w ∈ G.neighborFinset v, h w) -
        (if v = e then 1 + h s else 0) := by
    intro v
    by_cases hv : v = e
    · rw [hv]
      simp [h0, hdeg, hNe]
    · simp [hv, heq v hv]
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl (fun v _ => hall v)
  have hdouble : ∑ v, ∑ w ∈ G.neighborFinset v, h w = ∑ w, (G.degree w : ℝ) * h w := by
    rw [Finset.sum_comm' (s' := fun w => G.neighborFinset w) (t' := Finset.univ)]
    · apply Finset.sum_congr rfl
      intro w _
      rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    · intro x y
      simp only [Finset.mem_univ, true_and, and_true, SimpleGraph.mem_neighborFinset]
      exact ⟨fun hxy => hxy.symm, fun hxy => hxy.symm⟩
  have hdegsum : (∑ v, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hdouble, hdegsum] at hsum
  have hite : ∑ v : V, (if v = e then 1 + h s else 0) = 1 + h s := by
    simp
  rw [hite] at hsum
  linarith
