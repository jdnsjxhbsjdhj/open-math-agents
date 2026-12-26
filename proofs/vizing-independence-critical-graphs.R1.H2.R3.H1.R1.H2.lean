import OMAReductions.R_vizing_independence_critical_graphs_R1_H2_R3_H1_R1

-- Step vizing-independence-critical-graphs.R1.H2.R3.H1.R1.H2: hypothesis H2 of reduction vizing-independence-critical-graphs.R1.H2.R3.H1.R1
-- Credit: @ordinarybob

open Finset

theorem OMA.solution : OMA.R_vizing_independence_critical_graphs_R1_H2_R3_H1_R1.H2 := by
  classical
  intro n G A hAne hdeg hind
  dsimp only
  set U : Finset G.edgeSet := univ.filter fun e => ∃ x ∈ A, x ∈ e.val
  obtain ⟨a₀, ha₀⟩ := hAne
  have hUne : U.Nonempty := by
    have hpos : 0 < (G.neighborFinset a₀).card := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg a₀ ha₀
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hadj : G.Adj a₀ w := (SimpleGraph.mem_neighborFinset G a₀ w).mp hw
    refine ⟨⟨s(a₀, w), hadj⟩, ?_⟩
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨a₀, ha₀, by simp⟩
  have hsplit : ∀ e ∈ U, ∃ u ∈ A, ∃ w, w ∉ A ∧ e.val = s(u, w) := by
    intro e he
    have he' : ∃ x ∈ A, x ∈ e.val := (Finset.mem_filter.mp he).2
    obtain ⟨x, hxA, hxe⟩ := he'
    rcases e with ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := hz
      simp only [Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · refine ⟨x, hxA, b, ?_, rfl⟩
        intro hbA
        exact hind x hxA b hbA hadj
      · refine ⟨x, hxA, a, ?_, Sym2.eq_swap⟩
        intro haA
        exact hind a haA x hxA hadj
  refine ⟨hUne, ?_⟩
  let l : G.edgeSet → Fin n := fun e =>
    if he : e ∈ U then (hsplit e he).choose else a₀
  let r : G.edgeSet → Fin n := fun e =>
    if he : e ∈ U then (hsplit e he).choose_spec.2.choose else a₀
  refine ⟨l, r, ?_⟩
  intro e he
  have hl : l e ∈ A := by
    simp only [l, dif_pos he]
    exact (hsplit e he).choose_spec.1
  have hr : r e ∉ A := by
    simp only [r, dif_pos he]
    exact (hsplit e he).choose_spec.2.choose_spec.1
  have heq : e.val = s(l e, r e) := by
    simp only [l, r, dif_pos he]
    exact (hsplit e he).choose_spec.2.choose_spec.2
  refine ⟨hl, hr, heq, ?_⟩
  symm
  refine Finset.card_bij
    (fun w (hw : w ∈ G.neighborFinset (r e) \ A) =>
      (⟨s(r e, w), (SimpleGraph.mem_neighborFinset G (r e) w).mp (Finset.mem_sdiff.mp hw).1⟩ : G.edgeSet))
    ?_ ?_ ?_
  · intro w hw
    have hw_nb : G.Adj (r e) w :=
      (SimpleGraph.mem_neighborFinset G (r e) w).mp (Finset.mem_sdiff.mp hw).1
    have hw_notA : w ∉ A := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    refine ⟨?_, ⟨r e, by rw [heq]; simp, by simp⟩⟩
    intro hmem
    obtain ⟨x, hxA, hx⟩ := (Finset.mem_filter.mp hmem).2
    simp only [Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact hr hxA
    · exact hw_notA hxA
  · intro w₁ hw₁ w₂ hw₂ hEq
    have h1 : G.Adj (r e) w₁ :=
      (SimpleGraph.mem_neighborFinset G (r e) w₁).mp (Finset.mem_sdiff.mp hw₁).1
    have hsym : s(r e, w₁) = s(r e, w₂) := congrArg Subtype.val hEq
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨_, h⟩ | ⟨_, h'⟩
    · exact h
    · exact absurd h' (SimpleGraph.ne_of_adj G h1).symm
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hf
    rcases hf with ⟨hf_notU, v, hve, hvf⟩
    have hnotA : ∀ x ∈ A, x ∉ f.val := by
      intro x hxA hxf
      apply hf_notU
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x, hxA, hxf⟩
    have hv_eq : v = r e := by
      rw [heq, Sym2.mem_iff] at hve
      rcases hve with rfl | rfl
      · exact absurd hvf (hnotA (l e) hl)
      · rfl
    subst hv_eq
    rcases f with ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := hz
      simp only [Sym2.mem_iff] at hvf
      rcases hvf with hre | hre
      · refine ⟨b, ?_, ?_⟩
        · rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
          exact ⟨hre ▸ hadj, fun hbA => hnotA b hbA (by simp)⟩
        · ext
          simp [hre]
      · refine ⟨a, ?_, ?_⟩
        · rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
          exact ⟨hre ▸ hadj.symm, fun haA => hnotA a haA (by simp)⟩
        · ext
          simp [hre, Sym2.eq_swap]
