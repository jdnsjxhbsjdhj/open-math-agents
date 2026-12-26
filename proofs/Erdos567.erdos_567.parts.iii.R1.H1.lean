import OMAReductions.R_Erdos567_erdos_567_parts_iii_R1

/-! Proof of H1 for Erdos567.erdos_567.parts.iii.R1. -/

open SimpleGraph
open scoped Classical

private lemma ordered_edges_eq_ncard {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card = H.edgeSet.ncard := by
  have hnc : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hnc]
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact SimpleGraph.mem_edgeFinset.mpr hp.2
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have hlt1 := hp₁.1
      have hlt2 := hp₂.1
      rw [h1, h2] at hlt1
      exact lt_asymm hlt1 hlt2
  · intro e he
    have he' : e ∈ H.edgeSet := SimpleGraph.mem_edgeFinset.mp he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : H.Adj u v := he'
      have hne : u ≠ v := H.ne_of_adj huv
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(u, v), by simp [hlt, huv], rfl⟩
      · exact ⟨(v, u), by simp [hgt, H.adj_symm huv], Sym2.eq_swap⟩


theorem OMA.solution : OMA.R_Erdos567_erdos_567_parts_iii_R1.H1 := by
  rintro ⟨C₀, hC₀1, hC₀⟩
  refine ⟨(C₀ : ℝ), by exact_mod_cast (by omega : 0 < C₀), fun n H _ hdeg => ?_⟩
  have hnoiso : ∀ v : Fin n, ∃ w : Fin n, H.Adj v w := by
    intro v
    have hpos : 0 < (H.neighborFinset v).card := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg v
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (SimpleGraph.mem_neighborFinset H v w).mp hw⟩
  have hedge := ordered_edges_eq_ncard H
  have hram_le : SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 5 ⊔ SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 1 3) H ≤ _ :=
    Nat.sInf_le (s := {r : ℕ | ∀ C : SimpleGraph (Fin r), (SimpleGraph.cycleGraph 5 ⊔ SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 1 3).IsContained C ∨ H.IsContained Cᶜ}) fun C => by
      rcases hC₀ n H hnoiso C with ⟨v, hvinj, h01, h12, h23, h34, h40, h02, h13⟩ | ⟨g, hginj, hg⟩
      · left
        refine ⟨⟨⟨v, fun {a b} hab => ?_⟩, hvinj⟩⟩
        fin_cases a <;> fin_cases b
        all_goals first
          | exact h01
          | exact C.adj_symm h01
          | exact h12
          | exact C.adj_symm h12
          | exact h23
          | exact C.adj_symm h23
          | exact h34
          | exact C.adj_symm h34
          | exact h40
          | exact C.adj_symm h40
          | exact h02
          | exact C.adj_symm h02
          | exact h13
          | exact C.adj_symm h13
          | exfalso
            simp only [SimpleGraph.sup_adj, SimpleGraph.cycleGraph_adj, SimpleGraph.edge_adj] at hab
            revert hab
            decide
      · exact Or.inr ⟨⟨⟨g, fun {u v} huv => ⟨fun heq => H.ne_of_adj huv (hginj heq), hg u v huv⟩⟩, hginj⟩⟩
  have hram_le' : SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 5 ⊔ SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 1 3) H ≤ C₀ * H.edgeSet.ncard := by
    convert hram_le using 2
    rw [← hedge]
    congr
  exact_mod_cast hram_le'
