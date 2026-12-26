import OMAReductions.R_Erdos1032_erdos_1032_variants_five_R1

-- Credit: @Oceanswave
open Filter SimpleGraph

theorem OMA.solution : OMA.R_Erdos1032_erdos_1032_variants_five_R1.H1 := by
  classical
  rintro ⟨d, hd, F⟩
  have p : 0 < (d : ℝ) := by positivity
  refine ⟨1 / d, by positivity, frequently_atTop.2 fun N => ?_⟩
  obtain ⟨n, hn, G, D, B, ⟨f, hf⟩, E⟩ := F N
  have q : 0 < n := by omega
  letI : Nonempty (Fin n) := ⟨⟨0, q⟩⟩
  have C : G.chromaticNumber = 5 :=
    chromaticNumber_eq_iff_colorable_not_colorable.mpr
      ⟨⟨Coloring.mk f (fun {_ _} => hf _ _)⟩, fun ⟨c⟩ => B ⟨c, fun _ _ => c.valid⟩⟩
  have A (v) : n ≤ d * G.degree v := by simpa [degree, neighborFinset_eq_filter] using D v
  have L (u v) (h : G.Adj u v) : (G.deleteEdges {s(u,v)}).Colorable 4 := by
    obtain ⟨g, hg⟩ := E u v h
    exact ⟨Coloring.mk g fun {x y} e => hg x y e.1 (deleteEdges_adj.mp e).2⟩
  refine ⟨n, by omega, G, ⟨⟨C, ?_⟩, ?_⟩, ?_⟩
  · intro v
    have h : 0 < G.degree v := by
      by_contra! h
      simpa [Nat.eq_zero_of_le_zero h, q.ne'] using A v
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).mp h
    obtain ⟨c⟩ := L v w hw
    let H := (⊤ : G.Subgraph).deleteVerts {v}
    have K : H.coe.Colorable 4 := by
      refine ⟨Coloring.mk (fun x => c x.val) fun {x y} h => c.valid ⟨H.adj_sub h, ?_⟩⟩
      have hx : x.val ≠ v := x.property.2
      have hy : y.val ≠ v := y.property.2
      simp [hx, hy]
    exact K.chromaticNumber_le.trans_lt (by rw [chromaticNumber_congr (Subgraph.topIso (G:=G)), C]; decide)
  · intro e he
    induction e using Sym2.ind with | h u v =>
      exact (L u v he).chromaticNumber_le.trans_lt (by rw [C]; decide)
  · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    rw [hv, one_div, inv_mul_eq_div, div_le_iff₀ p, mul_comm]
    exact_mod_cast A v
