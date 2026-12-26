import OMAReductions.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R1_H2_R1

open Filter SimpleGraph

theorem OMA.solution : OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R1_H2_R1.H1 := by
  classical
  intro k l hk _ hu
  let a := k / 2
  let b := k - a
  have hab : a + b = k := by unfold b a; omega
  have hl : l ≤ a * b := by
    have : b = a ∨ b = a + 1 := by unfold b a; omega
    have h : 4 * (l + 1) ≤ k ^ 2 := by omega
    rw [← hab] at h
    rcases this with h' | h' <;> rw [h'] at h ⊢ <;> nlinarith
  let B := completeBipartiteGraph (Fin a) (Fin b)
  have he : (l : ℕ∞) ≤ B.edgeSet.encard := by
    rw [encard_edgeSet_completeBipartiteGraph, ENat.card_eq_coe_natCard,
      ENat.card_eq_coe_natCard]
    simp only [Nat.card_fin, ← Nat.cast_mul]
    exact Nat.cast_le.mpr hl
  obtain ⟨s, hs, hc⟩ := Set.exists_subset_encard_eq he
  let A := fromEdgeSet s
  have ha : A.edgeSet = s := by
    rw [show A = fromEdgeSet s from rfl, edgeSet_fromEdgeSet]
    exact Set.Subset.antisymm Set.sdiff_subset (fun x hx =>
      ⟨hx, B.not_isDiag_of_mem_edgeSet (hs hx)⟩)
  let e : (Fin a ⊕ Fin b) ≃ Fin k := Fintype.equivOfCardEq (by simp [hab])
  let F := A.map e.toEmbedding
  have iso : A ≃g F := Iso.map e A
  refine ⟨F, ?_, ?_⟩
  · rw [← coe_edgeFinset F, Set.ncard_coe_finset]
    rw [← iso.card_edgeFinset_eq, ← Set.ncard_coe_finset, coe_edgeFinset, ha,
      Set.ncard_def, hc, ENat.toNat_coe]
  let C : B.Coloring (Fin 2) :=
    ⟨Sum.elim (fun _ => 0) (fun _ => 1), by
      intro x y h
      cases x <;> cases y <;> simp [B, completeBipartiteGraph] at h ⊢⟩
  let H := completeEquipartiteGraph 2 k
  have sub : F ⊑ H := by
    have ab : A ≤ B := edgeSet_subset_edgeSet.mp (ha ▸ hs)
    refine IsContained.trans ⟨iso.symm.toCopy⟩ ((IsContained.of_le ab).trans ?_)
    apply isContained_completeEquipartiteGraph_of_colorable C
    intro c
    simpa [hab] using (Fintype.card_le_of_injective (Subtype.val : C.colorClass c → Fin a ⊕ Fin b) Subtype.val_injective)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_completeEquipartiteGraph_isContained_of_minDegree
      (show (0 : ℝ) < 1 / 10 by norm_num) 1 k)
  let D := 10 * extremalNumber N H
  have bound (n : ℕ) (hn : N ≤ n) : 10 * extremalNumber n H ≤ n ^ 2 + D := by
    induction n, hn using Nat.le_induction with
    | base => unfold D; omega
    | succ m hm ih =>
      rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le (by decide : 0 < 10)]
      conv_lhs => rw [← Fintype.card_fin (m + 1)]
      apply (extremalNumber_le_iff H _).mpr
      intro G inst free
      have low : 10 * G.minDegree < m + 1 := by
        by_contra! high
        apply free
        apply hN (m + 1) (by omega)
        have hh : (m : ℝ) + 1 ≤ 10 * (G.minDegree : ℝ) := by exact_mod_cast high
        push_cast
        linarith
      obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
      have del := card_edgeFinset_deleteIncidenceSet_le_extremalNumber free v
      rw [card_edgeFinset_deleteIncidenceSet, Fintype.card_fin, Nat.add_sub_cancel,
        ← hv] at del
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 10), add_sq]
      omega
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop D] with n hn hd
  have h := bound n hn
  have h' : extremalNumber n F ≤ extremalNumber n H := sub.extremalNumber_le
  have : n ≤ n ^ 2 := by nlinarith
  omega
