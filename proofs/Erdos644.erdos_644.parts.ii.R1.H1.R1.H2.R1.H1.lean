import OMAReductions.R_Erdos644_erdos_644_parts_ii_R1_H1_R1_H2_R1

-- Step Erdos644.erdos_644.parts.ii.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos644.erdos_644.parts.ii.R1.H1.R1.H2.R1
-- Credit: @derek1403
-- Compactness by induction on t: if F has no transversal of size t + 1, pick an edge e; for each
-- v in e the edges avoiding v have no transversal of size t, so (induction) a finite subfamily
-- E_v of them has none either. Then {e} together with all E_v is a finite subfamily with no
-- transversal of size t + 1. Finally take a subfamily of least size without a transversal.

theorem OMA.solution : OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R1_H2_R1.H1
  intro V F t hF
  classical
  have compact : ∀ (t : ℕ) (F : Set (Finset V)), ¬ F.HasFiniteTransversal t →
      ∃ E : Finset (Finset V), (↑E : Set _) ⊆ F ∧ ¬ (E : Set (Finset V)).HasFiniteTransversal t := by
    intro t
    induction t with
    | zero =>
      intro F hF
      have hne : ∃ e, e ∈ F := by
        by_contra h
        push_neg at h
        exact hF ⟨∅, by simp, fun e he => absurd he (h e)⟩
      obtain ⟨e, he⟩ := hne
      refine ⟨{e}, by simpa using he, ?_⟩
      rintro ⟨S, hS, hhit⟩
      obtain ⟨v, hv, _⟩ := hhit e (by simp)
      rw [Nat.le_zero, Finset.card_eq_zero] at hS
      simp [hS] at hv
    | succ t ih =>
      intro F hF
      have hne : ∃ e, e ∈ F := by
        by_contra h
        push_neg at h
        exact hF ⟨∅, by simp, fun e he => absurd he (h e)⟩
      obtain ⟨e, he⟩ := hne
      have hsub : ∀ v ∈ e, ∃ E : Finset (Finset V), (↑E : Set _) ⊆ {f ∈ F | v ∉ f} ∧
          ¬ (E : Set (Finset V)).HasFiniteTransversal t := by
        intro v _
        apply ih
        rintro ⟨S, hS, hhit⟩
        apply hF
        refine ⟨insert v S, (Finset.card_insert_le v S).trans (by omega), fun f hf => ?_⟩
        by_cases hvf : v ∈ f
        · exact ⟨v, Finset.mem_insert_self v S, hvf⟩
        · obtain ⟨w, hw, hwf⟩ := hhit f ⟨hf, hvf⟩
          exact ⟨w, Finset.mem_insert_of_mem hw, hwf⟩
      choose! Ef hEf using hsub
      refine ⟨insert e (e.biUnion Ef), ?_, ?_⟩
      · intro f hf
        rw [Finset.coe_insert, Set.mem_insert_iff] at hf
        rcases hf with rfl | hf
        · exact he
        · rw [Finset.mem_coe, Finset.mem_biUnion] at hf
          obtain ⟨v, hv, hfv⟩ := hf
          exact ((hEf v hv).1 hfv).1
      · rintro ⟨S, hS, hhit⟩
        obtain ⟨v, hvS, hve⟩ := hhit e (by simp)
        apply (hEf v hve).2
        refine ⟨S.erase v, ?_, fun f hf => ?_⟩
        · have := Finset.card_erase_of_mem hvS; omega
        · have hvf : v ∉ f := ((hEf v hve).1 hf).2
          obtain ⟨w, hwS, hwf⟩ := hhit f (by
            rw [Finset.coe_insert, Set.mem_insert_iff]
            exact Or.inr (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨v, hve, hf⟩)))
          refine ⟨w, Finset.mem_erase.mpr ⟨?_, hwS⟩, hwf⟩
          rintro rfl
          exact hvf hwf
  obtain ⟨E0, hE0F, hE0⟩ := compact t F hF
  let C : Finset (Finset (Finset V)) :=
    E0.powerset.filter (fun D : Finset (Finset V) => ¬ (↑D : Set (Finset V)).HasFiniteTransversal t)
  have hC : C.Nonempty := ⟨E0, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self E0, hE0⟩⟩
  obtain ⟨E, hEC, hmin⟩ := Finset.exists_min_image C Finset.card hC
  rw [Finset.mem_filter, Finset.mem_powerset] at hEC
  refine ⟨E, fun f hf => hE0F (hEC.1 hf), hEC.2, fun D hD => ?_⟩
  by_contra hDt
  have hDC : D ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hD.subset.trans hEC.1), hDt⟩
  have h1 := hmin D hDC
  have h2 := Finset.card_lt_card hD
  omega
