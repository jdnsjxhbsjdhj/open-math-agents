import OMAReductions.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1_H2_R1_H2_R1
import Mathlib
-- Credit: @longvvy

private theorem copy_left_of_adj {n m : ℕ} {X Y : SimpleGraph (Fin m)}
    (hsub : ({v | ∃ w, X.Adj v w} ∩ {v | ∃ w, Y.Adj v w} : Set (Fin m)).Subsingleton)
    (f : (completeBipartiteGraph (Fin n) (Fin n)).Copy (X ⊔ Y))
    {i₁ j₁ : Fin n}
    (hi : ¬ ((∃ w, X.Adj (f (Sum.inl i₁)) w) ∧ (∃ w, Y.Adj (f (Sum.inl i₁)) w)))
    (hj : ¬ ((∃ w, X.Adj (f (Sum.inr j₁)) w) ∧ (∃ w, Y.Adj (f (Sum.inr j₁)) w)))
    (h0 : X.Adj (f (Sum.inl i₁)) (f (Sum.inr j₁))) :
    (completeBipartiteGraph (Fin n) (Fin n)).IsContained X := by
  have hiY : ∀ w, ¬ Y.Adj (f (Sum.inl i₁)) w := fun w hw => hi ⟨⟨_, h0⟩, ⟨w, hw⟩⟩
  have hjY : ∀ w, ¬ Y.Adj (f (Sum.inr j₁)) w := fun w hw => hj ⟨⟨_, h0.symm⟩, ⟨w, hw⟩⟩
  have hinrX : ∀ j : Fin n, ∃ w, X.Adj (f (Sum.inr j)) w := fun j => by
    have hadj := f.toHom.map_adj (show (completeBipartiteGraph (Fin n) (Fin n)).Adj
      (Sum.inl i₁) (Sum.inr j) by simp [completeBipartiteGraph_adj])
    exact hadj.elim (fun hx => ⟨_, hx.symm⟩) (fun hy => (hiY _ hy).elim)
  have hinlX : ∀ i : Fin n, ∃ w, X.Adj (f (Sum.inl i)) w := fun i => by
    have hadj := f.toHom.map_adj (show (completeBipartiteGraph (Fin n) (Fin n)).Adj
      (Sum.inl i) (Sum.inr j₁) by simp [completeBipartiteGraph_adj])
    exact hadj.elim (fun hx => ⟨_, hx⟩) (fun hy => (hjY _ hy.symm).elim)
  have hcross : ∀ i j : Fin n, X.Adj (f (Sum.inl i)) (f (Sum.inr j)) := fun i j => by
    have hadj := f.toHom.map_adj (show (completeBipartiteGraph (Fin n) (Fin n)).Adj
      (Sum.inl i) (Sum.inr j) by simp [completeBipartiteGraph_adj])
    refine hadj.resolve_right fun hy => ?_
    have heq : f (Sum.inl i) = f (Sum.inr j) :=
      hsub ⟨hinlX i, ⟨_, hy⟩⟩ ⟨hinrX j, ⟨_, hy.symm⟩⟩
    exact Sum.inl_ne_inr (f.injective' heq)
  refine ⟨⟨⟨f, ?_⟩, f.injective'⟩⟩
  intro a b hab
  cases a with
  | inl i =>
    cases b with
    | inl _ => simp [completeBipartiteGraph_adj] at hab
    | inr j => exact hcross i j
  | inr j =>
    cases b with
    | inl i => exact (hcross i j).symm
    | inr _ => simp [completeBipartiteGraph_adj] at hab

private theorem isContained_sup_imp {n m : ℕ} (hn : 2 ≤ n) {X Y : SimpleGraph (Fin m)}
    (hsub : ({v | ∃ w, X.Adj v w} ∩ {v | ∃ w, Y.Adj v w} : Set (Fin m)).Subsingleton)
    (h : (completeBipartiteGraph (Fin n) (Fin n)).IsContained (X ⊔ Y)) :
    (completeBipartiteGraph (Fin n) (Fin n)).IsContained X ∨
    (completeBipartiteGraph (Fin n) (Fin n)).IsContained Y := by
  obtain ⟨f⟩ := h
  let S : Set (Fin m) := {v | ∃ w, X.Adj v w} ∩ {v | ∃ w, Y.Adj v w}
  have pick_not_mem (g : Fin n → Fin m) (hg : Function.Injective g) :
      ∃ k : Fin n, g k ∉ S := by
    let k0 : Fin n := ⟨0, by omega⟩
    let k1 : Fin n := ⟨1, by omega⟩
    by_cases h0 : g k0 ∈ S
    · refine ⟨k1, fun h1 => ?_⟩
      have : k0 = k1 := hg (hsub h0 h1)
      exact absurd (congrArg Fin.val this) (by simp [k0, k1])
    · exact ⟨k0, h0⟩
  obtain ⟨i₁, hi₁⟩ := pick_not_mem (fun i => f (Sum.inl i))
    (fun _ _ h => Sum.inl.inj (f.injective' h))
  obtain ⟨j₁, hj₁⟩ := pick_not_mem (fun j => f (Sum.inr j))
    (fun _ _ h => Sum.inr.inj (f.injective' h))
  have hadj := f.toHom.map_adj (show (completeBipartiteGraph (Fin n) (Fin n)).Adj
    (Sum.inl i₁) (Sum.inr j₁) by simp [completeBipartiteGraph_adj])
  rcases hadj with hx | hy
  · exact Or.inl (copy_left_of_adj hsub f hi₁ hj₁ hx)
  · have hsub' : ({v | ∃ w, Y.Adj v w} ∩ {v | ∃ w, X.Adj v w} : Set (Fin m)).Subsingleton := by
      rwa [Set.inter_comm]
    let f' : (completeBipartiteGraph (Fin n) (Fin n)).Copy (Y ⊔ X) :=
      ⟨⟨f, fun hab => (f.toHom.map_adj hab).elim Or.inr Or.inl⟩, f.injective'⟩
    have hi₁' : ¬ ((∃ w, Y.Adj (f' (Sum.inl i₁)) w) ∧ (∃ w, X.Adj (f' (Sum.inl i₁)) w)) :=
      fun ⟨a, b⟩ => hi₁ ⟨b, a⟩
    have hj₁' : ¬ ((∃ w, Y.Adj (f' (Sum.inr j₁)) w) ∧ (∃ w, X.Adj (f' (Sum.inr j₁)) w)) :=
      fun ⟨a, b⟩ => hj₁ ⟨b, a⟩
    exact Or.inr (copy_left_of_adj hsub' f' hi₁' hj₁' hy)

theorem OMA.solution :
    OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn m A B hdisj hsub hA hB
  obtain ⟨RA, hRA_le, hRA_no, hAR_no⟩ := hA
  obtain ⟨RB, hRB_le, hRB_no, hBR_no⟩ := hB
  refine ⟨RA ⊔ RB, sup_le_sup hRA_le hRB_le, ?_, ?_⟩
  · intro h
    have hsubR : ({v | ∃ w, RA.Adj v w} ∩ {v | ∃ w, RB.Adj v w} : Set (Fin m)).Subsingleton :=
      hsub.anti fun v ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩ => ⟨⟨w1, hRA_le hw1⟩, ⟨w2, hRB_le hw2⟩⟩
    exact (isContained_sup_imp hn hsubR h).elim hRA_no hRB_no
  · intro h
    have hEq : (A ⊔ B) \ (RA ⊔ RB) = (A \ RA) ⊔ (B \ RB) := by
      ext u v
      simp only [SimpleGraph.sdiff_adj, SimpleGraph.sup_adj, not_or]
      constructor
      · rintro ⟨hAB, hnRA, hnRB⟩
        exact hAB.elim (fun ha => Or.inl ⟨ha, hnRA⟩) (fun hb => Or.inr ⟨hb, hnRB⟩)
      · rintro (⟨ha, hnRA⟩ | ⟨hb, hnRB⟩)
        · exact ⟨Or.inl ha, hnRA, fun hrb =>
            Set.disjoint_left.mp hdisj (A.mem_edgeSet.mpr ha) (B.mem_edgeSet.mpr (hRB_le hrb))⟩
        · exact ⟨Or.inr hb, fun hra =>
            Set.disjoint_left.mp hdisj (A.mem_edgeSet.mpr (hRA_le hra)) (B.mem_edgeSet.mpr hb), hnRB⟩
    rw [hEq] at h
    have hsubD : ({v | ∃ w, (A \ RA).Adj v w} ∩ {v | ∃ w, (B \ RB).Adj v w} : Set (Fin m)).Subsingleton :=
      hsub.anti fun v ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩ => ⟨⟨w1, hw1.1⟩, ⟨w2, hw2.1⟩⟩
    exact (isContained_sup_imp hn hsubD h).elim hAR_no hBR_no
