import OMAReductions.R_opg_negative_association_in_uniform_forests_R2

/-!
Negative association for a series pair of edges in uniform forests
(`opg-negative-association-in-uniform-forests.R2.H1`):
if distinct edges `e, f ∈ G.edgeSet` belong to the exact same minimal cyclic edge sets,
then for every acyclic `F ⊆ G.edgeSet \ {e, f}`, both `insert e F` and `insert f F` remain
acyclic (a minimal dependent subset would have to contain both `e` and `f`).
Partitioning forests by membership of `e` and `f` gives
`N_{ef} = A`, `N_e = N_f = A + N₀`, and `N_∅ = A + 3 * N₀` with `A ≤ N₀`,
whence `A * (A + 3 * N₀) ≤ (A + N₀)^2`.
-/

-- Credit: @longvvy

namespace UniformForestsSeriesH1

open SimpleGraph Set OMA.S_opg_negative_association_in_uniform_forests

private lemma isAcyclic_of_subset {V : Type*} {s t : Set (Sym2 V)}
    (hst : s ⊆ t) (ht : (fromEdgeSet t).IsAcyclic) :
    (fromEdgeSet s).IsAcyclic := by
  intro v c hc
  exact ht (c.map (SimpleGraph.Hom.ofLE (SimpleGraph.fromEdgeSet_mono hst)))
    (hc.map Function.injective_id)

private lemma exists_minimal_cyclic {V : Type} [Fintype V] {F : Set (Sym2 V)}
    (hcyc : ¬ (fromEdgeSet F).IsAcyclic) :
    ∃ C ⊆ F, Minimal (fun D : Set (Sym2 V) => ¬ (fromEdgeSet D).IsAcyclic) C := by
  classical
  let P : ℕ → Prop := fun n => ∃ C ⊆ F, ¬ (fromEdgeSet C).IsAcyclic ∧ C.ncard = n
  have hEx : ∃ n, P n := ⟨F.ncard, F, Subset.rfl, hcyc, rfl⟩
  let n₀ := Nat.find hEx
  obtain ⟨C, hCF, hCcyc, hCcard⟩ := Nat.find_spec hEx
  refine ⟨C, hCF, hCcyc, ?_⟩
  intro D hDcyc hDC
  by_contra hnot
  have hss : D ⊂ C := ssubset_iff_subset_ne.mpr ⟨hDC, fun heq => hnot (heq ▸ Subset.rfl)⟩
  have hlt : D.ncard < C.ncard := Set.ncard_lt_ncard hss (Set.toFinite C)
  have hlt' : D.ncard < n₀ := by change C.ncard = n₀ at hCcard; omega
  exact Nat.find_min hEx hlt' ⟨D, hDC.trans hCF, hDcyc, rfl⟩

private lemma insert_left_acyclic {V : Type} [Fintype V] (G : SimpleGraph V) (e f : Sym2 V)
    (he : e ∈ G.edgeSet) (hne : e ≠ f)
    (hser : ∀ C ⊆ G.edgeSet, Minimal (fun D => ¬ (fromEdgeSet D).IsAcyclic) C → (e ∈ C ↔ f ∈ C))
    {F : Set (Sym2 V)} (hFsub : F ⊆ G.edgeSet \ {e, f}) (hFacyc : (fromEdgeSet F).IsAcyclic) :
    (fromEdgeSet (insert e F)).IsAcyclic := by
  by_contra hcyc
  obtain ⟨C, hCsub, hCmin⟩ := exists_minimal_cyclic hcyc
  have hCG : C ⊆ G.edgeSet := hCsub.trans (insert_subset he (hFsub.trans sdiff_subset))
  have heC : e ∈ C := by
    by_contra henot
    have hCF : C ⊆ F := by
      intro x hx
      rcases mem_insert_iff.mp (hCsub hx) with rfl | hxF
      · exact (henot hx).elim
      · exact hxF
    exact hCmin.1 (isAcyclic_of_subset hCF hFacyc)
  have hfC : f ∈ C := (hser C hCG hCmin).mp heC
  rcases mem_insert_iff.mp (hCsub hfC) with hfe | hfF
  · exact hne hfe.symm
  · exact (hFsub hfF).2 (by simp)

private lemma ncard_union_disj {α : Type*} [Finite α] {s t : Set α} (h : Disjoint s t) :
    (s ∪ t).ncard = s.ncard + t.ncard :=
  Set.ncard_union_eq h (Set.toFinite s) (Set.toFinite t)

private lemma ncard_bij_eq {α : Type*} [Finite α] {s t : Set α}
    (toFun : α → α) (invFun : α → α)
    (hmap : ∀ x ∈ s, toFun x ∈ t)
    (hinv : ∀ y ∈ t, invFun y ∈ s)
    (hleft : ∀ x ∈ s, invFun (toFun x) = x)
    (hright : ∀ y ∈ t, toFun (invFun y) = y) :
    s.ncard = t.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun x => ⟨toFun x.1, hmap x.1 x.2⟩
      invFun := fun y => ⟨invFun y.1, hinv y.1 y.2⟩
      left_inv := fun x => Subtype.ext (hleft x.1 x.2)
      right_inv := fun y => Subtype.ext (hright y.1 y.2) }

end UniformForestsSeriesH1

open SimpleGraph Set OMA.S_opg_negative_association_in_uniform_forests UniformForestsSeriesH1 in
theorem OMA.solution : OMA.R_opg_negative_association_in_uniform_forests_R2.H1 := by
  classical
  intro V _ G e f he hf hne hser
  have hser' : ∀ C ⊆ G.edgeSet, Minimal (fun D => ¬ (fromEdgeSet D).IsAcyclic) C →
      (f ∈ C ↔ e ∈ C) := fun C hCG hCmin => (hser C hCG hCmin).symm
  let E' : Set (Sym2 V) := G.edgeSet \ {e, f}
  let T0 : Set (Set (Sym2 V)) := {F | F ⊆ E' ∧ (fromEdgeSet F).IsAcyclic}
  let T11 : Set (Set (Sym2 V)) :=
    {F | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧ e ∈ F ∧ f ∈ F}
  let T10 : Set (Set (Sym2 V)) :=
    {F | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧ e ∈ F ∧ f ∉ F}
  let T01 : Set (Set (Sym2 V)) :=
    {F | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧ e ∉ F ∧ f ∈ F}
  let T00 : Set (Set (Sym2 V)) :=
    {F | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧ e ∉ F ∧ f ∉ F}
  have hT00_eq : T00 = T0 := by
    ext F
    simp only [T00, T0, E', mem_ofPred_eq, subset_sdiff, disjoint_insert_right,
      disjoint_singleton_right]
    tauto
  have hcard10 : T10.ncard = T0.ncard := by
    symm
    refine ncard_bij_eq (fun F => insert e F) (fun F => F \ {e}) ?_ ?_ ?_ ?_
    · rintro F ⟨hFE, hFac⟩
      refine ⟨insert_subset he (hFE.trans sdiff_subset),
        insert_left_acyclic G e f he hne hser hFE hFac, mem_insert e F, ?_⟩
      intro hfI
      rcases mem_insert_iff.mp hfI with hfe | hfF
      · exact hne hfe.symm
      · exact (hFE hfF).2 (by simp)
    · rintro F ⟨hFG, hFac, _, hfn⟩
      refine ⟨?_, isAcyclic_of_subset sdiff_subset hFac⟩
      intro x hx
      refine ⟨hFG hx.1, ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨hx.2, fun hxf => hfn (hxf ▸ hx.1)⟩
    · rintro F ⟨hFE, _⟩
      ext x
      simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨rfl | hxF, hne_x⟩
        · exact (hne_x rfl).elim
        · exact hxF
      · intro hxF
        exact ⟨Or.inr hxF, fun hxe => (hFE hxF).2 (by simp [hxe])⟩
    · rintro F ⟨_, _, heF, _⟩
      ext x
      simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
      constructor
      · rintro (rfl | ⟨hxF, _⟩)
        · exact heF
        · exact hxF
      · intro hxF
        by_cases hxe : x = e
        · exact Or.inl hxe
        · exact Or.inr ⟨hxF, hxe⟩
  have hcard01 : T01.ncard = T0.ncard := by
    symm
    refine ncard_bij_eq (fun F => insert f F) (fun F => F \ {f}) ?_ ?_ ?_ ?_
    · rintro F ⟨hFE, hFac⟩
      have hFE' : F ⊆ G.edgeSet \ {f, e} := by
        intro x hx
        have := hFE hx
        simp only [E', mem_sdiff, mem_insert_iff, mem_singleton_iff] at this ⊢
        tauto
      refine ⟨insert_subset hf (hFE.trans sdiff_subset),
        insert_left_acyclic G f e hf hne.symm hser' hFE' hFac, ?_, mem_insert f F⟩
      intro heI
      rcases mem_insert_iff.mp heI with hef | heF
      · exact hne hef
      · exact (hFE heF).2 (by simp)
    · rintro F ⟨hFG, hFac, hen, _⟩
      refine ⟨?_, isAcyclic_of_subset sdiff_subset hFac⟩
      intro x hx
      refine ⟨hFG hx.1, ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨fun hxe => hen (hxe ▸ hx.1), hx.2⟩
    · rintro F ⟨hFE, _⟩
      ext x
      simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨rfl | hxF, hnf_x⟩
        · exact (hnf_x rfl).elim
        · exact hxF
      · intro hxF
        exact ⟨Or.inr hxF, fun hxf => (hFE hxF).2 (by simp [hxf])⟩
    · rintro F ⟨_, _, _, hfF⟩
      ext x
      simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
      constructor
      · rintro (rfl | ⟨hxF, _⟩)
        · exact hfF
        · exact hxF
      · intro hxF
        by_cases hxf : x = f
        · exact Or.inl hxf
        · exact Or.inr ⟨hxF, hxf⟩
  have hcard11_le : T11.ncard ≤ T0.ncard := by
    let T11_img : Set (Set (Sym2 V)) := (fun F => F \ {e, f}) '' T11
    have hsub : T11_img ⊆ T0 := by
      rintro _ ⟨F, ⟨hFG, hFac, _, _⟩, rfl⟩
      exact ⟨sdiff_subset_sdiff_left hFG, isAcyclic_of_subset sdiff_subset hFac⟩
    have hrestore : ∀ F : Set (Sym2 V), e ∈ F → f ∈ F → insert e (insert f (F \ {e, f})) = F := by
      intro F heF hfF
      ext x
      simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
      constructor
      · rintro (rfl | rfl | ⟨hxF, _⟩)
        · exact heF
        · exact hfF
        · exact hxF
      · intro hxF
        by_cases hxe : x = e
        · exact Or.inl hxe
        · by_cases hxf : x = f
          · exact Or.inr (Or.inl hxf)
          · exact Or.inr (Or.inr ⟨hxF, fun h => h.elim hxe hxf⟩)
    have heq : T11.ncard = T11_img.ncard := by
      refine ncard_bij_eq (fun F => F \ {e, f}) (fun F => insert e (insert f F))
        (fun F hF => ⟨F, hF, rfl⟩) ?_ ?_ ?_
      · rintro _ ⟨F, hF, rfl⟩
        rwa [hrestore F hF.2.2.1 hF.2.2.2]
      · rintro F ⟨_, _, heF, hfF⟩
        exact hrestore F heF hfF
      · rintro _ ⟨F, ⟨_, _, heF, hfF⟩, rfl⟩
        rw [hrestore F heF hfF]
    rw [heq]
    exact Set.ncard_le_ncard hsub (Set.toFinite T0)
  have hNef : numForests G {e, f} = T11.ncard := by
    unfold numForests
    congr 1
    ext F
    simp only [T11, mem_ofPred_eq, insert_subset_iff, singleton_subset_iff]
  have hNe : numForests G {e} = T11.ncard + T0.ncard := by
    have hset : {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧ {e} ⊆ F} =
        T11 ∪ T10 := by
      ext F
      simp only [T11, T10, mem_union, mem_ofPred_eq, singleton_subset_iff]
      tauto
    have hdisj : Disjoint T11 T10 := Set.disjoint_left.mpr fun F h1 h2 => h2.2.2.2 h1.2.2.2
    rw [numForests, hset, ncard_union_disj hdisj, hcard10]
  have hNf : numForests G {f} = T11.ncard + T0.ncard := by
    have hset : {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧ {f} ⊆ F} =
        T11 ∪ T01 := by
      ext F
      simp only [T11, T01, mem_union, mem_ofPred_eq, singleton_subset_iff]
      tauto
    have hdisj : Disjoint T11 T01 := Set.disjoint_left.mpr fun F h1 h2 => h2.2.2.1 h1.2.2.1
    rw [numForests, hset, ncard_union_disj hdisj, hcard01]
  have hN0 : numForests G ∅ = T11.ncard + 3 * T0.ncard := by
    have hset : {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧ ∅ ⊆ F} =
        (T11 ∪ T10) ∪ (T01 ∪ T00) := by
      ext F
      simp only [T11, T10, T01, T00, mem_union, mem_ofPred_eq, empty_subset, and_true]
      tauto
    have hd1 : Disjoint (T11 ∪ T10) (T01 ∪ T00) := Set.disjoint_left.mpr fun F h1 h2 => by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> exact h2.2.2.1 h1.2.2.1
    have hd2 : Disjoint T11 T10 := Set.disjoint_left.mpr fun F h1 h2 => h2.2.2.2 h1.2.2.2
    have hd3 : Disjoint T01 T00 := Set.disjoint_left.mpr fun F h1 h2 => h2.2.2.2 h1.2.2.2
    rw [numForests, hset, ncard_union_disj hd1, ncard_union_disj hd2, ncard_union_disj hd3,
      hcard10, hcard01, hT00_eq]
    omega
  rw [hNef, hN0, hNe, hNf]
  nlinarith
