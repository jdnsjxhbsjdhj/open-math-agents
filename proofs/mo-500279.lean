import OMAStatements.S_mo_500279

open OMA.S_mo_500279 Topology

namespace P500279

variable {D : Type} [TopologicalSpace D] [ConnectedSpace D] {m k : ℕ}

noncomputable def idx (g : Emb (Disks m D) (Disks k D)) (i : Fin m) : Fin k :=
  (g.1 ⟨i, Classical.arbitrary D⟩).1

lemma idx_const (g : Emb (Disks m D) (Disks k D)) (i : Fin m) (x : D) :
    (g.1 ⟨i, x⟩).1 = idx g i := by
  have c : Continuous (fun y : D => (g.1 ⟨i, y⟩).1) := by
    have h1 : Continuous (Sigma.fst : Disks k D → Fin k) :=
      continuous_sigma fun _ => continuous_const
    exact h1.comp (g.1.continuous.comp continuous_sigmaMk)
  exact PreconnectedSpace.constant inferInstance c

noncomputable def comp (g : Emb (Disks m D) (Disks k D)) (j : Fin k) :
    Emb (Σ _ : {i // idx g i = j}, D) D := by
  let ι : (Σ _ : {i // idx g i = j}, D) → Disks m D := fun z => ⟨z.1.1, z.2⟩
  have cι : Continuous ι := continuous_sigma fun s => continuous_sigmaMk (σ := fun _ : Fin m => D) (i := s.1)
  have oι : IsOpenMap ι := isOpenMap_sigma.2 fun s => isOpenMap_sigmaMk (σ := fun _ : Fin m => D) (i := s.1)
  have key : ∀ z, g.1 (ι z) = ⟨j, (g.1 (ι z)).2⟩ := fun z =>
    Sigma.ext ((idx_const g z.1.1 z.2).trans z.1.2) HEq.rfl
  have snd : Continuous (Sigma.snd : Disks k D → D) := continuous_sigma fun _ => continuous_id
  refine ⟨⟨fun z => (g.1 (ι z)).2, snd.comp (g.1.continuous.comp cι)⟩, ?_⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (snd.comp (g.1.continuous.comp cι)) ?_ ?_
  · rintro ⟨⟨a, ha⟩, x⟩ ⟨⟨b, hb⟩, y⟩ h
    change (g.1 (ι ⟨⟨a, ha⟩, x⟩)).2 = (g.1 (ι ⟨⟨b, hb⟩, y⟩)).2 at h
    have := g.2.injective ((key _).trans (h ▸ (key _).symm))
    simp only [ι, Sigma.mk.inj_iff] at this
    obtain ⟨rfl, h2⟩ := this
    rw [eq_of_heq h2]
  · intro U hU
    have e : (⇑(⟨fun z => (g.1 (ι z)).2, snd.comp (g.1.continuous.comp cι)⟩ : C(_, D))) '' U =
        (Sigma.mk (β := fun _ : Fin k => D) j) ⁻¹' (g.1 '' (ι '' U)) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨ι z, ⟨z, hz, rfl⟩, key z⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
        rw [key z] at h
        exact ⟨z, hz, eq_of_heq (Sigma.mk.inj_iff.1 h).2⟩
    change IsOpen ((⇑(⟨fun z => (g.1 (ι z)).2, snd.comp (g.1.continuous.comp cι)⟩ : C(_, D))) '' U)
    rw [e]
    exact (g.2.isOpenMap _ (oι _ hU)).preimage (continuous_sigmaMk (σ := fun _ : Fin k => D) (i := j))

noncomputable def glue (p : Σ f : Fin m → Fin k, ∀ j : Fin k, Emb (Σ _ : {i // f i = j}, D) D) :
    Emb (Disks m D) (Disks k D) := by
  obtain ⟨f, c⟩ := p
  let F : Disks m D → Disks k D := fun z => ⟨f z.1, (c (f z.1)).1 ⟨⟨z.1, rfl⟩, z.2⟩⟩
  have cF : Continuous F := continuous_sigma fun i =>
    (continuous_sigmaMk (σ := fun _ : Fin k => D) (i := f i)).comp
      ((c (f i)).1.continuous.comp
        (continuous_sigmaMk (σ := fun _ : {a // f a = f i} => D) (i := ⟨i, rfl⟩)))
  have move : ∀ (j : Fin k) (a : Fin m) (h : f a = j) (x : D),
      (c j).1 ⟨⟨a, h⟩, x⟩ = (c (f a)).1 ⟨⟨a, rfl⟩, x⟩ := by
    intro j a h x; subst h; rfl
  refine ⟨⟨F, cF⟩, IsOpenEmbedding.of_continuous_injective_isOpenMap cF ?_ ?_⟩
  · rintro ⟨a, x⟩ ⟨b, y⟩ h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    change f a = f b at h1
    have h3 : (c (f b)).1 ⟨⟨a, h1⟩, x⟩ = (c (f b)).1 ⟨⟨b, rfl⟩, y⟩ := by
      rw [move _ a h1]; exact eq_of_heq h2
    have := (c (f b)).2.injective h3
    simp only [Sigma.mk.inj_iff] at this
    obtain ⟨e1, e2⟩ := this
    have : a = b := congrArg Subtype.val e1
    subst this
    rw [eq_of_heq e2]
  · exact isOpenMap_sigma.2 fun i =>
      (isOpenMap_sigmaMk (σ := fun _ : Fin k => D) (i := f i)).comp
        ((c (f i)).2.isOpenMap.comp
          (isOpenMap_sigmaMk (σ := fun _ : {a // f a = f i} => D) (i := ⟨i, rfl⟩)))

noncomputable def E (m k : ℕ) : Emb (Disks m D) (Disks k D) ≃
    Σ f : Fin m → Fin k, ∀ j : Fin k, Emb (Σ _ : {i // f i = j}, D) D where
  toFun g := ⟨idx g, comp g⟩
  invFun := glue
  left_inv g := by
    apply Subtype.ext
    apply ContinuousMap.ext
    rintro ⟨i, x⟩
    refine Sigma.ext (idx_const g i x).symm (heq_of_eq ?_)
    rfl
  right_inv p := by
    obtain ⟨f, c⟩ := p
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext j
    apply Subtype.ext
    apply ContinuousMap.ext
    rintro ⟨⟨i, h⟩, x⟩
    change f i = j at h
    subst h
    change ((glue ⟨f, c⟩).1 ⟨i, x⟩).2 = (c (f i)).1 ⟨⟨i, rfl⟩, x⟩
    rfl

end P500279

theorem OMA.solution : type_of% @OMA.S_mo_500279.main := by
  intro D _ _
  refine ⟨P500279.E, fun m k g i x => ?_, fun m k f => ?_, fun m k n g g' h hh => ?_⟩
  · refine Sigma.ext (P500279.idx_const g i x) (heq_of_eq ?_)
    rfl
  · have e : {g : Emb (Disks m D) (Disks k D) | (P500279.E m k g).1 = f} =
        ⋂ i : Fin m, (fun g : Emb (Disks m D) (Disks k D) => g.1 ⟨i, Classical.arbitrary D⟩) ⁻¹'
          Set.range (Sigma.mk (β := fun _ : Fin k => D) (f i)) := by
      ext g
      rw [Set.mem_iInter]
      change P500279.idx g = f ↔ ∀ i, g.1 ⟨i, Classical.arbitrary D⟩ ∈
        Set.range (Sigma.mk (β := fun _ : Fin k => D) (f i))
      rw [funext_iff]
      refine forall_congr' fun i => ?_
      rw [Set.range_sigmaMk]
      rfl
    rw [e]
    exact isOpen_iInter_of_finite fun i => isOpenMap_sigmaMk.isOpen_range.preimage
      ((continuous_eval_const _).comp continuous_subtype_val)
  · funext i
    change (h.1 ⟨i, _⟩).1 = P500279.idx g' (P500279.idx g i)
    rw [hh]
    have : g.1 ⟨i, Classical.arbitrary D⟩ =
        ⟨P500279.idx g i, (g.1 ⟨i, Classical.arbitrary D⟩).2⟩ := rfl
    rw [this]
    exact P500279.idx_const g' _ _
