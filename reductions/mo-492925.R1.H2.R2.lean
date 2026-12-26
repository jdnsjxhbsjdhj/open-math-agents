import OMAReductions.R_mo_492925_R1

-- Reduction mo-492925.R1.H2.R2 of step mo-492925.R1.H2
-- Credit: @Falcury

namespace OMA.R_mo_492925_R1_H2_R2

/-
Fix compact subsets of the old charts whose interiors cover M. When
adding the i-th chart, treat its finitely many earlier overlaps in turn.
Postcompose its coordinates with a Euclidean change that corrects one
overlap and preserves the C¹ germs along every previous overlap. The
chain rule through an earlier chart verifies the interpolation premise
on the intersection of the correction and protection sets. Finally
restrict the charts to the interiors of the compact sets. No limit of
differentiable coordinate changes is needed.
-/
open OMA.S_mo_492925 (Covers DifferentiableTransitions)
open Set Filter Topology

/-- Countable shrinking inside the original charts. No regularity is asked
of the transition functions here. Use compact neighborhoods in Euclidean
coordinates, then Lindelöf on the covering by their interiors. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [Nonempty M] (A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))), Covers A →
    ∃ (e : ℕ → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (K : ℕ → Set M),
      (∀ i, e i ∈ A ∧ IsCompact (K i) ∧ K i ⊆ (e i).source) ∧
      ∀ x, ∃ i, x ∈ interior (K i)

/-- A relative interpolation problem for just one Euclidean coordinate
change w. The compact set D is protected. The new global coordinates u
must be C¹ in both directions along D, and compatible with w along K.
On the intersection the relevant compatibility is assumed in advance. -/
def H2 : Prop :=
  ∀ (n : ℕ) (w : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))),
    DifferentiableOn ℝ w w.source → DifferentiableOn ℝ w.symm w.target →
    ∀ K D : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → IsCompact D → K ⊆ w.source →
    (∀ y ∈ K ∩ D, ContDiffAt ℝ 1 w y ∧ ContDiffAt ℝ 1 w.symm (w y)) →
    ∃ u : (EuclideanSpace ℝ (Fin n)) ≃ₜ (EuclideanSpace ℝ (Fin n)),
      Differentiable ℝ u ∧ Differentiable ℝ u.symm ∧
      (∀ y ∈ D, ContDiffAt ℝ 1 u y ∧ ContDiffAt ℝ 1 u.symm (u y)) ∧
      ∀ y ∈ K, ContDiffAt ℝ 1 (w ∘ u.symm) (u y) ∧
        ContDiffAt ℝ 1 (u ∘ w.symm) (w y)

lemma sequence {X : Type} [Nonempty X] (P : ℕ → X → Prop)
    (R : ℕ → X → ℕ → X → Prop)
    (step : ∀ i (f : ℕ → X), (∀ j < i, P j (f j)) →
      (∀ j < i, ∀ k < j, R j (f j) k (f k)) →
      ∃ x, P i x ∧ ∀ j < i, R i x j (f j)) :
    ∃ f : ℕ → X, (∀ i, P i (f i)) ∧ ∀ i, ∀ j < i, R i (f i) j (f j) := by
  classical
  let z := Classical.arbitrary X
  let F (i : ℕ) (f : ∀ j, j < i → X) : X :=
    Classical.epsilon (fun x => P i x ∧ ∀ j (h : j < i), R i x j (f j h))
  let a := fun i => Nat.strongRecOn (motive := fun _ => X) i F
  have good (i : ℕ) : P i (a i) ∧ ∀ j < i, R i (a i) j (a j) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      let f := fun j => if j < i then a j else z
      have eq (j : ℕ) (hj : j < i) : f j = a j := if_pos hj
      obtain ⟨x,hx,hr⟩ := step i f (fun j hj => by rw [eq j hj]; exact (ih j hj).1)
        (fun j hj k hk => by
          rw [eq j hj,eq k (hk.trans hj)]
          exact (ih j hj).2 k hk)
      have recEq : a i = F i (fun j _ => a j) := Nat.strongRecOn_eq F i
      rw [recEq]
      have en : ∃ t, P i t ∧ ∀ j < i, R i t j (a j) :=
        ⟨x,hx,fun j hj => by rw [← eq j hj]; exact hr j hj⟩
      exact Classical.epsilon_spec en
  exact ⟨a, fun i => (good i).1,fun i => (good i).2⟩

section
variable {M E : Type} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a b c : OpenPartialHomeomorph M E} {x : M}

omit [NormedSpace ℝ E] in
lemma at_source (ha : x ∈ a.source) (hb : x ∈ b.source) :
    a x ∈ (a.symm.trans b).source := by
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨a.map_source ha, show a.symm (a x) ∈ b.source by rwa [a.left_inv ha]⟩

omit [NormedSpace ℝ E] in
lemma through (ha : x ∈ a.source) (hb : x ∈ b.source) (c : OpenPartialHomeomorph M E) :
    (a.symm.trans c : E → E) =ᶠ[𝓝 (a x)] (b.symm.trans c) ∘ (a.symm.trans b) := by
  filter_upwards [(a.symm.trans b).open_source.mem_nhds (at_source ha hb)] with y hy
  rw [OpenPartialHomeomorph.trans_source] at hy
  change c (a.symm y) = c (b.symm (b (a.symm y)))
  rw [b.left_inv hy.2]

lemma diff_chain (ha : x ∈ a.source) (hb : x ∈ b.source)
    (h : DifferentiableAt ℝ (a.symm.trans b) (a x))
    (k : DifferentiableAt ℝ (b.symm.trans c) (b x)) :
    DifferentiableAt ℝ (a.symm.trans c) (a x) := by
  apply DifferentiableAt.congr_of_eventuallyEq _ (through ha hb c)
  apply DifferentiableAt.comp _ _ h
  rwa [OpenPartialHomeomorph.trans_apply,a.left_inv ha]

lemma smooth_chain (ha : x ∈ a.source) (hb : x ∈ b.source)
    (h : ContDiffAt ℝ 1 (a.symm.trans b) (a x))
    (k : ContDiffAt ℝ 1 (b.symm.trans c) (b x)) :
    ContDiffAt ℝ 1 (a.symm.trans c) (a x) := by
  apply ContDiffAt.congr_of_eventuallyEq _ (through ha hb c)
  apply ContDiffAt.comp _ _ h
  rwa [OpenPartialHomeomorph.trans_apply,a.left_inv ha]

lemma smooth_self (ha : x ∈ a.source) : ContDiffAt ℝ 1 (a.symm.trans a) (a x) := by
  apply contDiffAt_id.congr_of_eventuallyEq
  filter_upwards [a.open_target.mem_nhds (a.map_source ha)] with y hy
  exact a.right_inv hy

omit [NormedSpace ℝ E] in
lemma post_source (a : OpenPartialHomeomorph M E) (u : E ≃ₜ E) :
    (a.trans u.toOpenPartialHomeomorph).source = a.source := by
  simp

end

set_option maxHeartbeats 1400000 in
lemma assembly (h₁ : H1) (h₂ : H2) (n : ℕ) (M : Type)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M]
    (A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))) (hc : Covers A) (ha : DifferentiableTransitions A A) :
    ∃ B : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))), Covers B ∧
      (∀ a ∈ B, ∀ b ∈ B, ContDiffOn ℝ 1 (a.symm.trans b) (a.symm.trans b).source) ∧
      DifferentiableTransitions A B ∧ DifferentiableTransitions B A := by
  classical
  obtain ⟨e,K,he,hK⟩ := h₁ n M A hc
  let : Nonempty (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) := ⟨e 0⟩
  let P := fun i (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) => K i ⊆ c.source ∧
    ∀ a ∈ A, ∀ x ∈ a.source, x ∈ c.source →
      DifferentiableAt ℝ (a.symm.trans c) (a x) ∧ DifferentiableAt ℝ (c.symm.trans a) (c x)
  let R := fun i (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) j (b : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) =>
    ∀ x ∈ K i ∩ K j, ContDiffAt ℝ 1 (c.symm.trans b) (c x) ∧
      ContDiffAt ℝ 1 (b.symm.trans c) (b x)
  have old (i : ℕ) : P i (e i) := by
    refine ⟨(he i).2.2,?_⟩
    intro a h x hx hy
    exact ⟨(ha a h (e i) (he i).1).differentiableAt
      ((a.symm.trans (e i)).open_source.mem_nhds (at_source hx hy)),
      (ha (e i) (he i).1 a h).differentiableAt
        (((e i).symm.trans a).open_source.mem_nhds (at_source hy hx))⟩
  have post (i : ℕ) (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (pc : P i c) (u : (EuclideanSpace ℝ (Fin n)) ≃ₜ (EuclideanSpace ℝ (Fin n)))
      (hu : Differentiable ℝ u) (hv : Differentiable ℝ u.symm) :
      P i (c.trans u.toOpenPartialHomeomorph) := by
    refine ⟨by rw [post_source]; exact pc.1, ?_⟩
    intro a h x hx hy
    rw [post_source] at hy
    obtain ⟨l,r⟩ := pc.2 a h x hx hy
    refine ⟨(hu _).comp (a x) l, ?_⟩
    change DifferentiableAt ℝ ((c.symm.trans a) ∘ u.symm) (u (c x))
    apply DifferentiableAt.comp _ _ (hv _)
    rwa [u.symm_apply_apply]
  have mutualDiff (i j : ℕ) (c b : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (pc : P i c) (pb : P j b) :
      DifferentiableOn ℝ (c.symm.trans b) (c.symm.trans b).source := by
    intro y hy
    rw [OpenPartialHomeomorph.trans_source] at hy
    have hcy := c.symm.map_source hy.1
    change c.symm y ∈ c.source at hcy
    obtain ⟨l,hl⟩ := hK (c.symm y)
    have hxl := (he l).2.2 (interior_subset hl)
    have dz := diff_chain hcy hxl (pc.2 (e l) (he l).1 _ hxl hcy).2
      (pb.2 (e l) (he l).1 _ hxl hy.2).1
    rw [c.right_inv hy.1] at dz
    exact dz.differentiableWithinAt
  have swap (i j : ℕ) (c b : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (h : R i c j b) : R j b i c :=
    fun x hx => (h x ⟨hx.2,hx.1⟩).symm
  have step (i : ℕ) (f : ℕ → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (pf : ∀ j < i, P j (f j))
      (rf : ∀ j < i, ∀ k < j, R j (f j) k (f k)) :
      ∃ c, P i c ∧ ∀ j < i, R i c j (f j) := by
    have all (s : Finset ℕ) (hs : ∀ j ∈ s, j < i) :
        ∃ c, P i c ∧ ∀ j ∈ s, R i c j (f j) := by
      induction s using Finset.induction_on with
      | empty => exact ⟨e i,old i,by simp⟩
      | @insert j s hj ih =>
        have ji := hs j (Finset.mem_insert_self _ _)
        have si (k : ℕ) (hk : k ∈ s) := hs k (Finset.mem_insert_of_mem hk)
        obtain ⟨c,pc,rc⟩ := ih si
        let w := c.symm.trans (f j)
        let L := K i ∩ K j
        let D := ⋃ k ∈ s, K i ∩ K k
        have ld : IsCompact L := (he i).2.1.inter (he j).2.1
        have dd : IsCompact D := s.isCompact_biUnion (fun k _ => (he i).2.1.inter (he k).2.1)
        have ds : D ⊆ K i := by
          intro x hx
          obtain ⟨k,hk,hx⟩ := mem_iUnion₂.mp hx
          exact hx.1
        have cl := ld.image_of_continuousOn (c.continuousOn.mono
          (show L ⊆ c.source from fun _ hx => pc.1 hx.1))
        have cd := dd.image_of_continuousOn (c.continuousOn.mono (ds.trans pc.1))
        have sub : c '' L ⊆ w.source := by
          rintro _ ⟨x,hx,rfl⟩
          exact at_source (pc.1 hx.1) ((pf j ji).1 hx.2)
        have already : ∀ y ∈ (c '' L) ∩ (c '' D),
            ContDiffAt ℝ 1 w y ∧ ContDiffAt ℝ 1 w.symm (w y) := by
          rintro _ ⟨⟨x,hx,rfl⟩,⟨z,hz,hzx⟩⟩
          have cx := pc.1 hx.1
          have ze : z = x := c.injOn (pc.1 (ds hz)) cx hzx
          subst z
          obtain ⟨k,hk,hit⟩ := mem_iUnion₂.mp hz
          have ki := si k hk
          have kj : R k (f k) j (f j) := by
            rcases lt_or_gt_of_ne (show k ≠ j from fun eq => hj (eq ▸ hk)) with h|h
            · exact swap _ _ _ _ (rf j ji k h)
            exact rf k ki j h
          have ck := rc k hk x hit
          have ab := kj x ⟨hit.2,hx.2⟩
          have fx := (pf k ki).1 hit.2
          have gx := (pf j ji).1 hx.2
          change ContDiffAt ℝ 1 (c.symm.trans (f j)) (c x) ∧
            ContDiffAt ℝ 1 ((f j).symm.trans c) (f j (c.symm (c x)))
          rw [c.left_inv cx]
          exact ⟨smooth_chain cx fx ck.1 ab.1, smooth_chain gx fx ab.2 ck.2⟩
        obtain ⟨u,hu,hv,keep,fix⟩ := h₂ n w (mutualDiff i j c (f j) pc (pf j ji))
          (mutualDiff j i (f j) c (pf j ji) pc) _ _ cl cd sub already
        refine ⟨_,post i c pc u hu hv,?_⟩
        intro k hk x hx
        have cx := pc.1 hx.1
        rcases Finset.mem_insert.mp hk with heq|hs'
        · subst k
          have atx := fix (c x) ⟨x,hx,rfl⟩
          change ContDiffAt ℝ 1 (w ∘ u.symm) (u (c x)) ∧
            ContDiffAt ℝ 1 (u ∘ w.symm) (f j x)
          rwa [show w (c x) = f j x by simp [w,c.left_inv cx]] at atx
        have ux := keep (c x) ⟨x,mem_iUnion₂.mpr ⟨k,hs',hx⟩,rfl⟩
        have fx := (pf k (si k hs')).1 hx.2
        obtain ⟨l,r⟩ := rc k hs' x hx
        change ContDiffAt ℝ 1 ((c.symm.trans (f k)) ∘ u.symm) (u (c x)) ∧
          ContDiffAt ℝ 1 (u ∘ ((f k).symm.trans c)) (f k x)
        constructor
        · apply ContDiffAt.comp _ _ ux.2
          rwa [u.symm_apply_apply]
        · apply ContDiffAt.comp _ _ r
          rw [OpenPartialHomeomorph.trans_apply,(f k).left_inv fx]
          exact ux.1
    simpa only [Finset.mem_range] using all (Finset.range i)
      (fun _ hj => Finset.mem_range.mp hj)
  obtain ⟨f,pf,rf⟩ := sequence P R step
  have pair (i j : ℕ) : R i (f i) j (f j) := by
    rcases lt_trichotomy i j with h|h|h
    · exact swap _ _ _ _ (rf j i h)
    · subst j
      intro x hx
      exact ⟨smooth_self ((pf i).1 hx.1),smooth_self ((pf i).1 hx.1)⟩
    exact rf i j h
  let b := fun i => (f i).restr (K i)
  have bs (i : ℕ) : (b i).source = (f i).source ∩ interior (K i) :=
    OpenPartialHomeomorph.restr_source _ _
  refine ⟨Set.range b,?_,?_,?_,?_⟩
  · apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i,hi⟩ := hK x
    exact mem_iUnion₂.mpr ⟨b i,⟨i,rfl⟩,by rw [bs]; exact ⟨(pf i).1 (interior_subset hi),hi⟩⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ y hy
    rw [OpenPartialHomeomorph.trans_source] at hy
    have xi := (b i).symm.map_source hy.1
    have xj : (b i).symm y ∈ (b j).source := hy.2
    rw [OpenPartialHomeomorph.symm_target,bs] at xi
    rw [bs] at xj
    have sm := (pair i j _ ⟨interior_subset xi.2,interior_subset xj.2⟩).1
    change ContDiffAt ℝ 1 ((b i).symm.trans (b j)) (b i ((b i).symm y)) at sm
    rw [(b i).right_inv hy.1] at sm
    exact sm.contDiffWithinAt
  · rintro a h _ ⟨i,rfl⟩ y hy
    rw [OpenPartialHomeomorph.trans_source] at hy
    have xi : a.symm y ∈ (b i).source := hy.2
    rw [bs] at xi
    have d := ((pf i).2 a h _ (a.symm.map_source hy.1) xi.1).1
    rw [a.right_inv hy.1] at d
    exact d.differentiableWithinAt
  · rintro _ ⟨i,rfl⟩ a h y hy
    rw [OpenPartialHomeomorph.trans_source] at hy
    have xi := (b i).symm.map_source hy.1
    rw [OpenPartialHomeomorph.symm_target,bs] at xi
    have d := ((pf i).2 a h _ hy.2 xi.1).2
    change DifferentiableAt ℝ ((b i).symm.trans a) (b i ((b i).symm y)) at d
    rw [(b i).right_inv hy.1] at d
    exact d.differentiableWithinAt

theorem main : H1 → H2 → OMA.R_mo_492925_R1.H2 := by
  intro h₁ h₂ n M _ _ _ A hc hd hnd
  haveI : Nonempty M := by
    by_contra h
    apply hnd
    refine ⟨∅,Set.empty_subset _,?_,by simp⟩
    exact Set.eq_univ_of_forall (fun x => (h ⟨x⟩).elim)
  exact assembly h₁ h₂ n M A hc hd

end OMA.R_mo_492925_R1_H2_R2
