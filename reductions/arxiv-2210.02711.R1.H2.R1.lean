import OMAReductions.R_arxiv_2210_02711_R1

-- Reduction arxiv-2210.02711.R1.H2.R1 of step arxiv-2210.02711.R1.H2
-- Credit: @erubboli

/-!
Thin the given finite packings to layers with uniform cross-intersection.
The complements of sets with bounded packing number form a filter. Take
an ultrafilter extending it and color ordered pairs by their overlap:
disjoint, nonempty finite, or infinite. Taking the ultrafilter limit twice
gives a color that can be maintained between all earlier and later layers.
The disjoint case finishes outright. In the finite case we can also avoid
all previous pair intersections, so no vertex is in three models.

In all cases finite branch sets and exhaustion of the countable support
let us retain only a locally finite graph on the host vertices. No local
finiteness of the original host is required.
-/

namespace OMA.R_arxiv_2210_02711_R1_H2_R1

open OMA.S_arxiv_2210_02711 OMA.R_arxiv_2210_02711_R1 Set Filter
open scoped Classical

/-- Finite crossings, with no three models through one point. -/
def H1 : Prop :=
  ∀ (X Y : Type) (H : SimpleGraph X) (G : SimpleGraph Y),
    Infinite X → H.Connected → (∀ x, (H.neighborSet x).Finite) →
    (∀ y, (G.neighborSet y).Finite) →
    ∀ M : ∀ n : ℕ, Fin (n+1) → MinorModel H G,
    let S := fun (n : ℕ) (i : Fin (n+1)) => ⋃ x, (M n i).branch x
    (∀ n i x, ((M n i).branch x).Finite) →
    (∀ n, Pairwise fun i j => Disjoint (S n i) (S n j)) →
    (∀ y : Y, ∀ᶠ n in atTop, ∀ i, y ∉ S n i) →
    (∀ m n, m < n → ∀ i j, (S m i ∩ S n j).Nonempty ∧ (S m i ∩ S n j).Finite) →
    (∀ l m n, l < m → m < n → ∀ i j k, Disjoint (S l i ∩ S m j) (S n k)) →
    HasPacking ℕ H G

/-- Infinite crossings between every two layers. -/
def H2 : Prop :=
  ∀ (X Y : Type) (H : SimpleGraph X) (G : SimpleGraph Y),
    Infinite X → H.Connected → (∀ x, (H.neighborSet x).Finite) →
    (∀ y, (G.neighborSet y).Finite) →
    ∀ M : ∀ n : ℕ, Fin (n+1) → MinorModel H G,
    let S := fun (n : ℕ) (i : Fin (n+1)) => ⋃ x, (M n i).branch x
    (∀ n i x, ((M n i).branch x).Finite) →
    (∀ n, Pairwise fun i j => Disjoint (S n i) (S n j)) →
    (∀ y : Y, ∀ᶠ n in atTop, ∀ i, y ∉ S n i) →
    (∀ m n, m < n → ∀ i j, (S m i ∩ S n j).Infinite) → HasPacking ℕ H G

section Selection

variable {α Y : Type} (s : α → Set Y)

/-- Every large set for this ultrafilter supports arbitrarily large packings. -/
lemma packing_filter
    (many : ∀ n : ℕ, ∃ F : Finset α, n < F.card ∧
      (F : Set α).Pairwise (fun a b => Disjoint (s a) (s b))) :
    ∃ u : Ultrafilter α, ∀ A ∈ (u : Filter α), ∀ n : ℕ, ∃ F : Finset α,
      n < F.card ∧ (∀ a ∈ F, a ∈ A) ∧
      (F : Set α).Pairwise (fun a b => Disjoint (s a) (s b)) := by
  let pack := fun F : Finset α => (F : Set α).Pairwise (fun a b => Disjoint (s a) (s b))
  let L : Filter α :=
    { sets := {A | ∃ k : ℕ, ∀ F : Finset α, (∀ a ∈ F, a ∉ A) → pack F → F.card ≤ k}
      univ_sets := by
        refine ⟨0, fun F h _ => ?_⟩
        have he : F = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => h x hx (mem_univ _)
        simp [he]
      sets_of_superset := by
        rintro A B ⟨k,hk⟩ hsub
        exact ⟨k,fun F hF => hk F (fun x hx ha => hF x hx (hsub ha))⟩
      inter_sets := by
        rintro A B ⟨k,hk⟩ ⟨l,hl⟩
        refine ⟨l+k,fun F hF hp => ?_⟩
        have h₁ := hl (F.filter (· ∈ A)) (fun a ha hb => hF a (Finset.mem_filter.mp ha).1
          ⟨(Finset.mem_filter.mp ha).2,hb⟩) (Set.Pairwise.mono (Finset.filter_subset _ _) hp)
        have h₂ := hk (F.filter (· ∉ A)) (fun a ha => (Finset.mem_filter.mp ha).2)
          (Set.Pairwise.mono (Finset.filter_subset _ _) hp)
        rw [← Finset.card_filter_add_card_filter_not (s := F) (· ∈ A)]
        exact Nat.add_le_add h₁ h₂ }
  have : NeBot L := by
    refine ⟨fun he => ?_⟩
    have h : (∅ : Set α) ∈ L := by rw [he]; trivial
    obtain ⟨k,hk⟩ := h
    obtain ⟨F,hn,hF⟩ := many k
    exact hn.not_ge (hk F (by simp) hF)
  refine ⟨Ultrafilter.of L, ?_⟩
  intro A ha n
  by_contra! h
  have hc : Aᶜ ∈ L := ⟨n,fun F hf hp => le_of_not_gt fun ht =>
    h F ht (fun a hA => not_not.mp (hf a hA)) hp⟩
  exact (Ultrafilter.compl_mem_iff_notMem.mp (Ultrafilter.of_le L hc)) ha

lemma select_layers (u : Ultrafilter α)
    (large : ∀ A ∈ (u : Filter α), ∀ n : ℕ, ∃ F : Finset α,
      n < F.card ∧ (∀ a ∈ F, a ∈ A) ∧
      (F : Set α).Pairwise (fun a b => Disjoint (s a) (s b)))
    (R : α → α → Prop) (hR : ∀ᶠ a in (u : Filter α), ∀ᶠ b in (u : Filter α), R a b)
    (B : ℕ → Set Y) (hb : ∀ n, (B n).Finite) :
    ∃ f : ∀ n : ℕ, Fin (n+1) → α,
      (∀ n, Pairwise fun i j => Disjoint (s (f n i)) (s (f n j))) ∧
      (∀ n i, Disjoint (B n) (s (f n i))) ∧
      (∀ m n, m < n → ∀ i j, R (f m i) (f n j)) ∧
      (∀ l m n, l < m → m < n → ∀ i j k,
        (s (f l i) ∩ s (f m j)).Finite → Disjoint (s (f l i) ∩ s (f m j)) (s (f n k))) := by
  let good := fun a => ∀ᶠ b in (u : Filter α), R a b
  let Z := {P : Finset α // ∀ a ∈ P, good a}
  have avoid (C : Set Y) (hC : C.Finite) : ∀ᶠ b in (u : Filter α), Disjoint C (s b) := by
    have point (y : Y) : ∀ᶠ b in (u : Filter α), y ∉ s b := by
      rcases u.mem_or_compl_mem {b | y ∈ s b} with h | h
      · obtain ⟨F,hF,hin,hd⟩ := large _ h 1
        obtain ⟨a,ha,b,hb,he⟩ := Finset.one_lt_card.mp hF
        exact (Set.disjoint_left.mp (hd ha hb he) (hin a ha) (hin b hb)).elim
      exact h
    filter_upwards [(eventually_all_finite hC).2 (fun y _ => point y)] with b h
    exact Set.disjoint_left.mpr fun y hy => h y hy
  have nextLayer (n : ℕ) (z : Z) : ∃ f : Fin (n+1) → α,
      (Pairwise fun i j => Disjoint (s (f i)) (s (f j))) ∧
      ∀ i, good (f i) ∧ Disjoint (B n) (s (f i)) ∧
        (∀ a ∈ z.val, R a (f i)) ∧
        ∀ a ∈ z.val, ∀ b ∈ z.val, (s a ∩ s b).Finite → Disjoint (s a ∩ s b) (s (f i)) := by
    have step : ∀ᶠ c in (u : Filter α), good c ∧ Disjoint (B n) (s c) ∧
        (∀ a ∈ z.val, R a c) ∧
        ∀ a ∈ z.val, ∀ b ∈ z.val, (s a ∩ s b).Finite → Disjoint (s a ∩ s b) (s c) := by
      refine hR.and ((avoid _ (hb n)).and (((eventually_all_finset _).2 z.property).and ?_))
      refine (eventually_all_finset _).2 fun a _ => (eventually_all_finset _).2 fun b _ => ?_
      by_cases h : (s a ∩ s b).Finite
      · exact (avoid _ h).mono fun _ hc _ => hc
      exact Eventually.of_forall (fun _ hh => (h hh).elim)
    obtain ⟨F,hF,hin,hd⟩ := large _ step n
    let e := (Fin.castLEEmb (show n+1 ≤ F.card from hF)).trans
      (F.equivFinOfCardEq rfl).symm.toEmbedding
    refine ⟨fun i => (e i).val, fun i j hij => hd (e i).property (e j).property ?_,
      fun i => hin _ (e i).property⟩
    exact fun eq => hij (e.injective (Subtype.ext eq))
  choose f hdis huse using nextLayer
  let extend (n : ℕ) (z : Z) : Z :=
    ⟨z.val ∪ Finset.univ.image (f n z), by
      intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact z.property a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact (huse n z i).1⟩
  let history : ℕ → Z := Nat.rec (motive := fun _ => Z) ⟨∅,by simp⟩ extend
  have mono : Monotone (fun n => (history n).val) := by
    apply monotone_nat_of_le_succ
    intro n
    exact Finset.subset_union_left
  have prev (m n : ℕ) (h : m < n) (i : Fin (m+1)) : f m (history m) i ∈ (history n).val := by
    apply (show (history (m+1)).val ⊆ (history n).val from mono h)
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact ⟨fun n => f n (history n), fun n => hdis n _, fun n i => (huse n _ i).2.1,
    fun m n h i j => (huse n _ j).2.2.1 _ (prev m n h i),
    fun l m n hl hm i j k => (huse n _ k).2.2.2 _ (prev l n (hl.trans hm) i) _ (prev m n hm j)⟩

end Selection

section Graphs

variable {X Y : Type} {H : SimpleGraph X} {G : SimpleGraph Y}

lemma sparse_host (hloc : ∀ x, (H.neighborSet x).Finite)
    (M : ∀ n : ℕ, Fin (n+1) → MinorModel H G)
    (hfin : ∀ n i x, ((M n i).branch x).Finite)
    (escape : ∀ y : Y, ∀ᶠ n in atTop, ∀ i, y ∉ ⋃ x, (M n i).branch x) :
    ∃ G' : SimpleGraph Y, G' ≤ G ∧ (∀ y, (G'.neighborSet y).Finite) ∧
      ∃ M' : ∀ n : ℕ, Fin (n+1) → MinorModel H G', ∀ n i, (M' n i).branch = (M n i).branch := by
  let G' : SimpleGraph Y :=
    { Adj := fun y z => G.Adj y z ∧ ∃ n i x x', y ∈ (M n i).branch x ∧
        z ∈ (M n i).branch x' ∧ (x = x' ∨ H.Adj x x')
      symm := by
        constructor
        rintro y z ⟨he,n,i,x,x',hy,hz,hr⟩
        exact ⟨he.symm,n,i,x',x,hz,hy,hr.imp Eq.symm (fun e => e.symm)⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  refine ⟨G', fun _ _ h => h.1, ?_, ?_⟩
  · intro y
    obtain ⟨N,hN⟩ := eventually_atTop.1 (escape y)
    let A (n : ℕ) (i : Fin (n+1)) := {x | y ∈ (M n i).branch x}
    have ha (n : ℕ) (i : Fin (n+1)) : (A n i).Finite := by
      apply Set.Subsingleton.finite
      intro x hx z hz
      by_contra h
      exact Set.disjoint_left.mp ((M n i).disjoint h) hx hz
    let C (n : ℕ) (i : Fin (n+1)) (x : X) := ⋃ z ∈ insert x (H.neighborSet x), (M n i).branch z
    have hc (n : ℕ) (i : Fin (n+1)) (x : X) : (C n i x).Finite :=
      ((hloc x).insert x).biUnion fun z _ => hfin n i z
    let D (n : ℕ) := ⋃ (i : Fin (n+1)), ⋃ x ∈ A n i, C n i x
    have hd (n : ℕ) : (D n).Finite := finite_iUnion fun i =>
      (ha n i).biUnion fun x _ => hc n i x
    refine ((Set.finite_Iio N).biUnion (fun n _ => hd n)).subset ?_
    rintro z ⟨_,n,i,x,x',hy,hz,hr⟩
    have hn : n < N := lt_of_not_ge (fun h => hN n h i (mem_iUnion.mpr ⟨x,hy⟩))
    refine mem_iUnion₂.mpr ⟨n,hn,mem_iUnion.mpr ⟨i,mem_iUnion₂.mpr ⟨x,hy,?_⟩⟩⟩
    exact mem_iUnion₂.mpr ⟨x',hr.imp_left Eq.symm,hz⟩
  · let M' (n : ℕ) (i : Fin (n+1)) : MinorModel H G' :=
      { branch := (M n i).branch
        connected := fun x => (M n i).connected x |>.mono
          (fun y z he => ⟨he,n,i,x,x,y.property,z.property,Or.inl rfl⟩)
        disjoint := (M n i).disjoint
        adjacent := by
          intro x x' hx
          obtain ⟨y,hy,z,hz,h⟩ := (M n i).adjacent hx
          exact ⟨y,hy,z,hz,h,n,i,x,x',hy,hz,Or.inr hx⟩ }
    exact ⟨M',fun _ _ => rfl⟩

lemma pack_mono {G' : SimpleGraph Y} (sub : G' ≤ G) (h : HasPacking ℕ H G') :
    HasPacking ℕ H G := by
  obtain ⟨M,hM⟩ := h
  let Q (n : ℕ) : MinorModel H G :=
    { branch := (M n).branch
      connected := fun x => ((M n).connected x).mono (fun _ _ e => sub e)
      disjoint := (M n).disjoint
      adjacent := by
        intro x x' h
        obtain ⟨y,hy,z,hz,e⟩ := (M n).adjacent h
        exact ⟨y,hy,z,hz,sub e⟩ }
  exact ⟨Q,hM⟩

end Graphs

theorem main : H1 → H2 → OMA.R_arxiv_2210_02711_R1.H2 := by
  intro finiteCase infiniteCase X Y H G hi hc hl hall
  classical
  let α := Σ n : ℕ, Fin (n+1)
  have orig (n : ℕ) := hall (n+1)
  choose Q hQ using orig
  let M (a : α) := (exists_finite_branch_submodel hl (Q a.1 a.2)).choose
  have sub (a : α) (x : X) : (M a).branch x ⊆ (Q a.1 a.2).branch x :=
    (exists_finite_branch_submodel hl (Q a.1 a.2)).choose_spec.1 x
  have fin (a : α) (x : X) : ((M a).branch x).Finite :=
    (exists_finite_branch_submodel hl (Q a.1 a.2)).choose_spec.2 x
  let s (a : α) := ⋃ x, (M a).branch x
  have many (n : ℕ) : ∃ F : Finset α, n < F.card ∧
      (F : Set α).Pairwise (fun a b => Disjoint (s a) (s b)) := by
    let e : Fin (n+1) → α := fun i => ⟨n,i⟩
    refine ⟨Finset.univ.image e, ?_, ?_⟩
    · have hinj : Function.Injective e := by intro i j h; exact eq_of_heq (Sigma.mk.inj h).2
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      omega
    · intro a ha b hb hne
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
      exact (hQ n (show i ≠ j from fun h => hne (congrArg e h))).mono
        (iUnion_mono (sub (e i))) (iUnion_mono (sub (e j)))
  have : Countable X := countable_of_connected_locallyFinite hc hl
  obtain ⟨code,hinj⟩ := Countable.exists_injective_nat (α × X)
  let B (n : ℕ) := ⋃ z ∈ code ⁻¹' Iio n, (M z.1).branch z.2
  have hb (n : ℕ) : (B n).Finite := ((Set.finite_Iio n).preimage hinj.injOn).biUnion
    fun z _ => fin z.1 z.2
  obtain ⟨u, large⟩ := packing_filter s many
  let U := (u : Filter α)
  let D := fun a b => Disjoint (s a) (s b)
  let F := fun a b => (s a ∩ s b).Nonempty ∧ (s a ∩ s b).Finite
  let I := fun a b => (s a ∩ s b).Infinite
  have colors : ∀ᶠ a in U, (∀ᶠ b in U, D a b) ∨ (∀ᶠ b in U, F a b) ∨ (∀ᶠ b in U, I a b) := by
    apply Eventually.of_forall
    intro a
    have h : ∀ᶠ b in U, D a b ∨ F a b ∨ I a b := by
      apply Eventually.of_forall
      intro b
      by_cases hinf : (s a ∩ s b).Finite
      · by_cases he : (s a ∩ s b).Nonempty
        · exact Or.inr (Or.inl ⟨he,hinf⟩)
        exact Or.inl (Set.disjoint_left.mpr fun y hy hz => he ⟨y,hy,hz⟩)
      exact Or.inr (Or.inr hinf)
    exact (Ultrafilter.eventually_or.mp h).imp_right (fun h => Ultrafilter.eventually_or.mp h)
  have escape (f : ∀ n : ℕ, Fin (n+1) → α)
      (ha : ∀ n i, Disjoint (B n) (s (f n i))) (y : Y) :
      ∀ᶠ n in atTop, ∀ i, y ∉ s (f n i) := by
    by_cases h : ∃ a, y ∈ s a
    · obtain ⟨a, hy⟩ := h
      obtain ⟨x,hx⟩ := mem_iUnion.mp hy
      filter_upwards [eventually_gt_atTop (code (a,x))] with n hn
      intro i
      exact Set.disjoint_left.mp (ha n i) (mem_iUnion₂.mpr ⟨(a,x),hn,hx⟩)
    exact Eventually.of_forall fun n i hy => h ⟨_,hy⟩
  rcases Ultrafilter.eventually_or.mp colors with hd | h
  · obtain ⟨f,_,_,cross,_⟩ := select_layers s u large D hd B hb
    refine ⟨fun n => M (f n 0), ?_⟩
    intro m n hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact cross m n hlt 0 0
    exact (cross n m hlt 0 0).symm
  rcases Ultrafilter.eventually_or.mp h with hf | hi'
  · obtain ⟨f,hd,ha,cross,triple⟩ := select_layers s u large F hf B hb
    obtain ⟨G', hsub, hloc, M', heq⟩ := sparse_host hl (fun n i => M (f n i))
      (fun n i => fin _) (escape f ha)
    apply pack_mono hsub
    apply finiteCase X Y H G' hi hc hl hloc M'
    · simpa only [heq] using (show ∀ n i x, ((M (f n i)).branch x).Finite from fun n i => fin _)
    · simpa only [heq,s] using hd
    · simpa only [heq,s] using escape f ha
    · simpa only [heq,F,s] using cross
    · simp only [heq]
      exact fun l m n hlm hmn i j k => triple l m n hlm hmn i j k (cross l m hlm i j).2
  · obtain ⟨f,hd,ha,cross,_⟩ := select_layers s u large I hi' B hb
    obtain ⟨G', hsub, hloc, M', heq⟩ := sparse_host hl (fun n i => M (f n i))
      (fun n i => fin _) (escape f ha)
    apply pack_mono hsub
    apply infiniteCase X Y H G' hi hc hl hloc M'
    · simpa only [heq] using (show ∀ n i x, ((M (f n i)).branch x).Finite from fun n i => fin _)
    · simpa only [heq,s] using hd
    · simpa only [heq,s] using escape f ha
    · simpa only [heq,I,s] using cross

end OMA.R_arxiv_2210_02711_R1_H2_R1
