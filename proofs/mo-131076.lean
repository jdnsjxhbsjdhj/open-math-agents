import OMAStatements.S_mo_131076

/-!
# Arbitrary lower semicontinuous regular genera, even with prescribed critical values
Source: https://mathoverflow.net/questions/131076/complex-morse-function-on-a-four-manifold
Credit: @Cameron-Lyons

For a holomorphic Morse function on a second countable complex surface,
the critical values are countable, and the genus on their complement is
lower semicontinuous. Conversely take ANY countable set of critical
values and any such profile, with values 0, 1, ... or infinity. One can
realize them with connected regular fibers and just one critical point
over each prescribed critical value. The surface need not be compact or
Stein. Without critical values the construction is simply a projection.
The realization concerns arbitrary complex surfaces, with no boundary.

Here are the classical geometric identifications and the application of
the formal theorem. First, genusGE really measures genus. An orientable
surface with k handles contains k disjoint punctured tori. Each carries
K₅: quotient the square grid by the kernel of (a,b) ↦ a+2b mod 5 and
delete a disk in one face. Small open neighborhoods of the compact edge
images provide the corridors, also in an ambient manifold. Use the same
corridor in both directions and tiny neighborhoods at the vertices.
Conversely the conditions give k disjoint compact connected images.
Enclose them in disjoint compact connected subsurfaces, using a smooth
cutoff and a regular superlevel in each neighborhood. Each subsurface
has positive genus. Otherwise draw in the plane and perturb to polygonal
general position while keeping independent edges disjoint, contradicting
the odd crossing parity for independent K₅ edges (A. Skopenkov, Invariants
of graph drawings in the plane, Lemma 1.4.3, arXiv:1805.10237).
Disjoint handles add by the usual intersection pairing. This explains
the definition without any differentiability requirement on the paths.

For the fixed levels take the nonsingular complex curve
  Y = {(z,w) : w² = sin(πz)},   V n = {|z| < n+1/2} in Y.
Over the closed disk the two sheets join at 2n+1 simple branch points.
The cover is connected and the boundary is connected by odd monodromy.
Lifting a triangulation with branch points as vertices gives Euler
characteristic 2-(2n+1) = 1-2n, hence genus n, unchanged on taking the
interior. These give exactly the levels required in main.

The formal proof below establishes persistence in submersion charts,
constancy precisely for relatively closed thresholds on connected sets
of regular values, simultaneous extension from a relative set, and the
open-domain realization with connected total space and fibers. It also
proves that points over a prescribed sequence can escape a compact
exhaustion. No assumption of local triviality over a regular value is made.

To prescribe critical values enumerate them without repetition. Take
the projection on the domain constructed below and blow up one point
in each listed fiber. In the infinite case use the escape conclusion with
an increasing compact exhaustion by interiors. The centers are closed
and locally finite, so ordinary point blow-ups can be made simultaneously.
The two charts give the base coordinate relative to its chosen value as
u and uv. There is precisely one nondegenerate critical point and all
other fibers are unchanged. This geometric last step is outside Lean.

For proper maps the usual Ehresmann argument gives constancy on connected
regular regions. For compact fibers with boundary also require the
boundary restriction to be submersive. Earlier discussion in the source
and the site note by @alecdibble cover properness and an example of a jump.
-/

namespace OMA.S_mo_131076

open Filter Set Metric Topology Manifold ContDiff

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X] {p : X → ℂ} {t : ℂ}
  {W : Set X} {x y z : X} {Y : Type} [TopologicalSpace Y] {V : ℕ → Set Y} {U : ℕ → Set ℂ}

/-! ## Transporting a finite drawing by sections through its vertices -/

/-- A germ of a section through x. Only the limit at t is needed. -/
def Through (p : X → ℂ) (t : ℂ) (x : X) (a : ℂ → X) : Prop :=
  Tendsto a (𝓝 t) (𝓝 x) ∧ ∀ᶠ r in 𝓝 t, p (a r) = r

def Movable (p : X → ℂ) (t : ℂ) (W : Set X) (x y : X) : Prop :=
  ∀ a b, Through p t x a → Through p t y b →
    ∀ᶠ r in 𝓝 t, JoinedIn (W ∩ fiber p r) (a r) (b r)

lemma Movable.trans (h : Movable p t W x y) (g : Movable p t W y z)
    (s : ∃ b, Through p t y b) : Movable p t W x z :=
  fun a c ha hc => s.elim fun b hb =>
    ((h a b ha hb).and (g b c hb hc)).mono fun _ e => e.1.trans e.2

lemma box_move {A : Set X} (hA : IsOpen A)
    (h : ∀ u ∈ A, ∀ v ∈ A, p u = p v → JoinedIn (W ∩ fiber p (p u)) u v)
    (hx : x ∈ A) (hy : y ∈ A) : Movable p t W x y := by
  intro a b ha hb
  filter_upwards [ha.1 (hA.mem_nhds hx),hb.1 (hA.mem_nhds hy),ha.2,hb.2]
    with r hra hrb ea eb
  simpa only [ea] using h (a r) hra (b r) hrb (ea.trans eb.symm)

/-! ## Submersion coordinates in Mathlib -/

lemma local_product (h : IsSubmersionAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) ω p x) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℂ F)
      (e : OpenPartialHomeomorph X (ℂ × F)) (c : OpenPartialHomeomorph ℂ ℂ),
      x ∈ e.source ∧ ∀ a ∈ e.source, p a ∈ c.source ∧ c (p a) = (e a).1 := by
  refine ⟨h.complement,inferInstance,inferInstance,
    h.domChart.transHomeomorph h.equiv.toHomeomorph,h.codChart,h.mem_domChart_source,
    fun a ha => ⟨h.source_subset_preimage_source ha,?_⟩⟩
  let φ := h.domChart.extend 𝓘(ℂ, ℂ × ℂ)
  have hφ : a ∈ φ.source := by simpa [φ] using ha
  have he := h.writtenInCharts (φ.map_source hφ)
  change h.codChart (p (φ.symm (φ a))) = (h.equiv (φ a)).1 at he
  rwa [φ.left_inv hφ] at he

lemma section_at (h : regular p t) (hx : x ∈ fiber p t) :
    ∃ a, Through p t x a := by
  obtain ⟨F,hF,hC,e,c,hx',he⟩ := local_product (h x hx)
  obtain ⟨hc,hc'⟩ := he x hx'
  change p x = t at hx
  subst t
  let g (r : ℂ) := (c r, (e x).2)
  have ht : Tendsto g (𝓝 (p x)) (𝓝 (e x)) := by
    have h0 : ContinuousAt g (p x) :=
      (c.continuousAt hc).prodMk continuousAt_const
    have hg : g (p x) = e x := Prod.ext hc' rfl
    simpa only [hg] using h0.tendsto
  refine ⟨e.symm ∘ g,?_,?_⟩
  · have h' := (e.continuousAt_symm (e.map_source hx')).tendsto.comp ht
    rwa [e.left_inv hx'] at h'
  · filter_upwards [ht (e.open_target.mem_nhds (e.map_source hx')),
      c.open_source.mem_nhds hc] with r hr hcr
    have hr' : g r ∈ e.target := hr
    change p (e.symm (g r)) = r
    obtain ⟨hp,hp'⟩ := he _ (e.map_target hr')
    apply c.injOn hp hcr
    rw [hp',e.right_inv hr']

/-! ## Convex slices provide the small boxes used for propagation -/

lemma nearby_box (h : regular p t) (hW : IsOpen W) (hx : x ∈ W ∩ fiber p t) :
    ∃ A : Set X, IsOpen A ∧ x ∈ A ∧
      ∀ u ∈ A, ∀ v ∈ A, p u = p v → JoinedIn (W ∩ fiber p (p u)) u v := by
  obtain ⟨F,hF,hC,e,c,hx',he⟩ := local_product (h x hx.2)
  let _ := NormedSpace.restrictScalars ℝ ℂ F
  have h' := e.isOpen_image_of_subset_source (hW.inter e.open_source) inter_subset_right
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (h'.mem_nhds
    (mem_image_of_mem e (show x ∈ W ∩ e.source from ⟨hx.1,hx'⟩)))
  let B := ball (e x) r
  refine ⟨e.source ∩ e ⁻¹' B,e.isOpen_inter_preimage isOpen_ball,
    ⟨hx',mem_ball_self hr⟩,?_⟩
  rintro u ⟨hu,hbu⟩ v ⟨hv,hbv⟩ huv
  let S := B ∩ ({c (p u)} ×ˢ (univ : Set F))
  have cu : e u ∈ S := ⟨hbu,(he u hu).2.symm,mem_univ _⟩
  have cv : e v ∈ S := ⟨hbv,((he v hv).2.symm.trans (congrArg c huv.symm)),mem_univ _⟩
  have hconv : Convex ℝ S :=
    (convex_ball _ _).inter ((convex_singleton _).prod convex_univ)
  have hc := (hconv.isPathConnected ⟨_,cu⟩).joinedIn _ cu _ cv
  have hs : S ⊆ e.target := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := hr' hy.1
    exact e.map_source ha.2
  have hj := hc.map_continuousOn (e.continuousOn_symm.mono hs)
  rw [e.left_inv hu,e.left_inv hv] at hj
  apply hj.mono
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨y,hy,rfl⟩ := hr' ha.1
  rw [e.left_inv hy.2]
  exact ⟨hy.1,c.injOn (he y hy.2).1 (he u hu).1 ((he y hy.2).2.trans ha.2.1)⟩

/-! ## A clopen argument along each edge -/

lemma propagate (h : regular p t) (hW : IsOpen W) (hj : JoinedIn (W ∩ fiber p t) x y) :
    Movable p t W x y := by
  obtain ⟨g,hg⟩ := hj
  simpa using PreconnectedSpace.induction₂' (fun i j => Movable p t W (g i) (g j))
    (fun i => by
      obtain ⟨A,ho,hA,hh⟩ := nearby_box h hW (hg i)
      filter_upwards [(ho.preimage g.continuous).mem_nhds hA] with j hj
        using ⟨box_move ho hh hA hj,box_move ho hh hj hA⟩)
    ⟨fun _ j _ a b => Movable.trans a b (section_at h (hg j).2)⟩ 0 1

/-! ## Lower semicontinuity at a single regular value -/

lemma persists (h : regular p t) (k : ℕ) (hg : genusGE (fiber p t) k) :
    ∀ᶠ z in 𝓝 t, genusGE (fiber p z) k := by
  obtain ⟨v,W,ho,hd,he⟩ := hg
  choose g hs using fun i a => section_at h (he i a a).source_mem.2
  have edges : ∀ᶠ z in 𝓝 t, ∀ i a b, JoinedIn (W i a b ∩ fiber p z) (g i a z) (g i b z) := by
    simp only [eventually_all]
    exact fun i a b => propagate h (ho i a b) (he i a b) _ _ (hs i a) (hs i b)
  exact edges.mono fun r h' => ⟨fun i a => g i a r,W,ho,hd,h'⟩

/-! ## Realizing the thresholds by an open domain in a product -/

lemma genusGE.map {X : Type} [TopologicalSpace X] {S : Set X} {T : Set Y} {k}
    (h : genusGE S k) {f : X → Y} {g : Y → X}
    (hf : Continuous f) (hg : Continuous g) (hm : MapsTo f S T)
    (hl : LeftInvOn g f S) : genusGE T k := by
  obtain ⟨v,W,ho,hd,he⟩ := h
  refine ⟨fun i a => f (v i a),fun i a b => g ⁻¹' W i a b,
    fun i a b => (ho i a b).preimage hg,fun i a b j c d h' => (hd i a b j c d h').preimage _,
    fun i a b => ((he i a b).map hf).mono ?_⟩
  rintro _ ⟨x,⟨hw,hx⟩,rfl⟩
  exact ⟨by simpa only [mem_preimage,hl hx],hm hx⟩

lemma realizes (hV : levels V) (hU : Antitone U) (h₀ : U 0 = univ)
    (t : ℂ) (k : ℕ) : genusGE (domain U V ∩ fiber Prod.fst t) k ↔ t ∈ U k := by
  refine ⟨fun h => ?_,fun ht => ((hV.2.2.2 k k).2 le_rfl).map (f := Prod.mk t)
    (continuous_const.prodMk continuous_id) continuous_snd
    (fun y hy => ⟨mem_iUnion.2 ⟨k,ht,hy⟩,rfl⟩) fun _ _ => rfl⟩
  by_contra hn
  cases k with
  | zero => exact hn (h₀.symm ▸ mem_univ _)
  | succ k =>
    have ht : MapsTo (Prod.snd : ℂ × Y → Y) (domain U V ∩ fiber Prod.fst t) (V k) := by
      rintro ⟨z,y⟩ ⟨hd,hz⟩
      change z = t at hz
      subst z
      obtain ⟨n,ha,hb⟩ := mem_iUnion.mp hd
      have hn' : n ≤ k := le_of_not_gt fun e => hn (hU e ha)
      exact hV.1 hn' hb
    exact Nat.not_succ_le_self k ((hV.2.2.2 _ _).1 (h.map continuous_snd
      (continuous_const.prodMk continuous_id) ht (g := Prod.mk t)
      fun _ h => Prod.ext (Eq.symm h.2) rfl))

/-! ## Connected fibers and total space -/

lemma vertical_paths (hV : levels V) (h₀ : U 0 = univ) (t : ℂ) :
    IsPathConnected (domain U V ∩ fiber Prod.fst t) := by
  obtain ⟨w,hw⟩ := (hV.2.2.1 0).nonempty
  refine ⟨(t,w),⟨mem_iUnion.mpr ⟨0,by simp [h₀],hw⟩,rfl⟩,?_⟩
  rintro ⟨z,y⟩ ⟨hd,hz⟩
  change z = t at hz
  subst z
  obtain ⟨n,hn,hy⟩ := mem_iUnion.mp hd
  have e := (hV.2.2.1 n).joinedIn w (hV.1 (Nat.zero_le _) hw) y hy
  apply (e.map (f := Prod.mk t) (continuous_const.prodMk continuous_id)).mono
  rintro _ ⟨y,hy',rfl⟩
  exact ⟨mem_iUnion.mpr ⟨n,hn,hy'⟩,rfl⟩

lemma whole_connected (hV : levels V) (h₀ : U 0 = univ) :
    IsPathConnected (domain U V) := by
  obtain ⟨w,hw⟩ := (hV.2.2.1 0).nonempty
  have center (t : ℂ) : (t,w) ∈ domain U V :=
    mem_iUnion.mpr ⟨0,by simp [h₀],hw⟩
  refine ⟨(0,w),center 0,?_⟩
  rintro ⟨t,y⟩ hd
  have e : JoinedIn (univ : Set ℂ) 0 t :=
    isPathConnected_univ.joinedIn _ (mem_univ _) _ (mem_univ _)
  have a : JoinedIn (domain U V) (0,w) (t,w) := by
    apply (e.map (f := fun z => (z,w)) (continuous_id.prodMk continuous_const)).mono
    rintro _ ⟨z,_,rfl⟩
    exact center z
  exact a.trans (((vertical_paths hV h₀ t).joinedIn _ ⟨center t,rfl⟩ _
    ⟨hd,rfl⟩).mono inter_subset_left)

/-! ## Noncompact fibers and locally finite choices of centers -/

lemma noncompact_slices [T2Space Y] (hV : levels V)
    (h₀ : U 0 = univ) (ho : ∀ n, IsOpen (U n)) (t : ℂ) :
    ¬IsCompact (domain U V ∩ fiber Prod.fst t) := by
  intro hc
  let S : Set Y := Prod.mk t ⁻¹' domain U V
  have he : Prod.snd '' (domain U V ∩ fiber Prod.fst t) = S := by
    ext y
    constructor
    · rintro ⟨⟨z,y⟩,⟨hd,hz⟩,rfl⟩
      change z = t at hz
      subst z
      exact hd
    · intro hy
      exact ⟨(t,y),⟨hy,rfl⟩,rfl⟩
  have hS : IsCompact S := he ▸ hc.image continuous_snd
  have hO : IsOpen S :=
    (isOpen_iUnion fun n => (ho n).prod (hV.2.1 n)).preimage
      (continuous_const.prodMk continuous_id)
  have cover : S ⊆ ⋃ n, V n := by
    intro y hy
    obtain ⟨n,_,hn⟩ := mem_iUnion.mp (show (t,y) ∈ domain U V from hy)
    exact mem_iUnion.mpr ⟨n,hn⟩
  obtain ⟨k,hk⟩ := hS.elim_directed_cover V hV.2.1 cover hV.1.directed_le
  obtain ⟨w,hw⟩ := (hV.2.2.1 0).nonempty
  have hw' : w ∈ S := mem_iUnion.mpr ⟨0,by simp [h₀],hw⟩
  have he' : V (k+1) ⊆ S :=
    (hV.2.2.1 (k+1)).isConnected.isPreconnected.subset_of_closure_inter_subset hO
      ⟨w,hV.1 (Nat.zero_le _) hw,hw'⟩ (by rw [hS.isClosed.closure_eq]; exact inter_subset_left)
  have h := (hV.2.2.2 (k+1) (k+1)).mpr le_rfl
  rw [Subset.antisymm (he'.trans hk) (hV.1 (Nat.le_succ _))] at h
  exact Nat.not_succ_le_self _ ((hV.2.2.2 k _).mp h)

lemma escape [T2Space Y] (hV : levels V) (h₀ : U 0 = univ) (ho : ∀ n, IsOpen (U n))
    (b : ℕ → ℂ) (K : ℕ → Set (ℂ × Y))
    (hk : ∀ n, IsCompact (K n)) (hs : ∀ n, K n ⊆ domain U V) :
    ∃ x : ℕ → ℂ × Y, ∀ n, x n ∈ domain U V ∧ (x n).1 = b n ∧ x n ∉ K n := by
  have h (n) : ∃ x ∈ domain U V ∩ fiber Prod.fst (b n), x ∉ K n := by
    by_contra! h'
    have e : domain U V ∩ fiber Prod.fst (b n) = K n ∩ fiber Prod.fst (b n) :=
      Subset.antisymm (fun x hx => ⟨h' x hx,hx.2⟩) (inter_subset_inter_left _ (hs n))
    apply noncompact_slices hV h₀ ho (b n)
    rw [e]
    exact (hk n).inter_right (isClosed_eq continuous_fst continuous_const)
  choose x hx' he using h
  exact ⟨x,fun n => ⟨(hx' n).1,(hx' n).2,he n⟩⟩

end OMA.S_mo_131076

theorem OMA.solution : type_of% @OMA.S_mo_131076.main := by
  refine ⟨?_,fun A D hm hz ho => ?_,?_⟩
  · intro M hM hC p
    refine ⟨fun _ h => OMA.S_mo_131076.persists h,fun A ha h => ⟨fun he k =>
      ⟨isOpen_iff_mem_nhds.2 fun t ht => Filter.univ_mem' fun s => mt (he _ t.2 _ s.2 k).2 ht⟩,
      fun hc s hs t ht k => ?_⟩⟩
    have := Subtype.preconnectedSpace ha
    rcases isClopen_iff.1 ⟨hc k,isOpen_iff_mem_nhds.2 fun s hs =>
      continuous_subtype_val.continuousAt.eventually
        (OMA.S_mo_131076.persists (h _ s.2) k hs)⟩ with e | e <;>
      exact (Set.ext_iff.1 e ⟨s,hs⟩).trans (Set.ext_iff.1 e ⟨t,ht⟩).symm
  · let B (k) := {z : ℂ | ∀ a : A, a.1 = z → a ∈ D k}
    refine ⟨fun k => interior (B k),fun i j h => interior_mono fun z hz a he => hm h (hz a he),
      by simp [B,hz],fun _ => isOpen_interior,fun k => ?_⟩
    obtain ⟨S,hS,he⟩ := isOpen_induced_iff.mp (ho k)
    ext a
    refine ⟨fun h => (interior_subset h : a.1 ∈ B k) a rfl,fun h => ?_⟩
    rw [← he] at h
    exact interior_maximal (show S ⊆ B k from fun z h' b hbe => by rwa [← he,Set.mem_preimage,hbe]) hS h
  · intro Y hY hT hC hM V hV U hU h₀ ho
    refine ⟨isOpen_iUnion fun n => (ho n).prod (hV.2.1 n),
      OMA.S_mo_131076.whole_connected hV h₀,fun x _ => ?_,OMA.S_mo_131076.escape hV h₀ ho,
      fun t => ⟨OMA.S_mo_131076.vertical_paths hV h₀ t,OMA.S_mo_131076.realizes hV hU h₀ t⟩⟩
    refine Manifold.IsSubmersionAt.mk_of_charts (ContinuousLinearEquiv.refl ℂ (ℂ × ℂ))
      (chartAt (ModelProd ℂ ℂ) x) (chartAt ℂ x.1)
      (mem_chart_source _ _) (mem_chart_source _ _)
      (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas x.1) ?_ ?_
    · rw [prodChartedSpace_chartAt]
      exact fun _ h => h.1
    · intro z _
      rw [prodChartedSpace_chartAt,chartAt_self_eq]
      rfl
