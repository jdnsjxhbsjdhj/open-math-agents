import OMAStatements.S_mo_424953
import Mathlib

-- Credit: @bigdegenenergy
open Set Topology
open OMA.S_mo_424953

universe u

namespace OMA.R_mo_424953_R1

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable def appendCoordinate (n : ℕ) : E n × ℝ ≃ₜ E (n + 1) where
  toFun p := WithLp.toLp _ (Fin.snoc (fun i => p.1 i) p.2)
  invFun v := (WithLp.toLp _ (Fin.init fun i => v i), v (Fin.last n))
  left_inv := by
    intro p
    apply Prod.ext
    · apply PiLp.ext
      intro i
      exact @Fin.snoc_castSucc n (fun _ => ℝ) p.2 (fun i => p.1 i) i
    · exact @Fin.snoc_last n (fun _ => ℝ) p.2 (fun i => p.1 i)
  right_inv := by
    intro v
    apply PiLp.ext
    exact fun i => congrFun (@Fin.snoc_init_self n (fun _ => ℝ) (fun j => v j)) i
  continuous_toFun := by
    apply (PiLp.continuous_toLp _ _).comp
    apply continuous_pi
    intro i
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using (continuous_snd : Continuous (Prod.snd : E n × ℝ → ℝ))
    | cast i =>
      simpa only [Fin.snoc_castSucc, Function.comp_def] using
        (PiLp.continuous_apply (p := 2) (β := fun _ : Fin n => ℝ) i).comp continuous_fst
  continuous_invFun := by
    apply Continuous.prodMk
    · apply (PiLp.continuous_toLp _ _).comp
      exact continuous_pi fun i => PiLp.continuous_apply (p := 2) (β := fun _ : Fin (n + 1) => ℝ) i.castSucc
    · exact PiLp.continuous_apply (p := 2) (β := fun _ : Fin (n + 1) => ℝ) (Fin.last n)

private theorem appendCoordinate_flat {n : ℕ} (p : E n × ℝ) :
    (∀ i : Fin (n + 1), n ≤ i.val → appendCoordinate n p i = 0) ↔ p.2 = 0 := by
  have hlast : appendCoordinate n p (Fin.last n) = p.2 := @Fin.snoc_last n (fun _ => ℝ) p.2 (fun i => p.1 i)
  constructor
  · intro h
    rw [← hlast]
    exact h (Fin.last n) le_rfl
  · intro h i hi
    have : i = Fin.last n := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
    simpa only [this, hlast] using h

private theorem euclideanNeighborhood {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    ∃ S : Set M, IsOpen S ∧ x ∈ S ∧ S ⊆ U ∧ Nonempty (S ≃ₜ E n) := by
  let e := (chartAt (E n) x).restr U
  have hxs : x ∈ e.source := by
    rw [OpenPartialHomeomorph.restr_source' _ _ hU]
    exact ⟨mem_chart_source _ _, hx⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hxs)
  let b : OpenPartialHomeomorph (E n) (E n) := OpenPartialHomeomorph.univBall (e x) r
  have hb : b.target ⊆ e.target := by
    simpa only [b, OpenPartialHomeomorph.univBall_target _ hr] using hball
  let l := b.trans e.symm
  have hls : l.source = univ := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.univBall_source]
    exact inter_eq_left.mpr fun y hy => hb (b.map_source (by simp [b]))
  have hxlt : x ∈ l.target := by
    have h0 : (0 : E n) ∈ l.source := by rw [hls]; trivial
    have hl0 : l 0 = x := by
      rw [OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.univBall_apply_zero]
      exact e.left_inv hxs
    simpa only [hl0] using l.map_source h0
  refine ⟨l.target, l.open_target, hxlt, ?_, ⟨?_⟩⟩
  · intro y hy
    have hys : y ∈ e.source := hy.1
    rw [OpenPartialHomeomorph.restr_source' _ _ hU] at hys
    exact hys.2
  · exact l.toHomeomorphSourceTarget.symm.trans
      ((Homeomorph.setCongr hls).trans (Homeomorph.Set.univ _))

private theorem flat_of_local_extensions {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] (g : M → E (n + 1))
    (hg : ∀ x : M, ∃ (U : Set M), IsOpen U ∧ x ∈ U ∧
      ∃ k : U × ℝ → E (n + 1), IsOpenEmbedding k ∧ ∀ z : U, k (z, 0) = g z) :
    IsLocallyFlatImmersion n g := by
  intro x
  obtain ⟨U, hU, hx, k, hk, hk0⟩ := hg x
  obtain ⟨S, hS, hxS, hSU, ⟨c⟩⟩ := euclideanNeighborhood (n := n) hU hx
  let F : S × ℝ → E (n + 1) := k ∘ Prod.map (Set.inclusion hSU) id
  have hF : IsOpenEmbedding F :=
    hk.comp ((IsOpenEmbedding.inclusion hSU (hS.preimage continuous_subtype_val)).prodMap
      (Homeomorph.refl ℝ).isOpenEmbedding)
  have hF0 (s : S) : F (s, 0) = g s := hk0 (Set.inclusion hSU s)
  let W : TopologicalSpace.Opens (E (n + 1)) := ⟨range F, hF.isOpen_range⟩
  let A : W ≃ₜ S × ℝ := hF.isEmbedding.toHomeomorph.symm
  let C : S × ℝ ≃ₜ E (n + 1) :=
    (c.prodCongr (Homeomorph.refl ℝ)).trans (appendCoordinate n)
  refine ⟨S, hS, hxS, ?_, fun z => ⟨W, A.trans C, ⟨(z, 0), hF0 z⟩, ?_⟩⟩
  · simpa only [Function.comp_def, hF0] using hF.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  · intro y
    have hA (p : S × ℝ) : A ⟨F p, mem_range_self p⟩ = p :=
      hF.isEmbedding.toHomeomorph_symm_apply p
    have hFA : F (A y) = y.val := congrArg Subtype.val (A.symm_apply_apply y)
    change y.val ∈ range (fun s : S => g s) ↔
      ∀ i : Fin (n + 1), n ≤ i.val → appendCoordinate n (c (A y).1, (A y).2) i = 0
    rw [appendCoordinate_flat]
    constructor
    · rintro ⟨s, hs⟩
      have hy' : y = ⟨F (s, 0), mem_range_self (s, 0)⟩ :=
        Subtype.ext ((hF0 s).trans hs).symm
      rw [hy', hA]
    · intro hy
      exact ⟨(A y).1, (hF0 (A y).1).symm.trans (by rw [← hy, Prod.eta]; exact hFA)⟩

private def CollaredAt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (x : X) : Prop :=
  ∃ (U : Set X), IsOpen U ∧ x ∈ U ∧
    ∃ k : U × ℝ → Y, IsOpenEmbedding k ∧ ∀ z : U, k (z, 0) = f z

private theorem isOpen_collaredAt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : IsOpen {x | CollaredAt f x} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨U, hU, hx, k, hk, h0⟩
  exact Filter.mem_of_superset (hU.mem_nhds hx) fun y hy => ⟨U, hU, hy, k, hk, h0⟩

private theorem collared_comp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {a : X → Y} (ha : IsOpenEmbedding a) {f : Y → Z} {x : X}
    (h : CollaredAt f (a x)) : CollaredAt (f ∘ a) x := by
  obtain ⟨U, hU, hx, k, hk, h0⟩ := h
  let V := a ⁻¹' U
  have hV : IsOpen V := hU.preimage ha.continuous
  let m : MapsTo a V U := fun _ hy => hy
  refine ⟨V, hV, hx, k ∘ Prod.map (m.restrict a V U) id, ?_, fun z => h0 (m.restrict a V U z)⟩
  exact hk.comp ((ha.restrict m hV).prodMap (Homeomorph.refl ℝ).isOpenEmbedding)

private theorem collared_of_comp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {a : X → Y} (ha : IsOpenEmbedding a) {f : Y → Z} {x : X}
    (h : CollaredAt (f ∘ a) x) : CollaredAt f (a x) := by
  obtain ⟨V, hV, hx, k, hk, h0⟩ := h
  let b := ha.isEmbedding.homeomorphImage V
  refine ⟨a '' V, ha.isOpenMap V hV, ⟨x, hx, rfl⟩,
    k ∘ Prod.map b.symm id, ?_, fun z => ?_⟩
  · exact hk.comp (b.symm.isOpenEmbedding.prodMap (Homeomorph.refl ℝ).isOpenEmbedding)
  · have hz : a (b.symm z).val = z.val := congrArg Subtype.val (b.apply_symm_apply z)
    exact (h0 (b.symm z)).trans (congrArg f hz)

-- Relative tame approximation on an open sheet. See Ancel, Theorem 2.2.
-- Use a zero error bound at collared points and invariance of domain for the collars.
def H1 : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [ChartedSpace (E n) M]
      (U : Set M), IsOpen U →
      ∀ (f : U → E (n + 1)), IsEmbedding f →
        let collared (p : U → E (n + 1)) (x : U) : Prop :=
          ∃ (V : Set U), IsOpen V ∧ x ∈ V ∧
            ∃ k : V × ℝ → E (n + 1), IsOpenEmbedding k ∧ ∀ z : V, k (z, 0) = p z
        ∀ (r : U → ℝ), (∀ z, 0 < r z) →
          ∃ g : U → E (n + 1), IsEmbedding g ∧ (∀ z, collared g z) ∧
            (∀ z, dist (g z) (f z) ≤ r z) ∧ (∀ z, collared f z → g z = f z)

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (E 0) M],
    ∃ g : M → E (0 + 1), IsLocallyFlatImmersion 0 g

-- Smooth immersion existence in dimensions one and two.
open scoped Manifold ContDiff in
def H3 : Prop :=
  ∀ (n : ℕ), 0 < n → n < 3 →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (E n) M],
      ∃ smoothCharts : ChartedSpace (E n) M,
        letI : ChartedSpace (E n) M := smoothCharts
        ∃ (_ : IsManifold 𝓘(ℝ, E n) ∞ M), ∃ g : M → E (n + 1),
          Manifold.IsImmersionOfComplement ℝ 𝓘(ℝ, E n) 𝓘(ℝ, E (n + 1)) ∞ g

section
private theorem patch_sheet {n : ℕ} (approximate : H1) (hn : 3 ≤ n)
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (E n) M]
    {J : Type*} [Finite J] (K : J → Set M) (hK : ∀ j, IsCompact (K j))
    (j₀ : J) (f : M → E (n + 1)) (hf : Continuous f) (hfK : ∀ j, InjOn f (K j)) :
    ∃ g : M → E (n + 1), Continuous g ∧ (∀ j, InjOn g (K j)) ∧
      (∀ x ∈ interior (K j₀), CollaredAt g x) ∧
      (∀ x, CollaredAt f x → CollaredAt g x) := by
  classical
  let U := interior (K j₀)
  have hU : IsOpen U := isOpen_interior
  let F : U → E (n + 1) := f ∘ Subtype.val
  let : CompactSpace (K j₀) := isCompact_iff_compactSpace.mp (hK j₀)
  have hFK : IsEmbedding (fun z : K j₀ => f z) :=
    ((hf.comp continuous_subtype_val).isClosedEmbedding
      (fun a b hab => Subtype.ext (hfK j₀ a.property b.property hab))).isEmbedding
  have hF : IsEmbedding F :=
    hFK.comp (IsEmbedding.inclusion interior_subset)
  -- Prevent a modified point from meeting any fixed point in the same compact sheet.
  have radius (z : U) : ∃ r : ℝ, 0 < r ∧
      ∀ j, z.val ∈ K j → ∀ y ∈ K j \ U, r < dist (f z) (f y) := by
    let V : Set (E (n + 1)) :=
      ⋂ j : {j : J // z.val ∈ K j}, (f '' (K j.val \ U))ᶜ
    have hV : IsOpen V :=
      isOpen_iInter_of_finite fun j => (((hK j.val).diff hU).image hf).isClosed.isOpen_compl
    have hzV : f z ∈ V := by
      refine mem_iInter.mpr fun j => ?_
      rintro ⟨y, hy, heq⟩
      exact hy.2 (hfK j.val hy.1 j.property heq ▸ z.property)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV (f z) hzV
    refine ⟨r / 2, by linarith, fun j hz y hy => ?_⟩
    have hb : f y ∉ Metric.ball (f z) r := fun h =>
      (mem_iInter.mp (hball h) ⟨j, hz⟩) ⟨y, hy, rfl⟩
    rw [Metric.mem_ball, dist_comm, not_lt] at hb
    linarith
  choose r hr hr_sep using radius
  obtain ⟨G, hG, hGflat, hGdist, hGfix⟩ := approximate n hn M U hU F hF r hr
  let g : M → E (n + 1) := fun y => if hy : y ∈ U then G ⟨y, hy⟩ else f y
  have inside (y : U) : g y = G y := dif_pos y.property
  have outside {y : M} (hy : y ∉ U) : g y = f y := dif_neg hy
  have sep {x y : M} (hx : x ∈ U) (j : J) (hxj : x ∈ K j) (hy : y ∈ K j \ U) :
      dist (g x) (f x) < dist (f x) (f y) := by
    rw [inside (⟨x, hx⟩ : U)]
    exact (hGdist ⟨x, hx⟩).trans_lt (hr_sep ⟨x, hx⟩ j hxj y hy)
  refine ⟨g, continuous_iff_continuousAt.mpr fun x => ?_, fun j x hx y hy eq => ?_, ?_, ?_⟩
  · by_cases hx : x ∈ U
    · apply (hU.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, hx⟩)).mp
      have eq : g ∘ (Subtype.val : U → M) = G := funext inside
      rw [eq]
      exact hG.continuous.continuousAt
    · rw [Metric.continuousAt_iff']
      intro ε hε
      have hnear : ∀ᶠ y in 𝓝 x, dist (f y) (f x) < ε / 2 :=
        Metric.continuousAt_iff'.mp hf.continuousAt (ε / 2) (by linarith)
      by_cases hxK : x ∈ K j₀
      · filter_upwards [hnear] with y hy
        rw [outside hx]
        by_cases hyU : y ∈ U
        · have hsep := sep hyU j₀ (interior_subset hyU) ⟨hxK, hx⟩
          linarith [dist_triangle (g y) (f y) (f x)]
        · rw [outside hyU]
          linarith
      · filter_upwards [hnear, (hK j₀).isClosed.isOpen_compl.mem_nhds hxK] with y hy hyK
        rw [outside hx, outside (fun h => hyK (interior_subset h))]
        linarith
  · have cross {a b : M} (ha : a ∈ K j) (hb : b ∈ K j)
        (haU : a ∈ U) (hbU : b ∉ U) (hab : g a = g b) : False := by
      have hs := sep haU j ha ⟨hb, hbU⟩
      rw [hab, outside hbU, dist_comm (f b) (f a)] at hs
      exact lt_irrefl _ hs
    by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
    · have e : (⟨x, hxU⟩ : U) = ⟨y, hyU⟩ := hG.injective
        ((inside ⟨x, hxU⟩).symm.trans (eq.trans (inside ⟨y, hyU⟩)))
      exact congrArg Subtype.val e
    · exact (cross hx hy hxU hyU eq).elim
    · exact (cross hy hx hyU hxU eq.symm).elim
    · exact hfK j hx hy ((outside hxU).symm.trans (eq.trans (outside hyU)))
  · intro x hx
    have eq : g ∘ (Subtype.val : U → M) = G := funext inside
    apply collared_of_comp hU.isOpenEmbedding_subtypeVal (x := ⟨x, hx⟩)
    rw [eq]
    exact hGflat _
  · intro x hx
    let V : Set M := {z | CollaredAt f z}
    have hV := isOpen_collaredAt f
    have eq : g ∘ (Subtype.val : V → M) = f ∘ Subtype.val := by
      funext z
      by_cases hz : z.val ∈ U
      · exact (inside ⟨z, hz⟩).trans
          (hGfix ⟨z, hz⟩ (collared_comp hU.isOpenEmbedding_subtypeVal z.property))
      · exact outside hz
    apply collared_of_comp hV.isOpenEmbedding_subtypeVal (x := ⟨x, hx⟩)
    rw [eq]
    exact collared_comp hV.isOpenEmbedding_subtypeVal hx

private theorem collared_approximation {n : ℕ} (approximate : H1) (hn : 3 ≤ n)
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ChartedSpace (E n) M] {f : M → E (n + 1)}
    (hf : IsTopologicalImmersion f) : ∃ g : M → E (n + 1), ∀ x, CollaredAt g x := by
  classical
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (E n) M
  choose V hV hxV hVf using hf
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact ((hV x).isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, hxV x⟩)).mp
      (hVf x).continuous.continuousAt
  choose K hK hxK hKV using fun x => exists_compact_subset (hV x) (hxV x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (K x))
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x, hxK x⟩)
  let J := ↥t
  let L : J → Set M := fun j => K j
  have invariant (s : Finset J) :
      ∃ g : M → E (n + 1), Continuous g ∧ (∀ j : J, InjOn g (L j)) ∧
        ∀ j ∈ s, ∀ x ∈ interior (L j), CollaredAt g x := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨f, hcont, fun j x hx y hy e => ?_, by simp⟩
      exact congrArg Subtype.val
        ((hVf j).injective (a₁ := ⟨x, hKV j hx⟩) (a₂ := ⟨y, hKV j hy⟩) e)
    | insert j s hj ih =>
      obtain ⟨p, hp, hpK, hps⟩ := ih
      obtain ⟨g, hg, hgK, hgj, hold⟩ :=
        patch_sheet approximate hn L (fun i => hK i) j p hp hpK
      refine ⟨g, hg, hgK, fun i hi x hx => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hgj x hx
      · exact hold x (hps i his x hx)
  obtain ⟨g, _, _, hg⟩ := invariant Finset.univ
  refine ⟨g, fun x => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (ht (mem_univ x))
  obtain ⟨hj', hx⟩ := mem_iUnion.mp hj
  exact hg ⟨j, hj'⟩ (Finset.mem_univ _) x hx

end
open scoped Manifold ContDiff

private theorem collared_in_charts {n : ℕ} {M : Type u} [TopologicalSpace M]
    {f : M → E (n + 1)} {x : M}
    (d : OpenPartialHomeomorph M (E n))
    (e : OpenPartialHomeomorph (E (n + 1)) (E (n + 1)))
    (c : E n × ℝ ≃ₜ E (n + 1))
    (hxd : x ∈ d.source) (hsource : MapsTo f d.source e.source)
    (hform : ∀ v ∈ d.target, e (f (d.symm v)) = c (v, 0)) : CollaredAt f x := by
  have hd : d x ∈ d.target := d.map_source hxd
  let O : Set (E n × ℝ) := (Prod.fst ⁻¹' d.target) ∩ (c ⁻¹' e.target)
  have hO : IsOpen O :=
    (d.open_target.preimage continuous_fst).inter (e.open_target.preimage c.continuous)
  have hxO : (d x, 0) ∈ O := by
    refine ⟨hd, ?_⟩
    change c (d x, 0) ∈ e.target
    rw [← hform _ hd, d.left_inv hxd]
    exact e.map_source (hsource hxd)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO (d x, 0) hxO
  let V := Metric.ball (d x) r
  let U := d.symm '' V
  have box (v : E n) (s : ℝ) (hv : v ∈ V) (hs : s ∈ Metric.ball (0 : ℝ) r) :
      (v, s) ∈ O := by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt_iff.mpr ⟨hv, hs⟩
  have hV : V ⊆ d.target := fun v hv => (box v 0 hv (Metric.mem_ball_self hr)).1
  let b : V ≃ₜ U := d.symm.homeomorphOfImageSubsetSource hV rfl
  have hx : x ∈ U := ⟨d x, Metric.mem_ball_self hr, d.left_inv hxd⟩
  let t : OpenPartialHomeomorph ℝ ℝ := OpenPartialHomeomorph.univBall 0 r
  have ht (a : ℝ) : t a ∈ Metric.ball 0 r := by
    rw [← OpenPartialHomeomorph.univBall_target 0 hr]
    exact t.map_source (by simp [t])
  let l : U × ℝ → E (n + 1) := c ∘ Prod.map (Subtype.val ∘ b.symm) t
  have hbOpen : IsOpenEmbedding (Subtype.val ∘ b.symm) :=
    (Metric.isOpen_ball : IsOpen V).isOpenEmbedding_subtypeVal.comp b.symm.isOpenEmbedding
  have hl : IsOpenEmbedding l :=
    c.isOpenEmbedding.comp (hbOpen.prodMap (t.isOpenEmbedding (by simp [t])))
  have hle (p : U × ℝ) : l p ∈ e.target :=
    (box (b.symm p.1) (t p.2) (b.symm p.1).property (ht p.2)).2
  let L : U × ℝ → e.target := Set.codRestrict l e.target hle
  have hL : IsOpenEmbedding L :=
    .of_isEmbedding_isOpenMap (hl.isEmbedding.codRestrict _ hle)
      (hl.isOpenMap.codRestrict hle)
  refine ⟨U, d.isOpen_image_symm_of_subset_target Metric.isOpen_ball hV, hx, e.symm ∘ l, ?_, ?_⟩
  · exact e.symm.isOpenEmbedding_restrict.comp hL
  · intro z
    have hz : d.symm (b.symm z).val = z.val := by
      change (b (b.symm z)).val = z.val
      exact congrArg Subtype.val (b.apply_symm_apply z)
    have hzs : z.val ∈ d.source := hz ▸ d.map_target (hV (b.symm z).property)
    change e.symm (c ((b.symm z).val, t 0)) = f z
    rw [show t 0 = 0 from OpenPartialHomeomorph.univBall_apply_zero 0 r,
      ← hform _ (hV (b.symm z).property), hz]
    exact e.left_inv (hsource hzs)

private theorem collared_of_smooth_immersion {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] {f : M → E (n + 1)}
    (hf : Manifold.IsImmersionOfComplement ℝ 𝓘(ℝ, E n) 𝓘(ℝ, E (n + 1)) ∞ f)
    (x : M) : CollaredAt f x := by
  let h := hf x
  refine collared_in_charts h.domChart h.codChart h.equiv.toHomeomorph
    h.mem_domChart_source h.mapsto_domChart_source_codChart_source fun v hv => ?_
  apply h.writtenInCharts
  simpa [OpenPartialHomeomorph.extend_target] using hv
private theorem small_carrier {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (E n) M] : Small.{0} M := by
  classical
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover
    (fun x : M => (chartAt (E n) x).source)
    (fun x => (chartAt (E n) x).open_source.mem_nhds (mem_chart_source _ _))
  let index := Fintype.equivFin ↥t
  apply small_of_surjective (f := fun p : Fin (Fintype.card ↥t) × E n =>
    (chartAt (E n) ((index.symm p.1).val)).symm p.2)
  intro x
  have hx : x ∈ ⋃ y ∈ t, (chartAt (E n) y).source := by rw [ht]; trivial
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
  exact ⟨(index ⟨y, hy⟩, chartAt (E n) y x), by simp [hxy]⟩

private theorem immersion_comp_homeomorph {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : Y → Z} (hf : IsTopologicalImmersion f) (e : X ≃ₜ Y) :
    IsTopologicalImmersion (f ∘ e) := by
  intro x
  obtain ⟨U, hU, hx, hemb⟩ := hf (e x)
  let b : (e ⁻¹' U) ≃ₜ U := e.subtype (fun _ => Iff.rfl)
  exact ⟨e ⁻¹' U, hU.preimage e.continuous, hx, hemb.comp b.isEmbedding⟩

private theorem flat_comp_homeomorph {n : ℕ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : Y → E (n + 1)}
    (hf : IsLocallyFlatImmersion n f) (e : X ≃ₜ Y) :
    IsLocallyFlatImmersion n (f ∘ e) := by
  intro x
  obtain ⟨U, hU, hx, hemb, hflat⟩ := hf (e x)
  let V := e ⁻¹' U
  let b : V ≃ₜ U := e.subtype (fun _ => Iff.rfl)
  refine ⟨V, hU.preimage e.continuous, hx, hemb.comp b.isEmbedding, fun z => ?_⟩
  obtain ⟨W, c, hz, hc⟩ := hflat (b z)
  have hr : range (fun a : V => f (e a)) = range (fun a : U => f a) := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨b a, rfl⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨v, hv⟩ := b.surjective a
      exact ⟨v, congrArg (fun w : U => f w) hv⟩
  exact ⟨W, c, hz, fun y => by rw [← hc, ← hr]; rfl⟩

private theorem small_solution (h1 : H1) (h2 : H2) (h3 : H3)
    (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ChartedSpace (E n) M]
    (himm : ∃ f : M → E (n + 1), IsTopologicalImmersion f) :
    ∃ g : M → E (n + 1), IsLocallyFlatImmersion n g := by
  cases n with
  | zero => exact h2 M
  | succ n =>
    by_cases hn : 3 ≤ n + 1
    · obtain ⟨f, hf⟩ := himm
      obtain ⟨g, hg⟩ := collared_approximation h1 hn hf
      exact ⟨g, flat_of_local_extensions g hg⟩
    · obtain ⟨smoothCharts, _, g, hg⟩ := h3 (n + 1) (Nat.succ_pos n) (by omega) M
      let : ChartedSpace (E (n + 1)) M := smoothCharts
      exact ⟨g, flat_of_local_extensions g (collared_of_smooth_immersion hg)⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_424953.main := by
  intro h1 h2 h3 n M _ _ _ _ _ himm
  let : Small.{0} M := small_carrier (n := n)
  let e := Shrink.homeomorph M
  let : T2Space (Shrink.{0} M) := e.t2Space
  let : SecondCountableTopology (Shrink.{0} M) := e.symm.secondCountableTopology
  let : CompactSpace (Shrink.{0} M) := e.compactSpace
  let : ChartedSpace (E n) (Shrink.{0} M) := e.chartedSpace
  obtain ⟨f, hf⟩ := himm
  obtain ⟨g, hg⟩ := small_solution h1 h2 h3 n (Shrink.{0} M)
    ⟨f ∘ e.symm, immersion_comp_homeomorph hf e.symm⟩
  exact ⟨g ∘ e, flat_comp_homeomorph hg e⟩

end OMA.R_mo_424953_R1
