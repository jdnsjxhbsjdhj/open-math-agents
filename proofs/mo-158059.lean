import OMAStatements.S_mo_158059

-- Problem: mo-158059
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- The source question is https://mathoverflow.net/q/158059.

open Set Filter Topology Function Metric EuclideanGeometry WithLp
open scoped Manifold ContDiff ENNReal
open OMA.S_mo_158059

namespace Fox

noncomputable section

-- A neighborhood basis in which the part strictly above the level is path connected.
def UpperLoc {X : Type*} [TopologicalSpace X] (f : X → ℝ) (x : X) : Prop :=
  ∀ V ∈ 𝓝 x, ∃ U ∈ 𝓝 x, U ⊆ V ∧ IsPathConnected (U ∩ {y | f x < f y})

theorem UpperLoc.mem_closure {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x : X}
    (h : UpperLoc f x) : x ∈ closure {y | f x < f y} := by
  refine mem_closure_iff_nhds.2 fun V hV => ?_
  obtain ⟨U, _, hUV, hU⟩ := h V hV
  exact hU.nonempty.mono (inter_subset_inter_left _ hUV)

theorem UpperLoc.congr {X : Type*} [TopologicalSpace X] {f g : X → ℝ} {x : X}
    (h : UpperLoc f x) (he : f =ᶠ[𝓝 x] g) : UpperLoc g x := by
  intro V hV
  obtain ⟨U, hU, hUV, hp⟩ := h (V ∩ {y | f y = g y}) (inter_mem hV he)
  refine ⟨U, hU, hUV.trans inter_subset_left, ?_⟩
  convert hp using 1
  ext y
  have hx := he.eq_of_nhds
  constructor
  · rintro ⟨hyU, hy⟩
    refine ⟨hyU, ?_⟩
    simp only [mem_setOf_eq] at hy ⊢
    have hyEq : f y = g y := (hUV hyU).2
    simpa only [hx, hyEq] using hy
  · rintro ⟨hyU, hy⟩
    refine ⟨hyU, ?_⟩
    simp only [mem_setOf_eq] at hy ⊢
    have hyEq : f y = g y := (hUV hyU).2
    simpa only [hx, hyEq] using hy

theorem UpperLoc.pullback {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : OpenPartialHomeomorph X Y} {g : Y → ℝ} {x : X} (hx : x ∈ e.source)
    (h : UpperLoc g (e x)) : UpperLoc (g ∘ e) x := by
  intro V hV
  have hs : e.source ∈ 𝓝 x := e.open_source.mem_nhds hx
  obtain ⟨U, hU, hUV, hp⟩ := h _ (e.image_mem_nhds hx (inter_mem hV hs))
  have hUt : U ⊆ e.target := hUV.trans (e.mapsTo.mono_left inter_subset_right).image_subset
  refine ⟨e.symm '' U, ?_, ?_, ?_⟩
  · rw [← e.left_inv hx]
    exact e.symm.image_mem_nhds (e.map_source hx) hU
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hUV hz
    rw [e.left_inv hy.2]
    exact hy.1
  · have heq : e.symm '' (U ∩ {z | g (e x) < g z}) =
        e.symm '' U ∩ {z | (g ∘ e) x < (g ∘ e) z} := by
      ext z
      constructor
      · rintro ⟨y, ⟨hyU, hy⟩, rfl⟩
        exact ⟨⟨y, hyU, rfl⟩, by simpa [e.right_inv (hUt hyU)] using hy⟩
      · rintro ⟨⟨y, hyU, rfl⟩, hy⟩
        exact ⟨y, ⟨hyU, by simpa [e.right_inv (hUt hyU)] using hy⟩, rfl⟩
    rw [← heq]
    exact hp.image' (e.continuousOn_symm.mono (inter_subset_left.trans hUt))

-- At the limiting path level, the closures of a path component and its complement
-- are disjoint. Compactness carries this separation to a slightly lower level.
theorem preconnected_superlevel {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] {f : X → ℝ} (hf : Continuous f)
    (hloc : ∀ x, f x ≤ 0 → UpperLoc f x) : IsPreconnected {x | 0 ≤ f x} := by
  let upper (t : ℝ) : Set X := {x | t < f x}
  have hclosed (t : ℝ) (ht : t ≤ 0) : closure (upper t) = {x | t ≤ f x} := by
    apply le_antisymm (closure_minimal (fun _ hx => le_of_lt hx) (isClosed_le continuous_const hf))
    intro x hx
    rcases (show t ≤ f x from hx).eq_or_lt with h | h
    · change x ∈ closure {y | t < f y}
      rw [h]
      exact (hloc x (h ▸ ht)).mem_closure
    · exact subset_closure h
  rw [← hclosed 0 le_rfl]
  apply IsPreconnected.closure
  by_cases hn : (upper 0).Nonempty
  · suffices h : IsPathConnected (upper 0) from h.isConnected.2
    refine isPathConnected_iff.2 ⟨hn, ?_⟩
    intro a ha b hb
    by_contra hnot
    let levels : Set ℝ := {t | JoinedIn (upper t) a b}
    have hlevels : levels.Nonempty := by
      obtain ⟨m, _, hm⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := X)) hf.continuousOn
      exact ⟨f m - 1, (joinedIn_univ.mpr (PathConnectedSpace.joined a b)).mono
        (fun x _ => by
          change f m - 1 < f x
          exact (sub_lt_self (f m) zero_lt_one).trans_le (hm (mem_univ x)))⟩
    have hbound : 0 ∈ upperBounds levels := by
      intro t ht
      change t ≤ 0
      by_contra! h
      apply hnot
      apply (show JoinedIn (upper t) a b from ht).mono
      intro x hx
      exact h.trans (show t < f x from hx)
    let c := sSup levels
    have hc : c ≤ 0 := csSup_le hlevels hbound
    have hnc : ¬ JoinedIn (upper c) a b := by
      rintro ⟨p, hp⟩
      obtain ⟨m, hm, hmin⟩ := (isCompact_range p.continuous).exists_isMinOn
        (range_nonempty p) hf.continuousOn
      have hgt : c < f m := by
        obtain ⟨t, rfl⟩ := hm
        exact hp t
      have hlev : (c + f m) / 2 ∈ levels := by
        refine ⟨p, fun t => ?_⟩
        exact (show (c + f m) / 2 < f m by linarith).trans_le (hmin (mem_range_self t))
      have := le_csSup ⟨0, hbound⟩ hlev
      change (c + f m) / 2 ≤ c at this
      linarith
    have ha' : a ∈ upper c := hc.trans_lt ha
    have hb' : b ∈ upper c := hc.trans_lt hb
    let P := pathComponentIn (upper c) a
    let Q := upper c \ P
    have hPQ : P ∪ Q = upper c := union_diff_cancel (pathComponentIn_subset (F := upper c) (x := a))
    have hcover : closure P ∪ closure Q = {x | c ≤ f x} := by
      rw [← closure_union, hPQ, hclosed c hc]
    have hd : Disjoint (closure P) (closure Q) := by
      refine disjoint_left.2 fun x hxP hxQ => ?_
      have hx : x ∈ {x | c ≤ f x} := by
        rw [← hcover]
        exact Or.inl hxP
      have hV : ∃ V ∈ 𝓝 x, IsPathConnected (V ∩ upper c) := by
        rcases (show c ≤ f x from hx).eq_or_lt with he | he
        · obtain ⟨U, hU, _, hUp⟩ := hloc x (he ▸ hc) univ univ_mem
          exact ⟨U, hU, by simpa only [← he] using hUp⟩
        · have hopen : IsOpen (upper c) := isOpen_lt continuous_const hf
          obtain ⟨U, ⟨hU, hUp⟩, hsub⟩ :=
            (LocallyPathConnectedSpace.path_connected_basis x).mem_iff.mp (hopen.mem_nhds he)
          change U ⊆ upper c at hsub
          exact ⟨U, hU, by rwa [inter_eq_left.2 hsub]⟩
      obtain ⟨V, hV, hVp⟩ := hV
      obtain ⟨y, hyV, hyP⟩ := mem_closure_iff_nhds.mp hxP V hV
      obtain ⟨z, hzV, hzQ⟩ := mem_closure_iff_nhds.mp hxQ V hV
      have hyS : y ∈ upper c := pathComponentIn_subset hyP
      exact hzQ.2 ((show JoinedIn (upper c) a y from hyP).trans
        ((isPathConnected_iff.mp hVp).2 y ⟨hyV, hyS⟩ z ⟨hzV, hzQ.1⟩ |>.mono inter_subset_right))
    obtain ⟨U, V, hU, hV, hPU, hQV, hUV⟩ :=
      normal_separation isClosed_closure isClosed_closure hd
    have hA : {x | c ≤ f x} ⊆ U ∪ V := hcover ▸ union_subset_union hPU hQV
    have hsub : ∃ d < c, upper d ⊆ U ∪ V := by
      by_cases hK : ((U ∪ V)ᶜ : Set X).Nonempty
      · obtain ⟨m, hm, hmmax⟩ :=
          (hU.union hV).isClosed_compl.isCompact.exists_isMaxOn hK hf.continuousOn
        have hm' : f m < c := lt_of_not_ge (fun h => hm (hA h))
        refine ⟨f m, hm', fun x hx => ?_⟩
        by_contra hx'
        exact (not_lt_of_ge (hmmax hx')) (show f m < f x from hx)
      · exact ⟨c - 1, sub_lt_self _ zero_lt_one, fun x hx =>
          by_contradiction fun h => hK ⟨x, h⟩⟩
    obtain ⟨d, hdc, hdsub⟩ := hsub
    obtain ⟨t, ht, hdt⟩ := exists_lt_of_lt_csSup hlevels hdc
    obtain ⟨p, hp⟩ := ht
    have hpUV : range p ⊆ U ∪ V := by
      rintro _ ⟨s, rfl⟩
      exact hdsub (hdt.trans (hp s))
    have haU : a ∈ U := hPU (subset_closure (JoinedIn.refl ha'))
    have hbV : b ∈ V := hQV (subset_closure ⟨hb', hnc⟩)
    have hpcon : IsPreconnected (range p) := isPreconnected_range p.continuous
    obtain ⟨y, hy, hyU, hyV⟩ :=
      hpcon U V hU hV hpUV
        ⟨a, ⟨0, by simp⟩, haU⟩ ⟨b, ⟨1, by simp⟩, hbV⟩
    exact disjoint_left.mp hUV hyU hyV
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]
    exact isPreconnected_empty


theorem punctured_closedBall {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (hB : 1 < Module.rank ℝ B) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (closedBall (0 : B) r \ {0}) := by
  let clamp (y : B) := min 1 (r / ‖y‖) • y
  have hpos : ∀ y : B, y ≠ 0 → 0 < ‖y‖ := fun _ => norm_pos_iff.mpr
  have hcont : ContinuousOn clamp ({0}ᶜ : Set B) := by
    intro y hy
    have hny : ‖y‖ ≠ 0 := (hpos y (by simpa using hy)).ne'
    have h : ContinuousAt clamp y := (continuousAt_const.min (continuousAt_const.div
      continuousAt_id.norm hny)).smul continuousAt_id
    exact h.continuousWithinAt
  have h := (isPathConnected_compl_singleton_of_one_lt_rank hB (0 : B)).image' hcont
  convert h using 1
  ext y
  constructor
  · rintro ⟨hy, hy0⟩
    have hn := hpos y (by simpa using hy0)
    have hle : 1 ≤ r / ‖y‖ := (le_div_iff₀ hn).mpr (by simpa [mem_closedBall_zero_iff] using hy)
    exact ⟨y, hy0, by simp [clamp, min_eq_left hle]⟩
  · rintro ⟨x, hx, rfl⟩
    have hx0 : x ≠ 0 := by simpa using hx
    have hn := hpos x hx0
    have hmin : 0 < min 1 (r / ‖x‖) := lt_min zero_lt_one (div_pos hr hn)
    refine ⟨?_, by simpa [clamp, hmin.ne', hx0]⟩
    rw [mem_closedBall_zero_iff, show ‖clamp x‖ = min 1 (r / ‖x‖) * ‖x‖ by
      simp [clamp, norm_smul, abs_of_pos hmin]]
    exact (le_div_iff₀ hn).mp (min_le_right _ _)

-- Contract the negative coordinates to zero, then join in the punctured positive ball.
theorem cone_loc {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (hB : 1 < Module.rank ℝ B) (c : ℝ) :
    UpperLoc (fun z : A × B => c + (‖z.2‖ ^ 2 - ‖z.1‖ ^ 2)) 0 := by
  intro V hV
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  let U : Set (A × B) := (closedBall (0 : A) (r/2)) ×ˢ (closedBall (0 : B) (r/2))
  let C : Set (A × B) := U ∩ {z | ‖z.1‖ < ‖z.2‖}
  have hr2 : 0 < r/2 := half_pos hr
  have hU : U ∈ 𝓝 (0 : A × B) := prod_mem_nhds
    (closedBall_mem_nhds _ hr2) (closedBall_mem_nhds _ hr2)
  have hUV : U ⊆ V := fun z hz => hrV (by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨(mem_closedBall_zero_iff.mp hz.1).trans_lt (half_lt_self hr),
      (mem_closedBall_zero_iff.mp hz.2).trans_lt (half_lt_self hr)⟩)
  have hp := punctured_closedBall hB hr2
  have hincl : MapsTo (fun y : B => ((0 : A), y)) (closedBall (0 : B) (r/2) \ {0}) C := by
    intro y hy
    refine ⟨⟨mem_closedBall_self hr2.le, hy.1⟩, ?_⟩
    simpa using norm_pos_iff.mpr (show y ≠ 0 by simpa using hy.2)
  obtain ⟨b, hb⟩ := hp.nonempty
  have haxis := hp.image (continuous_const.prodMk continuous_id :
    Continuous (fun y : B => ((0 : A), y)))
  have hjoin_axis {x y : B} (hx : x ∈ closedBall (0 : B) (r/2) \ {0})
      (hy : y ∈ closedBall (0 : B) (r/2) \ {0}) :
      JoinedIn C ((0 : A), x) ((0 : A), y) :=
    ((isPathConnected_iff.mp haxis).2 _ ⟨_, hx, rfl⟩ _ ⟨_, hy, rfl⟩).mono hincl.image_subset
  have hjoin_base {z : A × B} (hz : z ∈ C) : JoinedIn C z (0, z.2) := by
    let S := closedBall (0 : A) (r/2) ∩ ball (0 : A) ‖z.2‖
    have hz₁ : z.1 ∈ S := ⟨hz.1.1, mem_ball_zero_iff.mpr hz.2⟩
    have hzero : (0 : A) ∈ S := ⟨mem_closedBall_self hr2.le,
      mem_ball_self ((norm_nonneg z.1).trans_lt hz.2)⟩
    have hS := ((convex_closedBall (0 : A) (r/2)).inter (convex_ball (0 : A) ‖z.2‖)).isPathConnected
      (show S.Nonempty from ⟨0, hzero⟩)
    have hS' := hS.image (continuous_id.prodMk continuous_const :
      Continuous (fun a : A => (a, z.2)))
    apply ((isPathConnected_iff.mp hS').2 z ⟨z.1, hz₁, rfl⟩ (0, z.2) ⟨0, hzero, rfl⟩).mono
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨⟨ha.1, hz.1.2⟩, mem_ball_zero_iff.mp ha.2⟩
  have hBmem {z : A × B} (hz : z ∈ C) : z.2 ∈ closedBall (0 : B) (r/2) \ {0} :=
    ⟨hz.1.2, by simpa using (norm_pos_iff.mp ((norm_nonneg z.1).trans_lt hz.2))⟩
  have hC : IsPathConnected C := isPathConnected_iff.mpr
    ⟨⟨(0, b), hincl hb⟩, fun x hx y hy =>
      (hjoin_base hx).trans ((hjoin_axis (hBmem hx) (hBmem hy)).trans (hjoin_base hy).symm)⟩
  refine ⟨U, hU, hUV, ?_⟩
  convert hC using 1
  ext z
  have he := sq_lt_sq₀ (norm_nonneg z.1) (norm_nonneg z.2)
  change (_ ∧ c + (‖(0 : A × B).2‖ ^ 2 - ‖(0 : A × B).1‖ ^ 2) <
    c + (‖z.2‖ ^ 2 - ‖z.1‖ ^ 2)) ↔ (_ ∧ ‖z.1‖ < ‖z.2‖)
  simp only [Prod.snd_zero, Prod.fst_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_self, add_zero, lt_add_iff_pos_right, sub_pos, he]



abbrev E4 := EuclideanSpace ℝ (Fin 4)
def quad (k : ℕ) (x : E4) : ℝ := ∑ i : Fin 4, if i.val < k then -(x i ^ 2) else x i ^ 2

noncomputable def split (k : ℕ) (hk : k ≤ 4) :
    E4 ≃L[ℝ] EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (4 - k)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by omega : 4 = k + (4-k)))).toContinuousLinearEquiv.trans
    EuclideanSpace.finAddEquivProd

theorem quad_split (k : ℕ) (hk : k ≤ 4) (x : E4) :
    quad k x = ‖(split k hk x).2‖ ^ 2 - ‖(split k hk x).1‖ ^ 2 := by
  let e := finCongr (by omega : 4 = k + (4-k))
  have hsplit1 (i : Fin k) :
      (split k hk x).1 i = x (e.symm (i.castAdd (4-k))) := by
    rfl
  have hsplit2 (i : Fin (4-k)) :
      (split k hk x).2 i = x (e.symm (i.natAdd k)) := by
    rfl
  let g : Fin 4 → ℝ := fun i => if i.val < k then -(x i ^ 2) else x i ^ 2
  change (∑ i, g i) = _
  rw [← e.symm.sum_comp g, Fin.sum_univ_add, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  have hc (i : Fin k) : (e.symm (i.castAdd (4-k))).val < k := i.isLt
  have hn (i : Fin (4-k)) : ¬ (e.symm (i.natAdd k)).val < k := by
    change ¬ k + i.val < k
    omega
  have h1 : (∑ i : Fin k, g (e.symm (i.castAdd (4-k)))) =
      - ∑ i : Fin k, ((split k hk x).1 i) ^ 2 := by
    simp only [g, hc, ↓reduceIte, hsplit1, Finset.sum_neg_distrib]
  have h2 : (∑ i : Fin (4-k), g (e.symm (i.natAdd k))) =
      ∑ i : Fin (4-k), ((split k hk x).2 i) ^ 2 := by
    simp only [g, hn, ↓reduceIte, hsplit2]
  rw [h1, h2]
  ring


theorem quad_loc (k : ℕ) (hk : k ≤ 2) (c : ℝ) :
    UpperLoc (fun y => c + quad k y) 0 := by
  have hk' : k ≤ 4 := by omega
  let L := split k hk'
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (4-k))) :=
    Module.one_lt_rank_of_one_lt_finrank (by simp; omega)
  let e := L.toHomeomorph.toOpenPartialHomeomorph
  have he0 : e (0 : E4) = 0 := L.map_zero
  have hsource : (0 : E4) ∈ e.source := mem_univ _
  have h := (cone_loc (A := EuclideanSpace ℝ (Fin k)) hrank c)
  rw [← he0] at h
  apply (h.pullback hsource).congr
  filter_upwards with y
  change c + (‖(L y).2‖ ^ 2 - ‖(L y).1‖ ^ 2) = c + quad k y
  rw [quad_split k hk' y]

theorem fst_loc {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (p : ℝ × A) :
    UpperLoc Prod.fst p := by
  intro V hV
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hV
  have hconv : Convex ℝ {z : ℝ × A | p.1 < z.1} :=
    (convex_Ioi p.1).linear_preimage (LinearMap.fst ℝ ℝ A)
  refine ⟨ball p r, ball_mem_nhds _ hr, hsub, ((convex_ball p r).inter hconv).isPathConnected ?_⟩
  refine ⟨(p.1 + r/2, p.2), ?_, ?_⟩
  · rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, add_sub_cancel_left,
      abs_of_pos (half_pos hr), dist_self]
    exact ⟨half_lt_self hr, hr⟩
  · change p.1 < p.1 + r/2
    linarith

-- At a regular point the implicit function theorem makes the height a coordinate.
theorem upper_of_contDiffAt {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] {f : B → ℝ} {x : B} (hf : ContDiffAt ℝ ∞ f x)
    (hn : fderiv ℝ f x ≠ 0) : UpperLoc f x := by
  have hs : (fderiv ℝ f x).toLinearMap.range = ⊤ := by
    rcases (fderiv ℝ f x).toLinearMap.surjective_or_eq_zero with h | h
    · exact LinearMap.range_eq_top.mpr h
    · exact False.elim (hn (ContinuousLinearMap.coe_injective h))
  let h := hf.hasStrictFDerivAt (by simp)
  let e := h.implicitToOpenPartialHomeomorph f _ hs
  have hx : x ∈ e.source := h.mem_implicitToOpenPartialHomeomorph_source hs
  apply ((fst_loc (e x)).pullback hx).congr
  filter_upwards with y
  exact h.implicitToOpenPartialHomeomorph_fst hs y

theorem upper_regular {N : Type} [TopologicalSpace N] [ChartedSpace E N]
    {f : N → ℝ} (hf : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ f) (x : N)
    (hreg : mfderiv (𝓡 4) 𝓘(ℝ) f x ≠ 0) : UpperLoc f x := by
  let e := chartAt E x
  let g := f ∘ e.symm
  have hx : x ∈ e.source := mem_chart_source _ _
  have hdiff := (contMDiffAt_iff.mp (hf x)).2
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at hdiff
  change ContDiffAt ℝ ∞ g (e x) at hdiff
  have hn : fderiv ℝ g (e x) ≠ 0 := by
    have hmd : MDifferentiableAt (𝓡 4) 𝓘(ℝ) f x := (hf x).mdifferentiableAt (by simp)
    let d : E →L[ℝ] ℝ := mfderiv (𝓡 4) 𝓘(ℝ) f x
    have hd : HasFDerivWithinAt g d (range (𝓡 4)) (e x) := hmd.hasMFDerivAt.2
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at hd
    exact fun hz => hreg (hd.fderiv.symm.trans hz)
  apply ((upper_of_contDiffAt hdiff hn).pullback hx).congr
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact congrArg f (e.left_inv hy)

theorem upper_critical {N : Type} [TopologicalSpace N] [ChartedSpace E N]
    {f : N → ℝ} {x : N} {k : ℕ} (hk : k ≤ 2) {u : E → N} (hu : u 0 = x)
    (hlocal : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ u 0)
    (hn : ∀ᶠ y in 𝓝 (0 : E), f (u y) = f x + quad k y) : UpperLoc f x := by
  obtain ⟨φ, hφ, heq⟩ := hlocal
  let e := φ.toOpenPartialHomeomorph
  have h0 : (0 : E) ∈ e.source := hφ
  have he : e 0 = x := (heq hφ).symm.trans hu
  have hx : x ∈ e.target := he ▸ e.map_source h0
  have hxe : e.symm x = 0 := by rw [← he, e.left_inv h0]
  have hcoord : ∀ᶠ y in 𝓝 (0 : E), f (e y) = f x + quad k y := by
    filter_upwards [hn, e.open_source.mem_nhds h0] with y hy hys
    exact (congrArg f (heq hys).symm).trans hy
  have ht : Tendsto e.symm (𝓝 x) (𝓝 (0 : E)) := by
    rw [← hxe]
    exact (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hx)).tendsto
  have H := quad_loc k hk (f x)
  rw [← hxe] at H
  apply (H.pullback (e := e.symm) hx).congr
  filter_upwards [ht.eventually hcoord, e.open_target.mem_nhds hx] with y hy hyt
  change f x + quad k (e.symm y) = f y
  rw [← hy, e.right_inv hyt]

theorem exterior_preconnected {A : Set S4} (hA : TwoHandleExterior A) : IsPreconnected A := by
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 5)) :=
    Module.one_lt_rank_of_one_lt_finrank (by simp)
  letI : PathConnectedSpace S4 := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere hr _ (by norm_num))
  letI : LocallyPathConnectedSpace S4 := ChartedSpace.locallyPathConnectedSpace E S4
  obtain ⟨f, hf, rfl, hm⟩ := hA
  apply preconnected_superlevel hf.continuous
  intro x hx
  by_cases h : mfderiv (𝓡 4) 𝓘(ℝ) f x = 0
  · obtain ⟨_, k, u, hk, hu, hlocal, hn⟩ := hm x hx h
    exact upper_critical hk hu hlocal hn
  · exact upper_regular hf x h


-- Inversion based at either pole of the unit ball gives a half-space chart.
def axis : E := EuclideanSpace.single 0 1

@[simp] theorem axis_coord : axis 0 = 1 := by
  change (PiLp.single 2 (β := fun _ : Fin 4 => ℝ) 0 1).ofLp 0 = 1
  simp [PiLp.single_apply]

theorem axis_norm : ‖axis‖ = 1 := by
  change ‖PiLp.single 2 (β := fun _ : Fin 4 => ℝ) 0 1‖ = 1
  simp [PiLp.norm_single]

def sign (b : Bool) : ℝ := if b then 1 else -1
def pole (b : Bool) : E := sign b • axis
def half : E := (1/2 : ℝ) • axis

@[simp] theorem sign_abs (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]
@[simp] theorem sign_mul (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]

abbrev inv0 (x : E) : E := inversion (0 : E) 1 x

@[simp] theorem inv0_inv0 (x : E) : inv0 (inv0 x) = x := inversion_inversion _ one_ne_zero _
theorem inv0_eq (x : E) : inv0 x = (‖x‖ ^ 2)⁻¹ • x := by
  simp [inversion, div_pow]

def ballCoord (b : Bool) (x : E) : E := (-sign b) • inv0 (x - pole b) - half
def ballUncoord (b : Bool) (y : E) : E := pole b + inv0 ((-sign b) • (y + half))

@[simp] theorem ballCoord_uncoord (b : Bool) (y : E) : ballCoord b (ballUncoord b y) = y := by
  simp [ballCoord, ballUncoord, smul_add, smul_smul, sign_mul]

@[simp] theorem ballUncoord_coord (b : Bool) (x : E) : ballUncoord b (ballCoord b x) = x := by
  simp [ballCoord, ballUncoord, smul_add, smul_smul, sign_mul]

theorem pole_coord (b : Bool) : pole b 0 = sign b := by
  change sign b * axis 0 = _
  simp

theorem ballCoord_pole (b : Bool) : ballCoord b (pole b) 0 = -(1/2 : ℝ) := by
  have h : inv0 (0 : E) = 0 := by simp [inversion]
  simp [ballCoord, sub_self, h, half, show ((1/2 : ℝ) • axis) 0 = 1/2 by
    change (1/2 : ℝ) * axis 0 = _; simp]

theorem ballCoord_nonneg_iff (b : Bool) {x : E} (hx : x ≠ pole b) :
    0 ≤ ballCoord b x 0 ↔ ‖x‖ ≤ 1 := by
  let z : E := x - pole b
  let r : ℝ := ‖z‖ ^ 2
  have hr : 0 < r := sq_pos_of_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.mpr hx))
  have h1 : ‖x‖ ^ 2 = r + 2 * (sign b * z 0) + 1 := by
    have he : z + pole b = x := sub_add_cancel x _
    rw [← he, norm_add_sq_real]
    have hin : inner ℝ z (pole b) = sign b * z 0 := by
      rw [pole, real_inner_smul_right, axis, EuclideanSpace.inner_single_right]
      simp
    rw [hin, pole, norm_smul, Real.norm_eq_abs, sign_abs, axis_norm]
    ring
  have h2 : ballCoord b x 0 = (-(sign b * z 0)) / r - 1 / 2 := by
    change (((-sign b) • inv0 z - half : E)) 0 = _
    rw [inv0_eq]
    change (-sign b) * (r⁻¹ * z 0) - (1/2 : ℝ) * axis 0 = _
    rw [axis_coord, mul_one, div_eq_mul_inv]
    ring
  rw [h2, sub_nonneg, le_div_iff₀ hr, ← sq_le_sq₀ (norm_nonneg _) zero_le_one, h1]
  constructor <;> intro hh <;> linarith

theorem ballUncoord_ne_pole (b : Bool) {y : E} (hy : 0 ≤ y 0) : ballUncoord b y ≠ pole b := by
  intro h
  have he := congrArg (fun x => ballCoord b x 0) h
  change ballCoord b (ballUncoord b y) 0 = ballCoord b (pole b) 0 at he
  rw [ballCoord_uncoord, ballCoord_pole] at he
  linarith

theorem ballUncoord_norm (b : Bool) {y : E} (hy : 0 ≤ y 0) : ‖ballUncoord b y‖ ≤ 1 :=
  (ballCoord_nonneg_iff b (ballUncoord_ne_pole b hy)).1 (by simpa)

theorem contDiffAt_ballCoord (b : Bool) {x : E} (hx : x ≠ pole b) :
    ContDiffAt ℝ ∞ (ballCoord b) x := by
  have h : ContDiffAt ℝ ∞ (fun x : E => inv0 (x - pole b)) x :=
    contDiffAt_const.inversion contDiffAt_const (contDiffAt_id.sub contDiffAt_const)
      (sub_ne_zero.mpr hx)
  exact (h.const_smul _).sub contDiffAt_const

theorem contDiffAt_ballUncoord (b : Bool) {y : E} (hy : y + half ≠ 0) :
    ContDiffAt ℝ ∞ (ballUncoord b) y := by
  have hs : -sign b ≠ 0 := by cases b <;> norm_num [sign]
  have h : ContDiffAt ℝ ∞ (fun y : E => inv0 ((-sign b) • (y + half))) y :=
    contDiffAt_const.inversion contDiffAt_const ((contDiffAt_id.add contDiffAt_const).const_smul _)
      (smul_ne_zero hs hy)
  exact contDiffAt_const.add h

theorem add_half_ne_zero {y : E} (hy : 0 ≤ y 0) : y + half ≠ 0 := by
  intro h
  have he := congrArg (fun x : E => x 0) h
  change y 0 + (1/2 : ℝ) * axis 0 = 0 at he
  rw [axis_coord] at he
  linarith

abbrev Ball := {x : E // ‖x‖ ≤ 1}

instance : Nonempty Ball := ⟨⟨0, by simp⟩⟩
instance : CompactSpace Ball := isCompact_iff_compactSpace.mp (by
  change IsCompact {x : E | ‖x‖ ≤ 1}
  have h : {x : E | ‖x‖ ≤ 1} = closedBall (0 : E) 1 := by
    ext x
    change ‖x‖ ≤ 1 ↔ dist x 0 ≤ 1
    rw [dist_zero_right]
  rw [h]
  exact isCompact_closedBall _ _)

def asHalf (b : Bool) (x : Ball) : EuclideanHalfSpace 4 :=
  if hx : (x : E) ≠ pole b then
    ⟨ballCoord b x, (ballCoord_nonneg_iff b hx).2 x.2⟩
  else 0

theorem asHalf_val {b : Bool} {x : Ball} (hx : (x : E) ≠ pole b) :
    (asHalf b x).1 = ballCoord b x := by simp [asHalf, hx]

def fromHalf (b : Bool) (y : EuclideanHalfSpace 4) : Ball :=
  ⟨ballUncoord b y.1, ballUncoord_norm b y.2⟩

def ballChart (b : Bool) : OpenPartialHomeomorph Ball (EuclideanHalfSpace 4) where
  toFun := asHalf b
  invFun := fromHalf b
  source := {x | (x : E) ≠ pole b}
  target := univ
  map_source' := fun _ _ => mem_univ _
  map_target' := fun y _ => ballUncoord_ne_pole b y.2
  left_inv' := by
    intro x hx
    apply Subtype.ext
    change ballUncoord b (asHalf b x).1 = (x : E)
    rw [asHalf_val hx, ballUncoord_coord]
  right_inv' := by
    intro y _
    apply Subtype.ext
    rw [asHalf_val (ballUncoord_ne_pole b y.2)]
    exact ballCoord_uncoord b y.1
  open_source := isOpen_ne_fun continuous_subtype_val continuous_const
  open_target := isOpen_univ
  continuousOn_toFun := by
    apply Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
    refine ContinuousOn.congr (f := ballCoord b ∘ Subtype.val) ?_ (fun x hx => asHalf_val hx)
    intro x hx
    exact ((contDiffAt_ballCoord b hx).continuousAt.comp continuous_subtype_val.continuousAt).continuousWithinAt
  continuousOn_invFun := by
    apply Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
    intro y _
    change ContinuousWithinAt (ballUncoord b ∘ Subtype.val) univ y
    exact ((contDiffAt_ballUncoord b (add_half_ne_zero y.2)).continuousAt.comp
      continuous_subtype_val.continuousAt).continuousWithinAt

theorem pole_ne : pole false ≠ pole true := by
  intro h
  have hh := congrArg (fun x : E => x 0) h
  change pole false 0 = pole true 0 at hh
  norm_num [pole_coord, sign] at hh

def selectChart (x : Ball) : Bool := if (x : E) = pole false then true else false

theorem selectChart_ne (x : Ball) : (x : E) ≠ pole (selectChart x) := by
  by_cases h : (x : E) = pole false
  · simpa [selectChart, h] using pole_ne
  · simpa [selectChart, h] using h

instance ballCharted : ChartedSpace (EuclideanHalfSpace 4) Ball where
  atlas := range ballChart
  chartAt x := ballChart (selectChart x)
  mem_chart_source x := selectChart_ne x
  chart_mem_atlas x := mem_range_self _

theorem ballChart_change (b c : Bool) :
    (contDiffPregroupoid ∞ (𝓡∂ 4)).property
      ((ballChart b).symm.trans (ballChart c) : OpenPartialHomeomorph _ _)
      ((ballChart b).symm.trans (ballChart c)).source := by
  let I := 𝓡∂ 4
  let e := (ballChart b).symm.trans (ballChart c)
  let S := I.symm ⁻¹' e.source ∩ range I
  change ContDiffOn ℝ ∞ (I ∘ e ∘ I.symm) S
  have hnorm {y : E} (hy : y ∈ S) : 0 ≤ y 0 := by
    have h := hy.2
    rw [range_modelWithCornersEuclideanHalfSpace] at h
    exact h
  have hrepr {y : E} (hy : y ∈ S) : (I.symm y).1 = y := I.right_inv hy.2
  have hne {y : E} (hy : y ∈ S) : ballUncoord b y ≠ pole c := by
    have htrans : I.symm y ∈ e.source := hy.1
    have h : fromHalf b (I.symm y) ∈ (ballChart c).source := htrans.2
    change ballUncoord b (I.symm y).1 ≠ pole c at h
    rwa [hrepr hy] at h
  have hdiff : ContDiffOn ℝ ∞ (ballCoord c ∘ ballUncoord b) S := by
    intro y hy
    exact ((contDiffAt_ballCoord c (hne hy)).comp y
      (contDiffAt_ballUncoord b (add_half_ne_zero (hnorm hy)))).contDiffWithinAt
  apply hdiff.congr
  intro y hy
  have hh : (fromHalf b (I.symm y) : E) ≠ pole c := by
    change ballUncoord b (I.symm y).1 ≠ pole c
    rw [hrepr hy]
    exact hne hy
  change (asHalf c (fromHalf b (I.symm y))).1 = ballCoord c (ballUncoord b y)
  rw [asHalf_val hh]
  change ballCoord c (ballUncoord b (I.symm y).1) = _
  rw [hrepr hy]

instance ballManifold : IsManifold (𝓡∂ 4) ∞ Ball := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨b, rfl⟩ ⟨c, rfl⟩
  exact ballChart_change b c

theorem ball_val_smooth (x : Ball) :
    ContMDiffAt (𝓡∂ 4) (𝓡 4) ∞ (Subtype.val : Ball → E) x := by
  let I := 𝓡∂ 4
  let y := extChartAt I x x
  let b := selectChart x
  have hy : y ∈ range I := mem_range_self _
  have hy0 : 0 ≤ y 0 := by
    rw [range_modelWithCornersEuclideanHalfSpace] at hy
    exact hy
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  change ContDiffWithinAt ℝ ∞ (fun z => ballUncoord b (I.symm z).1) (range I) y
  exact (contDiffAt_ballUncoord b (add_half_ne_zero hy0)).contDiffWithinAt.congr_of_mem
    (fun z hz => congrArg (ballUncoord b) (I.right_inv hz)) hy

theorem ball_val_mfderiv_injective (x : Ball) :
    Injective (mfderiv (𝓡∂ 4) (𝓡 4) (Subtype.val : Ball → E) x) := by
  let I := 𝓡∂ 4
  let b := selectChart x
  let y := extChartAt I x x
  have hy : y ∈ range I := mem_range_self _
  have hy0 : 0 ≤ y 0 := by
    rw [range_modelWithCornersEuclideanHalfSpace] at hy
    exact hy
  have hdiff := (contDiffAt_ballUncoord b (add_half_ne_zero hy0)).differentiableAt (by simp)
  have hdc := (contDiffAt_ballCoord b (ballUncoord_ne_pole b hy0)).differentiableAt (by simp)
  have hinv : ballCoord b ∘ ballUncoord b = id := funext (ballCoord_uncoord b)
  have hcomp := fderiv_comp y hdc hdiff
  rw [hinv, fderiv_id] at hcomp
  have hinj : Injective (fderiv ℝ (ballUncoord b) y) := by
    intro v w h
    have hvw := congrArg (fderiv ℝ (ballCoord b) (ballUncoord b y)) h
    change (fderiv ℝ (ballCoord b) (ballUncoord b y) ∘L fderiv ℝ (ballUncoord b) y) v =
      (fderiv ℝ (ballCoord b) (ballUncoord b y) ∘L fderiv ℝ (ballUncoord b) y) w at hvw
    rwa [← hcomp] at hvw
  have hcongr : EqOn (fun z => ballUncoord b (I.symm z).1) (ballUncoord b) (range I) :=
    fun z hz => congrArg (ballUncoord b) (I.right_inv hz)
  have hderiv : HasMFDerivAt I (𝓡 4) (Subtype.val : Ball → E) x
      (fderiv ℝ (ballUncoord b) y) :=
    ⟨continuous_subtype_val.continuousAt,
      hdiff.hasFDerivAt.hasFDerivWithinAt.congr hcongr (hcongr hy)⟩
  rw [hderiv.mfderiv]
  exact hinj

def move (x : E) : E := x + (3 : ℝ) • axis

theorem move_smooth : ContMDiff (𝓡 4) (𝓡 4) ∞ move :=
  (contDiff_id.add contDiff_const : ContDiff ℝ ∞ move).contMDiff

theorem move_mfderiv (x : E) :
    mfderiv (𝓡 4) (𝓡 4) move x = ContinuousLinearMap.id ℝ E := by
  rw [mfderiv_eq_fderiv]
  exact ((hasFDerivAt_id x).add_const ((3 : ℝ) • axis)).fderiv

-- Translation by three units makes the two closed balls disjoint.
def ballsInE : Ball ⊕ Ball → E := Sum.elim Subtype.val (move ∘ Subtype.val)

theorem ballsInE_injective : Injective ballsInE := by
  have hcross (x y : Ball) : (x : E) ≠ move y := by
    intro h
    have he : (3 : ℝ) • axis = (x : E) - (y : E) :=
      eq_sub_iff_add_eq.mpr (by simpa [move, add_comm] using h.symm)
    have hle : ‖(3 : ℝ) • axis‖ ≤ ‖(x : E)‖ + ‖(y : E)‖ :=
      he ▸ norm_sub_le (x : E) (y : E)
    norm_num [norm_smul, axis_norm] at hle
    linarith [x.2, y.2]
  intro a b h
  cases a with
  | inl x =>
    cases b with
    | inl y => exact congrArg Sum.inl (Subtype.ext h)
    | inr y => exact False.elim (hcross x y h)
  | inr x =>
    cases b with
    | inl y => exact False.elim (hcross y x h.symm)
    | inr y =>
      exact congrArg Sum.inr (Subtype.ext (add_right_cancel (show move x = move y from h)))

theorem ballsInE_smooth : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ ballsInE :=
  (show ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (Subtype.val : Ball → E) from ball_val_smooth).sumElim
    (move_smooth.comp ball_val_smooth)

theorem ballsInE_mfderiv (x : Ball ⊕ Ball) :
    Injective (mfderiv (𝓡∂ 4) (𝓡 4) ballsInE x) := by
  cases x with
  | inl a =>
    have hi : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) (@Sum.inl Ball Ball) a :=
      ((ContMDiff.inl : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (@Sum.inl Ball Ball)) a).mdifferentiableAt
        (by simp)
    have he := mfderiv_comp a ((ballsInE_smooth (.inl a)).mdifferentiableAt (by simp)) hi
    erw [mfderiv_sumInl (p := Sum.inl a) (q := a), ContinuousLinearMap.comp_id] at he
    erw [← he]
    exact ball_val_mfderiv_injective a
  | inr a =>
    have hi : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) (@Sum.inr Ball Ball) a :=
      ((ContMDiff.inr : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (@Sum.inr Ball Ball)) a).mdifferentiableAt
        (by simp)
    have he := mfderiv_comp a ((ballsInE_smooth (.inr a)).mdifferentiableAt (by simp)) hi
    erw [mfderiv_sumInr (q' := a), ContinuousLinearMap.comp_id] at he
    have h : ballsInE ∘ @Sum.inr Ball Ball = move ∘ (Subtype.val : Ball → E) := rfl
    erw [← he, h, mfderiv_comp a ((move_smooth (a : E)).mdifferentiableAt (by simp))
      ((ball_val_smooth a).mdifferentiableAt (by simp)), move_mfderiv, ContinuousLinearMap.id_comp]
    exact ball_val_mfderiv_injective a

def spherePoint : S4 :=
  ⟨EuclideanSpace.single 0 1, by
    change EuclideanSpace.single 0 1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1
    rw [mem_sphere_zero_iff_norm]
    change ‖PiLp.single 2 (β := fun _ : Fin 5 => ℝ) 0 1‖ = 1
    simp [PiLp.norm_single]⟩

theorem sphereChart_target (p : S4) : (chartAt E p).target = univ := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) := ⟨by simp⟩
  exact stereographic'_target (n := 4) (-p)

theorem sphereExt_target (p : S4) : (extChartAt (𝓡 4) p).target = univ := by
  simp only [extChartAt_target, ModelWithCorners.range_eq_univ, sphereChart_target,
    preimage_univ, inter_self]

theorem sphereChart_inv_smooth (p : S4) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (chartAt E p).symm := by
  have h := contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) p
  rw [sphereExt_target] at h
  exact contMDiffOn_univ.mp h

theorem sphereChart_inv_mfderiv (p : S4) (x : E) :
    Injective (mfderiv (𝓡 4) (𝓡 4) (chartAt E p).symm x) := by
  let e := chartAt E p
  have hxt : x ∈ e.target := sphereChart_target p ▸ mem_univ x
  have hxs : e.symm x ∈ e.source := e.map_target hxt
  have hd : MDifferentiableAt (𝓡 4) (𝓡 4) e (e.symm x) := by
    have h := contMDiffOn_extChartAt (I := 𝓡 4) (n := ∞) (x := p)
    exact (h.mdifferentiableOn (by simp) _ hxs).mdifferentiableAt (e.open_source.mem_nhds hxs)
  have hi := (sphereChart_inv_smooth p x).mdifferentiableAt (by simp)
  have heq : e ∘ e.symm = id := funext fun y => e.right_inv (sphereChart_target p ▸ mem_univ y)
  have h := mfderiv_comp x hd hi
  rw [heq, mfderiv_id] at h
  intro v w hvw
  have hv := congrArg (mfderiv (𝓡 4) (𝓡 4) e (e.symm x)) hvw
  change (mfderiv (𝓡 4) (𝓡 4) e (e.symm x) ∘L mfderiv (𝓡 4) (𝓡 4) e.symm x) v =
    (mfderiv (𝓡 4) (𝓡 4) e (e.symm x) ∘L mfderiv (𝓡 4) (𝓡 4) e.symm x) w at hv
  rwa [← h] at hv

theorem exists_twoBalls : ∃ e : Ball ⊕ Ball → S4, SmoothEmbedding e := by
  let p := spherePoint
  let g := (chartAt E p).symm
  let e := g ∘ ballsInE
  have hg := sphereChart_inv_smooth p
  have he : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ e := hg.comp ballsInE_smooth
  have hinj : Injective g := fun x y h => (chartAt E p).symm.injOn
    (by rw [OpenPartialHomeomorph.symm_source, sphereChart_target]; trivial)
    (by rw [OpenPartialHomeomorph.symm_source, sphereChart_target]; trivial) h
  refine ⟨e, (he.continuous.isClosedEmbedding (hinj.comp ballsInE_injective)).isEmbedding, he, ?_⟩
  intro x
  change Injective (mfderiv (𝓡∂ 4) (𝓡 4) (g ∘ ballsInE) x)
  rw [mfderiv_comp x ((hg (ballsInE x)).mdifferentiableAt (by simp))
    ((ballsInE_smooth x).mdifferentiableAt (by simp))]
  exact (sphereChart_inv_mfderiv p (ballsInE x)).comp (ballsInE_mfderiv x)

theorem range_not_preconnected {e : Ball ⊕ Ball → S4} (he : Topology.IsEmbedding e) :
    ¬ IsPreconnected (range e) := by
  let L := range (e ∘ @Sum.inl Ball Ball)
  let R := range (e ∘ @Sum.inr Ball Ball)
  have hL : IsClosed L := (isCompact_range (he.continuous.comp continuous_inl)).isClosed
  have hR : IsClosed R := (isCompact_range (he.continuous.comp continuous_inr)).isClosed
  have hdisj : Disjoint L R := disjoint_left.mpr (by
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact Sum.inr_ne_inl (he.injective hy))
  have hcover : range e ⊆ L ∪ R := by
    rintro _ ⟨(x | x), rfl⟩
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨x, rfl⟩
  obtain ⟨a⟩ := (inferInstance : Nonempty Ball)
  have haL : e (Sum.inl a) ∈ L := ⟨a, rfl⟩
  have haR : e (Sum.inr a) ∈ R := ⟨a, rfl⟩
  intro h
  have hsep : range e ∩ (L ∩ R) = ∅ := by
    rw [disjoint_iff_inter_eq_empty.mp hdisj, inter_empty]
  rcases (isPreconnected_iff_subset_of_disjoint_closed.mp h) L R hL hR hcover hsep with h | h
  · exact disjoint_left.mp hdisj (h (mem_range_self (Sum.inr a))) haR
  · exact disjoint_left.mp hdisj haL (h (mem_range_self (Sum.inl a)))

end
end Fox


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158059.main) := by
  intro h
  obtain ⟨e, he, hExterior⟩ := h (Fox.Ball ⊕ Fox.Ball) Fox.exists_twoBalls
  exact Fox.range_not_preconnected he.1 (Fox.exterior_preconnected hExterior)
