import OMAStatements.S_mo_427362
import Mathlib
open OMA.S_mo_427362
namespace OMA.P_mo_427362
open scoped ContDiff Topology unitInterval
open Set ContinuousMap
def IsSmoothSubmanifoldWithBoundary (M : Set E4) : Prop :=
 ∀ x ∈ M, ∃ e : OpenPartialHomeomorph E4 E4, x ∈ e.source ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧ e '' (e.source ∩ M) = e.target ∩ {y : E4 | 0 ≤ y 0}
section Adapter
open scoped Manifold
lemma adI {y : E4} (h : 0 ≤ y 0) : (𝓡∂ 4) ((𝓡∂ 4).symm y) = y :=
 (𝓡∂ 4).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact h)
lemma adP (z : EuclideanHalfSpace 4) : 0 ≤ ((𝓡∂ 4) z) 0 := z.2
lemma ad1 {M : Set E4} {e : OpenPartialHomeomorph E4 E4} (h : e '' (e.source ∩ M) = e.target ∩ {y : E4 | 0 ≤ y 0}) {p : E4} (hp : p ∈ M) (hs : p ∈ e.source) : 0 ≤ (e p) 0 :=
 (h.subset ⟨p, ⟨hs, hp⟩, rfl⟩).2
lemma ad2 {M : Set E4} {e : OpenPartialHomeomorph E4 E4} (h : e '' (e.source ∩ M) = e.target ∩ {y : E4 | 0 ≤ y 0}) {y : E4} (hy : y ∈ e.target) (h0 : 0 ≤ y 0) : e.symm y ∈ M := by
 obtain ⟨p, ⟨hs, hp⟩, rfl⟩ := h.superset ⟨hy, h0⟩
 rwa [e.left_inv hs]
open Classical in
noncomputable def adC {M : Set E4} (x : M) (e : OpenPartialHomeomorph E4 E4) (h : e '' (e.source ∩ M) = e.target ∩ {y : E4 | 0 ≤ y 0}) : OpenPartialHomeomorph M (EuclideanHalfSpace 4) where
 toFun p := (𝓡∂ 4).symm (e p)
 invFun z := if hz : e.symm ((𝓡∂ 4) z) ∈ M then ⟨_, hz⟩ else x
 source := Subtype.val ⁻¹' e.source
 target := (𝓡∂ 4) ⁻¹' e.target
 map_source' p hp := by
  change (𝓡∂ 4) ((𝓡∂ 4).symm (e p)) ∈ e.target
  rw [adI (ad1 h p.2 hp)]; exact e.map_source hp
 map_target' z hz := by
  rw [dif_pos (ad2 h hz (adP z))]; exact e.map_target hz
 left_inv' p hp := by
  have h1 : e.symm ((𝓡∂ 4) ((𝓡∂ 4).symm (e p))) = p := by rw [adI (ad1 h p.2 hp)]; exact e.left_inv hp
  rw [dif_pos (by rw [h1]; exact p.2)]; exact Subtype.ext h1
 right_inv' z hz := by
  rw [dif_pos (ad2 h hz (adP z))]
  change (𝓡∂ 4).symm (e (e.symm ((𝓡∂ 4) z))) = z
  rw [e.right_inv hz, (𝓡∂ 4).left_inv]
 open_source := e.open_source.preimage continuous_subtype_val
 open_target := e.open_target.preimage (𝓡∂ 4).continuous
 continuousOn_toFun := (𝓡∂ 4).continuous_symm.comp_continuousOn (e.continuousOn.comp continuous_subtype_val.continuousOn fun _ q => q)
 continuousOn_invFun := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  refine (e.symm.continuousOn.comp (𝓡∂ 4).continuous.continuousOn fun _ q => q).congr fun z hz => ?_
  simp only [Function.comp]; rw [dif_pos (ad2 h hz (adP z))]
open Classical in
lemma adV {M : Set E4} (x : M) (e : OpenPartialHomeomorph E4 E4) (h : e '' (e.source ∩ M) = e.target ∩ {y : E4 | 0 ≤ y 0}) (z : EuclideanHalfSpace 4) (hz : (𝓡∂ 4) z ∈ e.target) : ((adC x e h).symm z : E4) = e.symm ((𝓡∂ 4) z) := by
 change ((dite _ _ _ : M) : E4) = _
 rw [dif_pos (ad2 h hz (adP z))]
lemma adU {M : Set E4} (x : M) (e : OpenPartialHomeomorph E4 E4) (h : e '' (e.source ∩ M) = e.target ∩ {y : E4 | 0 ≤ y 0}) {p : M} (hp : (p : E4) ∈ e.source) : (𝓡∂ 4) (adC x e h p) = e p := adI (ad1 h p.2 hp)
lemma adapter {M : Set E4} (H : IsSmoothSubmanifoldWithBoundary M) : IsEmbeddedFourManifold M := by
 choose e hx hs ht h using fun x : M => H x x.2
 let c : M → OpenPartialHomeomorph M (EuclideanHalfSpace 4) := fun x => adC x (e x) (h x)
 letI A : ChartedSpace (EuclideanHalfSpace 4) M :=
  { atlas := Set.range c, chartAt := c, mem_chart_source := fun x => hx x, chart_mem_atlas := fun x => ⟨x, rfl⟩ }
 have hR : ∀ y ∈ Set.range (𝓡∂ 4), 0 ≤ y 0 := by
  rintro _ ⟨z, rfl⟩; exact adP z
 have hman : IsManifold (𝓡∂ 4) ∞ M := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  have key : ∀ y ∈ (𝓡∂ 4).symm ⁻¹' ((c a).symm ≫ₕ c b).source ∩ Set.range (𝓡∂ 4), y ∈ (e a).target ∧ (e a).symm y ∈ (e b).source ∧ (((c a).symm ((𝓡∂ 4).symm y) : M) : E4) = (e a).symm y := by
   rintro y ⟨hy, hy0⟩
   obtain ⟨h1, h2⟩ := hy
   have h1 : (𝓡∂ 4) ((𝓡∂ 4).symm y) ∈ (e a).target := h1
   have h3 := adV a (e a) (h a) _ h1
   have h2 : (((c a).symm ((𝓡∂ 4).symm y) : M) : E4) ∈ (e b).source := h2
   change (((c a).symm ((𝓡∂ 4).symm y) : M) : E4) = _ at h3
   rw [adI (hR y hy0)] at h1 h3
   exact ⟨h1, h3 ▸ h2, h3⟩
  refine ((hs b).comp ((ht a).mono fun y hy => (key y hy).1) fun y hy => (key y hy).2.1).congr fun y hy => ?_
  obtain ⟨-, k2, k3⟩ := key y hy
  change (𝓡∂ 4) (c b ((c a).symm ((𝓡∂ 4).symm y))) = e b ((e a).symm y)
  rw [← k3] at k2 ⊢
  exact adU b (e b) (h b) k2
 have hsm : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (Subtype.val : M → E4) := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hp : extChartAt (𝓡∂ 4) p p = e p p := adU p (e p) (h p) (hx p)
  rw [hp]
  have ho := (e p).open_target.mem_nhds ((e p).map_source (hx p))
  refine (((ht p).contDiffAt ho).contDiffWithinAt).congr_of_eventuallyEq_of_mem ?_ ⟨c p p, hp⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ho] with y hy hy2
  have h3 := adV p (e p) (h p) ((𝓡∂ 4).symm y) (by rwa [adI (hR y hy)])
  rw [adI (hR y hy)] at h3
  exact h3
 refine ⟨A, hman, hsm, fun p => ?_⟩
 have hi : Function.Injective (mfderiv (𝓡∂ 4) (𝓡 4) (extChartAt (𝓡∂ 4) p) p) := (isInvertible_mfderiv_extChartAt (mem_extChartAt_source p)).injective
 have he : extChartAt (𝓡∂ 4) p =ᶠ[nhds p] (e p) ∘ (Subtype.val : M → E4) := by
  filter_upwards [((e p).open_source.preimage continuous_subtype_val).mem_nhds (hx p)] with q hq
  exact adU p (e p) (h p) hq
 have hd : MDifferentiableAt (𝓡 4) (𝓡 4) (e p) (p : E4) :=
  (((hs p).contDiffAt ((e p).open_source.mem_nhds (hx p))).differentiableAt (by simp)).mdifferentiableAt
 rw [he.mfderiv_eq, mfderiv_comp p hd ((hsm p).mdifferentiableAt (by simp))] at hi
 exact Function.Injective.of_comp hi
end Adapter
noncomputable abbrev smTr:=Real.smoothTransition
lemma csv {X : Type*} [TopologicalSpace X] {p : X -> Prop} : Continuous (Subtype.val : {x // p x} -> X):=continuous_subtype_val
lemma st0 {x : ℝ} (h : x ≤ 0) : smTr x=0:=Real.smoothTransition.zero_of_nonpos h
lemma st1 {x : ℝ} (h : 1 ≤ x) : smTr x=1:=Real.smoothTransition.one_of_one_le h
lemma stcd : ContDiff ℝ ∞ smTr:=Real.smoothTransition.contDiff
lemma stnn (x:ℝ) : 0 ≤ smTr x:=Real.smoothTransition.nonneg x
lemma stle (x:ℝ) : smTr x ≤ 1:=Real.smoothTransition.le_one x
lemma zdd : Differentiable ℝ smTr:=stcd.differentiable (by simp)
lemma zec : smTr (1/2:ℝ)=1/2:=by
 unfold smTr;have h1 : (1:ℝ)-1/2=1/2:=by norm_num
 have hpos : 0 < expNegInvGlue (1/2) :=
  expNegInvGlue.pos_of_pos (by norm_num)
 have e : Real.smoothTransition (1/2)=expNegInvGlue (1/2)/(expNegInvGlue (1/2)+expNegInvGlue (1-1/2)):=rfl
 rw [e,h1,div_eq_div_iff (by positivity) (by norm_num)];ring
lemma zcc {x : ℝ} (hx : 0 < x) : HasDerivAt expNegInvGlue (x⁻¹^2*Real.exp (-x⁻¹)) x:=by
 have hd : HasDerivAt (fun t : ℝ=>Real.exp (-t⁻¹)) (x⁻¹^2*Real.exp (-x⁻¹)) x:=by
  have hinv : HasDerivAt (fun t : ℝ => -t⁻¹) (x⁻¹^2) x:=HasDerivAt.congr_deriv (hasDerivAt_inv hx.ne').neg (by simp)
  simpa [mul_comm] using hinv.exp
 refine hd.congr_of_eventuallyEq ?_
 filter_upwards [Ioi_mem_nhds hx] with y hy
 simp [expNegInvGlue,not_le.mpr (show (0:ℝ) < y from hy)]
lemma zd {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < deriv smTr x:=by
 have h1x : 0 < 1-x:=sub_pos.mpr hx1;have hf:=zcc hx0;have hg₀:=zcc h1x;have hg : HasDerivAt (fun t : ℝ=>expNegInvGlue (1-t))
  (-((1-x)⁻¹^2*Real.exp (-(1-x)⁻¹))) x:=by
  have hc : HasDerivAt (fun t : ℝ=>1-t) (-1:ℝ) x:=(hasDerivAt_id' x).const_sub 1
  exact HasDerivAt.congr_deriv (HasDerivAt.comp x hg₀ hc) (by ring)
 have hsum : HasDerivAt (fun t : ℝ=>expNegInvGlue t+expNegInvGlue (1-t))
  (x⁻¹^2*Real.exp (-x⁻¹)-(1-x)⁻¹^2*Real.exp (-(1-x)⁻¹)) x:=by
  exact HasDerivAt.congr_deriv (hf.add hg) (by ring)
 have hpos_den : 0 < expNegInvGlue x+expNegInvGlue (1-x) :=
  Real.smoothTransition.pos_denom x
 have hdiv : HasDerivAt smTr
  (((x⁻¹^2*Real.exp (-x⁻¹))*(expNegInvGlue x+expNegInvGlue (1-x))-expNegInvGlue x*(x⁻¹^2*Real.exp (-x⁻¹)-(1-x)⁻¹^2*Real.exp (-(1-x)⁻¹))) /
   (expNegInvGlue x+expNegInvGlue (1-x))^2) x :=
  hf.div hsum hpos_den.ne'
 rw [hdiv.deriv];have hnum :
  (x⁻¹^2*Real.exp (-x⁻¹))*(expNegInvGlue x+expNegInvGlue (1-x))-expNegInvGlue x*(x⁻¹^2*Real.exp (-x⁻¹)-(1-x)⁻¹^2*Real.exp (-(1-x)⁻¹))
  = x⁻¹^2*Real.exp (-x⁻¹)*expNegInvGlue (1-x)+expNegInvGlue x*((1-x)⁻¹^2*Real.exp (-(1-x)⁻¹)):=by
  ring
 rw [hnum];refine div_pos ?_ (sq_pos_of_pos hpos_den)
 have hfpos : 0 < expNegInvGlue x:=expNegInvGlue.pos_of_pos hx0;have hgpos : 0 < expNegInvGlue (1-x):=expNegInvGlue.pos_of_pos h1x;positivity
lemma zde {x : ℝ} (hx : x<=0) : deriv smTr x=0:=by
 by_cases hlt : x < 0
 · have hev : smTr =ᶠ[𝓝 x] fun _=>(0:ℝ):=by
    filter_upwards [Iio_mem_nhds hlt] with y hy
    exact st0 hy.le
   rw [hev.deriv_eq,deriv_const]
 · obtain rfl : x=0:=le_antisymm hx (not_lt.mp hlt)
   have hd : Continuous (deriv smTr) :=
    (Real.smoothTransition.contDiff (n:=1)).continuous_deriv (by simp)
   have h0 : Filter.Tendsto (deriv smTr) (𝓝[<] (0:ℝ)) (𝓝 0):=by
    have heq : ∀ y ∈ Iio (0:ℝ),deriv smTr y=0:=fun y hy=>by
     have hev : smTr =ᶠ[𝓝 y] fun _=>(0:ℝ):=by
      filter_upwards [Iio_mem_nhds hy] with z hz
      exact st0 hz.le
     rw [hev.deriv_eq,deriv_const]
    exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy=>(heq y hy).symm)
   exact tendsto_nhds_unique (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h0
lemma zab {x : ℝ} (hx : 1<=x) : deriv smTr x=0:=by
 by_cases hgt : 1 < x
 · have hev : smTr =ᶠ[𝓝 x] fun _=>(1:ℝ):=by
    filter_upwards [Ioi_mem_nhds hgt] with y hy
    exact st1 hy.le
   rw [hev.deriv_eq,deriv_const]
 · obtain rfl : x=1:=le_antisymm (not_lt.mp hgt) hx
   have hd : Continuous (deriv smTr) :=
    (Real.smoothTransition.contDiff (n:=1)).continuous_deriv (by simp)
   have h1 : Filter.Tendsto (deriv smTr) (𝓝[>] (1:ℝ)) (𝓝 0):=by
    have heq : ∀ y ∈ Ioi (1:ℝ),deriv smTr y=0:=fun y hy=>by
     have hev : smTr =ᶠ[𝓝 y] fun _=>(1:ℝ):=by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      exact st1 hz.le
     rw [hev.deriv_eq,deriv_const]
    exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy=>(heq y hy).symm)
   exact tendsto_nhds_unique (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h1
lemma zgf : StrictMonoOn smTr (Icc 0 1):=by
 refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
  Real.smoothTransition.continuous.continuousOn ?_
 intro x hx;rw [interior_Icc] at hx;exact zd hx.1 hx.2
lemma stqEx : ∃ a₀ : ℝ,0 < a₀ /\ a₀ < 1/2 /\ smTr a₀=1/4 ∧ ∀ x : ℝ,(smTr x<=1/4 ↔ x<=a₀) ∧ (1/4<=smTr x ↔ a₀<=x):=by
 have hcont : ContinuousOn smTr (Icc 0 (1/2)) :=
  Real.smoothTransition.continuous.continuousOn
 have hmem : (1/4:ℝ) ∈ Ioo (smTr 0) (smTr (1/2)):=by
  rw [show smTr 0=0 from st0 le_rfl,zec];norm_num
 obtain ⟨a₀,ha₀_mem,ha₀_eq⟩:=intermediate_value_Ioo (by norm_num : (0:ℝ)<=1/2) hcont hmem;have ha₀_0 : 0 < a₀:=ha₀_mem.1;have ha₀_half : a₀ < 1/2:=ha₀_mem.2;have ha₀_1 : a₀ < 1:=lt_trans ha₀_half (by norm_num)
 refine ⟨a₀,ha₀_0,ha₀_half,ha₀_eq,fun x=>⟨?_,?_⟩⟩
 · constructor
   · intro hx
     by_contra hlt
     have hgt : a₀ < x:=not_le.mp hlt;by_cases hx1 : x<=1
     · have:=zgf ⟨ha₀_0.le,ha₀_1.le⟩ ⟨ha₀_0.le.trans hgt.le,hx1⟩ hgt
       linarith
     · have hge1 : 1<=x:=(not_le.mp hx1).le
       rw [st1 hge1] at hx;linarith
   · intro hx
     calc smTr x<=smTr a₀:=Real.smoothTransition.monotone hx
      _=1/4:=ha₀_eq
 · constructor
   · intro hx
     by_contra hlt
     have hxlt : x < a₀:=not_le.mp hlt;by_cases hx0 : 0<=x
     · have:=zgf ⟨hx0,hxlt.le.trans ha₀_1.le⟩ ⟨ha₀_0.le,ha₀_1.le⟩ hxlt
       linarith
     · have hle0 : x<=0:=(not_le.mp hx0).le
       rw [st0 hle0] at hx;linarith
   · intro hx
     calc (1/4:ℝ)=smTr a₀:=ha₀_eq.symm
      _<=smTr x:=Real.smoothTransition.monotone hx
section VanKampen
noncomputable def zb {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) (x : X) : FundamentalGroup X x ≃* FundamentalGroup Y (e x) :=
 let E:=FundamentalGroupoidFunctor.equivOfHomotopyEquiv e;let ff:=E.fullyFaithfulFunctor;MulEquiv.ofBijective (FundamentalGroup.map e.toFun x)
  ⟨fun _ _ h=>ff.map_injective h,fun y=>by
   obtain ⟨g,hg⟩:=ff.map_surjective (X:=FundamentalGroupoid.mk x) (Y:=FundamentalGroupoid.mk x) y;exact ⟨g,hg⟩⟩
@[simp]
lemma zkf {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) (x : X) (γ : FundamentalGroup X x) : zb e x γ=FundamentalGroup.map e.toFun x γ:=rfl
lemma zef {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
 {s : Set E} (hs : Convex ℝ s) (hne : s.Nonempty) : IsPathConnected s :=
 hs.isPathConnected hne
lemma zjb {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
 {s : Set E} (hs : Convex ℝ s) (hne : s.Nonempty) : SimplyConnectedSpace s :=
 haveI : ContractibleSpace s:=hs.contractibleSpace hne;SimplyConnectedSpace.ofContractible s
def lpS {X : Type*} [TopologicalSpace X] {S : Set X} {a b : X} (p : Path a b) (hp : range p ⊆ S) : Path (⟨a,hp ⟨0,p.source⟩⟩ : S) (⟨b,hp ⟨1,p.target⟩⟩ : S) where
 toFun t:=⟨p t,hp ⟨t,rfl⟩⟩
 continuous_toFun:=p.continuous.subtype_mk _
 source':=Subtype.ext p.source
 target':=Subtype.ext p.target
lemma phConv {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
 {s : Set E} (hs : Convex ℝ s) {a b : s} (p q : Path a b) :
 Path.Homotopic p q :=
 haveI : SimplyConnectedSpace s:=zjb hs ⟨a.1,a.2⟩
 SimplyConnectedSpace.paths_homotopic p q
lemma zaf {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a b) {t₀ t₁ t₂ : ℝ} (ht₀ : 0<=t₀) (h01 : t₀<=t₁) (h12 : t₁<=t₂) (ht₂ : t₂<=1)
 {S : Set X} (hS : ∀ t ∈ Icc t₀ t₂,p.extend t ∈ S) :
 Path.Homotopic
  (lpS ((p.truncateOfLE h01).trans (p.truncateOfLE h12)) (by
   rintro _ ⟨s,rfl⟩;simp only [Path.trans_apply];split_ifs with hs
   · apply hS
     simp only [Path.truncateOfLE,Path.cast_coe,Path.truncate,Path.coe_mk_mk];exact ⟨le_min (le_max_right _ _) h01,(min_le_right _ _).trans h12⟩
   · apply hS
     simp only [Path.truncateOfLE,Path.cast_coe,Path.truncate,Path.coe_mk_mk];exact ⟨h01.trans (le_min (le_max_right _ _) h12),min_le_right _ _⟩))
  (lpS (p.truncateOfLE (h01.trans h12)) (by
   rintro _ ⟨s,rfl⟩;apply hS
   exact ⟨le_min (le_max_right _ _) (h01.trans h12),min_le_right _ _⟩)):=by
 have ht₁_0 : 0<=t₁:=ht₀.trans h01;have ht₁_1 : t₁<=1:=h12.trans ht₂;have ht₀_1 : t₀<=1:=h01.trans ht₁_1;let e₀ : Icc t₀ t₂:=⟨t₀,le_rfl,h01.trans h12⟩;let e₁ : Icc t₀ t₂:=⟨t₁,h01,h12⟩;let e₂ : Icc t₀ t₂:=⟨t₂,h01.trans h12,le_rfl⟩
 let q₁ : Path e₀ e₁ :=
  { toFun:=fun s=>⟨min (max (s:ℝ) t₀) t₁,⟨le_min (le_max_right _ _) h01,(min_le_right _ _).trans h12⟩⟩
    continuous_toFun:=Continuous.subtype_mk
     (((continuous_subtype_val.max continuous_const).min continuous_const)) _
    source':=Subtype.ext (by simp [e₀,e₁,e₂,ht₀,h01])
    target':=Subtype.ext (by simp [e₀,e₁,e₂,ht₁_1,h01]) }
 let q₂ : Path e₁ e₂ :=
  { toFun:=fun s=>⟨min (max (s:ℝ) t₁) t₂,⟨h01.trans (le_min (le_max_right _ _) h12),min_le_right _ _⟩⟩
    continuous_toFun:=Continuous.subtype_mk
     (((continuous_subtype_val.max continuous_const).min continuous_const)) _
    source':=Subtype.ext (by simp [e₀,e₁,e₂,ht₁_0,h12])
    target':=Subtype.ext (by simp [e₀,e₁,e₂,ht₂,h12]) }
 let q₁₂ : Path e₀ e₂ :=
  { toFun:=fun s=>⟨min (max (s:ℝ) t₀) t₂,⟨le_min (le_max_right _ _) (h01.trans h12),min_le_right _ _⟩⟩
    continuous_toFun:=Continuous.subtype_mk
     (((continuous_subtype_val.max continuous_const).min continuous_const)) _
    source':=Subtype.ext (by simp [e₀,e₁,e₂,ht₀,h01.trans h12])
    target':=Subtype.ext (by simp [e₀,e₁,e₂,ht₂,h01.trans h12]) }
 have hq : Path.Homotopic (q₁.trans q₂) q₁₂ :=
  phConv (convex_Icc t₀ t₂) (q₁.trans q₂) q₁₂
 let f : C(Icc t₀ t₂,S) :=
  ⟨fun x=>⟨p.extend x.1,hS x.1 x.2⟩,(p.continuous_extend.comp csv).subtype_mk _⟩
 have hm:=hq.map f
 change Path.Homotopic (X:=S) (x₀:=f e₀) (x₁:=f e₂) _ _
 convert hm using 1
 · ext s
   simp only [lpS,Path.coe_mk_mk,Path.map_coe,Function.comp_apply,Path.trans_apply];split_ifs <;> rfl
 · ext s;rfl
lemma pjI {a b x : ℝ} (h0 : 0 ≤ a) (h1 : b ≤ 1) (hx : x ∈ Icc a b) : (projIcc 0 1 zero_le_one x:ℝ) ∈ Icc a b:=by
 rw [projIcc_of_mem zero_le_one ⟨h0.trans hx.1,hx.2.trans h1⟩];exact hx
lemma phSq {X : Type*} [TopologicalSpace X] {a b : X}
 {p₀ p₁ : Path a b} (H : Path.Homotopy p₀ p₁)
 {s₀ s₁ t₀ t₁ : ℝ} (hs : s₀<=s₁) (ht : t₀<=t₁)
 (hs0 : 0<=s₀) (hs1 : s₁<=1) (ht0 : 0<=t₀) (ht1 : t₁<=1)
 {S : Set X}
 (hS : ∀ p : I × I,(p.1:ℝ) ∈ Icc s₀ s₁ -> (p.2:ℝ) ∈ Icc t₀ t₁ -> H p ∈ S) :
 let row0 : Path (H (⟨s₀,hs0,hs.trans hs1⟩,⟨t₀,ht0,ht.trans ht1⟩))
  (H (⟨s₀,hs0,hs.trans hs1⟩,⟨t₁,ht0.trans ht,ht1⟩)) :=
  (H.eval ⟨s₀,hs0,hs.trans hs1⟩).truncateOfLE ht |>.cast (by simp [ht0,ht.trans ht1]) (by simp [ht0.trans ht,ht1])
 let row1 : Path (H (⟨s₁,hs0.trans hs,hs1⟩,⟨t₀,ht0,ht.trans ht1⟩))
  (H (⟨s₁,hs0.trans hs,hs1⟩,⟨t₁,ht0.trans ht,ht1⟩)) :=
  (H.eval ⟨s₁,hs0.trans hs,hs1⟩).truncateOfLE ht |>.cast (by simp [ht0,ht.trans ht1]) (by simp [ht0.trans ht,ht1])
 let col0 : Path (H (⟨s₀,hs0,hs.trans hs1⟩,⟨t₀,ht0,ht.trans ht1⟩))
  (H (⟨s₁,hs0.trans hs,hs1⟩,⟨t₀,ht0,ht.trans ht1⟩)) :=
  { toFun:=fun u=>H (⟨min (max (u:ℝ) s₀) s₁,hs0.trans (le_min (le_max_right _ _) hs),(min_le_right _ _).trans hs1⟩,⟨t₀,ht0,ht.trans ht1⟩)
    continuous_toFun:=H.continuous.comp (Continuous.prodMk (Continuous.subtype_mk ((continuous_subtype_val.max continuous_const).min continuous_const) _)
     continuous_const)
    source':=by congr 2;ext;simp [hs0,hs]
    target':=by congr 2;ext;simp [hs1,hs] }
 let col1 : Path (H (⟨s₀,hs0,hs.trans hs1⟩,⟨t₁,ht0.trans ht,ht1⟩))
  (H (⟨s₁,hs0.trans hs,hs1⟩,⟨t₁,ht0.trans ht,ht1⟩)) :=
  { toFun:=fun u=>H (⟨min (max (u:ℝ) s₀) s₁,hs0.trans (le_min (le_max_right _ _) hs),(min_le_right _ _).trans hs1⟩,⟨t₁,ht0.trans ht,ht1⟩)
    continuous_toFun:=H.continuous.comp (Continuous.prodMk (Continuous.subtype_mk ((continuous_subtype_val.max continuous_const).min continuous_const) _)
     continuous_const)
    source':=by congr 2;ext;simp [hs0,hs]
    target':=by congr 2;ext;simp [hs1,hs] }
 Path.Homotopic
  (lpS (row0.trans col1) (by
   rintro _ ⟨u,rfl⟩;simp only [Path.trans_apply];split_ifs
   · exact hS (⟨s₀,hs0,hs.trans hs1⟩,projIcc 0 1 zero_le_one (min (max (2*(u:ℝ)) t₀) t₁)) ⟨le_rfl,hs⟩ (pjI ht0 ht1 ⟨le_min (le_max_right _ _) ht,min_le_right _ _⟩)
   · apply hS <;> simp [col1,le_min,min_le_right,hs,ht]))
  (lpS (col0.trans row1) (by
   rintro _ ⟨u,rfl⟩;simp only [Path.trans_apply];split_ifs
   · apply hS <;> simp [col0,le_min,min_le_right,hs,ht]
   · exact hS (⟨s₁,hs0.trans hs,hs1⟩,projIcc 0 1 zero_le_one (min (max (2*(u:ℝ)-1) t₀) t₁)) ⟨hs,le_rfl⟩ (pjI ht0 ht1 ⟨le_min (le_max_right _ _) ht,min_le_right _ _⟩))):=by
 intro row0 row1 col0 col1;let box : Set (ℝ × ℝ):=Icc s₀ s₁ ×ˢ Icc t₀ t₁;have hbox : Convex ℝ box:=(convex_Icc s₀ s₁).prod (convex_Icc t₀ t₁);let p00 : box:=⟨(s₀,t₀),⟨le_rfl,hs⟩,⟨le_rfl,ht⟩⟩;let p01 : box:=⟨(s₀,t₁),⟨le_rfl,hs⟩,⟨ht,le_rfl⟩⟩
 let p10 : box:=⟨(s₁,t₀),⟨hs,le_rfl⟩,⟨le_rfl,ht⟩⟩;let p11 : box:=⟨(s₁,t₁),⟨hs,le_rfl⟩,⟨ht,le_rfl⟩⟩;let b0 : Path p00 p01 :=
  { toFun:=fun u=>⟨(s₀,min (max (u:ℝ) t₀) t₁),⟨le_rfl,hs⟩,⟨le_min (le_max_right _ _) ht,min_le_right _ _⟩⟩
    continuous_toFun:=Continuous.subtype_mk (Continuous.prodMk continuous_const ((continuous_subtype_val.max continuous_const).min continuous_const)) _
    source':=Subtype.ext (Prod.ext rfl (by simp [p00,p01,p10,p11,ht0,ht]))
    target':=Subtype.ext (Prod.ext rfl (by simp [p00,p01,p10,p11,ht1,ht])) }
 let b1 : Path p10 p11 :=
  { toFun:=fun u=>⟨(s₁,min (max (u:ℝ) t₀) t₁),⟨hs,le_rfl⟩,⟨le_min (le_max_right _ _) ht,min_le_right _ _⟩⟩
    continuous_toFun:=Continuous.subtype_mk (Continuous.prodMk continuous_const ((continuous_subtype_val.max continuous_const).min continuous_const)) _
    source':=Subtype.ext (Prod.ext rfl (by simp [p00,p01,p10,p11,ht0,ht]))
    target':=Subtype.ext (Prod.ext rfl (by simp [p00,p01,p10,p11,ht1,ht])) }
 let c0 : Path p00 p10 :=
  { toFun:=fun u=>⟨(min (max (u:ℝ) s₀) s₁,t₀),⟨le_min (le_max_right _ _) hs,min_le_right _ _⟩,⟨le_rfl,ht⟩⟩
    continuous_toFun:=Continuous.subtype_mk (Continuous.prodMk ((continuous_subtype_val.max continuous_const).min continuous_const) continuous_const) _
    source':=Subtype.ext (Prod.ext (by simp [p00,p01,p10,p11,hs0,hs]) rfl)
    target':=Subtype.ext (Prod.ext (by simp [p00,p01,p10,p11,hs1,hs]) rfl) }
 let c1 : Path p01 p11 :=
  { toFun:=fun u=>⟨(min (max (u:ℝ) s₀) s₁,t₁),⟨le_min (le_max_right _ _) hs,min_le_right _ _⟩,⟨ht,le_rfl⟩⟩
    continuous_toFun:=Continuous.subtype_mk (Continuous.prodMk ((continuous_subtype_val.max continuous_const).min continuous_const) continuous_const) _
    source':=Subtype.ext (Prod.ext (by simp [p00,p01,p10,p11,hs0,hs]) rfl)
    target':=Subtype.ext (Prod.ext (by simp [p00,p01,p10,p11,hs1,hs]) rfl) }
 have hbc : Path.Homotopic (b0.trans c1) (c0.trans b1) :=
  phConv hbox (b0.trans c1) (c0.trans b1)
 let f : C(box,S) :=
  ⟨fun x=>⟨H (⟨x.1.1,hs0.trans x.2.1.1,x.2.1.2.trans hs1⟩,⟨x.1.2,ht0.trans x.2.2.1,x.2.2.2.trans ht1⟩),hS _ x.2.1 x.2.2⟩,(H.continuous.comp (Continuous.prodMk (Continuous.subtype_mk (continuous_fst.comp csv) _)
   (Continuous.subtype_mk (continuous_snd.comp csv) _))).subtype_mk _⟩
 have hm:=hbc.map f
 change Path.Homotopic (X:=S) (x₀:=f p00) (x₁:=f p11) _ _
 convert hm using 1
 · ext u
   simp only [lpS,Path.coe_mk_mk,Path.map_coe,Function.comp_apply,Path.trans_apply];split_ifs
   · exact congrArg (fun z=>H (⟨s₀,hs0,hs.trans hs1⟩,z)) (projIcc_of_mem (x:=min (max (2*(u:ℝ)) t₀) t₁) zero_le_one ⟨ht0.trans (le_min (le_max_right _ _) ht),(min_le_right _ _).trans ht1⟩)
   · rfl
 · ext u
   simp only [lpS,Path.coe_mk_mk,Path.map_coe,Function.comp_apply,Path.trans_apply];split_ifs
   · rfl
   · exact congrArg (fun z=>H (⟨s₁,hs0.trans hs,hs1⟩,z)) (projIcc_of_mem (x:=min (max (2*(u:ℝ)-1) t₀) t₁) zero_le_one ⟨ht0.trans (le_min (le_max_right _ _) ht),(min_le_right _ _).trans ht1⟩)
lemma midAbs {k N x : ℝ} (h1 : k/N ≤ x) (h2 : x ≤ (k+1)/N) : |x-(k+1/2)/N| ≤ (1/2)/N:=by
 have e1 : (k+1)/N=k/N+1/N:=add_div _ _ _
 have e2 : (k+1/2)/N=k/N+(1/2)/N:=add_div _ _ _
 have e : 1/N=2*((1/2)/N):=by ring
 rw [e2,abs_le];rw [e1] at h2;constructor <;> linarith
lemma zof {M k a b : ℕ} (hM : M=a*b) (ha : 0 < a) (hb : 0 < b) {x : ℝ} (hx : x ∈ Icc ((k:ℝ)/(M:ℝ)) (((k+1 : ℕ):ℝ)/(M:ℝ))) :
 x ∈ Icc (((k/b : ℕ):ℝ)/a) (((k/b+1 : ℕ):ℝ)/a):=by
 subst hM
 have ha' : (0:ℝ) < a:=Nat.cast_pos.mpr ha
 have hM' : (0:ℝ) < ((a*b : ℕ):ℝ):=Nat.cast_pos.mpr (Nat.mul_pos ha hb)
 have h1 : (((k/b)*b : ℕ):ℝ) ≤ k:=Nat.cast_le.mpr (Nat.div_mul_le_self k b)
 have h2 : ((k+1 : ℕ):ℝ) ≤ (((k/b+1)*b : ℕ):ℝ):=Nat.cast_le.mpr ((Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _))
 have h1':=mul_le_mul_of_nonneg_right h1 ha'.le
 have h2':=mul_le_mul_of_nonneg_right h2 ha'.le
 constructor
 · refine le_trans ?_ hx.1
   rw [div_le_div_iff₀ ha' hM']
   refine le_trans (le_of_eq ?_) h1'
   push_cast;ring
 · refine le_trans hx.2 ?_
   rw [div_le_div_iff₀ hM' ha']
   refine le_trans h2' (le_of_eq ?_)
   push_cast;ring
lemma clampI (s : I) : min (max (s:ℝ) (((0 : ℕ):ℝ)/((1 : ℕ):ℝ))) (((0+1 : ℕ):ℝ)/((1 : ℕ):ℝ))=s:=by
 have h0 : (((0 : ℕ):ℝ)/((1 : ℕ):ℝ))=0:=by norm_num
 have h1 : (((0+1 : ℕ):ℝ)/((1 : ℕ):ℝ))=1:=by norm_num
 rw [h0,h1,max_eq_left s.2.1,min_eq_left s.2.2]
lemma zeg {X : Type*} [TopologicalSpace X] {x y : X} (hy : x=y) (A T : Path x y) (p : Path x x) (hA : ∀ s,A s=p s) (hT : ∀ s,T s=x) : Path.Homotopic (A.trans T.symm) p:=by
 subst hy
 have h1 : A=p:=Path.ext (funext hA)
 have h2 : T=Path.refl x:=Path.ext (funext hT)
 rw [h1,h2,Path.refl_symm];exact Path.Homotopic.trans_refl p
lemma hcast {X : Type*} [TopologicalSpace X] {a b a' b' : X} {p q : Path a b} (ha : a'=a) (hb : b'=b) (h : Path.Homotopic p q) : Path.Homotopic (p.cast ha hb) (q.cast ha hb):=by
 subst ha;subst hb;exact h
lemma lpS_trans {X : Type*} [TopologicalSpace X] {S : Set X} {a b c : X} (p : Path a b) (q : Path b c) (hp : range p ⊆ S) (hq : range q ⊆ S) (hpq : range (p.trans q) ⊆ S) :
 lpS (p.trans q) hpq=(lpS p hp).trans (lpS q hq):=by
 refine Path.ext (funext fun t=>Subtype.ext ?_)
 change (p.trans q) t=(((lpS p hp).trans (lpS q hq)) t : X)
 rw [Path.trans_apply,Path.trans_apply];split_ifs <;> rfl
lemma zfg {X : Type*} [TopologicalSpace X] {x a b c : X} (α : Path x a) (p : Path a b) (β : Path x b) (q : Path b c) (γ : Path x c) :
 Path.Homotopic ((α.trans (p.trans q)).trans γ.symm) (((α.trans p).trans β.symm).trans ((β.trans q).trans γ.symm)):=by
 have h1 : Path.Homotopic ((α.trans (p.trans q)).trans γ.symm) (α.trans ((p.trans q).trans γ.symm)):=Path.Homotopic.trans_assoc _ _ _
 have h2 : Path.Homotopic (α.trans ((p.trans q).trans γ.symm)) (α.trans (p.trans (q.trans γ.symm))) :=
  Path.Homotopic.hcomp (Path.Homotopic.refl _) (Path.Homotopic.trans_assoc _ _ _)
 have h3 : Path.Homotopic (((α.trans p).trans β.symm).trans ((β.trans q).trans γ.symm)) (α.trans (p.trans (q.trans γ.symm))):=by
  refine Path.Homotopic.trans (Path.Homotopic.hcomp (Path.Homotopic.refl _) (Path.Homotopic.trans_assoc _ _ _)) ?_
  refine Path.Homotopic.trans (Path.Homotopic.trans_assoc _ _ _) ?_
  refine Path.Homotopic.trans (Path.Homotopic.hcomp (Path.Homotopic.refl _) (Path.Homotopic.trans_assoc _ _ _).symm) ?_
  refine Path.Homotopic.trans (Path.Homotopic.hcomp (Path.Homotopic.refl _) (Path.Homotopic.hcomp (Path.Homotopic.symm_trans _) (Path.Homotopic.refl _))) ?_
  refine Path.Homotopic.trans (Path.Homotopic.hcomp (Path.Homotopic.refl _) (Path.Homotopic.refl_trans _)) ?_
  exact Path.Homotopic.trans_assoc _ _ _
 exact (h1.trans h2).trans h3.symm
lemma loop_step {X : Type*} [TopologicalSpace X] {x a b : X} (P T : Path x a) (s : Path a b) (P1 T1 : Path x b) (h : Path.Homotopic (P.trans s) P1) :
 Path.Homotopic (P1.trans T1.symm) ((P.trans T.symm).trans ((T.trans s).trans T1.symm)) :=
 (Path.Homotopic.hcomp h.symm (Path.Homotopic.refl _)).trans
  ((Path.Homotopic.trans_assoc _ _ _).trans
   ((Path.Homotopic.hcomp (Path.Homotopic.refl _) (Path.Homotopic.refl_trans _).symm).trans
    ((Path.Homotopic.hcomp (Path.Homotopic.refl _) (Path.Homotopic.hcomp (Path.Homotopic.symm_trans T).symm (Path.Homotopic.refl _))).trans
     ((Path.Homotopic.hcomp (Path.Homotopic.refl _) (Path.Homotopic.trans_assoc _ _ _)).trans
      ((Path.Homotopic.trans_assoc _ _ _).symm.trans
       (Path.Homotopic.hcomp (Path.Homotopic.refl _) (Path.Homotopic.trans_assoc _ _ _).symm))))))
set_option maxHeartbeats 4000000 in
lemma zdg {X K : Type*} [TopologicalSpace X] [Group K]
 {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V=univ)
 (x₀ : X) (hx₀U : x₀ ∈ U) (hx₀V : x₀ ∈ V)
 (hUc : IsPathConnected U) (hVc : IsPathConnected V) (hUVc : IsPathConnected (U ∩ V))
 (ψU : FundamentalGroup U ⟨x₀,hx₀U⟩ →* K)
 (ψV : FundamentalGroup V ⟨x₀,hx₀V⟩ →* K)
 (hcompat :
  let jU : C(↥(U ∩ V),U):=⟨fun x=>⟨x.1,x.2.1⟩,continuous_subtype_val.subtype_mk _⟩;let jV : C(↥(U ∩ V),V):=⟨fun x=>⟨x.1,x.2.2⟩,continuous_subtype_val.subtype_mk _⟩
  ψU.comp (FundamentalGroup.map jU ⟨x₀,hx₀U,hx₀V⟩)=ψV.comp (FundamentalGroup.map jV ⟨x₀,hx₀U,hx₀V⟩)) :
 ∃! ψ : FundamentalGroup X x₀ →* K,
  let iU : C(U,X):=⟨Subtype.val,csv⟩;let iV : C(V,X):=⟨Subtype.val,csv⟩;ψ.comp (FundamentalGroup.map iU ⟨x₀,hx₀U⟩)=ψU ∧
  ψ.comp (FundamentalGroup.map iV ⟨x₀,hx₀V⟩)=ψV:=by
 classical
 let x₀U : U:=⟨x₀,hx₀U⟩;let x₀V : V:=⟨x₀,hx₀V⟩;let x₀UV : ↥(U ∩ V):=⟨x₀,hx₀U,hx₀V⟩;let iU : C(U,X):=⟨Subtype.val,csv⟩;let iV : C(V,X):=⟨Subtype.val,csv⟩;let jU : C(↥(U ∩ V),U):=⟨fun x=>⟨x.1,x.2.1⟩,continuous_subtype_val.subtype_mk _⟩
 let jV : C(↥(U ∩ V),V):=⟨fun x=>⟨x.1,x.2.2⟩,continuous_subtype_val.subtype_mk _⟩;let getγ : ∀ (x : X) (hx : x ∈ U ∩ V),Path x₀UV ⟨x,hx⟩:=fun x hx =>
  if heq : x=x₀ then
   (Path.refl x₀UV).cast rfl (Subtype.ext heq)
  else
   (@PathConnectedSpace.somePath _ _ (isPathConnected_iff_pathConnectedSpace.mp hUVc) x₀UV ⟨x,hx⟩)
 let getα : ∀ (x : X) (hx : x ∈ U),Path x₀U ⟨x,hx⟩:=fun x hx =>
  if hxV : x ∈ V then (getγ x ⟨hx,hxV⟩).map jU.continuous
  else (@PathConnectedSpace.somePath _ _ (isPathConnected_iff_pathConnectedSpace.mp hUc) x₀U ⟨x,hx⟩)
 let getβ : ∀ (x : X) (hx : x ∈ V),Path x₀V ⟨x,hx⟩:=fun x hx =>
  if hxU : x ∈ U then (getγ x ⟨hxU,hx⟩).map jV.continuous
  else (@PathConnectedSpace.somePath _ _ (isPathConnected_iff_pathConnectedSpace.mp hVc) x₀V ⟨x,hx⟩)
 have getα_x₀ : getα x₀ hx₀U=Path.refl x₀U:=by
  simp only [getα,hx₀V,↓reduceDIte,getγ,dif_pos rfl];ext t;rfl
 have getβ_x₀ : getβ x₀ hx₀V=Path.refl x₀V:=by
  simp only [getβ,hx₀U,↓reduceDIte,getγ,dif_pos rfl];ext t;rfl
 let valU : ∀ {a b : X} (p : Path a b),range p ⊆ U -> K:=fun {a b} p hp =>
  let ha : a ∈ U:=hp ⟨0,p.source⟩;let hb : b ∈ U:=hp ⟨1,p.target⟩;ψU ⟦((getα a ha).trans (lpS p hp)).trans (getα b hb).symm⟧
 let valV : ∀ {a b : X} (p : Path a b),range p ⊆ V -> K:=fun {a b} p hp =>
  let ha : a ∈ V:=hp ⟨0,p.source⟩;let hb : b ∈ V:=hp ⟨1,p.target⟩;ψV ⟦((getβ a ha).trans (lpS p hp)).trans (getβ b hb).symm⟧
 have valU_eq_valV : ∀ {a b : X} (p : Path a b) (hpU : range p ⊆ U) (hpV : range p ⊆ V),valU p hpU=valV p hpV:=by
  intro a b p hpU hpV;let haU : a ∈ U:=hpU ⟨0,p.source⟩;let haV : a ∈ V:=hpV ⟨0,p.source⟩;let hbU : b ∈ U:=hpU ⟨1,p.target⟩;let hbV : b ∈ V:=hpV ⟨1,p.target⟩;let pUV : Path (⟨a,haU,haV⟩ : ↥(U ∩ V)) ⟨b,hbU,hbV⟩ :=
   lpS p (subset_inter hpU hpV)
  let loopUV : Path x₀UV x₀UV :=
   ((getγ a ⟨haU,haV⟩).trans pUV).trans (getγ b ⟨hbU,hbV⟩).symm
  have hU_eq : ((getα a haU).trans (lpS p hpU)).trans (getα b hbU).symm=loopUV.map jU.continuous:=by
   ext t
   simp only [getα,haV,hbV,↓reduceDIte,loopUV,Path.map_trans,Path.map_symm,Path.trans_apply,lpS,Path.map_coe,Function.comp_apply,Path.coe_mk_mk];split_ifs <;> rfl
  have hV_eq : ((getβ a haV).trans (lpS p hpV)).trans (getβ b hbV).symm=loopUV.map jV.continuous:=by
   ext t
   simp only [getβ,haU,hbU,↓reduceDIte,loopUV,Path.map_trans,Path.map_symm,Path.trans_apply,lpS,Path.map_coe,Function.comp_apply,Path.coe_mk_mk];split_ifs <;> rfl
  change ψU ⟦_⟧ = ψV ⟦_⟧;rw [hU_eq,hV_eq];exact DFunLike.congr_fun hcompat ⟦loopUV⟧
 let valPiece : ∀ {a b : X},Path a b -> K:=fun p =>
  if hpU : range p ⊆ U then valU p hpU
  else if hpV : range p ⊆ V then valV p hpV
  else 1
 have valPiece_refl : ∀ a : X,valPiece (Path.refl a)=1:=by
  intro a;by_cases haU : a ∈ U
  · have hp : range (Path.refl a) ⊆ U:=by rintro _ ⟨t,rfl⟩;exact haU
    simp only [valPiece,hp,↓reduceDIte,valU];have hhom : Path.Homotopic (((getα a haU).trans (lpS (Path.refl a) hp)).trans (getα a haU).symm) (Path.refl x₀U):=by
     rw [show lpS (Path.refl a) hp=Path.refl (⟨a,haU⟩ : U) from Path.ext (funext fun t=>rfl)]
     exact Path.Homotopic.trans (Path.Homotopic.hcomp (Path.Homotopic.trans_refl _) (Path.Homotopic.refl _)) (Path.Homotopic.trans_symm _)
    rw [Quotient.sound hhom];exact map_one ψU
  · have haV : a ∈ V:=by
     have:=hUV.symm ▸ mem_univ a;exact this.resolve_left haU
    have hp : range (Path.refl a) ⊆ V:=by rintro _ ⟨t,rfl⟩;exact haV
    have hnU : ¬ range (Path.refl a) ⊆ U:=fun h=>haU (h ⟨0,rfl⟩);simp only [valPiece,hnU,hp,↓reduceDIte,valV];have hhom : Path.Homotopic (((getβ a haV).trans (lpS (Path.refl a) hp)).trans (getβ a haV).symm) (Path.refl x₀V):=by
     rw [show lpS (Path.refl a) hp=Path.refl (⟨a,haV⟩ : V) from Path.ext (funext fun t=>rfl)]
     exact Path.Homotopic.trans (Path.Homotopic.hcomp (Path.Homotopic.trans_refl _) (Path.Homotopic.refl _)) (Path.Homotopic.trans_symm _)
    rw [Quotient.sound hhom];exact map_one ψV
 have valPiece_homotopic_U : ∀ {a b : X} {p q : Path a b}
  (hp : range p ⊆ U) (hq : range q ⊆ U)
  (h : Path.Homotopic (lpS p hp) (lpS q hq)),
  valPiece p=valPiece q:=by
  intro a b p q hp hq h;simp only [valPiece,hp,hq,↓reduceDIte,valU];congr 1
  exact Quotient.sound (Path.Homotopic.hcomp (Path.Homotopic.hcomp (Path.Homotopic.refl _) h) (Path.Homotopic.refl _))
 have valPiece_homotopic_V : ∀ {a b : X} {p q : Path a b}
  (hp : range p ⊆ V) (hq : range q ⊆ V)
  (h : Path.Homotopic (lpS p hp) (lpS q hq)),
  valPiece p=valPiece q:=by
  intro a b p q hp hq h;have hV_p : valPiece p=valV p hp:=by
   by_cases hpU : range p ⊆ U
   · simp only [valPiece,hpU,↓reduceDIte]
     exact valU_eq_valV p hpU hp
   · simp only [valPiece,hpU,hp,↓reduceDIte]
  have hV_q : valPiece q=valV q hq:=by
   by_cases hqU : range q ⊆ U
   · simp only [valPiece,hqU,↓reduceDIte]
     exact valU_eq_valV q hqU hq
   · simp only [valPiece,hqU,hq,↓reduceDIte]
  rw [hV_p,hV_q];simp only [valV];congr 1
  exact Quotient.sound (Path.Homotopic.hcomp (Path.Homotopic.hcomp (Path.Homotopic.refl _) h) (Path.Homotopic.refl _))
 have valPiece_trans_U : ∀ {a b c : X} (p : Path a b) (q : Path b c)
  (hp : range p ⊆ U) (hq : range q ⊆ U),
  valPiece (p.trans q)=valPiece q*valPiece p:=by
  intro a b c p q hp hq;have hpq : range (p.trans q) ⊆ U:=by
   rintro _ ⟨t,rfl⟩;simp only [Path.trans_apply];split_ifs <;> [exact hp ⟨_,rfl⟩;exact hq ⟨_,rfl⟩]
  simp only [valPiece,hp,hq,hpq,↓reduceDIte,valU];refine Eq.trans (congrArg ψU ?_) (map_mul ψU _ _)
  have ha:=hp ⟨0,p.source⟩;have hb:=hp ⟨1,p.target⟩;have hc:=hq ⟨1,q.target⟩
  have hloop : Path.Homotopic
   (((getα a ha).trans (lpS (p.trans q) hpq)).trans (getα c hc).symm)
   ((((getα a ha).trans (lpS p hp)).trans (getα b hb).symm).trans (((getα b hb).trans (lpS q hq)).trans (getα c hc).symm)):=by
   rw [lpS_trans p q hp hq hpq];exact zfg _ _ _ _ _
  exact Quotient.sound hloop
 have valPiece_trans_V : ∀ {a b c : X} (p : Path a b) (q : Path b c)
  (hp : range p ⊆ V) (hq : range q ⊆ V),
  valPiece (p.trans q)=valPiece q*valPiece p:=by
  intro a b c p q hp hq;have hpq : range (p.trans q) ⊆ V:=by
   rintro _ ⟨t,rfl⟩;simp only [Path.trans_apply];split_ifs <;> [exact hp ⟨_,rfl⟩;exact hq ⟨_,rfl⟩]
  have hV_pq : valPiece (p.trans q)=valV (p.trans q) hpq:=by
   by_cases hU' : range (p.trans q) ⊆ U
   · simp only [valPiece,hU',↓reduceDIte];exact valU_eq_valV _ hU' hpq
   · simp only [valPiece,hU',hpq,↓reduceDIte]
  have hV_p : valPiece p=valV p hp:=by
   by_cases hU' : range p ⊆ U
   · simp only [valPiece,hU',↓reduceDIte];exact valU_eq_valV _ hU' hp
   · simp only [valPiece,hU',hp,↓reduceDIte]
  have hV_q : valPiece q=valV q hq:=by
   by_cases hU' : range q ⊆ U
   · simp only [valPiece,hU',↓reduceDIte];exact valU_eq_valV _ hU' hq
   · simp only [valPiece,hU',hq,↓reduceDIte]
  rw [hV_pq,hV_p,hV_q];simp only [valV];refine Eq.trans (congrArg ψV ?_) (map_mul ψV _ _)
  have ha:=hp ⟨0,p.source⟩;have hb:=hp ⟨1,p.target⟩;have hc:=hq ⟨1,q.target⟩
  have hloop : Path.Homotopic
   (((getβ a ha).trans (lpS (p.trans q) hpq)).trans (getβ c hc).symm)
   ((((getβ a ha).trans (lpS p hp)).trans (getβ b hb).symm).trans (((getβ b hb).trans (lpS q hq)).trans (getβ c hc).symm)):=by
   rw [lpS_trans p q hp hq hpq];exact zfg _ _ _ _ _
  exact Quotient.sound hloop
 let seg : ∀ {a b : X} (p : Path a b) (N k : ℕ),Path (p.extend ((k:ℝ)/N)) (p.extend (((k+1 : ℕ):ℝ)/N)):=fun p N k =>
  p.truncateOfLE (by
   rcases eq_or_ne N 0 with rfl | hN
   · simp
   · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg N))
 have valPiece_eq_of_eq : ∀ {a b a' b' : X} (ha : a=a') (hb : b=b') (p : Path a b),valPiece (p.cast ha.symm hb.symm)=valPiece p:=by
  intro a b a' b' ha hb p;subst ha;subst hb;rfl
 have valPiece_trunc : ∀ {a b : X} (p : Path a b) {t₀ t₁ t₀' t₁' : ℝ} (h : t₀ ≤ t₁) (h' : t₀' ≤ t₁') (e₀ : t₀=t₀') (e₁ : t₁=t₁'),valPiece (p.truncateOfLE h)=valPiece (p.truncateOfLE h'):=by
  intro a b p t₀ t₁ t₀' t₁' h h' e₀ e₁;subst e₀;subst e₁;rfl
 have valPiece_const : ∀ {a b : X} (p : Path a b) (h : ∀ s,p s=a),valPiece p=1:=by
  intro a b p h;have hab : a=b:=(h 1).symm.trans p.target;subst hab;have hp : p=Path.refl a:=by ext s;exact h s
  rw [hp];exact valPiece_refl a
 let prodPrefix : ∀ {a b : X} (p : Path a b) (N M : ℕ),K:=fun p N M =>
  (List.range M).foldl (fun acc k=>valPiece (seg p N k)*acc) 1
 have prodPrefix_zero : ∀ {a b : X} (p : Path a b) (N : ℕ),prodPrefix p N 0=1:=fun _ _=>rfl;have prodPrefix_succ : ∀ {a b : X} (p : Path a b) (N M : ℕ),prodPrefix p N (M+1)=valPiece (seg p N M)*prodPrefix p N M:=by
  intro a b p N M;simp [prodPrefix,List.range_succ]
 have range_truncate_subset : ∀ {a b : X} (p : Path a b) {t₀ t₁ : ℝ} (ht₀ : 0<=t₀)
  (h01 : t₀<=t₁) (ht₁ : t₁<=1) {S : Set X},
  (∀ t ∈ Icc t₀ t₁,p.extend t ∈ S) ↔ range (p.truncateOfLE h01) ⊆ S:=by
  intro a b p t₀ t₁ ht₀ h01 ht₁ S;constructor
  · rintro hS _ ⟨s,rfl⟩
    apply hS
    exact ⟨le_min (le_max_right _ _) h01,min_le_right _ _⟩
  · intro hr t ht
    have ht01 : t ∈ Icc (0:ℝ) 1:=⟨ht₀.trans ht.1,ht.2.trans ht₁⟩;have hmem : (⟨t,ht01⟩ : I) ∈ univ:=trivial;have heq : (p.truncateOfLE h01) ⟨t,ht01⟩=p.extend t:=by
     simp only [Path.truncateOfLE,Path.cast_coe,Path.truncate,Path.coe_mk_mk];rw [max_eq_left ht.1,min_eq_left ht.2]
    rw [← heq];exact hr ⟨⟨t,ht01⟩,rfl⟩
 have seg_split_homotopic : ∀ {a b : X} (p : Path a b) (N M₂ k r : ℕ) (hN : 0 < N) (hM₂ : 0 < M₂)
  (hk : k < N) (hr : r<=M₂)
  (hsub : range (seg p N k) ⊆ U \/ range (seg p N k) ⊆ V),
  ∀ (h0r : (k:ℝ)/N<=((k*M₂+r : ℕ):ℝ)/(N*M₂ : ℕ)),
  (List.range r).foldl (fun acc j=>valPiece (seg p (N*M₂) (k*M₂+j))*acc) 1=valPiece (p.truncateOfLE h0r):=by
  intro a b p N M₂ k r hN hM₂ hk hr hsub;let t₀ : ℝ:=(k:ℝ)/N;let tr : ℝ:=((k*M₂+r : ℕ):ℝ)/(N*M₂ : ℕ);intro h0r;have hNM : (0:ℝ) < ((N*M₂ : ℕ):ℝ):=Nat.cast_pos.mpr (Nat.mul_pos hN hM₂);have hN_pos : (0:ℝ) < N:=Nat.cast_pos.mpr hN;have hM₂_pos : (0:ℝ) < M₂:=Nat.cast_pos.mpr hM₂;have ht₀_0 : 0<=t₀:=by positivity
  have hk1_1 : ((k+1 : ℕ):ℝ)/N<=1 :=
   div_le_one_of_le₀ (by exact_mod_cast hk) hN_pos.le
  have hk_le : t₀<=((k+1 : ℕ):ℝ)/N :=
   div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hN_pos.le
  have hIcc_sub : ∀ t ∈ Icc t₀ (((k+1 : ℕ):ℝ)/N),p.extend t ∈ U \/ p.extend t ∈ V:=by
   rcases hsub with hU' | hV'
   · intro t ht;left;exact (range_truncate_subset p ht₀_0 hk_le hk1_1).mpr hU' t ht
   · intro t ht;right;exact (range_truncate_subset p ht₀_0 hk_le hk1_1).mpr hV' t ht
  have h_all : (∀ t ∈ Icc t₀ (((k+1 : ℕ):ℝ)/N),p.extend t ∈ U) ∨
   (∀ t ∈ Icc t₀ (((k+1 : ℕ):ℝ)/N),p.extend t ∈ V):=by
   rcases hsub with hU' | hV'
   · left;exact (range_truncate_subset p ht₀_0 hk_le hk1_1).mpr hU'
   · right;exact (range_truncate_subset p ht₀_0 hk_le hk1_1).mpr hV'
  induction r with
  | zero =>
   simp only [List.range_zero,List.foldl_nil];have htr : tr=t₀:=by
    simp only [tr,t₀,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,add_zero];field_simp [hM₂_pos.ne']
   symm
   apply valPiece_const
   intro s;change p.extend (min (max (s:ℝ) t₀) tr)=p.extend t₀;rw [htr,min_eq_right (le_max_right _ _)]
  | succ r ih =>
   have hr' : r<=M₂:=Nat.le_of_succ_le hr;have h0r_prev : t₀<=((k*M₂+r : ℕ):ℝ)/(N*M₂ : ℕ):=by
    rw [div_le_div_iff₀ hN_pos hNM];push_cast;nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) hN_pos.le]
   have h_step : ((k*M₂+r : ℕ):ℝ)/(N*M₂ : ℕ) ≤
    ((k*M₂+(r+1) : ℕ):ℝ)/(N*M₂ : ℕ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (hNM).le
   have hr_le_1 : ((k*M₂+(r+1) : ℕ):ℝ)/(N*M₂ : ℕ)<=((k+1 : ℕ):ℝ)/N:=by
    rw [div_le_div_iff₀ (hNM) hN_pos];have : k*M₂+(r+1)<=(k+1)*M₂:=by nlinarith
    have hcast : ((k*M₂+(r+1) : ℕ):ℝ)<=(((k+1)*M₂ : ℕ):ℝ):=by exact_mod_cast this
    push_cast at hcast ⊢;nlinarith
   have htr1 : ((k*M₂+(r+1) : ℕ):ℝ)/(N*M₂ : ℕ)<=1:=hr_le_1.trans hk1_1;rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil];rw [ih hr' h0r_prev];have hval_eq : valPiece (seg p (N*M₂) (k*M₂+r))=valPiece (p.truncateOfLE h_step):=rfl
   rw [hval_eq];rcases h_all with hU_all | hV_all
   · have hp1 : range (p.truncateOfLE h0r_prev) ⊆ U :=
      (range_truncate_subset p ht₀_0 h0r_prev (h_step.trans htr1)).mp
       (fun t ht=>hU_all t ⟨ht.1,ht.2.trans (h_step.trans hr_le_1)⟩)
     have hp2 : range (p.truncateOfLE h_step) ⊆ U :=
      (range_truncate_subset p (ht₀_0.trans h0r_prev) h_step htr1).mp
       (fun t ht=>hU_all t ⟨h0r_prev.trans ht.1,ht.2.trans hr_le_1⟩)
     rw [← valPiece_trans_U _ _ hp1 hp2];apply valPiece_homotopic_U
     · exact zaf p ht₀_0 h0r_prev h_step htr1
        (fun t ht=>hU_all t ⟨ht.1,ht.2.trans hr_le_1⟩)
   · have hp1 : range (p.truncateOfLE h0r_prev) ⊆ V :=
      (range_truncate_subset p ht₀_0 h0r_prev (h_step.trans htr1)).mp
       (fun t ht=>hV_all t ⟨ht.1,ht.2.trans (h_step.trans hr_le_1)⟩)
     have hp2 : range (p.truncateOfLE h_step) ⊆ V :=
      (range_truncate_subset p (ht₀_0.trans h0r_prev) h_step htr1).mp
       (fun t ht=>hV_all t ⟨h0r_prev.trans ht.1,ht.2.trans hr_le_1⟩)
     rw [← valPiece_trans_V _ _ hp1 hp2];apply valPiece_homotopic_V
     · exact zaf p ht₀_0 h0r_prev h_step htr1
        (fun t ht=>hV_all t ⟨ht.1,ht.2.trans hr_le_1⟩)
 have prodPrefix_mul_refinement : ∀ {a b : X} (p : Path a b) (N M₂ M₁ : ℕ)
  (hN : 0 < N) (hM₂ : 0 < M₂) (hM₁ : M₁<=N)
  (hsub : ∀ k < N,range (seg p N k) ⊆ U \/ range (seg p N k) ⊆ V),
  prodPrefix p (N*M₂) (M₁*M₂)=prodPrefix p N M₁:=by
  intro a b p N M₂ M₁ hN hM₂ hM₁ hsub;induction M₁ with
  | zero=>simp [prodPrefix_zero]
  | succ M₁ ih =>
   have hM₁_lt : M₁ < N:=hM₁;have hM₁_le : M₁<=N:=Nat.le_of_lt hM₁_lt;rw [Nat.succ_mul];have hsplit : prodPrefix p (N*M₂) (M₁*M₂+M₂)=(List.range M₂).foldl (fun acc j=>valPiece (seg p (N*M₂) (M₁*M₂+j))*acc)
    (prodPrefix p (N*M₂) (M₁*M₂)):=by
    simp only [prodPrefix,List.range_add,List.foldl_append,List.foldl_map]
   have hfold_pull : ∀ (L : List ℕ) (f : ℕ -> K) (x₀ : K),L.foldl (fun acc j=>f j*acc) x₀=(L.foldl (fun acc j=>f j*acc) 1)*x₀:=by
    intro L f;induction L with
    | nil=>intro x₀;simp
    | cons a t ih_L =>
     intro x₀;simp only [List.foldl_cons,mul_one];rw [ih_L (f a*x₀),ih_L (f a),mul_assoc]
   rw [hsplit,hfold_pull,ih hM₁_le,prodPrefix_succ];congr 1
   have hs:=seg_split_homotopic p N M₂ M₁ M₂ hN hM₂ hM₁_lt le_rfl (hsub M₁ hM₁_lt) (by
    have h1 : (0:ℝ) < N:=Nat.cast_pos.mpr hN;have h2 : (0:ℝ) < M₂:=Nat.cast_pos.mpr hM₂
    rw [div_le_div_iff₀ h1 (Nat.cast_pos.mpr (Nat.mul_pos hN hM₂))];push_cast;nlinarith [mul_pos h1 h2]);rw [hs]
   refine valPiece_trunc p _ _ rfl ?_
   rw [div_eq_div_iff (Nat.cast_pos.mpr (Nat.mul_pos hN hM₂)).ne' (Nat.cast_pos.mpr hN).ne'];push_cast;ring
 have exists_valid_N : ∀ {a b : X} (p : Path a b),∃ N : ℕ,0 < N /\ ∀ k < N,range (seg p N k) ⊆ U \/ range (seg p N k) ⊆ V:=by
  intro a b p;let c : Bool -> Set I:=fun b=>if b then p ⁻¹' U else p ⁻¹' V;have hc₁ : ∀ b,IsOpen (c b):=fun b=>by
   cases b
   · exact hV.preimage p.continuous
   · exact hU.preimage p.continuous
  have hc₂ : (univ : Set I) ⊆ ⋃ b,c b:=by
   intro t _;have ht : p t ∈ U ∪ V:=hUV.symm ▸ mem_univ (p t);rcases ht with htU | htV
   · exact mem_iUnion.mpr ⟨true,htU⟩
   · exact mem_iUnion.mpr ⟨false,htV⟩
  obtain ⟨δ,hδ_pos,hball⟩:=lebesgue_number_lemma_of_metric isCompact_univ hc₁ hc₂;obtain ⟨N,hN_gt⟩:=exists_nat_gt (2/δ);have hN_pos : 0 < N:=by
   have : (0:ℝ) < N:=lt_trans (by positivity) hN_gt;exact_mod_cast this
  refine ⟨N,hN_pos,fun k hk => ?_⟩
  have hN_real : (0:ℝ) < N:=Nat.cast_pos.mpr hN_pos;have h1N : (1:ℝ)/N < δ:=by
   rw [div_lt_iff₀ hN_real];have : 2 < N*δ:=(div_lt_iff₀ hδ_pos).mp hN_gt;linarith
  let tmid : ℝ:=((k:ℝ)+1/2)/N;have htmid_0 : 0<=tmid:=by positivity
  have htmid_1 : tmid<=1:=by
   rw [div_le_one hN_real];have hk1 : (k:ℝ)+1<=N:=by exact_mod_cast hk
   linarith
  obtain ⟨b,hb⟩:=hball ⟨tmid,htmid_0,htmid_1⟩ trivial;have hsub_seg : range (seg p N k) ⊆ (if b then U else V):=by
   rintro _ ⟨s,rfl⟩;have hs_Icc : min (max (s:ℝ) ((k:ℝ)/N)) (((k+1 : ℕ):ℝ)/N) ∈
    Icc ((k:ℝ)/N) (((k+1 : ℕ):ℝ)/N) :=
    ⟨le_min (le_max_right _ _) (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hN_real.le),min_le_right _ _⟩
   have hs01 : min (max (s:ℝ) ((k:ℝ)/N)) (((k+1 : ℕ):ℝ)/N) ∈ Icc (0:ℝ) 1 :=
    ⟨le_trans (by positivity) hs_Icc.1,le_trans hs_Icc.2 (div_le_one_of_le₀ (by exact_mod_cast hk) hN_real.le)⟩
   have hdist : dist (⟨min (max (s:ℝ) ((k:ℝ)/N)) (((k+1 : ℕ):ℝ)/N),hs01⟩ : I)
    ⟨tmid,htmid_0,htmid_1⟩ < δ:=by
    rw [Subtype.dist_eq,Real.dist_eq];have hlo : (k:ℝ)/N<=min (max (s:ℝ) ((k:ℝ)/N)) (((k+1 : ℕ):ℝ)/N):=hs_Icc.1;have hhi : min (max (s:ℝ) ((k:ℝ)/N)) (((k+1 : ℕ):ℝ)/N)<=((k:ℝ)+1)/N:=by simpa using hs_Icc.2
    have h_abs : |min (max (s:ℝ) ((k:ℝ)/N)) (((k+1 : ℕ):ℝ)/N)-tmid| <= (1/2)/N:=midAbs hlo hhi
    calc |min (max (s:ℝ) ((k:ℝ)/N)) (((k+1 : ℕ):ℝ)/N)-tmid|
     <= (1/2)/N:=h_abs
     _ < 1/N:=by linarith [div_pos (by norm_num : (0:ℝ) < 1/2) hN_real,show (1:ℝ)/N=2*((1/2)/N) by ring]
     _ < δ:=h1N
   have hmem:=hb hdist;have hext : (seg p N k) s=p ⟨min (max (s:ℝ) ((k:ℝ)/N)) (((k+1 : ℕ):ℝ)/N),hs01⟩:=Path.extend_apply p hs01
   rw [hext];cases b <;> simpa [c] using hmem
  cases b
  · right;exact hsub_seg
  · left;exact hsub_seg
 let evalPath : ∀ {a b : X},Path a b -> K:=fun p =>
  let N:=(exists_valid_N p).choose;prodPrefix p N N
 have evalPath_eq_of_valid : ∀ {a b : X} (p : Path a b) (N : ℕ) (hN : 0 < N)
  (hsub : ∀ k < N,range (seg p N k) ⊆ U \/ range (seg p N k) ⊆ V),
  evalPath p=prodPrefix p N N:=by
  intro a b p N hN hsub;dsimp only [evalPath];have h0:=(exists_valid_N p).choose_spec;let N₀:=(exists_valid_N p).choose
  calc prodPrefix p N₀ N₀
   = prodPrefix p (N₀*N) (N₀*N):=(prodPrefix_mul_refinement p N₀ N N₀ h0.1 hN le_rfl h0.2).symm
   _=prodPrefix p (N*N₀) (N*N₀):=by rw [mul_comm N₀ N]
   _=prodPrefix p N N:=prodPrefix_mul_refinement p N N₀ N hN h0.1 le_rfl hsub
 have evalPath_homotopic : ∀ {a b : X} {p₀ p₁ : Path a b},Path.Homotopic p₀ p₁ -> evalPath p₀=evalPath p₁:=by
  intro a b p₀ p₁ ⟨H⟩;let c : Bool -> Set (I × I):=fun b=>if b then H ⁻¹' U else H ⁻¹' V;have hc₁ : ∀ b,IsOpen (c b):=fun b=>by
   cases b
   · exact hV.preimage H.continuous
   · exact hU.preimage H.continuous
  have hc₂ : (univ : Set (I × I)) ⊆ ⋃ b,c b:=by
   intro x _;have hx : H x ∈ U ∪ V:=hUV.symm ▸ mem_univ (H x);rcases hx with hxU | hxV
   · exact mem_iUnion.mpr ⟨true,hxU⟩
   · exact mem_iUnion.mpr ⟨false,hxV⟩
  obtain ⟨δ,hδ_pos,hball⟩:=lebesgue_number_lemma_of_metric isCompact_univ hc₁ hc₂;obtain ⟨N,hN_gt⟩:=exists_nat_gt (2/δ);have hN_pos : 0 < N:=by
   have : (0:ℝ) < N:=lt_trans (by positivity) hN_gt;exact_mod_cast this
  have hN_real : (0:ℝ) < N:=Nat.cast_pos.mpr hN_pos;have h1N : (1:ℝ)/N < δ:=by
   rw [div_lt_iff₀ hN_real];have : 2 < N*δ:=(div_lt_iff₀ hδ_pos).mp hN_gt;linarith
  have hsq : ∀ i < N,∀ j < N,(∀ q : I × I,(q.1:ℝ) ∈ Icc ((i:ℝ)/N) (((i+1 : ℕ):ℝ)/N) → (q.2:ℝ) ∈ Icc ((j:ℝ)/N) (((j+1 : ℕ):ℝ)/N) -> H q ∈ U) ∨
   (∀ q : I × I,(q.1:ℝ) ∈ Icc ((i:ℝ)/N) (((i+1 : ℕ):ℝ)/N) → (q.2:ℝ) ∈ Icc ((j:ℝ)/N) (((j+1 : ℕ):ℝ)/N) -> H q ∈ V):=by
   intro i hi j hj;let smid : ℝ:=((i:ℝ)+1/2)/N;let tmid : ℝ:=((j:ℝ)+1/2)/N;have hsmid : smid ∈ Icc (0:ℝ) 1:=⟨by positivity,by rw [div_le_one hN_real];linarith [(by exact_mod_cast hi : (i:ℝ)+1<=N)]⟩
   have htmid : tmid ∈ Icc (0:ℝ) 1:=⟨by positivity,by rw [div_le_one hN_real];linarith [(by exact_mod_cast hj : (j:ℝ)+1<=N)]⟩
   obtain ⟨b,hb⟩:=hball (⟨smid,hsmid⟩,⟨tmid,htmid⟩) trivial;have hsub : ∀ q : I × I,(q.1:ℝ) ∈ Icc ((i:ℝ)/N) (((i+1 : ℕ):ℝ)/N) →
    (q.2:ℝ) ∈ Icc ((j:ℝ)/N) (((j+1 : ℕ):ℝ)/N) -> H q ∈ (if b then U else V):=by
    intro q hq1 hq2;have hdist : dist q (⟨smid,hsmid⟩,⟨tmid,htmid⟩) < δ:=by
     rw [Prod.dist_eq];refine max_lt ?_ ?_
     · rw [Subtype.dist_eq,Real.dist_eq]
       have h1 : (q.1:ℝ)<=((i:ℝ)+1)/N:=by simpa using hq1.2
       have h2 : (i:ℝ)/N<=(q.1:ℝ):=hq1.1;have : |(q.1:ℝ)-smid| <= (1/2)/N:=midAbs h2 h1
       calc |(q.1:ℝ)-smid| <= (1/2)/N:=this
        _ < 1/N:=by linarith [div_pos (by norm_num : (0:ℝ) < 1/2) hN_real,show (1:ℝ)/N=2*((1/2)/N) by ring]
        _ < δ:=h1N
     · rw [Subtype.dist_eq,Real.dist_eq]
       have h1 : (q.2:ℝ)<=((j:ℝ)+1)/N:=by simpa using hq2.2
       have h2 : (j:ℝ)/N<=(q.2:ℝ):=hq2.1;have : |(q.2:ℝ)-tmid| <= (1/2)/N:=midAbs h2 h1
       calc |(q.2:ℝ)-tmid| <= (1/2)/N:=this
        _ < 1/N:=by linarith [div_pos (by norm_num : (0:ℝ) < 1/2) hN_real,show (1:ℝ)/N=2*((1/2)/N) by ring]
        _ < δ:=h1N
    have hmem:=hb hdist;cases b <;> simpa [c] using hmem
   cases b
   · right;exact hsub
   · left;exact hsub
  have hrow_valid : ∀ (i : ℕ) (hi : i ≤ N),∀ k < N,range (seg (H.eval ⟨(i:ℝ)/N,by positivity,div_le_one_of_le₀ (by exact_mod_cast hi) hN_real.le⟩) N k) ⊆ U ∨
   range (seg (H.eval ⟨(i:ℝ)/N,by positivity,div_le_one_of_le₀ (by exact_mod_cast hi) hN_real.le⟩) N k) ⊆ V:=by
   intro i hi k hk;have hi_grid : min i (N-1) < N:=lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN_pos one_pos);have hi_in : (i:ℝ)/N ∈ Icc (((min i (N-1) : ℕ):ℝ)/N)
    ((((min i (N-1)+1 : ℕ):ℝ))/N):=by
    by_cases hle : i<=N-1
    · rw [min_eq_left hle]
      exact ⟨le_rfl,div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hN_real.le⟩
    · have hi_eq : i=N:=le_antisymm hi (by omega)
      have hmin : min i (N-1)=N-1:=min_eq_right (by omega);rw [hmin,hi_eq,Nat.sub_add_cancel hN_pos];exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) hN_real.le,le_rfl⟩
   have hkk : (k:ℝ)/N ≤ ((k+1 : ℕ):ℝ)/N:=div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hN_real.le
   rcases hsq (min i (N-1)) hi_grid k hk with hU' | hV'
   · left;rintro _ ⟨u,rfl⟩
     apply hU' _ hi_in
     exact pjI (by positivity) (div_le_one_of_le₀ (by exact_mod_cast hk) hN_real.le) ⟨le_min (le_max_right _ _) hkk,min_le_right _ _⟩
   · right;rintro _ ⟨u,rfl⟩
     apply hV' _ hi_in
     exact pjI (by positivity) (div_le_one_of_le₀ (by exact_mod_cast hk) hN_real.le) ⟨le_min (le_max_right _ _) hkk,min_le_right _ _⟩
  have hrow_step : ∀ (i : ℕ) (hi : i < N),prodPrefix (H.eval ⟨((i+1 : ℕ):ℝ)/N,by positivity,div_le_one_of_le₀ (by exact_mod_cast hi) hN_real.le⟩) N N=prodPrefix (H.eval ⟨(i:ℝ)/N,by positivity,
   div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt hi) hN_real.le⟩) N N:=by
   intro i hi;have hs0 : (0:ℝ)<=(i:ℝ)/N:=by positivity
   have hs1 : ((i+1 : ℕ):ℝ)/N<=1:=div_le_one_of_le₀ (by exact_mod_cast hi) hN_real.le;have hs : (i:ℝ)/N<=((i+1 : ℕ):ℝ)/N :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hN_real.le
   let colPath : ∀ (j : ℕ) (hj : j<=N),Path (H (⟨(i:ℝ)/N,hs0,hs.trans hs1⟩,⟨(j:ℝ)/N,by positivity,div_le_one_of_le₀ (by exact_mod_cast hj) hN_real.le⟩))
    (H (⟨((i+1 : ℕ):ℝ)/N,hs0.trans hs,hs1⟩,⟨(j:ℝ)/N,by positivity,
    div_le_one_of_le₀ (by exact_mod_cast hj) hN_real.le⟩)):=fun j hj =>
    { toFun:=fun u=>H (⟨min (max (u:ℝ) ((i:ℝ)/N)) (((i+1 : ℕ):ℝ)/N),hs0.trans (le_min (le_max_right _ _) hs),(min_le_right _ _).trans hs1⟩,
       ⟨(j:ℝ)/N,by positivity,div_le_one_of_le₀ (by exact_mod_cast hj) hN_real.le⟩)
      continuous_toFun:=H.continuous.comp (Continuous.prodMk (Continuous.subtype_mk ((continuous_subtype_val.max continuous_const).min continuous_const) _)
       continuous_const)
      source':=by
       congr 2;ext;show min (max ((0 : I):ℝ) ((i:ℝ)/N)) (((i+1 : ℕ):ℝ)/N)=(i:ℝ)/N
       rw [Set.Icc.coe_zero,max_eq_right hs0,min_eq_left hs]
      target':=by
       congr 2;ext;show min (max ((1 : I):ℝ) ((i:ℝ)/N)) (((i+1 : ℕ):ℝ)/N)=((i+1 : ℕ):ℝ)/N
       rw [Set.Icc.coe_one,max_eq_left (hs.trans hs1),min_eq_right hs1] }
   have htele : ∀ (m : ℕ) (hm : m ≤ N),prodPrefix (H.eval ⟨((i+1 : ℕ):ℝ)/N,hs0.trans hs,hs1⟩) N m*valPiece (colPath 0 (Nat.zero_le N))=valPiece (colPath m hm)*prodPrefix (H.eval ⟨(i:ℝ)/N,hs0,hs.trans hs1⟩) N m:=by
    intro m hm;induction m with
    | zero=>simp [prodPrefix_zero]
    | succ m ih_m =>
     have hm_lt : m < N:=hm;have hm_le : m<=N:=Nat.le_of_lt hm_lt;rw [prodPrefix_succ,prodPrefix_succ,mul_assoc,ih_m hm_le,<- mul_assoc,<- mul_assoc];congr 1
     have ht0 : (0:ℝ)<=(m:ℝ)/N:=by positivity
     have ht1 : ((m+1 : ℕ):ℝ)/N<=1:=div_le_one_of_le₀ (by exact_mod_cast hm_lt) hN_real.le;have ht : (m:ℝ)/N<=((m+1 : ℕ):ℝ)/N :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hN_real.le
     let row0 : Path (H (⟨(i:ℝ)/N,hs0,hs.trans hs1⟩,⟨(m:ℝ)/N,ht0,ht.trans ht1⟩)) (H (⟨(i:ℝ)/N,hs0,hs.trans hs1⟩,⟨((m+1 : ℕ):ℝ)/N,ht0.trans ht,ht1⟩)) :=
      ((H.eval ⟨(i:ℝ)/N,hs0,hs.trans hs1⟩).truncateOfLE ht).cast (Path.extend_apply (H.eval ⟨(i:ℝ)/N,hs0,hs.trans hs1⟩) ⟨ht0,ht.trans ht1⟩).symm (Path.extend_apply (H.eval ⟨(i:ℝ)/N,hs0,hs.trans hs1⟩) ⟨ht0.trans ht,ht1⟩).symm
     let row1 : Path (H (⟨((i+1 : ℕ):ℝ)/N,hs0.trans hs,hs1⟩,⟨(m:ℝ)/N,ht0,ht.trans ht1⟩)) (H (⟨((i+1 : ℕ):ℝ)/N,hs0.trans hs,hs1⟩,⟨((m+1 : ℕ):ℝ)/N,ht0.trans ht,ht1⟩)) :=
      ((H.eval ⟨((i+1 : ℕ):ℝ)/N,hs0.trans hs,hs1⟩).truncateOfLE ht).cast (Path.extend_apply (H.eval ⟨((i+1 : ℕ):ℝ)/N,hs0.trans hs,hs1⟩) ⟨ht0,ht.trans ht1⟩).symm (Path.extend_apply (H.eval ⟨((i+1 : ℕ):ℝ)/N,hs0.trans hs,hs1⟩) ⟨ht0.trans ht,ht1⟩).symm
     have hrow0_eq : valPiece (seg (H.eval ⟨(i:ℝ)/N,hs0,hs.trans hs1⟩) N m)=valPiece row0 :=
      (valPiece_eq_of_eq (Path.extend_apply (H.eval ⟨(i:ℝ)/N,hs0,hs.trans hs1⟩) ⟨ht0,ht.trans ht1⟩) (Path.extend_apply (H.eval ⟨(i:ℝ)/N,hs0,hs.trans hs1⟩) ⟨ht0.trans ht,ht1⟩) _).symm
     have hrow1_eq : valPiece (seg (H.eval ⟨((i+1 : ℕ):ℝ)/N,hs0.trans hs,hs1⟩) N m)=valPiece row1 :=
      (valPiece_eq_of_eq (Path.extend_apply (H.eval ⟨((i+1 : ℕ):ℝ)/N,hs0.trans hs,hs1⟩) ⟨ht0,ht.trans ht1⟩) (Path.extend_apply (H.eval ⟨((i+1 : ℕ):ℝ)/N,hs0.trans hs,hs1⟩) ⟨ht0.trans ht,ht1⟩) _).symm
     rcases hsq i hi m hm_lt with h' | h'
     · skip
       have hr0 : range row0 ⊆ U:=by
        rintro _ ⟨u,rfl⟩
        exact h' (⟨(i:ℝ)/N,hs0,hs.trans hs1⟩,projIcc 0 1 zero_le_one (min (max (u:ℝ) ((m:ℝ)/N)) (((m+1 : ℕ):ℝ)/N))) ⟨le_rfl,hs⟩ (pjI ht0 ht1 ⟨le_min (le_max_right _ _) ht,min_le_right _ _⟩)
       have hr1 : range row1 ⊆ U:=by
        rintro _ ⟨u,rfl⟩
        exact h' (⟨((i+1 : ℕ):ℝ)/N,hs0.trans hs,hs1⟩,projIcc 0 1 zero_le_one (min (max (u:ℝ) ((m:ℝ)/N)) (((m+1 : ℕ):ℝ)/N))) ⟨hs,le_rfl⟩ (pjI ht0 ht1 ⟨le_min (le_max_right _ _) ht,min_le_right _ _⟩)
       have hc0 : range (colPath m hm_le) ⊆ U:=by
        rintro _ ⟨u,rfl⟩
        exact h' (⟨min (max (u:ℝ) ((i:ℝ)/N)) (((i+1 : ℕ):ℝ)/N),hs0.trans (le_min (le_max_right _ _) hs),(min_le_right _ _).trans hs1⟩,⟨(m:ℝ)/N,ht0,ht.trans ht1⟩) ⟨le_min (le_max_right _ _) hs,min_le_right _ _⟩ ⟨le_rfl,ht⟩
       have hc1 : range (colPath (m+1) hm) ⊆ U:=by
        rintro _ ⟨u,rfl⟩
        exact h' (⟨min (max (u:ℝ) ((i:ℝ)/N)) (((i+1 : ℕ):ℝ)/N),hs0.trans (le_min (le_max_right _ _) hs),(min_le_right _ _).trans hs1⟩,⟨((m+1 : ℕ):ℝ)/N,ht0.trans ht,ht1⟩) ⟨le_min (le_max_right _ _) hs,min_le_right _ _⟩ ⟨ht,le_rfl⟩
       have hval : valPiece (row0.trans (colPath (m+1) hm))=valPiece ((colPath m hm_le).trans row1) :=
        valPiece_homotopic_U _ _ (phSq H hs ht hs0 hs1 ht0 ht1 h')
       rw [valPiece_trans_U _ _ hr0 hc1,valPiece_trans_U _ _ hc0 hr1] at hval
       rw [hrow0_eq,hrow1_eq];exact hval.symm
     · skip
       have hr0 : range row0 ⊆ V:=by
        rintro _ ⟨u,rfl⟩
        exact h' (⟨(i:ℝ)/N,hs0,hs.trans hs1⟩,projIcc 0 1 zero_le_one (min (max (u:ℝ) ((m:ℝ)/N)) (((m+1 : ℕ):ℝ)/N))) ⟨le_rfl,hs⟩ (pjI ht0 ht1 ⟨le_min (le_max_right _ _) ht,min_le_right _ _⟩)
       have hr1 : range row1 ⊆ V:=by
        rintro _ ⟨u,rfl⟩
        exact h' (⟨((i+1 : ℕ):ℝ)/N,hs0.trans hs,hs1⟩,projIcc 0 1 zero_le_one (min (max (u:ℝ) ((m:ℝ)/N)) (((m+1 : ℕ):ℝ)/N))) ⟨hs,le_rfl⟩ (pjI ht0 ht1 ⟨le_min (le_max_right _ _) ht,min_le_right _ _⟩)
       have hc0 : range (colPath m hm_le) ⊆ V:=by
        rintro _ ⟨u,rfl⟩
        exact h' (⟨min (max (u:ℝ) ((i:ℝ)/N)) (((i+1 : ℕ):ℝ)/N),hs0.trans (le_min (le_max_right _ _) hs),(min_le_right _ _).trans hs1⟩,⟨(m:ℝ)/N,ht0,ht.trans ht1⟩) ⟨le_min (le_max_right _ _) hs,min_le_right _ _⟩ ⟨le_rfl,ht⟩
       have hc1 : range (colPath (m+1) hm) ⊆ V:=by
        rintro _ ⟨u,rfl⟩
        exact h' (⟨min (max (u:ℝ) ((i:ℝ)/N)) (((i+1 : ℕ):ℝ)/N),hs0.trans (le_min (le_max_right _ _) hs),(min_le_right _ _).trans hs1⟩,⟨((m+1 : ℕ):ℝ)/N,ht0.trans ht,ht1⟩) ⟨le_min (le_max_right _ _) hs,min_le_right _ _⟩ ⟨ht,le_rfl⟩
       have hval : valPiece (row0.trans (colPath (m+1) hm))=valPiece ((colPath m hm_le).trans row1) :=
        valPiece_homotopic_V _ _ (phSq H hs ht hs0 hs1 ht0 ht1 h')
       rw [valPiece_trans_V _ _ hr0 hc1,valPiece_trans_V _ _ hc0 hr1] at hval
       rw [hrow0_eq,hrow1_eq];exact hval.symm
   have h0_const : valPiece (colPath 0 (Nat.zero_le N))=1:=by
    apply valPiece_const
    intro u;simp [colPath,H.source]
   have hN_const : valPiece (colPath N le_rfl)=1:=by
    apply valPiece_const
    intro u;have hNN : (N:ℝ)/N=1:=div_self hN_real.ne';simp [colPath,hNN,H.target]
   have hfin:=htele N le_rfl;rw [h0_const,hN_const,mul_one,one_mul] at hfin;exact hfin
  have h0eq : (⟨((0 : ℕ):ℝ)/N,by positivity,div_le_one_of_le₀ (by exact_mod_cast Nat.zero_le N) hN_real.le⟩ : I)=0:=by ext;simp
  have hrow_all : ∀ (i : ℕ) (hi : i ≤ N),prodPrefix (H.eval ⟨(i:ℝ)/N,by positivity,div_le_one_of_le₀ (by exact_mod_cast hi) hN_real.le⟩) N N=prodPrefix p₀ N N:=by
   intro i hi;induction i with
   | zero =>
    exact congrArg (fun q=>prodPrefix q N N) ((congrArg H.eval h0eq).trans H.eval_zero)
   | succ i ih =>
    rw [hrow_step i hi,ih (Nat.le_of_lt hi)]
  have h1eq : (⟨(N:ℝ)/N,by positivity,div_le_one_of_le₀ le_rfl hN_real.le⟩ : I)=1:=by ext;exact div_self hN_real.ne'
  have hN_eq:=hrow_all N le_rfl
  have e1:=(congrArg H.eval h1eq).trans H.eval_one
  have e0:=(congrArg H.eval h0eq).trans H.eval_zero
  have hv1:=hrow_valid N le_rfl;rw [e1] at hv1
  have hv0:=hrow_valid 0 (Nat.zero_le N);rw [e0] at hv0
  rw [e1] at hN_eq
  rw [evalPath_eq_of_valid p₁ N hN_pos hv1,evalPath_eq_of_valid p₀ N hN_pos hv0]
  exact hN_eq.symm
 let ψ_fun : FundamentalGroup X x₀ -> K :=
  Quotient.lift evalPath (fun _ _ h=>evalPath_homotopic h)
 have hψ_mul : ∀ a b : FundamentalGroup X x₀,ψ_fun (a*b)=ψ_fun a*ψ_fun b:=by
  intro a b;rcases Quotient.exists_rep a with ⟨pa,rfl⟩
  rcases Quotient.exists_rep b with ⟨pb,rfl⟩
  change evalPath (pb.trans pa)=evalPath pa*evalPath pb;obtain ⟨Na,hNa_pos,hNa⟩:=exists_valid_N pa;obtain ⟨Nb,hNb_pos,hNb⟩:=exists_valid_N pb;let N:=max Na Nb;have hN_pos : 0 < N:=lt_of_lt_of_le hNa_pos (le_max_left _ _)
  have ha' : evalPath pa=prodPrefix pa (Na*Nb) (Na*Nb) :=
   by rw [evalPath_eq_of_valid pa Na hNa_pos hNa,prodPrefix_mul_refinement pa Na Nb Na hNa_pos hNb_pos le_rfl hNa]
  have hb' : evalPath pb=prodPrefix pb (Nb*Na) (Nb*Na) :=
   by rw [evalPath_eq_of_valid pb Nb hNb_pos hNb,prodPrefix_mul_refinement pb Nb Na Nb hNb_pos hNa_pos le_rfl hNb]
  let M:=Na*Nb;have hM_pos : 0 < M:=mul_pos hNa_pos hNb_pos;have hM_real : (0:ℝ) < M:=Nat.cast_pos.mpr hM_pos;have hpa_valid : ∀ k < M,range (seg pa M k) ⊆ U \/ range (seg pa M k) ⊆ V:=by
   intro k hk;have hq : k/Nb < Na:=Nat.div_lt_of_lt_mul (by rw [mul_comm];exact hk);have hsub:=hNa (k/Nb) hq
   have hkk : (k:ℝ)/M ≤ ((k+1 : ℕ):ℝ)/M:=div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hM_real.le
   have hl : ((k/Nb : ℕ):ℝ)/Na ≤ ((k/Nb+1 : ℕ):ℝ)/Na:=div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (k/Nb)) (Nat.cast_nonneg _)
   have hl1 : ((k/Nb+1 : ℕ):ℝ)/Na ≤ 1:=div_le_one_of_le₀ (by exact_mod_cast hq) (Nat.cast_nonneg _)
   refine hsub.imp ?_ ?_
   · intro hS
     rintro _ ⟨s,rfl⟩
     exact (range_truncate_subset pa (by positivity) hl hl1).mpr hS _ (zof rfl hNa_pos hNb_pos ⟨le_min (le_max_right _ _) hkk,min_le_right _ _⟩)
   · intro hS
     rintro _ ⟨s,rfl⟩
     exact (range_truncate_subset pa (by positivity) hl hl1).mpr hS _ (zof rfl hNa_pos hNb_pos ⟨le_min (le_max_right _ _) hkk,min_le_right _ _⟩)
  have hpb_valid : ∀ k < M,range (seg pb M k) ⊆ U \/ range (seg pb M k) ⊆ V:=by
   intro k hk;have hq : k/Na < Nb:=Nat.div_lt_of_lt_mul (hk);have hsub:=hNb (k/Na) hq
   have hkk : (k:ℝ)/M ≤ ((k+1 : ℕ):ℝ)/M:=div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hM_real.le
   have hl : ((k/Na : ℕ):ℝ)/Nb ≤ ((k/Na+1 : ℕ):ℝ)/Nb:=div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (k/Na)) (Nat.cast_nonneg _)
   have hl1 : ((k/Na+1 : ℕ):ℝ)/Nb ≤ 1:=div_le_one_of_le₀ (by exact_mod_cast hq) (Nat.cast_nonneg _)
   refine hsub.imp ?_ ?_
   · intro hS
     rintro _ ⟨s,rfl⟩
     exact (range_truncate_subset pb (by positivity) hl hl1).mpr hS _ (zof (mul_comm _ _) hNb_pos hNa_pos ⟨le_min (le_max_right _ _) hkk,min_le_right _ _⟩)
   · intro hS
     rintro _ ⟨s,rfl⟩
     exact (range_truncate_subset pb (by positivity) hl hl1).mpr hS _ (zof (mul_comm _ _) hNb_pos hNa_pos ⟨le_min (le_max_right _ _) hkk,min_le_right _ _⟩)
  have hext_left : ∀ t ∈ Icc (0:ℝ) (1/2),(pb.trans pa).extend t=pb.extend (2*t):=by
   intro t ht;have ht01 : t ∈ Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans (by norm_num)⟩;have h2t01 : 2*t ∈ Icc (0:ℝ) 1:=⟨by linarith [ht.1],by linarith [ht.2]⟩
   rw [Path.extend_apply (pb.trans pa) ht01,Path.trans_apply,Path.extend_apply pb h2t01];exact dif_pos ht.2
  have hext_right : ∀ t ∈ Icc (1/2:ℝ) 1,(pb.trans pa).extend t=pa.extend (2*t-1):=by
   intro t ht;have ht01 : t ∈ Icc (0:ℝ) 1:=⟨(by norm_num : (0:ℝ)<=1/2).trans ht.1,ht.2⟩;have h2t01 : 2*t-1 ∈ Icc (0:ℝ) 1:=⟨by linarith [ht.1],by linarith [ht.2]⟩
   rw [Path.extend_apply (pb.trans pa) ht01,Path.trans_apply,Path.extend_apply pa h2t01];split_ifs with hle
   · have hle' : t ≤ 1/2:=hle
     have ht_half : t=1/2:=le_antisymm hle' ht.1
     exact (congrArg pb (Subtype.ext (by show 2*t=1;linarith))).trans (pb.target.trans (pa.source.symm.trans (congrArg pa (Subtype.ext (by show (0:ℝ)=2*t-1;linarith)))))
   · rfl
  have hreparam_val : ∀ {c d : X} (q : Path c d) (t₀ t₁:ℝ) (ht₀ : 0<=t₀) (h01 : t₀<=t₁)
   (ht₁ : t₁<=1) (f : C(I,Icc t₀ t₁)) (hf0 : f 0=⟨t₀,le_rfl,h01⟩)
   (hf1 : f 1=⟨t₁,h01,le_rfl⟩)
   (hsub : range (q.truncateOfLE h01) ⊆ U \/ range (q.truncateOfLE h01) ⊆ V),
   let p' : Path (q.extend t₀) (q.extend t₁) :=
    { toFun:=fun s=>q.extend (f s).1
      continuous_toFun:=q.continuous_extend.comp (continuous_subtype_val.comp f.continuous)
      source':=by rw [hf0]
      target':=by rw [hf1] }
   valPiece p'=valPiece (q.truncateOfLE h01):=by
   intro c d q t₀ t₁ ht₀ h01 ht₁ f hf0 hf1 hsub p';let g : Path (⟨t₀,le_rfl,h01⟩ : Icc t₀ t₁) ⟨t₁,h01,le_rfl⟩ :=
    { toFun:=f,continuous_toFun:=f.continuous,source':=hf0,target':=hf1 }
   let g₀ : Path (⟨t₀,le_rfl,h01⟩ : Icc t₀ t₁) ⟨t₁,h01,le_rfl⟩ :=
    { toFun:=fun s=>⟨min (max (s:ℝ) t₀) t₁,⟨le_min (le_max_right _ _) h01,min_le_right _ _⟩⟩
      continuous_toFun:=Continuous.subtype_mk
       ((continuous_subtype_val.max continuous_const).min continuous_const) _
      source':=Subtype.ext (by simp [ht₀,h01])
      target':=Subtype.ext (by simp [ht₁,h01]) }
   have hg : Path.Homotopic g g₀:=phConv (convex_Icc t₀ t₁) g g₀;rcases hsub with hU' | hV'
   · have hIcc : ∀ t ∈ Icc t₀ t₁,q.extend t ∈ U :=
      (range_truncate_subset q ht₀ h01 ht₁).mpr hU'
     let fmap : C(Icc t₀ t₁,U) :=
      ⟨fun t=>⟨q.extend t.1,hIcc t.1 t.2⟩,(q.continuous_extend.comp csv).subtype_mk _⟩
     have hp'U : range p' ⊆ U:=by rintro _ ⟨s,rfl⟩;exact hIcc _ (f s).2
     have hm:=hg.map fmap;have hl : g.map fmap.continuous=lpS p' hp'U:=by ext s;rfl
     have hr : g₀.map fmap.continuous=lpS (q.truncateOfLE h01) hU':=by ext s;rfl
     exact valPiece_homotopic_U (p:=p') (q:=q.truncateOfLE h01) hp'U hU' hm
   · have hIcc : ∀ t ∈ Icc t₀ t₁,q.extend t ∈ V :=
      (range_truncate_subset q ht₀ h01 ht₁).mpr hV'
     let fmap : C(Icc t₀ t₁,V) :=
      ⟨fun t=>⟨q.extend t.1,hIcc t.1 t.2⟩,(q.continuous_extend.comp csv).subtype_mk _⟩
     have hp'V : range p' ⊆ V:=by rintro _ ⟨s,rfl⟩;exact hIcc _ (f s).2
     have hm:=hg.map fmap;have hl : g.map fmap.continuous=lpS p' hp'V:=by ext s;rfl
     have hr : g₀.map fmap.continuous=lpS (q.truncateOfLE h01) hV':=by ext s;rfl
     exact valPiece_homotopic_V (p:=p') (q:=q.truncateOfLE h01) hp'V hV' hm
  have hseg_left : ∀ k < M,valPiece (seg (pb.trans pa) (2*M) k)=valPiece (seg pb M k):=by
   intro k hk;have h0 : (k:ℝ)/(2*M : ℕ)<=1/2:=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)];have : (k:ℝ)<=M:=by exact_mod_cast hk.le
    push_cast;linarith
   have h1 : ((k+1 : ℕ):ℝ)/(2*M : ℕ)<=1/2:=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)];have : (k:ℝ)+1<=M:=by exact_mod_cast hk
    push_cast;linarith
   have hk_le : (k:ℝ)/M<=((k+1 : ℕ):ℝ)/M :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hM_real.le
   have hk1_1 : ((k+1 : ℕ):ℝ)/M<=1 :=
    div_le_one_of_le₀ (by exact_mod_cast hk) hM_real.le
   have hL_eq : (pb.trans pa).extend ((k:ℝ)/(2*M : ℕ))=pb.extend ((k:ℝ)/M):=by rw [hext_left _ ⟨by positivity,h0⟩];congr 1;push_cast;field_simp [hM_real.ne']
   have hR_eq : (pb.trans pa).extend (((k+1 : ℕ):ℝ)/(2*M : ℕ))=pb.extend (((k+1 : ℕ):ℝ)/M):=by
    rw [hext_left _ ⟨by positivity,h1⟩];congr 1;push_cast;field_simp [hM_real.ne']
   have hf_mem : ∀ s : I,2*min (max (s:ℝ) ((k:ℝ)/(2*M : ℕ)))
    (((k+1 : ℕ):ℝ)/(2*M : ℕ)) ∈ Icc ((k:ℝ)/M) (((k+1 : ℕ):ℝ)/M):=by
    intro s;have hlo : (k:ℝ)/(2*M : ℕ)<=min (max (s:ℝ) ((k:ℝ)/(2*M : ℕ)))
     (((k+1 : ℕ):ℝ)/(2*M : ℕ)) :=
     le_min (le_max_right _ _) (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity))
    have hhi : min (max (s:ℝ) ((k:ℝ)/(2*M : ℕ)))
     (((k+1 : ℕ):ℝ)/(2*M : ℕ))<=((k+1 : ℕ):ℝ)/(2*M : ℕ) :=
     min_le_right _ _
    constructor
    · calc (k:ℝ)/M=2*((k:ℝ)/(2*M : ℕ)):=by push_cast;field_simp [hM_real.ne']
       _<=_:=by linarith
    · calc 2*min (max (s:ℝ) ((k:ℝ)/(2*M : ℕ))) (((k+1 : ℕ):ℝ)/(2*M : ℕ))
       <= 2*(((k+1 : ℕ):ℝ)/(2*M : ℕ)):=by linarith
       _=((k+1 : ℕ):ℝ)/M:=by push_cast;field_simp [hM_real.ne']
   let f : C(I,Icc ((k:ℝ)/M) (((k+1 : ℕ):ℝ)/M)) :=
    ⟨fun s=>⟨2*min (max (s:ℝ) ((k:ℝ)/(2*M : ℕ))) (((k+1 : ℕ):ℝ)/(2*M : ℕ)),hf_mem s⟩,Continuous.subtype_mk (continuous_const.mul ((continuous_subtype_val.max continuous_const).min continuous_const)) _⟩
   have hf0 : f 0=⟨(k:ℝ)/M,le_rfl,hk_le⟩:=by
    ext;dsimp [f];have hle' : (k:ℝ)/(2*M : ℕ)<=((k+1 : ℕ):ℝ)/(2*M : ℕ) :=
     div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity)
    simp only [Set.Icc.coe_zero,max_eq_right (by positivity : (0:ℝ)<=(k:ℝ)/(2*M : ℕ)),min_eq_left hle'];push_cast;field_simp [hM_real.ne']
   have hf1 : f 1=⟨((k+1 : ℕ):ℝ)/M,hk_le,le_rfl⟩:=by
    ext;dsimp [f];have hle1 : ((k+1 : ℕ):ℝ)/(2*M : ℕ)<=1:=h1.trans (by norm_num);have hle' : (k:ℝ)/(2*M : ℕ)<=((k+1 : ℕ):ℝ)/(2*M : ℕ) :=
     div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity)
    simp only [Set.Icc.coe_one,max_eq_left (hle'.trans hle1),min_eq_right hle1];push_cast;field_simp [hM_real.ne']
   have hcast_eq : (seg (pb.trans pa) (2*M) k).cast hL_eq.symm hR_eq.symm =
    { toFun:=fun s=>pb.extend (f s).1
      continuous_toFun:=pb.continuous_extend.comp (continuous_subtype_val.comp f.continuous)
      source':=by rw [hf0]
      target':=by rw [hf1] }:=by
    ext s
    simp only [Path.cast_coe,seg,Path.truncateOfLE,Path.truncate,Path.coe_mk_mk,f];have hmin_mem : min (max (s:ℝ) ((k:ℝ)/(2*M : ℕ)))
     (((k+1 : ℕ):ℝ)/(2*M : ℕ)) ∈ Icc (0:ℝ) (1/2) :=
     ⟨le_trans (by positivity) (le_min (le_max_right _ _) (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity))),(min_le_right _ _).trans h1⟩
    exact hext_left _ hmin_mem
   exact (valPiece_eq_of_eq hL_eq hR_eq (seg (pb.trans pa) (2*M) k)).symm.trans ((congrArg (fun q=>valPiece q) hcast_eq).trans (hreparam_val pb ((k:ℝ)/M) (((k+1 : ℕ):ℝ)/M) (by positivity) hk_le hk1_1
    f hf0 hf1 (hpb_valid k hk)))
  have hseg_right : ∀ k < M,valPiece (seg (pb.trans pa) (2*M) (M+k))=valPiece (seg pa M k):=by
   intro k hk;have h0 : (1/2:ℝ)<=((M+k : ℕ):ℝ)/(2*M : ℕ):=by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)];push_cast;nlinarith
   have h1 : ((M+k+1 : ℕ):ℝ)/(2*M : ℕ)<=1:=by
    rw [div_le_one (by positivity)];have : M+k+1<=2*M:=by omega
    exact_mod_cast this
   have hk_le : (k:ℝ)/M<=((k+1 : ℕ):ℝ)/M :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hM_real.le
   have hk1_1 : ((k+1 : ℕ):ℝ)/M<=1 :=
    div_le_one_of_le₀ (by exact_mod_cast hk) hM_real.le
   have hL_eq : (pb.trans pa).extend (((M+k : ℕ):ℝ)/(2*M : ℕ))=pa.extend ((k:ℝ)/M):=by
    rw [hext_right _ ⟨h0,le_trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (M+k)) (by positivity)) h1⟩];congr 1;push_cast;field_simp [hM_real.ne'];ring
   have hR_eq : (pb.trans pa).extend (((M+k+1 : ℕ):ℝ)/(2*M : ℕ))=pa.extend (((k+1 : ℕ):ℝ)/M):=by
    rw [hext_right _ ⟨h0.trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (M+k)) (by positivity)),h1⟩];congr 1;push_cast;field_simp [hM_real.ne'];ring
   have hf_mem : ∀ s : I,2*min (max (s:ℝ) (((M+k : ℕ):ℝ)/(2*M : ℕ)))
    (((M+k+1 : ℕ):ℝ)/(2*M : ℕ))-1 ∈ Icc ((k:ℝ)/M) (((k+1 : ℕ):ℝ)/M):=by
    intro s;have hlo : ((M+k : ℕ):ℝ)/(2*M : ℕ)<=min (max (s:ℝ) (((M+k : ℕ):ℝ)/(2*M : ℕ)))
     (((M+k+1 : ℕ):ℝ)/(2*M : ℕ)) :=
     le_min (le_max_right _ _) (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (M+k)) (by positivity))
    have hhi : min (max (s:ℝ) (((M+k : ℕ):ℝ)/(2*M : ℕ)))
     (((M+k+1 : ℕ):ℝ)/(2*M : ℕ))<=((M+k+1 : ℕ):ℝ)/(2*M : ℕ) :=
     min_le_right _ _
    constructor
    · have : 2*(((M+k : ℕ):ℝ)/(2*M : ℕ))-1=(k:ℝ)/M:=by
       push_cast;field_simp [hM_real.ne'];ring
      linarith
    · have : 2*(((M+k+1 : ℕ):ℝ)/(2*M : ℕ))-1=((k+1 : ℕ):ℝ)/M:=by
       push_cast;field_simp [hM_real.ne'];ring
      linarith
   let f : C(I,Icc ((k:ℝ)/M) (((k+1 : ℕ):ℝ)/M)) :=
    ⟨fun s=>⟨2*min (max (s:ℝ) (((M+k : ℕ):ℝ)/(2*M : ℕ))) (((M+k+1 : ℕ):ℝ)/(2*M : ℕ))-1,hf_mem s⟩,Continuous.subtype_mk ((continuous_const.mul
     ((continuous_subtype_val.max continuous_const).min continuous_const)).sub continuous_const) _⟩
   have hf0 : f 0=⟨(k:ℝ)/M,le_rfl,hk_le⟩:=by
    ext;dsimp [f];have hle' : ((M+k : ℕ):ℝ)/(2*M : ℕ)<=((M+k+1 : ℕ):ℝ)/(2*M : ℕ) :=
     div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (M+k)) (by positivity)
    simp only [Set.Icc.coe_zero,max_eq_right (by positivity : (0:ℝ)<=((M+k : ℕ):ℝ)/(2*M : ℕ)),min_eq_left hle'];push_cast;field_simp [hM_real.ne'];ring
   have hf1 : f 1=⟨((k+1 : ℕ):ℝ)/M,hk_le,le_rfl⟩:=by
    ext;dsimp [f];have hle' : ((M+k : ℕ):ℝ)/(2*M : ℕ)<=((M+k+1 : ℕ):ℝ)/(2*M : ℕ) :=
     div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (M+k)) (by positivity)
    simp only [Set.Icc.coe_one,max_eq_left (hle'.trans h1),min_eq_right h1];push_cast;field_simp [hM_real.ne'];ring
   have hcast_eq : (seg (pb.trans pa) (2*M) (M+k)).cast hL_eq.symm hR_eq.symm =
    { toFun:=fun s=>pa.extend (f s).1
      continuous_toFun:=pa.continuous_extend.comp (continuous_subtype_val.comp f.continuous)
      source':=by rw [hf0]
      target':=by rw [hf1] }:=by
    ext s
    simp only [Path.cast_coe,seg,Path.truncateOfLE,Path.truncate,Path.coe_mk_mk,f];have hmin_mem : min (max (s:ℝ) (((M+k : ℕ):ℝ)/(2*M : ℕ)))
     (((M+k+1 : ℕ):ℝ)/(2*M : ℕ)) ∈ Icc (1/2:ℝ) 1 :=
     ⟨h0.trans (le_min (le_max_right _ _) (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (M+k)) (by positivity))),(min_le_right _ _).trans h1⟩
    exact hext_right _ hmin_mem
   exact (valPiece_eq_of_eq hL_eq hR_eq (seg (pb.trans pa) (2*M) (M+k))).symm.trans ((congrArg (fun q=>valPiece q) hcast_eq).trans (hreparam_val pa ((k:ℝ)/M) (((k+1 : ℕ):ℝ)/M) (by positivity) hk_le hk1_1
    f hf0 hf1 (hpa_valid k hk)))
  have hvalid_trans : ∀ k < 2*M,range (seg (pb.trans pa) (2*M) k) ⊆ U \/ range (seg (pb.trans pa) (2*M) k) ⊆ V:=by
   intro k hk;by_cases hkM : k < M
   · have h0 : (k:ℝ)/(2*M : ℕ)<=1/2:=by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)];push_cast;linarith [(by exact_mod_cast hkM.le : (k:ℝ)<=M)]
     have h1 : ((k+1 : ℕ):ℝ)/(2*M : ℕ)<=1/2:=by rw [div_le_div_iff₀ (by positivity) (by norm_num)];push_cast;linarith [(by exact_mod_cast hkM : (k:ℝ)+1<=M)]
     have hsub : range (seg (pb.trans pa) (2*M) k) ⊆ range (seg pb M k):=by
      rintro _ ⟨s,rfl⟩;have hmin_mem : min (max (s:ℝ) ((k:ℝ)/(2*M : ℕ)))
       (((k+1 : ℕ):ℝ)/(2*M : ℕ)) ∈ Icc (0:ℝ) (1/2) :=
       ⟨le_trans (by positivity) (le_min (le_max_right _ _) (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity))),(min_le_right _ _).trans h1⟩
      simp only [seg,Path.truncateOfLE,Path.cast_coe,Path.truncate,Path.coe_mk_mk];rw [hext_left _ hmin_mem];have hlo : (k:ℝ)/M<=2*min (max (s:ℝ) ((k:ℝ)/(2*M : ℕ)))
       (((k+1 : ℕ):ℝ)/(2*M : ℕ)):=by
       have h' : (k:ℝ)/(2*M : ℕ)<=min (max (s:ℝ) ((k:ℝ)/(2*M : ℕ)))
        (((k+1 : ℕ):ℝ)/(2*M : ℕ)) :=
        le_min (le_max_right _ _) (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity))
       have hdiv : 2*((k:ℝ)/(2*M : ℕ))=(k:ℝ)/M:=by push_cast;field_simp [hM_real.ne']
       linarith
      have hhi : 2*min (max (s:ℝ) ((k:ℝ)/(2*M : ℕ)))
       (((k+1 : ℕ):ℝ)/(2*M : ℕ))<=((k+1 : ℕ):ℝ)/M:=by
       have h':=min_le_right (max (s:ℝ) ((k:ℝ)/(2*M : ℕ))) (((k+1 : ℕ):ℝ)/(2*M : ℕ));have hdiv : 2*(((k+1 : ℕ):ℝ)/(2*M : ℕ))=((k+1 : ℕ):ℝ)/M:=by push_cast;field_simp [hM_real.ne']
       linarith
      have ht01 : 2*min (max (s:ℝ) ((k:ℝ)/(2*M : ℕ)))
       (((k+1 : ℕ):ℝ)/(2*M : ℕ)) ∈ Icc (0:ℝ) 1 :=
       ⟨le_trans (by positivity) hlo,le_trans hhi (div_le_one_of_le₀ (by exact_mod_cast hkM) hM_real.le)⟩
      refine ⟨⟨_,ht01⟩,?_⟩
      simp only [seg,Path.truncateOfLE,Path.cast_coe,Path.truncate,Path.coe_mk_mk];rw [max_eq_left hlo,min_eq_left hhi]
     rcases hpb_valid k hkM with hU' | hV'
     · left;exact hsub.trans hU'
     · right;exact hsub.trans hV'
   · obtain ⟨r,hr,rfl⟩ : ∃ r < M,M+r=k:=⟨k-M,by omega,by omega⟩
     have h0 : (1/2:ℝ)<=((M+r : ℕ):ℝ)/(2*M : ℕ):=by rw [div_le_div_iff₀ (by norm_num) (by positivity)];push_cast;nlinarith
     have h1 : ((M+r+1 : ℕ):ℝ)/(2*M : ℕ)<=1:=by
      rw [div_le_one (by positivity)];have : M+r+1<=2*M:=by omega
      exact_mod_cast this
     have hsub : range (seg (pb.trans pa) (2*M) (M+r)) ⊆ range (seg pa M r):=by
      rintro _ ⟨s,rfl⟩;have hmin_mem : min (max (s:ℝ) (((M+r : ℕ):ℝ)/(2*M : ℕ)))
       (((M+r+1 : ℕ):ℝ)/(2*M : ℕ)) ∈ Icc (1/2:ℝ) 1 :=
       ⟨h0.trans (le_min (le_max_right _ _) (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (M+r)) (by positivity))),(min_le_right _ _).trans h1⟩
      simp only [seg,Path.truncateOfLE,Path.cast_coe,Path.truncate,Path.coe_mk_mk];rw [hext_right _ hmin_mem];have hlo : (r:ℝ)/M<=2*min (max (s:ℝ) (((M+r : ℕ):ℝ)/(2*M : ℕ)))
       (((M+r+1 : ℕ):ℝ)/(2*M : ℕ))-1:=by
       have h' : ((M+r : ℕ):ℝ)/(2*M : ℕ)<=min (max (s:ℝ) (((M+r : ℕ):ℝ)/(2*M : ℕ)))
        (((M+r+1 : ℕ):ℝ)/(2*M : ℕ)) :=
        le_min (le_max_right _ _) (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (M+r)) (by positivity))
       have hdiv : 2*(((M+r : ℕ):ℝ)/(2*M : ℕ))-1=(r:ℝ)/M:=by push_cast;field_simp [hM_real.ne'];ring
       linarith
      have hhi : 2*min (max (s:ℝ) (((M+r : ℕ):ℝ)/(2*M : ℕ)))
       (((M+r+1 : ℕ):ℝ)/(2*M : ℕ))-1<=((r+1 : ℕ):ℝ)/M:=by
       have h':=min_le_right (max (s:ℝ) (((M+r : ℕ):ℝ)/(2*M : ℕ)))
        (((M+r+1 : ℕ):ℝ)/(2*M : ℕ))
       have hdiv : 2*(((M+r+1 : ℕ):ℝ)/(2*M : ℕ))-1=((r+1 : ℕ):ℝ)/M:=by push_cast;field_simp [hM_real.ne'];ring
       linarith
      have ht01 : 2*min (max (s:ℝ) (((M+r : ℕ):ℝ)/(2*M : ℕ)))
       (((M+r+1 : ℕ):ℝ)/(2*M : ℕ))-1 ∈ Icc (0:ℝ) 1 :=
       ⟨le_trans (by positivity) hlo,le_trans hhi (div_le_one_of_le₀ (by exact_mod_cast hr) hM_real.le)⟩
      refine ⟨⟨_,ht01⟩,?_⟩
      simp only [seg,Path.truncateOfLE,Path.cast_coe,Path.truncate,Path.coe_mk_mk];rw [max_eq_left hlo,min_eq_left hhi]
     rcases hpa_valid r hr with hU' | hV'
     · left;exact hsub.trans hU'
     · right;exact hsub.trans hV'
  rw [evalPath_eq_of_valid (pb.trans pa) (2*M) (by omega) hvalid_trans,evalPath_eq_of_valid pa M hM_pos hpa_valid,evalPath_eq_of_valid pb M hM_pos hpb_valid];have hsplit_prod : prodPrefix (pb.trans pa) (2*M) (2*M)=prodPrefix pa M M*prodPrefix pb M M:=by
   have hfold_pull : ∀ (L : List ℕ) (f : ℕ -> K) (x₀ : K),L.foldl (fun acc j=>f j*acc) x₀=(L.foldl (fun acc j=>f j*acc) 1)*x₀:=by
    intro L f;induction L with
    | nil=>intro x₀;simp
    | cons a t ih_L=>intro x₀;simp only [List.foldl_cons,mul_one];rw [ih_L (f a*x₀),ih_L (f a),mul_assoc]
   have hrg : List.range (2*M)=List.range M ++ (List.range M).map (M + ·):=by rw [two_mul,List.range_add]
   simp only [prodPrefix];rw [hrg];simp only [List.foldl_append,List.foldl_map];rw [hfold_pull];congr 1
   · have heq : ∀ r ≤ M,(List.range r).foldl (fun acc j=>valPiece (seg (pb.trans pa) (2*M) (M+j))*acc) 1 =
      (List.range r).foldl (fun acc j=>valPiece (seg pa M j)*acc) 1:=by
      intro r hr;induction r with
      | zero=>simp
      | succ r ih_r =>
       simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil];rw [ih_r (Nat.le_of_lt hr),hseg_right r hr]
     exact heq M le_rfl
   · have heq : ∀ r ≤ M,(List.range r).foldl (fun acc j=>valPiece (seg (pb.trans pa) (2*M) j)*acc) 1 =
      (List.range r).foldl (fun acc j=>valPiece (seg pb M j)*acc) 1:=by
      intro r hr;induction r with
      | zero=>simp
      | succ r ih_r =>
       simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil];rw [ih_r (Nat.le_of_lt hr),hseg_left r hr]
     exact heq M le_rfl
  exact hsplit_prod
 let ψ : FundamentalGroup X x₀ →* K :=
  { toFun:=ψ_fun
    map_one':=by
     change evalPath (Path.refl x₀)=1;rw [evalPath_eq_of_valid (Path.refl x₀) 1 zero_lt_one (fun k hk=>by left;rintro _ ⟨s,rfl⟩;exact hx₀U)]
     change valPiece (seg (Path.refl x₀) 1 0)*1=1;rw [mul_one];exact valPiece_const _ (fun s=>rfl)
    map_mul':=hψ_mul }
 have hψU : ψ.comp (FundamentalGroup.map iU x₀U)=ψU:=by
  ext γ
  rcases Quotient.exists_rep γ with ⟨p,rfl⟩
  change evalPath (p.map iU.continuous)=ψU ⟦p⟧;have hpU : range (p.map iU.continuous) ⊆ U:=by rintro _ ⟨s,rfl⟩;exact (p s).2
  rw [evalPath_eq_of_valid (p.map iU.continuous) 1 zero_lt_one (fun k hk=>by left;rintro _ ⟨s,rfl⟩;exact hpU ⟨_,rfl⟩)]
  simp only [prodPrefix,List.range_one,List.foldl_cons,List.foldl_nil,mul_one];have hseg1 : seg (p.map iU.continuous) 1 0=(p.map iU.continuous).cast (by simp) (by simp):=by ext s;exact (congrArg (p.map iU.continuous).extend (clampI s)).trans (Path.extend_extends' _ s)
  rw [hseg1,valPiece_eq_of_eq (by simp) (by simp)];simp only [valPiece,hpU,↓reduceDIte,valU];congr 1
  have hget : lpS (p.map iU.continuous) hpU=p:=by ext s;rfl
  have h2 : Path.Homotopic (((getα x₀ hx₀U).trans p).trans (getα x₀ hx₀U).symm) p:=by
   rw [getα_x₀,Path.refl_symm];exact (Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans _)
  rw [hget];exact Quotient.sound h2
 have hψV : ψ.comp (FundamentalGroup.map iV x₀V)=ψV:=by
  ext γ
  rcases Quotient.exists_rep γ with ⟨p,rfl⟩
  change evalPath (p.map iV.continuous)=ψV ⟦p⟧;have hpV : range (p.map iV.continuous) ⊆ V:=by rintro _ ⟨s,rfl⟩;exact (p s).2
  rw [evalPath_eq_of_valid (p.map iV.continuous) 1 zero_lt_one (fun k hk=>by right;rintro _ ⟨s,rfl⟩;exact hpV ⟨_,rfl⟩)]
  simp only [prodPrefix,List.range_one,List.foldl_cons,List.foldl_nil,mul_one];have hseg1 : seg (p.map iV.continuous) 1 0=(p.map iV.continuous).cast (by simp) (by simp):=by ext s;exact (congrArg (p.map iV.continuous).extend (clampI s)).trans (Path.extend_extends' _ s)
  rw [hseg1,valPiece_eq_of_eq (by simp) (by simp)];have hval : valPiece (p.map iV.continuous)=valV (p.map iV.continuous) hpV:=by
   by_cases hpU : range (p.map iV.continuous) ⊆ U
   · simp only [valPiece,hpU,↓reduceDIte];exact valU_eq_valV _ hpU hpV
   · simp only [valPiece,hpU,hpV,↓reduceDIte]
  rw [hval];simp only [valV];congr 1
  have hget : lpS (p.map iV.continuous) hpV=p:=by ext s;rfl
  have h2 : Path.Homotopic (((getβ x₀ hx₀V).trans p).trans (getβ x₀ hx₀V).symm) p:=by
   rw [getβ_x₀,Path.refl_symm];exact (Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans _)
  rw [hget];exact Quotient.sound h2
 refine ⟨ψ,⟨hψU,hψV⟩,fun ψ' ⟨hψ'U,hψ'V⟩ => ?_⟩
 ext γ
 rcases Quotient.exists_rep γ with ⟨p,rfl⟩
 obtain ⟨N,hN_pos,hN⟩:=exists_valid_N p;have hN_real : (0:ℝ) < N:=Nat.cast_pos.mpr hN_pos;have hgen : ⟦p⟧ ∈ Subgroup.closure
  (Set.range (FundamentalGroup.map iU x₀U) ∪ Set.range (FundamentalGroup.map iV x₀V)):=by
  let tailPath : ∀ (k : ℕ),Path x₀ (p.extend ((k:ℝ)/N)):=fun k =>
   let y:=p.extend ((k:ℝ)/N);if hyU : y ∈ U then (getα y hyU).map iU.continuous
   else
    have hyV : y ∈ V:=(hUV.symm ▸ mem_univ y).resolve_left hyU;(getβ y hyV).map iV.continuous
  have hgetC : ∀ (y : X) (hy : x₀=y) (hyU : y ∈ U) (s : I),((getα y hyU s : U) : X)=x₀:=by
   intro y hy hyU s;subst hy;rw [show getα x₀ hyU=Path.refl x₀U from getα_x₀];rfl
  have htailC : ∀ (k : ℕ) (hk : x₀=p.extend ((k:ℝ)/N)) (s : I),tailPath k s=x₀:=by
   intro k hk s;have hyU : p.extend ((k:ℝ)/N) ∈ U:=hk ▸ hx₀U
   have e : tailPath k=(getα _ hyU).map iU.continuous:=by simp only [tailPath,hyU,↓reduceDIte]
   rw [e];exact hgetC _ hk hyU s
  have hαβ : ∀ (y : X) (hU' : y ∈ U) (hV' : y ∈ V) (s : I),((getα y hU' s : U) : X)=((getβ y hV' s : V) : X):=by
   intro y hU' hV' s;simp only [getα,getβ,hU',hV',↓reduceDIte];rfl
  have hM_mem : ∀ M ≤ N,(⟦((p.truncateOfLE (by positivity : (0:ℝ)<=(M:ℝ)/N)).cast (by simp) rfl).trans (tailPath M).symm⟧ : FundamentalGroup X x₀) ∈
   Subgroup.closure
    (Set.range (FundamentalGroup.map iU x₀U) ∪ Set.range (FundamentalGroup.map iV x₀V)):=by
   intro M hM;induction M with
   | zero =>
    have hy0 : x₀=p.extend (((0 : ℕ):ℝ)/N):=by simp
    have hconst:=zeg hy0 ((p.truncateOfLE (by positivity : (0:ℝ)<=((0 : ℕ):ℝ)/N)).cast (by simp) rfl) (tailPath 0) (Path.refl x₀)
     (fun s=>by
      change p.extend (min (max (s:ℝ) 0) (((0 : ℕ):ℝ)/N))=x₀
      rw [Nat.cast_zero,zero_div,min_eq_right (le_max_right _ _),Path.extend_zero]) (htailC 0 hy0)
    have hone : @Eq (FundamentalGroup X x₀) ⟦((p.truncateOfLE (by positivity : (0:ℝ)<=((0 : ℕ):ℝ)/N)).cast (by simp) rfl).trans (tailPath 0).symm⟧ (1 : FundamentalGroup X x₀):=Quotient.sound hconst
    exact hone.symm ▸ Subgroup.one_mem (Subgroup.closure (Set.range (FundamentalGroup.map iU x₀U) ∪ Set.range (FundamentalGroup.map iV x₀V)))
   | succ M ih =>
    have hM_lt : M < N:=hM;have hM_le : M<=N:=Nat.le_of_lt hM_lt;let stepLoop : FundamentalGroup X x₀ :=
     ⟦((tailPath M).trans (seg p N M)).trans (tailPath (M+1)).symm⟧
    have hstep_mem : stepLoop ∈ Subgroup.closure
     (Set.range (FundamentalGroup.map iU x₀U) ∪ Set.range (FundamentalGroup.map iV x₀V)):=by
     rcases hN M hM_lt with hU' | hV'
     · apply Subgroup.subset_closure;left
       have haU:=hU' ⟨0,(seg p N M).source⟩;have hbU:=hU' ⟨1,(seg p N M).target⟩;have hta : tailPath M=(getα _ haU).map iU.continuous:=by simp only [tailPath,haU,↓reduceDIte]
       have htb : tailPath (M+1)=(getα _ hbU).map iU.continuous:=by simp only [tailPath,hbU,↓reduceDIte]
       refine ⟨⟦((getα _ haU).trans (lpS (seg p N M) hU')).trans (getα _ hbU).symm⟧,?_⟩
       change ⟦(((getα _ haU).trans (lpS (seg p N M) hU')).trans (getα _ hbU).symm).map iU.continuous⟧ = _;simp only [stepLoop,hta,htb,Path.map_trans,Path.map_symm];rfl
     · apply Subgroup.subset_closure;right
       have haV:=hV' ⟨0,(seg p N M).source⟩;have hbV:=hV' ⟨1,(seg p N M).target⟩;have hta : tailPath M=(getβ _ haV).map iV.continuous:=by
        by_cases haU : p.extend ((M:ℝ)/N) ∈ U
        · have e : tailPath M=(getα _ haU).map iU.continuous:=by simp only [tailPath,haU,↓reduceDIte]
          rw [e];ext s;exact hαβ _ haU haV s
        · simp only [tailPath,haU,↓reduceDIte]
       have htb : tailPath (M+1)=(getβ _ hbV).map iV.continuous:=by
        by_cases hbU : p.extend (((M+1 : ℕ):ℝ)/N) ∈ U
        · have e : tailPath (M+1)=(getα _ hbU).map iU.continuous:=by simp only [tailPath,hbU,↓reduceDIte]
          rw [e];ext s;exact hαβ _ hbU hbV s
        · simp only [tailPath,hbU,↓reduceDIte]
       refine ⟨⟦((getβ _ haV).trans (lpS (seg p N M) hV')).trans (getβ _ hbV).symm⟧,?_⟩
       change ⟦(((getβ _ haV).trans (lpS (seg p N M) hV')).trans (getβ _ hbV).symm).map iV.continuous⟧ = _;simp only [stepLoop,hta,htb,Path.map_trans,Path.map_symm];rfl
    let prev : FundamentalGroup X x₀ := ⟦((p.truncateOfLE (by positivity : (0:ℝ)<=(M:ℝ)/N)).cast (by simp) rfl).trans (tailPath M).symm⟧
    have hdecomp :
     (⟦((p.truncateOfLE (by positivity : (0:ℝ)<=((M+1 : ℕ):ℝ)/N)).cast (by simp) rfl).trans (tailPath (M+1)).symm⟧ : FundamentalGroup X x₀)=stepLoop*prev:=by
     have htrunc:=zaf p le_rfl (by positivity : (0:ℝ)<=(M:ℝ)/N)
      (show (M:ℝ)/N ≤ ((M+1 : ℕ):ℝ)/N from div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ M)) hN_real.le)
      (div_le_one_of_le₀ (Nat.cast_le.mpr hM) hN_real.le) (S:=univ) (fun _ _=>trivial)
     have htrunc' : Path.Homotopic
      ((p.truncateOfLE (by positivity : (0:ℝ)<=(M:ℝ)/N)).trans (seg p N M))
      (p.truncateOfLE (by positivity : (0:ℝ)<=((M+1 : ℕ):ℝ)/N)):=by
      exact htrunc.map ⟨Subtype.val,csv⟩
     let prefM:=(p.truncateOfLE (by positivity : (0:ℝ)<=(M:ℝ)/N)).cast (by simp : x₀=p.extend 0) rfl;let prefM1:=(p.truncateOfLE (by positivity : (0:ℝ)<=((M+1 : ℕ):ℝ)/N)).cast (by simp : x₀=p.extend 0) rfl
     have hy0 : x₀=p.extend 0:=by simp
     have hps : Path.Homotopic (prefM.trans (seg p N M)) prefM1:=hcast hy0 rfl htrunc'
     exact Quotient.sound (loop_step prefM (tailPath M) (seg p N M) prefM1 (tailPath (M+1)) hps)
    have hfin:=Subgroup.mul_mem _ hstep_mem (ih hM_le)
    exact (congrArg (fun g : FundamentalGroup X x₀=>g ∈ Subgroup.closure (Set.range (FundamentalGroup.map iU x₀U) ∪ Set.range (FundamentalGroup.map iV x₀V))) hdecomp).mpr hfin
  have hN_eq : (⟦((p.truncateOfLE (by positivity : (0:ℝ)<=(N:ℝ)/N)).cast (by simp) rfl).trans (tailPath N).symm⟧ : FundamentalGroup X x₀) = ⟦p⟧ := by
   have hNN : (N:ℝ)/N=1:=div_self hN_real.ne'
   have hy0 : x₀=p.extend ((N:ℝ)/N):=by rw [hNN,Path.extend_one]
   exact Quotient.sound (zeg hy0 _ (tailPath N) p (fun s=>by
    change p.extend (min (max (s:ℝ) 0) ((N:ℝ)/N))=p s
    rw [hNN,max_eq_left s.2.1,min_eq_left s.2.2];exact Path.extend_extends' p s) (htailC N hy0))
  exact Eq.mp (congrArg (fun z : FundamentalGroup X x₀=>z ∈ Subgroup.closure (Set.range (FundamentalGroup.map iU x₀U) ∪ Set.range (FundamentalGroup.map iV x₀V))) hN_eq) (hM_mem N le_rfl)
 have hsub_le : Subgroup.closure
  (Set.range (FundamentalGroup.map iU x₀U) ∪ Set.range (FundamentalGroup.map iV x₀V)) ≤
  MonoidHom.eqLocus ψ' ψ:=by
  refine (Subgroup.closure_le _).mpr ?_
  rintro g (⟨a,rfl⟩ | ⟨a,rfl⟩)
  · change ψ' (FundamentalGroup.map iU x₀U a)=ψ (FundamentalGroup.map iU x₀U a)
    exact DFunLike.congr_fun (hψ'U.trans hψU.symm) a
  · change ψ' (FundamentalGroup.map iV x₀V a)=ψ (FundamentalGroup.map iV x₀V a)
    exact DFunLike.congr_fun (hψ'V.trans hψV.symm) a
 exact hsub_le hgen
noncomputable def vkCop {X : Type*} [TopologicalSpace X]
 {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V=univ)
 (x₀ : X) (hx₀U : x₀ ∈ U) (hx₀V : x₀ ∈ V)
 (hUc : IsPathConnected U) (hVc : IsPathConnected V)
 (hUVsc : SimplyConnectedSpace ↥(U ∩ V)) :
 Monoid.Coprod (FundamentalGroup U ⟨x₀,hx₀U⟩) (FundamentalGroup V ⟨x₀,hx₀V⟩) ≃*
  FundamentalGroup X x₀:=by
 have hUVc : IsPathConnected (U ∩ V):=isPathConnected_iff_pathConnectedSpace.mpr inferInstance;let iU : C(U,X):=⟨Subtype.val,csv⟩;let iV : C(V,X):=⟨Subtype.val,csv⟩;let fwd : Monoid.Coprod (FundamentalGroup U ⟨x₀,hx₀U⟩) (FundamentalGroup V ⟨x₀,hx₀V⟩) →*
  FundamentalGroup X x₀ :=
  Monoid.Coprod.lift (FundamentalGroup.map iU ⟨x₀,hx₀U⟩) (FundamentalGroup.map iV ⟨x₀,hx₀V⟩)
 have hcompat :
  let jU : C(↥(U ∩ V),U):=⟨fun x=>⟨x.1,x.2.1⟩,continuous_subtype_val.subtype_mk _⟩;let jV : C(↥(U ∩ V),V):=⟨fun x=>⟨x.1,x.2.2⟩,continuous_subtype_val.subtype_mk _⟩
  (Monoid.Coprod.inl.comp (FundamentalGroup.map jU ⟨x₀,hx₀U,hx₀V⟩) : FundamentalGroup ↥(U ∩ V) ⟨x₀,hx₀U,hx₀V⟩ →* Monoid.Coprod (FundamentalGroup U ⟨x₀,hx₀U⟩) (FundamentalGroup V ⟨x₀,hx₀V⟩)) =
  Monoid.Coprod.inr.comp (FundamentalGroup.map jV ⟨x₀,hx₀U,hx₀V⟩):=by
  apply MonoidHom.ext;intro γ
  rw [Subsingleton.elim γ 1,map_one,map_one]
 have hψ:=(zdg (K:=Monoid.Coprod (FundamentalGroup U ⟨x₀,hx₀U⟩) (FundamentalGroup V ⟨x₀,hx₀V⟩)) hU hV hUV x₀ hx₀U hx₀V hUc hVc hUVc Monoid.Coprod.inl Monoid.Coprod.inr hcompat).choose_spec.1;let bwd : FundamentalGroup X x₀ →*
  Monoid.Coprod (FundamentalGroup U ⟨x₀,hx₀U⟩) (FundamentalGroup V ⟨x₀,hx₀V⟩) :=
  (zdg (K:=Monoid.Coprod (FundamentalGroup U ⟨x₀,hx₀U⟩) (FundamentalGroup V ⟨x₀,hx₀V⟩)) hU hV hUV x₀ hx₀U hx₀V hUc hVc hUVc Monoid.Coprod.inl Monoid.Coprod.inr hcompat).choose
 refine ⟨⟨fwd,bwd,?_,?_⟩,map_mul fwd⟩
 · intro z
   have hcomp : bwd.comp fwd=MonoidHom.id _:=by
    apply Monoid.Coprod.hom_ext
    · rw [MonoidHom.comp_assoc,Monoid.Coprod.lift_comp_inl];exact hψ.1
    · rw [MonoidHom.comp_assoc,Monoid.Coprod.lift_comp_inr];exact hψ.2
   exact DFunLike.congr_fun hcomp z
 · intro γ
   have hcomp : fwd.comp bwd=MonoidHom.id (FundamentalGroup X x₀):=by
    refine (zdg (K:=FundamentalGroup X x₀) hU hV hUV x₀ hx₀U hx₀V hUc hVc hUVc (FundamentalGroup.map iU ⟨x₀,hx₀U⟩) (FundamentalGroup.map iV ⟨x₀,hx₀V⟩) (by ext z;rcases Quotient.exists_rep z with ⟨p,rfl⟩;rfl)).unique ⟨?_,?_⟩ ⟨rfl,rfl⟩
    · rw [MonoidHom.comp_assoc,hψ.1,Monoid.Coprod.lift_comp_inl]
    · rw [MonoidHom.comp_assoc,hψ.2,Monoid.Coprod.lift_comp_inr]
   exact DFunLike.congr_fun hcomp γ
noncomputable def vkQuot {X : Type*} [TopologicalSpace X]
 {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V=univ)
 (x₀ : X) (hx₀U : x₀ ∈ U) (hx₀V : x₀ ∈ V)
 (hUc : IsPathConnected U) (hVsc : SimplyConnectedSpace V)
 (hUVc : IsPathConnected (U ∩ V)) :
 let jU : C(↥(U ∩ V),U):=⟨fun x=>⟨x.1,x.2.1⟩,continuous_subtype_val.subtype_mk _⟩;(FundamentalGroup U ⟨x₀,hx₀U⟩ ⧸ Subgroup.normalClosure (Set.range (FundamentalGroup.map jU ⟨x₀,hx₀U,hx₀V⟩))) ≃*
  FundamentalGroup X x₀:=by
 intro jU;have hVc : IsPathConnected V:=isPathConnected_iff_pathConnectedSpace.mpr inferInstance;let iU : C(U,X):=⟨Subtype.val,csv⟩;let iV : C(V,X):=⟨Subtype.val,csv⟩;let jV : C(↥(U ∩ V),V):=⟨fun x=>⟨x.1,x.2.2⟩,continuous_subtype_val.subtype_mk _⟩
 let N:=Subgroup.normalClosure (Set.range (FundamentalGroup.map jU ⟨x₀,hx₀U,hx₀V⟩));have hle : N<=(FundamentalGroup.map iU ⟨x₀,hx₀U⟩).ker:=by
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨γ,rfl⟩;change FundamentalGroup.map iU ⟨x₀,hx₀U⟩ (FundamentalGroup.map jU ⟨x₀,hx₀U,hx₀V⟩ γ)=1;have heq : FundamentalGroup.map iU ⟨x₀,hx₀U⟩ (FundamentalGroup.map jU ⟨x₀,hx₀U,hx₀V⟩ γ)=FundamentalGroup.map iV ⟨x₀,hx₀V⟩ (FundamentalGroup.map jV ⟨x₀,hx₀U,hx₀V⟩ γ):=by
   rcases Quotient.exists_rep γ with ⟨p,rfl⟩;rfl
  rw [heq];have : FundamentalGroup.map jV ⟨x₀,hx₀U,hx₀V⟩ γ=1:=Subsingleton.elim _ 1;rw [this,map_one]
 let fwd : (FundamentalGroup U ⟨x₀,hx₀U⟩ ⧸ N) →* FundamentalGroup X x₀ :=
  QuotientGroup.lift N (FundamentalGroup.map iU ⟨x₀,hx₀U⟩) hle
 have hcompat :
  (QuotientGroup.mk' N).comp (FundamentalGroup.map jU ⟨x₀,hx₀U,hx₀V⟩) =
  (1 : FundamentalGroup V ⟨x₀,hx₀V⟩ →* (FundamentalGroup U ⟨x₀,hx₀U⟩ ⧸ N)).comp
   (FundamentalGroup.map jV ⟨x₀,hx₀U,hx₀V⟩):=by
  ext γ
  simp only [MonoidHom.comp_apply,MonoidHom.one_apply,QuotientGroup.mk'_apply];rw [QuotientGroup.eq_one_iff];exact Subgroup.subset_normalClosure ⟨γ,rfl⟩
 have hψ:=(zdg hU hV hUV x₀ hx₀U hx₀V hUc hVc hUVc (QuotientGroup.mk' N) 1 hcompat).choose_spec.1;let bwd : FundamentalGroup X x₀ →* (FundamentalGroup U ⟨x₀,hx₀U⟩ ⧸ N) :=
  (zdg hU hV hUV x₀ hx₀U hx₀V hUc hVc hUVc (QuotientGroup.mk' N) 1 hcompat).choose
 refine ⟨⟨fwd,bwd,?_,?_⟩,map_mul fwd⟩
 · intro q
   have hcomp : bwd.comp fwd=MonoidHom.id _:=by
    apply QuotientGroup.monoidHom_ext
    rw [MonoidHom.comp_assoc,show fwd.comp (QuotientGroup.mk' N)=FundamentalGroup.map iU ⟨x₀,hx₀U⟩ from rfl];exact hψ.1
   exact DFunLike.congr_fun hcomp q
 · intro γ
   have hcomp : fwd.comp bwd=MonoidHom.id (FundamentalGroup X x₀):=by
    have hV1 : FundamentalGroup.map iV ⟨x₀,hx₀V⟩=1:=by ext z;have : z=1:=Subsingleton.elim z 1;rw [this,map_one,map_one]
    refine (zdg (K:=FundamentalGroup X x₀) hU hV hUV x₀ hx₀U hx₀V hUc hVc hUVc (FundamentalGroup.map iU ⟨x₀,hx₀U⟩) (FundamentalGroup.map iV ⟨x₀,hx₀V⟩) (by ext z;rcases Quotient.exists_rep z with ⟨p,rfl⟩;rfl)).unique ⟨?_,?_⟩ ⟨rfl,rfl⟩
    · rw [MonoidHom.comp_assoc,hψ.1]
      rfl
    · rw [MonoidHom.comp_assoc,hψ.2,MonoidHom.comp_one,hV1]
   exact DFunLike.congr_fun hcomp γ
lemma ztd {X : Type*} [TopologicalSpace X] {a b : X} {p q : Path a b} (h : Path.Homotopic p q) : Path.Homotopic p.symm q.symm :=
 let ⟨H⟩:=h;⟨H.symm₂⟩
end VanKampen
section DiskWithHoles
abbrev Cnz:={ z : ℂ // z ≠ 0 }
noncomputable def zmb (a : ℂ) (ha : a ≠ 0) : AddSubgroup.zmultiples a ≃+ ℤ where
 toFun x:=x.2.choose
 invFun n:=⟨n • a,n,rfl⟩
 left_inv x:=by
  ext
  exact x.2.choose_spec
 right_inv n:=by
  have h:=(⟨n • a,n,rfl⟩ : AddSubgroup.zmultiples a).2.choose_spec;exact smul_left_injective ℤ ha h
 map_add' x y:=by
  have hx:=x.2.choose_spec;have hy:=y.2.choose_spec;have hxy:=(x+y).2.choose_spec
  apply smul_left_injective ℤ ha
  exact hxy.trans ((congrArg₂ (· + ·) hx.symm hy.symm).trans (add_smul _ _ _).symm)
noncomputable def zhb : FundamentalGroup Cnz ⟨1,one_ne_zero⟩ ≃* FreeGroup (Fin 1) :=
 let e1:=Complex.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv (⟨0,by simp⟩ : (fun z : ℂ=>(⟨_,z.exp_ne_zero⟩ : Cnz)) ⁻¹' {⟨1,one_ne_zero⟩})
 let hne : (2*Real.pi*Complex.I : ℂ) ≠ 0:=by simp [Real.pi_ne_zero,Complex.I_ne_zero]
 let e2 : (Multiplicative (AddSubgroup.zmultiples (2*Real.pi*Complex.I)))ᵐᵒᵖ ≃*
  Multiplicative ℤ :=
  { toFun:=fun x=>Multiplicative.ofAdd (zmb (2*Real.pi*Complex.I) hne x.unop.toAdd)
    invFun:=fun n=>MulOpposite.op (Multiplicative.ofAdd ((zmb (2*Real.pi*Complex.I) hne).symm n.toAdd))
    left_inv:=fun x=>by simp
    right_inv:=fun n=>by simp
    map_mul':=fun x y=>by simp [MulOpposite.unop_mul,add_comm] }
 let e3 : Multiplicative ℤ ≃* FreeGroup (Fin 1) :=
  { toFun:=fun n=>FreeGroup.of 0^n.toAdd
    invFun:=FreeGroup.lift (fun _=>Multiplicative.ofAdd (1 : ℤ))
    left_inv:=fun n=>by simp only [map_zpow,FreeGroup.lift_apply_of];rw [← ofAdd_zsmul];simp
    right_inv:=fun g=>by
     induction g using FreeGroup.induction_on with
     | C1=>simp
     | of i=>fin_cases i;simp
     | inv_of i _=>fin_cases i;simp
     | mul a b iha ihb=>simp [map_mul,zpow_add,iha,ihb]
    map_mul':=fun a b=>by simp [zpow_add] }
 (e1.trans e2).trans e3
noncomputable def zl : Path (⟨1,one_ne_zero⟩ : Cnz) ⟨1,one_ne_zero⟩ where
 toFun s:=⟨Complex.exp (2*Real.pi*Complex.I*s),Complex.exp_ne_zero _⟩
 continuous_toFun:=(Complex.continuous_exp.comp (by fun_prop)).subtype_mk _
 source':=Subtype.ext (by simp)
 target':=Subtype.ext (by
  change Complex.exp (2*Real.pi*Complex.I*((1 : I):ℝ))=1;simp)
lemma zmc : zhb ⟦zl⟧ = FreeGroup.of 0:=by
 let hp:=Complex.isAddQuotientCoveringMap_exp;let pC : C(ℂ,Cnz):=⟨fun z=>⟨Complex.exp z,Complex.exp_ne_zero z⟩,hp.continuous⟩;let e₀ : pC ⁻¹' {⟨1,one_ne_zero⟩}:=⟨0,Subtype.ext Complex.exp_zero⟩
 let e₁ : pC ⁻¹' {⟨1,one_ne_zero⟩}:=⟨2*Real.pi*Complex.I,Subtype.ext Complex.exp_two_pi_mul_I⟩;let Γ : Path (0 : ℂ) (2*Real.pi*Complex.I) :=
  { toFun:=fun s=>2*Real.pi*Complex.I*s
    continuous_toFun:=by fun_prop
    source':=by simp
    target':=by simp }
 have hmap : Γ.map pC.continuous=zl.cast (Subtype.ext Complex.exp_zero)
  (Subtype.ext Complex.exp_two_pi_mul_I):=by
  ext s;rfl
 have hmon : hp.isCoveringMap.monodromy ⟦zl⟧ e₀=e₁:=by
  refine hp.isCoveringMap.monodromy_eq_of_map_eq (Γ := ⟦Γ⟧) ?_
  exact congrArg Path.Homotopic.Quotient.mk hmap
 let g0 : AddSubgroup.zmultiples (2*Real.pi*Complex.I) :=
  ⟨2*Real.pi*Complex.I,1,by simp⟩
 have happly : hp.fundamentalGroupToMulOpposite e₀ ⟦zl⟧ = MulOpposite.op (Multiplicative.ofAdd g0):=by
  refine (IsAddQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_Iff ..).mpr ?_;change (g0 +ᵥ (0 : ℂ))=(hp.isCoveringMap.monodromy ⟦zl⟧ e₀).1;rw [hmon];simp [g0,e₁,AddSubgroup.vadd_def]
 have hne : (2*Real.pi*Complex.I : ℂ) ≠ 0:=by simp [Real.pi_ne_zero,Complex.I_ne_zero]
 have he2 : zmb (2*Real.pi*Complex.I) hne g0=1:=by
  apply smul_left_injective ℤ hne
  exact g0.2.choose_spec.trans (one_zsmul _).symm
 change (FreeGroup.of 0^(zmb (2*Real.pi*Complex.I) hne ((hp.fundamentalGroupEquiv e₀ ⟦zl⟧).unop.toAdd)))=FreeGroup.of 0;have he1_val : hp.fundamentalGroupEquiv e₀ ⟦zl⟧ = MulOpposite.op (Multiplicative.ofAdd g0) :=
  happly
 rw [he1_val];simp [he2]
def dH (n : ℕ) (R' r':ℝ) : Set ℂ :=
 { z : ℂ | ‖z‖ <= R' /\ ∀ i : Fin n,r'<=‖z-2*(i : ℂ)‖ }
noncomputable def baseD : ℂ:=(5/4:ℝ)*Complex.I
lemma bDmD {n : ℕ} {R' r' : ℝ} (hR : 2*(n:ℝ)+2<=R') (hr2 : r'<=4/5) : baseD ∈ dH n R' r':=by
 refine ⟨?_,fun i => ?_⟩
 · have hn0 : (0:ℝ)<=n:=Nat.cast_nonneg n
   calc ‖baseD‖ = 5/4:=by simp [baseD]
    _<=2*(n:ℝ)+2:=by linarith
    _<=R':=hR
 · have h_im : (baseD-2*(i : ℂ)).im=5/4:=by simp [baseD]
   calc r'<=4/5:=hr2
    _<=5/4:=by norm_num
    _ = |(baseD-2*(i : ℂ)).im| := by rw [h_im];norm_num
    _<=‖baseD-2*(i : ℂ)‖ := Complex.abs_im_le_norm _
noncomputable def rRet (c z : ℂ) : ℂ:=c+(‖z-c‖⁻¹:ℝ) • (z-c)
lemma zpb {c z : ℂ} (hz : z ≠ c) : ‖rRet c z-c‖ = 1:=by
 simp only [rRet,add_sub_cancel_left,Complex.real_smul,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_inv,abs_norm];exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))
lemma zld {X : Type*} [TopologicalSpace X] {f : X -> ℂ} (hf : Continuous f) (h0 : ∀ x,f x ≠ 0) : Continuous (fun x=>rRet 0 (f x)):=by
 unfold rRet;simp only [sub_zero,zero_add];exact ((continuous_norm.comp hf).inv₀ (fun x=>norm_ne_zero_iff.mpr (h0 x))).smul hf
noncomputable def za (u:ℝ) : ℝ:=smTr (2*u-1/2)
lemma zgb : ContDiff ℝ ∞ za:=stcd.comp (by fun_prop)
lemma tp0 {u : ℝ} (hu : u<=1/4) : za u=0:=st0 (by linarith)
lemma tp1 {u : ℝ} (hu : 3/4<=u) : za u=1:=st1 (by linarith)
lemma st_symm (x:ℝ) : smTr (1-x)=1-smTr x:=by
 have hp:=Real.smoothTransition.pos_denom x
 have e1 : smTr (1-x)=expNegInvGlue (1-x)/(expNegInvGlue (1-x)+expNegInvGlue (1-(1-x))):=rfl
 have e2 : smTr x=expNegInvGlue x/(expNegInvGlue x+expNegInvGlue (1-x)):=rfl
 rw [e1,e2,sub_sub_cancel,add_comm (expNegInvGlue (1-x)),eq_sub_iff_add_eq,← add_div,add_comm (expNegInvGlue (1-x)),div_self hp.ne']
set_option maxHeartbeats 4000000 in
lemma zjd (u:ℝ) : za (1-u)=1-za u:=by
 unfold za;rw [← st_symm];congr 1;ring
structure HS {X : Type*} [TopologicalSpace X] {a b : X} (p q : Path a b) where
 toFun : I × I → X
 continuous_toFun : Continuous toFun
 map_zero_left' : ∀ t : I,toFun (0,t)=p t
 map_one_left' : ∀ t : I,toFun (1,t)=q t
 source' : ∀ s : I,toFun (s,0)=a
 target' : ∀ s : I,toFun (s,1)=b
lemma HS.toH {X : Type*} [TopologicalSpace X] {a b : X} {p q : Path a b} (h : HS p q) : Path.Homotopic p q :=
 ⟨{ toFun:=h.toFun,continuous_toFun:=h.continuous_toFun,map_zero_left:=h.map_zero_left',map_one_left:=h.map_one_left',
    prop':=by
     intro s x hx
     rcases hx with hx | hx
     · subst hx;exact (h.source' s).trans p.source.symm
     · rw [mem_singleton_iff] at hx;subst hx;exact (h.target' s).trans p.target.symm }⟩
lemma cdr {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (fun t=>(f t : ℂ)+(g t : ℂ)*Complex.I) :=
 (Complex.ofRealCLM.contDiff.comp hf).add ((Complex.ofRealCLM.contDiff.comp hg).mul contDiff_const)
lemma tpnn (u:ℝ) : 0<=za u:=stnn _
lemma tple (u:ℝ) : za u<=1:=stle _
noncomputable def lLR (i : ℕ) (b : Bool) (s:ℝ) : ℂ :=
 if s<=1/5 then
  (2*(i:ℝ)*za (5*s):ℝ)+(5/4:ℝ)*Complex.I
 else if s<=2/5 then
  (2*(i:ℝ):ℝ)+(5/4-(1/4)*za (5*s-1):ℝ)*Complex.I
 else if s<=3/5 then
  (2*(i:ℝ)+(if b then -1 else 1)*Real.sin (2*Real.pi*za (5*s-2)):ℝ)+(Real.cos (2*Real.pi*za (5*s-2)):ℝ)*Complex.I
 else if s<=4/5 then
  (2*(i:ℝ):ℝ)+(1+(1/4)*za (5*s-3):ℝ)*Complex.I
 else
  (2*(i:ℝ)*(1-za (5*s-4)):ℝ)+(5/4:ℝ)*Complex.I
noncomputable def lLC (i : ℕ) (b : Bool) : I -> ℂ:=fun t=>lLR i b t
set_option maxHeartbeats 4000000 in
lemma lR0 {i : ℕ} {b : Bool} {s : ℝ} (hs : s<=1/20) : lLR i b s=baseD:=by
 have h1 : s<=1/5:=by linarith
 have h2 : 5*s<=1/4:=by linarith
 unfold lLR;rw [if_pos h1,tp0 h2];simp [baseD]
set_option maxHeartbeats 4000000 in
lemma lR1 {i : ℕ} {b : Bool} {s : ℝ} (hs : 19/20<=s) : lLR i b s=baseD:=by
 have h1 : ¬ (s<=1/5):=by linarith
 have h2 : ¬ (s<=2/5):=by linarith
 have h3 : ¬ (s<=3/5):=by linarith
 have h4 : ¬ (s<=4/5):=by linarith
 have h5 : 3/4<=5*s-4:=by linarith
 unfold lLR;rw [if_neg h1,if_neg h2,if_neg h3,if_neg h4,tp1 h5];simp [baseD]
set_option maxHeartbeats 4000000 in
lemma zed (i : ℕ) (b : Bool) : ContDiff ℝ ∞ (lLR i b):=by
 rw [contDiff_iff_contDiffAt];intro s;let p1 : ℝ -> ℂ:=fun t=>(2*(i:ℝ)*za (5*t):ℝ)+(5/4:ℝ)*Complex.I;let p2 : ℝ -> ℂ:=fun t=>(2*(i:ℝ):ℝ)+(5/4-(1/4)*za (5*t-1):ℝ)*Complex.I;let p3 : ℝ -> ℂ:=fun t =>
  (2*(i:ℝ)+(if b then -1 else 1)*Real.sin (2*Real.pi*za (5*t-2)):ℝ)+(Real.cos (2*Real.pi*za (5*t-2)):ℝ)*Complex.I
 let p4 : ℝ -> ℂ:=fun t=>(2*(i:ℝ):ℝ)+(1+(1/4)*za (5*t-3):ℝ)*Complex.I;let p5 : ℝ -> ℂ:=fun t=>(2*(i:ℝ)*(1-za (5*t-4)):ℝ)+(5/4:ℝ)*Complex.I;have hT0 : ContDiff ℝ ∞ (fun t : ℝ=>za (5*t)):=zgb.comp (by fun_prop)
 have hT : ∀ c : ℝ,ContDiff ℝ ∞ (fun t : ℝ=>za (5*t-c)):=fun c=>zgb.comp (by fun_prop)
 have hp1 : ContDiff ℝ ∞ p1:=cdr (contDiff_const.mul hT0) contDiff_const
 have hp2 : ContDiff ℝ ∞ p2:=cdr contDiff_const (contDiff_const.sub (contDiff_const.mul (hT 1)))
 have hp3 : ContDiff ℝ ∞ p3:=cdr (contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul (hT 2))))) (Real.contDiff_cos.comp (contDiff_const.mul (hT 2)))
 have hp4 : ContDiff ℝ ∞ p4:=cdr contDiff_const (contDiff_const.add (contDiff_const.mul (hT 3)))
 have hp5 : ContDiff ℝ ∞ p5:=cdr (contDiff_const.mul (contDiff_const.sub (hT 4))) contDiff_const
 rcases lt_or_ge s (1/5) with hs1 | hs1
 · exact hp1.contDiffAt.congr_of_eventuallyEq (by
    filter_upwards [Iio_mem_nhds hs1] with t ht
    unfold lLR;rw [if_pos (show t<=1/5 from (mem_Iio.mp ht).le)])
 · rcases lt_or_ge s (2/5) with hs2 | hs2
   · by_cases hlt : 1/5 < s
     · exact hp2.contDiffAt.congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds hlt hs2] with t ht
        unfold lLR;rw [if_neg (show ¬ (t<=1/5) by linarith [ht.1]),if_pos (show (t<=2/5) by linarith [ht.2])])
     · obtain rfl : s=1/5:=le_antisymm (not_lt.mp hlt) hs1
       exact (contDiffAt_const (c:=((2*(i:ℝ):ℝ) : ℂ)+((5/4:ℝ) : ℂ)*Complex.I)).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds (by norm_num : (3/20:ℝ) < 1/5) (by norm_num : (1/5:ℝ) < 5/20)] with t ht
        by_cases h1' : t<=1/5
        · show lLR i b t=_;unfold lLR;rw [if_pos h1',tp1 (show 3/4<=5*t by linarith [ht.1])];first | rfl | (norm_num;done) | (push_cast;ring_nf;done) | (simp;ring_nf;done) | (simp;norm_num;done)
        · have h2' : t<=2/5:=by linarith [ht.2]
          show lLR i b t=_;unfold lLR;rw [if_neg h1',if_pos h2',tp0 (show 5*t-1<=1/4 by linarith [ht.2])];first | rfl | (norm_num;done) | (push_cast;ring_nf;done) | (simp;ring_nf;done) | (simp;norm_num;done))
   · rcases lt_or_ge s (3/5) with hs3 | hs3
     · by_cases hlt : 2/5 < s
       · exact hp3.contDiffAt.congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds hlt hs3] with t ht
          unfold lLR;rw [if_neg (show ¬ (t<=1/5) by linarith [ht.1]),if_neg (show ¬ (t<=2/5) by linarith [ht.1]),if_pos (show (t<=3/5) by linarith [ht.2])])
       · obtain rfl : s=2/5:=le_antisymm (not_lt.mp hlt) hs2
         exact (contDiffAt_const (c:=((2*(i:ℝ):ℝ) : ℂ)+((1:ℝ) : ℂ)*Complex.I)).congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds (by norm_num : (7/20:ℝ) < 2/5) (by norm_num : (2/5:ℝ) < 9/20)] with t ht
          have h1' : ¬(t<=1/5):=by linarith [ht.1]
          by_cases h2' : t<=2/5
          · show lLR i b t=_;unfold lLR;rw [if_neg h1',if_pos h2',tp1 (show 3/4<=5*t-1 by linarith [ht.1])];first | rfl | (norm_num;done) | (push_cast;ring_nf;done) | (simp;ring_nf;done) | (simp;norm_num;done)
          · have h3' : t<=3/5:=by linarith [ht.2]
            show lLR i b t=_;unfold lLR;rw [if_neg h1',if_neg h2',if_pos h3',tp0 (show 5*t-2<=1/4 by linarith [ht.2])];first | rfl | (norm_num;done) | (push_cast;ring_nf;done) | (simp;ring_nf;done) | (simp;norm_num;done))
     · rcases lt_or_ge s (4/5) with hs4 | hs4
       · by_cases hlt : 3/5 < s
         · exact hp4.contDiffAt.congr_of_eventuallyEq (by
            filter_upwards [Ioo_mem_nhds hlt hs4] with t ht
            unfold lLR;rw [if_neg (show ¬ (t<=1/5) by linarith [ht.1]),if_neg (show ¬ (t<=2/5) by linarith [ht.1]),if_neg (show ¬ (t<=3/5) by linarith [ht.1]),if_pos (show (t<=4/5) by linarith [ht.2])])
         · obtain rfl : s=3/5:=le_antisymm (not_lt.mp hlt) hs3
           exact (contDiffAt_const (c:=((2*(i:ℝ):ℝ) : ℂ)+((1:ℝ) : ℂ)*Complex.I)).congr_of_eventuallyEq (by
            filter_upwards [Ioo_mem_nhds (by norm_num : (11/20:ℝ) < 3/5) (by norm_num : (3/5:ℝ) < 13/20)] with t ht
            have h1' : ¬(t<=1/5):=by linarith [ht.1]
            have h2' : ¬(t<=2/5):=by linarith [ht.1]
            by_cases h3' : t<=3/5
            · show lLR i b t=_;unfold lLR;rw [if_neg h1',if_neg h2',if_pos h3',tp1 (show 3/4<=5*t-2 by linarith [ht.1])];first | rfl | (norm_num;done) | (push_cast;ring_nf;done) | (simp;ring_nf;done) | (simp;norm_num;done)
            · have h4' : t<=4/5:=by linarith [ht.2]
              show lLR i b t=_;unfold lLR;rw [if_neg h1',if_neg h2',if_neg h3',if_pos h4',tp0 (show 5*t-3<=1/4 by linarith [ht.2])];first | rfl | (norm_num;done) | (push_cast;ring_nf;done) | (simp;ring_nf;done) | (simp;norm_num;done))
       · by_cases hlt : 4/5 < s
         · exact hp5.contDiffAt.congr_of_eventuallyEq (by
            filter_upwards [Ioi_mem_nhds hlt] with t ht
            unfold lLR;rw [if_neg (show ¬ (t<=1/5) by linarith [mem_Ioi.mp ht]),if_neg (show ¬ (t<=2/5) by linarith [mem_Ioi.mp ht]),if_neg (show ¬ (t<=3/5) by linarith [mem_Ioi.mp ht]),if_neg (show ¬ (t<=4/5) by linarith [mem_Ioi.mp ht])])
         · obtain rfl : s=4/5:=le_antisymm (not_lt.mp hlt) hs4
           exact (contDiffAt_const (c:=((2*(i:ℝ):ℝ) : ℂ)+((5/4:ℝ) : ℂ)*Complex.I)).congr_of_eventuallyEq (by
            filter_upwards [Ioo_mem_nhds (by norm_num : (15/20:ℝ) < 4/5) (by norm_num : (4/5:ℝ) < 17/20)] with t ht
            have h1' : ¬(t<=1/5):=by linarith [ht.1]
            have h2' : ¬(t<=2/5):=by linarith [ht.1]
            have h3' : ¬(t<=3/5):=by linarith [ht.1]
            by_cases h4' : t<=4/5
            · show lLR i b t=_;unfold lLR;rw [if_neg h1',if_neg h2',if_neg h3',if_pos h4',tp1 (show 3/4<=5*t-3 by linarith [ht.1])];first | rfl | (norm_num;done) | (push_cast;ring_nf;done) | (simp;ring_nf;done) | (simp;norm_num;done)
            · show lLR i b t=_;unfold lLR;rw [if_neg h1',if_neg h2',if_neg h3',if_neg h4',tp0 (show 5*t-4<=1/4 by linarith [ht.2])];first | rfl | (norm_num;done) | (push_cast;ring_nf;done) | (simp;ring_nf;done) | (simp;norm_num;done))
lemma lCc (i : ℕ) (b : Bool) : Continuous (lLC i b):=(zed i b).continuous.comp csv
lemma lCmD {n : ℕ} {R' r' : ℝ} (hR : 2*(n:ℝ)+2<=R') (hr2 : r'<=4/5)
 {i : ℕ} (hi : i < n) (b : Bool) (t : I) :
 lLC i b t ∈ dH n R' r':=by
 unfold lLC lLR;have hi_le : (i:ℝ)+1<=n:=by exact_mod_cast hi
 by_cases h1 : (t:ℝ)<=1/5
 · simp only [h1,↓reduceIte]
   refine ⟨?_,fun k => ?_⟩
   · have hx : |(2*(i:ℝ)*za (5*(t:ℝ)))| <= 2*i:=by
      rw [abs_of_nonneg (mul_nonneg (by positivity) (tpnn _))];exact mul_le_of_le_one_right (by positivity) (tple _)
     calc ‖((2*(i:ℝ)*za (5*(t:ℝ)):ℝ)+(5/4:ℝ)*Complex.I : ℂ)‖
      <= ‖((2*(i:ℝ)*za (5*(t:ℝ)):ℝ) : ℂ)‖ + ‖((5/4:ℝ) : ℂ)*Complex.I‖ :=
       norm_add_le _ _
      _<=2*i+5/4:=by
       simp only [Complex.norm_real,Real.norm_eq_abs,Complex.norm_mul,Complex.norm_I,mul_one];linarith [hx,show |(5/4:ℝ)| = 5/4 by norm_num]
      _<=R':=by linarith
   · have him : (((2*(i:ℝ)*za (5*(t:ℝ)):ℝ)+(5/4:ℝ)*Complex.I : ℂ)-2*(k : ℂ)).im=5/4:=by simp
     calc r'<=4/5:=hr2
      _<=5/4:=by norm_num
      _ = |(_ : ℂ).im| := by rw [him];norm_num
      _<=‖_‖ := Complex.abs_im_le_norm _
 by_cases h2 : (t:ℝ)<=2/5
 · simp only [h1,h2,↓reduceIte]
   refine ⟨?_,fun k => ?_⟩
   · have hy : 1<=5/4-(1/4)*za (5*(t:ℝ)-1) ∧
      5/4-(1/4)*za (5*(t:ℝ)-1)<=5/4:=by
      constructor <;> linarith [tpnn (5*(t:ℝ)-1),tple (5*(t:ℝ)-1)]
     calc ‖((2*(i:ℝ):ℝ) : ℂ)+(5/4-1/4*za (5*(t:ℝ)-1):ℝ)*Complex.I‖
      <= ‖((2*(i:ℝ):ℝ) : ℂ)‖ + ‖((5/4-1/4*za (5*(t:ℝ)-1):ℝ) : ℂ)*Complex.I‖ :=
       norm_add_le _ _
      _<=2*i+5/4:=by
       simp only [Complex.norm_real,Real.norm_eq_abs,Complex.norm_mul,Complex.norm_I,mul_one];rw [abs_of_nonneg (by positivity),abs_of_nonneg (by linarith [hy.1])];linarith [hy.2]
      _<=R':=by linarith
   · have him : (((2*(i:ℝ):ℝ)+(5/4-1/4*za (5*(t:ℝ)-1):ℝ)*Complex.I : ℂ) -
      2*(k : ℂ)).im=5/4-1/4*za (5*(t:ℝ)-1):=by simp
     have hge1 : 1<=5/4-1/4*za (5*(t:ℝ)-1):=by linarith [tple (5*(t:ℝ)-1)]
     have him_abs : 5/4-1/4*za (5*(t:ℝ)-1) ≤
      |(((2*(i:ℝ):ℝ)+(5/4-1/4*za (5*(t:ℝ)-1):ℝ)*Complex.I : ℂ)-2*(k : ℂ)).im| := by
      rw [him];exact le_abs_self _
     exact (le_trans hr2 (by norm_num)).trans (hge1.trans (him_abs.trans (Complex.abs_im_le_norm _)))
 by_cases h3 : (t:ℝ)<=3/5
 · simp only [h1,h2,h3,↓reduceIte]
   refine ⟨?_,fun k => ?_⟩
   · have hcirc : ‖(((if b then -1 else 1)*Real.sin (2*Real.pi*za (5*(t:ℝ)-2)):ℝ) +
      (Real.cos (2*Real.pi*za (5*(t:ℝ)-2)):ℝ)*Complex.I : ℂ)‖ = 1:=by
      have hsq : ‖(((if b then -1 else 1)*Real.sin (2*Real.pi*za (5*(t:ℝ)-2)):ℝ)+(Real.cos (2*Real.pi*za (5*(t:ℝ)-2)):ℝ)*Complex.I : ℂ)‖ ^ 2=1:=by
       rw [← Complex.normSq_eq_norm_sq];cases b <;> simp only [↓reduceIte,Bool.false_eq_true,Complex.normSq_apply,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,mul_zero,Complex.ofReal_im,
        Complex.I_im,mul_one,sub_zero,add_zero,Complex.add_im,Complex.mul_im,zero_mul] <;>
        nlinarith [Real.sin_sq_add_cos_sq (2*Real.pi*za (5*(t:ℝ)-2))]
      nlinarith [norm_nonneg (((if b then -1 else 1)*Real.sin (2*Real.pi*za (5*(t:ℝ)-2)):ℝ)+(Real.cos (2*Real.pi*za (5*(t:ℝ)-2)):ℝ)*Complex.I : ℂ)]
     have hsplit : ((2*(i:ℝ)+(if b then -1 else 1)*Real.sin (2*Real.pi*za (5*(t:ℝ)-2)):ℝ)+(Real.cos (2*Real.pi*za (5*(t:ℝ)-2)):ℝ)*Complex.I : ℂ) =
      (2*(i : ℂ))+(((if b then -1 else 1)*Real.sin (2*Real.pi*za (5*(t:ℝ)-2)):ℝ) +
      (Real.cos (2*Real.pi*za (5*(t:ℝ)-2)):ℝ)*Complex.I : ℂ):=by
      push_cast;ring
     calc ‖_‖ <= ‖(2*(i : ℂ))‖ + 1:=by rw [hsplit];exact (norm_add_le _ _).trans_eq (by rw [hcirc])
      _<=2*i+1:=by simp [Complex.norm_natCast]
      _<=R':=by linarith
   · have hsplit : ((2*(i:ℝ)+(if b then -1 else 1)*Real.sin (2*Real.pi*za (5*(t:ℝ)-2)):ℝ) +
      (Real.cos (2*Real.pi*za (5*(t:ℝ)-2)):ℝ)*Complex.I : ℂ)-2*(k : ℂ) =
      (2*((i : ℂ)-(k : ℂ)))+(((if b then -1 else 1)*Real.sin (2*Real.pi*za (5*(t:ℝ)-2)):ℝ) +
      (Real.cos (2*Real.pi*za (5*(t:ℝ)-2)):ℝ)*Complex.I : ℂ):=by
      push_cast;ring
     have hcirc : ‖(((if b then -1 else 1)*Real.sin (2*Real.pi*za (5*(t:ℝ)-2)):ℝ)+(Real.cos (2*Real.pi*za (5*(t:ℝ)-2)):ℝ)*Complex.I : ℂ)‖ = 1:=by
      have hsq : ‖(((if b then -1 else 1)*Real.sin (2*Real.pi*za (5*(t:ℝ)-2)):ℝ)+(Real.cos (2*Real.pi*za (5*(t:ℝ)-2)):ℝ)*Complex.I : ℂ)‖ ^ 2=1:=by
       rw [← Complex.normSq_eq_norm_sq];cases b <;> simp only [↓reduceIte,Bool.false_eq_true,Complex.normSq_apply,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,mul_zero,Complex.ofReal_im,
        Complex.I_im,mul_one,sub_zero,add_zero,Complex.add_im,Complex.mul_im,zero_mul] <;>
        nlinarith [Real.sin_sq_add_cos_sq (2*Real.pi*za (5*(t:ℝ)-2))]
      nlinarith [norm_nonneg (((if b then -1 else 1)*Real.sin (2*Real.pi*za (5*(t:ℝ)-2)):ℝ)+(Real.cos (2*Real.pi*za (5*(t:ℝ)-2)):ℝ)*Complex.I : ℂ)]
     by_cases hki : (k : ℕ)=i
     · subst hki;rw [hsplit,sub_self,mul_zero,zero_add,hcirc];linarith
     · have hdiff : (2:ℝ)<=‖2*((i : ℂ)-(k : ℂ))‖ := by
        have h1 : (1:ℝ) <= |(i:ℝ)-k| := by
         rcases lt_or_gt_of_ne (by exact_mod_cast Ne.symm hki : (i : ℤ) ≠ k) with hlt | hgt
         · have : (i:ℝ)+1<=k:=by exact_mod_cast hlt
           rw [abs_of_neg (by linarith)];linarith
         · have : (k:ℝ)+1<=i:=by exact_mod_cast hgt
           rw [abs_of_pos (by linarith)];linarith
        calc (2:ℝ)<=2*|(i:ℝ)-k| := by linarith
         _=‖2*((i : ℂ)-(k : ℂ))‖ := by
          rw [← Complex.ofReal_natCast,<- Complex.ofReal_natCast,<- Complex.ofReal_sub,<- Complex.ofReal_ofNat,<- Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_two]
       have htri:=norm_sub_norm_le (2*((i : ℂ)-(k : ℂ)))
        (-(((if b then -1 else 1)*Real.sin (2*Real.pi*za (5*(t:ℝ)-2)):ℝ) +
        (Real.cos (2*Real.pi*za (5*(t:ℝ)-2)):ℝ)*Complex.I : ℂ))
       rw [sub_neg_eq_add,norm_neg,hcirc] at htri;rw [hsplit];linarith
 by_cases h4 : (t:ℝ)<=4/5
 · simp only [h1,h2,h3,h4,↓reduceIte]
   refine ⟨?_,fun k => ?_⟩
   · have hy : 1<=1+(1/4)*za (5*(t:ℝ)-3) ∧
      1+(1/4)*za (5*(t:ℝ)-3)<=5/4:=by
      constructor <;> linarith [tpnn (5*(t:ℝ)-3),tple (5*(t:ℝ)-3)]
     calc ‖((2*(i:ℝ):ℝ) : ℂ)+(1+1/4*za (5*(t:ℝ)-3):ℝ)*Complex.I‖
      <= ‖((2*(i:ℝ):ℝ) : ℂ)‖ + ‖((1+1/4*za (5*(t:ℝ)-3):ℝ) : ℂ)*Complex.I‖ :=
       norm_add_le _ _
      _<=2*i+5/4:=by
       simp only [Complex.norm_real,Real.norm_eq_abs,Complex.norm_mul,Complex.norm_I,mul_one];rw [abs_of_nonneg (by positivity),abs_of_nonneg (by linarith [hy.1])];linarith [hy.2]
      _<=R':=by linarith
   · have him : (((2*(i:ℝ):ℝ)+(1+1/4*za (5*(t:ℝ)-3):ℝ)*Complex.I : ℂ) -
      2*(k : ℂ)).im=1+1/4*za (5*(t:ℝ)-3):=by simp
     have hge1 : 1<=1+1/4*za (5*(t:ℝ)-3):=by linarith [tpnn (5*(t:ℝ)-3)]
     have him_abs : 1+1/4*za (5*(t:ℝ)-3) ≤
      |(((2*(i:ℝ):ℝ)+(1+1/4*za (5*(t:ℝ)-3):ℝ)*Complex.I : ℂ)-2*(k : ℂ)).im| := by
      rw [him];exact le_abs_self _
     exact (le_trans hr2 (by norm_num)).trans (hge1.trans (him_abs.trans (Complex.abs_im_le_norm _)))
 · simp only [h1,h2,h3,h4,↓reduceIte]
   refine ⟨?_,fun k => ?_⟩
   · have hx : |(2*(i:ℝ)*(1-za (5*(t:ℝ)-4)))| <= 2*i:=by
      have h0 : 0<=1-za (5*(t:ℝ)-4):=sub_nonneg.mpr (tple _);have h1' : 1-za (5*(t:ℝ)-4)<=1:=by linarith [tpnn (5*(t:ℝ)-4)]
      rw [abs_of_nonneg (mul_nonneg (by positivity) h0)];exact mul_le_of_le_one_right (by positivity) h1'
     calc ‖_‖ <= ‖((2*(i:ℝ)*(1-za (5*(t:ℝ)-4)):ℝ) : ℂ)‖ + ‖((5/4:ℝ) : ℂ)*Complex.I‖ := norm_add_le _ _
      _<=2*i+5/4:=by
       simp only [Complex.norm_real,Real.norm_eq_abs,Complex.norm_mul,Complex.norm_I,mul_one];linarith [hx,show |(5/4:ℝ)| = 5/4 by norm_num]
      _<=R':=by linarith
   · have him : (((2*(i:ℝ)*(1-za (5*(t:ℝ)-4)):ℝ) +
      (5/4:ℝ)*Complex.I : ℂ)-2*(k : ℂ)).im=5/4:=by simp
     calc r'<=4/5:=hr2
      _<=5/4:=by norm_num
      _ = |(_ : ℂ).im| := by rw [him];norm_num
      _<=‖_‖ := Complex.abs_im_le_norm _
noncomputable def lpD {n : ℕ} {R' r' : ℝ} (hR : 2*(n:ℝ)+2<=R') (hr2 : r'<=4/5) (i : Fin n) (b : Bool) : Path (⟨baseD,bDmD hR hr2⟩ : dH n R' r') ⟨baseD,bDmD hR hr2⟩ where
 toFun t:=⟨lLC i b t,lCmD hR hr2 i.isLt b t⟩
 continuous_toFun:=(lCc i b).subtype_mk _
 source':=Subtype.ext (lR0 (by norm_num))
 target':=Subtype.ext (lR1 (by norm_num))
set_option maxHeartbeats 4000000 in
lemma lLR_symm (i : ℕ) (s:ℝ) : lLR i false s=lLR i true (1-s):=by
 have h1 : za 1=1:=tp1 (by norm_num)
 have h0 : za 0=0:=tp0 (by norm_num)
 rcases lt_trichotomy s (1/5) with h2 | rfl | h2
 · unfold lLR;rw [if_pos (show s<=1/5 by linarith),if_neg (show ¬ (1-s<=1/5) by linarith),if_neg (show ¬ (1-s<=2/5) by linarith),if_neg (show ¬ (1-s<=3/5) by linarith),if_neg (show ¬ (1-s<=4/5) by linarith),show 5*(1-s)-4=1-(5*s) by ring,zjd] <;> (try simp only [Bool.false_eq_true,↓reduceIte]) <;> push_cast <;> ring
 · unfold lLR;rw [if_pos (show (1/5:ℝ)<=1/5 by norm_num),if_neg (show ¬ (1-(1/5:ℝ)<=1/5) by norm_num),if_neg (show ¬ (1-(1/5:ℝ)<=2/5) by norm_num),if_neg (show ¬ (1-(1/5:ℝ)<=3/5) by norm_num),if_pos (show 1-(1/5:ℝ)<=4/5 by norm_num),show 5*(1/5:ℝ)=1 by norm_num,show 5*(1-(1/5:ℝ))-3=1 by norm_num,h1];simp [Real.sin_two_pi,Real.cos_two_pi];try norm_num
 rcases lt_trichotomy s (2/5) with h3 | rfl | h3
 · unfold lLR;rw [if_neg (show ¬ (s<=1/5) by linarith),if_pos (show s<=2/5 by linarith),if_neg (show ¬ (1-s<=1/5) by linarith),if_neg (show ¬ (1-s<=2/5) by linarith),if_neg (show ¬ (1-s<=3/5) by linarith),if_pos (show 1-s<=4/5 by linarith),show 5*(1-s)-3=1-(5*s-1) by ring,zjd] <;> (try simp only [Bool.false_eq_true,↓reduceIte]) <;> push_cast <;> ring
 · unfold lLR;rw [if_neg (show ¬ ((2/5:ℝ)<=1/5) by norm_num),if_pos (show (2/5:ℝ)<=2/5 by norm_num),if_neg (show ¬ (1-(2/5:ℝ)<=1/5) by norm_num),if_neg (show ¬ (1-(2/5:ℝ)<=2/5) by norm_num),if_pos (show 1-(2/5:ℝ)<=3/5 by norm_num),show 5*(2/5:ℝ)-1=1 by norm_num,show 5*(1-(2/5:ℝ))-2=1 by norm_num,h1];simp [Real.sin_two_pi,Real.cos_two_pi];try norm_num
 rcases lt_trichotomy s (3/5) with h4 | rfl | h4
 · unfold lLR;rw [if_neg (show ¬ (s<=1/5) by linarith),if_neg (show ¬ (s<=2/5) by linarith),if_pos (show s<=3/5 by linarith),if_neg (show ¬ (1-s<=1/5) by linarith),if_neg (show ¬ (1-s<=2/5) by linarith),if_pos (show 1-s<=3/5 by linarith),show 5*(1-s)-2=1-(5*s-2) by ring,zjd,show 2*Real.pi*(1-za (5*s-2))=2*Real.pi-2*Real.pi*za (5*s-2) by ring,Real.sin_two_pi_sub,Real.cos_two_pi_sub];(try simp only [Bool.false_eq_true,↓reduceIte]);push_cast;ring
 · unfold lLR;rw [if_neg (show ¬ ((3/5:ℝ)<=1/5) by norm_num),if_neg (show ¬ ((3/5:ℝ)<=2/5) by norm_num),if_pos (show (3/5:ℝ)<=3/5 by norm_num),if_neg (show ¬ (1-(3/5:ℝ)<=1/5) by norm_num),if_pos (show 1-(3/5:ℝ)<=2/5 by norm_num),show 5*(3/5:ℝ)-2=1 by norm_num,show 5*(1-(3/5:ℝ))-1=1 by norm_num,h1];simp [Real.sin_two_pi,Real.cos_two_pi];try norm_num
 rcases lt_trichotomy s (4/5) with h5 | rfl | h5
 · unfold lLR;rw [if_neg (show ¬ (s<=1/5) by linarith),if_neg (show ¬ (s<=2/5) by linarith),if_neg (show ¬ (s<=3/5) by linarith),if_pos (show s<=4/5 by linarith),if_neg (show ¬ (1-s<=1/5) by linarith),if_pos (show 1-s<=2/5 by linarith),show 5*(1-s)-1=1-(5*s-3) by ring,zjd] <;> (try simp only [Bool.false_eq_true,↓reduceIte]) <;> push_cast <;> ring
 · unfold lLR;rw [if_neg (show ¬ ((4/5:ℝ)<=1/5) by norm_num),if_neg (show ¬ ((4/5:ℝ)<=2/5) by norm_num),if_neg (show ¬ ((4/5:ℝ)<=3/5) by norm_num),if_pos (show (4/5:ℝ)<=4/5 by norm_num),if_pos (show 1-(4/5:ℝ)<=1/5 by norm_num),show 5*(4/5:ℝ)-3=1 by norm_num,show 5*(1-(4/5:ℝ))=1 by norm_num,h1];simp [Real.sin_two_pi,Real.cos_two_pi];try norm_num
 unfold lLR;rw [if_neg (show ¬ (s<=1/5) by linarith),if_neg (show ¬ (s<=2/5) by linarith),if_neg (show ¬ (s<=3/5) by linarith),if_neg (show ¬ (s<=4/5) by linarith),if_pos (show 1-s<=1/5 by linarith),show 5*(1-s)=1-(5*s-4) by ring,zjd] <;> (try simp only [Bool.false_eq_true,↓reduceIte]) <;> push_cast <;> ring
set_option maxHeartbeats 4000000 in
lemma zxc {n : ℕ} {R' r' : ℝ} (hR : 2*(n:ℝ)+2<=R') (hr2 : r'<=4/5) (i : Fin n) : Path.Homotopic (lpD hR hr2 i false) (lpD hR hr2 i true).symm:=by
 have hpt : lpD hR hr2 i false=(lpD hR hr2 i true).symm:=by
  ext t
  exact lLR_symm i t
 rw [hpt]
lemma zf {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) [PathConnectedSpace Y] : PathConnectedSpace X:=by
 haveI : Nonempty X:=⟨e.invFun (Classical.arbitrary Y)⟩
 refine ⟨inferInstance,fun x y => ?_⟩
 obtain ⟨HL⟩:=e.left_inv;have h1 : Joined x (e.invFun (e.toFun x)):=⟨(HL.evalAt x).symm⟩;have h2 : Joined (e.invFun (e.toFun x)) (e.invFun (e.toFun y)) :=
  (PathConnectedSpace.joined (e.toFun x) (e.toFun y)).map e.invFun.continuous
 have h3 : Joined (e.invFun (e.toFun y)) y:=⟨HL.evalAt y⟩;exact (h1.trans h2).trans h3
instance zvf : PathConnectedSpace Cnz:=by
 refine ⟨⟨⟨1,one_ne_zero⟩⟩,fun x y => ?_⟩
 let f : C(ℂ,Cnz):=⟨fun z=>⟨Complex.exp z,Complex.exp_ne_zero z⟩,Complex.continuous_exp.subtype_mk _⟩;have h1 : Joined (Complex.log x.1) (Complex.log y.1):=PathConnectedSpace.joined _ _;have hx : f (Complex.log x.1)=x:=Subtype.ext (Complex.exp_log x.2)
 have hy : f (Complex.log y.1)=y:=Subtype.ext (Complex.exp_log y.2);simpa [hx,hy] using h1.map f.continuous
noncomputable def zsb (k : ℕ) : Monoid.Coprod (FreeGroup (Fin k)) (FreeGroup (Fin 1)) ≃* FreeGroup (Fin (k+1)) :=
 let toFun : Monoid.Coprod (FreeGroup (Fin k)) (FreeGroup (Fin 1)) →* FreeGroup (Fin (k+1)) :=
  Monoid.Coprod.lift
   (FreeGroup.lift (fun i : Fin k=>FreeGroup.of i.castSucc))
   (FreeGroup.lift (fun _ : Fin 1=>FreeGroup.of (Fin.last k)))
 let invFun : FreeGroup (Fin (k+1)) →* Monoid.Coprod (FreeGroup (Fin k)) (FreeGroup (Fin 1)) :=
  FreeGroup.lift (Fin.lastCases (Monoid.Coprod.inr (FreeGroup.of 0)) (fun i : Fin k=>Monoid.Coprod.inl (FreeGroup.of i)))
 { toFun:=toFun
   invFun:=invFun
   left_inv:=fun x=>by
    have hcomp : invFun.comp toFun=MonoidHom.id _:=by
     apply Monoid.Coprod.hom_ext
     · apply FreeGroup.ext_hom;intro i
       simp [toFun,invFun,Fin.lastCases_castSucc]
     · apply FreeGroup.ext_hom;intro i;fin_cases i
       simp [toFun,invFun]
    exact DFunLike.congr_fun hcomp x
   right_inv:=fun x=>by
    have hcomp : toFun.comp invFun=MonoidHom.id _:=by
     apply FreeGroup.ext_hom;intro i;refine Fin.lastCases ?_ (fun j => ?_) i
     · simp [toFun,invFun]
     · simp [toFun,invFun,Fin.lastCases_castSucc]
    exact DFunLike.congr_fun hcomp x
   map_mul':=map_mul toFun }
lemma fgcl {k : ℕ} {M N : Type*} [Group M] [Group N] (f : M ≃* FreeGroup (Fin k)) (g : N ≃* FreeGroup (Fin 1)) (a : M) : zsb k (MulEquiv.coprodCongr f g (Monoid.Coprod.inl a))=FreeGroup.lift (fun i : Fin k=>FreeGroup.of i.castSucc) (f a):=rfl
lemma fgcr {k : ℕ} {M N : Type*} [Group M] [Group N] (f : M ≃* FreeGroup (Fin k)) (g : N ≃* FreeGroup (Fin 1)) (a : N) : zsb k (MulEquiv.coprodCongr f g (Monoid.Coprod.inr a))=FreeGroup.lift (fun _ : Fin 1=>FreeGroup.of (Fin.last k)) (g a):=rfl
lemma ztc : baseD ≠ 0:=by simp [baseD]
noncomputable def zdb : Path (⟨1,one_ne_zero⟩ : Cnz) ⟨baseD,ztc⟩ where
 toFun t:=⟨(1+(t:ℝ)/4:ℝ) • Complex.exp (Real.pi/2*Complex.I*t),smul_ne_zero (by have:=t.2.1;positivity) (Complex.exp_ne_zero _)⟩
 continuous_toFun:=((continuous_const.add (continuous_subtype_val.div_const 4)).smul (Complex.continuous_exp.comp (by fun_prop))).subtype_mk _
 source':=Subtype.ext (by simp)
 target':=Subtype.ext (by
  simp only [Set.Icc.coe_one,Complex.ofReal_one,mul_one,baseD,Complex.real_smul];rw [Complex.exp_pi_div_two_mul_I];push_cast;ring)
lemma zwb (s:ℝ) : ‖lLR 0 true s‖ <= 5/4 /\ -1<=(lLR 0 true s).re:=by
 unfold lLR;by_cases h1 : s<=1/5
 · simp only [h1,↓reduceIte,Nat.cast_zero,mul_zero,zero_mul,Complex.ofReal_zero,zero_add]
   have hn : ‖((5/4:ℝ) : ℂ)*Complex.I‖ = 5/4:=by rw [Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one];norm_num
   have hre : (((5/4:ℝ) : ℂ)*Complex.I).re=0:=by simp
   rw [hn,hre];constructor <;> norm_num
 by_cases h2 : s<=2/5
 · simp only [h1,h2,↓reduceIte,Nat.cast_zero,mul_zero,Complex.ofReal_zero,zero_add]
   have hy : 1<=5/4-1/4*za (5*s-1) ∧
    5/4-1/4*za (5*s-1)<=5/4 :=
    ⟨by linarith [tple (5*s-1)],by linarith [tpnn (5*s-1)]⟩
   constructor
   · simp only [Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
     rw [abs_of_nonneg (by linarith [hy.1])];exact hy.2
   · simp only [Complex.mul_re,Complex.ofReal_re,Complex.I_re,mul_zero,Complex.ofReal_im,
      Complex.I_im,mul_one,sub_zero]
     norm_num
 by_cases h3 : s<=3/5
 · simp only [h1,h2,h3,↓reduceIte,Nat.cast_zero,mul_zero,zero_add]
   have hcirc : ‖((-1:ℝ)*Real.sin (2*Real.pi*za (5*s-2)):ℝ)+(Real.cos (2*Real.pi*za (5*s-2)):ℝ)*Complex.I‖ = 1:=by
    have hsq : ‖((-1:ℝ)*Real.sin (2*Real.pi*za (5*s-2)):ℝ)+(Real.cos (2*Real.pi*za (5*s-2)):ℝ)*Complex.I‖ ^ 2=1:=by
     rw [← Complex.normSq_eq_norm_sq];simp only [Complex.normSq_apply,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,mul_zero,Complex.ofReal_im,Complex.I_im,mul_one,sub_zero,add_zero,Complex.add_im,Complex.mul_im,zero_mul]
     nlinarith [Real.sin_sq_add_cos_sq (2*Real.pi*za (5*s-2))]
    nlinarith [norm_nonneg (((-1:ℝ)*Real.sin (2*Real.pi*za (5*s-2)):ℝ)+(Real.cos (2*Real.pi*za (5*s-2)):ℝ)*Complex.I)]
   constructor
   · rw [hcirc];norm_num
   · have hsin:=Real.sin_le_one (2*Real.pi*za (5*s-2))
     simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,mul_zero,Complex.ofReal_im,Complex.I_im,mul_one,sub_zero,add_zero];linarith
 by_cases h4 : s<=4/5
 · simp only [h1,h2,h3,h4,↓reduceIte,Nat.cast_zero,mul_zero,Complex.ofReal_zero,zero_add]
   have hy : 1<=1+1/4*za (5*s-3) /\ 1+1/4*za (5*s-3)<=5/4 :=
    ⟨by linarith [tpnn (5*s-3)],by linarith [tple (5*s-3)]⟩
   constructor
   · simp only [Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
     rw [abs_of_nonneg (by linarith [hy.1])];exact hy.2
   · simp only [Complex.mul_re,Complex.ofReal_re,Complex.I_re,mul_zero,Complex.ofReal_im,
      Complex.I_im,mul_one,sub_zero]
     norm_num
 · simp only [h1,h2,h3,h4,↓reduceIte,Nat.cast_zero,mul_zero,zero_mul,Complex.ofReal_zero,zero_add]
   have hn : ‖((5/4:ℝ) : ℂ)*Complex.I‖ = 5/4:=by rw [Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one];norm_num
   have hre : (((5/4:ℝ) : ℂ)*Complex.I).re=0:=by simp
   rw [hn,hre];constructor <;> norm_num
noncomputable def zqb : Path (⟨baseD,ztc⟩ : Cnz) ⟨baseD,ztc⟩ where
 toFun t:=⟨lLC 0 true t,by
  have h0:=(lCmD (n:=1) (R':=4) (r':=4/5) (by norm_num) (by norm_num) (i:=0) (by norm_num) true t).2 0;intro hzero;simp only [Fin.coe_ofNat_eq_mod,Nat.zero_mod,CharP.cast_eq_zero,mul_zero,sub_zero,hzero,norm_zero] at h0;linarith⟩
 continuous_toFun:=by exact (lCc 0 true).subtype_mk _
 source':=Subtype.ext (lR0 (by norm_num))
 target':=Subtype.ext (lR1 (by norm_num))
lemma hEx {X : Type*} [TopologicalSpace X] {a b : X} {p q : Path a b} (h : Path.Homotopic.Quotient.mk p=Path.Homotopic.Quotient.mk q) : Path.Homotopic p q:=Quotient.exact (s:=Path.Homotopic.setoid a b) h
lemma qs {X : Type*} [TopologicalSpace X] {a b c : X} (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) : (p.trans q).symm=q.symm.trans p.symm:=Quotient.inductionOn₂ p q fun p q=>congrArg Path.Homotopic.Quotient.mk (Path.trans_symm p q)
lemma qc1 {X : Type*} [TopologicalSpace X] {a b c : X} (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient a c) : p.trans (p.symm.trans q)=q:=by
 rw [← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.refl_trans]
lemma qc2 {X : Type*} [TopologicalSpace X] {a b c : X} (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) : p.symm.trans (p.trans q)=q:=by
 rw [← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.refl_trans]
lemma cast_trans3 {X : Type*} [TopologicalSpace X] {a b c d a' b' c' d' : X} (A : Path a b) (B : Path b c) (C : Path c d) (ha : a'=a) (hb : b'=b) (hc : c'=c) (hd : d'=d) :
 ((A.trans B).trans C).cast ha hd=((A.cast ha hb).trans (B.cast hb hc)).trans (C.cast hc hd):=by
 subst ha;subst hb;subst hc;subst hd;rfl
lemma trunc3 {X : Type*} [TopologicalSpace X] {a b m1 m2 : X} (p : Path a b) {s t : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ t) (h2 : t ≤ 1) (e1 : m1=p.extend s) (e2 : m2=p.extend t) (ha : a=p.extend 0) (hb : b=p.extend 1) :
 Path.Homotopic p ((((p.truncateOfLE h0).cast ha e1).trans ((p.truncateOfLE h1).cast e1 e2)).trans ((p.truncateOfLE h2).cast e2 hb)):=by
 have h12:=(zaf p le_rfl h0 h1 h2 (S:=univ) (fun _ _=>trivial)).map ⟨Subtype.val,csv⟩
 have h123:=(zaf p le_rfl (h0.trans h1) h2 le_rfl (S:=univ) (fun _ _=>trivial)).map ⟨Subtype.val,csv⟩
 have h12' : Path.Homotopic ((p.truncateOfLE h0).trans (p.truncateOfLE h1)) (p.truncateOfLE (h0.trans h1)):=h12
 have h123' : Path.Homotopic ((p.truncateOfLE (h0.trans h1)).trans (p.truncateOfLE h2)) (p.truncateOfLE ((h0.trans h1).trans h2)):=h123
 have hh:=hcast ha hb ((Path.Homotopic.hcomp h12' (Path.Homotopic.refl _)).trans h123')
 rw [cast_trans3 _ _ _ ha e1 e2 hb] at hh
 have h01 : (p.truncateOfLE ((h0.trans h1).trans h2)).cast ha hb=p:=by
  refine Path.ext (funext fun s => ?_)
  change p.extend (min (max (s:ℝ) 0) 1)=p s
  rw [max_eq_left s.2.1,min_eq_left s.2.2,Path.extend_apply p s.2]
 rw [h01] at hh;exact hh.symm
set_option maxHeartbeats 4000000 in
lemma zlb : Path.Homotopic ((zdb.trans zqb).trans zdb.symm) zl:=by
 let pI : Cnz:=⟨Complex.I,Complex.I_ne_zero⟩;let p54 : Cnz:=⟨baseD,ztc⟩;let p1 : Cnz:=⟨1,one_ne_zero⟩;let vpath : Path pI p54 :=
  { toFun:=fun t=>⟨(1+(t:ℝ)/4:ℝ)*Complex.I,mul_ne_zero (Complex.ofReal_ne_zero.mpr (by have:=t.2.1;linarith)) Complex.I_ne_zero⟩
    continuous_toFun:=by fun_prop
    source':=Subtype.ext (by simp [pI])
    target':=Subtype.ext (by change ((1+((1 : I):ℝ)/4:ℝ) : ℂ)*Complex.I=baseD;unfold baseD;congr 2;norm_num) }
 let arc1I : Path p1 pI :=
  { toFun:=fun t=>⟨Complex.exp (Real.pi/2*Complex.I*t),Complex.exp_ne_zero _⟩
    continuous_toFun:=by exact (Complex.continuous_exp.comp (by fun_prop)).subtype_mk _
    source':=Subtype.ext (by simp [p1])
    target':=Subtype.ext (by simp [pI,Complex.exp_pi_div_two_mul_I]) }
 let circI : Path pI pI :=
  { toFun:=fun t=>⟨Complex.exp (Real.pi/2*Complex.I+2*Real.pi*Complex.I*t),Complex.exp_ne_zero _⟩
    continuous_toFun:=by exact (Complex.continuous_exp.comp (by fun_prop)).subtype_mk _
    source':=Subtype.ext (by simp [pI,Complex.exp_pi_div_two_mul_I])
    target':=Subtype.ext (by
     simp [Complex.exp_add,Complex.exp_pi_div_two_mul_I,pI]) }
 have hq_hom : Path.Homotopic zdb (arc1I.trans vpath):=by
  refine HS.toH {
   toFun:=fun st =>
    let s : ℝ:=st.1;let t : ℝ:=st.2;let r:=(1-s)*(1+t/4)+s*(if t<=1/2 then 1 else 1+(2*t-1)/4);let θ:=(1-s)*(Real.pi/2*t)+s*(if t<=1/2 then Real.pi/2*(2*t) else Real.pi/2)
    ⟨(r : ℂ)*Complex.exp (θ*Complex.I),mul_ne_zero (Complex.ofReal_ne_zero.mpr (by
     have ht0 : 0<=t:=st.2.2.1;have ht1 : t<=1:=st.2.2.2;have hs0 : 0<=s:=st.1.2.1;have hs1 : s<=1:=st.1.2.2;have hr1 : 1<=1+t/4:=by linarith
     have hr2' : 1<=(if t<=1/2 then (1:ℝ) else 1+(2*t-1)/4):=by
      split_ifs with h <;> linarith
     change (1-s)*(1+t/4)+s*(if t<=1/2 then 1 else 1+(2*t-1)/4) ≠ 0
     have k1:=mul_le_mul_of_nonneg_left hr1 (sub_nonneg.mpr hs1);have k2:=mul_le_mul_of_nonneg_left hr2' hs0
     intro h0;linarith)) (Complex.exp_ne_zero _)⟩
   continuous_toFun:=by
    refine Continuous.subtype_mk ?_ _
    have hc1 : Continuous (fun st : I × I =>
     if (st.2:ℝ)<=1/2 then (1:ℝ) else 1+(2*(st.2:ℝ)-1)/4) :=
     Continuous.if_le continuous_const (by fun_prop) (by fun_prop) (by fun_prop) (fun x hx=>by
      have : (x.2:ℝ)=1/2:=hx;simp [this])
    have hc2 : Continuous (fun st : I × I =>
     if (st.2:ℝ)<=1/2 then Real.pi/2*(2*(st.2:ℝ)) else Real.pi/2) :=
     Continuous.if_le (by fun_prop) continuous_const (by fun_prop) (by fun_prop) (fun x hx=>by
      have : (x.2:ℝ)=1/2:=hx;simp [this])
    fun_prop
   map_zero_left':=fun t=>Subtype.ext (by simp [zdb,Complex.real_smul];ring_nf;try simp)
   map_one_left':=fun t=>Subtype.ext (by
    simp only [Path.trans_apply,arc1I,vpath,Set.Icc.coe_one,sub_self,zero_mul,zero_add,one_mul,Path.coe_mk_mk];split_ifs with h
    · simp [Complex.exp_pi_div_two_mul_I] <;> ring_nf
    · simp [Complex.exp_pi_div_two_mul_I] <;> ring_nf)
   source':=fun s=>Subtype.ext (by simp [p1])
   target':=fun s=>Subtype.ext (by
    have hn : ¬ (((1 : I):ℝ)<=1/2):=by norm_num
    have e1 : (1-(s:ℝ))*(Real.pi/2*((1 : I):ℝ))+(s:ℝ)*(Real.pi/2)=Real.pi/2:=by rw [Set.Icc.coe_one];ring
    have e2 : (1-(s:ℝ))*(1+((1 : I):ℝ)/4)+(s:ℝ)*(1+(2*((1 : I):ℝ)-1)/4)=5/4:=by rw [Set.Icc.coe_one];ring
    show (((1-(s:ℝ))*(1+((1 : I):ℝ)/4)+(s:ℝ)*(if ((1 : I):ℝ)<=1/2 then 1 else 1+(2*((1 : I):ℝ)-1)/4):ℝ) : ℂ)*Complex.exp ((((1-(s:ℝ))*(Real.pi/2*((1 : I):ℝ))+(s:ℝ)*(if ((1 : I):ℝ)<=1/2 then Real.pi/2*(2*((1 : I):ℝ)) else Real.pi/2):ℝ) : ℂ)*Complex.I)=baseD
    rw [if_neg hn,if_neg hn,e1,e2,show ((Real.pi/2:ℝ) : ℂ)*Complex.I=Real.pi/2*Complex.I by push_cast;ring,Complex.exp_pi_div_two_mul_I]
    first | rfl | (simp [baseD];done)) }
 let p_map:=zqb;have hp_left_pt : p_map.extend (2/5)=pI:=by
  rw [Path.extend_apply p_map (by norm_num : (2/5:ℝ) ∈ Icc (0:ℝ) 1)]
  apply Subtype.ext;change lLR 0 true (2/5)=Complex.I
  unfold lLR;rw [if_neg (show ¬ ((2/5:ℝ)<=1/5) by norm_num),if_pos (show (2/5:ℝ)<=2/5 by norm_num),tp1 (by norm_num : (3/4:ℝ)<=5*(2/5)-1)];simp;try norm_num
 have hp_right_pt : p_map.extend (3/5)=pI:=by
  rw [Path.extend_apply p_map (by norm_num : (3/5:ℝ) ∈ Icc (0:ℝ) 1)]
  apply Subtype.ext;change lLR 0 true (3/5)=Complex.I
  unfold lLR;rw [if_neg (show ¬ ((3/5:ℝ)<=1/5) by norm_num),if_neg (show ¬ ((3/5:ℝ)<=2/5) by norm_num),if_pos (show (3/5:ℝ)<=3/5 by norm_num),tp1 (by norm_num : (3/4:ℝ)<=5*(3/5)-2)];simp;try norm_num
 have hp0 : p54=p_map.extend 0:=(Path.extend_zero p_map).symm
 have hp1 : p54=p_map.extend 1:=(Path.extend_one p_map).symm
 have hp_left : Path.Homotopic
  ((p_map.truncateOfLE (by norm_num : (0:ℝ)<=2/5)).cast hp0 hp_left_pt.symm) vpath.symm:=by
  let segI : Set ℂ:={ z | ∃ r ∈ Icc (1:ℝ) (5/4),z=(r : ℂ)*Complex.I };have hseg_conv : Convex ℝ segI:=by
   rintro _ ⟨r₁,hr₁,rfl⟩ _ ⟨r₂,hr₂,rfl⟩ a b ha hb hab;refine ⟨a*r₁+b*r₂,⟨by nlinarith [hr₁.1,hr₂.1],by nlinarith [hr₁.2,hr₂.2]⟩,?_⟩
   simp [Complex.real_smul];ring
  have hsub1 : ∀ t : I,((p_map.truncateOfLE (by norm_num : (0:ℝ)<=2/5)).cast hp0 hp_left_pt.symm t).1 ∈ segI:=by
   intro t;change (p_map.extend (min (max (t:ℝ) 0) (2/5))).1 ∈ segI;have hmin_le : min (max (t:ℝ) 0) (2/5)<=2/5:=min_le_right _ _;have hmin01 : min (max (t:ℝ) 0) (2/5) ∈ Icc (0:ℝ) 1 :=
    ⟨le_min (le_max_right _ _) (by norm_num),hmin_le.trans (by norm_num)⟩
   rw [Path.extend_apply p_map hmin01];change lLR 0 true _ ∈ segI;unfold lLR;split_ifs with h1 h2
   · exact ⟨5/4,by norm_num,by simp⟩
   · exact ⟨5/4-1/4*za (5*min (max (t:ℝ) 0) (2/5)-1),
      ⟨by linarith [tple (5*min (max (t:ℝ) 0) (2/5)-1)],by linarith [tpnn (5*min (max (t:ℝ) 0) (2/5)-1)]⟩,by simp⟩
  have hsub2 : ∀ t : I,(vpath.symm t).1 ∈ segI:=fun t =>
   ⟨1+(1-(t:ℝ))/4,⟨by have:=t.2.2;linarith,by have:=t.2.1;linarith⟩,rfl⟩
  refine HS.toH {
   toFun:=fun st =>
    ⟨(1-(st.1:ℝ)) • ((p_map.truncateOfLE _).cast hp0 hp_left_pt.symm st.2).1+(st.1:ℝ) • (vpath.symm st.2).1,by
     have hmem:=hseg_conv (hsub1 st.2) (hsub2 st.2) (sub_nonneg.mpr st.1.2.2) st.1.2.1 (by ring);rcases hmem with ⟨r,hr,heq⟩
     rw [heq];exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith [hr.1])) Complex.I_ne_zero⟩
   continuous_toFun:=by fun_prop
   map_zero_left':=fun t=>Subtype.ext (by simp)
   map_one_left':=fun t=>Subtype.ext (by simp)
   source':=fun s=>Subtype.ext (by
    change (1-(s:ℝ)) • (((p_map.truncateOfLE (by norm_num : (0:ℝ)<=2/5)).cast hp0 hp_left_pt.symm) 0).1+(s:ℝ) • (vpath.symm 0).1=p54.1;rw [Path.source,Path.source];module)
   target':=fun s=>Subtype.ext (by
    change (1-(s:ℝ)) • (((p_map.truncateOfLE (by norm_num : (0:ℝ)<=2/5)).cast hp0 hp_left_pt.symm) 1).1+(s:ℝ) • (vpath.symm 1).1=pI.1;rw [Path.target,Path.target];module) }
 have hp_mid : Path.Homotopic
  ((p_map.truncateOfLE (by norm_num : (2/5:ℝ)<=3/5)).cast hp_left_pt.symm hp_right_pt.symm) circI:=by
  refine HS.toH {
   toFun:=fun st =>
    let s : ℝ:=st.1;let t : ℝ:=st.2;let u:=(1-s)*za (5*min (max t (2/5)) (3/5)-2)+s*t;⟨Complex.exp (Real.pi/2*Complex.I+2*Real.pi*Complex.I*u),Complex.exp_ne_zero _⟩
   continuous_toFun:=by
    have htc:=zgb.continuous
    have h1 : Continuous (fun st : I × I=>(1-(st.1:ℝ))*za (5*min (max (st.2:ℝ) (2/5)) (3/5)-2)+(st.1:ℝ)*(st.2:ℝ)):=by fun_prop
    exact (Complex.continuous_exp.comp (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp h1)))).subtype_mk _
   map_zero_left':=fun t=>Subtype.ext (by
    have hm1 : 2/5<=min (max (t:ℝ) (2/5)) (3/5):=le_min (le_max_right _ _) (by norm_num)
    have hm2 : min (max (t:ℝ) (2/5)) (3/5)<=3/5:=min_le_right _ _
    have hm01 : min (max (t:ℝ) (2/5)) (3/5) ∈ Icc (0:ℝ) 1:=⟨(by norm_num : (0:ℝ)<=2/5).trans hm1,hm2.trans (by norm_num)⟩
    change Complex.exp (Real.pi/2*Complex.I+2*Real.pi*Complex.I*(((1-(0:ℝ))*za (5*min (max (t:ℝ) (2/5)) (3/5)-2)+(0:ℝ)*t:ℝ) : ℂ))=(p_map.extend (min (max (t:ℝ) (2/5)) (3/5))).1
    rw [Path.extend_apply p_map hm01,sub_zero,one_mul,zero_mul,add_zero]
    change _=lLR 0 true (min (max (t:ℝ) (2/5)) (3/5))
    unfold lLR;split_ifs with h1 h2 h3
    · exfalso;linarith
    · have heq : min (max (t:ℝ) (2/5)) (3/5)=2/5:=le_antisymm h2 hm1
      rw [heq,tp0 (by norm_num : (5*(2/5)-2:ℝ)<=1/4),tp1 (by norm_num : (3/4:ℝ)<=5*(2/5)-1)]
      norm_num [Complex.exp_pi_div_two_mul_I]
    · rw [Complex.exp_add,Complex.exp_pi_div_two_mul_I,
       show 2*Real.pi*Complex.I*za (5*min (max (t:ℝ) (2/5)) (3/5)-2)=((2*Real.pi*za (5*min (max (t:ℝ) (2/5)) (3/5)-2):ℝ) : ℂ)*Complex.I by push_cast;ring,
       Complex.exp_mul_I,<- Complex.ofReal_cos,<- Complex.ofReal_sin]
      push_cast;linear_combination (Complex.sin (2*Real.pi*za (5*min (max (t:ℝ) (2/5)) (3/5)-2)))*Complex.I_sq
    · exact absurd rfl h3)
   map_one_left':=fun t=>Subtype.ext (by simp [circI])
   source':=fun s=>Subtype.ext (by
    have h0 : min (max (0:ℝ) (2/5)) (3/5)=2/5:=by norm_num
    change Complex.exp (Real.pi/2*Complex.I+2*Real.pi*Complex.I*(((1-(s:ℝ))*za (5*min (max (0:ℝ) (2/5)) (3/5)-2)+(s:ℝ)*0:ℝ) : ℂ))=Complex.I
    rw [h0,tp0 (by norm_num : (5*(2/5)-2:ℝ)<=1/4)];simp [Complex.exp_pi_div_two_mul_I])
   target':=fun s=>Subtype.ext (by
    have h1 : min (max (1:ℝ) (2/5)) (3/5)=3/5:=by norm_num
    change Complex.exp (Real.pi/2*Complex.I+2*Real.pi*Complex.I*(((1-(s:ℝ))*za (5*min (max (1:ℝ) (2/5)) (3/5)-2)+(s:ℝ)*1:ℝ) : ℂ))=Complex.I
    rw [h1,tp1 (by norm_num : (3/4:ℝ)<=5*(3/5)-2),show (1-(s:ℝ))*1+(s:ℝ)*1=1 by ring,Complex.ofReal_one,mul_one,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one,Complex.exp_pi_div_two_mul_I]) }
 have hp_right : Path.Homotopic
  ((p_map.truncateOfLE (by norm_num : (3/5:ℝ)<=1)).cast hp_right_pt.symm hp1) vpath:=by
  let segI : Set ℂ:={ z | ∃ r ∈ Icc (1:ℝ) (5/4),z=(r : ℂ)*Complex.I };have hseg_conv : Convex ℝ segI:=by
   rintro _ ⟨r₁,hr₁,rfl⟩ _ ⟨r₂,hr₂,rfl⟩ a b ha hb hab;refine ⟨a*r₁+b*r₂,⟨by nlinarith [hr₁.1,hr₂.1],by nlinarith [hr₁.2,hr₂.2]⟩,?_⟩
   simp [Complex.real_smul];ring
  have hsub1 : ∀ t : I,((p_map.truncateOfLE (by norm_num : (3/5:ℝ)<=1)).cast hp_right_pt.symm hp1 t).1 ∈ segI:=by
   intro t;change (p_map.extend (min (max (t:ℝ) (3/5)) 1)).1 ∈ segI;have hm1 : 3/5<=min (max (t:ℝ) (3/5)) 1:=le_min (le_max_right _ _) (by norm_num)
   have hm2 : min (max (t:ℝ) (3/5)) 1<=1:=min_le_right _ _;rw [Path.extend_apply p_map ⟨(by norm_num : (0:ℝ)<=3/5).trans hm1,hm2⟩];change lLR 0 true (min (max (t:ℝ) (3/5)) 1) ∈ segI;unfold lLR;split_ifs with h1 h2 h3 h4
   · exfalso;linarith
   · exfalso;linarith
   · have heq : min (max (t:ℝ) (3/5)) 1=3/5:=le_antisymm h3 hm1
     exact ⟨1,by norm_num,by rw [heq,tp1 (by norm_num : (3/4:ℝ)<=5*(3/5)-2)];simp⟩
   · exact absurd rfl h4
   · exact ⟨1+1/4*za (5*min (max (t:ℝ) (3/5)) 1-3),
      ⟨by linarith [tpnn (5*min (max (t:ℝ) (3/5)) 1-3)],by linarith [tple (5*min (max (t:ℝ) (3/5)) 1-3)]⟩,by simp⟩
   · exact ⟨5/4,by norm_num,by simp⟩
  have hsub2 : ∀ t : I,(vpath t).1 ∈ segI:=fun t =>
   ⟨1+(t:ℝ)/4,⟨by have:=t.2.1;linarith,by have:=t.2.2;linarith⟩,rfl⟩
  refine HS.toH {
   toFun:=fun st =>
    ⟨(1-(st.1:ℝ)) • ((p_map.truncateOfLE _).cast hp_right_pt.symm hp1 st.2).1+(st.1:ℝ) • (vpath st.2).1,by
     have hmem:=hseg_conv (hsub1 st.2) (hsub2 st.2) (sub_nonneg.mpr st.1.2.2) st.1.2.1 (by ring);rcases hmem with ⟨r,hr,heq⟩
     rw [heq];exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith [hr.1])) Complex.I_ne_zero⟩
   continuous_toFun:=by fun_prop
   map_zero_left':=fun t=>Subtype.ext (by simp)
   map_one_left':=fun t=>Subtype.ext (by simp)
   source':=fun s=>Subtype.ext (by
    change (1-(s:ℝ)) • (((p_map.truncateOfLE (by norm_num : (3/5:ℝ)<=1)).cast hp_right_pt.symm hp1) 0).1+(s:ℝ) • (vpath 0).1=pI.1;rw [Path.source,Path.source];module)
   target':=fun s=>Subtype.ext (by
    change (1-(s:ℝ)) • (((p_map.truncateOfLE (by norm_num : (3/5:ℝ)<=1)).cast hp_right_pt.symm hp1) 1).1+(s:ℝ) • (vpath 1).1=p54.1;rw [Path.target,Path.target];module) }
 have hp_split : Path.Homotopic p_map ((vpath.symm.trans circI).trans vpath):=by
  have h_all:=trunc3 p_map (by norm_num : (0:ℝ)<=2/5) (by norm_num : (2/5:ℝ)<=3/5) (by norm_num : (3/5:ℝ)<=1) hp_left_pt.symm hp_right_pt.symm hp0 hp1
  exact h_all.trans (Path.Homotopic.hcomp (Path.Homotopic.hcomp hp_left hp_mid) hp_right)
 have hcirc_std : Path.Homotopic ((arc1I.trans circI).trans arc1I.symm) zl:=by
  refine HS.toH {
   toFun:=fun st =>
    let s : ℝ:=st.1;let t : ℝ:=st.2;let θ₀ : ℝ :=
     if t<=1/2 then
      if 2*t<=1/2 then Real.pi/2*(4*t)
      else Real.pi/2+2*Real.pi*(4*t-1)
     else Real.pi/2+2*Real.pi-Real.pi/2*(2*t-1)
    ⟨Complex.exp (((1-s)*θ₀+s*(2*Real.pi*t))*Complex.I),Complex.exp_ne_zero _⟩
   continuous_toFun:=by
    refine (Complex.continuous_exp.comp ?_).subtype_mk _
    have hc1 : Continuous (fun st : I × I =>
     if (st.2:ℝ)<=1/2 then
      if 2*(st.2:ℝ)<=1/2 then Real.pi/2*(4*(st.2:ℝ))
      else Real.pi/2+2*Real.pi*(4*(st.2:ℝ)-1)
     else Real.pi/2+2*Real.pi-Real.pi/2*(2*(st.2:ℝ)-1)):=by
     refine Continuous.if_le ?_ (by fun_prop) (by fun_prop) (by fun_prop) (fun x hx => ?_)
     · refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (fun y hy => ?_)
       have hy4 : (y.2:ℝ)=1/4:=by have : 2*(y.2:ℝ)=1/2:=hy;linarith
       rw [hy4];ring
     · have hx' : (x.2:ℝ)=1/2:=hx
       have hle : ¬ (2*(x.2:ℝ)<=1/2):=by linarith
       rw [if_neg hle,hx'];ring
    fun_prop
   map_zero_left':=fun t=>Subtype.ext (by
    simp only [Set.Icc.coe_zero,sub_zero,one_mul,zero_mul,add_zero,Path.trans_apply,arc1I,circI,Path.symm_apply,unitInterval.coe_symm_eq,Path.coe_mk_mk];split_ifs with h1 h2
    · congr 1;push_cast;ring
    · congr 1;push_cast;ring
    · change Complex.exp _=Complex.exp (Real.pi/2*Complex.I*((1-(2*(t:ℝ)-1):ℝ) : ℂ));refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨1,?_⟩;push_cast;ring)
   map_one_left':=fun t=>Subtype.ext (by
    simp only [zl,Set.Icc.coe_one,sub_self,zero_mul,zero_add,one_mul,Path.coe_mk_mk];congr 1;push_cast;ring)
   source':=fun s=>Subtype.ext (by simp [p1])
   target':=fun s=>Subtype.ext (by
    simp only [Set.Icc.coe_one,p1];have h1 : ¬ ((1:ℝ)<=1/2):=by norm_num
    simp only [h1,↓reduceIte];refine Eq.trans (congrArg Complex.exp ?_) Complex.exp_two_pi_mul_I;push_cast;ring) }
 have hcancel : Path.Homotopic
  (((arc1I.trans vpath).trans ((vpath.symm.trans circI).trans vpath)).trans (arc1I.trans vpath).symm) ((arc1I.trans circI).trans arc1I.symm):=by
  apply hEx;simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm]
  simp only [qs,qc1,qc2,Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.refl_trans,Path.Homotopic.Quotient.trans_refl]
 exact (Path.Homotopic.hcomp (Path.Homotopic.hcomp hq_hom hp_split) (ztd hq_hom)).trans (hcancel.trans hcirc_std)
set_option maxHeartbeats 4000000 in
lemma zce {R' r' : ℝ} (hR : 2*((1 : ℕ):ℝ)+2<=R') (hr1 : 0 < r') (hr2 : r'<=4/5) : PathConnectedSpace (dH 1 R' r') ∧ ∃ φ : FundamentalGroup (dH 1 R' r') ⟨baseD,bDmD hR hr2⟩ ≃* FreeGroup (Fin 1),
 φ ⟦lpD hR hr2 0 true⟧ = FreeGroup.of 0:=by
 let X1:=dH 1 R' r';have hmem_seg : ∀ (z : X1) (t : I),((1-(t:ℝ)) • z.1+(t:ℝ) • rRet 0 z.1) ∈ X1:=by
  intro z t;have hne : z.1 ≠ 0:=by
   intro h0;have hz:=z.2.2 0;simp only [Fin.coe_ofNat_eq_mod,Nat.zero_mod,CharP.cast_eq_zero,mul_zero,sub_zero,h0,norm_zero] at hz;linarith
  have hc : (1-(t:ℝ)) • z.1+(t:ℝ) • rRet 0 z.1=((1-(t:ℝ))+(t:ℝ)*‖z.1‖⁻¹) • z.1:=by
   simp only [rRet,sub_zero,zero_add];module
  have hpos_scal : 0 < (1-(t:ℝ))+(t:ℝ)*‖z.1‖⁻¹:=by
   have h0 : 0<=(t:ℝ):=t.2.1;have h1 : (t:ℝ)<=1:=t.2.2;have hzn : 0 < ‖z.1‖ := norm_pos_iff.mpr hne;by_cases ht1 : (t:ℝ)=1
   · rw [ht1];simp [inv_pos.mpr hzn]
   · have : 0 < 1-(t:ℝ):=sub_pos.mpr (lt_of_le_of_ne h1 ht1)
     positivity
  have hnorm_eq : ‖(1-(t:ℝ)) • z.1+(t:ℝ) • rRet 0 z.1‖ = (1-(t:ℝ))*‖z.1‖ + (t:ℝ):=by
   rw [hc,Complex.real_smul,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos_scal,add_mul,mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne),mul_one]
  refine ⟨?_,fun i => ?_⟩
  · rw [hnorm_eq];have hz1:=z.2.1;nlinarith [t.2.1,t.2.2]
  · fin_cases i
    simp only [Fin.coe_ofNat_eq_mod,Nat.zero_mod,CharP.cast_eq_zero,mul_zero,sub_zero];rw [hnorm_eq];have hz2:=z.2.2 0;simp only [Fin.coe_ofNat_eq_mod,Nat.zero_mod,CharP.cast_eq_zero,mul_zero,sub_zero] at hz2;nlinarith [t.2.1,t.2.2]
 have hf0 : ∀ z : X1,z.1 ≠ 0:=fun z h0=>by have hz:=z.2.2 0;simp [h0] at hz;linarith
 let f : C(X1,Cnz):=⟨fun z=>⟨z.1,hf0 z⟩,csv.subtype_mk hf0⟩
 let g : C(Cnz,X1):=⟨fun z=>⟨rRet 0 z.1,by
  have hnorm:=zpb z.2;rw [sub_zero] at hnorm;refine ⟨by linarith,fun i => ?_⟩
  fin_cases i;simpa [hnorm] using (by linarith : r'<=1)⟩,by
  refine Continuous.subtype_mk ?_ _
  exact zld csv (fun z=>z.2)⟩
 let heq : X1 ≃ₕ Cnz :=
  { toFun:=f
    invFun:=g
    left_inv:=ContinuousMap.Homotopic.symm ⟨{
     toFun:=fun p=>⟨(1-(p.1:ℝ)) • p.2.1+(p.1:ℝ) • rRet 0 p.2.1,hmem_seg p.2 p.1⟩
     continuous_toFun:=by
      refine Continuous.subtype_mk ?_ _
      exact ((continuous_const.sub (csv.comp continuous_fst)).smul (csv.comp continuous_snd)).add ((csv.comp continuous_fst).smul (zld (f:=fun p : I × X1=>p.2.1) (csv.comp continuous_snd) (fun p=>(f p.2).2)))
     map_zero_left:=fun z=>Subtype.ext (by simp)
     map_one_left:=fun z=>Subtype.ext (by simp [g,f]) }⟩
    right_inv:=⟨{
     toFun:=fun p=>⟨(1-(p.1:ℝ)) • rRet 0 p.2.1+(p.1:ℝ) • p.2.1,by
      have hc : (1-(p.1:ℝ)) • rRet 0 p.2.1+(p.1:ℝ) • p.2.1=((1-(p.1:ℝ))*‖p.2.1‖⁻¹+(p.1:ℝ)) • p.2.1:=by
       simp only [rRet,sub_zero,zero_add];module
      rw [hc];refine smul_ne_zero ?_ p.2.2
      have hzn : 0 < ‖p.2.1‖⁻¹:=inv_pos.mpr (norm_pos_iff.mpr p.2.2);by_cases hp0 : (p.1:ℝ)=0
      · rw [hp0];simp [hzn.ne']
      · have : 0 < (p.1:ℝ):=lt_of_le_of_ne p.1.2.1 (Ne.symm hp0)
        exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr p.1.2.2) hzn.le) this).ne'⟩
     continuous_toFun:=by
      refine Continuous.subtype_mk ?_ _
      exact ((continuous_const.sub (csv.comp continuous_fst)).smul (zld (f:=fun p : I × Cnz=>p.2.1) (csv.comp continuous_snd) (fun p=>p.2.2))).add ((csv.comp continuous_fst).smul (csv.comp continuous_snd))
     map_zero_left:=fun z=>Subtype.ext (by simp [f,g])
     map_one_left:=fun z=>Subtype.ext (by simp) }⟩ }
 refine ⟨zf heq,?_⟩
 let φ_base:=(zb heq ⟨baseD,bDmD hR hr2⟩).trans
  ((FundamentalGroup.fundamentalGroupMulEquivOfPath zdb.symm).trans zhb)
 refine ⟨φ_base,?_⟩
 have h1 : FundamentalGroup.fundamentalGroupMulEquivOfPath zdb.symm
  (FundamentalGroup.map f ⟨baseD,bDmD hR hr2⟩ ⟦lpD hR hr2 0 true⟧) =
  ⟦(zdb.trans zqb).trans zdb.symm⟧ := by
  have hpm : (lpD hR hr2 0 true).map f.continuous=zqb:=by ext t;rfl
  have hq2 : (⟦(zdb.trans zqb).trans zdb.symm⟧ : Path.Homotopic.Quotient _ _) = ⟦zdb.trans (zqb.trans zdb.symm)⟧ := Quotient.sound (Path.Homotopic.trans_assoc _ _ _)
  refine Eq.trans ?_ hq2.symm
  have hq3 : FundamentalGroup.fundamentalGroupMulEquivOfPath zdb.symm (FundamentalGroup.map f ⟨baseD,bDmD hR hr2⟩ ⟦lpD hR hr2 0 true⟧) = ⟦zdb.symm.symm.trans (((lpD hR hr2 0 true).map f.continuous).trans zdb.symm)⟧ := rfl
  rw [hq3,Path.symm_symm,hpm]
 change zhb (FundamentalGroup.fundamentalGroupMulEquivOfPath zdb.symm (FundamentalGroup.map f ⟨baseD,bDmD hR hr2⟩ ⟦lpD hR hr2 0 true⟧))=FreeGroup.of 0;rw [h1,Quotient.sound zlb,zmc]
lemma hconvIn {Y S : Set ℂ} (hS : Convex ℝ S) (hSY : ∀ z ∈ S,z ∈ Y) {a b : Y} (p q : Path a b) (hp : ∀ t,(p t).1 ∈ S) (hq : ∀ t,(q t).1 ∈ S) : Path.Homotopic p q :=
 HS.toH {
  toFun:=fun x=>⟨(1-(x.1:ℝ)) • (p x.2).1+(x.1:ℝ) • (q x.2).1,hSY _ (hS (hp x.2) (hq x.2) (sub_nonneg.mpr x.1.2.2) x.1.2.1 (by ring))⟩
  continuous_toFun:=(((continuous_const.sub (csv.comp continuous_fst)).smul (csv.comp (p.continuous.comp continuous_snd))).add ((csv.comp continuous_fst).smul (csv.comp (q.continuous.comp continuous_snd)))).subtype_mk _
  map_zero_left':=fun t=>Subtype.ext (by simp)
  map_one_left':=fun t=>Subtype.ext (by simp)
  source':=fun s=>Subtype.ext (by simp only [Path.source];module)
  target':=fun s=>Subtype.ext (by simp only [Path.target];module) }
lemma fgp {X : Type*} [TopologicalSpace X] {a b : X} (p : Path a b) (x : Path a a) : FundamentalGroup.fundamentalGroupMulEquivOfPath p ⟦x⟧ = (⟦(p.symm.trans x).trans p⟧ : FundamentalGroup X b) :=
 Quotient.sound (Path.Homotopic.trans_assoc _ _ _).symm
lemma cancel_aux {X : Type*} [TopologicalSpace X] {x0 y0 x1 : X} (h : x0=y0) (B : Path y0 x1) (l : Path y0 y0) :
 Path.Homotopic (((B.cast h rfl).trans ((B.symm.trans l).trans B)).trans (B.cast h rfl).symm) (l.cast h h):=by
 subst h;change Path.Homotopic ((B.trans ((B.symm.trans l).trans B)).trans B.symm) l;apply hEx
 simp only [Path.trans_symm,Path.symm_symm,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,Path.Homotopic.Quotient.trans_assoc,qc1,qc2,Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.refl_trans,Path.Homotopic.Quotient.trans_refl]
lemma cancel_aux2 {X : Type*} [TopologicalSpace X] {a x y z : X} (h : z=y) (q : Path a y) (s : Path x y) (l : Path y y) :
 Path.Homotopic (((q.trans s.symm).trans ((s.trans l).trans s.symm)).trans (q.trans s.symm).symm) (((q.cast rfl h).trans (l.cast h h)).trans (q.cast rfl h).symm):=by
 subst h;change Path.Homotopic _ ((q.trans l).trans q.symm);apply hEx
 simp only [Path.trans_symm,Path.symm_symm,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,Path.Homotopic.Quotient.trans_assoc,qc1,qc2,Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.refl_trans,Path.Homotopic.Quotient.trans_refl]
lemma cancel_aux3 {X : Type*} [TopologicalSpace X] {a b c : X} (B : Path a b) (s : Path b c) (l : Path c c) :
 Path.Homotopic ((B.symm.trans ((B.trans s).trans (l.trans (B.trans s).symm))).trans B) ((s.trans l).trans s.symm):=by
 apply hEx
 simp only [Path.trans_symm,Path.symm_symm,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,Path.Homotopic.Quotient.trans_assoc,qc1,qc2,Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.refl_trans,Path.Homotopic.Quotient.trans_refl]
lemma map3 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) {a b c d : X} (p : Path a b) (q : Path b c) (r : Path c d) :
 ((p.trans q).trans r).map hf=((p.map hf).trans (q.map hf)).trans (r.map hf):=by
 rw [Path.map_trans,Path.map_trans]
lemma lLR_mid (k : ℕ) (t:ℝ) : lLR k true (min (max t (1/5)) (4/5))=2*(k : ℂ)+lLR 0 true t:=by
 have n1 : ¬ ((4/5:ℝ)<=1/5):=by norm_num
 have n2 : ¬ ((4/5:ℝ)<=2/5):=by norm_num
 have n3 : ¬ ((4/5:ℝ)<=3/5):=by norm_num
 unfold lLR
 rcases le_total t (1/5) with h | h
 · rw [max_eq_right h,min_eq_left (by norm_num : (1/5:ℝ)<=4/5),if_pos le_rfl,if_pos h,tp1 (by norm_num)];push_cast;ring
 rw [max_eq_left h]
 rcases le_total t (4/5) with h4 | h4
 · rw [min_eq_left h4];split_ifs with c1 c2 c3 <;> first | (push_cast;ring1) | (rw [le_antisymm c1 h,tp1 (by norm_num)];push_cast;ring1)
 · rw [min_eq_right h4,if_neg n1,if_neg n2,if_neg n3,if_pos le_rfl,tp1 (by norm_num)]
   rcases h4.eq_or_lt with h5 | h5
   · rw [← h5,if_neg n1,if_neg n2,if_neg n3,if_pos le_rfl,tp1 (by norm_num)];push_cast;ring
   · rw [if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith)];push_cast;ring
set_option maxHeartbeats 4000000 in
lemma zue (n : ℕ) {R' r' : ℝ} (hR : 2*(n:ℝ)+2<=R') (hr1 : 1/2<=r') (hr2 : r'<=4/5) : PathConnectedSpace (dH n R' r') ∧ ∃ φ : FundamentalGroup (dH n R' r') ⟨baseD,bDmD hR hr2⟩ ≃* FreeGroup (Fin n),
 ∀ i : Fin n,φ ⟦lpD hR hr2 i true⟧ = FreeGroup.of i:=by
 induction n with
 | zero =>
  have hconv : Convex ℝ (dH 0 R' r'):=by
   have heq : dH 0 R' r'=Metric.closedBall (0 : ℂ) R':=by ext z;simp [dH,Metric.mem_closedBall,dist_zero_right]
   rw [heq];exact convex_closedBall 0 R'
  haveI : SimplyConnectedSpace (dH 0 R' r') :=
   zjb hconv ⟨baseD,bDmD hR hr2⟩
  haveI : Subsingleton (FreeGroup (Fin 0)):=inferInstance
  refine ⟨inferInstance,⟨{ toFun:=fun _=>1,invFun:=fun _=>1,left_inv:=fun _=>Subsingleton.elim _ _,right_inv:=fun _=>Subsingleton.elim _ _,map_mul':=fun _ _=>Subsingleton.elim _ _ },fun i=>Fin.elim0 i⟩⟩
 | succ k ih =>
  rcases eq_or_ne k 0 with rfl | hk_pos
  · obtain ⟨h1,φ,hφ⟩:=zce (R':=R') (r':=r') (by simpa using hR) (by linarith) hr2
    exact ⟨h1,φ,fun i=>by
     obtain rfl : i=0:=Subsingleton.elim (α:=Fin 1) i 0
     exact hφ⟩
  · have hk1 : 1<=k:=Nat.one_le_iff_ne_zero.mpr hk_pos
    have hRk : 2*(k:ℝ)+2<=R':=by push_cast at hR ⊢;linarith
    obtain ⟨hXk_pc,φk,hφk⟩:=ih hRk;let Xk1:=dH (k+1) R' r';let Xk:=dH k R' r';let Uk : Set Xk1:={ z | z.1.re < 2*(k:ℝ)-9/10 };let Vk : Set Xk1:={ z | 2*(k:ℝ)-11/10 < z.1.re }
    have hUk_open : IsOpen Uk:=isOpen_lt (Complex.continuous_re.comp csv) continuous_const;have hVk_open : IsOpen Vk:=isOpen_lt continuous_const (Complex.continuous_re.comp csv);have hUV_cov : Uk ∪ Vk=univ:=by
     ext z;simp only [mem_union,mem_setOf_eq,mem_univ,iff_true,Uk,Vk];rcases lt_or_ge z.1.re (2*(k:ℝ)-9/10) with h | h
     · exact Or.inl h
     · exact Or.inr (by linarith)
    let xk_c : ℂ:=((2*(k:ℝ)-1:ℝ) : ℂ)+(5/4:ℝ)*Complex.I;have hxk_mem : xk_c ∈ dH (k+1) R' r':=by
     refine ⟨?_,fun i => ?_⟩
     · have hk_le : (k:ℝ)+1<=(k+1 : ℕ):=by push_cast;linarith
       calc ‖xk_c‖ <= ‖((2*(k:ℝ)-1:ℝ) : ℂ)‖ + ‖((5/4:ℝ) : ℂ)*Complex.I‖ := norm_add_le _ _
        _<=(2*(k:ℝ)-1)+5/4:=by
         have hk1r : (1:ℝ)<=k:=by exact_mod_cast hk1
         exact le_of_eq (by rw [Complex.norm_real,Complex.norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_of_nonneg (by linarith : (0:ℝ)<=2*(k:ℝ)-1),Real.norm_of_nonneg (by norm_num : (0:ℝ)<=5/4)])
        _<=2*((k+1 : ℕ):ℝ)+2:=by push_cast;linarith
        _<=R':=hR
     · have him : (xk_c-2*(i : ℂ)).im=5/4:=by simp [xk_c]
       calc r'<=4/5:=hr2
        _<=5/4:=by norm_num
        _ = |(_ : ℂ).im| := by rw [him];norm_num
        _<=‖_‖ := Complex.abs_im_le_norm _
    let xk : Xk1:=⟨xk_c,hxk_mem⟩;have hxk_Uk : xk ∈ Uk:=by simp [Uk,xk,xk_c];norm_num
    have hxk_Vk : xk ∈ Vk:=by simp [Vk,xk,xk_c];norm_num
    let UV_set : Set ℂ:={ z : ℂ | ‖z‖ <= R' /\ 2*(k:ℝ)-11/10 < z.re /\ z.re < 2*(k:ℝ)-9/10 };have hUV_conv : Convex ℝ UV_set:=by
     have heqS : UV_set=Metric.closedBall (0 : ℂ) R' ∩ ({ z : ℂ | 2*(k:ℝ)-11/10 < z.re } ∩ { z : ℂ | z.re < 2*(k:ℝ)-9/10 }):=by ext z;simp [UV_set,dist_zero_right]
     rw [heqS];exact (convex_closedBall (0 : ℂ) R').inter ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _))
    have hUV_eq : ∀ z : ℂ,z ∈ UV_set -> z ∈ dH (k+1) R' r':=by
     intro z hz;refine ⟨hz.1,fun i => ?_⟩
     have hi_lt : (i : ℕ) < k+1:=i.isLt;by_cases hik : (i : ℕ)=k
     · rw [hik]
       have hre : 2*(k:ℝ)-z.re > 9/10:=by linarith [hz.2.2]
       calc r'<=4/5:=hr2
        _<=9/10:=by norm_num
        _ <= |(z-2*((k : ℕ) : ℂ)).re| := by
         simp only [Complex.sub_re,Complex.mul_re,Complex.re_ofNat,Complex.ofReal_re,Complex.natCast_re,Complex.im_ofNat,Complex.natCast_im,mul_zero,sub_zero];rw [abs_of_neg (by linarith)];linarith
        _<=‖z-2*((k : ℕ) : ℂ)‖ := Complex.abs_re_le_norm _
     · have hi_le : (i:ℝ)+1<=k:=by exact_mod_cast (by omega : (i : ℕ) < k)
       have hre : z.re-2*(i:ℝ) > 9/10:=by linarith [hz.2.1]
       calc r'<=4/5:=hr2
        _<=9/10:=by norm_num
        _ <= |(z-2*(i : ℂ)).re| := by
         simp only [Complex.sub_re,Complex.mul_re,Complex.re_ofNat,Complex.natCast_re,Complex.im_ofNat,Complex.natCast_im,mul_zero,sub_zero];rw [abs_of_pos (by linarith)];linarith
        _<=‖z-2*(i : ℂ)‖ := Complex.abs_re_le_norm _
    have hUV_homeo : ↥(Uk ∩ Vk) ≃ₜ UV_set :=
     { toFun:=fun z=>⟨z.1.1,z.1.2.1,z.2.2,z.2.1⟩
       invFun:=fun z=>⟨⟨z.1,hUV_eq z.1 z.2⟩,z.2.2.2,z.2.2.1⟩
       left_inv:=fun z=>rfl
       right_inv:=fun z=>rfl
       continuous_toFun:=by fun_prop
       continuous_invFun:=by fun_prop }
    haveI : SimplyConnectedSpace UV_set :=
     zjb hUV_conv ⟨xk_c,hxk_mem.1,by simp [xk_c];norm_num,by simp [xk_c];norm_num⟩
    haveI : SimplyConnectedSpace ↥(Uk ∩ Vk) :=
     hUV_homeo.toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance
    let clamp (z : ℂ) : ℂ:=((min z.re (2*(k:ℝ)-19/20):ℝ) : ℂ)+z.im*Complex.I;have hclamp_mem_Xk : ∀ z ∈ dH (k+1) R' r',clamp z ∈ Xk:=by
     intro z hz;have hpos_cut : (0:ℝ) < 2*(k:ℝ)-19/20:=by
      have : (1:ℝ)<=k:=by exact_mod_cast hk1
      linarith
     have hre_abs : |(clamp z).re| <= |z.re| := by
      simp only [clamp,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,mul_zero,Complex.ofReal_im,Complex.I_im,mul_one,sub_zero,add_zero];by_cases hle : z.re<=2*(k:ℝ)-19/20
      · rw [min_eq_left hle]
      · rw [min_eq_right (not_le.mp hle).le,abs_of_pos hpos_cut]
        exact (not_le.mp hle).le.trans (le_abs_self _)
     have him_eq : (clamp z).im=z.im:=by simp [clamp]
     refine ⟨?_,fun i => ?_⟩
     · rw [← sq_le_sq₀ (norm_nonneg _) (by linarith [hz.1]),<- Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
       have hz_sq : z.re*z.re+z.im*z.im<=R'*R':=by
        have h:=pow_le_pow_left₀ (norm_nonneg z) hz.1 2
        rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at h;nlinarith
       have h1 : (clamp z).re*(clamp z).re<=z.re*z.re:=by nlinarith [sq_le_sq.mpr hre_abs]
       rw [him_eq];linarith
     · by_cases hle : z.re<=2*(k:ℝ)-19/20
       · have heq : clamp z=z:=Complex.ext (by simp [clamp,min_eq_left hle]) (by simp [clamp])
         rw [heq];exact hz.2 i.castSucc
       · have hi_le : (i:ℝ)+1<=k:=by exact_mod_cast i.isLt
         have hre_gt : 2*(k:ℝ)-19/20-2*(i:ℝ) >= 21/20:=by linarith
         calc r'<=4/5:=hr2
          _<=21/20:=by norm_num
          _ <= |(clamp z-2*(i.castSucc : ℂ)).re| := by
           simp only [clamp,Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,mul_zero,Complex.ofReal_im,Complex.I_im,mul_one,sub_zero,
            add_zero,Fin.val_castSucc,Complex.natCast_re,Complex.re_ofNat,
            Complex.natCast_im,min_eq_right (not_le.mp hle).le]
           exact hre_gt.trans (le_abs_self _)
          _<=‖clamp z-2*(i.castSucc : ℂ)‖ := Complex.abs_re_le_norm _
    have hclamp_mem_Uk : ∀ z ∈ Xk,clamp z ∈ dH (k+1) R' r' /\ (clamp z).re < 2*(k:ℝ)-9/10:=by
     intro z hz;have hpos_cut : (0:ℝ) < 2*(k:ℝ)-19/20:=by
      have : (1:ℝ)<=k:=by exact_mod_cast hk1
      linarith
     have hre_le : (clamp z).re<=2*(k:ℝ)-19/20:=by simp [clamp,min_le_right]
     have hre_abs : |(clamp z).re| <= |z.re| := by
      simp only [clamp,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,mul_zero,Complex.ofReal_im,Complex.I_im,mul_one,sub_zero,add_zero];by_cases hle : z.re<=2*(k:ℝ)-19/20
      · rw [min_eq_left hle]
      · rw [min_eq_right (not_le.mp hle).le,abs_of_pos hpos_cut]
        exact (not_le.mp hle).le.trans (le_abs_self _)
     have him_eq : (clamp z).im=z.im:=by simp [clamp]
     refine ⟨⟨?_,fun i => ?_⟩,by linarith⟩
     · rw [← sq_le_sq₀ (norm_nonneg _) (by linarith [hz.1]),<- Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
       have hz_sq : z.re*z.re+z.im*z.im<=R'*R':=by
        have h:=pow_le_pow_left₀ (norm_nonneg z) hz.1 2
        rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at h;nlinarith
       have h1 : (clamp z).re*(clamp z).re<=z.re*z.re:=by nlinarith [sq_le_sq.mpr hre_abs]
       rw [him_eq];linarith
     · refine Fin.lastCases ?_ (fun j => ?_) i
       · have hre_gt : 2*(k:ℝ)-(clamp z).re >= 19/20:=by linarith
         calc r'<=4/5:=hr2
          _<=19/20:=by norm_num
          _ <= |(clamp z-2*((Fin.last k : Fin (k+1)) : ℂ)).re| := by
           simp only [Fin.val_last,Complex.sub_re,Complex.mul_re,Complex.re_ofNat,Complex.natCast_re,Complex.im_ofNat,Complex.natCast_im,mul_zero,sub_zero];rw [abs_of_neg (by linarith)];linarith
          _<=‖clamp z-2*((Fin.last k : Fin (k+1)) : ℂ)‖ := Complex.abs_re_le_norm _
       · by_cases hle : z.re<=2*(k:ℝ)-19/20
         · have heq : clamp z=z:=Complex.ext (by simp [clamp,min_eq_left hle]) (by simp [clamp])
           rw [heq];exact hz.2 j
         · have hj_le : (j:ℝ)+1<=k:=by exact_mod_cast j.isLt
           have hre_gt : 2*(k:ℝ)-19/20-2*(j:ℝ) >= 21/20:=by linarith
           calc r'<=4/5:=hr2
            _<=21/20:=by norm_num
            _ <= |(clamp z-2*(j.castSucc : ℂ)).re| := by
             simp only [clamp,Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,mul_zero,Complex.ofReal_im,Complex.I_im,mul_one,sub_zero,
              add_zero,Fin.val_castSucc,Complex.natCast_re,Complex.re_ofNat,
              Complex.natCast_im,min_eq_right (not_le.mp hle).le]
             exact hre_gt.trans (le_abs_self _)
            _<=‖clamp z-2*(j.castSucc : ℂ)‖ := Complex.abs_re_le_norm _
    have hseg_Xk : ∀ (z : ℂ) (t : I),z ∈ Xk -> ((1-(t:ℝ)) • z+(t:ℝ) • clamp z) ∈ Xk:=by
     intro z t hz;by_cases hle : z.re<=2*(k:ℝ)-19/20
     · have heq : clamp z=z:=Complex.ext (by simp [clamp,min_eq_left hle]) (by simp [clamp])
       rw [heq,<- add_smul,sub_add_cancel,one_smul];exact hz
     · have hz_gt : 2*(k:ℝ)-19/20 < z.re:=not_le.mp hle
       have h_in:=(hclamp_mem_Uk z hz).1;have hre_ge : ((1-(t:ℝ)) • z+(t:ℝ) • clamp z).re >= 2*(k:ℝ)-19/20:=by
        have e : ((1-(t:ℝ)) • z+(t:ℝ) • clamp z).re=(1-(t:ℝ))*z.re+(t:ℝ)*(2*(k:ℝ)-19/20):=by simp [clamp,min_eq_right hz_gt.le]
        rw [ge_iff_le,e];nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr hz_gt.le)]
       refine ⟨?_,fun j => ?_⟩
       · calc ‖(1-(t:ℝ)) • z+(t:ℝ) • clamp z‖
          <= (1-(t:ℝ))*‖z‖ + (t:ℝ)*‖clamp z‖ := (norm_add_le _ _).trans_eq (by rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),Real.norm_of_nonneg t.2.1])
          _<=(1-(t:ℝ))*R'+(t:ℝ)*R':=by exact add_le_add (mul_le_mul_of_nonneg_left hz.1 (sub_nonneg.mpr t.2.2)) (mul_le_mul_of_nonneg_left h_in.1 t.2.1)
          _=R':=by ring
       · have hj_le : (j:ℝ)+1<=k:=by exact_mod_cast j.isLt
         have hre_gt : ((1-(t:ℝ)) • z+(t:ℝ) • clamp z).re-2*(j:ℝ) >= 21/20:=by linarith
         calc r'<=4/5:=hr2
          _<=21/20:=by norm_num
          _ <= |(((1-(t:ℝ)) • z+(t:ℝ) • clamp z)-2*(j : ℂ)).re| := by
           simp only [Complex.sub_re,Complex.mul_re,Complex.re_ofNat,Complex.natCast_re,Complex.im_ofNat,Complex.natCast_im,mul_zero,sub_zero];exact hre_gt.trans (le_abs_self _)
          _<=‖((1-(t:ℝ)) • z+(t:ℝ) • clamp z)-2*(j : ℂ)‖ := Complex.abs_re_le_norm _
    have hreU : ∀ (t : I) (z : ℂ),z.re < 2*(k:ℝ)-9/10 → ((1-(t:ℝ)) • z+(t:ℝ) • clamp z).re < 2*(k:ℝ)-9/10:=by
     intro t z hz_lt
     have hc_le : (clamp z).re<=2*(k:ℝ)-19/20:=by simp [clamp,min_le_right]
     have e : ((1-(t:ℝ)) • z+(t:ℝ) • clamp z).re=(1-(t:ℝ))*z.re+(t:ℝ)*(clamp z).re:=by simp
     rw [e];rcases eq_or_lt_of_le t.2.1 with h | h
     · rw [← h];linarith
     · nlinarith [mul_pos h (by linarith : 0 < 2*(k:ℝ)-9/10-(clamp z).re),mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr hz_lt.le)]
    let fU : C(Uk,Xk):=⟨fun z=>⟨clamp z.1.1,hclamp_mem_Xk z.1.1 z.1.2⟩,Continuous.subtype_mk (by unfold clamp;fun_prop) _⟩
    let gU : C(Xk,Uk):=⟨fun z=>⟨⟨clamp z.1,(hclamp_mem_Uk z.1 z.2).1⟩,(hclamp_mem_Uk z.1 z.2).2⟩,Continuous.subtype_mk (Continuous.subtype_mk (by unfold clamp;fun_prop) _) _⟩
    let heqU : Uk ≃ₕ Xk :=
     { toFun:=fU
       invFun:=gU
       left_inv:=ContinuousMap.Homotopic.symm ⟨{
        toFun:=fun p =>
         have hzXk : p.2.1.1 ∈ Xk:=⟨p.2.1.2.1,fun j=>p.2.1.2.2 j.castSucc⟩;have hseg:=hseg_Xk p.2.1.1 p.1 hzXk;have hre_lt:=hreU p.1 p.2.1.1 p.2.2
         ⟨⟨(1-(p.1:ℝ)) • p.2.1.1+(p.1:ℝ) • clamp p.2.1.1,⟨hseg.1,Fin.lastCases (by
          have hre_gt : 2*(k:ℝ)-((1-(p.1:ℝ)) • p.2.1.1+(p.1:ℝ) • clamp p.2.1.1).re > 9/10:=by linarith
          calc r'<=4/5:=hr2
           _<=9/10:=by norm_num
           _ <= |(((1-(p.1:ℝ)) • p.2.1.1+(p.1:ℝ) • clamp p.2.1.1)-2*((Fin.last k : Fin (k+1)) : ℂ)).re| := by
            simp only [Fin.val_last,Complex.sub_re,Complex.mul_re,Complex.re_ofNat,Complex.natCast_re,Complex.im_ofNat,Complex.natCast_im,mul_zero,sub_zero];rw [abs_of_neg (by linarith)];linarith
           _<=‖_‖ := Complex.abs_re_le_norm _) (fun j=>hseg.2 j)⟩⟩,hre_lt⟩
        continuous_toFun:=by
         refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
         unfold clamp;fun_prop
        map_zero_left:=fun z=>Subtype.ext (Subtype.ext (by simp))
        map_one_left:=fun z=>Subtype.ext (Subtype.ext (by simp [gU,fU,clamp])) }⟩
       right_inv:=ContinuousMap.Homotopic.symm ⟨{
        toFun:=fun p=>⟨(1-(p.1:ℝ)) • p.2.1+(p.1:ℝ) • clamp p.2.1,hseg_Xk p.2.1 p.1 p.2.2⟩
        continuous_toFun:=by
         refine Continuous.subtype_mk ?_ _
         unfold clamp;fun_prop
        map_zero_left:=fun z=>Subtype.ext (by simp)
        map_one_left:=fun z=>Subtype.ext (by simp [fU,gU,clamp]) }⟩ }
    let fV : C(Vk,Cnz):=⟨fun z=>⟨z.1.1-2*(k : ℂ),by
     intro h0;have hz:=z.1.2.2 (Fin.last k);simp only [Fin.val_last,h0,norm_zero] at hz;linarith⟩,by fun_prop⟩
    let gV : C(Cnz,Vk):=⟨fun w =>
     let z:=2*(k : ℂ)+rRet 0 w.1;⟨⟨z,⟨by
      have hnorm1 : ‖rRet 0 w.1‖ = 1:=by simpa using zpb w.2
      calc ‖z‖ <= ‖2*(k : ℂ)‖ + ‖rRet 0 w.1‖ := norm_add_le _ _
       _=2*k+1:=by simp [Complex.norm_natCast,hnorm1]
       _<=R':=by push_cast at hR;linarith,
      Fin.lastCases (by
       have hnorm1 : ‖rRet 0 w.1‖ = 1:=by simpa using zpb w.2
       simp [z,hnorm1];linarith) (fun j=>by
       have hnorm1 : ‖rRet 0 w.1‖ = 1:=by simpa using zpb w.2
       have hre_ge : (rRet 0 w.1).re >= -1:=by
        have:=neg_le_of_abs_le (Complex.abs_re_le_norm (rRet 0 w.1) |>.trans_eq hnorm1);exact this
       have hj_le : (j:ℝ)+1<=k:=by exact_mod_cast j.isLt
       have hre_gt : z.re-2*(j:ℝ) >= 1:=by
        simp only [z,Complex.add_re,Complex.mul_re,Complex.re_ofNat,Complex.natCast_re,Complex.im_ofNat,Complex.natCast_im,mul_zero,sub_zero];linarith
       calc r'<=4/5:=hr2
        _<=1:=by norm_num
        _ <= |(z-2*(j.castSucc : ℂ)).re| := by
         simp only [Complex.sub_re,Complex.mul_re,Complex.re_ofNat,Complex.natCast_re,Complex.im_ofNat,Complex.natCast_im,mul_zero,sub_zero,Fin.val_castSucc];exact hre_gt.trans (le_abs_self _)
        _<=‖z-2*(j.castSucc : ℂ)‖ := Complex.abs_re_le_norm _)⟩⟩,by
      have hnorm1 : ‖rRet 0 w.1‖ = 1:=by simpa using zpb w.2
      have hre_ge : (rRet 0 w.1).re >= -1 :=
       neg_le_of_abs_le (Complex.abs_re_le_norm (rRet 0 w.1) |>.trans_eq hnorm1)
      simp only [Vk,mem_setOf_eq,z,Complex.add_re,Complex.mul_re,Complex.re_ofNat,Complex.natCast_re,Complex.im_ofNat,Complex.natCast_im,mul_zero,sub_zero];linarith⟩,by
     refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
     exact continuous_const.add (zld csv (fun w=>w.2))⟩
    let heqV : Vk ≃ₕ Cnz :=
     { toFun:=fV
       invFun:=gV
       left_inv:=ContinuousMap.Homotopic.symm ⟨{
        toFun:=fun p =>
         let z0:=p.2.1.1;let z1:=(gV (fV p.2)).1.1;let zt:=(1-(p.1:ℝ)) • z0+(p.1:ℝ) • z1;have hz0_ne : z0-2*(k : ℂ) ≠ 0:=(fV p.2).2
         have hz_seg : zt-2*(k : ℂ)=((1-(p.1:ℝ))+(p.1:ℝ)*‖z0-2*(k : ℂ)‖⁻¹) • (z0-2*(k : ℂ)):=by
          change (1-(p.1:ℝ)) • z0+(p.1:ℝ) • (2*(k : ℂ)+rRet 0 (z0-2*(k : ℂ)))-2*(k : ℂ)=_
          simp only [rRet,sub_zero,zero_add];module
         have hscal : 0 < (1-(p.1:ℝ))+(p.1:ℝ)*‖z0-2*(k : ℂ)‖⁻¹:=by
          have hzn : 0 < ‖z0-2*(k : ℂ)‖ := norm_pos_iff.mpr hz0_ne;by_cases hp1 : (p.1:ℝ)=1
          · rw [hp1];simp [inv_pos.mpr hzn]
          · have : 0 < 1-(p.1:ℝ):=sub_pos.mpr (lt_of_le_of_ne p.1.2.2 hp1)
            exact add_pos_of_pos_of_nonneg this (mul_nonneg p.1.2.1 (inv_pos.mpr hzn).le)
         have hre_gt : zt.re > 2*(k:ℝ)-11/10:=by
          have h0 : z0.re > 2*(k:ℝ)-11/10:=p.2.2;have h1 : z1.re > 2*(k:ℝ)-11/10:=(gV (fV p.2)).2;simp only [zt,Complex.add_re,Complex.real_smul,Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
          exact (convex_Ioi (2*(k:ℝ)-11/10)) h0 h1 (sub_nonneg.mpr p.1.2.2) p.1.2.1 (by ring)
         ⟨⟨zt,⟨by
          calc ‖zt‖ <= (1-(p.1:ℝ))*‖z0‖ + (p.1:ℝ)*‖z1‖ := (norm_add_le ((1-(p.1:ℝ)) • z0) ((p.1:ℝ) • z1)).trans_eq (by rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr p.1.2.2),Real.norm_of_nonneg p.1.2.1])
           _<=(1-(p.1:ℝ))*R'+(p.1:ℝ)*R':=by exact add_le_add (mul_le_mul_of_nonneg_left p.2.1.2.1 (sub_nonneg.mpr p.1.2.2)) (mul_le_mul_of_nonneg_left (gV (fV p.2)).1.2.1 p.1.2.1)
           _=R':=by ring,
          Fin.lastCases (by
           rw [Fin.val_last,hz_seg,Complex.real_smul,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hscal,add_mul,mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0_ne),mul_one];have hz_ge:=p.2.1.2.2 (Fin.last k);rw [Fin.val_last] at hz_ge
           nlinarith [p.1.2.1,p.1.2.2]) (fun j=>by
           have hj_le : (j:ℝ)+1<=k:=by exact_mod_cast j.isLt
           have hgt : zt.re-2*(j:ℝ) > 9/10:=by linarith
           calc r'<=4/5:=hr2
            _<=9/10:=by norm_num
            _ <= |(zt-2*(j.castSucc : ℂ)).re| := by
             simp only [Complex.sub_re,Complex.mul_re,Complex.re_ofNat,Complex.natCast_re,Complex.im_ofNat,Complex.natCast_im,mul_zero,sub_zero,Fin.val_castSucc];exact hgt.le.trans (le_abs_self _)
            _<=‖zt-2*(j.castSucc : ℂ)‖ := Complex.abs_re_le_norm _)⟩⟩,hre_gt⟩
        continuous_toFun:=by
         refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
         exact ((continuous_const.sub (csv.comp continuous_fst)).smul (csv.comp (csv.comp continuous_snd))).add ((csv.comp continuous_fst).smul (continuous_const.add (zld (f:=fun p : I × Vk=>p.2.1.1-2*(k : ℂ)) ((csv.comp (csv.comp continuous_snd)).sub continuous_const) (fun p=>(fV p.2).2))))
        map_zero_left:=fun z=>Subtype.ext (Subtype.ext (by simp))
        map_one_left:=fun z=>Subtype.ext (Subtype.ext (by simp)) }⟩
       right_inv:=⟨{
        toFun:=fun p =>
         ⟨(1-(p.1:ℝ)) • (rRet 0 p.2.1)+(p.1:ℝ) • p.2.1,by
          have hc : (1-(p.1:ℝ)) • rRet 0 p.2.1+(p.1:ℝ) • p.2.1=((1-(p.1:ℝ))*‖p.2.1‖⁻¹+(p.1:ℝ)) • p.2.1:=by
           simp only [rRet,sub_zero,zero_add];module
          rw [hc];refine smul_ne_zero ?_ p.2.2
          have hzn : 0 < ‖p.2.1‖⁻¹:=inv_pos.mpr (norm_pos_iff.mpr p.2.2);by_cases hp0 : (p.1:ℝ)=0
          · rw [hp0];simp [hzn.ne']
          · have : 0 < (p.1:ℝ):=lt_of_le_of_ne p.1.2.1 (Ne.symm hp0)
            exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr p.1.2.2) hzn.le) this).ne'⟩
        continuous_toFun:=by
         refine Continuous.subtype_mk ?_ _
         exact ((continuous_const.sub (csv.comp continuous_fst)).smul (zld (f:=fun p : I × Cnz=>p.2.1) (csv.comp continuous_snd) (fun p=>p.2.2))).add ((csv.comp continuous_fst).smul (csv.comp continuous_snd))
        map_zero_left:=fun w=>Subtype.ext (by simp [fV,gV])
        map_one_left:=fun w=>Subtype.ext (by simp) }⟩ }
    have hUk_pc : IsPathConnected Uk:=by
     haveI : PathConnectedSpace Xk:=hXk_pc
     haveI : PathConnectedSpace Uk:=zf heqU
     exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
    have hVk_pc : IsPathConnected Vk:=by
     haveI : PathConnectedSpace Vk:=zf heqV
     exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
    have hUV_sc : SimplyConnectedSpace ↥(Uk ∩ Vk):=inferInstance;have hXk1_pc : PathConnectedSpace Xk1 :=
     ⟨⟨xk⟩,fun y z=>by
      have hjoin : ∀ w : Xk1,Joined xk w:=fun w=>by
       have hw : w ∈ Uk ∪ Vk:=hUV_cov.symm ▸ trivial;rcases hw with hwU | hwV
       · haveI : PathConnectedSpace Uk:=isPathConnected_iff_pathConnectedSpace.mp hUk_pc
         obtain ⟨p⟩:=PathConnectedSpace.joined (⟨xk,hxk_Uk⟩ : Uk) ⟨w,hwU⟩;exact ⟨p.map csv⟩
       · haveI : PathConnectedSpace Vk:=isPathConnected_iff_pathConnectedSpace.mp hVk_pc
         obtain ⟨p⟩:=PathConnectedSpace.joined (⟨xk,hxk_Vk⟩ : Vk) ⟨w,hwV⟩;exact ⟨p.map csv⟩
      exact (hjoin y).symm.trans (hjoin z)⟩
    let e_vk:=vkCop hUk_open hVk_open hUV_cov xk hxk_Uk hxk_Vk hUk_pc hVk_pc hUV_sc;have hbase_mem : ∀ s : I,(((s:ℝ)*(2*(k:ℝ)-1):ℝ) : ℂ)+(5/4:ℝ)*Complex.I ∈
     dH (k+1) R' r':=by
     intro s;refine ⟨?_,fun j => ?_⟩
     · calc ‖(((s:ℝ)*(2*(k:ℝ)-1):ℝ) : ℂ)+(5/4:ℝ)*Complex.I‖
        <= ‖(((s:ℝ)*(2*(k:ℝ)-1):ℝ) : ℂ)‖ + ‖((5/4:ℝ) : ℂ)*Complex.I‖ := norm_add_le _ _
        _<=(2*(k:ℝ)-1)+5/4:=by
         simp only [Complex.norm_real,Real.norm_eq_abs,Complex.norm_mul,Complex.norm_I,mul_one];have h1 : 0<=(s:ℝ)*(2*(k:ℝ)-1) :=
          mul_nonneg s.2.1 (by have : (1:ℝ)<=k:=Nat.one_le_cast.mpr hk1;linarith)
         have h2 : (s:ℝ)*(2*(k:ℝ)-1)<=2*(k:ℝ)-1 :=
          mul_le_of_le_one_left (by have : (1:ℝ)<=k:=Nat.one_le_cast.mpr hk1;linarith) s.2.2
         rw [abs_of_nonneg h1,abs_of_nonneg (by norm_num)];linarith
        _<=2*((k+1 : ℕ):ℝ)+2:=by push_cast;linarith
        _<=R':=hR
     · have him : ((((s:ℝ)*(2*(k:ℝ)-1):ℝ) : ℂ)+(5/4:ℝ)*Complex.I -
        2*(j : ℂ)).im=5/4:=by simp
       calc r'<=4/5:=hr2
        _<=5/4:=by norm_num
        _ = |(_ : ℂ).im| := by rw [him];norm_num
        _<=‖_‖ := Complex.abs_im_le_norm _
    let basePath : Path ⟨baseD,bDmD hR hr2⟩ xk :=
     { toFun:=fun s=>⟨_,hbase_mem s⟩
       continuous_toFun:=by fun_prop
       source':=Subtype.ext (by simp [baseD])
       target':=Subtype.ext (by simp [xk,xk_c]) }
    let basePathU : Path (⟨⟨baseD,bDmD hR hr2⟩,by simp [Uk,baseD];have : (1:ℝ)<=k:=Nat.one_le_cast.mpr hk1;linarith⟩ : Uk)
     ⟨xk,hxk_Uk⟩ :=
     lpS basePath (by
      rintro _ ⟨s,rfl⟩;simp only [Uk,mem_setOf_eq,basePath,Path.coe_mk_mk,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,mul_zero,Complex.ofReal_im,Complex.I_im,mul_one,sub_zero,add_zero]
      have h1 : (s:ℝ)*(2*(k:ℝ)-1)<=2*(k:ℝ)-1 :=
       mul_le_of_le_one_left (by have : (1:ℝ)<=k:=Nat.one_le_cast.mpr hk1;linarith) s.2.2
      linarith)
    have hfU_base : fU ⟨⟨baseD,bDmD hR hr2⟩,by simp [Uk,baseD];have : (1:ℝ)<=k:=Nat.one_le_cast.mpr hk1;linarith⟩=⟨baseD,bDmD hRk hr2⟩:=by
     apply Subtype.ext
     simp only [fU,clamp,baseD];apply Complex.ext
     · simp [min_eq_left (by have : (1:ℝ)<=k:=Nat.one_le_cast.mpr hk1;linarith : (0:ℝ)<=2*k-19/20)]
     · simp
    let basePathX : Path ⟨baseD,bDmD hRk hr2⟩ (fU ⟨xk,hxk_Uk⟩) :=
     (basePathU.map fU.continuous).cast hfU_base.symm rfl
    let φU : FundamentalGroup Uk ⟨xk,hxk_Uk⟩ ≃* FreeGroup (Fin k) :=
     (zb heqU ⟨xk,hxk_Uk⟩).trans
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath basePathX.symm).trans φk)
    let xV_c : ℂ:=((2*(k:ℝ):ℝ) : ℂ)+(5/4:ℝ)*Complex.I;have hxV_mem : xV_c ∈ dH (k+1) R' r':=by
     refine ⟨?_,fun j => ?_⟩
     · calc ‖xV_c‖ <= ‖((2*(k:ℝ):ℝ) : ℂ)‖ + ‖((5/4:ℝ) : ℂ)*Complex.I‖ := norm_add_le _ _
        _<=2*(k:ℝ)+5/4:=by simp [Complex.norm_real,Complex.norm_mul,Complex.norm_I]
        _<=2*((k+1 : ℕ):ℝ)+2:=by push_cast;linarith
        _<=R':=hR
     · have him : (xV_c-2*(j : ℂ)).im=5/4:=by simp [xV_c]
       calc r'<=4/5:=hr2
        _<=5/4:=by norm_num
        _ = |(_ : ℂ).im| := by rw [him];norm_num
        _<=‖_‖ := Complex.abs_im_le_norm _
    let xV : Vk:=⟨⟨xV_c,hxV_mem⟩,by simp [Vk,xV_c]⟩
    let segV : Path ⟨xk,hxk_Vk⟩ xV :=
     { toFun:=fun s=>⟨⟨((2*(k:ℝ)-1+(s:ℝ):ℝ) : ℂ)+(5/4:ℝ)*Complex.I,⟨by
        calc ‖(((2*(k:ℝ)-1+(s:ℝ):ℝ) : ℂ)+(5/4:ℝ)*Complex.I)‖
         <= ‖((2*(k:ℝ)-1+(s:ℝ):ℝ) : ℂ)‖ + ‖((5/4:ℝ) : ℂ)*Complex.I‖ := norm_add_le _ _
         _<=2*(k:ℝ)+5/4:=by
          simp only [Complex.norm_real,Real.norm_eq_abs,Complex.norm_mul,Complex.norm_I,mul_one];have h1 : 0<=2*(k:ℝ)-1+(s:ℝ):=by
           have : (1:ℝ)<=k:=Nat.one_le_cast.mpr hk1;linarith [s.2.1]
          rw [abs_of_nonneg h1,abs_of_nonneg (by norm_num)];linarith [s.2.2]
         _<=R':=by push_cast at hR;linarith,fun j=>by
        have him : ((((2*(k:ℝ)-1+(s:ℝ):ℝ) : ℂ)+(5/4:ℝ)*Complex.I)-2*(j : ℂ)).im=5/4:=by simp
        calc r'<=4/5:=hr2
         _<=5/4:=by norm_num
         _ = |(_ : ℂ).im| := by rw [him];norm_num
         _<=‖_‖ := Complex.abs_im_le_norm _⟩⟩,by
        simp [Vk];linarith [s.2.1]⟩
       continuous_toFun:=by fun_prop
       source':=Subtype.ext (Subtype.ext (by simp [xk,xk_c]))
       target':=Subtype.ext (Subtype.ext (by simp [xV,xV_c])) }
    let qpathV : Path (⟨1,one_ne_zero⟩ : Cnz) (fV xV) :=
     { toFun:=fun t=>⟨(1+(t:ℝ)/4:ℝ) • Complex.exp (Real.pi/2*Complex.I*t),smul_ne_zero (by have:=t.2.1;positivity) (Complex.exp_ne_zero _)⟩
       continuous_toFun:=((continuous_const.add (continuous_subtype_val.div_const 4)).smul (Complex.continuous_exp.comp (by fun_prop))).subtype_mk _
       source':=Subtype.ext (by simp)
       target':=Subtype.ext (by
        change ((1+((1 : I):ℝ)/4:ℝ) • Complex.exp (Real.pi/2*Complex.I*((1 : I):ℝ)))=xV_c-2*(k : ℂ)
        rw [Set.Icc.coe_one,Complex.ofReal_one,mul_one,Complex.exp_pi_div_two_mul_I,Complex.real_smul];simp only [xV_c];push_cast;ring) }
    let qpathV_full : Path (⟨1,one_ne_zero⟩ : Cnz) (fV ⟨xk,hxk_Vk⟩) :=
     qpathV.trans (segV.map fV.continuous).symm
    let φV : FundamentalGroup Vk ⟨xk,hxk_Vk⟩ ≃* FreeGroup (Fin 1) :=
     (zb heqV ⟨xk,hxk_Vk⟩).trans
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath qpathV_full.symm).trans zhb)
    let φ_xk : FundamentalGroup Xk1 xk ≃* FreeGroup (Fin (k+1)) :=
     e_vk.symm.trans ((MulEquiv.coprodCongr φU φV).trans (zsb k))
    let φ : FundamentalGroup Xk1 ⟨baseD,bDmD hR hr2⟩ ≃* FreeGroup (Fin (k+1)) :=
     (FundamentalGroup.fundamentalGroupMulEquivOfPath basePath).trans φ_xk
    refine ⟨hXk1_pc,⟨φ,fun i => ?_⟩⟩
    let iU : C(Uk,Xk1):=⟨Subtype.val,csv⟩;let iV : C(Vk,Xk1):=⟨Subtype.val,csv⟩;refine Fin.lastCases ?_ (fun j => ?_) i
    ·
     have hxV_re : ∀ t : I,2*(k:ℝ)-11/10 < (2*(k : ℂ)+lLC 0 true t).re:=by
      intro t;have hre:=(zwb t).2;simp only [lLC,Complex.add_re,Complex.mul_re,Complex.re_ofNat,Complex.natCast_re,Complex.im_ofNat,Complex.natCast_im,mul_zero,sub_zero];linarith
     let loopVk : Path xV xV :=
      { toFun:=fun t=>⟨⟨2*(k : ℂ)+lLC 0 true t,by
         have h0:=lCmD (n:=1) (R':=4) (r':=r')
          (by norm_num) hr2 (i:=0) (by norm_num) true t
         refine ⟨?_,Fin.lastCases (by simpa using h0.2 0) (fun j=>by
          have hj_le : (j:ℝ)+1<=k:=by exact_mod_cast j.isLt
          have hc : (lLC 0 true t).re >= -1:=(zwb t).2;have hre_gt : (2*(k : ℂ)+lLC 0 true t).re-2*(j:ℝ) >= 1:=by
           simp only [Complex.add_re,Complex.mul_re,Complex.re_ofNat,Complex.natCast_re,Complex.im_ofNat,Complex.natCast_im,mul_zero,sub_zero];linarith
          calc r'<=4/5:=hr2
           _<=1:=by norm_num
           _ <= |(2*(k : ℂ)+lLC 0 true t-2*(j.castSucc : ℂ)).re| := by
            simp only [Complex.sub_re,Complex.mul_re,Complex.re_ofNat,Complex.natCast_re,Complex.im_ofNat,Complex.natCast_im,mul_zero,sub_zero,Fin.val_castSucc];exact hre_gt.trans (le_abs_self _)
           _<=‖2*(k : ℂ)+lLC 0 true t-2*(j.castSucc : ℂ)‖ :=
            Complex.abs_re_le_norm _)⟩
         calc ‖2*(k : ℂ)+lLC 0 true t‖
          <= ‖2*(k : ℂ)‖ + ‖lLC 0 true t‖ := norm_add_le _ _
          _<=2*k+5/4:=by
           have hbd:=(zwb t).1;simp only [Complex.norm_mul,Complex.norm_ofNat,Complex.norm_natCast];exact add_le_add le_rfl hbd
          _<=2*((k+1 : ℕ):ℝ)+2:=by push_cast;linarith
          _<=R':=hR⟩,hxV_re t⟩
        continuous_toFun:=by
         refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
         exact continuous_const.add (lCc 0 true)
        source':=Subtype.ext (Subtype.ext (by
         change 2*(k : ℂ)+lLR 0 true ((0 : I):ℝ)=xV_c;rw [lR0 (by rw [Set.Icc.coe_zero];norm_num : ((0 : I):ℝ)<=1/20)];simp only [xV_c,baseD];push_cast;ring))
        target':=Subtype.ext (Subtype.ext (by
         change 2*(k : ℂ)+lLR 0 true ((1 : I):ℝ)=xV_c;rw [lR1 (by rw [Set.Icc.coe_one];norm_num : (19/20:ℝ)<=((1 : I):ℝ))];simp only [xV_c,baseD];push_cast;ring)) }
     let Lpath : Path (⟨baseD,bDmD hR hr2⟩ : Xk1) ⟨baseD,bDmD hR hr2⟩ :=
      lpD hR hr2 (Fin.last k) true
     let baseToV : Path ⟨baseD,bDmD hR hr2⟩ xV.1 :=
      basePath.trans (segV.map iV.continuous)
     have hL0 : (⟨baseD,bDmD hR hr2⟩ : Xk1)=Lpath.extend 0:=(Path.extend_zero Lpath).symm
     have hL1 : (⟨baseD,bDmD hR hr2⟩ : Xk1)=Lpath.extend 1:=(Path.extend_one Lpath).symm
     have hL_pt15 : Lpath.extend (1/5)=xV.1:=by
      apply Subtype.ext
      rw [Path.extend_apply Lpath (by norm_num : (1/5:ℝ) ∈ Icc (0:ℝ) 1)];change lLR k true (1/5)=xV_c
      unfold lLR;rw [if_pos le_rfl,tp1 (by norm_num)];simp only [xV_c,mul_one]
     have hL_pt45 : Lpath.extend (4/5)=xV.1:=by
      apply Subtype.ext
      rw [Path.extend_apply Lpath (by norm_num : (4/5:ℝ) ∈ Icc (0:ℝ) 1)];change lLR k true (4/5)=xV_c;unfold lLR;have h1 : ¬ ((4/5:ℝ)<=1/5):=by norm_num
      have h2 : ¬ ((4/5:ℝ)<=2/5):=by norm_num
      have h3 : ¬ ((4/5:ℝ)<=3/5):=by norm_num
      have h4 : (4/5:ℝ)<=4/5:=le_rfl;simp only [h1,h2,h3,h4,↓reduceIte];have htp : za (5*(4/5:ℝ)-3)=1:=tp1 (by norm_num);rw [htp];simp only [xV_c];push_cast;ring
     let horizS : Set ℂ:={ z : ℂ | 0<=z.re /\ z.re<=2*(k:ℝ) /\ z.im=5/4 };have hhoriz_conv : Convex ℝ horizS:=by
      intro x hx y hy a b ha hb hab;simp only [horizS,mem_setOf_eq,Complex.add_re,Complex.real_smul,Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.add_im,Complex.mul_im,add_zero] at hx hy ⊢
      refine ⟨by nlinarith [hx.1,hy.1],by nlinarith [hx.2.1,hy.2.1],by rw [hx.2.2,hy.2.2];nlinarith⟩
     have hhoriz_mem : ∀ z ∈ horizS,z ∈ Xk1:=by
      intro z hz;refine ⟨?_,fun j => ?_⟩
      · have hz_split : z=(z.re : ℂ)+(z.im : ℂ)*Complex.I:=(Complex.re_add_im z).symm
        calc ‖z‖ <= ‖(z.re : ℂ)‖ + ‖(z.im : ℂ)*Complex.I‖ := by
              conv_lhs=>rw [hz_split]
              exact norm_add_le _ _
         _<=2*(k:ℝ)+5/4:=by
          simp only [Complex.norm_real,Real.norm_eq_abs,Complex.norm_mul,Complex.norm_I,mul_one,abs_of_nonneg hz.1,hz.2.2];linarith [hz.2.1,show |(5/4:ℝ)| = 5/4 by norm_num]
         _<=2*((k+1 : ℕ):ℝ)+2:=by push_cast;linarith
         _<=R':=hR
      · have him : (z-2*(j : ℂ)).im=5/4:=by simp [hz.2.2]
        calc r'<=4/5:=hr2
         _<=5/4:=by norm_num
         _ = |(_ : ℂ).im| := by rw [him];norm_num
         _<=‖_‖ := Complex.abs_im_le_norm _
     have hhm : ∀ x : ℝ,0<=x → x<=2*(k:ℝ) → (x : ℂ)+((5/4:ℝ) : ℂ)*Complex.I ∈ horizS:=fun x h0 h1=>⟨by simpa using h0,by simpa using h1,by simp⟩
     have hk1' : (1:ℝ)<=k:=Nat.one_le_cast.mpr hk1
     have hbase_sub : ∀ t : I,(baseToV t).1 ∈ horizS:=by
      intro t;simp only [baseToV,Path.trans_apply];split_ifs with ht
      · exact hhm ((2*(t:ℝ))*(2*(k:ℝ)-1)) (mul_nonneg (by linarith [t.2.1]) (by linarith)) (by nlinarith [t.2.1])
      · exact hhm (2*(k:ℝ)-1+(2*(t:ℝ)-1)) (by linarith [not_le.mp ht]) (by linarith [t.2.2])
     have hL_pre : Path.Homotopic
      ((Lpath.truncateOfLE (by norm_num : (0:ℝ)<=1/5)).cast hL0 hL_pt15.symm) baseToV:=by
      refine hconvIn hhoriz_conv hhoriz_mem _ _ (fun t => ?_) hbase_sub
      have hm2 : min (max (t:ℝ) 0) (1/5)<=1/5:=min_le_right _ _
      have hm01 : min (max (t:ℝ) 0) (1/5) ∈ Icc (0:ℝ) 1:=⟨le_min (le_max_right _ _) (by norm_num),hm2.trans (by norm_num)⟩
      have e : (Lpath.extend (min (max (t:ℝ) 0) (1/5))).1=lLR k true (min (max (t:ℝ) 0) (1/5)):=congrArg Subtype.val (Path.extend_apply Lpath hm01)
      change (Lpath.extend (min (max (t:ℝ) 0) (1/5))).1 ∈ horizS
      rw [e];unfold lLR;rw [if_pos hm2]
      exact hhm _ (mul_nonneg (by positivity) (tpnn _)) (mul_le_of_le_one_right (by positivity) (tple _))
     have hL_suf : Path.Homotopic
      ((Lpath.truncateOfLE (by norm_num : (4/5:ℝ)<=1)).cast hL_pt45.symm hL1)
      baseToV.symm:=by
      refine hconvIn hhoriz_conv hhoriz_mem _ _ (fun t => ?_) (fun t=>hbase_sub (unitInterval.symm t))
      have hm1 : 4/5<=min (max (t:ℝ) (4/5)) 1:=le_min (le_max_right _ _) (by norm_num)
      have hm01 : min (max (t:ℝ) (4/5)) 1 ∈ Icc (0:ℝ) 1:=⟨(by norm_num : (0:ℝ)<=4/5).trans hm1,min_le_right _ _⟩
      have e : (Lpath.extend (min (max (t:ℝ) (4/5)) 1)).1=lLR k true (min (max (t:ℝ) (4/5)) 1):=congrArg Subtype.val (Path.extend_apply Lpath hm01)
      change (Lpath.extend (min (max (t:ℝ) (4/5)) 1)).1 ∈ horizS
      rcases hm1.eq_or_lt with h | h
      · rw [← h,hL_pt45];exact hhm (2*(k:ℝ)) (by positivity) le_rfl
      · rw [e];unfold lLR;rw [if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),if_neg (by linarith)]
        exact hhm _ (mul_nonneg (by positivity) (sub_nonneg.mpr (tple _))) (mul_le_of_le_one_right (by positivity) (by linarith [tpnn (5*min (max (t:ℝ) (4/5)) 1-4)]))
     have hL_mid : (Lpath.truncateOfLE (by norm_num : (1/5:ℝ)<=4/5)).cast hL_pt15.symm hL_pt45.symm=loopVk.map iV.continuous:=by
      apply Path.ext;funext t;apply Subtype.ext
      have hm1 : 1/5<=min (max (t:ℝ) (1/5)) (4/5):=le_min (le_max_right _ _) (by norm_num)
      have hm2 : min (max (t:ℝ) (1/5)) (4/5)<=4/5:=min_le_right _ _
      have hm01 : min (max (t:ℝ) (1/5)) (4/5) ∈ Icc (0:ℝ) 1:=⟨(by norm_num : (0:ℝ)<=1/5).trans hm1,hm2.trans (by norm_num)⟩
      have e : (Lpath.extend (min (max (t:ℝ) (1/5)) (4/5))).1=lLR k true (min (max (t:ℝ) (1/5)) (4/5)):=congrArg Subtype.val (Path.extend_apply Lpath hm01)
      exact e.trans (lLR_mid k t)
     have hL_hom : Path.Homotopic Lpath (baseToV.trans ((loopVk.map iV.continuous).trans baseToV.symm)):=by
      have h_all:=(trunc3 Lpath (by norm_num : (0:ℝ)<=1/5) (by norm_num : (1/5:ℝ)<=4/5) (by norm_num : (4/5:ℝ)<=1) hL_pt15.symm hL_pt45.symm hL0 hL1).trans (Path.Homotopic.trans_assoc _ _ _)
      rw [hL_mid] at h_all;exact h_all.trans (Path.Homotopic.hcomp hL_pre (Path.Homotopic.hcomp (Path.Homotopic.refl _) hL_suf))
     let loop_in_Vk : Path (⟨xk,hxk_Vk⟩ : Vk) ⟨xk,hxk_Vk⟩:=(segV.trans loopVk).trans segV.symm;have hstep_base : FundamentalGroup.fundamentalGroupMulEquivOfPath basePath ⟦Lpath⟧ = FundamentalGroup.map iV ⟨xk,hxk_Vk⟩ ⟦loop_in_Vk⟧ := by
      refine (fgp basePath Lpath).trans ?_;change _=(⟦loop_in_Vk.map iV.continuous⟧ : FundamentalGroup Xk1 xk);apply Quotient.sound
      have h1:=Path.Homotopic.hcomp (Path.Homotopic.hcomp (Path.Homotopic.refl basePath.symm) hL_hom)
       (Path.Homotopic.refl basePath)
      refine h1.trans ?_
      have h2:=cancel_aux3 basePath (segV.map iV.continuous) (loopVk.map iV.continuous)
      rw [show loop_in_Vk.map iV.continuous=_ from map3 iV.continuous segV loopVk segV.symm];exact h2
     let a : FundamentalGroup Vk ⟨xk,hxk_Vk⟩ := ⟦loop_in_Vk⟧
     have hevk_step : e_vk.symm (FundamentalGroup.fundamentalGroupMulEquivOfPath basePath ⟦Lpath⟧)=Monoid.Coprod.inr a:=by
      rw [hstep_base];have h_fwd : e_vk (Monoid.Coprod.inr a)=FundamentalGroup.map iV ⟨xk,hxk_Vk⟩ a:=by
       change Monoid.Coprod.lift (FundamentalGroup.map iU ⟨xk,hxk_Uk⟩) (FundamentalGroup.map iV ⟨xk,hxk_Vk⟩) (Monoid.Coprod.inr a)=_
       exact Monoid.Coprod.lift_apply_inr _ _ _
      exact (MulEquiv.symm_apply_eq _).mpr h_fwd.symm
     have hphiV_eq : φV a=FreeGroup.of 0:=by
      have hfV_xV : fV xV=⟨baseD,ztc⟩:=by
       apply Subtype.ext;change xV_c-2*(k : ℂ)=baseD;simp only [xV_c,baseD];push_cast;ring
      have hloop_cnz : Path.Homotopic
       ((qpathV_full.trans ((loop_in_Vk.map fV.continuous))).trans qpathV_full.symm)
       ((zdb.trans zqb).trans zdb.symm):=by
       have hq_eq : qpathV.cast rfl hfV_xV.symm=zdb:=by ext t;rfl
       have hl_eq : (loopVk.map fV.continuous).cast hfV_xV.symm hfV_xV.symm=zqb:=by
        apply Path.ext;funext t;apply Subtype.ext
        change 2*(k : ℂ)+lLC 0 true t-2*(k : ℂ)=lLC 0 true t;ring
       have h2:=cancel_aux2 hfV_xV.symm qpathV (segV.map fV.continuous) (loopVk.map fV.continuous)
       rw [hq_eq,hl_eq] at h2
       rw [show loop_in_Vk.map fV.continuous=_ from map3 fV.continuous segV loopVk segV.symm];exact h2
      have h5:=fgp qpathV_full.symm (loop_in_Vk.map fV.continuous)
      rw [Path.symm_symm] at h5
      exact (congrArg zhb (h5.trans (Quotient.sound (hloop_cnz.trans zlb)))).trans zmc
     change zsb k (MulEquiv.coprodCongr φU φV (e_vk.symm (FundamentalGroup.fundamentalGroupMulEquivOfPath basePath ⟦Lpath⟧)))=FreeGroup.of (Fin.last k);rw [hevk_step]
     exact (fgcr φU φV a).trans (by rw [hphiV_eq,FreeGroup.lift_apply_of])
    ·
     have hre_bound : ∀ t : I,(lpD hR hr2 j.castSucc true t).1.re<=2*(k:ℝ)-1:=by
      intro t;have hj_le : (j:ℝ)+1<=k:=by exact_mod_cast j.isLt
      have hre_j : (lLR j.1 true t).re<=2*(j:ℝ)+1:=by
       unfold lLR;simp only [eq_self,↓reduceIte];split_ifs with c1 c2 c3 c4
       · simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,mul_zero,
          Complex.ofReal_im,Complex.I_im,mul_one,sub_zero,add_zero]
         nlinarith [tple (5*(t:ℝ))]
       · simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,mul_zero,
          Complex.ofReal_im,Complex.I_im,mul_one,sub_zero,add_zero]
         linarith
       · simp only [↓reduceIte,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
          mul_zero,Complex.ofReal_im,Complex.I_im,mul_one,sub_zero,add_zero]
         linarith [Real.neg_one_le_sin (2*Real.pi*za (5*(t:ℝ)-2))]
       · simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,mul_zero,
          Complex.ofReal_im,Complex.I_im,mul_one,sub_zero,add_zero]
         linarith
       · simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,mul_zero,
          Complex.ofReal_im,Complex.I_im,mul_one,sub_zero,add_zero]
         have h0:=tpnn (5*(t:ℝ)-4);nlinarith
      exact hre_j.trans (by linarith)
     have hUk_mem : ∀ z ∈ range (lpD hR hr2 j.castSucc true),z ∈ Uk:=by
      rintro _ ⟨t,rfl⟩;exact (hre_bound t).trans_lt (by linarith)
     let base_Uk : Uk:=⟨⟨baseD,bDmD hR hr2⟩,by simp [Uk,baseD];have : (1:ℝ)<=k:=Nat.one_le_cast.mpr hk1;linarith⟩
     let pUk : Path base_Uk base_Uk:=lpS (lpD hR hr2 j.castSucc true) hUk_mem;let loop_in_Uk : Path (⟨xk,hxk_Uk⟩ : Uk) ⟨xk,hxk_Uk⟩:=(basePathU.symm.trans pUk).trans basePathU
     let a : FundamentalGroup Uk ⟨xk,hxk_Uk⟩ := ⟦loop_in_Uk⟧
     have hevk_step : e_vk.symm (FundamentalGroup.fundamentalGroupMulEquivOfPath basePath ⟦lpD hR hr2 j.castSucc true⟧)=Monoid.Coprod.inl a:=by
      have hmap : loop_in_Uk.map iU.continuous=(basePath.symm.trans (lpD hR hr2 j.castSucc true)).trans basePath:=map3 iU.continuous basePathU.symm pUk basePathU
      have h_fwd : e_vk (Monoid.Coprod.inl a)=FundamentalGroup.fundamentalGroupMulEquivOfPath basePath ⟦lpD hR hr2 j.castSucc true⟧ := by
       change Monoid.Coprod.lift (FundamentalGroup.map iU ⟨xk,hxk_Uk⟩) (FundamentalGroup.map iV ⟨xk,hxk_Vk⟩) (Monoid.Coprod.inl a)=_
       rw [Monoid.Coprod.lift_apply_inl];change (⟦loop_in_Uk.map iU.continuous⟧ : FundamentalGroup Xk1 xk)=_;rw [hmap];exact (fgp basePath _).symm
      exact (MulEquiv.symm_apply_eq _).mpr h_fwd.symm
     have hphiU_eq : φU a=FreeGroup.of j:=by
      have hpUk_fU : (pUk.map fU.continuous).cast hfU_base.symm hfU_base.symm=lpD hRk hr2 j true:=by
       apply Path.ext;funext t;apply Subtype.ext
       have hle : (lLC j.1 true t).re<=2*(k:ℝ)-19/20:=(hre_bound t).trans (by linarith)
       change clamp (lLC j.1 true t)=lLC j.1 true t
       exact Complex.ext (by simp [clamp,min_eq_left hle]) (by simp [clamp])
      have hcancel : Path.Homotopic
       ((basePathX.symm.symm.trans (loop_in_Uk.map fU.continuous)).trans basePathX.symm)
       ((pUk.map fU.continuous).cast hfU_base.symm hfU_base.symm):=by
       rw [Path.symm_symm,show loop_in_Uk.map fU.continuous=_ from map3 fU.continuous basePathU.symm pUk basePathU]
       exact cancel_aux hfU_base.symm (basePathU.map fU.continuous) (pUk.map fU.continuous)
      have hstep : φU a=φk ⟦lpD hRk hr2 j true⟧ := by
       rw [hpUk_fU] at hcancel;exact congrArg φk ((fgp basePathX.symm (loop_in_Uk.map fU.continuous)).trans (Quotient.sound hcancel))
      rw [hstep,hφk j]
     change zsb k (MulEquiv.coprodCongr φU φV (e_vk.symm (FundamentalGroup.fundamentalGroupMulEquivOfPath basePath ⟦lpD hR hr2 j.castSucc true⟧)))=FreeGroup.of j.castSucc;rw [hevk_step]
     exact (fgcl φU φV a).trans (by rw [hphiU_eq,FreeGroup.lift_apply_of])
noncomputable def zu (p q : ℝ -> ℂ) (s:ℝ) : ℂ :=
 if s<=1/2 then p (za (2*s)) else q (za (2*s-1))
set_option maxHeartbeats 4000000 in
lemma zpd {p q : ℝ -> ℂ} {s : ℝ} (hs : s<=1/8) (hp0 : p 0=baseD) : zu p q s=baseD:=by
 have h1 : s<=1/2:=by linarith
 have h2 : 2*s<=1/4:=by linarith
 unfold zu;rw [if_pos h1,tp0 h2,hp0]
set_option maxHeartbeats 4000000 in
lemma znd {p q : ℝ -> ℂ} {s : ℝ} (hs : 7/8<=s) (hq1 : q 1=baseD) : zu p q s=baseD:=by
 have h1 : ¬ (s<=1/2):=by linarith
 have h2 : 3/4<=2*s-1:=by linarith
 unfold zu;rw [if_neg h1,tp1 h2,hq1]
set_option maxHeartbeats 4000000 in
lemma zje {p q : ℝ -> ℂ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (hp1 : p 1=baseD) (hq0 : q 0=baseD) : ContDiff ℝ ∞ (zu p q):=by
 rw [contDiff_iff_contDiffAt];intro s;let f1 : ℝ -> ℂ:=fun t=>p (za (2*t));let f2 : ℝ -> ℂ:=fun t=>q (za (2*t-1));have hf1 : ContDiff ℝ ∞ f1:=hp.comp (zgb.comp (by fun_prop))
 have hf2 : ContDiff ℝ ∞ f2:=hq.comp (zgb.comp (by fun_prop));rcases lt_trichotomy s (1/2) with hlt | rfl | hgt
 · refine hf1.contDiffAt.congr_of_eventuallyEq ?_
   filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
   unfold zu;rw [if_pos (mem_Iio.mp ht).le]
 · refine (contDiffAt_const (c:=baseD)).congr_of_eventuallyEq ?_
   filter_upwards [Ioo_mem_nhds (by norm_num : (3/8:ℝ) < 1/2) (by norm_num : (1/2:ℝ) < 5/8)]
    with t ht
   by_cases htle : t<=1/2
   · have hge : 3/4<=2*t:=by linarith [ht.1]
     unfold zu;rw [if_pos htle,tp1 hge,hp1]
   · have hle : 2*t-1<=1/4:=by linarith [ht.2]
     unfold zu;rw [if_neg htle,tp0 hle,hq0]
 · refine hf2.contDiffAt.congr_of_eventuallyEq ?_
   filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
   unfold zu;rw [if_neg (not_le.mpr (mem_Ioi.mp ht))]
noncomputable def wpR {n : ℕ} : List (Fin n × Bool) -> ℝ -> ℂ
 | []=>fun _=>baseD
 | p :: rest=>zu (wpR rest) (lLR p.1.1 p.2)
lemma zcb {n : ℕ} (L : List (Fin n × Bool)) {s : ℝ} (hs : s<=1/8) : wpR L s=baseD:=by
 induction L generalizing s with
 | nil=>rfl
 | cons p rest ih =>
  exact zpd hs (ih (by norm_num))
lemma zr {n : ℕ} (L : List (Fin n × Bool)) {s : ℝ} (hs : 7/8<=s) : wpR L s=baseD:=by
 induction L with
 | nil=>rfl
 | cons p rest _ =>
  exact znd hs (lR1 (by norm_num))
lemma znb {n : ℕ} (L : List (Fin n × Bool)) : ContDiff ℝ ∞ (wpR L):=by
 induction L with
 | nil=>exact contDiff_const
 | cons p rest ih =>
  exact zje ih (zed p.1.1 p.2)
   (zr rest (by norm_num)) (lR0 (by norm_num))
set_option maxHeartbeats 4000000 in
lemma zlc {n : ℕ} (L : List (Fin n × Bool)) (s:ℝ) : wpR L s ∈ dH n (2*(n:ℝ)+2) (4/5) /\ (wpR L s).im<=5/4:=by
 induction L generalizing s with
 | nil =>
  exact ⟨bDmD le_rfl le_rfl,by change baseD.im<=5/4;simp [baseD]⟩
 | cons p rest ih =>
  unfold wpR zu;split_ifs with hs
  · exact ih (za (2*s))
  · let u : I:=⟨za (2*s-1),tpnn _,tple _⟩
    refine ⟨lCmD le_rfl le_rfl p.1.isLt p.2 u,?_⟩
    change (lLR p.1.1 p.2 u.1).im<=5/4
    have key : ∀ a b : ℝ,((a : ℂ)+(b : ℂ)*Complex.I).im=b:=fun a b=>by simp
    unfold lLR;split_ifs with h1 h2 h3 h4 <;> rw [key]
    · linarith [tpnn (5*(u:ℝ)-1)]
    all_goals first | linarith [Real.cos_le_one (2*Real.pi*za (5*(u:ℝ)-2))] | linarith [tple (5*(u:ℝ)-3)]
noncomputable def wpD {n : ℕ} {R' r' : ℝ} (hR : 2*(n:ℝ)+2<=R') (hr2 : r'<=4/5) (L : List (Fin n × Bool)) : Path (⟨baseD,bDmD hR hr2⟩ : dH n R' r') ⟨baseD,bDmD hR hr2⟩ where
 toFun t:=⟨wpR L t,by
  have hmem:=(zlc L t).1;exact ⟨hmem.1.trans hR,fun i=>hr2.trans (hmem.2 i)⟩⟩
 continuous_toFun:=((znb L).continuous.comp csv).subtype_mk _
 source':=Subtype.ext (zcb L (by norm_num))
 target':=Subtype.ext (zr L (by norm_num))
set_option maxHeartbeats 4000000 in
lemma wordPathD_eq {n : ℕ} {R' r' : ℝ} (hR : 2*(n:ℝ)+2<=R') (hr2 : r'<=4/5) (φ : FundamentalGroup (dH n R' r') ⟨baseD,bDmD hR hr2⟩ ≃* FreeGroup (Fin n)) (hφ : ∀ i : Fin n,φ ⟦lpD hR hr2 i true⟧ = FreeGroup.of i)
 (L : List (Fin n × Bool)) :
 φ ⟦wpD hR hr2 L⟧ = FreeGroup.mk L:=by
 induction L with
 | nil =>
  have hrefl : wpD hR hr2 ([] : List (Fin n × Bool))=Path.refl _:=by ext t;rfl
  change φ ⟦wpD hR hr2 []⟧ = 1;rw [hrefl];exact map_one φ
 | cons p rest ih =>
  let x₀ : dH n R' r':=⟨baseD,bDmD hR hr2⟩;have hsplit : Path.Homotopic (wpD hR hr2 (p :: rest))
   ((wpD hR hr2 rest).trans (lpD hR hr2 p.1 p.2)):=by
   let q_tau (q : Path x₀ x₀) : Path x₀ x₀ :=
    { toFun:=fun t=>q ⟨za t,tpnn _,tple _⟩
      continuous_toFun:=q.continuous.comp
       ((zgb.continuous.comp csv).subtype_mk fun t=>⟨tpnn _,tple _⟩)
      source':=by simp [tp0 (by norm_num : (0:ℝ)<=1/4)]
      target':=by simp [tp1 (by norm_num : (3/4:ℝ)<=1)] }
   have hu : ∀ st : I × I,(1-(st.1:ℝ))*za st.2+(st.1:ℝ)*st.2 ∈ I:=fun st=>by
    constructor
    · have:=st.1.2.1;have:=st.1.2.2;have:=st.2.2.1
      have:=tpnn (st.2:ℝ);nlinarith
    · have:=st.1.2.1;have:=st.1.2.2;have:=st.2.2.2
      have:=tple (st.2:ℝ);nlinarith
   have hq_hom : ∀ q : Path x₀ x₀,Path.Homotopic (q_tau q) q:=fun q=>HS.toH {
    toFun:=fun st=>q ⟨_,hu st⟩
    continuous_toFun:=q.continuous.comp (Continuous.subtype_mk (by
     have:=zgb.continuous;fun_prop) hu)
    map_zero_left':=fun t=>by simp [q_tau]
    map_one_left':=fun t=>by simp
    source':=fun s=>by
     have hz : (1-(s:ℝ))*za 0+(s:ℝ)*0=0:=by rw [tp0 (by norm_num)];ring
     refine (congrArg q (a₂:=0) ?_).trans q.source;exact Subtype.ext hz
    target':=fun s=>by
     have ho : (1-(s:ℝ))*za 1+(s:ℝ)*1=1:=by rw [tp1 (by norm_num)];ring
     refine (congrArg q (a₂:=1) ?_).trans q.target;exact Subtype.ext ho }
   have heq_cat : wpD hR hr2 (p :: rest)=(q_tau (wpD hR hr2 rest)).trans (q_tau (lpD hR hr2 p.1 p.2)):=by
    ext t
    simp only [wpD,wpR,zu,Path.trans_apply,Path.coe_mk_mk,q_tau,lpD,lLC];split_ifs <;> rfl
   rw [heq_cat];exact Path.Homotopic.hcomp (hq_hom _) (hq_hom _)
  have hmul : @Eq (FundamentalGroup (dH n R' r') x₀) ⟦wpD hR hr2 (p :: rest)⟧ (@HMul.hMul (FundamentalGroup (dH n R' r') x₀) (FundamentalGroup (dH n R' r') x₀) (FundamentalGroup (dH n R' r') x₀) instHMul ⟦lpD hR hr2 p.1 p.2⟧ ⟦wpD hR hr2 rest⟧):=Quotient.sound hsplit
  let a : FundamentalGroup (dH n R' r') x₀ := ⟦lpD hR hr2 p.1 p.2⟧;let b : FundamentalGroup (dH n R' r') x₀ := ⟦wpD hR hr2 rest⟧
  refine (congrArg φ hmul).trans ((map_mul φ a b).trans ((congrArg (φ a * ·) ih).trans ?_))
  rcases p with ⟨i,b⟩;cases b
  · change φ ⟦lpD hR hr2 i false⟧ * FreeGroup.mk rest=(FreeGroup.of i)⁻¹*FreeGroup.mk rest
    refine congrArg (· * FreeGroup.mk rest) ?_;rw [← hφ i];refine Eq.trans ?_ (map_inv φ _)
    exact congrArg φ (Quotient.sound (zxc hR hr2 i))
  · exact (congrArg (· * FreeGroup.mk rest) (hφ i)).trans rfl
end DiskWithHoles
section SmoothHandlebody
abbrev E3 : Type:=ℝ × ℝ × ℝ
noncomputable def e4S : E4 ≃L[ℝ] E3 × ℝ where
 toFun p:=((p 0,p 1,p 2),p 3)
 invFun q:=WithLp.toLp 2 ![q.1.1,q.1.2.1,q.1.2.2,q.2]
 map_add' p q:=rfl
 map_smul' c p:=rfl
 left_inv p:=by
  ext i
  fin_cases i <;> rfl
 right_inv q:=rfl
 continuous_toFun:=by
  refine Continuous.prodMk (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)) ?_
  · exact PiLp.continuous_apply 2 (fun _ : Fin 4=>ℝ) 0
  · exact PiLp.continuous_apply 2 (fun _ : Fin 4=>ℝ) 1
  · exact PiLp.continuous_apply 2 (fun _ : Fin 4=>ℝ) 2
  · exact PiLp.continuous_apply 2 (fun _ : Fin 4=>ℝ) 3
 continuous_invFun:=by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4=>ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i <;> dsimp [Matrix.vecCons] <;> fun_prop
noncomputable def pi3L : E4 →L[ℝ] E3:=(ContinuousLinearMap.fst ℝ E3 ℝ).comp e4S.toContinuousLinearMap
noncomputable def piTL : E4 →L[ℝ] ℝ:=(ContinuousLinearMap.snd ℝ E3 ℝ).comp e4S.toContinuousLinearMap
noncomputable def zif (i : Fin 4) : E4 →L[ℝ] ℝ:=(ContinuousLinearMap.proj i).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4=>ℝ)).toContinuousLinearMap
lemma coordL_apply (i : Fin 4) (p : E4) : zif i p=p i:=rfl
lemma zeb (i : Fin 4) : ContDiff ℝ ∞ (fun p : E4=>p i):=(zif i).contDiff
lemma zie : ContDiff ℝ ∞ (pi3L : E4 -> E3):=pi3L.contDiff
noncomputable def zib (i : Fin 4) : E4:=WithLp.toLp 2 (Pi.single i (1:ℝ))
lemma zc (i j : Fin 4) : zib i j=if j=i then 1 else 0:=by simp [zib,Pi.single_apply]
lemma zjf (x : E4) : (∑ i : Fin 4,x i • zib i)=x:=by
 ext j
 simp [zib,Finset.sum_apply,Pi.single_apply]
lemma e4a (v : E3) (t:ℝ) (i : Fin 4) : (e4S.symm (v,t)) i=match i with | 0=>v.1 | 1=>v.2.1 | 2=>v.2.2 | 3=>t:=by
 fin_cases i <;> rfl
noncomputable def Rrad (n : ℕ) : ℝ:=2*(n:ℝ)+4
lemma zfc (n : ℕ) : 4<=Rrad n:=by
 unfold Rrad;have : (0:ℝ)<=n:=Nat.cast_nonneg n;linarith
noncomputable def gZero (n : ℕ) (x y:ℝ) : ℝ:=smTr ((x^2+y^2-(Rrad n^2-1))/2)+∑ i : Fin n,(1-smTr (((x-2*(i:ℝ))^2+y^2-1/4)/(1/8)))
lemma zxf (n : ℕ) : ContDiff ℝ ∞ (fun p : ℝ × ℝ=>gZero n p.1 p.2):=by
 unfold gZero;refine (stcd.comp (by fun_prop)).add ?_
 refine ContDiff.sum fun i _ => ?_
 exact contDiff_const.sub (stcd.comp (by fun_prop))
lemma zfe (n : ℕ) (x y:ℝ) : 0<=gZero n x y:=by
 unfold gZero;refine add_nonneg (stnn _) ?_
 exact Finset.sum_nonneg fun i _=>sub_nonneg.mpr (stle _)
def UCore (n : ℕ) : Set (ℝ × ℝ) :=
 { p | p.1^2+p.2^2<=Rrad n^2-1 ∧ ∀ i : Fin n,3/8<=(p.1-2*(i:ℝ))^2+p.2^2 }
def UCI (n : ℕ) : Set (ℝ × ℝ) :=
 { p | p.1^2+p.2^2 < Rrad n^2-1 ∧ ∀ i : Fin n,3/8 < (p.1-2*(i:ℝ))^2+p.2^2 }
lemma zqf (n : ℕ) : IsOpen (UCI n):=by
 unfold UCI;have h1 : IsOpen { p : ℝ × ℝ | p.1^2+p.2^2 < Rrad n^2-1 } :=
  isOpen_lt (by fun_prop) continuous_const
 have h2 : IsOpen { p : ℝ × ℝ | ∀ i : Fin n,3/8 < (p.1-2*(i:ℝ))^2+p.2^2 }:=by
  rw [show { p : ℝ × ℝ | ∀ i : Fin n,3/8 < (p.1-2*(i:ℝ))^2+p.2^2 } = ⋂ i : Fin n,{ p : ℝ × ℝ | 3/8 < (p.1-2*(i:ℝ))^2+p.2^2 } by ext;simp]
  exact isOpen_iInter_of_finite fun i=>isOpen_lt continuous_const (by fun_prop)
 exact h1.inter h2
lemma zjc {n : ℕ} {x y : ℝ} (h : (x,y) ∈ UCore n) : gZero n x y=0:=by
 unfold gZero;have h1 : (x^2+y^2-(Rrad n^2-1))/2<=0:=by linarith [h.1]
 rw [st0 h1,zero_add];refine Finset.sum_eq_zero fun i _ => ?_
 have h2 : 1<=((x-2*(i:ℝ))^2+y^2-1/4)/(1/8):=by linarith [h.2 i]
 rw [st1 h2,sub_self]
lemma zp (n : ℕ) : UCI n ⊆ UCore n:=fun _ h=>⟨h.1.le,fun i=>(h.2 i).le⟩
lemma nsq (z : ℂ) : ‖z‖ ^ 2=z.re^2+z.im^2:=by rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply];ring
lemma nsq2 (z : ℂ) (i : ℕ) : ‖z-2*(i : ℂ)‖ ^ 2=(z.re-2*(i:ℝ))^2+z.im^2:=by rw [nsq];simp
set_option maxHeartbeats 4000000 in
lemma zub (n : ℕ) {z : ℂ} (hz : z ∈ dH n (2*(n:ℝ)+3) (7/10)) : (z.re,z.im) ∈ UCI n:=by
 constructor
 · have hz_sq : z.re^2+z.im^2<=(2*(n:ℝ)+3)^2:=by
    have hsq:=pow_le_pow_left₀ (norm_nonneg z) hz.1 2;rwa [nsq] at hsq
   have hn0 : (0:ℝ)<=n:=Nat.cast_nonneg n;have hlt : (2*(n:ℝ)+3)^2 < Rrad n^2-1:=by unfold Rrad;nlinarith
   exact hz_sq.trans_lt hlt
 · intro i
   have hsq:=pow_le_pow_left₀ (by norm_num : (0:ℝ)<=7/10) (hz.2 i) 2;have hdist : (z.re-2*(i:ℝ))^2+z.im^2 >= (7/10)^2:=by rw [nsq] at hsq;simpa using hsq
   linarith
set_option maxHeartbeats 4000000 in
lemma zyb {n : ℕ} {x y : ℝ} (hg : gZero n x y < 1) : ((x : ℂ)+(y : ℂ)*Complex.I) ∈ dH n (Rrad n+1) (1/2):=by
 have hterm1_nonneg : 0<=smTr ((x^2+y^2-(Rrad n^2-1))/2) :=
  stnn _
 have hsum_nonneg : ∀ i : Fin n,0<=1-smTr (((x-2*(i:ℝ))^2+y^2-1/4)/(1/8)) :=
  fun i=>sub_nonneg.mpr (stle _)
 have h1_lt : smTr ((x^2+y^2-(Rrad n^2-1))/2) < 1:=by
  have : 0 <= ∑ i : Fin n,(1-smTr (((x-2*(i:ℝ))^2+y^2-1/4)/(1/8))) :=
   Finset.sum_nonneg fun i _=>hsum_nonneg i
  unfold gZero at hg;linarith
 have hx1 : (x^2+y^2-(Rrad n^2-1))/2 < 1:=by
  by_contra hge
  exact absurd (st1 (not_lt.mp hge)) (ne_of_lt h1_lt)
 refine ⟨?_,fun i => ?_⟩
 · rw [← sq_le_sq₀ (norm_nonneg _) (by linarith [zfc n]),<- Complex.normSq_eq_norm_sq]
   simp only [Complex.normSq_apply,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,mul_zero,Complex.ofReal_im,Complex.I_im,mul_one,sub_zero,add_zero,Complex.add_im,zero_mul];have hR:=zfc n;norm_num;nlinarith
 · have h_i_lt : 1-smTr (((x-2*(i:ℝ))^2+y^2-1/4)/(1/8)) < 1:=by
    have hs : 1-smTr (((x-2*(i:ℝ))^2+y^2-1/4)/(1/8)) ≤
     ∑ j : Fin n,(1-smTr (((x-2*(j:ℝ))^2+y^2-1/4)/(1/8))) :=
     Finset.single_le_sum (fun j _=>hsum_nonneg j) (Finset.mem_univ i)
    unfold gZero at hg;linarith
   have h_pos : 0 < smTr (((x-2*(i:ℝ))^2+y^2-1/4)/(1/8)):=by linarith
   have hi_gt : 0 < ((x-2*(i:ℝ))^2+y^2-1/4)/(1/8):=by
    by_contra hle
    exact absurd (st0 (not_lt.mp hle)) (ne_of_gt h_pos)
   rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _),<- Complex.normSq_eq_norm_sq];simp only [Complex.normSq_apply,Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,mul_zero,Complex.ofReal_im,Complex.I_im,mul_one,
    sub_zero,add_zero,Complex.re_ofNat,Complex.natCast_re,Complex.sub_im,Complex.add_im,
    zero_mul,Complex.im_ofNat,Complex.natCast_im]
   norm_num;nlinarith
set_option maxHeartbeats 4000000 in
lemma zge (n : ℕ) (x y:ℝ) : (¬ (x^2+y^2 >= Rrad n^2-1) ∨ ∀ i : Fin n,3/8<=(x-2*(i:ℝ))^2+y^2) ∧ (∀ i j : Fin n,i ≠ j →
 (x-2*(i:ℝ))^2+y^2 < 3/8 -> 3/8 < (x-2*(j:ℝ))^2+y^2):=by
 constructor
 · by_cases hR : Rrad n^2-1<=x^2+y^2
   · right;intro i
     have hi : (i:ℝ)+1<=n:=by exact_mod_cast i.isLt
     have hx : |x-2*(i:ℝ)| >= |x| - 2*(i:ℝ):=by
      have:=abs_sub_abs_le_abs_sub x (2*(i:ℝ));rwa [abs_of_nonneg (by positivity : (0:ℝ)<=2*(i:ℝ))] at this
     have hRrad : 2*(i:ℝ)+4<=Rrad n:=by unfold Rrad;linarith
     by_contra hlt
     push_neg at hlt
     have hx_small : (x-2*(i:ℝ))^2 < 3/8:=by linarith [sq_nonneg y]
     have hy_small : y^2 < 3/8:=by linarith [sq_nonneg (x-2*(i:ℝ))]
     have hax : |x-2*(i:ℝ)| < 1:=by nlinarith [abs_nonneg (x-2*(i:ℝ)),sq_abs (x-2*(i:ℝ))]
     have hx_bound : |x| < 2*(i:ℝ)+1:=by
      have:=abs_add_le (x-2*(i:ℝ)) (2*(i:ℝ));rw [sub_add_cancel,abs_of_nonneg (by positivity : (0:ℝ)<=2*(i:ℝ))] at this;linarith
     have hsum : x^2+y^2 < (2*(i:ℝ)+1)^2+3/8:=by
      rw [← sq_abs x]
      have:=sq_lt_sq' (by linarith [abs_nonneg x]) hx_bound;linarith
     have hcmp : (2*(i:ℝ)+1)^2+3/8 < Rrad n^2-1:=by
      have hi0 : (0:ℝ)<=i:=Nat.cast_nonneg i;nlinarith
     linarith
   · left;exact hR
 · intro i j hij hi_lt
   have hdiff : (2:ℝ) <= |2*(i:ℝ)-2*(j:ℝ)| := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · have : (i:ℝ)+1<=j:=by exact_mod_cast h
      rw [abs_of_neg (by linarith)];linarith
    · have : (j:ℝ)+1<=i:=by exact_mod_cast h
      rw [abs_of_pos (by linarith)];linarith
   have hxi : |x-2*(i:ℝ)| < 3/4:=by
    have : (x-2*(i:ℝ))^2 < (3/4)^2:=by linarith [sq_nonneg y]
    nlinarith [abs_nonneg (x-2*(i:ℝ)),sq_abs (x-2*(i:ℝ))]
   have hxj : 5/4 < |x-2*(j:ℝ)| := by
    have htri:=abs_sub_le (2*(j:ℝ)) (2*(i:ℝ)) x;have : |(2*(j:ℝ))-2*(i:ℝ)| = |2*(i:ℝ)-2*(j:ℝ)| := abs_sub_comm _ _;rw [this] at htri;have h1 : |2*(i:ℝ)-x| = |x-2*(i:ℝ)| := abs_sub_comm _ _
    have h2 : |2*(j:ℝ)-x| = |x-2*(j:ℝ)| := abs_sub_comm _ _;have h3:=abs_sub_le (2*(i:ℝ)) x (2*(j:ℝ));linarith
   have hxj_sq : (5/4)^2 < (x-2*(j:ℝ))^2:=by
    rw [← sq_abs (x-2*(j:ℝ))];exact sq_lt_sq' (by linarith [abs_nonneg (x-2*(j:ℝ))]) hxj
   linarith [sq_nonneg y]
noncomputable def Afn (n : ℕ) (p : E4) : ℝ:=4*(gZero n (p 0) (p 1)+(1/2)*smTr ((p 2)^2-1)+(1/2)*smTr ((p 3+1)^2-1/2)-1/4)
set_option maxHeartbeats 4000000 in
lemma zoc (n : ℕ) : ContDiff ℝ ∞ (Afn n):=by
 unfold Afn;have hc0 : ContDiff ℝ ∞ (fun p : E4=>p 0):=zeb 0;have hc1 : ContDiff ℝ ∞ (fun p : E4=>p 1):=zeb 1;have hc2 : ContDiff ℝ ∞ (fun p : E4=>p 2):=zeb 2;have hc3 : ContDiff ℝ ∞ (fun p : E4=>p 3):=zeb 3
 have hg : ContDiff ℝ ∞ (fun p : E4=>gZero n (p 0) (p 1)) :=
  (zxf n).comp (hc0.prodMk hc1)
 have hz : ContDiff ℝ ∞ (fun p : E4=>smTr ((p 2)^2-1)) :=
  stcd.comp ((hc2.pow 2).sub contDiff_const)
 have ht : ContDiff ℝ ∞ (fun p : E4=>smTr ((p 3+1)^2-1/2)) :=
  stcd.comp (((hc3.add contDiff_const).pow 2).sub contDiff_const)
 exact contDiff_const.mul (((hg.add (contDiff_const.mul hz)).add (contDiff_const.mul ht)).sub contDiff_const)
lemma zq {n : ℕ} {p : E4} (hp : (p 0,p 1) ∈ UCore n) (hz : |p 2| <= 1) : Afn n p=2*smTr ((p 3+1)^2-1/2)-1:=by
 have hzsq : (p 2)^2-1<=0:=by
  rw [← sq_abs (p 2)];nlinarith [abs_nonneg (p 2)]
 simp only [Afn,zjc hp,st0 hzsq,zero_add,mul_zero,add_zero];ring
lemma zsd {n : ℕ} {p : E4} (hp : (p 0,p 1) ∈ UCI n) (hz : |p 2| < 1) : ∀ᶠ q in 𝓝 p,Afn n q=2*smTr ((q 3+1)^2-1/2)-1:=by
 have h1 : IsOpen { q : E4 | (q 0,q 1) ∈ UCI n } :=
  (zqf n).preimage ((PiLp.continuous_apply 2 (fun _ : Fin 4=>ℝ) 0).prodMk (PiLp.continuous_apply 2 (fun _ : Fin 4=>ℝ) 1))
 have h2 : IsOpen { q : E4 | |q 2| < 1 } :=
  isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 4=>ℝ) 2)) continuous_const
 filter_upwards [(h1.inter h2).mem_nhds ⟨hp,hz⟩] with q hq
 exact zq (zp n hq.1) hq.2.le
lemma zdc {n : ℕ} {p : E4} (ht : 1/4<=p 3) : 1<=Afn n p:=by
 have h1 : 1<=(p 3+1)^2-1/2:=by nlinarith
 have hst : smTr ((p 3+1)^2-1/2)=1 :=
  st1 h1
 unfold Afn;have hg:=zfe n (p 0) (p 1);have hz:=stnn ((p 2)^2-1);linarith
lemma zke {n : ℕ} {p : E4} (hA : Afn n p < 1) : gZero n (p 0) (p 1) < 1/2 ∧ ((p 0 : ℂ)+(p 1 : ℂ)*Complex.I) ∈ dH n (Rrad n+1) (1/2) ∧ (p 2)^2 < 2 /\ |p 3+1| < 5/4:=by
 have hg0:=zfe n (p 0) (p 1);have hz0:=stnn ((p 2)^2-1);have ht0:=stnn ((p 3+1)^2-1/2);have hsum : gZero n (p 0) (p 1)+(1/2)*smTr ((p 2)^2-1)+(1/2)*smTr ((p 3+1)^2-1/2) < 1/2:=by
  unfold Afn at hA;linarith
 have hg_lt : gZero n (p 0) (p 1) < 1/2:=by linarith
 have hz_lt1 : smTr ((p 2)^2-1) < 1:=by linarith
 have ht_lt1 : smTr ((p 3+1)^2-1/2) < 1:=by linarith
 have hz2 : (p 2)^2 < 2:=by
  by_contra hge
  exact absurd (st1 (by linarith)) (ne_of_lt hz_lt1)
 have ht2 : (p 3+1)^2 < 3/2:=by
  by_contra hge
  exact absurd (st1 (by linarith)) (ne_of_lt ht_lt1)
 have ht_abs : |p 3+1| < 5/4:=by
  rw [← sq_abs (p 3+1)] at ht2;nlinarith [abs_nonneg (p 3+1)]
 exact ⟨hg_lt,zyb (by linarith),hz2,ht_abs⟩
set_option maxHeartbeats 4000000 in
lemma zze {n : ℕ} {p : E4} (h0 : 0 < Afn n p) (h1 : Afn n p < 1) : fderiv ℝ (Afn n) p ≠ 0:=by
 have hA:=zoc n;have hg_nonneg:=zfe n (p 0) (p 1);have hz_nonneg:=stnn ((p 2)^2-1);have ht_nonneg:=stnn ((p 3+1)^2-1/2)
 have hS_pos : 1/4 < gZero n (p 0) (p 1)+(1/2)*smTr ((p 2)^2-1)+(1/2)*smTr ((p 3+1)^2-1/2):=by
  unfold Afn at h0;linarith
 have hS_lt : gZero n (p 0) (p 1)+(1/2)*smTr ((p 2)^2-1)+(1/2)*smTr ((p 3+1)^2-1/2) < 1/2:=by
  unfold Afn at h1;linarith
 have hz_lt1 : smTr ((p 2)^2-1) < 1:=by linarith
 have ht_lt1 : smTr ((p 3+1)^2-1/2) < 1:=by linarith
 by_cases ht_pos : 0 < smTr ((p 3+1)^2-1/2)
 ·
  have hu_pos : 0 < (p 3+1)^2-1/2:=by by_contra hle;exact absurd (st0 (not_lt.mp hle)) (ne_of_gt ht_pos)
  have hu_lt : (p 3+1)^2-1/2 < 1:=by by_contra hle;exact absurd (st1 (not_lt.mp hle)) (ne_of_lt ht_lt1)
  have hderiv_pos : 0 < deriv smTr ((p 3+1)^2-1/2) :=
   zd hu_pos hu_lt
  have hp3_ne : p 3+1 ≠ 0:=by intro heq;rw [heq] at hu_pos;norm_num at hu_pos
  let line : ℝ -> E4:=fun t=>p+t • zib 3;have hline : HasDerivAt line (zib 3) 0:=by exact HasDerivAt.congr_deriv ((hasDerivAt_const (0:ℝ) p).add ((hasDerivAt_id (0:ℝ)).smul_const (zib 3))) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
  have hcomp_deriv : HasDerivAt (fun t=>Afn n (line t))
   (4*(1/2*(deriv smTr ((p 3+1)^2-1/2)*(2*(p 3+1))))) 0:=by
   have hc0 : ∀ t,(line t) 0=p 0:=fun t=>by simp [line,zc]
   have hc1 : ∀ t,(line t) 1=p 1:=fun t=>by simp [line,zc]
   have hc2 : ∀ t,(line t) 2=p 2:=fun t=>by simp [line,zc]
   have hc3 : ∀ t,(line t) 3=p 3+t:=fun t=>by simp [line,zc]
   have hfn : (fun t=>Afn n (line t))=fun t =>
    4*(gZero n (p 0) (p 1)+1/2*smTr ((p 2)^2-1)+1/2*smTr (((p 3+t)+1)^2-1/2)-1/4):=by
    ext t;simp [Afn,hc0,hc1,hc2,hc3]
   rw [hfn];have hinner : HasDerivAt (fun t=>(p 3+t+1)^2-1/2) (2*(p 3+1)) 0:=by
    have h1 : HasDerivAt (fun t : ℝ=>p 3+t+1) 1 0:=by exact HasDerivAt.congr_deriv (((hasDerivAt_const (0:ℝ) (p 3)).add (hasDerivAt_id (0:ℝ))).add_const 1) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
    exact HasDerivAt.congr_deriv ((h1.pow 2).sub_const (1/2)) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
   have htau : HasDerivAt (fun t=>smTr ((p 3+t+1)^2-1/2))
    (deriv smTr ((p 3+1)^2-1/2)*(2*(p 3+1))) 0:=by
    have hd:=zdd.differentiableAt
     (x:=(p 3+0+1)^2-1/2)
    have hcmp:=HasDerivAt.comp (h₂:=smTr) (0:ℝ) hd.hasDerivAt hinner;exact HasDerivAt.congr_deriv hcmp (by simp only [add_zero])
   exact HasDerivAt.congr_deriv (((hasDerivAt_const (0:ℝ) (gZero n (p 0) (p 1)+1/2*smTr ((p 2)^2-1))).add (htau.const_mul (1/2))).sub_const (1/4) |>.const_mul 4) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
  have hfderiv_comp:=((hA.contDiffAt (x:=p)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp [line]);have heq:=hfderiv_comp.unique hcomp_deriv;intro hf0;rw [hf0] at heq;simp only [ContinuousLinearMap.zero_apply,ContinuousLinearMap.smulRight_apply] at heq
  have hprod : (4*(1/2*(deriv smTr ((p 3+1)^2-1/2)*(2*(p 3+1))))) ≠ 0:=by positivity
  exact hprod heq.symm
 · have ht_zero : smTr ((p 3+1)^2-1/2)=0 :=
    le_antisymm (not_lt.mp ht_pos) ht_nonneg
   by_cases hz_pos : 0 < smTr ((p 2)^2-1)
   ·
    have hu_pos : 0 < (p 2)^2-1:=by by_contra hle;exact absurd (st0 (not_lt.mp hle)) (ne_of_gt hz_pos)
    have hu_lt : (p 2)^2-1 < 1:=by by_contra hle;exact absurd (st1 (not_lt.mp hle)) (ne_of_lt hz_lt1)
    have hderiv_pos : 0 < deriv smTr ((p 2)^2-1) :=
     zd hu_pos hu_lt
    have hp2_ne : p 2 ≠ 0:=by intro heq;rw [heq] at hu_pos;norm_num at hu_pos
    let line : ℝ -> E4:=fun t=>p+t • zib 2;have hline : HasDerivAt line (zib 2) 0:=by exact HasDerivAt.congr_deriv ((hasDerivAt_const (0:ℝ) p).add ((hasDerivAt_id (0:ℝ)).smul_const (zib 2))) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
    have hcomp_deriv : HasDerivAt (fun t=>Afn n (line t))
     (4*(1/2*(deriv smTr ((p 2)^2-1)*(2*p 2)))) 0:=by
     have hc0 : ∀ t,(line t) 0=p 0:=fun t=>by simp [line,zc]
     have hc1 : ∀ t,(line t) 1=p 1:=fun t=>by simp [line,zc]
     have hc2 : ∀ t,(line t) 2=p 2+t:=fun t=>by simp [line,zc]
     have hc3 : ∀ t,(line t) 3=p 3:=fun t=>by simp [line,zc]
     have hfn : (fun t=>Afn n (line t))=fun t =>
      4*(gZero n (p 0) (p 1)+1/2*smTr ((p 2+t)^2-1)+1/2*smTr ((p 3+1)^2-1/2)-1/4):=by
      ext t;simp [Afn,hc0,hc1,hc2,hc3]
     rw [hfn];have hinner : HasDerivAt (fun t=>(p 2+t)^2-1) (2*p 2) 0:=by
      have h1 : HasDerivAt (fun t : ℝ=>p 2+t) 1 0:=by exact HasDerivAt.congr_deriv ((hasDerivAt_const (0:ℝ) (p 2)).add (hasDerivAt_id (0:ℝ))) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
      exact HasDerivAt.congr_deriv ((h1.pow 2).sub_const 1) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
     have htau : HasDerivAt (fun t=>smTr ((p 2+t)^2-1))
      (deriv smTr ((p 2)^2-1)*(2*p 2)) 0:=by
      have hd:=zdd.differentiableAt
       (x:=(p 2+0)^2-1)
      have hcmp:=HasDerivAt.comp (h₂:=smTr) (0:ℝ) hd.hasDerivAt hinner;exact HasDerivAt.congr_deriv hcmp (by simp only [add_zero])
     exact HasDerivAt.congr_deriv ((((htau.const_mul (1/2)).const_add (gZero n (p 0) (p 1))).add_const (1/2*smTr ((p 3+1)^2-1/2))).sub_const (1/4) |>.const_mul 4) (by ring)
    have hfderiv_comp:=((hA.contDiffAt (x:=p)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp [line]);have heq:=hfderiv_comp.unique hcomp_deriv;intro hf0;rw [hf0] at heq;simp only [ContinuousLinearMap.zero_apply] at heq
    have hprod : (4*(1/2*(deriv smTr ((p 2)^2-1)*(2*p 2)))) ≠ 0:=by positivity
    exact hprod heq.symm
   · have hz_zero : smTr ((p 2)^2-1)=0 :=
      le_antisymm (not_lt.mp hz_pos) hz_nonneg
     have hg_pos : 0 < gZero n (p 0) (p 1):=by linarith
     have hg_lt_half : gZero n (p 0) (p 1) < 1/2:=by linarith
     have houter_lt1 : smTr (((p 0)^2+(p 1)^2-(Rrad n^2-1))/2) < 1:=by
      have hsum_nonneg : 0 <= ∑ i : Fin n,(1-smTr (((p 0-2*(i:ℝ))^2+(p 1)^2-1/4)/(1/8))) :=
       Finset.sum_nonneg fun i _=>sub_nonneg.mpr (stle _)
      unfold gZero at hg_lt_half;linarith
     rcases zge n (p 0) (p 1) with ⟨hor,hdisj⟩
     by_cases hR_ge : Rrad n^2-1 < (p 0)^2+(p 1)^2
     ·
      have hu_lt : ((p 0)^2+(p 1)^2-(Rrad n^2-1))/2 < 1:=by by_contra hle;exact absurd (st1 (not_lt.mp hle)) (ne_of_lt houter_lt1)
      have hd_pos : 0 < deriv smTr (((p 0)^2+(p 1)^2-(Rrad n^2-1))/2) :=
       zd (by linarith) hu_lt
      have hholes_large : ∀ i : Fin n,3/8 < (p 0-2*(i:ℝ))^2+(p 1)^2:=by
       intro i;have hhi : (i:ℝ)+1<=n:=by exact_mod_cast i.isLt
       have hne_lt:=hor.resolve_left (not_not.mpr hR_ge.le) i;by_cases heq : (p 0-2*(i:ℝ))^2+(p 1)^2=3/8
       · exfalso
         have h38 : (p 0-2*(i:ℝ))^2 < 3/8+1/8:=by linarith [sq_nonneg (p 1)]
         have hy2 : (p 1)^2<=3/8:=by linarith [sq_nonneg (p 0-2*(i:ℝ))]
         have hax : |p 0-2*(i:ℝ)| < 1:=by nlinarith [abs_nonneg (p 0-2*(i:ℝ)),sq_abs (p 0-2*(i:ℝ))]
         have hx_bd : |p 0| < 2*(i:ℝ)+1:=by
          have:=abs_add_le (p 0-2*(i:ℝ)) (2*(i:ℝ));rw [sub_add_cancel,abs_of_nonneg (by positivity : (0:ℝ)<=2*(i:ℝ))] at this;linarith
         have:=sq_lt_sq' (by linarith [abs_nonneg (p 0)]) hx_bd;rw [sq_abs] at this;have hRrad : 2*(i:ℝ)+4<=Rrad n:=by unfold Rrad;linarith
         nlinarith
       · exact lt_of_le_of_ne hne_lt (Ne.symm heq)
      let dir : E4:=p 0 • zib 0+p 1 • zib 1;let line : ℝ -> E4:=fun t=>p+t • dir;have hline : HasDerivAt line dir 0:=by exact HasDerivAt.congr_deriv ((hasDerivAt_const (0:ℝ) p).add ((hasDerivAt_id (0:ℝ)).smul_const dir)) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
      have hEv : ∀ᶠ t in 𝓝 (0:ℝ),Afn n (line t)=4*(smTr (((1+t)^2*((p 0)^2+(p 1)^2)-(Rrad n^2-1))/2)+1/2*smTr ((p 2)^2-1)+1/2*smTr ((p 3+1)^2-1/2)-1/4):=by
       have hopen : IsOpen { t : ℝ | ∀ i : Fin n,3/8 < ((line t) 0-2*(i:ℝ))^2+((line t) 1)^2 }:=by
        rw [show { t : ℝ | ∀ i : Fin n,3/8 < ((line t) 0-2*(i:ℝ))^2+((line t) 1)^2 } = ⋂ i : Fin n,{ t : ℝ | 3/8 < ((line t) 0-2*(i:ℝ))^2+((line t) 1)^2 } by ext;simp]
        exact isOpen_iInter_of_finite fun i=>isOpen_lt continuous_const
         (by simp [line,dir,zc];fun_prop)
       filter_upwards [hopen.mem_nhds (by simpa [line] using hholes_large)] with t ht
       have hc0 : (line t) 0=(1+t)*p 0:=by simp [line,dir,zc];ring
       have hc1 : (line t) 1=(1+t)*p 1:=by simp [line,dir,zc];ring
       have hc2 : (line t) 2=p 2:=by simp [line,dir,zc]
       have hc3 : (line t) 3=p 3:=by simp [line,dir,zc]
       have hsum0 : ∑ i : Fin n,(1-smTr ((((line t) 0-2*(i:ℝ))^2+((line t) 1)^2-1/4)/(1/8)))=0 :=
        Finset.sum_eq_zero fun i _=>by rw [st1 (by linarith [ht i]),sub_self]
       simp only [Afn,gZero];rw [hsum0,add_zero,hc0,hc1,hc2,hc3,show ((1+t)*p 0)^2+((1+t)*p 1)^2=(1+t)^2*((p 0)^2+(p 1)^2) by ring]
      have hd_inner : HasDerivAt (fun t=>4*(smTr (((1+t)^2*((p 0)^2+(p 1)^2)-(Rrad n^2-1))/2)+1/2*smTr ((p 2)^2-1)+1/2*smTr ((p 3+1)^2-1/2)-1/4))
       (4*(deriv smTr (((p 0)^2+(p 1)^2-(Rrad n^2-1))/2)*((p 0)^2+(p 1)^2))) 0:=by
       have h1 : HasDerivAt (fun t : ℝ=>((1+t)^2*((p 0)^2+(p 1)^2)-(Rrad n^2-1))/2)
        ((p 0)^2+(p 1)^2) 0:=by
        have h1' : HasDerivAt (fun t : ℝ=>1+t) 1 0:=by exact HasDerivAt.congr_deriv ((hasDerivAt_id (0:ℝ)).const_add 1) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
        exact HasDerivAt.congr_deriv ((((h1'.pow 2).mul_const ((p 0)^2+(p 1)^2)).sub_const _).div_const 2) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
       have htau : HasDerivAt
        (fun t=>smTr (((1+t)^2*((p 0)^2+(p 1)^2)-(Rrad n^2-1))/2))
        (deriv smTr (((p 0)^2+(p 1)^2-(Rrad n^2-1))/2)*((p 0)^2+(p 1)^2)) 0:=by
        have hd:=zdd.differentiableAt
         (x:=((1+(0:ℝ))^2*((p 0)^2+(p 1)^2)-(Rrad n^2-1))/2)
        have hcmp:=HasDerivAt.comp (h₂:=smTr) (0:ℝ) hd.hasDerivAt h1;exact HasDerivAt.congr_deriv hcmp (by rw [add_zero,one_pow,one_mul])
       exact HasDerivAt.congr_deriv (((htau.add_const _).add_const _).sub_const _ |>.const_mul 4) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
      have hderiv_at:=hd_inner.congr_of_eventuallyEq hEv;have hfderiv_comp:=((hA.contDiffAt (x:=p)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp [line]);have heq:=hfderiv_comp.unique hderiv_at;intro hf0;rw [hf0] at heq
      simp only [ContinuousLinearMap.zero_apply] at heq;have hxy_pos : 0 < (p 0)^2+(p 1)^2:=by
       have:=zfc n;nlinarith
      have hprod : (4*(deriv smTr (((p 0)^2+(p 1)^2-(Rrad n^2-1))/2)*((p 0)^2+(p 1)^2))) ≠ 0:=by positivity
      exact hprod heq.symm
     ·
      have hR_le : (p 0)^2+(p 1)^2<=Rrad n^2-1:=not_lt.mp hR_ge;have houter_zero : smTr (((p 0)^2+(p 1)^2-(Rrad n^2-1))/2)=0 :=
       st0 (by linarith)
      have hsum_pos : 0 < ∑ i : Fin n,(1-smTr (((p 0-2*(i:ℝ))^2+(p 1)^2-1/4)/(1/8))):=by
       unfold gZero at hg_pos;linarith
      have hex_i : ∃ i₀ : Fin n,0 < 1-smTr (((p 0-2*(i₀:ℝ))^2+(p 1)^2-1/4)/(1/8)):=by
       by_contra hnone
       push_neg at hnone
       have : ∑ i : Fin n,(1-smTr (((p 0-2*(i:ℝ))^2+(p 1)^2-1/4)/(1/8)))<=0 :=
        Finset.sum_nonpos fun i _=>hnone i
       linarith
      rcases hex_i with ⟨i₀,hi₀_pos⟩
      have hi₀_lt1 : smTr (((p 0-2*(i₀:ℝ))^2+(p 1)^2-1/4)/(1/8)) < 1:=by linarith
      have hi₀_pos_tau : 0 < smTr (((p 0-2*(i₀:ℝ))^2+(p 1)^2-1/4)/(1/8)):=by
       have : 1-smTr (((p 0-2*(i₀:ℝ))^2+(p 1)^2-1/4)/(1/8)) < 1/2:=by
        have h1s : 1-smTr (((p 0-2*(i₀:ℝ))^2+(p 1)^2-1/4)/(1/8)) <= ∑ j : Fin n,(1-smTr (((p 0-2*(j:ℝ))^2+(p 1)^2-1/4)/(1/8))) :=
         Finset.single_le_sum (f:=fun j : Fin n=>1-smTr (((p 0-2*(j:ℝ))^2+(p 1)^2-1/4)/(1/8))) (fun j _=>sub_nonneg.mpr (stle _)) (Finset.mem_univ i₀)
        unfold gZero at hg_lt_half;linarith [stnn (((p 0)^2+(p 1)^2-(Rrad n^2-1))/2)]
       linarith
      have hu_pos : 0 < ((p 0-2*(i₀:ℝ))^2+(p 1)^2-1/4)/(1/8):=by by_contra hle;exact absurd (st0 (not_lt.mp hle)) (ne_of_gt hi₀_pos_tau)
      have hu_lt : ((p 0-2*(i₀:ℝ))^2+(p 1)^2-1/4)/(1/8) < 1:=by by_contra hle;exact absurd (st1 (not_lt.mp hle)) (ne_of_lt hi₀_lt1)
      have hhole_i₀ : (p 0-2*(i₀:ℝ))^2+(p 1)^2 < 3/8:=by linarith
      have hhole_other : ∀ j : Fin n,j ≠ i₀ -> 3/8 < (p 0-2*(j:ℝ))^2+(p 1)^2 :=
       fun j hj=>hdisj i₀ j hj.symm hhole_i₀
      have hR_strict : (p 0)^2+(p 1)^2 < Rrad n^2-1:=by
       have hi : (i₀:ℝ)+1<=n:=by exact_mod_cast i₀.isLt
       have hx : (p 0-2*(i₀:ℝ))^2 < 3/8:=by linarith [sq_nonneg (p 1)]
       have hy : (p 1)^2 < 3/8:=by linarith [sq_nonneg (p 0-2*(i₀:ℝ))]
       have hax : |p 0-2*(i₀:ℝ)| < 1:=by nlinarith [abs_nonneg (p 0-2*(i₀:ℝ)),sq_abs (p 0-2*(i₀:ℝ))]
       have hax0 : |p 0| < 2*(i₀:ℝ)+1:=by
        have:=abs_add_le (p 0-2*(i₀:ℝ)) (2*(i₀:ℝ));rw [sub_add_cancel,abs_of_nonneg (by positivity : (0:ℝ)<=2*(i₀:ℝ))] at this;linarith
       have hsq:=sq_lt_sq' (by linarith [abs_nonneg (p 0)]) hax0;rw [sq_abs] at hsq;have hRrad : 2*(i₀:ℝ)+4<=Rrad n:=by unfold Rrad;linarith
       nlinarith
      have hd_pos : 0 < deriv smTr (((p 0-2*(i₀:ℝ))^2+(p 1)^2-1/4)/(1/8)) :=
       zd hu_pos hu_lt
      let dir : E4:=(p 0-2*(i₀:ℝ)) • zib 0+p 1 • zib 1;let line : ℝ -> E4:=fun t=>p+t • dir;have hline : HasDerivAt line dir 0:=by exact HasDerivAt.congr_deriv ((hasDerivAt_const (0:ℝ) p).add ((hasDerivAt_id (0:ℝ)).smul_const dir)) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
      have hEv : ∀ᶠ t in 𝓝 (0:ℝ),Afn n (line t)=4*((1-smTr ((((1+t)^2*((p 0-2*(i₀:ℝ))^2+(p 1)^2)-1/4))/(1/8)))+1/2*smTr ((p 2)^2-1)+1/2*smTr ((p 3+1)^2-1/2)-1/4):=by
       have hopenR : IsOpen { t : ℝ | ((line t) 0)^2+((line t) 1)^2 < Rrad n^2-1 } :=
        isOpen_lt (by simp [line,dir,zc];fun_prop) continuous_const
       have hopenJ : IsOpen { t : ℝ | ∀ j : Fin n,j ≠ i₀ → 3/8 < ((line t) 0-2*(j:ℝ))^2+((line t) 1)^2 }:=by
        rw [show { t : ℝ | ∀ j : Fin n,j ≠ i₀ -> 3/8 < ((line t) 0-2*(j:ℝ))^2+((line t) 1)^2 } = ⋂ (j : Fin n) (_ : j ≠ i₀),{ t : ℝ | 3/8 < ((line t) 0-2*(j:ℝ))^2+((line t) 1)^2 } by
         ext;simp]
        exact isOpen_iInter_of_finite fun j=>isOpen_iInter_of_finite fun _ =>
         isOpen_lt continuous_const (by simp [line,dir,zc];fun_prop)
       filter_upwards [(hopenR.inter hopenJ).mem_nhds ⟨by simpa [line] using hR_strict,by simpa [line] using hhole_other⟩] with t ht
       have hc0 : (line t) 0-2*(i₀:ℝ)=(1+t)*(p 0-2*(i₀:ℝ)):=by simp [line,dir,zc];ring
       have hc1 : (line t) 1=(1+t)*p 1:=by simp [line,dir,zc];ring
       have hc2 : (line t) 2=p 2:=by simp [line,dir,zc]
       have hc3 : (line t) 3=p 3:=by simp [line,dir,zc]
       have hout : smTr ((((line t) 0)^2+((line t) 1)^2-(Rrad n^2-1))/2)=0 :=
        st0 (by have h1 : ((line t) 0)^2+((line t) 1)^2 < Rrad n^2-1:=ht.1;linarith)
       have hsum_eq : ∑ j : Fin n,(1-smTr ((((line t) 0-2*(j:ℝ))^2+((line t) 1)^2-1/4)/(1/8)))=1-smTr
        ((((line t) 0-2*(i₀:ℝ))^2+((line t) 1)^2-1/4)/(1/8)):=by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)];have hz : ∑ j ∈ Finset.univ.erase i₀,(1-smTr ((((line t) 0-2*(j:ℝ))^2+((line t) 1)^2-1/4)/(1/8)))=0 :=
         Finset.sum_eq_zero fun j hj=>by
          have hne : j ≠ i₀:=Finset.ne_of_mem_erase hj;rw [st1 (by have h2 : 3/8 < ((line t) 0-2*(j:ℝ))^2+((line t) 1)^2:=ht.2 j hne;linarith),sub_self]
        rw [hz,zero_add]
       simp only [Afn,gZero];rw [hout,hsum_eq,zero_add,hc0,hc1,hc2,hc3,show ((1+t)*(p 0-2*(i₀:ℝ)))^2+((1+t)*p 1)^2=(1+t)^2*((p 0-2*(i₀:ℝ))^2+(p 1)^2) by ring]
      have hd_inner : HasDerivAt (fun t=>4*((1-smTr ((((1+t)^2*((p 0-2*(i₀:ℝ))^2+(p 1)^2)-1/4))/(1/8)))+1/2*smTr ((p 2)^2-1)+1/2*smTr ((p 3+1)^2-1/2)-1/4))
       (4*(-(deriv smTr (((p 0-2*(i₀:ℝ))^2+(p 1)^2-1/4)/(1/8))*(16*((p 0-2*(i₀:ℝ))^2+(p 1)^2))))) 0:=by
       have h1 : HasDerivAt (fun t : ℝ=>(((1+t)^2*((p 0-2*(i₀:ℝ))^2+(p 1)^2)-1/4))/(1/8))
        (16*((p 0-2*(i₀:ℝ))^2+(p 1)^2)) 0:=by
        have h1' : HasDerivAt (fun t : ℝ=>1+t) 1 0:=by exact HasDerivAt.congr_deriv ((hasDerivAt_id (0:ℝ)).const_add 1) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
        have h2':=((h1'.pow 2).mul_const ((p 0-2*(i₀:ℝ))^2+(p 1)^2)).sub_const (1/4);exact HasDerivAt.congr_deriv (h2'.div_const (1/8)) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
       have htau : HasDerivAt
        (fun t=>smTr ((((1+t)^2*((p 0-2*(i₀:ℝ))^2+(p 1)^2)-1/4))/(1/8)))
        (deriv smTr (((p 0-2*(i₀:ℝ))^2+(p 1)^2-1/4)/(1/8))*(16*((p 0-2*(i₀:ℝ))^2+(p 1)^2))) 0:=by
        have hd:=zdd.differentiableAt
         (x:=((1+(0:ℝ))^2*((p 0-2*(i₀:ℝ))^2+(p 1)^2)-1/4)/(1/8))
        have hcmp:=HasDerivAt.comp (h₂:=smTr) (0:ℝ) hd.hasDerivAt h1;exact HasDerivAt.congr_deriv hcmp (by rw [add_zero,one_pow,one_mul])
       exact HasDerivAt.congr_deriv ((((hasDerivAt_const (0:ℝ) 1).sub htau).add_const _).add_const _ |>.sub_const _ |>.const_mul 4) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
      have hderiv_at:=hd_inner.congr_of_eventuallyEq hEv;have hfderiv_comp:=((hA.contDiffAt (x:=p)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp [line]);have heq:=hfderiv_comp.unique hderiv_at;intro hf0;rw [hf0] at heq
      simp only [ContinuousLinearMap.zero_apply] at heq;have hdist_pos : 0 < (p 0-2*(i₀:ℝ))^2+(p 1)^2:=by linarith
      have hprod : 4*(-(deriv smTr (((p 0-2*(i₀:ℝ))^2+(p 1)^2-1/4)/(1/8))*(16*((p 0-2*(i₀:ℝ))^2+(p 1)^2)))) ≠ 0:=by
       intro hzero;have : 0 < deriv smTr (((p 0-2*(i₀:ℝ))^2+(p 1)^2-1/4)/(1/8))*(16*((p 0-2*(i₀:ℝ))^2+(p 1)^2)):=by positivity
       linarith
      exact hprod heq.symm
noncomputable def uMax (n : ℕ) : ℝ:=1/(10*((n:ℝ)+1))
lemma zkg (n : ℕ) : 0 < uMax n:=by unfold uMax;positivity
set_option maxHeartbeats 4000000 in
lemma zpf (n : ℕ) : uMax n<=1/10:=by
 unfold uMax;have hn : (1:ℝ)<=(n:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
 exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
noncomputable def zy {n : ℕ} (L : List (Fin n × Bool)) (u:ℝ) : ℂ:=wpR L (u/(2*uMax n)+1/2)
lemma zuc {n : ℕ} (L : List (Fin n × Bool)) : ContDiff ℝ ∞ (zy L):=(znb L).comp (by fun_prop)
lemma zn {n : ℕ} (L : List (Fin n × Bool)) {u : ℝ} (hu : uMax n <= |u|) : zy L u=baseD:=by
 have hpos:=zkg n;rcases le_abs.mp hu with hge | hle
 · have harg : 7/8<=u/(2*uMax n)+1/2:=by
    rw [← sub_nonneg];field_simp [hpos.ne'];nlinarith
   exact zr L harg
 · have harg : u/(2*uMax n)+1/2<=1/8:=by
    have : u <= -uMax n:=by linarith
    rw [← sub_nonneg];field_simp [hpos.ne'];nlinarith
   exact zcb L harg
lemma zhc {n : ℕ} (L : List (Fin n × Bool)) (u:ℝ) : zy L u ∈ dH n (2*(n:ℝ)+2) (4/5) /\ (zy L u).im<=5/4:=zlc L _
noncomputable def zi : ℂ:=(7/4:ℝ)*Complex.I
lemma zzc (n : ℕ) : zi ∈ dH n (2*(n:ℝ)+2) (4/5):=by
 refine ⟨?_,fun i => ?_⟩
 · have hn0 : (0:ℝ)<=n:=Nat.cast_nonneg n
   calc ‖zi‖ = 7/4:=by simp [zi]
    _<=2*(n:ℝ)+2:=by linarith
 · have him : (zi-2*(i : ℂ)).im=7/4:=by simp [zi]
   calc (4/5:ℝ)<=7/4:=by norm_num
    _ = |(_ : ℂ).im| := by rw [him];norm_num
    _<=‖_‖ := Complex.abs_im_le_norm _
noncomputable def MC {n : ℕ} (L : List (Fin n × Bool)) (u:ℝ) : ℝ × ℝ:=(((zy L u+zi)/2).re,((zy L u+zi)/2).im)
noncomputable def VV {n : ℕ} (L : List (Fin n × Bool)) (u:ℝ) : ℝ × ℝ:=(((zy L u-zi)/2).re,((zy L u-zi)/2).im)
lemma zvc {n : ℕ} (L : List (Fin n × Bool)) : ContDiff ℝ ∞ (MC L):=by
 have hc : ContDiff ℝ ∞ (fun u=>(zy L u+zi)/2) :=
  ((zuc L).add contDiff_const).div_const 2
 exact (Complex.reCLM.contDiff.comp hc).prodMk (Complex.imCLM.contDiff.comp hc)
lemma zxb {n : ℕ} (L : List (Fin n × Bool)) : ContDiff ℝ ∞ (VV L):=by
 have hc : ContDiff ℝ ∞ (fun u=>(zy L u-zi)/2) :=
  ((zuc L).sub contDiff_const).div_const 2
 exact (Complex.reCLM.contDiff.comp hc).prodMk (Complex.imCLM.contDiff.comp hc)
lemma ztf {n : ℕ} (L : List (Fin n × Bool)) (u:ℝ) : (VV L u).2 <= -1/4:=by
 have him:=(zhc L u).2;simp only [VV,Complex.div_ofNat_im,Complex.sub_im,zi,Complex.mul_im,Complex.ofReal_re,Complex.I_im,mul_one,Complex.ofReal_im,Complex.I_re,mul_zero,add_zero];linarith
lemma zqd {n : ℕ} (L : List (Fin n × Bool)) (u:ℝ) : ‖VV L u‖ <= 2*((n:ℝ)+1):=by
 have ha:=(zhc L u).1.1;have h1 : |(VV L u).1| <= ‖(zy L u-zi)/2‖ := by simpa [VV] using Complex.abs_re_le_norm ((zy L u-zi)/2)
 have h2 : |(VV L u).2| <= ‖(zy L u-zi)/2‖ := by simpa [VV] using Complex.abs_im_le_norm ((zy L u-zi)/2)
 have h3 : ‖(zy L u-zi)/2‖ <= 2*((n:ℝ)+1):=by
  have hb : ‖zi‖ = 7/4:=by simp [zi]
  have htri:=(norm_sub_le (zy L u) zi).trans (add_le_add ha hb.le);rw [norm_div,Complex.norm_ofNat];have hn0 : (0:ℝ)<=n:=Nat.cast_nonneg n;linarith
 rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs];exact max_le (h1.trans h3) (h2.trans h3)
lemma zkb {n : ℕ} (L : List (Fin n × Bool)) {u : ℝ} (hu : uMax n <= |u|) (w:ℝ) : ((MC L u).1+w*(VV L u).1,(MC L u).2+w*(VV L u).2)=(0,3/2-w/4):=by
 rw [MC,VV,zn L hu];ext <;> simp [baseD,zi] <;> ring
lemma zic {n : ℕ} (L : List (Fin n × Bool)) (u:ℝ) : (((MC L u).1+(VV L u).1:ℝ) : ℂ)+(((MC L u).2+(VV L u).2:ℝ) : ℂ)*Complex.I=zy L u:=by
 simp only [MC,VV];apply Complex.ext <;> simp <;> ring
lemma zfb {n : ℕ} (L : List (Fin n × Bool)) (u:ℝ) : (((MC L u).1-(VV L u).1:ℝ) : ℂ)+(((MC L u).2-(VV L u).2:ℝ) : ℂ)*Complex.I =
 zi:=by
 simp only [MC,VV];apply Complex.ext <;> simp <;> ring
noncomputable def zS (m : ℕ) (j : Fin m) : ℝ := -1/2+((j:ℝ)+1)/((m:ℝ)+1)
noncomputable def eS (m : ℕ) : ℝ:=1/(4*((m:ℝ)+1))
lemma zwd (m : ℕ) : 0 < eS m:=by unfold eS;positivity
set_option maxHeartbeats 4000000 in
lemma zff (m : ℕ) (j : Fin m) : -1/2+1/((m:ℝ)+1)<=zS m j /\ zS m j<=1/2-1/((m:ℝ)+1):=by
 unfold zS;have hm : (0:ℝ) < (m:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) m]
 have hj1 : (1:ℝ)<=(j:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) j.1]
 have hj2 : (j:ℝ)+1<=m:=by exact_mod_cast j.isLt
 constructor
 · have : 1/((m:ℝ)+1)<=((j:ℝ)+1)/((m:ℝ)+1) :=
    div_le_div_of_nonneg_right hj1 hm.le
   linarith
 · have hdiv : ((j:ℝ)+1)/((m:ℝ)+1)+1/((m:ℝ)+1)<=1:=by
    rw [← add_div,div_le_one hm];linarith
   linarith
set_option maxHeartbeats 4000000 in
lemma zSlab_sep {m : ℕ} {j k : Fin m} (hjk : j ≠ k) : 1/((m:ℝ)+1) <= |zS m j-zS m k| := by
 unfold zS;have hm : (0:ℝ) < (m:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) m]
 have h1 : (1:ℝ) <= |(j:ℝ)-k| := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with h | h
  · have : (j:ℝ)+1<=k:=by exact_mod_cast h
    rw [abs_of_neg (by linarith)];linarith
  · have : (k:ℝ)+1<=j:=by exact_mod_cast h
    rw [abs_of_pos (by linarith)];linarith
 have hsub : (-1/2+((j:ℝ)+1)/((m:ℝ)+1))-(-1/2+((k:ℝ)+1)/((m:ℝ)+1))=((j:ℝ)-k)/((m:ℝ)+1):=by ring
 rw [hsub,abs_div,abs_of_pos hm];exact div_le_div_of_nonneg_right h1 hm.le
noncomputable def Fs {n m : ℕ} (L : List (Fin n × Bool)) (j : Fin m) (uw : ℝ × ℝ) : E3:=((MC L uw.1).1+uw.2*(VV L uw.1).1,(MC L uw.1).2+uw.2*(VV L uw.1).2,zS m j+eS m*uw.1)
lemma zrd {n m : ℕ} (L : List (Fin n × Bool)) (j : Fin m) : ContDiff ℝ ∞ (Fs L j):=by
 unfold Fs;have hM:=zvc L;have hV:=zxb L;have h1 : ContDiff ℝ ∞ (fun uw : ℝ × ℝ=>(MC L uw.1).1+uw.2*(VV L uw.1).1) :=
  (contDiff_fst.comp (hM.comp contDiff_fst)).add
   (contDiff_snd.mul (contDiff_fst.comp (hV.comp contDiff_fst)))
 have h2 : ContDiff ℝ ∞ (fun uw : ℝ × ℝ=>(MC L uw.1).2+uw.2*(VV L uw.1).2) :=
  (contDiff_snd.comp (hM.comp contDiff_fst)).add
   (contDiff_snd.mul (contDiff_snd.comp (hV.comp contDiff_fst)))
 have h3 : ContDiff ℝ ∞ (fun uw : ℝ × ℝ=>zS m j+eS m*uw.1):=by fun_prop
 exact h1.prodMk (h2.prodMk h3)
noncomputable def dFdu {n : ℕ} (m : ℕ) (L : List (Fin n × Bool)) (uw : ℝ × ℝ) : E3:=(deriv (fun t=>(MC L t).1) uw.1+uw.2*deriv (fun t=>(VV L t).1) uw.1,deriv (fun t=>(MC L t).2) uw.1+uw.2*deriv (fun t=>(VV L t).2) uw.1,
 eS m)
noncomputable def dFdw {n : ℕ} (L : List (Fin n × Bool)) (u:ℝ) : E3:=((VV L u).1,(VV L u).2,0)
noncomputable def Nsurf {n : ℕ} (m : ℕ) (L : List (Fin n × Bool)) (uw : ℝ × ℝ) : E3 :=
 let vx:=(VV L uw.1).1;let vy:=(VV L uw.1).2;let ux:=(dFdu m L uw).1;let uy:=(dFdu m L uw).2.1;(-eS m*vy,eS m*vx,ux*vy-uy*vx)
lemma zx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {f : ℝ -> E} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
 contDiffOn_univ.mp ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_univ).mp hf.contDiffOn).2
lemma zxd {n : ℕ} (m : ℕ) (L : List (Fin n × Bool)) : ContDiff ℝ ∞ (dFdu m L):=by
 have hM:=zvc L;have hV:=zxb L;have hM1 : ContDiff ℝ ∞ (deriv fun t=>(MC L t).1) :=
  zx (contDiff_fst.comp hM)
 have hM2 : ContDiff ℝ ∞ (deriv fun t=>(MC L t).2) :=
  zx (contDiff_snd.comp hM)
 have hV1 : ContDiff ℝ ∞ (deriv fun t=>(VV L t).1) :=
  zx (contDiff_fst.comp hV)
 have hV2 : ContDiff ℝ ∞ (deriv fun t=>(VV L t).2) :=
  zx (contDiff_snd.comp hV)
 unfold dFdu;exact ((hM1.comp contDiff_fst).add (contDiff_snd.mul (hV1.comp contDiff_fst))).prodMk
  (((hM2.comp contDiff_fst).add (contDiff_snd.mul (hV2.comp contDiff_fst))).prodMk contDiff_const)
lemma zac {n : ℕ} (m : ℕ) (L : List (Fin n × Bool)) : ContDiff ℝ ∞ (Nsurf m L):=by
 unfold Nsurf;have hd:=zxd m L;have hV:=zxb L;have hvx : ContDiff ℝ ∞ (fun uw : ℝ × ℝ=>(VV L uw.1).1):=contDiff_fst.comp (hV.comp contDiff_fst);have hvy : ContDiff ℝ ∞ (fun uw : ℝ × ℝ=>(VV L uw.1).2):=contDiff_snd.comp (hV.comp contDiff_fst)
 have hux : ContDiff ℝ ∞ (fun uw : ℝ × ℝ=>(dFdu m L uw).1):=contDiff_fst.comp hd;have huy : ContDiff ℝ ∞ (fun uw : ℝ × ℝ=>(dFdu m L uw).2.1):=contDiff_fst.comp (contDiff_snd.comp hd);exact ((contDiff_const.mul hvy)).prodMk
  ((contDiff_const.mul hvx).prodMk ((hux.mul hvy).sub (huy.mul hvx)))
lemma zag {n : ℕ} (m : ℕ) (L : List (Fin n × Bool)) (uw : ℝ × ℝ) : (Nsurf m L uw).1*(dFdu m L uw).1+(Nsurf m L uw).2.1*(dFdu m L uw).2.1+(Nsurf m L uw).2.2*(dFdu m L uw).2.2=0:=by
 simp only [Nsurf,dFdu];ring
lemma zzf {n : ℕ} (m : ℕ) (L : List (Fin n × Bool)) (uw : ℝ × ℝ) : (Nsurf m L uw).1*(dFdw L uw.1).1+(Nsurf m L uw).2.1*(dFdw L uw.1).2.1+(Nsurf m L uw).2.2*(dFdw L uw.1).2.2=0:=by
 simp only [Nsurf,dFdw];ring
lemma Nsurf_fst_ge {n : ℕ} (m : ℕ) (L : List (Fin n × Bool)) (uw : ℝ × ℝ) : eS m/4<=(Nsurf m L uw).1:=by
 have he:=zwd m;have hv:=ztf L uw.1;simp only [Nsurf];nlinarith
noncomputable def Psi {n m : ℕ} (L : List (Fin n × Bool)) (j : Fin m) (q : E3) : E3 :=
 let uw : ℝ × ℝ:=(q.1,q.2.1);Fs L j uw+q.2.2 • Nsurf m L uw
lemma zv {n m : ℕ} (L : List (Fin n × Bool)) (j : Fin m) : ContDiff ℝ ∞ (Psi L j):=by
 unfold Psi;have h1 : ContDiff ℝ ∞ (fun q : E3=>Fs L j (q.1,q.2.1)) :=
  (zrd L j).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
 have h2 : ContDiff ℝ ∞ (fun q : E3=>Nsurf m L (q.1,q.2.1)) :=
  (zac m L).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
 exact h1.add ((contDiff_snd.comp contDiff_snd).smul h2)
set_option maxHeartbeats 4000000 in
lemma zud {n m : ℕ} (L : List (Fin n × Bool)) (j : Fin m) (uw : ℝ × ℝ) : HasFDerivAt (Fs L j) ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (dFdu m L uw)+(ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (dFdw L uw.1)) uw:=by
 have hM:=zvc L;have hV:=zxb L;have dM1 : HasDerivAt (fun t=>(MC L t).1) (deriv (fun t=>(MC L t).1) uw.1) uw.1 :=
  ((contDiff_fst.comp hM).differentiable (by simp) uw.1).hasDerivAt
 have dM2 : HasDerivAt (fun t=>(MC L t).2) (deriv (fun t=>(MC L t).2) uw.1) uw.1 :=
  ((contDiff_snd.comp hM).differentiable (by simp) uw.1).hasDerivAt
 have dV1 : HasDerivAt (fun t=>(VV L t).1) (deriv (fun t=>(VV L t).1) uw.1) uw.1 :=
  ((contDiff_fst.comp hV).differentiable (by simp) uw.1).hasDerivAt
 have dV2 : HasDerivAt (fun t=>(VV L t).2) (deriv (fun t=>(VV L t).2) uw.1) uw.1 :=
  ((contDiff_snd.comp hV).differentiable (by simp) uw.1).hasDerivAt
 have hdu : HasFDerivAt (fun p : ℝ × ℝ=>(MC L p.1).1)
  ((deriv (fun t=>(MC L t).1) uw.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) uw:=by
  exact dM1.comp_hasFDerivAt uw hasFDerivAt_fst
 have hdv1 : HasFDerivAt (fun p : ℝ × ℝ=>(VV L p.1).1)
  ((deriv (fun t=>(VV L t).1) uw.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) uw:=by
  exact dV1.comp_hasFDerivAt uw hasFDerivAt_fst
 have hc1 : HasFDerivAt (fun p : ℝ × ℝ=>(MC L p.1).1+p.2*(VV L p.1).1)
  ((deriv (fun t=>(MC L t).1) uw.1+uw.2*deriv (fun t=>(VV L t).1) uw.1) • ContinuousLinearMap.fst ℝ ℝ ℝ+(VV L uw.1).1 • ContinuousLinearMap.snd ℝ ℝ ℝ) uw:=by
  exact HasFDerivAt.congr_fderiv (hdu.add (hasFDerivAt_snd.mul hdv1)) (ContinuousLinearMap.ext fun h=>by simp <;> ring)
 have hdu2 : HasFDerivAt (fun p : ℝ × ℝ=>(MC L p.1).2)
  ((deriv (fun t=>(MC L t).2) uw.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) uw:=by
  exact dM2.comp_hasFDerivAt uw hasFDerivAt_fst
 have hdv2 : HasFDerivAt (fun p : ℝ × ℝ=>(VV L p.1).2)
  ((deriv (fun t=>(VV L t).2) uw.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) uw:=by
  exact dV2.comp_hasFDerivAt uw hasFDerivAt_fst
 have hc2 : HasFDerivAt (fun p : ℝ × ℝ=>(MC L p.1).2+p.2*(VV L p.1).2)
  ((deriv (fun t=>(MC L t).2) uw.1+uw.2*deriv (fun t=>(VV L t).2) uw.1) • ContinuousLinearMap.fst ℝ ℝ ℝ+(VV L uw.1).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) uw:=by
  exact HasFDerivAt.congr_fderiv (hdu2.add (hasFDerivAt_snd.mul hdv2)) (ContinuousLinearMap.ext fun h=>by simp <;> ring)
 have hc3 : HasFDerivAt (fun p : ℝ × ℝ=>zS m j+eS m*p.1)
  (eS m • ContinuousLinearMap.fst ℝ ℝ ℝ) uw:=by
  exact (hasFDerivAt_fst.const_mul (eS m)).const_add (zS m j)
 exact HasFDerivAt.congr_fderiv (hc1.prodMk (hc2.prodMk hc3)) (ContinuousLinearMap.ext fun h=>Prod.ext (by simp [dFdu,dFdw] <;> ring) (Prod.ext (by simp [dFdu,dFdw] <;> ring) (by simp [dFdu,dFdw] <;> ring)))
noncomputable def LPsi {n : ℕ} (m : ℕ) (L : List (Fin n × Bool)) (uw : ℝ × ℝ) : E3 →L[ℝ] E3:=((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (dFdu m L uw)) +
 (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight (dFdw L uw.1)) +
 (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight (Nsurf m L uw))
lemma LPsi_apply {n : ℕ} (m : ℕ) (L : List (Fin n × Bool)) (uw h : ℝ × ℝ) (s:ℝ) : LPsi m L uw (h.1,h.2,s)=h.1 • dFdu m L uw+h.2 • dFdw L uw.1+s • Nsurf m L uw:=rfl
set_option maxHeartbeats 4000000 in
lemma zqg {n m : ℕ} (L : List (Fin n × Bool)) (j : Fin m) (uw : ℝ × ℝ) : HasFDerivAt (Psi L j) (LPsi m L uw) (uw.1,uw.2,0):=by
 let projUW : E3 →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
   ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
 let projS : E3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
 have hF:=(zud L j uw).comp (uw.1,uw.2,(0:ℝ)) projUW.hasFDerivAt;have hN_diff : DifferentiableAt ℝ (fun q : E3=>Nsurf m L (q.1,q.2.1)) (uw.1,uw.2,0) :=
  ((zac m L).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).differentiable
   (by simp) _
 have hSN:=projS.hasFDerivAt.smul hN_diff.hasFDerivAt;have hsum:=hF.add hSN;refine HasFDerivAt.congr_fderiv hsum (ContinuousLinearMap.ext fun h => ?_)
 simp [LPsi,projUW,projS] <;> abel
set_option maxHeartbeats 4000000 in
lemma zrc {n m : ℕ} (L : List (Fin n × Bool)) (j : Fin m) (q : E3) : HasFDerivAt (Psi L j) (LPsi m L (q.1,q.2.1)+q.2.2 • (fderiv ℝ (fun p : E3=>Nsurf m L (p.1,p.2.1)) q)) q:=by
 let projUW : E3 →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
   ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
 let projS : E3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
 have hF:=(zud L j (q.1,q.2.1)).comp q projUW.hasFDerivAt;have hN_diff : DifferentiableAt ℝ (fun p : E3=>Nsurf m L (p.1,p.2.1)) q :=
  ((zac m L).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).differentiable
   (by simp) _
 have hSN:=projS.hasFDerivAt.smul hN_diff.hasFDerivAt;refine HasFDerivAt.congr_fderiv (hF.add hSN) (ContinuousLinearMap.ext fun h => ?_)
 simp [LPsi,projUW,projS] <;> abel
def Duw : Set (ℝ × ℝ):={ p | p.1^2+p.2^2<=6/5 }
set_option maxHeartbeats 4000000 in
lemma convex_Duw : Convex ℝ Duw:=by
 intro x hx y hy a b ha hb hab;simp only [Duw,mem_setOf_eq,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul] at hx hy ⊢;obtain rfl : b=1-a:=by linarith
 nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.1-y.1)),mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.2-y.2)),mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb]
set_option maxHeartbeats 4000000 in
lemma zvd : IsCompact Duw:=by
 have hsub : Duw ⊆ Icc (-2:ℝ) 2 ×ˢ Icc (-2:ℝ) 2:=by
  intro p hp;have hp : p.1^2+p.2^2<=6/5:=hp;have h1 : p.1^2<=6/5:=by linarith [hp,sq_nonneg p.2]
  have h2 : p.2^2<=6/5:=by linarith [hp,sq_nonneg p.1]
  constructor <;> constructor <;> nlinarith
 have hcl : IsClosed Duw:=isClosed_le (by fun_prop) continuous_const;exact ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl hsub)
set_option maxHeartbeats 4000000 in
lemma zlf {n : ℕ} (m : ℕ) (L : List (Fin n × Bool)) : ∃ c₀ : ℝ,0 < c₀ /\ ∃ B_N : ℝ,1<=B_N ∧ (∀ uw ∈ Duw,‖dFdu m L uw‖ <= B_N /\ ‖dFdw L uw.1‖ <= B_N /\ ‖Nsurf m L uw‖ <= B_N) ∧
 (∀ uw ∈ Duw,∀ h : E3,c₀*‖h‖ <= ‖LPsi m L uw h‖):=by
 have hcompact:=zvd;have hne : Duw.Nonempty:=⟨(0,0),by norm_num [Duw]⟩
 obtain ⟨B1,hB1⟩:=hcompact.exists_bound_of_continuousOn
  ((zxd m L).continuous.continuousOn)
 obtain ⟨B2,hB2⟩:=hcompact.exists_bound_of_continuousOn (f:=fun uw : ℝ × ℝ=>dFdw L uw.1)
  (by have hv : Continuous (fun uw : ℝ × ℝ=>VV L uw.1):=(zxb L).continuous.comp continuous_fst
      exact (hv.fst.prodMk (hv.snd.prodMk continuous_const)).continuousOn)
 obtain ⟨B3,hB3⟩:=hcompact.exists_bound_of_continuousOn
  ((zac m L).continuous.continuousOn)
 let B_N:=max 1 (max B1 (max B2 B3));have hBN1 : 1<=B_N:=le_max_left _ _;have hB_bound : ∀ uw ∈ Duw,‖dFdu m L uw‖ <= B_N /\ ‖dFdw L uw.1‖ <= B_N /\ ‖Nsurf m L uw‖ <= B_N:=by
  intro uw huw;refine ⟨(hB1 uw huw).trans (le_trans (le_max_left _ _) (le_max_right _ _)),?_,(hB3 uw huw).trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))⟩
  have h2 : ‖((VV L uw.1).1,((VV L uw.1).2,(0:ℝ)))‖ = ‖dFdw L uw.1‖ := rfl;exact (hB2 uw huw).trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
 let heps:=zwd m;let cs : ℝ:=3*B_N/(eS m/4)^2;let cu : ℝ:=(1+cs*B_N)/eS m;let cw : ℝ:=4*(1+cu*B_N+cs*B_N);have hcs_pos : 0 < cs:=by positivity
 have hcu_pos : 0 < cu:=by positivity
 have hcw_pos : 0 < cw:=by positivity
 let c₀ : ℝ:=(max cs (max cu cw))⁻¹;have hc₀_pos : 0 < c₀:=inv_pos.mpr (lt_max_of_lt_left hcs_pos);refine ⟨c₀,hc₀_pos,B_N,hBN1,hB_bound,fun uw huw h => ?_⟩
 rcases hB_bound uw huw with ⟨hdu,hdw,hN⟩
 let y:=LPsi m L uw h;have hy_def : y=h.1 • dFdu m L uw+h.2.1 • dFdw L uw.1+h.2.2 • Nsurf m L uw:=rfl;have hN_fst : eS m/4<=(Nsurf m L uw).1:=Nsurf_fst_ge m L uw;have hN_sq : (eS m/4)^2 ≤
  (Nsurf m L uw).1^2+(Nsurf m L uw).2.1^2+(Nsurf m L uw).2.2^2:=by
  have h1 : (eS m/4)^2<=(Nsurf m L uw).1^2 :=
   pow_le_pow_left₀ (by positivity) hN_fst 2
  linarith [sq_nonneg (Nsurf m L uw).2.1,sq_nonneg (Nsurf m L uw).2.2]
 have hdot : y.1*(Nsurf m L uw).1+y.2.1*(Nsurf m L uw).2.1+y.2.2*(Nsurf m L uw).2.2=h.2.2*((Nsurf m L uw).1^2+(Nsurf m L uw).2.1^2+(Nsurf m L uw).2.2^2):=by
  have h1:=zag m L uw;have h2:=zzf m L uw;simp only [hy_def,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];first | linear_combination h.1*h1+h.2.1*h2 | nlinarith
 have hy1 : |y.1| <= ‖y‖ := by rw [Prod.norm_def];exact (Real.norm_eq_abs y.1).symm ▸ le_max_left _ _
 have hy2 : |y.2.1| <= ‖y‖ := by
  rw [Prod.norm_def,Prod.norm_def];exact (Real.norm_eq_abs y.2.1).symm ▸ le_trans (le_max_left _ _) (le_max_right _ _)
 have hy3 : |y.2.2| <= ‖y‖ := by
  rw [Prod.norm_def,Prod.norm_def];exact (Real.norm_eq_abs y.2.2).symm ▸ le_trans (le_max_right _ _) (le_max_right _ _)
 have hN1 : |(Nsurf m L uw).1| <= B_N:=by
  have : ‖(Nsurf m L uw).1‖ <= ‖Nsurf m L uw‖ := by rw [Prod.norm_def];exact le_max_left _ _
  exact (Real.norm_eq_abs _).symm ▸ this.trans hN
 have hN2 : |(Nsurf m L uw).2.1| <= B_N:=by
  have : ‖(Nsurf m L uw).2.1‖ <= ‖Nsurf m L uw‖ := by rw [Prod.norm_def,Prod.norm_def];exact le_trans (le_max_left _ _) (le_max_right _ _)
  exact (Real.norm_eq_abs _).symm ▸ this.trans hN
 have hN3 : |(Nsurf m L uw).2.2| <= B_N:=by
  have : ‖(Nsurf m L uw).2.2‖ <= ‖Nsurf m L uw‖ := by rw [Prod.norm_def,Prod.norm_def];exact le_trans (le_max_right _ _) (le_max_right _ _)
  exact (Real.norm_eq_abs _).symm ▸ this.trans hN
 have hs_bd : |h.2.2| <= cs*‖y‖ := by
  have habs_dot : |y.1*(Nsurf m L uw).1+y.2.1*(Nsurf m L uw).2.1+y.2.2*(Nsurf m L uw).2.2| ≤
   3*B_N*‖y‖ := by
   calc |y.1*(Nsurf m L uw).1+y.2.1*(Nsurf m L uw).2.1+y.2.2*(Nsurf m L uw).2.2|
    <= |y.1*(Nsurf m L uw).1+y.2.1*(Nsurf m L uw).2.1|+|y.2.2*(Nsurf m L uw).2.2| := abs_add_le _ _
    _<=(|y.1*(Nsurf m L uw).1|+|y.2.1*(Nsurf m L uw).2.1|)+|y.2.2*(Nsurf m L uw).2.2| := by gcongr;exact abs_add_le _ _
    _=(|y.1| * |(Nsurf m L uw).1|+|y.2.1| * |(Nsurf m L uw).2.1|)+|y.2.2| * |(Nsurf m L uw).2.2| := by simp only [abs_mul]
    _<=(‖y‖ * B_N+‖y‖ * B_N)+‖y‖ * B_N:=by gcongr
    _=3*B_N*‖y‖ := by ring
  rw [hdot,abs_mul,abs_of_pos (lt_of_lt_of_le (by positivity : 0 < (eS m/4)^2) hN_sq)] at habs_dot;have hmul : |h.2.2| * (eS m/4)^2<=3*B_N*‖y‖ := by exact (mul_le_mul_of_nonneg_left hN_sq (abs_nonneg h.2.2)).trans habs_dot
  change |h.2.2| <= 3*B_N/(eS m/4)^2*‖y‖
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)];linarith
 have hu_bd : |h.1| <= cu*‖y‖ := by
  have hz_eq : h.1*eS m=y.2.2-h.2.2*(Nsurf m L uw).2.2:=by
   simp only [hy_def,dFdu,dFdw,Prod.snd_add,Prod.smul_snd,smul_eq_mul,mul_zero,add_zero];ring
  have heps_mul : |h.1| * eS m<=(1+cs*B_N)*‖y‖ := by
   rw [← abs_of_pos heps,<- abs_mul,hz_eq]
   calc |y.2.2-h.2.2*(Nsurf m L uw).2.2|
    <= |y.2.2|+|h.2.2| * |(Nsurf m L uw).2.2| := by simpa [abs_mul] using abs_sub y.2.2 (h.2.2*(Nsurf m L uw).2.2)
    _<=‖y‖ + (cs*‖y‖)*B_N:=by gcongr
    _=(1+cs*B_N)*‖y‖ := by ring
  unfold cu;rw [div_mul_eq_mul_div,le_div_iff₀ heps];exact heps_mul
 have hw_bd : |h.2.1| <= cw*‖y‖ := by
  have hw_eq : h.2.1*(VV L uw.1).2=y.2.1-h.1*(dFdu m L uw).2.1-h.2.2*(Nsurf m L uw).2.1:=by
   simp only [hy_def,dFdw,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring
  have hvy_abs : 1/4 <= |(VV L uw.1).2| := by
   have hv:=ztf L uw.1;rw [abs_of_neg (by linarith)];linarith
  have hdu2 : |(dFdu m L uw).2.1| <= B_N:=by
   have : ‖(dFdu m L uw).2.1‖ <= ‖dFdu m L uw‖ := by rw [Prod.norm_def,Prod.norm_def];exact le_trans (le_max_left _ _) (le_max_right _ _)
   exact (Real.norm_eq_abs _).symm ▸ this.trans hdu
  have hmul : |h.2.1| * (1/4)<=(1+cu*B_N+cs*B_N)*‖y‖ := by
   calc |h.2.1| * (1/4)
    <= |h.2.1| * |(VV L uw.1).2| := mul_le_mul_of_nonneg_left hvy_abs (abs_nonneg _)
    _ = |h.2.1*(VV L uw.1).2| := (abs_mul _ _).symm
    _ = |y.2.1-h.1*(dFdu m L uw).2.1-h.2.2*(Nsurf m L uw).2.1| := by rw [hw_eq]
    _ <= |y.2.1|+|h.1| * |(dFdu m L uw).2.1|+|h.2.2| * |(Nsurf m L uw).2.1| := by
     have t1:=abs_sub (y.2.1-h.1*(dFdu m L uw).2.1) (h.2.2*(Nsurf m L uw).2.1);have t2:=abs_sub y.2.1 (h.1*(dFdu m L uw).2.1);simp only [abs_mul] at t1 t2;linarith
    _<=‖y‖ + (cu*‖y‖)*B_N+(cs*‖y‖)*B_N:=by gcongr
    _=(1+cu*B_N+cs*B_N)*‖y‖ := by ring
  unfold cw;linarith
 have hnorm_le : ‖h‖ <= max cs (max cu cw)*‖y‖ := by
  have h1 : |h.1| <= max cs (max cu cw)*‖y‖ :=
   hu_bd.trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (norm_nonneg _))
  have h2 : |h.2.1| <= max cs (max cu cw)*‖y‖ :=
   hw_bd.trans (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (norm_nonneg _))
  have h3 : |h.2.2| <= max cs (max cu cw)*‖y‖ :=
   hs_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs];exact max_le h1 (max_le h2 h3)
 rw [show c₀=(max cs (max cu cw))⁻¹ from rfl,inv_mul_le_iff₀ (lt_max_of_lt_left hcs_pos)];exact hnorm_le
structure HT {n m : ℕ} (L : List (Fin n × Bool)) (j : Fin m) where
 sigma : ℝ
 sigma_pos : 0 < sigma
 sigma_le : sigma<=1/4
 W : Set E3
 W_eq : W = { q : E3 | q.1^2+q.2.1^2 < 11/10 /\ |q.2.2| < sigma }
 isOpen_W : IsOpen W
 Omega : Set E3
 Omega_eq : Omega=Psi L j '' W
 isOpen_Omega : IsOpen Omega
 inv : E3 -> E3
 inv_contDiffOn : ContDiffOn ℝ ∞ inv Omega
 inv_mem_W : ∀ y ∈ Omega,inv y ∈ W
 left_inv : ∀ q ∈ W,inv (Psi L j q)=q
 right_inv : ∀ y ∈ Omega,Psi L j (inv y)=y
 fderiv_inj : ∀ q ∈ W,Function.Injective (fderiv ℝ (Psi L j) q)
 slab_z : ∀ q ∈ W,|q.2.2| <= sigma -> |((Psi L j q).2.2)-zS m j| < 1/(3*((m:ℝ)+1))
 normal_shift_xy : ∀ q : E3,q.1^2+q.2.1^2<=6/5 -> |q.2.2| <= sigma →
  ‖q.2.2 • Nsurf m L (q.1,q.2.1)‖ <= 1/20
set_option maxHeartbeats 4000000 in
lemma zdf {n m : ℕ} (L : List (Fin n × Bool)) (j : Fin m) : Nonempty (HT L j):=by
 classical
 obtain ⟨c₀,hc₀_pos,B_N,hBN1,hB_bound,hLPsi_lb⟩:=zlf m L;let D_box : Set (ℝ × ℝ):=Icc (-2:ℝ) 2 ×ˢ Icc (-2:ℝ) 2;have hD_sub : Duw ⊆ D_box:=by
  intro p hp;have hp : p.1^2+p.2^2<=6/5:=hp;have h1 : p.1^2<=6/5:=by linarith [hp,sq_nonneg p.2]
  have h2 : p.2^2<=6/5:=by linarith [hp,sq_nonneg p.1]
  constructor <;> constructor <;> nlinarith
 have hL_cont : ContDiff ℝ ∞ (LPsi m L):=by
  unfold LPsi;have hd:=zxd m L;have hv:=zxb L;have hw : ContDiff ℝ ∞ (fun uw : ℝ × ℝ=>dFdw L uw.1) :=
   ((contDiff_fst.comp (hv.comp contDiff_fst)).prodMk ((contDiff_snd.comp (hv.comp contDiff_fst)).prodMk contDiff_const))
  have hN:=zac m L;have hc1 : ContDiff ℝ ∞ (fun uw : ℝ × ℝ=>(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (dFdu m L uw)) :=
   ContDiff.smulRight contDiff_const hd
  have hc2 : ContDiff ℝ ∞ (fun uw : ℝ × ℝ=>((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight (dFdw L uw.1)) :=
   ContDiff.smulRight contDiff_const hw
  have hc3 : ContDiff ℝ ∞ (fun uw : ℝ × ℝ=>((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight (Nsurf m L uw)) :=
   ContDiff.smulRight contDiff_const hN
  exact (hc1.add hc2).add hc3
 obtain ⟨K_L,hK_L⟩:=(hL_cont.contDiffOn).exists_lipschitzOnWith (by simp)
  ((convex_Icc (-2:ℝ) 2).prod (convex_Icc (-2:ℝ) 2)) (isCompact_Icc.prod isCompact_Icc)
 obtain ⟨K_M,hK_M⟩:=((zvc L).contDiffOn).exists_lipschitzOnWith (by simp)
  (convex_Icc (-2:ℝ) 2) isCompact_Icc
 obtain ⟨K_V,hK_V⟩:=((zxb L).contDiffOn).exists_lipschitzOnWith (by simp)
  (convex_Icc (-2:ℝ) 2) isCompact_Icc
 let Nfn : E3 -> E3:=fun q=>Nsurf m L (q.1,q.2.1);have hNfn_cont : ContDiff ℝ ∞ Nfn :=
  (zac m L).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
 have hNfn_df_cont : Continuous (fun q : E3 => ‖fderiv ℝ Nfn q‖) :=
  continuous_norm.comp (hNfn_cont.continuous_fderiv (by simp))
 have hDuw0_comp : IsCompact (Duw ×ˢ ({(0:ℝ)} : Set ℝ)) :=
  zvd.prod isCompact_singleton
 let Duw_box : Set E3:={ q : E3 | (q.1,q.2.1) ∈ Duw /\ |q.2.2| <= 1 };have hDuw_box_comp : IsCompact Duw_box:=by
  have hsub : Duw_box ⊆ Icc (-2:ℝ) 2 ×ˢ (Icc (-2:ℝ) 2 ×ˢ Icc (-1:ℝ) 1):=by
   rintro q ⟨hq1,hq2⟩;have hsub1:=hD_sub hq1;exact ⟨hsub1.1,hsub1.2,abs_le.mp hq2⟩
  have hcl : IsClosed Duw_box :=
   (zvd.isClosed.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).inter
    (isClosed_le (continuous_abs.comp (continuous_snd.comp continuous_snd)) continuous_const)
  exact ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset hcl hsub)
 obtain ⟨K_N0,hK_N⟩:=hDuw_box_comp.exists_bound_of_continuousOn hNfn_df_cont.continuousOn;let K_N:=max 1 K_N0;have hKN_pos : 0 < K_N:=by positivity
 let C_u:=2*B_N/eS m;let C_w:=4*(C_u*(K_M+2*K_V)+2*B_N);let C_dist:=max C_u (max C_w 2)+1;have hC_dist_pos : 0 < C_dist:=by positivity
 let sigma:=min (1/4) (min (min (eS m/(10*B_N)) (1/(20*B_N))) (c₀/(4*((K_L:ℝ)*C_dist+K_N))));have heps:=zwd m;have hsig_pos : 0 < sigma:=by
  refine lt_min (by norm_num) (lt_min (lt_min (by positivity) (by positivity)) ?_)
  have hKpos : 0 < (K_L:ℝ)*C_dist+K_N:=by positivity
  exact div_pos hc₀_pos (by positivity)
 have hsig_le14 : sigma<=1/4:=min_le_left _ _;have hsig_eps : sigma*B_N<=eS m/10:=by
  have h1 : sigma<=eS m/(10*B_N) :=
   (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have : sigma*B_N<=(eS m/(10*B_N))*B_N:=mul_le_mul_of_nonneg_right h1 (by positivity);rwa [div_mul_eq_mul_div,mul_div_mul_right _ _ (by positivity : B_N ≠ 0)] at this
 have hsig_20 : sigma*B_N<=1/20:=by
  have h1 : sigma<=1/(20*B_N) :=
   (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have : sigma*B_N<=(1/(20*B_N))*B_N:=mul_le_mul_of_nonneg_right h1 (by positivity)
  have hBne : B_N ≠ 0:=by positivity
  have e20 : (1/(20*B_N))*B_N=1/20:=by field_simp
  rwa [e20] at this
 have hsig_lip : sigma*((K_L:ℝ)*C_dist+K_N)<=c₀/4:=by
  have h1 : sigma<=c₀/(4*((K_L:ℝ)*C_dist+K_N)) :=
   (min_le_right _ _).trans (min_le_right _ _)
  have hKpos : 0 < (K_L:ℝ)*C_dist+K_N:=by positivity
  calc sigma*((K_L:ℝ)*C_dist+K_N)
   <= (c₀/(4*((K_L:ℝ)*C_dist+K_N)))*((K_L:ℝ)*C_dist+K_N) :=
    mul_le_mul_of_nonneg_right h1 hKpos.le
   _=c₀/4:=by field_simp [hKpos.ne']
 have hsig_K : sigma*K_N<=c₀/4:=by
  have : K_N<=(K_L:ℝ)*C_dist+K_N:=by
   have : 0<=(K_L:ℝ)*C_dist:=by positivity
   linarith
  exact (mul_le_mul_of_nonneg_left this hsig_pos.le).trans hsig_lip
 let W_big : Set E3:={ q : E3 | (q.1,q.2.1) ∈ Duw /\ |q.2.2| <= sigma };have hfderiv_lb : ∀ q ∈ W_big,∀ h : E3,(c₀/2)*‖h‖ <= ‖fderiv ℝ (Psi L j) q h‖ := by
  intro q hq h;have hfd:=(zrc L j q).fderiv;rw [hfd];have hL:=hLPsi_lb (q.1,q.2.1) hq.1 h;have hq_box : q ∈ Duw_box:=⟨hq.1,hq.2.trans (hsig_le14.trans (by norm_num))⟩
  have hN_bd : ‖fderiv ℝ Nfn q‖ <= K_N:=((norm_norm _).symm.le.trans (hK_N q hq_box)).trans (le_max_right _ _);have hrem : ‖(q.2.2 • fderiv ℝ Nfn q) h‖ <= (c₀/4)*‖h‖ := by
   calc ‖(q.2.2 • fderiv ℝ Nfn q) h‖
    = |q.2.2| * ‖fderiv ℝ Nfn q h‖ := by rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs]
    _<=sigma*(‖fderiv ℝ Nfn q‖ * ‖h‖):=by gcongr;exact hq.2;exact ContinuousLinearMap.le_opNorm _ _
    _<=sigma*(K_N*‖h‖):=by gcongr
    _=(sigma*K_N)*‖h‖ := by ring
    _<=(c₀/4)*‖h‖ := by gcongr
  have htri:=norm_sub_le_norm_add (LPsi m L (q.1,q.2.1) h) ((q.2.2 • fderiv ℝ Nfn q) h);rw [← ContinuousLinearMap.add_apply] at htri
  have hh0:=mul_nonneg hc₀_pos.le (norm_nonneg h)
  change (c₀/2)*‖h‖ <= ‖(LPsi m L (q.1,q.2.1)+q.2.2 • fderiv ℝ Nfn q) h‖
  linarith
 have hPsi_inj_Wbig : Set.InjOn (Psi L j) W_big:=by
  intro q₁ hq₁ q₂ hq₂ heq;have huw₁:=hB_bound (q₁.1,q₁.2.1) hq₁.1;have huw₂:=hB_bound (q₂.1,q₂.2.1) hq₂.1;have hz_eq : (Psi L j q₁).2.2=(Psi L j q₂).2.2:=by rw [heq]
  have hN1_z : |(Nsurf m L (q₁.1,q₁.2.1)).2.2| <= B_N:=by
   have : ‖(Nsurf m L (q₁.1,q₁.2.1)).2.2‖ <= ‖Nsurf m L (q₁.1,q₁.2.1)‖ := by rw [Prod.norm_def,Prod.norm_def];exact le_trans (le_max_right _ _) (le_max_right _ _)
   exact (Real.norm_eq_abs _).symm ▸ this.trans huw₁.2.2
  have hN2_z : |(Nsurf m L (q₂.1,q₂.2.1)).2.2| <= B_N:=by
   have : ‖(Nsurf m L (q₂.1,q₂.2.1)).2.2‖ <= ‖Nsurf m L (q₂.1,q₂.2.1)‖ := by rw [Prod.norm_def,Prod.norm_def];exact le_trans (le_max_right _ _) (le_max_right _ _)
   exact (Real.norm_eq_abs _).symm ▸ this.trans huw₂.2.2
  have hu_diff : |q₁.1-q₂.1| <= C_u*sigma:=by
   have h1 : eS m*(q₁.1-q₂.1)=q₂.2.2*(Nsurf m L (q₂.1,q₂.2.1)).2.2-q₁.2.2*(Nsurf m L (q₁.1,q₁.2.1)).2.2:=by
    simp only [Psi,Fs,Prod.snd_add,Prod.smul_snd,smul_eq_mul] at hz_eq;linarith
   have h2 : eS m*|q₁.1-q₂.1| <= 2*B_N*sigma:=by
    rw [← abs_of_pos heps,<- abs_mul,h1]
    calc |q₂.2.2*(Nsurf m L (q₂.1,q₂.2.1)).2.2-q₁.2.2*(Nsurf m L (q₁.1,q₁.2.1)).2.2|
     <= |q₂.2.2| * |(Nsurf m L (q₂.1,q₂.2.1)).2.2| +
      |q₁.2.2| * |(Nsurf m L (q₁.1,q₁.2.1)).2.2| := by rw [sub_eq_add_neg];exact (abs_add_le _ _).trans_eq (by rw [abs_neg,abs_mul,abs_mul])
     _<=sigma*B_N+sigma*B_N:=by gcongr;exact hq₂.2;exact hq₁.2
     _=2*B_N*sigma:=by ring
   unfold C_u;rw [div_mul_eq_mul_div,le_div_iff₀ heps];linarith
  have hq₁_Icc : q₁.1 ∈ Icc (-2:ℝ) 2:=(hD_sub hq₁.1).1;have hq₂_Icc : q₂.1 ∈ Icc (-2:ℝ) 2:=(hD_sub hq₂.1).1;have hq₂_w : |q₂.2.1| <= 2:=by
   have:=(hD_sub hq₂.1).2;exact abs_le.mpr ⟨this.1,this.2⟩
  have hM_diff : |(MC L q₁.1).2-(MC L q₂.1).2| <= K_M*|q₁.1-q₂.1| := by
   have hlip:=hK_M.dist_le_mul q₁.1 hq₁_Icc q₂.1 hq₂_Icc;have hdy : |(MC L q₁.1).2-(MC L q₂.1).2| <= dist (MC L q₁.1) (MC L q₂.1):=by rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq];exact le_max_right _ _
   exact hdy.trans (hlip.trans_eq (by rw [Real.dist_eq]))
  have hV_diff : |(VV L q₁.1).2-(VV L q₂.1).2| <= K_V*|q₁.1-q₂.1| := by
   have hlip:=hK_V.dist_le_mul q₁.1 hq₁_Icc q₂.1 hq₂_Icc;have hdy : |(VV L q₁.1).2-(VV L q₂.1).2| <= dist (VV L q₁.1) (VV L q₂.1):=by rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq];exact le_max_right _ _
   exact hdy.trans (hlip.trans_eq (by rw [Real.dist_eq]))
  have hy_eq : (Psi L j q₁).2.1=(Psi L j q₂).2.1:=by rw [heq]
  have hw_diff : |q₁.2.1-q₂.2.1| <= C_w*sigma:=by
   have h1 : (q₁.2.1-q₂.2.1)*(VV L q₁.1).2=((MC L q₂.1).2-(MC L q₁.1).2)+q₂.2.1*((VV L q₂.1).2-(VV L q₁.1).2)+(q₂.2.2*(Nsurf m L (q₂.1,q₂.2.1)).2.1-q₁.2.2*(Nsurf m L (q₁.1,q₁.2.1)).2.1):=by
    simp only [Psi,Fs,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hy_eq;linarith
   have hvy : 1/4 <= |(VV L q₁.1).2| := by
    have:=ztf L q₁.1;rw [abs_of_neg (by linarith)];linarith
   have hN1_y : |(Nsurf m L (q₁.1,q₁.2.1)).2.1| <= B_N:=by
    have : ‖(Nsurf m L (q₁.1,q₁.2.1)).2.1‖ <= ‖Nsurf m L (q₁.1,q₁.2.1)‖ := by rw [Prod.norm_def,Prod.norm_def];exact le_trans (le_max_left _ _) (le_max_right _ _)
    exact (Real.norm_eq_abs _).symm ▸ this.trans huw₁.2.2
   have hN2_y : |(Nsurf m L (q₂.1,q₂.2.1)).2.1| <= B_N:=by
    have : ‖(Nsurf m L (q₂.1,q₂.2.1)).2.1‖ <= ‖Nsurf m L (q₂.1,q₂.2.1)‖ := by rw [Prod.norm_def,Prod.norm_def];exact le_trans (le_max_left _ _) (le_max_right _ _)
    exact (Real.norm_eq_abs _).symm ▸ this.trans huw₂.2.2
   have hbound : |q₁.2.1-q₂.2.1| * (1/4)<=(C_u*(K_M+2*K_V)+2*B_N)*sigma:=by
    calc |q₁.2.1-q₂.2.1| * (1/4)
     <= |q₁.2.1-q₂.2.1| * |(VV L q₁.1).2| := mul_le_mul_of_nonneg_left hvy (abs_nonneg _)
     _ = |(q₁.2.1-q₂.2.1)*(VV L q₁.1).2| := (abs_mul _ _).symm
     _ = |((MC L q₂.1).2-(MC L q₁.1).2)+q₂.2.1*((VV L q₂.1).2-(VV L q₁.1).2)+(q₂.2.2*(Nsurf m L (q₂.1,q₂.2.1)).2.1-q₁.2.2*(Nsurf m L (q₁.1,q₁.2.1)).2.1)| := by
      rw [h1]
     _ <= |(MC L q₁.1).2-(MC L q₂.1).2|+|q₂.2.1| * |(VV L q₁.1).2-(VV L q₂.1).2|+(|q₂.2.2| * |(Nsurf m L (q₂.1,q₂.2.1)).2.1|+|q₁.2.2| * |(Nsurf m L (q₁.1,q₁.2.1)).2.1|):=by
      have a1:=abs_add_le ((MC L q₂.1).2-(MC L q₁.1).2+q₂.2.1*((VV L q₂.1).2-(VV L q₁.1).2))
       (q₂.2.2*(Nsurf m L (q₂.1,q₂.2.1)).2.1-q₁.2.2*(Nsurf m L (q₁.1,q₁.2.1)).2.1)
      have a2:=abs_add_le ((MC L q₂.1).2-(MC L q₁.1).2)
       (q₂.2.1*((VV L q₂.1).2-(VV L q₁.1).2))
      have a3:=abs_sub (q₂.2.2*(Nsurf m L (q₂.1,q₂.2.1)).2.1)
       (q₁.2.2*(Nsurf m L (q₁.1,q₁.2.1)).2.1)
      rw [abs_sub_comm (MC L q₂.1).2,abs_mul,abs_sub_comm (VV L q₂.1).2] at a2;rw [abs_mul,abs_mul] at a3;linarith
     _<=K_M*|q₁.1-q₂.1|+2*(K_V*|q₁.1-q₂.1|)+(sigma*B_N+sigma*B_N):=by gcongr;exact hq₂.2;exact hq₁.2
     _=(K_M+2*K_V)*|q₁.1-q₂.1|+2*B_N*sigma:=by ring
     _<=(K_M+2*K_V)*(C_u*sigma)+2*B_N*sigma:=by gcongr
     _=(C_u*(K_M+2*K_V)+2*B_N)*sigma:=by ring
   unfold C_w;linarith
  have hs_diff : |q₁.2.2-q₂.2.2| <= 2*sigma:=by
   have:=abs_sub q₁.2.2 q₂.2.2;linarith [hq₁.2,hq₂.2]
  have hnorm_diff : ‖q₁-q₂‖ <= C_dist*sigma:=by
   have h1 : |q₁.1-q₂.1| <= C_dist*sigma :=
    hu_diff.trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (by linarith [le_refl C_dist])) hsig_pos.le)
   have h2 : |q₁.2.1-q₂.2.1| <= C_dist*sigma :=
    hw_diff.trans (mul_le_mul_of_nonneg_right (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (by linarith [le_refl C_dist])) hsig_pos.le)
   have h3 : |q₁.2.2-q₂.2.2| <= C_dist*sigma :=
    hs_diff.trans (mul_le_mul_of_nonneg_right (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (by linarith [le_refl C_dist])) hsig_pos.le)
   change max |q₁.1-q₂.1| (max |q₁.2.1-q₂.2.1| |q₁.2.2-q₂.2.2|)<=C_dist*sigma;exact max_le h1 (max_le h2 h3)
  let L₀:=LPsi m L (q₂.1,q₂.2.1);let g:=fun q : E3=>Psi L j q-L₀ q;let S:=W_big ∩ Metric.closedBall q₂ (C_dist*sigma);have hWbig_conv : Convex ℝ W_big:=by
   intro a ha b hb u v hu hv huv;exact ⟨convex_Duw ha.1 hb.1 hu hv huv,by
    simp only [Prod.smul_snd,Prod.snd_add,smul_eq_mul]
    calc |u*a.2.2+v*b.2.2| <= u*|a.2.2|+v*|b.2.2| := (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hv])
     _<=u*sigma+v*sigma:=by gcongr;exact ha.2;exact hb.2
     _=sigma:=by rw [← add_mul,huv,one_mul]⟩
  have hS_conv : Convex ℝ S:=hWbig_conv.inter (convex_closedBall q₂ (C_dist*sigma));have hq₁_S : q₁ ∈ S:=⟨hq₁,Metric.mem_closedBall.mpr (by rw [dist_eq_norm];exact hnorm_diff)⟩
  have hq₂_S : q₂ ∈ S:=⟨hq₂,Metric.mem_closedBall.mpr (by rw [dist_self];positivity)⟩
  have hg_diff : ∀ q ∈ S,DifferentiableAt ℝ g q:=fun q _ =>
   ((zv L j).differentiable (by simp) q).sub L₀.differentiableAt
  have hg_bound : ∀ q ∈ S,‖fderiv ℝ g q‖ <= c₀/2:=by
   intro q hq;have hfd_g : fderiv ℝ g q=(LPsi m L (q.1,q.2.1)-L₀)+q.2.2 • (fderiv ℝ Nfn q):=by
    have hg_has : HasFDerivAt g
     ((LPsi m L (q.1,q.2.1)+q.2.2 • (fderiv ℝ Nfn q))-L₀) q :=
     (zrc L j q).sub L₀.hasFDerivAt
    rw [hg_has.fderiv];abel
   rw [hfd_g];have hL_diff : ‖LPsi m L (q.1,q.2.1)-L₀‖ <= (K_L:ℝ)*(C_dist*sigma):=by
    have hlip:=hK_L.dist_le_mul (q.1,q.2.1) (hD_sub hq.1.1) (q₂.1,q₂.2.1) (hD_sub hq₂.1);have hdist_uw : dist (q.1,q.2.1) (q₂.1,q₂.2.1)<=C_dist*sigma:=by
     have hd:=Metric.mem_closedBall.mp hq.2;rw [dist_eq_norm] at hd;rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq];have h1 : |q.1-q₂.1| <= ‖q-q₂‖ := by rw [Prod.norm_def];exact le_max_left _ _
     have h2 : |q.2.1-q₂.2.1| <= ‖q-q₂‖ := by rw [Prod.norm_def,Prod.norm_def];exact le_trans (le_max_left _ _) (le_max_right _ _)
     exact (max_le h1 h2).trans hd
    rw [← dist_eq_norm];exact hlip.trans (mul_le_mul_of_nonneg_left hdist_uw (by positivity))
   have hN_term : ‖q.2.2 • fderiv ℝ Nfn q‖ <= sigma*K_N:=by
    rw [norm_smul,Real.norm_eq_abs];have hq_box : q ∈ Duw_box:=⟨hq.1.1,hq.1.2.trans (hsig_le14.trans (by norm_num))⟩;exact mul_le_mul hq.1.2 (((norm_norm _).symm.le.trans (hK_N q hq_box)).trans (le_max_right _ _)) (norm_nonneg _) hsig_pos.le
   calc ‖(LPsi m L (q.1,q.2.1)-L₀)+q.2.2 • fderiv ℝ Nfn q‖
    <= ‖LPsi m L (q.1,q.2.1)-L₀‖ + ‖q.2.2 • fderiv ℝ Nfn q‖ := norm_add_le _ _
    _<=(K_L:ℝ)*(C_dist*sigma)+sigma*K_N:=add_le_add hL_diff hN_term
    _=sigma*((K_L:ℝ)*C_dist+K_N):=by ring
    _<=c₀/4:=hsig_lip
    _<=c₀/2:=by linarith
  have hmvt:=hS_conv.norm_image_sub_le_of_norm_fderiv_le hg_diff hg_bound hq₂_S hq₁_S;have hlhs : g q₁-g q₂ = -L₀ (q₁-q₂):=by
   simp only [g,heq,map_sub];abel
  rw [hlhs,norm_neg] at hmvt;have hlb:=hLPsi_lb (q₂.1,q₂.2.1) hq₂.1 (q₁-q₂);have hnorm0 : ‖q₁-q₂‖ <= 0:=by
   by_contra hpos
   have hm:=mul_pos hc₀_pos (not_le.mp hpos);change _<=‖L₀ (q₁-q₂)‖ at hlb;linarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)
 let W : Set E3:={ q : E3 | q.1^2+q.2.1^2 < 11/10 /\ |q.2.2| < sigma };have hW_open : IsOpen W:=by
  have a1 : IsOpen { q : E3 | q.1^2+q.2.1^2 < 11/10 }:=isOpen_lt (by fun_prop) continuous_const
  have a2 : IsOpen { q : E3 | |q.2.2| < sigma }:=isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_snd)) continuous_const
  exact a1.inter a2
 have hW_sub : W ⊆ W_big:=fun q hq=>⟨hq.1.le.trans (by norm_num),hq.2.le⟩;have hfinj : ∀ q ∈ W,Function.Injective (fderiv ℝ (Psi L j) q):=by
  intro q hq h₁ h₂ heq;have hsub : h₁-h₂=0:=by
   have:=hfderiv_lb q (hW_sub hq) (h₁-h₂);rw [map_sub,heq,sub_self,norm_zero] at this;exact norm_le_zero_iff.mp (by by_contra hpos;have hm:=mul_pos hc₀_pos (not_le.mp hpos);linarith)
  exact sub_eq_zero.mp hsub
 let fderivCLE (q : E3) (hq : q ∈ W) : E3 ≃L[ℝ] E3 :=
  (LinearEquiv.ofInjectiveEndo (fderiv ℝ (Psi L j) q : E3 →ₗ[ℝ] E3) (hfinj q hq)).toContinuousLinearEquiv
 have hfdC : ∀ (q : E3) (hq : q ∈ W),HasFDerivAt (Psi L j) ((fderivCLE q hq : E3 ≃L[ℝ] E3) : E3 →L[ℝ] E3) q:=fun q hq=>by
  have e : ((fderivCLE q hq : E3 ≃L[ℝ] E3) : E3 →L[ℝ] E3)=fderiv ℝ (Psi L j) q:=ContinuousLinearMap.ext fun x=>rfl
  rw [e];exact ((zv L j).differentiable (by simp) q).hasFDerivAt
 let loc (q : E3) (hq : q ∈ W) : OpenPartialHomeomorph E3 E3 :=
  (((zv L j).contDiffAt (x:=q)).toOpenPartialHomeomorph (Psi L j) (hfdC q hq) (by simp)).restrOpen W hW_open
 have hloc_mem : ∀ q (hq : q ∈ W),q ∈ (loc q hq).source:=fun q hq=>by
  refine ⟨?_,hq⟩
  exact ContDiffAt.mem_toOpenPartialHomeomorph_source _ (hfdC q hq) (by simp)
 have hloc_apply : ∀ q (hq : q ∈ W) x,(loc q hq) x=Psi L j x:=fun q hq x=>rfl;let Omega : Set E3:=Psi L j '' W;have hOmega_open : IsOpen Omega:=by
  rw [isOpen_iff_mem_nhds];rintro y ⟨q,hq,rfl⟩;refine Filter.mem_of_superset ((loc q hq).open_target.mem_nhds ?_) ?_
  · exact (loc q hq).map_source (hloc_mem q hq)
  · rintro y' hy'
    refine ⟨(loc q hq).symm y',((loc q hq).map_target hy').2,?_⟩
    exact (loc q hq).right_inv hy'
 let inv : E3 -> E3:=Function.invFunOn (Psi L j) W;have hleft : ∀ q ∈ W,inv (Psi L j q)=q:=fun q hq=>by
  have hinjW : Set.InjOn (Psi L j) W:=hPsi_inj_Wbig.mono hW_sub;exact hinjW.leftInvOn_invFunOn hq
 have hright : ∀ y ∈ Omega,Psi L j (inv y)=y:=fun y ⟨q,hq,hy⟩=>by
  subst hy;rw [hleft q hq]
 have hinv_mem : ∀ y ∈ Omega,inv y ∈ W:=fun y ⟨q,hq,hy⟩=>by
  subst hy;rwa [hleft q hq]
 have hinv_cont : ContDiffOn ℝ ∞ inv Omega:=by
  intro y ⟨q,hq,hy⟩;subst hy;have hy_trg : Psi L j q ∈ (loc q hq).target:=(loc q hq).map_source (hloc_mem q hq);have hcont_symm : ContDiffAt ℝ ∞ (loc q hq).symm (Psi L j q):=by
   let x₀:=(loc q hq).symm (Psi L j q);have hx₀_src : x₀ ∈ (loc q hq).source:=(loc q hq).map_target hy_trg;have hx₀_W : x₀ ∈ W:=hx₀_src.2;have hhas : HasFDerivAt (loc q hq) ((fderivCLE x₀ hx₀_W : E3 ≃L[ℝ] E3) : E3 →L[ℝ] E3) x₀:=hfdC x₀ hx₀_W
   have hcd : ContDiffAt ℝ ∞ (loc q hq) x₀:=(zv L j).contDiffAt
   exact (loc q hq).contDiffAt_symm hy_trg hhas hcd
  refine (hcont_symm.congr_of_eventuallyEq ?_).contDiffWithinAt
  · filter_upwards [(loc q hq).open_target.mem_nhds hy_trg] with y' hy'
    have hx' : (loc q hq).symm y' ∈ W:=((loc q hq).map_target hy').2;have hPsi_x' : Psi L j ((loc q hq).symm y')=y':=(loc q hq).right_inv hy';exact (congrArg inv hPsi_x').symm.trans (hleft _ hx')
 refine ⟨⟨sigma,hsig_pos,hsig_le14,W,rfl,hW_open,Omega,rfl,hOmega_open,inv,hinv_cont,hinv_mem,hleft,hright,hfinj,?_,?_⟩⟩
 · intro q hq hqs
   have hduw : (q.1,q.2.1) ∈ Duw:=hq.1.le.trans (by norm_num);have hN:=(hB_bound (q.1,q.2.1) hduw).2.2;have hNz : |(Nsurf m L (q.1,q.2.1)).2.2| <= B_N:=by
    have : ‖(Nsurf m L (q.1,q.2.1)).2.2‖ <= ‖Nsurf m L (q.1,q.2.1)‖ := by rw [Prod.norm_def,Prod.norm_def];exact le_trans (le_max_right _ _) (le_max_right _ _)
    exact (Real.norm_eq_abs _).symm ▸ this.trans hN
   have hq1 : |q.1| <= 11/10:=by
    have : q.1^2<=11/10:=by linarith [hq.1,sq_nonneg q.2.1]
    nlinarith [abs_nonneg q.1,sq_abs q.1]
   have hsn : |q.2.2*(Nsurf m L (q.1,q.2.1)).2.2| <= eS m/10:=by
    rw [abs_mul];exact (mul_le_mul hqs hNz (abs_nonneg _) hsig_pos.le).trans hsig_eps
   have heq : (Psi L j q).2.2-zS m j=eS m*q.1+q.2.2*(Nsurf m L (q.1,q.2.1)).2.2:=by simp only [Psi,Fs,Prod.snd_add,Prod.smul_snd,smul_eq_mul];ring
   rw [heq]
   calc |eS m*q.1+q.2.2*(Nsurf m L (q.1,q.2.1)).2.2|
    <= |eS m*q.1|+|q.2.2*(Nsurf m L (q.1,q.2.1)).2.2| := abs_add_le _ _
    _<=eS m*(11/10)+eS m/10:=by
     rw [abs_mul,abs_of_pos heps];gcongr
    _=(6/5)*eS m:=by ring
    _ < 1/(3*((m:ℝ)+1)):=by
     unfold eS;have hm : (0:ℝ) < (m:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) m]
     have h1 : 1/(4*((m:ℝ)+1))=(1/((m:ℝ)+1))/4:=by rw [div_div,mul_comm]
     have h2 : 1/(3*((m:ℝ)+1))=(1/((m:ℝ)+1))/3:=by rw [div_div,mul_comm]
     have h0 : 0 < 1/((m:ℝ)+1):=by positivity
     rw [h1,h2];linarith
 · intro q hq1 hq2
   have hN:=(hB_bound (q.1,q.2.1) hq1).2.2;rw [norm_smul,Real.norm_eq_abs];exact (mul_le_mul hq2 hN (norm_nonneg _) hsig_pos.le).trans hsig_20
set_option maxHeartbeats 4000000 in
lemma zmd {n m : ℕ} {L₁ L₂ : List (Fin n × Bool)} {j₁ j₂ : Fin m} (T₁ : HT L₁ j₁) (T₂ : HT L₂ j₂) (hne : j₁ ≠ j₂) : Disjoint T₁.Omega T₂.Omega:=by
 rw [Set.disjoint_left];rintro y hy₁ hy₂;rw [T₁.Omega_eq] at hy₁;rw [T₂.Omega_eq] at hy₂;rcases hy₁ with ⟨q₁,hq₁,rfl⟩
 rcases hy₂ with ⟨q₂,hq₂,heq⟩
 have h1:=T₁.slab_z q₁ hq₁ (by rw [T₁.W_eq] at hq₁;exact hq₁.2.le)
 have h2:=T₂.slab_z q₂ hq₂ (by rw [T₂.W_eq] at hq₂;exact hq₂.2.le)
 rw [heq] at h2;have hsep:=zSlab_sep hne;have htri : |zS m j₁-zS m j₂| <= |(Psi L₁ j₁ q₁).2.2-zS m j₁|+|(Psi L₁ j₁ q₁).2.2-zS m j₂| := by
  have:=abs_sub_le (zS m j₁) (Psi L₁ j₁ q₁).2.2 (zS m j₂);rwa [abs_sub_comm (zS m j₁) (Psi L₁ j₁ q₁).2.2] at this
 have h3 : 1/(3*((m:ℝ)+1))=(1/((m:ℝ)+1))/3:=by rw [div_div,mul_comm]
 have h4 : 0 < 1/((m:ℝ)+1):=by positivity
 rw [h3] at h1 h2;linarith
set_option maxHeartbeats 4000000 in
lemma zfd {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) {q : E3} (hq : q ∈ T.W) :
 |(Psi L j q).2.2| < 1/2:=by
 have hz1:=T.slab_z q hq (by rw [T.W_eq] at hq;exact hq.2.le)
 have hz2:=zff m j;have hm : (0:ℝ) < (m:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) m]
 have htri : |(Psi L j q).2.2| <= |(Psi L j q).2.2-zS m j|+|zS m j| := by
  have:=abs_add_le ((Psi L j q).2.2-zS m j) (zS m j);simpa using this
 have hzj_abs : |zS m j| <= 1/2-1/((m:ℝ)+1) :=
  abs_le.mpr ⟨by linarith [hz2.1],hz2.2⟩
 have hlt : 1/(3*((m:ℝ)+1))+(1/2-1/((m:ℝ)+1)) < 1/2:=by
  have : 0 < 1/((m:ℝ)+1):=by positivity
  have h3 : 1/(3*((m:ℝ)+1))=(1/((m:ℝ)+1))/3:=by rw [div_div,mul_comm]
  rw [h3];linarith
 linarith
noncomputable def dH0 (n : ℕ) : ℝ:=1/(200*((n:ℝ)+1)^2)
lemma ze (n : ℕ) : 0 < dH0 n:=by unfold dH0;positivity
set_option maxHeartbeats 4000000 in
lemma zs (n : ℕ) : dH0 n<=1/200:=by
 unfold dH0;have hn : (1:ℝ)<=((n:ℝ)+1)^2:=by
  have : (1:ℝ)<=(n:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
  nlinarith
 rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith
noncomputable def hCap (n : ℕ) (q:ℝ) : ℝ:=1/2-smTr ((q-(1-dH0 n))/dH0 n)
lemma zsc (n : ℕ) : ContDiff ℝ ∞ (hCap n):=contDiff_const.sub (stcd.comp (by fun_prop))
lemma hCapH {n : ℕ} {q : ℝ} (hq : q<=1-dH0 n) : hCap n q=1/2:=by
 unfold hCap;have h1 : (q-(1-dH0 n))/dH0 n<=0:=div_nonpos_of_nonpos_of_nonneg (by linarith) (ze n).le;rw [st0 h1,sub_zero]
lemma hCapN {n : ℕ} {q : ℝ} (hq : 1<=q) : hCap n q = -1/2:=by
 unfold hCap;have hd:=ze n;have h1 : 1<=(q-(1-dH0 n))/dH0 n:=by rw [le_div_iff₀ hd];linarith
 rw [st1 h1];ring
lemma zse (n : ℕ) (q:ℝ) : -1/2<=hCap n q /\ hCap n q<=1/2:=by
 unfold hCap;have h0:=stnn ((q-(1-dH0 n))/dH0 n);have h1:=stle ((q-(1-dH0 n))/dH0 n);constructor <;> linarith
lemma zsg (n : ℕ) : Antitone (hCap n):=by
 intro a b hab;unfold hCap;have hd:=ze n;have hle : (a-(1-dH0 n))/dH0 n<=(b-(1-dH0 n))/dH0 n :=
  div_le_div_of_nonneg_right (by linarith) hd.le
 linarith [Real.smoothTransition.monotone hle]
set_option maxHeartbeats 4000000 in
lemma zyf {n : ℕ} {q : ℝ} (h1 : 1-dH0 n < q) (h2 : q < 1) : deriv (hCap n) q < 0:=by
 have hd:=ze n;have hu1 : 0 < (q-(1-dH0 n))/dH0 n:=div_pos (by linarith) hd;have hu2 : (q-(1-dH0 n))/dH0 n < 1:=by rw [div_lt_one hd];linarith
 have hpos:=zd hu1 hu2;have hder : HasDerivAt (hCap n) (-(deriv smTr ((q-(1-dH0 n))/dH0 n)*(dH0 n)⁻¹)) q:=by
  have hlin : HasDerivAt (fun x=>(x-(1-dH0 n))/dH0 n) (dH0 n)⁻¹ q:=by exact HasDerivAt.congr_deriv (((hasDerivAt_id q).sub_const (1-dH0 n)).div_const (dH0 n)) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
  have htau:=((zdd.differentiableAt).hasDerivAt).comp q hlin;exact htau.const_sub (1/2)
 rw [hder.deriv];have : 0 < deriv smTr ((q-(1-dH0 n))/dH0 n)*(dH0 n)⁻¹:=by positivity
 linarith
noncomputable def Br {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) (q : E3) (t:ℝ) : ℝ :=
 let r2:=q.1^2+q.2.1^2;64*(t-hCap n r2)^2+(4/T.sigma^2)*q.2.2^2+2*smTr ((r2-1)/dH0 n)-1
lemma Br_eq {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) (q : E3) (t:ℝ) : Br T q t=64*(t-hCap n (q.1^2+q.2.1^2))^2+(4/T.sigma^2)*q.2.2^2+2*smTr ((q.1^2+q.2.1^2-1)/dH0 n)-1:=rfl
set_option maxHeartbeats 4000000 in
lemma zyd {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) : ContDiff ℝ ∞ (fun p : E3 × ℝ=>Br T p.1 p.2):=by
 unfold Br;have hr2 : ContDiff ℝ ∞ (fun p : E3 × ℝ=>p.1.1^2+p.1.2.1^2):=by fun_prop
 have h1 : ContDiff ℝ ∞ (fun p : E3 × ℝ=>64*(p.2-hCap n (p.1.1^2+p.1.2.1^2))^2) :=
  contDiff_const.mul ((contDiff_snd.sub ((zsc n).comp hr2)).pow 2)
 have h2 : ContDiff ℝ ∞ (fun p : E3 × ℝ=>(4/T.sigma^2)*p.1.2.2^2):=by fun_prop
 have h3 : ContDiff ℝ ∞ (fun p : E3 × ℝ=>2*smTr (((p.1.1^2+p.1.2.1^2)-1)/dH0 n)) :=
  contDiff_const.mul (stcd.comp ((hr2.sub contDiff_const).div_const (dH0 n)))
 exact ((h1.add h2).add h3).sub contDiff_const
def KC {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) : Set E3:=Psi L j '' { q : E3 | q.1^2+q.2.1^2<=1+dH0 n /\ |q.2.2| <= 3/4*T.sigma }
lemma zo {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) : KC T ⊆ T.Omega:=by
 rw [KC,T.Omega_eq];refine Set.image_mono fun q hq => ?_
 rw [T.W_eq];have hd:=zs n;exact ⟨by linarith [hq.1],by linarith [hq.2,T.sigma_pos]⟩
set_option maxHeartbeats 4000000 in
lemma zgc {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) : IsCompact (KC T):=by
 let S : Set E3:={ q : E3 | q.1^2+q.2.1^2<=1+dH0 n /\ |q.2.2| <= 3/4*T.sigma };have hsub : S ⊆ Icc (-2:ℝ) 2 ×ˢ (Icc (-2:ℝ) 2 ×ˢ Icc (-1:ℝ) 1):=by
  intro q hq;have hd:=zs n;have h1 : q.1^2<=2:=by linarith [hq.1,sq_nonneg q.2.1]
  have h2 : q.2.1^2<=2:=by linarith [hq.1,sq_nonneg q.1]
  have h3 : |q.2.2| <= 1:=hq.2.trans (by linarith [T.sigma_le,T.sigma_pos]);exact ⟨⟨by nlinarith,by nlinarith⟩,⟨by nlinarith,by nlinarith⟩,abs_le.mp h3⟩
 have hcl : IsClosed S :=
  (isClosed_le (f:=fun q : E3=>q.1^2+q.2.1^2) (g:=fun _=>1+dH0 n) (by fun_prop) continuous_const).inter
   (isClosed_le (f:=fun q : E3 => |q.2.2|) (g:=fun _=>3/4*T.sigma) (by fun_prop) continuous_const)
 have hcomp : IsCompact S:=(isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset hcl hsub;exact hcomp.image (zv L j).continuous
set_option maxHeartbeats 4000000 in
lemma ztb {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j)
 {q : E3} (hr1 : 1-2*dH0 n<=q.1^2+q.2.1^2)
 (hr2 : q.1^2+q.2.1^2<=1+2*dH0 n) (hs : |q.2.2| < T.sigma) :
 ((Psi L j q).1,(Psi L j q).2.1) ∈ UCI n /\ |(Psi L j q).2.2| < 1/2:=by
 have hd:=zs n;have hqW : q ∈ T.W:=by
  rw [T.W_eq];exact ⟨by linarith,hs⟩
 refine ⟨?_,zfd T hqW⟩
 have hnorm_s:=T.normal_shift_xy q (by linarith) hs.le;have hdx : |(q.2.2 • Nsurf m L (q.1,q.2.1)).1| <= 1/20:=by
  have : ‖(q.2.2 • Nsurf m L (q.1,q.2.1)).1‖ <= ‖q.2.2 • Nsurf m L (q.1,q.2.1)‖ := by rw [Prod.norm_def];exact le_max_left _ _
  exact (Real.norm_eq_abs _).symm ▸ this.trans hnorm_s
 have hdy : |(q.2.2 • Nsurf m L (q.1,q.2.1)).2.1| <= 1/20:=by
  have : ‖(q.2.2 • Nsurf m L (q.1,q.2.1)).2.1‖ <= ‖q.2.2 • Nsurf m L (q.1,q.2.1)‖ := by rw [Prod.norm_def,Prod.norm_def];exact le_trans (le_max_left _ _) (le_max_right _ _)
  exact (Real.norm_eq_abs _).symm ▸ this.trans hnorm_s
 have hR_ge:=zfc n;by_cases hu : uMax n <= |q.1|
 · have hxy0:=zkb L hu q.2.1
   have hFx : (Fs L j (q.1,q.2.1)).1=0:=congrArg Prod.fst hxy0;have hFy : (Fs L j (q.1,q.2.1)).2.1=3/2-q.2.1/4:=congrArg Prod.snd hxy0;have hw_bd : |q.2.1| <= 11/10:=by
    have : q.2.1^2<=(11/10)^2:=by linarith [sq_nonneg q.1]
    nlinarith [abs_nonneg q.2.1,sq_abs q.2.1]
   have hPx : |(Psi L j q).1| <= 1/20:=by
    change |(Fs L j (q.1,q.2.1)).1+(q.2.2 • Nsurf m L (q.1,q.2.1)).1| <= 1/20;rw [hFx,zero_add];exact hdx
   have hPy_lo : 1 < (Psi L j q).2.1:=by
    change 1 < (Fs L j (q.1,q.2.1)).2.1+(q.2.2 • Nsurf m L (q.1,q.2.1)).2.1;rw [hFy];have h1 : -(11/10:ℝ)<=q.2.1 /\ q.2.1<=11/10:=abs_le.mp hw_bd;have h2:=(abs_le.mp hdy).1;linarith
   have hPy_hi : (Psi L j q).2.1 < 2:=by
    change (Fs L j (q.1,q.2.1)).2.1+(q.2.2 • Nsurf m L (q.1,q.2.1)).2.1 < 2;rw [hFy];have h1:=(abs_le.mp hw_bd).1;have h2:=(abs_le.mp hdy).2;linarith
   refine ⟨?_,fun i => ?_⟩
   · have hx2 : (Psi L j q).1^2<=(1/20)^2:=by
      rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hPx 2
     have hy2 : (Psi L j q).2.1^2 < 4:=by nlinarith
     nlinarith
   · have hy2 : 1 < (Psi L j q).2.1^2:=by nlinarith
     linarith [sq_nonneg ((Psi L j q).1-2*(i:ℝ))]
 · have hu_lt : |q.1| < uMax n:=not_le.mp hu
   have hu2_le : q.1^2<=(uMax n)^2:=by rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hu_lt.le 2
   have h1n : (1:ℝ)<=(n:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
   have hdiff_w2 : |1-q.2.1^2| <= 1/(50*((n:ℝ)+1)^2):=by
    have hlow : q.2.1^2 >= 1-2*dH0 n-(uMax n)^2:=by linarith
    have hhi : q.2.1^2<=1+2*dH0 n:=by linarith [sq_nonneg q.1]
    have hd_eq : 2*dH0 n+(uMax n)^2=1/(50*((n:ℝ)+1)^2):=by unfold dH0 uMax;have hz : (n:ℝ)+1 ≠ 0:=(by linarith);field_simp;norm_num
    rw [abs_le];constructor
    · linarith [sq_nonneg (uMax n)]
    · linarith [sq_nonneg (uMax n)]
   have hw_pos : 0 < 1+|q.2.1| := by linarith [abs_nonneg q.2.1]
   have h1mw : abs (1-abs q.2.1)<=1/(50*((n:ℝ)+1)^2):=by
    have hfac : abs (1-abs q.2.1)*(1+|q.2.1|) = |1-q.2.1^2| := by
     rw [← abs_of_pos hw_pos,<- abs_mul];congr 1;rw [← sq_abs q.2.1];ring
    have h1le : abs (1-abs q.2.1)<=abs (1-abs q.2.1)*(1+|q.2.1|) :=
     le_mul_of_one_le_right (abs_nonneg _) (by linarith [abs_nonneg q.2.1])
    linarith
   let sgnw : ℝ:=if 0<=q.2.1 then 1 else -1;have hqw_diff : |q.2.1-sgnw| = abs (1-abs q.2.1):=by
    by_cases h0 : 0<=q.2.1
    · simp only [sgnw,h0,↓reduceIte,abs_of_nonneg h0,abs_sub_comm]
    · have hneg:=not_le.mp h0
      simp only [sgnw,h0,↓reduceIte,abs_of_neg hneg];rw [show q.2.1 - -1=1 - -q.2.1 by ring]
   have hVbd:=zqd L q.1;have hVx : |(VV L q.1).1| <= 2*((n:ℝ)+1):=by
    have : ‖(VV L q.1).1‖ <= ‖VV L q.1‖ := by rw [Prod.norm_def];exact le_max_left _ _
    exact (Real.norm_eq_abs _).symm ▸ this.trans hVbd
   have hVy : |(VV L q.1).2| <= 2*((n:ℝ)+1):=by
    have : ‖(VV L q.1).2‖ <= ‖VV L q.1‖ := by rw [Prod.norm_def];exact le_max_right _ _
    exact (Real.norm_eq_abs _).symm ▸ this.trans hVbd
   let zRef : ℂ:=if 0<=q.2.1 then zy L q.1 else zi;have hzRef_mem : zRef ∈ dH n (2*(n:ℝ)+2) (4/5):=by
    by_cases h0 : 0<=q.2.1
    · simp only [zRef,h0,↓reduceIte];exact (zhc L q.1).1
    · simp only [zRef,h0,↓reduceIte];exact zzc n
   have hzRef_re : zRef.re=(MC L q.1).1+sgnw*(VV L q.1).1:=by
    by_cases h0 : 0<=q.2.1
    · simp only [zRef,sgnw,h0,↓reduceIte,one_mul]
      have heq:=zic L q.1;simpa using congrArg Complex.re heq.symm
    · simp only [zRef,sgnw,h0,↓reduceIte,neg_mul,one_mul]
      have heq:=zfb L q.1;simpa [sub_eq_add_neg] using congrArg Complex.re heq.symm
   have hzRef_im : zRef.im=(MC L q.1).2+sgnw*(VV L q.1).2:=by
    by_cases h0 : 0<=q.2.1
    · simp only [zRef,sgnw,h0,↓reduceIte,one_mul]
      have heq:=zic L q.1;simpa using congrArg Complex.im heq.symm
    · simp only [zRef,sgnw,h0,↓reduceIte,neg_mul,one_mul]
      have heq:=zfb L q.1;simpa [sub_eq_add_neg] using congrArg Complex.im heq.symm
   have hdiff_v : |q.2.1-sgnw| * (2*((n:ℝ)+1))<=1/25:=by
    calc |q.2.1-sgnw| * (2*((n:ℝ)+1))
     = abs (1-abs q.2.1)*(2*((n:ℝ)+1)):=by rw [hqw_diff]
     _<=(1/(50*((n:ℝ)+1)^2))*(2*((n:ℝ)+1)) :=
      mul_le_mul_of_nonneg_right h1mw (by positivity)
     _=1/(25*((n:ℝ)+1)):=by
      have hz : (n:ℝ)+1 ≠ 0:=by linarith
      field_simp;norm_num
     _<=1/25:=div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
   have hshift_x : |(Psi L j q).1-zRef.re| <= 9/100:=by
    have heq : (Psi L j q).1-zRef.re=(q.2.1-sgnw)*(VV L q.1).1+(q.2.2 • Nsurf m L (q.1,q.2.1)).1:=by
     simp only [Psi,Fs,hzRef_re,Prod.fst_add,Prod.smul_fst,smul_eq_mul];ring
    rw [heq]
    calc |(q.2.1-sgnw)*(VV L q.1).1+(q.2.2 • Nsurf m L (q.1,q.2.1)).1|
     <= |(q.2.1-sgnw)*(VV L q.1).1|+|(q.2.2 • Nsurf m L (q.1,q.2.1)).1| := abs_add_le _ _
     _ <= |q.2.1-sgnw| * |(VV L q.1).1|+1/20:=by rw [abs_mul];gcongr
     _ <= |q.2.1-sgnw| * (2*((n:ℝ)+1))+1/20:=by gcongr
     _<=1/25+1/20:=by linarith
     _=9/100:=by norm_num
   have hshift_y : |(Psi L j q).2.1-zRef.im| <= 9/100:=by
    have heq : (Psi L j q).2.1-zRef.im=(q.2.1-sgnw)*(VV L q.1).2+(q.2.2 • Nsurf m L (q.1,q.2.1)).2.1:=by
     simp only [Psi,Fs,hzRef_im,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring
    rw [heq]
    calc |(q.2.1-sgnw)*(VV L q.1).2+(q.2.2 • Nsurf m L (q.1,q.2.1)).2.1|
     <= |(q.2.1-sgnw)*(VV L q.1).2|+|(q.2.2 • Nsurf m L (q.1,q.2.1)).2.1| := abs_add_le _ _
     _ <= |q.2.1-sgnw| * |(VV L q.1).2|+1/20:=by rw [abs_mul];gcongr
     _ <= |q.2.1-sgnw| * (2*((n:ℝ)+1))+1/20:=by gcongr
     _<=1/25+1/20:=by linarith
     _=9/100:=by norm_num
   let zP : ℂ:=((Psi L j q).1 : ℂ)+((Psi L j q).2.1 : ℂ)*Complex.I;have hnorm_diff : ‖zP-zRef‖ <= 13/100:=by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num),<- Complex.normSq_eq_norm_sq,Complex.normSq_apply];have hre : (zP-zRef).re=(Psi L j q).1-zRef.re:=by simp [zP]
    have him : (zP-zRef).im=(Psi L j q).2.1-zRef.im:=by simp [zP]
    rw [hre,him];have hx2 : ((Psi L j q).1-zRef.re)^2<=(9/100)^2:=by rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hshift_x 2
    have hy2 : ((Psi L j q).2.1-zRef.im)^2<=(9/100)^2:=by rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hshift_y 2
    linarith [show (9/100:ℝ)^2+(9/100)^2<=(13/100)^2 by norm_num]
   refine ⟨?_,fun i => ?_⟩
   · have hzP_norm : ‖zP‖ <= 2*(n:ℝ)+3:=by
      calc ‖zP‖ = ‖zRef+(zP-zRef)‖ := by ring_nf
       _<=‖zRef‖ + ‖zP-zRef‖ := norm_add_le _ _
       _<=(2*(n:ℝ)+2)+13/100:=add_le_add hzRef_mem.1 hnorm_diff
       _<=2*(n:ℝ)+3:=by linarith
     have hsq : (Psi L j q).1^2+(Psi L j q).2.1^2<=(2*(n:ℝ)+3)^2:=by
      have h:=pow_le_pow_left₀ (norm_nonneg zP) hzP_norm 2;rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at h;simpa [zP,sq] using h
     have hn0 : (0:ℝ)<=n:=Nat.cast_nonneg n;have hlt : (2*(n:ℝ)+3)^2 < Rrad n^2-1:=by unfold Rrad;nlinarith
     exact hsq.trans_lt hlt
   · have hdist : 67/100<=‖zP-2*(i : ℂ)‖ := by
      have htri:=norm_sub_norm_le (zRef-2*(i : ℂ)) (zRef-zP);have heq : (zRef-2*(i : ℂ))-(zRef-zP)=zP-2*(i : ℂ):=by ring
      rw [heq,norm_sub_rev zRef zP] at htri;linarith [hzRef_mem.2 i]
     have hsq:=pow_le_pow_left₀ (by norm_num : (0:ℝ)<=67/100) hdist 2;have hdist_sq : ((67/100:ℝ)^2)<=((Psi L j q).1-2*(i:ℝ))^2+(Psi L j q).2.1^2:=by rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at hsq;simpa [zP,sq] using hsq
     linarith
noncomputable def tB {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) (p : E4) : ℝ :=
 @dite ℝ (pi3L p ∈ T.Omega) (Classical.propDecidable _) (fun _=>smTr (Br T (T.inv (pi3L p)) (p 3))) (fun _=>1)
set_option maxHeartbeats 4000000 in
lemma zne {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) (p : E4) : 0<=tB T p:=by
 unfold tB;split_ifs
 · exact stnn _
 · norm_num
set_option maxHeartbeats 4000000 in
lemma zkd {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) (p : E4) : tB T p<=1:=by
 unfold tB;split_ifs
 · exact stle _
 · norm_num
set_option maxHeartbeats 4000000 in
lemma zh {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) {p : E4} (hp : pi3L p ∉ KC T) : tB T p=1:=by
 unfold tB;split_ifs with h
 · let q:=T.inv (pi3L p)
   have hqW : q ∈ T.W:=T.inv_mem_W (pi3L p) h;have hnot : ¬ (q.1^2+q.2.1^2<=1+dH0 n /\ |q.2.2| <= 3/4*T.sigma):=by
    intro hmem;apply hp
    exact ⟨q,hmem,T.right_inv (pi3L p) h⟩
   have hB1 : 1<=Br T q (p 3):=by
    rw [Br_eq];rcases not_and_or.mp hnot with hr | hs
    · have hgt : 1+dH0 n < q.1^2+q.2.1^2:=lt_of_not_ge hr
      have hd:=ze n;have harg : 1<=(q.1^2+q.2.1^2-1)/dH0 n:=by rw [le_div_iff₀ hd];linarith
      rw [st1 harg];have h64 : 0<=64*(p 3-hCap n (q.1^2+q.2.1^2))^2:=by positivity
      have hs2 : 0<=(4/T.sigma^2)*q.2.2^2:=by positivity
      linarith
    · have hgt : 3/4*T.sigma < |q.2.2| := lt_of_not_ge hs
      have hsig:=T.sigma_pos;have hs2 : (4/T.sigma^2)*q.2.2^2 >= 9/4:=by
       have hqsq : (3/4*T.sigma)^2<=q.2.2^2:=by
        rw [← sq_abs q.2.2];exact pow_le_pow_left₀ (by positivity) hgt.le 2
       calc (4/T.sigma^2)*q.2.2^2
        >= (4/T.sigma^2)*(3/4*T.sigma)^2:=by gcongr
        _=9/4:=by field_simp [hsig.ne'];ring
      have h64 : 0<=64*(p 3-hCap n (q.1^2+q.2.1^2))^2:=by positivity
      have htau : 0<=2*smTr ((q.1^2+q.2.1^2-1)/dH0 n) :=
       mul_nonneg (by norm_num) (stnn _)
      linarith
   exact st1 hB1
 · rfl
set_option maxHeartbeats 4000000 in
lemma zob {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) : ContDiff ℝ ∞ (tB T):=by
 rw [contDiff_iff_contDiffAt];intro p;by_cases hOm : pi3L p ∈ T.Omega
 · have hopen : IsOpen (pi3L ⁻¹' T.Omega):=T.isOpen_Omega.preimage pi3L.continuous
   let g : E4 -> ℝ:=fun x=>smTr (Br T (T.inv (pi3L x)) (x 3));have hg_at : ContDiffAt ℝ ∞ g p:=by
    have hinv : ContDiffAt ℝ ∞ (fun x=>T.inv (pi3L x)) p :=
     (T.inv_contDiffOn (pi3L p) hOm).contDiffAt (T.isOpen_Omega.mem_nhds hOm) |>.comp p
      zie.contDiffAt
    have hbr : ContDiffAt ℝ ∞ (fun x=>Br T (T.inv (pi3L x)) (x 3)) p :=
     (zyd T).contDiffAt.comp p (hinv.prodMk (zeb 3).contDiffAt)
    exact stcd.contDiffAt.comp p hbr
   refine hg_at.congr_of_eventuallyEq ?_
   filter_upwards [hopen.mem_nhds hOm] with x hx
   exact dif_pos (show pi3L x ∈ T.Omega from hx)
 · have hK : pi3L p ∈ (KC T)ᶜ:=fun hmem=>hOm (zo T hmem)
   have hopen : IsOpen (pi3L ⁻¹' (KC T)ᶜ):=(zgc T).isClosed.isOpen_compl.preimage pi3L.continuous;refine (contDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq ?_
   filter_upwards [hopen.mem_nhds hK] with x hx
   exact zh T hx
set_option maxHeartbeats 4000000 in
lemma zk {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) {p : E4} (ht : tB T p < 1) : pi3L p ∈ KC T /\ pi3L p ∈ T.Omega ∧ Br T (T.inv (pi3L p)) (p 3) < 1 ∧
 (T.inv (pi3L p)).1^2+(T.inv (pi3L p)).2.1^2 < 1+dH0 n ∧
 |(T.inv (pi3L p)).2.2| < T.sigma/2^(1/2:ℝ)+1/100 ∧
 |p 3-hCap n ((T.inv (pi3L p)).1^2+(T.inv (pi3L p)).2.1^2)| < 1/4:=by
 have hK : pi3L p ∈ KC T:=by
  by_contra hnot
  rw [zh T hnot] at ht;linarith
 have hOm:=zo T hK;have hB_lt : Br T (T.inv (pi3L p)) (p 3) < 1:=by
  unfold tB at ht;simp only [hOm,↓reduceDIte] at ht;by_contra hge
  exact absurd (st1 (not_lt.mp hge)) (ne_of_lt ht)
 let q:=T.inv (pi3L p);have h64 : 0<=64*(p 3-hCap n (q.1^2+q.2.1^2))^2:=by positivity
 have hs2 : 0<=(4/T.sigma^2)*q.2.2^2:=by positivity
 have htau : 0<=2*smTr ((q.1^2+q.2.1^2-1)/dH0 n) :=
  mul_nonneg (by norm_num) (stnn _)
 have hr2_lt : q.1^2+q.2.1^2 < 1+dH0 n:=by
  have htau_lt : smTr ((q.1^2+q.2.1^2-1)/dH0 n) < 1:=by unfold Br at hB_lt;linarith
  have harg : (q.1^2+q.2.1^2-1)/dH0 n < 1:=by
   by_contra hge
   exact absurd (st1 (not_lt.mp hge)) (ne_of_lt htau_lt)
  rw [div_lt_one (ze n)] at harg;linarith
 have ht_lt : |p 3-hCap n (q.1^2+q.2.1^2)| < 1/4:=by
  have hlt2 : 64*(p 3-hCap n (q.1^2+q.2.1^2))^2 < 2:=by unfold Br at hB_lt;linarith
  rw [← sq_abs (p 3-hCap n (q.1^2+q.2.1^2))] at hlt2;nlinarith [abs_nonneg (p 3-hCap n (q.1^2+q.2.1^2))]
 have hs_bd : |q.2.2| < T.sigma/2^(1/2:ℝ)+1/100:=by
  have hqW:=T.inv_mem_W _ hOm;rw [T.W_eq] at hqW;have hpos : 0 < T.sigma/2^(1/2:ℝ):=by have:=T.sigma_pos;positivity
  have hlt2 : (4/T.sigma^2)*q.2.2^2 < 2:=by unfold Br at hB_lt;linarith
  have hqsq : q.2.2^2 < T.sigma^2:=by
   have h1 : q.2.2^2 < T.sigma^2/2:=by
    have hs0:=T.sigma_pos;rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at hlt2;linarith
   linarith [sq_pos_of_pos T.sigma_pos]
  have hsq : (T.sigma/2^(1/2:ℝ))^2=T.sigma^2/2:=by rw [div_pow,← Real.sqrt_eq_rpow,Real.sq_sqrt (by norm_num)]
  have h1 : q.2.2^2 < T.sigma^2/2:=by
   have hs0:=T.sigma_pos;rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at hlt2;linarith
  have hlt3 : q.2.2^2 < (T.sigma/2^(1/2:ℝ))^2:=by rw [hsq];exact h1
  have h2:=abs_lt_of_sq_lt_sq hlt3 hpos.le
  linarith
 exact ⟨hK,hOm,hB_lt,hr2_lt,hs_bd,ht_lt⟩
set_option maxHeartbeats 4000000 in
lemma zbd {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) {p : E4} (hOm : pi3L p ∈ T.Omega) (hB0 : 0 < Br T (T.inv (pi3L p)) (p 3)) (hB1 : Br T (T.inv (pi3L p)) (p 3) < 1)
 (hA0 : 0 < Afn n p) (hA1 : Afn n p < 1) :
 fderiv ℝ (fun x : E4=>smTr (Afn n x)*tB T x) p ≠ 0:=by
 let q:=T.inv (pi3L p);have hqW : q ∈ T.W:=T.inv_mem_W (pi3L p) hOm;have htauB : tB T p < 1:=by
  have hm:=zgf ⟨hB0.le,hB1.le⟩ ⟨by norm_num,le_rfl⟩ hB1
  rw [st1 le_rfl] at hm;unfold tB;rw [dif_pos hOm];exact hm
 obtain ⟨_,_,_,hr2_lt,_,ht_diff⟩:=zk T htauB;have hr2_gt : 1-dH0 n < q.1^2+q.2.1^2:=by
  by_contra hle
  have hcap:=hCapH (not_lt.mp hle);rw [hcap] at ht_diff;have ht14 : 1/4<=p 3:=by linarith [(abs_lt.mp ht_diff).1]
  exact absurd (zdc ht14) (not_le.mpr hA1)
 have hcol:=ztb T (by linarith [ze n]) (by linarith [ze n]) (by rw [T.W_eq] at hqW;exact hqW.2)
 have hPsi_q : Psi L j q=pi3L p:=T.right_inv (pi3L p) hOm;have hp_xy : (p 0,p 1) ∈ UCI n:=by
  have he1 : p 0=(pi3L p).1:=rfl;have he2 : p 1=(pi3L p).2.1:=rfl;rw [he1,he2,<- hPsi_q];exact hcol.1
 have hp_z : |p 2| < 1:=by
  have he3 : p 2=(pi3L p).2.2:=rfl;rw [he3,<- hPsi_q];exact hcol.2.trans (by norm_num)
 have hA_nhds:=zsd hp_xy hp_z;have hA_eq : Afn n p=2*smTr ((p 3+1)^2-1/2)-1:=hA_nhds.self_of_nhds;have htauA_gt0 : 0 < smTr (Afn n p):=by
  by_contra hle
  have h0 : smTr (Afn n p)=0:=le_antisymm (not_lt.mp hle) (stnn _);have : Afn n p<=0:=by
   by_contra hgt
   have hlt : smTr 0 < smTr (Afn n p) :=
    zgf ⟨le_rfl,by norm_num⟩ ⟨(not_le.mp hgt).le,hA1.le⟩ (not_le.mp hgt)
   rw [st0 le_rfl,h0] at hlt;exact lt_irrefl 0 hlt
  linarith
 have hd_tauB : 0 < deriv smTr (Br T q (p 3)) :=
  zd hB0 hB1
 have hd_tauA : 0 < deriv smTr (Afn n p) :=
  zd hA0 hA1
 have htau_B_eq : ∀ᶠ x in 𝓝 p,tB T x=smTr (Br T (T.inv (pi3L x)) (x 3)):=by
  filter_upwards [(T.isOpen_Omega.preimage pi3L.continuous).mem_nhds hOm] with x hx
  exact dif_pos (show pi3L x ∈ T.Omega from hx)
 have hinv_diff : DifferentiableAt ℝ (fun x=>T.inv (pi3L x)) p :=
  ((T.inv_contDiffOn (pi3L p) hOm).contDiffAt (T.isOpen_Omega.mem_nhds hOm) |>.comp p zie.contDiffAt).differentiableAt (by simp)
 have hB_diff : DifferentiableAt ℝ (fun x=>Br T (T.inv (pi3L x)) (x 3)) p :=
  ((zyd T).differentiable (by simp) _).comp p (hinv_diff.prodMk ((zeb 3).contDiffAt.differentiableAt (by simp)))
 let r2:=q.1^2+q.2.1^2;by_cases h_ge : hCap n r2<=p 3
 ·
  let line : ℝ -> E4:=fun t=>p+t • zib 3;have hline : HasDerivAt line (zib 3) 0:=by exact HasDerivAt.congr_deriv ((hasDerivAt_const (0:ℝ) p).add ((hasDerivAt_id (0:ℝ)).smul_const (zib 3))) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
  have ht_line : ∀ t,(line t) 3=p 3+t:=fun t=>by simp [line,zc]
  have hpi3_line : ∀ t,pi3L (line t)=pi3L p:=fun t=>Prod.ext (show (line t) 0=p 0 by simp [line,zc]) (Prod.ext (show (line t) 1=p 1 by simp [line,zc]) (show (line t) 2=p 2 by simp [line,zc]))
  have hA_line : ∀ᶠ t in 𝓝 (0:ℝ),smTr (Afn n (line t))=smTr (2*smTr ((p 3+t+1)^2-1/2)-1):=by
   have htd : Filter.Tendsto line (𝓝 0) (𝓝 p):=(by have h:=hline.continuousAt.tendsto;rwa [show line 0=p by simp [line]] at h)
   filter_upwards [htd.eventually hA_nhds] with t ht
   rw [ht,ht_line]
  have hB_line : ∀ᶠ t in 𝓝 (0:ℝ),tB T (line t)=smTr (Br T q (p 3+t)):=by
   filter_upwards with t
   unfold tB;rw [hpi3_line];simp [hOm,q,ht_line]
  have htau_inner_pos : 0 < smTr ((p 3+1)^2-1/2) ∧
   smTr ((p 3+1)^2-1/2) < 1:=by
   rw [hA_eq] at hA0 hA1;constructor <;> linarith
  have hp3_gt : 0 < (p 3+1)^2-1/2 /\ (p 3+1)^2-1/2 < 1:=by
   constructor
   · by_contra hle;rw [st0 (not_lt.mp hle)] at htau_inner_pos;linarith
   · by_contra hle;rw [st1 (not_lt.mp hle)] at htau_inner_pos;linarith
  have hp3_pos : 0 < p 3+1:=by
   have hp3_ne : |p 3+1| > 1/2:=by rw [← sq_abs] at hp3_gt;nlinarith [abs_nonneg (p 3+1)]
   have hcap_ge : -1/2<=hCap n r2:=(zse n r2).1;linarith
  have hdA_t : HasDerivAt (fun t=>smTr (2*smTr ((p 3+t+1)^2-1/2)-1))
   (deriv smTr (Afn n p)*(2*(deriv smTr ((p 3+1)^2-1/2)*(2*(p 3+1))))) 0:=by
   have h1 : HasDerivAt (fun t : ℝ=>(p 3+t+1)^2-1/2) (2*(p 3+1)) 0:=by
    have h1' : HasDerivAt (fun t : ℝ=>p 3+t+1) 1 0:=by exact HasDerivAt.congr_deriv (((hasDerivAt_const (0:ℝ) (p 3)).add (hasDerivAt_id (0:ℝ))).add_const 1) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
    exact HasDerivAt.congr_deriv ((h1'.pow 2).sub_const (1/2)) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
   have h2:=(zdd.differentiableAt (x:=(p 3+1)^2-1/2)).hasDerivAt.comp_of_eq 0 h1 (by simp)
   have h3:=(h2.const_mul 2).sub_const 1
   exact (zdd.differentiableAt (x:=Afn n p)).hasDerivAt.comp_of_eq 0 h3 (by rw [hA_eq];simp)
  have hdB_t : HasDerivAt (fun t=>smTr (Br T q (p 3+t)))
   (deriv smTr (Br T q (p 3))*(128*(p 3-hCap n r2))) 0:=by
   have h1 : HasDerivAt (fun t : ℝ=>Br T q (p 3+t)) (128*(p 3-hCap n r2)) 0:=by
    have h1' : HasDerivAt (fun t : ℝ=>p 3+t-hCap n r2) 1 0:=by exact HasDerivAt.congr_deriv (((hasDerivAt_const (0:ℝ) (p 3)).add (hasDerivAt_id (0:ℝ))).sub_const _) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
    have h2':=((h1'.pow 2).const_mul 64).add_const
     ((4/T.sigma^2)*q.2.2^2+2*smTr ((r2-1)/dH0 n)-1)
    have he : (fun t : ℝ=>Br T q (p 3+t))=fun t=>64*(p 3+t-hCap n r2)^2+((4/T.sigma^2)*q.2.2^2+2*smTr ((r2-1)/dH0 n)-1):=by
     funext t;show 64*(p 3+t-hCap n r2)^2+(4/T.sigma^2)*q.2.2^2+2*smTr ((r2-1)/dH0 n)-1=_;ring
    rw [he];exact HasDerivAt.congr_deriv h2' (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
   exact (zdd.differentiableAt (x:=Br T q (p 3))).hasDerivAt.comp_of_eq 0 h1 (by simp)
  have hprod_line : ∀ᶠ t in 𝓝 (0:ℝ),smTr (Afn n (line t))*tB T (line t)=smTr (2*smTr ((p 3+t+1)^2-1/2)-1)*smTr (Br T q (p 3+t)):=by
   filter_upwards [hA_line,hB_line] with t htA htB
   rw [htA,htB]
  have hderiv_prod:=(hdA_t.mul hdB_t).congr_of_eventuallyEq hprod_line;have hdiff_F : DifferentiableAt ℝ (fun x=>smTr (Afn n x)*tB T x) p :=
   (stcd.comp (zoc n)).differentiable (by simp) _ |>.mul
    ((zob T).differentiable (by simp) _)
  have heq:=(hdiff_F.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp [line])).unique hderiv_prod;intro hf0;rw [hf0] at heq;simp only [ContinuousLinearMap.zero_apply] at heq;have hd_pos1 : 0 < deriv smTr ((p 3+1)^2-1/2) :=
   zd hp3_gt.1 hp3_gt.2
  have htauB_nn:=stnn (Br T q (p 3));have hterm1 : 0 < (deriv smTr (Afn n p)*(2*(deriv smTr ((p 3+1)^2-1/2)*(2*(p 3+1)))))*smTr (Br T q (p 3)):=by
   have htauB_pos : 0 < smTr (Br T q (p 3)):=by
    by_contra hle
    have : smTr (Br T q (p 3))=0 :=
     le_antisymm (not_lt.mp hle) (stnn _)
    have hlt : smTr 0 < smTr (Br T q (p 3)) :=
     zgf ⟨le_rfl,by norm_num⟩ ⟨hB0.le,hB1.le⟩ hB0
    rw [st0 le_rfl,this] at hlt;exact lt_irrefl 0 hlt
   positivity
  have hterm2 : 0<=smTr (2*smTr ((p 3+1)^2-1/2)-1)*(deriv smTr (Br T q (p 3))*(128*(p 3-hCap n r2))):=by
   have hsub : 0<=p 3-hCap n r2:=sub_nonneg.mpr h_ge;have hnn:=stnn (2*smTr ((p 3+1)^2-1/2)-1);positivity
  simp only [add_zero] at heq;linarith
 ·
  have ht_lt : p 3 < hCap n r2:=not_le.mp h_ge;have hr2_lt1 : r2 < 1:=by
   by_contra hge1
   have hcap:=hCapN (n:=n) (not_lt.mp hge1);have ht_neg : p 3 < -1/2:=ht_lt.trans_eq hcap;have ht_lo : -3/4 < p 3:=by rw [hcap] at ht_diff;linarith [(abs_lt.mp ht_diff).1]
   have harg : (p 3+1)^2-1/2<=0:=by nlinarith
   rw [hA_eq,st0 harg] at hA0;linarith
  have hr2_pos : 0 < r2:=by linarith [zs n]
  have hd_hCap : deriv (hCap n) r2 < 0:=zyf hr2_gt hr2_lt1;have htau_r_zero : ∀ᶠ u in 𝓝 r2,smTr ((u-1)/dH0 n)=0:=by
   filter_upwards [isOpen_Iio.mem_nhds hr2_lt1] with u hu
   exact st0 (div_nonpos_of_nonpos_of_nonneg (by have:=mem_Iio.mp hu;linarith) (ze n).le)
  let curve3 : ℝ -> E3:=fun a=>Psi L j ((1+a)*q.1,(1+a)*q.2.1,q.2.2);let curve : ℝ -> E4:=fun a=>e4S.symm (curve3 a,p 3);let v : E4:=e4S.symm (fderiv ℝ (Psi L j) q (q.1,q.2.1,0),0)
  have hcurve3 : HasDerivAt curve3 (fderiv ℝ (Psi L j) q (q.1,q.2.1,0)) 0:=by
   let inner : ℝ -> E3:=fun a=>((1+a)*q.1,(1+a)*q.2.1,q.2.2);have hinner : HasDerivAt inner (q.1,q.2.1,0) 0:=by
    have h1 : HasDerivAt (fun a : ℝ=>(1+a)*q.1) q.1 0:=by exact HasDerivAt.congr_deriv (((hasDerivAt_id (0:ℝ)).const_add 1).mul_const q.1) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
    have h2 : HasDerivAt (fun a : ℝ=>(1+a)*q.2.1) q.2.1 0:=by exact HasDerivAt.congr_deriv (((hasDerivAt_id (0:ℝ)).const_add 1).mul_const q.2.1) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
    exact h1.prodMk (h2.prodMk (hasDerivAt_const 0 q.2.2))
   have hfd:=((zv L j).differentiable (by simp) q).hasFDerivAt;exact hfd.comp_hasDerivAt_of_eq 0 hinner (by simp [inner])
  have hcurve : HasDerivAt curve v 0:=by
   have hpt : (e4S.symm (curve3 0,p 3))=p:=by
    have hc0 : curve3 0=pi3L p:=by simpa [curve3] using hPsi_q
    rw [hc0];exact e4S.symm_apply_apply p
   have hpr : HasDerivAt (fun a=>(curve3 a,p 3)) (fderiv ℝ (Psi L j) q (q.1,q.2.1,0),0) 0 :=
    hcurve3.prodMk (hasDerivAt_const 0 (p 3))
   exact e4S.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hpr
  have hcurve0 : curve 0=p:=by
   have hc0 : curve3 0=pi3L p:=by simpa [curve3] using hPsi_q
   simp only [curve,hc0];exact e4S.symm_apply_apply p
  have hA_curve : ∀ᶠ a in 𝓝 (0:ℝ),smTr (Afn n (curve a))=smTr (Afn n p):=by
   have htd : Filter.Tendsto curve (𝓝 0) (𝓝 p):=(by have h:=hcurve.continuousAt.tendsto;rwa [hcurve0] at h)
   have hnh:=htd.eventually hA_nhds;filter_upwards [hnh] with a ha
   have hc3 : (curve a) 3=p 3:=by simp [curve,e4a]
   rw [ha,hc3,hA_eq]
  have hB_curve : ∀ᶠ a in 𝓝 (0:ℝ),tB T (curve a)=smTr (Br T ((1+a)*q.1,(1+a)*q.2.1,q.2.2) (p 3)):=by
   have hW_nhd : ∀ᶠ a in 𝓝 (0:ℝ),((1+a)*q.1,(1+a)*q.2.1,q.2.2) ∈ T.W:=by
    refine (T.isOpen_W.preimage (by fun_prop)).mem_nhds ?_
    simpa using hqW
   filter_upwards [hW_nhd] with a ha
   have hpi : pi3L (curve a)=curve3 a:=rfl;have h3 : (curve a) 3=p 3:=by simp [curve,e4a]
   have hOm_a : curve3 a ∈ T.Omega:=by rw [T.Omega_eq];exact ⟨_,ha,rfl⟩
   unfold tB;rw [hpi,h3];simp only [hOm_a,↓reduceDIte,curve3,T.left_inv _ ha]
  have hr2_curve : HasDerivAt (fun a : ℝ=>((1+a)*q.1)^2+((1+a)*q.2.1)^2) (2*r2) 0:=by
   have heq : (fun a : ℝ=>((1+a)*q.1)^2+((1+a)*q.2.1)^2)=fun a=>(1+a)^2*r2:=by ext a;simp only [r2];ring
   rw [heq];have h1 : HasDerivAt (fun a : ℝ=>1+a) 1 0:=by exact HasDerivAt.congr_deriv ((hasDerivAt_id (0:ℝ)).const_add 1) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
   exact HasDerivAt.congr_deriv ((h1.pow 2).mul_const r2) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
  have hB_raw_deriv : HasDerivAt (fun a : ℝ=>Br T ((1+a)*q.1,(1+a)*q.2.1,q.2.2) (p 3))
   (64*(2*(p 3-hCap n r2)*(-(deriv (hCap n) r2*(2*r2))))) 0:=by
   let f_r (u:ℝ) : ℝ:=64*(p 3-hCap n u)^2+(4/T.sigma^2)*q.2.2^2+2*smTr ((u-1)/dH0 n)-1;have hf_r : HasDerivAt f_r (64*(2*(p 3-hCap n r2)*(-(deriv (hCap n) r2)))) r2:=by
    have hcap_d:=((zsc n).differentiable (by simp) r2).hasDerivAt;have hsq:=((hasDerivAt_const r2 (p 3)).sub hcap_d).pow 2 |>.const_mul 64;have hzero : HasDerivAt (fun u=>2*smTr ((u-1)/dH0 n)) 0 r2 :=
     (hasDerivAt_const r2 0).congr_of_eventuallyEq (by filter_upwards [htau_r_zero] with u hu;simp [hu])
    have hf':=((hsq.add_const ((4/T.sigma^2)*q.2.2^2)).add hzero).sub_const 1;exact HasDerivAt.congr_deriv hf' (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
   have hc:=hf_r.comp_of_eq 0 hr2_curve (by simp [r2]);exact HasDerivAt.congr_deriv hc (by ring)
  have hdB_a : HasDerivAt (fun a=>tB T (curve a))
   (deriv smTr (Br T q (p 3))*(64*(2*(p 3-hCap n r2)*(-(deriv (hCap n) r2*(2*r2)))))) 0:=by
   have htau_d:=(zdd.differentiableAt (x:=Br T q (p 3))).hasDerivAt.comp_of_eq 0 hB_raw_deriv (by simp)
   exact htau_d.congr_of_eventuallyEq hB_curve
  have hF_deriv : HasDerivAt (fun a=>smTr (Afn n (curve a))*tB T (curve a))
   (smTr (Afn n p)*(deriv smTr (Br T q (p 3))*(64*(2*(p 3-hCap n r2)*(-(deriv (hCap n) r2*(2*r2))))))) 0:=by
   have h1 : HasDerivAt (fun a=>smTr (Afn n (curve a))) 0 0 :=
    (hasDerivAt_const 0 (smTr (Afn n p))).congr_of_eventuallyEq hA_curve
   exact HasDerivAt.congr_deriv (h1.mul hdB_a) (by simp only [hcurve0];ring)
  have hdiff_F : DifferentiableAt ℝ (fun x=>smTr (Afn n x)*tB T x) p :=
   (stcd.comp (zoc n)).differentiable (by simp) _ |>.mul
    ((zob T).differentiable (by simp) _)
  have heq:=(hdiff_F.hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve hcurve0.symm).unique hF_deriv;intro hf0;rw [hf0] at heq;simp only [ContinuousLinearMap.zero_apply] at heq;have hneg1 : p 3-hCap n r2 < 0:=sub_neg.mpr ht_lt
  have hneg2 : 0 < -(deriv (hCap n) r2*(2*r2)):=by
   have : deriv (hCap n) r2*(2*r2) < 0:=mul_neg_of_neg_of_pos hd_hCap (by linarith);linarith
  have hneg_prod : smTr (Afn n p)*(deriv smTr (Br T q (p 3))*(64*(2*(p 3-hCap n r2)*(-(deriv (hCap n) r2*(2*r2)))))) < 0:=by
   have h1 : 0 < smTr (Afn n p)*deriv smTr (Br T q (p 3)) :=
    mul_pos htauA_gt0 hd_tauB
   have h2 : 64*(2*(p 3-hCap n r2)*(-(deriv (hCap n) r2*(2*r2)))) < 0:=by nlinarith
   have h3:=mul_neg_of_pos_of_neg h1 h2;rwa [mul_assoc] at h3
  linarith
set_option maxHeartbeats 4000000 in
lemma zte {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) {p : E4} (hOm : pi3L p ∈ T.Omega) (hB0 : 0 < Br T (T.inv (pi3L p)) (p 3)) (hB1 : Br T (T.inv (pi3L p)) (p 3) < 1) : fderiv ℝ (tB T) p ≠ 0:=by
 let q:=T.inv (pi3L p);have hqW : q ∈ T.W:=T.inv_mem_W (pi3L p) hOm;have hd_tauB : 0 < deriv smTr (Br T q (p 3)) :=
  zd hB0 hB1
 have hB_curve_eq : ∀ᶠ x in 𝓝 p,tB T x=smTr (Br T (T.inv (pi3L x)) (x 3)):=by
  filter_upwards [(T.isOpen_Omega.preimage pi3L.continuous).mem_nhds hOm] with x hx
  exact dif_pos (show pi3L x ∈ T.Omega from hx)
 let r2:=q.1^2+q.2.1^2;by_cases ht : p 3 ≠ hCap n r2
 · let line : ℝ -> E4:=fun t=>p+t • zib 3
   have hline : HasDerivAt line (zib 3) 0:=by exact HasDerivAt.congr_deriv ((hasDerivAt_const (0:ℝ) p).add ((hasDerivAt_id (0:ℝ)).smul_const (zib 3))) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
   have ht_line : ∀ t,(line t) 3=p 3+t:=fun t=>by simp [line,zc]
   have hpi3_line : ∀ t,pi3L (line t)=pi3L p:=fun t=>Prod.ext (show (line t) 0=p 0 by simp [line,zc]) (Prod.ext (show (line t) 1=p 1 by simp [line,zc]) (show (line t) 2=p 2 by simp [line,zc]))
   have hdB_t : HasDerivAt (fun t=>tB T (line t))
    (deriv smTr (Br T q (p 3))*(128*(p 3-hCap n r2))) 0:=by
    have h1 : HasDerivAt (fun t : ℝ=>Br T q (p 3+t)) (128*(p 3-hCap n r2)) 0:=by
     have h1' : HasDerivAt (fun t : ℝ=>p 3+t-hCap n r2) 1 0:=by exact HasDerivAt.congr_deriv (((hasDerivAt_const (0:ℝ) (p 3)).add (hasDerivAt_id (0:ℝ))).sub_const _) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
     have h2':=((h1'.pow 2).const_mul 64).add_const
      ((4/T.sigma^2)*q.2.2^2+2*smTr ((r2-1)/dH0 n)-1)
     have he : (fun t : ℝ=>Br T q (p 3+t))=fun t=>64*(p 3+t-hCap n r2)^2+((4/T.sigma^2)*q.2.2^2+2*smTr ((r2-1)/dH0 n)-1):=by
      funext t;show 64*(p 3+t-hCap n r2)^2+(4/T.sigma^2)*q.2.2^2+2*smTr ((r2-1)/dH0 n)-1=_;ring
     rw [he];exact HasDerivAt.congr_deriv h2' (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
    have hcomp:=(zdd.differentiableAt (x:=Br T q (p 3))).hasDerivAt.comp_of_eq 0 h1 (by simp)
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    show tB T (line t)=smTr (Br T q (p 3+t))
    unfold tB;rw [dif_pos (show pi3L (line t) ∈ T.Omega by rw [hpi3_line];exact hOm)];simp only [hpi3_line,ht_line] <;> rfl
   have heq:=((zob T).differentiable (by simp) p |>.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp [line])).unique hdB_t;intro hf0;rw [hf0] at heq;simp only [ContinuousLinearMap.zero_apply] at heq;have hne : p 3-hCap n r2 ≠ 0:=sub_ne_zero.mpr ht
   have hmul : deriv smTr (Br T q (p 3))*(128*(p 3-hCap n r2)) ≠ 0 :=
    mul_ne_zero hd_tauB.ne' (mul_ne_zero (by norm_num) hne)
   exact hmul heq.symm
 · push_neg at ht
   by_cases hs : q.2.2 ≠ 0
   · let curve3 : ℝ -> E3:=fun a=>Psi L j (q.1,q.2.1,q.2.2+a)
     let curve : ℝ -> E4:=fun a=>e4S.symm (curve3 a,p 3);let v : E4:=e4S.symm (fderiv ℝ (Psi L j) q (0,0,1),0);have hcurve3 : HasDerivAt curve3 (fderiv ℝ (Psi L j) q (0,0,1)) 0:=by
      have hinner : HasDerivAt (fun a : ℝ=>(q.1,q.2.1,q.2.2+a)) (0,0,1) 0:=by exact (hasDerivAt_const 0 q.1).prodMk ((hasDerivAt_const 0 q.2.1).prodMk ((hasDerivAt_id (0:ℝ)).const_add q.2.2))
      exact ((zv L j).differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq 0 hinner (by simp)
     have hPsi_q : Psi L j q=pi3L p:=T.right_inv (pi3L p) hOm;have hc0 : curve 0=p:=by
      have : curve3 0=pi3L p:=by simpa [curve3] using hPsi_q
      simp only [curve,this];exact e4S.symm_apply_apply p
     have hcurve : HasDerivAt curve v 0:=by
      have hpr:=hcurve3.prodMk (hasDerivAt_const 0 (p 3));exact e4S.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hpr
     have hB_curve : ∀ᶠ a in 𝓝 (0:ℝ),tB T (curve a)=smTr (Br T (q.1,q.2.1,q.2.2+a) (p 3)):=by
      have hW_nhd : ∀ᶠ a in 𝓝 (0:ℝ),(q.1,q.2.1,q.2.2+a) ∈ T.W :=
       (T.isOpen_W.preimage (by fun_prop)).mem_nhds (by simpa using hqW)
      filter_upwards [hW_nhd] with a ha
      have hpi : pi3L (curve a)=curve3 a:=rfl;have h3 : (curve a) 3=p 3:=by simp [curve,e4a]
      have hOm_a : curve3 a ∈ T.Omega:=by rw [T.Omega_eq];exact ⟨_,ha,rfl⟩
      unfold tB;rw [hpi,h3];simp only [hOm_a,↓reduceDIte,curve3,T.left_inv _ ha]
     have hd_s : HasDerivAt (fun a=>Br T (q.1,q.2.1,q.2.2+a) (p 3))
      (2*(4/T.sigma^2)*q.2.2) 0:=by
      have h1 : HasDerivAt (fun a : ℝ=>(4/T.sigma^2)*(q.2.2+a)^2)
       (2*(4/T.sigma^2)*q.2.2) 0:=by
       have h1':=((hasDerivAt_const (0:ℝ) q.2.2).add (hasDerivAt_id (0:ℝ))).pow 2 |>.const_mul (4/T.sigma^2);exact HasDerivAt.congr_deriv h1' (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
      have heq : (fun a=>Br T (q.1,q.2.1,q.2.2+a) (p 3))=fun a =>
       64*(p 3-hCap n r2)^2+(4/T.sigma^2)*(q.2.2+a)^2+2*smTr ((r2-1)/dH0 n)-1:=by
       ext a;rfl
      rw [heq];exact ((h1.const_add (64*(p 3-hCap n r2)^2)).add_const (2*smTr ((r2-1)/dH0 n))).sub_const 1
     have hdB_a:=((zdd.differentiableAt (x:=Br T q (p 3))).hasDerivAt.comp_of_eq 0 hd_s (by simp)).congr_of_eventuallyEq hB_curve
     have heq:=((zob T).differentiable (by simp) p |>.hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve hc0.symm).unique hdB_a;intro hf0;rw [hf0] at heq;simp only [ContinuousLinearMap.zero_apply] at heq;have hsig:=T.sigma_pos
     have hmul : deriv smTr (Br T q (p 3))*(2*(4/T.sigma^2)*q.2.2) ≠ 0:=by
      apply mul_ne_zero hd_tauB.ne'
      apply mul_ne_zero (by positivity) hs
     exact hmul heq.symm
   · push_neg at hs
     have htau_mid : 0 < smTr ((r2-1)/dH0 n) ∧
      smTr ((r2-1)/dH0 n) < 1:=by
      have hBq : Br T q (p 3)=2*smTr ((r2-1)/dH0 n)-1:=by
       show 64*(p 3-hCap n r2)^2+(4/T.sigma^2)*q.2.2^2+2*smTr ((r2-1)/dH0 n)-1=_;rw [ht,hs];ring
      have hB0' : 0 < Br T q (p 3):=hB0
      have hB1' : Br T q (p 3) < 1:=hB1
      rw [hBq] at hB0' hB1';constructor <;> linarith
     have hr2_gt1 : 1 < r2:=by
      by_contra hle
      rw [st0 (div_nonpos_of_nonpos_of_nonneg (by linarith) (ze n).le)] at htau_mid;linarith
     have hr2_lt1 : r2 < 1+dH0 n:=by
      have hlt : (r2-1)/dH0 n < 1:=by
       by_contra hge
       rw [st1 (not_lt.mp hge)] at htau_mid;linarith
      rw [div_lt_one (ze n)] at hlt;linarith
     have harg_pos : 0 < (r2-1)/dH0 n:=div_pos (by linarith) (ze n);have harg_lt : (r2-1)/dH0 n < 1:=by rw [div_lt_one (ze n)];linarith
     have hd_r : 0 < deriv smTr ((r2-1)/dH0 n) :=
      zd harg_pos harg_lt
     let curve3 : ℝ -> E3:=fun a=>Psi L j ((1+a)*q.1,(1+a)*q.2.1,q.2.2);let curve : ℝ -> E4:=fun a=>e4S.symm (curve3 a,p 3);let v : E4:=e4S.symm (fderiv ℝ (Psi L j) q (q.1,q.2.1,0),0)
     have hcurve3 : HasDerivAt curve3 (fderiv ℝ (Psi L j) q (q.1,q.2.1,0)) 0:=by
      have hinner : HasDerivAt (fun a : ℝ=>((1+a)*q.1,(1+a)*q.2.1,q.2.2)) (q.1,q.2.1,0) 0:=by
       have h1 : HasDerivAt (fun a : ℝ=>(1+a)*q.1) q.1 0:=by exact HasDerivAt.congr_deriv (((hasDerivAt_id (0:ℝ)).const_add 1).mul_const q.1) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
       have h2 : HasDerivAt (fun a : ℝ=>(1+a)*q.2.1) q.2.1 0:=by exact HasDerivAt.congr_deriv (((hasDerivAt_id (0:ℝ)).const_add 1).mul_const q.2.1) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
       exact h1.prodMk (h2.prodMk (hasDerivAt_const 0 q.2.2))
      exact ((zv L j).differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq 0 hinner (by simp)
     have hPsi_q : Psi L j q=pi3L p:=T.right_inv (pi3L p) hOm;have hc0 : curve 0=p:=by
      have : curve3 0=pi3L p:=by simpa [curve3] using hPsi_q
      simp only [curve,this];exact e4S.symm_apply_apply p
     have hcurve : HasDerivAt curve v 0:=by
      have hpr:=hcurve3.prodMk (hasDerivAt_const 0 (p 3));exact e4S.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hpr
     have hB_curve : ∀ᶠ a in 𝓝 (0:ℝ),tB T (curve a)=smTr (Br T ((1+a)*q.1,(1+a)*q.2.1,q.2.2) (p 3)):=by
      have hW_nhd : ∀ᶠ a in 𝓝 (0:ℝ),((1+a)*q.1,(1+a)*q.2.1,q.2.2) ∈ T.W :=
       (T.isOpen_W.preimage (by fun_prop)).mem_nhds (by simpa using hqW)
      filter_upwards [hW_nhd] with a ha
      have hpi : pi3L (curve a)=curve3 a:=rfl;have h3 : (curve a) 3=p 3:=by simp [curve,e4a]
      have hOm_a : curve3 a ∈ T.Omega:=by rw [T.Omega_eq];exact ⟨_,ha,rfl⟩
      unfold tB;rw [hpi,h3];simp only [hOm_a,↓reduceDIte,curve3,T.left_inv _ ha]
     have hcap_nhds : ∀ᶠ a in 𝓝 (0:ℝ),hCap n (((1+a)*q.1)^2+((1+a)*q.2.1)^2) = -1/2:=by
      have hopen : IsOpen { a : ℝ | 1 < ((1+a)*q.1)^2+((1+a)*q.2.1)^2 } :=
       isOpen_lt continuous_const (by fun_prop)
      filter_upwards [hopen.mem_nhds (by simpa [r2] using hr2_gt1)] with a ha
      exact hCapN ha.le
     have hB_raw_deriv : HasDerivAt (fun a : ℝ=>Br T ((1+a)*q.1,(1+a)*q.2.1,q.2.2) (p 3))
      (2*(deriv smTr ((r2-1)/dH0 n)*((2*r2)/dH0 n))) 0:=by
      have h1 : HasDerivAt (fun a : ℝ=>64*(p 3-hCap n (((1+a)*q.1)^2+((1+a)*q.2.1)^2))^2) 0 0 :=
       (hasDerivAt_const 0 (64*(p 3-(-1/2))^2)).congr_of_eventuallyEq
        (hcap_nhds.mono fun a ha=>by simp [ha])
      have hr2_c : HasDerivAt (fun a : ℝ=>(((1+a)*q.1)^2+((1+a)*q.2.1)^2-1)/dH0 n)
       ((2*r2)/dH0 n) 0:=by
       have heq : (fun a : ℝ=>(((1+a)*q.1)^2+((1+a)*q.2.1)^2-1)/dH0 n)=fun a=>((1+a)^2*r2-1)/dH0 n:=by ext a;simp only [r2];ring
       rw [heq];have h0 : HasDerivAt (fun a : ℝ=>1+a) 1 0:=by exact HasDerivAt.congr_deriv ((hasDerivAt_id (0:ℝ)).const_add 1) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
       exact HasDerivAt.congr_deriv ((((h0.pow 2).mul_const r2).sub_const 1).div_const (dH0 n)) (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
      have h2:=((zdd.differentiableAt (x:=(r2-1)/dH0 n)).hasDerivAt.comp_of_eq 0 hr2_c (by simp [r2])).const_mul 2;have hadd:=((h1.add_const ((4/T.sigma^2)*q.2.2^2)).add h2).sub_const 1;exact HasDerivAt.congr_deriv hadd (by first | (simp;done) | (norm_num;done) | (simp;ring) | (norm_num;ring) | (push_cast;ring) | ring_nf)
     have hdB_a:=((zdd.differentiableAt (x:=Br T q (p 3))).hasDerivAt.comp_of_eq 0 hB_raw_deriv (by simp)).congr_of_eventuallyEq hB_curve
     have heq:=((zob T).differentiable (by simp) p |>.hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve hc0.symm).unique hdB_a;intro hf0;rw [hf0] at heq;simp only [ContinuousLinearMap.zero_apply] at heq
     have hpos : 0 < deriv smTr (Br T q (p 3))*(2*(deriv smTr ((r2-1)/dH0 n)*((2*r2)/dH0 n))):=by
      have hr2_p : 0 < r2:=by linarith
      have hdp:=ze n;positivity
     linarith
noncomputable def Ft {n m : ℕ} {r : Fin m -> FreeGroup (Fin n)} (T : ∀ j : Fin m,HT (r j).toWord j) (p : E4) : ℝ:=smTr (Afn n p) * ∏ j : Fin m,tB (T j) p
lemma zwc {n m : ℕ} {r : Fin m -> FreeGroup (Fin n)} (T : ∀ j : Fin m,HT (r j).toWord j) : ContDiff ℝ ∞ (Ft T):=(stcd.comp (zoc n)).mul (contDiff_prod fun j _=>zob (T j))
def Mset {n m : ℕ} {r : Fin m -> FreeGroup (Fin n)} (T : ∀ j : Fin m,HT (r j).toWord j) : Set E4 :=
 { p : E4 | Ft T p<=1/4 }
lemma ztg {n m : ℕ} {r : Fin m -> FreeGroup (Fin n)} (T : ∀ j : Fin m,HT (r j).toWord j) : IsClosed (Mset T):=isClosed_le (zwc T).continuous continuous_const
set_option maxHeartbeats 4000000 in
lemma zcg {n m : ℕ} {r : Fin m -> FreeGroup (Fin n)} (T : ∀ j : Fin m,HT (r j).toWord j) : IsCompact (Mset T):=by
 have hsub : Mset T ⊆ Metric.closedBall (0 : E4) (20*Rrad n):=by
  intro p hp;rw [Metric.mem_closedBall,dist_zero_right];have hcoord_bd : ∀ i : Fin 4,|p i| <= 10*Rrad n:=by
   by_cases hA : Afn n p < 1
   · obtain ⟨_,hdisk,hz2,ht_abs⟩:=zke hA
     have hR:=zfc n;have hz_norm:=hdisk.1;have h0 : |p 0| <= Rrad n+1:=by
      have : |((p 0 : ℂ)+(p 1 : ℂ)*Complex.I).re| <= ‖(p 0 : ℂ)+(p 1 : ℂ)*Complex.I‖ :=
       Complex.abs_re_le_norm _
      simpa using this.trans hz_norm
     have h1 : |p 1| <= Rrad n+1:=by
      have : |((p 0 : ℂ)+(p 1 : ℂ)*Complex.I).im| <= ‖(p 0 : ℂ)+(p 1 : ℂ)*Complex.I‖ :=
       Complex.abs_im_le_norm _
      simpa using this.trans hz_norm
     have h2 : |p 2| <= 2:=by
      rw [← sq_abs (p 2)] at hz2;nlinarith [abs_nonneg (p 2)]
     have h3 : |p 3| <= 5/2:=by
      have:=abs_sub_abs_le_abs_sub (p 3) (-1);rw [sub_neg_eq_add,abs_neg,abs_one] at this;linarith
     intro i;fin_cases i <;> dsimp <;> linarith
   · have htauA : smTr (Afn n p)=1 :=
      st1 (not_lt.mp hA)
     have hF : (∏ j : Fin m,tB (T j) p)<=1/4:=by simpa [Mset,Ft,htauA] using hp
     have hex : ∃ j₀ : Fin m,tB (T j₀) p < 1:=by
      by_contra hnone
      push_neg at hnone
      have h1 : ∏ j : Fin m,tB (T j) p=1 :=
       Finset.prod_eq_one fun j _=>le_antisymm (zkd _ _) (hnone j)
      linarith
     rcases hex with ⟨j₀,hj₀⟩
     obtain ⟨_,hOm,_,hr2_lt,_,ht_lt⟩:=zk (T j₀) hj₀;let q:=(T j₀).inv (pi3L p);have hqW : q ∈ (T j₀).W:=(T j₀).inv_mem_W (pi3L p) hOm;have hPsi : Psi (r j₀).toWord j₀ q=pi3L p:=(T j₀).right_inv (pi3L p) hOm;have hq2_le : |q.2.1| <= 2:=by
      have : q.2.1^2<=2:=by linarith [hr2_lt,zs n,sq_nonneg q.1]
      nlinarith [abs_nonneg q.2.1,sq_abs q.2.1]
     have hVbd:=zqd (r j₀).toWord q.1;have hMbd : ‖MC (r j₀).toWord q.1‖ <= 2*(n:ℝ)+4:=by
      have ha:=(zhc (r j₀).toWord q.1).1.1;have hb : ‖zi‖ = 7/4:=by simp [zi]
      have h1 : ‖(zy (r j₀).toWord q.1+zi)/2‖ <= (2*(n:ℝ)+2+7/4)/2:=by
       rw [norm_div,Complex.norm_ofNat];linarith [norm_add_le (zy (r j₀).toWord q.1) zi]
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs];have hre : |((zy (r j₀).toWord q.1+zi)/2).re| ≤
       ‖(zy (r j₀).toWord q.1+zi)/2‖ := Complex.abs_re_le_norm _
      have him : |((zy (r j₀).toWord q.1+zi)/2).im| ≤
       ‖(zy (r j₀).toWord q.1+zi)/2‖ := Complex.abs_im_le_norm _
      have hn0 : (0:ℝ)<=n:=Nat.cast_nonneg n;exact max_le (hre.trans (by linarith)) (him.trans (by linarith))
     have hnorm_s:=(T j₀).normal_shift_xy q (by linarith [hr2_lt,zs n])
      (by rw [(T j₀).W_eq] at hqW;exact hqW.2.le)
     have hM1 : |(MC (r j₀).toWord q.1).1| <= 2*(n:ℝ)+4 :=
      (Real.norm_eq_abs _).symm.le.trans ((norm_fst_le _).trans hMbd)
     have hM2 : |(MC (r j₀).toWord q.1).2| <= 2*(n:ℝ)+4 :=
      (Real.norm_eq_abs _).symm.le.trans ((norm_snd_le _).trans hMbd)
     have hV1 : |(VV (r j₀).toWord q.1).1| <= 2*((n:ℝ)+1) :=
      (Real.norm_eq_abs _).symm.le.trans ((norm_fst_le _).trans hVbd)
     have hV2 : |(VV (r j₀).toWord q.1).2| <= 2*((n:ℝ)+1) :=
      (Real.norm_eq_abs _).symm.le.trans ((norm_snd_le _).trans hVbd)
     have hs1 : |(q.2.2 • Nsurf m (r j₀).toWord (q.1,q.2.1)).1| <= 1/20:=by
      have : ‖(q.2.2 • Nsurf m (r j₀).toWord (q.1,q.2.1)).1‖ ≤
       ‖q.2.2 • Nsurf m (r j₀).toWord (q.1,q.2.1)‖ := by rw [Prod.norm_def];exact le_max_left _ _
      exact (Real.norm_eq_abs _).symm ▸ this.trans hnorm_s
     have hs2 : |(q.2.2 • Nsurf m (r j₀).toWord (q.1,q.2.1)).2.1| <= 1/20:=by
      have : ‖(q.2.2 • Nsurf m (r j₀).toWord (q.1,q.2.1)).2.1‖ ≤
       ‖q.2.2 • Nsurf m (r j₀).toWord (q.1,q.2.1)‖ := by
       rw [Prod.norm_def,Prod.norm_def];exact le_trans (le_max_left _ _) (le_max_right _ _)
      exact (Real.norm_eq_abs _).symm ▸ this.trans hnorm_s
     have hn0 : (0:ℝ)<=n:=Nat.cast_nonneg n;have h0 : |p 0| <= 10*Rrad n:=by
      have heq : p 0=(Psi (r j₀).toWord j₀ q).1:=by rw [hPsi];rfl
      rw [heq];change |(MC (r j₀).toWord q.1).1+q.2.1*(VV (r j₀).toWord q.1).1+(q.2.2 • Nsurf m (r j₀).toWord (q.1,q.2.1)).1| <= 10*Rrad n;have h1:=abs_add_le ((MC (r j₀).toWord q.1).1+q.2.1*(VV (r j₀).toWord q.1).1)
       (q.2.2 • Nsurf m (r j₀).toWord (q.1,q.2.1)).1
      have h2:=abs_add_le (MC (r j₀).toWord q.1).1 (q.2.1*(VV (r j₀).toWord q.1).1);have h3 : |q.2.1*(VV (r j₀).toWord q.1).1| <= 2*(2*((n:ℝ)+1)):=by rw [abs_mul];exact mul_le_mul hq2_le hV1 (abs_nonneg _) (by norm_num)
      unfold Rrad;linarith
     have h1 : |p 1| <= 10*Rrad n:=by
      have heq : p 1=(Psi (r j₀).toWord j₀ q).2.1:=by rw [hPsi];rfl
      rw [heq];change |(MC (r j₀).toWord q.1).2+q.2.1*(VV (r j₀).toWord q.1).2+(q.2.2 • Nsurf m (r j₀).toWord (q.1,q.2.1)).2.1| <= 10*Rrad n;have h1':=abs_add_le ((MC (r j₀).toWord q.1).2+q.2.1*(VV (r j₀).toWord q.1).2)
       (q.2.2 • Nsurf m (r j₀).toWord (q.1,q.2.1)).2.1
      have h2':=abs_add_le (MC (r j₀).toWord q.1).2 (q.2.1*(VV (r j₀).toWord q.1).2);have h3' : |q.2.1*(VV (r j₀).toWord q.1).2| <= 2*(2*((n:ℝ)+1)):=by rw [abs_mul];exact mul_le_mul hq2_le hV2 (abs_nonneg _) (by norm_num)
      unfold Rrad;linarith
     have h2 : |p 2| <= 10*Rrad n:=by
      have heq : p 2=(Psi (r j₀).toWord j₀ q).2.2:=by rw [hPsi];rfl
      rw [heq];exact (zfd (T j₀) hqW).le.trans (by linarith [zfc n])
     have h3 : |p 3| <= 10*Rrad n:=by
      have hcap:=zse n (q.1^2+q.2.1^2);have hlt : |p 3| <= 1:=by
       have:=abs_sub_abs_le_abs_sub (p 3) (hCap n (q.1^2+q.2.1^2));have hca : |hCap n (q.1^2+q.2.1^2)| <= 1/2:=abs_le.mpr ⟨by linarith,hcap.2⟩;linarith
      exact hlt.trans (by linarith [zfc n])
     intro i;fin_cases i <;> dsimp <;> assumption
  have hR:=zfc n;rw [← sq_le_sq₀ (norm_nonneg p) (by positivity),PiLp.norm_sq_eq_of_L2];have hsum : ∑ i : Fin 4,‖p i‖ ^ 2<=4*(10*Rrad n)^2:=by
   have hterm : ∀ i : Fin 4,‖p i‖ ^ 2<=(10*Rrad n)^2:=fun i=>by
    rw [Real.norm_eq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_bd i) 2
   calc ∑ i : Fin 4,‖p i‖ ^ 2 <= ∑ _ : Fin 4,(10*Rrad n)^2:=Finset.sum_le_sum fun i _=>hterm i
    _=4*(10*Rrad n)^2:=by simp
  linarith
 exact isCompact_closedBall (0 : E4) (20*Rrad n) |>.of_isClosed_subset (ztg T) hsub
set_option maxHeartbeats 4000000 in
lemma znc {n m : ℕ} {r : Fin m -> FreeGroup (Fin n)} (T : ∀ j : Fin m,HT (r j).toWord j) {p : E4} (hp : Ft T p=1/4) : fderiv ℝ (Ft T) p ≠ 0:=by
 by_cases hall1 : ∀ j : Fin m,tB (T j) p=1
 ·
  have htauA_eq : smTr (Afn n p)=1/4:=by
   have hprod : ∏ j : Fin m,tB (T j) p=1:=Finset.prod_eq_one fun j _=>hall1 j;simpa [Ft,hprod] using hp
  have hA0 : 0 < Afn n p:=by
   by_contra hle
   rw [st0 (not_lt.mp hle)] at htauA_eq;norm_num at htauA_eq
  have hA1 : Afn n p < 1:=by
   by_contra hle
   rw [st1 (not_lt.mp hle)] at htauA_eq;norm_num at htauA_eq
  have hfd_tauB_zero : ∀ j : Fin m,fderiv ℝ (tB (T j)) p=0:=by
   intro j;by_cases hOm : pi3L p ∈ (T j).Omega
   · have hB1 : 1<=Br (T j) ((T j).inv (pi3L p)) (p 3):=by
      by_contra hlt
      have h1:=hall1 j;unfold tB at h1;simp only [hOm,↓reduceDIte] at h1;have hpos : smTr (Br (T j) ((T j).inv (pi3L p)) (p 3)) < 1:=by
       by_cases h0 : Br (T j) ((T j).inv (pi3L p)) (p 3)<=0
       · rw [st0 h0];norm_num
       · have:=zgf ⟨(not_le.mp h0).le,(not_le.mp hlt).le⟩
          ⟨by norm_num,le_rfl⟩ (not_le.mp hlt)
         rwa [st1 le_rfl] at this
      linarith
     have hinv_c : ContDiffAt ℝ ∞ (fun x=>(T j).inv (pi3L x)) p :=
      ((T j).inv_contDiffOn (pi3L p) hOm).contDiffAt ((T j).isOpen_Omega.mem_nhds hOm) |>.comp p
       zie.contDiffAt
     have hB_at : ContDiffAt ℝ ∞ (fun x=>Br (T j) ((T j).inv (pi3L x)) (x 3)) p :=
      (zyd (T j)).contDiffAt.comp p (hinv_c.prodMk (zeb 3).contDiffAt)
     have hder0 : deriv smTr (Br (T j) ((T j).inv (pi3L p)) (p 3))=0 :=
      zab hB1
     have hchain : HasFDerivAt (fun x : E4=>smTr (Br (T j) ((T j).inv (pi3L x)) (x 3))) (0 : E4 →L[ℝ] ℝ) p:=by
      have h1:=(zdd (Br (T j) ((T j).inv (pi3L p)) (p 3))).hasDerivAt.comp_hasFDerivAt p (hB_at.differentiableAt (by simp)).hasFDerivAt
      rw [hder0,zero_smul] at h1;exact h1
     have hcongr : ∀ᶠ x in 𝓝 p,tB (T j) x=smTr (Br (T j) ((T j).inv (pi3L x)) (x 3)):=by
      filter_upwards [((T j).isOpen_Omega.preimage pi3L.continuous).mem_nhds hOm] with x hx
      have hx' : pi3L x ∈ (T j).Omega:=hx
      simp [tB,hx']
     exact (hchain.congr_of_eventuallyEq hcongr).fderiv
   · have hK : pi3L p ∈ (KC (T j))ᶜ:=fun hk=>hOm (zo (T j) hk)
     have hopen : IsOpen (pi3L ⁻¹' (KC (T j))ᶜ) :=
      ((zgc (T j)).isClosed.isOpen_compl).preimage pi3L.continuous
     have hcongr : ∀ᶠ x in 𝓝 p,tB (T j) x=1:=by
      filter_upwards [hopen.mem_nhds hK] with x hx
      exact zh (T j) hx
     exact ((hasFDerivAt_const (1:ℝ) p).congr_of_eventuallyEq hcongr).fderiv
  have hprod_der : HasFDerivAt (fun x : E4 => ∏ j : Fin m,tB (T j) x) (0 : E4 →L[ℝ] ℝ) p:=by
   have hhas:=HasFDerivAt.finsetProd (u:=(Finset.univ : Finset (Fin m)))
    (g:=fun j x=>tB (T j) x) (g':=fun j=>fderiv ℝ (tB (T j)) p) (x:=p) (fun j _=>((zob (T j)).differentiable (by simp) p).hasFDerivAt)
   refine HasFDerivAt.congr_fderiv hhas (ContinuousLinearMap.ext fun v => ?_)
   simp only [ContinuousLinearMap.zero_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul];refine Finset.sum_eq_zero fun j _ => ?_
   have hf0 : fderiv ℝ (tB (T j)) p=0:=hfd_tauB_zero j;rw [hf0,ContinuousLinearMap.zero_apply,mul_zero]
  have hA_diff : DifferentiableAt ℝ (Afn n) p:=(zoc n).differentiable (by simp) p;have htauA_der : HasFDerivAt (fun x=>smTr (Afn n x))
   (deriv smTr (Afn n p) • fderiv ℝ (Afn n) p) p:=by
   have h1:=(zdd.differentiableAt).hasDerivAt.hasFDerivAt.comp p
    hA_diff.hasFDerivAt
   exact HasFDerivAt.congr_fderiv h1 (ContinuousLinearMap.ext fun v=>by simp [smul_eq_mul,mul_comm])
  have hF_der:=htauA_der.mul hprod_der;have hprod1 : ∏ j : Fin m,tB (T j) p=1:=Finset.prod_eq_one fun j _=>hall1 j;rw [hprod1,one_smul,smul_zero,zero_add] at hF_der;rw [show fderiv ℝ (Ft T) p=_ from HasFDerivAt.fderiv (f:=Ft T) hF_der];intro hf0;have hd_pos : deriv smTr (Afn n p) ≠ 0 :=
   (zd hA0 hA1).ne'
  have hfd_ne:=zze hA0 hA1;exact hfd_ne (smul_eq_zero.mp hf0 |>.resolve_left hd_pos)
 ·
  push_neg at hall1
  rcases hall1 with ⟨j₀,hj₀_ne⟩
  have hj₀_lt : tB (T j₀) p < 1:=lt_of_le_of_ne (zkd (T j₀) p) hj₀_ne;have hK₀ : pi3L p ∈ KC (T j₀):=(zk (T j₀) hj₀_lt).1;have hOm₀ : pi3L p ∈ (T j₀).Omega:=zo (T j₀) hK₀
  have hB_lt : Br (T j₀) ((T j₀).inv (pi3L p)) (p 3) < 1 :=
   (zk (T j₀) hj₀_lt).2.2.1
  have htauB₀_pos : 0 < tB (T j₀) p:=by
   have hle : 0<=tB (T j₀) p:=zne _ _;by_contra hneg;have h0:=not_lt.mp hneg;have : Ft T p=0:=by
    unfold Ft;have : ∏ j : Fin m,tB (T j) p=0 :=
     Finset.prod_eq_zero (Finset.mem_univ j₀) (le_antisymm h0 hle)
    rw [this,mul_zero]
   linarith
  have hB0 : 0 < Br (T j₀) ((T j₀).inv (pi3L p)) (p 3):=by
   unfold tB at htauB₀_pos;simp only [hOm₀,↓reduceDIte] at htauB₀_pos;by_contra hle
   rw [st0 (not_lt.mp hle)] at htauB₀_pos;linarith
  have htauA_pos : 0 < smTr (Afn n p):=by
   by_contra hle
   have h0:=le_antisymm (not_lt.mp hle) (stnn _);unfold Ft at hp;rw [h0,zero_mul] at hp;norm_num at hp
  have hA0 : 0 < Afn n p:=by
   by_contra hle
   rw [st0 (not_lt.mp hle)] at htauA_pos;linarith
  have hother : ∀ j : Fin m,j ≠ j₀ -> ∀ᶠ x in 𝓝 p,tB (T j) x=1:=by
   intro j hne;have hnotOm : pi3L p ∉ (T j).Omega :=
    Set.disjoint_left.mp (zmd (T j₀) (T j) hne.symm) hOm₀
   have hnotK : pi3L p ∈ (KC (T j))ᶜ:=fun hk=>hnotOm (zo (T j) hk);have hopen : IsOpen (pi3L ⁻¹' (KC (T j))ᶜ) :=
    ((zgc (T j)).isClosed.isOpen_compl).preimage pi3L.continuous
   filter_upwards [hopen.mem_nhds hnotK] with x hx
   exact zh (T j) hx
  have hF_nhds : ∀ᶠ x in 𝓝 p,Ft T x=smTr (Afn n x)*tB (T j₀) x:=by
   have hfin : ∀ᶠ x in 𝓝 p,∀ j ∈ (Finset.univ.erase j₀),tB (T j) x=1 :=
    (Filter.eventually_all_finset _).mpr fun j hj=>hother j (Finset.ne_of_mem_erase hj)
   filter_upwards [hfin] with x hx
   unfold Ft;rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j₀)];have h1 : ∏ j ∈ Finset.univ.erase j₀,tB (T j) x=1:=Finset.prod_eq_one hx;rw [h1,one_mul]
  rw [(Filter.EventuallyEq.fderiv_eq hF_nhds)];by_cases hA1 : Afn n p < 1
  · exact zbd (T j₀) hOm₀ hB0 hB_lt hA0 hA1
  · have hA_ge : 1<=Afn n p:=not_lt.mp hA1
    have hder_A : HasFDerivAt (fun x=>smTr (Afn n x)) (0 : E4 →L[ℝ] ℝ) p:=by
     have hder0 : deriv smTr (Afn n p)=0 :=
      zab hA_ge
     have h1:=(zdd.differentiableAt).hasDerivAt.hasFDerivAt.comp p
      ((zoc n).differentiable (by simp) p).hasFDerivAt
     exact h1.congr_fderiv (by first | (rw [hder0];ext v;simp) | (ext v;simp [hder0]) | simp [hder0])
    have hB_diff : DifferentiableAt ℝ (tB (T j₀)) p:=(zob (T j₀)).differentiable (by simp) p;have hprod : HasFDerivAt (fun x=>smTr (Afn n x)*tB (T j₀) x) _ p:=hder_A.mul hB_diff.hasFDerivAt;rw [st1 hA_ge,one_smul,smul_zero,add_zero] at hprod;rw [hprod.fderiv];exact zte (T j₀) hOm₀ hB0 hB_lt
set_option maxHeartbeats 4000000 in
lemma zkc {n m : ℕ} {r : Fin m -> FreeGroup (Fin n)} (T : ∀ j : Fin m,HT (r j).toWord j) : IsSmoothSubmanifoldWithBoundary (Mset T):=by
 intro p hp;by_cases hbd : Ft T p < 1/4
 ·
  have hopen : IsOpen { x : E4 | Ft T x < 1/4 } :=
   isOpen_lt (zwc T).continuous continuous_const
  obtain ⟨ρ,hρ_pos,hρ_sub⟩:=Metric.isOpen_iff.mp hopen p hbd;let r0:=min ρ (1/2);have hr0_pos : 0 < r0:=lt_min hρ_pos (by norm_num);have hr0_sub : Metric.ball p r0 ⊆ Mset T :=
   fun x hx=>le_of_lt (show Ft T x < 1/4 from hρ_sub (Metric.ball_subset_ball (min_le_left _ _) hx))
  let c0 : E4:=zib 0;let e : OpenPartialHomeomorph E4 E4 :=
   ((Homeomorph.addRight (c0-p)).toOpenPartialHomeomorph).restrOpen (Metric.ball p r0) Metric.isOpen_ball
  have he_src : e.source=Metric.ball p r0:=by simp [e]
  have he_trg : e.target=Metric.ball c0 r0:=by
   ext y
   have heq : y + -(c0-p)-p=y-c0:=by abel
   change (y ∈ Set.univ ∧ y + -(c0-p) ∈ Metric.ball p r0) ↔ _
   rw [Metric.mem_ball,Metric.mem_ball,dist_eq_norm,dist_eq_norm,heq];exact and_iff_right (Set.mem_univ y)
  have hp_src : p ∈ e.source:=by rw [he_src];exact Metric.mem_ball_self hr0_pos
  have hcd1 : ContDiffOn ℝ ∞ e e.source:=by
   have h : ContDiff ℝ ∞ (fun x : E4=>x+(c0-p)):=contDiff_id.add contDiff_const;exact h.contDiffOn.congr fun x _=>rfl
  have hcd2 : ContDiffOn ℝ ∞ e.symm e.target:=by
   have h : ContDiff ℝ ∞ (fun y : E4=>y + -(c0-p)):=contDiff_id.add contDiff_const;exact h.contDiffOn.congr fun y _=>rfl
  refine ⟨e,hp_src,hcd1,hcd2,?_⟩
  rw [he_src,he_trg];have htrg_pos : Metric.ball c0 r0 ⊆ { y : E4 | 0<=y 0 }:=by
   intro y hy;have hd : ‖y-c0‖ < r0:=by simpa [Metric.mem_ball,dist_eq_norm] using hy
   have hc : |y 0-c0 0| <= ‖y-c0‖ := by
    have:=PiLp.norm_apply_le (y-c0) 0;simpa [Real.norm_eq_abs] using this
   have hc0 : c0 0=1:=by simp [c0,zc]
   have hr0_le : r0<=1/2:=min_le_right _ _;change (0:ℝ)<=y 0;linarith [(abs_lt.mp (hc.trans_lt hd)).1]
  rw [Set.inter_eq_left.mpr hr0_sub,Set.inter_eq_left.mpr htrg_pos];ext y
  simp only [Set.mem_image,Metric.mem_ball,dist_eq_norm];constructor
  · rintro ⟨x,hx,rfl⟩
    have heq : e x-c0=x-p:=by change (x+(c0-p))-c0=x-p;abel
    rwa [heq]
  · intro hy
    refine ⟨y-(c0-p),?_,?_⟩
    · have heq : y-(c0-p)-p=y-c0:=by abel
      rwa [heq]
    · change (y-(c0-p))+(c0-p)=y;abel
 ·
  have hp_eq : Ft T p=1/4:=le_antisymm hp (not_lt.mp hbd);have hfd_ne:=znc T hp_eq;have hex_i : ∃ i₀ : Fin 4,fderiv ℝ (Ft T) p (zib i₀) ≠ 0:=by
   by_contra hnone
   push_neg at hnone
   apply hfd_ne
   ext v
   rw [← zjf v,map_sum];simp [hnone]
  rcases hex_i with ⟨i₀,hi₀⟩
  let sw:=Equiv.swap (0 : Fin 4) i₀;let Φ : E4 -> E4:=fun x =>
   WithLp.toLp 2 (fun k : Fin 4=>if k=0 then 1/4-Ft T x else x (sw k))
  have hΦ_contDiff : ContDiff ℝ ∞ Φ:=by
   refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4=>ℝ)).symm.contDiff.comp ?_
   rw [contDiff_pi];intro k;by_cases hk : k=0
   · subst hk;simpa using contDiff_const.sub (zwc T)
   · simpa [hk] using zeb (sw k)
  have hΦ_coord0 : ∀ x : E4,(Φ x) 0=1/4-Ft T x:=fun x=>by simp [Φ]
  have hΦ_inj : Function.Injective (fderiv ℝ Φ p):=by
   intro h₁ h₂ heq;have hsub : h₁-h₂=0:=by
    let h:=h₁-h₂;have hh : fderiv ℝ Φ p h=0:=by rw [map_sub,heq,sub_self]
    have hcomp_k : ∀ k : Fin 4,k ≠ 0 -> h (sw k)=0:=by
     intro k hk;let projK:=zif k;have hcomp : HasFDerivAt (fun x=>(Φ x) k) (projK.comp (fderiv ℝ Φ p)) p :=
      projK.hasFDerivAt.comp p ((hΦ_contDiff.differentiable (by simp) p).hasFDerivAt)
     have hlin : HasFDerivAt (fun x : E4=>x (sw k)) (zif (sw k)) p:=(zif (sw k)).hasFDerivAt;have hfeq : (fun x : E4=>(Φ x) k)=fun x : E4=>x (sw k):=by ext x;simp [Φ,hk]
     rw [hfeq] at hcomp;have heq_f:=hcomp.unique hlin;have happ:=congrArg (fun f : E4 →L[ℝ] ℝ=>f h) heq_f;simpa [projK,zif,hh] using happ.symm
    have hother : ∀ j : Fin 4,j ≠ i₀ -> h j=0:=by
     intro j hj;have hk0 : sw j ≠ 0:=by
      intro h0
      have:=congrArg sw h0;simp only [sw,Equiv.swap_apply_self,Equiv.swap_apply_left] at this;exact hj this
     have:=hcomp_k (sw j) hk0;simpa [sw] using this
    have h_eq_smul : h=h i₀ • zib i₀:=by
     ext j
     by_cases hj : j=i₀
     · subst hj;simp [zc]
     · simp [zc,hj,hother j hj]
    have h0_zero : fderiv ℝ (Ft T) p h=0:=by
     let proj0:=zif 0;have hcomp : HasFDerivAt (fun x=>(Φ x) 0) (proj0.comp (fderiv ℝ Φ p)) p :=
      proj0.hasFDerivAt.comp p ((hΦ_contDiff.differentiable (by simp) p).hasFDerivAt)
     have hF : HasFDerivAt (fun x=>1/4-Ft T x) (-(fderiv ℝ (Ft T) p)) p :=
      (((zwc T).differentiable (by simp) p).hasFDerivAt).const_sub (1/4)
     have hfeq : (fun x : E4=>(Φ x) 0)=fun x=>1/4-Ft T x:=by ext x;simp [Φ]
     rw [hfeq] at hcomp;have happ:=congrArg (fun f : E4 →L[ℝ] ℝ=>f h) (hcomp.unique hF);simpa [proj0,zif,hh] using happ.symm
    rw [h_eq_smul,map_smul,smul_eq_mul] at h0_zero;have hi0_zero : h i₀=0:=(mul_eq_zero.mp h0_zero).resolve_right hi₀;exact h_eq_smul.trans (by rw [hi0_zero,zero_smul])
   exact sub_eq_zero.mp hsub
  let eL : E4 ≃L[ℝ] E4 :=
   (LinearEquiv.ofInjectiveEndo (fderiv ℝ Φ p : E4 →ₗ[ℝ] E4) hΦ_inj).toContinuousLinearEquiv
  have heLd : HasFDerivAt Φ (eL : E4 →L[ℝ] E4) p:=by
   have e1 : (eL : E4 →L[ℝ] E4)=fderiv ℝ Φ p:=ContinuousLinearMap.ext fun x=>rfl
   rw [e1];exact (hΦ_contDiff.differentiable (by simp) p).hasFDerivAt
  let e₀:=((hΦ_contDiff.contDiffAt (x:=p)).toOpenPartialHomeomorph Φ heLd (by simp));let U₀ : Set E4:={ x : E4 | (fderiv ℝ Φ x).det ≠ 0 };have hU₀_open : IsOpen U₀ :=
   isOpen_ne_fun (ContinuousLinearMap.continuous_det.comp (hΦ_contDiff.continuous_fderiv (by simp))) continuous_const
  have hp_U₀ : p ∈ U₀:=by
   intro h0;have h1:=LinearMap.bot_lt_ker_of_det_eq_zero (f:=(fderiv ℝ Φ p : E4 →ₗ[ℝ] E4)) h0
   rw [LinearMap.ker_eq_bot.mpr hΦ_inj] at h1;exact lt_irrefl _ h1
  let e:=e₀.restrOpen U₀ hU₀_open;have hp_src : p ∈ e.source:=⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ heLd (by simp),hp_U₀⟩;have hcd1 : ContDiffOn ℝ ∞ e e.source :=
   hΦ_contDiff.contDiffOn.congr fun x _=>rfl
  have hcd2 : ContDiffOn ℝ ∞ e.symm e.target:=by
   intro y hy;let x:=e.symm y;have hx_src : x ∈ e.source:=e.map_target hy;have hx_U₀ : x ∈ U₀:=hx_src.2;let Lx:=(fderiv ℝ Φ x).toContinuousLinearEquivOfDetNeZero hx_U₀;have hhas : HasFDerivAt e (Lx : E4 →L[ℝ] E4) x:=by
    have e2 : (Lx : E4 →L[ℝ] E4)=fderiv ℝ Φ x:=ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _
    rw [e2];exact (hΦ_contDiff.differentiable (by simp) x).hasFDerivAt
   have hcd : ContDiffAt ℝ ∞ e x:=hΦ_contDiff.contDiffAt
   exact (e.contDiffAt_symm hy hhas hcd).contDiffWithinAt
  refine ⟨e,hp_src,hcd1,hcd2,?_⟩
  ext y
  simp only [Set.mem_image,Set.mem_inter_iff,Set.mem_setOf_eq,Mset];constructor
  · rintro ⟨x,⟨hx_src,hx_M⟩,rfl⟩
    refine ⟨e.map_source hx_src,?_⟩
    change 0<=(Φ x) 0;rw [hΦ_coord0];linarith
  · rintro ⟨hy_trg,hy0⟩
    refine ⟨e.symm y,⟨e.map_target hy_trg,?_⟩,e.right_inv hy_trg⟩
    have heq : (Φ (e.symm y)) 0=y 0:=by
     change (e (e.symm y)) 0=y 0;rw [e.right_inv hy_trg]
    rw [hΦ_coord0] at heq;linarith
end SmoothHandlebody
section FundamentalGroupCalc
noncomputable def pBase (n : ℕ) : E4:=e4S.symm ((baseD.re,baseD.im,0),-1/2)
noncomputable def Fsub {n m : ℕ} {r : Fin m -> FreeGroup (Fin n)} (T : ∀ j : Fin m,HT (r j).toWord j) (k : ℕ) (p : E4) : ℝ:=smTr (Afn n p) * ∏ j : Fin m,(if (j : ℕ) < k then tB (T j) p else 1)
def Msub {n m : ℕ} {r : Fin m -> FreeGroup (Fin n)} (T : ∀ j : Fin m,HT (r j).toWord j) (k : ℕ) : Set E4 :=
 { p : E4 | Fsub T k p<=1/4 }
set_option maxHeartbeats 4000000 in
lemma Msub_eq_Mset {n m : ℕ} {r : Fin m -> FreeGroup (Fin n)} (T : ∀ j : Fin m,HT (r j).toWord j) : Msub T m=Mset T:=by
 ext p
 simp only [Msub,Mset,Fsub,Ft,mem_setOf_eq];have hprod : (∏ j : Fin m,if (j : ℕ) < m then tB (T j) p else 1) = ∏ j : Fin m,tB (T j) p :=
  Finset.prod_congr rfl fun j _=>if_pos j.isLt
 rw [hprod]
lemma Msub_mono {n m : ℕ} {r : Fin m -> FreeGroup (Fin n)} (T : ∀ j : Fin m,HT (r j).toWord j) (k : ℕ) : Msub T k ⊆ Msub T (k+1):=by
 intro p hp;simp only [Msub,mem_setOf_eq,Fsub] at hp ⊢;have hle : ∏ j : Fin m,(if (j : ℕ) < k+1 then tB (T j) p else 1) ≤
  ∏ j : Fin m,(if (j : ℕ) < k then tB (T j) p else 1):=by
  refine Finset.prod_le_prod (fun j _ => ?_) (fun j _ => ?_)
  · split_ifs
    · exact zne (T j) p
    · norm_num
  · split_ifs with h1 h2
    · exact le_rfl
    · exact zkd (T j) p
    · exfalso;omega
    · exact le_rfl
 exact (mul_le_mul_of_nonneg_left hle (stnn _)).trans hp
lemma pBase_Afn (n : ℕ) : Afn n (pBase n) = -1:=by
 have hc : ((pBase n) 0,(pBase n) 1) ∈ UCore n:=by
  have h0 : (pBase n) 0=0:=by simp [pBase,e4a,baseD]
  have h1 : (pBase n) 1=5/4:=by simp [pBase,e4a,baseD]
  rw [h0,h1];have hR:=zfc n;refine ⟨by nlinarith,fun i => ?_⟩
  nlinarith [sq_nonneg (0-2*(i:ℝ))]
 have hz : |(pBase n) 2| <= 1:=by
  have h2 : (pBase n) 2=0:=by simp [pBase,e4a]
  rw [h2];norm_num
 rw [zq hc hz];have h3 : (pBase n) 3 = -1/2:=by simp [pBase,e4a]
 rw [h3,st0 (by norm_num)];ring
lemma zm {n m : ℕ} {r : Fin m -> FreeGroup (Fin n)} (T : ∀ j : Fin m,HT (r j).toWord j) (k : ℕ) : pBase n ∈ Msub T k:=by
 simp only [Msub,mem_setOf_eq,Fsub,pBase_Afn,st0 (by norm_num : (-1:ℝ)<=0),zero_mul];norm_num
noncomputable def wpM {n m : ℕ} {r : Fin m -> FreeGroup (Fin n)} (T : ∀ j : Fin m,HT (r j).toWord j) (k : ℕ) (L : List (Fin n × Bool)) : Path (⟨pBase n,zm T k⟩ : Msub T k) ⟨pBase n,zm T k⟩ where
 toFun t:=⟨e4S.symm (((wpR L t).re,(wpR L t).im,0),-1/2),by
  have hb:=(zlc L t).1;have hR : 2*(n:ℝ)+2<=Rrad n-1:=by unfold Rrad;linarith
  have hmem : wpR L t ∈ dH n (2*(n:ℝ)+3) (7/10) :=
   ⟨hb.1.trans (by linarith),fun i=>(by norm_num : (7/10:ℝ)<=4/5).trans (hb.2 i)⟩
  have hc:=zp n (zub n hmem);have hA : Afn n (e4S.symm (((wpR L t).re,(wpR L t).im,0),-1/2)) = -1:=by
   have hc' : ((e4S.symm (((wpR L t).re,(wpR L t).im,0),(-1/2:ℝ))) 0,(e4S.symm (((wpR L t).re,(wpR L t).im,0),(-1/2:ℝ))) 1) ∈ UCore n:=by
    simpa [e4a] using hc
   have hz' : |(e4S.symm (((wpR L t).re,(wpR L t).im,0),(-1/2:ℝ))) 2| <= 1:=by simp [e4a]
   rw [zq hc' hz'];simp [e4a,st0 (by norm_num : (-1/2+1:ℝ)^2-1/2<=0)];norm_num
  simp only [Msub,mem_setOf_eq,Fsub,hA,st0 (by norm_num : (-1:ℝ)<=0),zero_mul];norm_num⟩
 continuous_toFun:=by
  refine Continuous.subtype_mk ?_ _
  refine e4S.symm.continuous.comp ?_
  refine Continuous.prodMk (Continuous.prodMk ?_ (Continuous.prodMk ?_ continuous_const)) continuous_const
  · exact Complex.continuous_re.comp ((znb L).continuous.comp csv)
  · exact Complex.continuous_im.comp ((znb L).continuous.comp csv)
 source':=Subtype.ext (by
  simp only [Set.Icc.coe_zero,zcb L (s:=0) (by norm_num),pBase])
 target':=Subtype.ext (by
  simp only [Set.Icc.coe_one,zr L (s:=1) (by norm_num),pBase])
set_option maxHeartbeats 4000000 in
lemma zuf {n m : ℕ} {r : Fin m -> FreeGroup (Fin n)} (T : ∀ j : Fin m,HT (r j).toWord j) : PathConnectedSpace (Msub T 0) ∧ ∃ ψ : FundamentalGroup (Msub T 0) ⟨pBase n,zm T 0⟩ ≃* FreeGroup (Fin n),
 ∀ L : List (Fin n × Bool),ψ ⟦wpM T 0 L⟧ = FreeGroup.mk L:=by
 obtain ⟨cq,hcq0,hcq1,hcq_val,zqe⟩:=stqEx;have hcq01:=And.intro hcq0 hcq1;have hM0_iff : ∀ p : E4,p ∈ Msub T 0 ↔ Afn n p<=cq:=by
  intro p;simp only [Msub,mem_setOf_eq,Fsub,not_lt_zero',↓reduceIte,Finset.prod_const_one,mul_one];exact (zqe _).1
 let M0_2D : Set ℂ:={ z : ℂ | 4*(gZero n z.re z.im-1/4)<=cq };have hM0_2D_g : ∀ z ∈ M0_2D,gZero n z.re z.im < 1/2:=by
  intro z hz;have : 4*(gZero n z.re z.im-1/4)<=cq:=hz;linarith [hcq01.2]
 have hM0_2D_sub : ∀ z ∈ M0_2D,z ∈ dH n (Rrad n+1) (1/2):=fun z hz=>by have h:=zyb (n:=n) (x:=z.re) (y:=z.im) (by linarith [hM0_2D_g z hz]);rwa [Complex.re_add_im] at h
 let X_ret:=dH n (Rrad n-1) (3/4);have hR_ret : 2*(n:ℝ)+2<=Rrad n-1:=by unfold Rrad;linarith
 have hX_sub : ∀ z ∈ X_ret,z ∈ M0_2D:=by
  intro z hz;have hmem : z ∈ dH n (2*(n:ℝ)+3) (7/10):=by
   refine ⟨hz.1.trans (by unfold Rrad;linarith),fun i=>(by norm_num : (7/10:ℝ)<=3/4).trans (hz.2 i)⟩
  have hc:=zp n (zub n hmem);simp only [M0_2D,mem_setOf_eq,zjc hc];linarith [hcq01.1]
 let to2D : C(Msub T 0,M0_2D):=⟨fun p=>⟨(p.1 0 : ℂ)+(p.1 1 : ℂ)*Complex.I,by
  have hA:=(hM0_iff p.1).mp p.2;have h1:=stnn ((p.1 2)^2-1);have h2:=stnn ((p.1 3+1)^2-1/2);change 4*(gZero n ((p.1 0 : ℂ)+(p.1 1 : ℂ)*Complex.I).re ((p.1 0 : ℂ)+(p.1 1 : ℂ)*Complex.I).im-1/4)<=cq
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,mul_zero,Complex.ofReal_im,Complex.I_im,mul_one,sub_zero,add_zero,Complex.add_im,Complex.mul_im,zero_mul,zero_add];unfold Afn at hA;linarith⟩,by
  refine Continuous.subtype_mk ?_ _
  have h0 : Continuous (fun p : Msub T 0=>p.1 0):=(PiLp.continuous_apply 2 (fun _ : Fin 4=>ℝ) 0).comp csv
  have h1 : Continuous (fun p : Msub T 0=>p.1 1):=(PiLp.continuous_apply 2 (fun _ : Fin 4=>ℝ) 1).comp csv
  have h2 : Continuous (fun p : Msub T 0=>((p.1 0:ℝ) : ℂ)):=Complex.continuous_ofReal.comp h0
  have h3 : Continuous (fun p : Msub T 0=>((p.1 1:ℝ) : ℂ)):=Complex.continuous_ofReal.comp h1
  exact h2.add (h3.mul continuous_const)⟩
 let of2D : C(M0_2D,Msub T 0):=⟨fun z=>⟨e4S.symm ((z.1.re,z.1.im,0),-1/2),by
  rw [hM0_iff];have h0 : (e4S.symm ((z.1.re,z.1.im,0),(-1/2:ℝ))) 0=z.1.re:=rfl;have h1 : (e4S.symm ((z.1.re,z.1.im,0),(-1/2:ℝ))) 1=z.1.im:=rfl;have h2 : (e4S.symm ((z.1.re,z.1.im,0),(-1/2:ℝ))) 2=0:=rfl
  have h3 : (e4S.symm ((z.1.re,z.1.im,0),(-1/2:ℝ))) 3 = -1/2:=rfl;simp only [Afn,h0,h1,h2,h3];rw [st0 (by norm_num),st0 (by norm_num)];simpa [M0_2D,mul_zero,add_zero] using z.2⟩,by
  refine Continuous.subtype_mk ?_ _
  refine e4S.symm.continuous.comp ?_
  exact Continuous.prodMk (Continuous.prodMk (Complex.continuous_re.comp csv) (Continuous.prodMk (Complex.continuous_im.comp csv) continuous_const)) continuous_const⟩
 have hstep_A : ∀ (s : I) (p : Msub T 0),e4S.symm ((p.1 0,p.1 1,(1-(s:ℝ))*p.1 2),(1-(s:ℝ))*p.1 3+(s:ℝ)*(-1/2)) ∈ Msub T 0:=by
  intro s p;rw [hM0_iff];have hA:=(hM0_iff p.1).mp p.2;have h0 : (e4S.symm ((p.1 0,p.1 1,(1-(s:ℝ))*p.1 2),(1-(s:ℝ))*p.1 3+(s:ℝ)*(-1/2))) 0=p.1 0:=rfl
  have h1 : (e4S.symm ((p.1 0,p.1 1,(1-(s:ℝ))*p.1 2),(1-(s:ℝ))*p.1 3+(s:ℝ)*(-1/2))) 1=p.1 1:=rfl;have h2 : (e4S.symm ((p.1 0,p.1 1,(1-(s:ℝ))*p.1 2),(1-(s:ℝ))*p.1 3+(s:ℝ)*(-1/2))) 2=(1-(s:ℝ))*p.1 2:=rfl
  have h3 : (e4S.symm ((p.1 0,p.1 1,(1-(s:ℝ))*p.1 2),(1-(s:ℝ))*p.1 3+(s:ℝ)*(-1/2))) 3=(1-(s:ℝ))*p.1 3+(s:ℝ)*(-1/2):=rfl;have hz_le : ((1-(s:ℝ))*p.1 2)^2-1<=(p.1 2)^2-1:=by
   have hs0:=s.2.1;have hs1:=s.2.2;have hsq : (1-(s:ℝ))^2<=1:=by nlinarith
   nlinarith [sq_nonneg (p.1 2)]
  have ht_le : smTr (((1-(s:ℝ))*p.1 3+(s:ℝ)*(-1/2)+1)^2-1/2) ≤
   smTr ((p.1 3+1)^2-1/2):=by
   let u:=(1-(s:ℝ))*(p.1 3+1)+(s:ℝ)*(1/2);have hu : ((1-(s:ℝ))*p.1 3+(s:ℝ)*(-1/2)+1)=u:=by simp only [u];ring
   rw [hu];by_cases hu2 : u^2<=1/2
   · rw [st0 (by linarith)]
     exact stnn _
   · have hgt : 1/2 < u^2:=not_le.mp hu2
     have hu_abs : 1/2 < |u| := by rw [← sq_abs u] at hgt;nlinarith [abs_nonneg u]
     have hu_le_max : |u| <= (1-(s:ℝ))*|p.1 3+1|+(s:ℝ)*(1/2):=by
      have:=abs_add_le ((1-(s:ℝ))*(p.1 3+1)) ((s:ℝ)*(1/2));rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr s.2.2),abs_of_nonneg s.2.1,abs_of_nonneg (by norm_num : (0:ℝ)<=1/2)] at this;exact this
     have hp_ge : |u| <= |p.1 3+1| := by
      by_contra hlt
      have : (1-(s:ℝ))*|p.1 3+1|+(s:ℝ)*(1/2) < |u| := by
       have hs0:=s.2.1;have hs1:=s.2.2;by_cases hs_zero : (s:ℝ)=0
       · rw [hs_zero] at hu_le_max;simp at hu_le_max;linarith
       · have : 0 < (s:ℝ):=lt_of_le_of_ne hs0 (Ne.symm hs_zero)
         nlinarith
      linarith
     have hsq : u^2<=(p.1 3+1)^2:=by
      rw [← sq_abs u,<- sq_abs (p.1 3+1)];exact pow_le_pow_left₀ (abs_nonneg _) hp_ge 2
     exact Real.smoothTransition.monotone (by linarith)
  have htau_z:=Real.smoothTransition.monotone hz_le;simp only [Afn,h0,h1,h2,h3];unfold Afn at hA;linarith
 let heq1 : Msub T 0 ≃ₕ M0_2D :=
  { toFun:=to2D
    invFun:=of2D
    left_inv:=ContinuousMap.Homotopic.symm ⟨{
     toFun:=fun sp=>⟨e4S.symm ((sp.2.1 0,sp.2.1 1,(1-(sp.1:ℝ))*sp.2.1 2),(1-(sp.1:ℝ))*sp.2.1 3+(sp.1:ℝ)*(-1/2)),hstep_A sp.1 sp.2⟩
     continuous_toFun:=by
      refine Continuous.subtype_mk ?_ _
      refine e4S.symm.continuous.comp ?_
      have h0 : Continuous (fun sp : I × Msub T 0=>sp.2.1 0) :=
       (PiLp.continuous_apply 2 (fun _ : Fin 4=>ℝ) 0).comp (continuous_subtype_val.comp continuous_snd)
      have h1 : Continuous (fun sp : I × Msub T 0=>sp.2.1 1) :=
       (PiLp.continuous_apply 2 (fun _ : Fin 4=>ℝ) 1).comp (continuous_subtype_val.comp continuous_snd)
      have h2 : Continuous (fun sp : I × Msub T 0=>sp.2.1 2) :=
       (PiLp.continuous_apply 2 (fun _ : Fin 4=>ℝ) 2).comp (continuous_subtype_val.comp continuous_snd)
      have h3 : Continuous (fun sp : I × Msub T 0=>sp.2.1 3) :=
       (PiLp.continuous_apply 2 (fun _ : Fin 4=>ℝ) 3).comp (continuous_subtype_val.comp continuous_snd)
      fun_prop
     map_zero_left:=fun p=>Subtype.ext (by
      ext i;fin_cases i <;> simp [e4a])
     map_one_left:=fun p=>Subtype.ext (by
      ext i;fin_cases i <;> simp [of2D,to2D,e4a]) }⟩
    right_inv:=⟨{
     toFun:=fun sz=>sz.2
     continuous_toFun:=continuous_snd
     map_zero_left:=fun z=>Subtype.ext (by simp [to2D,of2D,e4a,Complex.re_add_im])
     map_one_left:=fun z=>rfl }⟩ }
 let projDisk (z : ℂ) : ℂ:=((Rrad n-1)/max (Rrad n-1) ‖z‖:ℝ) • z;let radOut (i : Fin n) (z : ℂ) : ℂ :=
  ((max 0 (3/4/max (1/2) ‖z-2*(i : ℂ)‖ - 1):ℝ)) • (z-2*(i : ℂ))
 let ret2D (z : ℂ) : ℂ:=projDisk z+∑ i : Fin n,radOut i (projDisk z);have hproj_cont : Continuous projDisk:=by
  unfold projDisk;refine Continuous.smul (continuous_const.div (continuous_const.max continuous_norm) fun z => ?_)
   continuous_id
  have:=zfc n;exact (lt_of_lt_of_le (by linarith) (le_max_left (Rrad n-1) ‖z‖)).ne'
 have hret_cont : Continuous ret2D:=by
  unfold ret2D;refine hproj_cont.add (continuous_finset_sum _ fun i _ => ?_)
  unfold radOut;refine Continuous.smul (continuous_const.max ((continuous_const.div
   (continuous_const.max (continuous_norm.comp (hproj_cont.sub continuous_const))) fun z=>(lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _)).ne').sub continuous_const))
   (hproj_cont.sub continuous_const)
 have hRne : Rrad n-1 ≠ 0:=ne_of_gt (by linarith [zfc n])
 have hprojE : ∀ z : ℂ,‖z‖ <= Rrad n-1 -> projDisk z=z:=fun z hz=>by
  show (((Rrad n-1)/max (Rrad n-1) ‖z‖:ℝ)) • z=z;rw [max_eq_left hz,div_self hRne,one_smul]
 have hradE : ∀ (i : Fin n) (z : ℂ),3/4/max (1/2) ‖z-2*(i : ℂ)‖ - 1<=0 -> radOut i z=0:=fun i z hz=>by
  show ((max 0 (3/4/max (1/2) ‖z-2*(i : ℂ)‖ - 1):ℝ)) • (z-2*(i : ℂ))=0;rw [max_eq_left hz,zero_smul]
 have hproj_norm : ∀ z : ℂ,‖projDisk z‖ = min ‖z‖ (Rrad n-1):=by
  intro z;have hR3 : 3<=Rrad n-1:=by linarith [zfc n]
  by_cases hz : ‖z‖ <= Rrad n-1
  · rw [min_eq_left hz,hprojE z hz]
  · have hgt:=not_le.mp hz
    rw [min_eq_right hgt.le];simp only [projDisk,max_eq_right hgt.le,Complex.real_smul,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs];have hpos : 0 < ‖z‖ := by linarith
    rw [abs_of_pos (div_pos (by linarith) hpos),div_mul_cancel₀ _ hpos.ne']
 have hproj_dist : ∀ z : ℂ,Rrad n-1 < ‖z‖ -> ∀ i : Fin n,3 < ‖projDisk z-2*(i : ℂ)‖ := by
  intro z hz i;have hi : (i:ℝ)+1<=n:=by exact_mod_cast i.isLt
  have hp : ‖projDisk z‖ = Rrad n-1:=by rw [hproj_norm,min_eq_right hz.le]
  have htri:=norm_sub_norm_le (projDisk z) (2*(i : ℂ));have h2i : ‖2*(i : ℂ)‖ = 2*(i:ℝ):=by simp [Complex.norm_natCast]
  unfold Rrad at hp hR_ret;linarith
 have hret_step : ∀ (z : ℂ) (hz : z ∈ M0_2D) (s : I),gZero n ((1-(s:ℝ)) • z+(s:ℝ) • ret2D z).re
  ((1-(s:ℝ)) • z+(s:ℝ) • ret2D z).im<=gZero n z.re z.im ∧
  (s=1 -> ((1-(s:ℝ)) • z+(s:ℝ) • ret2D z) ∈ X_ret):=by
  intro z hz s;have hdisk:=hM0_2D_sub z hz;have hR3 : 3<=Rrad n-1:=by linarith [zfc n]
  let zt:=(1-(s:ℝ)) • z+(s:ℝ) • ret2D z;by_cases houter : Rrad n-1 < ‖z‖
  · have hrad0 : ∀ i : Fin n,radOut i (projDisk z)=0:=fun i=>by
     have hd:=hproj_dist z houter i;have hlt : 3/4/max (1/2) ‖projDisk z-2*(i : ℂ)‖ - 1<=0:=by
      rw [max_eq_right (by linarith)];rw [sub_nonpos,div_le_one (by linarith)];linarith
     exact hradE i _ hlt
    have hret_eq : ret2D z=projDisk z:=by simp [ret2D,Finset.sum_eq_zero fun i _=>hrad0 i]
    have hzt_eq : zt=((1-(s:ℝ))+(s:ℝ)*((Rrad n-1)/‖z‖):ℝ) • z:=by
     simp only [zt,hret_eq,projDisk,max_eq_right houter.le];module
    have hscal : (Rrad n-1)/‖z‖ <= (1-(s:ℝ))+(s:ℝ)*((Rrad n-1)/‖z‖) ∧
     (1-(s:ℝ))+(s:ℝ)*((Rrad n-1)/‖z‖)<=1:=by
     have hle1 : (Rrad n-1)/‖z‖ <= 1:=div_le_one_of_le₀ houter.le (norm_nonneg z);have hs0:=s.2.1;have hs1:=s.2.2;constructor <;> nlinarith
    have hnorm_zt : Rrad n-1<=‖zt‖ /\ ‖zt‖ <= ‖z‖ := by
     have hpos : 0 < (1-(s:ℝ))+(s:ℝ)*((Rrad n-1)/‖z‖):=by
      have : 0 < (Rrad n-1)/‖z‖ := div_pos (by linarith) (by linarith);linarith [hscal.1]
     rw [hzt_eq,Complex.real_smul,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos];constructor
     · have:=mul_le_mul_of_nonneg_right hscal.1 (norm_nonneg z)
       rwa [div_mul_cancel₀ _ (ne_of_gt (by linarith) : ‖z‖ ≠ 0)] at this
     · exact mul_le_of_le_one_left (norm_nonneg z) hscal.2
    have hholes_zt : ∀ i : Fin n,3/4<=‖zt-2*(i : ℂ)‖ := fun i=>by
     have hi : (i:ℝ)+1<=n:=by exact_mod_cast i.isLt
     have htri:=norm_sub_norm_le zt (2*(i : ℂ));have h2i : ‖2*(i : ℂ)‖ = 2*(i:ℝ):=by simp [Complex.norm_natCast]
     unfold Rrad at hnorm_zt;linarith
    constructor
    · have hsum_z : ∀ i : Fin n,
       1-smTr (((z.re-2*(i:ℝ))^2+z.im^2-1/4)/(1/8))=0:=fun i=>by
       have hi : (i:ℝ)+1<=n:=by exact_mod_cast i.isLt
       have htri:=norm_sub_norm_le z (2*(i : ℂ));have h2i : ‖2*(i : ℂ)‖ = 2*(i:ℝ):=by simp [Complex.norm_natCast]
       have h38 : 3/8<=(z.re-2*(i:ℝ))^2+z.im^2:=by
        have hge1 : 1<=‖z-2*(i : ℂ)‖ := by unfold Rrad at houter;linarith
        have:=pow_le_pow_left₀ (by norm_num : (0:ℝ)<=1) hge1 2;rw [nsq2] at this;linarith
       rw [st1 (by linarith),sub_self]
      have hsum_zt : ∀ i : Fin n,1-smTr (((zt.re-2*(i:ℝ))^2+zt.im^2-1/4)/(1/8))=0:=fun i=>by
       have h38 : 3/8<=(zt.re-2*(i:ℝ))^2+zt.im^2:=by
        have:=pow_le_pow_left₀ (by norm_num : (0:ℝ)<=3/4) (hholes_zt i) 2;rw [nsq2] at this;linarith
       rw [st1 (by linarith),sub_self]
      have e1 : gZero n zt.re zt.im=smTr ((zt.re^2+zt.im^2-(Rrad n^2-1))/2):=by unfold gZero;rw [Finset.sum_eq_zero fun i _=>hsum_zt i,add_zero]
      have e2 : gZero n z.re z.im=smTr ((z.re^2+z.im^2-(Rrad n^2-1))/2):=by unfold gZero;rw [Finset.sum_eq_zero fun i _=>hsum_z i,add_zero]
      change gZero n zt.re zt.im<=gZero n z.re z.im;rw [e1,e2];apply Real.smoothTransition.monotone
      have hsq : zt.re^2+zt.im^2<=z.re^2+z.im^2:=by
       have h:=pow_le_pow_left₀ (norm_nonneg zt) hnorm_zt.2 2;rwa [nsq,nsq] at h
      linarith
    · intro hs1
      have hzt1 : zt=projDisk z:=by simp only [zt];rw [hret_eq,hs1];simp
      change zt ∈ X_ret;rw [hzt1];exact ⟨by rw [hproj_norm,min_eq_right houter.le],fun i=>(by linarith [hproj_dist z houter i])⟩
  · have hleR : ‖z‖ <= Rrad n-1:=not_lt.mp houter
    have hproj_eq : projDisk z=z:=hprojE z hleR
    by_cases hhole : ∃ i₀ : Fin n,‖z-2*(i₀ : ℂ)‖ < 3/4
    · rcases hhole with ⟨i₀,hi₀⟩
      have hother : ∀ j : Fin n,j ≠ i₀ -> 5/4 < ‖z-2*(j : ℂ)‖ := fun j hj=>by
       have hdiff : (2:ℝ)<=‖2*(j : ℂ)-2*(i₀ : ℂ)‖ := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with h | h
        · have : (j:ℝ)+1<=i₀:=by exact_mod_cast h
          have heq : 2*(j : ℂ)-2*(i₀ : ℂ)=((2*((j:ℝ)-i₀):ℝ) : ℂ):=by push_cast;ring
          rw [heq,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith)];linarith
        · have : (i₀:ℝ)+1<=j:=by exact_mod_cast h
          have heq : 2*(j : ℂ)-2*(i₀ : ℂ)=((2*((j:ℝ)-i₀):ℝ) : ℂ):=by push_cast;ring
          rw [heq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)];linarith
       have htri:=norm_sub_norm_le (2*(j : ℂ)-2*(i₀ : ℂ)) (z-2*(i₀ : ℂ));have heq : (2*(j : ℂ)-2*(i₀ : ℂ))-(z-2*(i₀ : ℂ)) = -(z-2*(j : ℂ)):=by ring
       rw [heq,norm_neg] at htri;linarith
      have hrad_other : ∀ j : Fin n,j ≠ i₀ -> radOut j z=0:=fun j hj=>by
       have h54:=hother j hj;have harg : 3/4/max (1/2) ‖z-2*(j : ℂ)‖ - 1<=0:=by rw [max_eq_right (by linarith),sub_nonpos,div_le_one (by linarith)];linarith
       exact hradE j z harg
      have hi₀_ge : 1/2<=‖z-2*(i₀ : ℂ)‖ := hdisk.2 i₀;have hi₀_rad : radOut i₀ z=((3/4/‖z-2*(i₀ : ℂ)‖ - 1:ℝ)) • (z-2*(i₀ : ℂ)):=by
       have h1 : max (1/2) ‖z-2*(i₀ : ℂ)‖ = ‖z-2*(i₀ : ℂ)‖ := max_eq_right hi₀_ge;have h2 : 0<=3/4/‖z-2*(i₀ : ℂ)‖ - 1:=by rw [sub_nonneg,one_le_div (by linarith)];exact hi₀.le
       show ((max 0 (3/4/max (1/2) ‖z-2*(i₀ : ℂ)‖ - 1):ℝ)) • (z-2*(i₀ : ℂ))=_;rw [h1,max_eq_right h2]
      have hret_eq : ret2D z=z+radOut i₀ z:=by
       show projDisk z+∑ i : Fin n,radOut i (projDisk z)=_;rw [hproj_eq,<- Finset.add_sum_erase _ _ (Finset.mem_univ i₀)];rw [Finset.sum_eq_zero fun j hj=>hrad_other j (Finset.ne_of_mem_erase hj),add_zero]
      have hzt_eq : zt-2*(i₀ : ℂ)=((1-(s:ℝ))+(s:ℝ)*(3/4/‖z-2*(i₀ : ℂ)‖):ℝ) • (z-2*(i₀ : ℂ)):=by
       simp only [zt,hret_eq,hi₀_rad];module
      have hscal : 1<=(1-(s:ℝ))+(s:ℝ)*(3/4/‖z-2*(i₀ : ℂ)‖) ∧
       (1-(s:ℝ))+(s:ℝ)*(3/4/‖z-2*(i₀ : ℂ)‖)<=3/4/‖z-2*(i₀ : ℂ)‖ := by
       have hge1 : 1<=3/4/‖z-2*(i₀ : ℂ)‖ := by rw [one_le_div (by linarith)];exact hi₀.le
       have hs0:=s.2.1;have hs1:=s.2.2;constructor <;> nlinarith
      have hnorm_i₀ : ‖z-2*(i₀ : ℂ)‖ <= ‖zt-2*(i₀ : ℂ)‖ /\ ‖zt-2*(i₀ : ℂ)‖ <= 3/4:=by
       have hpos : 0 < (1-(s:ℝ))+(s:ℝ)*(3/4/‖z-2*(i₀ : ℂ)‖):=by linarith
       rw [hzt_eq,Complex.real_smul,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos];constructor
       · exact le_mul_of_one_le_left (norm_nonneg _) hscal.1
       · exact (mul_le_mul_of_nonneg_right hscal.2 (norm_nonneg _)).trans_eq
          (div_mul_cancel₀ _ (ne_of_gt (by linarith) : ‖z-2*(i₀ : ℂ)‖ ≠ 0))
      have hzt_norm : ‖zt‖ <= Rrad n-1:=by
       have hi : (i₀:ℝ)+1<=n:=by exact_mod_cast i₀.isLt
       calc ‖zt‖ <= ‖2*(i₀ : ℂ)‖ + ‖zt-2*(i₀ : ℂ)‖ := by
             have:=norm_add_le (2*(i₀ : ℂ)) (zt-2*(i₀ : ℂ));simpa using this
        _<=2*i₀+3/4:=by simp [Complex.norm_natCast];linarith [hnorm_i₀.2]
        _<=Rrad n-1:=by unfold Rrad;linarith
      have hzt_other : ∀ j : Fin n,j ≠ i₀ -> 3/4<=‖zt-2*(j : ℂ)‖ := fun j hj=>by
       have hdiff : (2:ℝ)<=‖2*(j : ℂ)-2*(i₀ : ℂ)‖ := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with h | h
        · have : (j:ℝ)+1<=i₀:=by exact_mod_cast h
          have heq : 2*(j : ℂ)-2*(i₀ : ℂ)=((2*((j:ℝ)-i₀):ℝ) : ℂ):=by push_cast;ring
          rw [heq,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith)];linarith
        · have : (i₀:ℝ)+1<=j:=by exact_mod_cast h
          have heq : 2*(j : ℂ)-2*(i₀ : ℂ)=((2*((j:ℝ)-i₀):ℝ) : ℂ):=by push_cast;ring
          rw [heq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)];linarith
       have htri:=norm_sub_norm_le (2*(j : ℂ)-2*(i₀ : ℂ)) (zt-2*(i₀ : ℂ));have heq : (2*(j : ℂ)-2*(i₀ : ℂ))-(zt-2*(i₀ : ℂ)) = -(zt-2*(j : ℂ)):=by ring
       rw [heq,norm_neg] at htri;linarith [hnorm_i₀.2]
      constructor
      · have hout_zt : smTr ((zt.re^2+zt.im^2-(Rrad n^2-1))/2)=0:=by
         have hsq : zt.re^2+zt.im^2<=(Rrad n-1)^2:=by
          have:=pow_le_pow_left₀ (norm_nonneg zt) hzt_norm 2;rwa [nsq] at this
         apply st0
         have:=zfc n;have h5 : (Rrad n-1)^2=Rrad n^2-2*Rrad n+1:=by ring
         linarith
        have hout_z : smTr ((z.re^2+z.im^2-(Rrad n^2-1))/2)=0:=by
         have hsq : z.re^2+z.im^2<=(Rrad n-1)^2:=by
          have:=pow_le_pow_left₀ (norm_nonneg z) hleR 2;rwa [nsq] at this
         apply st0
         have:=zfc n;have h5 : (Rrad n-1)^2=Rrad n^2-2*Rrad n+1:=by ring
         linarith
        have hsum_z : ∑ j : Fin n,(1-smTr (((z.re-2*(j:ℝ))^2+z.im^2-1/4)/(1/8)))=1-smTr (((z.re-2*(i₀:ℝ))^2+z.im^2-1/4)/(1/8)):=by
         rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)];have hz0 : ∑ j ∈ Finset.univ.erase i₀,(1-smTr (((z.re-2*(j:ℝ))^2+z.im^2-1/4)/(1/8)))=0 :=
          Finset.sum_eq_zero fun j hj=>by
           have hj_ne:=Finset.ne_of_mem_erase hj;have h38 : 3/8<=(z.re-2*(j:ℝ))^2+z.im^2:=by
            have hlt:=pow_le_pow_left₀ (by norm_num : (0:ℝ)<=5/4) (hother j hj_ne).le 2;rw [nsq2] at hlt;linarith
           rw [st1 (by linarith),sub_self]
         rw [hz0,add_zero]
        have hsum_zt : ∑ j : Fin n,(1-smTr (((zt.re-2*(j:ℝ))^2+zt.im^2-1/4)/(1/8)))=1-smTr (((zt.re-2*(i₀:ℝ))^2+zt.im^2-1/4)/(1/8)):=by
         rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)];have hz0 : ∑ j ∈ Finset.univ.erase i₀,(1-smTr (((zt.re-2*(j:ℝ))^2+zt.im^2-1/4)/(1/8)))=0 :=
          Finset.sum_eq_zero fun j hj=>by
           have hj_ne:=Finset.ne_of_mem_erase hj;have h38 : 3/8<=(zt.re-2*(j:ℝ))^2+zt.im^2:=by
            have hlt:=pow_le_pow_left₀ (by norm_num : (0:ℝ)<=3/4) (hzt_other j hj_ne) 2;rw [nsq2] at hlt;linarith
           rw [st1 (by linarith),sub_self]
         rw [hz0,add_zero]
        change gZero n zt.re zt.im<=gZero n z.re z.im;unfold gZero;rw [hout_zt,hout_z,hsum_zt,hsum_z];have hsq : (z.re-2*(i₀:ℝ))^2+z.im^2<=(zt.re-2*(i₀:ℝ))^2+zt.im^2:=by
         have:=pow_le_pow_left₀ (norm_nonneg _) hnorm_i₀.1 2;rw [nsq2,nsq2] at this;exact this
        linarith [Real.smoothTransition.monotone (show ((z.re-2*(i₀:ℝ))^2+z.im^2-1/4)/(1/8) ≤ ((zt.re-2*(i₀:ℝ))^2+zt.im^2-1/4)/(1/8) by linarith)]
      · intro hs1
        change zt ∈ X_ret;refine ⟨hzt_norm,fun j => ?_⟩
        by_cases hji : j=i₀
        · have h7 : zt-2*(i₀ : ℂ)=(3/4/‖z-2*(i₀ : ℂ)‖:ℝ) • (z-2*(i₀ : ℂ)):=by rw [hzt_eq,hs1];congr 1;simp
          rw [hji,h7,Complex.real_smul,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos (by norm_num) (by linarith)),div_mul_cancel₀ _ (ne_of_gt (by linarith))]
        · exact hzt_other j hji
    · push_neg at hhole
      have hrad0 : ∀ i : Fin n,radOut i z=0:=fun i=>by
       have h34:=hhole i;have harg : 3/4/max (1/2) ‖z-2*(i : ℂ)‖ - 1<=0:=by rw [max_eq_right (by linarith),sub_nonpos,div_le_one (by linarith)];exact h34
       exact hradE i z harg
      have hret_eq : ret2D z=z:=by simp [ret2D,hproj_eq,Finset.sum_eq_zero fun i _=>hrad0 i]
      have hzt_eq : zt=z:=by simp only [zt];rw [hret_eq];module
      change gZero n zt.re zt.im<=gZero n z.re z.im ∧ (s=1 -> zt ∈ X_ret)
      rw [hzt_eq];refine ⟨le_rfl,fun _=>⟨hleR,hhole⟩⟩
 have hret_X : ∀ z ∈ M0_2D,ret2D z ∈ X_ret:=fun z hz=>by
  have:=(hret_step z hz 1).2 rfl;simpa using this
 have hret_fix : ∀ z ∈ X_ret,ret2D z=z:=fun z hz=>by
  have hproj_eq : projDisk z=z:=hprojE z hz.1
  have hrad0 : ∀ i : Fin n,radOut i z=0:=fun i=>by
   have harg : 3/4/max (1/2) ‖z-2*(i : ℂ)‖ - 1<=0:=by
    rw [max_eq_right (by linarith [hz.2 i]),sub_nonpos,div_le_one (by linarith [hz.2 i])];exact hz.2 i
   exact hradE i z harg
  simp [ret2D,hproj_eq,Finset.sum_eq_zero fun i _=>hrad0 i]
 let f2 : C(M0_2D,X_ret):=⟨fun z=>⟨ret2D z.1,hret_X z.1 z.2⟩,(hret_cont.comp csv).subtype_mk _⟩;let g2 : C(X_ret,M0_2D):=⟨fun z=>⟨z.1,hX_sub z.1 z.2⟩,continuous_subtype_val.subtype_mk _⟩;let heq2 : M0_2D ≃ₕ X_ret :=
  { toFun:=f2
    invFun:=g2
    left_inv:=ContinuousMap.Homotopic.symm ⟨{
     toFun:=fun sz=>⟨(1-(sz.1:ℝ)) • sz.2.1+(sz.1:ℝ) • ret2D sz.2.1,by
      have hle:=(hret_step sz.2.1 sz.2.2 sz.1).1;have hz2 : 4*(gZero n sz.2.1.re sz.2.1.im-1/4)<=cq:=sz.2.2;change 4*(gZero n _ _-1/4)<=cq;linarith⟩
     continuous_toFun:=by
      refine Continuous.subtype_mk ?_ _
      exact ((continuous_const.sub csv).comp continuous_fst |>.smul (continuous_subtype_val.comp continuous_snd)).add
       ((continuous_subtype_val.comp continuous_fst).smul (hret_cont.comp (continuous_subtype_val.comp continuous_snd)))
     map_zero_left:=fun z=>Subtype.ext (by simp)
     map_one_left:=fun z=>Subtype.ext (by simp [g2,f2]) }⟩
    right_inv:=⟨{
     toFun:=fun sz=>sz.2
     continuous_toFun:=continuous_snd
     map_zero_left:=fun z=>Subtype.ext (by simp [f2,g2,hret_fix z.1 z.2])
     map_one_left:=fun z=>rfl }⟩ }
 obtain ⟨hX_pc,φX,hφX⟩:=zue n (r':=3/4) hR_ret (by norm_num) (by norm_num);have hM02_pc : PathConnectedSpace M0_2D:=zf heq2;have hM0_pc : PathConnectedSpace (Msub T 0):=zf heq1
 let x_M0 : Msub T 0:=⟨pBase n,zm T 0⟩;let x_2D : M0_2D:=⟨baseD,hX_sub baseD (bDmD hR_ret (by norm_num))⟩;let x_ret : X_ret:=⟨baseD,bDmD hR_ret (by norm_num)⟩
 have hf1_pt : heq1.toFun x_M0=x_2D:=by apply Subtype.ext;simp [heq1,to2D,x_M0,x_2D,pBase,e4a,baseD]
 have hf2_pt : heq2.toFun x_2D=x_ret:=by apply Subtype.ext;simp [heq2,f2,x_2D,x_ret,hret_fix _ (bDmD hR_ret (by norm_num))]
 let φ_base : FundamentalGroup (Msub T 0) x_M0 ≃* FreeGroup (Fin n) :=
  (zb heq1 x_M0).trans
   ((FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl x_2D |>.cast hf1_pt rfl)).trans ((zb heq2 x_2D).trans
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl x_ret |>.cast hf2_pt rfl)).trans φX)))
 refine ⟨hM0_pc,φ_base,fun L => ?_⟩
 have hm1 : (wpM T 0 L).map to2D.continuous=((wpD hR_ret (by norm_num) L).map g2.continuous).cast hf1_pt hf1_pt:=by
  ext t
  simp only [Path.cast_coe,Path.map_coe,Function.comp_apply,wpM,to2D,e4a,g2,wpD];exact Complex.re_add_im _
 have hm2 : ((wpD hR_ret (by norm_num) L).map g2.continuous).map f2.continuous=(wpD hR_ret (by norm_num) L).cast hf2_pt hf2_pt:=by
  apply Path.ext;funext t;apply Subtype.ext;exact hret_fix _ (wpD hR_ret (by norm_num) L t).2
 have hcast_eq : ∀ {X : Type} [TopologicalSpace X] {a b : X} (h : a=b) (q : Path b b),FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl b).cast h rfl)
  ⟦q.cast h h⟧ = ⟦q⟧ := by
  intro X _ a b h q;subst h;apply Quotient.sound
  exact (Path.Homotopic.refl_trans _).trans (Path.Homotopic.trans_refl _)
 change φX (FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl x_ret |>.cast hf2_pt rfl) (zb heq2 x_2D (FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl x_2D |>.cast hf1_pt rfl)
  (zb heq1 x_M0 ⟦wpM T 0 L⟧))))=FreeGroup.mk L
 have heq_f1 : zb heq1 x_M0 ⟦wpM T 0 L⟧ = ⟦(wpM T 0 L).map to2D.continuous⟧ := rfl;rw [heq_f1,hm1,hcast_eq];have heq_f2 : zb heq2 x_2D ⟦(wpD hR_ret (by norm_num) L).map g2.continuous⟧ = ⟦((wpD hR_ret (by norm_num) L).map g2.continuous).map f2.continuous⟧ := rfl
 rw [heq_f2,hm2,hcast_eq];exact wordPathD_eq hR_ret (by norm_num) φX hφX L
set_option maxHeartbeats 4000000 in
lemma zgd {X : Type*} [TopologicalSpace X] {a b a' b' : X} (H : C(I × I,X)) (e : Path a b) (e' : Path a' b') (h0 : ∀ s : I,H (s,0)=e s) (h1 : ∀ s : I,H (s,1)=e' s)
 (ha : H (0,0)=a) (ha' : H (0,1)=a') (hb : H (1,0)=b) (hb' : H (1,1)=b') :
 let p₀ : Path a a' :=
  { toFun:=fun t=>H (0,t)
    continuous_toFun:=H.continuous.comp (continuous_const.prodMk continuous_id)
    source':=ha
    target':=ha' }
 let p₁ : Path b b' :=
  { toFun:=fun t=>H (1,t)
    continuous_toFun:=H.continuous.comp (continuous_const.prodMk continuous_id)
    source':=hb
    target':=hb' }
 Path.Homotopic (p₀.trans e') (e.trans p₁):=by
 intro p₀ p₁;let sq : Set (ℝ × ℝ):=Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1;have hsq : Convex ℝ sq:=(convex_Icc (0:ℝ) 1).prod (convex_Icc (0:ℝ) 1);let c00 : sq:=⟨(0,0),⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩⟩
 let c01 : sq:=⟨(0,1),⟨le_rfl,zero_le_one⟩,⟨zero_le_one,le_rfl⟩⟩;let c10 : sq:=⟨(1,0),⟨zero_le_one,le_rfl⟩,⟨le_rfl,zero_le_one⟩⟩;let c11 : sq:=⟨(1,1),⟨zero_le_one,le_rfl⟩,⟨zero_le_one,le_rfl⟩⟩;let r0 : Path c00 c01 :=
  { toFun:=fun t=>⟨(0,t),⟨le_rfl,zero_le_one⟩,t.2⟩
    continuous_toFun:=Continuous.subtype_mk (continuous_const.prodMk csv) _
    source':=rfl
    target':=rfl }
 let r1 : Path c10 c11 :=
  { toFun:=fun t=>⟨(1,t),⟨zero_le_one,le_rfl⟩,t.2⟩
    continuous_toFun:=Continuous.subtype_mk (continuous_const.prodMk csv) _
    source':=rfl
    target':=rfl }
 let d0 : Path c00 c10 :=
  { toFun:=fun s=>⟨(s,0),s.2,⟨le_rfl,zero_le_one⟩⟩
    continuous_toFun:=Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _
    source':=rfl
    target':=rfl }
 let d1 : Path c01 c11 :=
  { toFun:=fun s=>⟨(s,1),s.2,⟨zero_le_one,le_rfl⟩⟩
    continuous_toFun:=Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _
    source':=rfl
    target':=rfl }
 have hhom : Path.Homotopic (r0.trans d1) (d0.trans r1) :=
  phConv hsq (r0.trans d1) (d0.trans r1)
 let toI2 : C(sq,I × I):=⟨fun p=>(⟨p.1.1,p.2.1⟩,⟨p.1.2,p.2.2⟩),Continuous.prodMk (Continuous.subtype_mk (continuous_fst.comp csv) _) (Continuous.subtype_mk (continuous_snd.comp csv) _)⟩;have hmap:=hhom.map (H.comp toI2)
 have hl : (r0.trans d1).map (H.comp toI2).continuous=(p₀.trans e').cast ha hb':=by
  refine Path.ext (funext fun t => ?_)
  change H (toI2 ((r0.trans d1) t))=(p₀.trans e') t
  rw [Path.trans_apply,Path.trans_apply];split_ifs
  · rfl
  · exact h1 _
 have hr : (d0.trans r1).map (H.comp toI2).continuous=(e.trans p₁).cast ha hb':=by
  refine Path.ext (funext fun t => ?_)
  change H (toI2 ((d0.trans r1) t))=(e.trans p₁) t
  rw [Path.trans_apply,Path.trans_apply];split_ifs
  · exact h0 _
  · rfl
 rw [hl,hr] at hmap;exact hcast ha.symm hb'.symm hmap
noncomputable def rBt {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) (q : E3) (t:ℝ) : ℝ :=
 let r2:=q.1^2+q.2.1^2;(1-smTr ((64*(t-hCap n r2)^2-2)/(1/8)))*(1-smTr (((4/T.sigma^2)*q.2.2^2-2)/(1/8)))
lemma zcd {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) (q : E3) (t:ℝ) : 0<=rBt T q t /\ rBt T q t<=1:=by
 unfold rBt;have h1:=stnn ((64*(t-hCap n (q.1^2+q.2.1^2))^2-2)/(1/8));have h1':=stle ((64*(t-hCap n (q.1^2+q.2.1^2))^2-2)/(1/8));have h2:=stnn (((4/T.sigma^2)*q.2.2^2-2)/(1/8))
 have h2':=stle (((4/T.sigma^2)*q.2.2^2-2)/(1/8));exact ⟨mul_nonneg (sub_nonneg.mpr h1') (sub_nonneg.mpr h2'),mul_le_one₀ (sub_le_self 1 h1) (sub_nonneg.mpr h2') (sub_le_self 1 h2)⟩
noncomputable def rSt {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) (s:ℝ) (p : E4) : E4 :=
 @dite E4 (pi3L p ∈ T.Omega) (Classical.propDecidable _) (fun _ =>
  let q:=T.inv (pi3L p);let r2:=q.1^2+q.2.1^2;let β:=rBt T q (p 3);if 1/2 < r2 then
   let r2':=r2+s*β*max 0 (1-r2);let scale:=Real.sqrt (r2'/r2);e4S.symm (Psi L j (scale*q.1,scale*q.2.1,q.2.2),p 3-hCap n r2+hCap n r2')
  else p) (fun _=>p)
lemma zve {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) (s:ℝ) {p : E4} (h : pi3L p ∈ T.Omega → 1 ≤ (T.inv (pi3L p)).1^2+(T.inv (pi3L p)).2.1^2 ∨ rBt T (T.inv (pi3L p)) (p 3)=0 ∨ s=0) : rSt T s p=p:=by
 unfold rSt;split_ifs with hOm <;> [skip;rfl]
 dsimp only;split_ifs with h12 <;> [skip;rfl]
 have hR:=T.right_inv (pi3L p) hOm;have h0:=(lt_trans (by norm_num : (0:ℝ) < 1/2) h12).ne'
 have hz : s*rBt T (T.inv (pi3L p)) (p 3)*max 0 (1-((T.inv (pi3L p)).1^2+(T.inv (pi3L p)).2.1^2))=0:=by
  rcases h hOm with h | h | h
  · rw [max_eq_left (sub_nonpos.mpr h),mul_zero]
  · rw [h,mul_zero,zero_mul]
  · rw [h,zero_mul,zero_mul]
 rw [hz,add_zero,div_self h0,Real.sqrt_one,one_mul,one_mul,sub_add_cancel]
 rw [show ((T.inv (pi3L p)).1,(T.inv (pi3L p)).2.1,(T.inv (pi3L p)).2.2)=T.inv (pi3L p) from rfl,hR];exact e4S.symm_apply_apply p
lemma zbc {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) (s:ℝ) {p : E4} (hp : pi3L p ∉ KC T) : rSt T s p=p:=by
 refine zve T s fun hOm => ?_
 have hR:=T.right_inv (pi3L p) hOm;generalize T.inv (pi3L p)=q at hR ⊢
 rcases not_and_or.mp (fun hm=>hp ⟨q,hm,hR⟩ : ¬ (q.1^2+q.2.1^2<=1+dH0 n /\ |q.2.2| <= 3/4*T.sigma)) with hr | hs
 · left;linarith [not_le.mp hr,ze n]
 · have hgt : 3/4*T.sigma < |q.2.2| := lt_of_not_ge hs
   have hsig:=T.sigma_pos;have hs2 : (4/T.sigma^2)*q.2.2^2 >= 9/4:=by
    have hqsq : (3/4*T.sigma)^2<=q.2.2^2:=by rw [← sq_abs q.2.2];exact pow_le_pow_left₀ (by positivity) hgt.le 2
    calc (4/T.sigma^2)*q.2.2^2 >= (4/T.sigma^2)*(3/4*T.sigma)^2:=by gcongr
     _=9/4:=by field_simp [hsig.ne'];ring
   have harg : 1<=((4/T.sigma^2)*q.2.2^2-2)/(1/8):=by linarith
   right;left;unfold rBt;simp only [st1 harg,sub_self,mul_zero]
lemma zpc {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) (s:ℝ) {p : E4} (ht : p 3 < 5/16) (hOm : ∀ h : pi3L p ∈ T.Omega,(T.inv (pi3L p)).1^2+(T.inv (pi3L p)).2.1^2 < 1-dH0 n) :
 rSt T s p=p:=by
 refine zve T s fun hO => ?_
 have hr:=hOm hO;generalize T.inv (pi3L p)=q at hr ⊢
 have h64 : 64*(p 3-hCap n (q.1^2+q.2.1^2))^2 > 9/4:=by
  rw [hCapH hr.le];have : p 3-1/2 < -(3/16):=by linarith
  nlinarith
 have harg : 1<=(64*(p 3-hCap n (q.1^2+q.2.1^2))^2-2)/(1/8):=by linarith
 right;left;unfold rBt;simp only [st1 harg,sub_self,zero_mul]
lemma zqc {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) (p : E4) : rSt T 0 p=p:=zve T 0 fun _=>Or.inr (Or.inr rfl)
lemma trunc2 {X : Type*} [TopologicalSpace X] {a b c : X} (p : Path a b) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (e : c=p.extend s) (ha : a=p.extend 0) (hb : b=p.extend 1) :
 Path.Homotopic p (((p.truncateOfLE h0).cast ha e).trans ((p.truncateOfLE h1).cast e hb)):=by
 have h:=(zaf p le_rfl h0 h1 le_rfl (S:=univ) (fun _ _=>trivial)).map ⟨Subtype.val,csv⟩
 have h' : Path.Homotopic ((p.truncateOfLE h0).trans (p.truncateOfLE h1)) (p.truncateOfLE (h0.trans h1)):=h
 have hh:=hcast ha hb h'
 have hc : ((p.truncateOfLE h0).trans (p.truncateOfLE h1)).cast ha hb=((p.truncateOfLE h0).cast ha e).trans ((p.truncateOfLE h1).cast e hb):=by
  clear h h' hh;generalize p.truncateOfLE h0=A;generalize p.truncateOfLE h1=B;subst e;ext t;rfl
 have h01 : (p.truncateOfLE (h0.trans h1)).cast ha hb=p:=by
  refine Path.ext (funext fun s => ?_)
  change p.extend (min (max (s:ℝ) 0) 1)=p s
  rw [max_eq_left s.2.1,min_eq_left s.2.2,Path.extend_apply p s.2]
 rw [hc,h01] at hh;exact hh.symm
lemma conj_aux {X : Type*} [TopologicalSpace X] {a b c : X} (e : Path a b) (β : Path b c) (q : Path b b) (p : Path a a) (h : Path.Homotopic (p.trans e) (e.trans q)) :
 Path.Homotopic (((e.trans β).trans ((β.symm.trans q).trans β)).trans (e.trans β).symm) p:=by
 rw [Path.trans_symm];apply hEx
 have h' : (Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk e)=(Path.Homotopic.Quotient.mk e).trans (Path.Homotopic.Quotient.mk q):=by
  rw [← Path.Homotopic.Quotient.mk_trans,← Path.Homotopic.Quotient.mk_trans];exact Quotient.sound h
 have hb : ∀ {d : X} (x : Path.Homotopic.Quotient b d),(Path.Homotopic.Quotient.mk β).trans ((Path.Homotopic.Quotient.mk β).symm.trans x)=x:=fun x=>by
  rw [← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.refl_trans]
 simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,Path.Homotopic.Quotient.trans_assoc]
 rw [hb,hb,← Path.Homotopic.Quotient.trans_assoc,← h',Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.trans_refl]
lemma base_aux {X : Type*} [TopologicalSpace X] {a b c d : X} (e : Path a b) (q' : Path b c) (h : Path c d) (q : Path a d) (e1 : Path d c) (hsq : Path.Homotopic (q.trans e1) (e.trans q')) (h1 : Path.Homotopic (e1.trans h) (Path.refl d)) :
 Path.Homotopic (e.trans (q'.trans h)) q :=
 (Path.Homotopic.trans_assoc _ _ _).symm.trans ((Path.Homotopic.hcomp hsq.symm (Path.Homotopic.refl _)).trans ((Path.Homotopic.trans_assoc _ _ _).trans
  ((Path.Homotopic.hcomp (Path.Homotopic.refl _) h1).trans (Path.Homotopic.trans_refl _))))
lemma h2_aux {X : Type*} [TopologicalSpace X] {a b : X} (Q : Path b a) (l u d : Path a a) (w : Path b b) (hs : Path.Homotopic l (u.trans d)) (hd : Path.Homotopic d (Path.refl a)) (hq : Path.Homotopic (u.trans Q.symm) (Q.symm.trans w)) :
 Path.Homotopic ((Q.trans l).trans Q.symm) w :=
 (Path.Homotopic.hcomp (Path.Homotopic.hcomp (Path.Homotopic.refl Q) (hs.trans ((Path.Homotopic.hcomp (Path.Homotopic.refl _) hd).trans (Path.Homotopic.trans_refl _)))) (Path.Homotopic.refl _)).trans
  ((Path.Homotopic.trans_assoc _ _ _).trans ((Path.Homotopic.hcomp (Path.Homotopic.refl _) hq).trans ((Path.Homotopic.trans_assoc _ _ _).symm.trans
   ((Path.Homotopic.hcomp (Path.Homotopic.trans_symm _) (Path.Homotopic.refl _)).trans (Path.Homotopic.refl_trans _)))))
lemma rBt_one {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) {a b t : ℝ} (h : hCap n (a^2+b^2)=t) : rBt T (a,b,0) t=1:=by
 unfold rBt;simp only [h,sub_self]
 rw [st0 (x:=(64*(0:ℝ)^2-2)/(1/8)) (by norm_num),st0 (x:=(4/T.sigma^2*(0:ℝ)^2-2)/(1/8)) (by norm_num)];norm_num
lemma rBo {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) (q : E3) (t:ℝ) (h1 : 64*(t-hCap n (q.1^2+q.2.1^2))^2 < 2) (h2 : (4/T.sigma^2)*q.2.2^2 < 2) : rBt T q t=1:=by
 unfold rBt;dsimp only;rw [st0 (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1.le) (by norm_num)),st0 (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h2.le) (by norm_num))];norm_num
lemma rBz {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) (q : E3) (t:ℝ) (h : 1<=(64*(t-hCap n (q.1^2+q.2.1^2))^2-2)/(1/8) ∨ 1<=((4/T.sigma^2)*q.2.2^2-2)/(1/8)) : rBt T q t=0:=by
 unfold rBt;dsimp only;rcases h with h | h
 · rw [st1 h,sub_self,zero_mul]
 · rw [st1 h,sub_self,mul_zero]
lemma tr3 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (R : X → Y → Prop) {a b : X} {c e : Y} (p : Path a b) (q : Path b b) (p' : Path c e) (q' : Path e e) (hp : ∀ t,R (p t) (p' t)) (hq : ∀ t,R (q t) (q' t)) (t : I) : R (((p.trans q).trans p.symm) t) (((p'.trans q').trans p'.symm) t):=by
 simp only [Path.trans_apply];split_ifs
 · exact hp _
 · exact hq _
 · exact hp (unitInterval.symm _)
lemma rBt_cont {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) : Continuous (fun x : E3 × ℝ=>rBt T x.1 x.2):=by
 have h1:=(zsc n).continuous;have h2:=stcd.continuous
 have hr : Continuous (fun x : E3 × ℝ=>x.1.1^2+x.1.2.1^2):=by fun_prop
 have hc:=h1.comp hr
 have ha : Continuous (fun x : E3 × ℝ=>(64*(x.2-hCap n (x.1.1^2+x.1.2.1^2))^2-2)/(1/8)) :=
  (((continuous_const.mul ((continuous_snd.sub hc).pow 2)).sub continuous_const).div_const _)
 have hb : Continuous (fun x : E3 × ℝ=>((4/T.sigma^2)*x.1.2.2^2-2)/(1/8)) :=
  (((continuous_const.mul (Continuous.pow (by fun_prop) 2)).sub continuous_const).div_const _)
 exact (continuous_const.sub (h2.comp ha)).mul (continuous_const.sub (h2.comp hb))
lemma sig0 {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) : |(0:ℝ)| < T.sigma:=by rw [abs_zero];exact T.sigma_pos
lemma invc {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) {X : Type*} [TopologicalSpace X] {e : X → E4} (he : Continuous e) (h : ∀ x,pi3L (e x) ∈ T.Omega) : Continuous fun x=>T.inv (pi3L (e x)) :=
 T.inv_contDiffOn.continuousOn.comp_continuous (pi3L.continuous.comp he) h
lemma zeS (m : ℕ) (j : Fin m) : |zS m j-eS m| <= 1:=by
 have hb:=zff m j;have hm : (1:ℝ)<=(m:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) m]
 have h3 : 0 < 1/((m:ℝ)+1):=by positivity
 have h4:=zwd m
 have h5 : eS m<=1/4:=by unfold eS;rw [div_le_div_iff₀ (by linarith) (by norm_num)];linarith
 rw [abs_le];constructor <;> linarith [hb.1,hb.2]
lemma u1 (n : ℕ) : uMax n <= |(1:ℝ)| := by rw [abs_one];exact (zpf n).trans (by norm_num)
lemma u1' (n : ℕ) : uMax n <= |(-1:ℝ)| := by rw [abs_neg];exact u1 n
lemma Fs_C {n m : ℕ} (L : List (Fin n × Bool)) (j : Fin m) {u : ℝ} (hu : uMax n <= |u|) (w:ℝ) : ((Fs L j (u,w)).1 : ℂ)+((Fs L j (u,w)).2.1 : ℂ)*Complex.I=((3/2-w/4:ℝ) : ℂ)*Complex.I:=by
 have h1 : (Fs L j (u,w)).1=0:=congrArg Prod.fst (zkb L hu w)
 have h2 : (Fs L j (u,w)).2.1=3/2-w/4:=congrArg Prod.snd (zkb L hu w)
 rw [h1,h2,Complex.ofReal_zero,zero_add]
lemma Psi0 {n m : ℕ} (L : List (Fin n × Bool)) (j : Fin m) (u w:ℝ) : Psi L j (u,w,0)=Fs L j (u,w):=by
 unfold Psi;dsimp only;rw [zero_smul,add_zero]
lemma Psi_out {n m : ℕ} (L : List (Fin n × Bool)) (j : Fin m) {u : ℝ} (hu : uMax n <= |u|) (w:ℝ) : Psi L j (u,w,0)=(0,3/2-w/4,zS m j+eS m*u):=by
 have h:=zkb L hu w;have h1:=congrArg Prod.fst h;have h2:=congrArg Prod.snd h;rw [Psi0];exact Prod.ext h1 (Prod.ext h2 rfl)
lemma abs_tz (m : ℕ) (j : Fin m) (t : I) : |(t:ℝ)*(zS m j-eS m)| <= 1:=by
 rw [abs_mul,abs_of_nonneg t.2.1];exact mul_le_one₀ t.2.2 (abs_nonneg _) (zeS m j)
lemma reC (a b:ℝ) : ((a : ℂ)+(b : ℂ)*Complex.I).re=a:=by simp
lemma imC (a b:ℝ) : ((a : ℂ)+(b : ℂ)*Complex.I).im=b:=by simp
lemma reI (b:ℝ) : ((b : ℂ)*Complex.I).re=0:=by simp
lemma imI (b:ℝ) : ((b : ℂ)*Complex.I).im=b:=by simp
lemma Afn_m1 {n : ℕ} {x y z : ℝ} (h : (x,y) ∈ UCore n) (hz : |z| <= 1) : Afn n (e4S.symm ((x,y,z),-1/2)) = -1:=by
 rw [zq (p:=e4S.symm ((x,y,z),-1/2)) h hz];change 2*smTr ((-1/2+1:ℝ)^2-1/2)-1 = -1
 rw [st0 (by norm_num : (-1/2+1:ℝ)^2-1/2<=0)];norm_num
lemma mem_M {n m : ℕ} {r : Fin m -> FreeGroup (Fin n)} (T : ∀ j : Fin m,HT (r j).toWord j) (k : ℕ) {x y z : ℝ} (h : (x,y) ∈ UCore n) (hz : |z| <= 1) : e4S.symm ((x,y,z),-1/2) ∈ Msub T k:=by
 change Fsub T k _<=1/4;unfold Fsub;rw [Afn_m1 h hz,st0 (by norm_num : (-1:ℝ)<=0),zero_mul];norm_num
lemma zjg {n : ℕ} {z : ℂ} (h : z ∈ dH n (Rrad n-1) (3/4)) : (z.re,z.im) ∈ UCore n :=
 zp n (zub n ⟨h.1.trans (by unfold Rrad;linarith),fun i=>(by norm_num : (7/10:ℝ)<=3/4).trans (h.2 i)⟩)
lemma rSt_val {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) (s:ℝ) {q : E3} (hq : q ∈ T.W) (t:ℝ) (h12 : 1/2 < q.1^2+q.2.1^2) {r2' : ℝ} (hr : q.1^2+q.2.1^2+s*rBt T q t*max 0 (1-(q.1^2+q.2.1^2))=r2') :
 rSt T s (e4S.symm (Psi L j q,t))=e4S.symm (Psi L j (Real.sqrt (r2'/(q.1^2+q.2.1^2))*q.1,Real.sqrt (r2'/(q.1^2+q.2.1^2))*q.2.1,q.2.2),t-hCap n (q.1^2+q.2.1^2)+hCap n r2'):=by
 have hO : pi3L (e4S.symm (Psi L j q,t)) ∈ T.Omega:=by rw [T.Omega_eq];exact ⟨q,hq,rfl⟩
 have hi : T.inv (pi3L (e4S.symm (Psi L j q,t)))=q:=T.left_inv q hq
 have h3 : (e4S.symm (Psi L j q,t)) 3=t:=rfl
 unfold rSt;rw [dif_pos hO];dsimp only;rw [hi,h3,if_pos h12,hr]
lemma zlg {n m : ℕ} {L : List (Fin n × Bool)} {j : Fin m} (T : HT L j) {s ρ ρ' c d : ℝ} (hcd : c^2+d^2=1) (h0 : 0 < ρ) (h1 : 1/2 < ρ^2) (h2 : ρ^2<=1) (h0' : 0<=ρ') (h' : ρ'^2=ρ^2+s*(1-ρ^2)) :
 rSt T s (e4S.symm (Psi L j (ρ*c,ρ*d,0),hCap n (ρ^2)))=e4S.symm (Psi L j (ρ'*c,ρ'*d,0),hCap n (ρ'^2)):=by
 have hr : (ρ*c)^2+(ρ*d)^2=ρ^2:=by rw [mul_pow,mul_pow,← mul_add,hcd,mul_one]
 have hW : (ρ*c,ρ*d,(0:ℝ)) ∈ T.W:=by rw [T.W_eq];exact ⟨by change (ρ*c)^2+(ρ*d)^2 < 11/10;rw [hr];linarith,sig0 T⟩
 have h:=rSt_val T s hW (hCap n (ρ^2)) (r2':=ρ'^2) (by change 1/2 < (ρ*c)^2+(ρ*d)^2;rw [hr];exact h1) (by
  change (ρ*c)^2+(ρ*d)^2+s*rBt T (ρ*c,ρ*d,0) (hCap n (ρ^2))*max 0 (1-((ρ*c)^2+(ρ*d)^2))=ρ'^2
  rw [rBt_one T (congrArg (hCap n) hr),hr,max_eq_right (sub_nonneg.mpr h2),h'];ring)
 have hs : ∀ x : ℝ,Real.sqrt (ρ'^2/ρ^2)*(ρ*x)=ρ'*x:=fun x=>by
  rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq h0',Real.sqrt_sq h0.le,← mul_assoc,div_mul_cancel₀ _ h0.ne']
 refine h.trans ?_
 change e4S.symm (Psi L j (Real.sqrt (ρ'^2/((ρ*c)^2+(ρ*d)^2))*(ρ*c),Real.sqrt (ρ'^2/((ρ*c)^2+(ρ*d)^2))*(ρ*d),0),hCap n (ρ^2)-hCap n ((ρ*c)^2+(ρ*d)^2)+hCap n (ρ'^2))=_
 rw [hr,hs,hs,sub_self,zero_add]
lemma e2pi (x:ℝ) : (Complex.exp (2*Real.pi*Complex.I*x)).re=Real.cos (2*Real.pi*x) ∧ (Complex.exp (2*Real.pi*Complex.I*x)).im=Real.sin (2*Real.pi*x) ∧ ‖Complex.exp (2*Real.pi*Complex.I*x)‖ = 1:=by
 have h : (2 : ℂ)*Real.pi*Complex.I*x=((2*Real.pi*x:ℝ) : ℂ)*Complex.I:=by push_cast;ring
 rw [h];exact ⟨Complex.exp_ofReal_mul_I_re _,Complex.exp_ofReal_mul_I_im _,Complex.norm_exp_ofReal_mul_I _⟩
lemma toof_alg {R N : ℝ} (hR : R ≠ 0) (hN : N ≠ 0) (a b:ℝ) : (-((-R*a/N:ℝ) : ℂ)-((-R*b/N:ℝ) : ℂ)*Complex.I)/(R : ℂ)=((N⁻¹:ℝ) : ℂ)*((a : ℂ)+(b : ℂ)*Complex.I):=by
 have h1 : (R : ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr hR
 have h2 : (N : ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr hN
 rw [div_eq_iff h1];push_cast;ring
lemma scal_alg {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (u:ℝ) : (((1:ℝ)-1)+1*(R/ρ))*u = -R*-(u/R)/(ρ/R):=by
 rw [sub_self,zero_add,one_mul,eq_div_iff (div_pos hρ hR).ne'];field_simp
noncomputable def cq' : ℝ:=stqEx.choose
lemma hcq0 : 0 < cq':=stqEx.choose_spec.1
lemma hcq1 : cq' < 1/2:=stqEx.choose_spec.2.1
lemma hcq01 : 0 < cq' ∧ cq' < 1/2:=⟨hcq0,hcq1⟩
lemma zqe (x:ℝ) : (smTr x<=1/4 ↔ x<=cq') ∧ (1/4<=smTr x ↔ cq'<=x):=stqEx.choose_spec.2.2.2 x
section Succ
variable {n m : ℕ} {r : Fin m -> FreeGroup (Fin n)} (T : ∀ j : Fin m,HT (r j).toWord j) (k : ℕ) (hk : k < m)
include T hk
set_option maxHeartbeats 4000000 in
lemma zre : (Msub T k) ⊆ (Msub T (k+1)):=Msub_mono T k
set_option maxHeartbeats 4000000 in
lemma zg : ∀ p : E4,pi3L p ∈ (T (⟨k,hk⟩ : Fin m)).Omega →
 (∀ j : Fin m,j ≠ (⟨k,hk⟩ : Fin m) -> tB (T j) p=1) ∧
 Fsub T (k+1) p=smTr (Afn n p)*tB (T (⟨k,hk⟩ : Fin m)) p ∧
 Fsub T k p=smTr (Afn n p):=by
 intro p hpOm;have hother : ∀ j : Fin m,j ≠ (⟨k,hk⟩ : Fin m) -> tB (T j) p=1:=fun j hj=>by
  have hnotOm : pi3L p ∉ (T j).Omega :=
   Set.disjoint_left.mp (zmd (T (⟨k,hk⟩ : Fin m)) (T j) hj.symm) hpOm
  exact zh (T j) fun hk'=>hnotOm (zo (T j) hk')
 have hprod1 : ∏ j : Fin m,(if (j : ℕ) < k+1 then tB (T j) p else 1)=tB (T (⟨k,hk⟩ : Fin m)) p:=by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨k,hk⟩ : Fin m))];have h0 : (if ((⟨k,hk⟩ : Fin m) : ℕ) < k+1 then tB (T (⟨k,hk⟩ : Fin m)) p else 1)=tB (T (⟨k,hk⟩ : Fin m)) p:=if_pos (by simp);have hrest : ∏ j ∈ Finset.univ.erase (⟨k,hk⟩ : Fin m),(if (j : ℕ) < k+1 then tB (T j) p else 1)=1 :=
   Finset.prod_eq_one fun j hj=>by
    split_ifs
    · exact hother j (Finset.ne_of_mem_erase hj)
    · rfl
  rw [h0,hrest,mul_one]
 have hprod0 : ∏ j : Fin m,(if (j : ℕ) < k then tB (T j) p else 1)=1 :=
  Finset.prod_eq_one fun j _=>by
   split_ifs with hjk
   · exact hother j (fun heq=>by subst heq;simp at hjk)
   · rfl
 exact ⟨hother,by unfold Fsub;rw [hprod1],by unfold Fsub;rw [hprod0,mul_one]⟩
open Classical in
set_option maxHeartbeats 4000000 in
noncomputable def zgg : E4 -> ℝ:=fun p =>
 if _ : pi3L p ∈ (T (⟨k,hk⟩ : Fin m)).Omega then ((T (⟨k,hk⟩ : Fin m)).inv (pi3L p)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L p)).2.1^2 else 0
set_option maxHeartbeats 4000000 in
lemma zme : ContinuousOn (zgg T k hk) (pi3L ⁻¹' (T (⟨k,hk⟩ : Fin m)).Omega):=by
 have h1 : ContinuousOn (fun p : E4=>((T (⟨k,hk⟩ : Fin m)).inv (pi3L p)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L p)).2.1^2)
  (pi3L ⁻¹' (T (⟨k,hk⟩ : Fin m)).Omega):=by
  have hinv:=((T (⟨k,hk⟩ : Fin m)).inv_contDiffOn.continuousOn).comp pi3L.continuous.continuousOn (fun _ h=>h);exact ((continuous_fst.comp_continuousOn hinv).pow 2).add
   (((continuous_fst.comp continuous_snd).comp_continuousOn hinv).pow 2)
 exact h1.congr fun p hp=>by simp [zgg,show pi3L p ∈ (T (⟨k,hk⟩ : Fin m)).Omega from hp]
set_option maxHeartbeats 4000000 in
lemma zbe : ∀ c : ℝ,IsOpen { p : E4 | ∃ h : pi3L p ∈ (T (⟨k,hk⟩ : Fin m)).Omega,c < ((T (⟨k,hk⟩ : Fin m)).inv (pi3L p)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L p)).2.1^2 }:=fun c=>by
 have heq : { p : E4 | ∃ h : pi3L p ∈ (T (⟨k,hk⟩ : Fin m)).Omega,c < ((T (⟨k,hk⟩ : Fin m)).inv (pi3L p)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L p)).2.1^2 } = (pi3L ⁻¹' (T (⟨k,hk⟩ : Fin m)).Omega) ∩ { p : E4 | c < (zgg T k hk) p }:=by
  ext p;simp only [mem_setOf_eq,mem_inter_iff,mem_preimage,zgg];constructor
  · rintro ⟨h,hgt⟩;exact ⟨h,by simp [h,hgt]⟩
  · rintro ⟨h,hgt⟩;simp only [h,↓reduceDIte] at hgt;exact ⟨h,hgt⟩
 rw [heq];exact (zme T k hk).isOpen_inter_preimage ((T (⟨k,hk⟩ : Fin m)).isOpen_Omega.preimage pi3L.continuous) isOpen_Ioi
set_option maxHeartbeats 4000000 in
lemma zae : ∀ c : ℝ,IsOpen { p : E4 | ∃ h : pi3L p ∈ (T (⟨k,hk⟩ : Fin m)).Omega,((T (⟨k,hk⟩ : Fin m)).inv (pi3L p)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L p)).2.1^2 < c }:=fun c=>by
 have heq : { p : E4 | ∃ h : pi3L p ∈ (T (⟨k,hk⟩ : Fin m)).Omega,((T (⟨k,hk⟩ : Fin m)).inv (pi3L p)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L p)).2.1^2 < c } = (pi3L ⁻¹' (T (⟨k,hk⟩ : Fin m)).Omega) ∩ { p : E4 | (zgg T k hk) p < c }:=by
  ext p;simp only [mem_setOf_eq,mem_inter_iff,mem_preimage,zgg];constructor
  · rintro ⟨h,hlt⟩;exact ⟨h,by simp [h,hlt]⟩
  · rintro ⟨h,hlt⟩;simp only [h,↓reduceDIte] at hlt;exact ⟨h,hlt⟩
 rw [heq];exact (zme T k hk).isOpen_inter_preimage ((T (⟨k,hk⟩ : Fin m)).isOpen_Omega.preimage pi3L.continuous) isOpen_Iio
noncomputable def Uk' : Set (Msub T (k+1)):={ p : (Msub T (k+1)) | pi3L p.1 ∉ KC (T (⟨k,hk⟩ : Fin m)) \/ p.1 3 < 5/16 ∨ ∃ _ : pi3L p.1 ∈ (T (⟨k,hk⟩ : Fin m)).Omega,1-5/4*dH0 n < ((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1)).2.1^2 }
noncomputable def Vk' : Set (Msub T (k+1)):={ p : (Msub T (k+1)) | (∃ _ : pi3L p.1 ∈ (T (⟨k,hk⟩ : Fin m)).Omega,((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1)).2.1^2 < 1-dH0 n) /\ 1/4 < p.1 3 }
set_option maxHeartbeats 4000000 in
lemma hUk_open' : IsOpen (Uk' T k hk):=by
 have h1 : IsOpen { p : E4 | pi3L p ∉ KC (T (⟨k,hk⟩ : Fin m)) } :=
  ((zgc (T (⟨k,hk⟩ : Fin m))).isClosed.isOpen_compl).preimage pi3L.continuous
 have h2 : IsOpen { p : E4 | p 3 < 5/16 } :=
  isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 4=>ℝ) 3) continuous_const
 have h3:=(zbe T k hk) (1-5/4*dH0 n);exact (h1.union (h2.union h3)).preimage csv
set_option maxHeartbeats 4000000 in
lemma hVk_open' : IsOpen (Vk' T k hk):=by
 have h1:=(zae T k hk) (1-dH0 n);have h2 : IsOpen { p : E4 | 1/4 < p 3 } :=
  isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 4=>ℝ) 3)
 exact (h1.inter h2).preimage csv
set_option maxHeartbeats 4000000 in
lemma zrg : (Uk' T k hk) ∪ (Vk' T k hk)=univ:=by
 ext p
 simp only [mem_union,mem_univ,iff_true];by_cases hpV : p ∈ (Vk' T k hk)
 · right;exact hpV
 · left
   simp only [Vk',mem_setOf_eq,not_and,not_lt] at hpV;by_cases hOm : pi3L p.1 ∈ (T (⟨k,hk⟩ : Fin m)).Omega
   · by_cases hr : ((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1)).2.1^2 < 1-dH0 n
     · right;left;linarith [hpV ⟨hOm,hr⟩]
     · right;right;exact ⟨hOm,by linarith [not_lt.mp hr,ze n]⟩
   · left;exact fun hK=>hOm (zo (T (⟨k,hk⟩ : Fin m)) hK)
set_option maxHeartbeats 4000000 in
lemma hM0_not_Vk' : ∀ p : (Msub T (k+1)),p.1 ∈ (Msub T k) -> p ∉ (Vk' T k hk):=by
 rintro ⟨p,hp1⟩ hp0 ⟨⟨hOm,_⟩,ht14⟩;have htauA : smTr (Afn n p)=1 :=
  st1 (zdc ht14.le)
 have hFs:=((zg T k hk) p hOm).2.2;simp only [Msub,mem_setOf_eq] at hp0;rw [hFs,htauA] at hp0;norm_num at hp0
set_option maxHeartbeats 4000000 in
lemma hM0_in_Uk' : ∀ p (hp : p ∈ (Msub T k)),(⟨p,(zre T k hk) hp⟩ : (Msub T (k+1))) ∈ (Uk' T k hk):=fun p hp=>by
 have h:=(zrg T k hk).symm ▸ (mem_univ (⟨p,(zre T k hk) hp⟩ : (Msub T (k+1))));rcases h with hU | hV
 · exact hU
 · exact absurd hV ((hM0_not_Vk' T k hk) _ hp)
set_option maxHeartbeats 4000000 in
lemma zcf : ∀ p : (Msub T (k+1)),p ∈ (Vk' T k hk) →
 ∃ hOm : pi3L p.1 ∈ (T (⟨k,hk⟩ : Fin m)).Omega,
  let q:=(T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1);64*(p.1 3-1/2)^2+(4/(T (⟨k,hk⟩ : Fin m)).sigma^2)*q.2.2^2<=1+cq' ∧
  5/16 < p.1 3:=by
 rintro ⟨p,hp1⟩ ⟨⟨hOm,hr⟩,ht14⟩;have htauA : smTr (Afn n p)=1 :=
  st1 (zdc ht14.le)
 have hF:=((zg T k hk) p hOm).2.1;simp only [Msub,mem_setOf_eq] at hp1;rw [hF,htauA,one_mul] at hp1;unfold tB at hp1;simp only [hOm,↓reduceDIte] at hp1;have hB_le : Br (T (⟨k,hk⟩ : Fin m)) ((T (⟨k,hk⟩ : Fin m)).inv (pi3L p)) (p 3)<=cq':=(zqe _).1.mp hp1;have hcap:=hCapH hr.le
 have htau0 : smTr ((((T (⟨k,hk⟩ : Fin m)).inv (pi3L p)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L p)).2.1^2-1)/dH0 n)=0 :=
  st0 (div_nonpos_of_nonpos_of_nonneg (by linarith [ze n]) (ze n).le)
 rw [Br_eq] at hB_le;rw [hcap,htau0,mul_zero,add_zero] at hB_le;have h64 : 64*(p 3-1/2)^2<=1+cq':=by
  have hs2 : 0<=(4/(T (⟨k,hk⟩ : Fin m)).sigma^2)*((T (⟨k,hk⟩ : Fin m)).inv (pi3L p)).2.2^2:=by positivity
  linarith
 have h64_lt : 64*(p 3-1/2)^2 < 2:=by linarith [hcq01.2]
 have h516 : 5/16 < p 3:=by nlinarith
 exact ⟨hOm,by linarith,h516⟩
noncomputable def rMid' : ℝ:=Real.sqrt (1-9/8*dH0 n)
set_option maxHeartbeats 4000000 in
lemma hrMid_sq' : (rMid' (n:=n))^2=1-9/8*dH0 n :=
 Real.sq_sqrt (by linarith [zs n])
set_option maxHeartbeats 4000000 in
lemma zrb : 1-5/4*dH0 n < (rMid' (n:=n))^2 /\ (rMid' (n:=n))^2 < 1-dH0 n:=by rw [(hrMid_sq' T k hk)];constructor <;> linarith [ze n]
lemma zzb : 0 < (rMid' (n:=n)):=Real.sqrt_pos.mpr (by linarith [zs n])
lemma zid : (rMid' (n:=n))^2<=1:=by linarith [(zrb T k hk).2,ze n]
lemma zye : 1/2 < (rMid' (n:=n))^2:=by rw [(hrMid_sq' T k hk)];linarith [zs n]
lemma hrz' : (-(rMid' (n:=n)))^2+(0:ℝ)^2=(rMid' (n:=n))^2:=by ring
lemma hcW' {u w : ℝ} (h : u^2+w^2=(rMid' (n:=n))^2) : (u,w,(0:ℝ)) ∈ (T (⟨k,hk⟩ : Fin m)).W:=by
 rw [(T (⟨k,hk⟩ : Fin m)).W_eq];exact ⟨by change u^2+w^2 < 11/10;rw [h];linarith [(zid T k hk)],sig0 (T (⟨k,hk⟩ : Fin m))⟩
lemma hcOm' {u w : ℝ} (h : u^2+w^2=(rMid' (n:=n))^2) : pi3L (e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (u,w,0),(1/2:ℝ))) ∈ (T (⟨k,hk⟩ : Fin m)).Omega:=by
 rw [(T (⟨k,hk⟩ : Fin m)).Omega_eq];exact ⟨_,(hcW' T k hk) h,rfl⟩
lemma hcinv' {u w : ℝ} (h : u^2+w^2=(rMid' (n:=n))^2) : (T (⟨k,hk⟩ : Fin m)).inv (pi3L (e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (u,w,0),(1/2:ℝ))))=(u,w,0):=(T (⟨k,hk⟩ : Fin m)).left_inv _ ((hcW' T k hk) h)
set_option maxHeartbeats 4000000 in
lemma hcM1' {u w : ℝ} (h : u^2+w^2=(rMid' (n:=n))^2) : e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (u,w,0),(1/2:ℝ)) ∈ (Msub T (k+1)):=by
 have hB : Br (T (⟨k,hk⟩ : Fin m)) (u,w,0) (1/2) = -1:=by
  have h1 : smTr ((u^2+w^2-1)/dH0 n)=0:=st0 (div_nonpos_of_nonpos_of_nonneg (by linarith [(zid T k hk)]) (ze n).le)
  rw [Br_eq];dsimp only;rw [hCapH (h.trans_le (zrb T k hk).2.le),h1];ring
 have hb : tB (T (⟨k,hk⟩ : Fin m)) (e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (u,w,0),(1/2:ℝ)))=0:=by
  unfold tB;rw [dif_pos ((hcOm' T k hk) h),(hcinv' T k hk) h];change smTr (Br (T (⟨k,hk⟩ : Fin m)) (u,w,0) (1/2))=0;rw [hB];exact st0 (by norm_num)
 change Fsub T (k+1) _<=1/4;rw [((zg T k hk) _ ((hcOm' T k hk) h)).2.1,hb,mul_zero];norm_num
lemma hcUk' {u w : ℝ} (h : u^2+w^2=(rMid' (n:=n))^2) : (⟨e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (u,w,0),(1/2:ℝ)),(hcM1' T k hk) h⟩ : (Msub T (k+1))) ∈ (Uk' T k hk) :=
 Or.inr (Or.inr ⟨(hcOm' T k hk) h,by rw [(hcinv' T k hk) h];change _ < u^2+w^2;rw [h];exact (zrb T k hk).1⟩)
lemma hcVk' {u w : ℝ} (h : u^2+w^2=(rMid' (n:=n))^2) : (⟨e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (u,w,0),(1/2:ℝ)),(hcM1' T k hk) h⟩ : (Msub T (k+1))) ∈ (Vk' T k hk) :=
 ⟨⟨(hcOm' T k hk) h,by rw [(hcinv' T k hk) h];change u^2+w^2 < _;rw [h];exact (zrb T k hk).2⟩,show (1/4:ℝ) < 1/2 by norm_num⟩
noncomputable def zmf : E4:=e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (-(rMid' (n:=n)),0,0),1/2)
noncomputable def xVK' : (Msub T (k+1)):=⟨(zmf (r:=r) k hk),(hcM1' T k hk) (hrz' T k hk)⟩
lemma znf : (xVK' T k hk) ∈ (Uk' T k hk):=(hcUk' T k hk) (hrz' T k hk)
lemma zng : (xVK' T k hk) ∈ (Vk' T k hk):=(hcVk' T k hk) (hrz' T k hk)
set_option maxHeartbeats 4000000 in
lemma hcVK_W' : (0,0,0) ∈ (T (⟨k,hk⟩ : Fin m)).W:=by rw [(T (⟨k,hk⟩ : Fin m)).W_eq];exact ⟨by norm_num,sig0 (T (⟨k,hk⟩ : Fin m))⟩
noncomputable def zhd : E4:=e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (0,0,0),1/2)
set_option maxHeartbeats 4000000 in
lemma zpg : pi3L (zhd (r:=r) k hk) ∈ (T (⟨k,hk⟩ : Fin m)).Omega:=by rw [(T (⟨k,hk⟩ : Fin m)).Omega_eq];exact ⟨_,(hcVK_W' T k hk),rfl⟩
set_option maxHeartbeats 4000000 in
lemma hcVK_M1' : (zhd (r:=r) k hk) ∈ (Msub T (k+1)):=by
 have hF:=((zg T k hk) (zhd (r:=r) k hk) (zpg T k hk)).2.1;have hB : Br (T (⟨k,hk⟩ : Fin m)) (0,0,0) (1/2) = -1:=by
  have hcap:=hCapH (by linarith [zs n] : (0:ℝ)^2+0^2<=1-dH0 n);have htau : smTr (((0:ℝ)^2+0^2-1)/dH0 n)=0 :=
   st0 (div_nonpos_of_nonpos_of_nonneg (by norm_num) (ze n).le)
  rw [Br_eq];dsimp only;rw [hcap,htau];ring
 have htauB : tB (T (⟨k,hk⟩ : Fin m)) (zhd (r:=r) k hk)=0:=by
  have hci : (T (⟨k,hk⟩ : Fin m)).inv (pi3L (zhd (r:=r) k hk))=(0,0,0):=(T (⟨k,hk⟩ : Fin m)).left_inv _ (hcVK_W' T k hk)
  unfold tB;simp only [(zpg T k hk),↓reduceDIte,hci,show (zhd (r:=r) k hk) 3=1/2 from rfl,hB,st0 (by norm_num : (-1:ℝ)<=0)]
 simp only [Msub,mem_setOf_eq,hF,htauB,mul_zero];norm_num
set_option maxHeartbeats 4000000 in
noncomputable def cVK' : (Vk' T k hk):=⟨⟨(zhd (r:=r) k hk),(hcVK_M1' T k hk)⟩,⟨⟨(zpg T k hk),by
 have hci : (T (⟨k,hk⟩ : Fin m)).inv (pi3L (zhd (r:=r) k hk))=(0,0,0):=(T (⟨k,hk⟩ : Fin m)).left_inv _ (hcVK_W' T k hk)
 rw [hci];norm_num;linarith [zs n]⟩,show (1/4:ℝ) < 1/2 by norm_num⟩⟩
set_option maxHeartbeats 4000000 in
lemma hVk_sc' : SimplyConnectedSpace (Vk' T k hk):=by
 have hcont : ContractibleSpace (Vk' T k hk):=by
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨(cVK' T k hk),⟨{
   toFun:=fun sp =>
    let s : ℝ:=sp.1;let p:=sp.2;let q:=(T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1);let q' : E3:=((1-s)*q.1,(1-s)*q.2.1,(1-s)*q.2.2);let t' : ℝ:=(1-s)*p.1.1 3+s*(1/2);⟨⟨e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) q',t'),by
     rcases p.2 with ⟨⟨hOm,hr⟩,ht14⟩
     obtain ⟨_,hBr,_⟩:=(zcf T k hk) p.1 p.2;have hqW:=(T (⟨k,hk⟩ : Fin m)).inv_mem_W _ hOm
     have hq'W : q' ∈ (T (⟨k,hk⟩ : Fin m)).W:=by
      rw [(T (⟨k,hk⟩ : Fin m)).W_eq] at hqW ⊢;have hs0:=sp.1.2.1;have hs1:=sp.1.2.2;have h1sq : (1-s)^2<=1:=by nlinarith
      have hsum : q'.1^2+q'.2.1^2=(1-s)^2*(q.1^2+q.2.1^2):=by simp only [q'];ring
      have hr1 : q'.1^2+q'.2.1^2 < 11/10:=by nlinarith [hqW.1]
      have hr2 : |q'.2.2| < (T (⟨k,hk⟩ : Fin m)).sigma:=by
       change |(1-s)*q.2.2| < _;rw [abs_mul,abs_of_nonneg (show 0<=1-s from sub_nonneg.mpr hs1)];exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self 1 hs0)).trans_lt hqW.2
      exact ⟨hr1,hr2⟩
     have hOm' : Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) q' ∈ (T (⟨k,hk⟩ : Fin m)).Omega:=by rw [(T (⟨k,hk⟩ : Fin m)).Omega_eq];exact ⟨_,hq'W,rfl⟩
     have hF':=((zg T k hk) (e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) q',t')) hOm').2.1;have hr' : q'.1^2+q'.2.1^2 < 1-dH0 n:=by
      have hs0:=sp.1.2.1;have hs1:=sp.1.2.2;have h1sq : (1-s)^2<=1:=by nlinarith
      have hsum : q'.1^2+q'.2.1^2=(1-s)^2*(q.1^2+q.2.1^2):=by simp only [q'];ring
      nlinarith [sq_nonneg q.1,sq_nonneg q.2.1]
     have hcap':=hCapH hr'.le;have htau' : smTr ((q'.1^2+q'.2.1^2-1)/dH0 n)=0 :=
      st0 (div_nonpos_of_nonpos_of_nonneg (by linarith [ze n]) (ze n).le)
     have hB' : Br (T (⟨k,hk⟩ : Fin m)) q' t'<=cq':=by
      have hs0:=sp.1.2.1;have hs1:=sp.1.2.2;have h1sq : (1-s)^2<=1:=by nlinarith
      have heq_t : t'-1/2=(1-s)*(p.1.1 3-1/2):=by simp only [t'];ring
      rw [Br_eq];rw [hcap',htau',mul_zero,add_zero,heq_t];have hsc : 64*((1-s)*(p.1.1 3-1/2))^2+(4/(T (⟨k,hk⟩ : Fin m)).sigma^2)*q'.2.2^2=(1-s)^2*(64*(p.1.1 3-1/2)^2+(4/(T (⟨k,hk⟩ : Fin m)).sigma^2)*q.2.2^2):=by
       simp only [q'];ring
      rw [hsc];have hnn : 0<=64*(p.1.1 3-1/2)^2+(4/(T (⟨k,hk⟩ : Fin m)).sigma^2)*q.2.2^2:=by positivity
      nlinarith
     have htauB' : tB (T (⟨k,hk⟩ : Fin m)) (e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) q',t'))<=1/4:=by
      unfold tB;simp only [show pi3L (e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) q',t'))=Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) q' from rfl,hOm',↓reduceDIte,(T (⟨k,hk⟩ : Fin m)).left_inv _ hq'W,show (e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) q',t')) 3=t' from rfl];exact (zqe _).1.mpr hB'
     simp only [Msub,mem_setOf_eq,hF'];exact (mul_le_mul_of_nonneg_left htauB' (stnn _)).trans
      (mul_le_of_le_one_left (by norm_num) (stle _))⟩,by
     rcases sp.2.2 with ⟨⟨hOm,hr⟩,ht14⟩
     obtain ⟨_,hBr,h516⟩:=(zcf T k hk) sp.2.1 sp.2.2;have hqW:=(T (⟨k,hk⟩ : Fin m)).inv_mem_W _ hOm;have hq'W : ((1-(sp.1:ℝ))*((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).1,(1-(sp.1:ℝ))*((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).2.1,(1-(sp.1:ℝ))*((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).2.2) ∈ (T (⟨k,hk⟩ : Fin m)).W:=by
      rw [(T (⟨k,hk⟩ : Fin m)).W_eq] at hqW ⊢;have hs0:=sp.1.2.1;have hs1:=sp.1.2.2;have h1sq : (1-(sp.1:ℝ))^2<=1:=by nlinarith
      exact ⟨by nlinarith [hqW.1,sq_nonneg ((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).1,sq_nonneg ((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).2.1],by
       simp only [abs_mul,abs_of_nonneg (sub_nonneg.mpr hs1)];nlinarith [hqW.2,abs_nonneg ((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).2.2]⟩
     have hOm':=Set.mem_image_of_mem (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m)) hq'W
     rw [← (T (⟨k,hk⟩ : Fin m)).Omega_eq] at hOm';have hs0:=sp.1.2.1;have hs1:=sp.1.2.2;have h1sq : (1-(sp.1:ℝ))^2<=1:=by nlinarith
     refine ⟨⟨hOm',?_⟩,?_⟩
     · refine lt_of_eq_of_lt (congrArg (fun q : E3=>q.1^2+q.2.1^2) ((T (⟨k,hk⟩ : Fin m)).left_inv _ hq'W)) ?_
       change ((1-(sp.1:ℝ))*((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).1)^2+((1-(sp.1:ℝ))*((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).2.1)^2 < 1-dH0 n
       nlinarith [mul_le_mul_of_nonneg_right h1sq (add_nonneg (sq_nonneg ((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).1) (sq_nonneg ((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).2.1))]
     · change (1/4:ℝ) < (1-(sp.1:ℝ))*sp.2.1.1 3+(sp.1:ℝ)*(1/2)
       nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr h516.le)]⟩
   continuous_toFun:=by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine e4S.symm.continuous.comp ?_
    have hinv : Continuous (fun sp : I × (Vk' T k hk)=>(T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)) :=
     invc (T (⟨k,hk⟩ : Fin m)) (e:=fun sp : I × (Vk' T k hk)=>sp.2.1.1) (csv.comp (csv.comp continuous_snd)) (fun sp=>sp.2.2.1.1)
    have hq' : Continuous (fun sp : I × (Vk' T k hk)=>((1-(sp.1:ℝ))*((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).1,(1-(sp.1:ℝ))*((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).2.1,(1-(sp.1:ℝ))*((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).2.2)):=by
     have hs : Continuous (fun sp : I × (Vk' T k hk)=>1-(sp.1:ℝ)) :=
      continuous_const.sub (continuous_subtype_val.comp continuous_fst)
     exact (hs.mul (continuous_fst.comp hinv)).prodMk
      ((hs.mul ((continuous_fst.comp continuous_snd).comp hinv)).prodMk (hs.mul ((continuous_snd.comp continuous_snd).comp hinv)))
    have ht' : Continuous (fun sp : I × (Vk' T k hk)=>(1-(sp.1:ℝ))*sp.2.1.1 3+(sp.1:ℝ)*(1/2)):=by
     have h3 : Continuous (fun sp : I × (Vk' T k hk)=>sp.2.1.1 3) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 4=>ℝ) 3).comp
       (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
     fun_prop
    exact ((zv ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m)).continuous.comp hq').prodMk ht'
   map_zero_left:=fun p=>Subtype.ext (Subtype.ext (by
    simp only [Set.Icc.coe_zero,sub_zero,one_mul,zero_mul,add_zero];have heq : Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).1,((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).2.1,((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).2.2)=pi3L p.1.1:=(T (⟨k,hk⟩ : Fin m)).right_inv (pi3L p.1.1) p.2.1.1
    rw [heq];exact e4S.symm_apply_apply p.1.1))
   map_one_left:=fun p=>Subtype.ext (Subtype.ext (by simp [cVK',zhd])) }⟩⟩
 exact SimplyConnectedSpace.ofContractible (Vk' T k hk)
set_option maxHeartbeats 4000000 in
lemma zbf : Continuous (fun sp : I × (Uk' T k hk)=>rSt (T (⟨k,hk⟩ : Fin m)) (sp.1:ℝ) sp.2.1.1):=by
 let U_p : Set (I × (Uk' T k hk)):={ sp | ∃ _ : pi3L sp.2.1.1 ∈ (T (⟨k,hk⟩ : Fin m)).Omega,1/2 < ((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).2.1^2 }
 let V_p : Set (I × (Uk' T k hk)):={ sp | pi3L sp.2.1.1 ∉ KC (T (⟨k,hk⟩ : Fin m)) \/ (sp.2.1.1 3 < 5/16 ∧ (pi3L sp.2.1.1 ∉ KC (T (⟨k,hk⟩ : Fin m)) \/ ∃ _ : pi3L sp.2.1.1 ∈ (T (⟨k,hk⟩ : Fin m)).Omega,((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).2.1^2 < 1-dH0 n)) }
 have hUp_open : IsOpen U_p:=((zbe T k hk) (1/2)).preimage
  (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
 have hVp_open : IsOpen V_p:=by
  have hcK : IsOpen { p : E4 | pi3L p ∉ KC (T (⟨k,hk⟩ : Fin m)) } :=
   ((zgc (T (⟨k,hk⟩ : Fin m))).isClosed.isOpen_compl).preimage pi3L.continuous
  have hct : IsOpen { p : E4 | p 3 < 5/16 } :=
   isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 4=>ℝ) 3) continuous_const
  have hcr : IsOpen { p : E4 | pi3L p ∉ KC (T (⟨k,hk⟩ : Fin m)) \/ ∃ _ : pi3L p ∈ (T (⟨k,hk⟩ : Fin m)).Omega,((T (⟨k,hk⟩ : Fin m)).inv (pi3L p)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L p)).2.1^2 < 1-dH0 n } :=
   hcK.union ((zae T k hk) (1-dH0 n))
  exact (hcK.union (hct.inter hcr)).preimage
   (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
 have hUV_p : U_p ∪ V_p=univ:=by
  ext sp
  simp only [mem_union,mem_univ,iff_true,U_p,V_p,mem_setOf_eq];by_cases hOm : pi3L sp.2.1.1 ∈ (T (⟨k,hk⟩ : Fin m)).Omega
  · by_cases hr12 : 1/2 < ((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).2.1^2
    · left;exact ⟨hOm,hr12⟩
    · have hrle : ((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).2.1^2<=1/2 :=
       not_lt.mp hr12
      have hr_lt : ((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).2.1^2 < 1-dH0 n:=by linarith [zs n]
      have hnot_gt : ¬ (1-5/4*dH0 n < ((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).2.1^2):=by
       linarith [zs n]
      rcases sp.2.2 with hK | ht | ⟨_,hgt⟩
      · right;left;exact hK
      · right;right;exact ⟨ht,Or.inr ⟨hOm,hr_lt⟩⟩
      · exact absurd hgt hnot_gt
  · right;left;exact fun hK=>hOm (zo (T (⟨k,hk⟩ : Fin m)) hK)
 rw [continuous_iff_continuousAt];intro sp;have hmem : sp ∈ U_p ∪ V_p:=hUV_p.symm ▸ mem_univ sp;rcases hmem with hU | hV
 · let g_on : I × (Uk' T k hk) -> E4:=fun x =>
    let q:=(T (⟨k,hk⟩ : Fin m)).inv (pi3L x.2.1.1);let r2:=q.1^2+q.2.1^2;let β:=rBt (T (⟨k,hk⟩ : Fin m)) q (x.2.1.1 3);let r2':=r2+(x.1:ℝ)*β*max 0 (1-r2);let scale:=Real.sqrt (r2'/r2);e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (scale*q.1,scale*q.2.1,q.2.2),x.2.1.1 3-hCap n r2+hCap n r2')
   have hg_at : ContinuousAt g_on sp:=by
    have hinv : ContinuousAt (fun x : I × (Uk' T k hk)=>(T (⟨k,hk⟩ : Fin m)).inv (pi3L x.2.1.1)) sp:=by
     have hOm:=hU.1;exact (((T (⟨k,hk⟩ : Fin m)).inv_contDiffOn.continuousOn _ hOm).continuousAt ((T (⟨k,hk⟩ : Fin m)).isOpen_Omega.mem_nhds hOm)).comp
      (f:=fun x : I × (Uk' T k hk)=>pi3L x.2.1.1) (pi3L.continuous.comp (csv.comp (csv.comp continuous_snd))).continuousAt
    have hr2_at : ContinuousAt (fun x : I × (Uk' T k hk)=>((T (⟨k,hk⟩ : Fin m)).inv (pi3L x.2.1.1)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L x.2.1.1)).2.1^2) sp:=by
     have h1:=continuousAt_fst.comp hinv;have h2:=(continuousAt_fst.comp continuousAt_snd).comp hinv;exact (h1.pow 2).add (h2.pow 2)
    have ht_at : ContinuousAt (fun x : I × (Uk' T k hk)=>x.2.1.1 3) sp :=
     (PiLp.continuous_apply 2 (fun _ : Fin 4=>ℝ) 3).continuousAt.comp
      (continuousAt_subtype_val.comp (continuousAt_subtype_val.comp continuous_snd.continuousAt))
    have hs_at : ContinuousAt (fun x : I × (Uk' T k hk)=>((T (⟨k,hk⟩ : Fin m)).inv (pi3L x.2.1.1)).2.2) sp :=
     (continuousAt_snd.comp continuousAt_snd).comp hinv
    have hbeta_at : ContinuousAt (fun x : I × (Uk' T k hk)=>rBt (T (⟨k,hk⟩ : Fin m)) ((T (⟨k,hk⟩ : Fin m)).inv (pi3L x.2.1.1)) (x.2.1.1 3)) sp :=
     (rBt_cont (T (⟨k,hk⟩ : Fin m))).continuousAt.comp (f:=fun x : I × (Uk' T k hk)=>((T (⟨k,hk⟩ : Fin m)).inv (pi3L x.2.1.1),x.2.1.1 3)) (hinv.prodMk ht_at)
    have hr2'_at : ContinuousAt (fun x : I × (Uk' T k hk)=>((T (⟨k,hk⟩ : Fin m)).inv (pi3L x.2.1.1)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L x.2.1.1)).2.1^2+(x.1:ℝ)*rBt (T (⟨k,hk⟩ : Fin m)) ((T (⟨k,hk⟩ : Fin m)).inv (pi3L x.2.1.1)) (x.2.1.1 3) *
     max 0 (1-(((T (⟨k,hk⟩ : Fin m)).inv (pi3L x.2.1.1)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L x.2.1.1)).2.1^2))) sp:=by
     have hx1 : ContinuousAt (fun x : I × (Uk' T k hk)=>(x.1:ℝ)) sp:=(csv.comp continuous_fst).continuousAt;exact hr2_at.add ((hx1.mul hbeta_at).mul (continuousAt_const.max (continuousAt_const.sub hr2_at)))
    have hsc_at : ContinuousAt (fun x : I × (Uk' T k hk)=>Real.sqrt ( (((T (⟨k,hk⟩ : Fin m)).inv (pi3L x.2.1.1)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L x.2.1.1)).2.1^2+(x.1:ℝ)*rBt (T (⟨k,hk⟩ : Fin m)) ((T (⟨k,hk⟩ : Fin m)).inv (pi3L x.2.1.1)) (x.2.1.1 3) *
     max 0 (1-(((T (⟨k,hk⟩ : Fin m)).inv (pi3L x.2.1.1)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L x.2.1.1)).2.1^2))) /
     (((T (⟨k,hk⟩ : Fin m)).inv (pi3L x.2.1.1)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L x.2.1.1)).2.1^2))) sp :=
     (hr2'_at.div hr2_at (lt_trans (by norm_num : (0:ℝ) < 1/2) hU.2).ne').sqrt
    have hq3:=(hsc_at.mul (continuousAt_fst.comp hinv)).prodMk
     ((hsc_at.mul ((continuousAt_fst.comp continuousAt_snd).comp hinv)).prodMk hs_at)
    have hpsi:=(zv ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m)).continuous.continuousAt.comp hq3;have htnew:=(ht_at.sub ((zsc n).continuous.continuousAt.comp hr2_at)).add
     ((zsc n).continuous.continuousAt.comp hr2'_at)
    exact e4S.symm.continuous.continuousAt.comp (hpsi.prodMk htnew)
   refine hg_at.congr ?_
   filter_upwards [hUp_open.mem_nhds hU] with x hx
   symm;unfold rSt;rw [dif_pos hx.1];dsimp only;rw [if_pos hx.2]
 · have hself_at : ContinuousAt (fun x : I × (Uk' T k hk)=>x.2.1.1) sp :=
    continuousAt_subtype_val.comp (continuousAt_subtype_val.comp continuous_snd.continuousAt)
   refine hself_at.congr ?_
   filter_upwards [hVp_open.mem_nhds hV] with x hx
   rcases hx with hK | ⟨ht,hK | ⟨_,hr⟩⟩
   · exact (zbc (T (⟨k,hk⟩ : Fin m)) _ hK).symm
   · exact (zbc (T (⟨k,hk⟩ : Fin m)) _ hK).symm
   · exact (zpc (T (⟨k,hk⟩ : Fin m)) _ ht fun _=>hr).symm
set_option maxHeartbeats 4000000 in
lemma zxe : ∀ (s : I) (p : (Uk' T k hk)),∃ hm : rSt (T (⟨k,hk⟩ : Fin m)) (s:ℝ) p.1.1 ∈ (Msub T (k+1)),(⟨rSt (T (⟨k,hk⟩ : Fin m)) (s:ℝ) p.1.1,hm⟩ : (Msub T (k+1))) ∈ (Uk' T k hk) ∧
 (s=1 -> rSt (T (⟨k,hk⟩ : Fin m)) (s:ℝ) p.1.1 ∈ (Msub T k)) ∧
 (p.1.1 ∈ (Msub T k) -> rSt (T (⟨k,hk⟩ : Fin m)) (s:ℝ) p.1.1 ∈ (Msub T k)):=by
 intro s p;by_cases hOm : pi3L p.1.1 ∈ (T (⟨k,hk⟩ : Fin m)).Omega
 · let q:=(T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)
   let r2:=q.1^2+q.2.1^2;let β:=rBt (T (⟨k,hk⟩ : Fin m)) q (p.1.1 3);by_cases h12 : 1/2 < r2
   · by_cases hstay : r2 >= 1 \/ β=0
     · have heq : rSt (T (⟨k,hk⟩ : Fin m)) (s:ℝ) p.1.1=p.1.1:=zve (T (⟨k,hk⟩ : Fin m)) _ fun _=>hstay.imp id Or.inl
       rw [heq];refine ⟨p.1.2,p.2,?_,fun h0=>h0⟩
       intro hs1;by_contra hnot0
       have hpM1:=p.1.2;have hFs:=((zg T k hk) p.1.1 hOm);simp only [Msub,mem_setOf_eq,hFs.2.1] at hpM1;simp only [Msub,mem_setOf_eq,hFs.2.2] at hnot0;push_neg at hnot0
       have hA_gt : cq' < Afn n p.1.1:=by by_contra hle;exact absurd ((zqe _).1.mpr (not_lt.mp hle)) (not_le.mpr hnot0)
       have htauB_lt : tB (T (⟨k,hk⟩ : Fin m)) p.1.1 < 1:=by
        by_contra hge
        have h1:=le_antisymm (zkd _ _) (not_lt.mp hge);rw [h1,mul_one] at hpM1;linarith
       obtain ⟨_,_,hBlt,_,_,ht_diff⟩:=zk (T (⟨k,hk⟩ : Fin m)) htauB_lt;have h64 : 64*(p.1.1 3-hCap n r2)^2 < 2:=by
        rw [Br_eq] at hBlt;have h1 : 0<=(4/(T (⟨k,hk⟩ : Fin m)).sigma^2)*q.2.2^2:=by positivity
        have h2 : 0<=2*smTr ((r2-1)/dH0 n) :=
         mul_nonneg (by norm_num) (stnn _)
        linarith
       have hs2 : (4/(T (⟨k,hk⟩ : Fin m)).sigma^2)*q.2.2^2 < 2:=by
        rw [Br_eq] at hBlt;have h1 : 0<=64*(p.1.1 3-hCap n r2)^2:=by positivity
        have h2 : 0<=2*smTr ((r2-1)/dH0 n) :=
         mul_nonneg (by norm_num) (stnn _)
        linarith
       have hb1 : β=1:=rBo (T (⟨k,hk⟩ : Fin m)) q _ h64 hs2
       rcases hstay with hr1 | hb0
       · have hcap:=hCapN (n:=n) hr1
         rw [hcap] at ht_diff;have h11 : 1-2*dH0 n<=r2:=by linarith [ze n]
         have h12' : r2<=1+2*dH0 n:=by
          have:=(zk (T (⟨k,hk⟩ : Fin m)) htauB_lt).2.2.2.1;linarith [ze n]
         have hqW:=(T (⟨k,hk⟩ : Fin m)).inv_mem_W (pi3L p.1.1) hOm;rw [(T (⟨k,hk⟩ : Fin m)).W_eq] at hqW;have hcol:=ztb (T (⟨k,hk⟩ : Fin m)) h11 h12' hqW.2;have hPsi:=(T (⟨k,hk⟩ : Fin m)).right_inv (pi3L p.1.1) hOm;have hA_eq:=zq (zp n (by
          have e1 : p.1.1 0=(pi3L p.1.1).1:=rfl;have e2 : p.1.1 1=(pi3L p.1.1).2.1:=rfl;rw [e1,e2,<- hPsi];exact hcol.1)) (by
          have e3 : p.1.1 2=(pi3L p.1.1).2.2:=rfl;rw [e3,<- hPsi];exact (by linarith [hcol.2] : |(Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) q).2.2| <= 1))
         have ht_neg : p.1.1 3 < -1/4:=(by linarith [(abs_lt.mp ht_diff).2]);have harg : (p.1.1 3+1)^2-1/2<=1/16:=by
          have : -3/4 < p.1.1 3:=(by linarith [(abs_lt.mp ht_diff).1]);nlinarith
         have hA_neg : Afn n p.1.1 < 0:=by
          rw [hA_eq];have htau_lt : smTr ((p.1.1 3+1)^2-1/2) < 1/2:=by
           by_cases h0 : (p.1.1 3+1)^2-1/2<=0
           · rw [st0 h0];norm_num
           · have hlt : smTr ((p.1.1 3+1)^2-1/2) < smTr (1/2):=zgf ⟨(not_le.mp h0).le,harg.trans (by norm_num)⟩
              ⟨by norm_num,by norm_num⟩ (harg.trans_lt (by norm_num))
             rwa [zec] at hlt
          linarith
         linarith [hcq01.1]
       · linarith
     · push_neg at hstay
       rcases hstay with ⟨hr_lt1,hb_ne0⟩
       have hb_pos : 0 < β:=lt_of_le_of_ne (zcd (T (⟨k,hk⟩ : Fin m)) q (p.1.1 3)).1 hb_ne0.symm;have hlt_64 : 64*(p.1.1 3-hCap n r2)^2 < 17/8:=by
        by_contra hge
        have h1 : 1<=(64*(p.1.1 3-hCap n r2)^2-2)/(1/8):=by linarith
        have : β=0:=rBz (T (⟨k,hk⟩ : Fin m)) q _ (Or.inl h1)
        linarith
       have hlt_s : (4/(T (⟨k,hk⟩ : Fin m)).sigma^2)*q.2.2^2 < 17/8:=by
        by_contra hge
        have h1 : 1<=((4/(T (⟨k,hk⟩ : Fin m)).sigma^2)*q.2.2^2-2)/(1/8):=by linarith
        have : β=0:=rBz (T (⟨k,hk⟩ : Fin m)) q _ (Or.inr h1)
        linarith
       have ht_diff : |p.1.1 3-hCap n r2| < 1/4:=by rw [← sq_abs] at hlt_64;nlinarith [abs_nonneg (p.1.1 3-hCap n r2)]
       have hs_lt : |q.2.2| < 3/4*(T (⟨k,hk⟩ : Fin m)).sigma:=by
        have hsig:=(T (⟨k,hk⟩ : Fin m)).sigma_pos;have hsq : q.2.2^2 < (3/4*(T (⟨k,hk⟩ : Fin m)).sigma)^2:=by
         rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at hlt_s;nlinarith [pow_pos hsig 2]
        rw [← sq_abs q.2.2] at hsq;nlinarith [abs_nonneg q.2.2]
       have hr_gt : 1-5/4*dH0 n < r2:=by
        rcases p.2 with hK | ht516 | ⟨_,hgt⟩
        · exfalso;apply hK
          exact ⟨q,⟨hr_lt1.le.trans (by linarith [ze n]),hs_lt.le⟩,(T (⟨k,hk⟩ : Fin m)).right_inv (pi3L p.1.1) hOm⟩
        · have hr_ge : 1-dH0 n<=r2:=by
           by_contra hr_lt
           have hcap:=hCapH (not_le.mp hr_lt).le;rw [hcap] at hlt_64;have : p.1.1 3-1/2 < -(3/16):=by linarith
           nlinarith
          linarith [ze n]
        · exact hgt
       let r2':=r2+(s:ℝ)*β*max 0 (1-r2);let scale:=Real.sqrt (r2'/r2);let q' : E3:=(scale*q.1,scale*q.2.1,q.2.2);let t':=p.1.1 3-hCap n r2+hCap n r2';let p':=e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) q',t');have hr2'_ge : r2<=r2':=by
        have h0 : 0<=(s:ℝ)*β*max 0 (1-r2):=mul_nonneg (mul_nonneg s.2.1 (zcd (T (⟨k,hk⟩ : Fin m)) q _).1) (le_max_left _ _);linarith
       have hr2'_le1 : r2'<=1:=by
        have hmax : max 0 (1-r2)=1-r2:=max_eq_right (sub_nonneg.mpr hr_lt1.le);have hprod : (s:ℝ)*β<=1:=mul_le_one₀ s.2.2 (zcd (T (⟨k,hk⟩ : Fin m)) q _).1 (zcd (T (⟨k,hk⟩ : Fin m)) q _).2;nlinarith
       have hq'2 : q'.1^2+q'.2.1^2=r2':=by
        have hsc2 : scale^2=r2'/r2:=Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
        calc q'.1^2+q'.2.1^2=scale^2*(q.1^2+q.2.1^2):=by simp only [q'];ring
         _=(r2'/r2)*r2:=by rw [hsc2]
         _=r2':=div_mul_cancel₀ _ (lt_trans (by norm_num : (0:ℝ) < 1/2) h12).ne'
       have hq'W : q' ∈ (T (⟨k,hk⟩ : Fin m)).W:=by
        rw [(T (⟨k,hk⟩ : Fin m)).W_eq];exact ⟨by rw [hq'2];linarith,hs_lt.trans_le (by linarith [(T (⟨k,hk⟩ : Fin m)).sigma_pos])⟩
       have hOm' : pi3L p' ∈ (T (⟨k,hk⟩ : Fin m)).Omega:=by rw [(T (⟨k,hk⟩ : Fin m)).Omega_eq];exact ⟨q',hq'W,rfl⟩
       have hp'_inv : (T (⟨k,hk⟩ : Fin m)).inv (pi3L p')=q':=(T (⟨k,hk⟩ : Fin m)).left_inv q' hq'W
       have hqW:=(T (⟨k,hk⟩ : Fin m)).inv_mem_W (pi3L p.1.1) hOm;have hcol_p:=ztb (T (⟨k,hk⟩ : Fin m)) (by linarith [zs n]) (by linarith [ze n]) (by rw [(T (⟨k,hk⟩ : Fin m)).W_eq] at hqW;exact hqW.2)
       have hcol_p':=ztb (T (⟨k,hk⟩ : Fin m)) (q:=q') (by rw [hq'2];linarith [ze n]) (by rw [hq'2];linarith [ze n]) (by rw [(T (⟨k,hk⟩ : Fin m)).W_eq] at hq'W;exact hq'W.2)
       have hA_p : Afn n p.1.1=2*smTr ((p.1.1 3+1)^2-1/2)-1:=by
        have hPsi:=(T (⟨k,hk⟩ : Fin m)).right_inv (pi3L p.1.1) hOm;apply zq (zp n _)
        · have e3 : p.1.1 2=(pi3L p.1.1).2.2:=rfl;rw [e3,<- hPsi];linarith [hcol_p.2]
        · have e1 : p.1.1 0=(pi3L p.1.1).1:=rfl;have e2 : p.1.1 1=(pi3L p.1.1).2.1:=rfl
          rw [e1,e2,<- hPsi];exact hcol_p.1
       have hA_p' : Afn n p'=2*smTr ((t'+1)^2-1/2)-1:=zq (p:=p') (zp n hcol_p'.1) (hcol_p'.2.le.trans (by norm_num))
       have ht'_le : t'<=p.1.1 3:=by
        have hanti:=zsg n hr2'_ge;simp only [t'];linarith
       have ht'_gt : -1 < t':=by
        have h1:=(zse n r2').1;have h2:=(abs_lt.mp ht_diff).1;simp only [t'];linarith
       have hA_le : Afn n p'<=Afn n p.1.1:=by
        rw [hA_p',hA_p];have hsq : (t'+1)^2-1/2<=(p.1.1 3+1)^2-1/2:=by nlinarith
        linarith [Real.smoothTransition.monotone hsq]
       have hB_eq : Br (T (⟨k,hk⟩ : Fin m)) q' t'=Br (T (⟨k,hk⟩ : Fin m)) q (p.1.1 3):=by
        have h1 : t'-hCap n r2'=p.1.1 3-hCap n r2:=by simp only [t'];ring
        have htau1 : smTr ((r2-1)/dH0 n)=0 :=
         st0 (div_nonpos_of_nonpos_of_nonneg (by linarith) (ze n).le)
        have htau2 : smTr ((r2'-1)/dH0 n)=0 :=
         st0 (div_nonpos_of_nonpos_of_nonneg (by linarith) (ze n).le)
        rw [Br_eq,Br_eq,hq'2];change _=64*(p.1.1 3-hCap n r2)^2+(4/(T (⟨k,hk⟩ : Fin m)).sigma^2)*q.2.2^2+2*smTr ((r2-1)/dH0 n)-1;rw [h1,htau1,htau2]
       have htauB_eq : tB (T (⟨k,hk⟩ : Fin m)) p'=tB (T (⟨k,hk⟩ : Fin m)) p.1.1:=by
        unfold tB;rw [dif_pos hOm',dif_pos hOm,hp'_inv];exact congrArg smTr hB_eq
       have hF1 : Fsub T (k+1) p'<=Fsub T (k+1) p.1.1:=by
        rw [((zg T k hk) p' hOm').2.1,((zg T k hk) p.1.1 hOm).2.1,htauB_eq];exact mul_le_mul_of_nonneg_right (Real.smoothTransition.monotone hA_le) (zne (T (⟨k,hk⟩ : Fin m)) p.1.1)
       have hF0 : Fsub T k p'<=Fsub T k p.1.1:=by
        rw [((zg T k hk) p' hOm').2.2,((zg T k hk) p.1.1 hOm).2.2];exact Real.smoothTransition.monotone hA_le
       have hp'_M1 : p' ∈ (Msub T (k+1)):=hF1.trans p.1.2;have hp'_Uk : (⟨p',hp'_M1⟩ : (Msub T (k+1))) ∈ (Uk' T k hk):=by
        right;right;refine ⟨hOm',?_⟩
        rw [hp'_inv,hq'2];linarith
       have heq : rSt (T (⟨k,hk⟩ : Fin m)) (s:ℝ) p.1.1=p':=by
        unfold rSt;rw [dif_pos hOm];exact if_pos h12
       rw [heq];refine ⟨hp'_M1,hp'_Uk,?_,fun hp0=>hF0.trans hp0⟩
       intro hs1;subst hs1;by_contra hnot0
       by_cases hp0 : p.1.1 ∈ (Msub T k)
       · exact hnot0 (hF0.trans hp0)
       · have hpM1 : Fsub T (k+1) p.1.1<=1/4:=p.1.2
         rw [((zg T k hk) p.1.1 hOm).2.1] at hpM1;simp only [Msub,mem_setOf_eq,((zg T k hk) p.1.1 hOm).2.2] at hp0;push_neg at hp0
         have hA_gt : cq' < Afn n p.1.1:=by by_contra hle;exact absurd ((zqe _).1.mpr (not_lt.mp hle)) (not_le.mpr hp0)
         have htauB_lt : tB (T (⟨k,hk⟩ : Fin m)) p.1.1 < 1:=by
          by_contra hge
          have h1:=le_antisymm (zkd _ _) (not_lt.mp hge);rw [h1,mul_one] at hpM1;linarith
         obtain ⟨_,_,hBlt,_,_,_⟩:=zk (T (⟨k,hk⟩ : Fin m)) htauB_lt;have h64 : 64*(p.1.1 3-hCap n r2)^2 < 2:=by
          rw [Br_eq] at hBlt;have h1 : 0<=(4/(T (⟨k,hk⟩ : Fin m)).sigma^2)*q.2.2^2:=by positivity
          have h2 : 0<=2*smTr ((r2-1)/dH0 n) :=
           mul_nonneg (by norm_num) (stnn _)
          linarith
         have hs2 : (4/(T (⟨k,hk⟩ : Fin m)).sigma^2)*q.2.2^2 < 2:=by
          rw [Br_eq] at hBlt;have h1 : 0<=64*(p.1.1 3-hCap n r2)^2:=by positivity
          have h2 : 0<=2*smTr ((r2-1)/dH0 n) :=
           mul_nonneg (by norm_num) (stnn _)
          linarith
         have hb1 : β=1:=rBo (T (⟨k,hk⟩ : Fin m)) q _ h64 hs2
         have hr2'1 : r2'=1:=by
          have hmax : max 0 (1-r2)=1-r2:=max_eq_right (sub_nonneg.mpr hr_lt1.le);simp only [r2',Set.Icc.coe_one,one_mul,hb1,hmax];ring
         have hcap1:=hCapN (n:=n) hr2'1.ge;have ht'_neg : t' < -1/4:=by simp only [t',hcap1];linarith [(abs_lt.mp ht_diff).2]
         have hA_neg : Afn n p' < 0:=by
          rw [hA_p'];have harg : (t'+1)^2-1/2 < 1/2:=by nlinarith
          have htau_lt : smTr ((t'+1)^2-1/2) < 1/2:=by
           by_cases h0 : (t'+1)^2-1/2<=0
           · rw [st0 h0];norm_num
           · have hlt : smTr ((t'+1)^2-1/2) < smTr (1/2):=zgf ⟨(not_le.mp h0).le,harg.le.trans (by norm_num)⟩
              ⟨by norm_num,by norm_num⟩ harg
             rwa [zec] at hlt
          linarith
         have htauA0 : smTr (Afn n p')=0 :=
          st0 hA_neg.le
         simp only [Msub,mem_setOf_eq,((zg T k hk) p' hOm').2.2,htauA0] at hnot0;linarith
   · have heq : rSt (T (⟨k,hk⟩ : Fin m)) (s:ℝ) p.1.1=p.1.1:=by unfold rSt;rw [dif_pos hOm];exact if_neg h12
     rw [heq];refine ⟨p.1.2,p.2,?_,fun h0=>h0⟩
     intro hs1;have hrle : r2<=1/2:=not_lt.mp h12;have hcap:=hCapH (by linarith [zs n] : r2<=1-dH0 n);have htauB_1 : tB (T (⟨k,hk⟩ : Fin m)) p.1.1=1:=by
      rcases p.2 with hK | ht | ⟨_,hgt⟩
      · exact zh (T (⟨k,hk⟩ : Fin m)) hK
      · have h64 : 64*(p.1.1 3-1/2)^2 > 9/4:=by
         have : p.1.1 3-1/2 < -(3/16):=by linarith
         nlinarith
        have htau0 : smTr ((r2-1)/dH0 n)=0 :=
         st0 (div_nonpos_of_nonpos_of_nonneg (by linarith) (ze n).le)
        have hB1 : 1<=Br (T (⟨k,hk⟩ : Fin m)) q (p.1.1 3):=by
         rw [Br_eq];rw [hcap,htau0,mul_zero,add_zero];have : 0<=(4/(T (⟨k,hk⟩ : Fin m)).sigma^2)*q.2.2^2:=by positivity
         linarith
        unfold tB;simp only [hOm,↓reduceDIte];exact st1 hB1
      · exfalso;linarith [zs n]
     have hF_eq : Fsub T (k+1) p.1.1=Fsub T k p.1.1:=by rw [((zg T k hk) p.1.1 hOm).2.1,((zg T k hk) p.1.1 hOm).2.2,htauB_1,mul_one]
     simpa [Msub,<- hF_eq] using p.1.2
 · have heq : rSt (T (⟨k,hk⟩ : Fin m)) (s:ℝ) p.1.1=p.1.1:=by unfold rSt;simp [hOm]
   rw [heq];refine ⟨p.1.2,p.2,?_,fun h0=>h0⟩
   intro hs1;have hnotK : pi3L p.1.1 ∉ KC (T (⟨k,hk⟩ : Fin m)):=fun hK=>hOm (zo (T (⟨k,hk⟩ : Fin m)) hK);have htauB : tB (T (⟨k,hk⟩ : Fin m)) p.1.1=1:=zh (T (⟨k,hk⟩ : Fin m)) hnotK;have hprod : Fsub T (k+1) p.1.1=Fsub T k p.1.1:=by
    simp only [Fsub];congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨k,hk⟩ : Fin m)),<- Finset.mul_prod_erase Finset.univ (fun j : Fin m=>if (j : ℕ) < k then tB (T j) p.1.1 else 1) (Finset.mem_univ (⟨k,hk⟩ : Fin m))];have h1 : (if ((⟨k,hk⟩ : Fin m) : ℕ) < k+1 then tB (T (⟨k,hk⟩ : Fin m)) p.1.1 else 1)=1:=by simp [htauB]
    have h0 : (if ((⟨k,hk⟩ : Fin m) : ℕ) < k then tB (T (⟨k,hk⟩ : Fin m)) p.1.1 else 1)=1:=if_neg (by simp);rw [h1,h0,one_mul,one_mul];refine Finset.prod_congr rfl fun j hj => ?_
    have hne : (j : ℕ) ≠ k:=Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj);split_ifs <;> first | rfl | (exfalso;omega)
   simpa [Msub,<- hprod] using p.1.2
set_option maxHeartbeats 4000000 in
noncomputable def retU' : C((Uk' T k hk),(Msub T k)):=⟨fun p=>⟨rSt (T (⟨k,hk⟩ : Fin m)) ((1 : I):ℝ) p.1.1,((zxe T k hk) 1 p).2.2.1 (Eq.refl 1)⟩,
 Continuous.subtype_mk ((zbf T k hk).comp ((continuous_const (y:=(1 : I))).prodMk continuous_id)) _⟩
set_option maxHeartbeats 4000000 in
noncomputable def zj : C((Msub T k),(Uk' T k hk)):=⟨fun p=>⟨⟨p.1,(zre T k hk) p.2⟩,(hM0_in_Uk' T k hk) p.1 p.2⟩,
 continuous_subtype_val.subtype_mk _ |>.subtype_mk _⟩
set_option maxHeartbeats 4000000 in
noncomputable def H_l' : ContinuousMap.Homotopy (ContinuousMap.id (Uk' T k hk)) ((zj T k hk).comp (retU' T k hk)) :=
 { toFun:=fun sp=>⟨⟨rSt (T (⟨k,hk⟩ : Fin m)) (sp.1:ℝ) sp.2.1.1,((zxe T k hk) sp.1 sp.2).1⟩,((zxe T k hk) sp.1 sp.2).2.1⟩
   continuous_toFun:=((zbf T k hk).subtype_mk _).subtype_mk _
   map_zero_left:=fun p=>Subtype.ext (Subtype.ext (zqc (T (⟨k,hk⟩ : Fin m)) p.1.1))
   map_one_left:=fun p=>rfl }
set_option maxHeartbeats 4000000 in
noncomputable def H_r' : ContinuousMap.Homotopy (ContinuousMap.id (Msub T k)) ((retU' T k hk).comp (zj T k hk)) :=
 { toFun:=fun sp=>⟨rSt (T (⟨k,hk⟩ : Fin m)) (sp.1:ℝ) sp.2.1,((zxe T k hk) sp.1 ((zj T k hk) sp.2)).2.2.2 sp.2.2⟩
   continuous_toFun:=((zbf T k hk).comp (continuous_fst.prodMk ((zj T k hk).continuous.comp continuous_snd))).subtype_mk _
   map_zero_left:=fun p=>Subtype.ext (zqc (T (⟨k,hk⟩ : Fin m)) p.1)
   map_one_left:=fun p=>rfl }
noncomputable def heqU' : (Uk' T k hk) ≃ₕ (Msub T k):={ toFun:=(retU' T k hk),invFun:=(zj T k hk),left_inv:=⟨(H_l' T k hk).symm⟩,right_inv:=⟨(H_r' T k hk).symm⟩ }
set_option maxHeartbeats 4000000 in
lemma hUk_pc' (hM0_pc : PathConnectedSpace (Msub T k)) : IsPathConnected (Uk' T k hk):=by
 haveI : PathConnectedSpace (Msub T k):=hM0_pc
 haveI : PathConnectedSpace (Uk' T k hk):=zf (heqU' T k hk)
 exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
set_option maxHeartbeats 4000000 in
lemma hM1_pc' (hUk_pc : IsPathConnected (Uk' T k hk)) : PathConnectedSpace (Msub T (k+1)) :=
 ⟨⟨(xVK' T k hk)⟩,fun y z=>by
  have hjoin : ∀ w : (Msub T (k+1)),Joined (xVK' T k hk) w:=fun w=>by
   have hw : w ∈ (Uk' T k hk) ∪ (Vk' T k hk):=(zrg T k hk).symm ▸ trivial;rcases hw with hwU | hwV
   · haveI : PathConnectedSpace (Uk' T k hk):=isPathConnected_iff_pathConnectedSpace.mp hUk_pc
     obtain ⟨p⟩:=PathConnectedSpace.joined (⟨(xVK' T k hk),(znf T k hk)⟩ : (Uk' T k hk)) ⟨w,hwU⟩;exact ⟨p.map csv⟩
   · haveI:=(hVk_sc' T k hk);haveI : PathConnectedSpace (Vk' T k hk):=inferInstance
     obtain ⟨p⟩:=PathConnectedSpace.joined (⟨(xVK' T k hk),(zng T k hk)⟩ : (Vk' T k hk)) ⟨w,hwV⟩;exact ⟨p.map csv⟩
  exact (hjoin y).symm.trans (hjoin z)⟩
set_option maxHeartbeats 4000000 in
lemma zad : ∀ p : ↥((Uk' T k hk) ∩ (Vk' T k hk)),∃ hOm : pi3L p.1.1 ∈ (T (⟨k,hk⟩ : Fin m)).Omega,
 let q:=(T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1);1-5/4*dH0 n < q.1^2+q.2.1^2 ∧
 q.1^2+q.2.1^2 < 1-dH0 n ∧
 64*(p.1.1 3-1/2)^2+(4/(T (⟨k,hk⟩ : Fin m)).sigma^2)*q.2.2^2<=1+cq' ∧
 5/16 < p.1.1 3 ∧
 1/2 < q.1^2+q.2.1^2:=by
 intro p;obtain ⟨hOm,hBr,h516⟩:=(zcf T k hk) p.1 p.2.2;have hK : pi3L p.1.1 ∈ KC (T (⟨k,hk⟩ : Fin m)):=by
  have htauB : tB (T (⟨k,hk⟩ : Fin m)) p.1.1<=1/4:=by
   have hF:=((zg T k hk) p.1.1 hOm).2.1;have htauA : smTr (Afn n p.1.1)=1 :=
    st1 (zdc p.2.2.2.le)
   have hpM1:=p.1.2;simp only [Msub,mem_setOf_eq,hF,htauA,one_mul] at hpM1;exact hpM1
  exact (zk (T (⟨k,hk⟩ : Fin m)) (htauB.trans_lt (by norm_num))).1
 have hr_gt : 1-5/4*dH0 n < ((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).2.1^2:=by
  rcases p.2.1 with hnotK | hlt516 | ⟨_,hgt⟩
  · exact absurd hK hnotK
  · linarith
  · exact hgt
 have hr_lt : ((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).2.1^2 < 1-dH0 n:=p.2.2.1.2;have hr_12 : 1/2 < ((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).2.1^2:=by linarith [zs n]
 exact ⟨hOm,hr_gt,hr_lt,hBr,h516,hr_12⟩
set_option maxHeartbeats 4000000 in
noncomputable def zyc : C(↥((Uk' T k hk) ∩ (Vk' T k hk)),Cnz):=⟨fun p=>⟨(-(((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).1:ℝ)-(((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).2.1:ℝ)*Complex.I)/((rMid' (n:=n)) : ℂ),by
 obtain ⟨_,hr_gt,_,_,_,hr_12⟩:=(zad T k hk) p;intro h0;have hr0 : ((rMid' (n:=n)) : ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by linarith [zs n]));have hnum : (-(((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).1 : ℂ)-(((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).2.1 : ℂ)*Complex.I)=0 :=
  div_eq_zero_iff.mp h0 |>.resolve_right hr0
 have hre:=congrArg Complex.re hnum;have him:=congrArg Complex.im hnum;simp only [Complex.sub_re,Complex.neg_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,mul_zero,Complex.ofReal_im,Complex.I_im,mul_one,sub_zero,Complex.zero_re,
  Complex.sub_im,Complex.neg_im,Complex.mul_im,add_zero,Complex.zero_im] at hre him
 have hu0 : ((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).1=0:=by linarith
 have hw0 : ((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).2.1=0:=by linarith
 rw [hu0,hw0] at hr_12;norm_num at hr_12⟩,by
 refine Continuous.subtype_mk ?_ _
 have hinv : Continuous (fun p : ↥((Uk' T k hk) ∩ (Vk' T k hk))=>(T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)):=invc (T (⟨k,hk⟩ : Fin m)) (e:=fun p : ↥((Uk' T k hk) ∩ (Vk' T k hk))=>p.1.1) (csv.comp csv) (fun p=>((zad T k hk) p).1)
 have h1 : Continuous (fun p : ↥((Uk' T k hk) ∩ (Vk' T k hk))=>((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).1):=continuous_fst.comp hinv
 have h2 : Continuous (fun p : ↥((Uk' T k hk) ∩ (Vk' T k hk))=>((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).2.1):=(continuous_fst.comp continuous_snd).comp hinv
 exact (((Complex.continuous_ofReal.comp h1).neg).sub ((Complex.continuous_ofReal.comp h2).mul continuous_const)).div_const _⟩
lemma hsqz' (z : Cnz) : (-(rMid' (n:=n))*z.1.re/‖z.1‖)^2+(-(rMid' (n:=n))*z.1.im/‖z.1‖)^2=(rMid' (n:=n))^2:=by
 rw [div_pow,div_pow,← add_div,div_eq_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr z.2)),nsq];ring
set_option maxHeartbeats 4000000 in
noncomputable def zzd : C(Cnz,↥((Uk' T k hk) ∩ (Vk' T k hk))):=⟨fun z=>⟨⟨e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (-(rMid' (n:=n))*z.1.re/‖z.1‖,-(rMid' (n:=n))*z.1.im/‖z.1‖,0),(1/2:ℝ)),(hcM1' T k hk) ((hsqz' T k hk) z)⟩,(hcUk' T k hk) ((hsqz' T k hk) z),(hcVk' T k hk) ((hsqz' T k hk) z)⟩,by
 refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
 have hnorm_ne : ∀ z : Cnz,‖z.1‖ ≠ 0:=fun z=>norm_ne_zero_iff.mpr z.2;have hcont_norm : Continuous (fun z : Cnz => ‖z.1‖):=continuous_norm.comp csv;have hcont_re : Continuous (fun z : Cnz=>z.1.re):=Complex.continuous_re.comp csv
 have hcont_im : Continuous (fun z : Cnz=>z.1.im):=Complex.continuous_im.comp csv;have hq_cont : Continuous (fun z : Cnz=>(-(rMid' (n:=n))*z.1.re/‖z.1‖,-(rMid' (n:=n))*z.1.im/‖z.1‖,(0:ℝ))) :=
  ((continuous_const.mul hcont_re).div hcont_norm hnorm_ne).prodMk
   (((continuous_const.mul hcont_im).div hcont_norm hnorm_ne).prodMk continuous_const)
 exact e4S.symm.continuous.comp (((zv ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m)).continuous.comp hq_cont).prodMk continuous_const)⟩
lemma to_of' (z : Cnz) : ((zyc T k hk) ((zzd T k hk) z)).1=rRet 0 z.1:=by
 have h : (T (⟨k,hk⟩ : Fin m)).inv (pi3L ((zzd T k hk) z).1.1)=(-(rMid' (n:=n))*z.1.re/‖z.1‖,-(rMid' (n:=n))*z.1.im/‖z.1‖,0):=(hcinv' T k hk) ((hsqz' T k hk) z)
 change (-(((T (⟨k,hk⟩ : Fin m)).inv (pi3L ((zzd T k hk) z).1.1)).1 : ℂ)-(((T (⟨k,hk⟩ : Fin m)).inv (pi3L ((zzd T k hk) z).1.1)).2.1 : ℂ)*Complex.I)/((rMid' (n:=n)) : ℂ)=_
 rw [h];refine (toof_alg (zzb T k hk).ne' (norm_ne_zero_iff.mpr z.2) z.1.re z.1.im).trans ?_
 rw [Complex.re_add_im,rRet,sub_zero,zero_add,Complex.real_smul]
lemma to_val' (p : ↥((Uk' T k hk) ∩ (Vk' T k hk))) : ((zyc T k hk) p).1.re = -(((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).1/(rMid' (n:=n))) ∧ ((zyc T k hk) p).1.im = -(((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).2.1/(rMid' (n:=n))) ∧ ‖((zyc T k hk) p).1‖ = Real.sqrt (((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).2.1^2)/(rMid' (n:=n)):=by
 have h : ((zyc T k hk) p).1=((-(((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).1/(rMid' (n:=n))):ℝ) : ℂ)+((-(((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).2.1/(rMid' (n:=n))):ℝ) : ℂ)*Complex.I:=by
  change (-(((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).1 : ℂ)-(((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).2.1 : ℂ)*Complex.I)/((rMid' (n:=n)) : ℂ)=_;push_cast;ring
 refine ⟨by rw [h,reC],by rw [h,imC],?_⟩
 rw [h,Complex.norm_add_mul_I,neg_sq,neg_sq,div_pow,div_pow,← add_div,Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq (zzb T k hk).le]
noncomputable def xUV' : ↥((Uk' T k hk) ∩ (Vk' T k hk)):=⟨(xVK' T k hk),(znf T k hk),(zng T k hk)⟩
set_option maxHeartbeats 4000000 in
lemma zwe : (zyc T k hk) (xUV' T k hk)=⟨1,one_ne_zero⟩:=by
 apply Subtype.ext
 have h : (T (⟨k,hk⟩ : Fin m)).inv (pi3L (xUV' T k hk).1.1)=(-(rMid' (n:=n)),0,0):=(hcinv' T k hk) (hrz' T k hk)
 change (-(((T (⟨k,hk⟩ : Fin m)).inv (pi3L (xUV' T k hk).1.1)).1 : ℂ)-(((T (⟨k,hk⟩ : Fin m)).inv (pi3L (xUV' T k hk).1.1)).2.1 : ℂ)*Complex.I)/((rMid' (n:=n)) : ℂ)=1
 rw [h];dsimp only;rw [Complex.ofReal_neg,neg_neg,Complex.ofReal_zero,zero_mul,sub_zero];exact div_self (Complex.ofReal_ne_zero.mpr (zzb T k hk).ne')
set_option maxHeartbeats 4000000 in
lemma hof_one' : (zzd T k hk) ⟨1,one_ne_zero⟩=(xUV' T k hk):=by
 apply Subtype.ext;apply Subtype.ext
 change e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (-(rMid' (n:=n))*(1 : ℂ).re/‖(1 : ℂ)‖,-(rMid' (n:=n))*(1 : ℂ).im/‖(1 : ℂ)‖,0),(1/2:ℝ))=e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (-(rMid' (n:=n)),0,0),1/2)
 rw [Complex.one_re,Complex.one_im,norm_one,mul_one,div_one,mul_zero,zero_div]
noncomputable def scU' (s:ℝ) (p : ↥((Uk' T k hk) ∩ (Vk' T k hk))) : ℝ:=(1-s)+s*((rMid' (n:=n))/Real.sqrt (((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).2.1^2))
noncomputable def qU' (s:ℝ) (p : ↥((Uk' T k hk) ∩ (Vk' T k hk))) : E3:=((scU' T k hk) s p*((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).1,(scU' T k hk) s p*((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).2.1,(1-s)*((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).2.2)
noncomputable def eU' (s:ℝ) (p : ↥((Uk' T k hk) ∩ (Vk' T k hk))) : E4:=e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) ((qU' T k hk) s p),(1-s)*p.1.1 3+s*(1/2))
set_option maxHeartbeats 4000000 in
lemma eU_mem' (sp : I × ↥((Uk' T k hk) ∩ (Vk' T k hk))) : ∃ hm : (eU' T k hk) (sp.1:ℝ) sp.2 ∈ (Msub T (k+1)),(⟨(eU' T k hk) (sp.1:ℝ) sp.2,hm⟩ : (Msub T (k+1))) ∈ (Uk' T k hk) ∩ (Vk' T k hk):=by
 let s : ℝ:=sp.1;let p:=sp.2;let q:=(T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1);let ρ:=Real.sqrt (q.1^2+q.2.1^2);let sc : ℝ:=(1-s)+s*((rMid' (n:=n))/ρ);let q' : E3:=(sc*q.1,sc*q.2.1,(1-s)*q.2.2);let t' : ℝ:=(1-s)*p.1.1 3+s*(1/2)
 have hprops:=(zad T k hk) p;have hr_gt : 1/2 < q.1^2+q.2.1^2:=hprops.2.2.2.2.2;have hr_pos : 0 < ρ:=Real.sqrt_pos.mpr (by linarith);have hr_sq : ρ^2=q.1^2+q.2.1^2:=Real.sq_sqrt (by linarith)
 have hq'2 : q'.1^2+q'.2.1^2=((1-s)*ρ+s*(rMid' (n:=n)))^2:=by
  have heq_sc : sc*ρ=(1-s)*ρ+s*(rMid' (n:=n)):=by simp only [sc];field_simp [hr_pos.ne']
  calc q'.1^2+q'.2.1^2=sc^2*(q.1^2+q.2.1^2):=by simp only [q'];ring
   _=sc^2*ρ^2:=by rw [hr_sq]
   _=(sc*ρ)^2:=by ring
   _=((1-s)*ρ+s*(rMid' (n:=n)))^2:=by rw [heq_sc]
 have hr_lo : 1-5/4*dH0 n < q'.1^2+q'.2.1^2:=by
  rw [hq'2];have hlo_r : 1-5/4*dH0 n < ρ^2:=by rw [hr_sq];exact hprops.2.1
  have hlo_m : 1-5/4*dH0 n < (rMid' (n:=n))^2:=(zrb T k hk).1;have ha:=Real.sqrt_lt' (by positivity : 0 < ρ) |>.mpr hlo_r;have hb:=Real.sqrt_lt' (zzb T k hk) |>.mpr hlo_m;have hs0:=sp.1.2.1;have hs1:=sp.1.2.2
  have hmix : Real.sqrt (1-5/4*dH0 n) < (1-s)*ρ+s*(rMid' (n:=n)):=by
   by_cases hs0' : s=0
   · rw [hs0'];simpa using ha
   · have hs_pos : 0 < s:=lt_of_le_of_ne hs0 (Ne.symm hs0')
     nlinarith
  have hpos_m : 0<=Real.sqrt (1-5/4*dH0 n):=Real.sqrt_nonneg _;have hlt2:=pow_lt_pow_left₀ hmix hpos_m (by norm_num : 2 ≠ 0);rwa [Real.sq_sqrt (by linarith [zs n])] at hlt2
 have hr_hi : q'.1^2+q'.2.1^2 < 1-dH0 n:=by
  rw [hq'2];have hhi_r : ρ < Real.sqrt (1-dH0 n) :=
   (Real.lt_sqrt hr_pos.le).mpr (by rw [hr_sq];exact hprops.2.2.1)
  have hhi_m : (rMid' (n:=n)) < Real.sqrt (1-dH0 n) :=
   (Real.lt_sqrt (zzb T k hk).le).mpr (zrb T k hk).2
  have hs0:=sp.1.2.1;have hs1:=sp.1.2.2;have hmix : (1-s)*ρ+s*(rMid' (n:=n)) < Real.sqrt (1-dH0 n):=by
   by_cases hs0' : s=0
   · rw [hs0'];simpa using hhi_r
   · have hs_pos : 0 < s:=lt_of_le_of_ne hs0 (Ne.symm hs0')
     nlinarith
  have hpos_l : 0<=(1-s)*ρ+s*(rMid' (n:=n)):=by
   have : 0<=(rMid' (n:=n)):=Real.sqrt_nonneg _;nlinarith [hr_pos.le]
  have hlt2:=pow_lt_pow_left₀ hmix hpos_l (by norm_num : 2 ≠ 0);rwa [Real.sq_sqrt (by linarith [zs n])] at hlt2
 have hqW:=(T (⟨k,hk⟩ : Fin m)).inv_mem_W (pi3L p.1.1) hprops.1
 have hq'W : q' ∈ (T (⟨k,hk⟩ : Fin m)).W:=by
  rw [(T (⟨k,hk⟩ : Fin m)).W_eq] at hqW ⊢;refine ⟨by linarith [ze n],?_⟩
  have hs0:=sp.1.2.1;have hs1:=sp.1.2.2;change |(1-s)*q.2.2| < _;rw [abs_mul,abs_of_nonneg (show 0<=1-s from sub_nonneg.mpr hs1)];exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self 1 hs0)).trans_lt hqW.2
 have hOm' : pi3L (e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) q',t')) ∈ (T (⟨k,hk⟩ : Fin m)).Omega:=by rw [(T (⟨k,hk⟩ : Fin m)).Omega_eq];exact ⟨q',hq'W,rfl⟩
 have hinv' : (T (⟨k,hk⟩ : Fin m)).inv (pi3L (e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) q',t')))=q':=(T (⟨k,hk⟩ : Fin m)).left_inv q' hq'W
 have hM1' : e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) q',t') ∈ (Msub T (k+1)):=by
  have hF:=((zg T k hk) _ hOm').2.1;have hcap':=hCapH hr_hi.le;have htau' : smTr ((q'.1^2+q'.2.1^2-1)/dH0 n)=0 :=
   st0 (div_nonpos_of_nonpos_of_nonneg (by linarith [ze n]) (ze n).le)
  have hs0:=sp.1.2.1;have hs1:=sp.1.2.2;have h1sq : (1-s)^2<=1:=by nlinarith
  have hB' : Br (T (⟨k,hk⟩ : Fin m)) q' t'<=cq':=by
   rw [Br_eq];rw [hcap',htau',mul_zero,add_zero];have heq_t : t'-1/2=(1-s)*(p.1.1 3-1/2):=by simp only [t'];ring
   rw [heq_t];have hsc_B : 64*((1-s)*(p.1.1 3-1/2))^2+(4/(T (⟨k,hk⟩ : Fin m)).sigma^2)*q'.2.2^2=(1-s)^2*(64*(p.1.1 3-1/2)^2+(4/(T (⟨k,hk⟩ : Fin m)).sigma^2)*q.2.2^2):=by
    simp only [q'];ring
   rw [hsc_B];have hnn : 0<=64*(p.1.1 3-1/2)^2+(4/(T (⟨k,hk⟩ : Fin m)).sigma^2)*q.2.2^2:=by positivity
   nlinarith [hprops.2.2.2.1]
  have htauB' : tB (T (⟨k,hk⟩ : Fin m)) (e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) q',t'))<=1/4:=by
   unfold tB;simp only [hOm',↓reduceDIte,hinv',show (e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) q',t')) 3=t' from rfl];exact (zqe _).1.mpr hB'
  simp only [Msub,mem_setOf_eq,hF];exact (mul_le_mul_of_nonneg_left htauB' (stnn _)).trans
   (mul_le_of_le_one_left (by norm_num) (stle _))
 exact ⟨hM1',⟨Or.inr (Or.inr ⟨hOm',hr_lo.trans_eq (congrArg (fun q : E3=>q.1^2+q.2.1^2) hinv').symm⟩),⟨⟨hOm',(congrArg (fun q : E3=>q.1^2+q.2.1^2) hinv').trans_lt hr_hi⟩,by
      change (1/4:ℝ) < (1-(sp.1:ℝ))*sp.2.1.1 3+(sp.1:ℝ)*(1/2);have hs0:=sp.1.2.1;have hs1:=sp.1.2.2;nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr (show 5/16<=sp.2.1.1 3 from hprops.2.2.2.2.1.le))]⟩⟩⟩
set_option maxHeartbeats 4000000 in
lemma eU_cont' : Continuous (fun sp : I × ↥((Uk' T k hk) ∩ (Vk' T k hk))=>(eU' T k hk) (sp.1:ℝ) sp.2):=by
 have hinv : Continuous (fun sp : I × ↥((Uk' T k hk) ∩ (Vk' T k hk))=>(T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)) :=
  invc (T (⟨k,hk⟩ : Fin m)) (e:=fun sp : I × ↥((Uk' T k hk) ∩ (Vk' T k hk))=>sp.2.1.1) (csv.comp (csv.comp continuous_snd)) (fun sp=>((zad T k hk) sp.2).1)
 have hr_cont : Continuous (fun sp : I × ↥((Uk' T k hk) ∩ (Vk' T k hk))=>Real.sqrt (((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).2.1^2)) :=
  (((continuous_fst.comp hinv).pow 2).add ((continuous_fst.comp continuous_snd).comp hinv |>.pow 2)).sqrt
 have hr_ne : ∀ sp : I × ↥((Uk' T k hk) ∩ (Vk' T k hk)),Real.sqrt (((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).2.1^2) ≠ 0:=fun sp=>by
  have:=((zad T k hk) sp.2).2.2.2.2.2;exact Real.sqrt_ne_zero'.mpr (by linarith)
 have hsc : Continuous (fun sp : I × ↥((Uk' T k hk) ∩ (Vk' T k hk))=>(1-(sp.1:ℝ))+(sp.1:ℝ)*((rMid' (n:=n))/Real.sqrt (((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L sp.2.1.1)).2.1^2))) :=
  (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
   ((continuous_subtype_val.comp continuous_fst).mul (continuous_const.div hr_cont hr_ne))
 have hs : Continuous (fun sp : I × ↥((Uk' T k hk) ∩ (Vk' T k hk))=>1-(sp.1:ℝ)) :=
  continuous_const.sub (continuous_subtype_val.comp continuous_fst)
 have hq' : Continuous (fun sp : I × ↥((Uk' T k hk) ∩ (Vk' T k hk))=>(qU' T k hk) (sp.1:ℝ) sp.2) :=
  (hsc.mul (continuous_fst.comp hinv)).prodMk
   ((hsc.mul ((continuous_fst.comp continuous_snd).comp hinv)).prodMk (hs.mul ((continuous_snd.comp continuous_snd).comp hinv)))
 have ht' : Continuous (fun sp : I × ↥((Uk' T k hk) ∩ (Vk' T k hk))=>(1-(sp.1:ℝ))*sp.2.1.1 3+(sp.1:ℝ)*(1/2)):=by
  have h3 : Continuous (fun sp : I × ↥((Uk' T k hk) ∩ (Vk' T k hk))=>sp.2.1.1 3) :=
   (PiLp.continuous_apply 2 (fun _ : Fin 4=>ℝ) 3).comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  fun_prop
 exact e4S.symm.continuous.comp (((zv ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m)).continuous.comp hq').prodMk ht')
set_option maxHeartbeats 4000000 in
lemma eU_zero' (p : ↥((Uk' T k hk) ∩ (Vk' T k hk))) : (eU' T k hk) ((0 : I):ℝ) p=p.1.1:=by
 have h : (qU' T k hk) ((0 : I):ℝ) p=(T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1):=by
  unfold qU' scU';rw [Set.Icc.coe_zero,sub_zero,zero_mul,add_zero,one_mul,one_mul,one_mul] <;> rfl
 unfold eU';rw [h,(T (⟨k,hk⟩ : Fin m)).right_inv (pi3L p.1.1) ((zad T k hk) p).1,Set.Icc.coe_zero,sub_zero,zero_mul,add_zero,one_mul];exact e4S.symm_apply_apply p.1.1
set_option maxHeartbeats 4000000 in
lemma eU_one' (p : ↥((Uk' T k hk) ∩ (Vk' T k hk))) : (eU' T k hk) ((1 : I):ℝ) p=((zzd T k hk) ((zyc T k hk) p)).1.1:=by
 obtain ⟨h1,h2,h3⟩:=(to_val' T k hk) p
 have hr_pos : 0 < Real.sqrt (((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).2.1^2):=Real.sqrt_pos.mpr (by linarith [((zad T k hk) p).2.2.2.2.2])
 change e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (((1-((1 : I):ℝ))+((1 : I):ℝ)*((rMid' (n:=n))/Real.sqrt (((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).2.1^2)))*((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).1,((1-((1 : I):ℝ))+((1 : I):ℝ)*((rMid' (n:=n))/Real.sqrt (((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).1^2+((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).2.1^2)))*((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).2.1,(1-((1 : I):ℝ))*((T (⟨k,hk⟩ : Fin m)).inv (pi3L p.1.1)).2.2),(1-((1 : I):ℝ))*p.1.1 3+((1 : I):ℝ)*(1/2))=e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (-(rMid' (n:=n))*((zyc T k hk) p).1.re/‖((zyc T k hk) p).1‖,-(rMid' (n:=n))*((zyc T k hk) p).1.im/‖((zyc T k hk) p).1‖,0),(1/2:ℝ))
 rw [h1,h2,h3,Set.Icc.coe_one,scal_alg (zzb T k hk) hr_pos,scal_alg (zzb T k hk) hr_pos,sub_self,zero_mul,zero_mul,zero_add,one_mul]
set_option maxHeartbeats 4000000 in
noncomputable def HUV' : ContinuousMap.Homotopy (ContinuousMap.id ↥((Uk' T k hk) ∩ (Vk' T k hk))) ((zzd T k hk).comp (zyc T k hk)) :=
 { toFun:=fun sp=>⟨⟨(eU' T k hk) (sp.1:ℝ) sp.2,((eU_mem' T k hk) sp).1⟩,((eU_mem' T k hk) sp).2⟩
   continuous_toFun:=((eU_cont' T k hk).subtype_mk _).subtype_mk _
   map_zero_left:=fun p=>Subtype.ext (Subtype.ext ((eU_zero' T k hk) p))
   map_one_left:=fun p=>Subtype.ext (Subtype.ext ((eU_one' T k hk) p)) }
set_option maxHeartbeats 4000000 in
noncomputable def HCn' : ContinuousMap.Homotopy ((zyc T k hk).comp (zzd T k hk)) (ContinuousMap.id Cnz) :=
 {
   toFun:=fun sp =>
    let z:=sp.2;⟨(1-(sp.1:ℝ)) • rRet 0 z.1+(sp.1:ℝ) • z.1,by
     have hc : (1-(sp.1:ℝ)) • rRet 0 z.1+(sp.1:ℝ) • z.1=((1-(sp.1:ℝ))*‖z.1‖⁻¹+(sp.1:ℝ)) • z.1:=by
      simp only [rRet,sub_zero,zero_add];module
     rw [hc];refine smul_ne_zero ?_ z.2
     have hzn : 0 < ‖z.1‖⁻¹:=inv_pos.mpr (norm_pos_iff.mpr z.2);by_cases hp0 : (sp.1:ℝ)=0
     · rw [hp0];simp [hzn.ne']
     · have : 0 < (sp.1:ℝ):=lt_of_le_of_ne sp.1.2.1 (Ne.symm hp0)
       exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr sp.1.2.2) hzn.le) this).ne'⟩
   continuous_toFun:=by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.sub (csv.comp continuous_fst)).smul (zld (f:=fun p : I × Cnz=>p.2.1) (csv.comp continuous_snd) (fun p=>p.2.2))).add ((csv.comp continuous_fst).smul (csv.comp continuous_snd))
   map_zero_left:=fun z=>Subtype.ext (by
    change (1-((0 : I):ℝ)) • rRet 0 z.1+((0 : I):ℝ) • z.1=((zyc T k hk) ((zzd T k hk) z)).1
    rw [(to_of' T k hk),Set.Icc.coe_zero,sub_zero,one_smul,zero_smul,add_zero])
   map_one_left:=fun z=>Subtype.ext (by simp) }
noncomputable def heqUV' : ↥((Uk' T k hk) ∩ (Vk' T k hk)) ≃ₕ Cnz :=
 { toFun:=(zyc T k hk)
   invFun:=(zzd T k hk)
   left_inv:=ContinuousMap.Homotopic.symm ⟨(HUV' T k hk)⟩
   right_inv:=⟨(HCn' T k hk)⟩ }
set_option maxHeartbeats 4000000 in
lemma hUV_pc' : IsPathConnected ((Uk' T k hk) ∩ (Vk' T k hk)):=by
 haveI : PathConnectedSpace Cnz:=inferInstance
 haveI : PathConnectedSpace ↥((Uk' T k hk) ∩ (Vk' T k hk)):=zf (heqUV' T k hk)
 exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
noncomputable def γ_uv' : Path (xUV' T k hk) (xUV' T k hk):=(zl.symm.map (zzd T k hk).continuous).cast (hof_one' T k hk).symm (hof_one' T k hk).symm
noncomputable def γq' : FundamentalGroup ↥((Uk' T k hk) ∩ (Vk' T k hk)) (xUV' T k hk) := ⟦(γ_uv' T k hk)⟧
set_option maxHeartbeats 4000000 in
lemma hγ_gen' : ∀ g : FundamentalGroup ↥((Uk' T k hk) ∩ (Vk' T k hk)) (xUV' T k hk),g ∈ Subgroup.zpowers (γq' T k hk):=by
 let φUV : FundamentalGroup ↥((Uk' T k hk) ∩ (Vk' T k hk)) (xUV' T k hk) ≃* FreeGroup (Fin 1) :=
  (zb (heqUV' T k hk) (xUV' T k hk)).trans
   ((FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl (⟨1,one_ne_zero⟩ : Cnz)).cast (zwe T k hk) rfl)).trans zhb)
 have hγ_val : φUV (γq' T k hk)=(FreeGroup.of 0)⁻¹:=by
  have hmap : (γ_uv' T k hk).map (zyc T k hk).continuous=zl.symm.cast (zwe T k hk) (zwe T k hk):=by
   apply Path.ext;funext t;apply Subtype.ext
   change ((zyc T k hk) ((zzd T k hk) (zl.symm t))).1=(zl.symm t).1
   have hn : ‖(zl.symm t).1‖ = 1:=(e2pi ((unitInterval.symm t : I):ℝ)).2.2
   rw [(to_of' T k hk),rRet,sub_zero,zero_add,hn,inv_one,one_smul]
  have h1 : (FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl (⟨1,one_ne_zero⟩ : Cnz)).cast (zwe T k hk) rfl))
   (zb (heqUV' T k hk) (xUV' T k hk) (γq' T k hk)) = ⟦zl.symm⟧ := by
   change FundamentalGroup.fundamentalGroupMulEquivOfPath _ ⟦(γ_uv' T k hk).map (zyc T k hk).continuous⟧ = ⟦zl.symm⟧;rw [hmap];refine (fgp _ _).trans ?_
   have hct : ∀ {a b : Cnz} (h : a=b) (q : Path b b),Path.Homotopic ((((Path.refl b).cast h rfl).symm.trans (q.cast h h)).trans ((Path.refl b).cast h rfl)) q:=by
    intro a b h q;subst h;exact (Path.Homotopic.hcomp (Path.Homotopic.refl_trans _) (Path.Homotopic.refl _)).trans
     (Path.Homotopic.trans_refl _)
   exact Quotient.sound (hct (zwe T k hk) zl.symm)
  change zhb (FundamentalGroup.fundamentalGroupMulEquivOfPath _ (zb (heqUV' T k hk) (xUV' T k hk) (γq' T k hk)))=_
  refine (congrArg (fun x : FundamentalGroup Cnz ⟨1,one_ne_zero⟩=>zhb x) h1).trans ?_
  change zhb (⟦zl.symm⟧ : FundamentalGroup Cnz ⟨1,one_ne_zero⟩)=_
  have h2 : ∀ c e : FundamentalGroup Cnz ⟨1,one_ne_zero⟩,e=c⁻¹ → zhb e=(zhb c)⁻¹:=by
   rintro c _ rfl;exact map_inv _ _
  exact (h2 ⟦zl⟧ ⟦zl.symm⟧ rfl).trans (congrArg (fun x=>x⁻¹) zmc)
 intro g;have htop : Subgroup.zpowers (FreeGroup.of (0 : Fin 1))⁻¹ = ⊤ := by
  rw [Subgroup.eq_top_iff'];intro x;induction x using FreeGroup.induction_on with
  | C1=>exact Subgroup.one_mem _
  | of i=>obtain rfl : i=0:=Subsingleton.elim _ _;exact inv_mem_iff.mp (Subgroup.mem_zpowers _)
  | inv_of i _=>obtain rfl : i=0:=Subsingleton.elim _ _;exact Subgroup.mem_zpowers _
  | mul _ _ hx hy=>exact Subgroup.mul_mem _ hx hy
 have hmem : φUV g ∈ Subgroup.zpowers (φUV (γq' T k hk)):=by rw [hγ_val,htop];trivial
 obtain ⟨z,hz⟩:=Subgroup.mem_zpowers_iff.mp hmem
 exact Subgroup.mem_zpowers_iff.mpr ⟨z,φUV.injective (by rw [map_zpow,hz])⟩
noncomputable def iU' : C((Uk' T k hk),(Msub T (k+1))):=⟨Subtype.val,csv⟩
noncomputable def jU' : C(↥((Uk' T k hk) ∩ (Vk' T k hk)),(Uk' T k hk)):=⟨fun x=>⟨x.1,x.2.1⟩,continuous_subtype_val.subtype_mk _⟩
noncomputable def x_M0' : (Msub T k):=⟨pBase n,zm T k⟩
noncomputable def x_Uk' : (Uk' T k hk):=⟨(xVK' T k hk),(znf T k hk)⟩
noncomputable def zvb : (Msub T k):=(retU' T k hk) (x_Uk' T k hk)
lemma ray_eq' : (zmf (r:=r) k hk)=e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) ((rMid' (n:=n))*(-1),(rMid' (n:=n))*0,0),hCap n ((rMid' (n:=n))^2)):=by
 rw [hCapH (zrb T k hk).2.le,mul_neg_one,mul_zero];rfl
lemma ray1' (c d:ℝ) : e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (1*c,1*d,0),hCap n ((1:ℝ)^2))=e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (c,d,0),-1/2):=by
 rw [one_mul,one_mul,hCapN (by norm_num : (1:ℝ)<=1^2)]
set_option maxHeartbeats 4000000 in
lemma zoe : (zvb T k hk).1=e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (-1,0,0),-1/2):=by
 change rSt (T (⟨k,hk⟩ : Fin m)) ((1 : I):ℝ) (zmf (r:=r) k hk)=_
 rw [Set.Icc.coe_one,(ray_eq' T k hk)]
 exact (zlg (T (⟨k,hk⟩ : Fin m)) (by norm_num) (zzb T k hk) (zye T k hk) (zid T k hk) zero_le_one (by ring)).trans ((ray1' T k hk) (-1) 0)
set_option maxHeartbeats 4000000 in
noncomputable def zle : Path (x_M0' T k) (zvb T k hk) :=
 { toFun:=fun t=>⟨e4S.symm ((0,5/4+(t:ℝ)/4,(t:ℝ)*(zS m (⟨k,hk⟩ : Fin m)-eS m)),-1/2),mem_M T k (by
     have hR:=zfc n;have ht0:=t.2.1;have ht1:=t.2.2;refine ⟨by nlinarith,fun i => ?_⟩
     nlinarith [sq_nonneg (0-2*(i:ℝ))]) (abs_tz m (⟨k,hk⟩ : Fin m) t)⟩
   continuous_toFun:=by
    refine Continuous.subtype_mk (e4S.symm.continuous.comp ?_) _
    exact Continuous.prodMk (Continuous.prodMk continuous_const (Continuous.prodMk (by fun_prop) (by fun_prop))) continuous_const
   source':=Subtype.ext (by simp [x_M0',pBase,baseD])
   target':=Subtype.ext (by
    refine Eq.trans ?_ (zoe T k hk).symm;rw [Psi_out ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (u1' n) 0]
    change e4S.symm ((0,5/4+(1:ℝ)/4,(1:ℝ)*(zS m (⟨k,hk⟩ : Fin m)-eS m)),(-1/2:ℝ))=_
    rw [show 5/4+(1:ℝ)/4=3/2-0/4 by norm_num,show (1:ℝ)*(zS m (⟨k,hk⟩ : Fin m)-eS m)=zS m (⟨k,hk⟩ : Fin m)+eS m*-1 by ring]) }
set_option maxHeartbeats 4000000 in
noncomputable def zhf : Path (x_M0' T k) ((retU' T k hk) ((zj T k hk) (x_M0' T k))) :=
 { toFun:=fun s=>(H_r' T k hk) (s,(x_M0' T k))
   continuous_toFun:=(H_r' T k hk).continuous.comp (continuous_id.prodMk continuous_const)
   source':=(H_r' T k hk).map_zero_left (x_M0' T k)
   target':=(H_r' T k hk).map_one_left (x_M0' T k) }
set_option maxHeartbeats 4000000 in
noncomputable def zpe : Path ((zj T k hk) (zvb T k hk)) (x_Uk' T k hk) :=
 ({
   toFun:=fun s=>(H_l' T k hk) (s,(x_Uk' T k hk))
   continuous_toFun:=(H_l' T k hk).continuous.comp (continuous_id.prodMk continuous_const)
   source':=(H_l' T k hk).map_zero_left (x_Uk' T k hk)
   target':=(H_l' T k hk).map_one_left (x_Uk' T k hk) } : Path (x_Uk' T k hk) ((zj T k hk) (zvb T k hk))).symm
noncomputable def zbb : Path ((zj T k hk) (x_M0' T k)) (x_Uk' T k hk):=((zle T k hk).map (zj T k hk).continuous).trans (zpe T k hk)
noncomputable def zod : Path (x_M0' T k) (zvb T k hk):=(zhf T k hk).trans ((zbb T k hk).map (retU' T k hk).continuous)
set_option maxHeartbeats 4000000 in
noncomputable def zsf : Path (zvb T k hk) ((retU' T k hk) ((zj T k hk) (zvb T k hk))) :=
 { toFun:=fun s=>(H_r' T k hk) (s,(zvb T k hk))
   continuous_toFun:=(H_r' T k hk).continuous.comp (continuous_id.prodMk continuous_const)
   source':=(H_r' T k hk).map_zero_left (zvb T k hk)
   target':=(H_r' T k hk).map_one_left (zvb T k hk) }
lemma hHr_fix' (s : I) : (H_r' T k hk) (s,(zvb T k hk))=(zvb T k hk):=by
 apply Subtype.ext
 change rSt (T (⟨k,hk⟩ : Fin m)) (s:ℝ) (zvb T k hk).1=(zvb T k hk).1
 have hW : (-1,0,(0:ℝ)) ∈ (T (⟨k,hk⟩ : Fin m)).W:=by rw [(T (⟨k,hk⟩ : Fin m)).W_eq];exact ⟨by norm_num,sig0 (T (⟨k,hk⟩ : Fin m))⟩
 rw [(zoe T k hk)];refine zve (T (⟨k,hk⟩ : Fin m)) _ fun _=>Or.inl ?_
 rw [show (T (⟨k,hk⟩ : Fin m)).inv (pi3L (e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (-1,0,0),(-1/2:ℝ))))=(-1,0,0) from (T (⟨k,hk⟩ : Fin m)).left_inv _ hW];norm_num
set_option maxHeartbeats 4000000 in
lemma zog : ∀ s : I,(retU' T k hk) ((zpe T k hk) s)=(zvb T k hk):=fun s=>by
 apply Subtype.ext
 change rSt (T (⟨k,hk⟩ : Fin m)) ((1 : I):ℝ) (rSt (T (⟨k,hk⟩ : Fin m)) (1-(s:ℝ)) (zmf (r:=r) k hk))=(zvb T k hk).1
 have hs0:=s.2.1;have hs1:=s.2.2;have hR1:=(zid T k hk);have hR2:=(zye T k hk)
 have h3 : 0<=(1-(s:ℝ))*(1-(rMid' (n:=n))^2):=mul_nonneg (by linarith) (by linarith)
 have h4 : 0<=(s:ℝ)*(1-(rMid' (n:=n))^2):=mul_nonneg hs0 (by linarith)
 have h5 : Real.sqrt ((rMid' (n:=n))^2+(1-(s:ℝ))*(1-(rMid' (n:=n))^2))^2=(rMid' (n:=n))^2+(1-(s:ℝ))*(1-(rMid' (n:=n))^2):=Real.sq_sqrt (by linarith)
 have h6:=zlg (T (⟨k,hk⟩ : Fin m)) (s:=1-(s:ℝ)) (c := -1) (d:=0) (by norm_num) (zzb T k hk) (zye T k hk) (zid T k hk) (Real.sqrt_nonneg _) h5
 have h7:=zlg (T (⟨k,hk⟩ : Fin m)) (s:=1) (c := -1) (d:=0) (by norm_num) (Real.sqrt_pos.mpr (by linarith)) (by rw [h5];linarith) (by rw [h5];nlinarith) zero_le_one (by ring : (1:ℝ)^2=Real.sqrt ((rMid' (n:=n))^2+(1-(s:ℝ))*(1-(rMid' (n:=n))^2))^2+1*(1-Real.sqrt ((rMid' (n:=n))^2+(1-(s:ℝ))*(1-(rMid' (n:=n))^2))^2))
 rw [Set.Icc.coe_one,(ray_eq' T k hk),h6,h7,(zoe T k hk)];exact (ray1' T k hk) (-1) 0
set_option maxHeartbeats 4000000 in
lemma hsqH' {a b : (Msub T k)} (q : Path a b) (e : Path a ((retU' T k hk) ((zj T k hk) a))) (e' : Path b ((retU' T k hk) ((zj T k hk) b))) (he : ∀ s,e s=(H_r' T k hk) (s,a)) (he' : ∀ s,e' s=(H_r' T k hk) (s,b)) :
 Path.Homotopic (q.trans e') (e.trans (q.map ((retU' T k hk).comp (zj T k hk)).continuous)):=by
 have h:=zgd ⟨fun x : I × I=>(H_r' T k hk) (x.1,q x.2),(H_r' T k hk).continuous.comp (continuous_fst.prodMk (q.continuous.comp continuous_snd))⟩ e e'
  (fun s=>by change (H_r' T k hk) (s,q 0)=_;rw [q.source,he]) (fun s=>by change (H_r' T k hk) (s,q 1)=_;rw [q.target,he'])
  (by change (H_r' T k hk) (0,q 0)=_;rw [q.source];exact (H_r' T k hk).map_zero_left a) (by change (H_r' T k hk) (0,q 1)=_;rw [q.target];exact (H_r' T k hk).map_zero_left b)
  (by change (H_r' T k hk) (1,q 0)=_;rw [q.source];exact (H_r' T k hk).map_one_left a) (by change (H_r' T k hk) (1,q 1)=_;rw [q.target];exact (H_r' T k hk).map_one_left b)
 convert h using 2
 · exact Path.ext (funext fun t=>((H_r' T k hk).map_zero_left (q t)).symm)
 · exact Path.ext (funext fun t=>((H_r' T k hk).map_one_left (q t)).symm)
set_option maxHeartbeats 4000000 in
lemma zig : Path.Homotopic (zod T k hk) (zle T k hk):=by
 have hsq:=(hsqH' T k hk) (zle T k hk) (zhf T k hk) (zsf T k hk) (fun _=>rfl) (fun _=>rfl)
 have he1_hs : Path.Homotopic ((zsf T k hk).trans ((zpe T k hk).map (retU' T k hk).continuous)) (Path.refl (zvb T k hk)):=by
  have hconst : ∀ t : I,((zsf T k hk).trans ((zpe T k hk).map (retU' T k hk).continuous)) t=(zvb T k hk):=fun t=>by
   simp only [Path.trans_apply];split_ifs
   · exact (hHr_fix' T k hk) _
   · exact (zog T k hk) _
  have heq : (zsf T k hk).trans ((zpe T k hk).map (retU' T k hk).continuous)=Path.refl (zvb T k hk):=Path.ext (funext hconst)
  exact (congrArg (fun p=>Path.Homotopic p (Path.refl (zvb T k hk))) heq).mpr (Path.Homotopic.refl _)
 have hm : (zod T k hk)=(zhf T k hk).trans (((zle T k hk).map ((retU' T k hk).comp (zj T k hk)).continuous).trans ((zpe T k hk).map (retU' T k hk).continuous)):=by
  change (zhf T k hk).trans ((((zle T k hk).map (zj T k hk).continuous).trans (zpe T k hk)).map (retU' T k hk).continuous)=_;rw [Path.map_trans];rfl
 rw [hm];exact base_aux (zhf T k hk) _ _ (zle T k hk) (zsf T k hk) hsq he1_hs
set_option maxHeartbeats 4000000 in
lemma zrf : 2*(n:ℝ)+2<=Rrad n-1:=by unfold Rrad;linarith
set_option maxHeartbeats 4000000 in
lemma zhg : ∀ (u w:ℝ),u^2+w^2=1 →
 let z:=((Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (u,w)).1 : ℂ)+((Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (u,w)).2.1 : ℂ)*Complex.I;z ∈ (dH n (Rrad n-1) (3/4)) /\ (0<=w -> ∀ s : I,((1-(s:ℝ)) • z+(s:ℝ) • zy ((r (⟨k,hk⟩ : Fin m)).toWord) u) ∈ (dH n (Rrad n-1) (3/4))):=by
 intro u w huw z;have hR:=zfc n;by_cases hu : uMax n <= |u|
 · have hxy0:=zkb ((r (⟨k,hk⟩ : Fin m)).toWord) hu w
   have hzx : z.re=0:=by simp [z,Fs];exact congrArg Prod.fst hxy0
   have hzy : z.im=3/2-w/4:=by simp [z,Fs];exact congrArg Prod.snd hxy0
   have hw_bd : -1<=w /\ w<=1:=abs_le.mp ((sq_le_one_iff_abs_le_one w).mp (by linarith [sq_nonneg u]))
   have hrect : ∀ x : ℂ,|x.re| <= 1/16 -> 5/4<=x.im -> x.im<=2 -> x ∈ (dH n (Rrad n-1) (3/4)):=fun x hx hy1 hy2=>by
    refine ⟨?_,fun i => ?_⟩
    · have hsplit : x=(x.re : ℂ)+(x.im : ℂ)*Complex.I:=(Complex.re_add_im x).symm
      calc ‖x‖ <= ‖(x.re : ℂ)‖ + ‖(x.im : ℂ)*Complex.I‖ := (congrArg norm hsplit).le.trans (norm_add_le _ _)
       _<=1/16+2:=by
        simp only [Complex.norm_real,Real.norm_eq_abs,Complex.norm_mul,Complex.norm_I,mul_one,abs_of_nonneg (by linarith : 0<=x.im)];linarith
       _<=Rrad n-1:=by linarith
    · have him : (x-2*(i : ℂ)).im=x.im:=by simp
      calc (3/4:ℝ)<=5/4:=by norm_num
       _<=x.im:=hy1
       _ <= |x.im| := le_abs_self _
       _ = |(x-2*(i : ℂ)).im| := by rw [him]
       _<=‖x-2*(i : ℂ)‖ := Complex.abs_im_le_norm _
   refine ⟨hrect z (by rw [hzx];norm_num) (by linarith) (by linarith),fun _ s => ?_⟩
   rw [zn ((r (⟨k,hk⟩ : Fin m)).toWord) hu];have hs0:=s.2.1;have hs1:=s.2.2;refine hrect _ ?_ ?_ ?_
   · simp [Complex.add_re,Complex.real_smul,hzx,baseD]
   · simp [Complex.add_im,Complex.real_smul,hzy,baseD];nlinarith
   · simp [Complex.add_im,Complex.real_smul,hzy,baseD];nlinarith
 · have hu_lt : |u| < uMax n:=not_le.mp hu
   have hu2 : u^2<=(uMax n)^2:=by rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hu_lt.le 2
   have hdiff_w2 : |1-w^2| <= 1/(100*((n:ℝ)+1)^2):=by
    have h1 : 1-w^2=u^2:=by linarith
    rw [h1,abs_of_nonneg (sq_nonneg u)];unfold uMax at hu2;linarith [show (1/(10*((n:ℝ)+1)))^2=1/(100*((n:ℝ)+1)^2) by rw [div_pow,mul_pow];norm_num]
   have hw_pos : 0 < 1+|w| := by linarith [abs_nonneg w]
   have h1mw : |(1 - |w|)| <= 1/(100*((n:ℝ)+1)^2):=by
    have hfac : |(1 - |w|)| * (1+|w|) = |1-w^2| := by rw [← abs_of_pos hw_pos,<- abs_mul];congr 1;rw [← sq_abs w];ring
    have h1le : |(1 - |w|)| <= |(1 - |w|)| * (1+|w|) :=
     le_mul_of_one_le_right (abs_nonneg _) (by linarith [abs_nonneg w])
    linarith
   let sgnw : ℝ:=if 0<=w then 1 else -1;have hqw_diff : |w-sgnw| = |(1 - |w|)| := by
    by_cases h0 : 0<=w
    · simp only [sgnw,h0,↓reduceIte,abs_of_nonneg h0,abs_sub_comm]
    · have hneg:=not_le.mp h0
      rw [show sgnw = -1 from if_neg h0,abs_of_neg hneg,show w - -1=1 - -w by ring]
   have hVbd:=zqd ((r (⟨k,hk⟩ : Fin m)).toWord) u;have hVx : |(VV ((r (⟨k,hk⟩ : Fin m)).toWord) u).1| <= 2*((n:ℝ)+1):=by
    have : ‖(VV ((r (⟨k,hk⟩ : Fin m)).toWord) u).1‖ <= ‖VV ((r (⟨k,hk⟩ : Fin m)).toWord) u‖ := by rw [Prod.norm_def];exact le_max_left _ _
    exact (Real.norm_eq_abs _).symm ▸ this.trans hVbd
   have hVy : |(VV ((r (⟨k,hk⟩ : Fin m)).toWord) u).2| <= 2*((n:ℝ)+1):=by
    have : ‖(VV ((r (⟨k,hk⟩ : Fin m)).toWord) u).2‖ <= ‖VV ((r (⟨k,hk⟩ : Fin m)).toWord) u‖ := by rw [Prod.norm_def];exact le_max_right _ _
    exact (Real.norm_eq_abs _).symm ▸ this.trans hVbd
   let zRef : ℂ:=if 0<=w then zy ((r (⟨k,hk⟩ : Fin m)).toWord) u else zi;have hzRef_mem : zRef ∈ dH n (2*(n:ℝ)+2) (4/5):=by
    by_cases h0 : 0<=w
    · simp only [zRef,h0,↓reduceIte];exact (zhc ((r (⟨k,hk⟩ : Fin m)).toWord) u).1
    · simp only [zRef,h0,↓reduceIte];exact zzc n
   have hzRef_re : zRef.re=(MC ((r (⟨k,hk⟩ : Fin m)).toWord) u).1+sgnw*(VV ((r (⟨k,hk⟩ : Fin m)).toWord) u).1:=by
    by_cases h0 : 0<=w
    · simp only [zRef,sgnw,h0,↓reduceIte,one_mul]
      simpa using (congrArg Complex.re (zic ((r (⟨k,hk⟩ : Fin m)).toWord) u)).symm
    · simp only [zRef,sgnw,h0,↓reduceIte,neg_mul,one_mul]
      simpa [sub_eq_add_neg] using (congrArg Complex.re (zfb ((r (⟨k,hk⟩ : Fin m)).toWord) u)).symm
   have hzRef_im : zRef.im=(MC ((r (⟨k,hk⟩ : Fin m)).toWord) u).2+sgnw*(VV ((r (⟨k,hk⟩ : Fin m)).toWord) u).2:=by
    by_cases h0 : 0<=w
    · simp only [zRef,sgnw,h0,↓reduceIte,one_mul]
      simpa using (congrArg Complex.im (zic ((r (⟨k,hk⟩ : Fin m)).toWord) u)).symm
    · simp only [zRef,sgnw,h0,↓reduceIte,neg_mul,one_mul]
      simpa [sub_eq_add_neg] using (congrArg Complex.im (zfb ((r (⟨k,hk⟩ : Fin m)).toWord) u)).symm
   have h1n : (1:ℝ)<=(n:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
   have hdiff_v : |w-sgnw| * (2*((n:ℝ)+1))<=1/50:=by
    calc |w-sgnw| * (2*((n:ℝ)+1)) = |(1 - |w|)| * (2*((n:ℝ)+1)):=by rw [hqw_diff]
     _<=(1/(100*((n:ℝ)+1)^2))*(2*((n:ℝ)+1)):=mul_le_mul_of_nonneg_right h1mw (by positivity)
     _=1/(50*((n:ℝ)+1)):=by rw [div_mul_eq_mul_div,div_eq_div_iff (by positivity) (by positivity)];ring
     _<=1/50:=div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
   have hnorm_diff : ‖z-zRef‖ <= 1/25:=by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num),<- Complex.normSq_eq_norm_sq,Complex.normSq_apply];have hre : z.re-zRef.re=(w-sgnw)*(VV ((r (⟨k,hk⟩ : Fin m)).toWord) u).1:=by
     rw [hzRef_re,show z.re=(MC ((r (⟨k,hk⟩ : Fin m)).toWord) u).1+w*(VV ((r (⟨k,hk⟩ : Fin m)).toWord) u).1 from reC _ _];ring
    have him : z.im-zRef.im=(w-sgnw)*(VV ((r (⟨k,hk⟩ : Fin m)).toWord) u).2:=by
     rw [hzRef_im,show z.im=(MC ((r (⟨k,hk⟩ : Fin m)).toWord) u).2+w*(VV ((r (⟨k,hk⟩ : Fin m)).toWord) u).2 from imC _ _];ring
    have hx_le : |z.re-zRef.re| <= 1/50:=by rw [hre,abs_mul];exact (mul_le_mul_of_nonneg_left hVx (abs_nonneg _)).trans hdiff_v
    have hy_le : |z.im-zRef.im| <= 1/50:=by rw [him,abs_mul];exact (mul_le_mul_of_nonneg_left hVy (abs_nonneg _)).trans hdiff_v
    have hx2 : (z-zRef).re^2<=(1/50)^2:=by rw [Complex.sub_re,<- sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hx_le 2
    have hy2 : (z-zRef).im^2<=(1/50)^2:=by rw [Complex.sub_im,<- sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hy_le 2
    linarith [show (1/50:ℝ)^2+(1/50)^2<=(1/25)^2 by norm_num]
   have hdisk_ball : ∀ x : ℂ,‖x-zRef‖ <= 1/25 -> x ∈ (dH n (Rrad n-1) (3/4)):=fun x hx=>by
    refine ⟨?_,fun i => ?_⟩
    · calc ‖x‖ = ‖zRef+(x-zRef)‖ := by ring_nf
       _<=‖zRef‖ + ‖x-zRef‖ := norm_add_le _ _
       _<=(2*(n:ℝ)+2)+1/25:=add_le_add hzRef_mem.1 hx
       _<=Rrad n-1:=by unfold Rrad;linarith
    · have htri:=norm_sub_norm_le (zRef-2*(i : ℂ)) (zRef-x)
      have heq : (zRef-2*(i : ℂ))-(zRef-x)=x-2*(i : ℂ):=by ring
      rw [heq,norm_sub_rev zRef x] at htri;linarith [hzRef_mem.2 i]
   refine ⟨hdisk_ball z hnorm_diff,fun hw0 s=>hdisk_ball _ ?_⟩
   have hzRef_eq : zRef=zy ((r (⟨k,hk⟩ : Fin m)).toWord) u:=if_pos hw0
   rw [hzRef_eq];have heq_seg : ((1-(s:ℝ)) • z+(s:ℝ) • zy ((r (⟨k,hk⟩ : Fin m)).toWord) u)-zy ((r (⟨k,hk⟩ : Fin m)).toWord) u=(1-(s:ℝ)) • (z-zy ((r (⟨k,hk⟩ : Fin m)).toWord) u):=by module
   rw [heq_seg,Complex.real_smul,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr s.2.2)];exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [s.2.1])).trans (by rw [hzRef_eq] at hnorm_diff;exact hnorm_diff)
set_option maxHeartbeats 4000000 in
lemma zee : ∀ y ∈ Icc (5/4:ℝ) 2,((y : ℂ)*Complex.I) ∈ (dH n (Rrad n-1) (3/4)):=fun y hy=>by
 refine ⟨?_,fun i => ?_⟩
 · simp only [Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,
    abs_of_nonneg (show (0:ℝ)<=y by linarith [hy.1])]
   unfold Rrad;have hn0 : (0:ℝ)<=n:=Nat.cast_nonneg n;linarith [hy.2]
 · have him : ((y : ℂ)*Complex.I-2*(i : ℂ)).im=y:=by simp
   calc (3/4:ℝ)<=5/4:=by norm_num
    _<=y:=hy.1
    _ <= |y| := le_abs_self _
    _ = |((y : ℂ)*Complex.I-2*(i : ℂ)).im| := by rw [him]
    _<=‖_‖ := Complex.abs_im_le_norm _
set_option maxHeartbeats 4000000 in
noncomputable def zmg : C((dH n (Rrad n-1) (3/4)),(Msub T k)):=⟨fun z=>⟨e4S.symm ((z.1.re,z.1.im,0),-1/2),mem_M T k (zjg z.2) (by norm_num)⟩,by
 refine Continuous.subtype_mk (e4S.symm.continuous.comp ?_) _
 refine Continuous.prodMk (Continuous.prodMk (Complex.continuous_re.comp csv) (Continuous.prodMk (Complex.continuous_im.comp csv) continuous_const))
  continuous_const⟩
set_option maxHeartbeats 4000000 in
noncomputable def zw : Path (⟨baseD,bDmD (zrf T k hk) (by norm_num)⟩ : (dH n (Rrad n-1) (3/4)))
 ⟨(3/2:ℝ)*Complex.I,(zee T k hk) (3/2) (by norm_num)⟩ :=
 { toFun:=fun t=>⟨(5/4+(t:ℝ)/4:ℝ)*Complex.I,(zee T k hk) _ ⟨by linarith [t.2.1],by linarith [t.2.2]⟩⟩
   continuous_toFun:=by fun_prop
   source':=Subtype.ext (by simp [baseD])
   target':=Subtype.ext (by norm_num) }
set_option maxHeartbeats 4000000 in
noncomputable def zz : Path (⟨(3/2:ℝ)*Complex.I,(zee T k hk) (3/2) (by norm_num)⟩ : (dH n (Rrad n-1) (3/4)))
 ⟨(3/2:ℝ)*Complex.I,(zee T k hk) (3/2) (by norm_num)⟩ :=
 { toFun:=fun t =>
    let u := -Real.cos (2*Real.pi*(t:ℝ));let w:=Real.sin (2*Real.pi*(t:ℝ));⟨((Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (u,w)).1 : ℂ)+((Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (u,w)).2.1 : ℂ)*Complex.I,((zhg T k hk) u w (by simp [u,w,Real.cos_sq_add_sin_sq])).1⟩
   continuous_toFun:=by
    refine Continuous.subtype_mk ?_ _
    have hu : Continuous (fun t : I=>(-Real.cos (2*Real.pi*(t:ℝ)),Real.sin (2*Real.pi*(t:ℝ)))) :=
     by fun_prop
    have hF:=(zrd ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m)).continuous.comp hu;exact (Complex.continuous_ofReal.comp (continuous_fst.comp hF)).add
     ((Complex.continuous_ofReal.comp ((continuous_fst.comp continuous_snd).comp hF)).mul continuous_const)
   source':=Subtype.ext (by
    simp only [Set.Icc.coe_zero,mul_zero,Real.cos_zero,Real.sin_zero];rw [Fs_C ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (u1' n) 0,show (3/2-0/4:ℝ)=3/2 by norm_num])
   target':=Subtype.ext (by
    simp only [Set.Icc.coe_one,mul_one,Real.cos_two_pi,Real.sin_two_pi];rw [Fs_C ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (u1' n) 0,show (3/2-0/4:ℝ)=3/2 by norm_num]) }
set_option maxHeartbeats 4000000 in
lemma zwf : ∀ t : I,(((γ_uv' T k hk).map (jU' T k hk).continuous).map (retU' T k hk).continuous t).1=e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (-Real.cos (2*Real.pi*(t:ℝ)),Real.sin (2*Real.pi*(t:ℝ)),0),-1/2):=by
 intro t;obtain ⟨h1,h2,h3⟩:=e2pi ((unitInterval.symm t : I):ℝ)
 have ht : 2*Real.pi*((unitInterval.symm t : I):ℝ)=2*Real.pi-2*Real.pi*(t:ℝ):=by rw [unitInterval.coe_symm_eq];ring
 rw [ht,Real.cos_two_pi_sub] at h1;rw [ht,Real.sin_two_pi_sub] at h2
 change rSt (T (⟨k,hk⟩ : Fin m)) ((1 : I):ℝ) (e4S.symm (Psi ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (-(rMid' (n:=n))*(Complex.exp (2*Real.pi*Complex.I*((unitInterval.symm t : I):ℝ))).re/‖Complex.exp (2*Real.pi*Complex.I*((unitInterval.symm t : I):ℝ))‖,-(rMid' (n:=n))*(Complex.exp (2*Real.pi*Complex.I*((unitInterval.symm t : I):ℝ))).im/‖Complex.exp (2*Real.pi*Complex.I*((unitInterval.symm t : I):ℝ))‖,0),(1/2:ℝ)))=_
 rw [h1,h2,h3,div_one,div_one,neg_mul_comm,neg_mul_neg,Set.Icc.coe_one,← hCapH (zrb T k hk).2.le]
 exact (zlg (T (⟨k,hk⟩ : Fin m)) (by rw [neg_sq];exact Real.cos_sq_add_sin_sq _) (zzb T k hk) (zye T k hk) (zid T k hk) zero_le_one (by ring)).trans ((ray1' T k hk) _ _)
set_option maxHeartbeats 4000000 in
lemma hq_pt' (t : I) : ∃ a : ℝ,|a| <= 1 ∧ ((zle T k hk) t).1=e4S.symm ((((zw T k hk) t).1.re,((zw T k hk) t).1.im,a),-1/2):=by
 refine ⟨(t:ℝ)*(zS m (⟨k,hk⟩ : Fin m)-eS m),abs_tz m (⟨k,hk⟩ : Fin m) t,?_⟩
 change e4S.symm ((0,5/4+(t:ℝ)/4,(t:ℝ)*(zS m (⟨k,hk⟩ : Fin m)-eS m)),(-1/2:ℝ))=e4S.symm (((((5/4+(t:ℝ)/4:ℝ) : ℂ)*Complex.I).re,(((5/4+(t:ℝ)/4:ℝ) : ℂ)*Complex.I).im,(t:ℝ)*(zS m (⟨k,hk⟩ : Fin m)-eS m)),-1/2)
 rw [reI,imI]
set_option maxHeartbeats 4000000 in
lemma hl_pt' (t : I) : ∃ a : ℝ,|a| <= 1 ∧ (((γ_uv' T k hk).map (jU' T k hk).continuous).map (retU' T k hk).continuous t).1=e4S.symm ((((zz T k hk) t).1.re,((zz T k hk) t).1.im,a),-1/2):=by
 have h1 : (-Real.cos (2*Real.pi*(t:ℝ)))^2+Real.sin (2*Real.pi*(t:ℝ))^2=1:=by rw [neg_sq];exact Real.cos_sq_add_sin_sq _
 refine ⟨(Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (-Real.cos (2*Real.pi*(t:ℝ)),Real.sin (2*Real.pi*(t:ℝ)))).2.2,?_,?_⟩
 · have h:=(ztb (T (⟨k,hk⟩ : Fin m)) (q:=(-Real.cos (2*Real.pi*(t:ℝ)),Real.sin (2*Real.pi*(t:ℝ)),0)) (by dsimp only;rw [h1];linarith [ze n]) (by dsimp only;rw [h1];linarith [ze n]) (sig0 (T (⟨k,hk⟩ : Fin m)))).2
   rw [Psi0] at h;linarith
 · rw [(zwf T k hk),Psi0]
   change _=e4S.symm (((((Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (-Real.cos (2*Real.pi*(t:ℝ)),Real.sin (2*Real.pi*(t:ℝ)))).1 : ℂ)+((Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (-Real.cos (2*Real.pi*(t:ℝ)),Real.sin (2*Real.pi*(t:ℝ)))).2.1 : ℂ)*Complex.I).re,(((Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (-Real.cos (2*Real.pi*(t:ℝ)),Real.sin (2*Real.pi*(t:ℝ)))).1 : ℂ)+((Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (-Real.cos (2*Real.pi*(t:ℝ)),Real.sin (2*Real.pi*(t:ℝ)))).2.1 : ℂ)*Complex.I).im,(Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (-Real.cos (2*Real.pi*(t:ℝ)),Real.sin (2*Real.pi*(t:ℝ)))).2.2),(-1/2:ℝ))
   rw [reC,imC]
set_option maxHeartbeats 4000000 in
lemma lift_hom' {b : (Msub T k)} {z1 : (dH n (Rrad n-1) (3/4))} (src : Path b b) (dst : Path z1 z1) (hb : b.1=e4S.symm ((z1.1.re,z1.1.im,0),-1/2)) (hpt : ∀ t,∃ a : ℝ,|a| <= 1 ∧ (src t).1=e4S.symm (((dst t).1.re,(dst t).1.im,a),-1/2)) :
 Path.Homotopic src ((dst.map (zmg T k).continuous).cast (Subtype.ext hb) (Subtype.ext hb)):=by
 have h2 : ∀ t,|(src t).1 2| <= 1:=fun t=>by
  obtain ⟨a,ha,h⟩:=hpt t;have h3 : (src t).1 2=a:=congrArg (fun x : E4=>x 2) h
  rw [h3];exact ha
 refine HS.toH {
  toFun:=fun x=>⟨e4S.symm (((dst x.2).1.re,(dst x.2).1.im,(1-(x.1:ℝ))*(src x.2).1 2),-1/2),mem_M T k (zjg (dst x.2).2) (by
   rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr x.1.2.2)];exact mul_le_one₀ (by linarith [x.1.2.1]) (abs_nonneg _) (h2 x.2))⟩
  continuous_toFun:=by
   refine Continuous.subtype_mk (e4S.symm.continuous.comp ?_) _
   have hd : Continuous (fun x : I × I=>(dst x.2).1):=csv.comp (dst.continuous.comp continuous_snd)
   have hs : Continuous (fun x : I × I=>(src x.2).1 2):=(PiLp.continuous_apply 2 (fun _ : Fin 4=>ℝ) 2).comp (csv.comp (src.continuous.comp continuous_snd))
   exact ((Complex.continuous_re.comp hd).prodMk ((Complex.continuous_im.comp hd).prodMk ((continuous_const.sub (csv.comp continuous_fst)).mul hs))).prodMk continuous_const
  map_zero_left':=fun t=>Subtype.ext (by
   obtain ⟨a,ha,h⟩:=hpt t;have h3 : (src t).1 2=a:=congrArg (fun x : E4=>x 2) h
   change e4S.symm (((dst t).1.re,(dst t).1.im,(1-((0 : I):ℝ))*(src t).1 2),(-1/2:ℝ))=(src t).1
   rw [h3,Set.Icc.coe_zero,sub_zero,one_mul];exact h.symm)
  map_one_left':=fun t=>Subtype.ext (by
   change e4S.symm (((dst t).1.re,(dst t).1.im,(1-((1 : I):ℝ))*(src t).1 2),(-1/2:ℝ))=e4S.symm (((dst t).1.re,(dst t).1.im,0),(-1/2:ℝ))
   rw [Set.Icc.coe_one,sub_self,zero_mul])
  source':=fun s=>Subtype.ext (by
   change e4S.symm (((dst 0).1.re,(dst 0).1.im,(1-(s:ℝ))*(src 0).1 2),(-1/2:ℝ))=b.1
   have h3 : b.1 2=0:=congrArg (fun x : E4=>x 2) hb
   rw [dst.source,src.source,h3,mul_zero];exact hb.symm)
  target':=fun s=>Subtype.ext (by
   change e4S.symm (((dst 1).1.re,(dst 1).1.im,(1-(s:ℝ))*(src 1).1 2),(-1/2:ℝ))=b.1
   have h3 : b.1 2=0:=congrArg (fun x : E4=>x 2) hb
   rw [dst.target,src.target,h3,mul_zero];exact hb.symm) }
set_option maxHeartbeats 4000000 in
lemma hlift_M0' : Path.Homotopic
 (((zle T k hk).trans (((γ_uv' T k hk).map (jU' T k hk).continuous).map (retU' T k hk).continuous)).trans (zle T k hk).symm)
 ((((zw T k hk).trans (zz T k hk)).trans (zw T k hk).symm).map (zmg T k).continuous):=by
 refine (lift_hom' T k hk) _ (((zw T k hk).trans (zz T k hk)).trans (zw T k hk).symm) rfl fun t => ?_
 exact tr3 (fun (x : (Msub T k)) (y : (dH n (Rrad n-1) (3/4))) => ∃ a : ℝ,|a| <= 1 ∧ x.1=e4S.symm ((y.1.re,y.1.im,a),-1/2)) (zle T k hk) (((γ_uv' T k hk).map (jU' T k hk).continuous).map (retU' T k hk).continuous) (zw T k hk) (zz T k hk) (hq_pt' T k hk) (hl_pt' T k hk) t
set_option maxHeartbeats 4000000 in
lemma h2D_hom' : Path.Homotopic (((zw T k hk).trans (zz T k hk)).trans (zw T k hk).symm)
 (wpD (zrf T k hk) (by norm_num) ((r (⟨k,hk⟩ : Fin m)).toWord)):=by
 let xTop : (dH n (Rrad n-1) (3/4)):=⟨(3/2:ℝ)*Complex.I,(zee T k hk) (3/2) (by norm_num)⟩;let xBot : (dH n (Rrad n-1) (3/4)):=⟨baseD,bDmD (zrf T k hk) (by norm_num)⟩;have hl_mid : (zz T k hk).extend (1/2)=xTop:=by
  apply Subtype.ext
  rw [Path.extend_apply (zz T k hk) (by constructor <;> norm_num : (1/2:ℝ) ∈ Icc (0:ℝ) 1)]
  change ((Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (-Real.cos (2*Real.pi*(1/2:ℝ)),Real.sin (2*Real.pi*(1/2:ℝ)))).1 : ℂ)+((Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (-Real.cos (2*Real.pi*(1/2:ℝ)),Real.sin (2*Real.pi*(1/2:ℝ)))).2.1 : ℂ)*Complex.I=((3/2:ℝ) : ℂ)*Complex.I
  rw [show 2*Real.pi*(1/2:ℝ)=Real.pi by ring,Real.cos_pi,neg_neg,Real.sin_pi,Fs_C ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (u1 n) 0,show (3/2-0/4:ℝ)=3/2 by norm_num]
 let l_up : Path xTop xTop:=((zz T k hk).truncateOfLE (by norm_num : (0:ℝ)<=1/2)).cast (Path.extend_zero (zz T k hk)).symm hl_mid.symm;let l_dn : Path xTop xTop:=((zz T k hk).truncateOfLE (by norm_num : (1/2:ℝ)<=1)).cast hl_mid.symm (Path.extend_one (zz T k hk)).symm
 have hl_split : Path.Homotopic (zz T k hk) (l_up.trans l_dn):=by
  exact trunc2 (zz T k hk) (by norm_num) (by norm_num) hl_mid.symm (Path.extend_zero (zz T k hk)).symm (Path.extend_one (zz T k hk)).symm
 have hl_dn_refl : Path.Homotopic l_dn (Path.refl xTop):=by
  let rect : Set ℂ:={ z : ℂ | |z.re| <= 1/16 /\ 5/4<=z.im /\ z.im<=2 };have hrect_conv : Convex ℝ rect:=by
   intro x hx y hy a b ha hb hab;simp only [rect,mem_setOf_eq,Complex.add_re,Complex.real_smul,Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.add_im,Complex.mul_im,add_zero] at hx hy ⊢
   refine ⟨?_,by nlinarith [hx.2.1,hy.2.1],by nlinarith [hx.2.2,hy.2.2]⟩
   calc |a*x.re+b*y.re| <= |a*x.re|+|b*y.re| := abs_add_le _ _
    _=a*|x.re|+b*|y.re| := by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    _<=a*(1/16)+b*(1/16):=by gcongr;exact hx.1;exact hy.1
    _=1/16:=by rw [← add_mul,hab,one_mul]
  have hrect_X : ∀ z ∈ rect,z ∈ (dH n (Rrad n-1) (3/4)):=fun z hz=>by
   refine ⟨?_,fun i => ?_⟩
   · have hsplit : z=(z.re : ℂ)+(z.im : ℂ)*Complex.I:=(Complex.re_add_im z).symm
     calc ‖z‖ <= ‖(z.re : ℂ)‖ + ‖(z.im : ℂ)*Complex.I‖ := (congrArg norm hsplit).le.trans (norm_add_le _ _)
      _<=1/16+2:=by
       simp only [Complex.norm_real,Real.norm_eq_abs,Complex.norm_mul,Complex.norm_I,mul_one,abs_of_nonneg (show 0<=z.im by linarith [hz.2.1])];linarith [hz.1,hz.2.2]
      _<=Rrad n-1:=by unfold Rrad;linarith [Nat.cast_nonneg (α:=ℝ) n]
   · have him : (z-2*(i : ℂ)).im=z.im:=by simp
     calc (3/4:ℝ)<=5/4:=by norm_num
      _<=z.im:=hz.2.1
      _ <= |z.im| := le_abs_self _
      _ = |(z-2*(i : ℂ)).im| := by rw [him]
      _<=‖z-2*(i : ℂ)‖ := Complex.abs_im_le_norm _
  have hldn_rect : ∀ t : I,(l_dn t).1 ∈ rect:=fun t=>by
   have hm1 : 1/2<=min (max (t:ℝ) (1/2)) 1:=le_min (le_max_right _ _) (by norm_num);have hm2 : min (max (t:ℝ) (1/2)) 1<=1:=min_le_right _ _;have hm01 : min (max (t:ℝ) (1/2)) 1 ∈ Icc (0:ℝ) 1:=⟨by linarith,hm2⟩
   let θ:=min (max (t:ℝ) (1/2)) 1;let u := -Real.cos (2*Real.pi*θ);let w:=Real.sin (2*Real.pi*θ)
   have e : (l_dn t).1=((Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (u,w)).1 : ℂ)+((Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (u,w)).2.1 : ℂ)*Complex.I:=congrArg Subtype.val (Path.extend_apply (zz T k hk) hm01)
   rw [e];have hw_le0 : w<=0:=by
    have h1 : Real.pi<=2*Real.pi*θ:=by nlinarith [Real.pi_pos]
    have h2 : 2*Real.pi*θ<=2*Real.pi:=by nlinarith [Real.pi_pos]
    have h3:=Real.sin_nonneg_of_nonneg_of_le_pi (x:=2*Real.pi*θ-Real.pi) (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at h3;exact neg_nonneg.mp h3
   by_cases hu : uMax n <= |u|
   · have hw_ge : -1<=w:=Real.neg_one_le_sin _
     rw [Fs_C ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) hu w];exact ⟨by rw [reI];norm_num,by rw [imI];linarith,by rw [imI];linarith⟩
   · have hu_lt : |u| < uMax n:=not_le.mp hu
     have hu2 : u^2<=(uMax n)^2:=by rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hu_lt.le 2
     have h1mw : |(1 - |w|)| <= 1/(100*((n:ℝ)+1)^2):=by
      have h1 : 1-w^2=u^2:=by change 1-Real.sin (2*Real.pi*θ)^2=(-Real.cos (2*Real.pi*θ))^2;rw [neg_sq];linarith [Real.cos_sq_add_sin_sq (2*Real.pi*θ)]
      have h2 : |1-w^2| <= 1/(100*((n:ℝ)+1)^2):=by
       rw [h1,abs_of_nonneg (sq_nonneg u)];unfold uMax at hu2;linarith [show (1/(10*((n:ℝ)+1)))^2=1/(100*((n:ℝ)+1)^2) by rw [div_pow,mul_pow];norm_num]
      have hw_pos : 0 < 1+|w| := by linarith [abs_nonneg w]
      have hfac : |(1 - |w|)| * (1+|w|) = |1-w^2| := by rw [← abs_of_pos hw_pos,<- abs_mul];congr 1;rw [← sq_abs w];ring
      exact (le_mul_of_one_le_right (abs_nonneg _) (by linarith [abs_nonneg w])).trans (hfac ▸ h2)
     have hVbd:=zqd ((r (⟨k,hk⟩ : Fin m)).toWord) u;have hVx : |(VV ((r (⟨k,hk⟩ : Fin m)).toWord) u).1| <= 2*((n:ℝ)+1) :=
      (norm_fst_le (VV ((r (⟨k,hk⟩ : Fin m)).toWord) u)).trans hVbd
     have hVy : |(VV ((r (⟨k,hk⟩ : Fin m)).toWord) u).2| <= 2*((n:ℝ)+1) :=
      (norm_snd_le (VV ((r (⟨k,hk⟩ : Fin m)).toWord) u)).trans hVbd
     have h1n : (1:ℝ)<=(n:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
     have hdiff_v : |w+1| * (2*((n:ℝ)+1))<=1/50:=by
      have hwm : |w+1| = |(1 - |w|)| := by rw [abs_of_nonpos hw_le0,show w+1=1 - -w by ring]
      calc |w+1| * (2*((n:ℝ)+1)) = |(1 - |w|)| * (2*((n:ℝ)+1)):=by rw [hwm]
       _<=(1/(100*((n:ℝ)+1)^2))*(2*((n:ℝ)+1)):=mul_le_mul_of_nonneg_right h1mw (by positivity)
       _=1/(50*((n:ℝ)+1)):=by rw [div_mul_eq_mul_div,div_eq_div_iff (by positivity) (by positivity)];ring
       _<=1/50:=div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
     have hbeta_re : zi.re=(MC ((r (⟨k,hk⟩ : Fin m)).toWord) u).1-(VV ((r (⟨k,hk⟩ : Fin m)).toWord) u).1:=by simpa using (congrArg Complex.re (zfb ((r (⟨k,hk⟩ : Fin m)).toWord) u)).symm
     have hbeta_im : zi.im=(MC ((r (⟨k,hk⟩ : Fin m)).toWord) u).2-(VV ((r (⟨k,hk⟩ : Fin m)).toWord) u).2:=by simpa using (congrArg Complex.im (zfb ((r (⟨k,hk⟩ : Fin m)).toWord) u)).symm
     have hre_le : |(Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (u,w)).1-0| <= 1/50:=by
      have h0b : zi.re=0:=by simp [zi]
      have heq : (Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (u,w)).1=(w+1)*(VV ((r (⟨k,hk⟩ : Fin m)).toWord) u).1:=by simp only [Fs];linarith
      rw [sub_zero,heq,abs_mul];exact (mul_le_mul_of_nonneg_left hVx (abs_nonneg _)).trans hdiff_v
     have him_le : |(Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (u,w)).2.1-7/4| <= 1/50:=by
      have h74 : zi.im=7/4:=by simp [zi]
      have heq : (Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (u,w)).2.1-7/4=(w+1)*(VV ((r (⟨k,hk⟩ : Fin m)).toWord) u).2:=by simp only [Fs];linarith
      rw [heq,abs_mul];exact (mul_le_mul_of_nonneg_left hVy (abs_nonneg _)).trans hdiff_v
     rw [sub_zero] at hre_le;have him_a:=abs_le.mp him_le
     exact ⟨by rw [reC];exact hre_le.trans (by norm_num),by rw [imC];linarith,by rw [imC];linarith⟩
  exact hconvIn hrect_conv hrect_X l_dn (Path.refl xTop) hldn_rect fun _=>⟨by change |(((3/2:ℝ) : ℂ)*Complex.I).re| <= _;rw [reI];norm_num,by change _<=(((3/2:ℝ) : ℂ)*Complex.I).im;rw [imI];norm_num,by change (((3/2:ℝ) : ℂ)*Complex.I).im<=_;rw [imI];norm_num⟩
 let wordCos : Path xBot xBot :=
  { toFun:=fun t=>⟨zy ((r (⟨k,hk⟩ : Fin m)).toWord) (-Real.cos (Real.pi*(t:ℝ))),by
     have hb:=(zhc ((r (⟨k,hk⟩ : Fin m)).toWord) (-Real.cos (Real.pi*(t:ℝ)))).1;exact ⟨hb.1.trans (by unfold Rrad;linarith),fun i=>(by norm_num : (3/4:ℝ)<=4/5).trans (hb.2 i)⟩⟩
    continuous_toFun:=by
     refine Continuous.subtype_mk ?_ _
     exact (zuc ((r (⟨k,hk⟩ : Fin m)).toWord)).continuous.comp (by fun_prop)
    source':=Subtype.ext (by
     simp only [Set.Icc.coe_zero,mul_zero,Real.cos_zero];exact zn ((r (⟨k,hk⟩ : Fin m)).toWord) (by rw [abs_neg,abs_one];exact (zpf n).trans (by norm_num)))
    target':=Subtype.ext (by
     simp only [Set.Icc.coe_one,mul_one,Real.cos_pi];exact zn ((r (⟨k,hk⟩ : Fin m)).toWord) (by rw [abs_neg,abs_neg,abs_one];exact (zpf n).trans (by norm_num))) }
 let Hcos : C(I × I,(dH n (Rrad n-1) (3/4))) :=
  ⟨fun st =>
   let s : ℝ:=st.1;let t : ℝ:=st.2;let u := -Real.cos (Real.pi*t);let w:=Real.sin (Real.pi*t);let z:=((Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (u,w)).1 : ℂ)+((Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (u,w)).2.1 : ℂ)*Complex.I
   ⟨(1-s) • z+s • zy ((r (⟨k,hk⟩ : Fin m)).toWord) u,((zhg T k hk) u w (by simp [u,w,Real.cos_sq_add_sin_sq])).2 (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos,st.2.2.1]) (by nlinarith [Real.pi_pos,st.2.2.2])) st.1⟩,by
   refine Continuous.subtype_mk ?_ _
   have hu : Continuous (fun st : I × I => -Real.cos (Real.pi*(st.2:ℝ))):=by fun_prop
   have hw : Continuous (fun st : I × I=>Real.sin (Real.pi*(st.2:ℝ))):=by fun_prop
   have hF:=(zrd ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m)).continuous.comp (hu.prodMk hw);have hz : Continuous (fun st : I × I=>(((Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) _).1 : ℂ)+((Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) _).2.1 : ℂ)*Complex.I)) :=
    (Complex.continuous_ofReal.comp (continuous_fst.comp hF)).add
     ((Complex.continuous_ofReal.comp ((continuous_fst.comp continuous_snd).comp hF)).mul continuous_const)
   have ha:=(zuc ((r (⟨k,hk⟩ : Fin m)).toWord)).continuous.comp hu;have hs : Continuous (fun st : I × I=>1-(st.1:ℝ)) :=
    continuous_const.sub (continuous_subtype_val.comp continuous_fst)
   exact (hs.smul hz).add ((continuous_subtype_val.comp continuous_fst).smul ha)⟩
 have hsq_cos : Path.Homotopic (l_up.trans (zw T k hk).symm) ((zw T k hk).symm.trans wordCos):=by
  have hal : ∀ s : ℝ,(1-s) • (((3/2-0/4:ℝ) : ℂ)*Complex.I)+s • baseD=((5/4+(1-s)/4:ℝ) : ℂ)*Complex.I:=fun s=>by
   simp only [baseD,Complex.real_smul];push_cast;ring
  have h0 : ∀ s : I,Hcos (s,0)=(zw T k hk).symm s:=fun s=>by
   apply Subtype.ext
   change (1-(s:ℝ)) • (((Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (-Real.cos (Real.pi*((0 : I):ℝ)),Real.sin (Real.pi*((0 : I):ℝ)))).1 : ℂ)+((Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (-Real.cos (Real.pi*((0 : I):ℝ)),Real.sin (Real.pi*((0 : I):ℝ)))).2.1 : ℂ)*Complex.I)+(s:ℝ) • zy ((r (⟨k,hk⟩ : Fin m)).toWord) (-Real.cos (Real.pi*((0 : I):ℝ)))=((5/4+(1-(s:ℝ))/4:ℝ) : ℂ)*Complex.I
   rw [Set.Icc.coe_zero,mul_zero,Real.cos_zero,Real.sin_zero,Fs_C ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (u1' n) 0,zn ((r (⟨k,hk⟩ : Fin m)).toWord) (u1' n)];exact hal s
  have h1 : ∀ s : I,Hcos (s,1)=(zw T k hk).symm s:=fun s=>by
   apply Subtype.ext
   change (1-(s:ℝ)) • (((Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (-Real.cos (Real.pi*((1 : I):ℝ)),Real.sin (Real.pi*((1 : I):ℝ)))).1 : ℂ)+((Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (-Real.cos (Real.pi*((1 : I):ℝ)),Real.sin (Real.pi*((1 : I):ℝ)))).2.1 : ℂ)*Complex.I)+(s:ℝ) • zy ((r (⟨k,hk⟩ : Fin m)).toWord) (-Real.cos (Real.pi*((1 : I):ℝ)))=((5/4+(1-(s:ℝ))/4:ℝ) : ℂ)*Complex.I
   rw [Set.Icc.coe_one,mul_one,Real.cos_pi,neg_neg,Real.sin_pi,Fs_C ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (u1 n) 0,zn ((r (⟨k,hk⟩ : Fin m)).toWord) (u1 n)];exact hal s
  have ha : Hcos (0,0)=xTop:=(h0 0).trans (zw T k hk).symm.source
  have ha' : Hcos (0,1)=xTop:=(h1 0).trans (zw T k hk).symm.source
  have hb : Hcos (1,0)=xBot:=(h0 1).trans (zw T k hk).symm.target
  have hb' : Hcos (1,1)=xBot:=(h1 1).trans (zw T k hk).symm.target
  have hfree:=zgd Hcos (zw T k hk).symm (zw T k hk).symm h0 h1 ha ha' hb hb';let l_up_half : Path xTop xTop :=
   { toFun:=fun t=>Hcos (0,t)
     continuous_toFun:=Hcos.continuous.comp (continuous_const.prodMk continuous_id)
     source':=ha
     target':=ha' }
  have hl_up_param : Path.Homotopic l_up l_up_half:=by
   refine HS.toH {
    toFun:=fun st =>
     let θ : I:=⟨(1-(st.1:ℝ))*min (max (st.2:ℝ) 0) (1/2)+(st.1:ℝ)*((st.2:ℝ)/2),by
      have hm1 : 0<=min (max (st.2:ℝ) 0) (1/2):=le_min (le_max_right _ _) (by norm_num);have hm2 : min (max (st.2:ℝ) 0) (1/2)<=1/2:=min_le_right _ _;have hs0:=st.1.2.1;have hs1:=st.1.2.2;have ht0:=st.2.2.1;have ht1:=st.2.2.2
      constructor <;> nlinarith⟩
     (zz T k hk) θ
    continuous_toFun:=by
     refine (zz T k hk).continuous.comp (Continuous.subtype_mk ?_ _)
     fun_prop
    map_zero_left':=fun t=>by
     have hm1 : 0<=min (max (t:ℝ) 0) (1/2):=le_min (le_max_right _ _) (by norm_num)
     have hm2 : min (max (t:ℝ) 0) (1/2)<=1/2:=min_le_right _ _
     have hm : min (max (t:ℝ) 0) (1/2) ∈ Icc (0:ℝ) 1:=⟨hm1,hm2.trans (by norm_num)⟩
     change _=(zz T k hk).extend (min (max (t:ℝ) 0) (1/2));rw [Path.extend_apply (zz T k hk) hm]
     refine congrArg (fun x=>(zz T k hk) x) (Subtype.ext ?_)
     show (1-((0 : I):ℝ))*min (max (t:ℝ) 0) (1/2)+((0 : I):ℝ)*((t:ℝ)/2)=min (max (t:ℝ) 0) (1/2)
     rw [Set.Icc.coe_zero];ring
    map_one_left':=fun t=>Subtype.ext (by
     have e : 2*Real.pi*((1-((1 : I):ℝ))*min (max (t:ℝ) 0) (1/2)+((1 : I):ℝ)*((t:ℝ)/2))=Real.pi*(t:ℝ):=by rw [Set.Icc.coe_one];ring
     have g : ∀ x y : ℝ,x=y → ((Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (-Real.cos x,Real.sin x)).1 : ℂ)+((Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (-Real.cos x,Real.sin x)).2.1 : ℂ)*Complex.I=(1-((0 : I):ℝ)) • (((Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (-Real.cos y,Real.sin y)).1 : ℂ)+((Fs ((r (⟨k,hk⟩ : Fin m)).toWord) (⟨k,hk⟩ : Fin m) (-Real.cos y,Real.sin y)).2.1 : ℂ)*Complex.I)+((0 : I):ℝ) • zy ((r (⟨k,hk⟩ : Fin m)).toWord) (-Real.cos y):=by
      rintro x _ rfl;rw [Set.Icc.coe_zero,sub_zero,one_smul,zero_smul,add_zero]
     exact g _ _ e)
    source':=fun s=>by
     have h0' : (1-(s:ℝ))*min (max ((0 : I):ℝ) 0) (1/2)+(s:ℝ)*(((0 : I):ℝ)/2)=((0 : I):ℝ):=by rw [Set.Icc.coe_zero];norm_num
     refine Eq.trans ?_ (zz T k hk).source
     exact congrArg (fun x=>(zz T k hk) x) (Subtype.ext h0')
    target':=fun s=>by
     have h12 : (1/2:ℝ) ∈ Icc (0:ℝ) 1:=by constructor <;> norm_num
     have h1' : (1-(s:ℝ))*min (max ((1 : I):ℝ) 0) (1/2)+(s:ℝ)*(((1 : I):ℝ)/2)=1/2:=by
      rw [Set.Icc.coe_one,max_eq_left zero_le_one,min_eq_right (by norm_num)];ring
     refine Eq.trans ?_ ((Path.extend_apply (zz T k hk) h12).symm.trans hl_mid)
     exact congrArg (fun x=>(zz T k hk) x) (Subtype.ext h1') }
  let p1 : Path xBot xBot :=
   { toFun:=fun t=>Hcos (1,t)
     continuous_toFun:=Hcos.continuous.comp (continuous_const.prodMk continuous_id)
     source':=hb
     target':=hb' }
  have hw1 : p1=wordCos:=Path.ext (funext fun t=>Subtype.ext (by
   change (1-((1 : I):ℝ)) • _+((1 : I):ℝ) • zy ((r (⟨k,hk⟩ : Fin m)).toWord) (-Real.cos (Real.pi*(t:ℝ)))=zy ((r (⟨k,hk⟩ : Fin m)).toWord) (-Real.cos (Real.pi*(t:ℝ)))
   rw [Set.Icc.coe_one,sub_self,zero_smul,one_smul,zero_add]))
  have hf2 : Path.Homotopic (l_up_half.trans (zw T k hk).symm) ((zw T k hk).symm.trans p1):=hfree
  rw [hw1] at hf2
  exact (Path.Homotopic.hcomp hl_up_param (Path.Homotopic.refl _)).trans hf2
 have hcos_word : Path.Homotopic wordCos (wpD (zrf T k hk) (by norm_num) ((r (⟨k,hk⟩ : Fin m)).toWord)):=by
  refine HS.toH {
   toFun:=fun st =>
    let s : ℝ:=st.1;let t : ℝ:=st.2;let u0 := -Real.cos (Real.pi*t)/(2*uMax n)+1/2;⟨wpR ((r (⟨k,hk⟩ : Fin m)).toWord) ((1-s)*u0+s*t),by
     have hb:=(zlc ((r (⟨k,hk⟩ : Fin m)).toWord) ((1-s)*u0+s*t)).1;exact ⟨hb.1.trans (by unfold Rrad;linarith),fun i=>(by norm_num : (3/4:ℝ)<=4/5).trans (hb.2 i)⟩⟩
   continuous_toFun:=by
    refine Continuous.subtype_mk ?_ _
    exact (znb ((r (⟨k,hk⟩ : Fin m)).toWord)).continuous.comp (by fun_prop)
   map_zero_left':=fun t=>Subtype.ext (by
    change wpR ((r (⟨k,hk⟩ : Fin m)).toWord) ((1-((0 : I):ℝ))*(-Real.cos (Real.pi*(t:ℝ))/(2*uMax n)+1/2)+((0 : I):ℝ)*(t:ℝ))=wpR ((r (⟨k,hk⟩ : Fin m)).toWord) (-Real.cos (Real.pi*(t:ℝ))/(2*uMax n)+1/2)
    rw [Set.Icc.coe_zero,sub_zero,one_mul,zero_mul,add_zero])
   map_one_left':=fun t=>Subtype.ext (by
    change wpR ((r (⟨k,hk⟩ : Fin m)).toWord) ((1-((1 : I):ℝ))*(-Real.cos (Real.pi*(t:ℝ))/(2*uMax n)+1/2)+((1 : I):ℝ)*(t:ℝ))=wpR ((r (⟨k,hk⟩ : Fin m)).toWord) (t:ℝ)
    rw [Set.Icc.coe_one,sub_self,zero_mul,one_mul,zero_add])
   source':=fun s=>Subtype.ext (by
    have h5 : 5<=1/(2*uMax n):=by rw [le_div_iff₀ (by linarith [zkg n])];linarith [zpf n]
    change wpR ((r (⟨k,hk⟩ : Fin m)).toWord) ((1-(s:ℝ))*(-Real.cos (Real.pi*((0 : I):ℝ))/(2*uMax n)+1/2)+(s:ℝ)*((0 : I):ℝ))=baseD
    simp only [Set.Icc.coe_zero,mul_zero,Real.cos_zero,add_zero]
    exact zcb ((r (⟨k,hk⟩ : Fin m)).toWord) ((mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr s.2.2) (by rw [neg_div];linarith)).trans (by norm_num)))
   target':=fun s=>Subtype.ext (by
    have h5 : 5<=1/(2*uMax n):=by rw [le_div_iff₀ (by linarith [zkg n])];linarith [zpf n]
    change wpR ((r (⟨k,hk⟩ : Fin m)).toWord) ((1-(s:ℝ))*(-Real.cos (Real.pi*((1 : I):ℝ))/(2*uMax n)+1/2)+(s:ℝ)*((1 : I):ℝ))=baseD
    simp only [Set.Icc.coe_one,mul_one,Real.cos_pi,neg_neg]
    exact zr ((r (⟨k,hk⟩ : Fin m)).toWord) (by nlinarith [mul_nonneg (sub_nonneg.mpr s.2.2) (by linarith : (0:ℝ)<=1/(2*uMax n)+1/2-1)])) }
 exact (h2_aux (zw T k hk) (zz T k hk) l_up l_dn wordCos hl_split hl_dn_refl hsq_cos).trans hcos_word
set_option maxHeartbeats 4000000 in
lemma zbg : PathConnectedSpace (Msub T k) → (∀ ψk : FundamentalGroup (Msub T k) ⟨pBase n,zm T k⟩ ≃*
 (FreeGroup (Fin n) ⧸ Subgroup.normalClosure { g : FreeGroup (Fin n) | ∃ j : Fin m,(j : ℕ) < k /\ g=r j }),
 (∀ L : List (Fin n × Bool),ψk ⟦wpM T k L⟧ = QuotientGroup.mk (FreeGroup.mk L)) →
 PathConnectedSpace (Msub T (k+1)) ∧
 ∃ ψ : FundamentalGroup (Msub T (k+1)) ⟨pBase n,zm T (k+1)⟩ ≃*
  (FreeGroup (Fin n) ⧸ Subgroup.normalClosure { g : FreeGroup (Fin n) | ∃ j : Fin m,(j : ℕ) < k+1 /\ g=r j }),
  ∀ L : List (Fin n × Bool),ψ ⟦wpM T (k+1) L⟧ = QuotientGroup.mk (FreeGroup.mk L)):=by
 intro hM0_pc ψk hψk;have hUk_pc:=hUk_pc' T k hk hM0_pc;have hM1_pc:=hM1_pc' T k hk hUk_pc
 let φ_Uk : FundamentalGroup (Uk' T k hk) (x_Uk' T k hk) ≃*
  (FreeGroup (Fin n) ⧸ Subgroup.normalClosure { g : FreeGroup (Fin n) | ∃ j : Fin m,(j : ℕ) < k /\ g=r j }) :=
  (zb (heqU' T k hk) (x_Uk' T k hk)).trans
   ((FundamentalGroup.fundamentalGroupMulEquivOfPath (zod T k hk).symm).trans ψk)
 have hφUk_on_incl : ∀ p : Path (x_M0' T k) (x_M0' T k),φ_Uk (FundamentalGroup.fundamentalGroupMulEquivOfPath (zbb T k hk) (FundamentalGroup.map (zj T k hk) (x_M0' T k) ⟦p⟧))=ψk ⟦p⟧ := by
  intro p;have hsq:=(hsqH' T k hk) p (zhf T k hk) (zhf T k hk) (fun _=>rfl) (fun _=>rfl)
  refine (congrArg (fun x=>φ_Uk x) (fgp (zbb T k hk) (p.map (zj T k hk).continuous))).trans ?_
  have e2:=fgp (zod T k hk).symm ((((zbb T k hk).symm.trans (p.map (zj T k hk).continuous)).trans (zbb T k hk)).map (retU' T k hk).continuous)
  rw [Path.symm_symm] at e2;refine (congrArg ψk e2).trans ?_
  have hmid : ((((zbb T k hk).symm.trans (p.map (zj T k hk).continuous)).trans (zbb T k hk)).map (retU' T k hk).continuous)=((((zbb T k hk).map (retU' T k hk).continuous).symm.trans (p.map ((retU' T k hk).comp (zj T k hk)).continuous)).trans ((zbb T k hk).map (retU' T k hk).continuous)):=by
   rw [Path.map_trans,Path.map_trans,Path.map_symm];rfl
  rw [hmid];exact congrArg ψk (Quotient.sound (conj_aux (zhf T k hk) ((zbb T k hk).map (retU' T k hk).continuous) (p.map ((retU' T k hk).comp (zj T k hk)).continuous) p hsq))
 have hφUk_on_γ : φ_Uk (FundamentalGroup.map (jU' T k hk) (xUV' T k hk) (γq' T k hk))=QuotientGroup.mk (r (⟨k,hk⟩ : Fin m)):=by
  have e2:=fgp (zod T k hk).symm (((γ_uv' T k hk).map (jU' T k hk).continuous).map (retU' T k hk).continuous)
  rw [Path.symm_symm] at e2;refine (congrArg ψk e2).trans ?_
  have hconj:=Path.Homotopic.hcomp (Path.Homotopic.hcomp (zig T k hk) (Path.Homotopic.refl (((γ_uv' T k hk).map (jU' T k hk).continuous).map (retU' T k hk).continuous)))
   (ztd (zig T k hk))
  have hall:=hconj.trans ((hlift_M0' T k hk).trans ((h2D_hom' T k hk).map (zmg T k)))
  have hlift_word : (wpD (zrf T k hk) (by norm_num) ((r (⟨k,hk⟩ : Fin m)).toWord)).map (zmg T k).continuous=wpM T k ((r (⟨k,hk⟩ : Fin m)).toWord):=by
   exact Path.ext (funext fun t=>rfl)
  rw [hlift_word] at hall
  exact (congrArg ψk (Quotient.sound hall)).trans ((hψk ((r (⟨k,hk⟩ : Fin m)).toWord)).trans (congrArg _ FreeGroup.mk_toWord))
 let N_k : Subgroup (FreeGroup (Fin n)) :=
  Subgroup.normalClosure { g : FreeGroup (Fin n) | ∃ j : Fin m,(j : ℕ) < k /\ g=r j }
 let N_k1 : Subgroup (FreeGroup (Fin n)) :=
  Subgroup.normalClosure { g : FreeGroup (Fin n) | ∃ j : Fin m,(j : ℕ) < k+1 /\ g=r j }
 have hN_le : N_k<=N_k1:=Subgroup.normalClosure_mono fun g hg=>hg.elim fun j hj=>⟨j,Nat.lt_succ_of_lt hj.1,hj.2⟩
 let fU : FundamentalGroup ↥((Uk' T k hk) ∩ (Vk' T k hk)) (xUV' T k hk) →* FundamentalGroup (Uk' T k hk) (x_Uk' T k hk):=FundamentalGroup.map (jU' T k hk) (xUV' T k hk)
 let N_vk : Subgroup (FundamentalGroup (Uk' T k hk) (x_Uk' T k hk)) :=
  Subgroup.normalClosure (Set.range fU)
 let e_vk : (FundamentalGroup (Uk' T k hk) (x_Uk' T k hk) ⧸ N_vk) ≃* FundamentalGroup (Msub T (k+1)) (xVK' T k hk):=vkQuot (hUk_open' T k hk) (hVk_open' T k hk) (zrg T k hk) (xVK' T k hk) (znf T k hk) (zng T k hk) hUk_pc (hVk_sc' T k hk) (hUV_pc' T k hk)
 have hN_vk_eq : N_vk=Subgroup.normalClosure {fU (γq' T k hk)}:=by
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) (Subgroup.normalClosure_mono ?_)
  · rintro _ ⟨g,rfl⟩
    obtain ⟨z,hz⟩:=Subgroup.mem_zpowers_iff.mp ((hγ_gen' T k hk) g)
    rw [← hz,map_zpow];exact Subgroup.zpow_mem _ (Subgroup.subset_normalClosure (Set.mem_singleton _)) z
  · intro g hg;rw [Set.mem_singleton_iff.mp hg];exact ⟨(γq' T k hk),rfl⟩
 have hN_map_eq : N_vk.map φ_Uk=N_k1.map (QuotientGroup.mk' N_k):=by
  have hL : N_vk.map (φ_Uk : FundamentalGroup (Uk' T k hk) (x_Uk' T k hk) →* (FreeGroup (Fin n) ⧸ N_k))=Subgroup.normalClosure {QuotientGroup.mk' N_k (r (⟨k,hk⟩ : Fin m))}:=by
   have hsur : Function.Surjective ⇑(φ_Uk : FundamentalGroup (Uk' T k hk) (x_Uk' T k hk) →* (FreeGroup (Fin n) ⧸ N_k)):=φ_Uk.surjective
   rw [hN_vk_eq];refine (Subgroup.map_normalClosure _ _ hsur).trans ?_
   rw [Set.image_singleton];exact congrArg (fun x=>Subgroup.normalClosure {x}) hφUk_on_γ
  refine hL.trans (Eq.trans ?_ (Subgroup.map_normalClosure _ _ (QuotientGroup.mk'_surjective N_k)).symm);refine le_antisymm (Subgroup.normalClosure_mono ?_) (Subgroup.normalClosure_le_normal ?_)
  · rintro _ hx;rw [Set.mem_singleton_iff.mp hx]
    exact ⟨r (⟨k,hk⟩ : Fin m),⟨(⟨k,hk⟩ : Fin m),Nat.lt_succ_self k,rfl⟩,rfl⟩
  · rintro _ ⟨g,⟨j,hj,rfl⟩,rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · have hin : r j ∈ N_k:=Subgroup.subset_normalClosure ⟨j,hlt,rfl⟩
      have h1 : (QuotientGroup.mk' N_k) (r j)=1:=(QuotientGroup.eq_one_iff _).mpr hin;rw [h1];exact Subgroup.one_mem _
    · have hj_eq : j=(⟨k,hk⟩ : Fin m):=Fin.ext heq
      subst hj_eq;exact Subgroup.subset_normalClosure (Set.mem_singleton _)
 let e_quot : (FundamentalGroup (Uk' T k hk) (x_Uk' T k hk) ⧸ N_vk) ≃* (FreeGroup (Fin n) ⧸ N_k1) :=
  (QuotientGroup.congr N_vk (N_k1.map (QuotientGroup.mk' N_k)) φ_Uk hN_map_eq).trans
   (QuotientGroup.quotientQuotientEquivQuotient N_k N_k1 hN_le)
 let base_M1 : Path ⟨pBase n,zm T (k+1)⟩ (xVK' T k hk) :=
  ((zbb T k hk).map (iU' T k hk).continuous).cast (Subtype.ext rfl) rfl
 let ψ1 : FundamentalGroup (Msub T (k+1)) ⟨pBase n,zm T (k+1)⟩ ≃* (FreeGroup (Fin n) ⧸ N_k1) :=
  ((FundamentalGroup.fundamentalGroupMulEquivOfPath base_M1).trans e_vk.symm).trans e_quot
 refine ⟨hM1_pc,ψ1,fun L' => ?_⟩
 have hword_map : wpM T (k+1) L'=((wpM T k L').map (zj T k hk).continuous).map (iU' T k hk).continuous:=by
  ext t;rfl
 have hiU_step : FundamentalGroup.fundamentalGroupMulEquivOfPath base_M1 ⟦wpM T (k+1) L'⟧ = FundamentalGroup.map (iU' T k hk) (x_Uk' T k hk)
  (FundamentalGroup.fundamentalGroupMulEquivOfPath (zbb T k hk) (FundamentalGroup.map (zj T k hk) (x_M0' T k) ⟦wpM T k L'⟧)):=by
  rw [hword_map];refine (fgp base_M1 _).trans (Eq.trans ?_ (congrArg (FundamentalGroup.map (iU' T k hk) (x_Uk' T k hk)) (fgp (zbb T k hk) ((wpM T k L').map (zj T k hk).continuous)).symm))
  exact congrArg (Quotient.mk _) (map3 (iU' T k hk).continuous (zbb T k hk).symm ((wpM T k L').map (zj T k hk).continuous) (zbb T k hk)).symm
 have hevk_step : e_vk.symm (FundamentalGroup.map (iU' T k hk) (x_Uk' T k hk) (FundamentalGroup.fundamentalGroupMulEquivOfPath (zbb T k hk) (FundamentalGroup.map (zj T k hk) (x_M0' T k) ⟦wpM T k L'⟧))) =
  QuotientGroup.mk' N_vk (FundamentalGroup.fundamentalGroupMulEquivOfPath (zbb T k hk) (FundamentalGroup.map (zj T k hk) (x_M0' T k) ⟦wpM T k L'⟧)):=by
  have h_fwd : e_vk (QuotientGroup.mk' N_vk (FundamentalGroup.fundamentalGroupMulEquivOfPath (zbb T k hk) (FundamentalGroup.map (zj T k hk) (x_M0' T k) ⟦wpM T k L'⟧)))=FundamentalGroup.map (iU' T k hk) (x_Uk' T k hk)
   (FundamentalGroup.fundamentalGroupMulEquivOfPath (zbb T k hk) (FundamentalGroup.map (zj T k hk) (x_M0' T k) ⟦wpM T k L'⟧)):=rfl
  rw [← h_fwd,e_vk.symm_apply_apply]
 change e_quot (e_vk.symm (FundamentalGroup.fundamentalGroupMulEquivOfPath base_M1 ⟦wpM T (k+1) L'⟧))=_
 rw [hiU_step,hevk_step]
 have hcongr_step : (QuotientGroup.congr N_vk (N_k1.map (QuotientGroup.mk' N_k)) φ_Uk hN_map_eq)
  (QuotientGroup.mk' N_vk (FundamentalGroup.fundamentalGroupMulEquivOfPath (zbb T k hk) (FundamentalGroup.map (zj T k hk) (x_M0' T k) ⟦wpM T k L'⟧))) =
  QuotientGroup.mk' (N_k1.map (QuotientGroup.mk' N_k))
   (φ_Uk (FundamentalGroup.fundamentalGroupMulEquivOfPath (zbb T k hk) (FundamentalGroup.map (zj T k hk) (x_M0' T k) ⟦wpM T k L'⟧))):=rfl
 refine (MulEquiv.trans_apply _ _ _).trans ((congrArg _ hcongr_step).trans ?_)
 exact congrArg (fun x=>QuotientGroup.quotientQuotientEquivQuotient N_k N_k1 hN_le (QuotientGroup.mk' (N_k1.map (QuotientGroup.mk' N_k)) x)) ((hφUk_on_incl (wpM T k L')).trans (hψk L'))
end Succ
set_option maxHeartbeats 4000000 in
lemma zhe {n m : ℕ} {r : Fin m -> FreeGroup (Fin n)} (T : ∀ j : Fin m,HT (r j).toWord j) : ∀ k : ℕ,k<=m → PathConnectedSpace (Msub T k) ∧ ∃ ψ : FundamentalGroup (Msub T k) ⟨pBase n,zm T k⟩ ≃*
 (FreeGroup (Fin n) ⧸ Subgroup.normalClosure { g : FreeGroup (Fin n) | ∃ j : Fin m,(j : ℕ) < k /\ g=r j }),
 ∀ L : List (Fin n × Bool),ψ ⟦wpM T k L⟧ = QuotientGroup.mk (FreeGroup.mk L):=by
 intro k hk;induction k with
 | zero =>
  obtain ⟨hpc,φ,hφ⟩:=zuf T;have hbot : Subgroup.normalClosure { g : FreeGroup (Fin n) | ∃ j : Fin m,(j : ℕ) < 0 /\ g=r j } = ⊥ := by
   have : { g : FreeGroup (Fin n) | ∃ j : Fin m,(j : ℕ) < 0 /\ g=r j } = ∅ := by ext g;simp
   rw [this,Subgroup.normalClosure_empty]
  let e_bot : FreeGroup (Fin n) ≃*
   (FreeGroup (Fin n) ⧸ Subgroup.normalClosure { g : FreeGroup (Fin n) | ∃ j : Fin m,(j : ℕ) < 0 /\ g=r j }) :=
   (QuotientGroup.quotientBot.symm).trans
    (QuotientGroup.congr ⊥ _ (MulEquiv.refl _) (by simp [hbot]))
  refine ⟨hpc,φ.trans e_bot,fun L => ?_⟩
  change e_bot (φ ⟦wpM T 0 L⟧)=_;rw [hφ L];rfl
 | succ k ih =>
  obtain ⟨hpc,ψk,hψk⟩:=ih (Nat.le_of_succ_le hk);exact zbg T k hk hpc ψk hψk
end FundamentalGroupCalc
end OMA.P_mo_427362
open OMA.S_mo_427362 OMA.P_mo_427362
theorem OMA.solution : type_of% @OMA.S_mo_427362.main:=by
 intro G _ hG;obtain ⟨n,s,hs_fin,⟨eG⟩⟩:=Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G:=G);let F : Finset (FreeGroup (Fin n)):=hs_fin.toFinset;let m:=Fintype.card F;let eF:=(Fintype.equivFin F).symm
 let r : Fin m -> FreeGroup (Fin n):=fun j=>(eF j).1;have hr_range : Set.range r=s:=by
  ext g
  simp only [Set.mem_range,r,F,Set.Finite.mem_toFinset];constructor
  · rintro ⟨j,rfl⟩;exact hs_fin.mem_toFinset.mp (eF j).2
  · intro hg;exact ⟨eF.symm ⟨g,hs_fin.mem_toFinset.mpr hg⟩,congrArg Subtype.val (eF.apply_symm_apply _)⟩
 let T : ∀ j : Fin m,HT (r j).toWord j :=
  fun j=>Classical.choice (zdf (r j).toWord j)
 let M:=Mset T;obtain ⟨hM_pc,ψ,_⟩:=zhe T m le_rfl;have hM_eq:=Msub_eq_Mset T;haveI : PathConnectedSpace M:=by change PathConnectedSpace (Mset T);rw [← hM_eq];exact hM_pc
 have hx_M : pBase n ∈ M:=(by change pBase n ∈ Mset T;rw [← hM_eq];exact zm T m);have hN_eq : Subgroup.normalClosure { g : FreeGroup (Fin n) | ∃ j : Fin m,(j : ℕ) < m /\ g=r j } = Subgroup.normalClosure s:=by
  congr 1;rw [← hr_range];ext g;exact ⟨fun ⟨j,hj⟩=>⟨j,hj.2.symm⟩,fun ⟨j,hj⟩=>⟨j,j.isLt,hj.symm⟩⟩
 let e_pres : (FreeGroup (Fin n) ⧸ Subgroup.normalClosure { g : FreeGroup (Fin n) | ∃ j : Fin m,(j : ℕ) < m /\ g=r j }) ≃*
  PresentedGroup s :=
  QuotientGroup.congr _ _ (MulEquiv.refl _) (by simpa [Subgroup.map_id] using hN_eq)
 let e_eq : Homeomorph (Msub T m) M:=Homeomorph.setCongr hM_eq;let x₀ : M:=⟨pBase n,hx_M⟩;let e_pi : FundamentalGroup (Msub T m) ⟨pBase n,zm T m⟩ ≃* FundamentalGroup M x₀ :=
  zb e_eq.toHomotopyEquiv ⟨pBase n,zm T m⟩
 refine ⟨M,x₀,zcg T,isPathConnected_iff_pathConnectedSpace.mpr inferInstance,adapter (zkc T),⟨((e_pi.symm.trans ψ).trans e_pres).trans eG.symm⟩⟩
