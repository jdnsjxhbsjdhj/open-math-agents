import OMAStatements.S_mo_447148
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.IntermediateValue

open OMA.S_mo_447148 Set

namespace CircleSweep

noncomputable section

/-- A left inverse defined only on an open patch suffices if its
fiber over c is closed in the whole target. -/
lemma local_test {X M : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace M]
    (s : Circle × X → M) (hs : Continuous s) (U : Set M) (ho : IsOpen U)
    (r : U → Circle × X) (hr : Continuous r) (c : Circle × X) (hc : s c ∈ U)
    (hleft : ∀ x (hx : s x ∈ U), r ⟨s x,hx⟩ = x)
    (hZ : IsClosed ((Subtype.val : U → M) '' (r ⁻¹' {c}))) : Detected s := by
  intro H P cross external orient D _ a ev ha hev hact
  let F := cross Circle
  let trace := P.push univ univ ev ∘ cross D
  have natural : trace ∘ H.push univ univ a = P.push univ univ s ∘ F := by
    have hc : Continuous (Prod.map a (id : X → X)) :=
      (ha.comp continuous_fst).prodMk continuous_snd
    have hsweep : ev ∘ Prod.map a (id : X → X) = s := funext fun x => hact x.1 x.2
    have hcomp := P.compose (S := univ) (T := univ) (R := univ) hc hev
      (subset_univ _) (subset_univ _)
    unfold trace F
    rw [Function.comp_assoc, external Circle D a ha, ← Function.comp_assoc, hcomp, hsweep]
  let V := s ⁻¹' U
  let Z := (Subtype.val : U → M) '' (r ⁻¹' {c})
  let i : V → Circle × X := Subtype.val
  let j : U → M := Subtype.val
  let t : V → U := fun x => ⟨s x.val, x.property⟩
  have hi : Continuous i := continuous_subtype_val
  have hj : Continuous j := continuous_subtype_val
  have ht : Continuous t := (hs.comp hi).subtype_mk _
  have hrZ : r ⁻¹' {c} ⊆ j ⁻¹' Z := fun x hx => ⟨x, hx, rfl⟩
  have hsZ : s ⁻¹' Z ⊆ ({c} : Set (Circle × X)) := by
    rintro x ⟨⟨y,hy⟩,hw,eq⟩
    change y = s x at eq
    subst y
    change r ⟨s x,hy⟩ = c at hw
    exact (hleft x hy).symm.trans hw
  have htZ : t ⁻¹' (j ⁻¹' Z) ⊆ i ⁻¹' {c} := fun x hx => hsZ hx
  have hiV : Function.Bijective (P.push (i ⁻¹' {c}) {c} i) :=
    P.excise {c} V isClosed_singleton (ho.preimage hs) (singleton_subset_iff.mpr hc)
  have hjU : Function.Bijective (P.push (j ⁻¹' Z) Z j) :=
    P.excise Z U hZ ho (by rintro y ⟨z,_,rfl⟩; exact z.property)
  have htinj : Function.Injective (P.push (i ⁻¹' {c}) (j ⁻¹' Z) t) := by
    have hl : r ∘ t = i := funext fun x => hleft x.val x.property
    have h := P.compose ht hr htZ hrZ
    rw [hl] at h
    intro x y hxy
    apply hiV.1
    rw [← h, Function.comp_apply, Function.comp_apply, hxy]
  have hsij : Function.Injective (P.push {c} Z s) := by
    have H : P.push {c} Z s ∘ P.push (i ⁻¹' {c}) {c} i =
        P.push (j ⁻¹' Z) Z j ∘ P.push (i ⁻¹' {c}) (j ⁻¹' Z) t := by
      rw [P.compose hi hs (Subset.refl _) hsZ, P.compose ht hj htZ (Subset.refl _)]
      rfl
    intro x y hxy
    obtain ⟨x, rfl⟩ := hiV.2 x
    obtain ⟨y, rfl⟩ := hiV.2 y
    congr 1
    apply htinj
    apply hjU.1
    exact (congrFun H x).symm.trans (hxy.trans (congrFun H y))
  have hl : P.push univ Z id ∘ P.push univ univ s =
      P.push {c} Z s ∘ P.push univ {c} id := by
    rw [P.compose hs continuous_id (subset_univ _) (subset_univ _),
      P.compose continuous_id hs (subset_univ _) hsZ]
    rfl
  intro m n hmn
  have he : P.push univ univ s (F m) = P.push univ univ s (F n) :=
    (congrFun natural m).symm.trans ((congrArg trace hmn).trans (congrFun natural n))
  apply orient c
  apply hsij
  exact (congrFun hl (F m)).symm.trans ((congrArg (P.push univ Z id) he).trans (congrFun hl (F n)))


variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (h : Height X) (k : Height Y)

lemma circle_cont : Continuous ((↑) : Circle → ℂ) := continuous_subtype_val

def phase (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)]
    exact div_self (norm_ne_zero_iff.mpr hz)⟩

lemma phase_recover (z : ℂ) (hz : z ≠ 0) :
    (phase z hz : ℂ) * (‖z‖ : ℂ) = z :=
  div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))

def domain : Set (X × Y) := {p | h.f p.1 ≤ 1 - k.f p.2}

lemma all_low (y : Y) : (h.lo, y) ∈ domain h k := by
  change h.f h.lo ≤ 1 - k.f y
  linarith [h.low, k.bound y]

lemma domain_connected [ConnectedSpace Y]
    (sub : ∀ t : ℝ, IsPreconnected {x | h.f x ≤ t}) : IsConnected (domain h k) := by
  let B : Set (X × Y) := {h.lo} ×ˢ univ
  have hb : IsPreconnected B := isPreconnected_singleton.prod isPreconnected_univ
  refine ⟨⟨(h.lo,k.lo), all_low h k _⟩, isPreconnected_of_forall (h.lo,k.lo) ?_⟩
  rintro ⟨x,y⟩ hxy
  let L : Set (X × Y) := {a | h.f a ≤ 1 - k.f y} ×ˢ {y}
  have hl : IsPreconnected L := (sub _).prod isPreconnected_singleton
  refine ⟨B ∪ L, ?_, Or.inl ⟨rfl, mem_univ _⟩, Or.inr ⟨hxy, rfl⟩,
    hb.union (h.lo,y) ⟨rfl, mem_univ _⟩ ⟨all_low h k y, rfl⟩ hl⟩
  rintro ⟨u,v⟩ (hu | hv)
  · have hu' : u = h.lo := hu.1
    subst u
    exact all_low h k _
  · have hv' : v = y := hv.2
    subst v
    exact hv.1

def param (p : (X × Y) × Circle) : (X × Y) × ℂ :=
  (p.1, (p.2 : ℂ) * Real.sqrt (1 - h.f p.1.1 - k.f p.1.2))

lemma param_cont : Continuous (param h k) := by
  have hh := h.cont.comp (continuous_fst.comp (continuous_fst (Y := Circle) (X := X × Y)))
  have hk := k.cont.comp (continuous_snd.comp (continuous_fst (Y := Circle) (X := X × Y)))
  exact continuous_fst.prodMk ((circle_cont.comp continuous_snd).mul
    (Complex.continuous_ofReal.comp ((continuous_const.sub hh).sub hk).sqrt))

lemma image_param : param h k '' (domain h k ×ˢ univ) = Level h k := by
  ext p
  constructor
  · rintro ⟨⟨⟨x,y⟩,u⟩, ⟨hp,_⟩, rfl⟩
    change h.f x ≤ 1 - k.f y at hp
    change ‖(u : ℂ) * (Real.sqrt (1 - h.f x - k.f y) : ℂ)‖ ^ 2 = 1 - h.f x - k.f y
    rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by linarith)]
  · rcases p with ⟨⟨x,y⟩,z⟩
    intro hp
    change ‖z‖ ^ 2 = 1 - h.f x - k.f y at hp
    have hm : (x,y) ∈ domain h k := by
      change h.f x ≤ 1 - k.f y
      linarith [sq_nonneg ‖z‖]
    have hu : ∃ u : Circle, (u : ℂ) * (‖z‖ : ℂ) = z := by
      by_cases hz : z = 0
      · exact ⟨1, by simp [hz]⟩
      · exact ⟨phase z hz, phase_recover _ _⟩
    obtain ⟨u, hu⟩ := hu
    refine ⟨((x,y),u), ⟨hm, mem_univ _⟩, ?_⟩
    simp only [param, ← hp, Real.sqrt_sq (norm_nonneg z), hu]

lemma compact_level [CompactSpace X] [CompactSpace Y] : IsCompact (Level h k) := by
  have hc : IsClosed (domain h k) := isClosed_le (h.cont.comp continuous_fst)
    (continuous_const.sub (k.cont.comp continuous_snd))
  rw [← image_param]
  exact (hc.isCompact.prod isCompact_univ).image (param_cont h k)

lemma connected_level [ConnectedSpace Y]
    (sub : ∀ t : ℝ, IsPreconnected {x | h.f x ≤ t}) : IsConnected (Level h k) := by
  rw [← image_param]
  exact ((domain_connected h k sub).prod isConnected_univ).image _ (param_cont h k).continuousOn

lemma regular (p : (X × Y) × ℂ) (hp : p ∈ Level h k) :
    p.2 ≠ 0 ∨ p.1.1 ∉ h.critical ∨ p.1.2 ∉ k.critical := by
  by_contra! hn
  change ‖p.2‖ ^ 2 = 1 - h.f p.1.1 - k.f p.1.2 at hp
  rw [hn.1, norm_zero] at hp
  rcases h.values _ hn.2.1 with hx | hx <;> rcases k.values _ hn.2.2 with hy | hy <;>
    linarith

lemma fixed [ConnectedSpace X] : ∃ p ∈ Level h k, ∀ u, Rotate u p = p := by
  obtain ⟨x,hx⟩ := intermediate_value_univ h.lo h.hi h.cont
    (show (0:ℝ) ∈ Icc (h.f h.lo) (h.f h.hi) by simp [h.low,h.high])
  refine ⟨((x,k.hi),0), ?_, fun u => ?_⟩
  · simp [Level, hx, k.high]
  · simp [Rotate]


def action (u : Circle) (p : Level h k) : Level h k :=
  ⟨Rotate u p.val, by
    change ‖(u : ℂ) * p.val.2‖ ^ 2 = 1 - h.f p.val.1.1 - k.f p.val.1.2
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact p.property⟩

lemma action_one (p : Level h k) : action h k 1 p = p := by
  apply Subtype.ext
  simp [action, Rotate]

lemma action_mul (u v : Circle) (p : Level h k) :
    action h k (u*v) p = action h k u (action h k v p) := by
  apply Subtype.ext
  simp [action, Rotate, mul_assoc]

lemma action_cont : Continuous (fun z : Circle × Level h k => action h k z.1 z.2) := by
  have hv : Continuous (fun z : Circle × Level h k => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact (hv.fst.prodMk ((circle_cont.comp continuous_fst).mul hv.snd)).subtype_mk _

lemma section_pos (x : X) : 0 < 1 - h.f x - k.f k.lo := by
  linarith [k.low, h.bound x]

def base (x : X) : Level h k :=
  ⟨SectionAt h k x, by
    change ‖(Real.sqrt (1 - h.f x - k.f k.lo) : ℂ)‖ ^ 2 = 1 - h.f x - k.f k.lo
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (section_pos h k x).le]⟩

lemma base_cont : Continuous (base h k) := by
  have hc : Continuous (fun x => 1 - h.f x - k.f k.lo) :=
    (continuous_const.sub h.cont).sub continuous_const
  exact ((continuous_id.prodMk continuous_const).prodMk
    (Complex.continuous_ofReal.comp hc.sqrt)).subtype_mk _

def sweep (x : Circle × X) : Level h k := action h k x.1 (base h k x.2)

lemma sweep_cont : Continuous (sweep h k) :=
  (action_cont h k).comp (continuous_fst.prodMk ((base_cont h k).comp continuous_snd))

def cap : Set (Level h k) := {p | h.f p.val.1.1 < 0}

lemma cap_open : IsOpen (cap h k) :=
  isOpen_lt (h.cont.comp continuous_subtype_val.fst.fst) continuous_const

lemma cap_nonzero (p : Level h k) (hp : p ∈ cap h k) : p.val.2 ≠ 0 := by
  intro hz
  have he : ‖p.val.2‖ ^ 2 = 1 - h.f p.val.1.1 - k.f p.val.1.2 := p.property
  change h.f p.val.1.1 < 0 at hp
  rw [hz, norm_zero] at he
  linarith [k.bound p.val.1.2]

def recover (p : cap h k) : Circle × X :=
  (phase p.val.val.2 (cap_nonzero h k p.val p.property), p.val.val.1.1)

lemma recover_cont : Continuous (recover h k) := by
  have hv : Continuous (fun p : cap h k => p.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hc : Continuous (fun p : cap h k => p.val.val.2 / (‖p.val.val.2‖ : ℂ)) :=
    hv.snd.div (Complex.continuous_ofReal.comp hv.snd.norm)
      (fun p => Complex.ofReal_ne_zero.mpr
        (norm_ne_zero_iff.mpr (cap_nonzero h k p.val p.property)))
  exact (hc.subtype_mk _).prodMk hv.fst.fst

lemma recover_left (x : Circle × X) (hx : sweep h k x ∈ cap h k) :
    recover h k ⟨sweep h k x,hx⟩ = x := by
  refine Prod.ext ?_ rfl
  apply Circle.coe_injective
  let a := Real.sqrt (1 - h.f x.2 - k.f k.lo)
  have ha : 0 < a := Real.sqrt_pos.mpr (section_pos h k x.2)
  change (x.1 : ℂ) * a / (‖(x.1 : ℂ) * a‖ : ℂ) = x.1
  rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr ha.ne')

lemma cap_low (p : Level h k) (hp : p.val.1.1 = h.lo) : p ∈ cap h k := by
  change h.f p.val.1.1 < 0
  rw [hp, h.low]
  norm_num

lemma closed_fiber [T2Space X] : IsClosed ((Subtype.val : cap h k → Level h k) ''
    (recover h k ⁻¹' {(1,h.lo)})) := by
  have he : (Subtype.val : cap h k → Level h k) '' (recover h k ⁻¹' {(1,h.lo)}) =
      {p : Level h k | p.val.1.1 = h.lo} ∩ {p : Level h k | p.val.2 = (‖p.val.2‖ : ℂ)} := by
    ext p
    constructor
    · rintro ⟨⟨p,hp⟩,hpr,rfl⟩
      change (phase p.val.2 (cap_nonzero h k p hp), p.val.1.1) = ((1:Circle),h.lo) at hpr
      obtain ⟨hu, hx⟩ := Prod.mk.inj hpr
      refine ⟨hx, ?_⟩
      have hs := phase_recover p.val.2 (cap_nonzero h k p hp)
      rw [hu, Circle.coe_one, one_mul] at hs
      exact hs.symm
    · rintro ⟨hx,hz⟩
      have hc := cap_low h k p hx
      refine ⟨⟨p,hc⟩, ?_, rfl⟩
      change (phase p.val.2 (cap_nonzero h k p hc), p.val.1.1) = ((1:Circle),h.lo)
      refine Prod.ext ?_ hx
      apply Circle.coe_injective
      apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr
        (norm_ne_zero_iff.mpr (cap_nonzero h k p hc)))
      rw [Circle.coe_one, one_mul]
      exact (phase_recover p.val.2 (cap_nonzero h k p hc)).trans hz
  rw [he]
  have hc : Continuous (fun p : Level h k => p.val) := continuous_subtype_val
  exact (isClosed_eq hc.fst.fst continuous_const).inter
    (isClosed_eq hc.snd (Complex.continuous_ofReal.comp hc.snd.norm))

lemma detect [T2Space X] : Detected (sweep h k) :=
  local_test _ (sweep_cont h k) _ (cap_open h k) _ (recover_cont h k) (1,h.lo)
    (cap_low h k _ rfl) (recover_left h k) (closed_fiber h k)

section Spheres

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
lemma bounds (p : Round E) : -1 ≤ p.val.1 ∧ p.val.1 ≤ 1 ∧ ‖p.val.2‖ ≤ 1 := by
  have h : p.val.1 ^ 2 + ‖p.val.2‖ ^ 2 = 1 := p.property
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (p.val.1+1), sq_nonneg (p.val.1-1),
    sq_nonneg (‖p.val.2‖-1), sq_nonneg p.val.1, sq_nonneg ‖p.val.2‖]

lemma compact_round [FiniteDimensional ℝ E] : CompactSpace (Round E) := by
  apply isCompact_iff_compactSpace.mp
  have h : IsClosed (Round E) :=
    isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.norm.pow 2)) continuous_const
  apply (isCompact_Icc (a := (-1:ℝ)) (b := 1) |>.prod
    (isCompact_closedBall (0:E) 1)).of_isClosed_subset h
  intro p hp
  obtain ⟨h1,h2,h3⟩ := bounds (⟨p,hp⟩ : Round E)
  exact ⟨⟨h1,h2⟩, mem_closedBall_zero_iff.mpr h3⟩

def poles (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Height (Round E) where
  f p := p.val.1
  cont := continuous_subtype_val.fst
  lo := ⟨(-1,0), by simp [Round]⟩
  hi := ⟨(1,0), by simp [Round]⟩
  low := rfl
  high := rfl
  bound p := (bounds p).2.1
  critical := {p | ∀ (t : ℝ) (v : E), p.val.1 * t + inner ℝ p.val.2 v = 0 → t = 0}
  values p hp := by
    have h : p.val.1 ^ 2 + ‖p.val.2‖ ^ 2 = 1 := p.property
    have hz := hp (‖p.val.2‖ ^ 2) ((-p.val.1) • p.val.2) (by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring)
    have hm : (p.val.1+1)*(p.val.1-1) = 0 := by nlinarith
    exact (mul_eq_zero.mp hm).imp (by intro; linarith) (by intro; linarith)

lemma direction [Nontrivial E] (v : E) : ∃ u : E, ‖u‖ = 1 ∧ ‖v‖ • u = v := by
  by_cases hv : v = 0
  · obtain ⟨w,hw⟩ := exists_ne (0 : E)
    exact ⟨(‖w‖⁻¹ : ℝ) • w, norm_smul_inv_norm hw, by simp [hv]⟩
  · exact ⟨(‖v‖⁻¹ : ℝ) • v, norm_smul_inv_norm hv,
      smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v⟩

/-- Each point of a cap is joined to the south pole along a meridian. -/
lemma cap_connected [Nontrivial E] (c : ℝ) :
    IsPreconnected {p | (poles E).f p ≤ c} := by
  apply isPreconnected_of_forall (poles E).lo
  intro p hp
  change p.val.1 ≤ c at hp
  have he : p.val.1 ^ 2 + ‖p.val.2‖ ^ 2 = 1 := p.property
  obtain ⟨u,hu,hup⟩ := direction p.val.2
  let I := Icc (-1 : ℝ) p.val.1
  let L (t : I) := ((t.val, Real.sqrt (1-t.val^2) • u) : ℝ × E)
  have hL (t : I) : L t ∈ Round E := by
    have ht : 0 ≤ 1 - t.val^2 := by
      have hl := t.property.1
      have hr := t.property.2.trans (bounds p).2.1
      nlinarith [mul_nonneg (show 0 ≤ 1 - t.val by linarith)
        (show 0 ≤ 1 + t.val by linarith)]
    change t.val^2 + ‖Real.sqrt (1-t.val^2) • u‖^2 = 1
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ht]
    ring
  let f (t : I) : Round E := ⟨L t, hL t⟩
  have hc : Continuous f := by
    have hval : Continuous (fun t : I => t.val) := continuous_subtype_val
    exact (hval.prodMk ((continuous_const.sub (hval.pow 2)).sqrt.smul continuous_const)).subtype_mk _
  refine ⟨range f, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact t.property.2.trans hp
  · refine ⟨⟨-1, le_rfl, (bounds p).1⟩, Subtype.ext ?_⟩
    simp [f,L,poles]
  · refine ⟨⟨p.val.1,(bounds p).1,le_rfl⟩, Subtype.ext ?_⟩
    have hl : 1 - p.val.1^2 = ‖p.val.2‖^2 := by linarith
    simp only [f, L, hl, Real.sqrt_sq (norm_nonneg _), hup]
  · have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    exact isPreconnected_range hc

lemma examples : Examples := by
  intro E _ _ _ _
  refine ⟨compact_round, ?_, poles E, fun _ => rfl, rfl, cap_connected⟩
  have ht := cap_connected (E := E) 1
  rw [show {p | (poles E).f p ≤ 1} = univ from eq_univ_of_forall (poles E).bound] at ht
  exact connectedSpace_iff_univ.mpr ⟨⟨(poles E).lo, mem_univ _⟩, ht⟩

end Spheres

section Rank

open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma ray {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (x v : V) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)

lemma slope (a b c s t : ℝ) (x : E) (y : F) (z : ℂ)
    (r l : ℝ) (u : E) (v : F) (w : ℂ) :
    deriv (fun τ : ℝ => combination a b c
      ((((s,x),(t,y)),z) + τ • (((r,u),(l,v)),w) : Ambient E F)) 0 =
    a * (2*s*r + 2*inner ℝ x u) + b * (2*t*l + 2*inner ℝ y v) +
      c * (r+l+2*inner ℝ z w) := by
  have hs := (((ray s r).fun_pow 2).add (ray x u).norm_sq).const_mul a
  have ht := (((ray t l).fun_pow 2).add (ray y v).norm_sq).const_mul b
  have hz := (((ray s r).add (ray t l)).add (ray z w).norm_sq).const_mul c
  have H := ((hs.add ht).add hz).deriv
  simp only [zero_smul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one] at H
  exact H

lemma rank : FullRank := by
  intro E F _ _ _ _
  constructor
  · exact (contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_fst.mul (contDiff_snd.comp contDiff_snd))
  intro a b c
  constructor
  · have h : ContDiff ℝ ∞ (fun p : Ambient E F => p.1.1.1) :=
      contDiff_fst.comp (contDiff_fst.comp contDiff_fst)
    have k : ContDiff ℝ ∞ (fun p : Ambient E F => p.1.2.1) :=
      contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
    have h' : ContDiff ℝ ∞ (fun p : Ambient E F => p.1.1.2) :=
      contDiff_snd.comp (contDiff_fst.comp contDiff_fst)
    have k' : ContDiff ℝ ∞ (fun p : Ambient E F => p.1.2.2) :=
      contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
    have l : ContDiff ℝ ∞ (fun p : Ambient E F => p.2) := contDiff_snd
    exact ((contDiff_const.mul ((h.pow 2).add (h'.norm_sq ℝ))).add
      (contDiff_const.mul ((k.pow 2).add (k'.norm_sq ℝ)))).add
        (contDiff_const.mul ((h.add k).add (l.norm_sq ℝ)))
  rintro ⟨⟨⟨s,x⟩,⟨t,y⟩⟩,z⟩ hs ht hz h
  change s^2 + ‖x‖^2 = 1 at hs
  change t^2 + ‖y‖^2 = 1 at ht
  change s+t+‖z‖^2 = 1 at hz
  have dh (r l : ℝ) (u : E) (v : F) (w : ℂ) :
      a * (2*s*r + 2*inner ℝ x u) + b * (2*t*l + 2*inner ℝ y v) +
      c * (r+l+2*inner ℝ z w) = 0 :=
    (slope a b c s t x y z r l u v w).symm.trans (h _)
  have ds := dh 1 0 0 0 0
  have dt := dh 0 1 0 0 0
  have dx := dh 0 0 x 0 0
  have dy := dh 0 0 0 y 0
  have dz := dh 0 0 0 0 z
  simp at ds dt dx dy dz
  have hc : c = 0 := by
    by_contra hc
    have ha : a ≠ 0 := by intro ha; simp [ha, hc] at ds
    have hb : b ≠ 0 := by intro hb; simp [hb, hc] at dt
    have hx : x = 0 := by simpa [ha] using dx
    have hy : y = 0 := by simpa [hb] using dy
    have hw : z = 0 := by simpa [hc] using dz
    simp [hx,hy,hw] at hs ht hz
    rcases hs with hs | hs <;> rcases ht with ht | ht <;> linarith
  subst c
  refine ⟨?_, ?_, rfl⟩
  · have da := dh s 0 x 0 0
    simp only [real_inner_self_eq_norm_sq, inner_zero_right, mul_zero, zero_mul, add_zero] at da
    nlinarith [congrArg (fun w => a*w) hs]
  · have db := dh 0 t 0 y 0
    simp only [real_inner_self_eq_norm_sq, inner_zero_right, mul_zero, zero_mul, zero_add, add_zero] at db
    nlinarith [congrArg (fun w => b*w) ht]

end Rank

end

end CircleSweep

theorem OMA.solution : type_of% @OMA.S_mo_447148.main := by
  refine ⟨CircleSweep.examples, CircleSweep.rank, ?_⟩
  intro X Y _ _ _ _ _ _ _ _ h k sub
  exact ⟨CircleSweep.compact_level h k, CircleSweep.connected_level h k sub,
    CircleSweep.regular h k, CircleSweep.fixed h k,
    CircleSweep.action h k, CircleSweep.base h k, fun _ _ => rfl, fun _ => rfl,
    CircleSweep.action_cont h k, CircleSweep.base_cont h k,
    CircleSweep.action_one h k, CircleSweep.action_mul h k, CircleSweep.detect h k⟩
