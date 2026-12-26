import OMAStatements.S_mo_410506
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

open OMA.S_mo_410506 Set Filter
open scoped ContDiff Topology

/-!
Write a = e² and change the unknown radial profile g to q = g⁻².
With p = dq/ds the radial equation becomes
4s p' = 2(1-q) - 200p + 6s p²/q.
Start at q(a) = a and p(a) = 1/100. The region
  s/250 ≤ q ≤ a+(s-a)/40,   1/200 ≤ p ≤ 1/50
has inward pointing vector field on every face up to s = 2.
This bounds q away from zero and p away from both zero and infinity.
At rescaled height one we have s = x²+4a on each tangential line.
Consequently q(4a) ≤ 2a, whereas q((100e)²+4a) ≥ 16a.
The first estimate and the lower bound on p also give the uniform
negative upper bound on the scaled tangential second derivative.
-/

namespace Layer

noncomputable section

variable {s a e : ℝ} {q p : ℝ → ℝ}

/-- A strict inward derivative at contact suffices for viability to the right. -/
lemma inward {u v : ℝ} (hq : HasDerivAt q u s) (hp : HasDerivAt p v s)
    (h : q s ≤ p s) (hb : q s = p s → u < v) :
    ∀ᶠ t in 𝓝[>] s, q t ≤ p t := by
  rcases h.lt_or_eq with hh | hh
  · exact ((hq.continuousAt.tendsto.eventually_lt hp.continuousAt.tendsto hh).mono
      fun _ ht => ht.le).filter_mono nhdsWithin_le_nhds
  have hd := (hp.sub hq).tendsto_slope.mono_left (nhdsGT_le_nhdsNE s)
  filter_upwards [hd.eventually (lt_mem_nhds (sub_pos.mpr (hb hh))),
    self_mem_nhdsWithin] with t ht hts
  have hgt : s < t := hts
  have hsub := (slope_pos_iff_of_le hgt.le).mp ht
  simp only [Pi.sub_apply] at hsub
  linarith

def rhs (z : ℝ × ℝ × ℝ) : ℝ :=
  (2*(1-z.2.1) - 200*z.2.2 + 6*z.1*z.2.2^2 / z.2.1) / (4*z.1)

def trap (a : ℝ) (q p : ℝ → ℝ) : Set ℝ :=
  {s | s/250 ≤ q s ∧ q s ≤ a+(s-a)/40 ∧ 1/200 ≤ p s ∧ p s ≤ 1/50}

lemma push (hs : 0 < s) (hl : s/250 ≤ q s) (hu : q s < 1/2) :
    (p s = 1/200 → 0 < rhs (s,q s,p s)) ∧
    (p s = 1/50 → rhs (s,q s,p s) < 0) := by
  have hq : 0 < q s := by linarith
  unfold rhs
  dsimp
  constructor
  · intro hp
    rw [hp]
    exact div_pos (by linarith [show (0:ℝ) ≤ 6*s*(1/200)^2/q s by positivity]) (by positivity)
  · intro hp
    rw [hp]
    have hp' : 6*s*(1/50)^2/q s ≤ 3/5 := (div_le_iff₀ hq).mpr (by linarith)
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)

def box (a : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Icc a 2 ×ˢ Icc (a/250) (1/2) ×ˢ Icc (1/200) (1/50)

lemma inside (ha : a ≤ 1/100) (hs : s ∈ Icc a 2) (h : s ∈ trap a q p) :
    (s,q s,p s) ∈ box a := by
  obtain ⟨hl,hu,hp⟩ := h
  exact ⟨hs, ⟨by linarith [hs.1], by linarith [hs.2]⟩, hp⟩

lemma stays (ha : 0 < a) (ha' : a ≤ 1/100) (hq : Continuous q) (hp : Continuous p)
    (hq0 : q a = a) (hp0 : p a = 1/100)
    (ode : ∀ s, (s,q s,p s) ∈ box a →
      ∀ᶠ t in 𝓝 s, HasDerivAt q (p t) t ∧ HasDerivAt p (rhs (t,q t,p t)) t) :
    Icc a 2 ⊆ trap a q p := by
  have closed : IsClosed (trap a q p) := by
    exact (isClosed_le (continuous_id.div_const _) hq).inter
      ((isClosed_le hq (continuous_const.add ((continuous_id.sub continuous_const).div_const _))).inter
        ((isClosed_le continuous_const hp).inter (isClosed_le hp continuous_const)))
  apply (closed.inter isClosed_Icc).Icc_subset_of_forall_exists_gt
  · change a/250 ≤ q a ∧ q a ≤ a+(a-a)/40 ∧ 1/200 ≤ p a ∧ p a ≤ 1/50
    rw [hq0,hp0]
    exact ⟨by linarith, by linarith, by norm_num, by norm_num⟩
  rintro s ⟨ht,hs,hs'⟩ y (hy : s < y)
  obtain ⟨dq,dp⟩ := (ode s (inside ha' ⟨hs,hs'.le⟩ ht)).self_of_nhds
  obtain ⟨lq,uq,lp,up⟩ := ht
  obtain ⟨bl,bu⟩ := push (ha.trans_le hs) lq (by linarith : q s < 1/2) (p:=p)
  have l := inward ((hasDerivAt_id' s).div_const 250) dq lq (by intro; linarith)
  have u := inward dq ((((hasDerivAt_id' s).sub_const a).div_const 40).const_add a)
    uq (by intro; linarith)
  have l' := inward (hasDerivAt_const s (1/200 : ℝ)) dp lp (fun hh => bl hh.symm)
  have u' := inward dp (hasDerivAt_const s (1/50 : ℝ)) up bu
  have ex : ∀ᶠ t in 𝓝[>] s, t ∈ trap a q p ∩ Ioc s y := by
    filter_upwards [l,u,l',u',self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hy)] with t ht1 ht2 ht3 ht4 ht5 ht6
    exact ⟨⟨ht1,ht2,ht3,ht4⟩, ht5, (show t < y from ht6).le⟩
  exact ex.exists


open scoped NNReal

def region (a : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Icc (a/2) 3 ×ˢ Icc (a/500) 1 ×ˢ Icc 0 1

def field (z : ℝ × ℝ × ℝ) := (z.2.2, rhs z)

def cut (a : ℝ) (x : ℝ × ℝ) := (min 1 (max (a/500) x.1), min 1 (max 0 x.2))

lemma cutL (a : ℝ) : LipschitzWith 1 (cut a) := by
  have h : LipschitzWith 1 (@Prod.fst ℝ ℝ) := LipschitzWith.prod_fst
  have h' : LipschitzWith 1 (@Prod.snd ℝ ℝ) := LipschitzWith.prod_snd
  simpa only [sup_idem] using! ((h.const_max (a/500)).const_min 1).prodMk
    ((h'.const_max 0).const_min 1)

lemma smoothField {z : ℝ × ℝ × ℝ} (ht : 0 < z.1) (hq : 0 < z.2.1) :
    ContDiffAt ℝ ∞ field z := by
  unfold field rhs
  have ht' : 4*z.1 ≠ 0 := by positivity
  have hq' := hq.ne'
  fun_prop (disch := assumption)

def Equation (a : ℝ) (q p : ℝ → ℝ) : Prop :=
  ∀ s, (s,q s,p s) ∈ box a →
      ∀ᶠ t in 𝓝 s, HasDerivAt q (p t) t ∧ HasDerivAt p (rhs (t,q t,p t)) t

/-- Clamp the two state variables on a larger compact rectangle.
Picard-Lindelöf then applies on the whole required time interval. -/
lemma existence (ha : 0 < a) (ha' : a ≤ 1/100) :
    ∃ q p : ℝ → ℝ, Continuous q ∧ Continuous p ∧ q a = a ∧ p a = 1/100 ∧
      Equation a q p := by
  have cp : IsCompact (region a) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have cv : Convex ℝ (region a) := (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have sm : ContDiffOn ℝ ∞ field (region a) := by
    intro z hz
    exact (smoothField ((show 0 < a/2 by positivity).trans_le hz.1.1)
      ((show 0 < a/500 by positivity).trans_le hz.2.1.1)).contDiffWithinAt
  obtain ⟨K,hK⟩ := sm.exists_lipschitzOnWith (by simp) cv cp
  obtain ⟨C,hC⟩ := cp.exists_bound_of_continuousOn sm.continuousOn
  let L := Real.toNNReal C
  let t₀ : Icc (a/2) 3 := ⟨a, by constructor <;> linarith⟩
  let F := fun (t : ℝ) (x : ℝ × ℝ) => field (t, cut a x)
  have mem (t : ℝ) (ht : t ∈ Icc (a/2) 3) (x : ℝ × ℝ) : (t,cut a x) ∈ region a := by
    exact ⟨ht, ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩,
      le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  have hpl : IsPicardLindelof F t₀ (a,1/100) (4*L) 0 L K := by
    constructor
    · intro t ht
      apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro x y
      apply (hK.dist_le_mul _ (mem t ht x) _ (mem t ht y)).trans
      apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
      simpa [Prod.dist_eq, max_eq_right dist_nonneg] using (cutL a).dist_le_mul x y
    · intro x _
      exact sm.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => mem t ht x)
    · intro t ht x _
      exact (hC _ (mem t ht x)).trans (Real.le_coe_toNNReal C)
    · simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_zero, sub_zero]
      apply le_trans (b := (L:ℝ) * 4) _ (le_of_eq (mul_comm _ _))
      exact mul_le_mul_of_nonneg_left (max_le (by change 3 - a ≤ 4; linarith)
        (by change a-a/2 ≤ 4; linarith)) L.coe_nonneg
  obtain ⟨w,hw,hw'⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hc : ContinuousOn w (Icc (a/2) 3) := fun t ht => (hw' t ht).continuousWithinAt
  let hle : a/2 ≤ (3:ℝ) := by linarith
  let u := IccExtend hle ((Icc (a/2) 3).domRestrict w)
  have hu : Continuous u := continuous_IccExtend_iff.mpr hc.domRestrict
  have eq (s : ℝ) (hs : s ∈ Icc (a/2) 3) : u s = w s := IccExtend_of_mem hle _ hs
  have ini : u a = (a,1/100) := (eq a t₀.2).trans hw
  refine ⟨fun t => (u t).1, fun t => (u t).2, hu.fst, hu.snd,
    congrArg Prod.fst ini, congrArg Prod.snd ini, ?_⟩
  intro s hs
  obtain ⟨⟨hs1,hs2⟩,⟨hq1,hq2⟩,hp1,hp2⟩ := hs
  filter_upwards [Ioo_mem_nhds (show a/2 < s by linarith) (show s < 3 by linarith),
    hu.fst.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (show a/500 < (u s).1 by linarith) (show (u s).1 < 1 by linarith)),
    hu.snd.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (show 0 < (u s).2 by linarith) (show (u s).2 < 1 by linarith))]
    with t ht hq hp
  have hit := Icc_mem_nhds ht.1 ht.2
  have he : u =ᶠ[𝓝 t] w := eventually_of_mem hit eq
  have hw'' := ((hw' t (mem_of_mem_nhds hit)).hasDerivAt hit).congr_of_eventuallyEq he
  have hq' : (u t).1 ∈ Ioo (a/500) 1 := hq
  have hp' : (u t).2 ∈ Ioo (0:ℝ) 1 := hp
  have heq : cut a (u t) = u t := by
    simp [cut, max_eq_right hq'.1.le, min_eq_right hq'.2.le,
      max_eq_right hp'.1.le, min_eq_right hp'.2.le]
  unfold F at hw''
  rw [← he.self_of_nhds, heq] at hw''
  exact ⟨(hasFDerivAt_fst (𝕜 := ℝ) (p := u t)).comp_hasDerivAt t hw'',
    (hasFDerivAt_snd (𝕜 := ℝ) (p := u t)).comp_hasDerivAt t hw''⟩


lemma regularity (hs : 0 < s) (hq : 0 < q s)
    (ode : ∀ᶠ t in 𝓝 s, HasDerivAt q (p t) t ∧ HasDerivAt p (rhs (t,q t,p t)) t) :
    ContDiffAt ℝ ∞ q s := by
  let U := {t | 0 < t ∧ 0 < q t ∧ HasDerivAt q (p t) t ∧ HasDerivAt p (rhs (t,q t,p t)) t}
  have hU : U ∈ 𝓝 s := by
    filter_upwards [lt_mem_nhds hs, ode.self_of_nhds.1.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds hq), ode] with t ht hq' ho
    exact ⟨ht,hq',ho⟩
  have dx : DifferentiableOn ℝ q (interior U) :=
    fun _ ht => (interior_subset ht).2.2.1.differentiableAt.differentiableWithinAt
  have dy : DifferentiableOn ℝ p (interior U) :=
    fun _ ht => (interior_subset ht).2.2.2.differentiableAt.differentiableWithinAt
  have h (n : ℕ) : ContDiffOn ℝ n q (interior U) ∧ ContDiffOn ℝ n p (interior U) := by
    induction n with
    | zero =>
      exact ⟨contDiffOn_zero.mpr dx.continuousOn, contDiffOn_zero.mpr dy.continuousOn⟩
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_interior,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_interior]
      refine ⟨⟨dx, by simp, ih.2.congr (fun t ht => (interior_subset ht).2.2.1.deriv)⟩,
        dy, by simp, ?_⟩
      have ff : ContDiffOn ℝ n (fun t => rhs (t,q t,p t)) (interior U) := by
        have hp := ih.2
        have hq' := ih.1
        have hn : ∀ t ∈ interior U, q t ≠ 0 := fun _ ht => (interior_subset ht).2.1.ne'
        have hn' : ∀ t ∈ interior U, 4*t ≠ 0 := fun t ht => mul_ne_zero (by norm_num)
          (interior_subset ht).1.ne'
        unfold rhs
        dsimp
        fun_prop (disch := assumption)
      exact ff.congr (fun t ht => (interior_subset ht).2.2.2.deriv)
  exact (contDiffOn_infty.mpr fun n => (h n).1).contDiffAt (interior_mem_nhds.mpr hU)


def radial (q : ℝ → ℝ) (s : ℝ) := (Real.sqrt (q s))⁻¹

lemma radial_pos (h : 0 < q s) : 0 < radial q s := inv_pos.mpr (Real.sqrt_pos.mpr h)

lemma radial_d (h : 0 < q s) (dq : HasDerivAt q (p s) s) :
    HasDerivAt (radial q) (-(p s) * (radial q s)^3 / 2) s := by
  have hu := Real.sqrt_pos.mpr h
  convert! ((dq.sqrt h.ne').inv hu.ne') using 1
  unfold radial
  field_simp

lemma PDE (hs : 0 < s) (h : 0 < q s)
    (ode : ∀ᶠ t in 𝓝 s, HasDerivAt q (p t) t ∧ HasDerivAt p (rhs (t,q t,p t)) t) :
    -(4*s*deriv (deriv (radial q)) s + 200*deriv (radial q) s) + radial q s =
      radial q s ^ 3 := by
  obtain ⟨dq,dp⟩ := ode.self_of_nhds
  have dg := radial_d h dq
  have d2 := (dp.neg.mul (dg.fun_pow 3)).div_const 2
  have d2' := d2.congr_of_eventuallyEq (f₁ := deriv (radial q)) (by
    filter_upwards [ode, dq.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h)] with t ht hq
    exact (radial_d (show 0 < q t from hq) ht.1).deriv)
  rw [d2'.deriv,dg.deriv]
  have hsqrt := Real.sqrt_pos.mpr h
  have heq := Real.sq_sqrt h.le
  unfold rhs radial
  dsimp
  norm_num
  generalize Real.sqrt (q s) = w at *
  rw [← heq]
  field_simp
  ring


lemma line {g : ℝ → ℝ} (d c : ℝ) (hg : ContDiffAt ℝ ∞ g s) :
    let f := fun x : ℝ => c * g (x^2 + 2*d*x + s)
    deriv f 0 = c * (deriv g s * (2*d)) ∧
    deriv (deriv f) 0 = c * (4*d^2 * deriv (deriv g) s + 2 * deriv g s) := by
  let z := fun x : ℝ => x^2 + 2*d*x + s
  have dz (x : ℝ) : HasDerivAt z (2*x+2*d) x := by
    simpa [z] using (((hasDerivAt_id' x).fun_pow 2).add
      ((hasDerivAt_id' x).const_mul (2*d))).add_const s
  have he : z 0 = s := by simp [z]
  have hg0 : ContDiffAt ℝ ∞ g (z 0) := he.symm ▸ hg
  have h1 : ContDiffAt ℝ 1 g (z 0) := hg0.of_le (by simp)
  have h2 : ContDiffAt ℝ ∞ (deriv g) (z 0) := hg0.derivWithin le_rfl
  let f := fun x : ℝ => c * g (z x)
  have slopeEq : deriv f =ᶠ[𝓝 0] fun x => c * (deriv g (z x) * (2*x+2*d)) := by
    filter_upwards [((dz 0).continuousAt.tendsto.eventually (h1.eventually (by simp)))] with x hx
    exact (((hx.differentiableAt (by simp)).hasDerivAt.comp x (dz x)).const_mul c).deriv
  have dt := ((hasDerivAt_id' (0:ℝ)).const_mul 2).add_const (2*d)
  have dd := ((h2.differentiableAt (by simp)).hasDerivAt.comp 0 (dz 0)).mul dt
  have df := (dd.const_mul c).congr_of_eventuallyEq slopeEq
  constructor
  · simpa only [he,mul_zero,zero_add] using! slopeEq.self_of_nhds
  · change deriv (deriv f) 0 = _
    rw [df.deriv]
    simp only [Function.comp_apply,he]
    ring

def Profile (e : ℝ) (g : ℝ → ℝ) : Prop :=
  g (e^2) = e⁻¹ ∧
    ∀ s ∈ Icc (e^2) 2, ContDiffAt ℝ ∞ g s ∧ 0 < g s ∧ g s ≤ e⁻¹ ∧
      deriv g s < 0 ∧ -(4*s*deriv (deriv g) s + 200*deriv g s) + g s = g s ^ 3

noncomputable def slice (e : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  e * g (x^2 + 4*e^2)

lemma radial_profile (he : 0 < e) (he' : e ≤ 1/200)
    (hq : Continuous q) (hp : Continuous p) (hq0 : q (e^2) = e^2) (hp0 : p (e^2) = 1/100)
    (ode : Equation (e^2) q p) :
    Profile e (radial q) ∧
    e^2 * deriv (deriv (slice e (radial q))) 0 ≤ -(1/1600) ∧
    1/4 ≤ slice e (radial q) 0 - slice e (radial q) (100*e) := by
  have ha : 0 < e^2 := by positivity
  have ha' : e^2 ≤ 1/40000 := by nlinarith
  have ha'' : e^2 ≤ 1/100 := by linarith
  have fixed := stays ha ha'' hq hp hq0 hp0 ode
  have eqn (t : ℝ) (ht : t ∈ Icc (e^2) 2) := ode t (inside ha'' ht (fixed ht))
  have inc : MonotoneOn q (Icc (e^2) 2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hq.continuousOn
    · exact fun t ht => (eqn t (interior_subset ht)).self_of_nhds.1.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(eqn t (interior_subset ht)).self_of_nhds.1.deriv]
      exact le_trans (by norm_num) (fixed (interior_subset ht)).2.2.1
  have sol : Profile e (radial q) := by
    refine ⟨by simp [radial,hq0, Real.sqrt_sq he.le], ?_⟩
    intro t ht
    have qmin : e^2 ≤ q t := hq0 ▸ inc (left_mem_Icc.mpr (by linarith)) ht ht.1
    have qt := ha.trans_le qmin
    have ht0 := ha.trans_le ht.1
    have hreg := regularity ht0 qt (eqn t ht)
    have hg := radial_pos qt
    have hpt := (fixed ht).2.2.1
    refine ⟨(hreg.sqrt qt.ne').inv (Real.sqrt_pos.mpr qt).ne', hg, ?_, ?_,
      PDE ht0 qt (eqn t ht)⟩
    · exact (inv_le_inv₀ (Real.sqrt_pos.mpr qt) he).mpr
        (by simpa [Real.sqrt_sq he.le] using Real.sqrt_le_sqrt qmin)
    · rw [(radial_d qt (eqn t ht).self_of_nhds.1).deriv]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by positivity)) (by norm_num)
  have h4 : 4*e^2 ∈ Icc (e^2) 2 := ⟨by linarith,by linarith⟩
  have h5 : (100*e)^2 + 4*e^2 ∈ Icc (e^2) 2 := ⟨by nlinarith,by nlinarith⟩
  obtain ⟨lq,uq,lp,_⟩ := fixed h4
  have hq4 : 0 < q (4*e^2) := by linarith
  have low : 1/2 ≤ e * radial q (4*e^2) := by
    unfold radial
    rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.mpr hq4)]
    have le := (Real.sqrt_le_iff).mpr
      (show 0 ≤ 2*e ∧ q (4*e^2) ≤ (2*e)^2 from ⟨by positivity, by nlinarith⟩)
    linarith
  refine ⟨sol, ?_, ?_⟩
  · have hline := (line 0 e (sol.2 _ h4).1).2
    simp only [mul_zero,zero_mul,add_zero,zero_add,zero_pow (by decide : 2 ≠ 0)] at hline
    unfold slice
    rw [hline, (radial_d hq4 (eqn _ h4).self_of_nhds.1).deriv]
    have bound : 1/1600 ≤ p (4*e^2) * (e * radial q (4*e^2))^3 := by
      calc
        _ = 1/200 * ((1:ℝ)/2)^3 := by norm_num
        _ ≤ _ := by gcongr
    linarith
  · have hq5 := (fixed h5).1
    have hsq := Real.sqrt_le_sqrt (show (4*e)^2 ≤ q ((100*e)^2 + 4*e^2) by nlinarith)
    rw [Real.sqrt_sq (by positivity)] at hsq
    have high : e * radial q ((100*e)^2 + 4*e^2) ≤ 1/4 := by
      unfold radial
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith : 0 < Real.sqrt (q ((100*e)^2 + 4*e^2)))]
      linarith
    simp only [slice, zero_pow (by decide : 2 ≠ 0),zero_add]
    linarith


lemma sq_move (z : Space) (i : Fin 100) (t : ℝ) :
    sqRadius (move z i t) = t^2 + 2*z i*t + sqRadius z := by
  have h (j : Fin 100) :
      move z i t j ^ 2 = (if j = i then t^2 + 2*z i*t else 0) + z j ^ 2 := by
    by_cases hj : j = i
    · subst j
      simp [move]
      ring
    · simp [move,hj]
  unfold sqRadius
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  simp

lemma comm (z : Space) (i : Fin 100) (t e : ℝ) :
    move (move z i t) 0 e = move (move z 0 e) i t := by
  ext j
  simp only [move]
  ring

def liftProfile (e : ℝ) (g : ℝ → ℝ) (z : Space) : ℝ :=
  g (sqRadius (move z 0 e))

lemma derivatives (g : ℝ → ℝ) (z : Space) (i : Fin 100)
    (hg : ContDiffAt ℝ ∞ g (sqRadius (move z 0 e))) :
    let w := move z 0 e
    let s := sqRadius w
    let f := fun t => liftProfile e g (move z i t)
    deriv f 0 = deriv g s * (2*w i) ∧
    deriv (deriv f) 0 = 4*(w i)^2 * deriv (deriv g) s + 2 * deriv g s := by
  have heq : (fun t => liftProfile e g (move z i t)) =
      (fun t => g (t^2 + 2 * move z 0 e i * t + sqRadius (move z 0 e))) := by
    funext t
    unfold liftProfile
    rw [comm,sq_move]
  dsimp only
  rw [heq]
  simpa only [one_mul] using line (move z 0 e i) 1 hg

lemma realizes {g : ℝ → ℝ} (he : 0 < e) (he' : e ≤ 1/200)
    (hg : Profile e g) : Classical e (liftProfile e g) := by
  constructor
  · unfold liftProfile
    rw [sq_move]
    simpa [sqRadius] using hg.1
  intro z hz hr
  have hsum : (z 0)^2 ≤ sqRadius z :=
    Finset.single_le_sum (f := fun i => z i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
  have h0 : z 0 ≤ 1 := by nlinarith
  have hs : sqRadius (move z 0 e) ∈ Icc (e^2) 2 := by
    rw [sq_move]
    exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨sm,pos,bnd,neg,pde⟩ := hg.2 _ hs
  refine ⟨?_,pos,bnd,?_,?_⟩
  · have smooth : ContDiff ℝ ∞ (fun z : Space => sqRadius (move z 0 e)) := by
      unfold sqRadius move
      apply ContDiff.sum
      intro i _
      exact ((contDiff_apply ℝ ℝ i).add contDiff_const).pow 2
    exact sm.comp z smooth.contDiffAt
  · rw [(derivatives g z 0 sm).1]
    have hw : 0 < move z 0 e 0 := by simp [move]; linarith
    exact mul_neg_of_neg_of_pos neg (by positivity)
  · let w := move z 0 e
    let s := sqRadius w
    have lap : (∑ i, deriv (deriv (fun t => liftProfile e g (move z i t))) 0) =
        4*s*deriv (deriv g) s + 200*deriv g s := by
      simp_rw [fun i => (derivatives g z i sm).2]
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
      change 4*s * deriv (deriv g) s + (∑ _i : Fin 100, 2*deriv g s) = _
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      push_cast
      ring
    rw [lap]
    exact pde

lemma scaled {i : Fin 100} (hi : i ≠ 0) (g : ℝ → ℝ) :
    transverse e (liftProfile e g) i = slice e g := by
  funext x
  unfold transverse liftProfile slice
  rw [comm,sq_move,sq_move,sq_move]
  have h : move (move 0 0 e) 0 e i = 0 := by simp [move,hi]
  rw [h]
  have hzero : sqRadius 0 = 0 := by simp [sqRadius]
  rw [hzero]
  simp [move]
  ring_nf
  simp

end

end Layer

theorem OMA.solution : type_of% @OMA.S_mo_410506.main := by
  intro e he he'
  obtain ⟨q,p,hq,hp,hq0,hp0,ode⟩ := Layer.existence
    (by positivity : 0 < e^2) (by nlinarith)
  obtain ⟨sol,lower,gap⟩ := Layer.radial_profile he he' hq hp hq0 hp0 ode
  refine ⟨Layer.liftProfile e (Layer.radial q), Layer.realizes he he' sol, ?_⟩
  intro i hi
  rw [Layer.scaled hi]
  exact ⟨lower,gap⟩
