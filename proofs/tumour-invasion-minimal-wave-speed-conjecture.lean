import OMAStatements.S_tumour_invasion_minimal_wave_speed_conjecture
import Mathlib

-- Minimal wave speed for the Colson, Sánchez-Garduño, Byrne, Maini and Lorenzi system.
-- Credit: @Qwert-ly
-- Part 1. Normalized solutions on the left and a bounded auxiliary flow.

noncomputable section

open Filter Set Topology Metric MeasureTheory
open scoped NNReal BoundedContinuousFunction
open OMA.S_tumour_invasion_minimal_wave_speed_conjecture

namespace Tumour

abbrev Curve := ℝ → State
abbrev N (u : Curve) (y : ℝ) := (u y).1
abbrev Q (u : Curve) (y : ℝ) := -(u y).2.1
abbrev M (u : Curve) (y : ℝ) := (u y).2.2
abbrev X (u : Curve) (y : ℝ) := 1 - N u y
abbrev E (r y : ℝ) := Real.exp (r * y)
abbrev a (c : ℝ) := c + lam2 c
abbrev gap (c : ℝ) := a c + lam2 c
abbrev mu (k c : ℝ) := min (lam2 c) (lam3 k c)

structure Par (k c : ℝ) : Prop where
  kpos : 0 < k
  cpos : 0 < c

variable {k c A D α t y : ℝ} {u v : Curve}

lemma Par.lpos (P : Par k c) : 0 < lam2 c := by
  have hs := Real.sq_sqrt (show 0 ≤ c ^ 2 + 4 by positivity)
  have hn := Real.sqrt_nonneg (c ^ 2 + 4)
  unfold lam2
  nlinarith [P.cpos]

lemma Par.dpos (P : Par k c) : 0 < lam3 k c := div_pos P.kpos P.cpos
lemma Par.apos (P : Par k c) : 0 < a c := add_pos P.cpos P.lpos
lemma Par.gpos (P : Par k c) : 0 < gap c := add_pos P.apos P.lpos
lemma Par.mupos (P : Par k c) : 0 < mu k c := lt_min P.lpos P.dpos

lemma eig (c : ℝ) : lam2 c * a c = 1 := by
  unfold a lam2
  nlinarith [Real.sq_sqrt (show 0 ≤ c ^ 2 + 4 by positivity)]

lemma Epos (r y : ℝ) : 0 < E r y := Real.exp_pos _
lemma Eadd (r s y : ℝ) : E (r+s) y = E r y * E s y := by
  simp only [E, add_mul, Real.exp_add]
lemma Eshift (r y s : ℝ) : E r (y+s) = E r y * E r s := by
  simp only [E, mul_add, Real.exp_add]
lemma Eneg (r y : ℝ) : E (-r) y * E r y = 1 := by
  simp only [E, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
lemma Eder (r y : ℝ) : HasDerivAt (E r) (r * E r y) y := by
  exact ((hasDerivAt_id' y).const_mul r).exp.congr_deriv (by rw [mul_one]; exact mul_comm _ _)
lemma Ebot {r : ℝ} (hr : 0 < r) : Tendsto (E r) atBot (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hr).2 tendsto_id)
lemma Emono {r s t : ℝ} (hr : 0 ≤ r) (h : s ≤ t) : E r s ≤ E r t :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hr)

lemma proj1 {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → F × G} {w : F × G}
    (h : HasDerivAt f w y) : HasDerivAt (fun t => (f t).1) w.1 y :=
  h.hasFDerivAt.fst.hasDerivAt.congr_deriv (by simp)
lemma proj2 {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → F × G} {w : F × G}
    (h : HasDerivAt f w y) : HasDerivAt (fun t => (f t).2) w.2 y :=
  h.hasFDerivAt.snd.hasDerivAt.congr_deriv (by simp)

lemma state_norm {w : State} {r : ℝ} :
    ‖w‖ ≤ r ↔ |w.1| ≤ r ∧ |w.2.1| ≤ r ∧ |w.2.2| ≤ r := by
  simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs]

lemma state_dist {w z : State} {r : ℝ} :
    dist w z ≤ r ↔ |w.1-z.1| ≤ r ∧ |w.2.1-z.2.1| ≤ r ∧ |w.2.2-z.2.2| ≤ r := by
  simp only [Prod.dist_eq, max_le_iff, Real.dist_eq]

def Tail (k c A D : ℝ) (u : Curve) : Prop :=
  ∃ C T : ℝ, ∀ y ≤ T,
    |N u y - (1 - A * E (lam2 c) y)| ≤ C * E (lam2 c + mu k c) y ∧
    |(u y).2.1 - (-lam2 c * (A * E (lam2 c) y))| ≤ C * E (lam2 c + mu k c) y ∧
    |M u y - D * E (lam3 k c) y| ≤ C * E (lam3 k c + mu k c) y

lemma fromGlobal (h : HasGlobalPosSol k c α u) : Tail k c 1 α u := by
  simpa only [Tail, one_mul] using! h.2.2

lemma toGlobal (h : Tail k c 1 α u) (h₁ : ∀ y, HasDerivAt u (odeRHS k c (u y)) y)
    (h₂ : ∀ y, 0 < N u y) : HasGlobalPosSol k c α u := by
  exact ⟨h₁, h₂, by simpa only [Tail, one_mul] using! h⟩

-- The polynomial vector field is unchanged on the indicated box. Its extension
-- outside the box is used only for continuous dependence and detecting exits.
def cap (c : ℝ) := 2 + 2 / c
def clip (lo hi x : ℝ) := max (min x hi) lo
def box (c : ℝ) (z : State) : State :=
  (clip 0 1 z.1, clip (-cap c) (cap c) z.2.1, clip 0 1 z.2.2)
def cut (k c : ℝ) (z : State) := odeRHS k c (box c z)
def Runs (k c : ℝ) (u : Curve) := ∀ y, HasDerivAt u (cut k c (u y)) y

lemma Par.cap_lt (P : Par k c) : 1 < cap c := by
  unfold cap
  linarith [div_pos (show (0:ℝ) < 2 by norm_num) P.cpos]

lemma clip_id {x l r : ℝ} (h : l ≤ x) (g : x ≤ r) : clip l r x = x := by
  simp [clip, min_eq_left g, max_eq_left h]
lemma clip_mem {x l r : ℝ} (h : l ≤ r) : l ≤ clip l r x ∧ clip l r x ≤ r :=
  ⟨le_max_right _ _, max_le (min_le_right _ _) h⟩
lemma box_id {z : State} (hn : 0 ≤ z.1) (hn' : z.1 ≤ 1)
    (hp : |z.2.1| ≤ cap c) (hm : 0 ≤ z.2.2) (hm' : z.2.2 ≤ 1) : box c z = z := by
  rw [box, clip_id hn hn', clip_id (abs_le.mp hp).1 (abs_le.mp hp).2, clip_id hm hm']

lemma box_lip (c : ℝ) : LipschitzWith 1 (box c) := by
  have hn : LipschitzWith 1 (fun z : State => z.1) := LipschitzWith.prod_fst
  have hp : LipschitzWith 1 (fun z : State => z.2.1) := by
    simpa only [one_mul] using!
      (LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).comp
        (LipschitzWith.prod_snd (α := ℝ) (β := ℝ × ℝ))
  have hm : LipschitzWith 1 (fun z : State => z.2.2) := by
    simpa only [one_mul] using!
      (LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).comp
        (LipschitzWith.prod_snd (α := ℝ) (β := ℝ × ℝ))
  simpa only [max_self] using! ((hn.min_const 1).max_const 0).prodMk
    (((hp.min_const (cap c)).max_const (-cap c)).prodMk ((hm.min_const 1).max_const 0))

lemma rhs_smooth (k c : ℝ) : ContDiff ℝ 1 (odeRHS k c) := by
  unfold odeRHS
  fun_prop

lemma cut_bounds (P : Par k c) : ∃ K B : ℝ≥0, LipschitzWith K (cut k c) ∧
    ∀ z, ‖cut k c z‖ ≤ (B : ℝ) := by
  have hR := P.cap_lt
  have hmem (z : State) : box c z ∈ closedBall (0 : State) (cap c) := by
    rw [mem_closedBall, dist_zero_right, state_norm]
    have h01 (x : ℝ) : |clip 0 1 x| ≤ cap c := by
      obtain ⟨h, g⟩ := clip_mem (x := x) (show (0:ℝ) ≤ 1 by norm_num)
      rw [abs_of_nonneg h]; exact g.trans hR.le
    exact ⟨h01 _, abs_le.mpr (clip_mem (by linarith)), h01 _⟩
  have hd := rhs_smooth k c
  have hs := isCompact_closedBall (0 : State) (cap c)
  obtain ⟨K,hK⟩ := hd.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) hs
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn hd.continuous.continuousOn
  refine ⟨K, B.toNNReal, LipschitzWith.of_dist_le_mul (fun z w => ?_), fun z =>
    (hB _ (hmem z)).trans (Real.le_coe_toNNReal B)⟩
  refine (hK.dist_le_mul _ (hmem z) _ (hmem w)).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  simpa only [NNReal.coe_one, one_mul] using (box_lip c).dist_le_mul z w

lemma Runs.cont (h : Runs k c u) : Continuous u :=
  continuous_iff_continuousAt.mpr fun y => (h y).continuousAt

lemma Runs.unique (P : Par k c) (hu : Runs k c u) (hv : Runs k c v)
    (he : u t = v t) : u = v := by
  obtain ⟨K,_,hK,_⟩ := cut_bounds P
  exact ODE_solution_unique_univ (v := fun _ => cut k c) (s := fun _ => univ)
    (fun _ => hK.lipschitzOnWith) (fun y => ⟨hu y, mem_univ _⟩)
    (fun y => ⟨hv y, mem_univ _⟩) he

lemma Runs.dist_le {K : ℝ≥0} (hK : LipschitzWith K (cut k c))
    (hu : Runs k c u) (hv : Runs k c v) (h : t ≤ y) :
    dist (u y) (v y) ≤ dist (u t) (v t) * Real.exp (K * (y-t)) :=
  dist_le_of_trajectories_ODE (v := fun _ => cut k c) (fun _ => hK)
    hu.cont.continuousOn (fun s _ => (hu s).hasDerivWithinAt)
    hv.cont.continuousOn (fun s _ => (hv s).hasDerivWithinAt)
    le_rfl y ⟨h, le_rfl⟩

lemma bounded_ivp (P : Par k c) (t : ℝ) (z : State) :
    ∃ u : Curve, u t = z ∧ Runs k c u := by
  obtain ⟨K,B,hK,hB⟩ := cut_bounds P
  have localSol (r : ℝ) (hr : 0 < r) : ∃ u : Curve, u t = z ∧
      ∀ y ∈ Ioo (t-r) (t+r), HasDerivAt u (cut k c (u y)) y := by
    let t₀ : Icc (t-r) (t+r) := ⟨t, by constructor <;> linarith⟩
    have hpl : IsPicardLindelof (fun _ => cut k c) t₀ z
        (B * r.toNNReal) 0 B K := by
      refine ⟨fun _ _ => hK.lipschitzOnWith, fun _ _ => continuousOn_const,
        fun _ _ x _ => hB x, ?_⟩
      simp only [t₀, NNReal.coe_zero, NNReal.coe_mul, Real.coe_toNNReal r hr.le,
        add_sub_cancel_left, sub_sub_cancel, max_self, sub_zero, le_refl]
    obtain ⟨u,hu,hd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨u,hu,fun y hy => (hd y (Ioo_subset_Icc_self hy)).hasDerivAt
      (Icc_mem_nhds hy.1 hy.2)⟩
  let r (s : ℝ) := |s-t|+1
  have hr (s : ℝ) : 0 < r s := by unfold r; positivity
  choose f hf df using fun s => localSol (r s) (hr s)
  have hi (s : ℝ) : s ∈ Ioo (t-r s) (t+r s) := by
    unfold r
    constructor <;> linarith [le_abs_self (s-t), neg_le_abs (s-t)]
  refine ⟨fun s => f s s, hf t, fun y => (df y y (hi y)).congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioo_mem_nhds (hi y).1 (hi y).2] with s hs
  let l := max (t-r s) (t-r y)
  let h := min (t+r s) (t+r y)
  have ht : t ∈ Ioo l h :=
    ⟨max_lt (sub_lt_self _ (hr s)) (sub_lt_self _ (hr y)),
      lt_min (lt_add_of_pos_right _ (hr s)) (lt_add_of_pos_right _ (hr y))⟩
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => cut k c) (s := fun _ => univ)
    (f := f s) (g := f y) (fun _ _ => hK.lipschitzOnWith) ht
    (fun w hw => ⟨df s w ⟨(max_lt_iff.mp hw.1).1,(lt_min_iff.mp hw.2).1⟩, mem_univ _⟩)
    (fun w hw => ⟨df y w ⟨(max_lt_iff.mp hw.1).2,(lt_min_iff.mp hw.2).2⟩, mem_univ _⟩)
    ((hf s).trans (hf y).symm) ⟨max_lt (hi s).1 hs.1, lt_min (hi s).2 hs.2⟩

lemma agrees_left (P : Par k c) (hu : Runs k c u)
    (hv : ∀ s < t, HasDerivAt v (cut k c (v s)) s)
    {b : ℝ} (hb : b < t) (he : u b = v b) (hy : y < t) : u y = v y := by
  obtain ⟨K,_,hK,_⟩ := cut_bounds P
  have hi : b ∈ Ioo (min b y - 1) t := ⟨by linarith [min_le_left b y],hb⟩
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => cut k c) (s := fun _ => univ)
    (f := u) (g := v) (fun _ _ => hK.lipschitzOnWith) hi
    (fun s _ => ⟨hu s, mem_univ _⟩) (fun s hs => ⟨hv s hs.2,mem_univ _⟩)
    he ⟨by linarith [min_le_right b y],hy⟩

-- A scalar Volterra operator. The only denominators are r + m with m > 0 and r ≥ 0.
def green (r : ℝ) (f : ℝ → ℝ) (y : ℝ) :=
  E (-r) y * ∫ s in Iic y, E r s * f s

section Green

variable {r m H : ℝ} {f g : ℝ → ℝ}

lemma kernel_dom (hf : ∀ s, |f s| ≤ H * E m s) (r s : ℝ) :
    ‖E r s * f s‖ ≤ H * E (r+m) s := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Epos r s), Eadd]
  exact (mul_le_mul_of_nonneg_left (hf s) (Epos r s).le).trans_eq (by ring)

lemma kernel_int (hr : 0 ≤ r) (hm : 0 < m) (hfc : Continuous f)
    (hf : ∀ s, |f s| ≤ H * E m s) (y : ℝ) :
    IntegrableOn (fun s => E r s * f s) (Iic y) := by
  have he : Integrable (E (r+m)) (volume.restrict (Iic y)) :=
    integrableOn_exp_mul_Iic (add_pos_of_nonneg_of_pos hr hm) y
  have hc : Continuous (fun s => E r s * f s) := by unfold E; fun_prop
  exact (he.const_mul H).mono' hc.aestronglyMeasurable
    (Eventually.of_forall (kernel_dom hf r))

lemma green_bound (hr : 0 ≤ r) (hm : 0 < m) (hH : 0 ≤ H)
    (hf : ∀ s, |f s| ≤ H * E m s) (y : ℝ) :
    |green r f y| ≤ H / m * E m y := by
  have h := add_pos_of_nonneg_of_pos hr hm
  have he : Integrable (E (r+m)) (volume.restrict (Iic y)) :=
    integrableOn_exp_mul_Iic h y
  have hi : ‖∫ s in Iic y, E r s * f s‖ ≤ ∫ s in Iic y, H * E (r+m) s :=
    norm_integral_le_of_norm_le (he.const_mul H) (Eventually.of_forall (kernel_dom hf r))
  rw [Real.norm_eq_abs, integral_const_mul, integral_exp_mul_Iic h] at hi
  rw [green, abs_mul, abs_of_pos (Epos _ _)]
  refine (mul_le_mul_of_nonneg_left hi (Epos _ _).le).trans ?_
  calc
    _ = H / (r+m) * E m y := by
      change E (-r) y * (H * (E (r+m) y / (r+m))) = _
      rw [Eadd]
      linear_combination (H * E m y / (r+m)) * Eneg r y
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hH hm (le_add_of_nonneg_left hr)) (Epos _ _).le

lemma green_der (hr : 0 ≤ r) (hm : 0 < m) (hfc : Continuous f)
    (hf : ∀ s, |f s| ≤ H * E m s) (y : ℝ) :
    HasDerivAt (green r f) (f y - r * green r f y) y := by
  let g := fun s => E r s * f s
  have hg : Continuous g := by unfold g E; fun_prop
  have hd : HasDerivAt (fun z => ∫ s in Iic z, g s) (g y) y := by
    have ht := intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable y y) (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    refine (ht.add_const (∫ s in Iic y, g s)).congr_of_eventuallyEq ?_
    filter_upwards with z
    exact sub_eq_iff_eq_add.mp (intervalIntegral.integral_Iic_sub_Iic
      (kernel_int hr hm hfc hf y) (kernel_int hr hm hfc hf z))
  refine ((Eder (-r) y).mul hd).congr_deriv ?_
  unfold green g
  linear_combination f y * Eneg r y

lemma green_sub (hr : 0 ≤ r) (hm : 0 < m) (hfc : Continuous f) (hgc : Continuous g)
    (hf : ∀ s, |f s| ≤ H * E m s) (hg : ∀ s, |g s| ≤ H * E m s) (y : ℝ) :
    green r f y - green r g y = green r (fun x => f x - g x) y := by
  simp only [green, mul_sub, integral_sub (kernel_int hr hm hfc hf y) (kernel_int hr hm hgc hg y)]

end Green

-- X = A exp(l y) (U+V), Q = A exp(l y) (l U-a V), M = D exp(d y) Z.
-- Factoring exp(mu y) out of the remainder leaves a polynomial on a fixed ball.
abbrev Pair := ℝ × ℝ
def poly (k c : ℝ) (z : State × Pair × State) : Pair :=
  let e := z.1
  let p := z.2.1
  let w := z.2.2
  let h := w.1 + w.2.1
  let s := e.1 * p.1 * h + e.2.1 * p.2 * w.2.2 - e.2.2 * p.1 * h * p.2 * w.2.2
  (-h * s / gap c, -lam3 k c * w.2.2 * s)

def coef (k c y : ℝ) : State :=
  (E (lam2 c - mu k c) (min y 0), E (lam3 k c - mu k c) (min y 0),
    E (lam2 c + lam3 k c - mu k c) (min y 0))

def force (k c : ℝ) (p : Pair) (y : ℝ) (w : State) : Pair :=
  E (mu k c) y • poly k c (coef k c y,p,w)

def loadF (k c : ℝ) (p : Pair) (v : Curve) (y : ℝ) := force k c p y (v y)

def remn (k c : ℝ) (p : Pair) (y : ℝ) (w : State) : ℝ :=
  let x := p.1 * E (lam2 c) y * (w.1+w.2.1)
  let z := p.2 * E (lam3 k c) y * w.2.2
  x + z - x * z

lemma force_eq (hy : y ≤ 0) (k c : ℝ) (p : Pair) (w : State) :
    force k c p y w = (-(w.1+w.2.1) * remn k c p y w / gap c,
      -lam3 k c * w.2.2 * remn k c p y w) := by
  have he (r : ℝ) : E (mu k c) y * E (r-mu k c) y = E r y := by
    rw [← Eadd, show mu k c + (r-mu k c) = r by ring]
  have he' := he (lam2 c + lam3 k c)
  rw [Eadd (lam2 c) (lam3 k c)] at he'
  have h (u v : ℝ) :
      E (mu k c) y * (E (lam2 c - mu k c) y * u + E (lam3 k c - mu k c) y * v -
        E (lam2 c + lam3 k c - mu k c) y * u * v) =
      E (lam2 c) y * u + E (lam3 k c) y * v - E (lam2 c) y * u * (E (lam3 k c) y * v) := by
    linear_combination u * he (lam2 c) + v * he (lam3 k c) - u*v * he'
  have hs := h (p.1 * (w.1+w.2.1)) (p.2*w.2.2)
  simp only [force, poly, coef, min_eq_left hy, Prod.smul_mk, smul_eq_mul, remn]
  apply Prod.ext
  · dsimp
    linear_combination (-(w.1+w.2.1) / gap c) * hs
  · dsimp
    linear_combination (-lam3 k c * w.2.2) * hs

lemma load_cont (k c : ℝ) (p : Pair) (hv : Continuous v) : Continuous (loadF k c p v) := by
  unfold loadF force
  have h1 : Continuous (fun y => coef k c y) := by unfold coef E; fun_prop
  have h2 : Continuous (fun z : State × Pair × State => poly k c z) := by unfold poly; fun_prop
  have h3 : Continuous (fun y => (coef k c y, p, v y)) :=
    h1.prodMk (continuous_const.prodMk hv)
  have hpoly : Continuous (fun y => poly k c (coef k c y, p, v y)) := h2.comp h3
  have hE : Continuous (fun y => E (mu k c) y) := by unfold E; fun_prop
  exact hE.smul hpoly

lemma coef_bound (P : Par k c) (y : ℝ) : ‖coef k c y‖ ≤ 1 := by
  have hb {r : ℝ} (h : mu k c ≤ r) : |E (r - mu k c) (min y 0)| ≤ 1 := by
    rw [abs_of_pos (Epos _ _)]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (min_le_right _ _))
  exact state_norm.mpr ⟨hb (min_le_left _ _), hb (min_le_right _ _),
    hb ((min_le_left _ _).trans (le_add_of_nonneg_right P.dpos.le))⟩

structure Bound (k c R K : ℝ) : Prop where
  big : 1 ≤ R
  pos : 0 < K
  lip : ∀ (p q : Pair) (w z : State) (y : ℝ), ‖p‖ ≤ 1 → ‖q‖ ≤ 1 → ‖w‖ ≤ R → ‖z‖ ≤ R →
    dist (force k c p y w) (force k c q y z) ≤
      K * max (dist p q) (dist w z) * E (mu k c) y

lemma getBound (P : Par k c) {R : ℝ} (hR : 1 ≤ R) : ∃ K, Bound k c R K := by
  have hd : ContDiff ℝ 1 (poly k c) := by unfold poly; fun_prop
  obtain ⟨L,hL⟩ := hd.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : State × Pair × State) R) (isCompact_closedBall _ _)
  refine ⟨(L:ℝ) + 1, hR, by positivity, ?_⟩
  intro p q w z y hp hq hw hz
  have mem (p : Pair) (w : State) (hp : ‖p‖ ≤ 1) (hw : ‖w‖ ≤ R) :
      (coef k c y,p,w) ∈ closedBall (0 : State × Pair × State) R := by
    rw [mem_closedBall, dist_zero_right]
    exact max_le ((coef_bound P y).trans hR) (max_le (hp.trans hR) hw)
  have h := hL.dist_le_mul _ (mem p w hp hw) _ (mem q z hq hz)
  have hdist : dist (coef k c y,p,w) (coef k c y,q,z) = max (dist p q) (dist w z) := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Prod.dist_eq]
  rw [hdist] at h
  rw [force, force, dist_smul₀, Real.norm_eq_abs, abs_of_pos (Epos _ _), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (h.trans (mul_le_mul_of_nonneg_right (by linarith) (le_max_of_le_left dist_nonneg)))
    (Epos _ _).le

variable {R K T : ℝ} {p q : Pair}

lemma Bound.size (b : Bound k c R K) (hp : ‖p‖ ≤ 1)
    (hv : ∀ y, ‖v y‖ ≤ R) (y : ℝ) : ‖loadF k c p v y‖ ≤ K * R * E (mu k c) y := by
  have hR : 0 ≤ R := zero_le_one.trans b.big
  have hz : force k c p y 0 = 0 := by simp [force, poly]
  have h := b.lip p p (v y) 0 y hp hp (hv y) (by simpa using hR)
  rw [hz, dist_zero_right, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hv y) b.pos.le) (Epos _ _).le)

def response (c : ℝ) (f : ℝ → Pair) (y : ℝ) : State :=
  (green 0 (fun t => (f t).1) y, -green (gap c) (fun t => (f t).1) y,
    green 0 (fun t => (f t).2) y)

def lin (c : ℝ) (z : State) (w : Pair) : State :=
  (w.1, -w.1 - gap c * z.2.1, w.2)

section Response

variable {f g : ℝ → Pair} {H m : ℝ}

lemma pair_bound {w : Pair} (hw : ‖w‖ ≤ H) : |w.1| ≤ H ∧ |w.2| ≤ H := by
  simpa only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] using hw

lemma resp_der (P : Par k c) (hm : 0 < m) (hfc : Continuous f)
    (hf : ∀ y, ‖f y‖ ≤ H * E m y) (y : ℝ) :
    HasDerivAt (response c f) (lin c (response c f y) (f y)) y := by
  have h1 := green_der (r := 0) le_rfl hm hfc.fst (fun s => (pair_bound (hf s)).1) y
  have h2 := green_der P.gpos.le hm hfc.fst (fun s => (pair_bound (hf s)).1) y
  have h3 := green_der (r := 0) le_rfl hm hfc.snd (fun s => (pair_bound (hf s)).2) y
  refine (h1.prodMk (h2.neg.prodMk h3)).congr_deriv ?_
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [lin, response] <;> ring

lemma resp_bound (P : Par k c) (hm : 0 < m) (hH : 0 ≤ H)
    (hf : ∀ y, ‖f y‖ ≤ H * E m y) (y : ℝ) :
    ‖response c f y‖ ≤ H / m * E m y := by
  refine state_norm.mpr ⟨green_bound (r := 0) le_rfl hm hH
    (fun s => (pair_bound (hf s)).1) y, ?_, green_bound (r := 0) le_rfl hm hH
    (fun s => (pair_bound (hf s)).2) y⟩
  simp only [response, abs_neg]
  exact green_bound P.gpos.le hm hH (fun s => (pair_bound (hf s)).1) y

lemma resp_sub (P : Par k c) (hm : 0 < m) (hfc : Continuous f) (hgc : Continuous g)
    (hf : ∀ y, ‖f y‖ ≤ H * E m y) (hg : ∀ y, ‖g y‖ ≤ H * E m y) (y : ℝ) :
    response c f y - response c g y = response c (fun s => f s - g s) y := by
  have h1 := green_sub (r := 0) le_rfl hm hfc.fst hgc.fst
    (fun s => (pair_bound (hf s)).1) (fun s => (pair_bound (hg s)).1) y
  have h2 := green_sub P.gpos.le hm hfc.fst hgc.fst
    (fun s => (pair_bound (hf s)).1) (fun s => (pair_bound (hg s)).1) y
  have h3 := green_sub (r := 0) le_rfl hm hfc.snd hgc.snd
    (fun s => (pair_bound (hf s)).2) (fun s => (pair_bound (hg s)).2) y
  ext <;> simp only [response, Prod.fst_sub, Prod.snd_sub, ← h1, ← h2, ← h3] <;> ring

end Response

def resp (k c : ℝ) (p : Pair) (v : Curve) :=
  response c (loadF k c p v)

lemma resp_lip (P : Par k c) (b : Bound k c R K)
    (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1)
    (hu : Continuous u) (hv : Continuous v)
    (huR : ∀ s, ‖u s‖ ≤ R) (hvR : ∀ s, ‖v s‖ ≤ R)
    {δ : ℝ} (hδ : dist p q ≤ δ) (hd : ∀ s, dist (u s) (v s) ≤ δ) (y : ℝ) :
    dist (resp k c p u y) (resp k c q v y) ≤ K / mu k c * E (mu k c) y * δ := by
  have hn := dist_nonneg.trans hδ
  have hl (s : ℝ) :
      ‖loadF k c p u s - loadF k c q v s‖ ≤ K * δ * E (mu k c) s := by
    rw [← dist_eq_norm]
    exact (b.lip p q _ _ s hp hq (huR s) (hvR s)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (max_le hδ (hd s)) b.pos.le) (Epos _ _).le)
  rw [dist_eq_norm, resp, resp,
    resp_sub P P.mupos (load_cont _ _ _ hu) (load_cont _ _ _ hv)
      (b.size hp huR) (b.size hq hvR)]
  exact (resp_bound P P.mupos (mul_nonneg b.pos.le hn)
    (f := fun s => loadF k c p u s - loadF k c q v s) hl y).trans_eq (by ring)

lemma small_time (P : Par k c) (K : ℝ) :
    ∃ T : ℝ, T ≤ 0 ∧ ∀ y ≤ T, K / mu k c * E (mu k c) y ≤ 1/8 := by
  have ht := (Ebot P.mupos).const_mul (K / mu k c)
  obtain ⟨T,hT⟩ := eventually_atBot.1
    ((ht.eventually (gt_mem_nhds (show K / mu k c * 0 < 1/8 by norm_num))).and
      (eventually_le_atBot (0:ℝ)))
  exact ⟨T,(hT T le_rfl).2,fun y hy => (hT y hy).1.le⟩

def base : State := (1,0,1)
abbrev UnitP := Icc (0:ℝ) 1
def amps (s : UnitP) : Pair := (1-s.val,s.val)

lemma amps_bound (s : UnitP) : ‖amps s‖ ≤ 1 := by
  rcases s.property with ⟨h,g⟩
  simp only [amps, Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
  constructor <;> constructor <;> linarith

lemma amps_dist (s t : UnitP) : dist (amps s) (amps t) ≤ dist s t := by
  change dist (amps s) (amps t) ≤ dist (s:ℝ) (t:ℝ)
  simp only [amps, Prod.dist_eq, Real.dist_eq, max_le_iff]
  rw [show 1-(s:ℝ)-(1-(t:ℝ)) = -((s:ℝ)-(t:ℝ)) by ring, abs_neg]
  exact ⟨le_rfl,le_rfl⟩

abbrev BC := ℝ →ᵇ State
abbrev Bowl := ↥(closedBall (0 : BC) 2)
def valB (f : Bowl) : Curve := (f.val : BC)

lemma valB_cont (f : Bowl) : Continuous (valB f) := f.val.continuous
lemma valB_size (f : Bowl) (y : ℝ) : ‖valB f y‖ ≤ 2 := by
  have h := f.property
  rw [mem_closedBall, dist_zero_right] at h
  exact (BoundedContinuousFunction.norm_coe_le_norm f.val y).trans h
lemma valB_dist (f g : Bowl) (y : ℝ) : dist (valB f y) (valB g y) ≤ dist f g :=
  BoundedContinuousFunction.dist_coe_le_dist (f := f.val) (g := g.val) y

def step (k c T : ℝ) (s : UnitP) (f : Bowl) (y : ℝ) : State :=
  base + resp k c (amps s) (valB f) (min y T)

lemma normalized_family (P : Par k c) :
    ∃ T H : ℝ, T ≤ 0 ∧ 0 < H ∧ ∃ f : UnitP → Curve,
      (∀ y, Continuous (fun s => f s y)) ∧
      ∀ (s : UnitP) (y : ℝ), y < T →
        dist (f s y) base ≤ H * E (mu k c) y ∧ dist (f s y) base ≤ 1/4 ∧
        HasDerivAt (f s) (lin c (f s y) (force k c (amps s) y (f s y))) y := by
  obtain ⟨K,b⟩ := getBound P (R := 2) (by norm_num)
  obtain ⟨T,hT,ht⟩ := small_time P K
  have hr (s : UnitP) (f : Bowl) (y : ℝ) :
      ‖resp k c (amps s) (valB f) y‖ ≤ K * 2 / mu k c * E (mu k c) y :=
    resp_bound P P.mupos (mul_nonneg b.pos.le (by norm_num))
      (b.size (amps_bound s) (valB_size f)) y
  have hs (s : UnitP) (f : Bowl) (y : ℝ) : dist (step k c T s f y) base ≤ 1/4 := by
    rw [step, dist_eq_norm, add_sub_cancel_left]
    refine (hr s f _).trans ?_
    rw [show K * 2 / mu k c * E (mu k c) (min y T) =
        2 * (K / mu k c * E (mu k c) (min y T)) by ring]
    linarith only [ht (min y T) (min_le_right _ _)]
  have hc (s : UnitP) (f : Bowl) : Continuous (step k c T s f) := by
    have hresp : Continuous (resp k c (amps s) (valB f)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (resp_der P P.mupos (load_cont _ _ _ (valB_cont f))
          (b.size (amps_bound s) (valB_size f)) y).continuousAt
    exact continuous_const.add (hresp.comp (continuous_id.min continuous_const))
  have hn (s : UnitP) (f : Bowl) (y : ℝ) : ‖step k c T s f y‖ ≤ 2 := by
    have hb : dist base 0 = 1 := by simp [base, dist_zero_right, Prod.norm_def]
    rw [← dist_zero_right]
    exact (dist_triangle _ base _).trans (by linarith [hs s f y])
  let op (s : UnitP) (f : Bowl) : Bowl :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ (hc s f) 2 (hn s f), by
      rw [mem_closedBall, dist_zero_right]
      exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le (hc s f)
        (by norm_num) (hn s f)⟩
  have hop (s t : UnitP) (f g : Bowl) {δ : ℝ}
      (hst : dist s t ≤ δ) (hfg : dist f g ≤ δ) :
      dist (op s f) (op t g) ≤ (1/2:ℝ) * δ := by
    have hδ := dist_nonneg.trans hfg
    change dist (op s f).val (op t g).val ≤ _
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun y => ?_
    change dist (step k c T s f y) (step k c T t g y) ≤ _
    rw [step, step, dist_add_left]
    exact (resp_lip P b (amps_bound s) (amps_bound t)
      (valB_cont f) (valB_cont g) (valB_size f) (valB_size g)
      ((amps_dist s t).trans hst) (fun x => (valB_dist f g x).trans hfg) _).trans
      (mul_le_mul_of_nonneg_right ((ht _ (min_le_right _ T)).trans (by norm_num)) hδ)
  have hop' (s : UnitP) : ContractingWith (1/2) (op s) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
    simpa using! hop s s f g (δ := dist f g) (by simp) le_rfl
  letI : CompleteSpace Bowl := isClosed_closedBall.isComplete.completeSpace_coe
  letI : Nonempty Bowl := ⟨⟨0,mem_closedBall_self (by norm_num)⟩⟩
  let V (s : UnitP) := ContractingWith.fixedPoint (op s) (hop' s)
  have hv (s : UnitP) : op s (V s) = V s := (hop' s).fixedPoint_isFixedPt
  have he (s : UnitP) (y : ℝ) : valB (V s) y = step k c T s (V s) y :=
    congrArg (fun f => valB f y) (hv s).symm
  have hLip (y : ℝ) : LipschitzWith 1 (fun s => valB (V s) y) := by
    refine LipschitzWith.mk_one fun s t => (valB_dist _ _ _).trans ?_
    have hh := (hop' s).fixedPoint_lipschitz_in_map (hop' t) (C := 1/2 * dist s t)
      (fun f => hop s t f f le_rfl (by simp))
    norm_num at hh
    exact hh.trans (by linarith)
  refine ⟨T,K*2/mu k c,hT,div_pos (mul_pos b.pos (by norm_num)) P.mupos,
    fun s => valB (V s),fun y => (hLip y).continuous,?_⟩
  intro s y hy
  refine ⟨?_, ?_, ?_⟩
  · change dist (valB (V s) y) base ≤ _
    rw [he, step, min_eq_left hy.le, dist_eq_norm, add_sub_cancel_left]
    exact hr s (V s) y
  · change dist (valB (V s) y) base ≤ _
    rw [he]
    exact hs s (V s) y
  · have hd := resp_der P P.mupos (load_cont _ _ _ (valB_cont (V s)))
      (b.size (amps_bound s) (valB_size (V s))) y
    have hh := hd.const_add base
    have eq : valB (V s) =ᶠ[𝓝 y] fun x => base + resp k c (amps s) (valB (V s)) x := by
      filter_upwards [gt_mem_nhds hy] with x hx
      rw [he s x, step, min_eq_left hx.le]
    refine (hh.congr_of_eventuallyEq eq).congr_deriv ?_
    have hv2 : (valB (V s) y).2.1 = (resp k c (amps s) (valB (V s)) y).2.1 := by
      rw [eq.eq_of_nhds]
      simp [base]
    simp only [lin, hv2, loadF, resp]

def raw (k c : ℝ) (p : Pair) (v : Curve) (y : ℝ) : State :=
  (1 - p.1 * E (lam2 c) y * ((v y).1 + (v y).2.1),
   -(p.1 * E (lam2 c) y * (lam2 c * (v y).1 - a c * (v y).2.1)),
   p.2 * E (lam3 k c) y * (v y).2.2)

lemma raw_der (P : Par k c) (hy : y ≤ 0)
    (hd : HasDerivAt v (lin c (v y) (force k c p y (v y))) y) :
    HasDerivAt (raw k c p v) (odeRHS k c (raw k c p v y)) y := by
  rw [force_eq hy] at hd
  let F := -((v y).1+(v y).2.1) * remn k c p y (v y) / gap c
  have hu : HasDerivAt (fun s => (v s).1) F y := proj1 hd
  have hv : HasDerivAt (fun s => (v s).2.1) (-F-gap c*(v y).2.1) y := proj1 (proj2 hd)
  have hz : HasDerivAt (fun s => (v s).2.2)
      (-lam3 k c * (v y).2.2 * remn k c p y (v y)) y := proj2 (proj2 hd)
  have hl := (Eder (lam2 c) y).const_mul p.1
  have hq := (hl.mul ((hu.const_mul (lam2 c)).sub (hv.const_mul (a c)))).neg
  have hn := (hl.mul (hu.add hv)).const_sub 1
  have hm := ((Eder (lam3 k c) y).const_mul p.2).mul hz
  have he : gap c * F = -((v y).1+(v y).2.1) * remn k c p y (v y) :=
    mul_div_cancel₀ _ P.gpos.ne'
  refine (hn.prodMk (hq.prodMk hm)).congr_deriv ?_
  simp only [odeRHS, raw, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp [gap, a]; ring
  · dsimp
    have hL := eig c
    unfold remn gap a at he
    unfold a at hL
    unfold gap a
    linear_combination
      -p.1 * E (lam2 c) y * ((v y).1+(v y).2.1) * hL - p.1 * E (lam2 c) y * he
  · dsimp [remn, lam3]; ring

lemma raw_box (P : Par k c) (s : UnitP) (h : dist (v y) base ≤ 1/4)
    (hl : E (lam2 c) y ≤ 1/4) (hd : E (lam3 k c) y ≤ 1/4)
    (hg : gap c * E (lam2 c) y ≤ 1/4) :
    box c (raw k c (amps s) v y) = raw k c (amps s) v y := by
  obtain ⟨hu,hv,hz⟩ := state_dist.mp h
  simp only [base, sub_zero, abs_le] at hu hv hz
  have ha := s.property.1
  have hb := s.property.2
  have he := Epos (lam2 c) y
  have he' := Epos (lam3 k c) y
  have hx : 0 ≤ (1-s.val)*E (lam2 c) y := mul_nonneg (sub_nonneg.mpr hb) he.le
  have hx' : (1-s.val)*E (lam2 c) y ≤ E (lam2 c) y :=
    mul_le_of_le_one_left he.le (sub_le_self _ ha)
  have hw : 0 ≤ (v y).1+(v y).2.1 := by linarith
  have hw' : (v y).1+(v y).2.1 ≤ 2 := by linarith
  have hq : |lam2 c * (v y).1 - a c * (v y).2.1| ≤ 2 * gap c := by
    have hu' : |(v y).1| ≤ 2 := abs_le.mpr (by constructor <;> linarith only [hu])
    have hv' : |(v y).2.1| ≤ 2 := abs_le.mpr (by constructor <;> linarith only [hv])
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos P.lpos,abs_of_pos P.apos]
    exact (add_le_add (mul_le_mul_of_nonneg_left hu' P.lpos.le)
      (mul_le_mul_of_nonneg_left hv' P.apos.le)).trans_eq (by unfold gap; ring)
  apply box_id
  · change 0 ≤ 1 - (1-s.val) * E (lam2 c) y * ((v y).1+(v y).2.1)
    exact sub_nonneg.mpr ((mul_le_mul hx' hw' hw he.le).trans (by linarith))
  · exact sub_le_self _ (mul_nonneg hx hw)
  · simp only [raw, amps, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr hb),
      abs_of_pos he]
    exact (mul_le_mul hx' hq (abs_nonneg _) he.le).trans (by linarith [P.cap_lt])
  · exact mul_nonneg (mul_nonneg ha he'.le) (show 0 ≤ (v y).2.2 by linarith only [hz])
  · have ht : s.val * E (lam3 k c) y ≤ E (lam3 k c) y :=
      mul_le_of_le_one_left he'.le hb
    exact (mul_le_mul ht (show (v y).2.2 ≤ 2 by linarith)
      (by linarith) he'.le).trans (by linarith)

lemma raw_error (P : Par k c) (s : UnitP) {H : ℝ} (hH : 0 < H)
    (h : dist (v y) base ≤ H * E (mu k c) y) :
    let z := raw k c (amps s) v y
    let C := (gap c + 2) * H
    |z.1 - (1 - (1-s.val) * E (lam2 c) y)| ≤ C * E (lam2 c + mu k c) y ∧
    |z.2.1 - (-lam2 c * ((1-s.val) * E (lam2 c) y))| ≤ C * E (lam2 c + mu k c) y ∧
    |z.2.2 - s.val * E (lam3 k c) y| ≤ C * E (lam3 k c + mu k c) y := by
  obtain ⟨hu,hv,hz⟩ := state_dist.mp h
  simp only [base, sub_zero] at hu hv hz
  have hE := mul_pos hH (Epos (mu k c) y)
  have hx : |(1-s.val)*E (lam2 c) y| ≤ E (lam2 c) y := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr s.property.2), abs_of_pos (Epos _ _)]
    exact mul_le_of_le_one_left (Epos _ _).le (sub_le_self _ s.property.1)
  have hm : |s.val*E (lam3 k c) y| ≤ E (lam3 k c) y := by
    rw [abs_mul, abs_of_nonneg s.property.1, abs_of_pos (Epos _ _)]
    exact mul_le_of_le_one_left (Epos _ _).le s.property.2
  have hu' := (abs_add_le ((v y).1-1) (v y).2.1).trans (add_le_add hu hv)
  have hq : |lam2 c * ((v y).1-1) - a c * (v y).2.1| ≤ gap c * (H * E (mu k c) y) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos P.lpos, abs_of_pos P.apos]
    exact (add_le_add (mul_le_mul_of_nonneg_left hu P.lpos.le)
      (mul_le_mul_of_nonneg_left hv P.apos.le)).trans_eq (by unfold gap; ring)
  dsimp only [raw, amps]
  rw [Eadd, Eadd (lam3 k c)]
  refine ⟨?_,?_,?_⟩
  · rw [show 1 - (1-s.val)*E (lam2 c) y*((v y).1+(v y).2.1) -
        (1-(1-s.val)*E (lam2 c) y) =
        -((1-s.val)*E (lam2 c) y) * (((v y).1-1)+(v y).2.1) by ring,
        abs_mul, abs_neg]
    exact (mul_le_mul hx hu' (abs_nonneg _) (Epos _ _).le).trans
      (by linarith [mul_pos P.gpos (mul_pos (Epos (lam2 c) y) hE)])
  · rw [show -((1-s.val)*E (lam2 c) y*(lam2 c*(v y).1-a c*(v y).2.1)) -
        -lam2 c * ((1-s.val)*E (lam2 c) y) =
        -((1-s.val)*E (lam2 c) y) * (lam2 c*((v y).1-1)-a c*(v y).2.1) by ring,
        abs_mul, abs_neg]
    exact (mul_le_mul hx hq (abs_nonneg _) (Epos _ _).le).trans
      (by linarith [mul_pos (Epos (lam2 c) y) hE])
  · rw [← mul_sub_one, abs_mul]
    exact (mul_le_mul hm hz (abs_nonneg _) (Epos _ _).le).trans
      (by linarith [mul_pos (add_pos P.gpos zero_lt_one) (mul_pos (Epos (lam3 k c) y) hE)])

def loP : UnitP := ⟨0, left_mem_Icc.mpr zero_le_one⟩
def hiP : UnitP := ⟨1, right_mem_Icc.mpr zero_le_one⟩

structure Family (k c : ℝ) where
  path : UnitP → Curve
  cont : ∀ y, Continuous (fun s => path s y)
  runs : ∀ s, Runs k c (path s)
  tail : ∀ s, Tail k c (1-s.val) s.val (path s)
  early : ∀ s, ∀ᶠ y in atBot, HasDerivAt (path s) (odeRHS k c (path s y)) y
  left : ∀ᶠ y in atBot, M (path loP) y = 0
  right : ∀ᶠ y in atBot, N (path hiP) y = 1 ∧ Q (path hiP) y = 0

lemma family_exists (P : Par k c) : Nonempty (Family k c) := by
  obtain ⟨T,H,hT,hH,f,hc,hf⟩ := normalized_family P
  have hsmall : ∀ᶠ y in atBot, y < T ∧ E (lam2 c) y ≤ 1/4 ∧ E (lam3 k c) y ≤ 1/4 ∧
      gap c * E (lam2 c) y ≤ 1/4 := by
    filter_upwards [eventually_lt_atBot T,
      (Ebot P.lpos).eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)),
      (Ebot P.dpos).eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)),
      ((Ebot P.lpos).const_mul (gap c)).eventually
        (gt_mem_nhds (show gap c * 0 < 1/4 by norm_num))] with y hy hl hd hg
    exact ⟨hy,hl.le,hd.le,hg.le⟩
  obtain ⟨b,hb⟩ := eventually_atBot.mp hsmall
  let g (s : UnitP) := raw k c (amps s) (f s)
  have hgc (y : ℝ) : Continuous (fun s => g s y) := by
    have hh := hc y
    unfold g raw amps
    fun_prop
  have hd (s : UnitP) (y : ℝ) (hy : y < b) :
      HasDerivAt (g s) (cut k c (g s y)) y := by
    obtain ⟨ht,hl,hd,hg⟩ := hb y hy.le
    obtain ⟨_,he,hf'⟩ := hf s y ht
    unfold cut g
    rw [raw_box P s he hl hd hg]
    exact raw_der P (ht.le.trans hT) hf'
  choose F hF hD using fun s => bounded_ivp P (b-1) (g s (b-1))
  have eq (s : UnitP) (y : ℝ) (hy : y < b) : F s y = g s y :=
    agrees_left P (hD s) (hd s) (by linarith : b-1 < b) (hF s) hy
  refine ⟨⟨F,?_,hD,?_,?_,?_,?_⟩⟩
  · intro y
    by_cases hy : y < b
    · rw [show (fun s => F s y) = fun s => g s y from funext (fun s => eq s y hy)]
      exact hgc y
    obtain ⟨L,_,hL,_⟩ := cut_bounds P
    apply continuous_iff_continuousAt.mpr
    intro s
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have ht : Tendsto (fun t => dist (g t (b-1)) (g s (b-1)) *
        Real.exp (L * (y-(b-1)))) (𝓝 s) (𝓝 0) := by
      simpa only [dist_self, zero_mul] using
        (((hgc (b-1)).tendsto s).dist
          (tendsto_const_nhds (x := g s (b-1)))).mul_const (Real.exp (L * (y-(b-1))))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => dist_nonneg) fun t => ?_
    have e := Runs.dist_le hL (hD t) (hD s) (by linarith : b-1 ≤ y)
    rw [hF t,hF s] at e
    exact e
  · intro s
    refine ⟨(gap c+2)*H,b-1,fun y hy => ?_⟩
    have hlt : y < b := by linarith
    have he := (hf s y (hb y hlt.le).1).1
    simp only [N, M, eq s y hlt]
    exact raw_error P s hH he
  · intro s
    filter_upwards [eventually_lt_atBot b] with y hy
    obtain ⟨ht,hl,hd',hg⟩ := hb y hy.le
    refine (hD s y).congr_deriv ?_
    rw [cut,eq s y hy]
    unfold g
    rw [raw_box P s (hf s y ht).2.1 hl hd' hg]
  · filter_upwards [eventually_lt_atBot b] with y hy
    rw [M, eq loP y hy]
    simp [g, raw, amps, loP]
  · filter_upwards [eventually_lt_atBot b] with y hy
    simp only [N, Q, eq hiP y hy]
    simp [g, raw, amps, hiP]

-- Extract the ratios, without differentiating a remainder.
lemma ratio_tendsto {r m H z : ℝ} {f : ℝ → ℝ} (hm : 0 < m)
    (h : ∀ᶠ y in atBot, |f y - z * E r y| ≤ H * E (r+m) y) :
    Tendsto (fun y => f y / E r y) atBot (𝓝 z) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto (fun y => H * E m y) atBot (𝓝 0) := by
    simpa using (Ebot hm).const_mul H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [h] with y hy
  rw [Real.dist_eq, div_sub' (Epos r y).ne', mul_comm (E r y) z, abs_div, abs_of_pos (Epos _ _)]
  rw [Eadd] at hy
  exact (div_le_iff₀ (Epos _ _)).mpr (hy.trans_eq (by ring))

structure Limits (k c A D : ℝ) (u : Curve) : Prop where
  x : Tendsto (fun y => X u y / E (lam2 c) y) atBot (𝓝 A)
  q : Tendsto (fun y => Q u y / E (lam2 c) y) atBot (𝓝 (lam2 c * A))
  z : Tendsto (fun y => M u y / E (lam3 k c) y) atBot (𝓝 D)
  n0 : Tendsto (N u) atBot (𝓝 1)
  q0 : Tendsto (Q u) atBot (𝓝 0)
  m0 : Tendsto (M u) atBot (𝓝 0)

lemma Tail.limits (h : Tail k c A D u) (P : Par k c) : Limits k c A D u := by
  obtain ⟨C,T,h⟩ := h
  have hx : Tendsto (fun y => X u y / E (lam2 c) y) atBot (𝓝 A) := by
    refine ratio_tendsto (H := C) P.mupos ?_
    filter_upwards [eventually_le_atBot T] with y hy
    rw [show X u y - A * E (lam2 c) y = -(N u y - (1-A*E (lam2 c) y)) by unfold X; ring,
      abs_neg]
    exact (h y hy).1
  have hq : Tendsto (fun y => Q u y / E (lam2 c) y) atBot (𝓝 (lam2 c * A)) := by
    refine ratio_tendsto (H := C) P.mupos ?_
    filter_upwards [eventually_le_atBot T] with y hy
    rw [show Q u y - lam2 c * A * E (lam2 c) y =
      -((u y).2.1 - -lam2 c * (A * E (lam2 c) y)) by unfold Q; ring, abs_neg]
    exact (h y hy).2.1
  have hm : Tendsto (fun y => M u y / E (lam3 k c) y) atBot (𝓝 D) := by
    refine ratio_tendsto (H := C) P.mupos ?_
    filter_upwards [eventually_le_atBot T] with y hy
    exact (h y hy).2.2
  refine ⟨hx,hq,hm,?_,?_,?_⟩
  · simpa only [div_mul_cancel₀ _ (Epos _ _).ne', mul_zero, sub_zero, X, sub_sub_cancel] using
      (hx.mul (Ebot P.lpos)).const_sub 1
  · simpa only [div_mul_cancel₀ _ (Epos _ _).ne', mul_zero] using hq.mul (Ebot P.lpos)
  · simpa only [div_mul_cancel₀ _ (Epos _ _).ne', mul_zero] using hm.mul (Ebot P.dpos)

-- Uniqueness at the singular endpoint. Here no division by either amplitude occurs.
lemma green_recover {r m z H : ℝ} {f g : ℝ → ℝ} (hr : 0 ≤ r) (hm : 0 < m)
    (hfc : Continuous f) (hf : ∀ s, |f s| ≤ H * E m s)
    (hg : Tendsto g atBot (𝓝 z)) (hz : r = 0 ∨ z = 0)
    (hd : ∀ s ≤ y, HasDerivAt g (f s - r*g s) s) : g y = z + green r f y := by
  have hl : Tendsto (fun s => E r s * g s) atBot (𝓝 z) := by
    rcases hr.eq_or_lt with h|h
    · subst r; simpa [E] using hg
    · have e := hz.resolve_left h.ne'
      subst z
      simpa using (Ebot h).mul hg
  have he (s : ℝ) (hs : s ∈ Iic y) :
      HasDerivAt (fun t => E r t * g t) (E r s * f s) s :=
    ((Eder r s).mul (hd s hs)).congr_deriv (by ring)
  rw [green, integral_Iic_of_hasDerivAt_of_tendsto' he (kernel_int hr hm hfc hf y) hl]
  rcases hz with hr|hz
  · subst r; simp only [E,neg_zero,zero_mul,Real.exp_zero,one_mul]; ring
  · subst z
    linear_combination -g y * Eneg r y

def coord (k c : ℝ) (u : Curve) (y : ℝ) : State :=
  let x := X u y / E (lam2 c) y
  let q := Q u y / E (lam2 c) y
  ((q + a c*x)/gap c, (lam2 c*x-q)/gap c, M u y/E (lam3 k c) y)

lemma coord_lim (P : Par k c) (h : Tail k c A D u) :
    Tendsto (coord k c u) atBot (𝓝 (A,0,D)) := by
  have hL := h.limits P
  have h1 := (hL.q.add (hL.x.const_mul (a c))).div_const (gap c)
  have h2 := ((hL.x.const_mul (lam2 c)).sub hL.q).div_const (gap c)
  rw [show (lam2 c * A + a c * A) / gap c = A from
    (div_eq_iff P.gpos.ne').mpr (by unfold gap; ring)] at h1
  rw [sub_self, zero_div] at h2
  exact h1.prodMk_nhds (h2.prodMk_nhds hL.z)

lemma coord_x (P : Par k c) (u : Curve) (y : ℝ) :
    (coord k c u y).1 + (coord k c u y).2.1 = X u y / E (lam2 c) y := by
  dsimp only [coord]
  rw [← add_div]
  exact (div_eq_iff P.gpos.ne').mpr (by unfold gap; ring)

lemma coord_inv (P : Par k c) (u : Curve) (y : ℝ) :
    raw k c (1,1) (coord k c u) y = u y := by
  have he := (Epos (lam2 c) y).ne'
  have hm := (Epos (lam3 k c) y).ne'
  have hg := P.gpos.ne'
  have hq : lam2 c * (coord k c u y).1 - a c * (coord k c u y).2.1 =
      Q u y / E (lam2 c) y := by
    dsimp only [coord]
    rw [← mul_div_assoc (lam2 c) _ (gap c), ← mul_div_assoc (a c) _ (gap c), ← sub_div]
    exact (div_eq_iff hg).mpr (by unfold gap; ring)
  simp only [raw, coord_x P, hq, one_mul, mul_div_cancel₀ _ he]
  simp [coord, X, Q, N, M, mul_div_cancel₀ _ hm]

lemma deriv_parts (h : HasDerivAt u (odeRHS k c (u y)) y) :
    HasDerivAt (N u) (-Q u y) y ∧
    HasDerivAt (Q u) (X u y * N u y * (1 - M u y) - c * Q u y) y ∧
    HasDerivAt (M u) (lam3 k c * M u y * (1-M u y) * N u y) y := by
  refine ⟨(proj1 h).congr_deriv (by simp [odeRHS, Q]), ?_,proj2 (proj2 h)⟩
  exact (proj1 (proj2 h)).neg.congr_deriv (by simp only [odeRHS, X, Q, N, M]; ring)

lemma coord_der (P : Par k c) (hy : y ≤ 0)
    (h : HasDerivAt u (odeRHS k c (u y)) y) :
    HasDerivAt (coord k c u)
      (lin c (coord k c u y) (force k c (1,1) y (coord k c u y))) y := by
  obtain ⟨hn,hq,hm⟩ := deriv_parts h
  let x := fun s => X u s / E (lam2 c) s
  let q := fun s => Q u s / E (lam2 c) s
  let z := fun s => M u s / E (lam3 k c) s
  let S := X u y + M u y - X u y * M u y
  have he := (Epos (lam2 c) y).ne'
  have he' := (Epos (lam3 k c) y).ne'
  have hx : HasDerivAt x (q y-lam2 c*x y) y := by
    refine ((hn.const_sub 1).div (Eder _ y) he).congr_deriv ?_
    dsimp only [q,x,X]
    field_simp <;> ring
  have hq' : HasDerivAt q (x y * (1-S) - a c*q y) y := by
    refine (hq.div (Eder _ y) he).congr_deriv ?_
    dsimp only [x,q,S,X,a]
    field_simp <;> ring
  have hz : HasDerivAt z (-lam3 k c * z y * S) y := by
    refine (hm.div (Eder _ y) he').congr_deriv ?_
    dsimp only [z,S,X]
    field_simp <;> ring
  have h1 := (hq'.add (hx.const_mul (a c))).div_const (gap c)
  have h2 := ((hx.const_mul (lam2 c)).sub hq').div_const (gap c)
  have hs : remn k c (1,1) y (coord k c u y) = S := by
    simp only [remn, coord_x P, one_mul, mul_div_cancel₀ _ he]
    simp only [coord, mul_div_cancel₀ _ he', S]
  refine (h1.prodMk (h2.prodMk hz)).congr_deriv ?_
  rw [force_eq hy, coord_x P, hs]
  change ((x y*(1-S)-a c*q y + a c*(q y-lam2 c*x y))/gap c,
    (lam2 c*(q y-lam2 c*x y)-(x y*(1-S)-a c*q y))/gap c, -lam3 k c*z y*S) =
    (-x y*S/gap c, -(-x y*S/gap c) - gap c*((lam2 c*x y-q y)/gap c),-lam3 k c*z y*S)
  rw [mul_div_cancel₀ _ P.gpos.ne']
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · dsimp only
    congr 1
    linear_combination -x y * eig c
  · dsimp only
    rw [← neg_div, div_sub' P.gpos.ne']
    congr 1
    unfold gap
    linear_combination x y * eig c

lemma recover_response (P : Par k c) (b : Bound k c R K)
    (hv : Continuous v) (hR : ∀ s, ‖v s‖ ≤ R) (ht : Tendsto u atBot (𝓝 (A,0,D)))
    (hd : ∀ s ≤ y, HasDerivAt u (lin c (u s) (loadF k c (1,1) v s)) s) :
    u y = (A,0,D) + resp k c (1,1) v y := by
  have hf := b.size (p := (1,1)) (by simp [Prod.norm_def]) hR
  have hc := load_cont k c (1,1) hv
  have h1 := green_recover (r := 0) le_rfl P.mupos hc.fst
    (fun s => (pair_bound (hf s)).1) ht.fst_nhds (Or.inl rfl)
    (y := y) (fun s hs => (proj1 (hd s hs)).congr_deriv (by simp [lin]))
  have h2 := green_recover P.gpos.le P.mupos hc.fst
    (fun s => (pair_bound (hf s)).1) ht.snd_nhds.fst_nhds.neg (Or.inr (by simp))
    (y := y) (fun s hs =>
      (proj1 (proj2 (hd s hs))).neg.congr_deriv (by simp only [lin]; ring))
  have h3 := green_recover (r := 0) le_rfl P.mupos hc.snd
    (fun s => (pair_bound (hf s)).2) ht.snd_nhds.snd_nhds (Or.inl rfl)
    (y := y) (fun s hs => (proj2 (proj2 (hd s hs))).congr_deriv (by simp [lin]))
  refine Prod.ext h1 (Prod.ext ?_ h3)
  simpa [resp, response] using! congrArg Neg.neg h2

lemma tail_unique (P : Par k c) (hu : Tail k c A D u) (hv : Tail k c A D v)
    (du : ∀ᶠ s in atBot, HasDerivAt u (odeRHS k c (u s)) s)
    (dv : ∀ᶠ s in atBot, HasDerivAt v (odeRHS k c (v s)) s) : u =ᶠ[atBot] v := by
  let W : State := (A,0,D)
  let R := ‖W‖ + 1
  have hR : 1 ≤ R := le_add_of_nonneg_left (norm_nonneg _)
  obtain ⟨K,b⟩ := getBound P hR
  obtain ⟨T,hT,hm⟩ := small_time P K
  have hl (w : Curve) (hw : Tail k c A D w) : ∀ᶠ s in atBot, ‖coord k c w s‖ ≤ R :=
    ((coord_lim P hw).norm.eventually
      (gt_mem_nhds (show ‖W‖ < R by unfold R; linarith))).mono fun _ h => h.le
  obtain ⟨t,h⟩ := eventually_atBot.mp
    (du.and (dv.and ((hl u hu).and ((hl v hv).and (eventually_le_atBot T)))))
  have extend (w : Curve) (hw : Tail k c A D w)
      (dw : ∀ s ≤ t, HasDerivAt w (odeRHS k c (w s)) s)
      (hn : ∀ s ≤ t, ‖coord k c w s‖ ≤ R) :
      ∃ F : BC, (∀ s, ‖F s‖ ≤ R) ∧ (∀ s ≤ t, F s = coord k c w s) ∧
        ∀ s, F s = W + resp k c (1,1) F (min s t) := by
    let f := fun s => coord k c w (min s t)
    have df (s : ℝ) (hs : s ≤ t) :=
      coord_der P (hs.trans (((h t le_rfl).2.2.2.2).trans hT)) (dw s hs)
    have hc : Continuous f := continuous_iff_continuousAt.mpr fun s =>
      ContinuousAt.comp (g := coord k c w) (f := fun r => min r t)
        (df (min s t) (min_le_right s t)).continuousAt
        (continuous_id.min continuous_const).continuousAt
    have hf (s : ℝ) : ‖f s‖ ≤ R := hn _ (min_le_right _ _)
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup f hc R hf,hf,?_,?_⟩
    · intro s hs
      change f s = _
      unfold f; rw [min_eq_left hs]
    · intro s
      refine recover_response P b hc hf (coord_lim P hw) (y := min s t) ?_
      intro r hr
      have hr' := hr.trans (min_le_right s t)
      simp only [loadF, f, min_eq_left hr']
      exact df r hr'
  obtain ⟨F,hF,eF,sF⟩ := extend u hu (fun s hs => (h s hs).1)
    (fun s hs => (h s hs).2.2.1)
  obtain ⟨G,hG,eG,sG⟩ := extend v hv (fun s hs => (h s hs).2.1)
    (fun s hs => (h s hs).2.2.2.1)
  have hh : dist F G ≤ 1/8 * dist F G := by
    refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun s => ?_
    rw [sF s,sG s,dist_add_left]
    have hw : ‖((1,1) : Pair)‖ ≤ 1 := by simp [Prod.norm_def]
    refine (resp_lip P b hw hw F.continuous G.continuous hF hG
      (δ := dist F G) (by simp)
      (fun y => BoundedContinuousFunction.dist_coe_le_dist y) (min s t)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (hm _ ((min_le_right s t).trans (h t le_rfl).2.2.2.2)) dist_nonneg
  have e : F = G := dist_eq_zero.mp (by linarith [dist_nonneg (x := F) (y := G)])
  filter_upwards [eventually_le_atBot t] with s hs
  have hw : coord k c u s = coord k c v s := by rw [← eF s hs, ← eG s hs,e]
  calc
    u s = raw k c (1,1) (coord k c u) s := (coord_inv P _ _).symm
    _ = raw k c (1,1) (coord k c v) s := by simp only [raw,hw]
    _ = v s := coord_inv P _ _

-- Equality propagates to the endpoint on every common left interval, without
-- assuming positivity or bounds for either original solution.
lemma tail_eqOn (P : Par k c) (hu : Tail k c A D u) (hv : Tail k c A D v)
    (du : ∀ x ≤ T, HasDerivAt u (odeRHS k c (u x)) x)
    (dv : ∀ x ≤ T, HasDerivAt v (odeRHS k c (v x)) x) : EqOn u v (Iic T) := by
  have he : ∀ᶠ x in atBot, u x = v x := tail_unique P hu hv ((eventually_le_atBot T).mono du)
    ((eventually_le_atBot T).mono dv)
  intro y hy
  change y ≤ T at hy
  obtain ⟨t,ht,hlt⟩ := (he.and (eventually_lt_atBot y)).exists
  have huc : ContinuousOn u (Icc (t-1) y) :=
    fun x hx => (du x (hx.2.trans hy)).continuousAt.continuousWithinAt
  have hvc : ContinuousOn v (Icc (t-1) y) :=
    fun x hx => (dv x (hx.2.trans hy)).continuousAt.continuousWithinAt
  obtain ⟨r,hr⟩ := isCompact_Icc.exists_bound_of_continuousOn huc
  obtain ⟨s,hs⟩ := isCompact_Icc.exists_bound_of_continuousOn hvc
  have hd := rhs_smooth k c
  obtain ⟨K,hK⟩ := hd.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : State) (max r s)) (isCompact_closedBall _ _)
  have ht' : t ∈ Ioo (t-1) y := ⟨sub_lt_self _ zero_lt_one,hlt⟩
  refine ODE_solution_unique_of_mem_Icc (v := fun _ => odeRHS k c)
    (s := fun _ => closedBall (0 : State) (max r s)) (f := u) (g := v)
    (fun _ _ => hK) ht' huc (fun x hx => du x (hx.2.le.trans hy)) ?_
    hvc (fun x hx => dv x (hx.2.le.trans hy)) ?_ ht ⟨ht'.1.le.trans hlt.le,le_rfl⟩
  · intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact le_max_of_le_left (hr x (Ioo_subset_Icc_self hx))
  · intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact le_max_of_le_right (hs x (Ioo_subset_Icc_self hx))

-- Restore the prescribed first amplitude by translation. The compact family
-- also includes a terminal point with zero first amplitude.
def delay (c : ℝ) (s : UnitP) := -Real.log (1-s.val) / lam2 c
def parOf (k c : ℝ) (s : UnitP) := s.val * E (lam3 k c) (delay c s)
def Family.shot (F : Family k c) (s : UnitP) (y : ℝ) := F.path s (y + delay c s)

lemma par_pos (k c : ℝ) {s : UnitP} (hs : 0 < s.val) : 0 < parOf k c s :=
  mul_pos hs (Epos _ _)
lemma par_strict (P : Par k c) {s t : UnitP} (hst : s < t) (ht : t.val < 1) :
    parOf k c s < parOf k c t := by
  have hs : s.val < t.val := hst
  have hg := Real.log_lt_log (sub_pos.mpr ht) (sub_lt_sub_left hs 1)
  have h : delay c s ≤ delay c t :=
    div_le_div_of_nonneg_right (neg_le_neg hg.le) P.lpos.le
  exact (mul_lt_mul_of_pos_right hs (Epos _ _)).trans_le
    (mul_le_mul_of_nonneg_left (Emono P.dpos.le h) t.property.1)

lemma par_onto (P : Par k c) (hα : 0 ≤ α) :
    ∃ s : UnitP, s.val < 1 ∧ parOf k c s = α := by
  let g := fun z => E (lam2 c) z + α * E (lam3 k c) z
  have hgc : Continuous g := by unfold g E; fun_prop
  have hg : Tendsto g atBot (𝓝 0) := by
    simpa only [mul_zero,add_zero] using! (Ebot P.lpos).add ((Ebot P.dpos).const_mul α)
  obtain ⟨u,hu,hu'⟩ := ((hg.eventually (gt_mem_nhds zero_lt_one)).and
    (eventually_le_atBot (0:ℝ))).exists
  have h0 : 1 ≤ g 0 := by simpa [g,E] using! (le_add_of_nonneg_right hα : 1 ≤ 1 + α)
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc hu' hgc.continuousOn
    (show (1:ℝ) ∈ Icc (g u) (g 0) from ⟨hu.le,h0⟩)
  change E (lam2 c) z + α * E (lam3 k c) z = 1 at hz
  have h1 : α * E (lam3 k c) z < 1 := by linarith [Epos (lam2 c) z]
  let s : UnitP := ⟨α * E (lam3 k c) z,mul_nonneg hα (Epos _ _).le,h1.le⟩
  have he : 1-s.val = E (lam2 c) z := by change 1-α * E (lam3 k c) z = _; linarith
  have hD : delay c s = -z := by
    rw [delay, he, E, Real.log_exp, div_eq_iff P.lpos.ne']; ring
  refine ⟨s,h1,?_⟩
  rw [parOf,hD]
  change α * E (lam3 k c) z * E (lam3 k c) (-z) = α
  rw [mul_assoc, ← Eshift, add_neg_cancel]
  simp [E]

lemma Family.shot_runs (F : Family k c) (s : UnitP) : Runs k c (F.shot s) := by
  intro y
  exact ((F.runs s (y+delay c s)).scomp y ((hasDerivAt_id' y).add_const (delay c s))).congr_deriv
    (by simp only [one_smul, Family.shot])

lemma Family.shot_tail (F : Family k c) (P : Par k c) {s : UnitP} (hs : s.val < 1) :
    Tail k c 1 (parOf k c s) (F.shot s) := by
  obtain ⟨C,T,h⟩ := F.tail s
  let d := delay c s
  have hd : (1-s.val) * E (lam2 c) d = 1 := by
    unfold d E delay
    rw [mul_div_cancel₀ _ P.lpos.ne', Real.exp_neg, Real.exp_log (sub_pos.mpr hs),
      mul_inv_cancel₀ (sub_pos.mpr hs).ne']
  let C' := max (C * E (lam2 c + mu k c) d) (C * E (lam3 k c + mu k c) d)
  have hbound (r y : ℝ) (hr : C * E r d ≤ C') : C * E r (y+d) ≤ C' * E r y := by
    rw [Eshift, mul_left_comm, mul_comm (E r y)]
    exact mul_le_mul_of_nonneg_right hr (Epos _ _).le
  refine ⟨C',T-d,fun y hy => ?_⟩
  obtain ⟨h1,h2,h3⟩ := h (y+d) (by linarith)
  have h4 : (1-s.val)*E (lam2 c) (y+d) = 1 * E (lam2 c) y := by
    rw [Eshift, mul_left_comm, hd, mul_comm]
  have h5 : s.val * E (lam3 k c) (y+d) = parOf k c s * E (lam3 k c) y := by
    rw [Eshift]; unfold parOf d; ring
  rw [h4] at h1 h2
  rw [h5] at h3
  exact ⟨h1.trans (hbound _ _ (le_max_left _ _)), h2.trans (hbound _ _ (le_max_left _ _)),
    h3.trans (hbound _ _ (le_max_right _ _))⟩

lemma Family.shot_lim (F : Family k c) (s : UnitP) {z : State}
    (h : Tendsto (F.path s) atTop (𝓝 z)) : Tendsto (F.shot s) atTop (𝓝 z) :=
  h.comp (tendsto_atTop_add_const_right atTop (delay c s) tendsto_id)

-- Passing to the original parameter costs no continuity. In fact the inverse
-- of parOf is nonexpanding, including at zero.
lemma par_sep (P : Par k c) {s t : UnitP} (hst : s ≤ t) (ht : t.val < 1) :
    t.val - s.val ≤ parOf k c t - parOf k c s := by
  rcases hst.eq_or_lt with he|he
  · subst t; simp
  have hs : s.val < t.val := he
  have hlog := Real.log_lt_log (sub_pos.mpr ht) (sub_lt_sub_left hs 1)
  have hle : delay c s ≤ delay c t :=
    div_le_div_of_nonneg_right (neg_le_neg hlog.le) P.lpos.le
  have h0 : 0 ≤ delay c s :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr s.property.2)
      (sub_le_self _ s.property.1))) P.lpos.le
  have h1 : 1 ≤ E (lam3 k c) (delay c s) :=
    Real.one_le_exp_iff.mpr (mul_nonneg P.dpos.le h0)
  have hmono := mul_le_mul_of_nonneg_left (Emono P.dpos.le hle) t.property.1
  have hmul := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hs.le)
  unfold parOf
  linarith

lemma par_inverse (P : Par k c) :
    ∃ i : ℝ≥0 → UnitP, LipschitzWith 1 i ∧ ∀ x, (i x).val < 1 ∧ parOf k c (i x) = x := by
  choose i hi he using fun x : ℝ≥0 => par_onto P x.coe_nonneg
  refine ⟨i,LipschitzWith.mk_one ?_,fun x => ⟨hi x,he x⟩⟩
  have hh (x y : ℝ≥0) (h : i x ≤ i y) : dist (i x) (i y) ≤ dist x y := by
    change dist (i x).val (i y).val ≤ dist (x:ℝ) (y:ℝ)
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (show (i x).val ≤ (i y).val from h))]
    have ha := par_sep P h (hi y)
    rw [he x,he y] at ha
    linarith [neg_le_abs ((x:ℝ) - (y:ℝ))]
  intro x y
  rcases le_total (i x) (i y) with h|h
  · exact hh x y h
  · rw [dist_comm,dist_comm x y]
    exact hh y x h

lemma Family.joint (F : Family k c) (P : Par k c) {Z : Type} [TopologicalSpace Z]
    {i : Z → UnitP} {t : Z → ℝ} (hi : Continuous i) (ht : Continuous t) :
    Continuous (fun z => F.path (i z) (t z)) := by
  obtain ⟨_,B,_,hB⟩ := cut_bounds P
  have hl (s : UnitP) : LipschitzWith B (F.path s) := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun y => (F.runs s y).differentiableAt)
    intro y
    rw [← NNReal.coe_le_coe,coe_nnnorm,(F.runs s y).deriv]
    exact hB _
  apply continuous_iff_continuousAt.mpr
  intro z
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have h1 := ((ht.tendsto z).dist (tendsto_const_nhds (x := t z))).const_mul (B:ℝ)
  have h2 := (((F.cont (t z)).comp hi).tendsto z).dist
    (tendsto_const_nhds (x := F.path (i z) (t z)))
  have h0 := h1.add h2
  simp only [Function.comp_apply,dist_self,mul_zero,add_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun _ => dist_nonneg) fun w => ?_
  exact (dist_triangle _ (F.path (i w) (t z)) _).trans
    (add_le_add ((hl (i w)).dist_le_mul _ _) le_rfl)

lemma Family.shooting (F : Family k c) (P : Par k c) :
    ∃ S : ℝ≥0 → Curve, Continuous (fun z : ℝ≥0 × ℝ => S z.1 z.2) ∧
      ∀ α : ℝ≥0, Tail k c 1 α (S α) ∧ Runs k c (S α) ∧
        ∀ᶠ y in atBot, HasDerivAt (S α) (odeRHS k c (S α y)) y := by
  obtain ⟨i,hi,he⟩ := par_inverse P
  have ht (x : ℝ≥0) : Tail k c 1 x (F.shot (i x)) := by
    have hh := F.shot_tail P (he x).1
    rw [(he x).2] at hh
    exact hh
  refine ⟨fun α => F.shot (i α),?_,?_⟩
  · have hc : Continuous (fun z : ℝ≥0 × ℝ => i z.1) := hi.continuous.comp continuous_fst
    have hv : Continuous (fun z : ℝ≥0 × ℝ => 1 - (i z.1).val) :=
      continuous_const.sub (continuous_subtype_val.comp hc)
    have hlog := hv.log (fun z => (sub_pos.mpr (he z.1).1).ne')
    exact F.joint P hc (continuous_snd.add (hlog.neg.div_const (lam2 c)))
  · intro α
    refine ⟨ht α,F.shot_runs _,?_⟩
    have hb := tendsto_atBot_add_const_right atBot (delay c (i α)) tendsto_id
    filter_upwards [hb.eventually (F.early (i α))] with y hy
    exact (hy.scomp y ((hasDerivAt_id' y).add_const (delay c (i α)))).congr_deriv
      (by simp only [one_smul,Family.shot,id_eq])

end Tumour
end

-- Sequential source. Bundle after M1_AsymptoticODE.

-- Part 2. A strip, two disjoint open exits and a limiting shot.
noncomputable section
open Filter Set Topology Metric
open scoped NNReal
open OMA.S_tumour_invasion_minimal_wave_speed_conjecture

namespace Tumour

variable {k c A D α t y b d : ℝ} {u v : Curve}

section Scalar

variable {f g : ℝ → ℝ}

lemma scalar_cont (h : ∀ x, HasDerivAt f (g x) x) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (h x).continuousAt

lemma rise_to {l r : ℝ} (h : ∀ x ≤ r, HasDerivAt f (g x) x) (hlr : l ≤ r)
    (hp : ∀ x ∈ Ioo l r, 0 ≤ g x) : f l ≤ f r := by
  rcases hlr.eq_or_lt with h'|h'
  · subst r; exact le_rfl
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f g h'
    (fun x hx => (h x hx.2).continuousAt.continuousWithinAt) (fun x hx => h x hx.2.le)
  have hh := mul_nonneg (hp x hx) (sub_pos.mpr h').le
  rw [he, div_mul_cancel₀ _ (sub_pos.mpr h').ne'] at hh
  exact sub_nonneg.mp hh

lemma rise (h : ∀ x, HasDerivAt f (g x) x) {l r : ℝ} (hlr : l ≤ r)
    (hp : ∀ x ∈ Ioo l r, 0 ≤ g x) : f l ≤ f r :=
  rise_to (fun x _ => h x) hlr hp

lemma fall (h : ∀ x, HasDerivAt f (g x) x) {l r : ℝ} (hlr : l ≤ r)
    (hp : ∀ x ∈ Ioo l r, g x ≤ 0) : f r ≤ f l := by
  exact neg_le_neg_iff.mp (rise (f := fun x => -f x) (g := fun x => -g x)
    (fun x => (h x).neg) hlr (fun x hx => neg_nonneg.mpr (hp x hx)))

-- Last crossing of a level below zero. The assumption at the left endpoint
-- also works when f approaches zero from the negative side.
lemma from_left_to (h : ∀ x ≤ y, HasDerivAt f (g x) x)
    (start : ∀ r < 0, ∀ᶠ x in atBot, r ≤ f x)
    (slope : ∀ x < y, f x < 0 → 0 ≤ g x) : 0 ≤ f y := by
  by_contra! hy
  let r := f y / 2
  have hr : r < 0 := by unfold r; linarith
  have hyr : f y < r := by unfold r; linarith
  obtain ⟨l,hl,hly⟩ := ((start r hr).and (eventually_le_atBot y)).exists
  have hfc : ContinuousOn f (Icc l y) :=
    fun x hx => (h x hx.2).continuousAt.continuousWithinAt
  have hc : IsCompact {x ∈ Icc l y | r ≤ f x} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le continuousOn_const hfc)
      (fun _ hx => hx.1)
  obtain ⟨w,⟨⟨hlw,hwy⟩,hw⟩,hw'⟩ := hc.exists_isGreatest ⟨l,⟨le_rfl,hly⟩,hl⟩
  have hle : f w ≤ f y := by
    apply rise_to h hwy
    intro z hz
    apply slope z hz.2
    apply lt_trans _ hr
    exact lt_of_not_ge fun he =>
      (not_le.mpr hz.1) (hw' ⟨⟨hlw.trans hz.1.le,hz.2.le⟩,he⟩)
  exact hyr.not_ge (le_trans hw hle)

lemma from_left (h : ∀ x, HasDerivAt f (g x) x)
    (start : ∀ r < 0, ∀ᶠ x in atBot, r ≤ f x)
    (slope : ∀ x < y, f x < 0 → 0 ≤ g x) : 0 ≤ f y :=
  from_left_to (fun x _ => h x) start slope

lemma strict_fence (h : ∀ x, HasDerivAt f (g x) x)
    (start : ∀ᶠ x in atBot, 0 ≤ f x) (slope : ∀ x, f x = 0 → 0 < g x) :
    ∀ y, 0 < f y := by
  have hh (y : ℝ) : 0 ≤ f y := by
    obtain ⟨l,hl,hly⟩ := (start.and (eventually_le_atBot y)).exists
    exact image_le_of_deriv_right_lt_deriv_boundary (a := l) (b := y)
      (f := fun _ => 0) (f' := fun _ => 0) (B := f) (B' := g) continuousOn_const
      (fun s _ => (hasDerivAt_const s (0:ℝ)).hasDerivWithinAt)
      hl h (fun x _ he => slope x he.symm) ⟨hly,le_rfl⟩
  intro y
  refine (hh y).lt_of_ne fun he => ?_
  have hm : IsLocalMin f y :=
    Eventually.of_forall fun t => he.symm.trans_le (hh t)
  exact (slope y he.symm).ne' (hm.hasDerivAt_eq_zero (h y))

lemma lim_der_zero (h : ∀ x, HasDerivAt f (g x) x) {a b : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) : b = 0 := by
  have hl (x : ℝ) : ∃ z, x < z ∧ g z = f (x+1) - f x := by
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f g (lt_add_one x)
      (scalar_cont h).continuousOn (fun s _ => h s)
    exact ⟨z,hz.1,by simpa using he⟩
  choose w hw he using hl
  have ht : Tendsto w atTop atTop :=
    tendsto_atTop_mono (fun x => (hw x).le) tendsto_id
  have hz := (hf.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub hf
  rw [sub_self] at hz
  exact tendsto_nhds_unique (hg.comp ht) (hz.congr' (Eventually.of_forall fun x => (he x).symm))

end Scalar

def nn (u : Curve) (y : ℝ) := max (N u y) 0
def reaction (u : Curve) (y : ℝ) := X u y * nn u y * (1-M u y)

structure Track (k c : ℝ) (u : Curve) : Prop where
  par : Par k c
  runs : Runs k c u
  nle : ∀ y, N u y ≤ 1
  qlo : ∀ y, 0 ≤ Q u y
  qhi : ∀ y, Q u y ≤ cap c
  mlo : ∀ y, 0 ≤ M u y
  mhi : ∀ y, M u y < 1
  nb : Tendsto (N u) atBot (𝓝 1)
  qb : Tendsto (Q u) atBot (𝓝 0)
  mb : Tendsto (M u) atBot (𝓝 0)

structure Orbit (k c : ℝ) (u : Curve) : Prop extends Track k c u where
  nlt : ∀ y, N u y < 1
  qpos : ∀ y, 0 < Q u y

lemma Runs.dq (hr : Runs k c u) (y : ℝ) :
    HasDerivAt (Q u) (c * clip (-cap c) (cap c) (u y).2.1 +
      (1-clip 0 1 (N u y)) * clip 0 1 (N u y) * (1-clip 0 1 (M u y))) y :=
  (proj1 (proj2 (hr y))).neg.congr_deriv (by simp only [cut, odeRHS, box, N, M]; ring)

lemma Runs.dm (hr : Runs k c u) (y : ℝ) :
    HasDerivAt (M u) (lam3 k c * clip 0 1 (M u y) * (1-clip 0 1 (M u y)) *
      clip 0 1 (N u y)) y := proj2 (proj2 (hr y))

lemma Runs.mono (hr : Runs k c u) (P : Par k c) : Monotone (M u) := by
  apply monotone_of_hasDerivAt_nonneg hr.dm
  intro y
  obtain ⟨hm,hm'⟩ := clip_mem (x := M u y) (show (0:ℝ) ≤ 1 by norm_num)
  exact mul_nonneg (mul_nonneg (mul_nonneg P.dpos.le hm) (sub_nonneg.mpr hm'))
    (clip_mem zero_le_one).1

lemma Runs.m_bounds (hr : Runs k c u) (P : Par k c) (hm : Tendsto (M u) atBot (𝓝 0)) :
    (∀ y, 0 ≤ M u y) ∧ (∀ y, M u y < 1) := by
  have hlo := (hr.mono P).le_of_tendsto hm
  have hhi (y : ℝ) : M u y ≤ 1 := by
    apply sub_nonneg.mp
    refine from_left (f := fun x => 1-M u x) (g := fun x =>
      -(lam3 k c*clip 0 1 (M u x)*(1-clip 0 1 (M u x))*clip 0 1 (N u x)))
      (fun x => (hr.dm x).const_sub 1) ?_ ?_
    · intro r h
      exact ((hm.const_sub 1).eventually (lt_mem_nhds (by linarith : r < 1-0))).mono
        fun _ hx => hx.le
    · intro x _ hx
      have h : clip 0 1 (M u x) = 1 := by
        simp [clip,min_eq_right (show 1 ≤ M u x by linarith)]
      simp [h]
  let g := fun y => E (lam3 k c) y * (1-M u y)
  have hmono : Monotone g := by
    apply monotone_of_hasDerivAt_nonneg
      (fun y => (Eder (lam3 k c) y).mul ((hr.dm y).const_sub 1))
    intro y
    change 0 ≤ lam3 k c * E (lam3 k c) y * (1-M u y) + E (lam3 k c) y *
      (-(lam3 k c * clip 0 1 (M u y) * (1-clip 0 1 (M u y)) * clip 0 1 (N u y)))
    rw [clip_id (hlo y) (hhi y)]
    have hmn : M u y * clip 0 1 (N u y) ≤ 1 :=
      (mul_le_of_le_one_right (hlo y) (clip_mem zero_le_one).2).trans (hhi y)
    have h := mul_nonneg (mul_nonneg (mul_nonneg P.dpos.le (Epos (lam3 k c) y).le)
      (sub_nonneg.mpr (hhi y))) (sub_nonneg.mpr hmn)
    linarith
  refine ⟨hlo,fun y => ?_⟩
  obtain ⟨t,ht,hty⟩ := ((hm.eventually (gt_mem_nhds zero_lt_one)).and
    (eventually_le_atBot y)).exists
  have he : 0 < g y :=
    (mul_pos (Epos _ _) (sub_pos.mpr ht)).trans_le (hmono hty)
  exact sub_pos.mp (pos_of_mul_pos_right he (Epos _ _).le)

lemma Runs.q_bounds (hr : Runs k c u) (P : Par k c) (hq : Tendsto (Q u) atBot (𝓝 0)) :
    (∀ y, 0 ≤ Q u y) ∧ (∀ y, Q u y ≤ cap c) := by
  have hb (x : ℝ) :
      0 ≤ (1-clip 0 1 (N u x))*clip 0 1 (N u x)*(1-clip 0 1 (M u x)) ∧
      (1-clip 0 1 (N u x))*clip 0 1 (N u x)*(1-clip 0 1 (M u x)) ≤ 1 := by
    obtain ⟨hn,hn'⟩ := clip_mem (x := N u x) (show (0:ℝ) ≤ 1 by norm_num)
    obtain ⟨hm,hm'⟩ := clip_mem (x := M u x) (show (0:ℝ) ≤ 1 by norm_num)
    have h := mul_nonneg (sub_nonneg.mpr hn') hn
    exact ⟨mul_nonneg h (sub_nonneg.mpr hm'),
      (mul_le_of_le_one_right h (sub_le_self _ hm)).trans
        ((mul_le_of_le_one_left hn (sub_le_self _ hn)).trans hn')⟩
  have hcap := P.cap_lt
  constructor
  · intro y
    refine from_left hr.dq (fun r h =>
      (hq.eventually (lt_mem_nhds h)).mono fun _ he => he.le) ?_
    intro x _ hx
    have he : 0 ≤ clip (-cap c) (cap c) (u x).2.1 :=
      le_max_of_le_left (le_min (neg_neg_iff_pos.mp hx).le (by linarith))
    exact add_nonneg (mul_nonneg P.cpos.le he) (hb x).1
  · intro y
    apply sub_nonneg.mp
    refine from_left (f := fun x => cap c - Q u x)
      (g := fun x => -(c * clip (-cap c) (cap c) (u x).2.1 +
        (1-clip 0 1 (N u x))*clip 0 1 (N u x)*(1-clip 0 1 (M u x))))
      (fun x => (hr.dq x).const_sub (cap c)) ?_ ?_
    · intro r h
      exact ((hq.const_sub (cap c)).eventually
        (lt_mem_nhds (by linarith : r < cap c - 0))).mono fun _ he => he.le
    · intro x _ hx
      have he : clip (-cap c) (cap c) (u x).2.1 = -cap c :=
        max_eq_right ((min_le_left _ _).trans (by unfold Q at hx; linarith))
      have hh : c * cap c = 2*c+2 := by
        unfold cap
        rw [mul_add,mul_div_cancel₀ _ P.cpos.ne']; ring
      rw [he]
      linarith [(hb x).2, P.cpos]

lemma Runs.track (hr : Runs k c u) (P : Par k c) (h : Tail k c A D u) : Track k c u := by
  have h0 := h.limits P
  obtain ⟨hmlo,hmhi⟩ := hr.m_bounds P h0.m0
  obtain ⟨hqlo,hqhi⟩ := hr.q_bounds P h0.q0
  have hn (x : ℝ) : HasDerivAt (N u) (-Q u x) x := by
    have hp : clip (-cap c) (cap c) (u x).2.1 = (u x).2.1 := by
      have h1 := hqhi x
      have h2 := hqlo x
      unfold Q at h1 h2
      apply clip_id <;> linarith only [h1, h2, P.cap_lt]
    exact (proj1 (hr x)).congr_deriv (by simp only [cut,odeRHS,box,hp,Q,neg_neg])
  have hanti : Antitone (N u) := antitone_of_hasDerivAt_nonpos hn
    (fun x => neg_nonpos.mpr (hqlo x))
  exact ⟨P,hr,hanti.ge_of_tendsto h0.n0,hqlo,hqhi,hmlo,hmhi,h0.n0,h0.q0,h0.m0⟩

lemma Track.qclip (h : Track k c u) (y : ℝ) :
    clip (-cap c) (cap c) (u y).2.1 = (u y).2.1 := by
  have h1 := h.qlo y
  have h2 := h.qhi y
  unfold Q at h1 h2
  apply clip_id <;> linarith [h.par.cap_lt]

lemma Track.dn (h : Track k c u) (y : ℝ) : HasDerivAt (N u) (-Q u y) y :=
  (proj1 (h.runs y)).congr_deriv (by simp [cut,odeRHS,box,h.qclip,Q])
lemma Track.dx (h : Track k c u) (y : ℝ) : HasDerivAt (X u) (Q u y) y :=
  ((h.dn y).const_sub 1).congr_deriv (neg_neg _)
lemma Track.dq (h : Track k c u) (y : ℝ) :
    HasDerivAt (Q u) (reaction u y - c * Q u y) y := by
  refine (h.runs.dq y).congr_deriv ?_
  rw [h.qclip, clip_id (h.mlo y) (h.mhi y).le,
    show clip 0 1 (N u y) = nn u y by simp only [clip, min_eq_left (h.nle y), nn]]
  rcases le_total 0 (N u y) with hy|hy
  · simp only [reaction, nn, max_eq_left hy, X, Q]; ring
  · simp [reaction, nn, max_eq_right hy, Q]
lemma Track.dm (h : Track k c u) (y : ℝ) :
    HasDerivAt (M u) (lam3 k c * M u y * (1-M u y) * nn u y) y := by
  refine (h.runs.dm y).congr_deriv ?_
  rw [clip_id (h.mlo y) (h.mhi y).le]
  simp only [clip, min_eq_left (h.nle y), nn]

lemma Track.original (h : Track k c u) (hy : 0 ≤ N u y) :
    HasDerivAt u (odeRHS k c (u y)) y := by
  have he : box c (u y) = u y := by
    refine box_id hy (h.nle y) ?_ (h.mlo y) (h.mhi y).le
    have hp : |Q u y| ≤ cap c := (abs_of_nonneg (h.qlo y)).trans_le (h.qhi y)
    rw [Q,abs_neg] at hp
    exact hp
  exact (h.runs y).congr_deriv (by rw [cut,he])

lemma Track.nanti (h : Track k c u) : Antitone (N u) :=
  antitone_of_hasDerivAt_nonpos h.dn (fun y => neg_nonpos.mpr (h.qlo y))
lemma Track.mmono (h : Track k c u) : Monotone (M u) := h.runs.mono h.par
lemma Track.rnonneg (h : Track k c u) (y : ℝ) : 0 ≤ reaction u y :=
  mul_nonneg (mul_nonneg (sub_nonneg.mpr (h.nle y)) (le_max_right _ _))
    (sub_nonneg.mpr (h.mhi y).le)

lemma Track.orbit (h : Track k c u) (hl : Tail k c A D u) (ha : 0 < A) : Orbit k c u := by
  have hp : Monotone (fun y => E c y * Q u y) := by
    apply monotone_of_hasDerivAt_nonneg (fun y => (Eder c y).mul (h.dq y))
    intro y
    change 0 ≤ c * E c y * Q u y + E c y * (reaction u y - c * Q u y)
    linarith only [mul_nonneg (Epos c y).le (h.rnonneg y)]
  have hq (y : ℝ) : 0 < Q u y := by
    obtain ⟨x,hx,hxy⟩ := (((hl.limits h.par).q.eventually
      (lt_mem_nhds (mul_pos h.par.lpos ha))).and (eventually_le_atBot y)).exists
    have h' := (div_pos_iff_of_pos_right (Epos (lam2 c) x)).mp hx
    exact pos_of_mul_pos_right ((mul_pos (Epos c x) h').trans_le (hp hxy)) (Epos _ _).le
  have hn : StrictAnti (N u) := strictAnti_of_hasDerivAt_neg h.dn
    (fun y => neg_neg_of_pos (hq y))
  exact ⟨h,fun y => (hn (sub_lt_self y zero_lt_one)).trans_le (h.nle _),hq⟩

lemma Track.mpos (h : Track k c u) (hl : Tail k c A D u) (hd : 0 < D) (y : ℝ) :
    0 < M u y := by
  obtain ⟨x,hx,hxy⟩ := (((hl.limits h.par).z.eventually
    (lt_mem_nhds hd)).and (eventually_le_atBot y)).exists
  exact ((div_pos_iff_of_pos_right (Epos (lam3 k c) x)).mp hx).trans_le (h.mmono hxy)

lemma Family.track (F : Family k c) (P : Par k c) (s : UnitP) : Track k c (F.path s) :=
  (F.runs s).track P (F.tail s)

lemma Family.orbit (F : Family k c) (P : Par k c) {s : UnitP} (hs : s.val < 1) :
    Orbit k c (F.path s) := (F.track P s).orbit (F.tail s) (sub_pos.mpr hs)

lemma Family.shot_orbit (F : Family k c) (P : Par k c) {s : UnitP} (hs : s.val < 1) :
    Orbit k c (F.shot s) :=
  ((F.shot_runs s).track P (F.shot_tail P hs)).orbit (F.shot_tail P hs) zero_lt_one

lemma Family.global (F : Family k c) (P : Par k c) {s : UnitP} (hs : s.val < 1)
    (h : ∀ y, 0 < N (F.path s) y) : HasGlobalPosSol k c (parOf k c s) (F.shot s) := by
  have hn (y : ℝ) : 0 < N (F.shot s) y := h _
  exact toGlobal (F.shot_tail P hs) (fun y => (F.shot_orbit P hs).original (hn y).le) hn

-- A positive witness must coincide with the auxiliary trajectory, even if
-- the latter was a priori only known to solve the original equation near the left.
lemma match_positive (P : Par k c) (hu : HasGlobalPosSol k c α u)
    (hv : Track k c v) (hl : Tail k c 1 α v) : u = v := by
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun y => (hu.1 y).continuousAt
  have hvc := hv.runs.cont
  have hnear : ∀ᶠ x in atBot, u x = v x :=
    tail_unique P (fromGlobal hu) hl (Eventually.of_forall hu.1)
      ((hv.nb.eventually (lt_mem_nhds zero_lt_one)).mono fun _ h => hv.original h.le)
  let S := {x | u x = v x}
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have he : u x = v x := hx
    have hn : 0 < N v x := by rw [N, ← he]; exact hu.2.1 x
    have hd := rhs_smooth k c
    obtain ⟨K,U,hU,hK⟩ := hd.contDiffAt.exists_lipschitzOnWith (x := u x)
    have hV : U ∈ 𝓝 (v x) := by rw [← he]; exact hU
    exact ODE_solution_unique_of_eventually (v := fun _ => odeRHS k c) (s := fun _ => U)
      (f := u) (g := v) (Eventually.of_forall fun _ => hK)
      (((hc.tendsto x).eventually (show ∀ᶠ z in 𝓝 (u x), z ∈ U from hU)).mono
        fun y hy => ⟨hu.1 y,hy⟩)
      ((((hvc.fst.tendsto x).eventually (lt_mem_nhds hn)).and
        ((hvc.tendsto x).eventually (show ∀ᶠ z in 𝓝 (v x), z ∈ U from hV))).mono
        fun y hy => ⟨hv.original hy.1.le,hy.2⟩) he
  have hcl : IsClopen S := ⟨isClosed_eq hc hvc,hopen⟩
  have he := hcl.eq_univ hnear.exists
  exact funext fun x => (show x ∈ S from he.symm ▸ mem_univ x)

lemma Family.matches (F : Family k c) (P : Par k c) {s : UnitP} (hs : s.val < 1)
    (h : HasGlobalPosSol k c (parOf k c s) u) : u = F.shot s :=
  match_positive P h (F.shot_orbit P hs).toTrack (F.shot_tail P hs)

lemma global_orbit (P : Par k c) (hα : 0 ≤ α) (hu : HasGlobalPosSol k c α u) :
    Orbit k c u := by
  obtain ⟨F⟩ := family_exists P
  obtain ⟨s,hs,rfl⟩ := par_onto P hα
  rw [F.matches P hs hu]
  exact F.shot_orbit P hs

-- A finite maximal positive interval ends in a simple zero. No continuation
-- criterion for an unbounded polynomial field is required at that endpoint.
lemma Orbit.first_zero (h : Orbit k c u) (bad : ¬∀ y, 0 < N u y) :
    ∃ t, N u t = 0 ∧ (∀ y < t, 0 < N u y) ∧ (∀ y > t, N u y < 0) ∧
      (∀ y ≤ t, HasDerivAt u (odeRHS k c (u y)) y) ∧ HasDerivAt (N u) (-Q u t) t ∧
      -Q u t < 0 := by
  push Not at bad
  obtain ⟨r,hr⟩ := bad
  obtain ⟨l,hl,hlr⟩ := ((h.nb.eventually (lt_mem_nhds zero_lt_one)).and
    (eventually_le_atBot r)).exists
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc' hlr (scalar_cont h.dn).continuousOn
    (show (0:ℝ) ∈ Icc (N u r) (N u l) from ⟨hr,hl.le⟩)
  have ha := strictAnti_of_hasDerivAt_neg h.dn (fun y => neg_neg_of_pos (h.qpos y))
  exact ⟨t,ht,fun y hy => ht.symm.trans_lt (ha hy),fun y hy => (ha hy).trans_eq ht,
    fun y hy => h.original (ht.symm.trans_le (h.nanti hy)),h.dn t,neg_neg_of_pos (h.qpos t)⟩

lemma shooting_theorem (P : Par k c) :
    ∃ S : ℝ≥0 → Curve, Continuous (fun z : ℝ≥0 × ℝ => S z.1 z.2) ∧
      ∀ α : ℝ≥0, Tail k c 1 α (S α) ∧ Orbit k c (S α) ∧
        (∀ v : Curve, Tail k c 1 α v →
          (∀ᶠ y in atBot, HasDerivAt v (odeRHS k c (v y)) y) → v =ᶠ[atBot] S α) ∧
        (HasGlobalPosSol k c α (S α) ∨
          ∃ t, N (S α) t = 0 ∧ (∀ y < t, 0 < N (S α) y) ∧
            (∀ y ≤ t, HasDerivAt (S α) (odeRHS k c (S α y)) y)) := by
  obtain ⟨F⟩ := family_exists P
  obtain ⟨S,hc,hS⟩ := F.shooting P
  refine ⟨S,hc,fun α => ?_⟩
  obtain ⟨ht,hr,hd⟩ := hS α
  have h := (hr.track P ht).orbit ht zero_lt_one
  refine ⟨ht,h,fun v hv dv => tail_unique P hv ht dv hd,?_⟩
  by_cases hn : ∀ y, 0 < N (S α) y
  · exact Or.inl (toGlobal ht (fun y => h.original (hn y).le) hn)
  · obtain ⟨t,he,hp,_,hd',_⟩ := h.first_zero hn
    exact Or.inr ⟨t,he,hp,hd'⟩

lemma Track.rle (h : Track k c u) (y : ℝ) : reaction u y ≤ X u y := by
  have hx : 0 ≤ X u y := sub_nonneg.mpr (h.nle y)
  have hn : nn u y ≤ 1 := max_le (h.nle y) zero_le_one
  exact (mul_le_of_le_one_right (mul_nonneg hx (le_max_right _ _))
    (sub_le_self _ (h.mlo y))).trans (mul_le_of_le_one_right hx hn)

lemma Family.low_zero (F : Family k c) (P : Par k c) (y : ℝ) : M (F.path loP) y = 0 := by
  let u := F.path loP
  have h := F.track P loP
  have ha : Antitone (fun x => E (-lam3 k c) x * M u x) := by
    apply antitone_of_hasDerivAt_nonpos (fun x => (Eder (-lam3 k c) x).mul (h.dm x))
    intro x
    have h1 : (1-M u x)*nn u x ≤ 1 :=
      (mul_le_of_le_one_left (le_max_right _ _) (sub_le_self _ (h.mlo x))).trans
        (max_le (h.nle x) zero_le_one)
    have hp := mul_nonneg (mul_nonneg (mul_nonneg P.dpos.le (Epos (-lam3 k c) x).le)
      (h.mlo x)) (sub_nonneg.mpr h1)
    change -lam3 k c * E (-lam3 k c) x * M u x +
      E (-lam3 k c) x * (lam3 k c * M u x * (1 - M u x) * nn u x) ≤ 0
    change 0 ≤ lam3 k c * E (-lam3 k c) x * M u x * (1-(1-M u x)*nn u x) at hp
    linarith
  obtain ⟨x,hx,hxy⟩ := (F.left.and (eventually_le_atBot y)).exists
  have he : E (-lam3 k c) y * M u y ≤ E (-lam3 k c) x * M u x := ha hxy
  change M u x = 0 at hx
  rw [hx,mul_zero] at he
  exact le_antisymm (nonpos_of_mul_nonpos_right he (Epos _ _)) (h.mlo y)

lemma Family.high_const (F : Family k c) (P : Par k c) (y : ℝ) :
    N (F.path hiP) y = 1 ∧ Q (F.path hiP) y = 0 := by
  have h := F.track P hiP
  have ha : Antitone (fun x => E (-1) x * (X (F.path hiP) x + Q (F.path hiP) x)) := by
    apply antitone_of_hasDerivAt_nonpos
      (fun x => (Eder (-1) x).mul ((h.dx x).add (h.dq x)))
    intro x
    have he := mul_nonneg (Epos (-1) x).le
      (add_nonneg (sub_nonneg.mpr (h.rle x)) (mul_nonneg P.cpos.le (h.qlo x)))
    change -1 * E (-1) x * (X (F.path hiP) x + Q (F.path hiP) x) +
      E (-1) x * (Q (F.path hiP) x + (reaction (F.path hiP) x - c * Q (F.path hiP) x)) ≤ 0
    linarith only [he]
  obtain ⟨x,⟨hn,hq⟩,hx⟩ := (F.right.and (eventually_le_atBot y)).exists
  have he := ha hx
  simp only [X,hn,hq,sub_self,add_zero,mul_zero] at he
  have ht := nonpos_of_mul_nonpos_right he (Epos _ _)
  constructor <;> linarith [h.qlo y,h.nle y]

lemma Track.mlim (h : Track k c u) :
    ∃ l : ℝ, l ≤ 1 ∧ Tendsto (M u) atTop (𝓝 l) := by
  have hb : BddAbove (range (M u)) := ⟨1,by
    rintro _ ⟨y,rfl⟩; exact (h.mhi y).le⟩
  exact ⟨_,ciSup_le fun y => (h.mhi y).le,tendsto_atTop_ciSup h.mmono hb⟩

lemma Family.high_lim (F : Family k c) (P : Par k c) :
    Tendsto (M (F.path hiP)) atTop (𝓝 1) := by
  have h := F.track P hiP
  obtain ⟨l,hl,ht⟩ := h.mlim
  have hp : 0 < l := (h.mpos (F.tail hiP) zero_lt_one 0).trans_le (h.mmono.ge_of_tendsto ht 0)
  have hn : Tendsto (nn (F.path hiP)) atTop (𝓝 1) := by
    have he : nn (F.path hiP) = fun _ => 1 := by
      funext t
      rw [nn, (F.high_const P t).1, max_eq_left zero_le_one]
    rw [he]; exact tendsto_const_nhds
  have he := lim_der_zero h.dm ht (((ht.const_mul (lam3 k c)).mul (ht.const_sub 1)).mul hn)
  have eq : l = 1 := hl.eq_or_lt.elim id fun hlt =>
    False.elim ((mul_pos (mul_pos (mul_pos P.dpos hp) (sub_pos.mpr hlt)) zero_lt_one).ne' he)
  rwa [eq] at ht

def W (c : ℝ) (u : Curve) (y : ℝ) := N u y - Q u y / c
def strip (c : ℝ) (u : Curve) (y : ℝ) := W c u y - N u y / 2
def barrier (k c b : ℝ) (u : Curve) (y : ℝ) := W c u y - X u y * (b-M u y) / (k*b)
def Low (k c b : ℝ) (u : Curve) := ∃ y, M u y < b ∧ barrier k c b u y < 0
def High (c b : ℝ) (u : Curve) := ∃ y, b < M u y ∧ 0 < W c u y

lemma Track.dw (h : Track k c u) (y : ℝ) :
    HasDerivAt (W c u) (-reaction u y / c) y := by
  refine ((h.dn y).sub ((h.dq y).div_const c)).congr_deriv ?_
  have hc := h.par.cpos.ne'
  field_simp <;> ring

lemma Track.wanti (h : Track k c u) : Antitone (W c u) :=
  antitone_of_hasDerivAt_nonpos h.dw fun y =>
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (h.rnonneg y)) h.par.cpos.le

lemma Track.wbot (h : Track k c u) : Tendsto (W c u) atBot (𝓝 1) := by
  simpa only [W, zero_div, sub_zero] using! h.nb.sub (h.qb.div_const c)

lemma Track.wle (h : Track k c u) (y : ℝ) : W c u y ≤ N u y :=
  sub_le_self _ (div_nonneg (h.qlo y) h.par.cpos.le)

lemma Track.dB (h : Track k c u) (hb : 0 < b) (y : ℝ) :
    HasDerivAt (barrier k c b u)
      (-(b-M u y)*(Q u y + lam3 k c * reaction u y)/(k*b)) y := by
  refine ((h.dw y).sub (((h.dx y).mul ((h.dm y).const_sub b)).div_const (k*b))).congr_deriv ?_
  have hk := h.par.kpos.ne'
  have hc := h.par.cpos.ne'
  have h0 := hb.ne'
  unfold reaction lam3
  field_simp <;> ring

lemma Track.barrier_fall (h : Track k c u) (hb : 0 < b)
    (ht : t ≤ y) (hy : M u y ≤ b) :
    barrier k c b u y ≤ barrier k c b u t := by
  apply fall (h.dB hb) ht
  intro x hx
  have hz := (h.mmono hx.2.le).trans hy
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hz))
      (add_nonneg (h.qlo x) (mul_nonneg h.par.dpos.le (h.rnonneg x))))
    (mul_pos h.par.kpos hb).le

lemma Track.low_cross (h : Track k c u) (hb : 0 < b) (hl : Low k c b u)
    (hy : b < M u y) : W c u y < 0 := by
  obtain ⟨t,ht,ht'⟩ := hl
  have hty : t ≤ y := le_of_not_gt fun h' =>
    (ht.trans hy).not_ge (h.mmono h'.le)
  obtain ⟨z,⟨hz,hz'⟩,he⟩ := intermediate_value_Icc hty (scalar_cont h.dm).continuousOn
    (show b ∈ Icc (M u t) (M u y) from ⟨ht.le,hy.le⟩)
  have hw := (h.barrier_fall hb hz he.le).trans_lt ht'
  simp only [barrier,he,sub_self,mul_zero,zero_div,sub_zero] at hw
  exact (h.wanti hz').trans_lt hw

lemma Track.exclusive (h : Track k c u) (hb : 0 < b) (hh : High c b u) :
    ¬Low k c b u := by
  obtain ⟨y,hy,hw⟩ := hh
  exact fun hl => hw.not_ge (h.low_cross hb hl hy).le

lemma Track.strip_bot (h : Track k c u) : ∀ᶠ y in atBot, 0 ≤ strip c u y := by
  have h0 := (h.wbot.sub (h.nb.div_const 2)).eventually
    (lt_mem_nhds (by norm_num : (0:ℝ) < 1-1/2))
  exact h0.mono fun _ hy => hy.le

lemma Track.dstrip (h : Track k c u) (y : ℝ) :
    HasDerivAt (strip c u) (-reaction u y / c + Q u y / 2) y :=
  ((h.dw y).sub ((h.dn y).div_const 2)).congr_deriv (by ring)

lemma Orbit.at_contact (h : Orbit k c u) (he : strip c u y = 0) :
    0 < N u y ∧ W c u y = N u y / 2 ∧ Q u y = c * N u y / 2 := by
  unfold strip at he
  have hw := sub_eq_zero.mp he
  unfold W at hw
  have hc := h.par.cpos
  have hq : Q u y / c = N u y / 2 := by linarith
  exact ⟨by linarith [div_pos (h.qpos y) hc],hw,
    ((eq_div_iff hc.ne').mp hq.symm).symm.trans (by ring)⟩

lemma Orbit.fence (h : Orbit k c u)
    (hg : ∀ y, strip c u y = 0 → X u y * (1-M u y) < c^2/4) :
    (∀ y, 0 < strip c u y) ∧ (∀ y, 0 < N u y) := by
  have hs : ∀ y, 0 < strip c u y := by
    apply strict_fence h.dstrip h.strip_bot
    intro y he
    obtain ⟨hn,_,hq⟩ := h.at_contact he
    rw [reaction,nn,max_eq_left hn.le,hq]
    have hc := h.par.cpos
    apply (mul_pos_iff_of_pos_left hc).mp
    rw [mul_add, mul_div_cancel₀ _ hc.ne']
    linarith [mul_lt_mul_of_pos_left (hg y he) hn]
  exact ⟨hs,fun y => by
    have he := hs y
    unfold strip at he
    linarith [h.wle y]⟩

structure Band (k c b : ℝ) : Prop extends Par k c where
  bp : 0 < b
  bl : b < 1
  kb : k*b ≤ 1-b
  speed : 1-b ≤ c^2/4

lemma band_of (hk : 0 < k) (hb : 0 < b) (hmax : b ≤ 1/(k+1))
    (hc : 2*Real.sqrt (1-b) ≤ c) : Band k c b := by
  have hm := (le_div_iff₀ (show 0 < k+1 by positivity)).mp hmax
  have hl : b < 1 := by linarith [mul_pos hk hb]
  have hp : 0 < 2 * Real.sqrt (1-b) := by
    exact mul_pos (by norm_num) (Real.sqrt_pos.2 (sub_pos.mpr hl))
  refine ⟨⟨hk,hp.trans_le hc⟩,hb,hl,by linarith,?_⟩
  nlinarith [mul_self_le_mul_self hp.le hc,Real.sq_sqrt (sub_nonneg.mpr hl.le)]

lemma Orbit.fast (h : Orbit k c u) (hc : 2 ≤ c) :
    (∀ y, 0 < strip c u y) ∧ (∀ y, 0 < N u y) := by
  apply h.fence
  intro y he
  have hn := (h.at_contact he).1
  have hl : X u y * (1-M u y) ≤ X u y :=
    mul_le_of_le_one_right (sub_nonneg.mpr (h.nle y)) (sub_le_self _ (h.mlo y))
  unfold X at hl ⊢
  linarith only [hn, hl, mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 2) hc]

lemma Orbit.trapped (h : Orbit k c u) (H : Band k c b) (hl : ¬Low k c b u) :
    (∀ y, 0 < strip c u y) ∧ (∀ y, 0 < N u y) := by
  apply h.fence
  intro y he
  obtain ⟨hn,hw,_⟩ := h.at_contact he
  have hx : X u y * (b-M u y) ≤ (1-b)*N u y/2 := by
    rcases lt_or_ge (M u y) b with hm|hm
    · have hB : 0 ≤ barrier k c b u y := le_of_not_gt fun hb => hl ⟨y,hm,hb⟩
      unfold barrier at hB
      have ht := (div_le_iff₀ (mul_pos H.kpos H.bp)).mp (sub_nonneg.mp hB)
      rw [hw] at ht
      linarith [mul_le_mul_of_nonneg_right H.kb hn.le]
    · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (h.nle y))
        (sub_nonpos.mpr hm)).trans (div_nonneg (mul_nonneg
          (sub_nonneg.mpr H.bl.le) hn.le) (by norm_num))
  unfold X at hx ⊢
  linarith only [hx, mul_pos (sub_pos.mpr H.bl) hn, H.speed]

-- The two surfaces are crossed transversally in the physical region.
lemma Orbit.exit_B (h : Orbit k c u) (hb : 0 < b) (hm : M u y < b) :
    ∃ r < 0, HasDerivAt (barrier k c b u) r y :=
  ⟨_,div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hm))
    (add_pos_of_pos_of_nonneg (h.qpos y) (mul_nonneg h.par.dpos.le (h.rnonneg y))))
    (mul_pos h.par.kpos hb),h.dB hb y⟩

lemma Orbit.exit_m (h : Orbit k c u) (hb : 0 < b) (hm : M u y = b)
    (hn : 0 < N u y) : ∃ r > 0, HasDerivAt (M u) r y :=
  ⟨_,mul_pos (mul_pos (mul_pos h.par.dpos (hm.symm ▸ hb)) (sub_pos.mpr (h.mhi y)))
    (lt_of_lt_of_le hn (le_max_left _ _)),h.dm y⟩

structure Finish (c : ℝ) (u : Curve) (n m : ℝ) : Prop where
  nlim : Tendsto (N u) atTop (𝓝 n)
  wlim : Tendsto (W c u) atTop (𝓝 n)
  qlim : Tendsto (Q u) atTop (𝓝 0)
  mlim : Tendsto (M u) atTop (𝓝 m)
  nonneg : 0 ≤ n
  mle : m ≤ 1
  alternative : n = 0 ∨ m = 1

lemma Orbit.finish (h : Orbit k c u) (hn : ∀ y, 0 < N u y) :
    ∃ n m : ℝ, Finish c u n m := by
  obtain ⟨m,hm,hm'⟩ := h.mlim
  have hnB : BddBelow (range (N u)) := ⟨0,by
    rintro _ ⟨t,rfl⟩; exact (hn t).le⟩
  have hwB : BddBelow (range (W c u)) := by
    refine ⟨-(cap c/c),?_⟩
    rintro _ ⟨t,rfl⟩
    unfold W
    linarith [hn t,div_le_div_of_nonneg_right (h.qhi t) h.par.cpos.le]
  let n := ⨅ t, N u t
  let w := ⨅ t, W c u t
  have hN : Tendsto (N u) atTop (𝓝 n) := tendsto_atTop_ciInf h.nanti hnB
  have hW : Tendsto (W c u) atTop (𝓝 w) := tendsto_atTop_ciInf h.wanti hwB
  have hc := h.par.cpos.ne'
  have hder (y : ℝ) : HasDerivAt (N u) (c*(W c u y - N u y)) y := by
    refine (h.dn y).congr_deriv ?_
    unfold W
    rw [sub_right_comm,sub_self,zero_sub,mul_neg,mul_div_cancel₀ _ hc]
  have he := lim_der_zero hder hN ((hW.sub hN).const_mul c)
  have hw : w = n := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hc)
  rw [hw] at hW
  have hQ : Tendsto (Q u) atTop (𝓝 0) := by
    have hh := (hN.sub hW).const_mul c
    rw [sub_self, mul_zero] at hh
    refine hh.congr' (Eventually.of_forall fun y => ?_)
    rw [W,sub_sub_cancel,mul_div_cancel₀ _ hc]
  have hd (y : ℝ) : HasDerivAt (W c u) (-(X u y * N u y * (1-M u y))/c) y := by
    simpa only [reaction,nn,max_eq_left (hn y).le] using h.dw y
  have hz := lim_der_zero hd hW
    ((((hN.const_sub 1).mul hN).mul (hm'.const_sub 1)).neg.div_const c)
  have hz' : (1-n)*n*(1-m) = 0 := by
    exact neg_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right hc)
  have hn1 : n < 1 := (h.nanti.le_of_tendsto hN 0).trans_lt (h.nlt 0)
  refine ⟨n,m,hN,hW,hQ,hm',ge_of_tendsto hN (Eventually.of_forall fun y => (hn y).le),
    hm,?_⟩
  rcases mul_eq_zero.mp hz' with hn'|hm''
  · exact Or.inl ((mul_eq_zero.mp hn').resolve_left (sub_pos.mpr hn1).ne')
  · exact Or.inr (sub_eq_zero.mp hm'').symm

lemma Finish.limit {n m : ℝ} (h : Finish c u n m) : Tendsto u atTop (𝓝 (n,0,m)) := by
  have hp : Tendsto (fun y => (u y).2.1) atTop (𝓝 0) := by simpa [Q] using h.qlim.neg
  exact h.nlim.prodMk_nhds (hp.prodMk_nhds h.mlim)

lemma Orbit.wpos (h : Orbit k c u) (hn : ∀ y, 0 < N u y) (y : ℝ) : 0 < W c u y := by
  obtain ⟨n,m,f⟩ := h.finish hn
  have hp (t : ℝ) : 0 ≤ W c u t := f.nonneg.trans (h.wanti.le_of_tendsto f.wlim t)
  refine (hp y).lt_of_ne fun he => ?_
  have hl : IsLocalMin (W c u) y := Eventually.of_forall fun t => he.symm.trans_le (hp t)
  have hr : 0 < reaction u y :=
    mul_pos (mul_pos (sub_pos.mpr (h.nlt y)) (lt_of_lt_of_le (hn y) (le_max_left _ _)))
      (sub_pos.mpr (h.mhi y))
  exact (div_neg_of_neg_of_pos (neg_neg_of_pos hr) h.par.cpos).ne
    (hl.hasDerivAt_eq_zero (h.dw y))

lemma Orbit.neutral (h : Orbit k c u) (H : Band k c b) (hl : ¬Low k c b u)
    (hh : ¬High c b u) :
    (∀ y, 0 < N u y) ∧ Tendsto u atTop (𝓝 (0,0,b)) := by
  have hn := (h.trapped H hl).2
  have hw := h.wpos hn
  obtain ⟨n,m,f⟩ := h.finish hn
  have hm (y : ℝ) : M u y ≤ b := le_of_not_gt fun hy => hh ⟨y,hy,hw y⟩
  have hm' : m ≤ b := le_of_tendsto f.mlim (Eventually.of_forall hm)
  have he := f.alternative.resolve_right (hm'.trans_lt H.bl).ne
  subst n
  have hb (y : ℝ) : 0 ≤ barrier k c b u y := by
    rcases (hm y).eq_or_lt with ht|ht
    · simp [barrier,ht,(hw y).le]
    · exact le_of_not_gt fun ht' => hl ⟨y,ht,ht'⟩
  have ht := f.wlim.sub (((f.nlim.const_sub 1).mul (f.mlim.const_sub b)).div_const (k*b))
  have hlim : 0 ≤ 0 - (1-0)*(b-m)/(k*b) := ge_of_tendsto ht (Eventually.of_forall hb)
  have hbm := (div_le_iff₀ (mul_pos H.kpos H.bp)).mp (sub_nonneg.mp hlim)
  have eq : m = b := by linarith
  subst m
  exact ⟨hn,f.limit⟩

lemma Family.contW (F : Family k c) (y : ℝ) : Continuous (fun s => W c (F.path s) y) :=
  (F.cont y).fst.sub ((F.cont y).snd.fst.neg.div_const c)

lemma Family.open_low (F : Family k c) (b : ℝ) : IsOpen {s | Low k c b (F.path s)} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro s ⟨y,hy,hb⟩
  have h := F.cont y
  have hx : Continuous (fun t => X (F.path t) y) := continuous_const.sub h.fst
  have hm : Continuous (fun t => b-M (F.path t) y) := continuous_const.sub h.snd.snd
  have hc : Continuous (fun t => barrier k c b (F.path t) y) :=
    (F.contW y).sub ((hx.mul hm).div_const (k*b))
  filter_upwards [((h.snd.snd.tendsto s).eventually (gt_mem_nhds hy)),
    ((hc.tendsto s).eventually (gt_mem_nhds hb))] with t ht ht'
  exact ⟨y,ht,ht'⟩

lemma Family.open_high (F : Family k c) (b : ℝ) : IsOpen {s | High c b (F.path s)} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro s ⟨y,hy,hw⟩
  have h := F.cont y
  have hc := F.contW y
  filter_upwards [(h.snd.snd.tendsto s).eventually (lt_mem_nhds hy),
    (hc.tendsto s).eventually (lt_mem_nhds hw)] with t ht ht'
  exact ⟨y,ht,ht'⟩

lemma Family.low_exit (F : Family k c) (H : Band k c b) : Low k c b (F.path loP) := by
  have h := F.orbit H.toPar (s := loP) zero_lt_one
  by_contra hl
  have hh : ¬High c b (F.path loP) := by
    rintro ⟨y,hm,_⟩
    rw [F.low_zero H.toPar y] at hm
    exact H.bp.asymm hm
  have ht := (h.neutral H hl hh).2.snd_nhds.snd_nhds
  obtain ⟨y,hy⟩ := (ht.eventually (lt_mem_nhds H.bp)).exists
  exact (F.low_zero H.toPar y).not_gt hy

lemma Family.high_exit (F : Family k c) (H : Band k c b) : High c b (F.path hiP) := by
  obtain ⟨y,hy⟩ := ((F.high_lim H.toPar).eventually (lt_mem_nhds H.bl)).exists
  obtain ⟨hn,hq⟩ := F.high_const H.toPar y
  exact ⟨y,hy,by simp [W,hn,hq]⟩

structure Land (k c b : ℝ) (F : Family k c) (s : UnitP) : Prop where
  left : 0 < s.val
  right : s.val < 1
  pos : ∀ y, 0 < N (F.path s) y
  lim : Tendsto (F.path s) atTop (𝓝 (0,0,b))

lemma Family.land (F : Family k c) (H : Band k c b) : ∃ s, Land k c b F s := by
  have hx : ∃ s, ¬Low k c b (F.path s) ∧ ¬High c b (F.path s) := by
    letI : PreconnectedSpace UnitP := isPreconnected_iff_preconnectedSpace.mp
      (isPreconnected_Icc (a := (0:ℝ)) (b := 1))
    by_contra hc
    have hu : (univ : Set UnitP) ⊆ {s | Low k c b (F.path s)} ∪
        {s | High c b (F.path s)} := by
      intro s _
      by_cases hl : Low k c b (F.path s)
      · exact Or.inl hl
      · exact Or.inr (Classical.byContradiction fun hh => hc ⟨s,hl,hh⟩)
    obtain ⟨s,_,hl,hh⟩ := isPreconnected_univ _ _ (F.open_low b) (F.open_high b) hu
      ⟨loP,mem_univ _,F.low_exit H⟩ ⟨hiP,mem_univ _,F.high_exit H⟩
    exact (F.track H.toPar s).exclusive H.bp hh hl
  obtain ⟨s,hl,hh⟩ := hx
  have h0 : 0 < s.val := s.property.1.lt_of_ne fun he =>
    hl ((show loP = s from Subtype.ext he) ▸ F.low_exit H)
  have h1 : s.val < 1 := s.property.2.lt_of_ne fun he =>
    hh ((show hiP = s from Subtype.ext he.symm) ▸ F.high_exit H)
  obtain ⟨hn,ht⟩ := (F.orbit H.toPar h1).neutral H hl hh
  exact ⟨s,h0,h1,hn,ht⟩

lemma Land.solution {F : Family k c} {s : UnitP} (h : Land k c b F s) (P : Par k c) :
    HasGlobalPosSol k c (parOf k c s) (F.shot s) ∧
      Tendsto (F.shot s) atTop (𝓝 (0,0,b)) :=
  ⟨F.global P h.right h.pos,F.shot_lim s h.lim⟩

end Tumour
end

-- Sequential source. Bundle after M2_BarrierAndExistence.

-- Part 3. Compare at equal tumour density, using odds for the other component.
noncomputable section
open Filter Set Topology
open scoped NNReal
open OMA.S_tumour_invasion_minimal_wave_speed_conjecture

namespace Tumour

variable {k c α β b d y : ℝ} {u v : Curve}

lemma zero_shot (P : Par k c) (hu : HasGlobalPosSol k c 0 u) (y : ℝ) : M u y = 0 := by
  obtain ⟨F⟩ := family_exists P
  have h0 : parOf k c loP = 0 := by simp [parOf,loP]
  have he : u = F.shot loP :=
    F.matches P (s := loP) zero_lt_one (by rwa [h0])
  rw [he]
  exact F.low_zero P _

lemma nonzero_shot (P : Par k c) (hα : 0 ≤ α) (hu : HasGlobalPosSol k c α u)
    (hb : 0 < b) (ht : Tendsto (M u) atTop (𝓝 b)) : 0 < α := by
  refine hα.lt_of_ne fun he => ?_
  subst α
  obtain ⟨y,hy⟩ := (ht.eventually (lt_mem_nhds hb)).exists
  exact (zero_shot P hu y).not_gt hy

-- Include the zero shot, and do not assume either solution reaches zero density.
structure Shot (k c α : ℝ) (u : Curve) : Prop extends Orbit k c u where
  ann : 0 ≤ α
  tail : Tail k c 1 α u

lemma as_shot (P : Par k c) (ha : 0 ≤ α) (hu : HasGlobalPosSol k c α u) :
    Shot k c α u := ⟨global_orbit P ha hu,ha,fromGlobal hu⟩

lemma Shot.nstrict (h : Shot k c α u) : StrictAnti (N u) :=
  strictAnti_of_hasDerivAt_neg h.dn (fun y => neg_neg_of_pos (h.qpos y))
lemma Shot.ratio (h : Shot k c α u) :
    Tendsto (fun y => X u y/E (lam2 c) y) atBot (𝓝 1) :=
  (h.tail.limits h.par).x

def invN (v : Curve) := Function.invFun (N v)
def clockAt (u v : Curve) (y : ℝ) := invN v (N u y)
def Shared (u v : Curve) (y : ℝ) := 0 < N u y ∧ ∃ t, N v t < N u y

lemma Shot.invN_eq (h : Shot k c β v) {z : ℝ} (hz : ∃ t, N v t < z)
    (hz' : z < 1) : N v (invN v z) = z := by
  obtain ⟨t,ht⟩ := hz
  obtain ⟨s,hs,hst⟩ := ((h.nb.eventually (lt_mem_nhds hz')).and (eventually_le_atBot t)).exists
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc' hst (scalar_cont h.dn).continuousOn
    (show z ∈ Icc (N v t) (N v s) from ⟨ht.le,hs.le⟩)
  exact Function.invFun_eq (f := N v) ⟨x,hx⟩

lemma Shot.invN_der (h : Shot k c β v) {z : ℝ} (hz : ∃ t, N v t < z)
    (hz' : z < 1) : HasDerivAt (invN v) (-Q v (invN v z))⁻¹ z := by
  have hi : ∀ᶠ r in 𝓝 z, N v (invN v r) = r := by
    obtain ⟨s,hs⟩ := hz
    filter_upwards [lt_mem_nhds hs,gt_mem_nhds hz'] with r hr hr'
    exact h.invN_eq ⟨s,hr⟩ hr'
  have hc : ContinuousAt (invN v) z := by
    apply tendsto_order.mpr
    constructor
    · intro t ht
      have H : z < N v t := (h.invN_eq hz hz').symm.trans_lt (h.nstrict ht)
      filter_upwards [hi,gt_mem_nhds H] with r hr hr'
      exact lt_of_not_ge fun he => hr'.not_ge ((h.nanti he).trans_eq hr)
    · intro t ht
      have H : N v t < z := (h.nstrict ht).trans_eq (h.invN_eq hz hz')
      filter_upwards [hi,lt_mem_nhds H] with r hr hr'
      exact lt_of_not_ge fun he => hr'.not_ge (hr.symm.trans_le (h.nanti he))
  exact HasDerivAt.of_local_left_inverse hc (h.dn (invN v z))
    (neg_ne_zero.mpr (h.qpos _).ne') hi

structure Sync (k c α β : ℝ) (u v : Curve) : Prop where
  small : Shot k c α u
  large : Shot k c β v
  lt : α < β

lemma Sync.bp (h : Sync k c α β u v) : 0 < β := h.small.ann.trans_lt h.lt

lemma Sync.prev (h : Sync k c α β u v) (hy : Shared u v y) {x : ℝ} (hx : x ≤ y) :
    Shared u v x := by
  obtain ⟨hp,t,ht⟩ := hy
  exact ⟨hp.trans_le (h.small.nanti hx),t,ht.trans_le (h.small.nanti hx)⟩

lemma Sync.around (h : Sync k c α β u v) (hy : Shared u v y) :
    ∀ᶠ x in 𝓝 y, Shared u v x := by
  obtain ⟨hp,t,ht⟩ := hy
  have hc := (scalar_cont h.small.dn).tendsto y
  filter_upwards [hc.eventually (lt_mem_nhds hp),hc.eventually (lt_mem_nhds ht)] with x hx he
  exact ⟨hx,t,he⟩

lemma Sync.early (h : Sync k c α β u v) : ∀ᶠ y in atBot, Shared u v y := by
  filter_upwards [h.small.nb.eventually (lt_mem_nhds zero_lt_one),
    h.small.nb.eventually (lt_mem_nhds (h.large.nlt 0))] with y hy he
  exact ⟨hy,0,he⟩

lemma Sync.same (h : Sync k c α β u v) (hy : Shared u v y) :
    N v (clockAt u v y) = N u y :=
  h.large.invN_eq hy.2 (h.small.nlt y)

lemma Sync.der (h : Sync k c α β u v) (hy : Shared u v y) :
    HasDerivAt (clockAt u v) (Q u y / Q v (clockAt u v y)) y := by
  have hi := h.large.invN_der hy.2 (h.small.nlt y)
  refine (hi.comp y (h.small.dn y)).congr_deriv ?_
  simp [clockAt,div_eq_mul_inv,mul_comm]

lemma Sync.bot (h : Sync k c α β u v) : Tendsto (clockAt u v) atBot atBot := by
  apply tendsto_atBot.mpr
  intro t
  filter_upwards [h.early,h.small.nb.eventually (lt_mem_nhds (h.large.nlt t))] with y he hy
  exact le_of_not_gt fun ht => hy.not_ge ((h.same he).symm.trans_le (h.large.nanti ht.le))

lemma Esub (r s t : ℝ) : E r (s-t) = E r s/E r t := by
  simp only [E,mul_sub,Real.exp_sub]

lemma Sync.offset (h : Sync k c α β u v) :
    Tendsto (fun y => clockAt u v y - y) atBot (𝓝 0) := by
  have h1 := h.small.ratio.div (h.large.ratio.comp h.bot) one_ne_zero
  have he : Tendsto (fun y => E (lam2 c) (clockAt u v y - y)) atBot (𝓝 1) := by
    rw [div_one] at h1
    refine h1.congr' ?_
    filter_upwards [h.early] with y hy
    change (X u y / E (lam2 c) y) / (X v (clockAt u v y)/E (lam2 c) (clockAt u v y)) = _
    rw [Esub,X,X,h.same hy]
    have hx := (sub_pos.mpr (h.small.nlt y)).ne'
    have h2 := (Epos (lam2 c) y).ne'
    have h3 := (Epos (lam2 c) (clockAt u v y)).ne'
    field_simp <;> ring
  have ht := (he.log one_ne_zero).div_const (lam2 c)
  rw [Real.log_one,zero_div] at ht
  exact ht.congr' (Eventually.of_forall fun y => by
    rw [E,Real.log_exp,mul_div_cancel_left₀ _ h.small.par.lpos.ne'])

def odds (u : Curve) (y : ℝ) := M u y / (1-M u y)
def tilt (u v : Curve) (y : ℝ) := odds u y / odds v (clockAt u v y)
def qGap (u v : Curve) (y : ℝ) := Q u y - Q v (clockAt u v y)

lemma Sync.odds_pos (h : Sync k c α β u v) (y : ℝ) : 0 < odds v y :=
  div_pos (h.large.toTrack.mpos h.large.tail h.bp y) (sub_pos.mpr (h.large.mhi y))

lemma Shot.odds_nonneg (h : Shot k c α u) (y : ℝ) : 0 ≤ odds u y :=
  div_nonneg (h.mlo y) (sub_nonneg.mpr (h.mhi y).le)

lemma Shot.odds_der (h : Shot k c α u) (y : ℝ) :
    HasDerivAt (odds u) (lam3 k c*nn u y*odds u y) y := by
  have hm := h.dm y
  have hp := (sub_pos.mpr (h.mhi y)).ne'
  refine (hm.fun_div (hm.const_sub 1) hp).congr_deriv ?_
  unfold odds
  field_simp <;> ring

lemma Shot.odds_bot (h : Shot k c α u) :
    Tendsto (fun y => odds u y / E (lam3 k c) y) atBot (𝓝 α) := by
  have hz := (h.tail.limits h.par).z
  have ht := hz.div (h.mb.const_sub 1) (by norm_num)
  rw [sub_zero,div_one] at ht
  refine ht.congr' (Eventually.of_forall fun y => ?_)
  change (M u y/E (lam3 k c) y)/(1-M u y) = (M u y/(1-M u y))/E (lam3 k c) y
  simp only [div_eq_mul_inv]
  ring

lemma Sync.tilt_bot (h : Sync k c α β u v) :
    Tendsto (tilt u v) atBot (𝓝 (α/β)) := by
  have hz := (h.small.odds_bot.div (h.large.odds_bot.comp h.bot) h.bp.ne').mul
    (h.offset.neg.const_mul (lam3 k c)).rexp
  rw [neg_zero,mul_zero,Real.exp_zero,mul_one] at hz
  refine hz.congr' (Eventually.of_forall fun y => ?_)
  change (odds u y/E (lam3 k c) y) / (odds v (clockAt u v y)/E (lam3 k c) (clockAt u v y)) *
    E (lam3 k c) (-(clockAt u v y-y)) = tilt u v y
  rw [neg_sub,Esub,tilt]
  have ho := (h.odds_pos (clockAt u v y)).ne'
  have h2 := (Epos (lam3 k c) y).ne'
  have h3 := (Epos (lam3 k c) (clockAt u v y)).ne'
  field_simp <;> ring

lemma Sync.tilt_der (h : Sync k c α β u v) (hy : Shared u v y) :
    HasDerivAt (tilt u v)
      (-(lam3 k c * N u y * tilt u v y * qGap u v y / Q v (clockAt u v y))) y := by
  have ho := (h.odds_pos (clockAt u v y)).ne'
  have hq := (h.large.qpos (clockAt u v y)).ne'
  have hpu : (u y).2.1 ≠ 0 := by simpa [Q] using (h.small.qpos y).ne'
  have hpv : (v (clockAt u v y)).2.1 ≠ 0 := by simpa [Q] using hq
  have hm := (h.large.odds_der (clockAt u v y)).comp y (h.der hy)
  refine ((h.small.odds_der y).fun_div hm ho).congr_deriv ?_
  simp only [Function.comp_apply,nn,h.same hy,max_eq_left hy.1.le,tilt,qGap]
  field_simp [hpu,hpv] <;> ring

lemma Sync.qGap_der (h : Sync k c α β u v) (hy : Shared u v y) :
    HasDerivAt (qGap u v)
      (X u y * N u y * ((M v (clockAt u v y) - M u y) -
        (1-M v (clockAt u v y)) * qGap u v y / Q v (clockAt u v y))) y := by
  have hq := (h.large.qpos (clockAt u v y)).ne'
  have hpv : (v (clockAt u v y)).2.1 ≠ 0 := by simpa [Q] using hq
  refine ((h.small.dq y).sub ((h.large.dq _).comp y (h.der hy))).congr_deriv ?_
  simp only [reaction,nn,X,h.same hy,max_eq_left hy.1.le,qGap]
  field_simp [hpv] <;> ring

lemma Sync.odds_lt (h : Sync k c α β u v) {t : ℝ} (ht : odds u y / odds v t < 1) :
    M u y < M v t := by
  have he := (div_lt_one₀ (h.odds_pos t)).mp ht
  rw [odds,odds,div_lt_div_iff₀ (sub_pos.mpr (h.small.mhi _))
    (sub_pos.mpr (h.large.mhi _))] at he
  linarith only [he]

lemma Sync.qGap_sign (h : Sync k c α β u v) (hy : Shared u v y)
    (ht : tilt u v y < 1) (hd : qGap u v y ≤ 0) :
    0 < X u y * N u y * ((M v (clockAt u v y) - M u y) -
        (1-M v (clockAt u v y)) * qGap u v y / Q v (clockAt u v y)) := by
  apply mul_pos (mul_pos (sub_pos.mpr (h.small.nlt y)) hy.1)
  have hm := h.odds_lt (y := y) (t := clockAt u v y) ht
  exact sub_pos.mpr ((div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (h.large.mhi _).le) hd)
    (h.large.qpos _).le).trans_lt (sub_pos.mpr hm))

lemma Sync.qGap_nonneg (h : Sync k c α β u v) (hy : Shared u v y)
    (ht : ∀ x < y, tilt u v x < 1) : 0 ≤ qGap u v y := by
  have hd : Tendsto (qGap u v) atBot (𝓝 0) := by
    simpa only [qGap,Function.comp_apply,sub_zero] using! h.small.qb.sub (h.large.qb.comp h.bot)
  exact from_left_to (fun _ hx => h.qGap_der (h.prev hy hx))
    (fun r hr => (hd.eventually (lt_mem_nhds hr)).mono fun _ hx => hx.le)
    (fun x hx he => (h.qGap_sign (h.prev hy hx.le) (ht x hx) he.le).le)

lemma Sync.tilt_fall (h : Sync k c α β u v) (hy : Shared u v y)
    (ht : ∀ x < y, tilt u v x < 1) {t : ℝ} (hle : t ≤ y) :
    tilt u v y ≤ tilt u v t := by
  apply neg_le_neg_iff.mp
  apply rise_to (fun x hx => (h.tilt_der (h.prev hy hx)).neg) hle
  intro x hx
  have hd := h.qGap_nonneg (h.prev hy hx.2.le) (fun w hw => ht w (hw.trans hx.2))
  have hz : 0 ≤ tilt u v x :=
    div_nonneg (h.small.odds_nonneg x) (h.odds_pos _).le
  rw [neg_neg]
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_pos h.small.par.dpos
    (h.prev hy hx.2.le).1).le hz) hd) (h.large.qpos _).le

lemma Sync.tilt_lt (h : Sync k c α β u v) (hy : Shared u v y) : tilt u v y < 1 := by
  have hb := (div_lt_one₀ h.bp).mpr h.lt
  obtain ⟨t,ht⟩ := eventually_atBot.mp
    ((h.tilt_bot.eventually (gt_mem_nhds hb)).and (eventually_le_atBot y))
  have hty := (ht t le_rfl).2
  by_contra! he
  have hf : ContinuousOn (tilt u v) (Icc t y) :=
    fun x hx => (h.tilt_der (h.prev hy hx.2)).continuousAt.continuousWithinAt
  have hc : IsCompact {x ∈ Icc t y | 1 ≤ tilt u v x} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le continuousOn_const hf)
      (fun _ hx => hx.1)
  obtain ⟨z,⟨⟨hz,hzy⟩,hz'⟩,hz0⟩ := hc.exists_isLeast ⟨y,⟨hty,le_rfl⟩,he⟩
  have hp (x : ℝ) (hx : x < z) : tilt u v x < 1 := by
    rcases le_total x t with he|he
    · exact (ht x he).1
    exact lt_of_not_ge fun he' => hx.not_ge (hz0 ⟨⟨he,hx.le.trans hzy⟩,he'⟩)
  exact (ht t le_rfl).1.not_ge (hz'.trans (h.tilt_fall (h.prev hy hzy) hp hz))

lemma Sync.strict (h : Sync k c α β u v) (hy : Shared u v y) :
    M u y < M v (clockAt u v y) ∧ Q v (clockAt u v y) < Q u y ∧
      tilt u v y ≤ α/β := by
  have hd {x : ℝ} (hx : Shared u v x) : 0 ≤ qGap u v x :=
    h.qGap_nonneg hx (fun _ ht => h.tilt_lt (h.prev hx ht.le))
  refine ⟨h.odds_lt (h.tilt_lt hy),sub_pos.mp ((hd hy).lt_of_ne ?_),?_⟩
  · intro he
    have hm : IsLocalMin (qGap u v) y :=
      (h.around hy).mono fun t ht => he.symm.trans_le (hd ht)
    exact (h.qGap_sign hy (h.tilt_lt hy) he.ge).ne' (hm.hasDerivAt_eq_zero (h.qGap_der hy))
  · exact ge_of_tendsto h.tilt_bot ((eventually_le_atBot y).mono fun _ ht =>
      h.tilt_fall hy (fun _ hx => h.tilt_lt (h.prev hy hx.le)) ht)

lemma Sync.later (h : Sync k c α β u v) (hy : Shared u v y) : y < clockAt u v y := by
  let f := fun x => clockAt u v x - x
  have hd {x : ℝ} (hx : Shared u v x) :
      HasDerivAt f (Q u x / Q v (clockAt u v x) - 1) x :=
    (h.der hx).sub (hasDerivAt_id' x)
  have hp {x : ℝ} (hx : Shared u v x) : 0 < Q u x / Q v (clockAt u v x) - 1 :=
    sub_pos.mpr ((one_lt_div₀ (h.large.qpos _)).mpr (h.strict hx).2.1)
  have hn {x : ℝ} (hx : Shared u v x) : 0 ≤ f x :=
    from_left_to (fun _ ht => hd (h.prev hx ht))
      (fun r hr => (h.offset.eventually (lt_mem_nhds hr)).mono fun _ he => he.le)
      (fun _ ht _ => (hp (h.prev hx ht.le)).le)
  refine sub_pos.mp ((hn hy).lt_of_ne fun he => ?_)
  have hm : IsLocalMin f y := (h.around hy).mono fun _ ht => he.symm.trans_le (hn ht)
  exact (hp hy).ne' (hm.hasDerivAt_eq_zero (hd hy))

lemma Sync.equal_density (h : Sync k c α β u v) {t : ℝ}
    (hn : 0 < N u y) (he : N v t = N u y) :
    y < t ∧ M u y < M v t ∧ Q v t < Q u y ∧ β * odds u y ≤ α * odds v t := by
  have hy : Shared u v y :=
    ⟨hn,t+1,(h.large.nstrict (lt_add_one t)).trans_eq he⟩
  have heq : clockAt u v y = t := h.large.nstrict.injective ((h.same hy).trans he.symm)
  obtain ⟨hm,hq,ht⟩ := h.strict hy
  have hl := h.later hy
  unfold tilt at ht
  rw [heq] at hl hm hq ht
  have hb := (div_le_div_iff₀ (h.odds_pos t) h.bp).mp ht
  exact ⟨hl,hm,hq,by rw [mul_comm β]; exact hb⟩

lemma Sync.density_lt (h : Sync k c α β u v) (hy : 0 < N u y) : N u y < N v y := by
  by_cases he : ∃ t, N v t < N u y
  · have hs : Shared u v y := ⟨hy,he⟩
    exact (h.same hs).symm.trans_lt (h.large.nstrict (h.later hs))
  · have hn : N u y ≤ N v (y+1) := le_of_not_gt fun ht => he ⟨y+1,ht⟩
    exact hn.trans_lt (h.large.nstrict (lt_add_one y))

lemma Sync.nn_le (h : Sync k c α β u v) (y : ℝ) : nn u y ≤ nn v y := by
  rcases lt_or_ge 0 (N u y) with hy|hy
  · exact max_le_max (h.density_lt hy).le le_rfl
  · exact max_le (hy.trans (le_max_right _ _)) (le_max_right _ _)

lemma Sync.ratio_le (h : Sync k c α β u v) (y : ℝ) :
    odds u y / odds v y ≤ α/β := by
  have hr : Antitone (fun t => odds u t / odds v t) := by
    apply antitone_of_hasDerivAt_nonpos (fun t =>
      (h.small.odds_der t).fun_div (h.large.odds_der t) (h.odds_pos t).ne')
    intro t
    change _ ≤ (0:ℝ)
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hp := mul_nonneg (mul_nonneg (mul_nonneg h.small.par.dpos.le
      (h.small.odds_nonneg t)) (h.odds_pos t).le) (sub_nonneg.mpr (h.nn_le t))
    linarith only [hp]
  have ht : Tendsto (fun t => odds u t / odds v t) atBot (𝓝 (α/β)) := by
    refine (h.small.odds_bot.div h.large.odds_bot h.bp.ne').congr'
      (Eventually.of_forall fun t => ?_)
    change (odds u t/E (lam3 k c) t)/(odds v t/E (lam3 k c) t) = odds u t/odds v t
    have h0 := (Epos (lam3 k c) t).ne'
    have h1 := (h.odds_pos t).ne'
    field_simp <;> ring
  exact hr.ge_of_tendsto ht y

lemma Sync.time_order (h : Sync k c α β u v) (hy : 0 < N u y) :
    N u y < N v y ∧ M u y < M v y :=
  ⟨h.density_lt hy,h.odds_lt ((h.ratio_le y).trans_lt ((div_lt_one₀ h.bp).mpr h.lt))⟩

-- Every larger parameter inherits global positivity. This also applies when
-- the smaller parameter is zero and when the larger shot saturates.
lemma larger_global (P : Par k c) (ha : 0 ≤ α) (hab : α < β)
    (hu : HasGlobalPosSol k c α u) :
    ∃ v, HasGlobalPosSol k c β v ∧ ∀ y, N u y < N v y ∧ M u y < M v y := by
  obtain ⟨S,_,hS⟩ := shooting_theorem P
  let a : ℝ≥0 := ⟨β,(ha.trans_lt hab).le⟩
  obtain ⟨ht,ho,_⟩ := hS a
  have h : Sync k c α β u (S a) :=
    ⟨as_shot P ha hu,⟨ho,a.coe_nonneg,ht⟩,hab⟩
  have hn (y : ℝ) : 0 < N (S a) y := (hu.2.1 y).trans (h.density_lt (hu.2.1 y))
  exact ⟨S a,toGlobal ht (fun y => ho.original (hn y).le) hn,
    fun y => h.time_order (hu.2.1 y)⟩

lemma Sync.terminal_bound (h : Sync k c α β u v)
    (hu : Tendsto (M u) atTop (𝓝 d)) (hv : Tendsto (M v) atTop (𝓝 b)) :
    β * d * (1-b) ≤ α*b*(1-d) := by
  refine le_of_tendsto_of_tendsto ((hu.const_mul β).mul (hv.const_sub 1))
    ((hv.const_mul α).mul (hu.const_sub 1)) (Eventually.of_forall fun t => ?_)
  have hr := (div_le_div_iff₀ (h.odds_pos t) h.bp).mp (h.ratio_le t)
  rw [odds,odds,div_mul_eq_mul_div₀,mul_div_assoc',div_le_div_iff₀
    (sub_pos.mpr (h.small.mhi t)) (sub_pos.mpr (h.large.mhi t))] at hr
  linarith only [hr]

lemma Sync.terminal (h : Sync k c α β u v)
    (hu : Tendsto (M u) atTop (𝓝 d)) (hv : Tendsto (M v) atTop (𝓝 b))
    (hb : 0 < b) (hl : b < 1) : d < b := by
  by_contra! hd
  have hp := mul_lt_mul_of_pos_right h.lt (mul_pos hb (sub_pos.mpr hl))
  have h1 := mul_le_mul_of_nonneg_left hd (mul_pos h.bp (sub_pos.mpr hl)).le
  have h2 := mul_le_mul_of_nonneg_left hd (mul_nonneg h.small.ann hb.le)
  linarith only [hp,h1,h2,h.terminal_bound hu hv]

lemma compare_limit (P : Par k c) (ha : 0 < α) (hab : α < β)
    (hu : HasGlobalPosSol k c α u) (hv : HasGlobalPosSol k c β v)
    (hm : Tendsto (M u) atTop (𝓝 d)) (ht : Tendsto v atTop (𝓝 (0,0,b)))
    (hb : 0 < b) (hl : b < 1) : d < b := by
  have h : Sync k c α β u v := ⟨as_shot P ha.le hu,as_shot P (ha.trans hab).le hv,hab⟩
  exact h.terminal hm ht.snd_nhds.snd_nhds hb hl

-- Strict order holds up to the plateau. Both endpoints can equal one.
lemma terminal_order (P : Par k c) (ha : 0 ≤ α) (hab : α < β)
    (hu : HasGlobalPosSol k c α u) (hv : HasGlobalPosSol k c β v)
    (hm : Tendsto (M u) atTop (𝓝 d)) (ht : Tendsto (M v) atTop (𝓝 b)) :
    d < b ∨ d = 1 ∧ b = 1 := by
  have h : Sync k c α β u v := ⟨as_shot P ha hu,as_shot P (ha.trans_lt hab).le hv,hab⟩
  have hb := (h.large.toTrack.mpos h.large.tail h.bp 0).trans_le
    (h.large.mmono.ge_of_tendsto ht 0)
  have h1 : b ≤ 1 := le_of_tendsto ht (Eventually.of_forall fun y => (h.large.mhi y).le)
  have h2 : d ≤ 1 := le_of_tendsto hm (Eventually.of_forall fun y => (h.small.mhi y).le)
  rcases h1.eq_or_lt with he|hl
  · rcases h2.eq_or_lt with hd|hd
    · exact Or.inr ⟨hd,he⟩
    · exact Or.inl (hd.trans_eq he.symm)
  · exact Or.inl (h.terminal hm ht hb hl)

lemma landing_unique (H : Band k c b) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hu : HasGlobalPosSol k c α u) (hv : HasGlobalPosSol k c β v)
    (tu : Tendsto u atTop (𝓝 (0,0,b))) (tv : Tendsto v atTop (𝓝 (0,0,b))) :
    α = β := by
  have ha' := nonzero_shot H.toPar ha hu H.bp tu.snd_nhds.snd_nhds
  have hb' := nonzero_shot H.toPar hb hv H.bp tv.snd_nhds.snd_nhds
  rcases lt_trichotomy α β with h|h|h
  · exact (lt_irrefl b (compare_limit H.toPar ha' h hu hv tu.snd_nhds.snd_nhds tv H.bp H.bl)).elim
  · exact h
  · exact (lt_irrefl b (compare_limit H.toPar hb' h hv hu tv.snd_nhds.snd_nhds tu H.bp H.bl)).elim

end Tumour
end

-- Sequential source. Bundle after M3_ComparisonUniqueness.

-- Part 4. The two infima and the borderline speed.
noncomputable section
open Filter Set Topology Metric
open OMA.S_tumour_invasion_minimal_wave_speed_conjecture

namespace Tumour

variable {k c α β b d y t : ℝ} {u v : Curve} {F : Family k c} {s : UnitP}

def PosSet (k c : ℝ) := {α : ℝ | 0 < α ∧ ∃ u, HasGlobalPosSol k c α u}
def FullSet (k c : ℝ) := {α : ℝ | alpha0 k c < α ∧
  ∃ u, HasGlobalPosSol k c α u ∧ Tendsto (M u) atTop (𝓝 1)}

lemma alpha0_bounds (ha : 0 < α) (hu : HasGlobalPosSol k c α u) :
    0 ≤ alpha0 k c ∧ alpha0 k c ≤ α := by
  have he : α ∈ PosSet k c := ⟨ha,u,hu⟩
  have hb : (0 : ℝ) ∈ lowerBounds (PosSet k c) := fun _ hx => hx.1.le
  exact ⟨le_csInf ⟨α,he⟩ hb,csInf_le ⟨0,hb⟩ he⟩

lemma near_right {U : Set UnitP} (hs : s.val < 1) (hU : U ∈ 𝓝 s) :
    ∃ t : UnitP, s < t ∧ t.val < 1 ∧ ∀ r, s ≤ r → r ≤ t → r ∈ U := by
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hs (lt_add_of_pos_right s.val hε))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hx'
  let t : UnitP := ⟨x,(s.property.1.trans hx.le),h1.le⟩
  refine ⟨t,hx,h1,fun r hr hr' => hb ?_⟩
  change dist r.val s.val < ε
  change s.val ≤ r.val at hr
  change r.val ≤ x at hr'
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hr)]
  linarith

lemma near_last {U : Set UnitP} (hs : s.val < 1) (hU : U ∈ 𝓝 hiP) :
    ∃ t : UnitP, s < t ∧ t.val < 1 ∧ t ∈ U := by
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨x,hx,hx'⟩ := exists_between (max_lt hs (sub_lt_self (1:ℝ) hε))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hx
  let t : UnitP := ⟨x,s.property.1.trans h1.le,hx'.le⟩
  refine ⟨t,h1,hx',hb ?_⟩
  change dist x (1:ℝ) < ε
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hx')]
  linarith

-- Once m ≥ d, W - (1-m)/(k*d) is nondecreasing.
def reserve (k c d : ℝ) (u : Curve) (y : ℝ) := W c u y - (1-M u y)/(k*d)

lemma Track.dreserve (h : Track k c u) (hd : 0 < d) (y : ℝ) :
    HasDerivAt (reserve k c d u)
      (nn u y * (1-M u y) * (M u y - d*X u y) / (c*d)) y := by
  refine ((h.dw y).sub (((h.dm y).const_sub 1).div_const (k*d))).congr_deriv ?_
  have hc := h.par.cpos.ne'
  have hk := h.par.kpos.ne'
  have hd' := hd.ne'
  unfold reaction lam3
  field_simp <;> ring

lemma Orbit.fill (h : Orbit k c u) (H : Band k c b) (hbd : b < d)
    (hm : d < M u t) (hr : 0 < reserve k c d u t) :
    (∀ y, 0 < N u y) ∧ Tendsto (M u) atTop (𝓝 1) ∧
      ∃ n > 0, Tendsto (N u) atTop (𝓝 n) := by
  have hd := H.bp.trans hbd
  have hw (y : ℝ) : reserve k c d u y ≤ W c u y :=
    sub_le_self _ (div_pos (sub_pos.mpr (h.mhi y)) (mul_pos H.kpos hd)).le
  have hh : High c b u := ⟨t,hbd.trans hm,hr.trans_le (hw t)⟩
  have hn := (h.trapped H (h.exclusive H.bp hh)).2
  obtain ⟨n,m,f⟩ := h.finish hn
  have hl : reserve k c d u t ≤ n := by
    refine ge_of_tendsto f.wlim ?_
    filter_upwards [eventually_ge_atTop t] with y hy
    refine le_trans (rise (h.dreserve hd) hy ?_) (hw y)
    intro z hz
    have hx : d * X u z ≤ d :=
      mul_le_of_le_one_right hd.le (sub_le_self _ (hn z).le)
    have he := hx.trans (hm.le.trans (h.mmono hz.1.le))
    exact div_nonneg (mul_nonneg (mul_nonneg (le_max_right _ _)
      (sub_nonneg.mpr (h.mhi z).le)) (sub_nonneg.mpr he)) (mul_pos H.cpos hd).le
  have hp := hr.trans_le hl
  have h1 := f.alternative.resolve_left hp.ne'
  exact ⟨hn,h1 ▸ f.mlim,n,hp,f.nlim⟩

lemma Family.full_after (F : Family k c) (H : Band k c b) (hs : s.val < 1) :
    ∃ β > parOf k c s, ∃ v, HasGlobalPosSol k c β v ∧ Tendsto (M v) atTop (𝓝 1) ∧
      ∃ n > 0, Tendsto (N v) atTop (𝓝 n) := by
  obtain ⟨d,hbd,hd⟩ := exists_between H.bl
  have ht := F.high_lim H.toPar
  have hr : Tendsto (reserve k c d (F.path hiP)) atTop (𝓝 1) := by
    have he : W c (F.path hiP) = fun _ => 1 := by
      funext x
      obtain ⟨hn,hq⟩ := F.high_const H.toPar x
      simp [W,hn,hq]
    unfold reserve
    rw [he]
    simpa using ((ht.const_sub 1).div_const (k*d)).const_sub 1
  obtain ⟨y,hm,hw⟩ := ((ht.eventually (lt_mem_nhds hd)).and
    (hr.eventually (lt_mem_nhds zero_lt_one))).exists
  have hc := F.cont y
  have hM : Continuous (fun r => 1-M (F.path r) y) := continuous_const.sub hc.snd.snd
  have hz : Continuous (fun r => reserve k c d (F.path r) y) :=
    (F.contW y).sub (hM.div_const (k*d))
  let U := {r | d < M (F.path r) y ∧ 0 < reserve k c d (F.path r) y}
  have hU : U ∈ 𝓝 hiP := ((hc.snd.snd.tendsto hiP).eventually (lt_mem_nhds hm)).and
    ((hz.tendsto hiP).eventually (lt_mem_nhds hw))
  obtain ⟨r,hsr,hr',h1,h2⟩ := near_last hs hU
  obtain ⟨hp,h3,n,hn,h4⟩ := (F.orbit H.toPar hr').fill H hbd h1 h2
  have hshift := tendsto_atTop_add_const_right atTop (delay c r) tendsto_id
  exact ⟨parOf k c r,par_strict H.toPar hsr hr',F.shot r,F.global H.toPar hr' hp,
    h3.comp hshift,n,hn,h4.comp hshift⟩

lemma Land.saturation (h : Land k c b F s) (H : Band k c b) :
    ∃ A > parOf k c s, ∀ β ≥ A,
      ∃ v, HasGlobalPosSol k c β v ∧ Tendsto (M v) atTop (𝓝 1) ∧
        ∃ n > 0, Tendsto (N v) atTop (𝓝 n) := by
  obtain ⟨A,hA,u,hu,hm,n,hn,ht⟩ := F.full_after H h.right
  have ha := (par_pos k c h.left).trans hA
  refine ⟨A,hA,fun β hβ => ?_⟩
  rcases hβ.eq_or_lt with he|he
  · subst β
    exact ⟨u,hu,hm,n,hn,ht⟩
  obtain ⟨v,hv,hgt⟩ := larger_global H.toPar ha.le he hu
  obtain ⟨z,m,f⟩ := (global_orbit H.toPar (ha.trans he).le hv).finish hv.2.1
  have hz := hn.trans_le (le_of_tendsto_of_tendsto ht f.nlim
    (Eventually.of_forall fun y => (hgt y).1.le))
  have h1 := f.alternative.resolve_left hz.ne'
  exact ⟨v,hv,h1 ▸ f.mlim,z,hz,f.nlim⟩

lemma Land.upper_nonempty (h : Land k c b F s) (H : Band k c b) :
    (FullSet k c).Nonempty := by
  obtain ⟨β,hb,hfull⟩ := h.saturation H
  obtain ⟨v,hv,ht,_⟩ := hfull β le_rfl
  have h0 := (alpha0_bounds (par_pos k c h.left) (h.solution H.toPar).1).2
  exact ⟨β,h0.trans_lt hb,v,hv,ht⟩

-- For any larger level d the selected orbit exits low. This is stable in s,
-- even at k*b = 1-b, since no strip estimate at d is needed.
lemma Land.low_above (h : Land k c b F s) (P : Par k c) (hbd : b < d) (hd : 0 < d) :
    Low k c d (F.path s) := by
  have hn : Tendsto (N (F.path s)) atTop (𝓝 0) := h.lim.fst_nhds
  have hq : Tendsto (Q (F.path s)) atTop (𝓝 0) := by
    simpa [Q] using! h.lim.snd_nhds.fst_nhds.neg
  have hm : Tendsto (M (F.path s)) atTop (𝓝 b) := h.lim.snd_nhds.snd_nhds
  have hw : Tendsto (W c (F.path s)) atTop (𝓝 0) := by
    simpa only [W,zero_div,sub_zero] using! hn.sub (hq.div_const c)
  have hb := hw.sub (((hn.const_sub 1).mul (hm.const_sub d)).div_const (k*d))
  have he : 0 - (1-0)*(d-b)/(k*d) < 0 := by
    simpa using neg_neg_of_pos (div_pos (sub_pos.mpr hbd) (mul_pos P.kpos hd))
  exact ((hm.eventually (gt_mem_nhds hbd)).and (hb.eventually (gt_mem_nhds he))).exists

lemma Land.upper (h : Land k c b F s) (H : Band k c b) :
    parOf k c s < alpha1 k c := by
  obtain ⟨d,hbd,hd⟩ := exists_between H.bl
  have hds := H.bp.trans hbd
  have hU : {r | Low k c d (F.path r)} ∈ 𝓝 s :=
    (F.open_low d).mem_nhds (h.low_above H.toPar hbd hds)
  obtain ⟨t,hst,ht,hwin⟩ := near_right h.right hU
  obtain ⟨hu,tu⟩ := h.solution H.toPar
  have h0 := (alpha0_bounds (par_pos k c h.left) hu).1
  refine (par_strict H.toPar hst ht).trans_le
    (show parOf k c t ≤ sInf (FullSet k c) from le_csInf (h.upper_nonempty H) ?_)
  rintro β ⟨hβ,v,hv,tv⟩
  have hp := h0.trans_lt hβ
  have hsβ : parOf k c s ≤ β := by
    by_contra! hlt
    exact (compare_limit H.toPar hp hlt hv hu tv tu H.bp H.bl).asymm H.bl
  obtain ⟨r,hr,rfl⟩ := par_onto H.toPar hp.le
  by_contra! hlt
  have hsr : s ≤ r := le_of_not_gt fun h' => hsβ.not_gt (par_strict H.toPar h' h.right)
  have hrt : r ≤ t := le_of_not_gt fun h' => hlt.asymm (par_strict H.toPar h' hr)
  have hl : Low k c d (F.path r) := hwin r hsr hrt
  have he := F.matches H.toPar hr hv
  obtain ⟨y,hy⟩ := (tv.eventually (lt_mem_nhds hd)).exists
  have hw := (global_orbit H.toPar hp.le hv).wpos hv.2.1 y
  rw [he] at hy hw
  have hh : High c d (F.path r) := ⟨y+delay c r,hy,hw⟩
  exact (F.track H.toPar r).exclusive hds hh hl

def ric (u : Curve) (y : ℝ) := Q u y / N u y

lemma ric_der (hu : HasGlobalPosSol k c α u) (y : ℝ) :
    HasDerivAt (ric u)
      ((ric u y - c/2)^2 + (X u y * (1-M u y) - c^2/4)) y := by
  obtain ⟨hn,hq,_⟩ := deriv_parts (hu.1 y)
  have h0 : N u y ≠ 0 := (hu.2.1 y).ne'
  refine (hq.fun_div hn h0).congr_deriv ?_
  unfold ric
  field_simp <;> ring

lemma ric_bounds (P : Par k c) (ha : 0 ≤ α) (hu : HasGlobalPosSol k c α u) (y : ℝ) :
    0 < ric u y ∧ ric u y < c := by
  have h := global_orbit P ha hu
  have hw := h.wpos hu.2.1 y
  have hn : 0 < N u y := hu.2.1 y
  refine ⟨div_pos (h.qpos y) hn,(div_lt_iff₀ hn).mpr ?_⟩
  exact ((div_lt_iff₀ P.cpos).mp (sub_pos.mp hw)).trans_eq (mul_comm _ _)

-- The positive orbit gives the global ceiling Q/N < c. A positive asymptotic
-- Riccati forcing would violate this ceiling in finite time.
lemma ric_limit (P : Par k c) (ha : 0 ≤ α) (hu : HasGlobalPosSol k c α u)
    (hn : Tendsto (N u) atTop (𝓝 0)) (hm : Tendsto (M u) atTop (𝓝 d)) :
    1-d ≤ c^2/4 := by
  by_contra! hbad
  let L := 1-d-c^2/4
  have hp : 0 < L := sub_pos.mpr hbad
  have ht : Tendsto (fun y => X u y*(1-M u y)-c^2/4) atTop (𝓝 L) := by
    simpa only [L,X,sub_zero,one_mul] using!
      (((hn.const_sub 1).mul (hm.const_sub 1)).sub_const (c^2/4))
  obtain ⟨t,ht⟩ := eventually_atTop.mp
    (ht.eventually (lt_mem_nhds (show L/2 < L by linarith)))
  let z := t + c/(L/2)
  have he : 0 < L/2 := half_pos hp
  have htz : t < z := lt_add_of_pos_right _ (div_pos P.cpos he)
  obtain ⟨x,hx,hs⟩ := exists_hasDerivAt_eq_slope (ric u)
    (fun y => (ric u y-c/2)^2 + (X u y*(1-M u y)-c^2/4)) htz
    (scalar_cont (ric_der hu)).continuousOn (fun y _ => ric_der hu y)
  have h₁ : L/2 < (ric u z - ric u t)/(z-t) := by
    rw [← hs]
    linarith [ht x hx.1.le, sq_nonneg (ric u x - c/2)]
  have h₂ := (lt_div_iff₀ (sub_pos.mpr htz)).mp h₁
  have h₃ : L/2 * (z-t) = c := by
    rw [show z-t = c/(L/2) by unfold z; ring, mul_div_cancel₀ _ he.ne']
  linarith [(ric_bounds P ha hu z).2,(ric_bounds P ha hu t).1]

lemma speed_necessary (P : Par k c) (ha : 0 ≤ α) (hu : HasGlobalPosSol k c α u)
    (hm : Tendsto (M u) atTop (𝓝 d)) (hd : d < 1) : 1-d ≤ c^2/4 := by
  obtain ⟨n,m,f⟩ := (global_orbit P ha hu).finish hu.2.1
  have he := tendsto_nhds_unique f.mlim hm
  subst m
  have hzero := f.alternative.resolve_right hd.ne
  exact ric_limit P ha hu (hzero ▸ f.nlim) hm

lemma critical_eq (H : Band k c b) (hc : c = 2*Real.sqrt (1-b))
    (ha : 0 < α) (hu : HasGlobalPosSol k c α u)
    (ht : Tendsto u atTop (𝓝 (0,0,b))) : alpha0 k c = α := by
  refine le_antisymm (alpha0_bounds ha hu).2
    (show α ≤ sInf (PosSet k c) from le_csInf ⟨α,ha,u,hu⟩ ?_)
  rintro β ⟨hβ,v,hv⟩
  by_contra! hlt
  obtain ⟨d,_,hm⟩ := (global_orbit H.toPar hβ.le hv).mlim
  have hd := compare_limit H.toPar hβ hlt hv hu hm ht H.bp H.bl
  have hsp := speed_necessary H.toPar hβ.le hv hm (hd.trans H.bl)
  rw [hc] at hsp
  nlinarith [Real.sq_sqrt (sub_nonneg.mpr H.bl.le)]

-- Endpoint checks. At and above speed two the zero shot is a genuine
-- positive Fisher wave. Below two it cannot be globally positive.
lemma fast_exists (P : Par k c) (hc : 2 ≤ c) (ha : 0 ≤ α) :
    ∃ u, HasGlobalPosSol k c α u := by
  obtain ⟨F⟩ := family_exists P
  obtain ⟨s,hs,rfl⟩ := par_onto P ha
  exact ⟨_,F.global P hs ((F.orbit P hs).fast hc).2⟩

lemma fast_zero (P : Par k c) (hc : 2 ≤ c) :
    alpha0 k c = 0 ∧ ∃ u, HasGlobalPosSol k c 0 u ∧ Tendsto u atTop (𝓝 (0,0,0)) := by
  obtain ⟨u,hu⟩ := fast_exists P hc (show (0:ℝ) ≤ 1 by norm_num)
  have hn := (alpha0_bounds zero_lt_one hu).1
  refine ⟨le_antisymm ?_ hn,?_⟩
  · by_contra! h
    obtain ⟨v,hv⟩ := fast_exists P hc (half_pos h).le
    linarith [(alpha0_bounds (half_pos h) hv).2]
  · obtain ⟨v,hv⟩ := fast_exists P hc (le_refl (0:ℝ))
    obtain ⟨n,m,f⟩ := (global_orbit P le_rfl hv).finish hv.2.1
    have h0 : M v = fun _ => 0 := funext (zero_shot P hv)
    have hm := tendsto_nhds_unique f.mlim (show Tendsto (M v) atTop (𝓝 0) by
      rw [h0]; exact tendsto_const_nhds)
    subst m
    have hn' := f.alternative.resolve_right zero_ne_one
    subst n
    exact ⟨v,hv,f.limit⟩

lemma slow_zero (P : Par k c) (hc : c < 2) : ¬HasGlobalPosSol k c 0 u := by
  intro hu
  have h0 : M u = fun _ => 0 := funext (zero_shot P hu)
  have hm : Tendsto (M u) atTop (𝓝 0) := by rw [h0]; exact tendsto_const_nhds
  have h := speed_necessary P le_rfl hu hm zero_lt_one
  linarith only [h,mul_self_lt_mul_self P.cpos.le hc]

-- A zero of the clipped zero shot is simple. A fixed later negative value
-- therefore excludes a whole interval of small positive parameters.
lemma slow_positive (H : Band k c b) (hc : c < 2) : 0 < alpha0 k c := by
  obtain ⟨F⟩ := family_exists H.toPar
  obtain ⟨s,h⟩ := F.land H
  have hp : (PosSet k c).Nonempty :=
    ⟨parOf k c s,par_pos k c h.left,F.shot s,(h.solution H.toPar).1⟩
  have hbad : ¬∀ y, 0 < N (F.path loP) y := by
    intro hn
    have hz := F.global H.toPar (s := loP) zero_lt_one hn
    rw [show parOf k c loP = 0 by simp [parOf,loP]] at hz
    exact slow_zero H.toPar hc hz
  obtain ⟨t,_,_,ht,_⟩ := (F.orbit H.toPar (s := loP) zero_lt_one).first_zero hbad
  let U := {r : UnitP | N (F.path r) (t+1) < 0}
  have hU : U ∈ 𝓝 loP :=
    ((F.cont (t+1)).fst.tendsto loP).eventually (gt_mem_nhds (ht (t+1) (lt_add_one t)))
  obtain ⟨r,hr,hr',hl⟩ := near_right (s := loP) zero_lt_one hU
  refine (par_pos k c (s := r) hr).trans_le
    (show parOf k c r ≤ sInf (PosSet k c) from le_csInf hp ?_)
  rintro β ⟨hβ,v,hv⟩
  obtain ⟨w,hw,rfl⟩ := par_onto H.toPar hβ.le
  by_contra! he
  have hwr : w ≤ r := le_of_not_gt fun h' => he.asymm (par_strict H.toPar h' hw)
  have hneg : N (F.path w) (t+1) < 0 := hl w w.property.1 hwr
  have hpos := hv.2.1 (t+1-delay c w)
  rw [F.matches H.toPar hw hv,Family.shot,sub_add_cancel] at hpos
  exact hneg.asymm hpos

end Tumour

open Tumour

theorem OMA.solution : type_of% @OMA.S_tumour_invasion_minimal_wave_speed_conjecture.main := by
  intro k b hk hb hmax c hc
  have H := band_of hk hb hmax hc
  obtain ⟨F⟩ := family_exists H.toPar
  obtain ⟨s,hs⟩ := F.land H
  obtain ⟨hu,ht⟩ := hs.solution H.toPar
  have ha := par_pos k c hs.left
  obtain ⟨h0,hlo⟩ := alpha0_bounds ha hu
  refine ⟨⟨parOf k c s,⟨hlo,hs.upper H,F.shot s,hu,ht⟩,?_⟩,?_⟩
  · rintro β ⟨hb',_,v,hv,tv⟩
    exact landing_unique H (h0.trans hb') ha.le hv hu tv ht
  · intro he
    rw [critical_eq H he ha hu ht]
    exact ⟨F.shot s,hu,ht⟩

end
