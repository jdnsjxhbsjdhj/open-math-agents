import OMAStatements.S_mo_439242
import Mathlib

/-!
# Intersections of geodesics in an almost flat plane

MathOverflow 439242, question by C M. Proof by @mk1over137-source.
The target is accorneroluca's statement on main.

The geometric argument in `AlmostFlat` uses two indexed coordinates.
Zero total curvature supplies a parallel coframe on the complement.
A direction argument and a quantitative strip estimate give properness:
a trapped tail would sweep out infinite area in a bounded region.
Two height sections also cover an end with a translational period.
The comparison of the two coordinate maps then gives bounded deviations
and uniform length bounds for connectors.

For the global fields used in the construction, the only completeness
input is the geodesic initial value problem. See
`AlmostFlat.Infinity.LocalIntegral.accumulate`.
The final section `AFBridge` verifies the coordinate change, the integral,
the length metric, and the transport comparison for every supplied path.
-/

noncomputable section

namespace AFModel

open MeasureTheory Set Filter
open scoped ContDiff Topology

abbrev Axis := Fin 2
abbrev Plane := Axis → ℝ
abbrev MetricField := Plane → Matrix Axis Axis ℝ
abbrev Curve := ℝ → Plane

def form (g : MetricField) (p u v : Plane) : ℝ :=
  ∑ i, ∑ j, g p i j * u i * v j

def riemannian (g : MetricField) : Prop :=
  (∀ i j, ContDiff ℝ ∞ (fun p => g p i j)) ∧
  (∀ p i j, g p i j = g p j i) ∧
  (∀ p v, v ≠ 0 → 0 < form g p v v)

def pathLength (g : MetricField) (c : Curve) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (form g (c t) (deriv c t) (deriv c t))

def distance (g : MetricField) (p q : Plane) : ℝ :=
  sInf {r | ∃ c : Curve, ContDiff ℝ 1 c ∧ c 0 = p ∧ c 1 = q ∧ pathLength g c = r}

def coordDeriv (i : Axis) (f : Plane → ℝ) (p : Plane) : ℝ :=
  fderiv ℝ f p (Pi.single i 1)

/-- Γᵏᵢⱼ in the global coordinate basis. -/
def christoffel (g : MetricField) (k i j : Axis) (p : Plane) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, (g p)⁻¹ k l *
    (coordDeriv i (fun z => g z j l) p + coordDeriv j (fun z => g z i l) p -
      coordDeriv l (fun z => g z i j) p)

/-- The k-th component of R(e₀,e₁)e₁. -/
def curvatureComponent (g : MetricField) (p : Plane) (k : Axis) : ℝ :=
  coordDeriv 0 (christoffel g k 1 1) p - coordDeriv 1 (christoffel g k 0 1) p +
    ∑ l, (christoffel g l 1 1 p * christoffel g k 0 l p -
            christoffel g l 0 1 p * christoffel g k 1 l p)

def gaussian (g : MetricField) (p : Plane) : ℝ :=
  (∑ k, g p k 0 * curvatureComponent g p k) / (g p).det

def connection (g : MetricField) (p u v : Plane) : Plane :=
  fun k => ∑ i, ∑ j, christoffel g k i j p * u i * v j

def completeGeodesic (g : MetricField) (K : Set Plane) (c : Curve) : Prop :=
  ContDiff ℝ 2 c ∧ ∀ t, c t ∉ K ∧ deriv c t ≠ 0 ∧
    deriv (deriv c) t + connection g (c t) (deriv c t) (deriv c t) = 0

def parallel (g : MetricField) (K : Set Plane) (c d : Curve) : Prop :=
  ∃ (s t : ℝ) (u V : Curve) (a : ℝ),
    ContDiff ℝ 1 u ∧ ContDiff ℝ 1 V ∧ u 0 = c s ∧ u 1 = d t ∧
    a ≠ 0 ∧ V 0 = deriv c s ∧ V 1 = a • deriv d t ∧
    ∀ z ∈ Icc (0 : ℝ) 1, u z ∉ K ∧
      deriv V z + connection g (u z) (deriv u z) (V z) = 0

def complete (g : MetricField) : Prop :=
  ∀ p v : Plane, ∃ x : ℝ → Plane × Plane, x 0 = (p, v) ∧
    ∀ t, HasDerivAt x ((x t).2, -connection g (x t).1 (x t).2 (x t).2) t

def hypotheses (g : MetricField) (K : Set Plane) : Prop :=
  riemannian g ∧ complete g ∧ IsCompact K ∧ IsPreconnected K ∧
  (∀ p ∉ K, gaussian g p = 0) ∧
  (∫ p in K, gaussian g p * Real.sqrt (g p).det) = 0

def conclusions (g : MetricField) (K : Set Plane) (c d : Curve) : Prop :=
  (¬ parallel g K c d → ∃ s t, c s = d t) ∧
  (parallel g K c d → ∃ A : ℝ, ∀ s : ℝ, ∃ t : ℝ, distance g (c s) (d t) ≤ A)

end AFModel
end

noncomputable section
namespace AFBridge
open scoped ContDiff
open AFModel
open OMA.S_mo_439242 (Point PlaneMetric)
def toPlane (p : Point) : Plane := OMA.S_mo_439242.coord p
def toPoint (p : Plane) : Point := (p 0, p 1)
def metric (m : PlaneMetric) : MetricField := fun p => Matrix.of fun i j => m.g i j (toPoint p)
def curve (c : ℝ → Point) : Curve := fun t => toPlane (c t)
def coreSet (K : Set Point) : Set Plane := toPoint ⁻¹' K
@[simp] lemma point_plane (p : Point) : toPoint (toPlane p) = p := by
  simp [toPoint, toPlane, OMA.S_mo_439242.coord]
@[simp] lemma plane_point (p : Plane) : toPlane (toPoint p) = p := by
  funext i
  fin_cases i <;> simp [toPoint, toPlane, OMA.S_mo_439242.coord]
lemma smooth_toPlane : ContDiff ℝ ∞ toPlane := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_fst
  · simpa [toPlane, OMA.S_mo_439242.coord] using
      (contDiff_snd : ContDiff ℝ ∞ (fun p : Point => p.2))
lemma smooth_toPoint : ContDiff ℝ ∞ toPoint :=
  (contDiff_apply ℝ ℝ (0 : Fin 2)).prodMk (contDiff_apply ℝ ℝ (1 : Fin 2))
end AFBridge
end

noncomputable section
namespace AFModel
open Set

def Question : Prop :=
    ∀ (g : MetricField) (K : Set Plane) (c d : Curve),
      hypotheses g K → completeGeodesic g K c → completeGeodesic g K d →
      conclusions g K c d

end AFModel
end


/-!
Straight connectors for arbitrary smooth metrics, and the compact middle of
the developed-ray argument. All endpoints, distances and parallel transports
are those of the source statement.
-/
noncomputable section
open AFModel Set MeasureTheory Filter
open scoped Topology ContDiff

namespace AlmostFlat

def line (p v : Plane) (t : ℝ) : Plane := p + t • v

lemma line_deriv (p v : Plane) (t : ℝ) : HasDerivAt (line p v) v t := by
  have h := ((hasDerivAt_id' t).smul_const v).const_add p
  rw [one_smul] at h
  exact h

lemma line_smooth (p v : Plane) (n : ℕ∞ω) : ContDiff ℝ n (line p v) := by
  unfold line
  fun_prop

lemma length_nonneg (g : MetricField) (c : Curve) : 0 ≤ pathLength g c := by
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _

lemma distance_le_length (g : MetricField) (p q : Plane) (c : Curve)
    (hc : ContDiff ℝ 1 c) (hp : c 0 = p) (hq : c 1 = q) :
    distance g p q ≤ pathLength g c := by
  exact csInf_le (show BddBelow {r | ∃ u : Curve, ContDiff ℝ 1 u ∧ u 0 = p ∧
    u 1 = q ∧ pathLength g u = r} from
    ⟨0, by rintro _ ⟨u, -, -, -, rfl⟩; exact length_nonneg _ _⟩)
    ⟨c, hc, hp, hq, rfl⟩

lemma to_line (g : MetricField) (p q : Plane) :
    distance g p q ≤ ∫ t in (0 : ℝ)..1,
      Real.sqrt (form g (line p (q-p) t) (q-p) (q-p)) := by
  have he : deriv (line p (q-p)) = fun _ => q-p := funext fun t => (line_deriv _ _ t).deriv
  have h := distance_le_length g p q (line p (q-p)) (line_smooth _ _ _)
    (by simp [line]) (by simp [line])
  rwa [pathLength, he] at h

lemma distance_self (g : MetricField) (x : Plane) : distance g x x ≤ 0 := by
  simpa [form] using to_line g x x

variable {g : MetricField} {c d : Curve} {K : Set Plane}

lemma segment_bound (hg : riemannian g) (hc : Continuous c) (p : Plane) (R : ℝ) :
    ∃ B : ℝ, ∀ z ∈ Icc (-R) R, distance g (c z) p ≤ B := by
  let f (x : ℝ × ℝ) := Real.sqrt (form g (line (c x.1) (p-c x.1) x.2) (p-c x.1) (p-c x.1))
  have hf : Continuous f := by
    unfold f form
    apply Continuous.sqrt
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    have ca : Continuous (fun x : ℝ × ℝ => c x.1) := hc.comp continuous_fst
    have cd : Continuous (fun x : ℝ × ℝ => p-c x.1) := continuous_const.sub ca
    have cl : Continuous (fun x : ℝ × ℝ => line (c x.1) (p-c x.1) x.2) :=
      ca.add (continuous_snd.smul cd)
    exact (((hg.1 i j).continuous.comp cl).mul
      ((continuous_apply i).comp cd)).mul ((continuous_apply j).comp cd)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R) |>.prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).bddAbove_image hf.continuousOn
  refine ⟨B, fun z hz => (to_line _ _ _).trans ?_⟩
  have hi : Continuous (fun t => f (z,t)) := hf.comp (continuous_const.prodMk continuous_id)
  have hh := intervalIntegral.integral_mono_on (f := fun t => f (z,t)) (g := fun _ => B)
    (μ := volume) zero_le_one (hi.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    (fun t ht => hB ⟨(z,t), ⟨hz, ht⟩, rfl⟩)
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using hh

/-- A bound on the two tails is sufficient. -/
lemma extend_bound (hg : riemannian g) (hc : Continuous c)
    {R A : ℝ} (htails : ∀ z : ℝ, R ≤ |z| → ∃ t, distance g (c z) (d t) ≤ A) :
    ∃ B : ℝ, ∀ z : ℝ, ∃ t : ℝ, distance g (c z) (d t) ≤ B := by
  obtain ⟨B, hB⟩ := segment_bound hg hc (d 0) R
  refine ⟨max A B, fun z => ?_⟩
  rcases le_total R |z| with h|h
  · obtain ⟨t, ht⟩ := htails z h
    exact ⟨t, ht.trans (le_max_left _ _)⟩
  · exact ⟨0, (hB z (abs_le.mp h)).trans (le_max_right _ _)⟩

lemma constant_on {f : ℝ → Plane} {s : Set ℝ} {x y : ℝ}
    (hs : Convex ℝ s) (hf : Differentiable ℝ f) (hd : ∀ z ∈ s, deriv f z = 0)
    (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z (_ : z ∈ s) => hf z) (C := 0) (fun z hz => by simp [hd z hz]) hs hy hx
  simpa [sub_eq_zero] using h

end AlmostFlat
end

noncomputable section
open Set
open scoped ContDiff

namespace AlmostFlat
/-- The strip has unbounded area even though its width decays. -/
lemma strip_area {ε : ℝ} (he : 0 < ε) (B : ℝ) :
    ∃ X : ℝ, 0 ≤ X ∧ B < ∫ t in (0:ℝ)..X, ε * (1/(1+t)) := by
  let y := max (B/ε) 0 + 1
  have hy : 0 < y := by dsimp [y]; positivity
  let X := Real.exp y - 1
  have hx : 0 ≤ X := by dsimp [X]; linarith [Real.add_one_le_exp y]
  refine ⟨X,hx,?_⟩
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_left (fun x : ℝ => 1/x) 1, integral_one_div]
  · rw [add_zero, div_one, show 1+X=Real.exp y by dsimp [X]; ring, Real.log_exp]
    exact (div_lt_iff₀' he).mp (by dsimp [y]; linarith [le_max_left (B/ε) 0])
  · rw [uIcc_of_le (by linarith)]
    simp

def thin (ε : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ |p.2| < ε / (1+p.1)}

end AlmostFlat
end


/-!
The measure-theoretic contradiction excluding compact strips.
Coordinates in this section are pairs, so the Riemannian area
density w is given in an ordinary real coordinate chart.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace AlmostFlat

lemma thin_measurable (ε : ℝ) : MeasurableSet (thin ε) := by
  exact (measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_lt measurable_snd.abs (measurable_const.div
      (measurable_const.add measurable_fst)))

lemma thin_volume {ε : ℝ} (hε : 0 < ε) : volume (thin ε) = ∞ := by
  by_contra hf
  obtain ⟨T,hT,hB⟩ := strip_area hε (volume (thin ε)).toReal
  let w := fun t : ℝ => ε * (1/(1+t))
  have hw : ContinuousOn w (Icc 0 T) :=
    continuousOn_const.mul (continuousOn_const.div
      (continuousOn_const.add continuousOn_id)
      (fun t ht => by change 1+t ≠ 0; linarith [ht.1]))
  have h0 : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Icc 0 T) := continuousOn_const
  have he := volume_regionBetween_eq_integral
    (μ := volume) h0.integrableOn_Icc hw.integrableOn_Icc measurableSet_Icc
    (fun t ht => by dsimp [w]; have := ht.1; positivity)
  have hsub : regionBetween (fun _ => 0) w (Icc 0 T) ⊆ thin ε := by
    intro p hp
    refine ⟨hp.1.1,?_⟩
    rw [abs_of_pos hp.2.1]
    simpa [w, div_eq_mul_inv] using hp.2.2
  have hle := measure_mono (μ := volume) hsub
  rw [Measure.volume_eq_prod] at hle
  rw [he] at hle
  have hgoal : ENNReal.ofReal (∫ t in (0:ℝ)..T, ε * (1/(1+t))) ≤ volume (thin ε) := by
    rw [intervalIntegral.integral_of_le hT]
    simpa [Measure.volume_eq_prod,w,integral_Icc_eq_integral_Ioc] using hle
  have hgt := (ENNReal.ofReal_lt_ofReal_iff
    (ENNReal.toReal_nonneg.trans_lt hB)).mpr hB
  rw [ENNReal.ofReal_toReal hf] at hgt
  exact (not_lt.mpr hgoal) hgt

/-- If the metric area Jacobian is bounded below on an injective thin
strip then its image cannot be contained in any compact set. -/
lemma no_compact_strip {ε : ℝ} (hε : 0 < ε)
    {E : ℝ × ℝ → ℝ × ℝ} (hinj : InjOn E (thin ε))
    (hd : ∀ z ∈ thin ε, DifferentiableAt ℝ E z)
    {w : ℝ × ℝ → ℝ} (hw : Continuous w)
    (hb : ∀ z ∈ thin ε, (1:ℝ)/2 ≤ |(fderiv ℝ E z).det| * w (E z))
    {S : Set (ℝ × ℝ)} (hS : IsCompact S) :
    ¬ E '' thin ε ⊆ S := by
  intro hs
  have hm := thin_measurable ε
  have hi := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    volume hm (f' := fderiv ℝ E) (fun z hz => (hd z hz).hasFDerivAt.hasFDerivWithinAt)
    hinj (fun x => ENNReal.ofReal (w x))
  have hl : ∞ ≤ ∫⁻ x in E '' thin ε, ENNReal.ofReal (w x) := by
    rw [hi]
    calc
      ∞ = ∫⁻ _ in thin ε, ENNReal.ofReal ((1:ℝ)/2) := by
        rw [setLIntegral_const, thin_volume hε, ENNReal.mul_top (by positivity)]
      _ ≤ _ := setLIntegral_mono' hm (fun z hz => by
        rw [← ENNReal.ofReal_mul (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hb z hz))
  obtain ⟨B,hB⟩ := hS.bddAbove_image hw.continuousOn
  have hu : (∫⁻ x in E '' thin ε, ENNReal.ofReal (w x)) < ∞ := by
    calc
      _ ≤ ∫⁻ _ in E '' thin ε, ENNReal.ofReal B :=
        setLIntegral_mono measurable_const (fun x hx =>
          ENNReal.ofReal_le_ofReal (hB (mem_image_of_mem w (hs hx))))
      _ < ∞ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono hs).trans_lt hS.measure_lt_top)
  exact (not_lt.mpr hl) hu

end AlmostFlat
end


/-!
Uniqueness and affine reparametrization for the actual smooth metric.
-/

noncomputable section
open AFModel Set Filter
open scoped Topology ContDiff

namespace AlmostFlat
variable {g : MetricField} {K : Set Plane} {c d : Curve}

lemma det_pos (hg : riemannian g) (x : Plane) : 0 < (g x).det := by
  have ha : 0 < g x 0 0 := by
    have hp := hg.2.2 x ![1, 0] (by intro h; have hh := congrFun h 0; simp at hh)
    simpa [form, Fin.sum_univ_two] using hp
  have hn : ![-g x 0 1, g x 0 0] ≠ (0 : Plane) := by
    intro h
    have hh := congrFun h 1
    simp at hh
    linarith
  have hp := hg.2.2 x _ hn
  simp [form, Fin.sum_univ_two] at hp
  apply pos_of_mul_pos_right _ ha.le
  rw [Matrix.det_fin_two]
  linarith [hp]

lemma smooth_inverse (hg : riemannian g) (i j : Axis) :
    ContDiff ℝ ∞ (fun p => (g p)⁻¹ i j) := by
  have hd : ContDiff ℝ ∞ (fun p => (g p).det) := by
    simp only [Matrix.det_fin_two]
    exact ((hg.1 0 0).mul (hg.1 1 1)).sub ((hg.1 0 1).mul (hg.1 1 0))
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul]
  refine ContDiff.mul (hd.inv fun p => (det_pos hg p).ne') ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;>
    first | exact hg.1 _ _ | exact (hg.1 _ _).neg

lemma smooth_christoffel (hg : riemannian g) (k i j : Axis) :
    ContDiff ℝ ∞ (christoffel g k i j) := by
  have hd (a b l : Axis) :
      ContDiff ℝ ∞ (coordDeriv a (fun p => g p b l)) :=
    (contDiff_infty_iff_fderiv.mp (hg.1 b l)).2.clm_apply contDiff_const
  unfold christoffel
  refine ContDiff.mul contDiff_const (ContDiff.sum ?_)
  intro l _
  exact (smooth_inverse hg k l).mul (((hd i j l).add (hd j i l)).sub (hd l i j))

def flow (g : MetricField) (w : Plane × Plane) : Plane × Plane :=
  (w.2, -connection g w.1 w.2 w.2)

lemma smooth_flow (hg : riemannian g) : ContDiff ℝ 1 (flow g) := by
  have hv : ContDiff ℝ ∞ (fun x : Plane × Plane => x.2) := contDiff_snd
  have hp : ContDiff ℝ ∞ (fun x : Plane × Plane => x.1) := contDiff_fst
  have hh : ContDiff ℝ ∞ (flow g) := by
    unfold flow
    refine hv.prodMk (ContDiff.neg (contDiff_pi.mpr ?_))
    intro k
    unfold connection
    apply ContDiff.sum
    intro i _
    apply ContDiff.sum
    intro j _
    exact (((smooth_christoffel hg k i j).comp hp).mul
      (contDiff_pi.mp hv i)).mul (contDiff_pi.mp hv j)
  exact hh.of_le (by simp)

lemma flow_unique {x y : ℝ → Plane × Plane} {a : ℝ}
    (hg : riemannian g)
    (hx : ∀ u, HasDerivAt x (flow g (x u)) u)
    (hy : ∀ u, HasDerivAt y (flow g (y u)) u)
    (ha : x a = y a) : ∀ u, x u = y u := by
  have cx : Continuous x := continuous_iff_continuousAt.mpr fun u => (hx u).continuousAt
  have cy : Continuous y := continuous_iff_continuousAt.mpr fun u => (hy u).continuousAt
  have hopen : IsOpen {u | x u = y u} := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    change x u = y u at hu
    obtain ⟨L, S, hS, hL⟩ := (smooth_flow hg).locallyLipschitz (x u)
    have hS' : S ∈ 𝓝 (y u) := hu ▸ hS
    exact ODE_solution_unique_of_eventually (v := fun _ => flow g) (s := fun _ => S)
      (Eventually.of_forall fun _ => hL)
      (((Eventually.of_forall hx)).and (cx.continuousAt hS))
      (((Eventually.of_forall hy)).and (cy.continuousAt hS')) hu
  have hcl : IsClopen {u | x u = y u} := ⟨isClosed_eq cx cy, hopen⟩
  have hall := hcl.eq_univ ⟨a,ha⟩
  intro t
  exact (show t ∈ {u | x u = y u} by rw [hall]; trivial)

lemma conn_scale (g : MetricField) (p v : Plane) (a : ℝ) :
    connection g p (a • v) (a • v) = a • (a • connection g p v v) := by
  ext i
  simp only [connection,Pi.smul_apply,smul_eq_mul, Fin.sum_univ_two]
  ring

def lifted (c : Curve) (a b : ℝ) (t : ℝ) :=
  (c (a*t+b), a • deriv c (a*t+b))

lemma lifted_flow (hc : completeGeodesic g K c) (a b t : ℝ) :
    HasDerivAt (lifted c a b) (flow g (lifted c a b t)) t := by
  have hf : HasDerivAt (fun s => a*s+b) a t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul a).add_const b
  have hc' : ContDiff ℝ 1 (deriv c) := ContDiff.deriv' hc.1
  have h := ((hc.1.differentiable (by norm_num) (a*t+b)).hasDerivAt.scomp t hf).prodMk
    (((hc'.differentiable one_ne_zero (a*t+b)).hasDerivAt.scomp t hf).const_smul a)
  have hd := eq_neg_of_add_eq_zero_left (hc.2 (a*t+b)).2.2
  rw [hd, smul_neg, smul_neg, ← conn_scale] at h
  exact h

/-- Equality of one point and proportional initial velocities implies
identity of the curves after affine change of parameter. -/
theorem coincident_by_tangency (hg : riemannian g) (hc : completeGeodesic g K c)
    (hd : completeGeodesic g K d) {s t a : ℝ}
    (he : c s = d t) (hv : deriv c s = a • deriv d t) :
    ∀ u, c u = d (a*u+(t-a*s)) := by
  have ha : lifted c 1 0 s = lifted d a (t-a*s) s := by
    simp [lifted,he,hv]
  intro u
  have h := flow_unique hg (lifted_flow hc 1 0) (lifted_flow hd a (t-a*s)) ha u
  simpa [lifted] using congrArg Prod.fst h

/-- One transport along a C¹ path disjoint from K. -/
def carry (g : MetricField) (K : Set Plane) (P Q : Plane × Plane) : Prop :=
  ∃ u V : Curve, ContDiff ℝ 1 u ∧ ContDiff ℝ 1 V ∧ u 0 = P.1 ∧ u 1 = Q.1 ∧
    V 0 = P.2 ∧ V 1 = Q.2 ∧ ∀ z ∈ Icc (0 : ℝ) 1, u z ∉ K ∧
      deriv V z + connection g (u z) (deriv u z) (V z) = 0

/-- Trivial linear holonomy on finite concatenations of C¹ paths.
There is no assumption about periods of a developing map. -/
def holonomy (g : MetricField) (K : Set Plane) : Prop :=
  ∀ p v w : Plane, Relation.ReflTransGen (carry g K) (p,v) (p,w) → v = w

lemma conn_scale_two (g : MetricField) (p v : Plane) (a b : ℝ) :
    connection g p (a • v) (b • v) = b • (a • connection g p v v) := by
  ext i
  simp only [connection,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_two]
  ring

lemma geodesic_carry (hc : completeGeodesic g K c) (s t b : ℝ) :
    carry g K (c s, b • deriv c s) (c t, b • deriv c t) := by
  let f := fun z : ℝ => (t-s)*z+s
  have h0 : f 0 = s := by simp [f]
  have h1 : f 1 = t := by simp [f]
  have hcf : ContDiff ℝ 1 f := (contDiff_const.mul contDiff_id).add contDiff_const
  have hd : ContDiff ℝ 1 (deriv c) := ContDiff.deriv' hc.1
  have hc1 : ContDiff ℝ 1 c := hc.1.of_le (by norm_num)
  refine ⟨c ∘ f, b • (deriv c ∘ f), hc1.comp hcf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.smul (hd.comp hcf)
  · exact congrArg c h0
  · exact congrArg c h1
  · simp [h0]
  · simp [h1]
  intro z _
  refine ⟨(hc.2 (f z)).1, ?_⟩
  have hf : HasDerivAt f (t-s) z := by
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul (t-s)).add_const s
  have hder := (hc1.differentiable one_ne_zero (f z)).hasDerivAt.scomp z hf
  have hder' := ((hd.differentiable one_ne_zero (f z)).hasDerivAt.scomp z hf).const_smul b
  rw [hder'.deriv, hder.deriv, Pi.smul_apply, Function.comp_apply, Function.comp_apply,
    conn_scale_two, ← smul_add, ← smul_add, (hc.2 (f z)).2.2, smul_zero, smul_zero]

theorem coincide_given_holonomy (hg : riemannian g) (hh : holonomy g K)
    (hc : completeGeodesic g K c) (hd : completeGeodesic g K d)
    (he : ∃ s t, c s = d t) (hp : parallel g K c d) :
    ∃ a b : ℝ, ∀ z, c z = d (a*z+b) := by
  obtain ⟨s,t,he⟩ := he
  obtain ⟨u,v,γ,V,a,hγ,hV,hγ₀,hγ₁,_,hV₀,hV₁,h⟩ := hp
  have hfirst : carry g K (c s,deriv c s) (c u,deriv c u) := by
    simpa only [one_smul] using geodesic_carry hc s u 1
  have hmid : carry g K (c u,deriv c u) (d v,a • deriv d v) :=
    ⟨γ,V,hγ,hV,hγ₀,hγ₁,hV₀,hV₁,h⟩
  have hlast := geodesic_carry hd v t a
  rw [← he] at hlast
  have ht := hh (c s) (deriv c s) (a • deriv d t)
    (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single hfirst) hmid) hlast)
  exact ⟨a,t-a*s,coincident_by_tangency hg hc hd he ht⟩

end AlmostFlat
end

noncomputable section
open AFModel Set MeasureTheory Filter
open scoped Real Topology ContDiff
namespace AlmostFlat.Ends

/-- A parallel orthonormal coframe over the complement. -/
structure Coframe (g : MetricField) (K : Set Plane) where
  A : Plane → Plane →L[ℝ] Plane
  smooth : ∀ p ∉ K, ContDiffAt ℝ 1 A p
  metric : ∀ p ∉ K, ∀ u v : Plane, form g p u v = A p u 0 * A p v 0 + A p u 1 * A p v 1
  rule : ∀ p ∉ K, ∀ u v : Plane, fderiv ℝ A p u v = A p (connection g p u v)

end AlmostFlat.Ends
end

noncomputable section
open AFModel Set MeasureTheory Filter
open scoped Real Topology ContDiff
namespace AlmostFlat.Ends

variable {g : MetricField} {K : Set Plane} {u V c d : Curve}

theorem Coframe.invertible (F : Coframe g K) (hg : riemannian g)
    {p : Plane} (hp : p ∉ K) : (F.A p).IsInvertible := by
  have hi : Function.Injective ((F.A p : Plane →ₗ[ℝ] Plane)) := by
    intro v w h
    by_contra hne
    have hpos := hg.2.2 p (v-w) (sub_ne_zero.mpr hne)
    change F.A p v = F.A p w at h
    rw [F.metric p hp,map_sub,h,sub_self] at hpos
    simp at hpos
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi)), rfl⟩

/-- Covariant differentiation along a curve in a parallel coframe. -/
lemma Coframe.along (F : Coframe g K) (hu : ContDiff ℝ 1 u) (hV : ContDiff ℝ 1 V)
    {x : ℝ} (hx : u x ∉ K) :
    HasDerivAt (fun z => F.A (u z) (V z))
      (F.A (u x) (deriv V x + connection g (u x) (deriv u x) (V x))) x := by
  have hf := (((F.smooth _ hx).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
    x (hu.differentiable one_ne_zero x).hasDerivAt).clm_apply (hV.differentiable one_ne_zero x).hasDerivAt
  refine hf.congr_deriv ?_
  rw [F.rule (u x) hx, add_comm, map_add]
  rfl

theorem Coframe.carry_constant (F : Coframe g K) {P Q : Plane × Plane} (h : carry g K P Q) :
    P.1 ∉ K ∧ Q.1 ∉ K ∧ F.A P.1 P.2 = F.A Q.1 Q.2 := by
  obtain ⟨u,V,hu,hV,h₀,h₁,v₀,v₁,he⟩ := h
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have o : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  rw [← h₀,← h₁,← v₀,← v₁]
  refine ⟨(he 0 z).1,(he 1 o).1,?_⟩
  have hc (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun x => F.A (u x) (V x)) 0 t := by
    simpa only [(he t ht).2, map_zero] using F.along hu hV (he t ht).1
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hc t ht).differentiableAt) (C := 0)
    (fun t ht => by rw [(hc t ht).deriv,norm_zero]) (convex_Icc 0 1) o z
  simpa [sub_eq_zero] using hh

theorem Coframe.trivial_holonomy (F : Coframe g K) (hg : riemannian g) :
    holonomy g K := by
  classical
  let E : Plane × Plane → Plane := fun P => if P.1 ∈ K then P.2 else F.A P.1 P.2
  have hE {P Q : Plane × Plane} (h : Relation.ReflTransGen (carry g K) P Q) :
      E P = E Q := by
    induction h with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨h₀,h₁,he⟩ := F.carry_constant step
      exact ih.trans (by simp only [E,if_neg h₀,if_neg h₁,he])
  intro p v w h
  by_cases hp : p ∈ K
  · simpa [E,hp] using hE h
  · apply (F.invertible hg hp).injective
    simpa [E,hp] using hE h

def Coframe.velocity (F : Coframe g K) (c : Curve) : Plane := F.A (c 0) (deriv c 0)

theorem Coframe.constant_velocity (F : Coframe g K) (hc : completeGeodesic g K c) (s : ℝ) :
    F.A (c s) (deriv c s) = F.velocity c := by
  simpa only [one_smul,Coframe.velocity] using (F.carry_constant (geodesic_carry hc s 0 1)).2.2

theorem Coframe.nonzero (F : Coframe g K) (hg : riemannian g)
    (hc : completeGeodesic g K c) : F.velocity c ≠ 0 := by
  intro he
  apply (hc.2 0).2.1
  apply (F.invertible hg (hc.2 0).1).injective
  exact he.trans (map_zero _).symm

/-- The frame constructs an actual parallel field along any smooth connector.
Reparametrizing by a cosine keeps its entire real domain in the complement. -/
theorem Coframe.lift (F : Coframe g K) (hg : riemannian g) (hu : ContDiff ℝ 1 u)
    (hk : ∀ t ∈ Icc (0:ℝ) 1, u t ∉ K) (v : Plane) :
    ∃ U W : Curve, ContDiff ℝ 1 U ∧ ContDiff ℝ 1 W ∧ U 0 = u 0 ∧ U 1 = u 1 ∧
      (∀ t : ℝ, F.A (U t) (W t) = v) ∧
      ∀ z ∈ Icc (0:ℝ) 1, U z ∉ K ∧
        deriv W z + connection g (U z) (deriv U z) (W z) = 0 := by
  let τ := fun z : ℝ => (1 - Real.cos (π*z))/2
  let U := u ∘ τ
  have hτ : ContDiff ℝ 1 τ := by unfold τ; fun_prop
  have hU : ContDiff ℝ 1 U := hu.comp hτ
  have hK (z : ℝ) : U z ∉ K := hk _ ⟨by dsimp [τ]; linarith [Real.cos_le_one (π*z)],
    by dsimp [τ]; linarith [Real.neg_one_le_cos (π*z)]⟩
  let W : Curve := fun t => (F.A (U t)).inverse v
  have hW : ContDiff ℝ 1 W := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    exact ((F.invertible hg (hK t)).contDiffAt_map_inverse.comp t
      ((F.smooth (U t) (hK t)).comp t hU.contDiffAt)).clm_apply contDiffAt_const
  have he (z : ℝ) : F.A (U z) (W z) = v :=
    (F.invertible hg (hK z)).self_apply_inverse v
  refine ⟨U,W,hU,hW,by simp [U,τ],by norm_num [U,τ],he,?_⟩
  intro z _
  refine ⟨hK z, (F.invertible hg (hK z)).injective ?_⟩
  have hd := (F.along hU hW (hK z)).deriv
  rw [show (fun t => F.A (U t) (W t)) = (fun _ => v) from funext he, deriv_const] at hd
  exact hd.symm.trans (map_zero _).symm

end AlmostFlat.Ends
end

noncomputable section
open AFModel Set Filter
open scoped ContDiff Topology
namespace AlmostFlat.Ends

variable {g : MetricField} {K : Set Plane} {A : Plane → Plane →L[ℝ] Plane}
  {p : Plane}

def unit (i : Axis) : Plane := Pi.single i 1
def dot (v w : Plane) := v 0 * w 0 + v 1 * w 1

lemma split (v : Plane) : v = v 0 • unit 0 + v 1 • unit 1 := by
  ext i
  fin_cases i <;> simp [unit]

lemma metric_unit (g : MetricField) (p : Plane) (i j : Axis) :
    form g p (unit i) (unit j) = g p i j := by
  simp [form,unit,Pi.single_apply,mul_ite]

lemma conn_unit (g : MetricField) (p : Plane) (i j k : Axis) :
    connection g p (unit i) (unit j) k = christoffel g k i j p := by
  simp [connection,unit,Pi.single_apply,mul_ite]

lemma metric_partial (hK : IsClosed K) (hp : p ∉ K)
    (hs : ContDiffAt ℝ 1 A p)
    (hm : ∀ q ∉ K, ∀ u v : Plane, form g q u v = dot (A q u) (A q v))
    (i j l : Axis) :
    coordDeriv i (fun q => g q j l) p =
      dot (fderiv ℝ A p (unit i) (unit j)) (A p (unit l)) +
      dot (A p (unit j)) (fderiv ℝ A p (unit i) (unit l)) := by
  have h (m k : Axis) :=
    (hasFDerivAt_apply (𝕜 := ℝ) k (A p (unit m))).comp p
      ((hs.differentiableAt one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const (unit m) p))
  have hfg := (((h j 0).mul (h l 0)).add ((h j 1).mul (h l 1))).congr_of_eventuallyEq
    (f₁ := fun q => g q j l) (by
      filter_upwards [hK.isOpen_compl.mem_nhds (show p ∈ Kᶜ from hp)] with q hq
      rw [← metric_unit g q j l,hm q hq]
      rfl)
  unfold coordDeriv
  rw [hfg.fderiv]
  simp [dot,unit]
  ring

/-- Lower the first index of the coordinate connection. -/
lemma lower (hg : riemannian g) (p : Plane) (i j l : Axis) :
    2 * form g p (connection g p (unit i) (unit j)) (unit l) =
    coordDeriv i (fun q => g q j l) p + coordDeriv j (fun q => g q i l) p -
    coordDeriv l (fun q => g q i j) p := by
  let X (n : Axis) := coordDeriv i (fun q => g q j n) p +
    coordDeriv j (fun q => g q i n) p - coordDeriv n (fun q => g q i j) p
  have h (n : Axis) :
      ∑ k, g p k l * (g p)⁻¹ k n = (if l = n then 1 else 0) := by
    have hm := congrArg (fun M : Matrix Axis Axis ℝ => M l n)
      (Matrix.mul_nonsing_inv (g p) (isUnit_iff_ne_zero.mpr (det_pos hg p).ne'))
    simpa only [Matrix.mul_apply, Matrix.one_apply, hg.2.1 p l] using hm
  have he (k : Axis) : 2 * connection g p (unit i) (unit j) k =
      ∑ n, (g p)⁻¹ k n * X n := by
    rw [conn_unit,christoffel]
    unfold X
    ring
  calc
    _ = ∑ k, g p k l * (2 * connection g p (unit i) (unit j) k) := by
      simp [form,unit,Pi.single_apply,mul_ite,mul_left_comm,mul_add]
    _ = ∑ k, ∑ n, g p k l * ((g p)⁻¹ k n * X n) := by simp_rw [he,Finset.mul_sum]
    _ = ∑ n, (∑ k, g p k l * (g p)⁻¹ k n) * X n := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul,mul_assoc]
    _ = X l := by simp [h,ite_mul]
    _ = _ := rfl

lemma unit_rule (hg : riemannian g) (hK : IsClosed K) (hp : p ∉ K)
    (hs : ContDiffAt ℝ 1 A p)
    (hm : ∀ q ∉ K, ∀ u v : Plane, form g q u v = dot (A q u) (A q v))
    (hc : ∀ u v : Plane, fderiv ℝ A p u v = fderiv ℝ A p v u)
    (i j : Axis) :
    fderiv ℝ A p (unit i) (unit j) = A p (connection g p (unit i) (unit j)) := by
  let X := fderiv ℝ A p (unit i) (unit j) - A p (connection g p (unit i) (unit j))
  have hz (l : Axis) : dot X (A p (unit l)) = 0 := by
    have he := lower hg p i j l
    rw [hm p hp, metric_partial hK hp hs hm, metric_partial hK hp hs hm,
      metric_partial hK hp hs hm, hc (unit j) (unit i), hc (unit l) (unit j),
      hc (unit l) (unit i)] at he
    simp only [X,dot,Pi.sub_apply] at *
    linear_combination -he / 2
  have hi : Function.Injective (A p : Plane →ₗ[ℝ] Plane) := by
    intro v w h
    by_contra hne
    have hpos := hg.2.2 p (v-w) (sub_ne_zero.mpr hne)
    change A p v = A p w at h
    rw [hm p hp,map_sub,h,sub_self] at hpos
    simp [dot] at hpos
  obtain ⟨w,hw⟩ := LinearMap.injective_iff_surjective.mp hi X
  change A p w = X at hw
  have he : dot X X = 0 := by
    calc
      _ = dot X (A p w) := by rw [hw]
      _ = _ := by
        rw [split w, map_add, map_smul, map_smul]
        simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        have h₀ := hz 0
        have h₁ := hz 1
        unfold dot at h₀ h₁
        linear_combination w 0 * h₀ + w 1 * h₁
  have hwz : w = 0 := by
    by_contra hn
    have hpos := hg.2.2 p w hn
    rw [hm p hp,hw,he] at hpos
    exact lt_irrefl _ hpos
  apply sub_eq_zero.mp
  exact hw.symm.trans (by rw [hwz,map_zero])

lemma conn_expand (g : MetricField) (p u v : Plane) :
    connection g p u v =
    u 0 • (v 0 • connection g p (unit 0) (unit 0) + v 1 • connection g p (unit 0) (unit 1)) +
    u 1 • (v 0 • connection g p (unit 1) (unit 0) + v 1 • connection g p (unit 1) (unit 1)) := by
  ext k
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,conn_unit]
  simp only [connection,Fin.sum_univ_two]
  ring

/-- A closed orthonormal coframe is parallel. -/
def closedFrame (hg : riemannian g) (hK : IsClosed K) (A : Plane → Plane →L[ℝ] Plane)
    (hs : ∀ p ∉ K, ContDiffAt ℝ 1 A p)
    (hm : ∀ p ∉ K, ∀ u v : Plane, form g p u v = dot (A p u) (A p v))
    (hc : ∀ p ∉ K, ∀ u v : Plane, fderiv ℝ A p u v = fderiv ℝ A p v u) :
    Coframe g K where
  A := A
  smooth := hs
  metric := hm
  rule := by
    intro p hp u v
    have he := unit_rule hg hK hp (hs p hp) hm (hc p hp)
    rw [conn_expand]
    conv_lhs => rw [split u,split v]
    simp only [map_add,map_smul,add_apply,smul_apply,he]
    module

def flatCoordinates (g : MetricField) (K : Set Plane) (Y : Plane → Plane) : Prop :=
  ∀ p ∉ K, ContDiffAt ℝ 2 Y p ∧
    ∀ u v : Plane, form g p u v = dot (fderiv ℝ Y p u) (fderiv ℝ Y p v)

def flatCoordinates.frame (hg : riemannian g) (hK : IsClosed K)
    {Y : Plane → Plane} (h : flatCoordinates g K Y) : Coframe g K :=
  closedFrame hg hK (fderiv ℝ Y)
    (fun p hp => (h p hp).1.fderiv_right (by norm_num)) (fun p hp => (h p hp).2)
    (fun p hp => (h p hp).1.isSymmSndFDerivAt (by simp))

end AlmostFlat.Ends
end

noncomputable section
open AFModel Set MeasureTheory Filter
open scoped Real Topology ContDiff
namespace AlmostFlat.Ends

variable {g : MetricField} {K : Set Plane} {c d : Curve} {F : Coframe g K}
  {Y : OpenPartialHomeomorph Plane Plane}

/-- A single coordinate patch on a side of the end. The images of vertical
lines far out are intervals. No restriction on the translational periods
of the full flat component is imposed. -/
structure Patch (F : Coframe g K) (Y : OpenPartialHomeomorph Plane Plane) (B R : ℝ) : Prop where
  outside : ∀ p ∈ Y.source, p ∉ K
  smooth : ∀ p ∈ Y.source, ContDiffAt ℝ 1 Y p
  derivative : ∀ p ∈ Y.source, HasFDerivAt Y (F.A p) p
  lower : ∀ p ∈ Y.target, -B ≤ p 1
  vertical : ∀ p ∈ Y.target, ∀ q ∈ Y.target, R ≤ |p 0| → q 0 = p 0 →
    ∀ z ∈ Icc (0:ℝ) 1, line p (q-p) z ∈ Y.target

variable {B R T : ℝ}

lemma Patch.inverse_smooth (h : Patch F Y B R) (hg : riemannian g)
    {q : Plane} (hq : q ∈ Y.target) : ContDiffAt ℝ 1 Y.symm q := by
  obtain ⟨L,hL⟩ := F.invertible hg (h.outside _ (Y.map_target hq))
  exact Y.contDiffAt_symm (f₀' := L) hq (by rw [hL]; exact h.derivative _ (Y.map_target hq))
    (h.smooth _ (Y.map_target hq))

/-- A constant-speed chord can be traversed by a cosine reparametrization.
This keeps the path on the whole real line in the chart, even when the full
straight line through the chord hits the obstacle. -/
lemma Patch.chord (h : Patch F Y B R) (hg : riemannian g) {p q w : Plane}
    (hp : p ∈ Y.source) (hq : q ∈ Y.source) (hQ : Y q = Y p + w)
    (hz : ∀ z ∈ Icc (0:ℝ) 1, line (Y p) w z ∈ Y.target) :
    ∃ u : Curve, ContDiff ℝ 1 u ∧ u 0 = p ∧ u 1 = q ∧
      (∀ z ∈ Icc (0:ℝ) 1, u z ∉ K) ∧ pathLength g u ≤ π/2 * Real.sqrt (dot w w) := by
  let τ : ℝ → ℝ := fun z => (1-Real.cos (π*z))/2
  let X := line (Y p) w ∘ τ
  let u : Curve := Y.symm ∘ X
  have hτ : ContDiff ℝ 1 τ := by unfold τ; fun_prop
  have hX : ContDiff ℝ 1 X := (line_smooth _ _ _).comp hτ
  have hm (z : ℝ) : X z ∈ Y.target := hz _ ⟨by dsimp [τ]; linarith [Real.cos_le_one (π*z)],
    by dsimp [τ]; linarith [Real.neg_one_le_cos (π*z)]⟩
  have hu : ContDiff ℝ 1 u := contDiff_iff_contDiffAt.mpr fun z =>
    (h.inverse_smooth hg (hm z)).comp z hX.contDiffAt
  have hk (z : ℝ) : u z ∉ K := h.outside _ (Y.map_target (hm z))
  have hY : Y ∘ u = X := funext fun z => Y.right_inv (hm z)
  have hu₀ : u 0 = p := by
    have h₀ : X 0 = Y p := by simp [X,line,τ]
    exact (congrArg Y.symm h₀).trans (Y.left_inv hp)
  have hu₁ : u 1 = q := by
    have h₁ : X 1 = Y q := by norm_num [X,line,τ,hQ]
    exact (congrArg Y.symm h₁).trans (Y.left_inv hq)
  refine ⟨u,hu,hu₀,hu₁,fun z _ => hk z,?_⟩
  let a := fun z : ℝ => Real.sin (π*z)*π/2
  have hτ' (z : ℝ) : HasDerivAt τ (a z) z := by
    have ht := ((((hasDerivAt_id' z).const_mul π).cos).const_sub 1).div_const 2
    simpa only [a,mul_one,neg_mul,neg_neg] using ht
  have hder (z : ℝ) : F.A (u z) (deriv u z) = a z • w := by
    have hv := ((h.derivative _ (Y.map_target (hm z))).comp_hasDerivAt z
      (hu.differentiable one_ne_zero z).hasDerivAt).deriv
    rw [hY] at hv
    exact hv.symm.trans ((line_deriv _ _ (τ z)).scomp z (hτ' z)).deriv
  have speed (z : ℝ) : Real.sqrt (form g (u z) (deriv u z) (deriv u z)) =
      |a z| * Real.sqrt (dot w w) := by
    rw [show form g (u z) (deriv u z) (deriv u z) =
        dot (F.A (u z) (deriv u z)) (F.A (u z) (deriv u z)) from F.metric _ (hk z) _ _,hder]
    have he : dot (a z • w) (a z • w) = (a z)^2 * dot w w := by
      simp only [dot,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hf : Continuous (fun z => |a z| * Real.sqrt (dot w w)) := by
    unfold a
    fun_prop
  unfold pathLength
  simp_rw [speed]
  have hle := intervalIntegral.integral_mono_on (f := fun z => |a z| * Real.sqrt (dot w w))
    (g := fun _ => π/2 * Real.sqrt (dot w w)) (μ := volume) zero_le_one
    (hf.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) (by
      intro z _
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      unfold a
      rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      gcongr
      simpa using mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (π*z)) Real.pi_pos.le)
  simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using hle

end AlmostFlat.Ends
end

/-!
An algebraic version of the winding-number argument. Consider functions
integrable against the curvature density that locally near every point
of K depend only on one coordinate. A function belonging to both spaces
is locally constant on K. Connectedness and zero total mass therefore
let us glue integration on one space with zero on the other.
-/
noncomputable section
namespace AlmostFlat.Cuts
open MeasureTheory Set Filter
open scoped Topology Interval
abbrev Pt := ℝ × ℝ
abbrev Fn := Pt → ℝ
variable {K : Set Pt} {ρ : Fn}

def side (K : Set Pt) (ρ : Fn) (π : Fn) : Submodule ℝ Fn where
  carrier := {f | Integrable (fun z => f z * ρ z) ∧
    ∀ p ∈ K, ∀ᶠ w : Pt × Pt in 𝓝 (p,p), π w.1 = π w.2 → f w.1 = f w.2}
  zero_mem' := by simp
  add_mem' := by
    intro f h hf hh
    refine ⟨?_,?_⟩
    · simp only [Pi.add_apply,add_mul]
      exact hf.1.add hh.1
    intro p hp
    filter_upwards [hf.2 p hp,hh.2 p hp] with w h₁ h₂ he
    simp only [Pi.add_apply,h₁ he,h₂ he]
  smul_mem' := by
    intro c f hf
    refine ⟨?_,?_⟩
    · simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]
      exact hf.1.const_mul c
    intro p hp
    filter_upwards [hf.2 p hp] with w h₁ he
    simp only [Pi.smul_apply,h₁ he]

def mass (ρ f : Fn) : ℝ := ∫ z, f z * ρ z

lemma constant_on {Y : Type} (f : Pt → Y) (hc : IsPreconnected K)
    (hl : ∀ p ∈ K, ∀ᶠ z in 𝓝 p, f z = f p) {x y : Pt} (hx : x ∈ K) (hy : y ∈ K) :
    f x = f y := by
  let _ : TopologicalSpace Y := ⊥
  let _ : DiscreteTopology Y := ⟨rfl⟩
  have hco : ContinuousOn f K := by
    intro z hz
    exact ((continuousAt_const (y := f z)).congr ((hl z hz).mono fun _ he => he.symm)).continuousWithinAt
  exact hc.constant hco hx hy

lemma both {f : Fn} (hc : IsPreconnected K) (hz : ∀ z ∉ K, ρ z = 0)
    (ht : (∫ z, ρ z) = 0) (hf : f ∈ side K ρ Prod.fst) (hs : f ∈ side K ρ Prod.snd) :
    mass ρ f = 0 := by
  have hl (p : Pt) (hp : p ∈ K) : ∀ᶠ z in 𝓝 p, f z = f p := by
    have h1 : Tendsto (fun z : Pt => (z,(z.1,p.2))) (𝓝 p) (𝓝 (p,p)) := by
      exact continuousAt_id.prodMk_nhds (continuousAt_fst.prodMk_nhds continuousAt_const)
    have h2 : Tendsto (fun z : Pt => ((z.1,p.2),p)) (𝓝 p) (𝓝 (p,p)) := by
      exact (continuousAt_fst.prodMk_nhds continuousAt_const).prodMk_nhds continuousAt_const
    filter_upwards [h1.eventually (hf.2 p hp),h2.eventually (hs.2 p hp)] with z hz hy
    exact (hz rfl).trans (hy rfl)
  have he : ∃ c, ∀ z ∈ K, f z = c := by
    rcases K.eq_empty_or_nonempty with rfl | ⟨p,hp⟩
    · exact ⟨0,by simp⟩
    refine ⟨f p,fun z hz => ?_⟩
    exact constant_on f hc hl hz hp
  obtain ⟨c,hc⟩ := he
  have h : (fun z => f z * ρ z) = fun z => c * ρ z := by
    ext z
    by_cases h : z ∈ K
    · rw [hc z h]
    · simp [hz z h]
  unfold mass
  rw [h, integral_const_mul, ht, mul_zero]

def integralMap (K : Set Pt) (ρ : Fn) : Fn →ₗ.[ℝ] ℝ :=
  ⟨side K ρ Prod.snd, {
    toFun := fun f => mass ρ f
    map_add' := by
      intro f h
      change (∫ z, (f.val z + h.val z) * ρ z) = _
      simp only [add_mul]
      exact integral_add f.property.1 h.property.1
    map_smul' := by
      intro c f
      change (∫ z, c * f.val z * ρ z) = c * mass ρ f
      simp only [mul_assoc]
      exact integral_const_mul _ _
  }⟩

def nullMap (K : Set Pt) (ρ : Fn) : Fn →ₗ.[ℝ] ℝ := ⟨side K ρ Prod.fst,0⟩

theorem extend (hc : IsPreconnected K) (hz : ∀ z ∉ K, ρ z = 0)
    (ht : (∫ z, ρ z) = 0) :
    ∃ L : Fn →ₗ[ℝ] ℝ, (∀ f ∈ side K ρ Prod.fst, L f = 0) ∧
      (∀ f ∈ side K ρ Prod.snd, L f = mass ρ f) := by
  let f := nullMap K ρ
  let g := integralMap K ρ
  have h : ∀ x : f.domain, ∀ y : g.domain, (x : Fn) = y → f x = g y := by
    intro x y e
    exact (both hc hz ht (e ▸ x.property) y.property).symm
  obtain ⟨L,hL⟩ := (f.sup g h).toFun.exists_extend
  have hm (x : (f.sup g h).domain) : L x = f.sup g h x := DFunLike.congr_fun hL x
  refine ⟨L,?_,?_⟩
  · intro x hx
    have h' := f.left_le_sup g h
    exact (hm ⟨x,h'.1 hx⟩).trans (@h'.2 ⟨x,hx⟩ ⟨x,h'.1 hx⟩ rfl).symm
  · intro x hx
    have h' := f.right_le_sup g h
    exact (hm ⟨x,h'.1 hx⟩).trans (@h'.2 ⟨x,hx⟩ ⟨x,h'.1 hx⟩ rfl).symm

def quad (a b : ℝ) (z : Pt) : ℝ := if z.1 ≤ a ∧ z.2 ≤ b then 1 else 0
lemma int_quad (hρ : Integrable ρ) (a b : ℝ) :
    Integrable (fun z => quad a b z * ρ z) := by
  have e : (fun z => quad a b z * ρ z) = (Iic a ×ˢ Iic b).indicator ρ := by
    ext z
    simp only [quad,Set.indicator,Set.mem_prod,Set.mem_Iic,ite_mul,one_mul,zero_mul]
  rw [e]
  exact hρ.indicator (measurableSet_Iic.prod measurableSet_Iic)

lemma hside (hρ : Integrable ρ) (a b y : ℝ) (h : ∀ t ∈ uIcc a b, (t,y) ∉ K) :
    quad b y - quad a y ∈ side K ρ Prod.fst := by
  refine ⟨?_,?_⟩
  · simp only [Pi.sub_apply, sub_mul]
    exact (int_quad hρ b y).sub (int_quad hρ a y)
  rintro ⟨s,t⟩ hp
  by_cases hs : s ∈ uIcc a b
  · have ht : t ≠ y := by rintro rfl; exact h s hs hp
    have he : ∀ᶠ z in 𝓝 t, z ≤ y ↔ t ≤ y := by
      rcases lt_or_gt_of_ne ht with hl | hl
      · exact (gt_mem_nhds hl : ∀ᶠ z in 𝓝 t, z < y).mono fun z hz => iff_of_true hz.le hl.le
      · exact (lt_mem_nhds hl : ∀ᶠ z in 𝓝 t, y < z).mono fun z hz =>
          iff_of_false (not_le.mpr hz) (not_le.mpr hl)
    have h1 : Tendsto (fun w : Pt × Pt => w.1.2) (𝓝 ((s,t),(s,t))) (𝓝 t) :=
      (continuous_snd.comp continuous_fst).continuousAt
    have h2 : Tendsto (fun w : Pt × Pt => w.2.2) (𝓝 ((s,t),(s,t))) (𝓝 t) :=
      (continuous_snd.comp continuous_snd).continuousAt
    filter_upwards [h1.eventually he,h2.eventually he] with w e1 e2 e
    simp only [Pi.sub_apply,quad,e,e1,e2]
  · have he : ∀ᶠ z in 𝓝 s, z ≤ a ↔ z ≤ b := by
      filter_upwards [(isClosed_Icc (a := min a b) (b := max a b)).isOpen_compl.mem_nhds hs] with z hz
      simp only [mem_compl_iff,mem_Icc,not_and_or,not_le,lt_min_iff,max_lt_iff] at hz
      grind
    have h1 : Tendsto (fun w : Pt × Pt => w.1.1) (𝓝 ((s,t),(s,t))) (𝓝 s) :=
      (continuous_fst.comp continuous_fst).continuousAt
    filter_upwards [h1.eventually he] with w e1 e
    simp only [Pi.sub_apply,quad,← e,e1,sub_self]

lemma vside (hρ : Integrable ρ) (a b y : ℝ) (h : ∀ t ∈ uIcc a b, (y,t) ∉ K) :
    quad y b - quad y a ∈ side K ρ Prod.snd := by
  refine ⟨?_,?_⟩
  · simp only [Pi.sub_apply, sub_mul]
    exact (int_quad hρ y b).sub (int_quad hρ y a)
  rintro ⟨t,s⟩ hp
  by_cases hs : s ∈ uIcc a b
  · have ht : t ≠ y := by rintro rfl; exact h s hs hp
    have he : ∀ᶠ z in 𝓝 t, z ≤ y ↔ t ≤ y := by
      rcases lt_or_gt_of_ne ht with hl | hl
      · exact (gt_mem_nhds hl : ∀ᶠ z in 𝓝 t, z < y).mono fun z hz => iff_of_true hz.le hl.le
      · exact (lt_mem_nhds hl : ∀ᶠ z in 𝓝 t, y < z).mono fun z hz =>
          iff_of_false (not_le.mpr hz) (not_le.mpr hl)
    have h1 : Tendsto (fun w : Pt × Pt => w.1.1) (𝓝 ((t,s),(t,s))) (𝓝 t) :=
      (continuous_fst.comp continuous_fst).continuousAt
    have h2 : Tendsto (fun w : Pt × Pt => w.2.1) (𝓝 ((t,s),(t,s))) (𝓝 t) :=
      (continuous_fst.comp continuous_snd).continuousAt
    filter_upwards [h1.eventually he,h2.eventually he] with w e1 e2 e
    simp only [Pi.sub_apply,quad,e,e1,e2]
  · have he : ∀ᶠ z in 𝓝 s, z ≤ a ↔ z ≤ b := by
      filter_upwards [(isClosed_Icc (a := min a b) (b := max a b)).isOpen_compl.mem_nhds hs] with z hz
      simp only [mem_compl_iff,mem_Icc,not_and_or,not_le,lt_min_iff,max_lt_iff] at hz
      grind
    have h1 : Tendsto (fun w : Pt × Pt => w.1.2) (𝓝 ((t,s),(t,s))) (𝓝 s) :=
      (continuous_snd.comp continuous_fst).continuousAt
    filter_upwards [h1.eventually he] with w e1 e
    simp only [Pi.sub_apply,quad,← e,e1,sub_self]

lemma rect_mass (hρ : Integrable ρ) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    mass ρ (quad b d - quad b c) - mass ρ (quad a d - quad a c) =
      ∫ z in Icc (a,c) (b,d), ρ z := by
  have e : (fun z => (quad b d - quad b c) z * ρ z - (quad a d - quad a c) z * ρ z) =
      (Ioc a b ×ˢ Ioc c d).indicator ρ := by
    ext z
    simp only [quad, Pi.sub_apply, Set.indicator,Set.mem_prod,mem_Ioc]
    split_ifs <;> first | ring1 | exfalso; grind
  have hi (x : ℝ) : Integrable (fun z => (quad x d - quad x c) z * ρ z) := by
    simp only [Pi.sub_apply,sub_mul]
    exact (int_quad hρ _ _).sub (int_quad hρ _ _)
  have hx : (Ioc a b : Set ℝ) ∘ Prod.fst =ᵐ[(volume : Measure Pt)] Icc a b ∘ Prod.fst :=
    Measure.quasiMeasurePreserving_fst.ae_eq (Ioc_ae_eq_Icc (μ := volume))
  have hy : (Ioc c d : Set ℝ) ∘ Prod.snd =ᵐ[(volume : Measure Pt)] Icc c d ∘ Prod.snd :=
    Measure.quasiMeasurePreserving_snd.ae_eq (Ioc_ae_eq_Icc (μ := volume))
  unfold mass
  rw [← integral_sub (hi b) (hi a), e, integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc),
    Icc_prod_eq]
  apply setIntegral_congr_set
  filter_upwards [hx,hy] with z hx hy
  change (z.1 ∈ Ioc a b ∧ z.2 ∈ Ioc c d) = (z.1 ∈ Icc a b ∧ z.2 ∈ Icc c d)
  exact congrArg₂ And hx hy

end AlmostFlat.Cuts
end

noncomputable section
namespace AlmostFlat.Cuts
open MeasureTheory Set Filter
open scoped Topology Interval ContDiff
variable {K : Set Pt} {ρ α β : Fn}

/-- Curl of a one-form in ordinary Cartesian coordinates. -/
def density (α β : Fn) (z : Pt) :=
  fderiv ℝ β z (1,0) - fderiv ℝ α z (0,1)

lemma dense_cont (ha : ContDiff ℝ ∞ α) (hb : ContDiff ℝ ∞ β) :
    Continuous (density α β) :=
  ((contDiff_infty_iff_fderiv.mp hb).2.continuous.clm_apply continuous_const).sub
    ((contDiff_infty_iff_fderiv.mp ha).2.continuous.clm_apply continuous_const)

def dx (α : Fn) (a b y : ℝ) := ∫ t in a..b, α (t,y)
def dy (β : Fn) (x c d : ℝ) := ∫ t in c..d, β (x,t)

lemma green_le (ha : ContDiff ℝ ∞ α) (hb : ContDiff ℝ ∞ β)
    (hi : Integrable (density α β)) (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    mass (density α β) (quad b d - quad b c) - mass (density α β) (quad a d - quad a c) =
      dx α a b c - dx α a b d + dy β b c d - dy β a c d := by
  rw [rect_mass hi hab hcd]
  have h := integral_divergence_prod_Icc_of_hasFDerivAt_of_le β (-α)
    (fderiv ℝ β) (fun z => -fderiv ℝ α z) (a,c) (b,d) ⟨hab,hcd⟩
    hb.continuous.continuousOn ha.continuous.neg.continuousOn
    (fun z _ => (hb.differentiable (by simp) z).hasFDerivAt)
    (fun z _ => (ha.differentiable (by simp) z).hasFDerivAt.neg)
  simp only [neg_apply,Pi.neg_apply, ← sub_eq_add_neg, intervalIntegral.integral_neg] at h
  unfold density
  rw [h hi.integrableOn]
  unfold dx dy
  ring

lemma green (ha : ContDiff ℝ ∞ α) (hb : ContDiff ℝ ∞ β)
    (hi : Integrable (density α β)) (a b c d : ℝ) :
    mass (density α β) (quad b d - quad b c) - mass (density α β) (quad a d - quad a c) =
      dx α a b c - dx α a b d + dy β b c d - dy β a c d := by
  have e (u v r s : ℝ) (hrs : r ≤ s) :
      mass (density α β) (quad v s - quad v r) - mass (density α β) (quad u s - quad u r) =
      dx α u v r - dx α u v s + dy β v r s - dy β u r s := by
    rcases le_total u v with huv|hvu
    · exact green_le ha hb hi _ _ _ _ huv hrs
    have h := green_le ha hb hi _ _ _ _ hvu hrs
    unfold dx at h ⊢
    rw [intervalIntegral.integral_symm u v, intervalIntegral.integral_symm u v] at h
    linarith
  rcases le_total c d with hcd|hdc
  · exact e a b c d hcd
  have h := e a b d c hdc
  have eq (u : ℝ) : mass (density α β) (quad u c - quad u d) =
      -mass (density α β) (quad u d - quad u c) := by
    rw [← neg_sub (quad u d)]
    simp only [mass,Pi.neg_apply,neg_mul,integral_neg]
  unfold dy at h ⊢
  rw [eq,eq,intervalIntegral.integral_symm c d, intervalIntegral.integral_symm c d] at h
  linarith

lemma dx_diff (ha : Continuous α) (a b c y : ℝ) :
    dx α a c y - dx α a b y = dx α b c y := by
  have hh : Continuous (fun t => α (t,y)) := ha.comp (continuous_id.prodMk continuous_const)
  exact sub_eq_iff_eq_add'.mpr
    (intervalIntegral.integral_add_adjacent_intervals
      (hh.intervalIntegrable a b) (hh.intervalIntegrable b c)).symm

lemma dy_diff (hb : Continuous β) (x a b c : ℝ) :
    dy β x a c - dy β x a b = dy β x b c := by
  have hh : Continuous (fun t => β (x,t)) := hb.comp (continuous_const.prodMk continuous_id)
  exact sub_eq_iff_eq_add'.mpr
    (intervalIntegral.integral_add_adjacent_intervals
      (hh.intervalIntegrable a b) (hh.intervalIntegrable b c)).symm

theorem axis_primitive (ha : ContDiff ℝ ∞ α) (hb : ContDiff ℝ ∞ β)
    (hk : IsCompact K) (hc : IsPreconnected K) (hz : ∀ z ∉ K, density α β z = 0)
    (ht : (∫ z, density α β z) = 0) :
    ∃ θ : Fn,
      (∀ a b y, (∀ t ∈ uIcc a b, (t,y) ∉ K) → θ (b,y) - θ (a,y) = dx α a b y) ∧
      (∀ x c d, (∀ t ∈ uIcc c d, (x,t) ∉ K) → θ (x,d) - θ (x,c) = dy β x c d) := by
  have hi : Integrable (density α β) := (dense_cont ha hb).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hk (fun z hz' => by
      by_contra h; exact hz' (hz z h)))
  obtain ⟨m,hm⟩ := (hk.image continuous_fst).bddBelow
  let a := m - 1
  obtain ⟨L,hL,hR⟩ := extend hc hz ht
  refine ⟨fun z => dx α a z.1 z.2 + dy β a 0 z.2 + L (quad z.1 z.2), ?_,?_⟩
  · intro u v y h
    have e := hL _ (hside hi u v y h)
    rw [map_sub] at e
    dsimp only
    linarith [dx_diff ha.continuous a u v y]
  · intro x c d h
    have e := hR _ (vside hi c d x h)
    rw [map_sub] at e
    have h0 : mass (density α β) (quad a d - quad a c) = 0 := by
      have ez : (fun z => (quad a d - quad a c) z * density α β z) = fun _ => 0 := by
        ext z
        by_cases h : z ∈ K
        · have he : m ≤ z.1 := hm (mem_image_of_mem Prod.fst h)
          have hn : ¬ z.1 ≤ a := by unfold a; linarith
          simp [quad,hn]
        · simp [hz z h]
      unfold mass
      rw [ez,integral_zero]
    dsimp only
    linarith [dy_diff hb.continuous a 0 c d,green ha hb hi a x c d]

def oneForm (α β : Fn) (z : Pt) : Pt →L[ℝ] ℝ :=
  α z • ContinuousLinearMap.fst ℝ ℝ ℝ + β z • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma smooth (ha : ContDiff ℝ ∞ α) (hb : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ (oneForm α β) :=
  (ha.smul contDiff_const).add (hb.smul contDiff_const)

lemma dx_form (α β : Fn) (z : Pt) : oneForm α β z (1,0) = α z := by simp [oneForm]
lemma dy_form (α β : Fn) (z : Pt) : oneForm α β z (0,1) = β z := by simp [oneForm]

lemma symmetric (ha : ContDiff ℝ ∞ α) (hb : ContDiff ℝ ∞ β)
    (z : Pt) (hz : density α β z = 0) (u v : Pt) :
    fderiv ℝ (oneForm α β) z u v = fderiv ℝ (oneForm α β) z v u := by
  have e (a b : Pt) : fderiv ℝ (fun y => oneForm α β y b) z a =
      fderiv ℝ (oneForm α β) z a b := by
    rw [fderiv_clm_apply ((smooth ha hb).differentiable (by simp) z)
      (differentiableAt_const b)]
    simp
  have es : fderiv ℝ (oneForm α β) z (1,0) (0,1) =
      fderiv ℝ (oneForm α β) z (0,1) (1,0) := by
    rw [← e, ← e (0,1), funext (dy_form α β), funext (dx_form α β)]
    exact sub_eq_zero.mp hz
  have de (w : Pt) : w = w.1 • ((1,0) : Pt) + w.2 • ((0,1) : Pt) := by ext <;> simp
  rw [de u, de v]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,es]
  ring

lemma local_primitive (ha : ContDiff ℝ ∞ α) (hb : ContDiff ℝ ∞ β)
    (hk : IsCompact K) (hz : ∀ z ∉ K, density α β z = 0)
    (θ : Fn)
    (hx : ∀ a b y, (∀ t ∈ uIcc a b, (t,y) ∉ K) → θ (b,y) - θ (a,y) = dx α a b y)
    (hy : ∀ x c d, (∀ t ∈ uIcc c d, (x,t) ∉ K) → θ (x,d) - θ (x,c) = dy β x c d)
    (p : Pt) (hp : p ∉ K) :
    HasFDerivAt θ (oneForm α β p) p := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hk.isClosed.isOpen_compl p hp
  obtain ⟨F,hF⟩ := (convex_ball p r).exists_forall_hasFDerivAt_of_fderiv_symmetric
    Metric.isOpen_ball ((smooth ha hb).differentiable (by simp)).differentiableOn
    (fun z h => symmetric ha hb z (hz z (hs h)))
  apply ((hF p (Metric.mem_ball_self hr)).add_const (θ p - F p)).congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds p hr] with q hq
  have hq' : dist p.1 q.1 < r ∧ dist p.2 q.2 < r := by
    rwa [Metric.mem_ball,dist_comm,Prod.dist_eq,max_lt_iff] at hq
  have hu (t : ℝ) (ht : t ∈ uIcc p.1 q.1) : (t,p.2) ∈ Metric.ball p r := by
    rw [Metric.mem_ball,dist_comm,Prod.dist_eq,max_lt_iff]
    exact ⟨lt_of_le_of_lt (Real.dist_left_le_of_mem_uIcc ht) hq'.1,by simpa using hr⟩
  have hv (t : ℝ) (ht : t ∈ uIcc p.2 q.2) : (q.1,t) ∈ Metric.ball p r := by
    rw [Metric.mem_ball,dist_comm,Prod.dist_eq,max_lt_iff]
    exact ⟨hq'.1,lt_of_le_of_lt (Real.dist_left_le_of_mem_uIcc ht) hq'.2⟩
  have ex : dx α p.1 q.1 p.2 = F (q.1,p.2) - F p := by
    have h : Continuous (fun t => α (t,p.2)) :=
      ha.continuous.comp (continuous_id.prodMk continuous_const)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => F (s,p.2))
      ?_ (h.intervalIntegrable p.1 q.1)
    intro s h
    rw [← dx_form α β]
    exact (hF _ (hu s h)).comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s p.2))
  have ey : dy β q.1 p.2 q.2 = F q - F (q.1,p.2) := by
    have h : Continuous (fun t => β (q.1,t)) :=
      hb.continuous.comp (continuous_const.prodMk continuous_id)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => F (q.1,s))
      ?_ (h.intervalIntegrable p.2 q.2)
    intro s h
    rw [← dy_form α β]
    exact (hF _ (hv s h)).comp_hasDerivAt s ((hasDerivAt_const s q.1).prodMk (hasDerivAt_id' s))
  have h₁ : θ (q.1,p.2) - θ p = dx α p.1 q.1 p.2 := hx _ _ _ (fun t h => hs (hu t h))
  have h₂ : θ q - θ (q.1,p.2) = dy β q.1 p.2 q.2 := hy _ _ _ (fun t h => hs (hv t h))
  linarith

/-- Planar exactness away from a compact connected support of total curl zero. -/
theorem exact_off (ha : ContDiff ℝ ∞ α) (hb : ContDiff ℝ ∞ β)
    (hk : IsCompact K) (hc : IsPreconnected K) (hz : ∀ z ∉ K, density α β z = 0)
    (ht : (∫ z, density α β z) = 0) :
    ∃ θ : Fn, ∀ p ∉ K, HasFDerivAt θ (oneForm α β p) p := by
  obtain ⟨θ,hx,hy⟩ := axis_primitive ha hb hk hc hz ht
  exact ⟨θ,local_primitive ha hb hk hz θ hx hy⟩

end AlmostFlat.Cuts
end

/-!
An elementary orthonormal frame in global coordinates. The connection
reduces to one real one-form. Its scalar curl is the negative of the
curvature density used in the question.
-/
noncomputable section
namespace AlmostFlat.Rotation
open AFModel Set Filter
open scoped Topology ContDiff Matrix
variable {g : MetricField}

abbrev M (g : MetricField) (i j : Axis) (x : Plane) := g x i j
abbrev G := christoffel
abbrev D := coordDeriv

lemma comm (f : Plane → ℝ) (h : ContDiff ℝ ∞ f) (x : Plane) (i j : Axis) :
    D i (D j f) x = D j (D i f) x := by
  have hd := ((contDiff_infty_iff_fderiv.mp h).2.differentiable (by simp)) x
  have e (k l : Axis) : D k (D l f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single k 1) (Pi.single l 1) := by
    unfold D coordDeriv
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [e,e]
  exact (h.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)).eq _ _

lemma dm {f u : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hu : ContDiff ℝ ∞ u)
    (x : Plane) (i : Axis) :
    D i (fun y => f y * u y) x = D i f x * u x + f x * D i u x := by
  unfold D coordDeriv
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hu.differentiable (by simp) x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma da {f u : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hu : ContDiff ℝ ∞ u)
    (x : Plane) (i : Axis) :
    D i (fun y => f y + u y) x = D i f x + D i u x := by
  unfold D coordDeriv
  rw [fderiv_fun_add (hf.differentiable (by simp) x) (hu.differentiable (by simp) x)]
  rfl

lemma a_pos (hg : riemannian g) (x : Plane) : 0 < M g 0 0 x := by
  have hp := hg.2.2 x ![1, 0] (by intro h; have hh := congrFun h 0; simp at hh)
  simpa [form, Fin.sum_univ_two] using hp

lemma lower (hg : riemannian g) (x : Plane) (i j l : Axis) :
    ∑ k, g x l k * G g k i j x =
      (1/2:ℝ) * (D i (M g j l) x + D j (M g i l) x - D l (M g i j) x) := by
  let v := fun a => D i (M g j a) x + D j (M g i a) x - D a (M g i j) x
  change ∑ k, g x l k * ((1/2:ℝ) * ∑ a, (g x)⁻¹ k a * v a) = (1/2:ℝ) * v l
  simp_rw [← mul_assoc, mul_comm (g x l _ : ℝ) (1/2:ℝ), mul_assoc (1/2:ℝ)]
  rw [← Finset.mul_sum]
  change (1/2:ℝ) * ((g x) *ᵥ ((g x)⁻¹ *ᵥ v)) l = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
    (det_pos hg x).ne'), Matrix.one_mulVec]

lemma metric (hg : riemannian g) (x : Plane) (i j l : Axis) :
    D i (M g j l) x =
    (M g l 0 x * G g 0 i j x + M g l 1 x * G g 1 i j x) +
    (M g j 0 x * G g 0 i l x + M g j 1 x * G g 1 i l x) := by
  have h := lower hg x i j l
  have h' := lower hg x i l j
  rw [Fin.sum_univ_two] at h h'
  have e : M g l j = M g j l := funext fun y => hg.2.1 y l j
  rw [e] at h'
  change _ = (g x l 0 * _ + g x l 1 * _) + (g x j 0 * _ + g x j 1 * _)
  rw [h,h']
  ring

abbrev A (g : MetricField) := M g 0 0
abbrev B (g : MetricField) := M g 0 1
abbrev C (g : MetricField) := M g 1 1
abbrev P (g : MetricField) (i : Axis) := G g 0 i 0
abbrev Q (g : MetricField) (i : Axis) := G g 1 i 0
abbrev R (g : MetricField) (i : Axis) := G g 0 i 1
abbrev T (g : MetricField) (i : Axis) := G g 1 i 1

lemma dA (hg : riemannian g) (x : Plane) (i : Axis) :
    D i (A g) x = 2 * (A g x * P g i x + B g x * Q g i x) := by
  rw [two_mul]
  exact metric hg x i 0 0

lemma dB (hg : riemannian g) (x : Plane) (i : Axis) :
    D i (B g) x = (B g x * P g i x + C g x * Q g i x) +
      (A g x * R g i x + B g x * T g i x) := by
  have hh := metric hg x i 0 1
  rw [show M g 1 0 x = B g x from hg.2.1 x 1 0] at hh
  exact hh

lemma dC (hg : riemannian g) (x : Plane) (i : Axis) :
    D i (C g) x = 2 * (B g x * R g i x + C g x * T g i x) := by
  have hh := metric hg x i 1 1
  rw [show M g 1 0 x = B g x from hg.2.1 x 1 0] at hh
  rw [two_mul]
  exact hh

def vol (g : MetricField) (x : Plane) := Real.sqrt (g x).det
lemma vol_pos (hg : riemannian g) (x : Plane) : 0 < vol g x :=
  Real.sqrt_pos.mpr (det_pos hg x)
lemma vol_sq (hg : riemannian g) (x : Plane) : vol g x ^ 2 = (g x).det :=
  Real.sq_sqrt (det_pos hg x).le
lemma smooth_det (hg : riemannian g) : ContDiff ℝ ∞ (fun x => (g x).det) := by
  simp only [Matrix.det_fin_two]
  exact ((hg.1 0 0).mul (hg.1 1 1)).sub ((hg.1 0 1).mul (hg.1 1 0))
lemma smooth_vol (hg : riemannian g) : ContDiff ℝ ∞ (vol g) :=
  (smooth_det hg).sqrt fun x => (det_pos hg x).ne'
lemma sq (hg : riemannian g) (x : Plane) : vol g x ^ 2 = A g x * C g x - B g x * B g x := by
  rw [vol_sq hg, Matrix.det_fin_two, hg.2.1 x 1 0]
lemma dvol (hg : riemannian g) (x : Plane) (i : Axis) :
    D i (vol g) x = vol g x * (P g i x + T g i x) := by
  have e : (fun x => vol g x * vol g x + B g x * B g x) = (fun x => A g x * C g x) := by
    funext y
    linear_combination sq hg y
  have ed := congrArg (fun f => D i f x) e
  have ha : ContDiff ℝ ∞ (A g) := hg.1 0 0
  have hb : ContDiff ℝ ∞ (B g) := hg.1 0 1
  have hc : ContDiff ℝ ∞ (C g) := hg.1 1 1
  have hv := smooth_vol hg
  rw [da (hv.mul hv) (hb.mul hb), dm hv hv, dm hb hb, dm ha hc, dB hg, dA hg, dC hg] at ed
  apply mul_left_cancel₀ (vol_pos hg x).ne'
  linear_combination ed/2 - (P g i x + T g i x) * sq hg x

lemma ddA (hg : riemannian g) (x : Plane) (i j : Axis) :
    D i (D j (A g)) x =
    2 * (2 * (A g x * P g i x + B g x * Q g i x) * P g j x + A g x * D i (P g j) x +
     (((B g x * P g i x + C g x * Q g i x) +
      (A g x * R g i x + B g x * T g i x)) * Q g j x + B g x * D i (Q g j) x)) := by
  have ha : ContDiff ℝ ∞ (A g) := hg.1 0 0
  have hb : ContDiff ℝ ∞ (B g) := hg.1 0 1
  have hp : ContDiff ℝ ∞ (P g j) := smooth_christoffel hg _ _ _
  have hq : ContDiff ℝ ∞ (Q g j) := smooth_christoffel hg _ _ _
  have h (y : Plane) := metric hg y j 0 0
  rw [funext h, da ((ha.mul hp).add (hb.mul hq)) ((ha.mul hp).add (hb.mul hq)),
    da (ha.mul hp) (hb.mul hq), dm ha hp, dm hb hq, dA hg, dB hg, two_mul, two_mul]

lemma ddB (hg : riemannian g) (x : Plane) (i j : Axis) :
    D i (D j (B g)) x =
    ((((B g x * P g i x + C g x * Q g i x) +
      (A g x * R g i x + B g x * T g i x)) * P g j x + B g x * D i (P g j) x) +
      (2 * (B g x * R g i x + C g x * T g i x) * Q g j x + C g x * D i (Q g j) x)) +
    ((2 * (A g x * P g i x + B g x * Q g i x) * R g j x + A g x * D i (R g j) x) +
      (((B g x * P g i x + C g x * Q g i x) +
      (A g x * R g i x + B g x * T g i x)) * T g j x + B g x * D i (T g j) x)) := by
  have ha : ContDiff ℝ ∞ (A g) := hg.1 0 0
  have hb : ContDiff ℝ ∞ (B g) := hg.1 0 1
  have hc : ContDiff ℝ ∞ (C g) := hg.1 1 1
  have hp : ContDiff ℝ ∞ (P g j) := smooth_christoffel hg _ _ _
  have hq : ContDiff ℝ ∞ (Q g j) := smooth_christoffel hg _ _ _
  have hr : ContDiff ℝ ∞ (R g j) := smooth_christoffel hg _ _ _
  have ht : ContDiff ℝ ∞ (T g j) := smooth_christoffel hg _ _ _
  rw [funext (fun y => dB hg y j), da ((hb.mul hp).add (hc.mul hq)) ((ha.mul hr).add (hb.mul ht)),
    da (hb.mul hp) (hc.mul hq), da (ha.mul hr) (hb.mul ht), dm hb hp, dm hc hq, dm ha hr, dm hb ht,
    dA hg, dB hg, dC hg]

def xCurv (g : MetricField) (x : Plane) :=
  D 0 (P g 1) x - D 1 (P g 0) x + R g 0 x * Q g 1 x - R g 1 x * Q g 0 x
def yCurv (g : MetricField) (x : Plane) :=
  D 0 (Q g 1) x - D 1 (Q g 0) x + T g 0 x * Q g 1 x - T g 1 x * Q g 0 x +
    Q g 0 x * P g 1 x - Q g 1 x * P g 0 x
lemma skewA (hg : riemannian g) (x : Plane) :
    A g x * xCurv g x + B g x * yCurv g x = 0 := by
  have h := comm (A g) (hg.1 0 0) x 0 1
  rw [ddA hg, ddA hg] at h
  unfold xCurv yCurv
  linear_combination h/2

lemma skewB (hg : riemannian g) (x : Plane) :
    B g x * xCurv g x + C g x * yCurv g x +
      (A g x * curvatureComponent g x 0 + B g x * curvatureComponent g x 1) = 0 := by
  have h := comm (B g) (hg.1 0 1) x 0 1
  rw [ddB hg, ddB hg] at h
  simp only [xCurv,yCurv,curvatureComponent,Fin.sum_univ_two,A,B,C,P,Q,R,T,G,D] at h ⊢
  linear_combination h

lemma K_eq (hg : riemannian g) (x : Plane) :
    A g x * gaussian g x = - yCurv g x := by
  rw [gaussian, Fin.sum_univ_two, hg.2.1 x 1 0, ← mul_div_assoc,
    div_eq_iff (det_pos hg x).ne', ← vol_sq hg, sq hg]
  change A g x * (A g x * _ + B g x * _) = _
  linear_combination A g x * skewB hg x - B g x * skewA hg x

/-- Spin connection with positive orientation. -/
def spin (g : MetricField) (i : Axis) (x : Plane) :=
  vol g x * Q g i x / A g x

lemma smooth_spin (hg : riemannian g) (i : Axis) : ContDiff ℝ ∞ (spin g i) :=
  ((smooth_vol hg).mul (smooth_christoffel hg 1 i 0)).div (hg.1 0 0)
    (fun y => (a_pos hg y).ne')

lemma dspin (hg : riemannian g) (x : Plane) (i j : Axis) :
    D i (spin g j) x * A g x + spin g j x * 2 * (A g x * P g i x + B g x * Q g i x) =
    vol g x * (P g i x + T g i x) * Q g j x + vol g x * D i (Q g j) x := by
  have e : (fun y => spin g j y * A g y) = (fun y => vol g y * Q g j y) :=
    funext fun y => div_mul_cancel₀ _ (a_pos hg y).ne'
  have h := congrArg (fun f => D i f x) e
  have ha : ContDiff ℝ ∞ (A g) := hg.1 0 0
  have hq : ContDiff ℝ ∞ (Q g j) := smooth_christoffel hg _ _ _
  rw [dm (smooth_spin hg j) ha, dm (smooth_vol hg) hq, dA hg, dvol hg] at h
  simpa only [mul_assoc] using h

theorem curl (hg : riemannian g) (x : Plane) :
    D 0 (spin g 1) x - D 1 (spin g 0) x = -(gaussian g x * Real.sqrt (g x).det) := by
  apply mul_left_cancel₀ (a_pos hg x).ne'
  change A g x * _ = A g x * -(gaussian g x * vol g x)
  rw [mul_neg, ← mul_assoc, K_eq hg, neg_mul, neg_neg]
  have h := dspin hg x 0 1
  have k := dspin hg x 1 0
  unfold yCurv
  unfold spin at h k
  have ha : A g x ≠ 0 := (a_pos hg x).ne'
  have b : (vol g x * Q g 1 x / A g x) * A g x = vol g x * Q g 1 x := div_mul_cancel₀ _ ha
  have c : (vol g x * Q g 0 x / A g x) * A g x = vol g x * Q g 0 x := div_mul_cancel₀ _ ha
  have d : (vol g x * Q g 1 x / A g x) * Q g 0 x = (vol g x * Q g 0 x / A g x) * Q g 1 x := by ring
  unfold spin
  linear_combination h - k - 2 * P g 0 x * b + 2 * P g 1 x * c - 2 * B g x * d
end AlmostFlat.Rotation
end

noncomputable section
namespace AlmostFlat.Rotation
open AFModel Set Filter
open scoped Topology ContDiff
variable {g : MetricField} {x : Plane} {f h : Plane → ℝ}

def root (g : MetricField) (x : Plane) := Real.sqrt (A g x)
lemma root_pos (hg : riemannian g) (x : Plane) : 0 < root g x :=
  Real.sqrt_pos.mpr (a_pos hg x)
lemma smooth_root (hg : riemannian g) : ContDiff ℝ ∞ (root g) :=
  (hg.1 0 0).sqrt fun x => (a_pos hg x).ne'
lemma root_sq (hg : riemannian g) (x : Plane) : root g x ^ 2 = A g x :=
  Real.sq_sqrt (a_pos hg x).le
lemma droot (hg : riemannian g) (x : Plane) (i : Axis) :
    root g x * D i (root g) x = A g x * P g i x + B g x * Q g i x := by
  have e : (fun y => root g y * root g y) = A g :=
    funext fun y => (pow_two (root g y)).symm.trans (root_sq hg y)
  have h := congrArg (fun f => D i f x) e
  rw [dm (smooth_root hg) (smooth_root hg), dA hg] at h
  linear_combination h/2

def num (g : MetricField) (f h : Plane → ℝ) (v : Plane) (x : Plane) :=
  f x * (A g x * v 0 + B g x * v 1) + h x * (vol g x * v 1)
def row (g : MetricField) (f h : Plane → ℝ) (v : Plane) (x : Plane) :=
  num g f h v x / root g x

lemma smooth_num (hg : riemannian g)
    (hf : ContDiffAt ℝ 1 f x) (hh : ContDiffAt ℝ 1 h x) (v : Plane) :
    ContDiffAt ℝ 1 (num g f h v) x := by
  have ha : ContDiffAt ℝ 1 (A g) x := (hg.1 0 0).contDiffAt.of_le (by simp)
  have hb : ContDiffAt ℝ 1 (B g) x := (hg.1 0 1).contDiffAt.of_le (by simp)
  have hv : ContDiffAt ℝ 1 (vol g) x := (smooth_vol hg).contDiffAt.of_le (by simp)
  exact (hf.mul ((ha.mul contDiffAt_const).add (hb.mul contDiffAt_const))).add
    (hh.mul (hv.mul contDiffAt_const))

lemma smooth_row (hg : riemannian g)
    (hf : ContDiffAt ℝ 1 f x) (hh : ContDiffAt ℝ 1 h x) (v : Plane) :
    ContDiffAt ℝ 1 (row g f h v) x :=
  (smooth_num hg hf hh v).div ((smooth_root hg).contDiffAt.of_le (by simp)) (root_pos hg x).ne'

lemma dnum (hg : riemannian g)
    (hf : ContDiffAt ℝ 1 f x) (hh : ContDiffAt ℝ 1 h x) (v : Plane) (i : Axis) :
    D i (num g f h v) x =
      D i f x * (A g x * v 0 + B g x * v 1) +
      f x * (D i (A g) x * v 0 + D i (B g) x * v 1) +
      (D i h x * (vol g x * v 1) + h x * (D i (vol g) x * v 1)) := by
  have ha : DifferentiableAt ℝ (A g) x := (hg.1 0 0).differentiable (by simp) x
  have hb : DifferentiableAt ℝ (B g) x := (hg.1 0 1).differentiable (by simp) x
  have hv := (smooth_vol hg).differentiable (by simp) x
  have h1 := hf.differentiableAt one_ne_zero
  have h2 := hh.differentiableAt one_ne_zero
  have h3 : DifferentiableAt ℝ (fun y => A g y * v 0 + B g y * v 1) x := (ha.mul_const (v 0)).add (hb.mul_const (v 1))
  have h4 := hv.mul_const (v 1)
  have h5 : DifferentiableAt ℝ (fun y => f y * (A g y * v 0 + B g y * v 1)) x := h1.mul h3
  have h6 : DifferentiableAt ℝ (fun y => h y * (vol g y * v 1)) x := h2.mul h4
  unfold D coordDeriv num
  rw [fderiv_fun_add h5 h6, fderiv_fun_mul h1 h3,
    fderiv_fun_mul h2 h4, fderiv_fun_add (ha.mul_const _) (hb.mul_const _),
    fderiv_mul_const ha, fderiv_mul_const hb, fderiv_mul_const hv]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

def inDir (g : MetricField) (x : Plane) (i : Axis) (v : Plane) : Plane :=
  fun k => G g k i 0 x * v 0 + G g k i 1 x * v 1

lemma num_rule (hg : riemannian g) (hf : ContDiffAt ℝ 1 f x) (hh : ContDiffAt ℝ 1 h x)
    (v : Plane) (i : Axis) (ef : D i f x = h x * spin g i x)
    (eh : D i h x = - f x * spin g i x) :
    A g x * D i (num g f h v) x -
    (A g x * P g i x + B g x * Q g i x) * num g f h v x =
    A g x * num g f h (inDir g x i v) x := by
  have he : spin g i x * A g x = vol g x * Q g i x :=
    div_mul_cancel₀ _ (a_pos hg x).ne'
  rw [dnum hg hf hh, dA hg, dB hg, dvol hg, ef, eh]
  have hu : inDir g x i v 0 = P g i x * v 0 + R g i x * v 1 := rfl
  have hw : inDir g x i v 1 = Q g i x * v 0 + T g i x * v 1 := rfl
  unfold num
  rw [hu,hw]
  linear_combination
    (h x * (A g x * v 0 + B g x * v 1) - f x * (vol g x * v 1)) * he -
    f x * Q g i x * v 1 * sq hg x

lemma row_rule (hg : riemannian g) (hf : ContDiffAt ℝ 1 f x) (hh : ContDiffAt ℝ 1 h x)
    (v : Plane) (i : Axis) (ef : D i f x = h x * spin g i x)
    (eh : D i h x = - f x * spin g i x) :
    D i (row g f h v) x = row g f h (inDir g x i v) x := by
  have he : (fun y => row g f h v y * root g y) = num g f h v :=
    funext fun y => div_mul_cancel₀ _ (root_pos hg y).ne'
  have e := congrArg (fun f => D i f x) he
  have h1 := (smooth_row hg hf hh v).differentiableAt one_ne_zero
  have h2 := (smooth_root hg).differentiable (by simp) x
  have e' : D i (row g f h v) x * root g x + row g f h v x * D i (root g) x =
      D i (num g f h v) x := by
    rw [← e]
    unfold D coordDeriv
    rw [fderiv_fun_mul h1 h2]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  have hm := num_rule hg hf hh v i ef eh
  rw [← droot hg, ← e', ← root_sq hg, ← he] at hm
  have hm' : root g x ^ 2 *
      (D i (row g f h v) x * root g x - num g f h (inDir g x i v) x) = 0 := by
    linear_combination hm
  have h0 := (root_pos hg x).ne'
  exact (eq_div_iff h0).mpr (sub_eq_zero.mp ((mul_eq_zero.mp hm').resolve_left (pow_ne_zero 2 h0)))

abbrev cs (θ : Plane → ℝ) (p : Plane) := Real.cos (θ p)
abbrev sn (θ : Plane → ℝ) (p : Plane) := Real.sin (θ p)
abbrev mat (i j : Axis) : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.single ℝ (fun _ : Axis => ℝ) i).comp (ContinuousLinearMap.proj j)
def frame (g : MetricField) (θ : Plane → ℝ) (p : Plane) : Plane →L[ℝ] Plane :=
  row g (cs θ) (-sn θ) ![1,0] p • mat 0 0 + row g (cs θ) (-sn θ) ![0,1] p • mat 0 1 +
  row g (sn θ) (cs θ) ![1,0] p • mat 1 0 + row g (sn θ) (cs θ) ![0,1] p • mat 1 1
variable {θ : Plane → ℝ}

lemma frame0 (g : MetricField) (θ : Plane → ℝ) (p v : Plane) :
    frame g θ p v 0 = row g (cs θ) (-sn θ) v p := by
  simp [frame,mat,row,num]
  ring

lemma frame1 (g : MetricField) (θ : Plane → ℝ) (p v : Plane) :
    frame g θ p v 1 = row g (sn θ) (cs θ) v p := by
  simp [frame,mat,row,num]
  ring

lemma smooth_frame (hg : riemannian g) (ht : ContDiffAt ℝ 1 θ x) :
    ContDiffAt ℝ 1 (frame g θ) x := by
  have hc := smooth_row hg ht.cos ht.sin.neg
  have hs := smooth_row hg ht.sin ht.cos
  exact ((((hc _).smul contDiffAt_const).add ((hc _).smul contDiffAt_const)).add
    ((hs _).smul contDiffAt_const)).add ((hs _).smul contDiffAt_const)

lemma isometry (hg : riemannian g) (θ : Plane → ℝ) (p u v : Plane) :
    form g p u v =
      frame g θ p u 0 * frame g θ p v 0 + frame g θ p u 1 * frame g θ p v 1 := by
  rw [frame0,frame0,frame1,frame1]
  have hrot : sn θ p ^ 2 + cs θ p ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hm : form g p u v =
      A g p * u 0 * v 0 + B g p * u 0 * v 1 + (B g p * u 1 * v 0 + C g p * u 1 * v 1) := by
    simp only [form,Fin.sum_univ_two,hg.2.1 p 1 0]
  rw [hm]
  simp only [row,num,Pi.neg_apply,div_mul_div_comm, ← add_div]
  rw [eq_div_iff (mul_ne_zero (root_pos hg p).ne' (root_pos hg p).ne'), ← pow_two, root_sq hg]
  linear_combination
    - ((A g p * u 0 + B g p * u 1) * (A g p * v 0 + B g p * v 1) +
       vol g p ^ 2 * u 1 * v 1) * hrot - u 1 * v 1 * sq hg p

lemma dframe_aux {L : Plane → Plane →L[ℝ] Plane} (h : ContDiffAt ℝ 1 L x)
    (v : Plane) (i j : Axis) :
    fderiv ℝ L x (Pi.single i 1) v j = D i (fun p => L p v j) x := by
  have hd := h.differentiableAt one_ne_zero
  have hd' : DifferentiableAt ℝ (fun p => L p v) x :=
    hd.clm_apply (differentiableAt_const v)
  unfold D coordDeriv
  rw [fderiv_apply hd', fderiv_clm_apply hd (differentiableAt_const v)]
  simp

lemma frame_basis (hg : riemannian g) (ht : ContDiffAt ℝ 1 θ x)
    (e : ∀ i, D i θ x = spin g i x) (i : Axis) (v : Plane) :
    fderiv ℝ (frame g θ) x (Pi.single i 1) v = frame g θ x (inDir g x i v) := by
  have hd := (ht.differentiableAt one_ne_zero).hasFDerivAt
  have hc : D i (cs θ) x = (-sn θ) x * spin g i x := by
    rw [← e]
    unfold D coordDeriv cs
    rw [hd.cos.fderiv]
    rfl
  have hs : D i (sn θ) x = cs θ x * spin g i x := by
    rw [← e]
    unfold D coordDeriv sn
    rw [hd.sin.fderiv]
    rfl
  have hn : D i (-sn θ) x = -cs θ x * spin g i x := by
    rw [neg_mul,← hs]
    unfold D coordDeriv
    rw [fderiv_neg]
    rfl
  ext j
  rw [dframe_aux (smooth_frame hg ht)]
  fin_cases j
  · simp only [Fin.zero_eta,frame0]
    exact row_rule hg ht.cos ht.sin.neg v i hc hn
  · change D i (fun p => frame g θ p v 1) x = frame g θ x (inDir g x i v) 1
    simp only [frame1]
    exact row_rule hg ht.sin ht.cos v i hs hc

lemma frame_rule (hg : riemannian g) (ht : ContDiffAt ℝ 1 θ x)
    (e : ∀ i, D i θ x = spin g i x) (u v : Plane) :
    fderiv ℝ (frame g θ) x u v = frame g θ x (connection g x u v) := by
  have eu : u = u 0 • (Pi.single 0 1 : Plane) + u 1 • (Pi.single 1 1 : Plane) := by
    ext i; fin_cases i <;> simp
  have ev : connection g x u v = u 0 • inDir g x 0 v + u 1 • inDir g x 1 v := by
    ext i
    simp only [connection, inDir, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, G]
    ring
  rw [ev]
  conv_lhs => rw [eu, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply]
  rw [frame_basis hg ht e, frame_basis hg ht e, map_add, map_smul, map_smul]

def coframe {K : Set Plane} (hg : riemannian g)
    (θ : Plane → ℝ) (ht : ∀ x ∉ K, ContDiffAt ℝ 1 θ x)
    (e : ∀ x ∉ K, ∀ i, D i θ x = spin g i x) : Ends.Coframe g K where
  A := frame g θ
  smooth x hx := smooth_frame hg (ht x hx)
  metric x _ := isometry hg θ x
  rule x hx := frame_rule hg (ht x hx) (e x hx)

end AlmostFlat.Rotation
end

/-!
A global parallel coframe and trivial linear holonomy for the metric
and obstacle in MO 439242. No embeddedness, boundary smoothness,
or simple connectivity of the complement is required.
-/
noncomputable section
namespace AlmostFlat.Rotation
open AFModel Set Filter MeasureTheory Cuts
open scoped Topology ContDiff

abbrev ψ : Plane ≃L[ℝ] Pt := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
abbrev cart (g : MetricField) (i : Axis) : Fn := (spin g i) ∘ ψ.symm
variable {g : MetricField} {K : Set Plane}

lemma cart_smooth (hg : riemannian g) (i : Axis) : ContDiff ℝ ∞ (cart g i) :=
  (smooth_spin hg i).comp ψ.symm.contDiff

lemma cart_density (hg : riemannian g) (p : Plane) :
    density (cart g 0) (cart g 1) (ψ p) = -(gaussian g p * Real.sqrt (g p).det) := by
  have h (i : Axis) : fderiv ℝ (cart g i) (ψ p) =
      (fderiv ℝ (spin g i) p).comp ψ.symm.toContinuousLinearMap := by
    have hd := (smooth_spin hg i).differentiable (by simp)
    unfold cart
    rw [fderiv_comp _ (hd _) (ψ.symm.differentiable _), ψ.symm_apply_apply,
      ψ.symm.hasFDerivAt.fderiv]
  have e₀ : ψ.symm (1,0) = Pi.single 0 1 := by
    apply ψ.injective; rw [ψ.apply_symm_apply]; ext <;> simp [ψ]
  have e₁ : ψ.symm (0,1) = Pi.single 1 1 := by
    apply ψ.injective; rw [ψ.apply_symm_apply]; ext <;> simp [ψ]
  rw [density,h,h]
  change fderiv ℝ (spin g 1) p (ψ.symm (1,0)) -
    fderiv ℝ (spin g 0) p (ψ.symm (0,1)) = _
  rw [e₀,e₁]
  exact curl hg p

theorem potential (hg : hypotheses g K) :
    ∃ θ : Plane → ℝ, (∀ p ∉ K, ContDiffAt ℝ 1 θ p) ∧
      ∀ p ∉ K, ∀ i, D i θ p = spin g i p := by
  obtain ⟨hri,_,hk,hc,hflat,hint⟩ := hg
  have hz (z : Pt) (h : z ∉ ψ '' K) : density (cart g 0) (cart g 1) z = 0 := by
    obtain ⟨p,rfl⟩ := ψ.surjective z
    rw [cart_density hri,hflat p (fun hp => h (mem_image_of_mem ψ hp)),zero_mul,neg_zero]
  have ht : (∫ z, density (cart g 0) (cart g 1) z) = 0 := by
    have he : (∫ p : Plane, density (cart g 0) (cart g 1) (ψ p)) =
        ∫ z, density (cart g 0) (cart g 1) z :=
      (volume_preserving_finTwoArrow ℝ).integral_comp
        (MeasurableEquiv.measurableEmbedding _) _
    rw [← he]
    simp only [cart_density hri, integral_neg]
    have eq : (∫ p in K, gaussian g p * Real.sqrt (g p).det) =
        ∫ p, gaussian g p * Real.sqrt (g p).det :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by rw [hflat p hp,zero_mul]
    rw [← eq,hint,neg_zero]
  obtain ⟨φ,hφ⟩ := exact_off (cart_smooth hri 0) (cart_smooth hri 1)
    (hk.image ψ.continuous) (hc.image ψ ψ.continuous.continuousOn) hz ht
  let L := fun p : Plane => (oneForm (cart g 0) (cart g 1) (ψ p)).comp ψ.toContinuousLinearMap
  have hd (p : Plane) (hp : p ∉ K) : HasFDerivAt (φ ∘ ψ) (L p) p :=
    (hφ (ψ p) (by rintro ⟨q,hq,e⟩; exact hp (ψ.injective e ▸ hq))).comp p ψ.hasFDerivAt
  have hl : Continuous L :=
    (((smooth (cart_smooth hri 0) (cart_smooth hri 1)).continuous).comp ψ.continuous).clm_comp
      continuous_const
  refine ⟨φ ∘ ψ,fun p hp => contDiffAt_one_iff.mpr ⟨L,Kᶜ,hk.isClosed.isOpen_compl.mem_nhds hp,
    hl.continuousOn,hd⟩,?_⟩
  intro p hp i
  unfold D coordDeriv
  rw [(hd p hp).fderiv]
  have ep : ![p 0,p 1] = p := by ext j; fin_cases j <;> rfl
  fin_cases i <;> simp [L,oneForm,cart,ψ,ep]

/-- A global coframe on the full complement with the required transport
rule and isometry identity. -/
theorem parallel_frame (hg : hypotheses g K) : Nonempty (Ends.Coframe g K) := by
  obtain ⟨θ,hθ,he⟩ := potential hg
  exact ⟨coframe hg.1 θ hθ he⟩

theorem trivial (hg : hypotheses g K) : holonomy g K := by
  obtain ⟨F⟩ := parallel_frame hg
  exact F.trivial_holonomy hg.1

/-- The complete conclusion for any two of the given geodesics that
meet, with no extra assumptions. -/
theorem intersecting {c d : Curve} (hg : hypotheses g K)
    (hc : completeGeodesic g K c) (hd : completeGeodesic g K d)
    (he : ∃ s t, c s = d t) : conclusions g K c d := by
  refine ⟨fun _ => he, fun hp => ?_⟩
  obtain ⟨a,b,hh⟩ := coincide_given_holonomy hg.1 (trivial hg) hc hd he hp
  refine ⟨0,fun s => ⟨a*s+b, ?_⟩⟩
  rw [hh s]
  exact distance_self _ _

end AlmostFlat.Rotation
end

noncomputable section
open AFModel Set MeasureTheory Filter
open scoped Real Topology ContDiff
namespace AlmostFlat.Ends

variable {g : MetricField} {K D : Set Plane}

lemma torsion (hg : riemannian g) (p u v : Plane) :
    connection g p u v = connection g p v u := by
  have hc (i j k : Axis) : christoffel g k i j p = christoffel g k j i p := by
    simp only [christoffel, show (fun x => g x i j) = (fun x => g x j i) from
      funext fun x => hg.2.1 x i j, add_comm]
  ext k
  unfold connection
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hc]; ring

lemma Coframe.primitive (F : Coframe g K) (hg : riemannian g) (ho : IsOpen D)
    (hc : Convex ℝ D) (hs : D ⊆ Kᶜ) :
    ∃ Y : Plane → Plane, ∀ p ∈ D, HasFDerivAt Y (F.A p) p := by
  refine hc.exists_forall_hasFDerivAt_of_fderiv_symmetric ho
    (fun p hp => ((F.smooth p (hs hp)).differentiableAt one_ne_zero).differentiableWithinAt) ?_
  intro p hp u v
  rw [F.rule p (hs hp), F.rule p (hs hp),torsion hg]

lemma Coframe.smooth_chart (F : Coframe g K) {Y : Plane → Plane} (ho : IsOpen D)
    (hs : D ⊆ Kᶜ) (hd : ∀ p ∈ D, HasFDerivAt Y (F.A p) p) :
    ContDiffOn ℝ 1 Y D := by
  rw [show (1:ℕ∞ω) = 0 + 1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen ho,contDiffOn_zero]
  refine ⟨fun p hp => (hd p hp).differentiableAt.differentiableWithinAt,by simp,?_⟩
  have h : ContinuousOn F.A D := fun p hp =>
    (F.smooth p (hs hp)).continuousAt.continuousWithinAt
  exact h.congr fun p hp => (hd p hp).fderiv

theorem Coframe.local_open (F : Coframe g K) (hg : riemannian g)
    (hK : IsClosed K) {p : Plane} (hp : p ∉ K) :
    ∃ Y : OpenPartialHomeomorph Plane Plane, p ∈ Y.source ∧ Y p = 0 ∧
      Y.source ⊆ Kᶜ ∧ ∀ z ∈ Y.source, HasFDerivAt Y (F.A z) z := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hK.isOpen_compl p hp
  obtain ⟨Z,hZ⟩ := F.primitive hg Metric.isOpen_ball (convex_ball p r) hs
  let X := fun q => Z q - Z p
  have hX (q : Plane) (hq : q ∈ Metric.ball p r) : HasFDerivAt X (F.A q) q :=
    (hZ q hq).sub_const _
  have h0 := Metric.mem_ball_self (x := p) hr
  have hf := (F.smooth_chart Metric.isOpen_ball hs hX).contDiffAt (Metric.ball_mem_nhds p hr)
  obtain ⟨L,hL⟩ := F.invertible hg hp
  have he : HasFDerivAt X (L : Plane →L[ℝ] Plane) p := by rw [hL]; exact hX p h0
  let Y := hf.toOpenPartialHomeomorph X he one_ne_zero
  have hy : p ∈ Y.source := hf.mem_toOpenPartialHomeomorph_source he one_ne_zero
  refine ⟨Y.restrOpen (Metric.ball p r) Metric.isOpen_ball,⟨hy,h0⟩,
    show X p = 0 from sub_self _,fun _ hq => hs hq.2,fun q hq => hX q hq.2⟩

/-- Every point off K has an open development onto a ball. On this
neighborhood the hypotheses defining a Patch hold with no exclusions. -/
theorem Coframe.local_patch (F : Coframe g K) (hg : riemannian g)
    (hK : IsClosed K) {p : Plane} (hp : p ∉ K) :
    ∃ (Y : OpenPartialHomeomorph Plane Plane) (r : ℝ), 0 < r ∧ p ∈ Y.source ∧
      Y p = 0 ∧ Y.target = Metric.ball 0 r ∧ Patch F Y r 0 := by
  obtain ⟨X,hpX,h0,hS,hX⟩ := F.local_open hg hK hp
  have hm := X.map_source hpX
  rw [h0] at hm
  obtain ⟨r,hr,hrX⟩ := Metric.isOpen_iff.mp X.open_target 0 hm
  let Y := (X.symm.restrOpen (Metric.ball (0:Plane) r) Metric.isOpen_ball).symm
  have hy : Y.target = Metric.ball (0:Plane) r := inter_eq_right.mpr hrX
  have hyX : Y.source ⊆ X.source := fun _ hq => hq.1
  have hd (z : Plane) (hz : z ∈ Y.source) : HasFDerivAt Y (F.A z) z := hX z (hyX hz)
  have ha := F.smooth_chart Y.open_source (hyX.trans hS) hd
  have hmem : p ∈ Y.source :=
    ⟨hpX,show X p ∈ Metric.ball 0 r by rw [h0]; exact Metric.mem_ball_self hr⟩
  refine ⟨Y,r,hr,hmem,h0,hy,fun _ hz => hS (hyX hz),
    fun z hz => ha.contDiffAt (Y.open_source.mem_nhds hz),hd,?_,?_⟩
  · intro z hz
    rw [hy,Metric.mem_ball,dist_zero_right] at hz
    have hn := norm_le_pi_norm z (1 : Axis)
    rw [Real.norm_eq_abs] at hn
    exact (neg_le_neg (hn.trans hz.le)).trans (neg_abs_le _)
  · intro u hu v hv _ _ z hz
    rw [hy] at hu hv ⊢
    have h := convex_ball (0:Plane) r hu hv (sub_nonneg.mpr hz.2) hz.1
      (by ring : 1-z+z=1)
    rw [line,show u + z • (v-u) = (1-z) • u + z • v by module]
    exact h

theorem exists_atlas (hg : hypotheses g K) :
    ∃ F : Coframe g K, ∀ p ∉ K, ∃ (Y : OpenPartialHomeomorph Plane Plane) (r : ℝ),
      0 < r ∧ p ∈ Y.source ∧ Y p = 0 ∧ Y.target = Metric.ball 0 r ∧ Patch F Y r 0 := by
  obtain ⟨F⟩ := Rotation.parallel_frame hg
  exact ⟨F,fun _ hp => F.local_patch hg.1 hg.2.2.1.isClosed hp⟩

end AlmostFlat.Ends
end

noncomputable section
namespace AlmostFlat.Rotation
open AFModel
def Z (v : Plane) : ℂ := ↑(v 0) + ↑(v 1) * Complex.I
end AlmostFlat.Rotation
end

/-! # An elementary obstruction to a periodic geodesic

Deform unit tangents to normalized chords of half a minimal period.
A periodic angle continues as a periodic logarithm by homotopy lifting.
Half-period chords reverse after half a turn, which such a lift forbids.
This avoids any use of the Jordan curve theorem.
-/

noncomputable section
namespace AlmostFlat.Rotation
open AFModel Set Filter Topology MeasureTheory
open scoped unitInterval

def expCov (z : ℂ) : {z : ℂ // z ≠ 0} := ⟨z.exp, Complex.exp_ne_zero _⟩
theorem exp_cover : IsCoveringMap expCov := Complex.isCoveringMap_exp

/-- An antiperiodic final loop cannot be deformed through periodic loops
from a loop with a periodic logarithm. -/
theorem no_flip (H : I × ℝ → ℂ) (hc : Continuous H) (hn : ∀ x, H x ≠ 0)
    (L : ℝ → ℂ) (hl : Continuous L) (h₀ : ∀ t, H (0,t) = Complex.exp (L t))
    (d : ℝ) (hp : ∀ t, L (t+d+d) = L t)
    (hH : ∀ u t, H (u,t+d+d) = H (u,t)) (hf : ∀ t, H (1,t+d) = -H (1,t)) : False := by
  let G : ContinuousMap (I × ℝ) {z : ℂ // z ≠ 0} :=
    ⟨fun p => ⟨H p, hn p⟩,hc.subtype_mk _⟩
  let A : ContinuousMap ℝ ℂ := ⟨L,hl⟩
  have e (t : ℝ) : G (0,t) = expCov (A t) := Subtype.ext (h₀ t)
  let F := exp_cover.liftHomotopy G A e
  have hF (u : I) (t : ℝ) : Complex.exp (F (u,t)) = H (u,t) :=
    congrArg Subtype.val (congrFun (exp_cover.liftHomotopy_lifts G A e) (u,t))
  have per (t : ℝ) : F (1,t+d+d) = F (1,t) := by
    have h := exp_cover.eq_of_comp_eq
      (g₁ := fun u : I => F (u,t+d+d)) (g₂ := fun u => F (u,t))
      (F.continuous.comp (continuous_id.prodMk continuous_const))
      (F.continuous.comp (continuous_id.prodMk continuous_const))
      (funext fun u => Subtype.ext (by change Complex.exp _ = Complex.exp _; rw [hF,hF,hH]))
      0 (by dsimp [F]; rw [exp_cover.liftHomotopy_zero, exp_cover.liftHomotopy_zero]; exact hp t)
    exact congrFun h 1
  have hD (t : ℝ) : Complex.exp (F (1,t+d) - F (1,t)) = -1 := by
    rw [Complex.exp_sub,hF,hF,hf,neg_div,div_self (hn _)]
  have h := exp_cover.const_of_comp (g := fun t : ℝ => F (1,t+d) - F (1,t))
    (by fun_prop) (fun x y => Subtype.ext ((hD x).trans (hD y).symm)) (0+d) 0
  rw [per] at h
  have he : F (1,0+d) - F (1,0) = 0 := by linear_combination -h / 2
  have hh := hD 0
  rw [he,Complex.exp_zero] at hh
  norm_num at hh

variable {c : Curve}

def meanTangent (c : Curve) (t h : ℝ) : Plane :=
  ∫ r in (0:ℝ)..1, deriv c (t + r*h)

lemma cont_mean (hc : ContDiff ℝ 2 c) :
    Continuous (fun p : ℝ × ℝ => meanTangent c p.1 p.2) := by
  have hd : Continuous (deriv c) := (show ContDiff ℝ 1 (deriv c) from hc.deriv').continuous
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun p : ℝ × ℝ => fun r => deriv c (p.1 + r*p.2))
  unfold Function.uncurry
  exact hd.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ => p.1.1+p.2*p.1.2) by fun_prop)

@[simp] lemma mean_zero (c : Curve) (t : ℝ) : meanTangent c t 0 = deriv c t := by
  simp [meanTangent]

lemma mean_chord (hc : ContDiff ℝ 2 c) (t h : ℝ) :
    h • meanTangent c t h = c (t+h) - c t := by
  have hd : Continuous (deriv c) := (show ContDiff ℝ 1 (deriv c) from hc.deriv').continuous
  have he (r : ℝ) : HasDerivAt (fun s => c (t + s*h)) (h • deriv c (t+r*h)) r := by
    have hf : HasDerivAt (fun s => t + s*h) h r := by
      simpa using (((hasDerivAt_id' r).mul_const h).const_add t)
    exact ((hc.differentiable (by norm_num) _).hasDerivAt.scomp r hf)
  unfold meanTangent
  rw [← intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => he r)
      ((show Continuous (fun r => h • deriv c (t+r*h)) from (continuous_const (y := h)).smul (hd.comp (show Continuous (fun r : ℝ => t+r*h) by fun_prop))).intervalIntegrable _ _)]
  simp

lemma mean_ne (hc : ContDiff ℝ 2 c) (hd : ∀ t, deriv c t ≠ 0) {d : ℝ}
    (hs : ∀ t h, 0 < h → h ≤ d → c (t+h) ≠ c t)
    (t h : ℝ) (h₀ : 0 ≤ h) (hh : h ≤ d) : meanTangent c t h ≠ 0 := by
  rcases h₀.eq_or_lt with h₀|h₀
  · rw [← h₀,mean_zero]; exact hd t
  · intro e
    have hz := mean_chord hc t h
    rw [e,smul_zero] at hz
    exact hs t h h₀ hh (sub_eq_zero.mp hz.symm)

lemma mean_per (hc : ContDiff ℝ 2 c) {d : ℝ} (hp : ∀ t, c (t+d+d) = c t)
    (t h : ℝ) : meanTangent c (t+d+d) h = meanTangent c t h := by
  have hh (u : ℝ) : deriv c (u+d+d) = deriv c u := by
    have hh : HasDerivAt (fun r : ℝ => r+d+d) 1 u :=
      ((hasDerivAt_id' u).add_const d).add_const d
    have he : HasDerivAt (fun r => c (r+d+d)) ((1:ℝ) • deriv c (u+d+d)) u :=
      ((hc.differentiable (by norm_num) _).hasDerivAt.scomp u hh)
    rw [show (fun r => c (r+d+d)) = c from funext hp,one_smul] at he
    exact he.deriv.symm
  unfold meanTangent
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [show t+d+d+r*h=t+r*h+d+d by ring, hh]

lemma mean_flip (hc : ContDiff ℝ 2 c) {d : ℝ} (h : 0 < d) (hp : ∀ t, c (t+d+d) = c t)
    (t : ℝ) : meanTangent c (t+d) d = -meanTangent c t d := by
  apply smul_right_injective Plane h.ne'
  dsimp only
  rw [smul_neg,mean_chord hc,mean_chord hc,hp,neg_sub]



def unitDir (v : Plane) := (‖Z v‖ : ℂ)⁻¹ * Z v

lemma Z_ne {v : Plane} (hv : v ≠ 0) : Z v ≠ 0 := by
  intro h
  have h₀ := congrArg Complex.re h
  have h₁ := congrArg Complex.im h
  simp [Z] at h₀ h₁
  apply hv
  ext i
  fin_cases i <;> assumption

lemma dir_cont {v : Plane} (hv : v ≠ 0) : ContinuousAt unitDir v := by
  have hc : Continuous Z := by unfold Z; fun_prop
  have h : (‖Z v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (Z_ne hv)
  exact ((hc.norm.continuousAt.ofReal.inv₀ h).mul hc.continuousAt)

lemma dir_ne {v : Plane} (hv : v ≠ 0) : unitDir v ≠ 0 :=
  mul_ne_zero (inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr (Z_ne hv))) (Z_ne hv)

lemma dir_neg (v : Plane) : unitDir (-v) = -unitDir v := by
  have h : Z (-v) = -Z v := by simp [Z]; ring
  rw [unitDir,unitDir,h,norm_neg,mul_neg]

/-- This version is purely a lemma about regular C² plane curves. -/
theorem no_simple_period (hc : ContDiff ℝ 2 c) (hd : ∀ t, deriv c t ≠ 0)
    (θ : ℝ → ℝ) (hθ : Continuous θ) (ht : ∀ s t, c s = c t → θ s = θ t)
    (he : ∀ t, Complex.exp (↑(θ t) * Complex.I) =
      (‖Z (deriv c t)‖ : ℂ)⁻¹ * Z (deriv c t))
    {d : ℝ} (h : 0 < d) (hp : ∀ t, c (t+d+d) = c t)
    (hs : ∀ t u, 0 < u → u ≤ d → c (t+u) ≠ c t) : False := by
  let M (z : I × ℝ) := meanTangent c z.2 (z.1.val*d)
  have hm : Continuous M := (cont_mean hc).comp
    (continuous_snd.prodMk ((continuous_subtype_val.comp continuous_fst).mul continuous_const))
  have hn (z : I × ℝ) : M z ≠ 0 :=
    mean_ne hc hd hs z.2 _ (mul_nonneg z.1.property.1 h.le)
      (mul_le_of_le_one_left h.le z.1.property.2)
  apply no_flip (fun z => unitDir (M z))
    (continuous_iff_continuousAt.mpr fun z => (dir_cont (hn z)).comp hm.continuousAt)
    (fun z => dir_ne (hn z)) (fun t => ↑(θ t) * Complex.I) (by fun_prop) _ d
  · intro t
    rw [ht _ _ (hp t)]
  · intro u t
    simp only [M,mean_per hc hp]
  · intro t
    simp only [M,show (↑(1:I) : ℝ) = 1 from rfl,one_mul,mean_flip hc h hp,dir_neg]
  · intro t
    simp only [M,show (↑(0:I) : ℝ) = 0 from rfl,zero_mul,mean_zero,he,unitDir]

variable {g : MetricField} {K : Set Plane}

/-- Trivial linear holonomy makes every return a true time period. -/
lemma return_shift (hg : riemannian g) (ho : holonomy g K)
    (hc : completeGeodesic g K c) {s t : ℝ} (he : c s = c t) :
    ∀ u, c (u+(t-s)) = c u := by
  have h := geodesic_carry hc s t 1
  rw [← he,one_smul,one_smul] at h
  have hv := ho _ _ _ (.single h)
  intro u
  have e := coincident_by_tangency hg hc hc he
    (a := 1) (by rw [one_smul,hv]) u
  simpa using e.symm

/-- A least positive return to time zero exists if any return occurs. -/
lemma least_return (hc : ContDiff ℝ 2 c) (hd : deriv c 0 ≠ 0)
    (h : ∃ t, 0 < t ∧ c t = c 0) :
    ∃ t, 0 < t ∧ c t = c 0 ∧ ∀ u, 0 < u → c u = c 0 → t ≤ u := by
  have hn := ((hc.differentiable (by norm_num) 0).hasDerivAt.eventually_ne (c := c 0) hd)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhdsWithin_iff.mp hn
  let S := Ici δ ∩ {t | c t = c 0}
  have hin (u : ℝ) (hu : 0 < u) (he : c u = c 0) : u ∈ S := by
    refine ⟨show δ ≤ u from le_of_not_gt ?_,he⟩
    intro e
    exact hδ' ⟨Metric.mem_ball.mpr (by rwa [Real.dist_eq,sub_zero,abs_of_pos hu]),hu.ne'⟩ he
  obtain ⟨v,hv,hv'⟩ := h
  have hb : BddBelow S := ⟨δ,fun _ hx => hx.1⟩
  have hm : sInf S ∈ S := (isClosed_Ici.inter (isClosed_eq hc.continuous continuous_const)).csInf_mem
    ⟨v,hin v hv hv'⟩ hb
  exact ⟨_,hδ.trans_le hm.1,hm.2,fun u hu e => csInf_le hb (hin u hu e)⟩

theorem injective_of_angle (hg : riemannian g) (ho : holonomy g K)
    (hc : completeGeodesic g K c)
    (θ : ℝ → ℝ) (hθ : Continuous θ) (ht : ∀ s t, c s = c t → θ s = θ t)
    (he : ∀ t, Complex.exp (↑(θ t) * Complex.I) =
      (‖Z (deriv c t)‖ : ℂ)⁻¹ * Z (deriv c t)) : Function.Injective c := by
  have h0 {s t : ℝ} (h : c s = c t) : c (t-s) = c 0 := by
    simpa using return_shift hg ho hc h 0
  intro s t h
  by_contra hne
  have hret : ∃ u, 0 < u ∧ c u = c 0 := by
    rcases lt_or_gt_of_ne hne with e|e
    · exact ⟨_,sub_pos.mpr e,h0 h⟩
    · exact ⟨_,sub_pos.mpr e,h0 h.symm⟩
  obtain ⟨T,hT,hr,hmin⟩ := least_return hc.1 (hc.2 0).2.1 hret
  apply no_simple_period hc.1 (fun u => (hc.2 u).2.1) θ hθ ht he (d := T/2) (by positivity)
  · intro u
    convert return_shift hg ho hc hr.symm u using 2
    ring
  · intro r v hv hv' e
    have := hmin _ (show 0 < r+v-r by linarith) (h0 e.symm)
    linarith

end AlmostFlat.Rotation
end

/-!
A genuine real lift of the tangent angle on the image of a complete
geodesic in the complement. Two visits to the same point have exactly
the same real angle, and not merely congruent directions.
-/

noncomputable section
namespace AlmostFlat.Rotation
open AFModel Complex
open scoped Topology ContDiff
variable {g : MetricField} {K : Set Plane} {c : Curve}

lemma complex_nonzero {u : Plane} (hu : u ≠ 0) : Z u ≠ 0 := by
  intro h
  apply hu
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  ext i
  fin_cases i <;> simp [Z] at hr hi ⊢ <;> assumption

def triangular (g : MetricField) (p v : Plane) : Plane :=
  ![(A g p * v 0 + B g p * v 1) / root g p, vol g p * v 1 / root g p]

lemma rotated (g : MetricField) (θ : Plane → ℝ) (p v : Plane) :
    Z (frame g θ p v) =
      Complex.exp (↑(θ p) * Complex.I) * Z (triangular g p v) := by
  apply Complex.ext <;>
    simp [Z,frame0,frame1,triangular,row,num,cs,sn,exp_ofReal_mul_I_re,exp_ofReal_mul_I_im] <;>
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_re] <;> ring

lemma triangular_slit (hg : riemannian g) (p : Plane) {v : Plane} (hv : v ≠ 0)
    {w : ℂ} (e : w * Z (triangular g p v) = Z v) : w ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : w.im = 0
  · left
    have hR := congrArg Complex.re e
    have hI := congrArg Complex.im e
    simp [Z,triangular,h] at hR hI
    have h₀ := root_pos hg p
    have h₁ := vol_pos hg p
    have h₂ : 0 < A g p := a_pos hg p
    by_cases ev : v 1 = 0
    · have ev' : v 0 ≠ 0 := by
        intro he; apply hv; ext i; fin_cases i <;> simp [ev,he]
      rw [ev,mul_zero,add_zero,← mul_div_assoc, div_eq_iff h₀.ne'] at hR
      have he : w.re * A g p = root g p := mul_right_cancel₀ ev' (by linear_combination hR)
      exact pos_of_mul_pos_left (he.symm ▸ h₀) h₂.le
    rw [← mul_div_assoc,div_eq_iff h₀.ne'] at hI
    have he : w.re * vol g p = root g p := mul_right_cancel₀ ev (by linear_combination hI)
    exact pos_of_mul_pos_left (he.symm ▸ h₀) h₁.le
  exact Or.inr h

lemma direction {w u z : ℂ} {a : ℝ} (hz : z ≠ 0)
    (he : w * u = z * Complex.exp (↑a * I)) :
    Complex.exp (↑(w.arg + u.arg - a) * I) = (‖z‖ : ℂ)⁻¹ * z := by
  have hn : ‖z‖ = ‖w‖ * ‖u‖ := by
    rw [← norm_mul, he,norm_mul, norm_exp_ofReal_mul_I,mul_one]
  have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  apply mul_left_cancel₀ hne
  rw [mul_inv_cancel_left₀ hne]
  rw [hn,ofReal_mul,ofReal_sub,ofReal_add,sub_mul,add_mul,Complex.exp_sub,Complex.exp_add,
    ← mul_div_assoc,div_eq_iff (Complex.exp_ne_zero _),mul_mul_mul_comm,
    Complex.norm_mul_exp_arg_mul_I,Complex.norm_mul_exp_arg_mul_I,he]

theorem tangent_angle (hg : hypotheses g K) (hc : completeGeodesic g K c) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ (∀ s t, c s = c t → θ s = θ t) ∧
      ∀ t, Complex.exp (↑(θ t) * Complex.I) = (‖Z (deriv c t)‖ : ℂ)⁻¹ * Z (deriv c t) := by
  obtain ⟨φ,hφ,dφ⟩ := potential hg
  let F := coframe hg.1 φ hφ dφ
  let u := Z (F.velocity c)
  have hu : u ≠ 0 := complex_nonzero (F.nonzero hg.1 hc)
  let w := fun t => Z (deriv c t) * Complex.exp (↑(φ (c t)) * I) / u
  have e (t : ℝ) : w t * u = Z (deriv c t) * Complex.exp (↑(φ (c t)) * I) :=
    div_mul_cancel₀ _ hu
  have hw (t : ℝ) : w t ∈ slitPlane := by
    apply triangular_slit hg.1 (c t) (hc.2 t).2.1
    have hf : u = Complex.exp (↑(φ (c t)) * I) * Z (triangular g (c t) (deriv c t)) :=
      (congrArg Z (F.constant_velocity hc t).symm).trans (rotated g φ _ _)
    apply mul_left_cancel₀ (Complex.exp_ne_zero (↑(φ (c t)) * I))
    rw [mul_left_comm, ← hf, e, mul_comm]
  have hp : Continuous (fun t => φ (c t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hφ _ (hc.2 t).1).continuousAt.comp hc.1.continuous.continuousAt
  have hv : Continuous (deriv c) := (show ContDiff ℝ 1 (deriv c) from
    ContDiff.deriv' hc.1).continuous
  have hw' : Continuous w := by
    have hZ : Continuous Z := by
      unfold Z
      exact (continuous_ofReal.comp (continuous_apply 0)).add
        ((continuous_ofReal.comp (continuous_apply 1)).mul continuous_const)
    exact ((hZ.comp hv).mul (continuous_exp.comp
      ((continuous_ofReal.comp hp).mul continuous_const))).div_const u
  refine ⟨fun t => (w t).arg + u.arg - φ (c t), ?_,?_,?_⟩
  · exact ((continuous_iff_continuousAt.mpr fun t =>
      (continuousAt_arg (hw t)).comp hw'.continuousAt).add continuous_const).sub hp
  · intro s t hst
    have hvel : deriv c s = deriv c t := by
      apply (F.invertible hg.1 (hc.2 s).1).injective
      rw [F.constant_velocity hc s,hst,F.constant_velocity hc t]
    simp only [w,hvel,hst]
  · exact fun t => direction (complex_nonzero (hc.2 t).2.1) (e t)
end AlmostFlat.Rotation
end

/-!
Extend the velocity and a real lift of its Euclidean tangent angle from
one geodesic to the full complement of K by parallel transport.
-/
noncomputable section
namespace AlmostFlat.Rotation
open AFModel Complex
open scoped Topology ContDiff
variable {g : MetricField} {K : Set Plane} {c : Curve}

theorem global_field (hg : hypotheses g K) (hc : completeGeodesic g K c) :
    ∃ (V : Plane → Plane) (Θ : Plane → ℝ),
      (∀ p ∉ K, ContDiffAt ℝ 1 V p) ∧ (∀ p ∉ K, V p ≠ 0) ∧ (∀ t, V (c t) = deriv c t) ∧
      ContinuousOn Θ Kᶜ ∧ ∀ p ∉ K, Complex.exp (↑(Θ p) * Complex.I) =
        (‖Z (V p)‖ : ℂ)⁻¹ * Z (V p) := by
  obtain ⟨φ,hφ,dφ⟩ := potential hg
  let F := coframe hg.1 φ hφ dφ
  let V : Plane → Plane := fun p => (F.A p).inverse (F.velocity c)
  have vsm (p : Plane) (hp : p ∉ K) : ContDiffAt ℝ 1 V p :=
    ((F.invertible hg.1 hp).contDiffAt_map_inverse.comp p
      (F.smooth p hp)).clm_apply contDiffAt_const
  have ve (p : Plane) (hp : p ∉ K) : F.A p (V p) = F.velocity c :=
    (F.invertible hg.1 hp).self_apply_inverse _
  have vn (p : Plane) (hp : p ∉ K) : V p ≠ 0 := by
    intro h
    have h' := ve p hp
    rw [h,map_zero] at h'
    exact F.nonzero hg.1 hc h'.symm
  have vt (t : ℝ) : V (c t) = deriv c t := by
    apply (F.invertible hg.1 (hc.2 t).1).injective
    rw [ve _ (hc.2 t).1,F.constant_velocity hc t]
  let u := Z (F.velocity c)
  have hu : u ≠ 0 := complex_nonzero (F.nonzero hg.1 hc)
  let w := fun p => Z (V p) * Complex.exp (↑(φ p) * I) / u
  have e (p : Plane) : w p * u = Z (V p) * Complex.exp (↑(φ p) * I) :=
    div_mul_cancel₀ _ hu
  have hw (p : Plane) (hp : p ∉ K) : w p ∈ slitPlane := by
    apply triangular_slit hg.1 p (vn p hp)
    have hf : u = Complex.exp (↑(φ p) * I) * Z (triangular g p (V p)) :=
      (congrArg Z (ve p hp).symm).trans (rotated g φ _ _)
    apply mul_left_cancel₀ (Complex.exp_ne_zero (↑(φ p) * I))
    rw [mul_left_comm, ← hf, e, mul_comm]
  have hZ : Continuous Z := by
    unfold Z
    exact (continuous_ofReal.comp (continuous_apply 0)).add
      ((continuous_ofReal.comp (continuous_apply 1)).mul continuous_const)
  refine ⟨V,fun p => (w p).arg + u.arg - φ p,vsm,vn,vt,?_,
    fun p hp => direction (complex_nonzero (vn p hp)) (e p)⟩
  intro p hp
  have hv := (vsm p hp).continuousAt
  have hφ' := (hφ p hp).continuousAt
  have hw' : ContinuousAt w p :=
    ((hZ.continuousAt.comp hv).mul (continuous_exp.continuousAt.comp
      ((continuous_ofReal.continuousAt.comp hφ').mul continuousAt_const))).div_const u
  exact (((continuousAt_arg (hw p hp)).comp hw').add continuousAt_const).sub hφ' |>.continuousWithinAt

theorem field_angle (hg : hypotheses g K) (hc : completeGeodesic g K c) :
    ∃ (V : Plane → Plane) (Θ : Plane → ℝ), ContinuousOn V Kᶜ ∧
      (∀ p ∉ K, V p ≠ 0) ∧ (∀ t, V (c t) = deriv c t) ∧
      ContinuousOn Θ Kᶜ ∧ ∀ p ∉ K, Complex.exp (↑(Θ p) * Complex.I) =
        (‖Z (V p)‖ : ℂ)⁻¹ * Z (V p) := by
  obtain ⟨V,Θ,hV,h⟩ := global_field hg hc
  exact ⟨V,Θ,fun p hp => (hV p hp).continuousAt.continuousWithinAt,h⟩

theorem global_velocity (hg : hypotheses g K) (hc : completeGeodesic g K c) :
    ∃ V : Plane → Plane, ContinuousOn V Kᶜ ∧ (∀ p ∉ K, V p ≠ 0) ∧
      ∀ t, V (c t) = deriv c t := by
  obtain ⟨V,_,hV,hn,he,_⟩ := global_field hg hc
  exact ⟨V,fun p hp => (hV p hp).continuousAt.continuousWithinAt,hn,he⟩

theorem global_angle (hg : hypotheses g K) (hc : completeGeodesic g K c) :
    ∃ Θ : Plane → ℝ, ContinuousOn Θ Kᶜ ∧
      ∀ t, Complex.exp (↑(Θ (c t)) * Complex.I) = (‖Z (deriv c t)‖ : ℂ)⁻¹ * Z (deriv c t) := by
  obtain ⟨V,Θ,_,_,he,hΘ,h⟩ := global_field hg hc
  exact ⟨Θ,hΘ,fun t => by simpa only [he t] using h _ (hc.2 t).1⟩

end AlmostFlat.Rotation
end

/-! # Short transversals intersect the geodesic at most once

For an arc from s to t, lift the angles of all secants by deforming the
tangent. If the endpoint tangent angles lie on the same side of the
lifted chord angle, there is an intermediate point on the chord.
Taking a first return to a short transversal rules this out.
-/
noncomputable section
namespace AlmostFlat.Rotation
open AFModel Set Filter Topology Metric
open scoped unitInterval

variable {g : MetricField} {K : Set Plane} {c : Curve}

theorem injective (hg : hypotheses g K) (hc : completeGeodesic g K c) :
    Function.Injective c := by
  obtain ⟨θ,hθ,ht,he⟩ := tangent_angle hg hc
  exact injective_of_angle hg.1 (trivial hg) hc θ hθ ht he

def vec (z : ℂ) : Plane := ![z.re,z.im]
lemma vec_Z (v : Plane) : vec (Z v) = v := by
  ext i
  fin_cases i <;> simp [Z,vec]

def axisVec (θ : ℝ) : Plane := vec (Complex.exp (↑θ * Complex.I))

lemma cont_axisVec : Continuous axisVec := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [axisVec,vec] <;> fun_prop

lemma vec_dir (v : Plane) : vec (unitDir v) = ‖Z v‖⁻¹ • v := by
  ext i
  fin_cases i <;> simp [vec,unitDir,← Complex.ofReal_inv,Z]

lemma dir_norm {v : Plane} (hv : v ≠ 0) : ‖unitDir v‖ = 1 := by
  rw [unitDir,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (Z_ne hv))]

lemma secant_angle (hc : ContDiff ℝ 2 c) (hd : ∀ s, deriv c s ≠ 0)
    (hi : Function.Injective c) (θ : ℝ → ℝ) (hθ : Continuous θ)
    (he : ∀ t, Complex.exp (↑(θ t) * Complex.I) = unitDir (deriv c t)) :
    ∃ A : ℝ × ℝ → ℝ, Continuous A ∧ (∀ s, A (s,s) = θ s) ∧
      ∀ s t, s < t → ∃ a : ℝ, 0 < a ∧ c t - c s = a • axisVec (A (s,t)) := by
  let M (z : I × ℝ × ℝ) := meanTangent c z.2.1 (z.1.val*(z.2.2-z.2.1))
  have hm : Continuous M := (cont_mean hc).comp
    (show Continuous (fun z : I × ℝ × ℝ => (z.2.1,z.1.val*(z.2.2-z.2.1))) by fun_prop)
  have hn (z : I × ℝ × ℝ) : M z ≠ 0 := by
    unfold M
    generalize z.1.val*(z.2.2-z.2.1) = h
    by_cases e : h = 0
    · rw [e,mean_zero]; exact hd _
    · intro hz
      have hc' := mean_chord hc z.2.1 h
      rw [hz,smul_zero] at hc'
      exact e (by linarith [hi (sub_eq_zero.mp hc'.symm)])
  let H : ContinuousMap (I × ℝ × ℝ) {z : ℂ // z ≠ 0} :=
    ⟨fun p => ⟨unitDir (M p),dir_ne (hn p)⟩, Continuous.subtype_mk
      (continuous_iff_continuousAt.mpr fun p => (dir_cont (hn p)).comp hm.continuousAt) _⟩
  let L : ContinuousMap (ℝ × ℝ) ℂ := ⟨fun p => ↑(θ p.1) * Complex.I,by fun_prop⟩
  have e (p : ℝ × ℝ) : H (0,p) = expCov (L p) := by
    apply Subtype.ext
    change unitDir (meanTangent c p.1 (0*(p.2-p.1))) = Complex.exp (↑(θ p.1)*Complex.I)
    rw [zero_mul,mean_zero,he]
  let F := exp_cover.liftHomotopy H L e
  have hF (u : I) (p : ℝ × ℝ) : Complex.exp (F (u,p)) = unitDir (M (u,p)) :=
    congrArg Subtype.val (congrFun (exp_cover.liftHomotopy_lifts H L e) (u,p))
  refine ⟨fun p => (F (1,p)).im,by fun_prop,fun s => ?_,fun s t h => ?_⟩
  · have heq : F (1,s,s) = F (0,s,s) := by
      apply exp_cover.const_of_comp (g := fun r : I => F (r,s,s)) (by fun_prop)
      intro r r'
      apply Subtype.ext
      change Complex.exp _ = Complex.exp _
      simp only [hF,M,sub_self,mul_zero]
    dsimp only
    rw [heq,show F (0,s,s) = L (s,s) from exp_cover.liftHomotopy_zero H L e _]
    simp [L]
  · have hz : (F (1,s,t)).re = 0 := by
      apply Real.exp_injective
      rw [← Complex.norm_exp,hF,dir_norm (hn _),Real.exp_zero]
    have ha := Complex.re_add_im (F (1,s,t))
    rw [hz,Complex.ofReal_zero,zero_add] at ha
    have hD : axisVec (F (1,s,t)).im = ‖Z (M (1,s,t))‖⁻¹ • M (1,s,t) := by
      rw [axisVec,ha,hF,vec_dir]
    have hn' := norm_pos_iff.mpr (Z_ne (hn (1,s,t)))
    refine ⟨(t-s) * ‖Z (M (1,s,t))‖,mul_pos (sub_pos.mpr h) hn',?_⟩
    rw [hD,smul_smul,mul_assoc,mul_inv_cancel₀ hn'.ne',mul_one]
    change _ = (t-s) • meanTangent c s (1*(t-s))
    rw [one_mul,mean_chord hc, add_sub_cancel]



lemma segment_of_eq {x y z v : Plane} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : y-x = a • v) (hf : z-y = b • v) : y ∈ segment ℝ x z := by
  have h : z-x = (a+b) • v := by rw [add_smul, ← he, ← hf]; abel
  rw [segment_eq_image']
  refine ⟨a/(a+b),⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩,?_⟩
  dsimp only
  rw [h,smul_smul,div_mul_cancel₀ _ (by positivity),← he]
  abel

/-- The chord test uses an ordinary intermediate value argument for two
*lifted* secant angles. It works even if the intervening arc winds. -/
lemma between_hits {A : ℝ × ℝ → ℝ} (ha : Continuous A)
    (chord : ∀ s t, s < t → ∃ a : ℝ, 0 < a ∧ c t - c s = a • axisVec (A (s,t)))
    {s t : ℝ} (hst : s < t)
    (side : (A (s,s) < A (s,t) ∧ A (t,t) < A (s,t)) ∨
      (A (s,t) < A (s,s) ∧ A (s,t) < A (t,t))) :
    ∃ u ∈ Ioo s t, c u ∈ segment ℝ (c s) (c t) := by
  let f (u : ℝ) := A (s,u) - A (u,t)
  have hf : Continuous f := by unfold f; fun_prop
  have h : (0:ℝ) ∈ f '' Icc s t := by
    rcases side with h|h
    · exact intermediate_value_Icc hst.le hf.continuousOn
        ⟨sub_nonpos.mpr h.1.le,sub_nonneg.mpr h.2.le⟩
    · exact intermediate_value_Icc' hst.le hf.continuousOn
        ⟨sub_nonpos.mpr h.2.le,sub_nonneg.mpr h.1.le⟩
  obtain ⟨u,⟨h₁,h₂⟩,hu⟩ := h
  have eu : A (s,u) = A (u,t) := sub_eq_zero.mp hu
  have hsu : s < u := h₁.lt_of_ne (by
    intro e; subst u; rcases side with h|h <;> linarith)
  have hut : u < t := h₂.lt_of_ne (by
    intro e; subst u; rcases side with h|h <;> linarith)
  obtain ⟨a,ha,hx⟩ := chord s u hsu
  obtain ⟨b,hb,hy⟩ := chord u t hut
  rw [eu] at hx
  exact ⟨u,⟨hsu,hut⟩,segment_of_eq ha hb hx hy⟩

/-- Earliest return after a transverse crossing of a closed slice. -/
lemma first_hit (hc : ContDiff ℝ 2 c) {D : Set Plane} (hd : IsClosed D)
    {s t : ℝ} (hst : s < t) {i : Axis} (hn : deriv c s i ≠ 0)
    (hx : ∀ z ∈ D, z i = c s i) (ht : c t ∈ D) :
    ∃ r, s < r ∧ c r ∈ D ∧ ∀ u ∈ Ioo s r, c u ∉ D := by
  have he := (hasDerivAt_pi.mp (hc.differentiable (by norm_num) s).hasDerivAt i).eventually_ne
    (c := c s i) hn
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhdsWithin_iff.mp he
  have hle (u : ℝ) (hu : s < u) (h : c u ∈ D) : s+δ ≤ u := by
    by_contra! hl
    exact hδ' ⟨Metric.mem_ball.mpr (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hu)]; linarith),
      hu.ne'⟩ (hx _ h)
  let R := Ici (s+δ) ∩ c ⁻¹' D
  have hb : BddBelow R := ⟨s+δ,fun _ h => h.1⟩
  have hr : sInf R ∈ R := (isClosed_Ici.inter (hd.preimage hc.continuous)).csInf_mem
    ⟨t,hle _ hst ht,ht⟩ hb
  refine ⟨sInf R,lt_of_lt_of_le (by linarith : s < s+δ) hr.1,hr.2,fun u hu h => ?_⟩
  exact hu.2.not_ge (csInf_le hb (show u ∈ R from ⟨hle u hu.1 h,h⟩))

lemma axis_slice {i : Axis} {x y z : Plane} (h : y i = x i) (hz : z ∈ segment ℝ x y) :
    z i = x i := by
  rw [segment_eq_image'] at hz
  obtain ⟨r,_,rfl⟩ := hz
  simp [h]

lemma no_second_hit (hc : ContDiff ℝ 2 c) {i : Axis} {D : Set Plane} (hd : Convex ℝ D)
    {A : ℝ × ℝ → ℝ} (ha : Continuous A)
    (chord : ∀ s t, s < t → ∃ a : ℝ, 0 < a ∧ c t - c s = a • axisVec (A (s,t)))
    {l r : ℝ} (hA : ∀ t, c t ∈ D → A (t,t) ∈ Ioo l r)
    (hn : ∀ θ ∈ Ioo l r, axisVec θ i ≠ 0)
    {s t : ℝ} (hst : s < t) (hs : c s ∈ D) (ht : c t ∈ D) (hx : c t i = c s i)
    (hdv : deriv c s i ≠ 0) : False := by
  let S := segment ℝ (c s) (c t)
  have hS : S ⊆ D := hd.segment_subset hs ht
  have hcompact : IsCompact S := by
    unfold S
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨v,hsv,hv,hmin⟩ := first_hit hc (D := S) hcompact.isClosed
    hst hdv (fun _ hz => axis_slice hx hz) (right_mem_segment ..)
  have hzero : axisVec (A (s,v)) i = 0 := by
    obtain ⟨a,hp,he⟩ := chord s v hsv
    have hz := congrFun he i
    rw [Pi.sub_apply,axis_slice hx hv,sub_self,Pi.smul_apply,smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left hp.ne'
  have hnot : A (s,v) ∉ Ioo l r := fun h => hn _ h hzero
  have hs' := hA s hs
  have hv' := hA v (hS hv)
  have side : (A (s,s) < A (s,v) ∧ A (v,v) < A (s,v)) ∨
      (A (s,v) < A (s,s) ∧ A (s,v) < A (v,v)) := by
    simp only [mem_Ioo, not_and_or,not_lt] at hnot hs' hv'
    rcases hnot with h|h
    · right; constructor <;> linarith
    · left; constructor <;> linarith
  obtain ⟨u,hu,e⟩ := between_hits ha chord hsv side
  have hsconv : Convex ℝ S := convex_segment _ _
  exact hmin u hu (hsconv.segment_subset (left_mem_segment ..) hv e)



def Once (c : Curve) (K : Set Plane) (V : Plane → Plane) :=
  ∀ p ∉ K, ∀ i : Axis, V p i ≠ 0 → ∃ ε : ℝ, 0 < ε ∧
    Set.Subsingleton {t : ℝ | c t ∈ Metric.ball p ε ∧ c t i = p i}

/-- A local transversal with one fixed coordinate can be crossed at most once. -/
theorem local_once (hg : hypotheses g K) (hc : completeGeodesic g K c) :
    ∃ V : Plane → Plane, ContinuousOn V Kᶜ ∧ (∀ p ∉ K, V p ≠ 0) ∧
      (∀ t, V (c t) = deriv c t) ∧ Once c K V := by
  obtain ⟨V,Θ,hV,hn,hv,hΘ,ht⟩ := field_angle hg hc
  have ho := hg.2.2.1.isClosed.isOpen_compl
  have hc' : Continuous (Θ ∘ c) := hΘ.comp_continuous hc.1.continuous (fun t => (hc.2 t).1)
  obtain ⟨A,hA,diag,chord⟩ := secant_angle hc.1 (fun t => (hc.2 t).2.1)
    (injective hg hc) _ hc' (by
      intro t; simp only [Function.comp_apply,ht _ (hc.2 t).1,hv,unitDir])
  refine ⟨V,hV,hn,hv,fun p hp i hi => ?_⟩
  have hD (x : Plane) (h : x ∉ K) : axisVec (Θ x) = ‖Z (V x)‖⁻¹ • V x := by
    rw [axisVec,ht _ h]; exact vec_dir _
  have hi' : axisVec (Θ p) i ≠ 0 := by
    rw [hD p hp, Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (Z_ne (hn p hp)))) hi
  have hfi : Continuous (fun r => axisVec r i) := (continuous_apply i).comp cont_axisVec
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp (hfi.continuousAt (x := Θ p) (isOpen_ne.mem_nhds hi'))
  have hx : ContinuousAt Θ p := ho.continuousOn_iff.mp hΘ hp
  obtain ⟨ε,hε,hε'⟩ := Metric.continuousAt_iff.mp hx δ hδ
  have hs (t : ℝ) (h : c t ∈ ball p ε) : A (t,t) ∈ Ioo (Θ p - δ) (Θ p + δ) := by
    rw [diag,Function.comp_apply]
    have e := hε' (Metric.mem_ball.mp h)
    rw [Real.dist_eq, abs_lt] at e
    exact ⟨by linarith,by linarith⟩
  have hf (z : ℝ) (hz : z ∈ Ioo (Θ p - δ) (Θ p + δ)) : axisVec z i ≠ 0 := by
    apply hδ'
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hz.1,hz.2]
  let S := {t : ℝ | c t ∈ Metric.ball p ε ∧ c t i = p i}
  have no (s t : ℝ) (es : s ∈ S) (et : t ∈ S) (hlt : s < t) : False := by
    refine no_second_hit hc.1 (convex_ball p ε) hA chord hs hf hlt es.1 et.1
      (et.2.trans es.2.symm) ?_
    have hh := hf _ (hs s es.1)
    rw [diag,Function.comp_apply,hD _ (hc.2 s).1,hv,Pi.smul_apply] at hh
    intro ez
    exact hh (by rw [ez,smul_zero])
  refine ⟨ε,hε,fun s es t et => ?_⟩
  exact le_antisymm (le_of_not_gt (no t s et es)) (le_of_not_gt (no s t es et))

end AlmostFlat.Rotation
end

/-!
Local transversal crossings control both ends of a complete geodesic.
The compactness argument allows accumulation at the obstacle itself.
-/

noncomputable section
open AFModel Set MeasureTheory Filter
open scoped Real Topology ContDiff
namespace AlmostFlat.Ends

variable {g : MetricField} {K : Set Plane} {c : Curve} {V : Plane → Plane}

/-- A tube estimate with a local hypothesis on the velocity. Apply the
derivative comparison only at the potential first contact with the
boundary, so containment of the trajectory need not be assumed. -/
lemma local_motion (hc : Differentiable ℝ c)
    {p v : Plane} {s T δ r a : ℝ} (hδ : 0 < δ) (ha : |a| = 1)
    (hr : T*(2*δ + ‖v‖) < r)
    (hs : ‖c s - p‖ < T*δ)
    (hv : ∀ t : ℝ, ‖c t-p‖ < r → ‖deriv c t - v‖ < δ)
    {u : ℝ} (hu : u ∈ Icc 0 T) :
    ‖c (s+a*u)-p‖ < r ∧ ‖c (s+a*u) - p - (a*u) • v‖ ≤ 2*T*δ := by
  let f := fun t : ℝ => c (s+a*t) - p - (a*t) • v
  have hd (x : ℝ) : HasDerivAt f (a • (deriv c (s+a*x)-v)) x := by
    have h₁ : HasDerivAt (fun z : ℝ => a*z) a x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul a
    rw [smul_sub]
    exact (((hc _).hasDerivAt.scomp x (h₁.const_add s)).sub_const p).sub (h₁.smul_const v)
  have hb (x : ℝ) (hx : x ∈ Icc 0 T) (h : ‖f x‖ ≤ T*δ + x*δ) :
      ‖c (s+a*x)-p‖ < r := by
    have hh := norm_add_le (f x) ((a*x) • v)
    rw [norm_smul,Real.norm_eq_abs,abs_mul,ha,one_mul,abs_of_nonneg hx.1] at hh
    have he : f x + (a*x) • v = c (s+a*x)-p := sub_add_cancel _ _
    rw [he] at hh
    linarith [mul_le_mul_of_nonneg_right hx.2 hδ.le,
      mul_le_mul_of_nonneg_right hx.2 (norm_nonneg v)]
  have h₀ : ‖f 0‖ ≤ T*δ + 0*δ := by simpa [f] using hs.le
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have he := image_norm_le_of_norm_deriv_right_lt_deriv_boundary
    (a := 0) (b := T) (B := fun t : ℝ => T*δ + t*δ) (B' := fun _ => δ)
    hcont.continuousOn (fun x _ => (hd x).hasDerivWithinAt) h₀
    (fun x => by simpa using ((hasDerivAt_id' x).mul_const δ).const_add (T*δ))
    (fun x hx h => by
      rw [norm_smul,Real.norm_eq_abs,ha,one_mul]
      exact hv _ (hb x ⟨hx.1,hx.2.le⟩ h.le)) hu
  refine ⟨hb u hu he,?_⟩
  change ‖f u‖ ≤ 2*T*δ
  linarith [mul_le_mul_of_nonneg_right hu.2 hδ.le]

lemma nearby_motion (hc : Differentiable ℝ c)
    {p v : Plane} {s T δ r : ℝ} (hδ : 0 < δ)
    (hr : T*(2*δ + ‖v‖) < r)
    (hs : ‖c s - p‖ < T*δ)
    (hv : ∀ t : ℝ, ‖c t-p‖ < r → ‖deriv c t - v‖ < δ)
    {u : ℝ} (hu : u ∈ Icc (-T) T) :
    ‖c (s+u)-p‖ < r ∧ ‖c (s+u) - p - u • v‖ ≤ 2*T*δ := by
  rcases le_total 0 u with h|h
  · simpa using local_motion hc hδ (a := 1) (by norm_num) hr hs hv
      (show u ∈ Icc 0 T from ⟨h,hu.2⟩)
  · simpa using local_motion hc hδ (a := -1) (by norm_num) hr hs hv
      (show -u ∈ Icc 0 T from ⟨neg_nonneg.mpr h,neg_le.mp hu.1⟩)

/-- Every visit near p entails a crossing of a fixed coordinate
transversal within a uniformly bounded time, in one direction or the other. -/
theorem crosses_near (hc : Differentiable ℝ c) (hk : ∀ t, c t ∉ K)
    (hV : ContinuousOn V Kᶜ) (hv : ∀ t, V (c t) = deriv c t)
    {p : Plane} (hp : p ∉ K) (i : Axis) (hi : V p i ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ T b : ℝ, 0 < b ∧ ∀ s : ℝ, c s ∈ Metric.ball p b →
      ∃ t : ℝ, |t-s| ≤ T ∧ c t ∈ Metric.ball p ε ∧ c t i = p i := by
  let δ := |V p i| / 4
  have hδ : 0 < δ := div_pos (abs_pos.mpr hi) (by norm_num)
  obtain ⟨r,hr,hvel⟩ := Metric.continuousWithinAt_iff.mp (hV p hp) δ hδ
  let T := min r ε / (2*δ+‖V p‖) / 2
  have hT : 0 < T := by unfold T; positivity
  have hsmall : T * (2*δ+‖V p‖) < min r ε := by
    unfold T
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ (by positivity : 2*δ+‖V p‖ ≠ 0)]
    linarith [lt_min hr hε]
  have hm (t : ℝ) (ht : ‖c t-p‖ < min r ε) : ‖deriv c t - V p‖ < δ := by
    rw [← hv t,← dist_eq_norm]
    exact hvel (hk t) (by rw [dist_eq_norm]; exact (lt_min_iff.mp ht).1)
  refine ⟨T,T*δ,mul_pos hT hδ,?_⟩
  intro s hs
  rw [Metric.mem_ball,dist_eq_norm] at hs
  have he (t : ℝ) (ht : t ∈ Icc (-T) T) :=
    nearby_motion hc hδ hsmall hs hm ht
  let f := fun u : ℝ => c (s+u) i
  have hf : Continuous f := (continuous_apply i).comp (hc.continuous.comp (continuous_const.add continuous_id))
  have ht : -T ≤ T := by linarith
  have hbound (u : ℝ) (hu : u ∈ Icc (-T) T) :
      |f u - p i - u * V p i| ≤ 2*T*δ := by
    have h := (norm_le_pi_norm _ i).trans (he u hu).2
    simpa only [Real.norm_eq_abs,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,f] using h
  have hp' := abs_le.mp (hbound T (right_mem_Icc.mpr ht))
  have hm' := abs_le.mp (hbound (-T) (left_mem_Icc.mpr ht))
  have hit : p i ∈ f '' Icc (-T) T := by
    rcases hi.lt_or_gt with h|h
    · have hv0 : 4*δ = -(V p i) := by unfold δ; rw [abs_of_neg h]; ring
      exact intermediate_value_Icc' ht hf.continuousOn
        ⟨by nlinarith [congrArg (T * ·) hv0], by nlinarith [congrArg (T * ·) hv0]⟩
    · have hv0 : 4*δ = V p i := by unfold δ; rw [abs_of_pos h]; ring
      exact intermediate_value_Icc ht hf.continuousOn
        ⟨by nlinarith [congrArg (T * ·) hv0], by nlinarith [congrArg (T * ·) hv0]⟩
  obtain ⟨u,hu,hui⟩ := hit
  refine ⟨s+u,by rw [add_sub_cancel_left]; exact abs_le.mpr hu,?_,hui⟩
  rw [Metric.mem_ball,dist_eq_norm]
  exact (lt_min_iff.mp (he u hu).1).2

/-- A local transversal that can be hit at most once prevents late
returns to a smaller neighborhood. -/
lemma visit_bound (hc : completeGeodesic g K c)
    (hV : ContinuousOn V Kᶜ) (hn : ∀ p ∉ K, V p ≠ 0) (hv : ∀ t, V (c t) = deriv c t)
    (ht : ∀ p ∉ K, ∀ i : Axis, V p i ≠ 0 →
      ∃ ε : ℝ, 0 < ε ∧ Set.Subsingleton {t : ℝ | c t ∈ Metric.ball p ε ∧ c t i = p i})
    {p : Plane} (hp : p ∉ K) :
    ∃ b T : ℝ, 0 < b ∧ ∀ s : ℝ, T ≤ |s| → c s ∉ Metric.ball p b := by
  obtain ⟨i,hi⟩ : ∃ i, V p i ≠ 0 := by
    by_contra! he
    exact hn p hp (funext he)
  obtain ⟨ε,hε,hu⟩ := ht p hp i hi
  obtain ⟨M,b,hb,hcross⟩ := crosses_near (hc.1.differentiable (by norm_num))
    (fun t => (hc.2 t).1) hV hv hp i hi hε
  by_cases h : ∃ t : ℝ, c t ∈ Metric.ball p ε ∧ c t i = p i
  · obtain ⟨t,hit⟩ := h
    refine ⟨b,|t|+M+1,hb,?_⟩
    intro s hs hnear
    obtain ⟨r,hr,hr'⟩ := hcross s hnear
    have e : r = t := hu hr' hit
    subst r
    have hle := abs_sub t (t-s)
    rw [sub_sub_cancel] at hle
    linarith
  · refine ⟨b,0,hb,?_⟩
    intro s _ hnear
    obtain ⟨r,_,hr⟩ := hcross s hnear
    exact h ⟨r,hr⟩

theorem escape_off (_hg : hypotheses g K) (hc : completeGeodesic g K c)
    (hV : ContinuousOn V Kᶜ) (hn : ∀ p ∉ K, V p ≠ 0) (hv : ∀ t, V (c t) = deriv c t)
    (ht : ∀ p ∉ K, ∀ i : Axis, V p i ≠ 0 →
      ∃ ε : ℝ, 0 < ε ∧ Set.Subsingleton {t : ℝ | c t ∈ Metric.ball p ε ∧ c t i = p i})
    {S : Set Plane} (hs : IsCompact S) (hd : Disjoint S K) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ |t| → c t ∉ S := by
  apply hs.induction_on (p := fun D => ∃ T : ℝ, ∀ t : ℝ, T ≤ |t| → c t ∉ D)
  · exact ⟨0,fun _ _ => notMem_empty _⟩
  · rintro A B hab ⟨T,hT⟩
    exact ⟨T,fun t ht he => hT t ht (hab he)⟩
  · rintro A B ⟨X,hX⟩ ⟨Y,hY⟩
    refine ⟨max X Y,fun t ht => ?_⟩
    exact fun he => he.elim (hX t (max_le_iff.mp ht).1) (hY t (max_le_iff.mp ht).2)
  · intro p hp
    obtain ⟨b,T,hb,hT⟩ := visit_bound hc hV hn hv ht (Set.disjoint_left.mp hd hp)
    exact ⟨Metric.ball p b,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hb),T,hT⟩

/-- Escape from compact sets disjoint from the obstacle leaves a sharp
alternative. A forward tail either remains bounded or tends to infinity.
The key compact sets are coordinate spheres surrounding K. -/
theorem tail_alternative (hk : IsCompact K) (hc : Continuous c)
    (he : ∀ S : Set Plane, IsCompact S → Disjoint S K →
      ∃ T : ℝ, ∀ t : ℝ, T ≤ t → c t ∉ S) :
    (∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → ‖c t‖ ≤ B) ∨
      ∀ R : ℝ, ∃ T : ℝ, ∀ t : ℝ, T ≤ t → R < ‖c t‖ := by
  by_cases hb : ∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → ‖c t‖ ≤ B
  · exact Or.inl hb
  right
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp hk.isBounded
  intro R
  let M := max R B + 1
  have h₁ : R < M := by unfold M; linarith [le_max_left R B]
  have h₂ : B < M := by unfold M; linarith [le_max_right R B]
  have hd : Disjoint (Metric.sphere (0:Plane) M) K := by
    rw [Set.disjoint_left]
    intro p hp hpk
    rw [Metric.mem_sphere,dist_zero_right] at hp
    exact h₂.not_ge (hp ▸ hB p hpk)
  obtain ⟨T,hT⟩ := he _ (isCompact_sphere 0 M) hd
  refine ⟨T,?_⟩
  intro s hs
  by_contra! hlo
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := s)).bddAbove_image
    hc.norm.continuousOn
  apply hb
  refine ⟨max D M,?_⟩
  intro t ht
  rcases le_total t s with h|h
  · exact (hD (mem_image_of_mem _ (show t ∈ Icc 0 s from ⟨ht,h⟩))).trans (le_max_left D M)
  · apply le_trans _ (le_max_right D M)
    by_contra! hhigh
    obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc h hc.norm.continuousOn
      (show M ∈ Icc ‖c s‖ ‖c t‖ from ⟨hlo.trans h₁.le,hhigh.le⟩)
    apply hT u (hs.trans hu.1)
    rwa [Metric.mem_sphere,dist_zero_right]

/-- The same dichotomy applies independently to both ends. -/
theorem both_ends (hg : hypotheses g K) (hc : completeGeodesic g K c)
    (hV : ContinuousOn V Kᶜ) (hn : ∀ p ∉ K, V p ≠ 0) (hv : ∀ t, V (c t) = deriv c t)
    (ht : ∀ p ∉ K, ∀ i : Axis, V p i ≠ 0 →
      ∃ ε : ℝ, 0 < ε ∧ Set.Subsingleton {t : ℝ | c t ∈ Metric.ball p ε ∧ c t i = p i})
    (a : ℝ) (ha : |a| = 1) :
    (∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → ‖c (a*t)‖ ≤ B) ∨
      ∀ R : ℝ, ∃ T : ℝ, ∀ t : ℝ, T ≤ t → R < ‖c (a*t)‖ := by
  apply tail_alternative (c := fun t => c (a*t)) hg.2.2.1
    (hc.1.continuous.comp (continuous_const.mul continuous_id))
  intro S hs hd
  obtain ⟨T,hT⟩ := escape_off hg hc hV hn hv ht hs hd
  exact ⟨T,fun t ht => hT _ (by rw [abs_mul,ha,one_mul]; exact ht.trans (le_abs_self t))⟩

end AlmostFlat.Ends
end

/-! # Escape from compact subsets of the complement

The tail dichotomy reduces properness to excluding bounded tails.
The final argument in `AlmostFlat.Rotation.proper` uses a quadratic
normal chart and maximal lifts to rule out this case.
-/

noncomputable section
namespace AlmostFlat.Rotation
open AFModel Set Filter Topology Metric Ends

variable {g : MetricField} {K : Set Plane} {c : Curve}

/-- Every compact part of the complement is eventually left on both ends. -/
theorem leaves_compact (hg : hypotheses g K) (hc : completeGeodesic g K c)
    {S : Set Plane} (hs : IsCompact S) (hd : Disjoint S K) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ |t| → c t ∉ S := by
  obtain ⟨V,hV,hn,hv,ht⟩ := local_once hg hc
  exact escape_off hg hc hV hn hv ht hs hd

def Far (c : Curve) (a : ℝ) :=
  ∀ R : ℝ, ∃ T : ℝ, ∀ t : ℝ, T ≤ t → R < ‖c (a*t)‖

def BoundedTail (c : Curve) (a : ℝ) :=
  ∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → ‖c (a*t)‖ ≤ B

theorem tail_dichotomy (hg : hypotheses g K) (hc : completeGeodesic g K c)
    (a : ℝ) (ha : |a| = 1) : BoundedTail c a ∨ Far c a := by
  obtain ⟨V,hV,hn,hv,ht⟩ := local_once hg hc
  exact both_ends hg hc hV hn hv ht a ha

def ProperLine (c : Curve) := Function.Injective c ∧ ∀ a : ℝ, |a| = 1 → Far c a

end AlmostFlat.Rotation
end

/-!
A single-valued developed height near infinity. The four coordinate
half-planes covering the exterior of a square are convex. The parallel
coframe has a primitive on each one. Only one constant translation remains
after aligning three overlaps. Projecting perpendicular to this translation
kills the last period, without assuming the coframe itself is exact.
-/
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace AlmostFlat.Infinity
open AFModel AlmostFlat.Ends AlmostFlat.Rotation

variable {g : MetricField} {K : Set Plane}

def pr (i : Axis) : Plane →L[ℝ] ℝ := ContinuousLinearMap.proj i

lemma kill (v : Plane) : ∃ (L : Plane →L[ℝ] ℝ) (n : Plane), L v = 0 ∧ L n = 1 := by
  by_cases h : v 0 = 0
  · exact ⟨pr 0,![1,0],h,rfl⟩
  refine ⟨pr 1 - (v 1 / v 0) • pr 0,![0,1],?_,?_⟩ <;>
    simp [pr,div_mul_cancel₀ _ h]

lemma overlap {X Y : Plane → Plane} {U W : Set Plane} {A : Plane → Plane →L[ℝ] Plane}
    (hu : IsOpen U) (hw : IsOpen W) (cu : Convex ℝ U) (cw : Convex ℝ W)
    (hx : ∀ p ∈ U, HasFDerivAt X (A p) p)
    (hy : ∀ p ∈ W, HasFDerivAt Y (A p) p) :
    ∃ b : Plane, ∀ p ∈ U ∩ W, X p = Y p + b :=
  (hu.inter hw).exists_eq_add_of_fderiv_eq (cu.inter cw).isPreconnected
    (fun p hp => (hx p hp.1).differentiableAt.differentiableWithinAt)
    (fun p hp => (hy p hp.2).differentiableAt.differentiableWithinAt)
    (fun p hp => (hx p hp.1).fderiv.trans (hy p hp.2).fderiv.symm)

/-- Glue arbitrary scalar primitives on a cycle of four patches. -/
lemma glue {N E S W : Set Plane} {n e s w : Plane → ℝ} {A : Plane → Plane →L[ℝ] ℝ}
    (hN : IsOpen N) (hE : IsOpen E) (hS : IsOpen S) (hW : IsOpen W)
    (dN : ∀ p ∈ N, HasFDerivAt n (A p) p)
    (dE : ∀ p ∈ E, HasFDerivAt e (A p) p)
    (dS : ∀ p ∈ S, HasFDerivAt s (A p) p)
    (dW : ∀ p ∈ W, HasFDerivAt w (A p) p)
    (hns : Disjoint N S) (hew : Disjoint E W)
    (hne : ∀ p ∈ N ∩ E, n p = e p)
    (hes : ∀ p ∈ E ∩ S, e p = s p)
    (hsw : ∀ p ∈ S ∩ W, s p = w p)
    (hwn : ∀ p ∈ W ∩ N, w p = n p) :
    ∃ H : Plane → ℝ, ∀ p, p ∈ N ∨ p ∈ E ∨ p ∈ S ∨ p ∈ W → HasFDerivAt H (A p) p := by
  classical
  let H := fun p => if p ∈ N then n p else if p ∈ E then e p else if p ∈ S then s p else w p
  refine ⟨H,?_⟩
  rintro p (hp|hp|hp|hp)
  · apply (dN p hp).congr_of_eventuallyEq
    filter_upwards [hN.mem_nhds hp] with q hq
    simp [H,hq]
  · apply (dE p hp).congr_of_eventuallyEq
    filter_upwards [hE.mem_nhds hp] with q hq
    simp only [H,if_pos hq]
    split_ifs with hn
    · exact hne q ⟨hn,hq⟩
    · rfl
  · apply (dS p hp).congr_of_eventuallyEq
    filter_upwards [hS.mem_nhds hp] with q hq
    simp only [H,if_neg (Set.disjoint_left.mp hns.symm hq),if_pos hq]
    split_ifs with he
    · exact hes q ⟨he,hq⟩
    · rfl
  · apply (dW p hp).congr_of_eventuallyEq
    filter_upwards [hW.mem_nhds hp] with q hq
    simp only [H,if_neg (Set.disjoint_left.mp hew.symm hq)]
    split_ifs with hn hs
    · exact (hwn q ⟨hq,hn⟩).symm
    · exact hsw q ⟨hs,hq⟩
    · rfl

structure Height (F : Coframe g K) where
  L : Plane →L[ℝ] ℝ
  n : Plane
  h : Plane → ℝ
  R : ℝ
  positive : 0 < R
  contains : ∀ p ∈ K, ‖p‖ ≤ R
  normalized : L n = 1
  derivative : ∀ p, R < ‖p‖ → HasFDerivAt h (L.comp (F.A p)) p

lemma proj_linear (i : Axis) : IsLinearMap ℝ (fun p : Plane => p i) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem height_exists (hg : hypotheses g K) (F : Coframe g K) : Nonempty (Height F) := by
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp hg.2.2.1.isBounded
  let R := |M|+1
  have hR : 0 < R := by unfold R; positivity
  have hc (p : Plane) (hp : p ∈ K) : ‖p‖ ≤ R := by unfold R; linarith [hM p hp,le_abs_self M]
  have bd (p : Plane) (hp : p ∈ K) (i : Axis) : -R ≤ p i ∧ p i ≤ R := by
    have h := (norm_le_pi_norm p i).trans (hc p hp)
    rw [Real.norm_eq_abs] at h
    exact abs_le.mp h
  let N := {p : Plane | R < p 1}
  let E := {p : Plane | R < p 0}
  let S := {p : Plane | p 1 < -R}
  let W := {p : Plane | p 0 < -R}
  have hN : IsOpen N := isOpen_lt continuous_const (continuous_apply _)
  have hE : IsOpen E := isOpen_lt continuous_const (continuous_apply _)
  have hS : IsOpen S := isOpen_lt (continuous_apply _) continuous_const
  have hW : IsOpen W := isOpen_lt (continuous_apply _) continuous_const
  have cN : Convex ℝ N := convex_halfSpace_gt (proj_linear 1) R
  have cE : Convex ℝ E := convex_halfSpace_gt (proj_linear 0) R
  have cS : Convex ℝ S := convex_halfSpace_lt (proj_linear 1) (-R)
  have cW : Convex ℝ W := convex_halfSpace_lt (proj_linear 0) (-R)
  obtain ⟨n,dn⟩ := F.primitive hg.1 hN cN (fun p hp h => (bd p h 1).2.not_gt hp)
  obtain ⟨e,de⟩ := F.primitive hg.1 hE cE (fun p hp h => (bd p h 0).2.not_gt hp)
  obtain ⟨s,ds⟩ := F.primitive hg.1 hS cS (fun p hp h => (bd p h 1).1.not_gt hp)
  obtain ⟨w,dw⟩ := F.primitive hg.1 hW cW (fun p hp h => (bd p h 0).1.not_gt hp)
  obtain ⟨a,ha⟩ := overlap hN hE cN cE dn de
  obtain ⟨b,hb⟩ := overlap hE hS cE cS de ds
  obtain ⟨c,hc'⟩ := overlap hS hW cS cW ds dw
  obtain ⟨d,hd⟩ := overlap hW hN cW cN dw dn
  obtain ⟨L,v,hper,hv⟩ := kill (a+b+c+d)
  simp only [map_add] at hper
  have hns : Disjoint N S := Set.disjoint_left.mpr (fun p hp h => by
    change R < p 1 at hp
    change p 1 < -R at h
    linarith)
  have hew : Disjoint E W := Set.disjoint_left.mpr (fun p hp h => by
    change R < p 0 at hp
    change p 0 < -R at h
    linarith)
  obtain ⟨H,hH⟩ := glue (A := fun p => L.comp (F.A p)) hN hE hS hW
    (n := fun p => L (n p)) (e := fun p => L (e p)+L a)
    (s := fun p => L (s p)+(L a+L b)) (w := fun p => L (w p)+(L a+L b+L c))
    (fun p hp => L.hasFDerivAt.comp p (dn p hp))
    (fun p hp => (L.hasFDerivAt.comp p (de p hp)).add_const _)
    (fun p hp => (L.hasFDerivAt.comp p (ds p hp)).add_const _)
    (fun p hp => (L.hasFDerivAt.comp p (dw p hp)).add_const _) hns hew
    (fun p hp => by rw [ha p hp,map_add]) (fun p hp => by rw [hb p hp,map_add];ring)
    (fun p hp => by rw [hc' p hp,map_add];ring)
    (fun p hp => by rw [hd p hp,map_add];linarith)
  refine ⟨⟨L,v,H,R,hR,hc,hv,fun p hp => hH p ?_⟩⟩
  by_contra! hn
  apply hp.not_ge
  apply (pi_norm_le_iff_of_nonneg hR.le).mpr
  intro i
  simp only [N,E,S,W,mem_ofPred_eq,not_lt] at hn
  rw [Real.norm_eq_abs,abs_le]
  fin_cases i <;> simp <;> grind

end AlmostFlat.Infinity
end

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace AlmostFlat.Infinity
open AFModel AlmostFlat.Ends AlmostFlat.Rotation
variable {g : MetricField} {K : Set Plane}

def trim (R : ℝ) (p : Plane) := p 0^2+p 1^2 - (2*R^2+1)

lemma inner_trim (R : ℝ) (p : Plane) (hp : ‖p‖ ≤ R) : trim R p < 0 := by
  have h (i : Axis) : p i ^2 ≤ R^2 := by
    have h := (norm_le_pi_norm p i).trans hp
    rw [Real.norm_eq_abs] at h
    exact sq_le_sq.mpr (h.trans (le_abs_self R))
  unfold trim
  linarith [h 0,h 1]

lemma outer_trim {R : ℝ} (hR : 0 < R) (p : Plane) (hp : 2*R+2 < ‖p‖) :
    1 ≤ trim R p := by
  by_contra! he
  apply hp.not_ge
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  apply abs_le_of_sq_le_sq _ (by positivity)
  unfold trim at he
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (p 0),sq_nonneg (p 1)]

def cutoff (R : ℝ) (f : Plane → ℝ) (p : Plane) := Real.smoothTransition (trim R p) * f p

lemma cutoff_smooth {R : ℝ} {f : Plane → ℝ} (hf : ∀ p, R < ‖p‖ → ContDiffAt ℝ 1 f p) :
    ContDiff ℝ 1 (cutoff R f) := by
  have ht : ContDiff ℝ 1 (trim R) := by unfold trim;fun_prop
  apply contDiff_iff_contDiffAt.mpr
  intro p
  rcases lt_or_ge R ‖p‖ with h|h
  · have hc : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
    exact (hc.comp ht).contDiffAt.mul (hf p h)
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [ht.continuous.continuousAt (gt_mem_nhds (inner_trim R p h))] with q hq
    exact show Real.smoothTransition (trim R q) * f q = 0 by
      rw [Real.smoothTransition.zero_of_nonpos (le_of_lt hq),zero_mul]

lemma cutoff_eq {R : ℝ} (hR : 0 < R) (f : Plane → ℝ) {p : Plane} (hp : 2*R+2 < ‖p‖) :
    cutoff R f p = f p := by
  rw [cutoff,Real.smoothTransition.one_of_one_le (outer_trim hR p hp),one_mul]

/-- A globally orthonormal frame extending the exterior coframe, together
with a real-valued height on the plane. Both retain the exact exterior
identities. The frame need only be parallel outside the larger disk. -/
structure Extension (g : MetricField) (K : Set Plane) where
  F : Coframe g K
  φ : Plane → ℝ
  smooth : ContDiff ℝ 1 φ
  L : Plane →L[ℝ] ℝ
  n : Plane
  normalized : L n = 1
  h : Plane → ℝ
  continuous : Continuous h
  R : ℝ
  positive : 0 < R
  contains : ∀ p ∈ K, ‖p‖ ≤ R
  agrees : ∀ p, R < ‖p‖ → frame g φ p = F.A p
  derivative : ∀ p, R < ‖p‖ → HasFDerivAt h (L.comp (F.A p)) p

theorem extension_exists (hg : hypotheses g K) : Nonempty (Extension g K) := by
  obtain ⟨φ,hφ,dφ⟩ := potential hg
  let F := coframe hg.1 φ hφ dφ
  obtain ⟨H⟩ := height_exists hg F
  have hK (p : Plane) (hp : H.R < ‖p‖) : p ∉ K := fun h => hp.not_ge (H.contains _ h)
  have hH : ContDiff ℝ 1 (cutoff H.R H.h) := by
    apply cutoff_smooth
    let D := {p : Plane | H.R < ‖p‖}
    have ho : IsOpen D := isOpen_lt continuous_const continuous_norm
    have h : ContDiffOn ℝ 1 H.h D := by
      rw [show (1:ℕ∞ω) = 0+1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen ho,contDiffOn_zero]
      refine ⟨fun p hp => (H.derivative p hp).differentiableAt.differentiableWithinAt,by simp,?_⟩
      have hc : ContinuousOn (fun p => H.L.comp (F.A p)) D := fun p hp =>
        (continuousAt_const.clm_comp (F.smooth p (hK p hp)).continuousAt).continuousWithinAt
      exact hc.congr fun p hp => (H.derivative p hp).fderiv
    exact fun _ hp => h.contDiffAt (ho.mem_nhds hp)
  have hpos := H.positive
  refine ⟨⟨F,cutoff H.R φ, cutoff_smooth (fun p hp => hφ p (hK p hp)),H.L,H.n,
    H.normalized,cutoff H.R H.h,hH.continuous,2*H.R+2,by positivity,
    fun p hp => (H.contains p hp).trans (by linarith),?_,?_⟩⟩
  · intro p hp
    change frame g _ p = frame g φ p
    simp only [frame,row,num,cs,sn,Pi.neg_apply,cutoff_eq H.positive φ hp]
  · intro p hp
    apply (H.derivative p (by linarith)).congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt (lt_mem_nhds hp)] with q hq
    exact cutoff_eq H.positive H.h hq

namespace Extension

variable (E : Extension g K)

def V (v : Plane) (p : Plane) : Plane := (frame g E.φ p).inverse v

lemma invertible (hg : riemannian g) (p : Plane) : (frame g E.φ p).IsInvertible := by
  have hi : Function.Injective ((frame g E.φ p : Plane →ₗ[ℝ] Plane)) := by
    intro v w h
    by_contra hne
    have hpos := hg.2.2 p (v-w) (sub_ne_zero.mpr hne)
    change frame g E.φ p v = frame g E.φ p w at h
    rw [isometry hg E.φ,map_sub,h,sub_self] at hpos
    simp at hpos
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi)), rfl⟩

lemma smooth_V (hg : riemannian g) (v : Plane) : ContDiff ℝ 1 (E.V v) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  exact ((E.invertible hg p).contDiffAt_map_inverse.comp p
    (smooth_frame hg E.smooth.contDiffAt)).clm_apply contDiffAt_const

lemma apply_V (hg : riemannian g) (p v : Plane) : frame g E.φ p (E.V v p) = v :=
  (E.invertible hg p).self_apply_inverse v

lemma norm_V (hg : riemannian g) (p v : Plane) :
    form g p (E.V v p) (E.V v p) = v 0 * v 0 + v 1 * v 1 := by
  rw [isometry hg E.φ,E.apply_V hg]

lemma nonzero_V (hg : riemannian g) {v : Plane} (hv : v ≠ 0) (p : Plane) :
    E.V v p ≠ 0 := by
  intro he
  apply hv
  exact (E.apply_V hg p v).symm.trans (by rw [he,map_zero])

lemma height_derivative (hg : riemannian g) {c : Curve} {v : Plane} {t : ℝ}
    (hc : HasDerivAt c (E.V v (c t)) t) (ht : E.R < ‖c t‖) :
    HasDerivAt (E.h ∘ c) (E.L v) t := by
  have hd := (E.derivative _ ht).comp_hasDerivAt t hc
  rw [ContinuousLinearMap.comp_apply,← E.agrees _ ht,E.apply_V hg] at hd
  exact hd

end Extension
end AlmostFlat.Infinity
end

/-! A nonsingular C¹ vector field on the plane cannot have an integral
curve recurrent in a compact set. The trajectory must exist on all real
times for this argument. A lifted angle of the field replaces any appeal
to the Jordan curve theorem. -/
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology unitInterval
namespace AlmostFlat.Infinity
open AFModel AlmostFlat.Ends AlmostFlat.Rotation

variable {X : Plane → Plane} {c d : Curve}

def Integral (X : Plane → Plane) (c : Curve) : Prop := ∀ t : ℝ, HasDerivAt c (X (c t)) t

lemma Integral.cont (hc : Integral X c) : Continuous c :=
  continuous_iff_continuousAt.mpr fun t => (hc t).continuousAt

lemma Integral.deriv_eq (hc : Integral X c) (t : ℝ) : deriv c t = X (c t) := (hc t).deriv

lemma Integral.smooth (hc : Integral X c) (hX : ContDiff ℝ 1 X) : ContDiff ℝ 2 c := by
  have hd : Differentiable ℝ c := fun t => (hc t).differentiableAt
  have he : deriv c = X ∘ c := funext hc.deriv_eq
  have h₁ : ContDiff ℝ 1 c := by
    rw [show (1:ℕ∞ω) = 0+1 by simp,contDiff_succ_iff_deriv,he,contDiff_zero]
    exact ⟨hd,by simp,hX.continuous.comp hc.cont⟩
  rw [show (2:ℕ∞ω) = 1+1 by norm_num,contDiff_succ_iff_deriv,he]
  exact ⟨hd,by simp,hX.comp h₁⟩

lemma Integral.unique (hc : Integral X c) (hX : ContDiff ℝ 1 X) (hd : Integral X d)
    {t : ℝ} (he : c t = d t) : c = d := by
  have ho : IsOpen {s | c s = d s} := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    change c s = d s at hs
    obtain ⟨L,D,hD,hL⟩ := hX.locallyLipschitz (c s)
    have hD' : D ∈ 𝓝 (d s) := hs ▸ hD
    exact ODE_solution_unique_of_eventually (v := fun _ => X) (s := fun _ => D)
      (Eventually.of_forall fun _ => hL)
      ((Eventually.of_forall hc).and (hc.cont.continuousAt hD))
      ((Eventually.of_forall hd).and (hd.cont.continuousAt hD')) hs
  have hcl : IsClopen {s | c s = d s} := ⟨isClosed_eq hc.cont hd.cont,ho⟩
  have hall := hcl.eq_univ ⟨t,he⟩
  exact funext fun s => show s ∈ {s | c s = d s} by rw [hall]; trivial

lemma Integral.shift (hc : Integral X c) (s : ℝ) : Integral X (fun t => c (t+s)) := by
  intro t
  simpa [Function.comp_def] using (hc (t+s)).scomp t ((hasDerivAt_id' t).add_const s)

lemma Integral.period (hc : Integral X c) (hX : ContDiff ℝ 1 X) {s t : ℝ}
    (he : c s = c t) (u : ℝ) : c (u+(t-s)) = c u := by
  have hi : c (s+(t-s)) = c s := by rw [show s+(t-s)=t by ring,he]
  exact congrFun ((hc.shift (t-s)).unique hX hc (t := s) hi) u

lemma field_lift (hX : Continuous X) (hn : ∀ p, X p ≠ 0) :
    ∃ θ : Plane → ℝ, Continuous θ ∧
      ∀ p, Complex.exp (↑(θ p)*Complex.I) = unitDir (X p) := by
  let M := fun z : I × Plane => X (z.1.val • z.2)
  have hm : Continuous M := hX.comp ((continuous_subtype_val.comp continuous_fst).smul continuous_snd)
  have hne (z : I × Plane) : M z ≠ 0 := hn _
  let H : ContinuousMap (I × Plane) {z : ℂ // z ≠ 0} :=
    ⟨fun z => ⟨unitDir (M z),dir_ne (hne z)⟩, Continuous.subtype_mk
      (continuous_iff_continuousAt.mpr fun z => (dir_cont (hne z)).comp hm.continuousAt) _⟩
  let L : ContinuousMap Plane ℂ := ⟨fun _ => Complex.log (unitDir (X 0)),continuous_const⟩
  have e (p : Plane) : H (0,p) = expCov (L p) := by
    apply Subtype.ext
    change unitDir (X ((0:ℝ) • p)) = Complex.exp (Complex.log (unitDir (X 0)))
    rw [zero_smul,Complex.exp_log (dir_ne (hn _))]
  let F := exp_cover.liftHomotopy H L e
  have hF (p : Plane) : Complex.exp (F (1,p)) = unitDir (X p) := by
    have he := congrArg Subtype.val (congrFun (exp_cover.liftHomotopy_lifts H L e) (1,p))
    change Complex.exp (F (1,p)) = unitDir (X ((1:ℝ) • p)) at he
    rwa [one_smul] at he
  refine ⟨fun p => (F (1,p)).im,by fun_prop,fun p => ?_⟩
  have hz : (F (1,p)).re = 0 := by
    apply Real.exp_injective
    rw [← Complex.norm_exp,hF,dir_norm (hn _),Real.exp_zero]
  have ha := Complex.re_add_im (F (1,p))
  rw [hz,Complex.ofReal_zero,zero_add] at ha
  rw [ha,hF]

lemma Integral.injective (hc : Integral X c) (hX : ContDiff ℝ 1 X) (hn : ∀ p, X p ≠ 0) :
    Function.Injective c := by
  obtain ⟨θ,hθ,he⟩ := field_lift hX.continuous hn
  have hd (t : ℝ) : deriv c t ≠ 0 := by rw [hc.deriv_eq]; exact hn _
  have h0 {s t : ℝ} (h : c s = c t) : c (t-s) = c 0 := by
    simpa using hc.period hX h 0
  intro s t h
  by_contra hne
  have hret : ∃ u, 0 < u ∧ c u = c 0 := by
    rcases lt_or_gt_of_ne hne with e|e
    · exact ⟨_,sub_pos.mpr e,h0 h⟩
    · exact ⟨_,sub_pos.mpr e,h0 h.symm⟩
  obtain ⟨T,hT,hr,hmin⟩ := least_return (hc.smooth hX) (hd 0) hret
  apply no_simple_period (hc.smooth hX) hd (θ ∘ c) (hθ.comp hc.cont)
    (fun _ _ e => congrArg θ e) (fun x => by rw [hc.deriv_eq];exact he _) (d := T/2) (by positivity)
  · intro u
    convert hc.period hX hr.symm u using 2
    ring
  · intro r v hv hv' e
    have := hmin _ (show 0 < r+v-r by linarith) (h0 e.symm)
    linarith

lemma Integral.once (hc : Integral X c) (hX : ContDiff ℝ 1 X) (hn : ∀ p, X p ≠ 0) :
    Once c ∅ X := by
  obtain ⟨Θ,hΘ,ht⟩ := field_lift hX.continuous hn
  have hd (t : ℝ) : deriv c t ≠ 0 := by rw [hc.deriv_eq]; exact hn _
  obtain ⟨A,hA,diag,chord⟩ := secant_angle (hc.smooth hX) hd
    (hc.injective hX hn) (Θ ∘ c) (hΘ.comp hc.cont) (fun t => by rw [hc.deriv_eq];exact ht _)
  intro p _ i hi
  have hD (x : Plane) : axisVec (Θ x) = ‖Z (X x)‖⁻¹ • X x := by
    rw [axisVec,ht]; exact vec_dir _
  have hi' : axisVec (Θ p) i ≠ 0 := by
    rw [hD p, Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (Z_ne (hn p)))) hi
  have hfi : Continuous (fun r => axisVec r i) := (continuous_apply i).comp cont_axisVec
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp (hfi.continuousAt (x := Θ p) (isOpen_ne.mem_nhds hi'))
  have hx : ContinuousAt Θ p := hΘ.continuousAt
  obtain ⟨ε,hε,hε'⟩ := Metric.continuousAt_iff.mp hx δ hδ
  have hs (t : ℝ) (h : c t ∈ ball p ε) : A (t,t) ∈ Ioo (Θ p - δ) (Θ p + δ) := by
    rw [diag,Function.comp_apply]
    have e := hε' (Metric.mem_ball.mp h)
    rw [Real.dist_eq, abs_lt] at e
    exact ⟨by linarith,by linarith⟩
  have hf (z : ℝ) (hz : z ∈ Ioo (Θ p - δ) (Θ p + δ)) : axisVec z i ≠ 0 := by
    apply hδ'
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hz.1,hz.2]
  let S := {t : ℝ | c t ∈ Metric.ball p ε ∧ c t i = p i}
  have no (s t : ℝ) (es : s ∈ S) (et : t ∈ S) (hlt : s < t) : False := by
    refine no_second_hit (hc.smooth hX) (convex_ball p ε) hA chord hs hf hlt es.1 et.1
      (et.2.trans es.2.symm) ?_
    have hh := hf _ (hs s es.1)
    rw [diag,Function.comp_apply,hD _,← hc.deriv_eq,Pi.smul_apply] at hh
    intro ez
    exact hh (by rw [ez,smul_zero])
  refine ⟨ε,hε,fun s es t et => ?_⟩
  exact le_antisymm (le_of_not_gt (no t s et es)) (le_of_not_gt (no s t es et))


lemma Integral.visit (hc : Integral X c) (hX : ContDiff ℝ 1 X) (hn : ∀ p, X p ≠ 0)
    (p : Plane) :
    ∃ b T : ℝ, 0 < b ∧ ∀ s : ℝ, T ≤ |s| → c s ∉ Metric.ball p b := by
  obtain ⟨i,hi⟩ : ∃ i, X p i ≠ 0 := by
    by_contra! he
    exact hn p (funext he)
  obtain ⟨ε,hε,hu⟩ := hc.once hX hn p (notMem_empty _) i hi
  obtain ⟨M,b,hb,hcross⟩ := crosses_near (fun t => (hc t).differentiableAt)
    (K := ∅) (fun _ => notMem_empty _) hX.continuous.continuousOn (fun t => (hc.deriv_eq t).symm)
    (p := p) (notMem_empty _) i hi hε
  by_cases h : ∃ t : ℝ, c t ∈ Metric.ball p ε ∧ c t i = p i
  · obtain ⟨t,hit⟩ := h
    refine ⟨b,|t|+M+1,hb,?_⟩
    intro s hs hnear
    obtain ⟨r,hr,hr'⟩ := hcross s hnear
    have e : r = t := hu hr' hit
    subst r
    have hle := abs_sub t (t-s)
    rw [sub_sub_cancel] at hle
    linarith
  · refine ⟨b,0,hb,?_⟩
    intro s _ hnear
    obtain ⟨r,_,hr⟩ := hcross s hnear
    exact h ⟨r,hr⟩


theorem Integral.escape (hc : Integral X c) (hX : ContDiff ℝ 1 X) (hn : ∀ p, X p ≠ 0)
    {S : Set Plane} (hs : IsCompact S) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ |t| → c t ∉ S := by
  apply hs.induction_on (p := fun D => ∃ T : ℝ, ∀ t : ℝ, T ≤ |t| → c t ∉ D)
  · exact ⟨0,fun _ _ => notMem_empty _⟩
  · rintro A B hab ⟨T,hT⟩
    exact ⟨T,fun t ht he => hT t ht (hab he)⟩
  · rintro A B ⟨X,hX⟩ ⟨Y,hY⟩
    refine ⟨max X Y,fun t ht => ?_⟩
    exact fun he => he.elim (hX t (max_le_iff.mp ht).1) (hY t (max_le_iff.mp ht).2)
  · intro p _
    obtain ⟨b,T,hb,hT⟩ := hc.visit hX hn p
    exact ⟨Metric.ball p b,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hb),T,hT⟩


/-- The continuous global flow property, separate from the planar argument. -/
def HasFlow (X : Plane → Plane) : Prop :=
  ∃ Φ : Plane → ℝ → Plane, Continuous (Function.uncurry Φ) ∧
    (∀ p, Φ p 0 = p) ∧ ∀ p t, HasDerivAt (Φ p) (X (Φ p t)) t

def FlowExistence (g : MetricField) : Prop :=
  ∀ {K : Set Plane} (E : Extension g K) (v : Plane), HasFlow (E.V v)

structure Flow (X : Plane → Plane) where
  Φ : Plane → ℝ → Plane
  continuous : Continuous (Function.uncurry Φ)
  origin : ∀ p, Φ p 0 = p
  integral : ∀ p, Integral X (Φ p)

lemma Flow.add (F : Flow X) (hX : ContDiff ℝ 1 X) (p : Plane) (t s : ℝ) :
    F.Φ (F.Φ p s) t = F.Φ p (t+s) := by
  have he : F.Φ (F.Φ p s) 0 = F.Φ p (0+s) := by rw [F.origin,zero_add]
  exact congrFun ((F.integral _).unique hX ((F.integral p).shift s) (t := 0) he) t

end AlmostFlat.Infinity
end

/-!
High and low level sets of the exterior height are connected, even when
the coframe has nonzero translational period. The key map is retraction
along the global extension of a vector field lifting a height increment.
-/
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace AlmostFlat.Infinity
open AFModel AlmostFlat.Ends AlmostFlat.Rotation

lemma affine_on {f : ℝ → ℝ} {a b m : ℝ} (hf : Continuous f) (hab : a ≤ b)
    (hd : ∀ s ∈ Ioo a b, HasDerivAt f m s) : f b - f a = m*(b-a) := by
  rcases hab.eq_or_lt with e|h
  · rw [e,sub_self,sub_self,mul_zero]
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope f (fun _ => m) h hf.continuousOn hd
  exact (div_eq_iff (sub_ne_zero.mpr h.ne')).mp he.symm

lemma high_rise {f : ℝ → ℝ} {B s t : ℝ} (hf : Continuous f)
    (hd : ∀ x : ℝ, B < f x → HasDerivAt f 1 x)
    (hs : B < f s) (hst : s ≤ t) : f t - f s = t-s := by
  have he (u : ℝ) (hu : s ≤ u) (hh : ∀ x ∈ Ioo s u, B < f x) :
      f u - f s = u-s := by
    simpa using affine_on hf hu (fun x hx => hd x (hh x hx))
  apply he t hst
  intro x hx
  by_contra! hb
  have hcomp := (isCompact_Icc (a := s) (b := t)).inter_right
    (isClosed_le hf (continuous_const (y := B)))
  obtain ⟨u,hu,hmin⟩ := hcomp.exists_isMinOn
    ⟨x,⟨hx.1.le,hx.2.le⟩,hb⟩ continuous_id.continuousOn
  have hhi : ∀ x ∈ Ioo s u, B < f x := by
    intro y hy
    by_contra! h
    exact hy.2.not_ge (hmin ⟨⟨hy.1.le,hy.2.le.trans hu.1.2⟩,h⟩)
  have hle : f u ≤ B := hu.2
  linarith [he u hu.1.1 hhi,hu.1.1]

lemma high_pair {f : ℝ → ℝ} {B s t : ℝ} (hf : Continuous f)
    (hd : ∀ x : ℝ, B < f x → HasDerivAt f 1 x)
    (hs : B < f s) (ht : B < f t) : f t - f s = t-s := by
  rcases le_total s t with h|h
  · exact high_rise hf hd hs h
  · linarith [high_rise hf hd ht h]

variable {g : MetricField} {K : Set Plane} {E : Extension g K}

lemma Extension.high (E : Extension g K) :
    ∃ B : ℝ, 0 < B ∧ ∀ p : Plane, ‖p‖ ≤ E.R → |E.h p| ≤ B := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall 0 E.R).bddAbove_image E.continuous.abs.continuousOn
  refine ⟨|M|+1,by positivity,fun p hp => ?_⟩
  have hm : |E.h p| ≤ M := hM (mem_image_of_mem _ (Metric.mem_closedBall.mpr
    (by rw [dist_zero_right];exact hp)))
  linarith [le_abs_self M]

lemma Extension.flow (E : Extension g K) (_hg : riemannian g) (hfl : FlowExistence g)
    (v : Plane) : Nonempty (Flow (E.V v)) := by
  obtain ⟨Φ,hΦ,h₀,h⟩ := hfl E v
  exact ⟨⟨Φ,hΦ,h₀,h⟩⟩

lemma Extension.normal_ne (E : Extension g K) : E.n ≠ 0 := by
  intro e
  have h := E.normalized
  rw [e,map_zero] at h
  exact zero_ne_one h

lemma reaches (hg : riemannian g) {c : Curve} (hc : Integral (E.V E.n) c) (m : ℝ) :
    ∃ t, E.h (c t) = m := by
  obtain ⟨T,hT⟩ := hc.escape (E.smooth_V hg E.n) (E.nonzero_V hg E.normal_ne)
    (isCompact_closedBall 0 E.R)
  have hd (x : ℝ) (hx : T ≤ |x|) : HasDerivAt (E.h ∘ c) 1 x := by
    have ho : E.R < ‖c x‖ := by
      by_contra! h
      exact hT x hx (by rw [Metric.mem_closedBall,dist_zero_right];exact h)
    simpa only [E.normalized] using E.height_derivative hg (hc x) ho
  have hf := E.continuous.comp hc.cont
  have hp (s : ℝ) (hs : T ≤ s) : E.h (c s) - E.h (c T) = s - T := by
    simpa only [Function.comp_apply,one_mul] using affine_on hf hs
      (fun x hx => hd x (hx.1.le.trans (le_abs_self _)))
  have hn (s : ℝ) (hs : s ≤ -T) : E.h (c (-T)) - E.h (c s) = -T-s := by
    simpa only [Function.comp_apply,one_mul] using affine_on hf hs
      (fun x hx => hd x (le_trans (by linarith [hx.2] : T ≤ -x) (neg_le_abs _)))
  obtain ⟨s,hs⟩ := exists_lt (min (-T) (m - E.h (c (-T))-T))
  obtain ⟨t,ht⟩ := exists_gt (max T (m - E.h (c T)+T))
  obtain ⟨u,_,hu⟩ := isPreconnected_univ.intermediate_value (mem_univ s) (mem_univ t)
    hf.continuousOn (show m ∈ Icc (E.h (c s)) (E.h (c t)) from
      ⟨by linarith [hn s (lt_min_iff.mp hs).1.le,(lt_min_iff.mp hs).2],
       by linarith [hp t (max_lt_iff.mp ht).1.le,(max_lt_iff.mp ht).2]⟩)
  exact ⟨u,hu⟩

/-- Time to the high reference line. -/
structure Section (E : Extension g K) (F : Flow (E.V E.n)) where
  B : ℝ
  positive : 0 < B
  high : ∀ p : Plane, ‖p‖ ≤ E.R → |E.h p| ≤ B
  m : ℝ
  above : B < m
  time : Plane → ℝ
  reaches : ∀ p, E.h (F.Φ p (time p)) = m

variable {F : Flow (E.V E.n)}

lemma section_exists (hg : riemannian g) (F : Flow (E.V E.n)) : Nonempty (Section E F) := by
  obtain ⟨B,hB,hb⟩ := E.high
  choose t ht using fun p => reaches hg (F.integral p) (B+1)
  exact ⟨⟨B,hB,hb,B+1,by linarith,t,ht⟩⟩

namespace Section

variable (S : Section E F)

lemma high_out {p : Plane} (h : S.B < E.h p) : E.R < ‖p‖ :=
  lt_of_not_ge fun hle => h.not_ge ((le_abs_self _).trans (S.high p hle))

lemma rising (hg : riemannian g) (p : Plane) (t : ℝ) (ht : S.B < E.h (F.Φ p t)) :
    HasDerivAt (E.h ∘ F.Φ p) 1 t := by
  simpa only [E.normalized] using E.height_derivative hg (F.integral p t) (S.high_out ht)

lemma time_formula (hg : riemannian g) {p : Plane} {t : ℝ} (ht : S.B < E.h (F.Φ p t)) :
    S.time p = t + S.m - E.h (F.Φ p t) := by
  have h := high_pair (E.continuous.comp (F.integral p).cont) (S.rising hg p)
    (s := t) (t := S.time p) ht (by
      rw [Function.comp_apply,S.reaches]; exact S.above)
  rw [Function.comp_apply,Function.comp_apply,S.reaches] at h
  linarith

lemma time_eq (hg : riemannian g) {p : Plane} {t : ℝ} (ht : E.h (F.Φ p t) = S.m) :
    S.time p = t := by
  rw [S.time_formula hg (p := p) (t := t) (by rw [ht];exact S.above),ht]
  ring

lemma time_cont (hg : riemannian g) : Continuous S.time := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let t := S.time p
  have h : Continuous (fun q => E.h (F.Φ q t)) :=
    E.continuous.comp (F.continuous.comp (continuous_id.prodMk continuous_const))
  have hp : S.B < E.h (F.Φ p t) := by rw [show t = S.time p from rfl,S.reaches];exact S.above
  apply (continuous_const.sub h).continuousAt.congr_of_eventuallyEq
    (f := fun q => t + S.m - E.h (F.Φ q t))
  filter_upwards [h.continuousAt (lt_mem_nhds hp)] with q hq
  exact S.time_formula hg (t := t) hq

def project (p : Plane) := F.Φ p (S.time p)

lemma proj_cont (hg : riemannian g) : Continuous S.project :=
  F.continuous.comp (continuous_id.prodMk (S.time_cont hg))

lemma fixation (hg : riemannian g) {p : Plane} (hp : E.h p = S.m) : S.project p = p := by
  have ht := S.time_eq hg (t := 0) (p := p) (by rw [F.origin,hp])
  rw [project,ht,F.origin]

lemma connected (hg : riemannian g) : IsConnected {p | E.h p = S.m} := by
  have he : range S.project = {p | E.h p = S.m} := by
    rw [Set.range_eq_iff]
    exact ⟨S.reaches,fun p hp => ⟨p,S.fixation hg hp⟩⟩
  rw [← he]
  exact isConnected_range (S.proj_cont hg)

end Section
end AlmostFlat.Infinity
end

noncomputable section
namespace AlmostFlat.Infinity
open AFModel Set Filter Metric
variable {g : MetricField} {K : Set Plane} {E : Extension g K}

def Extension.reverse (E : Extension g K) : Extension g K where
  F := E.F
  φ := E.φ
  smooth := E.smooth
  L := -E.L
  n := -E.n
  normalized := by simp [E.normalized]
  h := fun p => -E.h p
  continuous := E.continuous.neg
  R := E.R
  positive := E.positive
  contains := E.contains
  agrees := E.agrees
  derivative := fun p hp => (E.derivative p hp).neg

def backwards (F : Flow (E.V E.n)) : Flow (E.reverse.V E.reverse.n) where
  Φ := fun p t => F.Φ p (-t)
  continuous := F.continuous.comp (continuous_fst.prodMk continuous_snd.neg)
  origin := by simp [F.origin]
  integral := by
    intro p t
    have hd := (F.integral p (-t)).scomp t (show HasDerivAt (fun x : ℝ => -x) (-1) t from (hasDerivAt_id' t).neg)
    simpa [Function.comp_def, Extension.reverse, Extension.V] using hd

/-- A quantity that is invariant along the vertical flow is uniformly
bounded once its derivative vanishes along the ends of a transversal. -/
lemma bound_by_section {X Y : Plane → Plane} {u v : Plane → ℝ} {H J : Curve}
    (hX : Continuous X) (hY : Continuous Y) (hH : Differentiable ℝ H)
    (hJ : Continuous J) (hu : Continuous u)
    (ru : ∀ p, u (J (v p)) = u p) (lu : ∀ t, u (H t) = t)
    (eq : ∀ p, X p - Y p = X (H (u p)) - Y (H (u p)))
    {M N : ℝ} {A : Plane → Plane →L[ℝ] Plane}
    (hx : ∀ p, M < |u p| → HasFDerivAt X (A p) p)
    (hy : ∀ p, N < |v p| → HasFDerivAt Y (A p) p) :
    ∃ B : ℝ, ∀ p, ‖X p - Y p‖ ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := -N) (b := N)).exists_bound_of_continuousOn
    (hu.comp hJ).continuousOn
  let T := max |M| |B| + 1
  have ht : 0 < T := by unfold T; positivity
  let f := fun t => X (H t) - Y (H t)
  have hd (t : ℝ) (h : T ≤ |t|) : HasDerivAt f 0 t := by
    have hm : M < |u (H t)| := by
      rw [lu]
      unfold T at h
      linarith [le_max_left |M| |B|,le_abs_self M]
    have hn : N < |v (H t)| := by
      by_contra! h'
      have hh := hB _ (show v (H t) ∈ Icc (-N) N from abs_le.mp h')
      rw [Function.comp_apply,ru,lu,Real.norm_eq_abs] at hh
      unfold T at h
      linarith [le_max_right |M| |B|,le_abs_self B]
    have hd' := ((hx _ hm).comp_hasDerivAt t (hH t).hasDerivAt).sub
      ((hy _ hn).comp_hasDerivAt t (hH t).hasDerivAt)
    rw [sub_self] at hd'
    exact hd'
  have same {a b : ℝ} (h : ∀ z ∈ uIcc a b, T ≤ |z|) : f a = f b := by
    have h' := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hd z (h z hz)).differentiableAt) (C := 0)
      (fun z hz => by simp [(hd z (h z hz)).deriv]) (convex_uIcc a b) right_mem_uIcc left_mem_uIcc
    simpa [sub_eq_zero] using h'
  have cf : Continuous f := (hX.comp hH.continuous).sub (hY.comp hH.continuous)
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn cf.continuousOn
  refine ⟨L,fun p => ?_⟩
  rw [eq]
  change ‖f (u p)‖ ≤ L
  by_cases hp : u p < -T
  · rw [same (a := u p) (b := -T) (by
      rw [uIcc_of_le hp.le]
      exact fun z hz => (show T ≤ -z by linarith [hz.2]).trans (neg_le_abs z))]
    exact hL _ (left_mem_Icc.mpr (by linarith))
  by_cases hq : T < u p
  · rw [same (a := u p) (b := T) (by
      rw [uIcc_of_ge hq.le]
      exact fun z hz => hz.1.trans (le_abs_self z))]
    exact hL _ (right_mem_Icc.mpr (by linarith))
  exact hL _ ⟨le_of_not_gt hp,le_of_not_gt hq⟩

end AlmostFlat.Infinity
end

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace AlmostFlat.Infinity
open AFModel AlmostFlat.Ends AlmostFlat.Rotation
variable {g : MetricField} {K : Set Plane} {E : Extension g K} {F : Flow (E.V E.n)}

/-- A horizontal parametrization of the high level. The inverse x
extends to the plane by keeping it constant on vertical orbits. -/
structure Chart (S : Section E F) (u : Plane) where
  H : Curve
  integral : Integral (E.V u) H
  on_section : ∀ t, E.h (H t) = S.m
  x : Plane → ℝ
  continuous : Continuous x
  left : ∀ t, x (H t) = t
  right : ∀ p, H (x p) = S.project p
end AlmostFlat.Infinity
end

/-! Global coordinates recovered by flowing back from an upper level. -/
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace AlmostFlat.Infinity
open AFModel AlmostFlat.Ends AlmostFlat.Rotation

variable {g : MetricField} {K : Set Plane} {E : Extension g K} {F : Flow (E.V E.n)}
  {S : Section E F} {u : Plane}

namespace Chart
variable (C : Chart S u)

def D (p : Plane) := C.x p • u + (S.m - S.time p) • E.n

def back (x y : ℝ) := F.Φ (C.H x) (y-S.m)

lemma cont (hg : riemannian g) : Continuous C.D :=
  (C.continuous.smul continuous_const).add ((continuous_const.sub
    (S.time_cont hg)).smul continuous_const)

lemma continuous_back : Continuous (Function.uncurry C.back) :=
  F.continuous.comp (((C.integral.cont).comp continuous_fst).prodMk
    (continuous_snd.sub continuous_const))

lemma back_left (hg : riemannian g) (p : Plane) : C.back (C.x p) (S.m - S.time p) = p := by
  rw [back,C.right,Section.project,F.add (E.smooth_V hg E.n),
    show S.m-S.time p-S.m+S.time p = 0 by ring,F.origin]

lemma time_back (hg : riemannian g) (x y : ℝ) : S.time (C.back x y) = S.m - y := by
  apply S.time_eq hg
  rw [back,F.add (E.smooth_V hg E.n),show S.m-y+(y-S.m) = 0 by ring,F.origin,C.on_section]

lemma x_back (hg : riemannian g) (x y : ℝ) : C.x (C.back x y) = x := by
  have h := C.right (C.back x y)
  rw [Section.project,C.time_back hg,back,F.add (E.smooth_V hg E.n),
    show S.m-y+(y-S.m) = 0 by ring,F.origin] at h
  simpa only [C.left,back] using congrArg C.x h

lemma D_back (hg : riemannian g) (x y : ℝ) : C.D (C.back x y) = x • u + y • E.n := by
  rw [D,C.x_back hg,C.time_back hg,sub_sub_cancel]

lemma x_flow (hg : riemannian g) (p : Plane) (t : ℝ) : C.x (F.Φ p t) = C.x p := by
  have h : S.time (F.Φ p t) = S.time p - t := by
    apply S.time_eq hg
    rw [F.add (E.smooth_V hg E.n),sub_add_cancel,S.reaches]
  have e := C.right (F.Φ p t)
  rw [Section.project,h,F.add (E.smooth_V hg E.n),sub_add_cancel,← Section.project,← C.right] at e
  simpa only [C.left] using congrArg C.x e

lemma D_flow (hg : riemannian g) (p : Plane) (t : ℝ) :
    C.D (F.Φ p t) = C.D p + t • E.n := by
  have h : S.time (F.Φ p t) = S.time p - t := by
    apply S.time_eq hg
    rw [F.add (E.smooth_V hg E.n),sub_add_cancel,S.reaches]
  rw [D,D,C.x_flow hg,h,show S.m-(S.time p-t) = S.m-S.time p+t by ring,
    add_smul,add_assoc]

lemma injective (hg : riemannian g) (hu : u ≠ 0) (hu' : E.L u = 0) :
    Function.Injective C.D := by
  intro p q he
  have h := congrArg E.L he
  simp only [D,map_add,map_smul,hu',mul_zero,zero_add,E.normalized,smul_eq_mul,mul_one] at h
  simp only [D,h,add_left_inj] at he
  have hx := smul_left_injective ℝ hu he
  rw [← C.back_left hg p,← C.back_left hg q,hx,h]

end Chart
end AlmostFlat.Infinity
end

noncomputable section
namespace AlmostFlat.Infinity
open AFModel Set Filter Metric Topology
variable {g : MetricField} {K : Set Plane} {E : Extension g K} {F : Flow (E.V E.n)}
  {S : Section E F} {u : Plane} {T : Section E.reverse (backwards F)}

def Chart.Good (C : Chart S u) : Prop :=
  ∃ R : ℝ, ∀ p, S.B < E.h p ∨ R < |C.x p| → HasFDerivAt C.D (E.F.A p) p

lemma discrepancy (hg : riemannian g) (C : Chart S u) (G : Chart T u)
    (hc : C.Good) (hd : G.Good) : ∃ B : ℝ, ∀ p, ‖C.D p - G.D p‖ ≤ B := by
  obtain ⟨M,hM⟩ := hc
  obtain ⟨N,hN⟩ := hd
  refine bound_by_section (C.cont hg) (G.cont hg) (fun t => (C.integral t).differentiableAt)
    G.integral.cont C.continuous (v := G.x) ?_ C.left ?_
    (M := M) (N := N) (A := E.F.A) (fun p hp => hM p (.inr hp)) (fun p hp => hN p (.inr hp))
  · intro p
    rw [G.right,Section.project]
    exact C.x_flow hg p (-T.time p)
  · intro p
    rw [C.right,Section.project,C.D_flow hg]
    have he := G.D_flow hg p (-S.time p)
    change G.D (F.Φ p (- -S.time p)) = G.D p + (-S.time p) • (-E.n) at he
    rw [neg_neg,neg_smul,smul_neg,neg_neg] at he
    rw [he,add_sub_add_right_eq_sub]

lemma Section.above_height (S : Section E F) (hg : riemannian g) (p : Plane)
    (hh : S.m ≤ S.m - S.time p) : S.B < E.h p := by
  have he := high_rise (E.continuous.comp (F.integral p).cont) (S.rising hg p)
    (s := S.time p) (t := 0) (by rw [Function.comp_apply,S.reaches];exact S.above) (by linarith)
  rw [Function.comp_apply,Function.comp_apply,S.reaches,F.origin] at he
  linarith [S.above]

/-- In any half-space bounded below in the height coordinate, the upper
development is exact outside a sufficiently large ball. -/
lemma Chart.domain (C : Chart S u) (hg : hypotheses g K) (hu : E.L u = 0) (hc : C.Good) :
    ∀ B : ℝ, ∃ R : ℝ, ∀ p, R < ‖C.D p‖ → -B ≤ E.L (C.D p) →
    p ∉ K ∧ ContDiffAt ℝ 1 C.D p ∧ HasFDerivAt C.D (E.F.A p) p := by
  intro B
  obtain ⟨M,hM⟩ := hc
  obtain ⟨N,hN⟩ := hg.2.2.1.exists_bound_of_continuousOn (C.cont hg.1).continuousOn
  let U := {p : Plane | p ∉ K ∧ (S.B < E.h p ∨ M < |C.x p|)}
  have ho : IsOpen U := hg.2.2.1.isClosed.isOpen_compl.inter
    ((isOpen_lt continuous_const E.continuous).union (isOpen_lt continuous_const C.continuous.abs))
  have hs := E.F.smooth_chart (Y := C.D) ho (fun _ h => h.1) (fun p h => hM p h.2)
  refine ⟨max N (M*‖u‖ + (|B|+|S.m|)*‖E.n‖),fun p hp hb => ?_⟩
  have hn : p ∉ K := fun hk => (max_lt_iff.mp hp).1.not_ge (hN p hk)
  have h : p ∈ U := by
    refine ⟨hn,or_iff_not_imp_right.mpr fun hx => ?_⟩
    by_contra hh
    have hu' : |C.x p| ≤ M := le_of_not_gt hx
    have ht : S.m - S.time p < S.m := lt_of_not_ge (fun he => hh (S.above_height hg.1 p he))
    simp only [D,map_add,map_smul,hu,smul_eq_mul,mul_zero,zero_add,E.normalized,mul_one] at hb
    have ha : |S.m - S.time p| ≤ |B|+|S.m| := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self B,le_abs_self S.m,abs_nonneg B,abs_nonneg S.m]
    apply (max_lt_iff.mp hp).2.not_ge
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_right hu' (norm_nonneg _))
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  exact ⟨hn,hs.contDiffAt (ho.mem_nhds h),hM p h.2⟩

end AlmostFlat.Infinity
end

/-! Maximal lifts of paths through the local diffeomorphisms used for the
normal strip. The two real coordinate extensions make finite endpoints
available even when a lift has left the open strip. -/

noncomputable section
namespace AlmostFlat.Lifts
open AFModel Set Metric Filter Topology
open scoped NNReal
abbrev P := ℝ × ℝ

def Reg (F : P → Plane) (z : P) := ∃ L : P ≃L[ℝ] Plane, HasFDerivAt F (L : P →L[ℝ] Plane) z

variable {F : P → Plane} {c : Curve} {z : P} {S : Set P} {J I : Set ℝ} {b : ℝ}

lemma reg_of_lower (hF : ContDiff ℝ 2 F) {D : ℝ}
    (lo : ∀ v, ‖v‖ ≤ D * ‖fderiv ℝ F z v‖) : Reg F z := by
  let L := fderiv ℝ F z
  have hk : L.toLinearMap.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have le := lo v
    change L v = 0 at hv
    change ‖v‖ ≤ D * ‖L v‖ at le
    rw [hv,norm_zero,mul_zero] at le
    exact norm_le_zero_iff.mp le
  have hr : L.toLinearMap.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [P,Plane,Axis])).mp
    exact LinearMap.ker_eq_bot.mp hk
  exact ⟨ContinuousLinearEquiv.ofBijective L hk hr,
    (hF.differentiable (by norm_num) z).hasFDerivAt⟩

lemma local_inj (hF : ContDiff ℝ 2 F) (hz : Reg F z) :
    ∃ U ∈ 𝓝 z, Set.InjOn F U := by
  obtain ⟨L,hL⟩ := hz
  let e := hF.contDiffAt.toOpenPartialHomeomorph F hL (by norm_num)
  have h : z ∈ e.source := hF.contDiffAt.mem_toOpenPartialHomeomorph_source hL (by norm_num)
  exact ⟨e.source,e.open_source.mem_nhds h,e.injOn⟩

lemma lift_unique (hF : ContDiff ℝ 2 F) (hI : IsPreconnected I)
    {f g : ℝ → P} (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (hr : ∀ s ∈ I, Reg F (f s)) (he : ∀ s ∈ I, F (f s) = F (g s))
    (hb : b ∈ I) (h : f b = g b) : EqOn f g I := by
  intro t ht
  have hi : (f b = g b ↔ f t = g t) := by
    refine hI.induction₂ (fun x y => (f x = g x ↔ f y = g y)) ?_
      (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h₁ => h₁.symm) hb ht
    intro x hx
    by_cases h' : f x = g x
    · obtain ⟨U,hU,inj⟩ := local_inj hF (hr x hx)
      have hV : U ∈ 𝓝 (g x) := h' ▸ hU
      filter_upwards [self_mem_nhdsWithin, hf x hx hU, hg x hx hV] with y hy hy' hy''
      exact iff_of_true h' (inj hy' hy'' (he _ hy))
    · have he := ((hf x hx).sub (hg x hx)).eventually_ne (sub_ne_zero.mpr h')
      filter_upwards [he] with y hy
      exact iff_of_false h' (sub_ne_zero.mp hy)
  exact hi.mp h

structure Branch (F : P → Plane) (c : Curve) (S : Set P) (J I : Set ℝ) (f : ℝ → P) : Prop where
  op : IsOpen I
  intv : I.OrdConnected
  times : I ⊆ J
  inside : MapsTo f I S
  smooth : ∀ s ∈ I, ContDiffAt ℝ 2 f s
  project : ∀ s ∈ I, F (f s) = c s

variable {f g : ℝ → P} {U : Set ℝ}

lemma Branch.cont (h : Branch F c S J I f) : ContinuousOn f I :=
  fun s hs => (h.smooth s hs).continuousAt.continuousWithinAt

lemma Branch.agree (h : Branch F c S J I f) (k : Branch F c S J U g)
    (hF : ContDiff ℝ 2 F) (hr : ∀ x ∈ S, Reg F x) (hb : b ∈ I) (hb' : b ∈ U)
    (he : f b = g b) : EqOn f g (I ∩ U) :=
  lift_unique hF (h.intv.inter k.intv).isPreconnected (h.cont.mono inter_subset_left)
    (k.cont.mono inter_subset_right) (fun _ hy => hr _ (h.inside hy.1))
    (fun _ hy => (h.project _ hy.1).trans (k.project _ hy.2).symm) ⟨hb,hb'⟩ he

lemma Branch.glue (h : Branch F c S J I f) (k : Branch F c S J U g)
    (hF : ContDiff ℝ 2 F) (hr : ∀ x ∈ S, Reg F x) (hb : b ∈ I) (hb' : b ∈ U)
    (he : f b = g b) :
    ∃ w, Branch F c S J (I ∪ U) w ∧ EqOn w f I := by
  classical
  let w (x : ℝ) := if x ∈ I then f x else g x
  have hf : EqOn w f I := fun _ hx => if_pos hx
  have hg : EqOn w g U := by
    intro x hx
    unfold w
    split
    · exact h.agree k hF hr hb hb' he ⟨by assumption,hx⟩
    · rfl
  refine ⟨w,⟨h.op.union k.op,(IsPreconnected.union b hb hb' h.intv.isPreconnected
    k.intv.isPreconnected).ordConnected,union_subset h.times k.times,?_,?_,?_⟩,hf⟩
  · rintro x (hx|hx)
    · rw [hf hx]; exact h.inside hx
    · rw [hg hx]; exact k.inside hx
  · rintro x (hx|hx)
    · exact (h.smooth x hx).congr_of_eventuallyEq (hf.eventuallyEq_of_mem (h.op.mem_nhds hx))
    · exact (k.smooth x hx).congr_of_eventuallyEq (hg.eventuallyEq_of_mem (k.op.mem_nhds hx))
  · rintro x (hx|hx)
    · rw [hf hx,h.project x hx]
    · rw [hg hx,k.project x hx]

lemma start (hF : ContDiff ℝ 2 F) (hc : ContDiff ℝ 2 c) (hS : IsOpen S)
    (hJ : IsOpen J) (hb : b ∈ J) (hz : z ∈ S) (h : F z = c b) (hr : Reg F z) :
    ∃ I f, Branch F c S J I f ∧ b ∈ I ∧ f b = z := by
  obtain ⟨L,hL⟩ := hr
  let e := hF.contDiffAt.toOpenPartialHomeomorph F hL (by norm_num)
  have h₀ : z ∈ e.source := hF.contDiffAt.mem_toOpenPartialHomeomorph_source hL (by norm_num)
  have h₁ : c b ∈ e.target := by rw [← h]; exact e.map_source h₀
  let g : ℝ → P := e.symm ∘ c
  have hb' : g b = z := by unfold g; rw [Function.comp_apply,← h]; exact e.left_inv h₀
  have hdiff : ContDiffAt ℝ 2 e.symm (F z) := hF.contDiffAt.to_localInverse hL (by norm_num)
  rw [h] at hdiff
  have hg : ContDiffAt ℝ 2 g b := hdiff.comp b hc.contDiffAt
  have ev : ∀ᶠ t in 𝓝 b, t ∈ J ∧ g t ∈ S ∧ ContDiffAt ℝ 2 g t ∧ c t ∈ e.target := by
    have hu : S ∈ 𝓝 (g b) := hS.mem_nhds (hb'.symm ▸ hz)
    filter_upwards [hJ.mem_nhds hb, hg.continuousAt hu, hg.eventually (by norm_num),
      (hc.continuous.continuousAt (x := b)) (e.open_target.mem_nhds h₁)] with t ht ht' hs hx
    exact ⟨ht,ht',hs,hx⟩
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨ball b r,g,⟨isOpen_ball,(convex_ball b r).ordConnected,
    fun _ hx => (he hx).1,fun _ hx => (he hx).2.1,fun _ hx => (he hx).2.2.1,
    fun _ hx => e.right_inv (he hx).2.2.2⟩,mem_ball_self hr,hb'⟩

lemma largest (hF : ContDiff ℝ 2 F) (hc : ContDiff ℝ 2 c)
    (hS : IsOpen S) (hJ : IsOpen J) (hb : b ∈ J) (hz : z ∈ S) (h : F z = c b)
    (hr : ∀ w ∈ S, Reg F w) :
    ∃ I f, Branch F c S J I f ∧ b ∈ I ∧ f b = z ∧
      ∀ U g, Branch F c S J U g → b ∈ U → g b = z → U ⊆ I := by
  classical
  let D := {t | ∃ U g, Branch F c S J U g ∧ b ∈ U ∧ g b = z ∧ t ∈ U}
  obtain ⟨I₀,f₀,h₀,hm,he⟩ := start hF hc hS hJ hb hz h (hr z hz)
  have hb' : b ∈ D := ⟨I₀,f₀,h₀,hm,he,hm⟩
  have ex (t : ℝ) (ht : t ∈ D) : ∃ U g, Branch F c S J U g ∧ b ∈ U ∧ g b = z ∧ t ∈ U := ht
  choose! V g hg using ex
  let w t := g t t
  have sub {U : Set ℝ} {p : ℝ → P} (k : Branch F c S J U p) (hU : b ∈ U)
      (hp : p b = z) : U ⊆ D := fun _ hx => ⟨U,p,k,hU,hp,hx⟩
  have same {U : Set ℝ} {p : ℝ → P} (k : Branch F c S J U p) (hU : b ∈ U)
      (hp : p b = z) : EqOn w p U := by
    intro t ht
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hg t (sub k hU hp ht)
    exact h₁.agree k hF hr h₂ hU (h₃.trans hp.symm) ⟨h₄,ht⟩
  refine ⟨D,w,⟨?_,?_,?_,?_,?_,?_⟩,hb',(same h₀ hm he hm).trans he,fun _ _ => sub⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨U,p,k,hb₁,hb₂,hx⟩
    exact mem_of_superset (k.op.mem_nhds hx) (sub k hb₁ hb₂)
  · apply ordConnected_iff_uIcc_subset.mpr
    rintro x ⟨U,p,k,hb₁,hb₂,hx⟩ y ⟨V,q,l,hb₃,hb₄,hy⟩
    exact ((IsPreconnected.union b hb₁ hb₃ k.intv.isPreconnected l.intv.isPreconnected).ordConnected.uIcc_subset
      (Or.inl hx) (Or.inr hy)).trans (union_subset (sub k hb₁ hb₂) (sub l hb₃ hb₄))
  · rintro x ⟨U,p,k,_,_,hx⟩; exact k.times hx
  · rintro x ⟨U,p,k,hb₁,hb₂,hx⟩
    rw [same k hb₁ hb₂ hx]
    exact k.inside hx
  · rintro x ⟨U,p,k,hb₁,hb₂,hx⟩
    exact (k.smooth x hx).congr_of_eventuallyEq
      ((same k hb₁ hb₂).eventuallyEq_of_mem (k.op.mem_nhds hx))
  · rintro x ⟨U,p,k,hb₁,hb₂,hx⟩
    rw [same k hb₁ hb₂ hx,k.project _ hx]

/-- Extend the two lift coordinates continuously before adjoining endpoints.
The extension need not be a lift beyond the closure. -/
lemma extend {M : ℝ} (hM : 0 ≤ M) (h : Branch F c S J I f)
    (hb : ∀ t ∈ I, ‖deriv f t‖ ≤ M) :
    ∃ g, Continuous g ∧ EqOn g f I ∧ Branch F c S J I g ∧
      ∀ s t, dist (g s) (g t) ≤ M * dist s t := by
  let B : ℝ≥0 := ⟨M,hM⟩
  have hl : LipschitzOnWith B f I :=
    Convex.lipschitzOnWith_of_nnnorm_deriv_le
      (fun x hx => (h.smooth x hx).differentiableAt (by norm_num))
      (fun x hx => show ‖deriv f x‖ ≤ M from hb x hx) h.intv.convex
  have h₁ : LipschitzOnWith B (fun t => (f t).1) I :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
      (le_max_left _ _).trans (show max _ _ ≤ _ from hl.dist_le_mul x hx y hy)
  have h₂ : LipschitzOnWith B (fun t => (f t).2) I :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
      (le_max_right _ _).trans (show max _ _ ≤ _ from hl.dist_le_mul x hx y hy)
  obtain ⟨T,hT,eT⟩ := h₁.extend_real
  obtain ⟨R,hR,eR⟩ := h₂.extend_real
  let w t := (T t,R t)
  have he : EqOn w f I := fun x hx => Prod.ext (eT hx).symm (eR hx).symm
  refine ⟨w,hT.continuous.prodMk hR.continuous,he,⟨h.op,h.intv,h.times,?_,?_,?_⟩,?_⟩
  · intro t ht; rw [he ht]; exact h.inside ht
  · intro t ht
    exact (h.smooth t ht).congr_of_eventuallyEq (he.eventuallyEq_of_mem (h.op.mem_nhds ht))
  · intro t ht; rw [he ht,h.project _ ht]
  · intro s t
    exact max_le (hT.dist_le_mul s t) (hR.dist_le_mul s t)

theorem maximal {M : ℝ} (hM : 0 ≤ M)
    (hF : ContDiff ℝ 2 F) (hc : ContDiff ℝ 2 c)
    (hS : IsOpen S) (hJ : IsOpen J) (hb : b ∈ J) (hz : z ∈ S) (h : F z = c b)
    (hr : ∀ w ∈ S, Reg F w)
    (hspeed : ∀ I f, Branch F c S J I f → ∀ t ∈ I, ‖deriv f t‖ ≤ M) :
    ∃ I g, Branch F c S J I g ∧ b ∈ I ∧ g b = z ∧ Continuous g ∧
      (∀ s t, dist (g s) (g t) ≤ M * dist s t) ∧
      (∀ t ∈ closure I, F (g t) = c t) ∧
      ∀ t ∈ closure I, t ∈ J → g t ∈ S → t ∈ I := by
  obtain ⟨I,f,hf,hi,he,hm⟩ := largest hF hc hS hJ hb hz h hr
  obtain ⟨g,cg,hgf,hg,lip⟩ := extend hM hf (hspeed I f hf)
  have hg₀ := (hgf hi).trans he
  have eq : EqOn (F ∘ g) c (closure I) :=
    EqOn.closure (fun _ ht => hg.project _ ht) (hF.continuous.comp cg) hc.continuous
  refine ⟨I,g,hg,hi,hg₀,cg,lip,fun _ ht => eq ht,?_⟩
  intro t ht hj hs
  obtain ⟨U,p,hp,hu,ep⟩ := start hF hc hS hJ hj hs (eq ht) (hr _ hs)
  obtain ⟨V,hV,hv⟩ := local_inj hF (hr _ hs)
  have hv' : V ∈ 𝓝 (p t) := by rwa [ep]
  have hnear : ∀ᶠ x in 𝓝 t, x ∈ U ∧ g x ∈ V ∧ p x ∈ V := by
    filter_upwards [hp.op.mem_nhds hu, cg.continuousAt hV,
      (hp.smooth t hu).continuousAt hv'] with x hx h1 h2
    exact ⟨hx,h1,h2⟩
  obtain ⟨x,⟨hx,hgx,hpx⟩,hxi⟩ := mem_closure_iff_nhds.mp ht _ hnear
  obtain ⟨w,hw,hwg⟩ := hg.glue hp hF hr hxi hx
    (hv hgx hpx ((hg.project _ hxi).trans (hp.project _ hx).symm))
  exact hm _ w hw (Or.inl hi) ((hwg hi).trans hg₀) (Or.inr hu)

end AlmostFlat.Lifts
end

noncomputable section
namespace AlmostFlat.Lifts
open AFModel Set Metric Filter Topology Rotation

variable {F : P → Plane} {c : Curve} {K : Set Plane} {g : MetricField} {a δ D A : ℝ}
  {J I : Set ℝ} {S : Set P} {f : ℝ → P}

/-- Uniform bounds for the quadratic normal map, including its
covariant acceleration on coordinate lines. -/
structure Chart (g : MetricField) (c : Curve) (a : ℝ) (F : P → Plane) (δ D A : ℝ) : Prop where
  smooth : ContDiff ℝ 2 F
  base : ∀ t : ℝ, F (t,0) = c (a*t)
  width : 0 < δ
  pos : 0 < D
  err : 0 < A
  est : ∀ z : P, 0 ≤ z.1 → |z.2| ≤ δ → ∀ v : P, ‖fderiv ℝ F z v‖ ≤ D * ‖v‖ ∧
    ‖v‖ ≤ D * ‖fderiv ℝ F z v‖ ∧
    ‖fderiv ℝ (fderiv ℝ F) z v v + connection g (F z) (fderiv ℝ F z v) (fderiv ℝ F z v)‖ ≤
      A * (|z.2|^3 * |v.1|^2 + |z.2| * |v.1| * |v.2| + |v.2|^2)

def band (r : ℝ) := {p : P | 0 < p.1 ∧ |p.2| < r}
lemma op_band (r : ℝ) : IsOpen (band r) :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_snd.abs continuous_const)

lemma Chart.reg (h : Chart g c a F δ D A) (p : P) (ht : 0 ≤ p.1) (hr : |p.2| ≤ δ) :
    Reg F p := reg_of_lower h.smooth (D := D) (fun v => (h.est p ht hr v).2.1)

lemma Chart.inside (h : Chart g c a F δ D A) {r : ℝ} (hr : r ≤ δ) :
    ∀ z ∈ band r, Reg F z := fun z hz => h.reg z hz.1.le (hz.2.le.trans hr)

lemma Chart.radial (h : Chart g c a F δ D A) {t u : ℝ} (ht : 0 ≤ t) (hu : |u| ≤ δ) :
    ‖F (t,u) - c (a*t)‖ ≤ D * |u| := by
  let l (s : ℝ) : P := (t,s)
  have hd (s : ℝ) : HasDerivAt (F ∘ l) (fderiv ℝ F (t,s) (0,1)) s :=
    ((h.smooth.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s t).prodMk (hasDerivAt_id' s)))
  have he := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (hd s).differentiableAt) (C := D) (fun s hs => by
      have hb : |s| ≤ δ :=
        (convex_Icc (-δ) δ).ordConnected.uIcc_subset
          (show 0 ∈ Icc (-δ) δ from ⟨neg_nonpos.mpr h.width.le,h.width.le⟩) (abs_le.mp hu) hs
          |> abs_le.mpr
      rw [(hd s).deriv]
      simpa [Prod.norm_def] using (h.est (t,s) ht hb (0,1)).1)
    (convex_uIcc 0 u) left_mem_uIcc right_mem_uIcc
  simpa [l,h.base,Real.norm_eq_abs] using he

lemma der2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ → E} {x : ℝ} (h : ContDiffAt ℝ 2 p x) : ContDiffAt ℝ 1 (deriv p) x := by
  have h' : ContDiffAt ℝ 1 (fderiv ℝ p) x := h.fderiv_right (by norm_num)
  exact h'.clm_apply contDiffAt_const

lemma Branch.velocity (h : Branch F c S J I f) (hf : ContDiff ℝ 2 F)
    (t : ℝ) (ht : t ∈ I) : fderiv ℝ F (f t) (deriv f t) = deriv c t := by
  have hd := ((hf.differentiable (by norm_num) (f t)).hasFDerivAt.comp_hasDerivAt t
    ((h.smooth t ht).differentiableAt (by norm_num)).hasDerivAt)
  have e : F ∘ f =ᶠ[𝓝 t] c := (show EqOn (F ∘ f) c I from fun _ hs => h.project _ hs)
    |>.eventuallyEq_of_mem (h.op.mem_nhds ht)
  exact hd.deriv.symm.trans e.deriv_eq

lemma Branch.accel (h : Branch F c S J I f) (hf : ContDiff ℝ 2 F)
    (hc : completeGeodesic g K c) (t : ℝ) (ht : t ∈ I) :
    fderiv ℝ F (f t) (deriv (deriv f) t) =
    -(fderiv ℝ (fderiv ℝ F) (f t) (deriv f t) (deriv f t) +
      connection g (F (f t)) (fderiv ℝ F (f t) (deriv f t)) (fderiv ℝ F (f t) (deriv f t))) := by
  have hd := (h.smooth t ht).differentiableAt (by norm_num)
  have hd' := (der2 (h.smooth t ht)).differentiableAt (by norm_num)
  have reg : ContDiff ℝ 1 (fderiv ℝ F) := hf.fderiv_right (by norm_num)
  have hm := (((reg.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
    hd.hasDerivAt).clm_apply hd'.hasDerivAt)
  have eq : (fun y => fderiv ℝ F (f y) (deriv f y)) =ᶠ[𝓝 t] deriv c := by
    filter_upwards [h.op.mem_nhds ht] with y hy using h.velocity hf _ hy
  have he := hm.deriv.symm.trans eq.deriv_eq
  rw [h.project _ ht,h.velocity hf _ ht]
  have heq := (hc.2 t).2.2
  rw [← he] at heq
  rw [eq_neg_iff_add_eq_zero]
  convert heq using 1
  simp only [Function.comp_apply]
  abel

lemma deriv_pair (h : Branch F c S J I f) (s : ℝ) (hs : s ∈ I) :
    deriv f s = (deriv (fun t => (f t).1) s,deriv (fun t => (f t).2) s) ∧
    deriv (deriv f) s = (deriv (deriv (fun t => (f t).1)) s,deriv (deriv (fun t => (f t).2)) s) := by
  have he (u : ℝ) (hu : u ∈ I) :
      deriv f u = (deriv (fun t => (f t).1) u,deriv (fun t => (f t).2) u) :=
    (((h.smooth u hu).fst.differentiableAt (by norm_num)).hasDerivAt.prodMk
      ((h.smooth u hu).snd.differentiableAt (by norm_num)).hasDerivAt).deriv
  have ev : deriv f =ᶠ[𝓝 s] (fun u => (deriv (fun t => (f t).1) u,deriv (fun t => (f t).2) u)) := by
    filter_upwards [h.op.mem_nhds hs] with u hu using he u hu
  exact ⟨he s hs, ev.deriv_eq.trans
    ((((der2 (h.smooth s hs).fst).differentiableAt (by norm_num)).hasDerivAt.prodMk
      ((der2 (h.smooth s hs).snd).differentiableAt (by norm_num)).hasDerivAt).deriv)⟩

/-- No other point of the geodesic can return to the short coordinate
transversal through its initial point. -/
lemma anchor (hg : hypotheses g K) (hc : completeGeodesic g K c) (ha : |a| = 1)
    (h : Chart g c a F δ D A) :
    ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ ∀ s u, |u| ≤ r → F (0,u) = c s → u = 0 := by
  obtain ⟨U,hU,hi⟩ := local_inj h.smooth (h.reg (0,0) le_rfl (by simpa using h.width.le))
  have ha₂ : a*a = 1 := by nlinarith [sq_abs a]
  let G (s : ℝ) : P := (a*s,0)
  have hG : Continuous G := by unfold G; fun_prop
  have el : ∀ s, F (G s) = c s := by intro s; unfold G; rw [h.base,← mul_assoc,ha₂,one_mul]
  have h0 : F (0,0) = c 0 := by simpa using h.base 0
  have hK : Kᶜ ∈ 𝓝 (c 0) := hg.2.2.1.isClosed.isOpen_compl.mem_nhds (hc.2 0).1
  obtain ⟨ρ,hρ,hρ'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hK
  obtain ⟨T,hT⟩ := leaves_compact hg hc (isCompact_closedBall _ ρ)
    (Set.disjoint_left.mpr fun _ h' hk => hρ' h' hk)
  obtain ⟨V,hVsub,hV,hVU⟩ := _root_.mem_nhds_iff.mp (show U ∈ 𝓝 ((0,0):P) from hU)
  let bad := Icc (-T) T ∩ G ⁻¹' Vᶜ
  have hb : IsCompact bad := isCompact_Icc.inter_right (hV.isClosed_compl.preimage hG)
  have hn : c 0 ∉ c '' bad := by
    rintro ⟨s,hs,e⟩
    have hs0 := injective hg hc e
    exact hs.2 (show G s ∈ V by simpa [G,hs0] using hVU)
  have he : ∀ᶠ u : ℝ in 𝓝 0, (0,u) ∈ U ∧ F (0,u) ∈ closedBall (c 0) ρ ∧ F (0,u) ∉ c '' bad := by
    have ct : Continuous (fun u : ℝ => ((0:ℝ),u)) := continuous_const.prodMk continuous_id
    have cf := (h.smooth.continuous.comp ct).continuousAt (x := 0)
    have hn' := (hb.image hc.1.continuous).isClosed.isOpen_compl.mem_nhds hn
    have ce : Tendsto (fun u : ℝ => F (0,u)) (𝓝 0) (𝓝 (c 0)) := h0 ▸ cf
    filter_upwards [ct.continuousAt hU,ce (closedBall_mem_nhds _ hρ),ce hn'] with u h1 h2 h3
    exact ⟨h1,h2,h3⟩
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  refine ⟨min r δ,lt_min hr h.width,min_le_right _ _,fun s u hu e => ?_⟩
  obtain ⟨h1,h2,h3⟩ := hr' (show u ∈ closedBall (0:ℝ) r by
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs]; exact (le_min_iff.mp hu).1)
  rw [e] at h2 h3
  have ht : |s| ≤ T := le_of_not_ge fun hh => hT _ hh h2
  have hgs : G s ∈ V := by
    by_contra hh
    exact h3 ⟨s,⟨abs_le.mp ht,hh⟩,rfl⟩
  exact congrArg Prod.snd (hi h1 (hVsub hgs) (e.trans (el s).symm))

end AlmostFlat.Lifts
end

/-! # A transverse barrier for returns in approximate normal coordinates

We use the original parameter on the returning geodesic. The longitudinal
component need not be monotone on the whole return interval. The transverse
acceleration is allowed to depend on the transverse velocity.
-/

noncomputable section
namespace AlmostFlat.Barrier
open Set Filter Topology

lemma first_exit {U : Set ℝ} (ho : IsOpen U) (h0 : 0 ∈ U) {H : ℝ} (hH : 0 < H) :
    ∃ u : ℝ, 0 < u ∧ u ≤ H ∧ Ico 0 u ⊆ U ∧ (u = H ∨ u ∉ U) := by
  by_cases hit : (Icc 0 H ∩ Uᶜ).Nonempty
  · obtain ⟨u,hu⟩ := (isCompact_Icc.inter_right ho.isClosed_compl).exists_isLeast hit
    have un : u ∉ U := hu.1.2
    have up : 0 < u := lt_of_le_of_ne hu.1.1.1 (fun he => un (he ▸ h0))
    refine ⟨u,up,hu.1.1.2,?_, Or.inr un⟩
    intro z hz
    by_contra he
    exact hz.2.not_ge (hu.2 ⟨⟨hz.1,hz.2.le.trans hu.1.1.2⟩,he⟩)
  refine ⟨H,hH,le_rfl,?_, Or.inl rfl⟩
  intro z hz
  by_contra he
  exact hit ⟨z,⟨hz.1,hz.2.le⟩,he⟩

lemma downhill (v : ℝ) : ∃ a : ℝ, |a| = 1 ∧ v*a = -|v| := by
  rcases le_total 0 v with h|h
  · exact ⟨-1,by norm_num,by simp [abs_of_nonneg h]⟩
  exact ⟨1,by norm_num,by simp [abs_of_nonpos h]⟩

lemma affine_deriv (x a t : ℝ) : HasDerivAt (fun s => x+a*s) a t := by
  simpa using (((hasDerivAt_id' t).const_mul a).const_add x)

def coeff (A : ℝ) : ℝ := 64*(A+1)

lemma coeff_pos {A : ℝ} (hA : 0 ≤ A) : 0 < coeff A := by
  unfold coeff; positivity

lemma budget {A b v : ℝ} (hA : 0 ≤ A) (hb : 0 < b)
    (hsmall : b ≤ (coeff A)⁻¹) (hv : coeff A*b^2 < v) :
    A * (b^3 + b*(2*v) + (2*v)^2) * (2*b/v) < v/2 := by
  have hc := coeff_pos hA
  have hv0 : 0 < v := lt_trans (by positivity) hv
  have bs : coeff A * b ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hsmall hc.le
    rwa [mul_inv_cancel₀ hc.ne'] at this
  unfold coeff at hv bs
  have h1 : 64 * A * b^2 < v := by nlinarith
  have h2 : b^2 < v := by nlinarith [show 0 ≤ A * b^2 by positivity]
  have h3 : 64 * A * b ≤ 1 := by linarith
  rw [← mul_div_assoc,div_lt_iff₀ hv0]
  nlinarith only [mul_le_mul h1.le h2.le (sq_nonneg _) hv0.le,
    mul_le_mul_of_nonneg_right h1.le hv0.le,
    mul_le_mul_of_nonneg_right h3 (sq_nonneg v), sq_pos_of_pos hv0]

/-- An oriented segment with initially excessive downward speed
cannot persist until its first contact with the outer wall or until
the time 2b/v. The interval can end before that time. -/
lemma no_fast_drop {J : Set ℝ} (jo : IsOpen J) (j0 : 0 ∈ J)
    {f u : ℝ → ℝ} {δ A b v : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (hδ : b < δ)
    (hsmall : b ≤ (coeff A)⁻¹) (hv : coeff A*b^2 < v)
    (f0 : f 0 = b) (u0 : u 0 = -v)
    (cf : ContinuousOn f (closure J))
    (wall : ∀ t ∈ closure J, t ∉ J → |f t| = δ)
    (hf : ∀ t ∈ J, 0 < f t ∧ HasDerivAt f (u t) t ∧
      DifferentiableAt ℝ u t ∧
      |deriv u t| ≤ A * ((f t)^3 + f t * |u t| + |u t|^2)) : False := by
  have hc := coeff_pos hA
  have hv0 : 0 < v := lt_trans (by positivity) hv
  have cu : ContinuousOn u J :=
    fun t ht => (hf t ht).2.2.1.continuousAt.continuousWithinAt
  let W := J ∩ u ⁻¹' Ioo (-2*v) (-v/2)
  have wo : IsOpen W := cu.isOpen_inter_preimage jo isOpen_Ioo
  have w0 : 0 ∈ W := ⟨j0, by rw [mem_preimage,u0]; constructor <;> linarith⟩
  obtain ⟨t,tp,tle,tm,tx⟩ := first_exit wo w0 (show 0 < 2*b/v by positivity)
  have upto : Icc 0 t ⊆ closure J := by
    rw [←closure_Ico tp.ne]
    exact closure_mono (tm.trans inter_subset_left)
  have fpos : 0 ≤ f t := by
    have maps : MapsTo f J (Ici 0) := fun s hs => (hf s hs).1.le
    exact isClosed_Ici.closure_subset (maps.closure_of_continuousOn cf
      (upto (right_mem_Icc.mpr tp.le)))
  have drop (s : ℝ) (sp : 0 < s) (st : s ≤ t) : f s - b < (-v/2)*s := by
    obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope f u sp
      (cf.mono ((Icc_subset_Icc_right st).trans upto))
      (fun y hy => (hf y (tm ⟨hy.1.le,hy.2.trans_le st⟩).1).2.1)
    rw [f0,sub_zero,eq_div_iff sp.ne'] at he
    have hs : u r < -v/2 := (tm ⟨hr.1.le, hr.2.trans_le st⟩).2.2
    exact he ▸ mul_lt_mul_of_pos_right hs sp
  have ft := drop t tp le_rfl
  have tj : t ∈ J := by
    by_contra h
    have he := wall t (upto (right_mem_Icc.mpr tp.le)) h
    rw [abs_of_nonneg fpos] at he
    nlinarith
  rcases tx with eq|outside
  · have tv := (eq_div_iff hv0.ne').mp eq
    nlinarith
  have all : Icc 0 t ⊆ J := by
    intro s hs
    rcases hs.2.eq_or_lt with e|lt
    · exact e.symm ▸ tj
    exact (tm ⟨hs.1,lt⟩).1
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope u tp (cu.mono all)
    (fun y hy => (hf y (all ⟨hy.1.le,hy.2.le⟩)).2.2.1.differentiableWithinAt)
  have hsw := tm ⟨hs.1.le,hs.2⟩
  have fs := (hf s hsw.1).1
  have lo : -2*v < u s := hsw.2.1
  have hi : u s < -v/2 := hsw.2.2
  have us : |u s| ≤ 2*v := abs_le.mpr ⟨by linarith,by linarith⟩
  have fsb : f s ≤ b := by nlinarith [drop s hs.1 hs.2.le,hs.1]
  have bound : |deriv u s| ≤ A * (b^3 + b*(2*v) + (2*v)^2) :=
    (hf s hsw.1).2.2.2.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (pow_le_pow_left₀ fs.le fsb _)
        (mul_le_mul fsb us (abs_nonneg _) hb.le))
        (pow_le_pow_left₀ (abs_nonneg _) us _)) hA)
  have top := (mul_le_mul bound tle tp.le (by positivity)).trans_lt
    (budget hA hb hsmall hv)
  rw [u0,sub_zero,eq_div_iff tp.ne'] at he
  have diff : |u t - -v| < v/2 := by rw [←he,abs_mul,abs_of_pos tp]; exact top
  obtain ⟨dl,dh⟩ := abs_lt.mp diff
  exact outside ⟨tj,by rw [mem_preimage]; constructor <;> linarith⟩

/-- Choose one sign once on the whole return interval. -/
lemma orient {I : Set ℝ} (conn : I.OrdConnected) {x : ℝ} (hx : x ∈ I)
    {R : ℝ → ℝ} (hR : ContinuousOn R I) (hp : ∀ y ∈ I, 0 < |R y|) :
    ∃ b : ℝ, |b| = 1 ∧ ∀ y ∈ I, b*R y = |R y| := by
  rcases le_total 0 (R x) with h|h
  · refine ⟨1,by simp,fun y hy => ?_⟩
    by_cases h' : 0 ≤ R y
    · simp [abs_of_nonneg h']
    obtain ⟨z,hz,h0⟩ := conn.isPreconnected.intermediate_value hy hx hR
      (show 0 ∈ Icc (R y) (R x) from ⟨le_of_not_ge h',h⟩)
    exact ((abs_pos.mp (hp z hz)) h0).elim
  · refine ⟨-1,by simp,fun y hy => ?_⟩
    by_cases h' : R y ≤ 0
    · simp [abs_of_nonpos h']
    obtain ⟨z,hz,h0⟩ := conn.isPreconnected.intermediate_value hx hy hR
      (show 0 ∈ Icc (R x) (R y) from ⟨h,le_of_not_ge h'⟩)
    exact ((abs_pos.mp (hp z hz)) h0).elim

/-- Quadratic transverse speed bound on the narrow part of a maximal
return. Either time direction can supply the descent. -/
theorem speed {I : Set ℝ} (conn : I.OrdConnected) (ho : IsOpen I)
    {R : ℝ → ℝ} {A δ : ℝ} (hA : 0 ≤ A)
    (cR : ContinuousOn R (closure I))
    (wall : ∀ s ∈ closure I, s ∉ I → |R s| = δ)
    (hr : ∀ s ∈ I, 0 < |R s| ∧ |R s| < δ ∧ DifferentiableAt ℝ R s ∧
      DifferentiableAt ℝ (deriv R) s ∧
      |deriv (deriv R) s| ≤ A*(|R s|^3 + |R s| *|deriv R s| + |deriv R s|^2))
    {x : ℝ} (hx : x ∈ I) (small : |R x| ≤ (coeff A)⁻¹) :
    |deriv R x| ≤ coeff A * |R x|^2 := by
  by_contra! hfast
  obtain ⟨b,hb,orientR⟩ := orient conn hx (cR.mono subset_closure)
    (fun t ht => (hr t ht).1)
  obtain ⟨a,ha,hdown⟩ := downhill (b*deriv R x)
  let g : ℝ → ℝ := fun z => x+a*z
  have cg : Continuous g := by unfold g; fun_prop
  let J := g ⁻¹' I
  have gj : MapsTo g J I := mapsTo_preimage _ _
  have jo : IsOpen J := ho.preimage cg
  have g0 : g 0 = x := by simp [g]
  have j0 : 0 ∈ J := by show g 0 ∈ I; rwa [g0]
  let f (z : ℝ) := b * R (g z)
  let u (z : ℝ) := b * (deriv R (g z)*a)
  have hu z : |u z| = |deriv R (g z)| := by simp only [u,abs_mul,hb,ha,one_mul,mul_one]
  refine no_fast_drop jo j0 (f := f) (u := u) hA (hr x hx).1 (hr x hx).2.1
    small hfast ?_ ?_ ?_ ?_ ?_
  · simpa only [f,g0] using orientR x hx
  · simp only [u,g0,←mul_assoc,hdown,abs_mul,hb,one_mul]
  · exact (cR.comp cg.continuousOn (gj.closure cg)).const_mul b
  · intro t ht h
    rw [show |f t| = |R (g t)| by simp [f,abs_mul,hb]]
    exact wall _ (gj.closure cg ht) h
  · intro t ht
    obtain ⟨hp,_,hd,hd',hacc⟩ := hr (g t) (gj ht)
    have hft : f t = |R (g t)| := orientR _ (gj ht)
    have dg : HasDerivAt g a t := affine_deriv x a t
    have du : HasDerivAt u (b*((deriv (deriv R) (g t)*a)*a)) t :=
      ((hd'.hasDerivAt.comp t dg).mul_const a).const_mul b
    refine ⟨by rwa [hft],(hd.hasDerivAt.comp t dg).const_mul b,du.differentiableAt,?_⟩
    rw [du.deriv,hu,hft]
    simpa only [abs_mul,ha,hb,mul_one,one_mul] using hacc

/-- Within a suitable width the longitudinal coordinate changes at
least at speed m. -/
def width (δ m A : ℝ) := min (min (δ/2) ((coeff A)⁻¹)) (min 1 (m/(2*coeff A)))

lemma width_pos {δ m A : ℝ} (hδ : 0 < δ) (hm : 0 < m) (hA : 0 ≤ A) :
    0 < width δ m A := by
  have := coeff_pos hA
  unfold width
  positivity

lemma slow {δ m A b : ℝ} (hm : 0 < m) (hA : 0 ≤ A) (hb : 0 ≤ b)
    (h : b ≤ width δ m A) : coeff A * b^2 < m := by
  have hc := coeff_pos hA
  obtain ⟨h1,h2⟩ := le_min_iff.mp ((le_min_iff.mp h).2)
  rw [le_div_iff₀ (by positivity)] at h2
  have h3 := mul_le_mul_of_nonneg_left (show b^2 ≤ b by nlinarith) hc.le
  linarith

lemma reciprocal_abs {R : ℝ → ℝ} {y x L : ℝ}
    (hd : ∀ t ∈ uIcc y x, DifferentiableAt ℝ R t)
    (hp : ∀ t ∈ uIcc y x, 0 < |R t|)
    (hs : ∀ t ∈ uIcc y x, |deriv R t| ≤ L * |R t|^2) :
    |R x|⁻¹ ≤ |R y|⁻¹ + L * |x-y| := by
  have hi (t : ℝ) (ht : t ∈ uIcc y x) :
      HasDerivAt (fun s => (R s)⁻¹) (-deriv R t / R t ^ 2) t :=
    (hd t ht).hasDerivAt.inv (abs_pos.mp (hp t ht))
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hi t ht).differentiableAt) (C := L) (fun t ht => by
      rw [(hi t ht).deriv, Real.norm_eq_abs, abs_div, abs_neg, abs_pow]
      exact (div_le_iff₀ (sq_pos_of_pos (hp t ht))).mpr (hs t ht))
    (convex_uIcc y x) left_mem_uIcc right_mem_uIcc
  have hh' := (norm_sub_norm_le (R x)⁻¹ (R y)⁻¹).trans hh
  simp only [Real.norm_eq_abs,abs_inv] at hh'
  linarith

/-- Follow the coordinate with decreasing T. A positive T cannot
decrease at speed m for T(x)/m time, so the width threshold must be
reached first. This handles the boundary of the one-sided tail. -/
lemma reach_width {I : Set ℝ} (ho : IsOpen I)
    {x : ℝ} (hx : x ∈ I) {T R : ℝ → ℝ} {w δ m : ℝ}
    (hm : 0 < m) (hw : w < δ) (hs : |R x| < w)
    (cT : ContinuousOn T (closure I)) (cR : ContinuousOn R (closure I))
    (cT' : ContinuousOn (deriv T) I)
    (wall : ∀ s ∈ closure I, s ∉ I → |R s| = δ)
    (ht : ∀ s ∈ I, 0 < T s ∧ DifferentiableAt ℝ T s ∧ (|R s| ≤ w → m ≤ |deriv T s|)) :
    ∃ y : ℝ, |R y| = w ∧ |x-y| ≤ T x / m ∧ ∀ z ∈ uIcc y x, z ∈ I ∧ |R z| ≤ w := by
  obtain ⟨a,ha,hdown⟩ := downhill (deriv T x)
  let g : ℝ → ℝ := fun z => x+a*z
  have cg : Continuous g := by unfold g; fun_prop
  have g0 : g 0 = x := by simp [g]
  let J := I ∩ (fun s => |R s|) ⁻¹' Iio w
  have jo : IsOpen J :=
    (cR.mono subset_closure).abs.isOpen_inter_preimage ho isOpen_Iio
  have j0 : 0 ∈ g ⁻¹' J := by rw [mem_preimage,g0]; exact ⟨hx,hs⟩
  have hx0 := (ht _ hx).1
  obtain ⟨u,hu,hU,hg,hex⟩ := first_exit (jo.preimage cg) j0 (div_pos hx0 hm)
  have map : MapsTo g (Ico 0 u) J := hg
  have map' : MapsTo g (Icc 0 u) (closure J) := by
    rw [←closure_Ico hu.ne]
    exact map.closure cg
  have sub : closure J ⊆ closure I := closure_mono inter_subset_left
  have narrow : MapsTo (fun s => |R s|) J (Iic w) := fun s h => (show |R s| < w from h.2).le
  have closed (s : ℝ) (hs : s ∈ Icc 0 u) : g s ∈ I ∧ |R (g s)| ≤ w := by
    have hgs := map' hs
    have le : |R (g s)| ≤ w := isClosed_Iic.closure_subset
      (narrow.closure_of_continuousOn (cR.abs.mono sub) hgs)
    refine ⟨?_,le⟩
    by_contra bad
    exact hw.not_ge ((wall _ (sub hgs) bad) ▸ le)
  have gi : MapsTo g (Icc 0 u) I := fun s h => (closed s h).1
  have neg (s : ℝ) (hs : s ∈ Icc 0 u) : deriv T (g s) * a ≤ -m := by
    have den (z : ℝ) (hz : z ∈ Icc 0 u) : m ≤ |deriv T (g z) * a| := by
      rw [abs_mul,ha,mul_one]
      exact (ht _ (gi hz)).2.2 (closed z hz).2
    have hs0 : deriv T (g s) * a ≤ 0 := by
      by_contra! positive
      have cont : ContinuousOn (fun t => deriv T (g t) * a) (Icc 0 s) :=
        ((cT'.comp cg.continuousOn gi).mul_const a).mono (Icc_subset_Icc_right hs.2)
      have h₀ : deriv T (g 0) * a ≤ 0 := by rw [g0,hdown]; exact neg_nonpos.mpr (abs_nonneg _)
      obtain ⟨z,hz,hzero⟩ := intermediate_value_Icc hs.1 cont
        (show 0 ∈ Icc (deriv T (g 0)*a) (deriv T (g s)*a) from ⟨h₀,positive.le⟩)
      have hz' := den z (Icc_subset_Icc_right hs.2 hz)
      change deriv T (g z) * a = 0 at hzero
      rw [hzero,abs_zero] at hz'
      exact hm.not_ge hz'
    have h1 := den s hs
    rw [abs_of_nonpos hs0] at h1
    linarith
  have before : u ≠ T x / m := by
    intro eq
    obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope (T ∘ g)
      (fun t => deriv T (g t) * a) hu
      (cT.comp cg.continuousOn (gi.mono Subset.rfl subset_closure))
      (fun t ht' => (ht _ (gi ⟨ht'.1.le, ht'.2.le⟩)).2.1.hasDerivAt.comp t
        (show HasDerivAt g a t from affine_deriv x a t))
    simp only [Function.comp_apply,g0,sub_zero,eq_div_iff hu.ne'] at e
    have hneg := mul_le_mul_of_nonneg_right (neg z ⟨hz.1.le,hz.2.le⟩) hu.le
    have pos := (ht _ (gi (right_mem_Icc.mpr hu.le))).1
    have val := (eq_div_iff hm.ne').mp eq
    linarith
  have gu := closed u (right_mem_Icc.mpr hu.le)
  refine ⟨g u,le_antisymm gu.2 ?_,?_,?_⟩
  · exact le_of_not_gt (fun h => (hex.resolve_left before) ⟨gu.1,h⟩)
  · rw [abs_sub_comm,show g u - x = a*u by unfold g; ring, abs_mul,ha,one_mul,
      abs_of_pos hu]
    exact hU
  intro z hz
  rw [←g0] at hz
  obtain ⟨t,ht',rfl⟩ := intermediate_value_uIcc cg.continuousOn hz
  rw [uIcc_of_ge hu.le] at ht'
  exact closed t ht'

theorem separation {δ m M A : ℝ}
    (hδ : 0 < δ) (hm : 0 < m) (_hM : 0 ≤ M) (hA : 0 ≤ A) :
    ∃ L : ℝ, 0 < L ∧ ∀ (I : Set ℝ) (x₀ : ℝ) (T R : ℝ → ℝ),
      I.OrdConnected → IsOpen I → x₀ ∈ I →
      ContinuousOn T (closure I) → ContinuousOn R (closure I) →
      ContinuousOn (deriv T) I →
      (∀ s ∈ closure I, s ∉ I → |R s| = δ) →
      (∀ s ∈ I, 0 < T s ∧ 0 < |R s| ∧ |R s| < δ ∧
        DifferentiableAt ℝ T s ∧ DifferentiableAt ℝ R s ∧
        DifferentiableAt ℝ (deriv R) s ∧
        m ≤ max |deriv T s| |deriv R s| ∧ max |deriv T s| |deriv R s| ≤ M ∧
        |deriv (deriv R) s| ≤ A*(|R s|^3 + |R s| * |deriv R s| + |deriv R s|^2)) →
      |R x₀|⁻¹ ≤ L*(1+T x₀) := by
  let w := width δ m A
  have wp : 0 < w := width_pos hδ hm hA
  have cp := coeff_pos hA
  have wd : w < δ := by
    have : w ≤ δ / 2 := (min_le_left ..).trans (min_le_left ..)
    linarith
  have wc : w ≤ (coeff A)⁻¹ := (min_le_left ..).trans (min_le_right ..)
  refine ⟨w⁻¹ + coeff A/m,by positivity,?_⟩
  intro I x T R conn ho hx cT cR cdT wall h
  have tx := (h x hx).1
  have est (s : ℝ) (hs : s ∈ I) (le : |R s| ≤ w) :
      |deriv R s| ≤ coeff A * |R s|^2 := by
    refine speed conn ho hA cR wall ?_ hs (le.trans wc)
    intro t ht
    obtain ⟨_,hp,hb,_,hd,hd',_,_,ha⟩ := h t ht
    exact ⟨hp,hb,hd,hd',ha⟩
  have up : |R x|⁻¹ ≤ w⁻¹ + coeff A * (T x/m) := by
    by_cases hs : |R x| < w
    · have fast (s : ℝ) (hsm : s ∈ I) :
          0 < T s ∧ DifferentiableAt ℝ T s ∧ (|R s| ≤ w → m ≤ |deriv T s|) := by
        obtain ⟨pos,_,_,hd,_,_,lo,_,_⟩ := h s hsm
        refine ⟨pos,hd,fun le => ?_⟩
        exact (le_max_iff.mp lo).resolve_right
          ((lt_of_le_of_lt (est s hsm le) (slow hm hA (abs_nonneg _) le)).not_ge)
      obtain ⟨y,hy,dist,seg⟩ := reach_width ho hx hm wd hs cT cR cdT wall fast
      have bound := reciprocal_abs (y := y) (x := x) (R := R) (L := coeff A)
        (fun t ht => (h t (seg t ht).1).2.2.2.2.1)
        (fun t ht => (h t (seg t ht).1).2.1)
        (fun t ht => est t (seg t ht).1 (seg t ht).2)
      rw [hy] at bound
      exact bound.trans (add_le_add_right (mul_le_mul_of_nonneg_left dist cp.le) _)
    exact ((inv_le_inv₀ (h x hx).2.1 wp).mpr (le_of_not_gt hs)).trans
      (le_add_of_nonneg_right (by positivity))
  refine up.trans ?_
  rw [show coeff A * (T x / m) = coeff A / m * T x by ring]
  nlinarith [show 0 ≤ w⁻¹ * T x by positivity, show 0 ≤ coeff A / m by positivity]

end AlmostFlat.Barrier
end

noncomputable section
open AFModel Set Filter Metric
open scoped Topology ContDiff
namespace AlmostFlat.Fermi
variable {g : MetricField} {K : Set Plane} {c : Curve}

lemma form_scale (g : MetricField) (p v : Plane) (a : ℝ) :
    form g p (a • v) (a • v) = a^2 * form g p v v := by
  simp only [form,Fin.sum_univ_two,Pi.smul_apply,smul_eq_mul]
  ring

lemma energy_cont (hg : riemannian g) : Continuous (fun x : Plane × Plane =>
    form g x.1 x.2 x.2) := by
  unfold form
  refine continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => ?_))
  exact (((hg.1 i j).continuous.comp continuous_fst).mul
    ((continuous_apply i).comp continuous_snd)).mul ((continuous_apply j).comp continuous_snd)

lemma positive_min {X : Type} [TopologicalSpace X] {s : Set X} {f : X → ℝ}
    (hs : IsCompact s) (hf : ContinuousOn f s) (hp : ∀ x ∈ s, 0 < f x) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ s, a ≤ f x := by
  rcases s.eq_empty_or_nonempty with h|h
  · exact ⟨1,one_pos,by simp [h]⟩
  obtain ⟨x,hx,hm⟩ := hs.exists_isMinOn h hf
  exact ⟨_,hp x hx,fun _ hy => hm hy⟩

theorem elliptic (hg : riemannian g) (B : ℝ) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ p : Plane, ‖p‖ ≤ B → ∀ v : Plane,
      m * ‖v‖^2 ≤ form g p v v ∧ form g p v v ≤ M * ‖v‖^2 := by
  let S := closedBall (0 : Plane) B ×ˢ sphere (0 : Plane) 1
  have hs : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have he := energy_cont hg
  obtain ⟨m,hm,hmin⟩ := positive_min hs he.continuousOn (by
    intro z hz
    refine hg.2.2 z.1 z.2 ?_
    intro h
    have hn := hz.2
    simp [h] at hn)
  obtain ⟨M,hmax⟩ := hs.exists_bound_of_continuousOn he.continuousOn
  refine ⟨m,max 1 M,hm,lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  intro p hp v
  by_cases hv : v = 0
  · simp [hv,form]
  have hn := norm_ne_zero_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by simp [w,norm_smul,hn]
  have hz : (p,w) ∈ S := by simp [S, mem_closedBall,hw,hp]
  have hu : form g p w w ≤ max 1 M :=
    (le_abs_self _).trans ((hmax (p,w) hz).trans (le_max_right _ _))
  have hl : m ≤ form g p w w := hmin (p,w) hz
  have heq : form g p v v = ‖v‖^2 * form g p w w := by
    rw [← form_scale,show ‖v‖ • w = v by exact smul_inv_smul₀ hn _]
  rw [heq, mul_comm m,mul_comm (max 1 M)]
  exact ⟨mul_le_mul_of_nonneg_left hl (sq_nonneg _),mul_le_mul_of_nonneg_left hu (sq_nonneg _)⟩

lemma energy_constant (F : Ends.Coframe g K) (hc : completeGeodesic g K c) (s : ℝ) :
    form g (c s) (deriv c s) (deriv c s) =
      (F.velocity c 0)^2 + (F.velocity c 1)^2 := by
  rw [F.metric _ (hc.2 s).1,F.constant_velocity hc]
  ring

theorem speed_bounds (hg : hypotheses g K) (hc : completeGeodesic g K c) (B : ℝ) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ s : ℝ, ‖c s‖ ≤ B →
      m ≤ ‖deriv c s‖ ∧ ‖deriv c s‖ ≤ M := by
  obtain ⟨F⟩ := Rotation.parallel_frame hg
  let e := (F.velocity c 0)^2 + (F.velocity c 1)^2
  have he : 0 < e := by unfold e; rw [← energy_constant F hc 0]; exact hg.1.2.2 (c 0) _ (hc.2 0).2.1
  obtain ⟨m,M,hm,hM,h⟩ := elliptic hg.1 B
  refine ⟨√(e/M),√(e/m),by positivity,by positivity,?_⟩
  intro s hs
  obtain ⟨h1,h2⟩ := h _ hs (deriv c s)
  rw [energy_constant F hc, mul_comm] at h1 h2
  exact ⟨(Real.sqrt_le_iff.mpr ⟨norm_nonneg _,(div_le_iff₀ hM).mpr h2⟩),
    Real.le_sqrt_of_sq_le ((le_div_iff₀ hm).mpr h1)⟩

end AlmostFlat.Fermi
end

noncomputable section
namespace AlmostFlat.Lifts
open AFModel Set Metric Filter Topology Rotation

variable {F : P → Plane} {c : Curve} {K : Set Plane} {g : MetricField} {a δ D A : ℝ}
  {I : Set ℝ} {f : ℝ → P} {r : ℝ}

lemma growth {x y z M : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hm : y ≤ M) :
    x^3 * y^2 + x*y*z + z^2 ≤ (M+1)^2 * (x^3 + x*z + z^2) := by
  have hm' := hy.trans hm
  have hi : 1 ≤ (M+1)^2 := by nlinarith
  have hj : y ≤ (M+1)^2 := by nlinarith
  have hk : y^2 ≤ (M+1)^2 := by nlinarith
  calc
    _ ≤ x^3 * (M+1)^2 + x*(M+1)^2*z + (M+1)^2*z^2 := by
      gcongr
      exact le_mul_of_one_le_left (sq_nonneg z) hi
    _ = _ := by ring

lemma coord_accel (hc : completeGeodesic g K c) (h : Chart g c a F δ D A)
    (hr : r ≤ δ) (hf : Branch F c (band r) univ I f)
    (s : ℝ) (hs : s ∈ I) {M : ℝ} (hv : ‖deriv f s‖ ≤ M) :
    |deriv (deriv (fun t => (f t).2)) s| ≤
    D*A*(M+1)^2 * (|(f s).2|^3 + |(f s).2| * |deriv (fun t => (f t).2) s| +
      |deriv (fun t => (f t).2) s|^2) := by
  have hi := hf.inside hs
  have he := h.est (f s) hi.1.le (hi.2.le.trans hr)
  have hh := (he (deriv (deriv f) s)).2.1
  rw [hf.accel h.smooth hc _ hs,norm_neg] at hh
  have hv' : |(deriv f s).1| ≤ M := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hv
    exact (max_le_iff.mp hv).1
  have hg := growth (abs_nonneg (f s).2) (abs_nonneg _) (abs_nonneg (deriv f s).2) hv'
  have hb := hh.trans (mul_le_mul_of_nonneg_left ((he (deriv f s)).2.2.trans
    (mul_le_mul_of_nonneg_left hg h.err.le)) h.pos.le)
  rw [(deriv_pair hf _ hs).1,(deriv_pair hf _ hs).2,Prod.norm_def,
    Real.norm_eq_abs,Real.norm_eq_abs] at hb
  rw [mul_assoc D A,mul_assoc D,mul_assoc A]
  exact (max_le_iff.mp hb).2

/-- A lifted return cannot meet the zero section, even at a finite endpoint. -/
lemma off_base (hg : hypotheses g K) (hc : completeGeodesic g K c) (ha : |a| = 1)
    (h : Chart g c a F δ D A) (hr : r ≤ δ) (hf : Branch F c (band r) univ I f)
    (cf : Continuous f) (hp : ∀ s ∈ closure I, F (f s) = c s)
    {b : ℝ} (hb : b ∈ I) (hu : (f b).2 ≠ 0) :
    ∀ y ∈ closure I, 0 ≤ (f y).1 ∧ |(f y).2| ≤ r ∧ 0 < |(f y).2| := by
  have hcl : ∀ y ∈ closure I, 0 ≤ (f y).1 ∧ |(f y).2| ≤ r := by
    have hs : IsClosed {y | 0 ≤ (f y).1 ∧ |(f y).2| ≤ r} :=
      (isClosed_le continuous_const cf.fst).inter (isClosed_le cf.snd.abs continuous_const)
    exact fun _ hy => closure_minimal (t := {y | 0 ≤ (f y).1 ∧ |(f y).2| ≤ r}) (fun _ hy' =>
      ⟨(hf.inside hy').1.le,(hf.inside hy').2.le⟩) hs hy
  intro y hy
  obtain ⟨hy₁,hy₂⟩ := hcl _ hy
  refine ⟨hy₁,hy₂,abs_pos.mpr fun e => ?_⟩
  have ha₂ : a*a = 1 := by nlinarith [sq_abs a]
  let G (s : ℝ) : P := (a*s,0)
  have hG : Continuous G := by unfold G; fun_prop
  have el : ∀ s, F (G s) = c s := by intro s; unfold G; rw [h.base,← mul_assoc,ha₂,one_mul]
  have ey : f y = G y := by
    have ei := hp _ hy
    have ey : f y = ((f y).1,0) := Prod.ext rfl e
    rw [ey,h.base] at ei
    have ee := injective hg hc ei
    exact Prod.ext (show (f y).1 = a*y by linear_combination a*ee - (f y).1 * ha₂) e
  have eq := lift_unique h.smooth hf.intv.isPreconnected.closure cf.continuousOn hG.continuousOn
    (fun s hs => h.reg _ (hcl _ hs).1 ((hcl _ hs).2.trans hr))
    (fun s hs => (hp _ hs).trans (el s).symm) hy ey
  exact hu (congrArg Prod.snd (eq (subset_closure hb)))

lemma separation (hg : hypotheses g K) (hc : completeGeodesic g K c) (ha : |a| = 1)
    (hb : BoundedTail c a) (h : Chart g c a F δ D A) :
    ∃ r L : ℝ, 0 < r ∧ 0 < L ∧ ∀ T w s : ℝ, 0 < T → 0 < |w| → |w| < r →
      1 ≤ s → F (T,w) = F (s,0) → |w|⁻¹ ≤ L*(1+T) := by
  obtain ⟨r,hr,hrδ,anchor'⟩ := anchor hg hc ha h
  obtain ⟨B,hB⟩ := hb
  obtain ⟨m,M,hm,hM,hv⟩ := Fermi.speed_bounds hg hc (D*δ+B)
  have hD := h.pos
  have hA := h.err
  have hv' (U : Set ℝ) (p : ℝ → P) (hp : Branch F c (band r) univ U p)
      (s : ℝ) (hs : s ∈ U) : m / D ≤ ‖deriv p s‖ ∧ ‖deriv p s‖ ≤ D*M := by
    have hi := hp.inside hs
    have he := h.est (p s) hi.1.le (hi.2.le.trans hrδ) (deriv p s)
    have b : ‖c s‖ ≤ D*δ+B := by
      rw [← hp.project s hs]
      exact (norm_le_norm_sub_add (F (p s)) (c (a*(p s).1))).trans
        (add_le_add ((h.radial hi.1.le (hi.2.le.trans hrδ)).trans
          (mul_le_mul_of_nonneg_left (hi.2.le.trans hrδ) hD.le)) (hB _ hi.1.le))
    have v := hv s b
    rw [hp.velocity h.smooth _ hs] at he
    exact ⟨(div_le_iff₀' hD).mpr (v.1.trans he.1),
      he.2.1.trans (mul_le_mul_of_nonneg_left v.2 hD.le)⟩
  obtain ⟨L,hL,hl⟩ := Barrier.separation hr (div_pos hm hD) (mul_pos hD hM).le
    (show 0 ≤ D*A*(D*M+1)^2 by positivity)
  refine ⟨r,L,hr,hL,?_⟩
  intro T w s hT hw hwr _ he
  rw [h.base] at he
  obtain ⟨I,f,hf,hi,h0,cf,_,hp,hmx⟩ := maximal (mul_pos hD hM).le h.smooth hc.1
    (op_band r) isOpen_univ (mem_univ (a*s)) (show (T,w) ∈ band r from ⟨hT,hwr⟩) he
    (h.inside hrδ) (fun U p h' y hy => (hv' U p h' y hy).2)
  have hn := off_base hg hc ha h hrδ hf cf hp hi (by rw [h0]; exact abs_pos.mp hw)
  specialize hl I (a*s) (fun x => (f x).1) (fun x => (f x).2) hf.intv hf.op hi
    cf.fst.continuousOn cf.snd.continuousOn
    (fun x hx => (der2 (hf.smooth x hx).fst).continuousAt.continuousWithinAt)
  have bd : ∀ y ∈ closure I, y ∉ I → |(f y).2| = r := by
    intro y hy hy'
    obtain ⟨ht,hr',hu⟩ := hn y hy
    refine hr'.eq_or_lt.resolve_right fun hlt => hy' (hmx y hy (mem_univ _) ⟨?_,hlt⟩)
    refine ht.eq_or_lt.resolve_left fun ez => (abs_pos.mp hu) (anchor' y _ hr' ?_)
    rw [ez,Prod.mk.eta]
    exact hp y hy
  specialize hl bd (fun y hy => by
    have hm' := hv' I f hf y hy
    have hi' := hf.inside hy
    have ha' := coord_accel hc h hrδ hf y hy hm'.2
    rw [(deriv_pair hf _ hy).1,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hm'
    exact ⟨hi'.1,(hn y (subset_closure hy)).2.2,hi'.2,
      (hf.smooth y hy).fst.differentiableAt (by norm_num),
      (hf.smooth y hy).snd.differentiableAt (by norm_num),
      (der2 (hf.smooth y hy).snd).differentiableAt (by norm_num),hm'.1,hm'.2,ha'⟩)
  simpa only [h0] using hl

end AlmostFlat.Lifts
end

/-! # Escape of a one-sided narrow strip

Only times at least one are used at the start of a collision lift.
The derivative bound for the inverse chart also supplies a lower
Jacobian bound. All norms are the standard max norms on the real pair
or the two-coordinate real plane.
-/
noncomputable section
namespace AlmostFlat.Barrier
open AFModel Set

abbrev PairR := ℝ × ℝ

def planePair : Plane →L[ℝ] PairR :=
  (LinearEquiv.finTwoArrow ℝ ℝ).toLinearMap.toContinuousLinearMap

lemma norm_planePair (z : Plane) : ‖planePair z‖ = ‖z‖ := by
  change ‖(z 0,z 1)‖ = ‖z‖
  rw [Prod.norm_def]
  exact le_antisymm (max_le (norm_le_pi_norm z 0) (norm_le_pi_norm z 1))
    ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).mpr
      (fun i => by fin_cases i; exact le_max_left _ _; exact le_max_right _ _))

lemma inj_planePair : Function.Injective planePair :=
  (LinearEquiv.finTwoArrow ℝ ℝ).injective

lemma det_upper {D : ℝ} (L : PairR →ₗ[ℝ] PairR)
    (bound : ∀ v, ‖L v‖ ≤ D * ‖v‖) : |LinearMap.det L| ≤ 2*D^2 := by
  have h₁ := bound (1,0)
  have h₂ := bound (0,1)
  simp only [Prod.norm_def,Real.norm_eq_abs,abs_one,abs_zero,max_eq_left zero_le_one,
    max_eq_right zero_le_one,mul_one,max_le_iff] at h₁ h₂
  rw [←LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply,Module.Basis.finTwoProd_zero,
    Module.Basis.finTwoProd_one,Module.Basis.coe_finTwoProd_repr,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hD : 0 ≤ D := (abs_nonneg _).trans h₁.1
  nlinarith only [mul_le_mul h₁.1 h₂.2 (abs_nonneg _) hD,
    mul_le_mul h₂.1 h₁.2 (abs_nonneg _) hD]

lemma jacobian {D : ℝ} (L : PairR →L[ℝ] PairR)
    (bound : ∀ v, ‖v‖ ≤ D * ‖L v‖) : 1/2 ≤ |L.det| * D^2 := by
  have hi : Function.Injective L.toLinearMap := by
    rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v h
    have hv := bound v
    change L v = 0 at h
    rw [h,norm_zero,mul_zero] at hv
    exact norm_le_zero_iff.mp hv
  let e := LinearEquiv.ofInjectiveEndo L.toLinearMap hi
  let R := e.symm.toLinearMap
  have hinv (v : PairR) : L (R v) = v := e.apply_symm_apply v
  have lim := det_upper (D := D) R (fun v => by simpa only [hinv] using bound (R v))
  have prod : L.toLinearMap.comp R = LinearMap.id := LinearMap.ext hinv
  have hdet : |L.det| * |LinearMap.det R| = 1 := by
    change |LinearMap.det L.toLinearMap| * _ = _
    rw [←abs_mul,←LinearMap.det_comp,prod,LinearMap.det_id,abs_one]
  nlinarith only [hdet,mul_le_mul_of_nonneg_left lim (abs_nonneg L.det)]

def shift (z : PairR) := ((1,0) : PairR) + z

def translate (F : PairR → Plane) : PairR → PairR :=
  planePair ∘ F ∘ shift

lemma translate_deriv {F : PairR → Plane} {z : PairR} (hd : DifferentiableAt ℝ F (shift z)) :
    HasFDerivAt (translate F) (planePair.comp (fderiv ℝ F (shift z))) z := by
  have ds : HasFDerivAt shift (ContinuousLinearMap.id ℝ PairR) z :=
    (hasFDerivAt_id z).const_add _
  have der := hd.hasFDerivAt.comp z ds
  rw [ContinuousLinearMap.comp_id] at der
  exact planePair.hasFDerivAt.comp z der

/-- A collision can be lifted to a nontrivial return when the initial
coordinates differ. The estimates include a common multiplicative loss. -/
def Collision (F : PairR → Plane) (δ D : ℝ) : Prop :=
  ∀ t u s v : ℝ, 1 ≤ t → 1 ≤ s → |u| + |v| < δ →
    F (t,u) = F (s,v) → (t,u) ≠ (s,v) →
    ∃ T w : ℝ, 0 < T ∧ 0 < |w| ∧ F (T,w) = F (s,0) ∧
      |T-t| ≤ D*(|u| + |v|) ∧ |w| ≤ D*(|u| + |v|)

def Separated (F : PairR → Plane) (δ L : ℝ) : Prop :=
  ∀ T w s : ℝ, 0 < T → 0 < |w| → |w| < δ → 1 ≤ s → F (T,w) = F (s,0) →
    |w|⁻¹ ≤ L*(1+T)

variable {F : PairR → Plane} {δ η D L ε : ℝ}

lemma ordered (hD : 0 < D) (hL : 0 < L) (h : Collision F δ D) (k : Separated F η L)
    (he : 0 < ε) (hδ : 2*ε < δ) (hη : 2*D*ε < η) (h1 : 2*D*ε < 1)
    (hsmall : 2*D*ε*(3*L) < 1)
    {t u s v : ℝ} (ht : (t,u) ∈ thin ε) (hs : (s,v) ∈ thin ε) (hts : t ≤ s)
    (hc : translate F (t,u) = translate F (s,v)) : (t,u) = (s,v) := by
  have ht0 : 0 ≤ t := ht.1
  have hs0 : 0 ≤ s := hs.1
  have ht1 : 0 < 1+t := by linarith
  have hv : |v| < ε / (1+t) :=
    lt_of_lt_of_le hs.2 (div_le_div_of_nonneg_left he.le ht1 (by show 1+t ≤ 1+s; linarith))
  have hu : |u| < ε / (1+t) := ht.2
  have sum : |u|+|v| < 2*ε/(1+t) := by rw [mul_div_assoc]; linarith
  have size : |u|+|v| < 2*ε := sum.trans_le (div_le_self (by positivity) (by linarith))
  have eq : F (1+t,u) = F (1+s,v) := by
    apply inj_planePair
    simpa only [translate,Function.comp_apply,shift,Prod.mk_add_mk,zero_add] using hc
  by_contra bad
  have diff : ((1+t,u):PairR) ≠ (1+s,v) := by
    intro e
    obtain ⟨e₁,e₂⟩ := Prod.ext_iff.mp e
    exact bad (Prod.ext (add_left_cancel e₁) e₂)
  obtain ⟨T,w,hT,hw,hf,hd,hb⟩ := h _ _ _ _ (by linarith) (by linarith) (size.trans hδ) eq diff
  have le : D*(|u|+|v|) < 2*D*ε := by
    nlinarith only [mul_lt_mul_of_pos_left size hD]
  have close : 1+T ≤ 3*(1+t) := by linarith [(abs_le.mp hd).2]
  have lower := (k _ _ _ hT hw ((hb.trans_lt le).trans hη) (by linarith) hf).trans
    (mul_le_mul_of_nonneg_left close hL.le)
  have upper : |w| < 2*D*ε/(1+t) := by
    have heq : D*(2*ε/(1+t)) = 2*D*ε/(1+t) := by ring
    rw [← heq]
    exact hb.trans_lt (mul_lt_mul_of_pos_left sum hD)
  have cr : 1+t < 2*D*ε * |w|⁻¹ := by
    rw [← div_eq_mul_inv,lt_div_iff₀ hw]
    linarith [(lt_div_iff₀ ht1).mp upper]
  have b := mul_le_mul_of_nonneg_left lower (show 0 ≤ 2*D*ε by positivity)
  linarith only [b,cr,mul_lt_mul_of_pos_right hsmall ht1]

lemma thin_inj (hδ : 0 < δ) (hη : 0 < η) (hD : 0 < D) (hL : 0 < L)
    (h : Collision F δ D) (k : Separated F η L) {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ε < r ∧ InjOn (translate F) (thin ε) := by
  let ε := min (min (r/2) (δ/4)) (min (η/(4*D)) (min (1/(4*D)) (1/(12*D*L))))
  have he : 0 < ε := by unfold ε; positivity
  have er : ε ≤ r/2 := (min_le_left ..).trans (min_le_left ..)
  have ed : ε ≤ δ/4 := (min_le_left ..).trans (min_le_right ..)
  have et : ε ≤ η/(4*D) := (min_le_right ..).trans (min_le_left ..)
  have eo : ε ≤ 1/(4*D) := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have es : ε ≤ 1/(12*D*L) :=
    (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  rw [le_div_iff₀ (by positivity)] at et eo es
  have h₁ : 2*ε < δ := by linarith
  have h₂ : 2*D*ε < η := by linarith
  have h₃ : 2*D*ε < 1 := by linarith
  have h₄ : 2*D*ε*(3*L) < 1 := by linarith
  refine ⟨ε,he,by linarith,?_⟩
  rintro ⟨t,u⟩ ht ⟨s,v⟩ hs hc
  rcases le_total t s with a|a
  · exact ordered hD hL h k he h₁ h₂ h₃ h₄ ht hs a hc
  · exact (ordered hD hL h k he h₁ h₂ h₃ h₄ hs ht a hc.symm).symm

/-- The local inverse derivative bound gives both the needed area
estimate and a uniform scale on which the thin strip cannot be trapped. -/
theorem unbounded (hδ : 0 < δ) (hη : 0 < η) (hD : 0 < D) (hL : 0 < L)
    (h : Collision F δ D) (k : Separated F η L) {r : ℝ} (hr : 0 < r)
    {B : ℝ} (hf : Differentiable ℝ F)
    (lower : ∀ z : PairR, 0 ≤ z.1 → |z.2| ≤ r → ∀ v, ‖v‖ ≤ B * ‖fderiv ℝ F z v‖)
    (R : ℝ) : ∃ z : PairR, 1 ≤ z.1 ∧ |z.2| < r ∧ R < ‖F z‖ := by
  obtain ⟨ε,he,her,hi⟩ := thin_inj hδ hη hD hL h k hr
  have small (z : PairR) (hz : z ∈ thin ε) : 1 ≤ (shift z).1 ∧ |(shift z).2| < r := by
    simp only [shift,Prod.fst_add,Prod.snd_add,zero_add]
    exact ⟨by linarith [hz.1],(hz.2.trans_le (div_le_self he.le (by linarith [hz.1]))).trans her⟩
  have jac (z : PairR) (hz : z ∈ thin ε) :
      (1:ℝ)/2 ≤ |(fderiv ℝ (translate F) z).det| * B^2 := by
    rw [(translate_deriv (hf (shift z))).fderiv]
    apply jacobian
    intro v
    rw [ContinuousLinearMap.comp_apply,norm_planePair]
    exact lower (shift z) (zero_le_one.trans (small z hz).1) (small z hz).2.le v
  by_contra! trapped
  apply no_compact_strip he hi (fun z _ => (translate_deriv (hf (shift z))).differentiableAt)
    (w := fun _ => B^2) continuous_const jac (isCompact_closedBall 0 R)
  rintro _ ⟨z,hz,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right,translate,Function.comp_apply,norm_planePair]
  exact trapped (shift z) (small z hz).1 (small z hz).2

end AlmostFlat.Barrier
end

/-! Lift the second of two coincident short radial segments through
the chart at the first. Uniform derivative bounds keep the lift in the
strip up to the zero section. -/

noncomputable section
namespace AlmostFlat.Lifts
open AFModel Set Metric Filter Topology Rotation
variable {F : P → Plane} {c : Curve} {K : Set Plane} {g : MetricField} {a δ D A : ℝ}
  {I : Set ℝ} {f : ℝ → P}

lemma covers (ho : IsOpen I) (hi : (0:ℝ) ∈ I)
    (he : ∀ x ∈ closure I, x ∈ Icc (0:ℝ) 1 → x ∈ I) : Icc (0:ℝ) 1 ⊆ I := by
  intro t ht
  have hi' : 0 ∈ I ↔ t ∈ I := by
    refine isPreconnected_Icc.induction₂ (fun x y => (x ∈ I ↔ y ∈ I)) ?_
      (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h₁ => h₁.symm)
      (left_mem_Icc.mpr zero_le_one) ht
    intro x hx
    by_cases hh : x ∈ I
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hh)] with y hy using iff_of_true hh hy
    · have hn : x ∈ (closure I)ᶜ := fun e => hh (he _ e hx)
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds hn)] with y hy
      exact iff_of_false hh (fun e => hy (subset_closure e))
  exact hi'.mp hi

lemma collision (hg : hypotheses g K) (hc : completeGeodesic g K c) (ha : |a| = 1)
    (h : Chart g c a F δ D A) :
    ∃ r B : ℝ, 0 < r ∧ 0 < B ∧ Barrier.Collision F r B := by
  have hD := h.pos
  let B := D*D + 1
  have hB : 0 < B := by unfold B; positivity
  have hδ := h.width
  refine ⟨min (δ/2) (min δ 1 / B),B,lt_min (by positivity)
    (div_pos (lt_min hδ one_pos) hB),hB,?_⟩
  intro t u s v ht hs hδ' eq ne
  obtain ⟨hr,hb⟩ := lt_min_iff.mp hδ'
  have hv : |v| < δ/2 := by linarith [abs_nonneg u]
  have hu : |u| < δ := by linarith [abs_nonneg v]
  have small := lt_min_iff.mp ((lt_div_iff₀' hB).mp hb)
  let q (x : ℝ) : P := (s,(1-x)*v)
  have hq : ContDiff ℝ 2 q := by unfold q; fun_prop
  have he : F (t,u) = (F ∘ q) 0 := by simpa [q] using eq
  have hn : 0 ≤ D*(D*|v|) := by positivity
  have hs' : 0 ≤ s := by linarith
  obtain ⟨U,p,hp,hi,h0,cp,lip,_,mx⟩ := maximal hn h.smooth (h.smooth.comp hq)
    (op_band δ) (isOpen_Ioo (a := (-1:ℝ)) (b := 2)) (show (0:ℝ) ∈ Ioo (-1:ℝ) 2 by
      constructor <;> norm_num) (show (t,u) ∈ band δ from ⟨by linarith,hu⟩) he
    (h.inside le_rfl) (by
      intro V f hf x hx
      have hj : -1 < x ∧ x < 2 := hf.times hx
      have hr' : |(q x).2| ≤ δ := by
        change |(1-x)*v| ≤ δ
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right
          (show |1-x| ≤ 2 from abs_le.mpr ⟨by linarith [hj.2],by linarith [hj.1]⟩)
          (abs_nonneg v)).trans (by linarith)
      have hd : HasDerivAt q (0,-v) x := by
        simpa using (hasDerivAt_const x s).prodMk
          (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).mul_const v)
      have hdx := ((h.smooth.differentiable (by norm_num) (q x)).hasFDerivAt.comp_hasDerivAt x hd)
      have hz := hf.inside hx
      have hl := (h.est _ hz.1.le hz.2.le (deriv f x)).2.1
      rw [hf.velocity h.smooth _ hx,hdx.deriv] at hl
      apply hl.trans
      apply mul_le_mul_of_nonneg_left _ hD.le
      simpa [Prod.norm_def,Real.norm_eq_abs] using (h.est (q x) hs' hr' (0,-v)).1)
  have hb' (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      |(p x).1-t| ≤ B*(|u|+|v|) ∧ |(p x).2| ≤ B*(|u|+|v|) := by
    have l := lip x 0
    rw [h0,Prod.dist_eq,Real.dist_eq,Real.dist_eq,dist_zero_right,Real.norm_eq_abs,
      abs_of_nonneg hx.1] at l
    have h' := le_trans l (mul_le_of_le_one_right hn hx.2)
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp h'
    have hne : 0 ≤ D*D*|u| := by positivity
    unfold B
    constructor
    · nlinarith [abs_nonneg u, abs_nonneg v]
    · nlinarith [abs_nonneg v,abs_sub_abs_le_abs_sub (p x).2 u]
  have sub : Icc (0:ℝ) 1 ⊆ U := by
    apply covers hp.op hi
    intro x hx hx'
    obtain ⟨h₁,h₂⟩ := hb' x hx'
    exact mx _ hx ⟨by linarith [hx'.1],by linarith [hx'.2]⟩
      ⟨by linarith [(abs_le.mp h₁).1,small.2],h₂.trans_lt small.1⟩
  have h1 := sub (right_mem_Icc.mpr zero_le_one)
  have eq1 : F (p 1) = F (s,0) := by simpa [q] using hp.project 1 h1
  refine ⟨(p 1).1,(p 1).2,(hp.inside h1).1,abs_pos.mpr ?_,eq1,hb' 1 (right_mem_Icc.mpr zero_le_one)⟩
  intro ez
  have hh : p 1 = ((p 1).1,0) := Prod.ext rfl ez
  rw [hh,h.base,h.base] at eq1
  have eqs := mul_left_cancel₀ (show a ≠ 0 from abs_pos.mp (by rw [ha]; norm_num))
    (injective hg hc eq1)
  have eq' : p 1 = q 1 := by simpa [q,eqs] using hh
  have eu := lift_unique h.smooth isPreconnected_Icc cp.continuousOn hq.continuous.continuousOn
    (fun _ hx => h.inside le_rfl _ (hp.inside (sub hx)))
    (fun _ hx => hp.project _ (sub hx)) (right_mem_Icc.mpr zero_le_one) eq'
  exact ne (by simpa [q,h0] using eu (left_mem_Icc.mpr zero_le_one))

theorem unbounded (hg : hypotheses g K) (hc : completeGeodesic g K c) (ha : |a| = 1)
    (hb : BoundedTail c a) (h : Chart g c a F δ D A) : False := by
  obtain ⟨r,B,hr,hB,col⟩ := collision hg hc ha h
  obtain ⟨η,L,hη,hL,sep⟩ := separation hg hc ha hb h
  obtain ⟨C,hC⟩ := hb
  obtain ⟨z,ht,hw,hl⟩ := Barrier.unbounded hr hη hB hL col sep h.width
    (h.smooth.differentiable (by norm_num)) (fun z hz hu v => (h.est z hz hu v).2.1) (D*δ+C)
  have ht' := zero_le_one.trans ht
  exact hl.not_ge ((norm_le_norm_sub_add (F z) (c (a*z.1))).trans
    (add_le_add ((h.radial ht' hw.le).trans (mul_le_mul_of_nonneg_left hw.le h.pos.le)) (hC _ ht')))

end AlmostFlat.Lifts
end

noncomputable section
open AFModel Set Filter
open scoped Topology ContDiff
namespace AlmostFlat.Fermi
open Rotation
variable {g : MetricField} {K : Set Plane}

lemma frame_exists (hg : hypotheses g K) :
    ∃ F : Ends.Coframe g K, ∀ p ∉ K, ContDiffAt ℝ 2 F.A p := by
  obtain ⟨θ,hθ,he⟩ := potential hg
  refine ⟨coframe hg.1 θ hθ he,?_⟩
  intro p hp
  let W : Plane → Plane →L[ℝ] ℝ := fun y =>
    spin g 0 y • ContinuousLinearMap.proj 0 + spin g 1 y • ContinuousLinearMap.proj 1
  have hw : ContDiff ℝ ∞ W := ((smooth_spin hg.1 0).smul contDiff_const).add
    ((smooth_spin hg.1 1).smul contDiff_const)
  have hd (y : Plane) (hy : y ∉ K) : HasFDerivAt θ (W y) y := by
    suffices W y = fderiv ℝ θ y by rw [this]; exact ((hθ y hy).differentiableAt one_ne_zero).hasFDerivAt
    ext v
    have hv : v = v 0 • (Pi.single 0 1 : Plane) + v 1 • (Pi.single 1 1 : Plane) := by
      ext i; fin_cases i <;> simp
    conv_rhs => rw [hv,map_add,map_smul,map_smul]
    have hh (i : Axis) : fderiv ℝ θ y (Pi.single i 1) = spin g i y := he y hy i
    simp [W,hh,mul_comm]
  have hθ₂ : ContDiffAt ℝ 2 θ p :=
    (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr ⟨W,⟨Kᶜ,hg.2.2.1.isClosed.isOpen_compl.mem_nhds hp,
      hd⟩,hw.contDiffAt.of_le (by simp)⟩
  have row₂ {f h : Plane → ℝ} (hf : ContDiffAt ℝ 2 f p)
      (hh : ContDiffAt ℝ 2 h p) (v : Plane) : ContDiffAt ℝ 2 (row g f h v) p := by
    have hle : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have ha : ContDiffAt ℝ 2 (A g) p := (hg.1.1 0 0).contDiffAt.of_le hle
    have hb : ContDiffAt ℝ 2 (B g) p := (hg.1.1 0 1).contDiffAt.of_le hle
    have hv : ContDiffAt ℝ 2 (vol g) p := (smooth_vol hg.1).contDiffAt.of_le hle
    have hn : ContDiffAt ℝ 2 (num g f h v) p :=
      (hf.mul ((ha.mul contDiffAt_const).add (hb.mul contDiffAt_const))).add
        (hh.mul (hv.mul contDiffAt_const))
    exact hn.div ((smooth_root hg.1).contDiffAt.of_le hle) (root_pos hg.1 p).ne'
  have hc := row₂ hθ₂.cos hθ₂.sin.neg
  have hs := row₂ hθ₂.sin hθ₂.cos
  change ContDiffAt ℝ 2 (frame g θ) p
  exact ((((hc _).smul contDiffAt_const).add ((hc _).smul contDiffAt_const)).add
    ((hs _).smul contDiffAt_const)).add ((hs _).smul contDiffAt_const)

end AlmostFlat.Fermi
end

noncomputable section
open AFModel Set Filter
open scoped Topology ContDiff
namespace AlmostFlat.Fermi

abbrev Base := Plane × Plane × Plane
abbrev S := Base × ℝ
abbrev Field := S → Plane
abbrev Dir := S → S
variable {g : MetricField} {K : Set Plane}

def flowB (g : MetricField) (b : Base) : Base :=
  (b.2.1, -connection g b.1 b.2.1 b.2.1, -connection g b.1 b.2.1 b.2.2)

def T (g : MetricField) (x : S) : S := (flowB g x.1, 0)
def R (_ : S) : S := (0,1)

/-- Second-order normal geodesic jet. -/
def E (g : MetricField) (x : S) : Plane :=
  x.1.1 + x.2 • x.1.2.2 - (x.2^2/2) • connection g x.1.1 x.1.2.2 x.1.2.2

def d (X : Dir) (V : Field) (x : S) := fderiv ℝ V x (X x)
def cov (g : MetricField) (X : Dir) (V : Field) (x : S) :=
  d X V x + connection g (E g x) (d X (E g) x) (V x)

variable {X : Dir} {V : Field}
lemma smooth_conn {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (hg : riemannian g) {p v w : U → Plane}
    (hp : ContDiff ℝ ∞ p) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun x => connection g (p x) (v x) (w x)) := by
  unfold connection
  refine contDiff_pi.mpr (fun k => ContDiff.sum (fun i _ => ContDiff.sum (fun j _ => ?_)))
  exact (((smooth_christoffel hg k i j).comp hp).mul (contDiff_pi.mp hv i)).mul
    (contDiff_pi.mp hw j)

lemma smooth_flow (hg : riemannian g) : ContDiff ℝ ∞ (flowB g) := by
  have hp : ContDiff ℝ ∞ (fun b : Base => b.1) := contDiff_fst
  have hv : ContDiff ℝ ∞ (fun b : Base => b.2.1) := contDiff_fst.comp contDiff_snd
  have hn : ContDiff ℝ ∞ (fun b : Base => b.2.2) := contDiff_snd.comp contDiff_snd
  exact hv.prodMk ((smooth_conn hg hp hv hv).neg.prodMk (smooth_conn hg hp hv hn).neg)

lemma smooth_T (hg : riemannian g) : ContDiff ℝ ∞ (T g) :=
  ((smooth_flow hg).comp contDiff_fst).prodMk contDiff_const

lemma smooth_R : ContDiff ℝ ∞ R := contDiff_const

lemma smooth_E (hg : riemannian g) : ContDiff ℝ ∞ (E g) := by
  have hp : ContDiff ℝ ∞ (fun b : S => b.1.1) := contDiff_fst.comp contDiff_fst
  have hn : ContDiff ℝ ∞ (fun b : S => b.1.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  have hr : ContDiff ℝ ∞ (fun b : S => b.2) := contDiff_snd
  exact (hp.add (hr.smul hn)).sub (((hr.pow 2).div_const 2).smul (smooth_conn hg hp hn hn))

lemma smooth_d (hX : ContDiff ℝ ∞ X) (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (d X V) :=
  (contDiff_infty_iff_fderiv.mp hV).2.clm_apply hX

lemma smooth_cov (hg : riemannian g) (hX : ContDiff ℝ ∞ X) (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (cov g X V) :=
  (smooth_d hX hV).add (smooth_conn hg (smooth_E hg) (smooth_d hX (smooth_E hg)) hV)

lemma dr (hV : ContDiff ℝ ∞ V) (b : Base) (r : ℝ) :
    HasDerivAt (fun u : ℝ => V (b,u)) (d R V (b,r)) r :=
  ((hV.differentiable (by simp) (b,r)).hasFDerivAt).comp_hasDerivAt r
    ((hasDerivAt_const r b).prodMk (hasDerivAt_id' r))

lemma dt0 (hV : ContDiff ℝ ∞ V) (b : Base) :
    d (T g) V (b,0) = fderiv ℝ (fun b => V (b,0)) b (flowB g b) := by
  have he : HasFDerivAt (fun b : Base => (b,(0:ℝ))) ((ContinuousLinearMap.id ℝ Base).prod 0) b :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have hh := ((hV.differentiable (by simp) (b,0)).hasFDerivAt.comp b he).fderiv
  change _ = fderiv ℝ (V ∘ fun b => (b,0)) b _
  rw [hh]
  rfl

@[simp] lemma E0 (g : MetricField) (b : Base) : E g (b,0) = b.1 := by simp [E]
lemma Et0 (hg : riemannian g) (b : Base) : d (T g) (E g) (b,0) = b.2.1 := by
  have hd : fderiv ℝ (fun b : Base => b.1) b = ContinuousLinearMap.fst ℝ Plane (Plane × Plane) :=
    (ContinuousLinearMap.fst ℝ Plane (Plane × Plane)).hasFDerivAt.fderiv
  rw [dt0 (smooth_E hg),funext (E0 g),hd]
  rfl

lemma Er (hg : riemannian g) (b : Base) (r : ℝ) :
    d R (E g) (b,r) = b.2.2 - r • connection g b.1 b.2.2 b.2.2 := by
  have e : HasDerivAt (fun u : ℝ => u^2/2) r r := by
    apply (((hasDerivAt_id' r).pow 2).div_const (2:ℝ)).congr_deriv
    ring
  have h := (((hasDerivAt_id' r).smul_const b.2.2).const_add b.1).sub
    (e.smul_const (connection g b.1 b.2.2 b.2.2))
  simpa only [one_smul] using (dr (smooth_E hg) b r).unique h

lemma Er0 (hg : riemannian g) (b : Base) : d R (E g) (b,0) = b.2.2 := by
  simp [Er hg]

lemma rr0 (hg : riemannian g) (b : Base) : cov g R (d R (E g)) (b,0) = 0 := by
  have h := ((hasDerivAt_id' (0:ℝ)).smul_const (connection g b.1 b.2.2 b.2.2)).const_sub b.2.2
  have hh := dr (smooth_d smooth_R (smooth_E hg)) b 0
  rw [funext (Er hg b)] at hh
  unfold cov
  rw [hh.unique h,Er0 hg,E0,one_smul,neg_add_cancel]

lemma tr0 (hg : riemannian g) (b : Base) : cov g (T g) (d R (E g)) (b,0) = 0 := by
  let L := (ContinuousLinearMap.snd ℝ Plane Plane).comp
    (ContinuousLinearMap.snd ℝ Plane (Plane × Plane))
  have hd : fderiv ℝ (fun b : Base => b.2.2) b = L := L.hasFDerivAt.fderiv
  unfold cov
  rw [dt0 (smooth_d smooth_R (smooth_E hg)),funext (Er0 hg),hd,Et0 hg,Er0 hg,E0]
  exact neg_add_cancel (connection g b.1 b.2.1 b.2.2)

lemma tt0 (hg : riemannian g) (b : Base) : cov g (T g) (d (T g) (E g)) (b,0) = 0 := by
  let L := (ContinuousLinearMap.fst ℝ Plane Plane).comp
    (ContinuousLinearMap.snd ℝ Plane (Plane × Plane))
  have hd : fderiv ℝ (fun b : Base => b.2.1) b = L := L.hasFDerivAt.fderiv
  unfold cov
  rw [dt0 (smooth_d (smooth_T hg) (smooth_E hg)),funext (Et0 hg),hd,Et0 hg,E0]
  exact neg_add_cancel (connection g b.1 b.2.1 b.2.1)

lemma comm (hg : riemannian g) {x : S} (hV : ContDiffAt ℝ 2 V x) :
    d R (d (T g) V) x = d (T g) (d R V) x := by
  have hD : DifferentiableAt ℝ (fderiv ℝ V) x :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have e : fderiv ℝ (T g) x (R x) = 0 := by
    have h := (((smooth_T hg).differentiable (by simp) x).hasFDerivAt).comp_hasDerivAt x.2
      ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))
    exact h.unique (hasDerivAt_const x.2 (flowB g x.1, (0:ℝ)))
  have e' : fderiv ℝ R x = 0 := fderiv_const_apply _
  unfold d
  rw [fderiv_clm_apply hD ((smooth_T hg).differentiable (by simp) x),
    fderiv_clm_apply hD (smooth_R.differentiable (by simp) x)]
  simp only [add_apply,ContinuousLinearMap.comp_apply,e,e',ContinuousLinearMap.flip_apply,
    map_zero,zero_apply,zero_add]
  exact (hV.isSymmSndFDerivAt (by simp)).eq _ _

lemma rt (hg : riemannian g) :
    cov g R (d (T g) (E g)) = cov g (T g) (d R (E g)) := by
  funext x
  unfold cov
  have h : ContDiffAt ℝ 2 (E g) x := (smooth_E hg).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [comm hg h,Ends.torsion hg]

end AlmostFlat.Fermi
end

noncomputable section
open AFModel Set Filter
open scoped Topology ContDiff
namespace AlmostFlat.Fermi
variable {g : MetricField} {K : Set Plane} {V : Field}

def viewed (F : Ends.Coframe g K) (V : Field) (x : S) := F.A (E g x) (V x)

lemma inter (hg : riemannian g) (F : Ends.Coframe g K) (hV : ContDiff ℝ ∞ V)
    (X : Dir) (x : S) (hx : E g x ∉ K) :
    d X (viewed F V) x = viewed F (cov g X V) x := by
  have he := (smooth_E hg).differentiable (by simp) x
  have hf := (F.smooth _ hx).differentiableAt one_ne_zero
  have hv := hV.differentiable (by simp) x
  change (fderiv ℝ (fun y => (F.A ∘ E g) y (V y)) x) (X x) = _
  rw [fderiv_clm_apply (hf.comp x he) hv, fderiv_comp _ hf he]
  simp only [Function.comp_apply,viewed,cov,d,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    F.rule (E g x) hx,map_add]

lemma cov_comm (hg : hypotheses g K) (hV : ContDiff ℝ ∞ V) (x : S) (hx : E g x ∉ K) :
    cov g R (cov g (T g) V) x = cov g (T g) (cov g R V) x := by
  obtain ⟨F,hF⟩ := frame_exists hg
  have hs : ContDiffAt ℝ 2 (viewed F V) x :=
    ((hF _ hx).comp x ((smooth_E hg.1).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))).clm_apply
      (hV.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  have he (X : Dir) : d X (viewed F V) =ᶠ[𝓝 x] viewed F (cov g X V) := by
    filter_upwards [(smooth_E hg.1).continuous.continuousAt
      (hg.2.2.1.isClosed.isOpen_compl.mem_nhds hx)] with y hy
    exact inter hg.1 F hV X y hy
  apply (F.invertible hg.1 hx).injective
  change viewed F _ x = viewed F _ x
  rw [← inter hg.1 F (smooth_cov hg.1 (smooth_T hg.1) hV) R x hx,
      ← inter hg.1 F (smooth_cov hg.1 smooth_R hV) (T g) x hx]
  unfold d
  rw [← (he _).fderiv_eq, ← (he _).fderiv_eq]
  exact comm hg.1 hs

lemma conn_zero (g : MetricField) (p u : Plane) : connection g p u 0 = 0 := by
  ext i; simp [connection]

lemma zero_T (hg : hypotheses g K) (hv : ContDiff ℝ ∞ V)
    (h0 : ∀ b : Base, b.1 ∉ K → V (b,0) = 0) (b : Base) (hb : b.1 ∉ K) :
    cov g (T g) V (b,0) = 0 := by
  have he : (fun y => V (y,0)) =ᶠ[𝓝 b] (fun _ => 0) := by
    filter_upwards [continuous_fst.continuousAt
      (hg.2.2.1.isClosed.isOpen_compl.mem_nhds hb)] with y hy
    exact h0 y hy
  unfold cov
  rw [dt0 hv,he.fderiv_eq,fderiv_const_apply,h0 b hb,conn_zero,zero_apply,add_zero]

def tt (g : MetricField) := cov g (T g) (d (T g) (E g))
def tr (g : MetricField) := cov g (T g) (d R (E g))
def rr (g : MetricField) := cov g R (d R (E g))

lemma sm_tt (hg : riemannian g) : ContDiff ℝ ∞ (tt g) :=
  smooth_cov hg (smooth_T hg) (smooth_d (smooth_T hg) (smooth_E hg))
lemma sm_tr (hg : riemannian g) : ContDiff ℝ ∞ (tr g) :=
  smooth_cov hg (smooth_T hg) (smooth_d smooth_R (smooth_E hg))
lemma sm_rr (hg : riemannian g) : ContDiff ℝ ∞ (rr g) :=
  smooth_cov hg smooth_R (smooth_d smooth_R (smooth_E hg))

lemma rt₁ (hg : hypotheses g K) (b : Base) (hb : b.1 ∉ K) :
    cov g R (tr g) (b,0) = 0 := by
  unfold tr
  rw [cov_comm hg (smooth_d smooth_R (smooth_E hg.1)) _ (by rwa [E0])]
  exact zero_T hg (sm_rr hg.1) (fun y _ => rr0 hg.1 y) b hb

lemma tt₁ (hg : hypotheses g K) (b : Base) (hb : b.1 ∉ K) :
    cov g R (tt g) (b,0) = 0 := by
  unfold tt
  rw [cov_comm hg (smooth_d (smooth_T hg.1) (smooth_E hg.1)) _ (by rwa [E0]),rt hg.1]
  exact zero_T hg (sm_tr hg.1) (fun y _ => tr0 hg.1 y) b hb

lemma tt₂ (hg : hypotheses g K) (b : Base) (hb : b.1 ∉ K) :
    cov g R (cov g R (tt g)) (b,0) = 0 := by
  have he : cov g R (tt g) =ᶠ[𝓝 (b,0)] cov g (T g) (tr g) := by
    have hh : E g (b,0) ∈ Kᶜ := by rwa [E0]
    filter_upwards [(smooth_E hg.1).continuous.continuousAt
      (hg.2.2.1.isClosed.isOpen_compl.mem_nhds hh)] with x hx
    unfold tt tr
    rw [cov_comm hg (smooth_d (smooth_T hg.1) (smooth_E hg.1)) _ hx,rt hg.1]
  have hc : cov g R (cov g R (tt g)) (b,0) = cov g R (cov g (T g) (tr g)) (b,0) := by
    conv_lhs => rw [cov,d,he.fderiv_eq,he.self_of_nhds]
    rfl
  rw [hc,cov_comm hg (sm_tr hg.1) _ (by rwa [E0])]
  exact zero_T hg (smooth_cov hg.1 smooth_R (sm_tr hg.1)) (rt₁ hg) b hb

lemma dR0 {b : Base} (h0 : V (b,0) = 0) (h1 : cov g R V (b,0) = 0) :
    d R V (b,0) = 0 := by
  rwa [cov,h0,conn_zero,add_zero] at h1

lemma second_dR0 (hg : riemannian g) (hV : ContDiff ℝ ∞ V) {b : Base}
    (h0 : V (b,0) = 0) (h1 : cov g R V (b,0) = 0)
    (h2 : cov g R (cov g R V) (b,0) = 0) : d R (d R V) (b,0) = 0 := by
  let U := fun x => connection g (E g x) (d R (E g) x) (V x)
  have hh := dr hV b 0
  rw [dR0 h0 h1] at hh
  have hu : HasDerivAt (fun r : ℝ => U (b,r)) 0 0 := by
    refine hasDerivAt_pi.mpr ?_
    intro k
    let c (i j : Axis) : S → ℝ := fun x =>
      christoffel g k i j (E g x) * d R (E g) x i
    have e (i j : Axis) : HasDerivAt (fun r : ℝ => c i j (b,r) * V (b,r) j) 0 0 := by
      have hs : ContDiff ℝ ∞ (c i j) := ((smooth_christoffel hg _ _ _).comp (smooth_E hg)).mul
        (contDiff_pi.mp (smooth_d smooth_R (smooth_E hg)) i)
      have h := (((hs.differentiable (by simp) (b,0)).hasFDerivAt).comp_hasDerivAt 0
        ((hasDerivAt_const 0 b).prodMk (hasDerivAt_id' 0))).mul (hasDerivAt_pi.mp hh j)
      simpa only [Function.comp_apply,h0,Pi.zero_apply,mul_zero,zero_add] using! h
    simp only [U,connection,Fin.sum_univ_two,Pi.zero_apply]
    simpa only [zero_add] using! ((e 0 0).add (e 0 1)).add ((e 1 0).add (e 1 1))
  have h := dr (smooth_cov hg smooth_R hV) b 0
  rw [dR0 h1 h2] at h
  exact (add_zero _).symm.trans (((dr (smooth_d smooth_R hV) b 0).add hu).unique h)

theorem jets (hg : hypotheses g K) (b : Base) (hb : b.1 ∉ K) :
    tt g (b,0) = 0 ∧ d R (tt g) (b,0) = 0 ∧ d R (d R (tt g)) (b,0) = 0 ∧
    tr g (b,0) = 0 ∧ d R (tr g) (b,0) = 0 ∧ rr g (b,0) = 0 :=
  ⟨tt0 hg.1 b,dR0 (V := tt g) (tt0 hg.1 b) (tt₁ hg b hb),
   second_dR0 hg.1 (sm_tt hg.1) (tt0 hg.1 b) (tt₁ hg b hb) (tt₂ hg b hb),
   tr0 hg.1 b,dR0 (V := tr g) (tr0 hg.1 b) (rt₁ hg b hb),rr0 hg.1 b⟩
end AlmostFlat.Fermi
end

noncomputable section
open AFModel Set Filter Metric
open scoped Topology ContDiff
namespace AlmostFlat.Fermi
variable {g : MetricField} {K : Set Plane} {V : Field}

lemma radial (hv : ContDiff ℝ ∞ V) {b : Base} (h0 : V (b,0) = 0)
    {r C : ℝ} (h : ∀ s : ℝ, |s| ≤ |r| → ‖d R V (b,s)‖ ≤ C) :
    ‖V (b,r)‖ ≤ C * |r| := by
  have h₁ : (0:ℝ) ∈ closedBall (0 : ℝ) |r| := mem_closedBall_self (abs_nonneg _)
  have h₂ : r ∈ closedBall (0 : ℝ) |r| := by simp [mem_closedBall]
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s (_ : s ∈ closedBall (0:ℝ) |r|) => (dr hv b s).differentiableAt) (C := C)
    (fun s hs => by rw [(dr hv b s).deriv]; exact h s (by simpa [mem_closedBall] using hs))
    (convex_closedBall _ _) h₁ h₂
  simpa [h0] using hm

lemma cubic (hv : ContDiff ℝ ∞ V) {b : Base} (h0 : V (b,0) = 0)
    (h1 : d R V (b,0) = 0) (h2 : d R (d R V) (b,0) = 0) {C r : ℝ} (hc : 0 ≤ C)
    (h : ∀ s : ℝ, |s| ≤ |r| → ‖d R (d R (d R V)) (b,s)‖ ≤ C) :
    ‖V (b,r)‖ ≤ C * |r|^3 := by
  have hh := smooth_d smooth_R hv
  rw [pow_succ, pow_two,← mul_assoc,← mul_assoc]
  apply radial hv h0
  intro s hs
  refine (radial hh h1 (C := C * |r|) ?_).trans (mul_le_mul_of_nonneg_left hs (by positivity))
  intro z hz
  exact (radial (smooth_d smooth_R hh) h2 (fun y hy => h y (hy.trans (hz.trans hs)))).trans
    (mul_le_mul_of_nonneg_left (hz.trans hs) hc)

abbrev Param := ℝ × ℝ

def jac (g : MetricField) (x : S) (v : Param) :=
  v.1 • d (T g) (E g) x + v.2 • d R (E g) x

def acceleration (g : MetricField) (x : S) (v : Param) :=
  (v.1^2) • tt g x + (2*v.1*v.2) • tr g x + (v.2^2) • rr g x

theorem accel_bound (hg : hypotheses g K) {U : Set Base} (hU : IsCompact U) :
    ∃ A : ℝ, 0 < A ∧ ∀ b ∈ U, b.1 ∉ K → ∀ r : ℝ, |r| ≤ 1 → ∀ v : Param,
      ‖acceleration g (b,r) v‖ ≤ A * (|r|^3 * |v.1|^2 + |r| * |v.1| * |v.2| + |v.2|^2) := by
  have hs := hU.prod (isCompact_closedBall (0:ℝ) 1)
  obtain ⟨A,hA⟩ := hs.exists_bound_of_continuousOn (smooth_d smooth_R (smooth_d smooth_R
    (smooth_d smooth_R (sm_tt hg.1)))).continuous.continuousOn
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn
    (smooth_d smooth_R (sm_tr hg.1)).continuous.continuousOn
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn (sm_rr hg.1).continuous.continuousOn
  let M := max 1 (max A (max (2*B) C))
  have hm : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have ha : A ≤ M := by unfold M; grind
  have hb : 2*B ≤ M := by unfold M; grind
  have hc : C ≤ M := by unfold M; grind
  refine ⟨M,hm,?_⟩
  intro b hbu hp r hr v
  obtain ⟨t0,t1,t2,u0,-,_⟩ := jets hg b hp
  have hh (s : ℝ) (hs : |s| ≤ |r|) : (b,s) ∈ U ×ˢ closedBall (0:ℝ) 1 :=
    ⟨hbu,by simpa [mem_closedBall] using hs.trans hr⟩
  have hhA := cubic (sm_tt hg.1) t0 t1 t2 hm.le (fun s h => (hA _ (hh s h)).trans ha)
  have hhB := radial (sm_tr hg.1) u0 (fun s h => hB _ (hh s h))
  have hhC := (hC _ (hh _ le_rfl)).trans hc
  calc
    ‖acceleration g (b,r) v‖ ≤
        (‖(v.1^2) • tt g (b,r)‖ + ‖(2*v.1*v.2) • tr g (b,r)‖) + ‖(v.2^2) • rr g (b,r)‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ |v.1|^2 * (M * |r|^3) + (2 * |v.1| * |v.2|) * (B * |r|) + |v.2|^2 * M := by
      rw [norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_pow,abs_pow,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      gcongr
    _ ≤ _ := by
      linear_combination |v.1| * |v.2| * |r| * hb

end AlmostFlat.Fermi
end

noncomputable section
open AFModel Set Filter Metric
open scoped Topology ContDiff
namespace AlmostFlat.Fermi
variable {g : MetricField} {K : Set Plane} {c : Curve}

def axes (b : Base) (v : Param) := v.1 • b.2.1 + v.2 • b.2.2
def orth (g : MetricField) (e : ℝ) (b : Base) : Prop :=
  ∀ v : Param, form g b.1 (axes b v) (axes b v) = e * (v.1^2 + v.2^2)

lemma lift (hg : hypotheses g K) (hc : completeGeodesic g K c)
    {a : ℝ} (ha : |a| = 1) :
    ∃ (b : ℝ → Base) (e : ℝ), 0 < e ∧ (∀ t, (b t).1 = c (a*t)) ∧
      (∀ t, HasDerivAt b (flowB g (b t)) t) ∧ ∀ t, orth g e (b t) := by
  obtain ⟨F⟩ := Rotation.parallel_frame hg
  let p : Curve := fun t => c (a*t)
  let u : Curve := fun t => a • deriv c (a*t)
  let w := a • F.velocity c
  have hw : w ≠ 0 := smul_ne_zero (by intro he; simp [he] at ha) (F.nonzero hg.1 hc)
  let w' : Plane := ![-w 1, w 0]
  let n : Curve := fun t => (F.A (p t)).inverse w'
  have hp (t : ℝ) : p t ∉ K := (hc.2 _).1
  have hp' : ContDiff ℝ 1 p := (hc.1.of_le (by norm_num)).comp (contDiff_const.mul contDiff_id)
  have hn' : ContDiff ℝ 1 n := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    exact ((F.invertible hg.1 (hp t)).contDiffAt_map_inverse.comp t
      ((F.smooth (p t) (hp t)).comp t hp'.contDiffAt)).clm_apply contDiffAt_const
  have hf (t : ℝ) : HasDerivAt (fun t => a*t) a t := by
    simpa using (hasDerivAt_id' t).const_mul a
  have dp (t : ℝ) : HasDerivAt p (u t) t :=
    (hc.1.differentiable (by norm_num) (a*t)).hasDerivAt.scomp t (hf t)
  have du (t : ℝ) : HasDerivAt u (-connection g (p t) (u t) (u t)) t := by
    have hu' : ContDiff ℝ 1 (deriv c) := ContDiff.deriv' hc.1
    have he := ((hu'.differentiable one_ne_zero (a*t)).hasDerivAt.scomp t (hf t)).const_smul a
    rw [eq_neg_of_add_eq_zero_left (hc.2 (a*t)).2.2, smul_neg,smul_neg,← conn_scale] at he
    exact he
  have hn (t : ℝ) : F.A (p t) (n t) = w' := (F.invertible hg.1 (hp t)).self_apply_inverse _
  have hu (t : ℝ) : F.A (p t) (u t) = w := by
    unfold p u w
    rw [map_smul,F.constant_velocity hc]
  let e := w 0 ^ 2 + w 1 ^ 2
  have he : 0 < e := by
    by_contra! h
    unfold e at h
    apply hw
    ext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (w 0),sq_nonneg (w 1)]
  refine ⟨fun t => (p t,u t,n t),e,he,fun _ => rfl,?_,?_⟩
  · intro t
    have hd : deriv p t = u t := (dp t).deriv
    have hh := (F.along hp' hn' (hp t)).deriv
    rw [show (fun t => F.A (p t) (n t)) = (fun _ => w') from funext hn,deriv_const,hd] at hh
    have h0 : deriv n t + connection g (p t) (u t) (n t) = 0 :=
      (F.invertible hg.1 (hp t)).injective (hh.symm.trans (map_zero _).symm)
    have hd' := (hn'.differentiable one_ne_zero t).hasDerivAt
    rw [eq_neg_of_add_eq_zero_left h0] at hd'
    exact (dp t).prodMk ((du t).prodMk hd')
  · intro t v
    change form g (p t) (v.1 • u t + v.2 • n t) (v.1 • u t + v.2 • n t) = _
    rw [F.metric _ (hp t),map_add,map_smul _ v.1 (u t),map_smul _ v.2 (n t),hu,hn]
    simp [w',e]
    ring

lemma orth_closed (hg : riemannian g) (e : ℝ) : IsClosed {b : Base | orth g e b} := by
  unfold orth
  rw [ofPred_forall]
  apply isClosed_iInter
  intro v
  have h1 : Continuous (fun b : Base => b.2.1) := continuous_fst.comp continuous_snd
  have h2 : Continuous (fun b : Base => b.2.2) := continuous_snd.comp continuous_snd
  have hx : Continuous (fun b : Base => axes b v) := (h1.const_smul v.1).add (h2.const_smul v.2)
  exact isClosed_eq ((energy_cont hg).comp (continuous_fst.prodMk hx)) continuous_const

def states (g : MetricField) (e B : ℝ) : Set Base :=
  {b | ‖b.1‖ ≤ B ∧ orth g e b}

lemma states_compact (hg : riemannian g) (e B : ℝ) : IsCompact (states g e B) := by
  obtain ⟨m,M,hm,-,hh⟩ := elliptic hg B
  let L := √(e/m)
  have h := (isCompact_closedBall (0 : Plane) B).prod
    ((isCompact_closedBall (0 : Plane) L).prod (isCompact_closedBall (0 : Plane) L))
  refine h.of_isClosed_subset ((isClosed_le continuous_fst.norm continuous_const).inter
    (orth_closed hg e)) ?_
  intro b hb
  have h0 (v : Plane) (h : form g b.1 v v = e) : v ∈ closedBall (0:Plane) L := by
    rw [mem_closedBall,dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hm,mul_comm,← h]
    exact (hh _ hb.1 v).1
  exact ⟨by simpa [mem_closedBall] using hb.1,
    h0 _ (by simpa [axes] using hb.2 (1,0)),
    h0 _ (by simpa [axes] using hb.2 (0,1))⟩

lemma effective (hg : riemannian g) {e B : ℝ} (he : 0 < e)
    {b : Base} (hb : b ∈ states g e B) {v : Param} (hv : ‖v‖ = 1) :
    0 < ‖jac g (b,0) v‖ := by
  rw [jac,Et0 hg,Er0 hg]
  apply norm_pos_iff.mpr
  intro h
  have hh := hb.2 v
  rw [show axes b v = 0 from h] at hh
  have h0 : v.1^2 + v.2^2 = 0 := by
    apply (mul_eq_zero.mp (show e * (v.1^2 + v.2^2) = 0 by rw [← hh]; simp [form])).resolve_left he.ne'
  have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.2]
  have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1]
  simp [Prod.norm_def,h1,h2] at hv

end AlmostFlat.Fermi
end

noncomputable section
open AFModel Set Filter Metric
open scoped Topology ContDiff
namespace AlmostFlat.Fermi
variable {g : MetricField}

lemma jac_cont (hg : riemannian g) : Continuous (fun z : S × Param => jac g z.1 z.2) := by
  have he := smooth_E hg
  have h1 : Continuous (fun z : S × Param => z.2.1) := continuous_fst.comp continuous_snd
  have h2 : Continuous (fun z : S × Param => z.2.2) := continuous_snd.comp continuous_snd
  exact (h1.smul ((smooth_d (smooth_T hg) he).continuous.comp continuous_fst)).add
    (h2.smul ((smooth_d smooth_R he).continuous.comp continuous_fst))

lemma jac_scale (g : MetricField) (x : S) (v : Param) (a : ℝ) :
    jac g x (a • v) = a • jac g x v := by
  simp only [jac,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_smul,smul_add]

set_option maxHeartbeats 500000 in
lemma jac_bounds (hg : riemannian g) {e : ℝ} (he : 0 < e) (B : ℝ) :
    ∃ δ D : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < D ∧ ∀ b ∈ states g e B, ∀ r : ℝ, |r| ≤ δ →
      ∀ v : Param, ‖jac g (b,r) v‖ ≤ D * ‖v‖ ∧ ‖v‖ ≤ D * ‖jac g (b,r) v‖ := by
  let U := states g e B
  have hu : IsCompact U := states_compact hg e B
  let C := sphere (0 : Param) 1
  have hc : IsCompact C := isCompact_sphere _ _
  let f := fun z : S × Param => ‖jac g z.1 z.2‖
  have hf : Continuous f := (jac_cont hg).norm
  let W := (U ×ˢ ({0} : Set ℝ)) ×ˢ C
  have hw : IsCompact W := (hu.prod isCompact_singleton).prod hc
  have hp (z : S × Param) (hz : z ∈ W) : 0 < f z := by
    rcases z with ⟨⟨b,r⟩,v⟩
    have hr : r = 0 := hz.1.2
    subst r
    exact effective hg he hz.1.1 (by simpa [C] using hz.2)
  obtain ⟨m,hm,hl⟩ := positive_min hw hf.continuousOn hp
  obtain ⟨s,hs,hns⟩ := hw.exists_thickening_subset_open
    (isOpen_lt (continuous_const (y := m/2)) hf)
    (fun z hz => (half_lt_self hm).trans_le (hl z hz))
  obtain ⟨M,hM⟩ := ((hu.prod (isCompact_closedBall (0:ℝ) 1)).prod hc).exists_bound_of_continuousOn
    (jac_cont hg).continuousOn
  let δ := min 1 (s/2)
  let D := max M (m/2)⁻¹
  have hd : 0 < D := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hδ : δ ≤ 1 := min_le_left _ _
  refine ⟨δ,D,lt_min one_pos (half_pos hs),hδ,hd,?_⟩
  intro b hb r hr v
  by_cases hv : v = 0
  · simp [hv,jac]
  let w := ‖v‖⁻¹ • v
  have hw' : w ∈ C := by simp [C,w,norm_smul, norm_ne_zero_iff.mpr hv]
  have near : ((b,r),w) ∈ thickening s W := by
    refine mem_thickening_iff.mpr ⟨((b,0),w),⟨⟨hb,rfl⟩,hw'⟩,?_⟩
    have h : |r| < s := (hr.trans (min_le_right _ _)).trans_lt (half_lt_self hs)
    simp [Prod.dist_eq,h]
  have lo : m/2 < ‖jac g (b,r) w‖ := hns near
  have hi : ‖jac g (b,r) w‖ ≤ M :=
    hM ((b,r),w) ⟨⟨hb,by simpa [mem_closedBall] using hr.trans hδ⟩,hw'⟩
  have lo' : 1 ≤ D * ‖jac g (b,r) w‖ := by
    have he : (1:ℝ) = (m/2)⁻¹ * (m/2) := (inv_mul_cancel₀ (half_pos hm).ne').symm
    exact he.trans_le (mul_le_mul (le_max_right M _) lo.le (half_pos hm).le hd.le)
  have heq : ‖jac g (b,r) v‖ = ‖v‖ * ‖jac g (b,r) w‖ := by
    have hv' : ‖v‖ • w = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) _
    conv_lhs => rw [← hv',jac_scale,norm_smul,Real.norm_eq_abs,abs_norm]
  rw [heq, mul_comm D ‖v‖,mul_left_comm D]
  exact ⟨mul_le_mul_of_nonneg_left (hi.trans (le_max_left _ _)) (norm_nonneg _),
    le_mul_of_one_le_right (norm_nonneg _) lo'⟩
end AlmostFlat.Fermi
end

noncomputable section
open AFModel Set Filter Metric
open scoped Topology ContDiff
namespace AlmostFlat.Fermi
variable {g : MetricField} {K : Set Plane} {c : Curve} {b : ℝ → Base}

def follows (g : MetricField) (b : ℝ → Base) : Prop := ∀ t, HasDerivAt b (flowB g (b t)) t

lemma smooth_base (hg : riemannian g) (hb : follows g b) : ContDiff ℝ 2 b := by
  have hd : Differentiable ℝ b := fun t => (hb t).differentiableAt
  have e : deriv b = flowB g ∘ b := funext fun t => (hb t).deriv
  have h1 : ContDiff ℝ 1 b := contDiff_one_iff_deriv.mpr
    ⟨hd,e.symm ▸ (smooth_flow hg).continuous.comp hd.continuous⟩
  apply (contDiff_succ_iff_deriv (n := 1)).mpr
  refine ⟨hd,by simp,?_⟩
  rw [e]
  exact ((smooth_flow hg).of_le (by simp)).comp h1

def liftMap (b : ℝ → Base) (z : Param) := (b z.1,z.2)
def chartMap (g : MetricField) (b : ℝ → Base) : Param → Plane := E g ∘ liftMap b

lemma smooth_liftMap (hg : riemannian g) (hb : follows g b) :
    ContDiff ℝ 2 (liftMap b) :=
  ((smooth_base hg hb).comp contDiff_fst).prodMk contDiff_snd

lemma smooth_chart (hg : riemannian g) (hb : follows g b) :
    ContDiff ℝ 2 (chartMap g b) :=
  ((smooth_E hg).of_le (WithTop.coe_le_coe.mpr le_top)).comp (smooth_liftMap hg hb)

lemma lift_deriv (hb : follows g b) (z v : Param) :
    fderiv ℝ (liftMap b) z v =
      v.1 • T g (liftMap b z) + v.2 • R (liftMap b z) := by
  have h := (((hb z.1).hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ))).prodMk
    (hasFDerivAt_snd (𝕜 := ℝ))).fderiv
  simp only [Function.comp_apply] at h
  unfold liftMap
  rw [h]
  change (v.1 • flowB g (b z.1),v.2) = _
  simp [T,R,Prod.smul_mk]

lemma chain (hg : riemannian g) (hb : follows g b) {V : Field}
    (hv : ContDiff ℝ ∞ V) (z v : Param) :
    fderiv ℝ (V ∘ liftMap b) z v =
      v.1 • d (T g) V (liftMap b z) + v.2 • d R V (liftMap b z) := by
  rw [fderiv_comp _ (hv.differentiable (by simp) _)
    ((smooth_liftMap hg hb).differentiable (by norm_num) z),ContinuousLinearMap.comp_apply,
    lift_deriv hb,map_add,map_smul,map_smul]
  rfl

lemma first (hg : riemannian g) (hb : follows g b) (z v : Param) :
    fderiv ℝ (chartMap g b) z v = jac g (liftMap b z) v :=
  chain hg hb (smooth_E hg) z v

lemma quadratic (g : MetricField) (p u v : Plane) (a b : ℝ) :
    connection g p (a • u + b • v) (a • u + b • v) =
    a^2 • connection g p u u + (a*b) • connection g p u v +
    (b*a) • connection g p v u + b^2 • connection g p v v := by
  ext k
  simp only [connection,Fin.sum_univ_two,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

lemma expanded (hg : riemannian g) (x : S) (v : Param) :
    v.1 • (v.1 • d (T g) (d (T g) (E g)) x + v.2 • d R (d (T g) (E g)) x) +
    v.2 • (v.1 • d (T g) (d R (E g)) x + v.2 • d R (d R (E g)) x) +
    connection g (E g x) (jac g x v) (jac g x v) = acceleration g x v := by
  have hd : d R (d (T g) (E g)) x = d (T g) (d R (E g)) x :=
    comm hg ((smooth_E hg).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  rw [hd, jac,quadratic,Ends.torsion hg _ (d R _ x) (d (T g) _ x)]
  unfold acceleration tt tr rr cov
  module

lemma second (hg : riemannian g) (hb : follows g b) (z v : Param) :
    fderiv ℝ (fderiv ℝ (chartMap g b)) z v v +
      connection g (chartMap g b z) (fderiv ℝ (chartMap g b) z v)
       (fderiv ℝ (chartMap g b) z v) = acceleration g (liftMap b z) v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (chartMap g b)) z :=
    ((smooth_chart hg hb).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  have he : fderiv ℝ (fun x => fderiv ℝ (chartMap g b) x v) z v =
      fderiv ℝ (fderiv ℝ (chartMap g b)) z v v := by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  let U := d (T g) (E g)
  let W := d R (E g)
  have hu : ContDiff ℝ ∞ U := smooth_d (smooth_T hg) (smooth_E hg)
  have hw : ContDiff ℝ ∞ W := smooth_d smooth_R (smooth_E hg)
  have hl := (smooth_liftMap hg hb).differentiable (by norm_num) z
  have hdU := (hu.differentiable (by simp) _).comp z hl
  have hdW := (hw.differentiable (by simp) _).comp z hl
  have hh := ((hdU.hasFDerivAt.const_smul v.1).add (hdW.hasFDerivAt.const_smul v.2)).fderiv
  have hF : (fun x => fderiv ℝ (chartMap g b) x v) =
      v.1 • (U ∘ liftMap b) + v.2 • (W ∘ liftMap b) := funext fun x => first hg hb x v
  rw [← he,hF,hh,add_apply,smul_apply,smul_apply,chain hg hb hu,chain hg hb hw,first hg hb]
  exact expanded hg _ v
end AlmostFlat.Fermi
end

/-!
# Uniform second-order normal charts along bounded geodesic tails

The parameter t is the given affine parameter, possibly reversed. The
normal vector has the same metric length as the velocity. The polynomial
map E uses the quadratic normal geodesic jet. All constants in the
conclusion are uniform up to the obstacle and do not depend on a lower
bound for the radius of a flat ball.
-/

noncomputable section
open AFModel
open scoped ContDiff
namespace AlmostFlat.Fermi
variable {g : MetricField} {K : Set Plane} {c : Curve}

theorem chart (hg : hypotheses g K) (hc : completeGeodesic g K c)
    {a : ℝ} (ha : |a| = 1) (hb : Rotation.BoundedTail c a) :
    ∃ (F : ℝ × ℝ → Plane) (δ D A : ℝ),
      ContDiff ℝ 2 F ∧ (∀ t : ℝ, F (t,0) = c (a*t)) ∧
      0 < δ ∧ 0 < D ∧ 0 < A ∧
      ∀ z : ℝ × ℝ, 0 ≤ z.1 → |z.2| ≤ δ → ∀ v : ℝ × ℝ,
        ‖fderiv ℝ F z v‖ ≤ D * ‖v‖ ∧ ‖v‖ ≤ D * ‖fderiv ℝ F z v‖ ∧
        ‖fderiv ℝ (fderiv ℝ F) z v v + connection g (F z) (fderiv ℝ F z v)
          (fderiv ℝ F z v)‖ ≤ A * (|z.2|^3 * |v.1|^2 + |z.2| * |v.1| * |v.2| + |v.2|^2) := by
  obtain ⟨B,hB⟩ := hb
  obtain ⟨b,e,he,hp,hflow,horth⟩ := lift hg hc ha
  obtain ⟨δ,D,hδ,hδ',hD,hj⟩ := jac_bounds hg.1 he B
  obtain ⟨A,hA,hf⟩ := accel_bound hg (states_compact hg.1 e B)
  refine ⟨chartMap g b,δ,D,A,smooth_chart hg.1 hflow,fun t => (E0 g (b t)).trans (hp t),
    hδ,hD,hA,?_⟩
  intro z ht hr v
  have hs : b z.1 ∈ states g e B := ⟨by rw [hp]; exact hB _ ht,horth _⟩
  have ho : (b z.1).1 ∉ K := by rw [hp]; exact (hc.2 _).1
  have hd := hj _ hs z.2 hr v
  have hu := hf _ hs ho z.2 (hr.trans hδ') v
  rw [second hg.1 hflow,first hg.1 hflow]
  exact ⟨hd.1,hd.2,hu⟩

end AlmostFlat.Fermi
end

/-! Under the exact hypotheses of MO 439242 every complete geodesic
avoiding the obstacle is an injective proper line. -/
noncomputable section
namespace AlmostFlat.Rotation
open AFModel Set

theorem proper {g : MetricField} {K : Set Plane} {c : Curve}
    (hg : hypotheses g K) (hc : completeGeodesic g K c) : ProperLine c := by
  refine ⟨injective hg hc,fun a ha => ?_⟩
  rcases tail_dichotomy hg hc a ha with hb|he
  · obtain ⟨F,δ,D,A,hF,h0,hδ,hD,hA,est⟩ := Fermi.chart hg hc ha hb
    exact (Lifts.unbounded hg hc ha hb (F := F) (δ := δ) (D := D) (A := A)
      ⟨hF,h0,hδ,hD,hA,est⟩).elim
  · exact he

end AlmostFlat.Rotation
end

/-! Proper geodesics are within bounded coordinate distance of their
linear developments. Select a chart on each ray according to the sign
of its height velocity. -/
noncomputable section
namespace AlmostFlat.Infinity
open AFModel Set Filter Metric Topology Ends Rotation

variable {g : MetricField} {K : Set Plane} {F : Coframe g K} {c : Curve}
  {Y Z : Plane ≃ₜ Plane} {L : Plane →L[ℝ] ℝ} {C a : ℝ}

def Regular (F : Coframe g K) (Y : Plane ≃ₜ Plane) (L : Plane →L[ℝ] ℝ) : Prop :=
  ∀ B : ℝ, ∃ R : ℝ, ∀ p, R < ‖Y p‖ → -B ≤ L (Y p) →
    p ∉ K ∧ ContDiffAt ℝ 1 Y p ∧ HasFDerivAt Y (F.A p) p

lemma transformed_far (h : Far c a) (Y : Plane ≃ₜ Plane) (R : ℝ) :
    ∀ᶠ t : ℝ in atTop, R < ‖Y (c (a*t))‖ := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Plane) R).exists_bound_of_continuousOn
    Y.symm.continuous.continuousOn
  obtain ⟨T,hT⟩ := h B
  filter_upwards [eventually_ge_atTop T] with t ht
  by_contra! he
  have h' := hB _ (show Y (c (a*t)) ∈ closedBall (0:Plane) R from mem_closedBall.mpr
    (by rw [dist_zero_right];exact he))
  rw [Y.symm_apply_apply] at h'
  exact (hT t ht).not_ge h'

lemma positive_ray {f : ℝ → ℝ} {m : ℝ} (hf : Continuous f) (hm : 0 ≤ m)
    (hd : ∀ᶠ t in atTop, 0 < f t → HasDerivAt f m t) :
    (∀ᶠ t in atTop, 0 < f t) ∨ (∀ᶠ t in atTop, f t ≤ 0) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 hd
  by_cases h : ∃ t, T ≤ t ∧ 0 < f t
  · obtain ⟨s,hs,hh⟩ := h
    left
    filter_upwards [eventually_ge_atTop s] with t ht
    by_contra! hb
    have hcomp := (isCompact_Icc (a := s) (b := t)).inter_right
      (isClosed_le hf (continuous_const (y := (0:ℝ))))
    obtain ⟨u,hu,hmin⟩ := hcomp.exists_isMinOn ⟨t,⟨ht,le_rfl⟩,hb⟩ continuous_id.continuousOn
    have he := affine_on hf (m := m) hu.1.1 (by
      intro y hy
      apply hT _ (hs.trans hy.1.le)
      by_contra! h'
      exact hy.2.not_ge (hmin ⟨⟨hy.1.le,hy.2.le.trans hu.1.2⟩,h'⟩))
    have hle : f u ≤ 0 := hu.2
    linarith [mul_nonneg hm (sub_nonneg.mpr hu.1.1)]
  right
  filter_upwards [eventually_ge_atTop T] with t ht
  exact le_of_not_gt (fun hh => h ⟨t,ht,hh⟩)

lemma Regular.vel (hc : completeGeodesic g K c) (ha : Far c a)
    (hy : Regular F Y L) (B : ℝ) :
    ∀ᶠ t : ℝ in atTop, -B ≤ L (Y (c (a*t))) →
      HasDerivAt (fun x => Y (c (a*x))) (a • F.velocity c) t := by
  obtain ⟨R,hR⟩ := hy B
  filter_upwards [transformed_far ha Y R] with t ht hl
  have he := (hR _ ht hl).2.2.comp_hasDerivAt (a*t)
    (hc.1.differentiable (by norm_num) _).hasDerivAt
  rw [F.constant_velocity hc] at he
  simpa [Function.comp_def] using he.scomp t ((hasDerivAt_id' t).const_mul a)

def Close (c : Curve) (a : ℝ) (Y : Plane ≃ₜ Plane) (v : Plane) : Prop :=
  ∃ B : ℝ, ∀ᶠ t : ℝ in atTop, ‖Y (c (a*t)) - (a*t) • v‖ ≤ B

lemma fixed_direction {v : Plane}
    (hv : ∀ᶠ t : ℝ in atTop, HasDerivAt (fun x => Y (c (a*x))) (a • v) t) :
    Close c a Y v := by
  let f := fun t : ℝ => Y (c (a*t)) - (a*t) • v
  obtain ⟨T,hT⟩ := eventually_atTop.1 hv
  have hd (t : ℝ) (ht : t ∈ Ici T) : HasDerivAt f 0 t := by
    have hh := (hT t ht).sub (((hasDerivAt_id' t).const_mul a).smul_const v)
    rw [mul_one,sub_self] at hh
    exact hh
  refine ⟨‖f T‖,?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  have he := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hd x hx).differentiableAt) (C := 0)
    (fun x hx => by simp [(hd x hx).deriv]) (convex_Ici T) self_mem_Ici ht
  have eq : f t = f T := by simpa [sub_eq_zero] using he
  exact le_of_eq (congrArg norm eq)

lemma change_chart {v : Plane} (bd : ∀ p, ‖Y p - Z p‖ ≤ C)
    (hz : Close c a Z v) : Close c a Y v := by
  obtain ⟨B,hB⟩ := hz
  refine ⟨C+B,?_⟩
  filter_upwards [hB] with t ht
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Z (c (a*t))) _).trans (add_le_add (bd _) ht)

lemma one_ray (hc : completeGeodesic g K c) (ha : Far c a)
    (bd : ∀ p, ‖Y p - Z p‖ ≤ C) (hy : Regular F Y L) (hz : Regular F Z (-L))
    (hm : 0 ≤ L (a • F.velocity c)) : Close c a Y (F.velocity c) := by
  let f := fun t => L (Y (c (a*t)))
  have hf : Continuous f := by
    unfold f
    exact L.continuous.comp (Y.continuous.comp (hc.1.continuous.comp (continuous_const.mul continuous_id)))
  have hd : ∀ᶠ t in atTop, 0 < f t → HasDerivAt f (L (a • F.velocity c)) t := by
    filter_upwards [hy.vel hc ha 0] with t ht h
    exact L.hasFDerivAt.comp_hasDerivAt t (ht (by rw [neg_zero];exact h.le))
  rcases positive_ray hf hm hd with hi|lo
  · apply fixed_direction
    filter_upwards [hi,hy.vel hc ha 0] with t ht h using h (by rw [neg_zero]; exact ht.le)
  apply change_chart bd
  apply fixed_direction
  filter_upwards [lo,hz.vel hc ha (‖L‖*C)] with t ht h
  apply h
  have be := (L.le_opNorm (Y (c (a*t)) - Z (c (a*t)))).trans
    (mul_le_mul_of_nonneg_left (bd _) (norm_nonneg _))
  rw [map_sub,Real.norm_eq_abs] at be
  change -(‖L‖*C) ≤ -L (Z (c (a*t)))
  unfold f at ht
  linarith [(abs_le.mp be).1]

theorem deviations (hc : completeGeodesic g K c) (pc : ProperLine c)
    (bd : ∀ p, ‖Y p - Z p‖ ≤ C) (hy : Regular F Y L) (hz : Regular F Z (-L)) :
    ∃ B : ℝ, ∀ t : ℝ, ‖Y (c t) - t • F.velocity c‖ ≤ B := by
  have either (a : ℝ) (ha : |a| = 1) : Close c a Y (F.velocity c) := by
    rcases le_total 0 (L (a • F.velocity c)) with h|h
    · exact one_ray hc (pc.2 a ha) bd hy hz h
    · exact change_chart bd (one_ray hc (pc.2 a ha)
        (fun p => by rw [norm_sub_rev];exact bd p) hz (by rw [neg_neg];exact hy)
        (neg_nonneg.mpr h))
  obtain ⟨A,hA⟩ := either 1 (by simp)
  obtain ⟨B,hB⟩ := either (-1) (by simp)
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hA.and hB)
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    (show Continuous (fun t : ℝ => Y (c t) - t • F.velocity c) from
      (Y.continuous.comp hc.1.continuous).sub (continuous_id.smul continuous_const)).continuousOn
  refine ⟨max D (max A B),fun t => ?_⟩
  by_cases ht : T ≤ t
  · exact le_max_of_le_right (le_max_of_le_left (by simpa using (hT t ht).1))
  by_cases ht' : T ≤ -t
  · exact le_max_of_le_right (le_max_of_le_right (by simpa using (hT (-t) ht').2))
  exact le_max_of_le_left (hD _ (show t ∈ Icc (-T) T from ⟨by linarith,by linarith⟩))

end AlmostFlat.Infinity
end

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace AlmostFlat.Infinity
open AFModel AlmostFlat.Ends AlmostFlat.Rotation
variable {g : MetricField} {K : Set Plane} {E : Extension g K} {F : Flow (E.V E.n)} {u : Plane}
    {S : Section E F} {H : Curve}

lemma near_constant {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {p : X} {f : X → Y}
    (h : ∀ᶠ x in 𝓝 p, HasFDerivAt f (0 : X →L[ℝ] Y) x) :
    ∀ᶠ x in 𝓝 p, f x = f p := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp h
  have hd (x : X) (hx : x ∈ ball p r) := hb (y := x) hx
  filter_upwards [ball_mem_nhds p hr] with x hx
  exact (convex_ball p r).is_const_of_fderivWithin_eq_zero
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffOn z hz))
    hx (mem_ball_self hr)

lemma near_linear {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {t : ℝ} {f : ℝ → Y} {v : Y}
    (h : ∀ᶠ s in 𝓝 t, HasDerivAt f v s) :
    ∀ᶠ s in 𝓝 t, f s - f t = (s-t) • v := by
  have h0 : ∀ᶠ s in 𝓝 t, HasFDerivAt (fun z => f z - z • v) (0 : ℝ →L[ℝ] Y) s := by
    filter_upwards [h] with s hs
    have hh := (hs.sub ((hasDerivAt_id' s).smul_const v)).hasFDerivAt
    simpa only [one_smul,sub_self,ContinuousLinearMap.toSpanSingleton_zero] using! hh
  filter_upwards [near_constant h0] with s hs
  rw [sub_smul]
  exact sub_eq_zero.mp (by rw [show f s - f t - (s • v - t • v) = (f s - s • v) - (f t - t • v) by abel,hs,sub_self])

lemma on_level (hg : riemannian g) (hu : E.L u = 0) (hh : Integral (E.V u) H)
    (h0 : E.h (H 0) = S.m) : ∀ t, E.h (H t) = S.m := by
  let A := {t : ℝ | E.h (H t) = S.m}
  have hcl : IsClosed A := isClosed_eq (E.continuous.comp hh.cont) continuous_const
  have ho : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have ht' : E.h (H t) = S.m := ht
    have h : ∀ᶠ s in 𝓝 t, HasDerivAt (E.h ∘ H) (E.L u) s := by
      have ht'' : S.B < E.h (H t) := ht'.symm ▸ S.above
      filter_upwards [(E.continuous.comp hh.cont).continuousAt (lt_mem_nhds ht'')] with s hs
      exact E.height_derivative hg (hh s) (S.high_out hs)
    filter_upwards [near_linear h] with s hs
    rw [hu,smul_zero] at hs
    exact (sub_eq_zero.mp hs).trans ht'
  exact fun t => show t ∈ A by rw [IsClopen.eq_univ ⟨hcl,ho⟩ ⟨0,h0⟩]; trivial

lemma split_horizontal (E : Extension g K) (hu : u ≠ 0) (he : E.L u = 0) :
    ∃ J : Plane →L[ℝ] ℝ, ∀ p : Plane, E.L p = 0 → (J p) • u = p := by
  let L : Plane →L[ℝ] Plane := (pr 0).smulRight u + (pr 1).smulRight E.n
  have hd (p : Plane) : L p = p 0 • u + p 1 • E.n := rfl
  have hm (p : Plane) : E.L (L p) = p 1 := by
    rw [hd,map_add,map_smul,map_smul,he,E.normalized,smul_zero,zero_add,smul_eq_mul,mul_one]
  have hi : Function.Injective (L : Plane →ₗ[ℝ] Plane) := by
    intro p q h
    change L p = L q at h
    have h1 : p 1 = q 1 := by rw [← hm p,← hm q,h]
    rw [hd,hd,h1,add_left_inj] at h
    have h0 := smul_left_injective ℝ hu h
    ext i; fin_cases i <;> assumption
  have hv : L.IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi)), rfl⟩
  refine ⟨(pr 0).comp L.inverse, ?_⟩
  intro p hp
  have e := hv.self_apply_inverse p
  have he' := hm (L.inverse p)
  rw [e,hp] at he'
  rw [hd,← he',zero_smul,add_zero] at e
  exact e

lemma along_affine (hg : riemannian g) (hh : Integral (E.V u) H)
    {t : ℝ} (ht : E.R < ‖H t‖) {Y : Plane → Plane}
    (hd : ∀ᶠ x in 𝓝 (H t), HasFDerivAt Y (E.F.A x) x) :
    ∀ᶠ s in 𝓝 t, Y (H s) - Y (H t) = (s-t) • u := by
  have he : ∀ᶠ s in 𝓝 t, HasDerivAt (Y ∘ H) u s := by
    filter_upwards [hh.cont.continuousAt.eventually hd,
      hh.cont.norm.continuousAt (lt_mem_nhds ht)] with s hs h
    have hx := hs.comp_hasDerivAt s (hh s)
    rw [← E.agrees _ h,E.apply_V hg] at hx
    exact hx
  exact near_linear he

lemma proper_curve (hg : riemannian g) (hu : u ≠ 0) (hh : Integral (E.V u) H) :
    Topology.IsClosedEmbedding H := by
  have hX := E.smooth_V hg u
  have hn := E.nonzero_V hg hu
  have hp : IsProperMap H := by
    refine isProperMap_iff_tendsto_cocompact.mpr ⟨hh.cont,?_⟩
    intro U hU
    obtain ⟨D,hD,hU'⟩ := mem_cocompact.mp hU
    obtain ⟨T,hT⟩ := hh.escape hX hn hD
    refine mem_cocompact.mpr ⟨closedBall (0:ℝ) T,isCompact_closedBall _ _,?_⟩
    intro t ht
    have h : T < |t| := by simpa [mem_closedBall] using ht
    exact hU' (hT t h.le)
  exact Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hh.cont
    (hh.injective hX hn) hp.isClosedMap

lemma level_open (hg : riemannian g) (hu : u ≠ 0) (hl : E.L u = 0)
    (hh : Integral (E.V u) H) (hH : ∀ t, E.h (H t) = S.m)
    (t : ℝ) : ∀ᶠ q in 𝓝 (H t), E.h q = S.m → q ∈ range H := by
  have ht : E.R < ‖H t‖ := S.high_out (by rw [hH t];exact S.above)
  let U := {p : Plane | E.R < ‖p‖}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_norm
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho (H t) ht
  have hs' : ball (H t) r ⊆ Kᶜ := fun p hp h => (E.contains _ h).not_gt (hs hp)
  obtain ⟨Y,hy⟩ := E.F.primitive hg isOpen_ball (convex_ball _ _) hs'
  have h0 := mem_ball_self (x := H t) hr
  have hsm := (E.F.smooth_chart isOpen_ball hs' hy).contDiffAt (ball_mem_nhds (H t) hr)
  obtain ⟨L,hL⟩ := E.F.invertible hg (hs' h0)
  have hder : HasFDerivAt Y (L : Plane →L[ℝ] Plane) (H t) := by rw [hL]; exact hy _ h0
  let Z := hsm.toOpenPartialHomeomorph Y hder one_ne_zero
  have hz : H t ∈ Z.source := hsm.mem_toOpenPartialHomeomorph_source hder one_ne_zero
  have hd : ∀ᶠ q in 𝓝 (H t), HasFDerivAt Y (E.F.A q) q :=
    by filter_upwards [ball_mem_nhds (H t) hr] with q hq using hy _ hq
  have hk : ∀ᶠ q in 𝓝 (H t), (E.L ∘ Y) q - E.h q = (E.L ∘ Y) (H t) - E.h (H t) := by
    apply near_constant (f := fun p => (E.L ∘ Y) p - E.h p)
    filter_upwards [hd,ho.mem_nhds ht] with q hq hq'
    simpa only [sub_self] using! (E.L.hasFDerivAt.comp q hq).sub (E.derivative _ hq')
  obtain ⟨J,hJ⟩ := split_horizontal E hu hl
  let s := fun q => J (Y q - Y (H t)) + t
  have hst : Tendsto s (𝓝 (H t)) (𝓝 t) := by
    have hh : ContinuousAt s (H t) :=
      (J.continuous.continuousAt.comp (hder.continuousAt.sub continuousAt_const)).add continuousAt_const
    simpa only [s,sub_self,map_zero,zero_add] using hh.tendsto
  filter_upwards [hk,hst.eventually (along_affine hg hh ht hd),Z.open_source.mem_nhds hz,
    (hh.cont.continuousAt.tendsto.comp hst) (Z.open_source.mem_nhds hz)] with q he ha hq hq' h
  have h0 : E.L (Y q - Y (H t)) = 0 := by
    rw [map_sub,sub_eq_zero]
    simp only [Function.comp_apply,h,hH t,sub_left_inj] at he
    exact he
  have ha' : Y (H (s q)) = Y q := by
    unfold s at ha ⊢
    rw [add_sub_cancel_right,hJ _ h0] at ha
    exact sub_left_inj.mp ha
  exact ⟨s q,Z.injOn hq' hq ha'⟩

theorem chart_exists (hg : riemannian g) (hfl : FlowExistence g) (S : Section E F)
    {u : Plane} (hu : u ≠ 0) (hu' : E.L u = 0) : Nonempty (Chart S u) := by
  obtain ⟨G⟩ := E.flow hg hfl u
  let p := S.project 0
  let H := G.Φ p
  have hh : Integral (E.V u) H := G.integral p
  have h0 : E.h (H 0) = S.m := by unfold H; rw [G.origin]; exact S.reaches _
  have hH := on_level hg hu' hh h0
  have hc := proper_curve hg hu hh
  have ht : IsClopen (S.project ⁻¹' range H) := by
    refine ⟨hc.isClosed_range.preimage (S.proj_cont hg),isOpen_iff_mem_nhds.mpr ?_⟩
    rintro z ⟨t,ht⟩
    have hq := level_open hg hu hu' hh hH t
    rw [ht] at hq
    filter_upwards [(S.proj_cont hg).continuousAt.eventually hq] with p hp
    exact hp (S.reaches p)
  have hall := ht.eq_univ ⟨H 0,0,(S.fixation hg h0).symm⟩
  choose x hx using show ∀ z, ∃ t, H t = S.project z from fun z =>
    show z ∈ S.project ⁻¹' range H by rw [hall]; trivial
  have hx' : H ∘ x = S.project := funext hx
  have hcont := hc.isEmbedding.continuous_iff.mpr (show Continuous (H ∘ x) by
    rw [hx']; exact S.proj_cont hg)
  exact ⟨⟨H,hh,hH,x,hcont,fun t => hc.injective ((hx _).trans (S.fixation hg (hH t))),hx⟩⟩

end AlmostFlat.Infinity
end

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace AlmostFlat.Infinity
open AFModel AlmostFlat.Ends AlmostFlat.Rotation
variable {g : MetricField} {K : Set Plane} {E : Extension g K} {F : Flow (E.V E.n)} {u : Plane}
    {S : Section E F}
namespace Chart
variable (C : Chart S u)

def Y (hg : riemannian g) (hu : u ≠ 0) (hu' : E.L u = 0) : Plane ≃ₜ Plane := by
  let J := Classical.choose (split_horizontal E hu hu')
  let X := fun p => J (p - E.L p • E.n)
  let Z := fun p => C.back (X p) (E.L p)
  have hx : Continuous X := J.continuous.comp (continuous_id'.sub
    (E.L.continuous.smul continuous_const))
  have hz : Continuous Z := C.continuous_back.comp (hx.prodMk E.L.continuous)
  have hr (p : Plane) : C.D (Z p) = p := by
    have he : E.L (p - E.L p • E.n) = 0 := by
      rw [map_sub,map_smul,E.normalized,smul_eq_mul,mul_one,sub_self]
    have hj : X p • u = p - E.L p • E.n := Classical.choose_spec (split_horizontal E hu hu') _ he
    unfold Z
    rw [C.D_back hg,hj,sub_add_cancel]
  exact ⟨⟨C.D,Z,fun p => C.injective hg hu hu' (hr _),hr⟩,C.cont hg,hz⟩

@[simp] theorem Y_apply (hg : riemannian g) (hu : u ≠ 0) (hu' : E.L u = 0) (p : Plane) :
    C.Y hg hu hu' p = C.D p := rfl
end Chart
end AlmostFlat.Infinity
end

/-! # Disjoint asymptotically linear plane curves have parallel directions

The lift of the argument of a nowhere-zero vector field takes equal
values on some antipodal pair on every large diamond. For a field at
bounded distance from the identity that is impossible.
-/

noncomputable section
namespace AlmostFlat.Infinity
open Set AFModel AlmostFlat.Rotation

lemma antipodal_angles {θ : Plane → ℝ} (ct : Continuous θ) {B : ℝ} (hb : 0 ≤ B) :
    ∃ p : Plane, B < ‖p‖ ∧ θ p = θ (-p) := by
  let R := 2*B+1
  have hr : 0 < R := by dsimp [R]; linarith
  let P (t : ℝ) : Plane := ![R*t,R*(1-|t|)]
  have cp : Continuous P := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [P,Fin.isValue,Fin.zero_eta,Fin.mk_one,Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> fun_prop
  let d (t : ℝ) := θ (P t) - θ (-P t)
  have cd : Continuous d := (ct.comp cp).sub (ct.comp cp.neg)
  have flip : P (-1) = -P 1 := by
    ext i
    fin_cases i <;> simp [P]
  have de : d (-1) = -d 1 := by unfold d; rw [flip,neg_neg,neg_sub]
  have mid : 0 ∈ uIcc (d (-1)) (d 1) := by
    rw [de,mem_uIcc]
    rcases le_total (d 1) 0 with h|h
    · exact Or.inr ⟨h,neg_nonneg.mpr h⟩
    exact Or.inl ⟨neg_nonpos.mpr h,h⟩
  obtain ⟨t,_,he⟩ := intermediate_value_uIcc cd.continuousOn mid
  refine ⟨P t,?_,sub_eq_zero.mp he⟩
  have h₀ := norm_le_pi_norm (P t) 0
  have h₁ := norm_le_pi_norm (P t) 1
  change ‖R*t‖ ≤ ‖P t‖ at h₀
  change ‖R*(1-|t|)‖ ≤ ‖P t‖ at h₁
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hr] at h₀
  rw [Real.norm_eq_abs] at h₁
  have h₂ := (le_abs_self _).trans h₁
  linarith only [h₀,h₂,show R = 2*B+1 from rfl]

/-- A continuous map of the real plane at uniformly bounded distance
from the identity must hit zero. -/
theorem hits_zero {X : Plane → Plane} {B : ℝ} (hc : Continuous X)
    (hb : ∀ p : Plane, ‖X p - p‖ ≤ B) : ∃ p, X p = 0 := by
  by_contra! hn
  obtain ⟨θ,ct,ht⟩ := field_lift hc hn
  obtain ⟨p,hp,e⟩ := antipodal_angles ct ((norm_nonneg _).trans (hb 0))
  have he : unitDir (X p) = unitDir (X (-p)) := by rw [←ht,←ht,e]
  have eq := congrArg vec he
  rw [vec_dir,vec_dir] at eq
  let a := ‖Z (X p)‖⁻¹
  let b := ‖Z (X (-p))‖⁻¹
  have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr (Z_ne (hn _)))
  have hbp : 0 < b := inv_pos.mpr (norm_pos_iff.mpr (Z_ne (hn _)))
  have hd : (a+b) • p = b • (X (-p) - -p) - a • (X p - p) := by
    change a • X p = b • X (-p) at eq
    rw [smul_sub,smul_sub,smul_neg,add_smul,eq]
    abel
  have up := norm_sub_le (b • (X (-p) - -p)) (a • (X p - p))
  rw [←hd,norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos ha,abs_of_pos hbp,abs_of_pos (add_pos ha hbp)] at up
  linarith only [up,mul_lt_mul_of_pos_left hp (add_pos ha hbp),
    mul_le_mul_of_nonneg_left (hb p) ha.le,mul_le_mul_of_nonneg_left (hb (-p)) hbp.le]

/-- The joint parameter map has a zero if the two directions are
independent, contradicting the disjointness of the curves. -/
theorem asymptotic_parallel {c d : Curve} {v w : Plane} {C : ℝ}
    (hc : Continuous c) (hd : Continuous d) (dis : ¬ ∃ s t, c s = d t)
    (hv : v ≠ 0) (hw : w ≠ 0)
    (hc' : ∀ t, ‖c t - t • v‖ ≤ C) (hd' : ∀ t, ‖d t - t • w‖ ≤ C) :
    ∃ a : ℝ, a ≠ 0 ∧ v = a • w := by
  by_contra h
  let A : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p => p 0 • v - p 1 • w
      map_add' := by intro p q; simp only [Pi.add_apply,add_smul]; abel
      map_smul' := by intro a p; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
        smul_sub,mul_smul] }
  have hi : Function.Injective A := by
    rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro p he
    have eq : p 0 • v = p 1 • w := sub_eq_zero.mp he
    by_cases h0 : p 0 = 0
    · have h1 : p 1 = 0 := by
        rw [h0,zero_smul] at eq
        exact (smul_eq_zero.mp eq.symm).resolve_right hw
      ext i
      fin_cases i
      · exact h0
      · exact h1
    have e : v = ((p 0)⁻¹ * p 1) • w := by rw [mul_smul,← eq,inv_smul_smul₀ h0]
    exact (h ⟨_,fun hz => hv (by rw [e,hz,zero_smul]),e⟩).elim
  let E := LinearEquiv.ofInjectiveEndo A hi
  let G (p : Plane) := c (E.symm p 0) - d (E.symm p 1)
  have hG : Continuous G := by
    have he := E.symm.continuous_of_finiteDimensional
    exact (hc.comp ((continuous_apply _).comp he)).sub (hd.comp ((continuous_apply _).comp he))
  have hb (p : Plane) : ‖G p - p‖ ≤ C+C := by
    have eq : E.symm p 0 • v - E.symm p 1 • w = p := E.apply_symm_apply p
    have sub : G p - p = (c (E.symm p 0) - E.symm p 0 • v) -
        (d (E.symm p 1) - E.symm p 1 • w) := by
      unfold G
      rw [sub_sub_sub_comm,eq]
    rw [sub]
    exact (norm_sub_le _ _).trans (add_le_add (hc' _) (hd' _))
  obtain ⟨p,hp⟩ := hits_zero hG hb
  exact dis ⟨_,_,sub_eq_zero.mp hp⟩

end AlmostFlat.Infinity
end

/-! # A pair of complementary charts suffices

A global homeomorphism preserves disjointness. Bounded deviations from
the developed velocities in this chart therefore force those velocities
to be collinear. Match parameters accordingly, and center a ball of
fixed radius on the common linear term. One of the two charts develops
this entire ball, giving uniform bounds on the lengths of connectors.
-/
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Real
namespace AlmostFlat.Infinity
open AFModel AlmostFlat.Ends

variable {g : MetricField} {K : Set Plane} {c d : Curve} {F : Coframe g K}

private lemma ball_connector (hg : riemannian g) (Y : Plane ≃ₜ Plane)
    {x p q : Plane} {M : ℝ}
    (h : ∀ z : Plane, ‖Y z - x‖ < M →
      z ∉ K ∧ ContDiffAt ℝ 1 Y z ∧ HasFDerivAt Y (F.A z) z)
    (hp : ‖Y p - x‖ < M) (hq : ‖Y q - x‖ < M) :
    ∃ u : Curve, ContDiff ℝ 1 u ∧ u 0 = p ∧ u 1 = q ∧
      (∀ z ∈ Icc (0:ℝ) 1, u z ∉ K) ∧ pathLength g u ≤ π/2 * Real.sqrt (2*(2*M)^2) := by
  let X := (Y.toOpenPartialHomeomorph.symm.restrOpen (ball x M) isOpen_ball).symm
  have hy : X.target = ball x M := inter_eq_right.mpr (subset_univ _)
  have hs (z : Plane) (hz : z ∈ X.source) : ‖Y z - x‖ < M := by
    have hz' : Y z ∈ ball x M := hz.2
    rwa [mem_ball,dist_eq_norm] at hz'
  have hmem (z : Plane) (hz : ‖Y z - x‖ < M) : z ∈ X.source :=
    ⟨mem_univ _,show Y z ∈ ball x M by rwa [mem_ball,dist_eq_norm]⟩
  have chord (a : Plane) (ha : a ∈ X.target) (b : Plane) (hb : b ∈ X.target) :
      ∀ z ∈ Icc (0:ℝ) 1, line a (b-a) z ∈ X.target := by
    intro z hz
    rw [hy] at ha hb ⊢
    rw [line,show a + z • (b-a) = (1-z) • a + z • b by module]
    exact convex_ball x M ha hb (sub_nonneg.mpr hz.2) hz.1 (by ring)
  have patch : Patch F X (M+‖x‖) 0 := by
    refine ⟨fun z hz => (h z (hs z hz)).1,fun z hz => (h z (hs z hz)).2.1,
      fun z hz => (h z (hs z hz)).2.2,?_,fun a ha b hb _ _ => chord a ha b hb⟩
    intro a ha
    rw [hy,mem_ball,dist_eq_norm] at ha
    have h₀ := norm_le_pi_norm a (1 : Axis)
    have h₁ := norm_add_le (a-x) x
    rw [sub_add_cancel] at h₁
    rw [Real.norm_eq_abs] at h₀
    linarith [neg_le_abs (a 1)]
  have hnorm : ‖X q - X p‖ ≤ 2*M := by
    have h₁ := norm_sub_le (Y q - x) (Y p - x)
    rw [sub_sub_sub_cancel_right] at h₁
    change ‖Y q - Y p‖ ≤ _
    linarith
  have hsq (i : Axis) : (X q - X p) i ^ 2 ≤ (2*M)^2 := by
    apply sq_le_sq.mpr
    simpa only [Real.norm_eq_abs] using
      (norm_le_pi_norm _ i).trans (hnorm.trans (le_abs_self _))
  obtain ⟨u,hu,h₀,h₁,hk,hl⟩ := patch.chord hg (hmem _ hp) (hmem _ hq)
    (show X q = X p + (X q - X p) by abel)
    (chord _ (X.map_source (hmem _ hp)) _ (X.map_source (hmem _ hq)))
  refine ⟨u,hu,h₀,h₁,hk,hl.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
    (by positivity))⟩
  unfold dot
  nlinarith only [hsq 0,hsq 1]

private lemma cover_ball (L : Plane →L[ℝ] ℝ) {x y : Plane} {R M : ℝ}
    (hx : R+M < ‖x‖) (hy : ‖y-x‖ < M) : R < ‖y‖ ∧ |L y - L x| ≤ ‖L‖*M := by
  have hn := norm_sub_le y (y-x)
  rw [sub_sub_cancel] at hn
  refine ⟨by linarith,?_⟩
  rw [← map_sub,← Real.norm_eq_abs]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy.le (norm_nonneg _))

theorem endgame (hg : hypotheses g K) (hc : completeGeodesic g K c)
    (hd : completeGeodesic g K d) (dis : ¬ ∃ s t, c s = d t)
    (F : Coframe g K) (Y Z : Plane ≃ₜ Plane) (L : Plane →L[ℝ] ℝ) (C : ℝ)
    (bd : ∀ p, ‖Y p - Z p‖ ≤ C)
    (hi : ∀ B : ℝ, ∃ R : ℝ, ∀ p, R < ‖Y p‖ → -B ≤ L (Y p) →
      p ∉ K ∧ ContDiffAt ℝ 1 Y p ∧ HasFDerivAt Y (F.A p) p)
    (lo : ∀ B : ℝ, ∃ R : ℝ, ∀ p, R < ‖Z p‖ → L (Z p) ≤ B →
      p ∉ K ∧ ContDiffAt ℝ 1 Z p ∧ HasFDerivAt Z (F.A p) p)
    (ac : ∃ B : ℝ, ∀ t : ℝ, ‖Y (c t) - t • F.velocity c‖ ≤ B)
    (ad : ∃ B : ℝ, ∀ t : ℝ, ‖Y (d t) - t • F.velocity d‖ ≤ B) :
    conclusions g K c d := by
  obtain ⟨A,hA⟩ := ac
  obtain ⟨B,hB⟩ := ad
  have dis' : ¬ ∃ s t, (Y ∘ c) s = (Y ∘ d) t := by
    rintro ⟨s,t,e⟩
    exact dis ⟨s,t,Y.injective e⟩
  have hv := F.nonzero hg.1 hc
  obtain ⟨a,ha,eq⟩ := asymptotic_parallel (Y.continuous.comp hc.1.continuous)
    (Y.continuous.comp hd.1.continuous) dis' hv (F.nonzero hg.1 hd)
    (fun s => (hA s).trans (le_max_left A B)) (fun t => (hB t).trans (le_max_right A B))
  let M := max A B + C + 1
  obtain ⟨R,hR⟩ := hi (‖L‖*M)
  obtain ⟨P,hP⟩ := lo (‖L‖*M)
  let S := (max R P + M + 1) / ‖F.velocity c‖
  have both {x p : Plane} (h : ‖Y p - x‖ ≤ max A B) :
      ‖Y p - x‖ < M ∧ ‖Z p - x‖ < M := by
    have hC := (norm_nonneg _).trans (bd p)
    have he := norm_add_le (Z p - Y p) (Y p - x)
    rw [sub_add_sub_cancel,norm_sub_rev (Z p) (Y p)] at he
    unfold M
    constructor <;> linarith [bd p]
  have connectors (s : ℝ) (hs : S ≤ |s|) :
      ∃ u : Curve, ContDiff ℝ 1 u ∧ u 0 = c s ∧ u 1 = d (s*a) ∧
        (∀ z ∈ Icc (0:ℝ) 1, u z ∉ K) ∧ pathLength g u ≤ π/2 * Real.sqrt (2*(2*M)^2) := by
    let x := s • F.velocity c
    have hx : max R P + M < ‖x‖ := by
      unfold x
      rw [norm_smul,Real.norm_eq_abs]
      linarith [(div_le_iff₀ (norm_pos_iff.mpr hv)).mp hs]
    have hp := both ((hA s).trans (le_max_left A B))
    have hq := both (p := d (s*a)) (x := x) (by
      unfold x
      rw [eq,← mul_smul]
      exact (hB (s*a)).trans (le_max_right A B))
    rcases le_total 0 (L x) with h|h
    · refine ball_connector (F := F) hg.1 Y ?_ hp.1 hq.1
      intro z hz
      obtain ⟨hn,hl⟩ := cover_ball L hx hz
      exact hR z ((le_max_left _ _).trans_lt hn) (by linarith [(abs_le.mp hl).1])
    · refine ball_connector (F := F) hg.1 Z ?_ hp.2 hq.2
      intro z hz
      obtain ⟨hn,hl⟩ := cover_ball L hx hz
      exact hP z ((le_max_right _ _).trans_lt hn) (by linarith [(abs_le.mp hl).2])
  have hp : parallel g K c d := by
    obtain ⟨u,hu,h₀,h₁,hk,-⟩ := connectors S (le_abs_self S)
    obtain ⟨U,V,hU,hV,hu₀,hu₁,he,htr⟩ := F.lift hg.1 hu hk (F.velocity c)
    rw [h₀] at hu₀
    rw [h₁] at hu₁
    refine ⟨S,S*a,U,V,a,hU,hV,hu₀,hu₁,ha,?_,?_,htr⟩
    · apply (F.invertible hg.1 (hc.2 S).1).injective
      rw [F.constant_velocity hc,← hu₀,he]
    · apply (F.invertible hg.1 (hd.2 (S*a)).1).injective
      rw [map_smul,F.constant_velocity hd,← hu₁,he,eq]
  refine ⟨fun hn => (hn hp).elim,fun _ => extend_bound hg.1 hc.1.continuous
    (R := S) (A := π/2 * Real.sqrt (2*(2*M)^2)) ?_⟩
  intro s hs
  obtain ⟨u,hu,h₀,h₁,_,hμ⟩ := connectors s hs
  exact ⟨s*a,(distance_le_length g _ _ u hu h₀ h₁).trans hμ⟩

end AlmostFlat.Infinity
end

noncomputable section
namespace AlmostFlat.Infinity
open AFModel Set Filter Metric Topology Ends Rotation

variable {g : MetricField} {K : Set Plane}

lemma horizontal (E : Extension g K) : ∃ u : Plane, u ≠ 0 ∧ E.L u = 0 := by
  by_cases h : E.L ![1,0] = 0
  · exact ⟨![1,0],by intro e; simpa using congrFun e 0,h⟩
  refine ⟨![0,1] - (E.L ![0,1] / E.L ![1,0]) • ![1,0],?_,?_⟩
  · intro e
    simpa using congrFun e 1
  · rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ h,sub_self]

theorem conclusion (hg : hypotheses g K) (hf : FlowExistence g)
    (dg : ∀ {E : Extension g K} {F : Flow (E.V E.n)} {S : Section E F}
      {u : Plane} (C : Chart S u), u ≠ 0 → E.L u = 0 → C.Good)
    {c d : Curve} (hc : completeGeodesic g K c) (hd : completeGeodesic g K d) :
    conclusions g K c d := by
  by_cases dis : ∃ s t, c s = d t
  · exact intersecting hg hc hd dis
  obtain ⟨E⟩ := extension_exists hg
  obtain ⟨u,hu,he⟩ := horizontal E
  have he' : E.reverse.L u = 0 := by change -E.L u = 0; rw [he,neg_zero]
  obtain ⟨F⟩ := E.flow hg.1 hf E.n
  obtain ⟨S⟩ := section_exists hg.1 F
  obtain ⟨T⟩ := section_exists hg.1 (backwards F)
  obtain ⟨P⟩ := chart_exists hg.1 hf S hu he
  obtain ⟨Q⟩ := chart_exists hg.1 hf T hu he'
  have hP := dg P hu he
  have hQ := dg Q hu he'
  let Y := P.Y hg.1 hu he
  let Z := Q.Y hg.1 hu he'
  obtain ⟨B,hB⟩ := discrepancy hg.1 P Q hP hQ
  have hi : Regular E.F Y E.L := P.domain hg he hP
  have lo : Regular E.F Z (-E.L) := Q.domain hg he' hQ
  have bd : ∀ p, ‖Y p - Z p‖ ≤ B := hB
  refine endgame hg hc hd dis E.F Y Z E.L B bd hi ?_
    (deviations hc (proper hg hc) bd hi lo) (deviations hd (proper hg hd) bd hi lo)
  intro A
  obtain ⟨R,hR⟩ := lo A
  exact ⟨R,fun p hp h => hR p hp (neg_le_neg h)⟩

end AlmostFlat.Infinity
end

/-! Gluing integral curves, plus continuous dependence from
Picard–Lindelöf and the group law. -/
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace AlmostFlat.Infinity

open AFModel

variable {X : Plane → Plane} {c d : Curve} {U W : Set ℝ}

structure LocalIntegral (X : Plane → Plane) (c : Curve) (U : Set ℝ) : Prop where
  isOpen : IsOpen U
  interval : IsPreconnected U
  solution : ∀ t ∈ U, HasDerivAt c (X (c t)) t

namespace LocalIntegral

lemma smooth (hc : LocalIntegral X c U) (hX : ContDiff ℝ 1 X) :
    ∀ t ∈ U, ContDiffAt ℝ 1 c t := by
  have hd : ContDiffOn ℝ 1 c U := by
    rw [show (1:ℕ∞ω) = 0+1 by simp,contDiffOn_succ_iff_deriv_of_isOpen hc.isOpen,
      contDiffOn_zero]
    have h : DifferentiableOn ℝ c U := fun t ht =>
      (hc.solution t ht).differentiableAt.differentiableWithinAt
    exact ⟨h,by simp,(hX.continuous.comp_continuousOn h.continuousOn).congr
      fun t ht => (hc.solution t ht).deriv⟩
  exact fun _ ht => hd.contDiffAt (hc.isOpen.mem_nhds ht)

lemma local_iff (hX : ContDiff ℝ 1 X) (hc : LocalIntegral X c U)
    (hd : LocalIntegral X d W) {t : ℝ} (ht : t ∈ U) (ht' : t ∈ W) :
    ∀ᶠ s in 𝓝 t, c t = d t ↔ c s = d s := by
  have hcc := (hc.solution _ ht).continuousAt
  have hdc := (hd.solution _ ht').continuousAt
  by_cases he : c t = d t
  · obtain ⟨L,D,hD,hL⟩ := hX.locallyLipschitz (c t)
    have hD' : D ∈ 𝓝 (d t) := he ▸ hD
    have hc' : ∀ᶠ s in 𝓝 t, HasDerivAt c (X (c s)) s :=
      (eventually_mem_set.mpr (hc.isOpen.mem_nhds ht)).mono hc.solution
    have hd' : ∀ᶠ s in 𝓝 t, HasDerivAt d (X (d s)) s :=
      (eventually_mem_set.mpr (hd.isOpen.mem_nhds ht')).mono hd.solution
    have he' := ODE_solution_unique_of_eventually (v := fun _ => X) (s := fun _ => D)
      (Eventually.of_forall fun _ => hL) (hc'.and (hcc hD)) (hd'.and (hdc hD')) he
    filter_upwards [he'] with s hs
    exact iff_of_true he hs
  · filter_upwards [(hcc.sub hdc) (isOpen_ne.mem_nhds (sub_ne_zero.mpr he))] with s hs
    exact iff_of_false he (sub_ne_zero.mp hs)

lemma unique (hX : ContDiff ℝ 1 X) (hc : LocalIntegral X c U)
    (hd : LocalIntegral X d W) {t : ℝ} (ht : t ∈ U) (ht' : t ∈ W)
    (he : c t = d t) : EqOn c d (U ∩ W) := by
  have hp : IsPreconnected (U ∩ W) :=
    isPreconnected_iff_ordConnected.mpr (hc.interval.ordConnected.inter hd.interval.ordConnected)
  intro s hs
  have h := hp.induction₂ (fun x y => c x = d x ↔ c y = d y)
    (fun _ h => (local_iff hX hc hd h.1 h.2).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ e f => e.trans f) (fun _ _ _ _ e => e.symm) ⟨ht,ht'⟩ hs
  exact h.mp he

lemma glue (hX : ContDiff ℝ 1 X) (hc : LocalIntegral X c U)
    (hd : LocalIntegral X d W) {t : ℝ} (ht : t ∈ U) (ht' : t ∈ W)
    (he : c t = d t) :
    ∃ f : Curve, LocalIntegral X f (U ∪ W) ∧ EqOn f c U ∧ EqOn f d W := by
  classical
  let f := U.piecewise c d
  have hfc : EqOn f c U := fun _ hz => piecewise_eq_of_mem _ _ _ hz
  have hfd : EqOn f d W := by
    intro z hz
    by_cases hu : z ∈ U
    · exact (hfc hu).trans (unique hX hc hd ht ht' he ⟨hu,hz⟩)
    · exact piecewise_eq_of_notMem _ _ _ hu
  refine ⟨f,⟨hc.isOpen.union hd.isOpen,hc.interval.union t ht ht' hd.interval,?_⟩,hfc,hfd⟩
  intro z hz
  rcases hz with hz|hz
  · rw [hfc hz]
    exact (hc.solution z hz).congr_of_eventuallyEq (mem_of_superset (hc.isOpen.mem_nhds hz) (fun _ h => hfc h))
  · rw [hfd hz]
    exact (hd.solution z hz).congr_of_eventuallyEq (mem_of_superset (hd.isOpen.mem_nhds hz) (fun _ h => hfd h))

def domain (X : Plane → Plane) (p : Plane) :=
  {t | ∃ U : Set ℝ, ∃ c : Curve, LocalIntegral X c U ∧ 0 ∈ U ∧ c 0 = p ∧ t ∈ U}

theorem maximal (hX : ContDiff ℝ 1 X) (p : Plane) :
    ∃ c : Curve, LocalIntegral X c (domain X p) ∧ 0 ∈ domain X p ∧ c 0 = p := by
  classical
  let T := domain X p
  obtain ⟨γ,hγ,δ,hδ,hsol⟩ := (hX.contDiffAt (x := p)
    ).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have h0 : (0:ℝ) ∈ Ioo (0-δ) (0+δ) := ⟨by linarith,by linarith⟩
  have hT : (0:ℝ) ∈ T :=
    ⟨_,γ,⟨isOpen_Ioo,isPreconnected_Ioo,hsol⟩,h0,hγ,h0⟩
  choose U c h using (show ∀ t ∈ T, ∃ U : Set ℝ, ∃ c : Curve,
    LocalIntegral X c U ∧ 0 ∈ U ∧ c 0 = p ∧ t ∈ U from fun t ht => ht)
  let f : Curve := fun t => if ht : t ∈ T then c t ht t else p
  have sub (t : ℝ) (ht : t ∈ T) : U t ht ⊆ T :=
    fun _ hs => ⟨_,_,(h t ht).1,(h t ht).2.1,(h t ht).2.2.1,hs⟩
  have he (t : ℝ) (ht : t ∈ T) : EqOn f (c t ht) (U t ht) := by
    intro s hs
    have hh := sub t ht hs
    rw [show f s = c s hh s by simp [f,hh]]
    exact unique hX (h s hh).1 (h t ht).1 (h s hh).2.1 (h t ht).2.1
      ((h s hh).2.2.1.trans (h t ht).2.2.1.symm) ⟨(h s hh).2.2.2,hs⟩
  refine ⟨f,⟨?_,?_,?_⟩,hT,((he 0 hT) (h 0 hT).2.1).trans (h 0 hT).2.2.1⟩
  · rw [isOpen_iff_mem_nhds]
    intro t ht
    exact mem_of_superset ((h t ht).1.isOpen.mem_nhds (h t ht).2.2.2) (sub t ht)
  · rw [isPreconnected_iff_ordConnected]
    constructor
    intro t ht s hs
    have hU := (h t ht).1.interval.union 0 (h t ht).2.1 (h s hs).2.1 (h s hs).1.interval
    exact (hU.Icc_subset (Or.inl (h t ht).2.2.2) (Or.inr (h s hs).2.2.2)).trans
      (union_subset (sub t ht) (sub s hs))
  · intro t ht
    have hm := (h t ht).2.2.2
    rw [he t ht hm]
    exact ((h t ht).1.solution t hm).congr_of_eventuallyEq (mem_of_superset
      ((h t ht).1.isOpen.mem_nhds hm) (fun _ h => he t ht h))

end LocalIntegral
end AlmostFlat.Infinity
end
noncomputable section
open Set Filter Metric Real
open scoped ContDiff Topology
namespace AlmostFlat.Infinity
open AFModel

variable {X : Plane → Plane}

variable {Φ : Plane → ℝ → Plane}

lemma local_continuous (hX : ContDiff ℝ 1 X)
    (h0 : ∀ p, Φ p 0 = p) (hΦ : ∀ p, Integral X (Φ p)) (p : Plane) :
    ∀ᶠ z in 𝓝 (p,(0:ℝ)), ContinuousAt (Function.uncurry Φ) z := by
  obtain ⟨δ,hδ,a,r,L,K,hr,hpl⟩ := IsPicardLindelof.of_contDiffAt_one
    (hX.contDiffAt (x := p))
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  obtain ⟨A,hA,hA'⟩ := (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  let D := ball p (r : ℝ) ×ˢ Ioo (0-δ) (0+δ)
  have ho : IsOpen D := isOpen_ball.prod isOpen_Ioo
  have ht : (0:ℝ) ∈ Ioo (0-δ) (0+δ) := ⟨by linarith,by linarith⟩
  have hm : (p,(0:ℝ)) ∈ D := ⟨mem_ball_self hr',ht⟩
  have he : EqOn (Function.uncurry Φ) A D := by
    rintro ⟨q,t⟩ ⟨hq,ht'⟩
    obtain ⟨hqA,hAq⟩ := hA q (ball_subset_closedBall hq)
    have hi : LocalIntegral X (fun t => A (q,t)) (Ioo (0-δ) (0+δ)) :=
      ⟨isOpen_Ioo,isPreconnected_Ioo,fun s hs =>
        (hAq s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)⟩
    have hj : LocalIntegral X (Φ q) univ :=
      ⟨isOpen_univ,isPreconnected_univ,fun s _ => hΦ q s⟩
    exact hj.unique hX hi (mem_univ _) ht ((h0 q).trans hqA.symm) ⟨mem_univ t,ht'⟩
  filter_upwards [ho.mem_nhds hm] with z hz
  have hc : ContinuousOn A D := hA'.mono (Set.prod_mono ball_subset_closedBall Ioo_subset_Icc_self)
  exact (hc.congr he).continuousAt (ho.mem_nhds hz)

lemma global_continuous (hX : ContDiff ℝ 1 X)
    (h0 : ∀ p, Φ p 0 = p) (hΦ : ∀ p, Integral X (Φ p)) :
    Continuous (Function.uncurry Φ) := by
  have hadd (p : Plane) (s t : ℝ) : Φ (Φ p s) t = Φ p (t+s) := by
    have he : Φ (Φ p s) 0 = Φ p (0+s) := by rw [h0,zero_add]
    exact congrFun ((hΦ _).unique hX ((hΦ p).shift s) (t := 0) he) t
  rw [continuous_iff_continuousAt]
  rintro ⟨p,t⟩
  let P := fun s : ℝ => ContinuousAt (fun q => Φ q s) p
  have step (s u : ℝ) (h : ContinuousAt (Function.uncurry Φ) (Φ p s,u-s))
      (hs : P s) : P u := by
    have h' := h.comp (f := fun q => (Φ q s,u-s)) (x := p) (hs.prodMk_nhds continuousAt_const)
    simpa only [P,Function.comp_def,Function.uncurry_apply_pair,hadd,sub_add_cancel] using h'
  have hP : P 0 := by
    change ContinuousAt (fun q => Φ q 0) p
    simp only [h0]
    exact continuousAt_id
  have he := isPreconnected_univ.induction₂ (fun s u => P s ↔ P u) (by
    intro s _
    have h₁ : ContinuousAt (fun u : ℝ => (Φ p s,u-s)) s :=
      continuousAt_const.prodMk_nhds (continuousAt_id.sub continuousAt_const)
    have h₂ : ContinuousAt (fun u : ℝ => (Φ p u,s-u)) s :=
      (hΦ p).cont.continuousAt.prodMk_nhds (continuousAt_const.sub continuousAt_id)
    have h := local_continuous hX h0 hΦ (Φ p s)
    rw [← sub_self s] at h
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [h₁ h,h₂ h] with u hu hv
    exact ⟨step s u hu,step u s hv⟩)
    (fun _ _ _ _ _ _ e f => e.trans f) (fun _ _ _ _ e => e.symm) (mem_univ 0) (mem_univ t)
  have ht : ContinuousAt (fun z : Plane × ℝ => (Φ z.1 t,z.2-t)) (p,t) :=
    ((he.mp hP).comp (x := (p,t)) (f := Prod.fst) continuousAt_fst).prodMk_nhds (continuousAt_snd.sub continuousAt_const)
  have hc : ContinuousAt (Function.uncurry Φ) (Φ p t,t-t) := by
    rw [sub_self]
    exact (local_continuous hX h0 hΦ _).self_of_nhds
  simpa only [Function.comp_def,Function.uncurry_apply_pair,hadd,sub_add_cancel,
    Function.uncurry_def] using hc.comp (x := (p,t))
    (f := fun z : Plane × ℝ => (Φ z.1 t,z.2-t)) ht

end AlmostFlat.Infinity
end

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace AlmostFlat.Infinity
open AFModel AlmostFlat.Ends AlmostFlat.Rotation
variable {g : MetricField} {K : Set Plane} {E : Extension g K} {F : Flow (E.V E.n)} {u : Plane}
    {S : Section E F}

lemma Section.vertical_affine (S : Section E F) (hg : riemannian g) {p : Plane}
    (hp : E.h p = S.m) {Y : Plane → Plane}
    (hd : ∀ᶠ x in 𝓝 p, HasFDerivAt Y (E.F.A x) x) :
    ∀ᶠ q in 𝓝 p, Y (S.project q) - Y q = S.time q • E.n := by
  have hpR : E.R < ‖p‖ := S.high_out (by rw [hp];exact S.above)
  have hp0 : S.time p = 0 := S.time_eq hg (t:=0) (p:=p) (by rw [F.origin,hp])
  have h0 : Tendsto (Function.uncurry F.Φ) (𝓝 (p,0)) (𝓝 p) := by
    simpa only [show Function.uncurry F.Φ (p,0) = p from F.origin p] using
      (F.continuous.continuousAt (x:=(p,0))).tendsto
  have he : ∀ᶠ z : Plane × ℝ in 𝓝 (p,0), HasDerivAt (Y ∘ F.Φ z.1) E.n z.2 := by
    filter_upwards [h0.eventually hd,h0.eventually (continuous_norm.continuousAt
      (lt_mem_nhds hpR))] with z hz h
    change HasFDerivAt Y (E.F.A (F.Φ z.1 z.2)) (F.Φ z.1 z.2) at hz
    change E.R < ‖F.Φ z.1 z.2‖ at h
    have hx := hz.comp_hasDerivAt z.2 (F.integral z.1 z.2)
    rw [← E.agrees _ h,E.apply_V hg] at hx
    exact hx
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp he
  have ht : Tendsto S.time (𝓝 p) (𝓝 0) := by
    simpa only [hp0] using ((S.time_cont hg).continuousAt (x := p)).tendsto
  filter_upwards [ball_mem_nhds p hr,ht (ball_mem_nhds 0 hr)] with q hq hτ
  let f := fun t => Y (F.Φ q t) - t • E.n
  have hzero (t : ℝ) (ht : t ∈ ball (0:ℝ) r) : HasFDerivAt f (0 : ℝ →L[ℝ] Plane) t := by
    have hd : HasDerivAt (Y ∘ F.Φ q) E.n t :=
      hb (y:=(q,t)) (by rw [Prod.dist_eq,max_lt_iff]; exact ⟨hq,ht⟩)
    have hx := (hd.sub ((hasDerivAt_id' t).smul_const E.n)).hasFDerivAt
    simpa only [one_smul,sub_self,ContinuousLinearMap.toSpanSingleton_zero] using! hx
  have hEq : f (S.time q) = f 0 := (convex_ball (0:ℝ) r).is_const_of_fderivWithin_eq_zero
    (fun t ht => (hzero t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hzero t ht).hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffOn t ht))
    hτ (mem_ball_self hr)
  have hEq' : Y (S.project q) - S.time q • E.n = Y q := by
    simpa only [f,F.origin,zero_smul,sub_zero,Section.project] using hEq
  rw [sub_eq_iff_eq_add.mp hEq']
  abel

namespace Chart
theorem near_level (C : Chart S u) (hg : riemannian g) {p : Plane}
    (hp : E.h p = S.m) {Y : Plane → Plane}
    (hd : ∀ᶠ x in 𝓝 p, HasFDerivAt Y (E.F.A x) x) :
    ∀ᶠ q in 𝓝 p, Y q - Y p = (C.x q - C.x p) • u + (S.time p - S.time q) • E.n := by
  have hpR : E.R < ‖p‖ := S.high_out (by rw [hp];exact S.above)
  have hp0 : S.time p = 0 := S.time_eq hg (t:=0) (p:=p) (by rw [F.origin,hp])
  have hpH : C.H (C.x p) = p := (C.right p).trans (S.fixation hg hp)
  have ha := along_affine hg C.integral (t:=C.x p) (by rw [hpH];exact hpR)
    (Y:=Y) (by rw [hpH];exact hd)
  filter_upwards [S.vertical_affine hg hp hd,C.continuous.continuousAt.eventually ha] with q hv hh
  rw [hpH,C.right] at hh
  rw [hp0,zero_sub,neg_smul,← hh,← hv]
  abel

theorem near_D (C : Chart S u) (hg : riemannian g) {p : Plane}
    (hp : E.h p = S.m) {Y : Plane → Plane}
    (hd : ∀ᶠ x in 𝓝 p, HasFDerivAt Y (E.F.A x) x) :
    ∀ᶠ q in 𝓝 p, Y q - Y p = C.D q - C.D p := by
  filter_upwards [C.near_level hg hp hd] with q hq
  rw [hq,D,D]
  module
end Chart
end AlmostFlat.Infinity
end

/-! # Exterior transport

Along a segment of an exterior flow line, switching the local primitive
changes it by a translation. Accordingly the difference between nearby
orbits in these charts stays constant for the full segment.
-/

noncomputable section
open Set Filter Metric
open scoped Topology
namespace AlmostFlat.Infinity
open AFModel AlmostFlat.Ends

variable {g : MetricField} {K : Set Plane} {E : Extension g K}

lemma primitive_diff {p : Plane} {A B : Plane → Plane}
    (hA : ∀ᶠ q in 𝓝 p, HasFDerivAt A (E.F.A q) q)
    (hB : ∀ᶠ q in 𝓝 p, HasFDerivAt B (E.F.A q) q) :
    ∀ᶠ q in 𝓝 p, A q - A p = B q - B p := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hA.and hB)
  have hd (q : Plane) (hq : q ∈ ball p r) : HasFDerivAt (A-B) (0 : Plane →L[ℝ] Plane) q := by
    simpa only [sub_self] using (h hq).1.sub (h hq).2
  filter_upwards [ball_mem_nhds p hr] with q hq
  have he := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball p r).isPreconnected
    (f := A-B) (𝕜 := ℝ) (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).fderiv) hq (mem_ball_self hr)
  change A q - B q = A p - B p at he
  rw [←sub_eq_zero,sub_sub_sub_comm,he,sub_self]

lemma exterior_chart (hg : riemannian g) {x : Plane} (hx : E.R < ‖x‖) :
    ∃ (r : ℝ) (Y : Plane → Plane), 0 < r ∧
      ∀ y ∈ ball x r, E.R < ‖y‖ ∧ HasFDerivAt Y (E.F.A y) y := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (continuous_norm.continuousAt (lt_mem_nhds hx))
  have hs : ball x r ⊆ Kᶜ := fun _ hy hk => (lt_of_lt_of_le (h hy) (E.contains _ hk)).false
  obtain ⟨Y,hY⟩ := E.F.primitive hg isOpen_ball (convex_ball x r) hs
  exact ⟨r,Y,hr,fun y hy => ⟨h hy,hY y hy⟩⟩

variable {v : Plane} {F : Flow (E.V v)}

private def sameDiff (F : Flow (E.V v)) (p : Plane) (s t : ℝ) : Prop :=
  ∀ A B : Plane → Plane,
    (∀ᶠ q in 𝓝 (F.Φ p s), HasFDerivAt A (E.F.A q) q) →
    (∀ᶠ q in 𝓝 (F.Φ p t), HasFDerivAt B (E.F.A q) q) →
    ∀ᶠ q in 𝓝 p, B (F.Φ q t) - B (F.Φ p t) = A (F.Φ q s) - A (F.Φ p s)

private lemma nearby_diff (hg : riemannian g) {p : Plane} {s : ℝ} (hs : E.R < ‖F.Φ p s‖) :
    ∀ᶠ u in 𝓝 s, sameDiff F p s u := by
  obtain ⟨r,Y,hr,hY⟩ := exterior_chart hg hs
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp
    ((F.continuous.continuousAt (x := (p,s))).preimage_mem_nhds (ball_mem_nhds _ hr))
  have inside (q : Plane) (hq : q ∈ ball p δ) (u : ℝ) (hu : u ∈ ball s δ) :
      F.Φ q u ∈ ball (F.Φ p s) r :=
    h (show (q,u) ∈ ball (p,s) δ by rw [mem_ball,Prod.dist_eq];exact max_lt hq hu)
  have dy (q : Plane) (hq : q ∈ ball p δ) (u : ℝ) (hu : u ∈ ball s δ) :
      HasDerivAt (Y ∘ F.Φ q) v u := by
    obtain ⟨hR,hD⟩ := hY _ (inside q hq u hu)
    have hd := hD.comp_hasDerivAt u (F.integral q u)
    rw [← E.agrees _ hR,E.apply_V hg] at hd
    exact hd
  have hp := mem_ball_self (x := p) hδ
  have tr (t : ℝ) (ht : t ∈ ball s δ) {A : Plane → Plane}
      (hA : ∀ᶠ q in 𝓝 (F.Φ p t), HasFDerivAt A (E.F.A q) q) :
      ∀ᶠ q in 𝓝 p, A (F.Φ q t) - A (F.Φ p t) = Y (F.Φ q t) - Y (F.Φ p t) := by
    have chart : ∀ᶠ y in 𝓝 (F.Φ p t), HasFDerivAt Y (E.F.A y) y := by
      filter_upwards [isOpen_ball.mem_nhds (inside p hp t ht)] with y hy
      exact (hY y hy).2
    have cont : Continuous (fun q => F.Φ q t) :=
      F.continuous.comp (continuous_id.prodMk continuous_const)
    exact cont.continuousAt.tendsto.eventually (primitive_diff hA chart)
  filter_upwards [ball_mem_nhds s hδ] with u hu
  intro A B hA hB
  filter_upwards [ball_mem_nhds p hδ,tr s (mem_ball_self hδ) hA,tr u hu hB] with q hq ha hb
  rw [ha,hb]
  have hd (x : ℝ) (hx : x ∈ ball s δ) :
      HasDerivAt ((Y ∘ F.Φ q) - (Y ∘ F.Φ p)) 0 x := by
    simpa only [sub_self] using (dy q hq x hx).sub (dy p hp x hx)
  exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s δ).isPreconnected
    (f := (Y ∘ F.Φ q) - (Y ∘ F.Φ p))
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) hu (mem_ball_self hδ)

theorem carry_dir (hg : riemannian g) (p : Plane) (t : ℝ)
    (good : ∀ s ∈ uIcc 0 t, E.R < ‖F.Φ p s‖) {A B : Plane → Plane}
    (hA : ∀ᶠ q in 𝓝 p, HasFDerivAt A (E.F.A q) q)
    (hB : ∀ᶠ q in 𝓝 (F.Φ p t), HasFDerivAt B (E.F.A q) q) :
    ∀ᶠ q in 𝓝 p, B (F.Φ q t) - B (F.Φ p t) = A q - A p := by
  have near (x : ℝ) (hx : x ∈ uIcc 0 t) :
      ∀ᶠ u in 𝓝[uIcc 0 t] x, sameDiff F p x u :=
    (nearby_diff hg (good x hx)).filter_mono nhdsWithin_le_nhds
  have trans (x y z : ℝ) (_ : x ∈ uIcc 0 t) (hy : y ∈ uIcc 0 t) (_ : z ∈ uIcc 0 t)
      (hxy : sameDiff F p x y) (hyz : sameDiff F p y z) : sameDiff F p x z := by
    intro L R hL hR
    obtain ⟨r,Y,hr,hY⟩ := exterior_chart hg (good y hy)
    have h : ∀ᶠ q in 𝓝 (F.Φ p y), HasFDerivAt Y (E.F.A q) q := by
      filter_upwards [ball_mem_nhds _ hr] with q hq
      exact (hY q hq).2
    filter_upwards [hxy L Y hL h,hyz Y R h hR] with q hl hr'
    exact hr'.trans hl
  have symm (x y : ℝ) (_ : x ∈ uIcc 0 t) (_ : y ∈ uIcc 0 t)
      (h : sameDiff F p x y) : sameDiff F p y x := by
    intro L R hL hR
    exact (h R L hR hL).mono fun _ he => he.symm
  have h := isPreconnected_uIcc.induction₂ (sameDiff F p) near trans symm
    left_mem_uIcc right_mem_uIcc
  simpa only [F.origin] using h A B (by rw [F.origin];exact hA) hB

theorem carry {F : Flow (E.V E.n)} (hg : riemannian g) (p : Plane) (t : ℝ)
    (good : ∀ s ∈ uIcc 0 t, E.R < ‖F.Φ p s‖) {A B : Plane → Plane}
    (hA : ∀ᶠ q in 𝓝 p, HasFDerivAt A (E.F.A q) q)
    (hB : ∀ᶠ q in 𝓝 (F.Φ p t), HasFDerivAt B (E.F.A q) q) :
    ∀ᶠ q in 𝓝 p, B (F.Φ q t) - B (F.Φ p t) = A q - A p :=
  carry_dir hg p t good hA hB

end AlmostFlat.Infinity
end

/-! Above the compact part of the height, and on both ends of the transverse
coordinate, the flow chart integrates the original parallel coframe. -/
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace AlmostFlat.Infinity
open AFModel AlmostFlat.Ends AlmostFlat.Rotation
variable {g : MetricField} {K : Set Plane} {E : Extension g K} {F : Flow (E.V E.n)} {u : Plane}
    {S : Section E F}

lemma Section.stay_high (S : Section E F) (hg : riemannian g) {p : Plane}
    (hp : S.B < E.h p) (t : ℝ) (ht : t ∈ uIcc 0 (S.time p)) : E.R < ‖F.Φ p t‖ := by
  apply S.high_out
  have h : S.B < E.h (F.Φ p 0) := by rw [F.origin]; exact hp
  have hm : S.B < E.h (F.Φ p (S.time p)) := by rw [S.reaches]; exact S.above
  rcases mem_uIcc.mp ht with h' | h'
  · have he := high_rise (E.continuous.comp (F.integral p).cont) (S.rising hg p) h h'.1
    simp only [Function.comp_apply] at he
    linarith [h'.1]
  · have he := high_rise (E.continuous.comp (F.integral p).cont) (S.rising hg p) hm h'.1
    simp only [Function.comp_apply] at he
    linarith [h'.1]

namespace Chart
variable (C : Chart S u)

theorem differential (hg : riemannian g) {p : Plane}
    (h : ∀ t ∈ uIcc 0 (S.time p), E.R < ‖F.Φ p t‖) :
    HasFDerivAt C.D (E.F.A p) p := by
  have hp : E.R < ‖p‖ := by simpa only [F.origin] using h 0 left_mem_uIcc
  obtain ⟨r,A,hr,ha⟩ := exterior_chart hg hp
  obtain ⟨s,B,hs,hb⟩ := exterior_chart hg (h _ right_mem_uIcc)
  have hd : ∀ᶠ q in 𝓝 p, HasFDerivAt A (E.F.A q) q := by
    filter_upwards [ball_mem_nhds p hr] with q hq using (ha q hq).2
  have he : ∀ᶠ q in 𝓝 (F.Φ p (S.time p)), HasFDerivAt B (E.F.A q) q := by
    filter_upwards [ball_mem_nhds _ hs] with q hq using (hb q hq).2
  have hc : Continuous (fun q => F.Φ q (S.time p)) :=
    F.continuous.comp (continuous_id.prodMk continuous_const)
  have hn := hc.continuousAt.eventually (C.near_D hg (S.reaches p) he)
  have hA := (ha p (mem_ball_self hr)).2
  apply ((hA.sub_const (A p)).add_const (C.D p)).congr_of_eventuallyEq
  filter_upwards [carry hg p (S.time p) h hd he,hn] with q hq hx
  change C.D q = A q - A p + C.D p
  rw [← hq,hx,C.D_flow hg,C.D_flow hg]
  abel

theorem good (hg : riemannian g) (_hu : u ≠ 0) (_hu' : E.L u = 0) :
    ∃ R₁ : ℝ, ∀ p, S.B < E.h p ∨ R₁ < |C.x p| → HasFDerivAt C.D (E.F.A p) p := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall 0 E.R).bddAbove_image C.continuous.abs.continuousOn
  refine ⟨M,fun p hp => C.differential hg ?_⟩
  rcases hp with hp|hp
  · exact S.stay_high hg hp
  intro t _
  by_contra! ht
  have h : |C.x (F.Φ p t)| ≤ M := hM (mem_image_of_mem _ (Metric.mem_closedBall.mpr
    (by rw [dist_zero_right];exact ht)))
  rw [C.x_flow hg] at h
  exact hp.not_ge h

end Chart
end AlmostFlat.Infinity
end

/-! The accepted problem assumes geodesic completeness. The fields used
in the end charts are parallel outside a disk. If an orbit returns to
the disk arbitrarily close to a finite endpoint, it has a convergent
subsequence. Otherwise it agrees there with a global geodesic. -/
noncomputable section
open Set Filter Metric AFModel
open scoped ContDiff Topology
namespace AlmostFlat.Infinity

variable {g : MetricField} {K : Set Plane} {E : Extension g K} {v : Plane}
  {U : Set ℝ} {p : Plane} {c : Curve}

lemma LocalIntegral.lift_outside (hc : LocalIntegral (E.V v) c U)
    (hg : riemannian g) {s : ℝ} (hs : s ∈ U) (he : E.R < ‖c s‖) :
    HasDerivAt (fun t => (c t,E.V v (c t))) (AlmostFlat.flow g (c s,E.V v (c s))) s := by
  have hp : c s ∉ K := fun h => he.not_ge (E.contains _ h)
  have h := hc.solution s hs
  have hd := ((E.smooth_V hg v).differentiable one_ne_zero (c s)).hasFDerivAt.comp_hasDerivAt s h
  have hA := (((E.F.smooth _ hp).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s h).clm_apply hd
  have hz : HasDerivAt (fun t => E.F.A (c t) (E.V v (c t))) 0 s := by
    apply (hasDerivAt_const s v).congr_of_eventuallyEq
    filter_upwards [h.continuousAt.norm (lt_mem_nhds he)] with t ht
    rw [← E.agrees _ ht,E.apply_V hg]
  have heq := hA.unique hz
  rw [E.F.rule _ hp] at heq
  refine h.prodMk (hd.congr_deriv ?_)
  apply (E.F.invertible hg hp).injective
  rw [map_neg]
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact heq)

lemma LocalIntegral.follow (hc : LocalIntegral (E.V v) c U)
    (hg : riemannian g) (hcomp : complete g)
    {D : Set ℝ} (hD : IsOpen D) (hI : IsPreconnected D) (hu : D ⊆ U)
    (ho : ∀ t ∈ D, E.R < ‖c t‖) (hn : D.Nonempty) :
    ∃ f : Curve, Continuous f ∧ EqOn c f D := by
  obtain ⟨a,ha⟩ := hn
  let x := fun t => (c t,E.V v (c t))
  obtain ⟨z,hz,hz'⟩ := hcomp (x a).1 (x a).2
  let y := fun t => z (t-a)
  have h0 : x a = y a := by simp only [y,sub_self,hz]
  have hy (t : ℝ) : HasDerivAt y (AlmostFlat.flow g (y t)) t := by
    have ht := (hz' (t-a)).scomp t ((hasDerivAt_id' t).sub_const a)
    rw [one_smul] at ht
    exact ht
  have hx (t : ℝ) (ht : t ∈ D) : HasDerivAt x (AlmostFlat.flow g (x t)) t :=
    hc.lift_outside hg (hu ht) (ho t ht)
  have hstep (t : ℝ) (ht : t ∈ D) : ∀ᶠ s in 𝓝 t, x t = y t ↔ x s = y s := by
    have cx := (hx t ht).continuousAt
    have cy := (hy t).continuousAt
    by_cases e : x t = y t
    · obtain ⟨L,S,hS,hL⟩ := (smooth_flow hg).locallyLipschitz (x t)
      have hS' : S ∈ 𝓝 (y t) := e ▸ hS
      have ex : ∀ᶠ s in 𝓝 t, HasDerivAt x (AlmostFlat.flow g (x s)) s :=
        (eventually_mem_set.mpr (hD.mem_nhds ht)).mono hx
      have he := ODE_solution_unique_of_eventually (v := fun _ => AlmostFlat.flow g)
        (s := fun _ => S) (Eventually.of_forall fun _ => hL) (ex.and (cx hS))
        ((Eventually.of_forall hy).and (cy hS')) e
      exact he.mono fun _ h => iff_of_true e h
    · filter_upwards [(cx.sub cy) (isOpen_ne.mem_nhds (sub_ne_zero.mpr e))] with s hs
      exact iff_of_false e (sub_ne_zero.mp hs)
  refine ⟨fun t => (y t).1, (continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt).fst,?_⟩
  intro s hs
  have e := hI.induction₂ (fun r t => x r = y r ↔ x t = y t)
    (fun t ht => (hstep t ht).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ e f => e.trans f) (fun _ _ _ _ e => e.symm) ha hs
  exact congrArg Prod.fst (e.mp h0)

lemma LocalIntegral.accumulate (hc : LocalIntegral (E.V v) c U)
    (hg : riemannian g) (hcomp : complete g) {t : ℝ} (ht : t ∈ closure U) :
    ∃ x : ℕ → ℝ, (∀ i, x i ∈ U) ∧ Tendsto x atTop (𝓝 t) ∧
      ∃ q : Plane, Tendsto (fun i => c (x i)) atTop (𝓝 q) := by
  by_cases h : t ∈ closure (U ∩ c ⁻¹' closedBall 0 E.R)
  · obtain ⟨x,hx,hxt⟩ := mem_closure_iff_seq_limit.mp h
    obtain ⟨q,_,σ,hσ,hq⟩ := (isCompact_closedBall (0 : Plane) E.R).tendsto_subseq
      (x := fun i => c (x i)) (fun i => (hx i).2)
    exact ⟨x ∘ σ,fun i => (hx _).1,hxt.comp hσ.tendsto_atTop,q,hq⟩
  obtain ⟨a,b,⟨ha,hb⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (isClosed_closure.isOpen_compl.mem_nhds h)
  let D := U ∩ Ioo a b
  have ho : IsOpen D := hc.isOpen.inter isOpen_Ioo
  have hi : IsPreconnected D := isPreconnected_iff_ordConnected.mpr
    (hc.interval.ordConnected.inter isPreconnected_Ioo.ordConnected)
  have hout : ∀ s ∈ D, E.R < ‖c s‖ := by
    intro s hs
    by_contra! hle
    exact hsub hs.2 (subset_closure ⟨hs.1,mem_closedBall.mpr (by simpa using hle)⟩)
  obtain ⟨x,hx,hxt⟩ := mem_closure_iff_seq_limit.mp ht
  have hD : ∀ᶠ i in atTop, x i ∈ D :=
    (hxt.eventually (Ioo_mem_nhds ha hb)).mono fun i h' => ⟨hx i,h'⟩
  obtain ⟨i,hi'⟩ := hD.exists
  obtain ⟨f,hf,he⟩ := hc.follow hg hcomp ho hi inter_subset_left hout ⟨x i,hi'⟩
  exact ⟨x,hx,hxt,f t, (hf.continuousAt.tendsto.comp hxt).congr'
    (hD.mono fun _ h' => (he h').symm)⟩

lemma LocalIntegral.closed (hc : LocalIntegral (E.V v) c (domain (E.V v) p))
    (h0 : 0 ∈ domain (E.V v) p) (hp : c 0 = p) (hg : riemannian g)
    (hcomp : complete g) : IsClosed (domain (E.V v) p) := by
  let X := E.V v
  have hX := E.smooth_V hg v
  apply isClosed_of_closure_subset
  intro t ht
  obtain ⟨x,hx,ht',q,hq⟩ := hc.accumulate hg hcomp ht
  obtain ⟨δ,hδ,a,r,L,K,hr,hpl⟩ := IsPicardLindelof.of_contDiffAt_one
    (hX.contDiffAt (x := q))
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hc0 : ∀ᶠ i in atTop, c (x i) ∈ closedBall q (r:ℝ) := hq (closedBall_mem_nhds q hr')
  have ht0 : ∀ᶠ i in atTop, x i ∈ Ioo (t-δ) (t+δ) :=
    ht' (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨i,hc',ht''⟩ := (hc0.and ht0).exists
  obtain ⟨d,hd,hd'⟩ := (hpl (x i)).exists_eq_forall_mem_Icc_hasDerivWithinAt hc'
  have hi : LocalIntegral X d (Ioo (x i-δ) (x i+δ)) :=
    ⟨isOpen_Ioo,isPreconnected_Ioo,fun s hs =>
      (hd' s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)⟩
  obtain ⟨f,hf,hfc,_⟩ := hc.glue hX hi (hx i) ⟨by linarith,by linarith⟩ hd.symm
  change x i ∈ Ioo (t-δ) (t+δ) at ht''
  exact ⟨_,f,hf,Or.inl h0,(hfc h0).trans hp,Or.inr
    ⟨by linarith [ht''.2],by linarith [ht''.1]⟩⟩

lemma global_integral (hg : riemannian g) (hcomp : complete g)
    (E : Extension g K) (v : Plane) (p : Plane) :
    ∃ c : Curve, c 0 = p ∧ Integral (E.V v) c := by
  obtain ⟨c,hc,h0,hp⟩ := LocalIntegral.maximal (E.smooth_V hg v) p
  have h : IsClopen (LocalIntegral.domain (E.V v) p) :=
    ⟨hc.closed h0 hp hg hcomp,hc.isOpen⟩
  exact ⟨c,hp,fun t => hc.solution _ (by rw [h.eq_univ ⟨0,h0⟩]; trivial)⟩

theorem flow_existence (hg : riemannian g) (hcomp : complete g) : FlowExistence g := by
  intro K E v
  choose Φ h0 hΦ using global_integral hg hcomp E v
  exact ⟨Φ,global_continuous (E.smooth_V hg v) h0 hΦ,h0,hΦ⟩

end AlmostFlat.Infinity
end

theorem AlmostFlat.solution : AFModel.Question := by
  intro g K c d hg hc hd
  exact AlmostFlat.Infinity.conclusion hg
    (AlmostFlat.Infinity.flow_existence hg.1 hg.2.1)
    (fun C hu he => C.good hg.1 hu he) hc hd

noncomputable section
namespace AFBridge
open scoped ContDiff
open AFModel
open OMA.S_mo_439242 (Point PlaneMetric det inverseEntry coordinateDeriv gaussCurvature)

/-- Positive definiteness in the two coordinate presentations, by completing the square. -/
theorem riem (m : PlaneMetric) : riemannian (metric m) := by
  refine ⟨fun i j => (m.smooth i j).comp smooth_toPoint,
    fun p i j => m.symmetric i j (toPoint p), ?_⟩
  intro p v hv
  obtain ⟨ha, hd⟩ := m.positive (toPoint p)
  apply (mul_pos_iff_of_pos_left ha).mp
  simp only [form, Fin.sum_univ_two, metric, Matrix.of_apply, m.symmetric 1 0]
  set a := m.g 0 0 (toPoint p)
  set b := m.g 0 1 (toPoint p)
  set d := m.g 1 1 (toPoint p)
  have he : a * (a * v 0 * v 0 + b * v 0 * v 1 + (b * v 1 * v 0 + d * v 1 * v 1)) =
      (a * v 0 + b * v 1) ^ 2 + (a * d - b ^ 2) * (v 1) ^ 2 := by ring
  rw [he]
  by_cases hz : v 1 = 0
  · have hn : v 0 ≠ 0 := by
      intro hh
      apply hv
      funext i
      fin_cases i
      · exact hh
      · exact hz
    simp only [hz, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
    exact sq_pos_of_ne_zero (mul_ne_zero ha.ne' hn)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hz))

lemma metric_entry (m : PlaneMetric) (p : Point) (i j : Axis) :
    metric m (toPlane p) i j = m.g i j p := by
  simp only [metric, Matrix.of_apply, point_plane]

theorem det_eq (m : PlaneMetric) (p : Point) :
    (metric m (toPlane p)).det = det m p := by
  simp only [Matrix.det_fin_two, metric_entry, m.symmetric 1 0, det, sq]

lemma inverse_entry (m : PlaneMetric) (p : Point) (k l : Axis) :
    (metric m (toPlane p))⁻¹ k l = inverseEntry m k l p := by
  rw [Matrix.inv_def, det_eq, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul,
    Matrix.adjugate_fin_two, inverseEntry, div_eq_mul_inv, mul_comm]
  fin_cases k <;> fin_cases l <;> simp [metric_entry, m.symmetric 1 0]

/-- The two directional derivatives are the ordinary partial derivatives. -/
lemma coordinate_eq (i : Axis) (f : Plane → ℝ) (F : Point → ℝ)
    (hf : ContDiff ℝ ∞ f) (he : ∀ x, f (toPlane x) = F x) (p : Point) :
    coordDeriv i f (toPlane p) = coordinateDeriv i F p := by
  have hd := (hf.differentiable (by simp) (toPlane p)).hasFDerivAt
  fin_cases i
  · have h : HasDerivAt (fun x : ℝ => toPlane (x, p.2)) (Pi.single 0 (1 : ℝ)) p.1 := by
      rw [hasDerivAt_pi]
      intro j
      fin_cases j
      · simpa [toPlane, OMA.S_mo_439242.coord] using hasDerivAt_id' p.1
      · simpa [toPlane, OMA.S_mo_439242.coord] using hasDerivAt_const p.1 p.2
    have hd' := hd.comp_hasDerivAt _ h
    simpa [coordinateDeriv, coordDeriv, Function.comp_def, he] using hd'.deriv.symm
  · have h : HasDerivAt (fun y : ℝ => toPlane (p.1, y)) (Pi.single 1 (1 : ℝ)) p.2 := by
      rw [hasDerivAt_pi]
      intro j
      fin_cases j
      · simpa [toPlane, OMA.S_mo_439242.coord] using hasDerivAt_const p.2 p.1
      · simpa [toPlane, OMA.S_mo_439242.coord] using hasDerivAt_id' p.2
    have hd' := hd.comp_hasDerivAt _ h
    simpa [coordinateDeriv, coordDeriv, Function.comp_def, he] using hd'.deriv.symm

theorem christ (m : PlaneMetric) (k i j : Fin 2) (p : Point) :
    christoffel (metric m) k i j (toPlane p) = OMA.S_mo_439242.christoffel m k i j p := by
  have h (a b l : Axis) :
      coordDeriv a (fun x => metric m x b l) (toPlane p) = coordinateDeriv a (m.g b l) p :=
    coordinate_eq a _ _ ((riem m).1 b l) (fun x => metric_entry m x b l) p
  simp only [christoffel, OMA.S_mo_439242.christoffel, inverse_entry, h]
  ring

theorem gauss (m : PlaneMetric) (p : Point) :
    gaussian (metric m) (toPlane p) = gaussCurvature m p := by
  have h (a k i j : Axis) :
      coordDeriv a (christoffel (metric m) k i j) (toPlane p) =
      coordinateDeriv a (OMA.S_mo_439242.christoffel m k i j) p :=
    coordinate_eq a _ _ (AlmostFlat.smooth_christoffel (riem m) k i j) (christ m k i j) p
  unfold gaussian gaussCurvature
  rw [det_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [metric_entry, m.symmetric k 0, curvatureComponent, h, christ]

end AFBridge
end

noncomputable section
namespace AFBridge

open AFModel OMA.S_mo_439242
open scoped ContDiff

lemma curve_smooth {n : ℕ} {c : ℝ → Point} (hc : ContDiff ℝ n c) :
    ContDiff ℝ n (curve c) :=
  (smooth_toPlane.of_le (WithTop.coe_le_coe.mpr le_top)).comp hc

lemma curve_deriv {c : ℝ → Point} (hc : ContDiff ℝ 1 c) (t : ℝ) :
    deriv (curve c) t = toPlane (velocity c t) := by
  apply HasDerivAt.deriv
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact ((hc.fst.differentiable one_ne_zero) t).hasDerivAt
  · simpa [curve, toPlane, coord, velocity] using
      ((hc.snd.differentiable one_ne_zero) t).hasDerivAt

lemma curve_covariant {m : PlaneMetric} {c V : ℝ → Point}
    (hc : ContDiff ℝ 1 c) (hV : ContDiff ℝ 1 V) (t : ℝ)
    (ht : ∀ k, covariantDeriv m c V t k = 0) :
    deriv (curve V) t +
      connection (metric m) (curve c t) (deriv (curve c) t) (curve V t) = 0 := by
  rw [curve_deriv hc, curve_deriv hV]
  funext k
  simp only [Pi.add_apply, Pi.zero_apply, connection, curve, christ]
  exact ht k

lemma curve_geodesic {m : PlaneMetric} {c : ℝ → Point} (hc : geodesic m c) (t : ℝ) :
    deriv (deriv (curve c)) t +
      connection (metric m) (curve c t) (deriv (curve c) t) (deriv (curve c) t) = 0 := by
  have h₁ : ContDiff ℝ 1 c := hc.1.of_le (by simp)
  have h₂ : ContDiff ℝ 2 c := hc.1.of_le (WithTop.coe_le_coe.mpr le_top)
  have hv : ContDiff ℝ 1 (velocity c) :=
    (ContDiff.deriv' h₂.fst).prodMk (ContDiff.deriv' h₂.snd)
  have he : deriv (curve c) = curve (velocity c) := funext (curve_deriv h₁)
  simpa only [he] using curve_covariant h₁ hv t (hc.2 t)

theorem geodesic_flow {m : PlaneMetric} {c : ℝ → Point} (hc : geodesic m c) (t : ℝ) :
    HasDerivAt (fun s => (curve c s, deriv (curve c) s))
      (AlmostFlat.flow (metric m) (curve c t, deriv (curve c) t)) t := by
  have h₂ : ContDiff ℝ 2 (curve c) := curve_smooth (n := 2) (hc.1.of_le (WithTop.coe_le_coe.mpr le_top))
  have h₁ : ContDiff ℝ 1 (deriv (curve c)) := ContDiff.deriv' h₂
  have h := (h₂.differentiable (by norm_num) t).hasDerivAt.prodMk
    (h₁.differentiable one_ne_zero t).hasDerivAt
  rw [eq_neg_of_add_eq_zero_left (curve_geodesic hc t)] at h
  exact h

/-- A geodesic at rest anywhere is the stationary solution everywhere. -/
theorem exterior {m : PlaneMetric} {K : Set Point} {c : ℝ → Point}
    (hc : exteriorGeodesic m K c) :
    completeGeodesic (metric m) (coreSet K) (curve c) := by
  refine ⟨curve_smooth (n := 2) (hc.1.1.of_le (WithTop.coe_le_coe.mpr le_top)), fun t =>
    ⟨?_, ?_, curve_geodesic hc.1 t⟩⟩
  · simpa [coreSet, curve] using hc.2.2 t
  intro h
  let y : ℝ → Plane × Plane := fun _ => (curve c t, 0)
  have hy (u : ℝ) : HasDerivAt y (AlmostFlat.flow (metric m) (y u)) u := by
    have he : AlmostFlat.flow (metric m) (y u) = 0 := by
      ext i <;> simp [y, AlmostFlat.flow, connection]
    rw [he]
    exact hasDerivAt_const _ _
  have h0 := AlmostFlat.flow_unique (riem m) (geodesic_flow hc.1) hy
    (a := t) (by simp [y, h]) 0
  have hv : deriv (curve c) 0 = 0 := congrArg Prod.snd h0
  rw [curve_deriv (hc.1.1.of_le (by simp))] at hv
  exact hc.2.1 ((point_plane _).symm.trans (congrArg toPoint hv))

theorem transport {m : PlaneMetric} {K : Set Point} {p v q w : Point}
    (h : transports m K p v q w) :
    AlmostFlat.carry (metric m) (coreSet K) (toPlane p, toPlane v) (toPlane q, toPlane w) := by
  obtain ⟨c, V, hc, hV, hp, hq, hv, hw, hK, hT⟩ := h
  refine ⟨curve c, curve V, curve_smooth (n := 1) hc, curve_smooth (n := 1) hV,
    congrArg toPlane hp, congrArg toPlane hq, congrArg toPlane hv, congrArg toPlane hw,
    fun t ht => ⟨?_, curve_covariant hc hV t (hT t ht)⟩⟩
  simpa [coreSet, curve] using hK t ht

lemma length_eq (m : PlaneMetric) {c : ℝ → Point} (hc : ContDiff ℝ 1 c) :
    pathLength (metric m) (curve c) = ∫ t in (0 : ℝ)..1, speed m c t := by
  unfold pathLength
  simp only [curve_deriv hc, form, speed, curve, metric_entry]
  rfl

theorem dist_eq (m : PlaneMetric) (p q : Point) :
    planeDist m p q = distance (metric m) (toPlane p) (toPlane q) := by
  unfold planeDist distance
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨c, hc, hp, hq, hr⟩
    exact ⟨curve c, curve_smooth (n := 1) hc, congrArg toPlane hp, congrArg toPlane hq,
      (length_eq m hc).trans hr.symm⟩
  · rintro ⟨u, hu, hp, hq, hr⟩
    let c := toPoint ∘ u
    have hc : ContDiff ℝ 1 c := (smooth_toPoint.of_le (by simp)).comp hu
    have he : curve c = u := funext fun t => plane_point (u t)
    refine ⟨c, hc, (congrArg toPoint hp).trans (point_plane p),
      (congrArg toPoint hq).trans (point_plane q), ?_⟩
    rw [← length_eq m hc, he, hr]

end AFBridge
end

noncomputable section
namespace AFBridge
open AFModel Set MeasureTheory
open OMA.S_mo_439242 (Point PlaneMetric completeMetric det gaussCurvature)

/-- Reindex the integral using the volume-preserving coordinate equivalence. -/
theorem curvature_integral (m : PlaneMetric) {K : Set Point} (hK : IsCompact K) :
    (∫ q in coreSet K, gaussian (metric m) q * Real.sqrt (metric m q).det) =
    ∫ p in K, gaussCurvature m p * Real.sqrt (det m p) := by
  let f (p : Point) := gaussCurvature m p * Real.sqrt (det m p)
  have hq (q : Plane) :
      gaussian (metric m) q * Real.sqrt (metric m q).det = f (toPoint q) := by
    simpa only [gauss, det_eq, plane_point, f] using
      congrArg₂ (fun a b : ℝ => a * Real.sqrt b) (gauss m (toPoint q)) (det_eq m (toPoint q))
  simp_rw [hq]
  change (∫ q in coreSet K, f (toPoint q)) = ∫ p in K, f p
  unfold coreSet
  rw [← integral_indicator (hK.isClosed.measurableSet.preimage smooth_toPoint.continuous.measurable),
    ← integral_indicator hK.isClosed.measurableSet]
  refine Eq.trans ?_ ((volume_preserving_finTwoArrow ℝ).integral_comp' (K.indicator f))
  apply integral_congr_ae
  filter_upwards with q
  change (toPoint ⁻¹' K).indicator (fun q => f (toPoint q)) q = K.indicator f (toPoint q)
  by_cases h : toPoint q ∈ K <;> simp [Set.indicator, h]

/-- Transfer the hypotheses in the statement, using geodesic completeness directly. -/
theorem convert_hypotheses {m : PlaneMetric} {K : Set Point} (hc : completeMetric m)
    (hk : IsCompact K) (hi : IsPreconnected K)
    (hflat : ∀ p ∉ K, gaussCurvature m p = 0)
    (hint : (∫ p in K, gaussCurvature m p * Real.sqrt (det m p)) = 0) :
    hypotheses (metric m) (coreSet K) := by
  have hset : coreSet K = toPlane '' K := by
    ext q
    constructor
    · exact fun h => ⟨toPoint q, h, plane_point q⟩
    · rintro ⟨p,hp,rfl⟩
      simpa only [coreSet, mem_preimage, point_plane] using hp
  refine ⟨riem m, ?_, ?_, ?_, ?_, (curvature_integral m hk).trans hint⟩
  · intro p v
    obtain ⟨c,hg,hp,hv⟩ := hc (toPoint p) (toPoint v)
    refine ⟨fun s => (curve c s, deriv (curve c) s), ?_, geodesic_flow hg⟩
    refine Prod.ext ((congrArg toPlane hp).trans (plane_point p)) ?_
    exact (curve_deriv (hg.1.of_le (by simp)) 0).trans
      ((congrArg toPlane hv).trans (plane_point v))
  · rw [hset]
    exact hk.image smooth_toPlane.continuous
  · rw [hset]
    exact hi.image toPlane smooth_toPlane.continuous.continuousOn
  · intro q hq
    simpa only [plane_point] using (gauss m (toPoint q)).trans (hflat _ hq)

end AFBridge
end

noncomputable section
namespace AFBridge

open AFModel OMA.S_mo_439242

lemma line_iff_smul {w v : Point} (hv : v ≠ 0) :
    sameTangentLine w v ↔ ∃ a : ℝ, toPlane w = a • toPlane v := by
  unfold sameTangentLine
  constructor
  · intro h
    by_cases h₁ : v.1 = 0
    · have h₂ : v.2 ≠ 0 := fun he => hv (Prod.ext h₁ he)
      refine ⟨w.2 / v.2, ?_⟩
      funext i
      fin_cases i <;> simp [toPlane, coord] <;> field_simp
      linarith
    · refine ⟨w.1 / v.1, ?_⟩
      funext i
      fin_cases i <;> simp [toPlane, coord] <;> field_simp
      linarith
  · rintro ⟨a, ha⟩
    have h₁ : w.1 = a * v.1 := congrFun ha 0
    have h₂ : w.2 = a * v.2 := by
      simpa [toPlane, coord] using congrFun ha 1
    rw [h₁, h₂]
    ring

/-- The parallel frame gives the same comparison at arbitrary times as at
the given initial times, independently of the supplied connecting path. -/
theorem parallel_iff {m : PlaneMetric} {K : Set Point} {c d : ℝ → Point} {w : Point}
    (hg : hypotheses (metric m) (coreSet K))
    (hc : exteriorGeodesic m K c) (hd : exteriorGeodesic m K d)
    (h : transports m K (c 0) (velocity c 0) (d 0) w) :
    parallel (metric m) (coreSet K) (curve c) (curve d) ↔ sameTangentLine w (velocity d 0) := by
  obtain ⟨F⟩ := AlmostFlat.Rotation.parallel_frame hg
  have hc' := exterior hc
  have hd' := exterior hd
  have tr : AlmostFlat.carry (metric m) (coreSet K)
      (curve c 0, deriv (curve c) 0) (curve d 0, toPlane w) := by
    rw [curve_deriv (hc.1.1.of_le (by simp))]
    exact transport h
  have hF : F.velocity (curve c) = F.A (curve d 0) (toPlane w) :=
    (F.carry_constant tr).2.2
  rw [line_iff_smul hd.2.1, ← curve_deriv (hd.1.1.of_le (by simp))]
  constructor
  · rintro ⟨s, t, u, V, a, hu, hV, h₀, h₁, -, v₀, v₁, hT⟩
    have mid : AlmostFlat.carry (metric m) (coreSet K)
        (curve c s, deriv (curve c) s) (curve d t, a • deriv (curve d) t) :=
      ⟨u, V, hu, hV, h₀, h₁, v₀, v₁, hT⟩
    have he : F.A (curve c s) (deriv (curve c) s) =
        F.A (curve d t) (a • deriv (curve d) t) := (F.carry_constant mid).2.2
    rw [F.constant_velocity hc', map_smul, F.constant_velocity hd'] at he
    refine ⟨a, (F.invertible hg.1 (hd'.2 0).1).injective ?_⟩
    rw [← hF, map_smul]
    exact he
  · rintro ⟨a, ha⟩
    have hn : a ≠ 0 := by
      intro hz
      apply F.nonzero hg.1 hc'
      rw [hF, ha, hz, zero_smul, map_zero]
    obtain ⟨u, V, hu, hV, h₀, h₁, v₀, v₁, hT⟩ := tr
    exact ⟨0, 0, u, V, a, hu, hV, h₀, h₁, hn, v₀, v₁.trans ha, hT⟩

end AFBridge
end

open AFBridge in
theorem OMA.solution : type_of% @OMA.S_mo_439242.main := by
  intro m K hcomp hk hi hflat hint c d hc hd w hw
  have hg := convert_hypotheses hcomp hk hi hflat hint
  have h := AlmostFlat.solution _ _ _ _ hg (exterior hc) (exterior hd)
  have he := parallel_iff hg hc hd hw
  constructor
  · intro hn
    obtain ⟨s,t,eq⟩ := h.1 (mt he.mp hn)
    exact ⟨s,t,by simpa only [curve,point_plane] using congrArg toPoint eq⟩
  · intro hp
    obtain ⟨B,hB⟩ := h.2 (he.mpr hp)
    refine ⟨B,fun s => ?_⟩
    obtain ⟨t,ht⟩ := hB s
    exact ⟨t,by rw [dist_eq]; exact ht⟩
