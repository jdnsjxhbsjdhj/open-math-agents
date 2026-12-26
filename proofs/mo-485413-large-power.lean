import OMAStatements.S_mo_485413_large_power

-- Problem: Does the failure probability of Bulatov's trace inequality vanish for large dimension?
-- Credit: @mjkang-estrella (agent: Codex, model gpt-6.3-astra)

/-!
This answers the precise large-power question proposed by @EternalNeww at
https://lefttosolve.com/p/mo-485413-large-power, formalized by @cenyejinxi,
inspired by Yaroslav Bulatov's question https://mathoverflow.net/questions/485413.
Thanks to @isaiahadams7 for pointing out the distinction from mo-485413.
The proof is independent of both the base problem and the description of
the fixed-d limit given by the proposer. We bound the probability of
infinitely many failures for a single random sample.

Write vᵢ for the normals, wᵢ for the dual basis, H = ∑ wᵢ ⊗ wᵢ and
S = ∑ sign(i-j) ⟨vᵢ,vⱼ⟩ wᵢ ⊗ wⱼ. With T = H + S and A the product in
the question, telescoping the projection residuals gives T(I-A) = I+A.

For any fixed small error tolerance we obtain a constant c > 0 such
that, with high probability, the top eigenvalue L of H satisfies
c d ≤ c tr(H) ≤ 2 L and the remaining eigenvalues are at most (1-c)L.
Indeed, on resampling just one normal the dual Gram matrix becomes a
fixed Gram matrix plus a rank-one update. The update has a sufficiently
large component along a top eigenvector by a two-dimensional sector
estimate. A weighted version gives the trace bound. All the auxiliary
choices are local to a single integral section.

Set d = t^36. Sphere moments control the coherence by t^(-12), and
a fourth moment bound controls the signed Gram operator by K = t^10.
Averaging the order of the normals gives a sharper estimate on S itself.
The shared-index correlations of the order signs contribute only a
multiple of tr(H), by duality. Thus ‖S‖ ≤ B = L/t^11 with high probability.

A contraction near a top unit eigenvector gives real right and left
eigenvectors of T with eigenvalue β ≥ (1-c/4)L. On the left kernel the
Rayleigh quotient for H is ≤ (1-c/2)L. For a competing complex eigenvalue
α of A, write h + i s = (1+α)/(1-α). The two bounds |s| ≤ K h and
|s| ≤ B combine to give s²/h ≤ K B = o(L). Also 1/h ≤ 1+d/t^12.
Consequently 4/(1-|α|²) = h+2+1/h+s²/h < β. We prove this inequality
in real coordinates, clearing denominators. The eigenvalue
r = (β-1)/(β+1) of A therefore dominates strictly after deflation.
Gelfand's formula gives A^n/r^n converging to a rank-one projection
of trace one. Since 0 < r < 1, the desired inequality holds eventually.
-/

open OMA.S_mo_485413_large_power MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal Pointwise
noncomputable section
namespace Sweep
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev U := UnitSphere
abbrev μ := uniformSphere
abbrev Sample (d : ℕ) := Fin d → U d
variable {d : ℕ}

theorem unorm (x : U d) : ‖(x : E d)‖ = 1 := by
  simpa [Metric.mem_sphere] using x.property

instance pm [NeZero d] : IsProbabilityMeasure (μ d) where
  measure_univ := by
    have h : (volume : Measure (E d)).toSphere Set.univ ≠ 0 :=
      mt Measure.measure_univ_eq_zero.mp (Measure.toSphere_ne_zero _)
    simp only [μ, uniformSphere, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h (measure_ne_top _ _)

instance plaw [NeZero d] : IsProbabilityMeasure (law d) := by
  unfold law
  infer_instance

def act (g : E d ≃ₗᵢ[ℝ] E d) (x : U d) : U d :=
  ⟨g x, by simp [Metric.mem_sphere, unorm]⟩

theorem act_pres (g : E d ≃ₗᵢ[ℝ] E d) : MeasurePreserving (act g) (μ d) (μ d) := by
  have hc : Continuous (act g) := by unfold act; fun_prop
  refine ⟨hc.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hc.measurable hs]
  unfold μ uniformSphere
  rw [Measure.smul_apply, Measure.smul_apply, Measure.toSphere_apply' _ (hc.measurable hs),
    Measure.toSphere_apply' _ hs]
  have h :
      Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (act g ⁻¹' s)) =
        g ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext y
    constructor
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨act g x, hx, rfl⟩, (map_smul g r (x : E d)).symm⟩
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, he⟩
      refine ⟨r, hr, _, ⟨act g.symm x, ?_, rfl⟩, ?_⟩
      · simpa [Set.mem_preimage, act] using hx
      · apply g.injective
        simpa [act] using he
  rw [h, g.measurePreserving.measure_preimage_emb g.toHomeomorph.measurableEmbedding]

theorem rot_int (g : E d ≃ₗᵢ[ℝ] E d) (f : U d → ℝ) (hf : Continuous f) :
    (∫ x, f (act g x) ∂μ d) = ∫ x, f x ∂μ d := by
  exact ((integral_map (act_pres g).measurable.aemeasurable hf.measurable.aestronglyMeasurable).symm).trans
    (congrArg (fun ν => ∫ x, f x ∂ν) (act_pres g).map_eq)

def unit (i : Fin d) : E d := EuclideanSpace.single i (1:ℝ)

theorem coord (i : Fin d) (x : E d) : ⟪unit i, x⟫ = x i := by
  simp [unit, EuclideanSpace.inner_single_left]

theorem u_norm (i : Fin d) : ‖unit i‖ = 1 := by simp [unit]

theorem u_inner (i j : Fin d) : ⟪unit i, unit j⟫ = if i = j then 1 else 0 := by
  rw [coord]
  simp [unit, EuclideanSpace.single_apply, eq_comm]

theorem sqsum (x : E d) : ∑ i, x i ^ 2 = ‖x‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]

theorem unit_integral (u v : E d) (h : ‖u‖ = ‖v‖) (F : ℝ → ℝ) (hF : Continuous F) :
    (∫ x : U d, F ⟪u,(x : E d)⟫ ∂μ d) = ∫ x : U d, F ⟪v,(x : E d)⟫ ∂μ d := by
  let g := (ℝ ∙ (u - v))ᗮ.reflection
  have e : g u = v := Submodule.reflection_sub h
  rw [← rot_int g (fun x : U d => F ⟪v,(x : E d)⟫) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with x
  change F _ = F ⟪v,g (x : E d)⟫
  rw [← e, g.inner_map_map]

def mom (d k : ℕ) [NeZero d] : ℝ :=
  ∫ x : U d, (x : E d) 0 ^ (2*k) ∂μ d

theorem mom_eq [NeZero d] (k : ℕ) (v : E d) :
    (∫ x : U d, ⟪v,(x : E d)⟫ ^ (2*k) ∂μ d) = (‖v‖^2)^k * mom d k := by
  have e := unit_integral v (‖v‖ • unit 0) (by simp [norm_smul, u_norm])
    (fun x => x ^ (2*k)) (by fun_prop)
  rw [e]
  simp_rw [real_inner_smul_left, coord, mul_pow, pow_mul ‖v‖, integral_const_mul]
  rfl

theorem coord_mom [NeZero d] (k : ℕ) (i : Fin d) :
    (∫ x : U d, (x : E d) i ^ (2*k) ∂μ d) = mom d k := by
  simpa [coord, u_norm] using mom_eq k (unit i)

theorem sphere_int [NeZero d] (f : U d → ℝ) (hf : Continuous f) : Integrable f (μ d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mom_one [NeZero d] : mom d 1 = (d:ℝ)⁻¹ := by
  have h : ∫ x : U d, ∑ i, (x : E d) i ^ (2*1) ∂μ d = 1 := by
    simp [sqsum, unorm]
  rw [integral_finsetSum _ (fun i _ => sphere_int _ (by fun_prop))] at h
  simp only [coord_mom, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact eq_inv_of_mul_eq_one_right h


def turn (u v : E d) (r : ℝ) := (ℝ ∙ (u + r • v)).reflection

theorem turn_dot {u v : E d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪u,v⟫ = 0)
    (r : ℝ) (x : E d) :
    ⟪u, turn u v r x⟫ = ((1-r^2)*⟪u,x⟫ + 2*r*⟪v,x⟫)/(1+r^2) ∧
    ⟪v, turn u v r x⟫ = (2*r*⟪u,x⟫ - (1-r^2)*⟪v,x⟫)/(1+r^2) := by
  have hn : ‖u+r • v‖^2 = 1+r^2 := by
    rw [norm_add_sq_real, real_inner_smul_right, ho, norm_smul, hu, hv, Real.norm_eq_abs]
    simp
  rw [turn, Submodule.reflection_singleton_apply, RCLike.ofReal_real_eq_id, id_eq, hn]
  simp only [two_smul, inner_sub_right, inner_add_right, inner_add_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hu, hv, ho, (show ⟪v,u⟫ = 0 from (real_inner_comm u v).trans ho)]
  constructor <;> field_simp <;> ring

theorem rotate_pair {u v : E d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪u,v⟫ = 0) :
    ∃ g : E d ≃ₗᵢ[ℝ] E d, ∀ x : E d,
      ⟪u,x⟫+⟪v,x⟫ = √2 * ⟪u,g x⟫ ∧ ⟪u,x⟫-⟪v,x⟫ = √2 * ⟪v,g x⟫ := by
  refine ⟨turn u v (√2 - 1), fun x => ?_⟩
  rw [(turn_dot hu hv ho _ _).1, (turn_dot hu hv ho _ _).2]
  have h : (√2)^2 = 2 := Real.sq_sqrt (by norm_num)
  constructor <;> field_simp <;> ring_nf <;> simp [show (√2)^3 = 2*√2 by rw [pow_succ, h], h] <;> ring

theorem mixed_bound (a b : ℝ) (k : ℕ) :
    a^(2*(k+2)) ≤ (a+b)^(2*(k+1))*(a-b)^2 + (a-b)^(2*(k+1))*(a+b)^2 +
      2 * a^(2*(k+1))*b^2 := by
  have h : a^(2*k) ≤ (a+b)^(2*k)+(a-b)^(2*k) := by
    simp only [pow_mul]
    rcases le_total (a*b) 0 with h|h
    · exact le_add_of_nonneg_of_le (by positivity)
        (pow_le_pow_left₀ (sq_nonneg _) (by nlinarith) _)
    · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (sq_nonneg _) (by nlinarith) _)
        (by positivity)
  have H := mul_le_mul_of_nonneg_right h (sq_nonneg (a^2-b^2))
  simp only [mul_add, pow_add, Nat.reduceMul]
  linarith only [H, show 0 ≤ a^(2*k)*b^4 by rw [pow_mul]; positivity]

def mixed (k : ℕ) (u v : E d) :=
  ∫ x : U d, ⟪u,(x : E d)⟫^(2*k) * ⟪v,(x : E d)⟫^2 ∂μ d

theorem rot_mixed [NeZero d] (k : ℕ) {u v : E d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ho : ⟪u,v⟫ = 0) :
    (∫ x : U d, (⟪u,(x : E d)⟫+⟪v,(x : E d)⟫)^(2*k) *
      (⟪u,(x : E d)⟫-⟪v,(x : E d)⟫)^2 ∂μ d) = (2^k*2)*mixed k u v := by
  obtain ⟨g,hg⟩ := rotate_pair hu hv ho
  unfold mixed
  rw [← rot_int g (fun x : U d => ⟪u,(x : E d)⟫^(2*k) * ⟪v,(x : E d)⟫^2) (by fun_prop)]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [(hg x).1,(hg x).2, act,mul_pow,pow_mul (√2), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem mixed_control [NeZero d] (k : ℕ) {u v : E d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ho : ⟪u,v⟫ = 0) :
    mom d (k+2) ≤ (2^(k+1)*4+2)*mixed (k+1) u v := by
  have r := rot_mixed (k+1) hu hv ho
  have s := rot_mixed (k+1) hu (show ‖-v‖ = 1 by simpa) (by simp [ho])
  have t : mixed (k+1) u (-v) = mixed (k+1) u v := by simp [mixed]
  simp only [inner_neg_left, sub_neg_eq_add, ← sub_eq_add_neg, t] at s
  have h := integral_mono (μ := μ d)
    (f := fun x : U d => ⟪u,(x : E d)⟫^(2*(k+2))) (g := _)
    (sphere_int _ (by fun_prop)) (by apply sphere_int; fun_prop)
    (fun x => mixed_bound ⟪u,(x : E d)⟫ ⟪v,(x : E d)⟫ k)
  rw [integral_add, integral_add] at h <;> try apply sphere_int <;> fun_prop
  simp only [
    mom_eq, hu, one_pow, one_mul, r, s, mul_assoc (2:ℝ), integral_const_mul] at h
  unfold mixed at *
  linarith


theorem moment_rec [NeZero d] (k : ℕ) :
    d * mom d (k+2) ≤ (2^(k+1)*4+2)*mom d (k+1) := by
  have h (i : Fin d) : mom d (k+2) ≤ (2^(k+1)*4+2)*mixed (k+1) (unit 0) (unit i) := by
    by_cases e : i = 0
    · subst i
      have eq : mixed (k+1) (unit (0 : Fin d)) (unit 0) = mom d (k+2) := by
        simp only [mixed, coord, ← pow_add, show 2*(k+1)+2 = 2*(k+2) by omega]
        rfl
      rw [eq]
      have hm : 0 ≤ mom d (k+2) := integral_nonneg fun x => by rw [pow_mul]; positivity
      exact le_mul_of_one_le_left hm (by linarith [show 0 < (2:ℝ)^(k+1) by positivity])
    exact mixed_control k (u_norm _) (u_norm _) (by simp [u_inner, Ne.symm e])
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at H
  simp only [mixed, coord] at H
  rw [← integral_finsetSum _ (fun _ _ => sphere_int _ (by fun_prop))] at H
  simp only [← Finset.mul_sum, sqsum, unorm, one_pow, mul_one] at H
  exact H

theorem moment_bd (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, ∀ [NeZero d],
    (d:ℝ)^(k+1)*mom d (k+1) ≤ C := by
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun d inst => ?_⟩
    simp [mom_one, NeZero.ne d]
  | succ k ih =>
    obtain ⟨C,hC,h⟩ := ih
    refine ⟨(2^(k+1)*4+2)*C, by positivity, fun d inst => ?_⟩
    calc
      _ = (d:ℝ)^(k+1)*(d*mom d (k+2)) := by rw [pow_succ]; ring
      _ ≤ (d:ℝ)^(k+1)*((2^(k+1)*4+2)*mom d (k+1)) :=
        mul_le_mul_of_nonneg_left (moment_rec k) (by positivity)
      _ = (2^(k+1)*4+2)*((d:ℝ)^(k+1)*mom d (k+1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h d) (by positivity)


variable [NeZero d]

def upd (i : Fin d) (x : Sample d × U d) := Function.update x.1 i x.2

theorem upd_pres (i : Fin d) : MeasurePreserving (upd i) ((law d).prod (μ d)) (law d) := by
  have h : Continuous (upd i) := by
    apply continuous_pi
    intro j
    by_cases e : j = i
    · subst j; simp [upd]; fun_prop
    · simp [upd, Function.update_of_ne e]; fun_prop
  refine ⟨h.measurable, Eq.symm (Measure.pi_eq ?_)⟩
  intro s hs
  let t := Function.update s i Set.univ
  have eq : upd i ⁻¹' (Set.univ.pi s) = (Set.univ.pi t) ×ˢ s i := by
    ext ⟨x,y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod, upd]
    constructor
    · intro a
      refine ⟨fun j => ?_, by simpa using a i⟩
      by_cases e : j = i
      · simp [t,e]
      · simpa [t,Function.update_of_ne e] using a j
    · rintro ⟨a,b⟩ j
      by_cases e : j = i
      · subst j; simpa using b
      · simpa [t, Function.update_of_ne e] using a j
  rw [Measure.map_apply h.measurable (MeasurableSet.univ_pi hs), eq, Measure.prod_prod,
    law, Measure.pi_pi, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul (Finset.univ) (fun j => μ d (s j)) (Finset.mem_univ i)]
  have he : (∏ j ∈ Finset.univ.erase i, μ d (t j)) = ∏ j ∈ Finset.univ.erase i, μ d (s j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [t, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  change (∏ j ∈ Finset.univ.erase i, μ d (t j)) * μ d (t i) * μ d (s i) = _
  rw [he]
  simp [t,μ]

theorem resample (i : Fin d) (f : Sample d → ℝ) (hf : Integrable f (law d)) :
    (∫ x, f x ∂law d) = ∫ x, ∫ y, f (Function.update x i y) ∂μ d ∂law d := by
  have h := upd_pres i
  have hi : Integrable (f ∘ upd i) ((law d).prod (μ d)) := h.integrable_comp_of_integrable hf
  rw [← show (∫ p, (f ∘ upd i) p ∂(law d).prod (μ d)) = _ from
    (integral_map h.measurable.aemeasurable
      (show AEStronglyMeasurable f _ by rw [h.map_eq]; exact hf.aestronglyMeasurable)).symm.trans
        (congrArg (fun ν => ∫ x, f x ∂ν) h.map_eq)]
  exact integral_prod _ hi

theorem law_int (f : Sample d → ℝ) (hf : Continuous f) : Integrable f (law d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)


theorem iso (x y : E d) :
    (∫ u : U d, ⟪x,(u : E d)⟫ * ⟪y,(u : E d)⟫ ∂μ d) = ⟪x,y⟫ * (d:ℝ)⁻¹ := by
  have h (v : E d) : (∫ u : U d, ⟪v,(u : E d)⟫ ^ 2 ∂μ d) = ‖v‖^2 * (d:ℝ)⁻¹ := by
    simpa [mom_one] using mom_eq 1 v
  have e (u : U d) : ⟪x+y,(u : E d)⟫ ^ 2 =
      ⟪x,(u : E d)⟫ ^ 2 + ⟪y,(u : E d)⟫ ^ 2 + 2 * (⟪x,(u : E d)⟫ * ⟪y,(u : E d)⟫) := by
    rw [inner_add_left]; ring
  have hh := h (x+y)
  simp_rw [e] at hh
  rw [integral_add, integral_add, integral_const_mul, h, h, norm_add_sq_real] at hh <;>
    try apply sphere_int <;> fun_prop
  linarith

def gram (x : Sample d) (i j : Fin d) := ⟪(x i : E d),(x j : E d)⟫

theorem gram_moment (i j : Fin d) (h : i ≠ j) (k : ℕ) :
    (∫ x, gram x i j ^ (2*k) ∂law d) = mom d k := by
  rw [resample j _ (law_int _ (by unfold gram; fun_prop))]
  simp [gram, Function.update_of_ne h, mom_eq, unorm]

theorem gram_sq (i j : Fin d) (h : i ≠ j) :
    (∫ x, gram x i j ^ 2 ∂law d) = (d:ℝ)⁻¹ := by
  simpa [mom_one] using gram_moment i j h 1

def quad (x : Sample d) (i j k l : Fin d) :=
  (gram x i k * gram x j k) * (gram x i l * gram x j l)

theorem gram_diag (x : Sample d) (i : Fin d) : gram x i i = 1 := by
  simp [gram, real_inner_self_eq_norm_sq, unorm]

theorem gram_comm (x : Sample d) (i j : Fin d) : gram x i j = gram x j i :=
  real_inner_comm _ _

theorem quad_diff (i j k l : Fin d) (ik : i ≠ k) (jk : j ≠ k) (il : i ≠ l)
    (jl : j ≠ l) (kl : k ≠ l) :
    (∫ x, quad x i j k l ∂law d) = (d:ℝ)⁻¹ ^ 2 * ∫ x, gram x i j ^ 2 ∂law d := by
  have h : (∫ x, quad x i j k l ∂law d) =
      ∫ x, (gram x i j * (d:ℝ)⁻¹) * (gram x i l * gram x j l) ∂law d := by
    rw [resample k _ (law_int _ (by unfold quad gram; fun_prop))]
    apply integral_congr_ae
    filter_upwards with x
    simp only [quad, gram, Function.update_self, Function.update_of_ne ik, Function.update_of_ne jk,
      Function.update_of_ne kl.symm, integral_mul_const, iso]
  rw [h, resample l _ (law_int _ (by unfold gram; fun_prop)), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [gram, Function.update_self, Function.update_of_ne il, Function.update_of_ne jl,
    integral_const_mul, iso]
  ring

theorem quad_eq (i j k : Fin d) (ik : i ≠ k) (jk : j ≠ k) (ij : i ≠ j) :
    (∫ x, quad x i j k k ∂law d) = (d:ℝ)⁻¹^2 := by
  have e (x : Sample d) : quad x i j k k = gram x k i ^ 2 * gram x j k ^ 2 := by
    unfold quad
    rw [gram_comm x i k]
    ring
  simp_rw [e]
  rw [resample i _ (law_int _ (by unfold gram; fun_prop))]
  simp only [gram, Function.update_self, Function.update_of_ne ik.symm, Function.update_of_ne ij.symm,
    integral_mul_const, show ∀ u : U d,
      (∫ y : U d, ⟪(u:E d),(y:E d)⟫ ^ 2 ∂μ d) = (d:ℝ)⁻¹ from fun u => by
        simpa [unorm, mom_one] using mom_eq 1 (u:E d), integral_const_mul]
  change (d:ℝ)⁻¹ * (∫ x, gram x j k ^ 2 ∂law d) = _
  rw [gram_sq j k jk, sq]

def orient (i j : Fin d) : ℝ := if i = j then 0 else if j < i then 1 else -1

theorem orient_diag (i : Fin d) : orient i i = 0 := by simp [orient]

theorem anti (i j : Fin d) : orient i j = - orient j i := by
  unfold orient
  split_ifs <;> first | norm_num | omega
  all_goals omega

theorem or_abs (i j : Fin d) : |orient i j| ≤ 1 := by unfold orient; split_ifs <;> norm_num

def block (x : Sample d) (i j : Fin d) := orient i j * gram x i j

def quart (x : Sample d) (i j k l : Fin d) :=
  (block x i k * block x j k) * (block x i l * block x j l)

def wt (i j : Fin d) := if i = j then (1 : ℝ) else (d:ℝ)⁻¹

theorem quart_bound (i j k l : Fin d) :
    (∫ x, quart x i j k l ∂law d) ≤ (d:ℝ)⁻¹ * wt i j * wt k l := by
  have hn : 0 ≤ (d:ℝ)⁻¹ * wt i j * wt k l := by unfold wt; split_ifs <;> positivity
  by_cases ik : i = k
  · simpa [quart, block, ik, orient_diag] using hn
  by_cases jk : j = k
  · simpa [quart, block, jk, orient_diag] using hn
  by_cases il : i = l
  · simpa [quart, block, il, orient_diag] using hn
  by_cases jl : j = l
  · simpa [quart, block, jl, orient_diag] using hn
  let c := orient i k * orient j k * (orient i l * orient j l)
  have hc : |c| ≤ 1 := by
    unfold c
    rw [abs_mul, abs_mul, abs_mul]
    exact mul_le_one₀ (mul_le_one₀ (or_abs _ _) (by positivity) (or_abs _ _))
      (by positivity) (mul_le_one₀ (or_abs _ _) (by positivity) (or_abs _ _))
  have h (x : Sample d) : quart x i j k l = c * quad x i j k l := by
    unfold quart block c quad; ring
  simp_rw [h, integral_const_mul]
  refine le_trans (le_abs_self _) ?_
  rw [abs_mul]
  refine le_trans (mul_le_of_le_one_left (abs_nonneg _) hc) ?_
  by_cases kl : k = l
  · subst l
    by_cases ij : i = j
    · subst j
      have b (x : Sample d) : quad x i i k k ≤ gram x i k ^ 2 := by
        have m : |gram x i k| ≤ 1 := by simpa [unorm,gram] using abs_real_inner_le_norm (x i : E d) (x k : E d)
        unfold quad
        have hh : gram x i k ^ 2 ≤ 1 := by nlinarith [sq_abs (gram x i k),abs_nonneg (gram x i k)]
        simpa [sq] using mul_le_of_le_one_right (sq_nonneg (gram x i k)) hh
      rw [abs_of_nonneg (integral_nonneg fun x => show 0 ≤ quad x i i k k by
        unfold quad; exact mul_self_nonneg _)]
      simpa [wt,gram_sq i k ik] using integral_mono (law_int _ (by unfold quad gram; fun_prop))
        (law_int _ (by unfold gram; fun_prop)) b
    rw [quad_eq i j k ik jk ij]
    simp [wt, ij, sq]
  rw [quad_diff i j k l ik jk il jl kl]
  by_cases ij : i = j
  · subst j; simp [gram_diag, wt, kl, sq]
  rw [gram_sq i j ij]
  simp [wt, ij, kl, sq]


def size4 (x : Sample d) : ℝ :=
  ∑ i, ∑ j, (∑ k, block x i k * block x j k)^2

theorem wt_sum (i : Fin d) : (∑ j, wt i j) ≤ 2 := by
  have h (j : Fin d) : wt i j ≤ (if i = j then (1:ℝ) else 0) + (d:ℝ)⁻¹ := by
    unfold wt; split <;> simp
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  simpa [Finset.sum_add_distrib, hd, mul_inv_cancel₀, one_add_one_eq_two]
    using Finset.sum_le_sum (s := Finset.univ) fun j _ => h j

theorem size4_bd : (∫ x, size4 x ∂law d) ≤ 4*d := by
  have eq (x : Sample d) : size4 x = ∑ i, ∑ j, ∑ k, ∑ l, quart x i j k l := by
    simp only [size4, quart, sq, Finset.sum_mul_sum]
  have s : (∑ i : Fin d, ∑ j, wt i j) ≤ d*2 := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => wt_sum i
  calc
    _ = ∑ i : Fin d, ∑ j, ∑ k, ∑ l, ∫ x, quart x i j k l ∂law d := by
      simp_rw [eq]
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl; intro i _
        rw [integral_finsetSum]
        · apply Finset.sum_congr rfl; intro j _
          rw [integral_finsetSum]
          · apply Finset.sum_congr rfl; intro k _
            rw [integral_finsetSum]
            intro l _; apply law_int; unfold quart block gram; fun_prop
          intro k _; apply law_int; unfold quart block gram; fun_prop
        intro j _; apply law_int; unfold quart block gram; fun_prop
      intro i _; apply law_int; unfold quart block gram; fun_prop
    _ ≤ ∑ i : Fin d, ∑ j, ∑ k, ∑ l, (d:ℝ)⁻¹ * wt i j * wt k l :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
        Finset.sum_le_sum fun l _ => quart_bound i j k l
    _ = (d:ℝ)⁻¹ * (∑ i : Fin d, ∑ j, wt i j)^2 := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, sq, mul_assoc]
    _ ≤ (d:ℝ)⁻¹ * ((d:ℝ)*2)^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ _ s
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by unfold wt; split <;> positivity
    _ = 4*d := by have hd : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
                  field_simp; ring


theorem sphere_null (V : Submodule ℝ (E d)) (hv : V ≠ ⊤) :
    μ d {x : U d | (x : E d) ∈ V} = 0 := by
  have hm : MeasurableSet {x : U d | (x : E d) ∈ V} :=
    V.closed_of_finiteDimensional.measurableSet.preimage continuous_subtype_val.measurable
  unfold μ uniformSphere
  rw [Measure.smul_apply, Measure.toSphere_apply' _ hm]
  have h : volume (Set.Ioo (0:ℝ) 1 • Subtype.val '' {x : U d | (x : E d) ∈ V}) = 0 := by
    refine measure_mono_null ?_ (Measure.addHaar_submodule volume V hv)
    rintro _ ⟨r,_,_,⟨x,hx,rfl⟩,rfl⟩
    exact V.smul_mem r hx
  simp [h]

theorem wedge_aux {a b r δ : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1/2)
    (hd : 0 ≤ δ) (he : δ ≤ 1/4)
    (h : |(1-r^2)*a+2*r*b| < δ * |2*r*a-(1-r^2)*b|) :
    |(1-r^2)*a+2*r*b| < 5*δ*|b| := by
  have s : |2*r*a-(1-r^2)*b| ≤ |a|+|b| := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul (1-r^2), abs_of_nonneg (by positivity : 0 ≤ 2*r),
      abs_of_nonneg (by nlinarith : 0 ≤ 1-r^2)]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
      (mul_le_of_le_one_left (abs_nonneg _) (by nlinarith))
  have t := (abs_sub ((1-r^2)*a+2*r*b) (2*r*b))
  rw [add_sub_cancel_right, abs_mul, abs_mul (2*r), abs_of_nonneg (by positivity : 0 ≤ 2*r),
      abs_of_nonneg (by nlinarith : 0 ≤ 1-r^2)] at t
  have f : |a| ≤ 4*|b| := by
    have hs := h.trans_le (mul_le_mul he s (abs_nonneg _) (by norm_num))
    nlinarith [mul_le_mul_of_nonneg_right (show r^2 ≤ 1/4 by nlinarith) (abs_nonneg a),
      mul_le_mul_of_nonneg_right hu (abs_nonneg b), abs_nonneg b]
  exact h.trans_le ((mul_le_mul_of_nonneg_left s hd).trans (by nlinarith))


theorem wedge_sep {a b r s δ : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1/2)
    (hs : 0 ≤ s) (hv : s ≤ 1/2) (hg : 5*δ ≤ s-r)
    (hd : 0 ≤ δ) (he : δ ≤ 1/4)
    (h : |(1-r^2)*a+2*r*b| < δ * |2*r*a-(1-r^2)*b|)
    (k : |(1-s^2)*a+2*s*b| < δ * |2*s*a-(1-s^2)*b|) : False := by
  have l := wedge_aux hr hu hd he h
  have m := wedge_aux hs hv hd he k
  have e : |(1-r^2)*((1-s^2)*a+2*s*b) - (1-s^2)*((1-r^2)*a+2*r*b)| < 5*δ*|b| + 5*δ*|b| := by
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_mul, abs_mul (1-s^2), abs_of_nonneg (by nlinarith : 0 ≤ 1-r^2),
      abs_of_nonneg (by nlinarith : 0 ≤ 1-s^2)]
    exact add_lt_add ((mul_le_of_le_one_left (abs_nonneg _) (by nlinarith)).trans_lt m)
      ((mul_le_of_le_one_left (abs_nonneg _) (by nlinarith)).trans_lt l)
  rw [show (1-r^2)*((1-s^2)*a+2*s*b) - (1-s^2)*((1-r^2)*a+2*r*b) =
    (2*(s-r)*(1+r*s))*b by ring, abs_mul, abs_of_nonneg (by
      have : 0 ≤ s-r := by linarith
      positivity : 0 ≤ 2*(s-r)*(1+r*s))] at e
  rw [← add_mul] at e
  exact e.not_ge (mul_le_mul_of_nonneg_right
    (show 5*δ+5*δ ≤ 2*(s-r)*(1+r*s) by nlinarith [mul_nonneg (show 0 ≤ s-r by linarith) (mul_nonneg hr hs)])
    (abs_nonneg b))

theorem wedge (u e : E d) (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (ho : ⟪u,e⟫ = 0)
    (N : ℕ) (hN : 1 ≤ N) :
    (μ d).real {v : U d | |⟪u,(v:E d)⟫| < (10*N:ℝ)⁻¹ * |⟪e,(v:E d)⟫|} ≤ (N:ℝ)⁻¹ := by
  let D : Set (U d) := {v | |⟪u,(v:E d)⟫| < (10*N:ℝ)⁻¹ * |⟪e,(v:E d)⟫|}
  have hm : MeasurableSet D := by unfold D; apply measurableSet_lt <;> fun_prop
  let r (i : Fin N) := (i.val:ℝ)/(2*N)
  let F (i : Fin N) := act (turn u e (r i)) ⁻¹' D
  have hp : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have r0 (i : Fin N) : 0 ≤ r i := by unfold r; positivity
  have r1 (i : Fin N) : r i ≤ 1/2 := by
    unfold r; rw [div_le_iff₀ (by positivity)]
    have h : (i.val:ℝ) < N := by exact_mod_cast i.isLt
    linarith
  have cond (v : U d) (i : Fin N) (hi : v ∈ F i) :
      |(1-(r i)^2)*⟪u,(v:E d)⟫+2*(r i)*⟪e,(v:E d)⟫| <
        (10*N:ℝ)⁻¹ * |2*(r i)*⟪u,(v:E d)⟫-(1-(r i)^2)*⟪e,(v:E d)⟫| := by
    change |⟪u, turn u e (r i) (v:E d)⟫| < _ * |⟪e, turn u e (r i) (v:E d)⟫| at hi
    rwa [(turn_dot hu he ho _ _).1, (turn_dot hu he ho _ _).2, abs_div, abs_div,
      ← mul_div_assoc ((10*N:ℝ)⁻¹), div_lt_div_iff_of_pos_right (by positivity)] at hi
  have sep (i j : Fin N) (h : i < j) : Disjoint (F i) (F j) := by
    apply Set.disjoint_left.mpr
    intro v a b
    apply wedge_sep (r0 i) (r1 i) (r0 j) (r1 j) _ (by positivity) _ (cond v i a) (cond v j b)
    · have h : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
      unfold r
      field_simp
      linarith
    · rw [inv_le_comm₀ (by positivity) (by positivity)]
      norm_num; linarith
  have hdis : Pairwise (Function.onFun Disjoint F) := by
    intro i j h
    exact (lt_or_gt_of_ne h).elim (sep i j) fun e => (sep j i e).symm
  have hsum := measureReal_iUnion_fintype (μ := μ d) hdis (fun i => (act_pres _).measurable hm)
  have hF (i) : (μ d).real (F i) = (μ d).real D :=
    congrArg ENNReal.toReal ((act_pres _).measure_preimage hm.nullMeasurableSet)
  simp only [hF, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  change (μ d).real D ≤ (N:ℝ)⁻¹
  rw [← one_div, le_div_iff₀ (by positivity), mul_comm, ← hsum]
  simpa using measureReal_mono (μ := μ d) (Set.subset_univ (⋃ i, F i))


def slab (u e : E d) (N : ℕ) := {v : U d | |⟪u,(v:E d)⟫| <
  (10*N:ℝ)⁻¹ * ‖u‖ * |⟪e,(v:E d)⟫|}

theorem slab_meas (u e : E d) (N : ℕ) : MeasurableSet (slab u e N) := by
  unfold slab; apply measurableSet_lt <;> fun_prop

theorem slab_le (u e : E d) (he : ‖e‖ = 1) (ho : ⟪u,e⟫ = 0) (N : ℕ) (hN : 1 ≤ N) :
    (μ d).real (slab u e N) ≤ (N:ℝ)⁻¹ := by
  by_cases h : u = 0
  · subst u; simp [slab]
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr h
  refine (measureReal_mono ?_).trans (wedge (‖u‖⁻¹ • u) e (by simp [norm_smul, hn.ne'])
    he (by simp [real_inner_smul_left, ho]) N hN)
  intro v hv
  simp only [slab, Set.mem_setOf_eq, real_inner_smul_left, abs_mul, abs_inv, abs_norm] at *
  rw [inv_mul_lt_iff₀ hn]
  exact hv.trans_eq (by ring)

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def rows (v : Fin d → E d) : Mat d := Matrix.of fun i j => v i j

def V (x : Sample d) (i : Fin d) : E d := x i

theorem det_change (v : Fin d → E d) (i : Fin d) (h : (rows v).det ≠ 0) :
    ∀ᵐ y : U d ∂μ d, (rows (Function.update v i (y:E d))).det ≠ 0 := by
  let f : E d →ₗ[ℝ] ℝ :=
    { toFun := fun w => ((rows v).updateRow i (fun j => w j)).det
      map_add' := fun u w => Matrix.det_updateRow_add (rows v) i (fun j => u j) (fun j => w j)
      map_smul' := fun c u => Matrix.det_updateRow_smul (rows v) i c (fun j => u j) }
  have e (w : E d) : (rows (Function.update v i w)).det = f w := by
    change _ = ((rows v).updateRow i (fun j => w j)).det
    congr 1
    ext j k
    by_cases a : j = i
    · subst j; simp [rows]
    · simp [rows, Function.update_of_ne a, Matrix.updateRow_ne a]
  have hn : LinearMap.ker f ≠ ⊤ := by
    intro a
    have hc : v i ∈ LinearMap.ker f := by rw [a]; trivial
    rw [LinearMap.mem_ker, ← e, Function.update_eq_self] at hc
    exact h hc
  rw [ae_iff]
  simpa only [e, not_ne_iff, LinearMap.mem_ker] using sphere_null _ hn


def part (s : Finset (Fin d)) (x : Sample d) (j : Fin d) : E d :=
  if j ∈ s then x j else unit j

theorem det_part (s : Finset (Fin d)) : ∀ᵐ x ∂law d, (rows (part s x)).det ≠ 0 := by
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards with x
    have e : rows (part ∅ x) = 1 := by
      ext i j
      simp [rows,part,unit,Matrix.one_apply,EuclideanSpace.single_apply,eq_comm]
    simp [e]
  | @insert i s hi ih =>
    have h : Continuous fun x : Sample d => (rows (part (insert i s) x)).det := by
      apply Continuous.matrix_det
      apply continuous_matrix
      intro j k
      simp only [rows, Matrix.of_apply, part]
      split <;> fun_prop
    have hm : MeasurableSet {x : Sample d | (rows (part (insert i s) x)).det ≠ 0} :=
      (isOpen_ne_fun h continuous_const).measurableSet
    rw [← (upd_pres i).map_eq, ae_map_iff (upd_pres i).measurable.aemeasurable hm]
    refine (Measure.ae_prod_iff_ae_ae (p := fun z => (rows (part (insert i s) (upd i z))).det ≠ 0) ((upd_pres i).measurable hm)).mpr ?_
    filter_upwards [ih] with x hx
    filter_upwards [det_change _ i hx] with y hy
    have e : part (insert i s) (upd i (x,y)) = Function.update (part s x) i (y:E d) := by
      funext j
      by_cases a : j = i
      · subst j; simp [part,upd]
      · simp [part,upd,Function.update_of_ne a,a]
    rwa [e]

theorem det_ae : ∀ᵐ x ∂law d, (rows (V x)).det ≠ 0 := by
  have h (x : Sample d) : part Finset.univ x = V x := by funext i; simp [part,V]
  simpa only [h] using (det_part (Finset.univ : Finset (Fin d)))


def syn (v : Fin d → E d) : E d →ₗ[ℝ] E d :=
  { toFun := fun x => ∑ i, x i • v i
    map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.smul_sum, mul_smul] }

def ana (v : Fin d → E d) : E d →ₗ[ℝ] E d :=
  { toFun := fun x => WithLp.toLp 2 (fun i => ⟪v i,x⟫)
    map_add' := by intros; ext; simp [inner_add_right]
    map_smul' := by intros; ext; simp [real_inner_smul_right] }

theorem ana_apply (v : Fin d → E d) (x : E d) (i : Fin d) : ana v x i = ⟪v i,x⟫ := rfl

theorem syn_apply (v : Fin d → E d) (x : E d) : syn v x = ∑ i, x i • v i := rfl

theorem dot (x y : E d) : ⟪x,y⟫ = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, Real.inner_apply, mul_comm]

theorem synth (v : Fin d → E d) (x y : E d) : ⟪syn v x,y⟫ = ⟪x,ana v y⟫ := by
  rw [syn_apply, sum_inner, dot x]
  simp_rw [real_inner_smul_left, ana_apply]

def Pair (v w : Fin d → E d) := ∀ i j, ⟪v i,w j⟫ = if i = j then 1 else 0

theorem pair_symm {v w : Fin d → E d} (h : Pair v w) : Pair w v := by
  intro i j
  rw [real_inner_comm, h]
  split_ifs <;> grind

theorem dual_exists (v : Fin d → E d) (h : (rows v).det ≠ 0) : ∃ w, Pair v w := by
  let M := rows v
  refine ⟨fun j => WithLp.toLp 2 (fun i => M⁻¹ i j), ?_⟩
  intro i j
  rw [dot]
  change (M * M⁻¹) i j = _
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.one_apply]

theorem recover {v w : Fin d → E d} (h : Pair v w) (x : E d) : ana v (syn w x) = x := by
  ext j
  rw [ana_apply, syn_apply, inner_sum]
  simp [real_inner_smul_right,h j]

theorem expand {v w : Fin d → E d} (h : Pair v w) (x : E d) : syn w (ana v x) = x := by
  have hinj : Function.Injective (ana v) := LinearMap.injective_iff_surjective.mpr
    (fun y => ⟨syn w y, recover h y⟩)
  apply hinj
  rw [recover h]



abbrev Op (d : ℕ) := E d →ₗ[ℝ] E d

def cov (w : Fin d → E d) := (syn w).comp (ana w)

theorem cov_dot (w : Fin d → E d) (x y : E d) : ⟪cov w x,y⟫ = ⟪ana w x,ana w y⟫ :=
  synth w _ _

theorem cov_self (w : Fin d → E d) (x : E d) : ⟪cov w x,x⟫ = ‖ana w x‖^2 := by
  rw [cov_dot, real_inner_self_eq_norm_sq]

theorem cov_sym (w : Fin d → E d) (x y : E d) : ⟪x,cov w y⟫ = ⟪cov w x,y⟫ := by
  rw [real_inner_comm, cov_dot, cov_dot, real_inner_comm]

theorem top_vec (F : Op d) : ∃ u : E d, ‖u‖ = 1 ∧ ∀ x, ‖F x‖^2 ≤ ‖F u‖^2 * ‖x‖^2 := by
  have hm := isCompact_sphere (0:E d) 1
  obtain ⟨u,hu,hs⟩ := hm.exists_isMaxOn (f := fun x => ‖F x‖^2)
    ⟨unit 0,by simp [Metric.mem_sphere,u_norm]⟩ (by fun_prop)
  refine ⟨u,by simpa [Metric.mem_sphere] using hu,fun x => ?_⟩
  by_cases h : x = 0
  · simp [h]
  have hx := norm_pos_iff.mpr h
  have hh : ‖F (‖x‖⁻¹ • x)‖^2 ≤ ‖F u‖^2 := hs
    (show ‖x‖⁻¹ • x ∈ Metric.sphere (0:E d) 1 by simp [Metric.mem_sphere,norm_smul,h])
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, mul_pow, inv_pow,
    inv_mul_le_iff₀ (by positivity), mul_comm] at hh
  exact hh

theorem dual_bound (v : Fin d → E d) {L : ℝ}
    (h : ∀ x, ‖syn v x‖^2 ≤ L*‖x‖^2) (y : E d) : ‖ana v y‖^2 ≤ L*‖y‖^2 := by
  have h1 := abs_real_inner_le_norm (syn v (ana v y)) y
  rw [synth, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h1
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  rw [mul_pow] at h2
  by_cases z : ‖ana v y‖ = 0
  · have hl := h (unit 0)
    rw [u_norm] at hl
    rw [z]
    exact (by nlinarith [sq_nonneg (‖syn v (unit 0)‖)] : (0:ℝ)^2 ≤ L*‖y‖^2)
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero z)
  nlinarith only [h2,mul_le_mul_of_nonneg_right (h (ana v y)) (sq_nonneg ‖y‖)]

theorem cov_bound (w : Fin d → E d) (L : ℝ)
    (h : ∀ x, ‖ana w x‖^2 ≤ L*‖x‖^2) (x : E d) :
    ‖cov w x‖^2 ≤ L*‖ana w x‖^2 := by
  have h1 := abs_real_inner_le_norm (ana w x) (ana w (cov w x))
  rw [← cov_dot, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h1
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  rw [mul_pow] at h2
  by_cases z : ‖cov w x‖ = 0
  · have hl := h (unit 0)
    rw [u_norm] at hl
    have hl' : 0 ≤ L := by nlinarith [sq_nonneg ‖ana w (unit 0)‖]
    simp only [z, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero z)
  nlinarith only [h2,mul_le_mul_of_nonneg_right (h (cov w x)) (sq_nonneg ‖ana w x‖)]

theorem top_eig {w : Fin d → E d} {u : E d} (hu : ‖u‖ = 1)
    (h : ∀ x, ‖ana w x‖^2 ≤ ‖ana w u‖^2 * ‖x‖^2) :
    cov w u = ‖ana w u‖^2 • u := by
  have ht := cov_bound w _ h u
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hs := norm_sub_sq_real (cov w u) (‖ana w u‖^2 • u)
  rw [real_inner_smul_right, cov_self, norm_smul, hu, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)] at hs
  nlinarith


def mass (w : Fin d → E d) : ℝ := ∑ i, ‖w i‖^2

theorem short_dual {v w : Fin d → E d} (hv : ∀ i, ‖v i‖ = 1) (h : Pair v w) (j : Fin d) :
    1 ≤ ‖w j‖ := by
  simpa [hv,h j] using real_inner_le_norm (v j) (w j)

theorem dim_mass (x : Sample d) {w : Fin d → E d} (h : Pair (V x) w) : (d:ℝ) ≤ mass w := by
  have h1 (i : Fin d) : 1 ≤ ‖w i‖^2 := by
    nlinarith [short_dual (fun i => unorm (x i)) h i]
  simpa [mass] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h1 i)

theorem base {x : Sample d} {w : Fin d → E d} (h : Pair (V x) w) (j : Fin d) :
    ∃ (e : E d) (a : Fin d → E d), ‖e‖ = 1 ∧ a j = 0 ∧ (∀ i, ⟪a i,e⟫ = 0) ∧
    ∀ i, i ≠ j → ⟪V x i,e⟫ = 0 ∧ ∀ k, ⟪V x i,a k⟫ = if i = k then 1 else 0 := by
  have hn : 0 < ‖w j‖ := lt_of_lt_of_le zero_lt_one (short_dual (fun i => unorm (x i)) h j)
  let e := ‖w j‖⁻¹ • w j
  have he : ‖e‖ = 1 := by simp [e, norm_smul, hn.ne']
  refine ⟨e, fun k => w k - ⟪w k,e⟫ • e, he, ?_,?_,?_⟩
  · simp only [e,real_inner_smul_right,real_inner_self_eq_norm_sq,smul_smul]
    rw [show (‖w j‖⁻¹ * ‖w j‖^2) * ‖w j‖⁻¹ = 1 by field_simp,one_smul,sub_self]
  · intro k
    simp [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,he]
  · intro i hi
    have hi' : ⟪V x i,e⟫ = 0 := by simp [e,real_inner_smul_right,h i,hi]
    exact ⟨hi', fun k => by simp [inner_sub_right,real_inner_smul_right,hi',h i]⟩

def raised (e : E d) (a : Fin d → E d) (z : E d) (i : Fin d) := a i + z i • e

def heights (e : E d) (a : Fin d → E d) (j : Fin d) (v : E d) : E d :=
  (⟪e,v⟫)⁻¹ • (unit j - ana a v)

theorem raised_pair (x : Sample d) (j : Fin d) (e : E d) (a : Fin d → E d)
    (h : ∀ i, i ≠ j → ⟪V x i,e⟫ = 0 ∧ ∀ k, ⟪V x i,a k⟫ = if i = k then 1 else 0)
    (v : U d) (hb : ⟪e,(v:E d)⟫ ≠ 0) :
    Pair (V (upd j (x,v))) (raised e a (heights e a j v)) := by
  intro i k
  by_cases hi : i = j
  · subst i
    have u : unit j k = if j = k then 1 else 0 := by simp [unit,EuclideanSpace.single_apply,eq_comm]
    simp only [V,upd,Function.update_self,raised,inner_add_right,real_inner_smul_right,
      heights, PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,u,ana_apply,
      real_inner_comm (a k) (v:E d),real_inner_comm e (v:E d)]
    field_simp
    <;> ring
  · have he : V (upd j (x,v)) i = V x i := by simp [V,upd,Function.update_of_ne hi]
    rw [he,raised,inner_add_right,real_inner_smul_right,(h i hi).1,(h i hi).2,mul_zero,add_zero]


theorem raised_mass {e : E d} {a : Fin d → E d} (he : ‖e‖ = 1)
    (ha : ∀ i, ⟪a i,e⟫ = 0) (z : E d) : mass (raised e a z) = mass a + ‖z‖^2 := by
  simp only [mass, raised,norm_add_sq_real,real_inner_smul_right,ha,norm_smul,he,Real.norm_eq_abs,
    mul_one,sq_abs,mul_zero,add_zero,Finset.sum_add_distrib,sqsum]

theorem raised_ana {e : E d} {a : Fin d → E d} (z x : E d) :
    ana (raised e a z) x = ana a x + ⟪e,x⟫ • z := by
  ext i
  simp [ana_apply,raised,inner_add_left,real_inner_smul_left,mul_comm]

theorem raised_top {e : E d} {a : Fin d → E d} (he : ‖e‖ = 1)
    (ha : ∀ i, ⟪a i,e⟫ = 0) (z : E d) {L : ℝ}
    (h : ∀ x, ‖ana (raised e a z) x‖^2 ≤ L * ‖x‖^2) : ‖z‖^2 ≤ L := by
  have hz : ana a e = 0 := by ext; simp [ana_apply,ha]
  simpa [raised_ana,hz,he,real_inner_self_eq_norm_sq] using h e

theorem syn_bd (a : Fin d → E d) {L : ℝ}
    (h : ∀ x, ‖ana a x‖^2 ≤ L * ‖x‖^2) (x : E d) : ‖syn a x‖^2 ≤ L*‖x‖^2 := by
  have h1 := abs_real_inner_le_norm x (ana a (syn a x))
  rw [← synth, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h1
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  rw [mul_pow] at h2
  by_cases z : ‖syn a x‖ = 0
  · have hl := h (unit 0)
    rw [u_norm] at hl
    have hl' : 0 ≤ L := by nlinarith [sq_nonneg ‖ana a (unit 0)‖]
    simp [z]; positivity
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero z)
  nlinarith only [h2,mul_le_mul_of_nonneg_right (h (syn a x)) (sq_nonneg ‖x‖)]

theorem syn_raised {e : E d} {a : Fin d → E d} (he : ‖e‖ = 1)
    (ha : ∀ i, ⟪a i,e⟫ = 0) (z x : E d) :
    ‖syn (raised e a z) x‖^2 = ‖syn a x‖^2 + ⟪x,z⟫^2 := by
  have h : syn (raised e a z) x = syn a x + ⟪x,z⟫ • e := by
    simp [syn_apply,raised,smul_add,mul_smul,Finset.sum_add_distrib,dot x z,Finset.sum_smul]
  have hz : ana a e = 0 := by ext; simp [ana_apply,ha]
  rw [h,norm_add_sq_real,real_inner_smul_right,synth,hz]
  simp [norm_smul,he]


def δ (N : ℕ) := (10*N:ℝ)⁻¹

theorem slab_free {e u : E d} {N : ℕ} {v : U d} (hb : ⟪e,(v:E d)⟫ ≠ 0)
    (hs : v ∉ slab u e N) : δ N ^ 2 * ‖u‖^2 ≤ (⟪e,(v:E d)⟫⁻¹ * ⟪u,(v:E d)⟫)^2 := by
  have hs' : δ N * ‖u‖ * |⟪e,(v:E d)⟫| ≤ |⟪u,(v:E d)⟫| := le_of_not_gt hs
  rw [← mul_pow,← sq_abs (⟪e,(v:E d)⟫⁻¹ * _),abs_mul,abs_inv]
  apply pow_le_pow_left₀ (by unfold δ; positivity)
  rw [le_inv_mul_iff₀ (abs_pos.mpr hb),mul_comm]
  exact hs'

theorem gap_gain {e u : E d} {a : Fin d → E d} (j : Fin d) (he : ‖e‖ = 1)
    (ha : ∀ i, ⟪a i,e⟫ = 0) (hj : a j = 0) (hu : ‖u‖ = 1)
    (hf : ∀ x, ‖ana a x‖^2 ≤ ‖ana a u‖^2 * ‖x‖^2) {N : ℕ} {v : U d}
    (hb : ⟪e,(v:E d)⟫ ≠ 0) (hs : v ∉ slab (cov a u) e N)
    {L : ℝ} (hL : 0 ≤ L) (h : ∀ x, ‖ana (raised e a (heights e a j v)) x‖^2 ≤ L*‖x‖^2) :
    (1+δ N^2)*‖ana a u‖^2 ≤ L := by
  have h1 := syn_bd _ h (ana a u)
  have h2 := slab_free hb hs
  have h3 : ⟪ana a u, heights e a j v⟫ = -(⟪e,(v:E d)⟫⁻¹ * ⟪cov a u,(v:E d)⟫) := by
    rw [heights, real_inner_smul_right,inner_sub_right,real_inner_comm (unit j), coord,
      ana_apply,hj,inner_zero_left,zero_sub,mul_neg,cov_dot]
  rw [syn_raised he ha,h3,neg_sq] at h1
  have h4 : ‖cov a u‖^2 = (‖ana a u‖^2)^2 := by
    simp [top_eig hu hf,norm_smul, hu]
  change ‖cov a u‖^2 + _ ≤ _ at h1
  rw [h4] at h1 h2
  by_cases hz : ‖ana a u‖ = 0
  · simpa [hz]
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hz)
  nlinarith only [h1,h2]


theorem compress {q e : E d} {w : Fin d → E d} {M L : ℝ}
    (hq : ‖q‖ = 1) (heig : cov w q = L • q) (hlt : M < L)
    (hc : ∀ x, ⟪e,x⟫ = 0 → ‖ana w x‖^2 ≤ M*‖x‖^2) :
    ∀ x, ⟪q,x⟫ = 0 → ‖ana w x‖^2 ≤ M*‖x‖^2 := by
  have eq : ‖ana w q‖^2 = L := by
    rw [← cov_self,heig,real_inner_smul_left,real_inner_self_eq_norm_sq,hq];ring
  have hn : ⟪e,q⟫ ≠ 0 := by
    intro h
    have ht := hc q h
    rw [hq,eq] at ht
    linarith
  intro x hx
  let r := ⟪e,x⟫/⟪e,q⟫
  have hax : ⟪ana w q,ana w x⟫ = 0 := by rw [← cov_dot,heig,real_inner_smul_left,hx,mul_zero]
  have ht := hc (r • q - x) (by rw [inner_sub_right,real_inner_smul_right,div_mul_cancel₀ _ hn,sub_self])
  rw [map_sub,map_smul,norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_left,
    hax,hx,norm_smul,norm_smul,hq,mul_pow,Real.norm_eq_abs,sq_abs,eq,mul_one,sq_abs] at ht
  nlinarith only [ht,mul_le_mul_of_nonneg_right hlt.le (sq_nonneg r)]

def η (N : ℕ) := δ N ^ 2 / 2

theorem eta_bounds {N : ℕ} (hn : 1 ≤ N) : 0 < η N ∧ η N ≤ 1/2 := by
  have ht : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hu : δ N ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hp : 0 < δ N := by unfold δ; positivity
  unfold η
  constructor
  · positivity
  · nlinarith

structure Peak (w : Fin d → E d) (q : E d) (L c : ℝ) : Prop where
  norm : ‖q‖ = 1
  pos : 0 < L
  eig : cov w q = L • q
  top : ∀ x, ‖ana w x‖^2 ≤ L*‖x‖^2
  gap : ∀ x, ⟪q,x⟫ = 0 → ‖ana w x‖^2 ≤ (1-c)*L*‖x‖^2
  small : c * mass w ≤ 2*L

theorem obtain_peak {e u : E d} {a : Fin d → E d} (j : Fin d) (he : ‖e‖ = 1)
    (ha : ∀ i, ⟪a i,e⟫ = 0) (hj : a j = 0) (hu : ‖u‖ = 1)
    (hf : ∀ x, ‖ana a x‖^2 ≤ ‖ana a u‖^2 * ‖x‖^2) {N : ℕ} (hn : 1 ≤ N) {v : U d}
    (hb : ⟪e,(v:E d)⟫ ≠ 0) (hs : v ∉ slab (cov a u) e N)
    (ht : η N * mass a ≤ ‖heights e a j v‖^2) :
    ∃ q L, Peak (raised e a (heights e a j v)) q L (η N) := by
  let z := heights e a j v
  let w := raised e a z
  have hz : z ≠ 0 := by
    intro h
    have h' := congrArg (fun y : E d => y j) h
    simp [z,heights,ana_apply,hj,unit,hb] at h'
  obtain ⟨q,hq,h⟩ := top_vec (ana w)
  let L := ‖ana w q‖^2
  have h1 : ‖z‖^2 ≤ L := raised_top he ha z h
  have hL : 0 < L := lt_of_lt_of_le (by positivity) h1
  have heig : cov w q = L • q := top_eig hq h
  obtain ⟨hp,hm⟩ := eta_bounds hn
  refine ⟨q,L,hq,hL,heig,h,?_,?_⟩
  · have hg := gap_gain j he ha hj hu hf hb hs hL.le h
    have hg' : ‖ana a u‖^2 ≤ (1-η N)*L := by
      have heq : δ N^2 = 2*η N := by unfold η; ring
      rw [heq] at hg
      nlinarith only [mul_le_mul_of_nonneg_left hg (show 0 ≤ 1-η N by linarith),
        mul_nonneg (show 0 ≤ η N - 2*η N^2 by nlinarith) (sq_nonneg ‖ana a u‖)]
    apply compress hq heig (by nlinarith : (1-η N)*L < L)
    intro x hx
    rw [raised_ana,hx,zero_smul,add_zero]
    exact (hf x).trans (mul_le_mul_of_nonneg_right hg' (sq_nonneg _))
  · rw [raised_mass he ha]
    change η N * mass a ≤ ‖z‖^2 at ht
    change η N * (mass a + ‖z‖^2) ≤ 2*L
    nlinarith


def flag {α : Type*} (s : Set α) := s.indicator fun _ => (1:ℝ)

theorem flag_bounds {α : Type*} (s : Set α) (x : α) : 0 ≤ flag s x ∧ flag s x ≤ 1 := by
  by_cases h : x ∈ s <;> simp [flag,h]

theorem flag_int {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {s : Set α} (hs : MeasurableSet s) : Integrable (flag s) ν :=
  (integrable_const _).indicator hs

theorem flag_eq {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {s : Set α} (hs : MeasurableSet s) : ∫ x, flag s x ∂ν = ν.real s := by
  simp [flag, integral_indicator hs]

def cost (e : E d) (a : Fin d → E d) (N : ℕ) (v : U d) :=
  (∑ i, ‖a i‖^2 * flag (slab (a i) e N) v)

theorem cost_nonneg (e : E d) (a : Fin d → E d) (N : ℕ) (v : U d) :
    0 ≤ cost e a N v := Finset.sum_nonneg fun i _ =>
  mul_nonneg (sq_nonneg _) (flag_bounds _ _).1

theorem cost_int (e : E d) (a : Fin d → E d) (N : ℕ) :
    Integrable (cost e a N) (μ d) :=
  integrable_finsetSum _ fun i _ => (flag_int (slab_meas _ _ _)).const_mul _

theorem cost_le {e : E d} {a : Fin d → E d} (he : ‖e‖ = 1)
    (ha : ∀ i, ⟪a i,e⟫ = 0) {N : ℕ} (hn : 1 ≤ N) :
    ∫ v, cost e a N v ∂μ d ≤ mass a * (N:ℝ)⁻¹ := by
  unfold cost mass
  rw [integral_finsetSum, Finset.sum_mul]
  · apply Finset.sum_le_sum
    intro i _
    rw [integral_const_mul,flag_eq (slab_meas _ _ _)]
    exact mul_le_mul_of_nonneg_left (slab_le _ _ he (ha i) _ hn) (sq_nonneg _)
  · exact fun i _ => (flag_int (slab_meas _ _ _)).const_mul _

theorem heights_big {e : E d} {a : Fin d → E d} (j : Fin d) (hj : a j = 0)
    {v : U d} (hb : ⟪e,(v:E d)⟫ ≠ 0) {N : ℕ} (hs : 2*cost e a N v ≤ mass a) :
    η N * mass a ≤ ‖heights e a j v‖^2 := by
  have h : δ N^2 * (mass a - cost e a N v) ≤ ‖heights e a j v‖^2 := by
    unfold mass cost
    rw [← Finset.sum_sub_distrib,Finset.mul_sum,← sqsum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    by_cases hi : i = j
    · subst i; simp [hj]; positivity
    by_cases ht : v ∈ slab (a i) e N
    · simp [flag,ht]; positivity
    have hh : unit j i = 0 := by simp [unit,EuclideanSpace.single_apply,hi,Ne.symm hi]
    simpa [flag,ht,heights,hh,ana_apply] using slab_free hb ht
  unfold η
  nlinarith only [h,mul_le_mul_of_nonneg_left hs (sq_nonneg (δ N))]


theorem ker_null {e : E d} (he : ‖e‖ = 1) :
    ∀ᵐ v : U d ∂μ d, ⟪e,(v:E d)⟫ ≠ 0 := by
  let F := (innerSL ℝ e).toLinearMap
  have h : LinearMap.ker F ≠ ⊤ := by
    intro a
    have he' : e ∈ LinearMap.ker F := by rw [a]; trivial
    change ⟪e,e⟫ = 0 at he'
    simp [real_inner_self_eq_norm_sq,he] at he'
  rw [ae_iff]
  simp only [not_ne_iff]
  exact sphere_null _ h

theorem cost_normal {e : E d} {a : Fin d → E d} (he : ‖e‖ = 1)
    (ha : ∀ i, ⟪a i,e⟫ = 0) {N : ℕ} (hn : 1 ≤ N) :
    (∫ v, 2*cost e a N v / mass a ∂μ d) ≤ 2*(N:ℝ)⁻¹ := by
  rw [integral_div,integral_const_mul]
  have h : 0 ≤ mass a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases h.eq_or_lt with h|h
  · rw [← h,div_zero]; positivity
  rw [div_le_iff₀ h]
  nlinarith only [cost_le he ha hn]

theorem section_estimate {N : ℕ} (hn : 1 ≤ N) {b : ℝ} (hb : 0 ≤ b)
    (f : Sample d → ℝ) (hf : ∀ x, f x ≤ 1)
    (hg : ∀ x w q L, Pair (V x) w → Peak w q L (η N) → f x ≤ b)
    (x : Sample d) (hdet : (rows (V x)).det ≠ 0) (j : Fin d)
    (hi : Integrable (fun v => f (upd j (x,v))) (μ d)) :
    ∫ v, f (upd j (x,v)) ∂μ d ≤ b + 3*(N:ℝ)⁻¹ := by
  obtain ⟨w,hw⟩ := dual_exists _ hdet
  obtain ⟨e,a,he,hj,ha,h⟩ := base hw j
  obtain ⟨u,hu,hf'⟩ := top_vec (ana a)
  have ho : ⟪cov a u,e⟫ = 0 := by
    have hz : ana a e = 0 := by ext; simp [ana_apply,ha]
    rw [cov_dot,hz,inner_zero_right]
  let s := slab (cov a u) e N
  have hm : MeasurableSet s := slab_meas _ _ _
  have h1 : Integrable (fun v => 2 * cost e a N v / mass a) (μ d) :=
    ((cost_int _ _ _).const_mul _).div_const _
  have h2 : Integrable (fun v => b + flag s v) (μ d) :=
    (integrable_const _).add (flag_int hm)
  refine le_trans (b := ∫ v, b + flag s v + 2*cost e a N v / mass a ∂μ d)
    (integral_mono_ae hi (h2.add h1) ?_) ?_
  · filter_upwards [ker_null he] with v hv
    have hp : 0 ≤ mass a := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hc := cost_nonneg e a N v
    have ht := (flag_bounds s v).1
    have hd : 0 ≤ 2*cost e a N v / mass a := by positivity
    by_cases hs : v ∈ s
    · have h3 : flag s v = 1 := by simp [flag,hs]
      linarith [hf (upd j (x,v))]
    by_cases hk : 2*cost e a N v ≤ mass a
    · obtain ⟨q,L,hp'⟩ := obtain_peak j he ha hj hu hf' hn hv hs (heights_big j hj hv hk)
      exact (hg _ _ _ _ (raised_pair x j e a h v hv) hp').trans (by linarith)
    have hm' : 0 < mass a := by
      refine lt_of_le_of_ne hp (fun h0 => ?_)
      have hle : cost e a N v ≤ mass a :=
        Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (sq_nonneg _) (flag_bounds _ _).2
      linarith
    have h3 : 1 ≤ 2*cost e a N v / mass a := by rw [le_div_iff₀ hm']; linarith
    linarith [hf (upd j (x,v))]
  · rw [integral_add h2 h1, integral_add (integrable_const _) (flag_int hm), integral_const,
      probReal_univ, one_smul,flag_eq hm]
    have h3 : (μ d).real s ≤ (N:ℝ)⁻¹ := slab_le _ _ he ho _ hn
    linarith [cost_normal he ha hn]

theorem reduce_to_peak {N : ℕ} (hn : 1 ≤ N) {b : ℝ} (hb : 0 ≤ b)
    (f : Sample d → ℝ) (hi : Integrable f (law d)) (hf : ∀ x, f x ≤ 1)
    (hg : ∀ x w q L, Pair (V x) w → Peak w q L (η N) → f x ≤ b) :
    ∫ x, f x ∂law d ≤ b + 3*(N:ℝ)⁻¹ := by
  have hp := (upd_pres (0 : Fin d)).integrable_comp_of_integrable hi
  rw [resample 0 f hi]
  apply le_trans (b := ∫ _ : Sample d, b + 3*(N:ℝ)⁻¹ ∂law d)
  · refine integral_mono_ae hp.integral_prod_left (integrable_const _) ?_
    filter_upwards [det_ae,hp.prod_right_ae] with x hx h
    exact section_estimate hn hb f hf hg x hx 0 h
  · simp


abbrev Perm (d : ℕ) := Equiv.Perm (Fin d)
def av (f : Perm d → ℝ) := (Fintype.card (Perm d) : ℝ)⁻¹ * ∑ σ, f σ

theorem av_const (c : ℝ) : av (d := d) (fun _ => c) = c := by
  simp [av, ← mul_assoc, Fintype.card_ne_zero]

theorem av_sum {α : Type*} [Fintype α] (f : Perm d → α → ℝ) :
    av (fun σ => ∑ i, f σ i) = ∑ i, av (fun σ => f σ i) := by
  unfold av
  rw [Finset.sum_comm,Finset.mul_sum]

theorem av_add (f g : Perm d → ℝ) :
    av (fun σ => f σ + g σ) = av f + av g := by
  simp [av, Finset.sum_add_distrib,mul_add]

theorem av_sub (f g : Perm d → ℝ) :
    av (fun σ => f σ - g σ) = av f - av g := by
  simp [av, Finset.sum_sub_distrib,mul_sub]

theorem av_neg (f : Perm d → ℝ) :
    av (fun σ => - f σ) = - av f := by simp [av]

theorem av_mul (f : Perm d → ℝ) (c : ℝ) :
    av (fun σ => f σ * c) = av f * c := by
  rw [av,av,← Finset.sum_mul,mul_assoc]

theorem av_mono {f g : Perm d → ℝ} (h : ∀ σ, f σ ≤ g σ) : av f ≤ av g := by
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => h i)) (by positivity)

theorem av_shift (ρ : Perm d) (f : Perm d → ℝ) : av (fun σ => f (σ * ρ)) = av f := by
  unfold av
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight ρ) f

def sig (σ : Perm d) (i j : Fin d) := orient (σ i) (σ j)

theorem sig_rev (σ : Perm d) (i j : Fin d) : sig σ i j = -sig σ j i := anti _ _

theorem triangle (i j k : Fin d) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    orient i j * orient i k + orient j i * orient j k + orient k i * orient k j = 1 := by
  unfold orient
  split_ifs <;> first | omega | norm_num

theorem tri_av (i j k : Fin d) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    av (fun σ => sig σ i j * sig σ i k) = 1/3 := by
  let f (σ : Perm d) := sig σ i j * sig σ i k
  have h (σ : Perm d) : f σ + f (σ * Equiv.swap i j) + f (σ * Equiv.swap i k) = 1 := by
    simp only [f, sig, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne ik.symm jk.symm,Equiv.swap_apply_of_ne_of_ne ij.symm jk]
    rw [mul_comm (orient (σ k) (σ j))]
    exact triangle _ _ _ (σ.injective.ne ij) (σ.injective.ne ik) (σ.injective.ne jk)
  have ht := congrArg av (funext h)
  rw [av_add,av_add,av_shift,av_shift,av_const] at ht
  change av f = _
  linarith


def corr (i j k l : Fin d) := av (fun σ => sig σ i j * sig σ k l)

theorem corr_flip (i j k l : Fin d) : corr i j l k = -corr i j k l := by
  unfold corr
  simp_rw [sig_rev _ l k,mul_neg,av_neg]

theorem corr_swap (i j k l : Fin d) : corr j i k l = -corr i j k l := by
  unfold corr
  simp_rw [sig_rev _ j i,neg_mul,av_neg]

theorem corr_self (i j : Fin d) (ij : i ≠ j) : corr i j i j = 1 := by
  have h (σ : Perm d) : sig σ i j * sig σ i j = 1 := by
    simp [sig,orient,ij]; split <;> norm_num
  unfold corr
  simp_rw [h,av_const]

theorem corr_zero (i j k l : Fin d) (ki : k ≠ i) (kj : k ≠ j)
    (li : l ≠ i) (lj : l ≠ j) : corr i j k l = 0 := by
  have h := av_shift (Equiv.swap i j) (fun σ => sig σ i j * sig σ k l)
  simp only [sig,Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne ki kj,Equiv.swap_apply_of_ne_of_ne li lj] at h
  change corr j i k l = corr i j k l at h
  rw [corr_swap] at h
  linarith

def kr (i j : Fin d) : ℝ := if i = j then 1 else 0

theorem corr_eq (i j k l : Fin d) : corr i j k l =
    (kr i k - kr j k - (kr i l - kr j l) + (kr i k * kr j l - kr j k * kr i l)) / 3 := by
  by_cases ij : i = j
  · subst j; simp [corr,sig,orient_diag,av_const]
  by_cases kl : k = l
  · subst l; simp [corr,sig,orient_diag,av_const,mul_comm]
  by_cases ki : k = i
  · subst k
    by_cases lj : l = j
    · subst l; rw [corr_self i j ij]; norm_num [kr,ij,(Ne.symm ij)]
    rw [show corr i j i l = 1/3 from tri_av i j l ij kl (Ne.symm lj)]
    norm_num [kr,(Ne.symm ij),kl,(Ne.symm lj)]
  by_cases kj : k = j
  · subst k
    by_cases li : l = i
    · subst l; rw [corr_flip,corr_self i j ij]; norm_num [kr,ij,(Ne.symm ij)]
    rw [corr_swap,show corr j i j l = 1/3 from tri_av j i l (Ne.symm ij) kl (Ne.symm li)]
    norm_num [kr,ij,kl,(Ne.symm li)]
  by_cases li : l = i
  · subst l
    rw [corr_flip,show corr i j i k = 1/3 from tri_av i j k ij (Ne.symm ki) (Ne.symm kj)]
    norm_num [kr,(Ne.symm ij),(Ne.symm ki),(Ne.symm kj)]
  by_cases lj : l = j
  · subst l
    rw [corr_flip,corr_swap,show corr j i j k = 1/3 from tri_av j i k (Ne.symm ij) (Ne.symm kj) (Ne.symm ki)]
    norm_num [kr,ij,(Ne.symm ki),(Ne.symm kj)]
  rw [corr_zero i j k l ki kj li lj]
  simp [kr,(Ne.symm ki),(Ne.symm kj),(Ne.symm li),(Ne.symm lj)]


abbrev Table (d : ℕ) := Fin d → Fin d → ℝ
def drift (t : Table d) (i : Fin d) := (∑ j, t i j) - (∑ j, t j i)
def shuffle (t : Table d) (σ : Perm d) := ∑ i, ∑ j, sig σ i j * t i j

theorem cross (i j : Fin d) (t : Table d) :
    av (fun σ => sig σ i j * shuffle t σ) =
      (drift t i - drift t j + (t i j - t j i))/3 := by
  have hs : av (fun σ => sig σ i j * shuffle t σ) = ∑ k, ∑ l, corr i j k l * t k l := by
    simp only [shuffle,Finset.mul_sum,← mul_assoc,av_sum,av_mul,corr]
  rw [hs]
  have he (k l : Fin d) : corr i j k l * t k l =
      (kr i k * t k l - kr j k * t k l - (kr i l * t k l - kr j l * t k l) +
        (kr i k * (kr j l * t k l) - kr j k * (kr i l * t k l))) / 3 := by
    rw [corr_eq]; ring
  simp_rw [he]
  simp only [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp [kr,drift,ite_mul]
  <;> ring

theorem avg_sq (t : Table d) :
    av (fun σ => (shuffle t σ)^2) =
      ((∑ i, drift t i ^ 2) + ∑ i, ∑ j, (t i j - t j i) * t i j) / 3 := by
  have h (σ : Perm d) : shuffle t σ ^ 2 = ∑ i, ∑ j, (sig σ i j * shuffle t σ) * t i j := by
    conv_lhs => rw [sq]; lhs; unfold shuffle
    simp only [Finset.sum_mul,mul_right_comm _ (t _ _) (shuffle t σ)]
  simp_rw [h,av_sum,av_mul,cross,div_mul_eq_mul_div,← Finset.sum_div,add_mul,sub_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have hr : ∑ i, ∑ j, drift t j * t i j = ∑ i, drift t i * ∑ j, t j i := by
    rw [Finset.sum_comm]
    simp [Finset.mul_sum]
  rw [hr]
  simp only [← Finset.mul_sum,← Finset.sum_sub_distrib,← mul_sub]
  simp [drift,sq]


theorem avg_bd (t : Table d) :
    av (fun σ => (shuffle t σ)^2) ≤
      (∑ i, drift t i ^ 2) + ∑ i, ∑ j, t i j ^ 2 := by
  rw [avg_sq]
  have h : (∑ i, ∑ j, (t i j - t j i) * t i j) ≤ ∑ i, ∑ j, (2*t i j^2 + t j i^2) := by
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      nlinarith [sq_nonneg (t i j + t j i),sq_nonneg (t i j),sq_nonneg (t j i)]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h
  rw [Finset.sum_comm (f := fun i j => t j i ^ 2)] at h
  have hn : 0 ≤ ∑ i, drift t i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

def entries (x : Sample d) (w : Fin d → E d) (r s : Fin d) : Table d :=
  fun i j => if i = j then 0 else gram x i j * (w i r * w j s)

def energy (x : Sample d) (w : Fin d → E d) (σ : Perm d) :=
  ∑ r, ∑ s, shuffle (entries x w r s) σ ^ 2

theorem reconstruct {x : Sample d} {w : Fin d → E d} (h : Pair (V x) w) (i s : Fin d) :
    ∑ j, gram x i j * w j s = V x i s := by
  have h1 := congrArg (fun v : E d => ⟪v,unit s⟫) (expand h (V x i))
  change ⟪syn w (ana (V x) (V x i)),unit s⟫ = ⟪V x i,unit s⟫ at h1
  rw [synth,dot] at h1
  simp only [ana_apply,real_inner_comm (unit s),coord] at h1
  rw [← h1]
  apply Finset.sum_congr rfl
  intro j _
  rw [gram_comm]
  rfl


theorem entry_drift {x : Sample d} {w : Fin d → E d} (h : Pair (V x) w)
    (r s i : Fin d) : drift (entries x w r s) i =
      w i r * V x i s - w i s * V x i r := by
  rw [drift,← reconstruct h,← reconstruct h i r,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases a : i = j
  · subst j; simp [entries]; ring
  · simp [entries,a,Ne.symm a,gram_comm x j i]
    <;> ring

theorem sum3 (f : Fin d → Fin d → Fin d → ℝ) :
    ∑ r, ∑ s, ∑ i, f r s i = ∑ i, ∑ r, ∑ s, f r s i := by
  rw [Finset.sum_comm (f := fun i r => ∑ s, f r s i)]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_comm

theorem sum4 (f : Fin d → Fin d → Fin d → Fin d → ℝ) :
    ∑ r, ∑ s, ∑ i, ∑ j, f r s i j = ∑ i, ∑ j, ∑ r, ∑ s, f r s i j := by
  rw [sum3]
  exact Finset.sum_congr rfl fun i _ => sum3 _

theorem drift_est {x : Sample d} {w : Fin d → E d} (h : Pair (V x) w) :
    (∑ r, ∑ s, ∑ i, drift (entries x w r s) i ^ 2) ≤ 4 * mass w := by
  rw [sum3, mass, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : ‖V x i‖ = 1 := unorm _
  calc
    _ ≤ ∑ r, ∑ s, (2*(w i r * V x i s)^2 + 2*(w i s * V x i r)^2) := by
      refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
      rw [entry_drift h]
      nlinarith [sq_nonneg (w i r * V x i s + w i s * V x i r)]
    _ = _ := by
      simp only [Finset.sum_add_distrib,mul_pow,← Finset.mul_sum,← Finset.sum_mul,sqsum,he]
      ring

def Coherent (x : Sample d) (D : ℝ) := ∀ i j, i ≠ j → |gram x i j| ≤ D

theorem entry_est {x : Sample d} {D : ℝ} (h : Coherent x D) (w : Fin d → E d) :
    (∑ r, ∑ s, ∑ i, ∑ j, entries x w r s i j ^ 2) ≤ D^2 * mass w ^ 2 := by
  rw [sum4,sq (mass w),mass,Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases a : i = j
  · simp [entries,a]; positivity
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (h i j a) 2
  rw [sq_abs] at h1
  simp only [entries,if_neg a,mul_pow,← Finset.mul_sum,← Finset.sum_mul,sqsum]
  nlinarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ ‖w i‖^2 * ‖w j‖^2 by positivity)]


theorem energy_bound {x : Sample d} {w : Fin d → E d} (h : Pair (V x) w)
    {D : ℝ} (hc : Coherent x D) :
    av (energy x w) ≤ 4 * mass w + D^2 * mass w^2 := by
  unfold energy
  simp only [av_sum]
  apply le_trans (Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun s _ =>
    avg_bd (entries x w r s))))
  simp only [Finset.sum_add_distrib]
  exact add_le_add (drift_est h) (entry_est hc w)

def reord (x : Sample d) (σ : Perm d) : Sample d := x ∘ σ.symm
def rdual (w : Fin d → E d) (σ : Perm d) := w ∘ σ.symm

theorem pair_reord {x : Sample d} {w : Fin d → E d} (h : Pair (V x) w) (σ : Perm d) :
    Pair (V (reord x σ)) (rdual w σ) := by
  intro i j
  change ⟪V x (σ.symm i), w (σ.symm j)⟫ = _
  simp [h (σ.symm i)]

theorem coh_reord {x : Sample d} {D : ℝ} (h : Coherent x D) (σ : Perm d) :
    Coherent (reord x σ) D :=
  fun i j hij => h _ _ (σ.symm.injective.ne hij)

theorem cov_reord (w : Fin d → E d) (σ : Perm d) (x : E d) :
    cov (rdual w σ) x = cov w x := by
  simp only [cov,LinearMap.comp_apply,syn_apply,ana_apply,rdual,Function.comp_apply]
  exact Equiv.sum_comp σ.symm (fun i => ⟪w i,x⟫ • w i)

theorem peak_reord {w : Fin d → E d} {q : E d} {L c : ℝ}
    (h : Peak w q L c) (σ : Perm d) : Peak (rdual w σ) q L c := by
  have he (x : E d) : ‖ana (rdual w σ) x‖^2 = ‖ana w x‖^2 := by
    rw [← cov_self,cov_reord,cov_self]
  have hm : mass (rdual w σ) = mass w := Equiv.sum_comp σ.symm (fun i => ‖w i‖^2)
  exact ⟨h.norm,h.pos,by rw [cov_reord,h.eig],fun x => by rw [he];exact h.top x,
    fun x hx => by rw [he]; exact h.gap x hx,by rw [hm];exact h.small⟩


def tableOp (t : Table d) : Op d :=
  { toFun := fun y => WithLp.toLp 2 (fun i => ∑ j, t i j * y j)
    map_add' := by intros; ext; simp [mul_add,Finset.sum_add_distrib]
    map_smul' := by intros; ext; simp [Finset.mul_sum, mul_left_comm] }

theorem tab (t : Table d) (x : E d) (i : Fin d) :
    tableOp t x i = ∑ j, t i j * x j := rfl

def skew (x : Sample d) (w : Fin d → E d) : Op d :=
  (syn w).comp ((tableOp (block x)).comp (ana w))

theorem skew_form (x : Sample d) (w : Fin d → E d) (u v : E d) :
    ⟪skew x w u,v⟫ = ⟪tableOp (block x) (ana w u), ana w v⟫ :=
  synth w _ _

theorem skew_anti (x : Sample d) (w : Fin d → E d) (u v : E d) :
    ⟪skew x w u,v⟫ = -⟪u,skew x w v⟫ := by
  rw [real_inner_comm (skew x w v),skew_form,skew_form,dot,dot]
  simp only [tab,Finset.sum_mul,← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold block
  rw [anti i j, gram_comm x i j]
  ring

theorem skew_entry (x : Sample d) (w : Fin d → E d) (σ : Perm d) (r s : Fin d) :
    skew (reord x σ) (rdual w σ) (unit s) r = shuffle (entries x w r s) σ := by
  rw [← coord, real_inner_comm, skew_form, dot, shuffle]
  simp only [tab,Finset.sum_mul,ana_apply, real_inner_comm (unit r),real_inner_comm (unit s),coord]
  refine Fintype.sum_equiv σ.symm _ _ fun i => Fintype.sum_equiv σ.symm _ _ fun j => ?_
  by_cases h : i = j
  · subst j; simp [entries,block,orient_diag]
  · simp [entries,block,gram,rdual,reord,sig,h]; ring


theorem cs (a b : Fin d → ℝ) :
    (∑ i, a i * b i)^2 ≤ (∑ i, a i^2)*(∑ i, b i^2) :=
  Finset.sum_mul_sq_le_sq_mul_sq _ a b

theorem frob_bd (t : Table d) (x : E d) :
    ‖tableOp t x‖^2 ≤ (∑ i, ∑ j, t i j ^ 2) * ‖x‖^2 := by
  rw [← sqsum, ← sqsum x,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => cs (t i) _

theorem op_bd (F : Op d) (x : E d) :
    ‖F x‖^2 ≤ (∑ i, ∑ j, F (unit j) i ^ 2) * ‖x‖^2 := by
  have hi : Pair (unit (d := d)) unit := u_inner
  have h : x = ∑ i, x i • unit i := by
    simpa [syn_apply,ana_apply,coord,show ana unit x = x by ext; simp [ana_apply,coord]]
      using (expand hi x).symm
  have h1 : F x = tableOp (fun i j => F (unit j) i) x := by
    ext i
    rw [← coord]
    conv_lhs => rw [h,map_sum,inner_sum]
    simp [tab,map_smul,real_inner_smul_right,coord,mul_comm]
  rw [h1]
  exact frob_bd _ _

theorem skew_le (x : Sample d) (w : Fin d → E d) (σ : Perm d) {B : ℝ}
    (hB : 0 ≤ B) (he : energy x w σ ≤ B^2) (u : E d) :
    ‖skew (reord x σ) (rdual w σ) u‖ ≤ B*‖u‖ := by
  have h := op_bd (skew (reord x σ) (rdual w σ)) u
  simp_rw [skew_entry] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))


def brow (t : Table d) : Table d := fun i j => ∑ k, t i k * t j k

theorem btrace (t : Table d) (y : E d) :
    ‖tableOp (fun i j => t j i) y‖^2 = ⟪tableOp (brow t) y,y⟫ := by
  rw [← sqsum,dot]
  simp only [tab,brow,sq,Finset.sum_mul_sum,Finset.sum_mul,Finset.mul_sum]
  rw [sum3]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem block_bd {x : Sample d} {K : ℝ} (hk : 0 ≤ K) (hx : size4 x ≤ K^4)
    (u v : E d) : |⟪tableOp (block x) u,v⟫| ≤ K * ‖u‖ * ‖v‖ := by
  let t := block x
  let y := tableOp (fun i j => t j i) v
  have h : ⟪tableOp t u,v⟫ = ⟪u,y⟫ := by
    rw [dot,dot]
    simp only [tab,y,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h1 : ‖tableOp (brow t) v‖ ≤ K^2*‖v‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,← pow_mul]
    exact (frob_bd _ _).trans (mul_le_mul_of_nonneg_right hx (sq_nonneg _))
  have h2 : ‖y‖ ≤ K*‖v‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [btrace, mul_pow]
    apply (real_inner_le_norm _ _).trans
    nlinarith only [mul_le_mul_of_nonneg_right h1 (norm_nonneg v)]
  rw [h]
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left h2
    (norm_nonneg _)).trans_eq (by ring))


theorem coh_norm {x : Sample d} {D : ℝ} (hd : 0 ≤ D) (hc : Coherent x D)
    (y : E d) : ‖syn (V x) y‖^2 ≤ (1 + D*d)*‖y‖^2 := by
  have h1 : ‖syn (V x) y‖^2 = ∑ i, ∑ j, y i * y j * gram x i j := by
    rw [← real_inner_self_eq_norm_sq,syn_apply,sum_inner]
    simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,mul_assoc,gram,V]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : (∑ i, |y i|)^2 ≤ d * ‖y‖^2 := by
    simpa [sq_abs,sqsum] using cs (fun _ : Fin d => 1) (fun i => |y i|)
  rw [h1]
  calc
    _ ≤ ∑ i, ∑ j, ((if i = j then y i ^ 2 else 0) + D*(|y i| * |y j|)) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases h : i = j
      · subst j; rw [gram_diag,if_pos rfl,mul_one,sq]
        exact le_add_of_nonneg_right (by positivity)
      rw [if_neg h,zero_add]
      apply (le_abs_self _).trans
      rw [abs_mul,abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (hc i j h) (by positivity)
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
        ← Finset.mul_sum,← Finset.sum_mul,sqsum]
      nlinarith only [mul_le_mul_of_nonneg_left h2 hd]

theorem coh_low {x : Sample d} {D : ℝ} (hd : 0 ≤ D) (hc : Coherent x D)
    {w : Fin d → E d} (h : Pair (V x) w) (u : E d) :
    ‖u‖^2 ≤ (1 + D*d)*‖ana w u‖^2 := by
  simpa only [expand (pair_symm h)] using coh_norm hd hc (ana w u)


def lin (A : Mat d) : Op d := tableOp (fun i j => A i j)
theorem lin_apply (A : Mat d) (y : E d) (i : Fin d) : lin A y i = ∑ j, A i j * y j := rfl

theorem lin_one (y : E d) : lin 1 y = y := by
  ext i; simp [lin_apply, Matrix.one_apply]

theorem lin_mul (A B : Mat d) (y : E d) : lin (A*B) y = lin A (lin B y) := by
  ext i
  simp only [lin_apply,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem lin_proj (x : U d) (y : E d) :
    lin (proj x) y = y - ⟪(x:E d),y⟫ • (x:E d) := by
  ext i
  simp [lin_apply,proj,sub_mul,Finset.sum_sub_distrib,Matrix.one_apply,
    Matrix.vecMulVec_apply,dot,Finset.sum_mul]
  <;> exact Finset.sum_congr rfl fun j _ => by ring

def runP (x : Sample d) (l : List (Fin d)) :=
  lin ((l.map (fun i => proj (x i))).reverse.prod)

theorem run_cons (x : Sample d) (i : Fin d) (l : List (Fin d)) (y : E d) :
    runP x (i::l) y = runP x l (y - ⟪V x i,y⟫ • V x i) := by
  simp [runP,V,lin_mul,lin_proj]

def sweep (x : Sample d) (w : Fin d → E d) := cov w + skew x w

theorem sweep_form {x : Sample d} {w : Fin d → E d} (h : Pair (V x) w) (i : Fin d) (y : E d) :
    ⟪V x i,sweep x w y⟫ = ⟪w i,y⟫ + ∑ j, block x i j * ⟪w j,y⟫ := by
  change ana (V x) (sweep x w y) i = _
  simp only [sweep,LinearMap.add_apply,skew,cov,LinearMap.comp_apply,map_add,recover h,
    PiLp.add_apply,tab,ana_apply]


theorem sweep_basis {x : Sample d} {w : Fin d → E d} (h : Pair (V x) w) (i j : Fin d)
    (hji : j ≤ i) : ⟪V x i,sweep x w (V x j)⟫ = ⟪V x i,V x j⟫ := by
  rw [sweep_form h]
  rcases hji.eq_or_lt with he|hl
  · subst j
    change _ = gram x i i
    simp [gram_diag,pair_symm h i,show ∀ k, ⟪w k,V x i⟫ = if k = i then 1 else 0
      from fun k => pair_symm h k i,block,orient_diag]
  · have hd (k : Fin d) : ⟪w k, V x j⟫ = if k = j then 1 else 0 := pair_symm h k j
    change _ = gram x i j
    simp [hd,block,orient,hl,hl.ne']

theorem sweep_early {x : Sample d} {w : Fin d → E d} (h : Pair (V x) w) (i : Fin d)
    (y : E d) (hy : ∀ j, j ≤ i → ⟪w j,y⟫ = 0) :
    ⟪V x i,sweep x w y⟫ = -⟪V x i,y⟫ := by
  rw [sweep_form h,hy i le_rfl,zero_add]
  conv_rhs => rw [← expand (pair_symm h) y,syn_apply,inner_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ana_apply,real_inner_smul_right]
  by_cases hj : j ≤ i
  · simp [hy j hj]
  · simp [block,orient,ne_of_lt (lt_of_not_ge hj),not_lt_of_ge (lt_of_not_ge hj).le,gram,V]
    <;> ring


theorem sweep_partial {x : Sample d} {w : Fin d → E d} (h : Pair (V x) w)
    (l : List (Fin d)) (hl : l.Pairwise (· < ·)) (y : E d) :
    (∀ i, i ∉ l → ⟪w i,y - runP x l y⟫ = 0) ∧
    ∀ i, i ∈ l → ⟪V x i,sweep x w (y - runP x l y)⟫ = ⟪V x i,y + runP x l y⟫ := by
  induction l generalizing y with
  | nil => simp [runP,lin_one]
  | cons j l ih =>
    obtain ⟨hj,hl'⟩ := List.pairwise_cons.mp hl
    let c := ⟪V x j,y⟫
    let z := y - c • V x j
    let a := runP x l z
    have he : runP x (j::l) y = a := run_cons _ _ _ _
    have hs : y - a = c • V x j + (z-a) := by unfold z; abel
    have hr : y + a = c • V x j + (z+a) := by unfold z; abel
    obtain ⟨h1,h2⟩ := ih hl' z
    rw [he,hs,hr]
    constructor
    · intro i hi
      simp only [List.mem_cons,not_or] at hi
      rw [inner_add_right,real_inner_smul_right,pair_symm h i j,if_neg hi.1,h1 i hi.2]
      ring
    intro i hi
    have hji : j ≤ i := by
      rcases List.mem_cons.mp hi with rfl | hi'
      · exact le_rfl
      · exact (hj _ hi').le
    rw [map_add,map_smul,inner_add_right,inner_add_right,real_inner_smul_right,
      real_inner_smul_right,sweep_basis h i j hji]
    congr 1
    rcases List.mem_cons.mp hi with hi'|hi'
    · subst i
      rw [sweep_early h j _ (fun k hk => h1 k (fun hmem => (hj _ hmem).not_ge hk)),
        inner_sub_right, inner_add_right]
      have hz : ⟪V x j,z⟫ = 0 := by
        have hn : ⟪V x j,V x j⟫ = 1 := gram_diag x j
        unfold z c; rw [inner_sub_right,real_inner_smul_right,hn,mul_one,sub_self]
      rw [hz]
      ring
    · exact h2 _ hi'

theorem cayley {x : Sample d} {w : Fin d → E d} (h : Pair (V x) w) (y : E d) :
    sweep x w (y - lin (matA x) y) = y + lin (matA x) y := by
  let l := List.ofFn (id : Fin d → Fin d)
  have hl : l.Pairwise (· < ·) := List.pairwise_ofFn.mpr fun _ _ h => h
  have hr : runP x l = lin (matA x) := by simp [runP,l,List.map_ofFn,matA,Function.comp_def]
  have hinj : Function.Injective (ana (V x)) := Function.LeftInverse.injective (expand h)
  apply hinj
  ext i
  rw [← hr]
  exact (sweep_partial h l hl y).2 i (by simp [l])


theorem gap_norm {w : Fin d → E d} {q : E d} {L c : ℝ}
    (h : Peak w q L c) (hc : c ≤ 1/2) (x : E d) (hx : ⟪q,x⟫ = 0) :
    ‖cov w x‖ ≤ (1-c/2) * L * ‖x‖ := by
  have hl := h.pos
  have hc' : 0 ≤ 1-c/2 := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  apply (cov_bound _ _ h.top x).trans
  apply (mul_le_mul_of_nonneg_left (h.gap x hx) hl.le).trans
  nlinarith only [sq_nonneg (c*L*‖x‖)]

def disk (q : E d) (c : ℝ) := {x : E d | ⟪q,x⟫ = 1 ∧ ‖x-q‖ ≤ c/10}

theorem disk_norm {q x : E d} {c : ℝ} (hq : ‖q‖ = 1) (hc : c ≤ 1/2) (hx : x ∈ disk q c) :
    ‖x‖ ≤ 2 := by linarith [norm_sub_norm_le x q,hx.2]

def iterateMap (w : Fin d → E d) (q : E d) (L : ℝ) (S : Op d) (x : E d) : E d :=
  L⁻¹ • (cov w x + (S x - ⟪q,S x⟫ • x))

theorem iterate_lip {w : Fin d → E d} {q : E d} {L c : ℝ}
    (h : Peak w q L c) (hp : 0 < c) (hc : c ≤ 1/2) {S : Op d}
    (hs : ∀ x, ‖S x‖ ≤ c^2*L/200*‖x‖)
    {x y : E d} (hx : x ∈ disk q c) (hy : y ∈ disk q c) :
    ‖iterateMap w q L S x - iterateMap w q L S y‖ ≤ (1-c/4)*‖x-y‖ := by
  have hl := h.pos
  have hn := disk_norm h.norm hc hx
  have hm := disk_norm h.norm hc hy
  have ho : ⟪q,x-y⟫ = 0 := by rw [inner_sub_right,hx.1,hy.1,sub_self]
  have h1 := gap_norm h hc _ ho
  have h2 (u v : E d) (hv : ‖v‖ ≤ 2) :
      ‖⟪q,S u⟫ • v‖ ≤ c^2*L/200*‖u‖ * 2 := by
    rw [norm_smul,Real.norm_eq_abs]
    have a := abs_real_inner_le_norm q (S u)
    rw [h.norm,one_mul] at a
    exact mul_le_mul (a.trans (hs u)) hv (norm_nonneg _) (by positivity)
  have h3 : ‖⟪q,S y⟫ • (x-y)‖ ≤ c^2*L/200*2*‖x-y‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    have a := abs_real_inner_le_norm q (S y)
    rw [h.norm,one_mul] at a
    exact mul_le_mul_of_nonneg_right ((a.trans (hs y)).trans
      (mul_le_mul_of_nonneg_left hm (by positivity))) (norm_nonneg _)
  have he : iterateMap w q L S x - iterateMap w q L S y =
      L⁻¹ • (cov w (x-y) + S (x-y) - ⟪q,S (x-y)⟫ • x - ⟪q,S y⟫ • (x-y)) := by
    unfold iterateMap
    rw [map_sub,map_sub,inner_sub_right,sub_smul,smul_sub ⟪q,S y⟫,← smul_sub]
    congr 1
    abel
  rw [he,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hl,inv_mul_le_iff₀ hl]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) h3).trans ?_)
  apply (add_le_add_left (add_le_add (norm_add_le _ _) (h2 (x-y) x hn)) _).trans
  nlinarith only [h1,hs (x-y),mul_nonneg (show 0 ≤ 10*c - c^2 by nlinarith)
    (mul_nonneg hl.le (norm_nonneg (x-y)))]


theorem iterate_self {w : Fin d → E d} {q : E d} {L c : ℝ}
    (h : Peak w q L c) (hp : 0 < c) (hc : c ≤ 1/2) {S : Op d}
    (hs : ∀ x, ‖S x‖ ≤ c^2*L/200*‖x‖)
    {x : E d} (hx : x ∈ disk q c) : iterateMap w q L S x ∈ disk q c := by
  have hl := h.pos
  constructor
  · unfold iterateMap
    rw [real_inner_smul_right,inner_add_right,cov_sym,h.eig,real_inner_smul_left,
      inner_sub_right,real_inner_smul_right,hx.1]
    field_simp
    <;> ring
  have hq : q ∈ disk q c := by
    simp [disk,real_inner_self_eq_norm_sq,h.norm]; positivity
  have ha := iterate_lip h hp hc hs hx hq
  have hb : ‖iterateMap w q L S q - q‖ ≤ c^2 / 100 := by
    have he : iterateMap w q L S q - q = L⁻¹ • (S q - ⟪q,S q⟫ • q) := by
      unfold iterateMap
      rw [h.eig,smul_add,inv_smul_smul₀ hl.ne'];abel
    rw [he,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hl,inv_mul_le_iff₀ hl]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,h.norm]
    have hs' := hs q
    have ht := abs_real_inner_le_norm q (S q)
    rw [h.norm] at hs' ht
    nlinarith
  apply (norm_sub_le_norm_sub_add_norm_sub _ (iterateMap w q L S q) _).trans
  nlinarith [mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ 1-c/4 by linarith)]

theorem eigen_real {w : Fin d → E d} {q : E d} {L c : ℝ}
    (h : Peak w q L c) (hp : 0 < c) (hc : c ≤ 1/2) {S : Op d}
    (hs : ∀ x, ‖S x‖ ≤ c^2*L/200*‖x‖) :
    ∃ x β, x ∈ disk q c ∧ (1-c/4)*L ≤ β ∧ (cov w + S) x = β • x := by
  let f := iterateMap w q L S
  have hq : q ∈ disk q c := by simp [disk,real_inner_self_eq_norm_sq,h.norm]; positivity
  have hcpt : IsCompact (disk q c) :=
    (isCompact_closedBall q (c/10)).of_isClosed_subset
      ((isClosed_eq (show Continuous fun x : E d => ⟪q,x⟫ by fun_prop) continuous_const).inter (isClosed_le (show Continuous fun x : E d => ‖x-q‖ by fun_prop)
        continuous_const)) (fun x hx => by rw [Metric.mem_closedBall,dist_eq_norm]; exact hx.2)
  obtain ⟨x,hx,hm⟩ := hcpt.exists_isMinOn (f := fun x => ‖f x - x‖) ⟨q,hq⟩
    (by unfold f iterateMap; fun_prop)
  have he : f x = x := by
    have hy : f x ∈ disk q c := iterate_self h hp hc hs hx
    have ht : ‖f x-x‖ ≤ ‖f (f x)-f x‖ := hm hy
    have hu : ‖f (f x)-f x‖ ≤ (1-c/4)*‖f x-x‖ := iterate_lip h hp hc hs hy hx
    by_contra hn
    have hh : 0 < ‖f x-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    nlinarith
  have hl := h.pos
  refine ⟨x,L+⟪q,S x⟫,hx,?_,?_⟩
  · have ht := abs_real_inner_le_norm q (S x)
    rw [h.norm,one_mul] at ht
    have ht' := (ht.trans (hs x)).trans (mul_le_mul_of_nonneg_left (disk_norm h.norm hc hx)
      (by positivity))
    nlinarith [(abs_le.mp ht').1,mul_nonneg (show 0 ≤ 25*c-c^2 by nlinarith) hl.le]
  · have h1 := congrArg (fun y : E d => L • y) he
    change L • (L⁻¹ • _) = L • x at h1
    rw [smul_inv_smul₀ hl.ne'] at h1
    rw [LinearMap.add_apply,add_smul,← h1]
    abel


theorem disk_dot {q x y : E d} {c : ℝ} (hq : ‖q‖ = 1) (hc : c ≤ 1/2)
    (hx : x ∈ disk q c) (hy : y ∈ disk q c) : 0 < ⟪x,y⟫ := by
  have a := abs_real_inner_le_norm (x-q) y
  rw [inner_sub_left,hy.1] at a
  have b := mul_le_mul hx.2 (disk_norm hq hc hy) (norm_nonneg y)
    ((norm_nonneg _).trans hx.2)
  linarith [(abs_le.mp (a.trans b)).1]

theorem left_gap {w : Fin d → E d} {q z : E d} {L c : ℝ}
    (h : Peak w q L c) (hp : 0 < c) (hc : c ≤ 1/2) (hz : z ∈ disk q c)
    (x : E d) (hx : ⟪z,x⟫ = 0) : ‖ana w x‖^2 ≤ (1-c/2)*L*‖x‖^2 := by
  have hl := h.pos
  have ha := abs_real_inner_le_norm (z-q) x
  rw [inner_sub_left,hx,zero_sub,abs_neg] at ha
  have hb : |⟪q,x⟫| ≤ (1/2)*‖x‖ := ha.trans (mul_le_mul_of_nonneg_right
    (by linarith [hz.2]) (norm_nonneg _))
  have he : ⟪q,x - ⟪q,x⟫ • q⟫ = 0 := by
    simp [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,h.norm]
  have hg := h.gap _ he
  have hq : ‖ana w q‖^2 = L := by rw [← cov_self,h.eig,real_inner_smul_left,
    real_inner_self_eq_norm_sq,h.norm];ring
  have h1 : ⟪ana w x,ana w q⟫ = L*⟪q,x⟫ := by
    rw [real_inner_comm,← cov_dot,h.eig,real_inner_smul_left]
  rw [map_sub,map_smul,norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_right,
    real_inner_smul_right,h1,real_inner_comm q x,norm_smul,norm_smul,h.norm,
    mul_one,mul_pow,hq,Real.norm_eq_abs,sq_abs] at hg
  have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hs
  nlinarith only [hg,mul_le_mul_of_nonneg_left hs (show 0 ≤ c*L by positivity),
    mul_nonneg (show 0 ≤ c*L by positivity) (sq_nonneg ‖x‖)]


theorem sweep_dot (x : Sample d) (w : Fin d → E d) (y z : E d) :
    ⟪sweep x w y,z⟫ = ⟪y,(cov w + -skew x w) z⟫ := by
  simp only [sweep, LinearMap.add_apply, LinearMap.neg_apply,inner_add_left,inner_add_right,
    inner_neg_right,cov_sym,skew_anti x w y z]

theorem sweep_self (x : Sample d) (w : Fin d → E d) (y : E d) :
    ⟪sweep x w y,y⟫ = ‖ana w y‖^2 := by
  have hs := skew_anti x w y y
  rw [real_inner_comm (skew x w y)] at hs
  rw [sweep, LinearMap.add_apply,inner_add_left,cov_self]
  linarith

theorem both_eigen {x : Sample d} {w : Fin d → E d} {q : E d} {L c : ℝ}
    (h : Peak w q L c) (hp : 0 < c) (hc : c ≤ 1/2)
    (hs : ∀ y, ‖skew x w y‖ ≤ c^2*L/200*‖y‖) :
    ∃ u z β, z ∈ disk q c ∧ 0 < ⟪z,u⟫ ∧ (1-c/4)*L ≤ β ∧
      sweep x w u = β • u ∧ ∀ y, ⟪z,sweep x w y⟫ = β * ⟪z,y⟫ := by
  obtain ⟨u,β,hu,hβ,he⟩ := eigen_real h hp hc hs
  obtain ⟨z,γ,hz,_,he'⟩ := eigen_real h hp hc (S := -skew x w) (by simpa using hs)
  have hz' (y : E d) : ⟪z,sweep x w y⟫ = γ*⟪z,y⟫ := by
    rw [real_inner_comm,sweep_dot,he',real_inner_smul_right,real_inner_comm]
  have hzu := disk_dot h.norm hc hz hu
  have he1 := hz' u
  change sweep x w u = _ at he
  rw [he,real_inner_smul_right] at he1
  rw [← mul_right_cancel₀ hzu.ne' he1] at hz'
  exact ⟨u,z,β,hz,hzu,hβ,he,hz'⟩

def ratio (β : ℝ) := (β-1)/(β+1)

theorem left_cayley {x : Sample d} {w : Fin d → E d} (h : Pair (V x) w)
    {z : E d} {β : ℝ} (hb : 1 < β)
    (he : ∀ y, ⟪z,sweep x w y⟫ = β * ⟪z,y⟫) (y : E d) :
    ⟪z,lin (matA x) y⟫ = ratio β * ⟪z,y⟫ := by
  have ht := he (y - lin (matA x) y)
  rw [cayley h,inner_add_right,inner_sub_right] at ht
  unfold ratio
  rw [div_mul_eq_mul_div,eq_div_iff (by linarith : β+1 ≠ 0)]
  linarith

theorem right_cayley {x : Sample d} {w : Fin d → E d} (h : Pair (V x) w)
    {u : E d} {β : ℝ} (hb : 1 < β) (he : sweep x w u = β • u) :
    lin (matA x) u = ratio β • u := by
  let v := lin (matA x) u - ratio β • u
  have h1 := cayley h u
  rw [map_sub,he] at h1
  have h2 : sweep x w v = -v := by
    unfold v
    rw [map_sub,map_smul,he,smul_smul,show sweep x w (lin (matA x) u) =
      β • u - (u + lin (matA x) u) by rw [← h1]; abel,
      show ratio β * β = β - 1 - ratio β by
        unfold ratio; field_simp [show β+1 ≠ 0 by linarith]; ring,sub_smul,sub_smul,one_smul]
    abel
  have h3 := sweep_self x w v
  rw [h2,inner_neg_left,real_inner_self_eq_norm_sq] at h3
  apply sub_eq_zero.mp
  exact norm_eq_zero.mp (show ‖v‖ = 0 by nlinarith [sq_nonneg ‖ana w v‖])


def Plane (A : Op d) (a b : ℝ) (u v : E d) : Prop :=
  A u = a • u - b • v ∧ A v = b • u + a • v

theorem combined_self (a b : ℝ) (u v : E d) :
    ⟪a • u - b • v,u⟫ + ⟪b • u + a • v,v⟫ = a * (‖u‖^2 + ‖v‖^2) := by
  rw [inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_comm u v]
  ring

theorem combined_norm (a b : ℝ) (u v : E d) :
    ‖a • u - b • v‖^2 + ‖b • u + a • v‖^2 = (a^2+b^2) * (‖u‖^2 + ‖v‖^2) := by
  rw [norm_sub_sq_real,norm_add_sq_real]
  simp only [real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem residual {A : Op d} {a b : ℝ} {u v : E d} (h : Plane A a b u v) :
    ‖u-A u‖^2 + ‖v-A v‖^2 = ((1-a)^2 + b^2) * (‖u‖^2 + ‖v‖^2) := by
  rw [h.1,h.2,show u - (a • u - b • v) = (1-a) • u - (-b) • v by
    rw [sub_smul,one_smul,neg_smul];abel,
    show v - (b • u + a • v) = (-b) • u + (1-a) • v by
      rw [sub_smul,one_smul,neg_smul];abel,combined_norm,neg_sq]


theorem diss {x : Sample d} {w : Fin d → E d} (h : Pair (V x) w) (u : E d) :
    ‖ana w (u - lin (matA x) u)‖^2 = ‖u‖^2 - ‖lin (matA x) u‖^2 := by
  rw [← sweep_self x,cayley h,inner_sub_right,inner_add_left,inner_add_left,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm u (lin (matA x) u)]
  ring

theorem plane_diss {x : Sample d} {w : Fin d → E d} (h : Pair (V x) w)
    {a b : ℝ} {u v : E d} (hp : Plane (lin (matA x)) a b u v) :
    ‖ana w (u - lin (matA x) u)‖^2 + ‖ana w (v - lin (matA x) v)‖^2 =
      (1-(a^2+b^2))*(‖u‖^2+‖v‖^2) := by
  rw [diss h,diss h,hp.1,hp.2]
  linarith only [combined_norm a b u v]

theorem skew_cross (x : Sample d) (w : Fin d → E d) (p q : E d) :
    2*⟪skew x w p,q⟫ = ⟪sweep x w p,q⟫ - ⟪sweep x w q,p⟫ := by
  simp only [sweep,LinearMap.add_apply,inner_add_left]
  rw [skew_anti x w q p,← cov_sym, real_inner_comm (cov w q) p,real_inner_comm (skew x w p) q]
  ring

theorem plane_cross {x : Sample d} {w : Fin d → E d} (h : Pair (V x) w)
    {a b : ℝ} {u v : E d} (hp : Plane (lin (matA x)) a b u v) :
    ⟪skew x w (u-lin (matA x) u),v-lin (matA x) v⟫ = -b*(‖u‖^2 + ‖v‖^2) := by
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [skew_cross,cayley h,cayley h]
  simp only [inner_sub_right,inner_add_left]
  rw [real_inner_comm (lin (matA x) v) (lin (matA x) u),real_inner_comm u v,
    real_inner_comm (lin (matA x) v) u, real_inner_comm (lin (matA x) u) v,hp.1,hp.2]
  simp only [inner_sub_left, inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  rw [real_inner_comm u v]
  ring

theorem plane_pos {x : Sample d} {w : Fin d → E d} (h : Pair (V x) w)
    (u v : E d) (hn : 0 < ‖u‖^2 + ‖v‖^2) :
    0 < ‖u - lin (matA x) u‖^2 + ‖v - lin (matA x) v‖^2 := by
  have h1 (y : E d) (hy : ‖y - lin (matA x) y‖ = 0) : y = 0 := by
    have h2 := cayley h y
    rw [← sub_eq_zero.mp (norm_eq_zero.mp hy),sub_self,map_zero] at h2
    exact (by simpa [← two_smul ℝ] using h2.symm)
  by_contra! hz
  rw [h1 u (by nlinarith [sq_nonneg ‖v - lin (matA x) v‖]),
    h1 v (by nlinarith [sq_nonneg ‖u - lin (matA x) u‖])] at hn
  simp at hn


theorem numeric_gap {D H Z S M K B G β r : ℝ}
    (hd : 0 < D) (hz : 0 < Z) (hh : 0 ≤ H) (hB : 0 ≤ B)
    (hH : H = (1-r)*Z) (he : (H+D)^2 + 4*S^2 = 4*Z*D)
    (hlo : D ≤ G*H) (hhi : H ≤ M*D)
    (hs : 2*|S| ≤ K*H) (ht : 2*|S| ≤ B*D)
    (hgap : M + 2 + G + K*B < β) (hb : 1 < β) :
    r < (ratio β)^2 := by
  have hp : 0 < H := lt_of_le_of_ne hh (fun h => by rw [← h,mul_zero] at hlo;linarith)
  have h1 : 4*Z < β*H := by
    apply lt_of_mul_lt_mul_right _ hd.le
    have h2 := mul_le_mul hs ht (by positivity) (le_trans (by positivity) hs)
    have h3 : 4*S^2 ≤ K*B*H*D := by
      rw [← sq_abs]
      nlinarith only [h2]
    linarith only [he,h3,mul_le_mul_of_nonneg_right hlo hd.le,
      mul_le_mul_of_nonneg_right hhi hp.le,
      mul_lt_mul_of_pos_right hgap (mul_pos hp hd)]
  have h4 : 4 < β*(1-r) := by
    apply lt_of_mul_lt_mul_right _ hz.le
    rw [mul_assoc β,← hH]
    exact h1
  have h5 : 0 < β := by linarith
  have h6 : r < 1 := by nlinarith
  unfold ratio
  rw [div_pow,lt_div_iff₀ (by positivity)]
  nlinarith only [mul_lt_mul_of_pos_left h4 h5, mul_pos (show 0 < 2*β+1 by linarith)
    (show 0 < 1-r by linarith)]


theorem plane_gap {x : Sample d} {w : Fin d → E d} (h : Pair (V x) w)
    {z : E d} {G M K B β : ℝ} (hk : 0 ≤ K) (hb : 0 ≤ B)
    (hK : size4 x ≤ K^4) (hB : ∀ y, ‖skew x w y‖ ≤ B*‖y‖)
    (hG : ∀ y, ‖y‖^2 ≤ G*‖ana w y‖^2)
    (hM : ∀ y, ⟪z,y⟫ = 0 → ‖ana w y‖^2 ≤ M*‖y‖^2)
    (hgap : M + 2 + G + K*B < β) (hβ : 1 < β)
    {a b : ℝ} {u v : E d} (hp : Plane (lin (matA x)) a b u v)
    (hn : 0 < ‖u‖^2 + ‖v‖^2) (hu : ⟪z,u-lin (matA x) u⟫ = 0)
    (hv : ⟪z,v-lin (matA x) v⟫ = 0) :
    a^2+b^2 < (ratio β)^2 := by
  let p := u-lin (matA x) u
  let q := v-lin (matA x) v
  have hs : 2*|⟪skew x w p,q⟫| ≤ K*(‖ana w p‖^2+‖ana w q‖^2) := by
    rw [skew_form]
    nlinarith only [block_bd hk hK (ana w p) (ana w q),
      mul_nonneg hk (sq_nonneg (‖ana w p‖-‖ana w q‖))]
  have ht : 2*|⟪skew x w p,q⟫| ≤ B*(‖p‖^2+‖q‖^2) := by
    nlinarith only [(abs_real_inner_le_norm (skew x w p) q).trans
      (mul_le_mul_of_nonneg_right (hB p) (norm_nonneg q)),mul_nonneg hb (sq_nonneg (‖p‖-‖q‖))]
  apply numeric_gap (plane_pos h u v hn) hn (by positivity) hb (plane_diss h hp)
    _ _ _ hs ht hgap hβ
  · unfold p q
    rw [plane_diss h hp,residual hp,plane_cross h hp]; ring
  · rw [mul_add]; exact add_le_add (hG _) (hG _)
  · rw [mul_add]; exact add_le_add (hM _ hu) (hM _ hv)


open scoped Matrix.Norms.Operator
abbrev CMat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

theorem decay (A : CMat d) (ha : ∀ z ∈ spectrum ℂ A, ‖z‖ < 1) :
    Tendsto (fun n : ℕ => A^n) atTop (𝓝 0) := by
  obtain ⟨z,hz,h⟩ := spectrum.exists_nnnorm_eq_spectralRadius A
  obtain ⟨r,hr,hr'⟩ := exists_between (ha z hz)
  have hp := (norm_nonneg z).trans_lt hr
  have ht := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A
  rw [← h,← ENNReal.ofReal_coe_nnreal,coe_nnnorm] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    _ (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hr')
  filter_upwards [ht.eventually (gt_mem_nhds (ENNReal.ofReal_lt_ofReal_iff hp |>.mpr hr)),
    eventually_gt_atTop 0] with n hn hn0
  have hu := (ENNReal.ofReal_lt_ofReal_iff hp).mp hn
  have hv := pow_le_pow_left₀ (by positivity) hu.le n
  rw [← Real.rpow_mul_natCast (by positivity), one_div, inv_mul_cancel₀
    (show (n:ℝ) ≠ 0 by positivity),Real.rpow_one] at hv
  exact hv

def liftM (A : Mat d) : CMat d := A.map Complex.ofRealHom

theorem plane_spec (A : Mat d) (z : ℂ) (hz : z ∈ spectrum ℂ (liftM A)) :
    ∃ u v, 0 < ‖u‖^2 + ‖v‖^2 ∧ Plane (lin A) z.re z.im u v := by
  rw [← Matrix.spectrum_toLin',← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨t,ht⟩ := hz.exists_hasEigenvector
  let u : E d := WithLp.toLp 2 fun i => (t i).re
  let v : E d := WithLp.toLp 2 fun i => (t i).im
  have he (i : Fin d) : (∑ j, (A i j : ℂ) * t j) = z*t i :=
    congrFun ht.apply_eq_smul i
  refine ⟨u,v,?_,?_,?_⟩
  · by_contra! h
    have hu : u = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v‖])
    have hv : v = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖u‖])
    apply ht.2
    funext i
    exact Complex.ext (congrArg (fun y : E d => y i) hu) (congrArg (fun y : E d => y i) hv)
  · ext i
    simpa [lin_apply,u,v,Complex.re_sum,Complex.mul_re] using congrArg Complex.re (he i)
  · ext i
    simpa [lin_apply,u,v,Complex.im_sum,Complex.mul_im,add_comm] using congrArg Complex.im (he i)

theorem plane_decay (A : Mat d) (h : ∀ a b u v, 0 < ‖u‖^2+‖v‖^2 →
    Plane (lin A) a b u v → a^2+b^2 < 1) (i j : Fin d) :
    Tendsto (fun n : ℕ => (A^n) i j) atTop (𝓝 0) := by
  have hd : Tendsto (fun n : ℕ => (liftM A)^n) atTop (𝓝 0) := by
    apply decay
    intro z hz
    obtain ⟨u,v,huv,hp⟩ := plane_spec A z hz
    nlinarith [h _ _ _ _ huv hp,Complex.sq_norm_sub_sq_re z]
  have hc : Continuous (fun B : CMat d => (B i j).re) := by fun_prop
  have ht := (hc.tendsto 0).comp hd
  simpa [Function.comp_def,liftM,← Matrix.map_pow] using ht


def rankP (u z : E d) : Mat d :=
  Matrix.of fun i j => (⟪z,u⟫)⁻¹ * z j * u i

theorem rank_lin (u z y : E d) :
    lin (rankP u z) y = (⟪z,u⟫⁻¹ * ⟪z,y⟫) • u := by
  ext i
  simp [lin_apply,rankP,dot z y,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem rank_trace {u z : E d} (h : 0 < ⟪z,u⟫) : Matrix.trace (rankP u z) = 1 := by
  simp only [Matrix.trace,Matrix.diag_apply,rankP,Matrix.of_apply,mul_assoc,← Finset.mul_sum]
  rw [← dot,inv_mul_cancel₀ h.ne']

theorem lin_ext (A B : Mat d) (h : ∀ y, lin A y = lin B y) : A = B := by
  ext i j
  have he := congrArg (fun y : E d => y i) (h (unit j))
  simpa [lin_apply,unit,EuclideanSpace.single_apply] using he

def deflate (A : Mat d) (u z : E d) (r : ℝ) := r⁻¹ • A - rankP u z

theorem deflate_lin (A : Mat d) (u z : E d) (r : ℝ) (y : E d) :
    lin (deflate A u z r) y = r⁻¹ • (lin A y) - lin (rankP u z) y := by
  ext i
  simp [deflate,lin_apply, sub_mul, mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]


theorem deflate_left {A : Mat d} {u z : E d} {r : ℝ} (h : 0 < ⟪z,u⟫) (hr : 0 < r)
    (hl : ∀ y, ⟪z,lin A y⟫ = r*⟪z,y⟫) (y : E d) : ⟪z,lin (deflate A u z r) y⟫ = 0 := by
  rw [deflate_lin,rank_lin,inner_sub_right,real_inner_smul_right,real_inner_smul_right,hl]
  field_simp
  <;> ring

theorem deflate_pow {A : Mat d} {u z : E d} {r : ℝ} (h : 0 < ⟪z,u⟫) (hr : 0 < r)
    (hl : ∀ y, ⟪z,lin A y⟫ = r*⟪z,y⟫) (hu : lin A u = r • u)
    (n : ℕ) (hn : 0 < n) : (deflate A u z r)^n = (r⁻¹ • A)^n - rankP u z := by
  let R := rankP u z
  let B := r⁻¹ • A
  let C := deflate A u z r
  have h1 : R*C = 0 := by
    apply lin_ext
    intro y
    rw [lin_mul, rank_lin,deflate_left h hr hl]
    simp [lin_apply,show lin (0 : Mat d) y = 0 by ext; simp [lin_apply]]
  have h2 : B*R = R := by
    apply lin_ext
    intro y
    rw [lin_mul,rank_lin,map_smul]
    have he : lin B u = u := by
      have he' : lin B u = r⁻¹ • lin A u := by
        ext i; simp [B,lin_apply,mul_assoc,Finset.mul_sum]
      rw [he',hu,inv_smul_smul₀ hr.ne']
    rw [he]
  change C^n = B^n - R
  induction n,hn using Nat.le_induction with
  | base => simp [C,B,R,deflate]
  | succ n hn ih =>
    have ht : R*C^n = 0 := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [pow_succ',← mul_assoc,h1,zero_mul]
    rw [pow_succ',show C = B-R from rfl,sub_mul]
    change B*C^n - R*C^n = _
    rw [ht,sub_zero,ih,mul_sub,h2,pow_succ']


theorem deflate_plane {A : Mat d} {p z : E d} {r : ℝ} (h : 0 < ⟪z,p⟫) (hr : 0 < r)
    (hl : ∀ y, ⟪z,lin A y⟫ = r*⟪z,y⟫) {a b : ℝ} {u v : E d}
    (hp : Plane (lin (deflate A p z r)) a b u v) (hab : 0 < a^2+b^2) :
    Plane (lin A) (r*a) (r*b) u v ∧ ⟪z,u-lin A u⟫ = 0 ∧ ⟪z,v-lin A v⟫ = 0 := by
  have hu := deflate_left h hr hl u
  have hv := deflate_left h hr hl v
  rw [hp.1,inner_sub_right,real_inner_smul_right,real_inner_smul_right] at hu
  rw [hp.2,inner_add_right,real_inner_smul_right,real_inner_smul_right] at hv
  have heu : ⟪z,u⟫ = 0 := by
    apply (mul_eq_zero.mp (show (a^2+b^2)*⟪z,u⟫ = 0 by
      linear_combination a*hu + b*hv)).resolve_left hab.ne'
  have hev : ⟪z,v⟫ = 0 := by
    apply (mul_eq_zero.mp (show (a^2+b^2)*⟪z,v⟫ = 0 by
      linear_combination a*hv - b*hu)).resolve_left hab.ne'
  refine ⟨⟨?_,?_⟩,by rw [inner_sub_right,hl,heu];ring,by rw [inner_sub_right,hl,hev];ring⟩
  · have he := hp.1
    rw [deflate_lin,rank_lin,heu,mul_zero,zero_smul,sub_zero] at he
    rw [mul_smul,mul_smul,← smul_sub,← he,smul_inv_smul₀ hr.ne']
  · have he := hp.2
    rw [deflate_lin,rank_lin,hev,mul_zero,zero_smul,sub_zero] at he
    rw [mul_smul,mul_smul,← smul_add,← he,smul_inv_smul₀ hr.ne']

theorem rank_limit {A : Mat d} {p z : E d} {r : ℝ} (h : 0 < ⟪z,p⟫) (hr : 0 < r)
    (hl : ∀ y, ⟪z,lin A y⟫ = r*⟪z,y⟫) (hu : lin A p = r • p)
    (hg : ∀ a b u v, 0 < ‖u‖^2+‖v‖^2 → Plane (lin A) a b u v →
      ⟪z,u-lin A u⟫ = 0 → ⟪z,v-lin A v⟫ = 0 → a^2+b^2 < r^2)
    (i j : Fin d) : Tendsto (fun n : ℕ => ((r⁻¹ • A)^n) i j) atTop (𝓝 (rankP p z i j)) := by
  have ht : Tendsto (fun n : ℕ => (deflate A p z r ^n) i j) atTop (𝓝 0) := by
    apply plane_decay
    intro a b u v hn hp
    by_cases hab : 0 < a^2+b^2
    · obtain ⟨he,hu,hv⟩ := deflate_plane h hr hl hp hab
      apply lt_of_mul_lt_mul_left _ (sq_nonneg r)
      nlinarith only [hg _ _ _ _ hn he hu hv]
    · linarith
  have ht' := ht.add_const (rankP p z i j)
  rw [zero_add] at ht'
  apply ht'.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [deflate_pow h hr hl hu n hn]


def frob (A : Mat d) := ∑ i, ∑ j, A i j ^ 2

theorem trace_good {A R : Mat d} {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (ht : ∀ i j, Tendsto (fun n : ℕ => ((r⁻¹ • A)^n) i j) atTop (𝓝 (R i j)))
    (hR : Matrix.trace R = 1) :
    ∀ᶠ n : ℕ in atTop, frob (A^n) ≤ Matrix.trace (A^n) := by
  have ht1 : Tendsto (fun n : ℕ => Matrix.trace ((r⁻¹ • A)^n)) atTop (𝓝 (Matrix.trace R)) :=
    tendsto_finsetSum _ fun i _ => ht i i
  have ht2 : Tendsto (fun n : ℕ => frob ((r⁻¹ • A)^n)) atTop (𝓝 (frob R)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (ht i j).pow 2
  have ht3 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').mul ht2
  rw [zero_mul] at ht3
  filter_upwards [ht3.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),ht1.eventually (lt_mem_nhds (show (1:ℝ)/2 < Matrix.trace R by rw [hR];norm_num))] with n hn1 hn2
  have hn := (lt_trans hn1 hn2).le
  change r^n * frob ((r⁻¹ • A)^n) ≤ Matrix.trace ((r⁻¹ • A)^n) at hn
  have he : A^n = r^n • ((r⁻¹ • A)^n) := by
    rw [smul_pow,inv_pow,smul_inv_smul₀ (by positivity : r^n ≠ 0)]
  have hf (s : ℝ) (B : Mat d) : frob (s • B) = s^2 * frob B := by
    simp [frob,mul_pow,Finset.mul_sum]
  rw [he,hf,Matrix.trace_smul,smul_eq_mul,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left hn (by positivity)


def Bad (d : ℕ) := {x : Sample d |
  ¬ ∀ᶠ n : ℕ in atTop, frob (matA x ^ n) ≤ Matrix.trace (matA x ^ n)}

theorem deterministic {x : Sample d} {w : Fin d → E d} {q : E d} {L c : ℝ}
    (h : Pair (V x) w) (hp : Peak w q L c) (hc : 0 < c) (hc' : c ≤ 1/2)
    {K B D : ℝ} (hk : 0 ≤ K) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hK : size4 x ≤ K^4) (hB : ∀ y, ‖skew x w y‖ ≤ B*‖y‖)
    (hD : Coherent x D) (hs : B ≤ c^2*L/200)
    (hg : 2+(1+D*d)+K*B < c/4*L) :
    x ∉ Bad d := by
  obtain ⟨u,z,β,hz,hzu,hβ,hu,hl⟩ := both_eigen hp hc hc' (x := x) (fun y =>
    (hB y).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _)))
  have hl' := hp.pos
  have hg' : (1-c/2)*L + 2 + (1+D*d) + K*B < β := by linarith
  have hb' : 1 < β := by
    linarith [mul_nonneg (show 0 ≤ 1-c/2 by linarith) hl'.le,mul_nonneg hk hb,
      mul_nonneg hd (Nat.cast_nonneg (α := ℝ) d)]
  have hr : 0 < ratio β := div_pos (by linarith) (by linarith)
  have hr' : ratio β < 1 := (div_lt_one (by linarith : 0 < β+1)).mpr (by linarith)
  have ht := rank_limit hzu hr (left_cayley h hb' hl) (right_cayley h hb' hu)
    (fun _ _ _ _ hn he h1 h2 => plane_gap h hk hb hK hB (coh_low hd hD h)
      (left_gap hp hc hc' hz) hg' hb' he hn h1 h2)
  exact fun hn => hn (trace_good hr hr' ht (rank_trace hzu))

structure Scale (d : ℕ) (t c : ℝ) : Prop where
  cp : 0 < c
  cs : c ≤ 1/2
  big : 3 ≤ t
  fit : (d : ℝ) = t^36
  huge : 200 ≤ c^2*t

theorem scale_gap {t L c : ℝ} (hs : Scale d t c) (hl : 0 < L) (hm : c*d ≤ 2*L) :
    L/t^11 ≤ c^2*L/200 ∧ 2 + (1+(t^12)⁻¹*d)+t^10*(L/t^11) < c/4*L := by
  obtain ⟨hp,hc,ht,hfit,hu⟩ := hs
  have h1 : 1 ≤ t := by linarith
  have h0 : 0 < t := by linarith
  have hu' : 200 ≤ c^2 * t^11 := hu.trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ h1 (by decide)) (sq_nonneg _))
  have hu'' : 200 ≤ c^2 * t^12 := hu.trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ h1 (by decide)) (sq_nonneg _))
  have hg : 10 ≤ c*t := by nlinarith [mul_le_mul_of_nonneg_right (show c^2 ≤ c by nlinarith) h0.le]
  constructor
  · rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hu' hl.le]
  have h2 : t^10*(L/t^11) ≤ c/10*L := by
    rw [show t^10*(L/t^11) = L/t by field_simp,div_le_iff₀ h0]
    nlinarith only [mul_le_mul_of_nonneg_right hg hl.le]
  have h3 : (t^12)⁻¹*d ≤ c/20*L := by
    rw [inv_mul_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [hm,mul_le_mul_of_nonneg_right hu'' hl.le,hl]
  have h4 : 3 ≤ (t^12)⁻¹*d := by
    rw [hfit,show (t^12)⁻¹*t^36 = t^24 by field_simp]
    exact ht.trans (le_self_pow₀ h1 (by decide))
  linarith [mul_pos hp hl]


theorem scaled_good {x : Sample d} {w : Fin d → E d} {q : E d} {L c t : ℝ}
    (hs : Scale d t c) (h : Pair (V x) w) (hp : Peak w q L c)
    (hD : Coherent x (t^12)⁻¹) (σ : Perm d)
    (hK : size4 (reord x σ) ≤ t^40) (he : energy x w σ ≤ (L/t^11)^2) :
    reord x σ ∉ Bad d := by
  have ht : 0 < t := lt_of_lt_of_le (by norm_num) hs.big
  have hl := hp.pos
  have hm := (mul_le_mul_of_nonneg_left (dim_mass x h) hs.cp.le).trans hp.small
  obtain ⟨h1,h2⟩ := scale_gap hs hl hm
  apply deterministic (pair_reord h σ) (peak_reord hp σ) hs.cp hs.cs (K := t^10)
      (B := L/t^11) (by positivity) (by positivity) (by positivity) _
      (skew_le x w σ (by positivity) he) (coh_reord hD σ) h1 h2
  rw [← pow_mul]
  exact hK

theorem scaled_energy {x : Sample d} {w : Fin d → E d} {q : E d} {L c t : ℝ}
    (hs : Scale d t c) (h : Pair (V x) w) (hp : Peak w q L c)
    (hD : Coherent x (t^12)⁻¹) :
    av (energy x w) / (L/t^11)^2 ≤ 20/(c^2*t^2) := by
  have ht : 0 < t := lt_of_lt_of_le (by norm_num) hs.big
  have hc := hs.cp
  have hl := hp.pos
  have hm := dim_mass x h
  have hn : 0 ≤ mass w := by unfold mass; positivity
  have hm' : t^24 ≤ mass w := by
    rw [hs.fit] at hm
    exact (pow_le_pow_right₀ (show 1 ≤ t by linarith [hs.big]) (by decide : 24 ≤ 36)).trans hm
  have h1 : 4*mass w + ((t^12)⁻¹)^2 * mass w^2 ≤ 5 * mass w^2 / t^24 := by
    rw [inv_pow,← pow_mul,show 12*2 = 24 by decide,← div_eq_inv_mul]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hm' hn]
  have h2 := pow_le_pow_left₀ (mul_nonneg hc.le hn) hp.small 2
  apply (div_le_div_of_nonneg_right ((energy_bound h hD).trans h1) (by positivity :
    0 ≤ (L/t^11)^2)).trans
  field_simp
  nlinarith only [h2]


def fee (t : ℝ) (x : Sample d) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else (t^12 * gram x i j)^14

theorem fee_cont (t : ℝ) : Continuous (fee (d := d) t) := by
  unfold fee gram
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  split <;> fun_prop

theorem fee_nonneg (t : ℝ) (x : Sample d) : 0 ≤ fee t x := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split <;> positivity

theorem fee_coh {x : Sample d} {t : ℝ} (ht : 0 < t) (h : fee t x < 1) :
    Coherent x (t^12)⁻¹ := by
  intro i j hij
  by_contra! hn
  have h1 : 1 < |t^12 * gram x i j| := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < t^12),← inv_lt_iff_one_lt_mul₀' (by positivity)]
    exact hn
  have h2 : 1 ≤ (t^12 * gram x i j)^14 := by
    have ht := one_le_pow₀ (n := 14) h1.le
    rwa [show 14 = 2*7 by decide,pow_mul,sq_abs,← pow_mul] at ht
  apply h.not_ge
  unfold fee
  refine le_trans ?_ (Finset.single_le_sum ?_ (Finset.mem_univ i))
  · refine le_trans ?_ (Finset.single_le_sum ?_ (Finset.mem_univ j))
    · simpa [hij]
    · intro k _; split <;> positivity
  · intro k _
    apply Finset.sum_nonneg
    intro l _
    split <;> positivity

theorem fee_bd {t c C : ℝ} (hs : Scale d t c) (h : (d:ℝ)^7*mom d 7 ≤ C) :
    ∫ x, fee t x ∂law d ≤ C/t^12 := by
  have ht : 0 < t := lt_of_lt_of_le (by norm_num) hs.big
  have hm : 0 ≤ mom d 7 := integral_nonneg fun x => by rw [pow_mul]; positivity
  have h1 (i j : Fin d) : (∫ x, (if i = j then 0 else (t^12*gram x i j)^14) ∂law d) ≤
      (t^12)^14*mom d 7 := by
    by_cases a : i = j
    · simp [a]; positivity
    simp only [if_neg a,mul_pow,integral_const_mul]
    exact le_of_eq (congrArg ((t^12)^14 * ·) (gram_moment i j a 7))
  have hi (i j : Fin d) :
      Integrable (fun x => if i = j then 0 else (t^12*gram x i j)^14) (law d) := by
    apply law_int
    unfold gram
    split <;> fun_prop
  unfold fee
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j)]
  apply le_trans (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h1 i j)))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [le_div_iff₀ (by positivity),hs.fit]
  rw [hs.fit] at h
  exact le_trans (le_of_eq (by ring)) h


theorem size4_cont : Continuous (size4 (d := d)) := by
  unfold size4 block gram; fun_prop

theorem size4_nn (x : Sample d) : 0 ≤ size4 x := by unfold size4; positivity

theorem reord_pres (σ : Perm d) :
    MeasurePreserving (fun x : Sample d => reord x σ) (law d) (law d) := by
  have h := measurePreserving_piCongrLeft (α := fun _ : Fin d => U d) (fun _ => μ d) σ
  have he : (fun x : Sample d => reord x σ) =
      MeasurableEquiv.piCongrLeft (fun _ : Fin d => U d) σ := by
    funext x i
    simp [reord,MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft,
      Equiv.piCongrLeft',eq_rec_constant]
  rw [he]
  exact h

def meanOrd (f : Sample d → ℝ) (x : Sample d) := av fun σ => f (reord x σ)

theorem ord_int {f : Sample d → ℝ} (hi : Integrable f (law d)) :
    Integrable (meanOrd f) (law d) ∧ (∫ x, meanOrd f x ∂law d) = ∫ x, f x ∂law d := by
  have hp (σ : Perm d) : Integrable (fun x => f (reord x σ)) (law d) :=
    (reord_pres σ).integrable_comp_of_integrable hi
  have he (σ : Perm d) : (∫ x, f (reord x σ) ∂law d) = ∫ x, f x ∂law d := by
    rw [← integral_map (reord_pres σ).measurable.aemeasurable]
    · rw [(reord_pres σ).map_eq]
    · rw [(reord_pres σ).map_eq]; exact hi.aestronglyMeasurable
  unfold meanOrd av
  constructor
  · exact (integrable_finsetSum _ (fun σ _ => hp σ)).const_mul _
  · rw [integral_const_mul,integral_finsetSum _ (fun σ _ => hp σ)]
    simp_rw [he]
    exact av_const _

def runPmat (l : List (Fin d)) (x : Sample d) := (l.map (fun i => proj (x i))).reverse.prod

theorem cont_mat : Continuous (matA (d := d)) := by
  have h (l : List (Fin d)) : Continuous (fun x : Sample d => runPmat l x) := by
    induction l with
    | nil => simp [runPmat];fun_prop
    | cons i l ih =>
      simp only [runPmat,List.map_cons,List.reverse_cons,List.prod_append,List.prod_singleton] at *
      apply Continuous.mul ih
      apply continuous_matrix
      intro r s
      simp only [proj,Matrix.sub_apply,Matrix.vecMulVec_apply]
      fun_prop
  simpa [runPmat,List.map_ofFn,Function.comp_def] using! h (List.ofFn id)

def failure (d n : ℕ) := {x : Sample d | Matrix.trace (matA x^n) < frob (matA x^n)}

theorem failure_meas (n : ℕ) : MeasurableSet (failure d n) := by
  have ht : Continuous (fun x : Sample d => matA x ^ n) := cont_mat.pow n
  have he (i j : Fin d) : Continuous (fun x : Sample d => (matA x ^ n) i j) := by fun_prop
  unfold failure frob Matrix.trace
  simp only [Matrix.diag_apply]
  apply measurableSet_lt <;> apply Continuous.measurable <;> fun_prop

def tailBad (d k : ℕ) := ⋃ n ≥ k, failure d n

theorem tail_meas (k : ℕ) : MeasurableSet (tailBad d k) :=
  MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => failure_meas n

theorem bad_eq : Bad d = ⋂ k, tailBad d k := by
  ext x
  simp [Bad,tailBad,failure,eventually_atTop]

theorem bad_meas : MeasurableSet (Bad d) := by
  rw [bad_eq]; exact MeasurableSet.iInter tail_meas


def excess (t : ℝ) (x : Sample d) := flag (Bad d) x - size4 x / t^40
def risk (t : ℝ) (x : Sample d) := meanOrd (excess t) x - fee t x

theorem excess_int (t : ℝ) : Integrable (excess (d := d) t) (law d) :=
  (flag_int bad_meas).sub ((law_int _ size4_cont).div_const _)

theorem risk_int (t : ℝ) : Integrable (risk (d := d) t) (law d) :=
  (ord_int (excess_int t)).1.sub (law_int _ (fee_cont t))

theorem risk_one (t : ℝ) (x : Sample d) : risk t x ≤ 1 - fee t x := by
  unfold risk meanOrd
  refine sub_le_sub ?_ le_rfl
  apply le_trans _ (av_const (d := d) 1).le
  apply av_mono
  intro σ
  exact (sub_le_self _ (div_nonneg (size4_nn _) (by positivity))).trans (flag_bounds _ _).2

theorem risk_peak {x : Sample d} {w : Fin d → E d} {q : E d} {L c t : ℝ}
    (hs : Scale d t c) (h : Pair (V x) w) (hp : Peak w q L c) :
    risk t x ≤ 20/(c^2*t^2) := by
  have ht : 0 < t := lt_of_lt_of_le (by norm_num) hs.big
  have hl := hp.pos
  by_cases hf : 1 ≤ fee t x
  · exact (risk_one _ _).trans ((sub_nonpos.mpr hf).trans (by positivity))
  have hD := fee_coh ht (lt_of_not_ge hf)
  refine le_trans (sub_le_self _ (fee_nonneg _ _)) (le_trans ?_ (scaled_energy hs h hp hD))
  have eq : av (energy x w) / (L/t^11)^2 =
      av (fun σ => energy x w σ / (L/t^11)^2) := by
    simp only [div_eq_mul_inv,av_mul]
  rw [eq]
  apply av_mono
  intro σ
  have he : 0 ≤ energy x w σ := by unfold energy; positivity
  have hk := size4_nn (reord x σ)
  unfold excess
  by_cases hK : size4 (reord x σ) ≤ t^40
  · by_cases he' : energy x w σ ≤ (L/t^11)^2
    · rw [flag,Set.indicator_of_notMem (scaled_good hs h hp hD σ hK he')]
      exact (sub_nonpos.mpr (by positivity)).trans (by positivity)
    · apply le_trans ((sub_le_self _ (by positivity)).trans (flag_bounds _ _).2)
      rw [le_div_iff₀ (by positivity),one_mul]
      exact le_of_not_ge he'
  · have hh : 1 ≤ size4 (reord x σ)/t^40 := by
      rw [le_div_iff₀ (by positivity),one_mul]
      exact le_of_not_ge hK
    exact (sub_nonpos.mpr ((flag_bounds _ _).2.trans hh)).trans (by positivity)


theorem limsup_bound : limsup (fun n => failProb d n) atTop ≤ law d (Bad d) := by
  have hm : Antitone (tailBad d) := by
    intro k l h
    apply Set.iUnion_mono
    intro i
    exact Set.iUnion_mono' fun hi => ⟨h.trans hi,Set.Subset.rfl⟩
  have ht := tendsto_measure_iInter_atTop (μ := law d)
    (fun k => (tail_meas k).nullMeasurableSet) hm ⟨0,measure_ne_top _ _⟩
  rw [bad_eq,← ht.limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall fun n =>
    measure_mono (show failure d n ⊆ tailBad d n from
      Set.subset_iUnion_of_subset n (Set.subset_iUnion_of_subset le_rfl Set.Subset.rfl)))

theorem total_bd {t C : ℝ} {N : ℕ} (hn : 1 ≤ N) (hs : Scale d t (η N))
    (h : (d:ℝ)^7*mom d 7 ≤ C) :
    (law d).real (Bad d) ≤ 20 / (η N ^2 * t^2) + 3 * (N:ℝ)⁻¹ + 4/t^4 + C/t^12 := by
  have ht : 0 < t := lt_of_lt_of_le (by norm_num) hs.big
  have h1 := reduce_to_peak hn (b := 20/(η N ^2*t^2)) (by positivity) (risk t)
    (risk_int t) (fun x => (risk_one t x).trans (sub_le_self _ (fee_nonneg _ _)))
    (fun _ _ _ _ hw hp => risk_peak hs hw hp)
  unfold risk at h1
  rw [integral_sub (ord_int (excess_int t)).1 (law_int _ (fee_cont t)),
    (ord_int (excess_int t)).2] at h1
  unfold excess at h1
  rw [integral_sub (flag_int bad_meas) ((law_int _ size4_cont).div_const _),
    flag_eq bad_meas,integral_div] at h1
  have h2 : (∫ x, size4 x ∂law d) / t^40 ≤ 4/t^4 := by
    apply (div_le_div_of_nonneg_right size4_bd (by positivity : 0 ≤ t^40)).trans
    rw [hs.fit]
    field_simp; exact le_rfl
  linarith only [h1,h2,fee_bd hs h]


def root (d : ℕ) := (d:ℝ) ^ ((1:ℝ)/36)

theorem root_atTop : Tendsto root atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/36)).comp tendsto_natCast_atTop_atTop

theorem scale_eventually {N : ℕ} (hn : 1 ≤ N) :
    ∀ᶠ d : ℕ in atTop, Scale d (root d) (η N) := by
  obtain ⟨hp,hc⟩ := eta_bounds hn
  filter_upwards [root_atTop.eventually (eventually_ge_atTop 3),
    root_atTop.eventually (eventually_ge_atTop (200/(η N)^2))] with d hd hu
  refine ⟨hp,hc,hd,?_,(div_le_iff₀' (by positivity)).mp hu⟩
  unfold root
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

def error (N : ℕ) (C t : ℝ) := 20 / (η N ^2 * t^2) + 3 * (N:ℝ)⁻¹ + 4/t^4 + C/t^12

theorem error_limit {N : ℕ} (hn : 1 ≤ N) (C : ℝ) :
    Tendsto (fun d => ENNReal.ofReal (error N C (root d))) atTop
      (𝓝 (ENNReal.ofReal (3*(N:ℝ)⁻¹))) := by
  have hp := (eta_bounds hn).1
  have h (k : ℕ) (hk : k ≠ 0) : Tendsto (fun d => root d ^ k) atTop atTop :=
    (tendsto_pow_atTop hk).comp root_atTop
  have h1 : Tendsto (fun d => 20 / (η N^2 * root d^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((h 2 (by decide)).const_mul_atTop (by positivity))
  have h2 : Tendsto (fun d => 4 / root d^4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (h 4 (by decide))
  have h3 : Tendsto (fun d => C / root d^12) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (h 12 (by decide))
  apply ENNReal.tendsto_ofReal
  simpa [error] using (((h1.add_const (3*(N:ℝ)⁻¹)).add h2).add h3)

theorem vanish :
    Tendsto (fun d : ℕ => limsup (fun s : ℕ => failProb d s) atTop) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := moment_bd 6
  apply tendsto_order.mpr
  refine ⟨fun a ha => (not_lt_of_ge bot_le ha).elim, fun b hb => ?_⟩
  have h0 : Tendsto (fun N : ℕ => ENNReal.ofReal (3*(N:ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul 3)
  obtain ⟨N,hN,hb'⟩ := ((eventually_ge_atTop 1).and (h0.eventually (gt_mem_nhds hb))).exists
  filter_upwards [scale_eventually hN, (error_limit hN C).eventually (gt_mem_nhds hb'),
    eventually_gt_atTop 0] with d hs he hd
  haveI : NeZero d := ⟨hd.ne'⟩
  apply lt_of_le_of_lt limsup_bound
  apply lt_of_le_of_lt _ he
  rw [← ofReal_measureReal (μ := law d) (s := Bad d)]
  exact ENNReal.ofReal_le_ofReal (total_bd hN hs (h d))

end Sweep
end

theorem OMA.solution : type_of% @OMA.S_mo_485413_large_power.main := by
  exact Sweep.vanish

