import OMAReductions.R_arxiv_2512_17524_R1
import Mathlib

/-!
# A continuous measurable version at fixed energy

The problem and the choice of normalization are from Gass and Peccati,
https://arxiv.org/abs/2512.17524, and Notarnicola, Peccati and Vidotto,
https://arxiv.org/abs/2208.07580.  The statement here is the fixed-energy
hypothesis only. In particular we make no assertion about tightness as
the energy varies.
-/

namespace WaveVersion

open OMA.S_arxiv_2512_17524 MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology ENNReal NNReal Classical
noncomputable section


abbrev FieldPath := C(Plane, ℝ)

local instance : MeasurableSpace FieldPath := borel _
local instance : BorelSpace FieldPath := ⟨rfl⟩

def zeroSet (K : Set Plane) (u : FieldPath) : Set Plane := K ∩ {x | u x = 0}

/-- A scale-restricted open-cover content. -/
def content (r : ℝ≥0∞) (S : Set Plane) :=
  ⨅ (U : ℕ → Set Plane) (_ : S ⊆ ⋃ i, U i)
      (_ : ∀ i, IsOpen (U i) ∧ ediam (U i) ≤ r), ∑' i, ediam (U i)

theorem usc_content (r : ℝ≥0∞) {K : Set Plane} (hK : IsCompact K) :
    UpperSemicontinuous (fun u => content r (zeroSet K u)) := by
  intro u t ht
  obtain ⟨U,hU⟩ := iInf_lt_iff.mp ht
  obtain ⟨cov,hU⟩ := iInf_lt_iff.mp hU
  obtain ⟨op,cost⟩ := iInf_lt_iff.mp hU
  have k := hK.diff (isOpen_iUnion fun i => (op i).1)
  have nb := ContinuousMap.isOpen_setOfPred_mapsTo k
    (isClosed_singleton (X := ℝ) (x := 0)).isOpen_compl
  have here : MapsTo u (K \ ⋃ i, U i) ({0}ᶜ : Set ℝ) :=
    fun _ hx e => hx.2 (cov ⟨hx.1,e⟩)
  filter_upwards [nb.mem_nhds here] with v hv
  have hv' : zeroSet K v ⊆ ⋃ i, U i := by
    intro x hx
    by_contra no
    exact hv ⟨hx.1,no⟩ hx.2
  exact lt_of_le_of_lt (iInf_le_of_le U (iInf_le_of_le hv' (iInf_le _ op))) cost

lemma h1_def (S : Set Plane) :
    μH[1] S = ⨆ (r : ℝ≥0∞) (_ : 0 < r),
      ⨅ (U : ℕ → Set Plane) (_ : S ⊆ ⋃ i, U i)
        (_ : ∀ i, ediam (U i) ≤ r), ∑' i, ediam (U i) := by
  have a (s : Set Plane) : (⨆ _ : s.Nonempty, ediam s ^ (1 : ℝ)) = ediam s := by
    rcases s.eq_empty_or_nonempty with rfl|h <;> simp [*]
  rw [Measure.hausdorffMeasure_apply]
  simp_rw [a]


lemma content_le {r : ℝ≥0∞} (hr : 0 < r) (S : Set Plane) : content r S ≤ μH[1] S := by
  rw [h1_def]
  apply le_iSup_of_le (r/2)
  apply le_iSup_of_le (ENNReal.half_pos hr.ne')
  refine le_iInf fun U => le_iInf fun cov => le_iInf fun diam => ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have p : 0 < min (r/2) (ε : ℝ≥0∞) := lt_min (ENNReal.half_pos hr.ne') (by positivity)
  obtain ⟨δ,hδ,cost⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.half_pos p.ne').ne' ℕ
  let W (i : ℕ) := thickening (δ i : ℝ) (U i)
  have sub : S ⊆ ⋃ i, W i := cov.trans (iUnion_mono fun i => self_subset_thickening
    (show 0 < (δ i : ℝ) by exact_mod_cast hδ i) _)
  have bound : (∑' i, (2:ℝ≥0∞) * δ i) ≤ min (r/2) (ε : ℝ≥0∞) := by
    rw [ENNReal.tsum_mul_left, two_mul]
    exact (add_le_add cost.le cost.le).trans (ENNReal.add_halves _).le
  have info (i : ℕ) : IsOpen (W i) ∧ ediam (W i) ≤ r := by
    refine ⟨isOpen_thickening, (ediam_thickening_le (δ i)).trans ?_⟩
    have d := ENNReal.le_tsum (f := fun i => (2:ℝ≥0∞) * δ i) i
    exact (add_le_add (diam i) (d.trans (le_min_iff.mp bound).1)).trans (ENNReal.add_halves r).le
  refine iInf_le_of_le W (iInf_le_of_le sub (iInf_le_of_le info ?_))
  exact (ENNReal.tsum_le_tsum (fun i => ediam_thickening_le (s := U i) (δ i))).trans
    (by rw [ENNReal.tsum_add]; exact add_le_add le_rfl (le_min_iff.mp bound).2)

theorem measure_content (S : Set Plane) : μH[1] S = ⨆ n : ℕ, content (n : ℝ≥0∞)⁻¹ S := by
  refine le_antisymm ?_ (iSup_le fun n => content_le (by simp) _)
  rw [h1_def]
  refine iSup_le fun r => iSup_le fun h => ?_
  obtain ⟨n,hn⟩ := (ENNReal.tendsto_inv_nat_nhds_zero.eventually (gt_mem_nhds h)).exists
  apply le_iSup_of_le n
  refine le_iInf fun U => le_iInf fun cov => le_iInf fun ok => ?_
  exact iInf_le_of_le U (iInf_le_of_le cov (iInf_le _ (fun i => (ok i).2.trans hn.le)))

theorem measurable_length {K : Set Plane} (hK : IsCompact K) :
    Measurable fun u : FieldPath => μH[1] (zeroSet K u) := by
  simp_rw [measure_content]
  exact Measurable.iSup (fun _ => (usc_content _ hK).measurable)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

section Sampling
open TopologicalSpace

variable {T : Type} [TopologicalSpace T] [Nonempty T] [SeparableSpace T]
    [MeasurableSpace C(T, ℝ)] [BorelSpace C(T, ℝ)] [PolishSpace C(T, ℝ)]

def obs (u : C(T, ℝ)) (n : ℕ) := u (denseSeq T n)

lemma obs_embedding : MeasurableEmbedding (obs (T := T)) := by
  apply Continuous.measurableEmbedding
  · exact continuous_pi fun n => continuous_eval_const _
  · intro u v h
    apply DFunLike.coe_injective
    apply Continuous.ext_on (denseRange_denseSeq T) u.continuous v.continuous
    rintro _ ⟨n,rfl⟩
    exact congrFun h n

lemma paths_measurable {F : Ω → C(T, ℝ)}
    (h : ∀ t, AEMeasurable (fun ω => F ω t) P) : AEMeasurable F P :=
  obs_embedding.aemeasurable_comp_iff.mp (aemeasurable_pi_iff.mpr (fun _ => h _))

lemma realize (Y : T → Ω → ℝ) (h : ∀ t, AEMeasurable (Y t) P)
    (c : ∀ᵐ ω ∂P, Continuous fun t => Y t ω) :
    ∃ F : Ω → C(T, ℝ), AEMeasurable F P ∧ ∀ᵐ ω ∂P, ∀ t, F ω t = Y t ω := by
  let F := fun ω => ContinuousMap.mkD (fun t => Y t ω) 0
  have a : ∀ᵐ ω ∂P, ∀ t, F ω t = Y t ω := by
    filter_upwards [c] with ω hω t
    simp [F, ContinuousMap.mkD_of_continuous hω]
  exact ⟨F, paths_measurable (fun t => (h t).congr (a.mono fun _ he => (he t).symm)), a⟩

end Sampling

section NormalLaw

variable [IsProbabilityMeasure P]

lemma linear_form {I : Type} [Fintype I] (L : StrongDual ℝ (I → ℝ)) :
    ∃ a : I → ℝ, ∀ x, L x = ∑ i, a i * x i := by
  classical
  refine ⟨fun i => L (Pi.single i 1), fun x => ?_⟩
  have hx : ∑ i, x i • (Pi.single i (1 : ℝ) : I → ℝ) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← hx, map_sum]
  simp [mul_comm]


theorem gaussian_law_eq {X Y : ℕ → Ω → ℝ} (g : IsGaussianProcess X P)
    (g' : IsGaussianProcess Y P)
    (m : ∀ i, (∫ ω, X i ω ∂P) = ∫ ω, Y i ω ∂P)
    (cov : ∀ i j, covariance (X i) (X j) P = covariance (Y i) (Y j) P) :
    P.map (fun ω i => X i ω) = P.map (fun ω i => Y i ω) := by
  apply (map_eq_iff_forall_finset_map_restrict_eq (X := X) (Y := Y)
      (aemeasurable_pi_iff.mpr g.aemeasurable)
      (aemeasurable_pi_iff.mpr g'.aemeasurable)).mpr
  intro I
  apply Measure.ext_of_charFunDual
  funext L
  rw [(g.hasGaussianLaw I).charFunDual_map_eq_fun L, (g'.hasGaussianLaw I).charFunDual_map_eq_fun L]
  obtain ⟨a,ha⟩ := linear_form L
  have p (i : I) := g.hasGaussianLaw_eval i
  have q (i : I) := g'.hasGaussianLaw_eval i
  simp only [ha, Finset.restrict_def]
  rw [integral_finsetSum _ (f := fun i ω => a i * X i ω)
        (fun i _ => (p i).integrable.const_mul _),
      integral_finsetSum _ (f := fun i ω => a i * Y i ω)
        (fun i _ => (q i).integrable.const_mul _),
      variance_fun_sum (X := fun i ω => a i * X i ω) (fun i => (p i).memLp_two.const_mul _),
      variance_fun_sum (X := fun i ω => a i * Y i ω) (fun i => (q i).memLp_two.const_mul _)]
  simp only [integral_const_mul, covariance_const_mul_left, covariance_const_mul_right, m, cov]

end NormalLaw

/-- The distribution of the whole continuous path, on its Borel space,
is invariant under every isometric change of the plane coordinates. -/
def pull (g : Plane ≃ᵢ Plane) (u : FieldPath) : FieldPath :=
  u.comp ⟨g, g.continuous⟩

lemma continuous_pull (g : Plane ≃ᵢ Plane) : Continuous (pull g) :=
  ContinuousMap.continuous_precomp _

lemma covariance_ae {X Y U V : Ω → ℝ} (h : X =ᵐ[P] U) (k : Y =ᵐ[P] V) :
    covariance X Y P = covariance U V P := by
  unfold covariance
  rw [integral_congr_ae h, integral_congr_ae k]
  apply integral_congr_ae
  filter_upwards [h,k] with ω a b
  simp [a,b]

variable {F : Ω → FieldPath} {E : ℝ}

structure Field (P : Measure Ω) (E : ℝ) (F : Ω → FieldPath) : Prop where
  meas : Measurable F
  normal : IsGaussianProcess (fun x ω => F ω x) P
  mean : ∀ x, (∫ ω, F ω x ∂P) = 0
  cov : ∀ x y, covariance (fun ω => F ω x) (fun ω => F ω y) P = berryCovariance E x y

variable [IsProbabilityMeasure P] in
theorem Field.invariant (h : Field P E F) (g : Plane ≃ᵢ Plane) :
    P.map (pull g ∘ F) = P.map F := by
  apply (obs_embedding (T := Plane)).map_injective
  have t := obs_embedding (T := Plane) |>.measurable
  rw [AEMeasurable.map_map_of_aemeasurable t.aemeasurable
        ((continuous_pull g).measurable.comp h.meas).aemeasurable,
      AEMeasurable.map_map_of_aemeasurable t.aemeasurable h.meas.aemeasurable]
  let d := TopologicalSpace.denseSeq Plane
  apply gaussian_law_eq (h.normal.comp_right (g ∘ d)) (h.normal.comp_right d)
  · intro i
    exact (h.mean _).trans (h.mean _).symm
  · intro i j
    simp only [Function.comp_apply, h.cov, berryCovariance, g.dist_eq]


lemma berry_one (e : ℝ) (x : Plane) : berryCovariance e x x = 1 := by
  simp [berryCovariance, besselZero, intervalIntegral.integral_const, Real.pi_ne_zero]

lemma Field.normalized (h : Field P E F) (x : Plane) :
    P.map (fun ω => F ω x) = gaussianReal 0 1 := by
  rw [(h.normal.hasGaussianLaw_eval x).map_eq_gaussianReal, h.mean,
    ← covariance_self (h.normal.aemeasurable x), h.cov, berry_one, Real.toNNReal_one]

lemma Field.small (h : Field P E F) (x : Plane) (r : ℝ) :
    P {ω | |F ω x| ≤ r} ≤ ENNReal.ofReal (2*r) := by
  have m : {ω | |F ω x| ≤ r} = (fun ω => F ω x) ⁻¹' Icc (-r) r := by
    ext ω
    exact abs_le (a := F ω x) (b := r)
  rw [m, ← Measure.map_apply_of_aemeasurable (h.normal.aemeasurable x) measurableSet_Icc,
    h.normalized, gaussianReal_apply 0 one_ne_zero]
  have b (z : ℝ) : gaussianPDF 0 1 z ≤ 1 := by
    apply ENNReal.ofReal_le_one.mpr
    rw [gaussianPDFReal_def]
    have a : 1 ≤ Real.sqrt (2 * Real.pi * (↑(1:ℝ≥0) : ℝ)) := by
      rw [Real.one_le_sqrt]
      norm_num
      linarith [Real.pi_gt_three]
    exact mul_le_one₀ (inv_le_one_of_one_le₀ a) (Real.exp_nonneg _)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  refine (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) b).trans ?_
  simp [Real.volume_Icc, two_mul]


/-- Work on a disk so that all of its rotations have the same domain. -/
def disk : Set Plane := closedBall 0 2

lemma disk_compact : IsCompact disk := isCompact_closedBall _ _

lemma closed_zeroSet {K : Set Plane} (h : IsClosed K) (u : FieldPath) :
    IsClosed (zeroSet K u) := h.inter (isClosed_eq u.continuous continuous_const)

def row (n : ℕ) (i : Fin (5*(n+1))) := (i:ℝ) / (n+1 : ℝ) - 2

abbrev Box (n : ℕ) := Fin (5*(n+1)) × Fin (5*(n+1))

def pt (n : ℕ) (i : Box n) : Plane := !₂[row n i.1, row n i.2]

def cellRad (n : ℕ) : ℝ := 2 / (n+1 : ℝ)

lemma row_covers (n : ℕ) {x : ℝ} (h : |x| ≤ 2) :
    ∃ i : Fin (5*(n+1)), |x - row n i| ≤ 1 / (n+1 : ℝ) := by
  obtain ⟨a,b⟩ := abs_le.mp h
  let t := (x+2)*(n+1 : ℝ)
  let k := ⌊t⌋₊
  have hc : 0 < (n+1 : ℝ) := by positivity
  have hk : (k:ℝ) ≤ t := Nat.floor_le (mul_nonneg (by linarith) hc.le)
  have hk' : t < (k:ℝ) + 1 := Nat.lt_floor_add_one t
  have hw : (k:ℝ) < 5*(n+1 : ℝ) :=
    hk.trans_lt (mul_lt_mul_of_pos_right (by linarith) hc)
  refine ⟨⟨k,by exact_mod_cast hw⟩,?_⟩
  change |x - ((k:ℝ) / (n+1 : ℝ) - 2)| ≤ _
  rw [abs_le]
  unfold t at *
  constructor <;> field_simp <;> linarith


lemma cellRad_pos (n : ℕ) : 0 < cellRad n := by unfold cellRad; positivity

lemma cellRad_le (n : ℕ) : cellRad n ≤ 2 := by
  rw [cellRad, div_le_iff₀ (by positivity)]
  linarith [(Nat.cast_nonneg (α := ℝ) n)]

lemma grid_covers (n : ℕ) (x : Plane) (h : x ∈ disk) :
    ∃ i : Box n, dist x (pt n i) ≤ cellRad n := by
  have hn : ‖x‖ ≤ 2 := by simpa [disk, mem_closedBall] using h
  have hc (k : Fin 2) : |x k| ≤ 2 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x k).trans hn
  obtain ⟨i,a⟩ := row_covers n (hc 0)
  obtain ⟨j,b⟩ := row_covers n (hc 1)
  refine ⟨(i,j),?_⟩
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_iff, Fin.sum_univ_two]
  refine ⟨(cellRad_pos _).le, ?_⟩
  rw [Real.dist_eq, Real.dist_eq]
  change |x 0 - row n i|^2 + |x 1 - row n j|^2 ≤ _
  refine (add_le_add (pow_le_pow_left₀ (abs_nonneg _) a 2)
    (pow_le_pow_left₀ (abs_nonneg _) b 2)).trans ?_
  unfold cellRad
  field_simp
  norm_num

def near (u : FieldPath) (l n : ℕ) (i : Box n) : Prop :=
  |u (pt n i)| ≤ l * cellRad n

def cover (u : FieldPath) (l n : ℕ) (i : Box n) : Set Plane :=
  if near u l n i then closedBall (pt n i) (cellRad n) else ∅

def price (u : FieldPath) (l n : ℕ) (i : Box n) : ℝ≥0∞ :=
  if near u l n i then ENNReal.ofReal (2*cellRad n) else 0

lemma cover_small (u : FieldPath) (l n : ℕ) (i : Box n) :
    ediam (cover u l n i) ≤ price u l n i ∧ price u l n i ≤ ENNReal.ofReal (2*cellRad n) := by
  unfold cover price
  split
  · refine ⟨ediam_le_of_forall_dist_le fun x hx y hy => ?_, le_rfl⟩
    exact (dist_triangle_right x y _).trans
      (by rw [two_mul]; exact add_le_add (mem_closedBall.mp hx) (mem_closedBall.mp hy))
  · simp

def total (u : FieldPath) (l n : ℕ) : ℝ≥0∞ := ∑ i, price u l n i


def lipBall : Set Plane := closedBall 0 4

lemma grow_disk {x z : Plane} (hx : x ∈ disk) (hz : dist x z ≤ 2) : z ∈ lipBall := by
  apply mem_closedBall.mpr
  exact (dist_triangle_left z 0 x).trans (by
    have := mem_closedBall.mp hx
    linarith)

lemma cover_zero (u : FieldPath) (l n : ℕ) (lip : LipschitzOnWith (l:ℝ≥0) u lipBall) :
    zeroSet disk u ⊆ ⋃ i, cover u l n i := by
  intro x hx
  obtain ⟨i,hi⟩ := grid_covers n x hx.1
  refine mem_iUnion.mpr ⟨i,?_⟩
  have h : near u l n i := by
    have a := lip.dist_le_mul x (grow_disk hx.1 (by simp)) _ (grow_disk hx.1
      (hi.trans (cellRad_le _)))
    rw [Real.dist_eq, show u x = 0 from hx.2, zero_sub, abs_neg, NNReal.coe_natCast] at a
    exact a.trans (mul_le_mul_of_nonneg_left hi (by positivity))
  rwa [cover, if_pos h, mem_closedBall]

lemma length_bound (u : FieldPath) (l : ℕ) (lip : LipschitzOnWith (l:ℝ≥0) u lipBall) :
    μH[1] (zeroSet disk u) ≤ liminf (total u l) atTop := by
  have small : Tendsto (fun n => ENNReal.ofReal (2 * cellRad n)) atTop (𝓝 0) := by
    have w := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4
    simpa only [cellRad, mul_div_assoc', mul_one, mul_zero, ENNReal.ofReal_zero,
      show (2:ℝ)*2 = 4 by norm_num] using (ENNReal.tendsto_ofReal w)
  refine (Measure.hausdorffMeasure_le_liminf_sum _ _ _ small (cover u l)
    (.of_forall fun n i => (cover_small u l n i).1.trans (cover_small u l n i).2)
    (.of_forall fun n => cover_zero u l n lip)).trans ?_
  refine liminf_le_liminf ?_
  filter_upwards with n
  exact Finset.sum_le_sum fun i _ => by simpa using (cover_small u l n i).1


lemma Field.hit (h : Field P E F) (l n : ℕ) (i : Box n) :
    MeasurableSet {ω | near (F ω) l n i} := by
  have t : Continuous (fun u : FieldPath => u (pt n i)) := continuous_eval_const _
  exact measurableSet_le (t.measurable.comp h.meas).abs measurable_const

lemma Field.price_meas (h : Field P E F) (l n : ℕ) (i : Box n) :
    Measurable fun ω => price (F ω) l n i :=
  measurable_const.indicator (h.hit l n i)

lemma Field.price_bound (h : Field P E F) (l n : ℕ) (i : Box n) :
    (∫⁻ ω, price (F ω) l n i ∂P) ≤ ENNReal.ofReal (2*cellRad n) *
      ENNReal.ofReal (2 * (l * cellRad n)) := by
  let w := ENNReal.ofReal (2*cellRad n)
  change (∫⁻ ω, {ω | near (F ω) l n i}.indicator (fun _ => w) ω ∂P) ≤ _
  rw [lintegral_indicator (h.hit l n i), setLIntegral_const]
  exact mul_le_mul_of_nonneg_left (h.small (pt n i) (l * cellRad n)) (by positivity)


lemma Field.total_bound (h : Field P E F) (l n : ℕ) :
    (∫⁻ ω, total (F ω) l n ∂P) ≤ ENNReal.ofReal (400*l) := by
  unfold total
  rw [lintegral_finsetSum _ (f := fun i ω => price (F ω) l n i)
    (fun i _ => h.price_meas l n i)]
  refine (Finset.sum_le_sum (fun i _ => h.price_bound l n i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by have := cellRad_pos n; positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  simp only [Box, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat, cellRad]
  field_simp
  ring

lemma Field.prices_finite (h : Field P E F) (l : ℕ) :
    ∀ᵐ ω ∂P, liminf (total (F ω) l) atTop < ∞ := by
  have m (n : ℕ) : Measurable fun ω => total (F ω) l n :=
    Finset.measurable_fun_sum _ fun i _ => h.price_meas l n i
  refine ae_lt_top (Measurable.liminf m) (lt_top_iff_ne_top.mp ?_)
  refine (lintegral_liminf_le m).trans_lt ?_
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := 400 * (l:ℝ)))
  conv_rhs => rw [← liminf_const (f := (atTop : Filter ℕ)) (ENNReal.ofReal (400 * (l:ℝ)))]
  exact liminf_le_liminf (.of_forall (h.total_bound l))


/-- Uniform expected cost at each deterministic Lipschitz threshold.
Smoothness lets us choose a threshold after taking the countable intersection. -/
lemma Field.ae_finite (h : Field P E F)
    (smooth : ∀ᵐ ω ∂P, ContDiff ℝ 1 (F ω)) :
    ∀ᵐ ω ∂P, μH[1] (zeroSet disk (F ω)) < ∞ := by
  filter_upwards [smooth, ae_all_iff.mpr h.prices_finite] with ω hu hu'
  obtain ⟨K,hK⟩ := hu.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0:Plane) 4) (isCompact_closedBall _ _)
  obtain ⟨l,hl⟩ := exists_nat_ge K
  exact (length_bound (F ω) l (hK.weaken hl)).trans_lt (hu' l)

/-! ### A measurable test for thick fibers -/

def slice (i : Fin 2) (z : FieldPath × disk) : FieldPath where
  toFun y := |z.1 y| + |y i - z.2.val i|
  continuous_toFun := by fun_prop

lemma continuous_slice (i : Fin 2) : Continuous (slice i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (FieldPath × disk) × Plane =>
    |z.1.1 z.2| + |z.2 i - z.1.2.val i|)
  fun_prop

lemma slice_description (i : Fin 2) (z : FieldPath × disk) (x : Plane) :
    x ∈ zeroSet disk (slice i z) ↔ x ∈ zeroSet disk z.1 ∧ x i = z.2.val i := by
  change (x ∈ disk ∧ |z.1 x| + |x i - z.2.val i| = 0) ↔ (x ∈ disk ∧ z.1 x = 0) ∧ _
  rw [add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _), abs_eq_zero,
    abs_eq_zero, sub_eq_zero, and_assoc]

local instance : CompactSpace disk := isCompact_iff_compactSpace.mp disk_compact

def bigAt (i : Fin 2) (a : ℝ≥0∞) (n : ℕ) : Set (FieldPath × disk) :=
  {z | a ≤ content (n : ℝ≥0∞)⁻¹ (zeroSet disk (slice i z))}

lemma closed_bigAt (i : Fin 2) (a : ℝ≥0∞) (n : ℕ) : IsClosed (bigAt i a n) :=
  ((usc_content _ disk_compact).isClosed_preimage a).preimage (continuous_slice i)

def bad (i : Fin 2) (a : ℝ≥0∞) : Set FieldPath :=
  ⋃ n, Prod.fst '' bigAt i a n

lemma bad_meas (i : Fin 2) (a : ℝ≥0∞) : MeasurableSet (bad i a) :=
  MeasurableSet.iUnion fun n =>
    (isClosedMap_fst_of_compactSpace _ (closed_bigAt i a n)).measurableSet

lemma witness {i : Fin 2} {a : ℝ≥0∞} {u : FieldPath} (h : u ∈ bad i a) :
    ∃ x : disk, a ≤ μH[1] (zeroSet disk (slice i (u,x))) := by
  obtain ⟨n,⟨v,x⟩,b,rfl⟩ := mem_iUnion.mp h
  exact ⟨x, le_trans b (content_le (r := (n:ℝ≥0∞)⁻¹) (by simp) _)⟩

lemma not_bad {i : Fin 2} {a : ℝ≥0∞} {u : FieldPath} (h : u ∉ bad i a) (x : disk) :
    μH[1] (zeroSet disk (slice i (u,x))) ≤ a := by
  rw [measure_content]
  exact iSup_le fun n => le_of_not_ge fun he => h (mem_iUnion.mpr ⟨n,(u,x),he,rfl⟩)

/-! ### Reflections with pairwise transverse coordinate directions -/

def den (n : ℕ) : ℝ := Real.sqrt (1 + (n:ℝ)^2)

lemma den_pos (n : ℕ) : 0 < den n := by unfold den; positivity

lemma den_sq (n : ℕ) : den n ^ 2 = 1 + (n:ℝ)^2 := Real.sq_sqrt (by positivity)

def rot (n : ℕ) (x : Plane) : Plane :=
  !₂[(x 0 + n * x 1) / den n, (n * x 0 - x 1) / den n]

@[simp] lemma rot_zero (n : ℕ) : rot n 0 = 0 := by
  ext i
  fin_cases i <;> simp [rot]

lemma rot_rot (n : ℕ) : Function.Involutive (rot n) := by
  have hd := den_pos n
  intro x
  ext i
  fin_cases i <;> simp [rot] <;> field_simp <;> rw [den_sq] <;> ring

lemma rot_dist (n : ℕ) (x y : Plane) : dist (rot n x) (rot n y) = dist x y := by
  have hd := den_pos n
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  change ((x 0 + n * x 1) / den n - (y 0 + n * y 1) / den n)^2 +
    ((n * x 0 - x 1) / den n - (n * y 0 - y 1) / den n)^2 = _
  field_simp
  rw [den_sq]
  ring

def reflect (n : ℕ) : Plane ≃ᵢ Plane where
  toFun := rot n
  invFun := rot n
  left_inv := rot_rot n
  right_inv := rot_rot n
  isometry_toFun := Isometry.of_dist_eq (rot_dist n)


lemma transverse {m n : ℕ} (hne : m ≠ n) (i : Fin 2) {x y : Plane}
    (a : rot m x i = rot m y i) (b : rot n x i = rot n y i) : x = y := by
  have h : (m:ℝ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  fin_cases i
  · change (x 0 + (m:ℝ) * x 1) / den m = (y 0 + (m:ℝ) * y 1) / den m at a
    change (x 0 + (n:ℝ) * x 1) / den n = (y 0 + (n:ℝ) * y 1) / den n at b
    have c := (div_left_inj' (den_pos m).ne').mp a
    have d := (div_left_inj' (den_pos n).ne').mp b
    have h1 : x 1 = y 1 := mul_left_cancel₀ h (by linarith)
    rw [h1] at c
    ext i
    fin_cases i <;> simp <;> linarith
  · change ((m:ℝ) * x 0 - x 1) / den m = ((m:ℝ) * y 0 - y 1) / den m at a
    change ((n:ℝ) * x 0 - x 1) / den n = ((n:ℝ) * y 0 - y 1) / den n at b
    have c := (div_left_inj' (den_pos m).ne').mp a
    have d := (div_left_inj' (den_pos n).ne').mp b
    have h0 : x 0 = y 0 := mul_left_cancel₀ h (by linarith)
    rw [h0] at c
    ext i
    fin_cases i <;> simp <;> linarith

def spoke (u : FieldPath) (i : Fin 2) (n : ℕ) (r : ℝ) :=
  zeroSet disk u ∩ {x | rot n x i = r}

lemma spoke_closed (u : FieldPath) (i : Fin 2) (n : ℕ) (r : ℝ) :
    IsClosed (spoke u i n r) := by
  apply (closed_zeroSet disk_compact.isClosed u).inter
  exact isClosed_eq (show Continuous (fun x : Plane => reflect n x i) by
    have := (reflect n).continuous
    fun_prop) continuous_const

lemma find_spoke (u : FieldPath) (i : Fin 2) (n : ℕ) (a : ℝ≥0∞) :
    ∃ r, pull (reflect n) u ∈ bad i a → a ≤ μH[1] (spoke u i n r) := by
  by_cases h : pull (reflect n) u ∈ bad i a
  · obtain ⟨z,hz⟩ := witness h
    refine ⟨z.val i, fun _ => ?_⟩
    rw [← (reflect n).isometry.hausdorffMeasure_image (Or.inl zero_le_one)] at hz
    refine hz.trans (measure_mono ?_)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨⟨d,e⟩,f⟩ := (slice_description _ _ _).mp hx
    refine ⟨⟨?_,e⟩,?_⟩
    · change dist (reflect n x) 0 ≤ 2
      rw [← show reflect n 0 = 0 from rot_zero n, (reflect n).dist_eq]
      exact d
    · change rot n (rot n x) i = z.val i
      rw [rot_rot n x]
      exact f
  · exact ⟨0,fun t => (h t).elim⟩

lemma eventually_good (u : FieldPath) (hu : μH[1] (zeroSet disk u) < ∞)
    (i : Fin 2) {a : ℝ≥0∞} (ha : 0 < a) :
    ∀ᶠ n in atTop, pull (reflect n) u ∉ bad i a := by
  choose r hr using fun n => find_spoke u i n a
  let s := fun n => spoke u i n (r n)
  have dis : Pairwise (Function.onFun (AEDisjoint (μH[1] : Measure Plane)) s) := by
    intro n m hnm
    have e : (s n ∩ s m).Subsingleton := by
      intro x hx y hy
      apply transverse hnm i
      · exact (show rot n x i = r n from hx.1.2).trans
          (show rot n y i = r n from hy.1.2).symm
      · exact (show rot m x i = r m from hx.2.2).trans
          (show rot m y i = r m from hy.2.2).symm
    let := Measure.nullSingletonClass_hausdorff Plane (show (0:ℝ) < 1 by norm_num)
    exact e.measure_zero _
  have fin : (∑' n, μH[1] (s n)) < ∞ := by
    rw [← measure_iUnion₀ dis (fun n =>
      (spoke_closed _ _ _ _).measurableSet.nullMeasurableSet)]
    exact (measure_mono (iUnion_subset fun n => inter_subset_left)).trans_lt hu
  have t := ENNReal.tendsto_atTop_zero_of_tsum_ne_top fin.ne
  filter_upwards [t.eventually (gt_mem_nhds ha)] with n hn
  exact fun b => (not_le.mpr hn) (hr n b)


variable [IsProbabilityMeasure P]

lemma prob_zero {A : ℕ → Set Ω} {p : ℝ≥0∞}
    (m : ∀ n, MeasurableSet (A n)) (same : ∀ n, P (A n) = p)
    (lim : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ A n) : p = 0 := by
  let D (n : ℕ) := ⋃ j ≥ n, A j
  have mD (n : ℕ) : MeasurableSet (D n) :=
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => m j
  have t : Antitone D := by
    intro n k h
    exact iUnion₂_subset fun j hj => subset_iUnion₂ (s := fun j (_ : n ≤ j) => A j)
      j (h.trans hj)
  have z : P (⋂ n, D n) = 0 := by
    apply measure_mono_null _ (ae_iff.mp lim)
    intro ω hw ho
    obtain ⟨n,hn⟩ := eventually_atTop.1 ho
    obtain ⟨j,hj,hω⟩ := mem_iUnion₂.mp (mem_iInter.mp hw n)
    exact hn j hj hω
  have tend := tendsto_measure_iInter_atTop (μ := P)
    (fun i => (mD i).nullMeasurableSet) t ⟨0,measure_ne_top _ _⟩
  rw [z] at tend
  apply le_zero_iff.mp
  refine ge_of_tendsto tend (.of_forall fun n => ?_)
  rw [← same n]
  exact measure_mono (subset_iUnion₂ (s := fun j (_ : n ≤ j) => A j) n le_rfl)

lemma Field.bad_null (h : Field P E F)
    (hf : ∀ᵐ ω ∂P, μH[1] (zeroSet disk (F ω)) < ∞)
    (i : Fin 2) {a : ℝ≥0∞} (ha : 0 < a) : P (F ⁻¹' bad i a) = 0 := by
  apply prob_zero (P := P) (A := fun n => (pull (reflect n) ∘ F) ⁻¹' bad i a)
  · exact fun n => ((continuous_pull (reflect n)).measurable.comp h.meas) (bad_meas i a)
  · intro n
    rw [← Measure.map_apply ((continuous_pull (reflect n)).measurable.comp h.meas)
        (bad_meas i a), h.invariant, Measure.map_apply h.meas (bad_meas i a)]
  · exact hf.mono fun _ hs => eventually_good _ hs i ha


def TraceGood (u : FieldPath) : Prop :=
  μH[1] (zeroSet disk u) < ∞ ∧ ∀ (i : Fin 2) (r : ℝ),
    μH[1] (zeroSet disk u ∩ {x | x i = r}) = 0

lemma Field.good (h : Field P E F) (smooth : ∀ᵐ ω ∂P, ContDiff ℝ 1 (F ω)) :
    ∀ᵐ ω ∂P, TraceGood (F ω) := by
  have fin := h.ae_finite smooth
  have no (i : Fin 2) (n : ℕ) : ∀ᵐ ω ∂P, F ω ∉ bad i (n : ℝ≥0∞)⁻¹ := by
    rw [ae_iff]
    simp only [not_not]
    exact h.bad_null fin i (by simp)
  filter_upwards [fin, ae_all_iff.mpr (fun i => ae_all_iff.mpr (no i))] with ω f e
  refine ⟨f,fun i r => ?_⟩
  rcases (zeroSet disk (F ω) ∩ {x | x i = r}).eq_empty_or_nonempty with w|⟨x,hx⟩
  · rw [w, measure_empty]
  let z : disk := ⟨x,hx.1.1⟩
  have eq : zeroSet disk (F ω) ∩ {x | x i = r} = zeroSet disk (slice i (F ω,z)) := by
    ext y
    rw [slice_description]
    change (_ ∧ y i = r) ↔ (_ ∧ y i = x i)
    rw [show x i = r from hx.2]
  rw [eq]
  exact le_zero_iff.mp (ge_of_tendsto ENNReal.tendsto_inv_nat_nhds_zero
    (.of_forall fun n => not_bad (e i n) z))

/-! ### Continuity for a moving rectangle -/

lemma rectangle_sub (t : Square) : rectangle t ⊆ disk := by
  intro x hx
  change dist x 0 ≤ 2
  rw [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_iff,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := hx
  refine ⟨by norm_num,?_⟩
  nlinarith [b.trans t.1.property.2,d.trans t.2.property.2]

lemma coord_cont (i : Fin 2) : Continuous (fun x : Plane => x i) := by fun_prop

lemma rect_compact (t : Square) : IsCompact (rectangle t) :=
  disk_compact.of_isClosed_subset
    ((isClosed_Icc.preimage (coord_cont 0)).inter
      (isClosed_Icc.preimage (coord_cont 1))) (rectangle_sub t)

def traceMeasure (u : FieldPath) := (μH[1]).restrict (zeroSet disk u)

lemma trace_apply (u : FieldPath) (t : Square) :
    traceMeasure u (rectangle t) = μH[1] (zeroSet (rectangle t) u) := by
  rw [traceMeasure, Measure.restrict_apply (rect_compact t).measurableSet]
  unfold zeroSet
  rw [← inter_assoc, inter_eq_self_of_subset_left (rectangle_sub t)]

lemma trace_null {u : FieldPath} (h : TraceGood u) (i : Fin 2) (r : ℝ) :
    ∀ᵐ x ∂traceMeasure u, x i ≠ r := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rw [traceMeasure, Measure.restrict_apply
    (isClosed_eq (coord_cont i) continuous_const).measurableSet, inter_comm]
  exact h.2 i r


lemma stable {f : Square → ℝ} (c : Continuous f) {t : Square} {x : ℝ} (h : x ≠ f t) :
    ∀ᶠ s in 𝓝 t, x ≤ f s ↔ x ≤ f t := by
  rcases lt_or_gt_of_ne h with h|h
  · filter_upwards [c.continuousAt.eventually (lt_mem_nhds h)] with s hs
    exact iff_of_true (le_of_lt hs) h.le
  · filter_upwards [c.continuousAt.eventually (gt_mem_nhds h)] with s hs
    exact iff_of_false (not_le.mpr hs) (not_le.mpr h)

def len (t : Square) (u : FieldPath) := nodalLength u t

lemma len_meas (t : Square) : Measurable (len t) :=
  (measurable_length (rect_compact t)).ennreal_toReal

lemma len_eq (u : FieldPath) (t : Square) :
    len t u = ∫ x, (rectangle t).indicator 1 x ∂traceMeasure u := by
  rw [integral_indicator_one (rect_compact t).measurableSet, Measure.real_def, trace_apply]
  rfl

lemma TraceGood.continuous {u : FieldPath} (h : TraceGood u) :
    Continuous (fun t => len t u) := by
  have : IsFiniteMeasure (traceMeasure u) := isFiniteMeasure_restrict.mpr h.1.ne
  simp_rw [len_eq]
  refine continuous_iff_continuousAt.mpr fun t =>
    tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_ (integrable_const _) ?_
  · exact .of_forall fun s => (measurable_const.indicator
      (rect_compact s).measurableSet).aestronglyMeasurable
  · refine .of_forall fun s => .of_forall fun x => ?_
    by_cases a : x ∈ rectangle s <;> simp [a]
  · filter_upwards [trace_null h 0 t.1, trace_null h 1 t.2] with x hx hy
    apply tendsto_const_nhds.congr'
    filter_upwards [stable (f := fun t => t.1.val) (by fun_prop) hx,
      stable (f := fun t => t.2.val) (by fun_prop) hy] with s ha hb
    have e : x ∈ rectangle s ↔ x ∈ rectangle t := by
      simp only [rectangle, mem_ofPred_eq, mem_Icc, ha, hb]
    simp only [indicator, e]

lemma len_ge (t : Square) (u : FieldPath) : 0 ≤ len t u := ENNReal.toReal_nonneg

lemma len_le {u : FieldPath} (h : TraceGood u) (t : Square) :
    ‖len t u‖ ≤ (μH[1] (zeroSet disk u)).toReal := by
  rw [Real.norm_eq_abs, abs_of_nonneg (len_ge _ _)]
  exact ENNReal.toReal_mono h.1.ne (measure_mono
    (inter_subset_inter_left _ (rectangle_sub t) : zeroSet (rectangle t) u ⊆ zeroSet disk u))


/-! ### The centering function -/

def InteriorParam (t : Square) : Prop := 0 < t.1.val ∧ 0 < t.2.val

lemma rect_int {t : Square} (h : InteriorParam t) :
    (interior (rectangle t)).Nonempty := by
  let a : Plane := !₂[t.1.val/2, t.2.val/2]
  let U := {x : Plane | x 0 ∈ Ioo 0 t.1.val ∧ x 1 ∈ Ioo 0 t.2.val}
  have op : IsOpen U :=
    (isOpen_Ioo.preimage (coord_cont 0)).inter (isOpen_Ioo.preimage (coord_cont 1))
  have sub : U ⊆ rectangle t :=
    fun x hx => ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩
  refine ⟨a,interior_maximal sub op ?_⟩
  exact ⟨⟨half_pos h.1,half_lt_self h.1⟩,⟨half_pos h.2,half_lt_self h.2⟩⟩

lemma cover_disk {t : Square} (h : InteriorParam t) :
    ∃ s : Finset (Plane ≃ᵢ Plane), disk ⊆ ⋃ g ∈ s, g '' rectangle t := by
  obtain ⟨y,hy⟩ := rect_int h
  let U (g : Plane ≃ᵢ Plane) := g '' interior (rectangle t)
  have op (g : Plane ≃ᵢ Plane) : IsOpen (U g) := g.toHomeomorph.isOpenMap _ isOpen_interior
  have cov : disk ⊆ ⋃ g, U g := by
    intro x _
    refine mem_iUnion.mpr ⟨IsometryEquiv.addLeft (x-y), y, hy, ?_⟩
    exact sub_add_cancel x y
  obtain ⟨s,hs⟩ := disk_compact.elim_finite_subcover U op cov
  exact ⟨s,hs.trans (iUnion₂_mono fun g _ => image_mono interior_subset)⟩

lemma transport (K : Set Plane) (g : Plane ≃ᵢ Plane) (u : FieldPath) :
    μH[1] (zeroSet (g '' K) u) = μH[1] (zeroSet K (pull g u)) := by
  have e : zeroSet (g '' K) u = g '' zeroSet K (pull g u) := by
    ext x
    constructor
    · rintro ⟨⟨y,h,rfl⟩,k⟩
      exact ⟨y,⟨h,k⟩,rfl⟩
    · rintro ⟨y,⟨h,k⟩,rfl⟩
      exact ⟨⟨y,h,rfl⟩,k⟩
  rw [e, g.isometry.hausdorffMeasure_image (Or.inl zero_le_one)]

lemma cover_price (u : FieldPath) (t : Square) (s : Finset (Plane ≃ᵢ Plane))
    (hc : disk ⊆ ⋃ g ∈ s, g '' rectangle t)
    (hf : ∀ g ∈ s, μH[1] (zeroSet disk (pull g u)) < ∞) :
    (μH[1] (zeroSet disk u)).toReal ≤ ∑ g ∈ s, len t (pull g u) := by
  let A := fun g : Plane ≃ᵢ Plane => zeroSet (g '' rectangle t) u
  have sub : zeroSet disk u ⊆ ⋃ g ∈ s, A g := by
    intro x hx
    obtain ⟨g,hg,w⟩ := mem_iUnion₂.mp (hc hx.1)
    exact mem_iUnion₂.mpr ⟨g,hg,w,hx.2⟩
  have fin : ∀ g ∈ s, μH[1] (A g) ≠ ∞ := by
    intro g hg
    dsimp only [A]
    rw [transport]
    exact ((measure_mono (inter_subset_inter_left _ (rectangle_sub t))).trans_lt (hf g hg)).ne
  have h := (measure_mono (μ := μH[1]) sub).trans (measure_biUnion_finset_le s A)
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fin) h).trans ?_
  rw [ENNReal.toReal_sum fin]
  exact le_of_eq (Finset.sum_congr rfl fun g _ =>
    congrArg ENNReal.toReal (transport (rectangle t) g u))


lemma Field.move_ae (h : Field P E F)
    (hf : ∀ᵐ ω ∂P, TraceGood (F ω)) (g : Plane ≃ᵢ Plane) :
    ∀ᵐ ω ∂P, μH[1] (zeroSet disk (pull g (F ω))) < ∞ := by
  let p := fun u : FieldPath => μH[1] (zeroSet disk u) < ∞
  have mp : MeasurableSet {u | p u} :=
    measurableSet_lt (measurable_length disk_compact) measurable_const
  have a : ∀ᵐ u ∂P.map F, p u :=
    (ae_map_iff h.meas.aemeasurable mp).mpr (hf.mono fun _ hg => hg.1)
  rw [← h.invariant g] at a
  exact ae_of_ae_map ((continuous_pull g).measurable.comp h.meas).aemeasurable a

lemma Field.move_integrable (h : Field P E F) {t : Square}
    (hi : Integrable (len t ∘ F) P) (g : Plane ≃ᵢ Plane) :
    Integrable (fun ω => len t (pull g (F ω))) P := by
  have r : Integrable (len t) (P.map F) :=
    (integrable_map_measure (len_meas t).aestronglyMeasurable h.meas.aemeasurable).mpr hi
  rw [← h.invariant g] at r
  exact r.comp_measurable ((continuous_pull g).measurable.comp h.meas)

lemma Field.majorant (h : Field P E F)
    (hf : ∀ᵐ ω ∂P, TraceGood (F ω)) {t : Square} (ht : InteriorParam t)
    (hi : Integrable (len t ∘ F) P) :
    Integrable (fun ω => (μH[1] (zeroSet disk (F ω))).toReal) P := by
  obtain ⟨s,hs⟩ := cover_disk ht
  have b := integrable_finsetSum s (fun g _ => h.move_integrable hi g)
  apply b.mono' ((measurable_length disk_compact).ennreal_toReal.comp h.meas).aestronglyMeasurable
  have total : ∀ᵐ ω ∂P, ∀ g ∈ s, μH[1] (zeroSet disk (pull g (F ω))) < ∞ := by
    exact (ae_ball_iff s.countable_toSet (p := fun ω g _ =>
      μH[1] (zeroSet disk (pull g (F ω))) < ∞)).mpr (fun g _ => h.move_ae hf g)
  filter_upwards [total] with ω hw
  rw [Function.comp_apply, Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
  exact cover_price _ t s hs hw


lemma boundary_len {t : Square} (ht : ¬ InteriorParam t) {u : FieldPath}
    (h : TraceGood u) : len t u = 0 := by
  have ex : ∃ i : Fin 2, ∀ x ∈ rectangle t, x i = 0 := by
    by_cases a : 0 < t.1.val
    · have b : t.2.val ≤ 0 := le_of_not_gt fun c => ht ⟨a,c⟩
      exact ⟨1,fun _ hx => le_antisymm (hx.2.2.trans b) hx.2.1⟩
    · exact ⟨0,fun _ hx => le_antisymm (hx.1.2.trans (le_of_not_gt a)) hx.1.1⟩
  obtain ⟨i,hi⟩ := ex
  have s : zeroSet (rectangle t) u ⊆ zeroSet disk u ∩ {x | x i = 0} :=
    fun x hx => ⟨⟨rectangle_sub t hx.1,hx.2⟩,hi x hx.1⟩
  exact (congrArg ENNReal.toReal (measure_mono_null s (h.2 i 0))).trans ENNReal.toReal_zero

/-- The centering is continuous even with the totalized integral in the
statement. If one nondegenerate rectangle is integrable, finitely many
translates supply an integrable bound. Otherwise all the integrals vanish. -/
lemma Field.center_continuous (h : Field P E F) (hf : ∀ᵐ ω ∂P, TraceGood (F ω)) :
    Continuous (fun t => ∫ ω, len t (F ω) ∂P) := by
  by_cases j : ∃ t, InteriorParam t ∧ Integrable (len t ∘ F) P
  · obtain ⟨t,ht,hi⟩ := j
    refine continuous_iff_continuousAt.mpr fun s =>
      tendsto_integral_filter_of_dominated_convergence _
        (.of_forall fun r => ((len_meas r).comp h.meas).aestronglyMeasurable)
        (.of_forall fun r => hf.mono fun _ hw => len_le hw r)
        (h.majorant hf ht hi) ?_
    exact hf.mono fun _ hw => hw.continuous.continuousAt
  · have z (t : Square) : (∫ ω, len t (F ω) ∂P) = 0 := by
      by_cases ht : InteriorParam t
      · exact integral_undef fun hi => j ⟨t,ht,hi⟩
      · exact (integral_congr_ae (g := fun _ => 0)
          (hf.mono fun _ hw => boundary_len ht hw)).trans (integral_zero _ _)
    simp_rw [z]
    exact continuous_const

local instance : MeasurableSpace NodalPath := borel NodalPath
local instance : BorelSpace NodalPath := ⟨rfl⟩

theorem version (B : Plane → Ω → ℝ)
    (hB : IsGaussianProcess B P)
    (mean : ∀ x, (∫ ω, B x ω ∂P) = 0)
    (cov : ∀ x y, covariance (B x) (B y) P = berryCovariance E x y)
    (smooth : ∀ᵐ ω ∂P, ∀ k : ℕ, ContDiff ℝ k (fun x => B x ω)) :
    ∃ X : Ω → NodalPath, AEMeasurable X P ∧
      ∀ᵐ ω ∂P, ∀ t, X ω t = normalizedNodalLength P E B t ω := by
  obtain ⟨G,hG,g⟩ := realize B hB.aemeasurable
    (smooth.mono fun _ h => (h 1).continuous)
  let U : Ω → FieldPath := hG.mk G
  have agree : ∀ᵐ ω ∂P, (U ω : Plane → ℝ) = fun x => B x ω := by
    filter_upwards [g,hG.ae_eq_mk] with ω a b
    have d : G ω = U ω := b
    rw [← d]
    exact funext a
  have ev (x : Plane) : (fun ω => U ω x) =ᵐ[P] B x :=
    agree.mono fun _ e => congrFun e x
  have field : Field P E U := by
    refine ⟨hG.measurable_mk, hB.congr (fun x => (ev x).symm), ?_, ?_⟩
    · exact fun x => (integral_congr_ae (ev x)).trans (mean x)
    · exact fun x y => (covariance_ae (ev x) (ev y)).trans (cov x y)
  have good : ∀ᵐ ω ∂P, TraceGood (U ω) := by
    apply field.good
    filter_upwards [agree, smooth] with ω e h
    rw [e]
    simpa using h 1
  let c := Real.sqrt (512 * Real.pi / Real.log E)
  let Z := fun t ω => c * (len t (U ω) - ∫ η, len t (U η) ∂P)
  have z (t : Square) : AEMeasurable (Z t) P :=
    (measurable_const.mul (((len_meas t).comp field.meas).sub measurable_const)).aemeasurable
  have zc : ∀ᵐ ω ∂P, Continuous fun t => Z t ω :=
    good.mono fun _ h => continuous_const.mul (h.continuous.sub (field.center_continuous good))
  obtain ⟨X,mX,x⟩ := realize Z z zc
  refine ⟨X,mX,?_⟩
  have a (t : Square) : (fun ω => len t (U ω)) =ᵐ[P]
      (fun ω => nodalLength (fun x => B x ω) t) :=
    agree.mono fun _ e => congrArg (fun u => nodalLength u t) e
  filter_upwards [x,agree] with ω h e t
  rw [h t]
  unfold Z normalizedNodalLength
  rw [integral_congr_ae (a t), len, e]

end
end WaveVersion

theorem OMA.solution : OMA.R_arxiv_2512_17524_R1.H1 := by
  intro Ω _ P _ E _ B hB hmean hcov smooth
  exact WaveVersion.version B hB hmean hcov smooth
