import OMAStatements.S_mo_79657
import Mathlib

namespace OMA_Helpers
open MeasureTheory OMA.S_mo_79657

lemma norm_single {n : ℕ} (i : Fin n) : ‖(Pi.single i 1 : Fin n → ℝ)‖ = 1 := by
  rw [Pi.norm_single, norm_one]

lemma D_bound {n : ℕ} {g : (Fin n → ℝ) → ℝ} {C : NNReal} (hg : LipschitzWith C g)
    (i : Fin n) (x : Fin n → ℝ) : |D g i x| ≤ C := by
  have h1 := (fderiv ℝ g x).le_opNorm (Pi.single i 1)
  rw [norm_single, mul_one] at h1
  exact h1.trans (norm_fderiv_le_of_lipschitz ℝ hg)

lemma D_meas {n : ℕ} (g : (Fin n → ℝ) → ℝ) (i : Fin n) : Measurable (D g i) :=
  measurable_fderiv_apply_const ℝ g _

lemma D_ae {n : ℕ} {g : (Fin n → ℝ) → ℝ} {C : NNReal} (hg : LipschitzWith C g)
    (i : Fin n) : ∀ᵐ x, lineDeriv ℝ g x (Pi.single i 1) = D g i x := by
  filter_upwards [hg.ae_differentiableAt (μ := volume)] with x hx
  exact hx.lineDeriv_eq_fderiv

lemma ibp {n : ℕ} {g φ : (Fin n → ℝ) → ℝ} {C K : NNReal} (hg : LipschitzWith C g)
    (hb : ∀ x, |g x| ≤ 1) (hφ : LipschitzWith K φ) (hc : HasCompactSupport φ) (i : Fin n) :
    Integrable (fun x => g x * D φ i x) ∧ Integrable (fun x => D g i x * φ x) ∧
    ∫ x, g x * D φ i x = - ∫ x, D g i x * φ x := by
  have hD : HasCompactSupport (D φ i) := hc.fderiv_apply ℝ _
  have hDi : Integrable (D φ i) := by
    rw [← integrableOn_iff_integrable_of_support_subset (subset_tsupport (D φ i))]
    refine Measure.integrableOn_of_bounded (M := K) hD.isCompact.measure_lt_top.ne
      (D_meas φ i).aestronglyMeasurable (Filter.Eventually.of_forall fun x => D_bound hφ i x)
  refine ⟨hDi.bdd_mul (c := 1) hg.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall hb),
    (hφ.continuous.integrable_of_hasCompactSupport hc).bdd_mul (c := C)
      (D_meas g i).aestronglyMeasurable (Filter.Eventually.of_forall fun x => D_bound hg i x), ?_⟩
  have h := hg.integral_lineDeriv_mul_eq (μ := volume) hφ hc (Pi.single i 1)
  have h1 : ∫ x, lineDeriv ℝ g x (Pi.single i 1) * φ x = ∫ x, D g i x * φ x := by
    apply integral_congr_ae
    filter_upwards [D_ae hg i] with x hx
    rw [hx]
  have h2 : ∫ x, lineDeriv ℝ φ x (-Pi.single i 1) * g x = - ∫ x, g x * D φ i x := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [D_ae hφ i] with x hx
    rw [lineDeriv_neg, hx]
    ring
  rw [h1, h2] at h
  rw [h, neg_neg]

lemma sum_nonneg' {n : ℕ} (p : Fin n → ℝ) : 0 ≤ ∑ j, p j ^ 2 :=
  Finset.sum_nonneg fun j _ => sq_nonneg _

lemma abs_le_W {n : ℕ} (p : Fin n → ℝ) (i : Fin n) : |p i| ≤ Real.sqrt (1 + ∑ j, p j ^ 2) := by
  apply Real.abs_le_sqrt
  have : p i ^ 2 ≤ ∑ j, p j ^ 2 :=
    Finset.single_le_sum (f := fun j => p j ^ 2) (fun j _ => sq_nonneg (p j)) (Finset.mem_univ i)
  linarith

lemma W_lip {n : ℕ} (p q : Fin n → ℝ) (c : ℝ) (h : ∀ i, |p i - q i| ≤ c) :
    |Real.sqrt (1 + ∑ j, p j ^ 2) - Real.sqrt (1 + ∑ j, q j ^ 2)| ≤ n * c := by
  have hp := abs_le_W p
  have hq := abs_le_W q
  have sp := Real.sq_sqrt (show 0 ≤ 1 + ∑ j, p j ^ 2 by linarith [sum_nonneg' p])
  have sq := Real.sq_sqrt (show 0 ≤ 1 + ∑ j, q j ^ 2 by linarith [sum_nonneg' q])
  have pp : 0 < Real.sqrt (1 + ∑ j, p j ^ 2) := Real.sqrt_pos.2 (by linarith [sum_nonneg' p])
  have pq : 0 < Real.sqrt (1 + ∑ j, q j ^ 2) := Real.sqrt_pos.2 (by linarith [sum_nonneg' q])
  set a := Real.sqrt (1 + ∑ j, p j ^ 2)
  set b := Real.sqrt (1 + ∑ j, q j ^ 2)
  have key : |a - b| * (a + b) ≤ n * c * (a + b) := by
    calc |a - b| * (a + b) = |∑ j, (p j - q j) * (p j + q j)| := by
          rw [← abs_of_pos (add_pos pp pq), ← abs_mul]
          congr 1
          have : ∑ j, (p j - q j) * (p j + q j) = ∑ j, p j ^ 2 - ∑ j, q j ^ 2 := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [this]
          linarith
      _ ≤ ∑ j : Fin n, c * (a + b) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          exact mul_le_mul (h j) ((abs_add_le _ _).trans (add_le_add (hp j) (hq j)))
            (abs_nonneg _) ((abs_nonneg _).trans (h j))
      _ = n * c * (a + b) := by simp [mul_assoc]
  exact le_of_mul_le_mul_right key (add_pos pp pq)

lemma W_ge {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : 1 ≤ W f x :=
  Real.one_le_sqrt.2 (by linarith [sum_nonneg' fun j => D f j x])

lemma nu_bound {n : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) : |nu f i x| ≤ 1 := by
  have h := W_ge f x
  unfold nu
  rw [abs_div, abs_of_pos (by linarith : 0 < W f x)]
  exact div_le_one_of_le₀ (abs_le_W (fun j => D f j x) i) (by linarith)

lemma nu_lip {n : ℕ} (f : (Fin n → ℝ) → ℝ) (L : NNReal) (h : ∀ i, LipschitzWith L (D f i))
    (i : Fin n) : LipschitzWith ((1 + n) * L) (nu f i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h1 : ∀ i, |D f i x - D f i y| ≤ L * dist x y := fun i => (h i).dist_le_mul x y
  have h2 : |W f x - W f y| ≤ n * (L * dist x y) :=
    W_lip (fun j => D f j x) (fun j => D f j y) _ h1
  have wx := W_ge f x
  have wy := W_ge f y
  have e : nu f i x - nu f i y
      = ((D f i x - D f i y) - nu f i y * (W f x - W f y)) / W f x := by
    unfold nu
    field_simp
    ring
  rw [Real.dist_eq, e, abs_div, abs_of_pos (by linarith : 0 < W f x)]
  refine (div_le_self (abs_nonneg _) wx).trans ((abs_sub _ _).trans ?_)
  rw [abs_mul]
  have h3 : |nu f i y| * |W f x - W f y| ≤ 1 * (n * (L * dist x y)) :=
    mul_le_mul (nu_bound f i y) h2 (abs_nonneg _) zero_le_one
  push_cast
  linarith [h1 i]

lemma symm {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Differentiable ℝ f) {x : Fin n → ℝ}
    (hx : ∀ i, DifferentiableAt ℝ (D f i) x) (i j : Fin n) :
    D (D f j) i x = D (D f i) j x := by
  have e : fderiv ℝ f = fun y => ∑ k, D f k y • (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ) := by
    funext y
    refine ContinuousLinearMap.ext fun k => ?_
    have hk : k = ∑ i, k i • (Pi.single i 1 : Fin n → ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hk, map_sum]
    simp [D, mul_comm]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x := by
    rw [e]
    exact DifferentiableAt.fun_sum fun k _ => (hx k).smul_const _
  have hs := second_derivative_symmetric (fun y => (hf y).hasFDerivAt) hd.hasFDerivAt
    (Pi.single i 1) (Pi.single j 1)
  have ev : ∀ i j : Fin n, D (D f j) i x
      = fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
    intro i j
    have := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j 1 : Fin n → ℝ) x)).fderiv
    change fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x (Pi.single i 1) = _
    rw [this]
    simp
  rw [ev, ev, hs]

lemma D_nu {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hx : ∀ i, DifferentiableAt ℝ (D f i) x) (i : Fin n) :
    D (nu f i) i x = D (D f i) i x / W f x
      - (∑ j, D f i x * D f j x * D (D f j) i x) / W f x ^ 3 := by
  have wx := W_ge f x
  have w0 : W f x ≠ 0 := by linarith
  have hne : (1 + ∑ j, D f j x ^ 2) ≠ 0 := by linarith [sum_nonneg' fun j => D f j x]
  have hS : HasFDerivAt (fun y => 1 + ∑ j, D f j y ^ 2)
      (∑ j, (2 * D f j x) • fderiv ℝ (D f j) x) x := by
    refine HasFDerivAt.const_add _ (HasFDerivAt.fun_sum fun j _ => ?_)
    simpa using (hx j).hasFDerivAt.pow 2
  have hW : HasFDerivAt (W f)
      ((1 / (2 * W f x)) • ∑ j, (2 * D f j x) • fderiv ℝ (D f j) x) x := hS.sqrt hne
  have hI : HasFDerivAt (fun y => (W f y)⁻¹)
      ((-(W f x ^ 2)⁻¹) • ((1 / (2 * W f x)) • ∑ j, (2 * D f j x) • fderiv ℝ (D f j) x)) x :=
    (hasDerivAt_inv w0).comp_hasFDerivAt x hW
  have hn := (hx i).hasFDerivAt.mul hI
  have hn' : (D f i * fun y => (W f y)⁻¹) = nu f i := by
    funext y
    simp [nu, div_eq_mul_inv]
  rw [hn'] at hn
  have e1 : D (nu f i) i x = D (D f i) i x / W f x
      - D f i x * (1 / (2 * W f x) * ∑ j, 2 * D f j x * D (D f j) i x) / W f x ^ 2 := by
    change fderiv ℝ (nu f i) x (Pi.single i 1) = _
    rw [hn.fderiv]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    change _ * (_ * (_ * ∑ j, 2 * D f j x * D (D f j) i x)) + _ * D (D f i) i x = _
    ring
  have e2 : ∑ j, 2 * D f j x * D (D f j) i x = 2 * ∑ j, D f j x * D (D f j) i x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e3 : ∑ j, D f i x * D f j x * D (D f j) i x = D f i x * ∑ j, D f j x * D (D f j) i x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2, e3]
  field_simp

lemma quad {n : ℕ} (p : Fin n → ℝ) (A : Fin n → Fin n → ℝ) (L : ℝ) (hA : ∀ i j, |A i j| ≤ L) :
    |∑ i, ∑ j, p i * p j * A i j| ≤ n * L * ∑ i, p i ^ 2 := by
  have hs : ∀ i j, |p i * p j * A i j| ≤ (p i ^ 2 + p j ^ 2) / 2 * L := by
    intro i j
    rw [abs_mul]
    refine mul_le_mul ?_ (hA i j) (abs_nonneg _) (by positivity)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (p i + p j), sq_nonneg (p i - p j)]
  calc |∑ i, ∑ j, p i * p j * A i j| ≤ ∑ i, ∑ j, (p i ^ 2 + p j ^ 2) / 2 * L :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hs i j))
    _ = n * L * ∑ i, p i ^ 2 := by
        simp only [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        ring

end OMA_Helpers

open MeasureTheory OMA.S_mo_79657 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_79657.main := by
  intro n f L hf hL
  refine ⟨?_, ?_⟩
  · have hae : ∀ᵐ x : Fin n → ℝ, ∀ i, DifferentiableAt ℝ (D f i) x :=
      ae_all_iff.2 fun i => (hL i).ae_differentiableAt
    filter_upwards [hae] with x hx
    have hB : ∀ i j, |D (D f j) i x| ≤ L := fun i j => D_bound (hL j) i x
    have hH : H f x = (∑ i, D (D f i) i x) / W f x
          - (∑ i, ∑ j, D f i x * D f j x * D (D f j) i x) / W f x ^ 3 := by
      unfold H
      rw [Finset.sum_congr rfl fun i _ => D_nu hx i, Finset.sum_sub_distrib, Finset.sum_div,
        Finset.sum_div]
    refine ⟨hx, symm hf hx, hB, hH, ?_⟩
    have wx := W_ge f x
    have w0 : 0 < W f x := by linarith
    have hsq : W f x ^ 2 = 1 + ∑ j, D f j x ^ 2 :=
      Real.sq_sqrt (by linarith [sum_nonneg' fun j => D f j x])
    have hnL : (0 : ℝ) ≤ n * L := by positivity
    have q := quad (fun i => D f i x) (fun i j => D (D f j) i x) L hB
    have t : |∑ i, D (D f i) i x| ≤ n * L := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ => hB i i).trans ?_)
      simp
    have b1 : |(∑ i, D (D f i) i x) / W f x| ≤ n * L := by
      rw [abs_div, abs_of_pos w0]
      exact (div_le_self (abs_nonneg _) wx).trans t
    have b2 : |(∑ i, ∑ j, D f i x * D f j x * D (D f j) i x) / W f x ^ 3| ≤ n * L := by
      rw [abs_div, abs_of_pos (pow_pos w0 3), div_le_iff₀ (pow_pos w0 3)]
      refine q.trans (mul_le_mul_of_nonneg_left ?_ hnL)
      have : W f x ^ 2 ≤ W f x ^ 3 := pow_le_pow_right₀ wx (by norm_num)
      linarith
    rw [hH]
    refine (abs_sub _ _).trans ?_
    linarith
  · intro φ K hφ hc
    have h := fun i => ibp (nu_lip f L hL i) (nu_bound f i) hφ hc i
    rw [integral_finsetSum _ fun i _ => (h i).1]
    unfold H
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ => (h i).2.1, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => (h i).2.2
