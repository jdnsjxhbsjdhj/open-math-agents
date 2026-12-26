import OMAStatements.S_mo_186289
import Mathlib

open MvPolynomial Topology OMA.S_mo_186289

namespace Aux186289

variable {n : ℕ}

lemma smul_bound (c : ℂ) (L : (Fin n → ℂ) →L[ℝ] ℂ) : ‖c • L‖ ≤ ‖c‖ * ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [ContinuousLinearMap.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (L.le_opNorm y) (norm_nonneg _)

/-- size ‖z‖^k together with the corresponding bound for the derivative, near 0 and off 0 -/
def Ord (k : ℤ) (h : (Fin n → ℂ) → ℂ) : Prop :=
  ∃ C > 0, ∃ ε > 0, ∀ z, z ≠ 0 → ‖z‖ < ε → DifferentiableAt ℝ h z ∧ ‖h z‖ ≤ C * ‖z‖ ^ k ∧ ‖fderiv ℝ h z‖ ≤ C * ‖z‖ ^ (k - 1)

lemma Ord.congr {k : ℤ} {h h' : (Fin n → ℂ) → ℂ} (H : Ord k h) (e : ∀ z, z ≠ 0 → h z = h' z) : Ord k h' := by
  obtain ⟨C, hC, ε, hε, H⟩ := H
  refine ⟨C, hC, ε, hε, fun z hz hz' => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H z hz hz'
  have he : h' =ᶠ[𝓝 z] h := by
    filter_upwards [isOpen_ne.mem_nhds hz] with y hy using (e y hy).symm
  refine ⟨h1.congr_of_eventuallyEq he, e z hz ▸ h2, ?_⟩
  rw [Filter.EventuallyEq.fderiv_eq he]; exact h3

lemma Ord.mono {k l : ℤ} {h : (Fin n → ℂ) → ℂ} (H : Ord k h) (hl : l ≤ k) : Ord l h := by
  obtain ⟨C, hC, ε, hε, H⟩ := H
  refine ⟨C, hC, min ε 1, by positivity, fun z hz hz' => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H z hz (hz'.trans_le (min_le_left _ _))
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1' : ‖z‖ ≤ 1 := (hz'.trans_le (min_le_right _ _)).le
  refine ⟨h1, h2.trans ?_, h3.trans ?_⟩
  · exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ h0 h1' hl) hC.le
  · exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ h0 h1' (by omega)) hC.le

lemma Ord.const (c : ℂ) : Ord 0 (fun _ : Fin n → ℂ => c) := by
  refine ⟨‖c‖ + 1, by positivity, 1, one_pos, fun z hz _ => ⟨by fun_prop, by simp, ?_⟩⟩
  simp only [fderiv_fun_const, Pi.zero_apply, norm_zero]; positivity

lemma Ord.zero (k : ℤ) : Ord k (fun _ : Fin n → ℂ => 0) :=
  ⟨1, one_pos, 1, one_pos, fun z hz _ => ⟨by fun_prop, by simp; positivity, by simp; positivity⟩⟩

lemma Ord.coord (i : Fin n) : Ord 1 (fun z : Fin n → ℂ => z i) := by
  refine ⟨1, one_pos, 1, one_pos, fun z hz _ => ⟨by fun_prop, by simpa using norm_le_pi_norm z i, ?_⟩⟩
  have h1 : HasFDerivAt (fun z : Fin n → ℂ => z i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i) z :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i)
  rw [h1.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by simp) fun y => ?_
  simpa using norm_le_pi_norm y i

lemma Ord.add {k : ℤ} {h g : (Fin n → ℂ) → ℂ} (H : Ord k h) (G : Ord k g) : Ord k (fun z => h z + g z) := by
  obtain ⟨C, hC, ε, hε, H⟩ := H
  obtain ⟨D, hD, δ, hδ, G⟩ := G
  refine ⟨C + D, by positivity, min ε δ, by positivity, fun z hz hz' => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H z hz (hz'.trans_le (min_le_left _ _))
  obtain ⟨g1, g2, g3⟩ := G z hz (hz'.trans_le (min_le_right _ _))
  refine ⟨h1.add g1, ?_, ?_⟩
  · rw [add_mul]; exact (norm_add_le _ _).trans (add_le_add h2 g2)
  · rw [fderiv_fun_add h1 g1, add_mul]; exact (norm_add_le _ _).trans (add_le_add h3 g3)

lemma Ord.mul {k l : ℤ} {h g : (Fin n → ℂ) → ℂ} (H : Ord k h) (G : Ord l g) : Ord (k + l) (fun z => h z * g z) := by
  obtain ⟨C, hC, ε, hε, H⟩ := H
  obtain ⟨D, hD, δ, hδ, G⟩ := G
  refine ⟨2 * (C * D), by positivity, min ε δ, by positivity, fun z hz hz' => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H z hz (hz'.trans_le (min_le_left _ _))
  obtain ⟨g1, g2, g3⟩ := G z hz (hz'.trans_le (min_le_right _ _))
  have h0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  refine ⟨h1.mul g1, ?_, ?_⟩
  · rw [norm_mul, zpow_add₀ h0]
    calc _ ≤ (C * ‖z‖ ^ k) * (D * ‖z‖ ^ l) := mul_le_mul h2 g2 (norm_nonneg _) (by positivity)
      _ = C * D * (‖z‖ ^ k * ‖z‖ ^ l) := by ring
      _ ≤ _ := by nlinarith [show 0 ≤ C * D * (‖z‖ ^ k * ‖z‖ ^ l) by positivity]
  · rw [fderiv_fun_mul h1 g1]
    have e1 : ‖z‖ ^ (k + l - 1) = ‖z‖ ^ k * ‖z‖ ^ (l - 1) := by rw [← zpow_add₀ h0]; congr 1; ring
    have e2 : ‖z‖ ^ (k + l - 1) = ‖z‖ ^ l * ‖z‖ ^ (k - 1) := by rw [← zpow_add₀ h0]; congr 1; ring
    calc _ ≤ ‖h z‖ * ‖fderiv ℝ g z‖ + ‖g z‖ * ‖fderiv ℝ h z‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> exact smul_bound _ _
      _ ≤ (C * ‖z‖ ^ k) * (D * ‖z‖ ^ (l - 1)) + (D * ‖z‖ ^ l) * (C * ‖z‖ ^ (k - 1)) :=
          add_le_add (mul_le_mul h2 g3 (norm_nonneg _) (by positivity)) (mul_le_mul g2 h3 (norm_nonneg _) (by positivity))
      _ = C * D * (‖z‖ ^ k * ‖z‖ ^ (l - 1)) + C * D * (‖z‖ ^ l * ‖z‖ ^ (k - 1)) := by ring
      _ = _ := by rw [← e1, ← e2]; ring

lemma Ord.sum {ι : Type*} (s : Finset ι) {k : ℤ} {h : ι → (Fin n → ℂ) → ℂ} (H : ∀ i ∈ s, Ord k (h i)) :
    Ord k (fun z => ∑ i ∈ s, h i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Ord.zero k
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (H a (by simp)).add (ih fun i hi => H i (by simp [hi]))

lemma Ord.pow {k : ℤ} {h : (Fin n → ℂ) → ℂ} (H : Ord k h) (m : ℕ) : Ord (m * k) (fun z => h z ^ m) := by
  induction m with
  | zero => simpa using Ord.const 1
  | succ m ih =>
    simp only [pow_succ]
    convert ih.mul H using 1
    push_cast; ring

lemma Ord.conj {k : ℤ} {h : (Fin n → ℂ) → ℂ} (H : Ord k h) : Ord k (fun z => (starRingEnd ℂ) (h z)) := by
  obtain ⟨C, hC, ε, hε, H⟩ := H
  refine ⟨C, hC, ε, hε, fun z hz hz' => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H z hz hz'
  have hd : HasFDerivAt (fun z => (starRingEnd ℂ) (h z)) ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ h z)) z :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z h1.hasFDerivAt
  refine ⟨hd.differentiableAt, by simpa using h2, ?_⟩
  rw [hd.fderiv]
  refine le_trans (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_) h3
  simpa using (fderiv ℝ h z).le_opNorm y

lemma Ord.inv {k : ℤ} {h : (Fin n → ℂ) → ℂ} (H : Ord k h) {c : ℝ} (hc : 0 < c) (hl : ∀ z, z ≠ 0 → c * ‖z‖ ^ k ≤ ‖h z‖) :
    Ord (-k) (fun z => (h z)⁻¹) := by
  obtain ⟨C, hC, ε, hε, H⟩ := H
  refine ⟨c⁻¹ + C * (c⁻¹ * c⁻¹), by positivity, ε, hε, fun z hz hz' => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H z hz hz'
  have h0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have hp : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hb := hl z hz
  have hpos : 0 < ‖h z‖ := lt_of_lt_of_le (by positivity) hb
  have hne : h z ≠ 0 := norm_pos_iff.1 hpos
  have hi : ‖(h z)⁻¹‖ ≤ c⁻¹ * ‖z‖ ^ (-k) := by
    rw [norm_inv, zpow_neg, ← mul_inv]
    exact inv_anti₀ (by positivity) hb
  have hd : HasFDerivAt (fun z => (h z)⁻¹) ((-(h z ^ 2)⁻¹) • fderiv ℝ h z) z := by
    have := (hasDerivAt_inv hne).hasFDerivAt.restrictScalars ℝ |>.comp z h1.hasFDerivAt
    refine this.congr_fderiv ?_
    ext y; simp [mul_comm]
  refine ⟨hd.differentiableAt, hi.trans ?_, ?_⟩
  · gcongr; exact le_add_of_nonneg_right (by positivity)
  · rw [hd.fderiv]
    calc _ ≤ ‖(h z)⁻¹‖ * ‖(h z)⁻¹‖ * ‖fderiv ℝ h z‖ := by
          refine (smul_bound _ _).trans (le_of_eq ?_)
          rw [norm_neg, pow_two, mul_inv, norm_mul]
      _ ≤ (c⁻¹ * ‖z‖ ^ (-k)) * (c⁻¹ * ‖z‖ ^ (-k)) * (C * ‖z‖ ^ (k - 1)) := by gcongr
      _ = C * (c⁻¹ * c⁻¹) * ‖z‖ ^ (-k - 1) := by
          have : ‖z‖ ^ (-k - 1) = ‖z‖ ^ (-k) * ‖z‖ ^ (-k) * ‖z‖ ^ (k - 1) := by
            rw [← zpow_add₀ h0, ← zpow_add₀ h0]; congr 1; ring
          rw [this]; ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

/-- polynomial-valued functions whose k-th coefficient has order m - k + k e -/
def Gr (e m : ℤ) (q : (Fin n → ℂ) → Polynomial ℂ) : Prop := ∀ k : ℕ, Ord (m - k + k * e) (fun z => (q z).coeff k)

lemma Gr.mul {e m l : ℤ} {p q : (Fin n → ℂ) → Polynomial ℂ} (P : Gr e m p) (Q : Gr e l q) :
    Gr e (m + l) (fun z => p z * q z) := by
  intro k
  simp only [Polynomial.coeff_mul]
  refine Ord.sum _ fun x hx => ?_
  have hx : x.1 + x.2 = k := by simpa using hx
  convert (P x.1).mul (Q x.2) using 1
  rw [← hx]; push_cast; ring

lemma Gr.one (e : ℤ) : Gr (n := n) e 0 (fun _ => 1) := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using Ord.const 1
  · simp only [Polynomial.coeff_one, hk.ne', if_false]; exact Ord.zero _

lemma Gr.lin {e : ℤ} {v : (Fin n → ℂ) → Fin n → ℂ} (hv : ∀ i, Ord e (fun z => v z i)) (i : Fin n) :
    Gr e 1 (fun z => Polynomial.C (z i) + Polynomial.X * Polynomial.C (v z i)) := by
  intro k
  match k with
  | 0 => simpa using Ord.coord i
  | 1 => simpa using hv i
  | k + 2 =>
    have : ∀ z : Fin n → ℂ, (Polynomial.C (z i) + Polynomial.X * Polynomial.C (v z i)).coeff (k + 2) = 0 := by
      intro z; simp [Polynomial.coeff_C, Polynomial.coeff_X_mul]
    simp only [this]; exact Ord.zero _

noncomputable def line (P : MvPolynomial (Fin n) ℂ) (z v : Fin n → ℂ) : Polynomial ℂ :=
  aeval (fun i => Polynomial.C (z i) + Polynomial.X * Polynomial.C (v i)) P

lemma line_eval (P : MvPolynomial (Fin n) ℂ) (z v : Fin n → ℂ) (t : ℂ) :
    (line P z v).eval t = eval (fun i => z i + t * v i) P := by
  unfold line
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval_mul, hp]
    simp only [aeval_X, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, map_mul, eval_X]

lemma line_coeff (P : MvPolynomial (Fin n) ℂ) (z v : Fin n → ℂ) :
    (line P z v).coeff 0 = eval z P ∧ (line P z v).coeff 1 = ∑ i, v i * eval z (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [line, Polynomial.coeff_C]
  | add p q hp hq =>
    have : line (p + q) z v = line p z v + line q z v := by simp [line]
    rw [this]; simp [hp.1, hp.2, hq.1, hq.2, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have : line (p * X i) z v = line p z v * (Polynomial.C (z i) + Polynomial.X * Polynomial.C (v i)) := by simp [line]
    rw [this]
    constructor
    · simp [Polynomial.mul_coeff_zero, hp.1]
    · have h2 : (line p z v * (Polynomial.C (z i) + Polynomial.X * Polynomial.C (v i))).coeff 1 =
          (line p z v).coeff 1 * z i + (line p z v).coeff 0 * v i := by
        rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, ← mul_assoc, Polynomial.coeff_mul_C,
          Polynomial.coeff_mul_X]
      rw [h2, hp.1, hp.2, Finset.sum_mul]
      have h3 : ∀ j, v j * eval z (pderiv j (p * X i)) = v j * eval z (pderiv j p) * z i + (if j = i then eval z p * v i else 0) := by
        intro j
        rw [Derivation.leibniz, pderiv_X]
        by_cases hj : j = i
        · subst hj; simp; ring
        · simp [hj, Pi.single_apply, Ne.symm hj]; ring
      simp only [h3, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma Gr.pow {e m : ℤ} {p : (Fin n → ℂ) → Polynomial ℂ} (P : Gr e m p) (k : ℕ) : Gr e (k * m) (fun z => p z ^ k) := by
  induction k with
  | zero => simpa using Gr.one e
  | succ k ih =>
    simp only [pow_succ]
    convert ih.mul P using 1
    push_cast; ring

lemma Gr.prod {ι : Type*} (s : Finset ι) {e : ℤ} {m : ι → ℤ} {p : ι → (Fin n → ℂ) → Polynomial ℂ}
    (P : ∀ i, Gr e (m i) (p i)) : Gr e (∑ i ∈ s, m i) (fun z => ∏ i ∈ s, p i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Gr.one e
  | insert a s ha ih => simp only [Finset.prod_insert ha, Finset.sum_insert ha]; exact (P a).mul ih

lemma Gr.line {P : MvPolynomial (Fin n) ℂ} {d : ℕ} (hP : P.IsHomogeneous d) {e : ℤ} {v : (Fin n → ℂ) → Fin n → ℂ}
    (hv : ∀ i, Ord e (fun z => v z i)) : Gr e d (fun z => line P z (v z)) := by
  intro k
  have h1 : ∀ z, (Aux186289.line P z (v z)).coeff k = ∑ m ∈ P.support, P.coeff m *
      (∏ i, (Polynomial.C (z i) + Polynomial.X * Polynomial.C (v z i)) ^ m i).coeff k := by
    intro z
    rw [Aux186289.line, aeval_def, eval₂_eq', Polynomial.finset_sum_coeff]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
  simp only [h1]
  refine Ord.sum _ fun m hm => ?_
  have hd : ∑ i, (m i : ℤ) * 1 = d := by
    have := hP (mem_support_iff.1 hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at this ⊢
    exact_mod_cast this
  have h2 := (Ord.const (n := n) (P.coeff m)).mul ((Gr.prod Finset.univ fun i => (Gr.lin hv i).pow (m i)) k)
  rw [hd] at h2
  simpa using h2

lemma Ord.hom {P : MvPolynomial (Fin n) ℂ} {d : ℕ} (hP : P.IsHomogeneous d) : Ord d (fun z => eval z P) := by
  have := Gr.line hP (e := 0) (v := fun _ _ => 0) (fun i => Ord.zero 0) 0
  simp only [(line_coeff P _ _).1] at this
  simpa using this

lemma eval_hom {P : MvPolynomial (Fin n) ℂ} {d : ℕ} (hP : P.IsHomogeneous d) (c : ℂ) (z : Fin n → ℂ) :
    eval (c • z) P = c ^ d * eval z P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : ∑ i, m i = d := by
    have := hP (mem_support_iff.1 hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, hd]; ring

lemma lower {ι : Type*} [Fintype ι] {P : ι → MvPolynomial (Fin n) ℂ} {d : ℕ} (hP : ∀ i, (P i).IsHomogeneous d)
    (hz : ∀ z : Fin n → ℂ, z ≠ 0 → ∃ i, eval z (P i) ≠ 0) :
    ∃ c > 0, ∀ z, z ≠ 0 → c * ‖z‖ ^ ((2 * d : ℕ) : ℤ) ≤ ∑ i, ‖eval z (P i)‖ ^ 2 := by
  have hcont : Continuous fun z : Fin n → ℂ => ∑ i, ‖eval z (P i)‖ ^ 2 := by
    refine continuous_finset_sum _ fun i _ => ((MvPolynomial.continuous_eval (P i)).norm.pow 2)
  have hsc : ∀ z : Fin n → ℂ, z ≠ 0 → ∑ i, ‖eval z (P i)‖ ^ 2 =
      ‖z‖ ^ (2 * d) * ∑ i, ‖eval (((‖z‖⁻¹ : ℝ) : ℂ) • z) (P i)‖ ^ 2 := by
    intro z hz
    have h0 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : z = (‖z‖ : ℂ) • ((((‖z‖⁻¹ : ℝ) : ℂ)) • z) := by
      rw [smul_smul]; push_cast; rw [mul_inv_cancel₀ h0, one_smul]
    have h2 : eval z (P i) = (‖z‖ : ℂ) ^ d * eval ((((‖z‖⁻¹ : ℝ) : ℂ)) • z) (P i) := by
      conv_lhs => rw [h1]
      exact eval_hom (hP i) _ _
    rw [h2, norm_mul, norm_pow, Complex.norm_real, norm_norm, mul_pow, ← pow_mul, mul_comm d 2]
  rcases (Metric.sphere (0 : Fin n → ℂ) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun z hz => ?_⟩
    exfalso
    have : ((‖z‖⁻¹ : ℝ) : ℂ) • z ∈ Metric.sphere (0 : Fin n → ℂ) 1 := by
      simp [norm_smul, norm_ne_zero_iff.2 hz]
    rw [he] at this; exact this
  · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).exists_isMinOn hne hcont.continuousOn
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    obtain ⟨i, hi⟩ := hz u hu0
    refine ⟨∑ i, ‖eval u (P i)‖ ^ 2, ?_, fun z hz => ?_⟩
    · exact Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩
    · rw [hsc z hz, zpow_natCast, mul_comm]
      refine mul_le_mul_of_nonneg_left (hmin ?_) (by positivity)
      simp [norm_smul, norm_ne_zero_iff.2 hz]

lemma exists_Lam (D : ℕ) : ∃ Λ : (Fin D → ℂ) → ℂ, ContDiffAt ℝ 1 Λ 0 ∧
    ∀ᶠ c in 𝓝 (0 : Fin D → ℂ), Λ c + ∑ j, c j * Λ c ^ (j.1 + 2) = 1 := by
  let Ψ : (Fin D → ℂ) × ℂ → (Fin D → ℂ) × ℂ := fun x => (x.1, x.2 + ∑ j, x.1 j * x.2 ^ (j.1 + 2))
  have hΨ : ContDiff ℝ 1 Ψ := by
    refine contDiff_fst.prodMk (contDiff_snd.add (ContDiff.sum fun j _ => ?_))
    exact ((contDiff_apply ℝ ℂ j).comp contDiff_fst).mul (contDiff_snd.pow _)
  let S : (Fin D → ℂ) →L[ℝ] ℂ := ∑ j, ContinuousLinearMap.proj j
  let A : ((Fin D → ℂ) × ℂ) ≃L[ℝ] ((Fin D → ℂ) × ℂ) :=
    ContinuousLinearEquiv.equivOfInverse
      ((ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.snd ℝ _ _ + S.comp (ContinuousLinearMap.fst ℝ _ _)))
      ((ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.snd ℝ _ _ - S.comp (ContinuousLinearMap.fst ℝ _ _)))
      (fun x => by ext <;> simp) (fun x => by ext <;> simp)
  have hd : HasFDerivAt Ψ (A : ((Fin D → ℂ) × ℂ) →L[ℝ] ((Fin D → ℂ) × ℂ)) (0, 1) := by
    have h1 : ∀ j : Fin D, HasFDerivAt (fun x : (Fin D → ℂ) × ℂ => x.1 j * x.2 ^ (j.1 + 2))
        ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ (Fin D → ℂ) ℂ)) (0, 1) := by
      intro j
      have a1 : HasFDerivAt (fun x : (Fin D → ℂ) × ℂ => x.1 j)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D => ℂ) j).comp (ContinuousLinearMap.fst ℝ (Fin D → ℂ) ℂ)) (0, 1) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D => ℂ) j).comp
          (ContinuousLinearMap.fst ℝ (Fin D → ℂ) ℂ)).hasFDerivAt
      have a2 : DifferentiableAt ℝ (fun x : (Fin D → ℂ) × ℂ => x.2 ^ (j.1 + 2)) (0, 1) := by fun_prop
      refine (a1.mul a2.hasFDerivAt).congr_fderiv ?_
      ext y <;> simp
    have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : Fin D → ℂ), (1 : ℂ)))).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : Fin D → ℂ), (1 : ℂ)))).add (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => h1 j))
    refine h2.congr_fderiv ?_
    ext y <;> simp [A, S]
  have hΨa : ContDiffAt ℝ 1 Ψ (0, 1) := hΨ.contDiffAt
  have hval : Ψ (0, 1) = (0, 1) := by simp [Ψ]
  let e := hΨa.toOpenPartialHomeomorph Ψ hd one_ne_zero
  have hinv : ContDiffAt ℝ 1 (hΨa.localInverse hd one_ne_zero) (0, 1) := by
    have := hΨa.to_localInverse hd one_ne_zero
    rwa [hval] at this
  refine ⟨fun c => (hΨa.localInverse hd one_ne_zero (c, 1)).2, ?_, ?_⟩
  · exact contDiffAt_snd.comp _ (hinv.comp (0 : Fin D → ℂ) (f := fun c => (c, (1 : ℂ))) (by fun_prop))
  · have h3 : ∀ᶠ y in 𝓝 ((0 : Fin D → ℂ), (1 : ℂ)), Ψ (hΨa.localInverse hd one_ne_zero y) = y := by
      have := (hΨa.hasStrictFDerivAt' hd one_ne_zero).eventually_right_inverse
      rwa [hval] at this
    have h4 : Filter.Tendsto (fun c : Fin D → ℂ => (c, (1 : ℂ))) (𝓝 0) (𝓝 (0, 1)) :=
      (Continuous.prodMk_left (1 : ℂ)).tendsto _
    filter_upwards [h4.eventually h3] with c hc
    have e1 := congrArg Prod.fst hc
    have e2 := congrArg Prod.snd hc
    simp only [Ψ] at e1 e2
    rw [e1] at e2
    exact e2

lemma Ord.uniform {ι : Type*} [Fintype ι] {k : ℤ} {h : ι → (Fin n → ℂ) → ℂ} (H : ∀ i, Ord k (h i)) :
    ∃ C > 0, ∃ ε > 0, ∀ z, z ≠ 0 → ‖z‖ < ε → ∀ i,
      DifferentiableAt ℝ (h i) z ∧ ‖h i z‖ ≤ C * ‖z‖ ^ k ∧ ‖fderiv ℝ (h i) z‖ ≤ C * ‖z‖ ^ (k - 1) := by
  classical
  choose C hC ε hε H using H
  have hle : ∀ i, C i ≤ ∑ i, C i + 1 := fun i =>
    (Finset.single_le_sum (fun j _ => (hC j).le) (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ i, δ ≤ ε i := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨1, one_pos, fun i => (h.false i).elim⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty ε, (Finset.lt_inf'_iff _).2 fun i _ => hε i,
        fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  refine ⟨∑ i, C i + 1, add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => (hC i).le) one_pos, δ, hδ,
    fun z hz hz' i => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H i z hz (hz'.trans_le (hδ' i))
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (hle i) (by positivity)),
    h3.trans (mul_le_mul_of_nonneg_right (hle i) (by positivity))⟩

lemma Ord.comp {D : ℕ} {Λ : (Fin D → ℂ) → ℂ} (hΛ : ContDiffAt ℝ 1 Λ 0) {c : Fin D → (Fin n → ℂ) → ℂ}
    (hc : ∀ j, Ord 1 (c j)) : Ord 0 (fun z => Λ (fun j => c j z)) := by
  obtain ⟨C, hC, ε, hε, H⟩ := Ord.uniform hc
  have h1 : ∀ᶠ y in 𝓝 (0 : Fin D → ℂ), DifferentiableAt ℝ Λ y :=
    (hΛ.eventually (by simp)).mono fun y hy => hy.differentiableAt one_ne_zero
  have h2 : ContinuousAt (fun y => ‖Λ y‖) 0 := hΛ.continuousAt.norm
  have h3 : ContinuousAt (fun y => ‖fderiv ℝ Λ y‖) 0 := (hΛ.fderiv_right (m := 0) (by simp)).continuousAt.norm
  have h2' := h2.eventually (gt_mem_nhds (lt_add_one ‖Λ 0‖))
  have h3' := h3.eventually (gt_mem_nhds (lt_add_one ‖fderiv ℝ Λ 0‖))
  obtain ⟨δ, hδ, hB⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2'.and h3'))
  refine ⟨‖Λ 0‖ + 1 + (‖fderiv ℝ Λ 0‖ + 1) * C, by positivity, min (min ε (δ / C)) 1, by positivity, fun z hz hz' => ?_⟩
  have hH := H z hz (hz'.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hsmall : dist (fun j => c j z) 0 < δ := by
    rw [dist_zero_right, pi_norm_lt_iff hδ]
    intro j
    refine lt_of_le_of_lt (hH j).2.1 ?_
    rw [zpow_one, mul_comm]
    exact (lt_div_iff₀ hC).1 (hz'.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨b1, b2, b3⟩ := hB hsmall
  have hcd : HasFDerivAt (fun z => fun j => c j z) (ContinuousLinearMap.pi fun j => fderiv ℝ (c j) z) z :=
    hasFDerivAt_pi.2 fun j => (hH j).1.hasFDerivAt
  have hcomp := b1.hasFDerivAt.comp z hcd
  refine ⟨hcomp.differentiableAt, ?_, ?_⟩
  · rw [zpow_zero, mul_one]; exact b2.le.trans (le_add_of_nonneg_right (by positivity))
  · have h4 : ‖ContinuousLinearMap.pi fun j => fderiv ℝ (c j) z‖ ≤ C := by
      refine ContinuousLinearMap.opNorm_le_bound _ hC.le fun y => ?_
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      refine ((fderiv ℝ (c j) z).le_opNorm y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      simpa using (hH j).2.2
    have h5 : ‖fderiv ℝ (fun z => Λ (fun j => c j z)) z‖ ≤ (‖fderiv ℝ Λ 0‖ + 1) * C := by
      have : fderiv ℝ (fun z => Λ (fun j => c j z)) z = _ := hcomp.fderiv
      rw [this]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul b3.le h4 (norm_nonneg _) (by positivity))
    refine h5.trans ?_
    have h6 : 1 ≤ ‖z‖ ^ ((0 : ℤ) - 1) := by
      rw [zero_sub, zpow_neg_one]
      exact (one_le_inv₀ h0).2 (hz'.trans_le (min_le_right _ _)).le
    calc (‖fderiv ℝ Λ 0‖ + 1) * C ≤ ‖Λ 0‖ + 1 + (‖fderiv ℝ Λ 0‖ + 1) * C := le_add_of_nonneg_left (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h6

lemma strict_of_ord {w : (Fin n → ℂ) → Fin n → ℂ} (hw : ∀ i, Ord 2 (fun z => w z i)) (h0 : w 0 = 0) :
    HasStrictFDerivAt w (0 : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) 0 := by
  rw [hasStrictFDerivAt_pi']
  intro i
  rw [ContinuousLinearMap.comp_zero]
  obtain ⟨C, hC, ε, hε, H⟩ := hw i
  have hz : HasFDerivAt (fun z => w z i) (0 : (Fin n → ℂ) →L[ℝ] ℂ) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hb : (fun z : Fin n → ℂ => w (0 + z) i - w 0 i - (0 : (Fin n → ℂ) →L[ℝ] ℂ) z) =O[𝓝 0] fun z => ‖z‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound C ?_
      filter_upwards [Metric.ball_mem_nhds 0 hε] with z hz
      by_cases h : z = 0
      · subst h; simp [h0]
      · have := (H z h (by simpa using hz)).2.1
        simpa [h0] using this
    exact hb.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  have hd : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), HasFDerivAt (fun z => w z i) (fderiv ℝ (fun z => w z i) z) z := by
    filter_upwards [Metric.ball_mem_nhds 0 hε] with z hz'
    by_cases h : z = 0
    · subst h; exact hz.differentiableAt.hasFDerivAt
    · exact (H z h (by simpa using hz')).1.hasFDerivAt
  have hc : ContinuousAt (fun z => fderiv ℝ (fun z => w z i) z) 0 := by
    rw [Metric.continuousAt_iff]
    intro δ hδ
    refine ⟨min ε (δ / C), by positivity, fun {z} hz' => ?_⟩
    rw [hz.fderiv, dist_zero_right]
    rw [dist_zero_right] at hz'
    by_cases h : z = 0
    · subst h; rw [hz.fderiv]; simpa using hδ
    · refine lt_of_le_of_lt (H z h (hz'.trans_le (min_le_left _ _))).2.2 ?_
      norm_num
      rw [mul_comm]
      exact (lt_div_iff₀ hC).1 (hz'.trans_le (min_le_right _ _))
  have := hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt hd hc
  rwa [hz.fderiv] at this

lemma key {P g : MvPolynomial (Fin n) ℂ} {d : ℕ} (hd : 1 ≤ d) (hP : P.IsHomogeneous d)
    (hiso : ∀ v : Fin n → ℂ, v ≠ 0 → ∃ i, eval v (pderiv i P) ≠ 0) (hg : Ord ((d : ℤ) + 1) (fun z => eval z g))
    (hg0 : eval 0 g = 0) :
    ∃ w : (Fin n → ℂ) → Fin n → ℂ, (∀ i, Ord 2 (fun z => w z i)) ∧ w 0 = 0 ∧
      ∃ ε > 0, ∀ z, ‖z‖ < ε → eval (z + w z) P = eval z P + eval z g := by
  have hdP : ∀ i, (pderiv i P).IsHomogeneous (d - 1) := fun i => hP.pderiv
  have hdz : ((d - 1 : ℕ) : ℤ) = d - 1 := by omega
  obtain ⟨c0, hc0, hlow⟩ := lower hdP hiso
  let N : (Fin n → ℂ) → ℂ := fun z => ∑ i, eval z (pderiv i P) * (starRingEnd ℂ) (eval z (pderiv i P))
  have hNval : ∀ z, N z = ((∑ i, ‖eval z (pderiv i P)‖ ^ 2 : ℝ) : ℂ) := by
    intro z; simp only [N, Complex.mul_conj']; push_cast; rfl
  have hN : Ord ((2 * (d - 1) : ℕ) : ℤ) N := by
    refine Ord.sum _ fun i _ => ?_
    convert (Ord.hom (hdP i)).mul (Ord.hom (hdP i)).conj using 1
    push_cast; ring
  have hNlow : ∀ z, z ≠ 0 → c0 * ‖z‖ ^ ((2 * (d - 1) : ℕ) : ℤ) ≤ ‖N z‖ := by
    intro z hz
    rw [hNval, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
    exact hlow z hz
  have hNi := hN.inv hc0 hNlow
  let v : (Fin n → ℂ) → Fin n → ℂ := fun z i => (starRingEnd ℂ) (eval z (pderiv i P)) * (N z)⁻¹
  have hv : ∀ i, Ord (1 - (d : ℤ)) (fun z => v z i) := by
    intro i
    convert (Ord.hom (hdP i)).conj.mul hNi using 1
    push_cast; rw [hdz]; ring
  have hv1 : ∀ z, z ≠ 0 → (line P z (v z)).coeff 1 = 1 := by
    intro z hz
    have hne : N z ≠ 0 := by
      have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz
      exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hNlow z hz))
    rw [(line_coeff P _ _).2]
    calc _ = (N z) * (N z)⁻¹ := by
          simp only [N, v, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 1 := mul_inv_cancel₀ hne
  let c : Fin d → (Fin n → ℂ) → ℂ := fun j z => eval z g ^ (j.1 + 1) * (line P z (v z)).coeff (j.1 + 2)
  have hc : ∀ j, Ord 1 (c j) := by
    intro j
    have := (hg.pow (j.1 + 1)).mul (Gr.line hP hv (j.1 + 2))
    refine this.mono ?_
    push_cast
    have : ((j.1 : ℤ) + 1) * (d + 1) + (d - (j.1 + 2) + (j.1 + 2) * (1 - d)) = j.1 + 1 := by ring
    rw [this]; omega
  obtain ⟨Λ, hΛ, hΛeq⟩ := exists_Lam d
  have hΛo := Ord.comp hΛ hc
  let w : (Fin n → ℂ) → Fin n → ℂ := fun z i => (Λ (fun j => c j z) * eval z g) * v z i
  refine ⟨w, fun i => ?_, ?_, ?_⟩
  · convert (hΛo.mul hg).mul (hv i) using 1; ring
  · ext i; simp only [w, hg0, mul_zero, zero_mul, Pi.zero_apply]
  · obtain ⟨C, hC, ε, hε, H⟩ := Ord.uniform hc
    obtain ⟨δ, hδ, hB⟩ := Metric.eventually_nhds_iff.1 hΛeq
    refine ⟨min ε (δ / C), by positivity, fun z hz' => ?_⟩
    by_cases hz : z = 0
    · subst hz
      have : w 0 = 0 := by ext i; simp only [w, hg0, mul_zero, zero_mul, Pi.zero_apply]
      rw [this, add_zero, hg0, add_zero]
    have hsmall : dist (fun j => c j z) 0 < δ := by
      rw [dist_zero_right, pi_norm_lt_iff hδ]
      intro j
      refine lt_of_le_of_lt (H z hz (hz'.trans_le (min_le_left _ _)) j).2.1 ?_
      rw [zpow_one, mul_comm]
      exact (lt_div_iff₀ hC).1 (hz'.trans_le (min_le_right _ _))
    have he := hB hsmall
    generalize hL : Λ (fun j => c j z) = L at he
    have h1 : eval (z + w z) P = (line P z (v z)).eval (L * eval z g) := by
      rw [line_eval]; congr 1; congr 1
      ext i; simp only [w, Pi.add_apply, hL]
    have hdeg : (line P z (v z)).natDegree < d + 1 + 1 := by
      have : (line P z (v z)).natDegree ≤ d * 1 := by
        refine aeval_natDegree_le P hP.totalDegree_le _ fun i => ?_
        compute_degree
      omega
    rw [h1, Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range,
      zero_add, hv1 z hz, (line_coeff P _ _).1]
    have h2 : ∑ j : Fin d, (line P z (v z)).coeff (j.1 + 1 + 1) * (L * eval z g) ^ (j.1 + 1 + 1) =
        eval z g * ∑ j : Fin d, c j z * L ^ (j.1 + 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [c]; ring
    rw [h2]
    linear_combination (eval z g) * he

lemma local_form {F P : MvPolynomial (Fin n) ℂ} {d : ℕ} (hd : 1 ≤ d) (hP0 : P ≠ 0) (hP : P = homogeneousComponent d F)
    (hlow : ∀ k < d, homogeneousComponent k F = 0) (hiso : ∀ v : Fin n → ℂ, v ≠ 0 → ∃ i, eval v (pderiv i P) ≠ 0) :
    ∃ e : OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ), 0 ∈ e.source ∧ e 0 = 0 ∧
      ∀ x ∈ e.source, eval (e x) P = eval x F := by
  have hPh : P.IsHomogeneous d := hP ▸ homogeneousComponent_isHomogeneous d F
  have hmem : d ∈ Finset.range (F.totalDegree + 1) := by
    rw [Finset.mem_range]
    by_contra hcon
    exact hP0 (hP.trans (homogeneousComponent_eq_zero _ _ (by omega)))
  let g := ∑ i ∈ (Finset.range (F.totalDegree + 1)).erase d, homogeneousComponent i F
  have hF : P + g = F := by
    have h1 := sum_homogeneousComponent F
    rw [← Finset.add_sum_erase _ (fun i => homogeneousComponent i F) hmem, ← hP] at h1
    exact h1
  have hgt : ∀ i ∈ (Finset.range (F.totalDegree + 1)).erase d, i < d ∨ d + 1 ≤ i := by
    intro i hi; have := (Finset.mem_erase.1 hi).1; omega
  have hg : Ord ((d : ℤ) + 1) (fun z => eval z g) := by
    simp only [g, map_sum]
    refine Ord.sum _ fun i hi => ?_
    rcases hgt i hi with h | h
    · simp only [hlow i h, map_zero]; exact Ord.zero _
    · exact (Ord.hom (homogeneousComponent_isHomogeneous i F)).mono (by exact_mod_cast h)
  have hg0 : eval 0 g = 0 := by
    simp only [g, map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rcases hgt i hi with h | h
    · rw [hlow i h, map_zero]
    · have := eval_hom (homogeneousComponent_isHomogeneous i F) 0 0
      rwa [zero_smul, zero_pow (by omega), zero_mul] at this
  obtain ⟨w, hw, hw0, ε, hε, hE⟩ := key hd hPh hiso hg hg0
  have hs : HasStrictFDerivAt (fun z => z + w z) ((ContinuousLinearEquiv.refl ℝ (Fin n → ℂ) : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ))) 0 := by
    refine ((hasStrictFDerivAt_id (𝕜 := ℝ) (0 : Fin n → ℂ)).add (strict_of_ord hw hw0)).congr_fderiv ?_
    ext; simp
  refine ⟨(hs.toOpenPartialHomeomorph _).restrOpen (Metric.ball 0 ε) Metric.isOpen_ball, ?_, ?_, ?_⟩
  · exact ⟨hs.mem_toOpenPartialHomeomorph_source, Metric.mem_ball_self hε⟩
  · change (0 : Fin n → ℂ) + w 0 = 0; rw [hw0, add_zero]
  · intro x hx
    have hx2 : ‖x‖ < ε := by simpa using hx.2
    change eval (x + w x) P = _
    rw [hE x hx2, ← hF, map_add]

end Aux186289

theorem OMA.solution : type_of% @OMA.S_mo_186289.main := by
  intro n d f h p hh hiso
  obtain ⟨hd, h0, hP, hlow⟩ := hh
  obtain ⟨e, he0, he1, he2⟩ := Aux186289.local_form hd h0 hP hlow hiso
  let T : (Fin n → ℂ) ≃ₜ (Fin n → ℂ) := Homeomorph.addRight (-p)
  have hT : ∀ x, T x = x - p := fun x => (sub_eq_add_neg x p).symm
  have key : ∀ x ∈ (T.toOpenPartialHomeomorph.trans e).source, eval ((T.toOpenPartialHomeomorph.trans e) x) h = eval x f := by
    intro x hx
    have hx' : T x ∈ e.source := by simpa using hx
    change eval (e (T x)) h = _
    rw [he2 _ hx', hT, taylorAt, aeval_def, eval_eval₂]
    have : (eval (x - p)).comp (algebraMap ℂ (MvPolynomial (Fin n) ℂ)) = RingHom.id ℂ := by ext <;> simp
    rw [this]
    simp [eval₂_id]
  refine ⟨T.toOpenPartialHomeomorph.trans e, ?_, ?_, key, ?_⟩
  · simpa [hT] using he0
  · change e (T p) = 0
    rw [hT, sub_self, he1]
  · intro x hx
    change eval _ h = 0 ↔ eval x f = 0
    rw [key x hx]
