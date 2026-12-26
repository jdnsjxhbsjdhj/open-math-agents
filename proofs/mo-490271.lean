import OMAStatements.S_mo_490271

namespace OMA.P_mo_490271

open OMA.S_mo_490271 MeasureTheory

variable {n : ℕ}

abbrev Tensor (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℂ

def del (i j : Fin n) : ℂ := if i = j then 1 else 0

/-- The squared norm of a tensor. -/
noncomputable def nsq (R : Tensor n) : ℝ := ∑ i, ∑ j, ∑ k, ∑ l, Complex.normSq (R i j k l)

lemma model_eq (lam : ℝ) (i j k l : Fin n) :
    modelCurvature n lam i j k l = (lam / (n + 1) : ℂ) * (del i j * del k l + del i l * del k j) := rfl

lemma del_symm (i j : Fin n) : del i j = del j i := by simp only [del, eq_comm]

lemma conj_del (i j : Fin n) : starRingEnd ℂ (del i j) = del i j := by unfold del; split_ifs <;> simp

lemma sum_del (f : Fin n → ℂ) (i : Fin n) : ∑ j, del i j * f j = f i := by simp [del]

lemma sum_del' (f : Fin n → ℂ) (i : Fin n) : ∑ j, del j i * f j = f i := by simp [del]

lemma np (n : ℕ) : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n

lemma model_kaehler (n : ℕ) (lam : ℝ) : IsKaehlerCurvature (modelCurvature n lam) where
  symm_left i j k l := by simp only [model_eq]; ring
  symm_right i j k l := by simp only [model_eq]; ring
  conj_symm i j k l := by
    simp only [model_eq, map_mul, map_add, map_div₀, conj_del, Complex.conj_ofReal, map_natCast, map_one]
    rw [del_symm i j, del_symm k l, del_symm i l, del_symm k j]; ring

lemma model_einstein (n : ℕ) (lam : ℝ) : IsEinstein lam (modelCurvature n lam) := by
  intro k l
  have h1 : ricci (modelCurvature n lam) k l = (lam / (n + 1) : ℂ) * (∑ i : Fin n, del i i * del k l + ∑ i : Fin n, del i l * del k i) := by
    simp only [ricci, model_eq]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
  have h2 : ∑ i : Fin n, del i i * del k l = n * del k l := by
    rw [← Finset.sum_mul]; simp [del]
  rw [h1, h2, sum_del' (fun i => del k i) l]
  have h3 := np n
  change _ = if k = l then (lam : ℂ) else 0
  have h4 : (if k = l then (lam : ℂ) else 0) = lam * del k l := by unfold del; split_ifs <;> simp
  rw [h4]; field_simp

lemma ricci_eq {lam : ℝ} {R : Tensor n} (h : IsEinstein lam R) : ricci R = fun k l => (lam : ℂ) * del k l := by
  funext k l; rw [h k l]; unfold del; split_ifs <;> simp

lemma wedge_ricci {lam : ℝ} {R : Tensor n} (h : IsEinstein lam R) :
    wedge (ricci R) (ricci R) = (lam : ℂ) ^ 2 * (n ^ 2 - n) := by
  rw [ricci_eq h]
  have h1 : ∀ k l : Fin n, (lam : ℂ) * del k k * (lam * del l l) - lam * del k l * (lam * del l k)
      = (lam : ℂ) ^ 2 * (1 - del k l) := by
    intro k l; unfold del; by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl]; ring
  simp only [wedge, h1]
  have h2 : ∀ k : Fin n, ∑ l, (lam : ℂ) ^ 2 * (1 - del k l) = (lam : ℂ) ^ 2 * (n - 1) := by
    intro k; rw [← Finset.mul_sum, Finset.sum_sub_distrib]; simp [del]
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The trace of the squared curvature matrix. -/
lemma trace_sq {lam : ℝ} {R : Tensor n} (hK : IsKaehlerCurvature R) (h : IsEinstein lam R) :
    ∑ i, ∑ j, wedge (R i j) (R j i) = (lam : ℂ) ^ 2 * n - (nsq R : ℂ) := by
  have h1 : ∀ i j, wedge (R i j) (R j i) = (lam * del i j) * (lam * del j i)
      - ∑ k, ∑ l, (Complex.normSq (R i j k l) : ℂ) := by
    intro i j
    have tr : ∀ i j, ∑ k, R i j k k = lam * del i j := by
      intro i j
      have h2 := congrFun (congrFun (ricci_eq h) i) j
      rw [← h2]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hK.symm_left, hK.symm_right]
    rw [← tr i j, ← tr j i, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Complex.mul_conj, hK.conj_symm]
  simp only [h1, Finset.sum_sub_distrib]
  congr 1
  · have h2 : ∀ i j : Fin n, (lam : ℂ) * del i j * (lam * del j i) = del i j * lam ^ 2 := by
      intro i j; unfold del; by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]
    simp only [h2, sum_del (fun _ => (lam : ℂ) ^ 2)]
    simp; ring
  · simp only [nsq]; push_cast; rfl

/-- The distance to the model curvature. -/
lemma nsq_sub {lam : ℝ} {R : Tensor n} (hK : IsKaehlerCurvature R) (h : IsEinstein lam R) :
    nsq (fun i j k l => R i j k l - modelCurvature n lam i j k l) = nsq R - 2 * n * lam ^ 2 / (n + 1) := by
  have pair : ∀ S : Tensor n, IsKaehlerCurvature S → IsEinstein lam S →
      ∑ i, ∑ j, ∑ k, ∑ l, S i j k l * modelCurvature n lam i j k l = (2 * n * lam ^ 2 / (n + 1) : ℂ) := by
    intro S hS hE
    have tr : ∀ i j, ∑ k, S i j k k = lam * del i j := by
      intro i j
      rw [← congrFun (congrFun (ricci_eq hE) i) j]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hS.symm_left, hS.symm_right]
    have tr' : ∀ i j, ∑ k, S i k k j = lam * del i j := by
      intro i j
      rw [← tr i j]
      exact Finset.sum_congr rfl fun k _ => hS.symm_right _ _ _ _
    have e1 : ∀ i j k, ∑ l, S i j k l * modelCurvature n lam i j k l
        = (lam / (n + 1) : ℂ) * (del i j * S i j k k + del k j * S i j k i) := by
      intro i j k
      rw [← sum_del (fun l => S i j k l) k, ← sum_del (fun l => S i j k l) i, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [model_eq]; ring
    have e2 : ∀ i j, ∑ k, ∑ l, S i j k l * modelCurvature n lam i j k l
        = (lam / (n + 1) : ℂ) * (del i j * (lam * del i j) + S i j j i) := by
      intro i j
      simp only [e1]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, tr, sum_del' (fun k => S i j k i) j]
    have e3 : ∀ i, ∑ j, ∑ k, ∑ l, S i j k l * modelCurvature n lam i j k l
        = (lam / (n + 1) : ℂ) * (2 * lam) := by
      intro i
      simp only [e2]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_del (fun j => (lam : ℂ) * del i j) i, tr' i i]
      have : del i i = 1 := if_pos rfl
      rw [this]; ring
    simp only [e3]
    simp; ring
  have mconj : ∀ i j k l, starRingEnd ℂ (modelCurvature n lam i j k l) = modelCurvature n lam i j k l := by
    intro i j k l
    simp only [model_eq, map_mul, map_add, map_div₀, conj_del, Complex.conj_ofReal, map_natCast, map_one]
  have p1 := pair R hK h
  have p2 := pair _ (model_kaehler n lam) (model_einstein n lam)
  have p3 := congrArg (starRingEnd ℂ) p1
  simp only [map_sum, map_mul, mconj, map_div₀, map_add, map_pow, map_one, map_natCast, map_ofNat, Complex.conj_ofReal] at p3
  have key : ((nsq (fun i j k l => R i j k l - modelCurvature n lam i j k l) : ℝ) : ℂ)
      = ((nsq R - 2 * n * lam ^ 2 / (n + 1) : ℝ) : ℂ) := by
    have e : ∀ i j k l, (Complex.normSq (R i j k l - modelCurvature n lam i j k l) : ℂ)
        = Complex.normSq (R i j k l) - R i j k l * modelCurvature n lam i j k l
          - starRingEnd ℂ (R i j k l) * modelCurvature n lam i j k l
          + modelCurvature n lam i j k l * modelCurvature n lam i j k l := by
      intro i j k l
      rw [← Complex.mul_conj, ← Complex.mul_conj, map_sub, mconj]; ring
    simp only [nsq]
    push_cast
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, p1, p2, p3]
    ring
  exact_mod_cast key

lemma nsq_nonneg (R : Tensor n) : 0 ≤ nsq R :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma nsq_eq_zero {R : Tensor n} (h : nsq R = 0) (i j k l : Fin n) : R i j k l = 0 := by
  unfold nsq at h
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)] at h
  have h := h i (Finset.mem_univ _)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)] at h
  have h := h j (Finset.mem_univ _)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)] at h
  have h := h k (Finset.mem_univ _)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)] at h
  exact Complex.normSq_eq_zero.1 (h l (Finset.mem_univ _))

/-- The defect in the inequality is a multiple of the squared distance to the model. -/
lemma defect {lam : ℝ} {R : Tensor n} (hn : 0 < n) (hK : IsKaehlerCurvature R) (h : IsEinstein lam R) :
    2 * (n + 1) / n * c2 R - c1Sq R =
      (n + 1) / n * nsq (fun i j k l => R i j k l - modelCurvature n lam i j k l) := by
  have h1 : c1Sq R = lam ^ 2 * (n ^ 2 - n) := by
    unfold c1Sq; rw [wedge_ricci h]
    have : (lam : ℂ) ^ 2 * (n ^ 2 - n) = ((lam ^ 2 * (n ^ 2 - n) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  have h2 : c2 R = (lam ^ 2 * (n ^ 2 - n) - (lam ^ 2 * n - nsq R)) / 2 := by
    unfold c2; rw [wedge_ricci h, trace_sq hK h]
    have : ((lam : ℂ) ^ 2 * (n ^ 2 - n) - (lam ^ 2 * n - (nsq R : ℂ))) / 2
      = (((lam ^ 2 * (n ^ 2 - n) - (lam ^ 2 * n - nsq R)) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [nsq_sub hK h, h1, h2]
  have h3 : (n : ℝ) ≠ 0 := by positivity
  have h4 : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma pointwise (n : ℕ) (lam : ℝ) (R : Tensor n) (hn : 0 < n) (hK : IsKaehlerCurvature R) (h : IsEinstein lam R) :
    c1Sq R ≤ 2 * (n + 1) / n * c2 R ∧ (c1Sq R = 2 * (n + 1) / n * c2 R ↔ R = modelCurvature n lam) := by
  have d := defect hn hK h
  have hc : (0 : ℝ) < (n + 1) / n := by positivity
  have h0 := nsq_nonneg (fun i j k l => R i j k l - modelCurvature n lam i j k l)
  refine ⟨by have := mul_nonneg hc.le h0; linarith, fun he => ?_, fun he => ?_⟩
  · have h1 : (n + 1 : ℝ) / n * nsq (fun i j k l => R i j k l - modelCurvature n lam i j k l) = 0 := by linarith
    have h2 := (mul_eq_zero.1 h1).resolve_left hc.ne'
    funext i j k l
    exact sub_eq_zero.1 (nsq_eq_zero h2 i j k l)
  · have h1 : nsq (fun i j k l => R i j k l - modelCurvature n lam i j k l) = 0 := by
      rw [he]; simp [nsq]
    rw [h1, mul_zero] at d; linarith

lemma integrated (n : ℕ) (lam : ℝ) (X : Type) [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
      (vol : Measure X) [IsFiniteMeasure vol] [vol.IsOpenPosMeasure] (R : X → Fin n → Fin n → Fin n → Fin n → ℂ) (hn : 0 < n)
      (hK : ∀ x, IsKaehlerCurvature (R x)) (hE : ∀ x, IsEinstein lam (R x))
      (c1 : Continuous (fun x => c1Sq (R x))) (c2' : Continuous (fun x => c2 (R x))) :
        ∫ x, c1Sq (R x) ∂vol ≤ 2 * (n + 1) / n * ∫ x, c2 (R x) ∂vol ∧
        (∫ x, c1Sq (R x) ∂vol = 2 * (n + 1) / n * ∫ x, c2 (R x) ∂vol ↔ ∀ x, R x = modelCurvature n lam) := by
  have int : ∀ f : X → ℝ, Continuous f → Integrable f vol := fun f hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have c3 : Continuous (fun x => 2 * (n + 1) / n * c2 (R x)) := continuous_const.mul c2'
  rw [← integral_const_mul]
  refine ⟨integral_mono (int _ c1) (int _ c3) fun x => (pointwise n lam _ hn (hK x) (hE x)).1, fun h => ?_, fun h => ?_⟩
  · have h1 : ∫ x, (2 * (n + 1) / n * c2 (R x) - c1Sq (R x)) ∂vol = 0 := by
      rw [integral_sub (int _ c3) (int _ c1), h, sub_self]
    have h2 : 0 ≤ fun x => 2 * (n + 1) / n * c2 (R x) - c1Sq (R x) := fun x =>
      sub_nonneg.2 (pointwise n lam _ hn (hK x) (hE x)).1
    rw [integral_eq_zero_iff_of_nonneg h2 (int _ (c3.sub c1))] at h1
    have h3 := (Continuous.ae_eq_iff_eq vol (c3.sub c1) continuous_zero).1 h1
    intro x
    refine (pointwise n lam _ hn (hK x) (hE x)).2.1 ?_
    have : 2 * (n + 1) / n * c2 (R x) - c1Sq (R x) = 0 := congrFun h3 x
    linarith
  · exact integral_congr_ae (Filter.Eventually.of_forall fun x => (pointwise n lam _ hn (hK x) (hE x)).2.2 (h x))

/-- The curvature of a product of two curves with curvatures 1 and -1. -/
def prodCurv (i j k l : Fin 2) : ℂ :=
  if i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 then 1 else if i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 then -1 else 0

lemma prod_kaehler : IsKaehlerCurvature prodCurv where
  symm_left i j k l := by fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [prodCurv]
  symm_right i j k l := by fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [prodCurv]
  conj_symm i j k l := by fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [prodCurv]

lemma prod_lt : 3 * c2 prodCurv < c1Sq prodCurv := by
  have h1 : wedge (ricci prodCurv) (ricci prodCurv) = -2 := by
    simp [wedge, ricci, prodCurv, Fin.sum_univ_two]; norm_num
  have h2 : ∑ i, ∑ j, wedge (prodCurv i j) (prodCurv j i) = 0 := by
    simp [wedge, prodCurv, Fin.sum_univ_two]
  unfold c2 c1Sq
  rw [h1, h2]; norm_num

end OMA.P_mo_490271

theorem OMA.solution : type_of% @OMA.S_mo_490271.main := by
  exact ⟨OMA.P_mo_490271.pointwise, OMA.P_mo_490271.integrated,
    fun n lam => ⟨OMA.P_mo_490271.model_kaehler n lam, OMA.P_mo_490271.model_einstein n lam⟩,
    OMA.P_mo_490271.prodCurv, OMA.P_mo_490271.prod_kaehler, OMA.P_mo_490271.prod_lt⟩
