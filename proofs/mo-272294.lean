import OMAStatements.S_mo_272294
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_272294 Complex

theorem section_exists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ℂ → E →L[ℝ] E) (hc : ContinuousOn P (Metric.closedBall 0 1))
    (hi : ∀ d ∈ Metric.closedBall (0:ℂ) 1, ∀ x, P d (P d x) = P d x)
    (v0 : E) (h0 : P 0 v0 = v0) (hv0 : v0 ≠ 0) :
    ∃ v : ℂ → E, ContinuousOn v (Metric.closedBall 0 1) ∧
      ∀ d ∈ Metric.closedBall (0:ℂ) 1, v d ≠ 0 ∧ P d (v d) = v d := by
  have hu := (isCompact_closedBall (0:ℂ) 1).uniformContinuousOn_of_continuous hc
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, hu⟩ := hu 1 one_pos
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have hNpos : (0:ℝ) < (N:ℝ) + 1 := by positivity
  have hmem : ∀ k : ℕ, k ≤ N + 1 → ∀ d ∈ Metric.closedBall (0:ℂ) 1,
      (((k:ℝ) / ((N:ℝ)+1) : ℝ) : ℂ) * d ∈ Metric.closedBall (0:ℂ) 1 := by
    intro k hk d hd
    rw [mem_closedBall_zero_iff] at hd ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : (k:ℝ) / ((N:ℝ)+1) ≤ 1 := by
      rw [div_le_one hNpos]; exact_mod_cast hk
    exact mul_le_one₀ this (norm_nonneg _) hd
  have key : ∀ k : ℕ, k ≤ N + 1 → ∃ v : ℂ → E, ContinuousOn v (Metric.closedBall 0 1) ∧
      ∀ d ∈ Metric.closedBall (0:ℂ) 1, v d ≠ 0 ∧
        P ((((k:ℝ) / ((N:ℝ)+1) : ℝ) : ℂ) * d) (v d) = v d := by
    intro k
    induction k with
    | zero => 
      intro _
      exact ⟨fun _ => v0, continuousOn_const, fun d _ => ⟨hv0, by simpa using h0⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨v, hv, hv'⟩ := ih (by omega)
      refine ⟨fun d => P ((((k+1:ℕ):ℝ) / ((N:ℝ)+1) : ℝ) * d) (v d), ?_, ?_⟩
      · refine ContinuousOn.clm_apply (hc.comp (by fun_prop) (hmem (k+1) hk)) hv
      · intro d hd
        refine ⟨?_, hi _ (hmem (k+1) hk d hd) _⟩
        intro h
        replace h : P ((((k+1:ℕ):ℝ) / ((N:ℝ)+1) : ℝ) * d) (v d) = 0 := h
        obtain ⟨h1, h2⟩ := hv' d hd
        have hd' := hd
        rw [mem_closedBall_zero_iff] at hd'
        have h3 := hu _ (hmem (k+1) hk d hd) _ (hmem k (by omega) d hd) (by
          rw [dist_eq_norm, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real]
          have : ((k+1:ℕ):ℝ) / ((N:ℝ)+1) - (k:ℝ) / ((N:ℝ)+1) = 1 / ((N:ℝ)+1) := by
            push_cast; ring
          rw [this, Real.norm_of_nonneg (by positivity)]
          have : 1 / ((N:ℝ)+1) * ‖d‖ ≤ 1 / ((N:ℝ)+1) :=
            mul_le_of_le_one_right (by positivity) hd'
          linarith)
        rw [dist_eq_norm] at h3
        have h4 := ContinuousLinearMap.le_opNorm (P ((((k+1:ℕ):ℝ) / ((N:ℝ)+1) : ℝ) * d) - P ((((k:ℝ) / ((N:ℝ)+1) : ℝ) : ℂ) * d)) (v d)
        rw [ContinuousLinearMap.sub_apply, h, h2, zero_sub, norm_neg] at h4
        have h5 : 0 < ‖v d‖ := norm_pos_iff.2 h1
        nlinarith
  obtain ⟨v, hv, hv'⟩ := key (N+1) le_rfl
  refine ⟨v, hv, fun d hd => ?_⟩
  have := hv' d hd
  have e : (((N+1:ℕ):ℝ) / ((N:ℝ)+1)) = 1 := by push_cast; exact div_self hNpos.ne'
  rw [e] at this
  simpa using this

/-- the projector attached to a rotation fixing the first vector -/
noncomputable def K (r : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1/4:ℝ) • !![1 + r 1 1 + r 2 2 + r 3 3, r 3 2 - r 2 3, r 1 3 - r 3 1, r 2 1 - r 1 2;
    r 3 2 - r 2 3, 1 + r 1 1 - r 2 2 - r 3 3, r 1 2 + r 2 1, r 1 3 + r 3 1;
    r 1 3 - r 3 1, r 1 2 + r 2 1, 1 - r 1 1 + r 2 2 - r 3 3, r 2 3 + r 3 2;
    r 2 1 - r 1 2, r 1 3 + r 3 1, r 2 3 + r 3 2, 1 - r 1 1 - r 2 2 + r 3 3]

set_option maxHeartbeats 1000000 in
theorem K_idem (r : Matrix (Fin 4) (Fin 4) ℝ) (h : r ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (h0 : r 0 0 = 1) (h1 : r 1 0 = 0) (h2 : r 2 0 = 0) (h3 : r 3 0 = 0) :
    K r * K r = K r := by
  rw [Matrix.mem_specialOrthogonalGroup_iff] at h
  obtain ⟨ho, hd⟩ := h
  have ho1 := (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1 ho
  have e00 := congrFun (congrFun ho1 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.star_eq_conjTranspose, h0] at e00
  have z1 : r 0 1 = 0 := by nlinarith [sq_nonneg (r 0 1), sq_nonneg (r 0 2), sq_nonneg (r 0 3)]
  have z2 : r 0 2 = 0 := by nlinarith [sq_nonneg (r 0 1), sq_nonneg (r 0 2), sq_nonneg (r 0 3)]
  have z3 : r 0 3 = 0 := by nlinarith [sq_nonneg (r 0 1), sq_nonneg (r 0 2), sq_nonneg (r 0 3)]
  set S : Matrix (Fin 3) (Fin 3) ℝ := !![r 1 1, r 1 2, r 1 3; r 2 1, r 2 2, r 2 3; r 3 1, r 3 2, r 3 3] with hS
  have hSS : S * S.transpose = 1 := by
    ext i j
    have := congrFun (congrFun ho1 i.succ) j.succ
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.star_eq_conjTranspose, h1, h2, h3, hS, Matrix.one_apply] at this ⊢ <;> linarith
  have hdS : S.det = 1 := by
    rw [← hd, Matrix.det_succ_column_zero r]
    simp [Fin.sum_univ_four, h0, h1, h2, h3, Matrix.det_fin_three, hS, Matrix.submatrix_apply, Fin.succAbove]
  have hadj : S.adjugate = S.transpose := by
    calc S.adjugate = S.adjugate * (S * S.transpose) := by rw [hSS, mul_one]
      _ = S.transpose := by rw [← mul_assoc, Matrix.adjugate_mul, hdS, one_smul, one_mul]
  have hSS' : S.transpose * S = 1 := mul_eq_one_comm.1 hSS
  have A := fun i j => congrFun (congrFun hadj i) j
  have B := fun i j => congrFun (congrFun hSS i) j
  have C := fun i j => congrFun (congrFun hSS' i) j
  simp only [Matrix.adjugate_fin_three, hS, Fin.forall_fin_succ, Matrix.mul_apply, Fin.sum_univ_three] at A B C
  simp at A B C
  obtain ⟨⟨a1,a2,a3⟩,⟨a4,a5,a6⟩,a7,a8,a9⟩ := A
  obtain ⟨⟨b1,b2,b3⟩,⟨b4,b5,b6⟩,b7,b8,b9⟩ := B
  obtain ⟨⟨c1,c2,c3⟩,⟨c4,c5,c6⟩,c7,c8,c9⟩ := C
  clear_value S
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [K, Matrix.mul_apply, Fin.sum_univ_four] <;> linarith

theorem Lq_mem (q : Fin 4 → ℝ) (h : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1) :
    Lq q ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Lq, Matrix.mul_apply, Fin.sum_univ_four, Matrix.star_eq_conjTranspose, Matrix.one_apply] <;> linarith
  · have : (Lq q).det = (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2)^2 := by
      simp [Lq, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
      ring
    rw [this, h, one_pow]

theorem Rq_mem (q : Fin 4 → ℝ) (h : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1) :
    Rq q ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Rq, Matrix.mul_apply, Fin.sum_univ_four, Matrix.star_eq_conjTranspose, Matrix.one_apply] <;> linarith
  · have : (Rq q).det = (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2)^2 := by
      simp [Rq, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
      ring
    rw [this, h, one_pow]

theorem Lq_cont : Continuous Lq := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Lq] <;> fun_prop

theorem Rq_cont : Continuous Rq := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Rq] <;> fun_prop

theorem K_cont : Continuous K := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [K] <;> fun_prop

theorem unit_sq (z : ℂ) (h : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  have := Complex.sq_norm z
  rw [h, Complex.normSq_apply] at this
  linarith

theorem transMat_mem (n : ℤ) (z : ℂ) (h : ‖z‖ = 1) :
    transMat n z ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  have h1 := unit_sq (z^2) (by simp [h])
  have h2 := unit_sq (z^n) (by simp [h])
  unfold transMat
  generalize z^2 = a at *
  generalize z^n = b at *
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.star_eq_conjTranspose, Matrix.one_apply] <;> linarith
  · have : (a.re^2+a.im^2)*(b.re^2+b.im^2) = 1 := by rw [h1, h2, one_mul]
    rw [← this]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring

theorem pw_norm (k : ℤ) (d : ℂ) : ‖pw k d‖ = ‖d‖ := by
  unfold pw
  by_cases h : d = 0
  · simp [h]
  · have : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 h
    simp [this]

theorem pw_cont (k : ℤ) : Continuous (pw k) := by
  rw [continuous_iff_continuousAt]
  intro d
  by_cases h : d = 0
  · subst h
    have h0 : pw k 0 = 0 := by simp [pw]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [pw_norm]
    simpa using (continuous_norm (E := ℂ)).tendsto 0
  · have h1 : (‖d‖:ℂ) ≠ 0 := by simpa using h
    have h2 : ContinuousAt (fun d : ℂ => (‖d‖:ℂ)) d := by fun_prop
    exact h2.mul ((continuousAt_id.div h2 h1).zpow₀ k (Or.inl (div_ne_zero h h1)))

theorem frame_cont (m : ℤ) : Continuous (frameExt m) := by
  have h1 := pw_cont (m+1)
  have h2 := pw_cont (1-m)
  have a1 : Continuous fun d => (pw (m+1) d).re := Complex.continuous_re.comp h1
  have a2 : Continuous fun d => (pw (m+1) d).im := Complex.continuous_im.comp h1
  have a3 : Continuous fun d => (pw (1-m) d).re := Complex.continuous_re.comp h2
  have a4 : Continuous fun d => (pw (1-m) d).im := Complex.continuous_im.comp h2
  have a5 : Continuous fun d : ℂ => Real.sqrt (1 - ‖d‖^2) := by fun_prop
  have l : Continuous (leftQ m) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact a5.neg
    · exact a2.neg
    · exact a1
  have r : Continuous (rightQ m) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact a5
    · exact a4
    · exact a3
  exact (Lq_cont.comp l).mul (Rq_cont.comp r)

theorem frame_mem (m : ℤ) (d : ℂ) (hd : d ∈ Metric.closedBall (0:ℂ) 1) :
    frameExt m d ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  rw [mem_closedBall_zero_iff] at hd
  have h0 : 0 ≤ 1 - ‖d‖^2 := by nlinarith [norm_nonneg d]
  have hs := Real.sq_sqrt h0
  have h1 : ∀ k, (pw k d).re^2 + (pw k d).im^2 = ‖d‖^2 := by
    intro k
    rw [← pw_norm k d, Complex.sq_norm, Complex.normSq_apply]; ring
  refine mul_mem (Lq_mem _ ?_) (Rq_mem _ ?_)
  · have := h1 (m+1)
    simp [leftQ]; linarith
  · have := h1 (1-m)
    simp [rightQ]; linarith

theorem frame_bdry (m : ℤ) (z : ℂ) (h : ‖z‖ = 1) : frameExt m z = transMat (2*m) z := by
  have hz : z ≠ 0 := by rintro rfl; simp at h
  have e1 : z^2 = z^(m+1) * z^(1-m) := by
    rw [← zpow_add₀ hz, ← zpow_natCast]; congr 1; push_cast; ring
  have e2 : z^(2*m) = z^(m+1) * (starRingEnd ℂ) (z^(1-m)) := by
    rw [map_zpow₀, ← Complex.inv_eq_conj h, inv_zpow', ← zpow_add₀ hz]; congr 1; ring
  have p : ∀ k, pw k z = z^k := by intro k; simp [pw, h]
  unfold frameExt transMat leftQ rightQ
  rw [e1, e2, p, p, h]
  generalize z^(m+1) = a
  generalize z^(1-m) = b
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Lq, Rq, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem deriv_part (n : ℤ) (z : ℂ) (h : ‖z‖ = 1) :
    ∃ L : ℂ × ℂ →L[ℝ] ℂ × ℂ, HasFDerivAt (attach n) L (z, 0) ∧
        ∀ p, coords (L p) = (transMat n z).mulVec (coords p) := by
  have hz : z ≠ 0 := by rintro rfl; simp at h
  let cj : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have h1 : HasFDerivAt (fun p : ℂ × ℂ => ((starRingEnd ℂ) p.1)⁻¹)
      (((-(z^2)) • (cj.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) : ℂ × ℂ →L[ℝ] ℂ) (z, 0) := by
    have a : HasFDerivAt (fun p : ℂ × ℂ => (starRingEnd ℂ) p.1)
      (cj.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) (z, 0) :=
      (cj.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
    have b := (hasDerivAt_inv (x := (starRingEnd ℂ) z) (by simpa using hz)).comp_hasFDerivAt_of_eq (z, (0:ℂ)) a rfl
    have e : -((starRingEnd ℂ) z ^ 2)⁻¹ = -(z^2) := by
      rw [← Complex.inv_eq_conj h]; simp
    rw [e] at b
    exact b
  have h2 : HasFDerivAt (fun p : ℂ × ℂ => (starRingEnd ℂ) p.2)
      (cj.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) (z, 0) :=
      (cj.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt
  have h3 : DifferentiableAt ℝ (fun p : ℂ × ℂ => (p.1 / (‖p.1‖ : ℂ)) ^ n) (z, 0) := by
    have a : DifferentiableAt ℝ (fun p : ℂ × ℂ => (‖p.1‖ : ℂ)) (z, 0) := by
      have : DifferentiableAt ℝ (fun p : ℂ × ℂ => ‖p.1‖) (z, 0) :=
        differentiableAt_fst.norm ℝ hz
      exact Complex.ofRealCLM.differentiableAt.comp _ this
    have b : DifferentiableAt ℝ (fun p : ℂ × ℂ => p.1 / (‖p.1‖ : ℂ)) (z, 0) := by
      simp only [div_eq_mul_inv]
      exact differentiableAt_fst.mul (a.inv (by simpa using hz))
    have c : DifferentiableAt ℝ (fun w : ℂ => w^n) (z / (‖z‖:ℂ)) :=
      (differentiableAt_zpow.2 (Or.inl (by simp [h, hz]))).restrictScalars ℝ
    exact c.comp (z, (0:ℂ)) b
  refine ⟨_, (h1.prodMk (h3.hasFDerivAt.mul h2)).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_), ?_⟩
  · intro p
    refine Prod.ext ?_ rfl
    simp only [attach]
    by_cases hp : p.1 = 0
    · simp [hp]
    · have := Complex.mul_conj' p.1
      have h5 : (starRingEnd ℂ) p.1 ≠ 0 := by simpa using hp
      push_cast
      rw [← this]
      field_simp
  · intro p
    ext i
    fin_cases i <;> simp [coords, transMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, cj, h] <;> ring

/-- first column, conjugated -/
def c (A : Matrix (Fin 4) (Fin 4) ℝ) : Fin 4 → ℝ := ![A 0 0, -A 1 0, -A 2 0, -A 3 0]

theorem c_cont : Continuous c := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [c] <;> fun_prop

set_option maxHeartbeats 1000000 in
theorem R_idem (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    K (Lq (c A) * A) * K (Lq (c A) * A) = K (Lq (c A) * A) := by
  have this : A 0 0^2 + A 1 0^2 + A 2 0^2 + A 3 0^2 = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1 (Matrix.mem_specialOrthogonalGroup_iff.1 hA).1
    have := congrFun (congrFun this 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.star_eq_conjTranspose] at this
    linarith
  refine K_idem _ (mul_mem (Lq_mem _ (by simp [c]; linarith)) hA) ?_ ?_ ?_ ?_ <;>
    simp [Lq, c, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul, dotProduct] <;> linarith

set_option maxHeartbeats 1000000 in
theorem K_bdry (n : ℤ) (t : ℝ) (z : ℂ) (hz : z = Complex.exp (t * I)) :
    K (Lq (c (transMat n z)) * transMat n z) = Matrix.vecMulVec ![0,0,-Real.sin (((n:ℝ)-2)*t/2), Real.cos (((n:ℝ)-2)*t/2)] ![0,0,-Real.sin (((n:ℝ)-2)*t/2), Real.cos (((n:ℝ)-2)*t/2)] := by
  have q1 : z ^ 2 = Complex.exp ((2*t:ℝ) * I) := by
    rw [hz, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have q2 : z ^ n = Complex.exp ((2*t + 2*(((n:ℝ)-2)*t/2):ℝ) * I) := by
    rw [hz, ← Complex.exp_int_mul]; congr 1; push_cast; ring
  have s1 := Real.sin_sq_add_cos_sq (2*t)
  have s2 := Real.sin_sq_add_cos_sq (((n:ℝ)-2)*t/2)
  simp only [transMat, q1, q2, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_add (2*t), Real.sin_add (2*t), Real.cos_two_mul (((n:ℝ)-2)*t/2), Real.sin_two_mul (((n:ℝ)-2)*t/2)]
  clear q1 q2 hz
  generalize Real.sin (((n:ℝ)-2)*t/2) = s at *
  generalize Real.cos (((n:ℝ)-2)*t/2) = k at *
  generalize Real.sin (2*t) = S at *
  generalize Real.cos (2*t) = C at *
  have s1' : S^2 = 1 - C^2 := by linarith
  have s2' : s^2 = 1 - k^2 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [K, Lq, c, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct] <;> ring_nf <;> (try simp only [s1', s2']) <;> (try ring)

set_option maxHeartbeats 1000000 in
theorem odd_no (n : ℤ) (hn : Odd n) : ¬ FramingExtends n := by
  rintro ⟨A, hA, hm, hb⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ → Matrix (Fin 4) (Fin 4) ℝ, ∀ d, Q d = K (Lq (c (A d)) * A d) := ⟨_, fun _ => rfl⟩
  have hQc : ContinuousOn Q (Metric.closedBall 0 1) := by
    have : Continuous fun M => K (Lq (c M) * M) :=
      K_cont.comp ((Lq_cont.comp c_cont).mul continuous_id)
    exact (this.comp_continuousOn hA).congr fun d _ => hQ d
  have hid : ∀ d ∈ Metric.closedBall (0:ℂ) 1, Q d * Q d = Q d := by
    intro d hd
    rw [hQ]; exact R_idem _ (hm d hd)
  have htr : (Q 0).trace = 1 := by
    rw [hQ]
    generalize Lq (c (A 0)) * A 0 = r
    simp [K, Matrix.trace, Fin.sum_univ_four]; ring
  let Φ : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Fin 4 → ℝ) (F' := Fin 4 → ℝ)).toLinearMap ∘ₗ (Matrix.toLin' (R := ℝ) (m := Fin 4) (n := Fin 4)).toLinearMap
  have hΦ : ∀ M x, Φ M x = M.mulVec x := fun M x => rfl
  have hΦc : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ
  have hz : (0:ℂ) ∈ Metric.closedBall (0:ℂ) 1 := by simp
  have hne : ∃ u, (Q 0).mulVec u ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hK0 : Q 0 = 0 := by
      ext i j
      have := congrFun (hcon (Pi.single j 1)) i
      simpa using this
    rw [hK0] at htr
    simp at htr
  obtain ⟨u, hu⟩ := hne
  obtain ⟨v, hv, hv'⟩ := section_exists (fun d => Φ (Q d))
    (hΦc.comp_continuousOn hQc)
    (fun d hd x => by simp only [hΦ, Matrix.mulVec_mulVec, hid d hd])
    ((Q 0).mulVec u) (by simp only [hΦ, Matrix.mulVec_mulVec, hid 0 hz]) hu
  simp only [hΦ] at hv'
  clear_value Φ
  let e : ℝ → ℂ := fun t => Complex.exp (t * I)
  have he : ∀ t, ‖e t‖ = 1 := fun t => Complex.norm_exp_ofReal_mul_I t
  have hemem : ∀ t, e t ∈ Metric.closedBall (0:ℂ) 1 := fun t => by simp [he]
  have hec : Continuous e := by fun_prop
  have hve : Continuous fun t => v (e t) := hv.comp_continuous hec hemem
  let f : ℝ → ℝ := fun t => -Real.sin (((n:ℝ)-2)*t/2) * v (e t) 2 + Real.cos (((n:ℝ)-2)*t/2) * v (e t) 3
  have hf : Continuous f := by
    have h2 : Continuous fun t => v (e t) 2 := (continuous_apply (2: Fin 4)).comp hve
    have h3 : Continuous fun t => v (e t) 3 := (continuous_apply (3: Fin 4)).comp hve
    have g1 : Continuous fun t : ℝ => -Real.sin (((n:ℝ)-2)*t/2) := by fun_prop
    have g2 : Continuous fun t : ℝ => Real.cos (((n:ℝ)-2)*t/2) := by fun_prop
    exact (g1.mul h2).add (g2.mul h3)
  have hfne : ∀ t, f t ≠ 0 := by
    intro t h0
    obtain ⟨g1, g2⟩ := hv' (e t) (hemem t)
    apply g1
    rw [← g2, hQ, hb _ (he t), K_bdry n t (e t) rfl]
    simp only [f] at h0
    rw [Matrix.vecMulVec_mulVec]
    have : ![0,0,-Real.sin (((n:ℝ)-2)*t/2), Real.cos (((n:ℝ)-2)*t/2)] ⬝ᵥ v (e t) = 0 := by
      simp [dotProduct, Fin.sum_univ_four]
      linarith
    rw [this]
    simp
  have hper : f (2*Real.pi) = - f 0 := by
    obtain ⟨k, rfl⟩ := hn
    have e0 : e (2*Real.pi) = e 0 := by simp [e]
    have e1 : (((2*k+1:ℤ):ℝ)-2)*(2*Real.pi)/2 = -Real.pi + (k:ℤ)*(2*Real.pi) := by push_cast; ring
    simp only [f, e0, e1, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
    simp
  have : (0:ℝ) ∈ Set.range f := by
    rcases lt_or_gt_of_ne (hfne 0) with h | h
    · exact mem_range_of_exists_le_of_exists_ge hf ⟨0, h.le⟩ ⟨2*Real.pi, by linarith⟩
    · exact mem_range_of_exists_le_of_exists_ge hf ⟨2*Real.pi, by linarith⟩ ⟨0, h.le⟩
  obtain ⟨t, ht⟩ := this
  exact hfne t ht

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_272294.main := by
  refine ⟨fun n z h => ⟨?_, transMat_mem n z h, deriv_part n z h⟩, fun n => ⟨fun h => ?_, ?_⟩, fun m => ⟨(frame_cont m).continuousOn, frame_mem m, frame_bdry m⟩⟩
  · simp [OMA.S_mo_272294.attach, h]
  · by_contra hn
    exact odd_no n (Int.not_even_iff_odd.1 hn) h
  · rintro ⟨m, rfl⟩
    rw [← two_mul]
    exact ⟨_, (frame_cont m).continuousOn, frame_mem m, frame_bdry m⟩
