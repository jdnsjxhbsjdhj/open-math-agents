import OMAStatements.S_mo_297497

open OMA.S_mo_297497
open scoped Quaternion

namespace OMA.P_mo_297497

def block : Quaternion ℝ →+ Matrix (Fin 2) (Fin 2) ℂ where
  toFun := qToC2
  map_zero' := by
    ext a b
    fin_cases a <;> fin_cases b <;> apply Complex.ext <;> simp [qToC2]
  map_add' := by
    intro p q
    ext a b
    fin_cases a <;> fin_cases b <;> apply Complex.ext <;> simp [qToC2] <;> abel

lemma block_one : qToC2 1 = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    norm_num [qToC2, Matrix.one_apply, Quaternion.re_one, Quaternion.imI_one,
      Quaternion.imJ_one, Quaternion.imK_one]

lemma block_mul (p q : Quaternion ℝ) : qToC2 (p * q) = qToC2 p * qToC2 q := by
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [qToC2, Matrix.mul_apply, Fin.sum_univ_two, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, Complex.mul_re, Complex.mul_im] <;> ring

lemma inject {n : ℕ} : Function.Injective (quatToComplex n) := by
  intro A B h
  ext i j : 1
  have h₀ := congrFun (congrFun h (i, 0)) (j, 0)
  have h₁ := congrFun (congrFun h (i, 1)) (j, 0)
  apply Quaternion.ext
  · simpa [quatToComplex, qToC2] using congrArg Complex.re h₀
  · simpa [quatToComplex, qToC2] using congrArg Complex.im h₀
  · simpa [quatToComplex, qToC2] using congrArg Complex.re h₁
  · simpa [quatToComplex, qToC2] using congrArg Complex.im h₁

lemma image_one (n : ℕ) : quatToComplex n 1 = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : i = j
  · subst j
    simp [quatToComplex, Matrix.one_apply, block_one, Prod.mk.injEq]
  · have hz : qToC2 0 = 0 := block.map_zero
    simp [quatToComplex, Matrix.one_apply, h, hz, Prod.mk.injEq]

lemma image_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    quatToComplex n (A + B) = quatToComplex n A + quatToComplex n B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrFun (congrFun (block.map_add (A i j) (B i j)) a) b

lemma image_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    quatToComplex n (A * B) = quatToComplex n A * quatToComplex n B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change block (∑ k, A i k * B k j) a b =
    ∑ k : Fin n × Fin 2, qToC2 (A i k.1) a k.2 * qToC2 (B k.1 j) k.2 b
  simp only [map_sum, Matrix.sum_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  exact congrFun (congrFun (block_mul (A i k) (B k j)) a) b

lemma right_zero {n : ℕ} (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) p j :
    (M * JMat n) p (j, 0) = M p (j, 1) := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, JMat, mul_ite]

lemma right_one {n : ℕ} (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) p j :
    (M * JMat n) p (j, 1) = -M p (j, 0) := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, JMat, mul_ite]

lemma left_zero {n : ℕ} (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) i q :
    (JMat n * M) (i, 0) q = -M (i, 1) q := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, JMat, ite_mul]

lemma left_one {n : ℕ} (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) i q :
    (JMat n * M) (i, 1) q = M (i, 0) q := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, JMat, ite_mul]

lemma image_iff {n : ℕ} (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    (∃ A, quatToComplex n A = M) ↔ M * JMat n = JMat n * M.map (starRingEnd ℂ) := by
  constructor
  · rintro ⟨A, rfl⟩
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases a <;> fin_cases b <;>
      simp [right_zero, right_one, left_zero, left_one, quatToComplex, qToC2,
        Matrix.map_apply, Complex.star_def, Complex.ext_iff]
  · intro h
    refine ⟨fun i j => ⟨(M (i, 0) (j, 0)).re, (M (i, 0) (j, 0)).im,
      (M (i, 1) (j, 0)).re, -(M (i, 1) (j, 0)).im⟩, ?_⟩
    ext ⟨i, a⟩ ⟨j, b⟩
    have h₀ := congrFun (congrFun h (i, 0)) (j, 0)
    have h₁ := congrFun (congrFun h (i, 1)) (j, 0)
    rw [right_zero, left_zero, Matrix.map_apply, starRingEnd_apply, Complex.star_def] at h₀
    rw [right_zero, left_one, Matrix.map_apply, starRingEnd_apply, Complex.star_def] at h₁
    fin_cases a <;> fin_cases b <;>
      simp [quatToComplex, qToC2, h₀, h₁, Complex.ext_iff]

lemma real_det {n : ℕ} (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)
    (h : M * JMat n = JMat n * M.map (starRingEnd ℂ)) : M.det.im = 0 := by
  have hs : JMat n * JMat n = -1 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases a <;> fin_cases b <;>
      by_cases hij : i = j <;> simp [right_zero, right_one, JMat, Matrix.one_apply, Prod.mk.injEq, hij]
  have hn : (JMat n).det ≠ 0 := by
    intro hz
    have hd := congrArg Matrix.det hs
    simp [Matrix.det_mul, hz, Matrix.det_neg] at hd
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul] at hd
  change _ = (JMat n).det * ((starRingEnd ℂ).mapMatrix M).det at hd
  rw [← RingHom.map_det] at hd
  have he := mul_right_cancel₀ hn (hd.trans (mul_comm _ _))
  have hi := congrArg Complex.im he
  simp [Complex.star_def] at hi
  linarith

variable {L : Type} [LieRing L] [LieAlgebra ℝ L] (H : HypercomplexLie L)

lemma ii (X : L) : H.I (H.I X) = -X :=
  LinearMap.congr_fun H.I_sq X

lemma jj (X : L) : H.J (H.J X) = -X :=
  LinearMap.congr_fun H.J_sq X

lemma ij (X : L) : H.I (H.J X) = H.K X :=
  LinearMap.congr_fun H.IJ_eq_K X

lemma ji (X : L) : H.J (H.I X) = -H.K X :=
  LinearMap.congr_fun H.JI_eq_neg_K X

lemma ik (X : L) : H.I (H.K X) = -H.J X := by rw [← ij, ii]
lemma ki (X : L) : H.K (H.I X) = H.J X := by rw [← ij, ji, map_neg, ik, neg_neg]
lemma jk (X : L) : H.J (H.K X) = H.I X := by rw [← neg_neg (H.K X), ← ji, map_neg, jj, neg_neg]
lemma kj (X : L) : H.K (H.J X) = -H.I X := by rw [← ij, jj, map_neg]

lemma obata_i (X Y : L) : obataConn H X (H.I Y) = H.I (obataConn H X Y) := by
  have hI := congrArg H.I (H.N_I X Y)
  have hIJ := congrArg H.K (H.N_I X (H.J Y))
  simp only [nijenhuis, map_sub, map_add, map_zero, ii, ij, ki] at hI hIJ
  simp only [obataConn, map_smul, map_add, map_sub, ii, ij, ik, ji, lie_neg, map_neg]
  congr 1
  linear_combination (norm := abel) hI - hIJ

lemma obata_j (X Y : L) : obataConn H X (H.J Y) = H.J (obataConn H X Y) := by
  simp only [obataConn, map_smul, map_add, map_sub, jj, ji, jk, lie_neg, map_neg]
  congr 1
  abel

lemma exists_conn : ∃! D : L →ₗ[ℝ] L →ₗ[ℝ] L,
    IsObataConn H D ∧ ∀ X Y, D X Y = obataConn H X Y := by
  let D := LinearMap.mk₂ ℝ (obataConn H)
    (by intros; simp [obataConn, add_lie, smul_add, smul_sub]; abel)
    (by intros; simp [obataConn, smul_lie, smul_add, smul_sub, smul_smul, mul_comm])
    (by intros; simp [obataConn, lie_add, smul_add, smul_sub]; abel)
    (by intros; simp [obataConn, lie_smul, smul_add, smul_sub, smul_smul, mul_comm])
  refine ⟨D, ⟨⟨?_, obata_i H, obata_j H, ?_⟩, fun _ _ => rfl⟩, ?_⟩
  · intro X Y
    change obataConn H X Y - obataConn H Y X = _
    have hI := H.N_I X Y
    have hJ := H.N_J X Y
    have hK := H.N_K (H.I X) (H.I Y)
    simp only [nijenhuis, ki, map_add] at hI hJ hK
    simp only [obataConn, ← smul_sub, ← lie_skew Y X, ← lie_skew (H.I Y) X,
      ← lie_skew Y (H.J X), ← lie_skew (H.I Y) (H.J X), map_neg]
    rw [show (⁅X, Y⁆ + H.I ⁅H.I X, Y⁆ - H.J ⁅X, H.J Y⁆ + H.K ⁅H.I X, H.J Y⁆) -
        (-⁅X, Y⁆ + -H.I ⁅X, H.I Y⁆ - -H.J ⁅H.J X, Y⁆ + -H.K ⁅H.J X, H.I Y⁆) =
        (2 : ℝ) • ⁅X, Y⁆ by
      rw [two_smul]
      linear_combination (norm := abel) -hI + hJ - hK]
    norm_num [smul_smul]
  · intro X Y
    change obataConn H X (H.K Y) = H.K (obataConn H X Y)
    rw [← ij H Y, obata_i, obata_j, ij]
  · intro E hE
    ext X Y : 2
    exact hE.2 X Y

lemma formula (D : L →ₗ[ℝ] L →ₗ[ℝ] L) (h : IsObataConn H D) (X Y : L) :
    D X Y = obataConn H X Y := by
  rcases h with ⟨t, i, j, k⟩
  have t₁ := t X Y
  have t₂ := congrArg H.I (t (H.I X) Y)
  have t₃ := congrArg H.J (t X (H.J Y))
  have t₄ := congrArg H.K (t (H.I X) (H.J Y))
  simp only [map_sub, i, j, k, ii, jj, ki, kj] at t₂ t₃ t₄
  simp only [obataConn]
  rw [show ⁅X, Y⁆ + H.I ⁅H.I X, Y⁆ - H.J ⁅X, H.J Y⁆ + H.K ⁅H.I X, H.J Y⁆ =
      (2 : ℝ) • D X Y by rw [two_smul]; linear_combination (norm := abel) -t₁ - t₂ + t₃ - t₄]
  norm_num [smul_smul]

lemma flat (D : L →ₗ[ℝ] L →ₗ[ℝ] L) (h : IsObataConn H D)
    (hc : ∀ X Y Z : L, ⁅X, ⁅Y, Z⁆⁆ = 0 ∧ ⁅X, H.I ⁅Y, Z⁆⁆ = 0 ∧
      ⁅X, H.J ⁅Y, Z⁆⁆ = 0 ∧ ⁅X, H.K ⁅Y, Z⁆⁆ = 0) (X Y Z : L) :
    D X (D Y Z) = 0 ∧ connCurvature D X Y Z = 0 := by
  have hz (U V W : L) : ⁅U, D V W⁆ = 0 := by
    rw [formula H D h V W]
    simp [obataConn, lie_smul, lie_add, lie_sub, (hc U V W).1,
      (hc U (H.I V) W).2.1, (hc U V (H.J W)).2.2.1, (hc U (H.I V) (H.J W)).2.2.2]
  have hn (U V : L) : D U (D V Z) = 0 := by
    simp [formula H D h U (D V Z), obataConn, ← h.2.2.1 V Z, hz]
  have hb (U : L) : ⁅⁅X, Y⁆, U⁆ = 0 := by rw [← lie_skew ⁅X, Y⁆ U, (hc U X Y).1, neg_zero]
  have hi (U : L) : ⁅H.I ⁅X, Y⁆, U⁆ = 0 := by rw [← lie_skew (H.I ⁅X, Y⁆) U, (hc U X Y).2.1, neg_zero]
  refine ⟨hn X Y, ?_⟩
  simp [connCurvature, hn, formula H D h ⁅X, Y⁆ Z, obataConn, hb, hi]

end OMA.P_mo_297497

open OMA.P_mo_297497

theorem OMA.solution : type_of% @OMA.S_mo_297497.main := by
  refine ⟨fun n => ⟨inject, image_one n, image_add, image_mul, image_iff, real_det, ?_, ?_⟩,
    ?_, fun L _ _ H => exists_conn H, fun L _ _ H D => flat H D⟩
  · simp [isSLH, image_one]
  · intro A B hA hB
    simp_all [isSLH, image_mul, Matrix.det_mul]
  · intro q
    rw [qToC2, Matrix.det_fin_two_of]
    apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;> ring
