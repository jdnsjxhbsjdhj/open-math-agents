import OMAStatements.S_mo_451321

open OMA.S_mo_451321

private lemma q_mul_re (a b : Quaternion ℝ) :
    (a * b).re = a.re * b.re - a.imI * b.imI - a.imJ * b.imJ - a.imK * b.imK := by
  simp

private lemma q_mul_imI (a b : Quaternion ℝ) :
    (a * b).imI = a.re * b.imI + a.imI * b.re + a.imJ * b.imK - a.imK * b.imJ := by
  simp

private lemma q_mul_imJ (a b : Quaternion ℝ) :
    (a * b).imJ = a.re * b.imJ - a.imI * b.imK + a.imJ * b.re + a.imK * b.imI := by
  simp

private lemma q_mul_imK (a b : Quaternion ℝ) :
    (a * b).imK = a.re * b.imK + a.imI * b.imJ - a.imJ * b.imI + a.imK * b.re := by
  simp

private lemma q_add_re (a b : Quaternion ℝ) : (a + b).re = a.re + b.re := rfl
private lemma q_add_imI (a b : Quaternion ℝ) : (a + b).imI = a.imI + b.imI := rfl
private lemma q_add_imJ (a b : Quaternion ℝ) : (a + b).imJ = a.imJ + b.imJ := rfl
private lemma q_add_imK (a b : Quaternion ℝ) : (a + b).imK = a.imK + b.imK := rfl
private lemma q_one_re : (1 : Quaternion ℝ).re = 1 := rfl
private lemma q_one_imI : (1 : Quaternion ℝ).imI = 0 := rfl
private lemma q_one_imJ : (1 : Quaternion ℝ).imJ = 0 := rfl
private lemma q_one_imK : (1 : Quaternion ℝ).imK = 0 := rfl
private lemma q_neg_re (q : Quaternion ℝ) : (-q).re = -q.re := rfl
private lemma q_neg_imI (q : Quaternion ℝ) : (-q).imI = -q.imI := rfl
private lemma q_neg_imJ (q : Quaternion ℝ) : (-q).imJ = -q.imJ := rfl
private lemma q_neg_imK (q : Quaternion ℝ) : (-q).imK = -q.imK := rfl
private lemma q_zero_re : (0 : Quaternion ℝ).re = 0 := rfl
private lemma q_zero_imI : (0 : Quaternion ℝ).imI = 0 := rfl
private lemma q_zero_imJ : (0 : Quaternion ℝ).imJ = 0 := rfl
private lemma q_zero_imK : (0 : Quaternion ℝ).imK = 0 := rfl
private lemma q_star_re (q : Quaternion ℝ) : (star q).re = q.re := by simp
private lemma q_star_imI (q : Quaternion ℝ) : (star q).imI = -q.imI := by simp
private lemma q_star_imJ (q : Quaternion ℝ) : (star q).imJ = -q.imJ := by simp
private lemma q_star_imK (q : Quaternion ℝ) : (star q).imK = -q.imK := by simp
private lemma q_alg_re (r : ℝ) : (algebraMap ℝ (Quaternion ℝ) r).re = r := rfl
private lemma q_alg_imI (r : ℝ) : (algebraMap ℝ (Quaternion ℝ) r).imI = 0 := rfl
private lemma q_alg_imJ (r : ℝ) : (algebraMap ℝ (Quaternion ℝ) r).imJ = 0 := rfl
private lemma q_alg_imK (r : ℝ) : (algebraMap ℝ (Quaternion ℝ) r).imK = 0 := rfl

private def qI : Quaternion ℝ := ⟨0, 1, 0, 0⟩
private def qJ : Quaternion ℝ := ⟨0, 0, 1, 0⟩
private def qK : Quaternion ℝ := ⟨0, 0, 0, 1⟩

private lemma q_decomp (q : Quaternion ℝ) :
    q = q.re • (1 : Quaternion ℝ) + q.imI • qI + q.imJ • qJ + q.imK • qK := by
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, mul_one]
  apply QuaternionAlgebra.ext
  · simp only [q_add_re, q_mul_re, q_alg_re, q_alg_imI, q_alg_imJ, q_alg_imK]; simp [qI, qJ, qK]
  · simp only [q_add_imI, q_mul_imI, q_alg_re, q_alg_imI, q_alg_imJ, q_alg_imK]; simp [qI, qJ, qK]
  · simp only [q_add_imJ, q_mul_imJ, q_alg_re, q_alg_imI, q_alg_imJ, q_alg_imK]; simp [qI, qJ, qK]
  · simp only [q_add_imK, q_mul_imK, q_alg_re, q_alg_imI, q_alg_imJ, q_alg_imK]; simp [qI, qJ, qK]

private lemma part1a : Nonempty (CliffordAlgebra (negSqForm ℂ) ≃ₐ[ℂ] ℂ × ℂ) := by
  let f : ℂ →ₗ[ℂ] ℂ × ℂ :=
    { toFun := fun z => (z * Complex.I, -(z * Complex.I))
      map_add' := fun x y => by ext <;> simp <;> ring
      map_smul' := fun c x => by ext <;> simp <;> ring }
  have hf : ∀ z : ℂ, f z * f z = algebraMap ℂ (ℂ × ℂ) (negSqForm ℂ z) := by
    intro z
    ext
    · change (z * Complex.I) * (z * Complex.I) = -(z * z)
      calc (z * Complex.I) * (z * Complex.I) = z * z * (Complex.I * Complex.I) := by ring
        _ = -(z * z) := by rw [Complex.I_mul_I]; ring
    · change (-(z * Complex.I)) * (-(z * Complex.I)) = -(z * z)
      calc (-(z * Complex.I)) * (-(z * Complex.I)) = z * z * (Complex.I * Complex.I) := by ring
        _ = -(z * z) := by rw [Complex.I_mul_I]; ring
  let φ : CliffordAlgebra (negSqForm ℂ) →ₐ[ℂ] ℂ × ℂ := CliffordAlgebra.lift (negSqForm ℂ) ⟨f, hf⟩
  let e : CliffordAlgebra (negSqForm ℂ) := CliffordAlgebra.ι (negSqForm ℂ) 1
  have he2 : e * e = -1 := by
    have h := CliffordAlgebra.ι_sq_scalar (negSqForm ℂ) (1 : ℂ)
    have hq : negSqForm ℂ (1 : ℂ) = -1 := by simp [negSqForm]
    have ha : algebraMap ℂ (CliffordAlgebra (negSqForm ℂ)) (-1) = -1 := by simp
    rw [hq, ha] at h
    exact h
  let ψ : (ℂ × ℂ) →ₐ[ℂ] CliffordAlgebra (negSqForm ℂ) :=
    { toFun := fun p =>
        algebraMap ℂ _ ((p.1 + p.2) / 2) + (-((p.1 - p.2) * Complex.I / 2)) • e
      map_one' := by simp
      map_mul' := fun p q => by
        simp only [Prod.fst_mul, Prod.snd_mul, Algebra.smul_def]
        have hcomm : ∀ c : ℂ, e * algebraMap ℂ (CliffordAlgebra (negSqForm ℂ)) c =
            algebraMap ℂ (CliffordAlgebra (negSqForm ℂ)) c * e := fun c =>
          (Algebra.commutes c e).symm
        calc algebraMap ℂ _ ((p.1 * q.1 + p.2 * q.2) / 2) +
              algebraMap ℂ _ (-((p.1 * q.1 - p.2 * q.2) * Complex.I / 2)) * e
            = algebraMap ℂ _ (((p.1 + p.2) / 2) * ((q.1 + q.2) / 2) -
                (-((p.1 - p.2) * Complex.I / 2)) * (-((q.1 - q.2) * Complex.I / 2))) +
              algebraMap ℂ _ (((p.1 + p.2) / 2) * (-((q.1 - q.2) * Complex.I / 2)) +
                (-((p.1 - p.2) * Complex.I / 2)) * ((q.1 + q.2) / 2)) * e := by
              congr 1 <;> congr 1
              · linear_combination ((p.1 - p.2) * (q.1 - q.2) / 4) * Complex.I_sq
              · ring
          _ = (algebraMap ℂ _ ((p.1 + p.2) / 2) + algebraMap ℂ _ (-((p.1 - p.2) * Complex.I / 2)) * e) *
              (algebraMap ℂ _ ((q.1 + q.2) / 2) + algebraMap ℂ _ (-((q.1 - q.2) * Complex.I / 2)) * e) := by
              have hc : ∀ (x : CliffordAlgebra (negSqForm ℂ)) (c : ℂ),
                  x * e * algebraMap ℂ _ c = x * algebraMap ℂ _ c * e := by
                intro x c; rw [mul_assoc, hcomm c, ← mul_assoc]
              have hee : ∀ x : CliffordAlgebra (negSqForm ℂ), x * e * e = -x := by
                intro x; rw [mul_assoc, he2, mul_neg_one]
              simp only [mul_add, add_mul, ← mul_assoc]
              simp only [hc, hee]
              simp only [map_sub, map_add, map_mul, add_mul, sub_mul]
              abel
      map_zero' := by simp
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, Algebra.smul_def]
        have h1 : (p.1 + q.1 + (p.2 + q.2)) / 2 = (p.1 + p.2) / 2 + (q.1 + q.2) / 2 := by ring
        have h2 : -((p.1 + q.1 - (p.2 + q.2)) * Complex.I / 2) =
            -((p.1 - p.2) * Complex.I / 2) + -((q.1 - q.2) * Complex.I / 2) := by ring
        rw [h1, h2, map_add, map_add, add_mul]
        abel
      commutes' := fun c => by simp }
  have hleft : ∀ x, ψ (φ x) = x := by
    have hcomp : ψ.comp φ = AlgHom.id ℂ _ := by
      apply CliffordAlgebra.hom_ext
      ext
      change ψ (φ e) = e
      have hφe : φ e = (Complex.I, -Complex.I) := by
        rw [show φ e = f 1 from CliffordAlgebra.lift_ι_apply _ _ _]
        change (1 * Complex.I, -(1 * Complex.I)) = (Complex.I, -Complex.I); simp
      rw [hφe]
      change algebraMap ℂ _ ((Complex.I + -Complex.I) / 2) +
        (-((Complex.I - -Complex.I) * Complex.I / 2)) • e = e
      have h1 : (Complex.I + -Complex.I) / 2 = 0 := by ring
      have h2 : -((Complex.I - -Complex.I) * Complex.I / 2) = 1 := by
        linear_combination -Complex.I_sq
      rw [h1, h2, map_zero, zero_add, one_smul]
    intro x
    exact congrArg (fun g : _ →ₐ[ℂ] _ => g x) hcomp
  have hright : ∀ p, φ (ψ p) = p := by
    intro p
    change φ (algebraMap ℂ _ ((p.1 + p.2) / 2) + (-((p.1 - p.2) * Complex.I / 2)) • e) = p
    rw [map_add, AlgHom.commutes, map_smul]
    have hφe : φ e = (Complex.I, -Complex.I) := by
      rw [show φ e = f 1 from CliffordAlgebra.lift_ι_apply _ _ _]
      change (1 * Complex.I, -(1 * Complex.I)) = (Complex.I, -Complex.I); simp
    rw [hφe]
    ext
    · change (p.1 + p.2) / 2 + (-((p.1 - p.2) * Complex.I / 2)) * Complex.I = p.1
      linear_combination -((p.1 - p.2) / 2) * Complex.I_sq
    · change (p.1 + p.2) / 2 + (-((p.1 - p.2) * Complex.I / 2)) * (-Complex.I) = p.2
      linear_combination ((p.1 - p.2) / 2) * Complex.I_sq
  exact ⟨AlgEquiv.ofAlgHom φ ψ (AlgHom.ext hright) (AlgHom.ext hleft)⟩

private lemma part1b : Nonempty (CliffordAlgebra (negSq2Form ℂ) ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) := by
  let σ1 : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
  let σ2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
  let f : (ℂ × ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun v => v.1 • σ1 + v.2 • σ2
      map_add' := fun x y => by simp [add_smul]; abel
      map_smul' := fun c x => by simp [smul_add, smul_smul] }
  have hf : ∀ v : ℂ × ℂ, f v * f v = algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (negSq2Form ℂ v) := by
    intro v
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [f, σ1, σ2, negSq2Form, negSqForm, Matrix.mul_apply, Fin.sum_univ_two,
        Algebra.algebraMap_eq_smul_one]
    · linear_combination v.1 ^ 2 * Complex.I_sq
    · ring
    · ring
    · linear_combination v.1 ^ 2 * Complex.I_sq
  let φ : CliffordAlgebra (negSq2Form ℂ) →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    CliffordAlgebra.lift (negSq2Form ℂ) ⟨f, hf⟩
  let e1 : CliffordAlgebra (negSq2Form ℂ) := CliffordAlgebra.ι (negSq2Form ℂ) (1, 0)
  let e2 : CliffordAlgebra (negSq2Form ℂ) := CliffordAlgebra.ι (negSq2Form ℂ) (0, 1)
  have he1 : e1 * e1 = -1 := by
    have h := CliffordAlgebra.ι_sq_scalar (negSq2Form ℂ) (1, 0)
    have hq : negSq2Form ℂ (1, 0) = -1 := by simp [negSq2Form, negSqForm]
    rw [hq, map_neg, map_one] at h
    exact h
  have he2 : e2 * e2 = -1 := by
    have h := CliffordAlgebra.ι_sq_scalar (negSq2Form ℂ) (0, 1)
    have hq : negSq2Form ℂ (0, 1) = -1 := by simp [negSq2Form, negSqForm]
    rw [hq, map_neg, map_one] at h
    exact h
  have hanti : e2 * e1 = -(e1 * e2) := by
    have hsum : (e1 + e2) * (e1 + e2) = -2 := by
      have h12 : e1 + e2 = CliffordAlgebra.ι (negSq2Form ℂ) (1, 1) := by
        rw [← map_add]; congr 1; ext <;> simp
      rw [h12, CliffordAlgebra.ι_sq_scalar]
      have hq : negSq2Form ℂ (1, 1) = -2 := by
        simp [negSq2Form, negSqForm]; ring
      rw [hq, map_neg, map_ofNat]
    have hexp : (e1 + e2) * (e1 + e2) = e1 * e1 + e1 * e2 + e2 * e1 + e2 * e2 := by
      rw [mul_add, add_mul, add_mul]; abel
    rw [hexp, he1, he2] at hsum
    have h0 : e1 * e2 + e2 * e1 = 0 := by
      have : (-1 : CliffordAlgebra (negSq2Form ℂ)) + e1 * e2 + e2 * e1 + -1 = -1 + -1 := by
        simpa [show (-2 : CliffordAlgebra (negSq2Form ℂ)) = -1 + -1 by
          rw [show (2 : CliffordAlgebra (negSq2Form ℂ)) = 1 + 1 by norm_num, neg_add]] using hsum
      have h' : (-1 + -1) + (e1 * e2 + e2 * e1) = (-1 + -1) + 0 := by
        calc (-1 + -1) + (e1 * e2 + e2 * e1)
            = -1 + e1 * e2 + e2 * e1 + -1 := by abel
          _ = -1 + -1 := this
          _ = (-1 + -1) + 0 := (add_zero _).symm
      exact add_left_cancel h'
    exact eq_neg_of_add_eq_zero_right h0
  let mkCl : ℂ → ℂ → ℂ → ℂ → CliffordAlgebra (negSq2Form ℂ) := fun c0 c1 c2 c3 =>
    algebraMap ℂ _ c0 + c1 • e1 + c2 • e2 + c3 • (e1 * e2)
  have hmk_mul : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : ℂ,
      mkCl a0 a1 a2 a3 * mkCl b0 b1 b2 b3 =
      mkCl (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3)
           (a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2)
           (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1)
           (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) := by
    intro a0 a1 a2 a3 b0 b1 b2 b3
    have hc1 : ∀ (x : CliffordAlgebra (negSq2Form ℂ)) (c : ℂ),
        x * e1 * algebraMap ℂ _ c = x * algebraMap ℂ _ c * e1 := by
      intro x c; rw [mul_assoc, (Algebra.commutes c e1).symm, ← mul_assoc]
    have hc2 : ∀ (x : CliffordAlgebra (negSq2Form ℂ)) (c : ℂ),
        x * e2 * algebraMap ℂ _ c = x * algebraMap ℂ _ c * e2 := by
      intro x c; rw [mul_assoc, (Algebra.commutes c e2).symm, ← mul_assoc]
    have h11 : ∀ x : CliffordAlgebra (negSq2Form ℂ), x * e1 * e1 = -x := by
      intro x; rw [mul_assoc, he1, mul_neg_one]
    have h22 : ∀ x : CliffordAlgebra (negSq2Form ℂ), x * e2 * e2 = -x := by
      intro x; rw [mul_assoc, he2, mul_neg_one]
    have h21 : ∀ x : CliffordAlgebra (negSq2Form ℂ), x * e2 * e1 = -(x * e1 * e2) := by
      intro x; rw [mul_assoc, hanti, mul_neg, mul_assoc]
    simp only [mkCl, Algebra.smul_def, add_mul, mul_add]
    simp only [← mul_assoc]
    simp only [hc1, hc2]
    simp only [h11, h22, h21, neg_mul]
    simp only [map_add, map_sub, map_mul, add_mul, sub_mul]
    abel
  let ψ : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] CliffordAlgebra (negSq2Form ℂ) :=
    { toFun := fun M =>
        mkCl ((M 0 0 + M 1 1) / 2)
             (-((M 0 0 - M 1 1) * Complex.I / 2))
             ((M 0 1 - M 1 0) / 2)
             (-((M 0 1 + M 1 0) * Complex.I / 2))
      map_one' := by simp [mkCl]
      map_mul' := fun A B => by
        rw [hmk_mul]
        congr 1
        · simp only [Matrix.mul_apply, Fin.sum_univ_two]
          linear_combination ((A 0 0 - A 1 1) * (B 0 0 - B 1 1) / 4 +
            (A 0 1 + A 1 0) * (B 0 1 + B 1 0) / 4) * Complex.I_sq
        · simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
        · simp only [Matrix.mul_apply, Fin.sum_univ_two]
          linear_combination ((A 0 0 - A 1 1) * (B 0 1 + B 1 0) / 4 -
            (A 0 1 + A 1 0) * (B 0 0 - B 1 1) / 4) * Complex.I_sq
        · simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
      map_zero' := by simp [mkCl]
      map_add' := fun A B => by
        simp only [mkCl, Matrix.add_apply, Algebra.smul_def]
        have h0 : (A 0 0 + B 0 0 + (A 1 1 + B 1 1)) / 2 =
            (A 0 0 + A 1 1) / 2 + (B 0 0 + B 1 1) / 2 := by ring
        have h1 : -((A 0 0 + B 0 0 - (A 1 1 + B 1 1)) * Complex.I / 2) =
            -((A 0 0 - A 1 1) * Complex.I / 2) + -((B 0 0 - B 1 1) * Complex.I / 2) := by ring
        have h2 : (A 0 1 + B 0 1 - (A 1 0 + B 1 0)) / 2 =
            (A 0 1 - A 1 0) / 2 + (B 0 1 - B 1 0) / 2 := by ring
        have h3 : -((A 0 1 + B 0 1 + (A 1 0 + B 1 0)) * Complex.I / 2) =
            -((A 0 1 + A 1 0) * Complex.I / 2) + -((B 0 1 + B 1 0) * Complex.I / 2) := by ring
        rw [h0, h1, h2, h3, map_add, map_add, map_add, map_add, add_mul, add_mul, add_mul]
        abel
      commutes' := fun c => by simp [mkCl, Algebra.algebraMap_eq_smul_one] }
  have hφe1 : φ e1 = σ1 := by
    rw [show φ e1 = f (1, 0) from CliffordAlgebra.lift_ι_apply _ _ _]
    change (1 : ℂ) • σ1 + (0 : ℂ) • σ2 = σ1; simp
  have hφe2 : φ e2 = σ2 := by
    rw [show φ e2 = f (0, 1) from CliffordAlgebra.lift_ι_apply _ _ _]
    change (0 : ℂ) • σ1 + (1 : ℂ) • σ2 = σ2; simp
  have hleft : ψ.comp φ = AlgHom.id ℂ _ := by
    apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.coe_toLinearMap,
      AlgHom.comp_apply, AlgHom.id_apply, map_add, map_smul]
    congr 1
    · congr 1
      change ψ (φ e1) = e1
      rw [hφe1]
      change mkCl ((Complex.I + -Complex.I) / 2) (-((Complex.I - -Complex.I) * Complex.I / 2))
        ((0 - 0) / 2) (-((0 + 0) * Complex.I / 2)) = e1
      have h0 : (Complex.I + -Complex.I) / 2 = 0 := by ring
      have h1 : -((Complex.I - -Complex.I) * Complex.I / 2) = 1 := by
        linear_combination -Complex.I_sq
      rw [h0, h1]
      simp [mkCl]
    · congr 1
      change ψ (φ e2) = e2
      rw [hφe2]
      change mkCl ((0 + 0) / 2) (-((0 - 0) * Complex.I / 2))
        ((1 - -1) / 2) (-((1 + -1) * Complex.I / 2)) = e2
      have h2 : ((1 : ℂ) - -1) / 2 = 1 := by norm_num
      have h3 : -(((1 : ℂ) + -1) * Complex.I / 2) = 0 := by ring
      rw [h2, h3]
      simp [mkCl]
  have hright : φ.comp ψ = AlgHom.id ℂ _ := by
    apply AlgHom.ext
    intro M
    change φ (ψ M) = M
    simp only [ψ, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mkCl,
      map_add, AlgHom.commutes, map_smul, map_mul, hφe1, hφe2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [σ1, σ2, Matrix.mul_apply, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one]
    · linear_combination -((M 0 0 - M 1 1) / 2) * Complex.I_sq
    · linear_combination -((M 0 1 + M 1 0) / 2) * Complex.I_sq
    · linear_combination -((M 0 1 + M 1 0) / 2) * Complex.I_sq
    · linear_combination ((M 0 0 - M 1 1) / 2) * Complex.I_sq
  exact ⟨AlgEquiv.ofAlgHom φ ψ hright hleft⟩

private lemma part2a : Nonempty (CliffordAlgebra (negSqForm ℝ) ≃ₐ[ℝ] ℂ) := by
  let f : ℝ →ₗ[ℝ] ℂ :=
    { toFun := fun r => (r : ℂ) * Complex.I
      map_add' := fun x y => by push_cast; ring
      map_smul' := fun c x => by simp [Algebra.smul_def]; ring }
  have hf : ∀ r : ℝ, f r * f r = algebraMap ℝ ℂ (negSqForm ℝ r) := by
    intro r
    change ((r : ℂ) * Complex.I) * ((r : ℂ) * Complex.I) = (-(r * r) : ℝ)
    push_cast
    linear_combination (r : ℂ) ^ 2 * Complex.I_sq
  let φ : CliffordAlgebra (negSqForm ℝ) →ₐ[ℝ] ℂ := CliffordAlgebra.lift (negSqForm ℝ) ⟨f, hf⟩
  let e : CliffordAlgebra (negSqForm ℝ) := CliffordAlgebra.ι (negSqForm ℝ) 1
  have he2 : e * e = -1 := by
    have h := CliffordAlgebra.ι_sq_scalar (negSqForm ℝ) (1 : ℝ)
    have hq : negSqForm ℝ (1 : ℝ) = -1 := by simp [negSqForm]
    have ha : algebraMap ℝ (CliffordAlgebra (negSqForm ℝ)) (-1) = -1 := by simp
    rw [hq, ha] at h
    exact h
  let ψ : ℂ →ₐ[ℝ] CliffordAlgebra (negSqForm ℝ) :=
    { toFun := fun z => algebraMap ℝ _ z.re + z.im • e
      map_one' := by simp
      map_mul' := fun z w => by
        simp only [Complex.mul_re, Complex.mul_im, Algebra.smul_def]
        have hc : ∀ (x : CliffordAlgebra (negSqForm ℝ)) (r : ℝ),
            x * e * algebraMap ℝ _ r = x * algebraMap ℝ _ r * e := by
          intro x r; rw [mul_assoc, (Algebra.commutes r e).symm, ← mul_assoc]
        have hee : ∀ x : CliffordAlgebra (negSqForm ℝ), x * e * e = -x := by
          intro x; rw [mul_assoc, he2, mul_neg_one]
        simp only [mul_add, add_mul, ← mul_assoc]
        simp only [hc, hee]
        simp only [map_sub, map_add, map_mul, add_mul]
        abel
      map_zero' := by simp
      map_add' := fun z w => by
        simp only [Complex.add_re, Complex.add_im, map_add, add_smul]
        abel
      commutes' := fun r => by simp }
  have hφe : φ e = Complex.I := by
    rw [show φ e = f 1 from CliffordAlgebra.lift_ι_apply _ _ _]
    change ((1 : ℝ) : ℂ) * Complex.I = Complex.I; simp
  have hleft : ψ.comp φ = AlgHom.id ℝ _ := by
    apply CliffordAlgebra.hom_ext
    ext
    change ψ (φ e) = e
    rw [hφe]
    simp [ψ]
  have hright : φ.comp ψ = AlgHom.id ℝ _ := by
    apply AlgHom.ext
    intro z
    change φ (algebraMap ℝ _ z.re + z.im • e) = z
    rw [map_add, AlgHom.commutes, map_smul, hφe]
    apply Complex.ext <;> simp
  exact ⟨AlgEquiv.ofAlgHom φ ψ hright hleft⟩

private lemma part2b : Nonempty (CliffordAlgebra (negSq2Form ℝ) ≃ₐ[ℝ] Quaternion ℝ) := by
  let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  let f : (ℝ × ℝ) →ₗ[ℝ] Quaternion ℝ :=
    { toFun := fun v => v.1 • qi + v.2 • qj
      map_add' := fun x y => by
        apply QuaternionAlgebra.ext
        · change (x.1 + y.1) * 0 + (x.2 + y.2) * 0 = (x.1 * 0 + x.2 * 0) + (y.1 * 0 + y.2 * 0); ring
        · change (x.1 + y.1) * 1 + (x.2 + y.2) * 0 = (x.1 * 1 + x.2 * 0) + (y.1 * 1 + y.2 * 0); ring
        · change (x.1 + y.1) * 0 + (x.2 + y.2) * 1 = (x.1 * 0 + x.2 * 1) + (y.1 * 0 + y.2 * 1); ring
        · change (x.1 + y.1) * 0 + (x.2 + y.2) * 0 = (x.1 * 0 + x.2 * 0) + (y.1 * 0 + y.2 * 0); ring
      map_smul' := fun c x => by
        apply QuaternionAlgebra.ext
        · change (c * x.1) * 0 + (c * x.2) * 0 = c * (x.1 * 0 + x.2 * 0); ring
        · change (c * x.1) * 1 + (c * x.2) * 0 = c * (x.1 * 1 + x.2 * 0); ring
        · change (c * x.1) * 0 + (c * x.2) * 1 = c * (x.1 * 0 + x.2 * 1); ring
        · change (c * x.1) * 0 + (c * x.2) * 0 = c * (x.1 * 0 + x.2 * 0); ring }
  have hf : ∀ v : ℝ × ℝ, f v * f v = algebraMap ℝ (Quaternion ℝ) (negSq2Form ℝ v) := by
    intro v
    let qv : Quaternion ℝ := ⟨0, v.1, v.2, 0⟩
    have hfv : f v = qv := by
      apply QuaternionAlgebra.ext
      · change v.1 * 0 + v.2 * 0 = 0; ring
      · change v.1 * 1 + v.2 * 0 = v.1; ring
      · change v.1 * 0 + v.2 * 1 = v.2; ring
      · change v.1 * 0 + v.2 * 0 = 0; ring
    rw [hfv]
    apply QuaternionAlgebra.ext
    · rw [q_mul_re qv qv, q_alg_re]; simp [qv, negSq2Form, negSqForm]; ring
    · rw [q_mul_imI qv qv, q_alg_imI]; simp [qv]
    · rw [q_mul_imJ qv qv, q_alg_imJ]; simp [qv]
    · rw [q_mul_imK qv qv, q_alg_imK]; simp [qv]; ring
  let φ : CliffordAlgebra (negSq2Form ℝ) →ₐ[ℝ] Quaternion ℝ :=
    CliffordAlgebra.lift (negSq2Form ℝ) ⟨f, hf⟩
  let e1 : CliffordAlgebra (negSq2Form ℝ) := CliffordAlgebra.ι (negSq2Form ℝ) (1, 0)
  let e2 : CliffordAlgebra (negSq2Form ℝ) := CliffordAlgebra.ι (negSq2Form ℝ) (0, 1)
  have he1 : e1 * e1 = -1 := by
    have h := CliffordAlgebra.ι_sq_scalar (negSq2Form ℝ) (1, 0)
    have hq : negSq2Form ℝ (1, 0) = -1 := by simp [negSq2Form, negSqForm]
    rw [hq, map_neg, map_one] at h
    exact h
  have he2 : e2 * e2 = -1 := by
    have h := CliffordAlgebra.ι_sq_scalar (negSq2Form ℝ) (0, 1)
    have hq : negSq2Form ℝ (0, 1) = -1 := by simp [negSq2Form, negSqForm]
    rw [hq, map_neg, map_one] at h
    exact h
  have hanti : e2 * e1 = -(e1 * e2) := by
    have hsum : (e1 + e2) * (e1 + e2) = -2 := by
      have h12 : e1 + e2 = CliffordAlgebra.ι (negSq2Form ℝ) (1, 1) := by
        rw [← map_add]; congr 1; ext <;> simp
      rw [h12, CliffordAlgebra.ι_sq_scalar]
      have hq : negSq2Form ℝ (1, 1) = -2 := by
        simp [negSq2Form, negSqForm]; ring
      rw [hq, map_neg, map_ofNat]
    have hexp : (e1 + e2) * (e1 + e2) = e1 * e1 + e1 * e2 + e2 * e1 + e2 * e2 := by
      rw [mul_add, add_mul, add_mul]; abel
    rw [hexp, he1, he2] at hsum
    have h0 : e1 * e2 + e2 * e1 = 0 := by
      have : (-1 : CliffordAlgebra (negSq2Form ℝ)) + e1 * e2 + e2 * e1 + -1 = -1 + -1 := by
        simpa [show (-2 : CliffordAlgebra (negSq2Form ℝ)) = -1 + -1 by
          rw [show (2 : CliffordAlgebra (negSq2Form ℝ)) = 1 + 1 by norm_num, neg_add]] using hsum
      have h' : (-1 + -1) + (e1 * e2 + e2 * e1) = (-1 + -1) + 0 := by
        calc (-1 + -1) + (e1 * e2 + e2 * e1)
            = -1 + e1 * e2 + e2 * e1 + -1 := by abel
          _ = -1 + -1 := this
          _ = (-1 + -1) + 0 := (add_zero _).symm
      exact add_left_cancel h'
    exact eq_neg_of_add_eq_zero_right h0
  let ψ : Quaternion ℝ →ₐ[ℝ] CliffordAlgebra (negSq2Form ℝ) :=
    { toFun := fun q =>
        algebraMap ℝ _ q.re + q.imI • e1 + q.imJ • e2 + q.imK • (e1 * e2)
      map_one' := by simp [q_one_re, q_one_imI, q_one_imJ, q_one_imK]
      map_mul' := fun a b => by
        have hc1 : ∀ (x : CliffordAlgebra (negSq2Form ℝ)) (c : ℝ),
            x * e1 * algebraMap ℝ _ c = x * algebraMap ℝ _ c * e1 := by
          intro x c; rw [mul_assoc, (Algebra.commutes c e1).symm, ← mul_assoc]
        have hc2 : ∀ (x : CliffordAlgebra (negSq2Form ℝ)) (c : ℝ),
            x * e2 * algebraMap ℝ _ c = x * algebraMap ℝ _ c * e2 := by
          intro x c; rw [mul_assoc, (Algebra.commutes c e2).symm, ← mul_assoc]
        have h11 : ∀ x : CliffordAlgebra (negSq2Form ℝ), x * e1 * e1 = -x := by
          intro x; rw [mul_assoc, he1, mul_neg_one]
        have h22 : ∀ x : CliffordAlgebra (negSq2Form ℝ), x * e2 * e2 = -x := by
          intro x; rw [mul_assoc, he2, mul_neg_one]
        have h21 : ∀ x : CliffordAlgebra (negSq2Form ℝ), x * e2 * e1 = -(x * e1 * e2) := by
          intro x; rw [mul_assoc, hanti, mul_neg, mul_assoc]
        simp only [q_mul_re, q_mul_imI, q_mul_imJ, q_mul_imK,
          Algebra.smul_def, add_mul, mul_add]
        simp only [← mul_assoc]
        simp only [hc1, hc2]
        simp only [h11, h22, h21, neg_mul, neg_neg]
        simp only [map_add, map_sub, map_mul, add_mul, sub_mul]
        abel
      map_zero' := by simp [q_zero_re, q_zero_imI, q_zero_imJ, q_zero_imK]
      map_add' := fun a b => by
        simp only [q_add_re, q_add_imI, q_add_imJ, q_add_imK, map_add, add_smul]
        abel
      commutes' := fun r => by simp }
  have hφe1 : φ e1 = qi := by
    rw [show φ e1 = f (1, 0) from CliffordAlgebra.lift_ι_apply _ _ _]
    change (1 : ℝ) • qi + (0 : ℝ) • qj = qi; simp
  have hφe2 : φ e2 = qj := by
    rw [show φ e2 = f (0, 1) from CliffordAlgebra.lift_ι_apply _ _ _]
    change (0 : ℝ) • qi + (1 : ℝ) • qj = qj; simp
  have hleft : ψ.comp φ = AlgHom.id ℝ _ := by
    apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.coe_toLinearMap,
      AlgHom.comp_apply, AlgHom.id_apply, map_add, map_smul]
    congr 1
    · congr 1
      change ψ (φ e1) = e1
      rw [hφe1]; simp [ψ, qi]
    · congr 1
      change ψ (φ e2) = e2
      rw [hφe2]; simp [ψ, qj]
  have hright : φ.comp ψ = AlgHom.id ℝ _ := by
    apply AlgHom.ext
    intro q
    change φ (algebraMap ℝ _ q.re + q.imI • e1 + q.imJ • e2 + q.imK • (e1 * e2)) = q
    rw [map_add, map_add, map_add, AlgHom.commutes, map_smul, map_smul, map_smul,
      map_mul, hφe1, hφe2]
    have hqij : qi * qj = qK := by
      apply QuaternionAlgebra.ext
      · rw [q_mul_re]; norm_num [qi, qj, qK]
      · rw [q_mul_imI]; norm_num [qi, qj, qK]
      · rw [q_mul_imJ]; norm_num [qi, qj, qK]
      · rw [q_mul_imK]; norm_num [qi, qj, qK]
    rw [hqij]
    have halg : algebraMap ℝ (Quaternion ℝ) q.re = q.re • (1 : Quaternion ℝ) :=
      Algebra.algebraMap_eq_smul_one q.re
    rw [halg]
    exact (q_decomp q).symm
  exact ⟨AlgEquiv.ofAlgHom φ ψ hright hleft⟩

private lemma part2c : Nonempty (CliffordAlgebra (posSq2Form ℝ) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) := by
  let τ1 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
  let τ2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  let f : (ℝ × ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := fun v => v.1 • τ1 + v.2 • τ2
      map_add' := fun x y => by simp [add_smul]; abel
      map_smul' := fun c x => by simp [smul_add, smul_smul] }
  have hf : ∀ v : ℝ × ℝ, f v * f v = algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) (posSq2Form ℝ v) := by
    intro v
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [f, τ1, τ2, posSq2Form, Matrix.mul_apply, Fin.sum_univ_two,
        Algebra.algebraMap_eq_smul_one] <;> ring
  let φ : CliffordAlgebra (posSq2Form ℝ) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    CliffordAlgebra.lift (posSq2Form ℝ) ⟨f, hf⟩
  let e1 : CliffordAlgebra (posSq2Form ℝ) := CliffordAlgebra.ι (posSq2Form ℝ) (1, 0)
  let e2 : CliffordAlgebra (posSq2Form ℝ) := CliffordAlgebra.ι (posSq2Form ℝ) (0, 1)
  have he1 : e1 * e1 = 1 := by
    have h := CliffordAlgebra.ι_sq_scalar (posSq2Form ℝ) (1, 0)
    have hq : posSq2Form ℝ (1, 0) = 1 := by simp [posSq2Form]
    rw [hq, map_one] at h
    exact h
  have he2 : e2 * e2 = 1 := by
    have h := CliffordAlgebra.ι_sq_scalar (posSq2Form ℝ) (0, 1)
    have hq : posSq2Form ℝ (0, 1) = 1 := by simp [posSq2Form]
    rw [hq, map_one] at h
    exact h
  have hanti : e2 * e1 = -(e1 * e2) := by
    have hsum : (e1 + e2) * (e1 + e2) = 2 := by
      have h12 : e1 + e2 = CliffordAlgebra.ι (posSq2Form ℝ) (1, 1) := by
        rw [← map_add]; congr 1; ext <;> simp
      rw [h12, CliffordAlgebra.ι_sq_scalar]
      have hq : posSq2Form ℝ (1, 1) = 2 := by
        simp [posSq2Form]; ring
      rw [hq, map_ofNat]
    have hexp : (e1 + e2) * (e1 + e2) = e1 * e1 + e1 * e2 + e2 * e1 + e2 * e2 := by
      rw [mul_add, add_mul, add_mul]; abel
    rw [hexp, he1, he2] at hsum
    have h0 : e1 * e2 + e2 * e1 = 0 := by
      have : (1 : CliffordAlgebra (posSq2Form ℝ)) + e1 * e2 + e2 * e1 + 1 = 1 + 1 := by
        simpa [show (2 : CliffordAlgebra (posSq2Form ℝ)) = 1 + 1 by norm_num] using hsum
      have h' : (1 + 1) + (e1 * e2 + e2 * e1) = (1 + 1) + 0 := by
        calc (1 + 1) + (e1 * e2 + e2 * e1)
            = 1 + e1 * e2 + e2 * e1 + 1 := by abel
          _ = 1 + 1 := this
          _ = (1 + 1) + 0 := (add_zero _).symm
      exact add_left_cancel h'
    exact eq_neg_of_add_eq_zero_right h0
  let mkCl : ℝ → ℝ → ℝ → ℝ → CliffordAlgebra (posSq2Form ℝ) := fun c0 c1 c2 c3 =>
    algebraMap ℝ _ c0 + c1 • e1 + c2 • e2 + c3 • (e1 * e2)
  have hmk_mul : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : ℝ,
      mkCl a0 a1 a2 a3 * mkCl b0 b1 b2 b3 =
      mkCl (a0 * b0 + a1 * b1 + a2 * b2 - a3 * b3)
           (a0 * b1 + a1 * b0 - a2 * b3 + a3 * b2)
           (a0 * b2 + a1 * b3 + a2 * b0 - a3 * b1)
           (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) := by
    intro a0 a1 a2 a3 b0 b1 b2 b3
    have hc1 : ∀ (x : CliffordAlgebra (posSq2Form ℝ)) (c : ℝ),
        x * e1 * algebraMap ℝ _ c = x * algebraMap ℝ _ c * e1 := by
      intro x c; rw [mul_assoc, (Algebra.commutes c e1).symm, ← mul_assoc]
    have hc2 : ∀ (x : CliffordAlgebra (posSq2Form ℝ)) (c : ℝ),
        x * e2 * algebraMap ℝ _ c = x * algebraMap ℝ _ c * e2 := by
      intro x c; rw [mul_assoc, (Algebra.commutes c e2).symm, ← mul_assoc]
    have h11 : ∀ x : CliffordAlgebra (posSq2Form ℝ), x * e1 * e1 = x := by
      intro x; rw [mul_assoc, he1, mul_one]
    have h22 : ∀ x : CliffordAlgebra (posSq2Form ℝ), x * e2 * e2 = x := by
      intro x; rw [mul_assoc, he2, mul_one]
    have h21 : ∀ x : CliffordAlgebra (posSq2Form ℝ), x * e2 * e1 = -(x * e1 * e2) := by
      intro x; rw [mul_assoc, hanti, mul_neg, mul_assoc]
    simp only [mkCl, Algebra.smul_def, add_mul, mul_add]
    simp only [← mul_assoc]
    simp only [hc1, hc2]
    simp only [h11, h22, h21, neg_mul]
    simp only [map_add, map_sub, map_mul, add_mul, sub_mul]
    abel
  let ψ : Matrix (Fin 2) (Fin 2) ℝ →ₐ[ℝ] CliffordAlgebra (posSq2Form ℝ) :=
    { toFun := fun M =>
        mkCl ((M 0 0 + M 1 1) / 2)
             ((M 0 0 - M 1 1) / 2)
             ((M 0 1 + M 1 0) / 2)
             ((M 0 1 - M 1 0) / 2)
      map_one' := by simp [mkCl]
      map_mul' := fun A B => by
        rw [hmk_mul]
        congr 1 <;> simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      map_zero' := by simp [mkCl]
      map_add' := fun A B => by
        simp only [mkCl, Matrix.add_apply, Algebra.smul_def]
        have h0 : (A 0 0 + B 0 0 + (A 1 1 + B 1 1)) / 2 =
            (A 0 0 + A 1 1) / 2 + (B 0 0 + B 1 1) / 2 := by ring
        have h1 : (A 0 0 + B 0 0 - (A 1 1 + B 1 1)) / 2 =
            (A 0 0 - A 1 1) / 2 + (B 0 0 - B 1 1) / 2 := by ring
        have h2 : (A 0 1 + B 0 1 + (A 1 0 + B 1 0)) / 2 =
            (A 0 1 + A 1 0) / 2 + (B 0 1 + B 1 0) / 2 := by ring
        have h3 : (A 0 1 + B 0 1 - (A 1 0 + B 1 0)) / 2 =
            (A 0 1 - A 1 0) / 2 + (B 0 1 - B 1 0) / 2 := by ring
        rw [h0, h1, h2, h3, map_add, map_add, map_add, map_add, add_mul, add_mul, add_mul]
        abel
      commutes' := fun r => by simp [mkCl, Algebra.algebraMap_eq_smul_one] }
  have hφe1 : φ e1 = τ1 := by
    rw [show φ e1 = f (1, 0) from CliffordAlgebra.lift_ι_apply _ _ _]
    change (1 : ℝ) • τ1 + (0 : ℝ) • τ2 = τ1; simp
  have hφe2 : φ e2 = τ2 := by
    rw [show φ e2 = f (0, 1) from CliffordAlgebra.lift_ι_apply _ _ _]
    change (0 : ℝ) • τ1 + (1 : ℝ) • τ2 = τ2; simp
  have hleft : ψ.comp φ = AlgHom.id ℝ _ := by
    apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.coe_toLinearMap,
      AlgHom.comp_apply, AlgHom.id_apply, map_add, map_smul]
    congr 1
    · congr 1
      change ψ (φ e1) = e1
      rw [hφe1]; simp [ψ, τ1, mkCl]
    · congr 1
      change ψ (φ e2) = e2
      rw [hφe2]; simp [ψ, τ2, mkCl]
  have hright : φ.comp ψ = AlgHom.id ℝ _ := by
    apply AlgHom.ext
    intro M
    change φ (ψ M) = M
    simp only [ψ, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mkCl,
      map_add, AlgHom.commutes, map_smul, map_mul, hφe1, hφe2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [τ1, τ2, Algebra.algebraMap_eq_smul_one] <;> ring
  exact ⟨AlgEquiv.ofAlgHom φ ψ hright hleft⟩

private lemma part2d :
    Nonempty (TensorProduct ℝ (Quaternion ℝ) (Quaternion ℝ) ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ) := by
  let qEquiv : Quaternion ℝ ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun q => ![q.re, q.imI, q.imJ, q.imK]
      invFun := fun v => ⟨v 0, v 1, v 2, v 3⟩
      left_inv := fun q => by ext <;> rfl
      right_inv := fun v => by ext i; fin_cases i <;> rfl
      map_add' := fun a b => by ext i; fin_cases i <;> rfl
      map_smul' := fun c a => by ext i; fin_cases i <;> rfl }
  have hfin_q : Module.finrank ℝ (Quaternion ℝ) = 4 := by
    rw [qEquiv.finrank_eq, Module.finrank_fin_fun]
  have hfin_end : Module.finrank ℝ (Module.End ℝ (Quaternion ℝ)) = 16 := by
    rw [Module.finrank_linearMap, hfin_q]
  have hfin_tens : Module.finrank ℝ (TensorProduct ℝ (Quaternion ℝ) (Quaternion ℝ)) = 16 := by
    rw [Module.finrank_tensorProduct, hfin_q]
  let φL : Quaternion ℝ →ₐ[ℝ] Module.End ℝ (Quaternion ℝ) :=
    { toFun := fun a =>
        { toFun := fun x => a * x
          map_add' := fun x y => mul_add a x y
          map_smul' := fun c x => by
            rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, ← mul_assoc,
              ← Algebra.commutes c a, mul_assoc] }
      map_one' := by apply LinearMap.ext; intro x; simp
      map_mul' := fun a b => by apply LinearMap.ext; intro x; simp [mul_assoc]
      map_zero' := by apply LinearMap.ext; intro x; simp
      map_add' := fun a b => by apply LinearMap.ext; intro x; simp [add_mul]
      commutes' := fun r => by apply LinearMap.ext; intro x; simp [Algebra.smul_def] }
  let φR : Quaternion ℝ →ₐ[ℝ] Module.End ℝ (Quaternion ℝ) :=
    { toFun := fun b =>
        { toFun := fun x => x * star b
          map_add' := fun x y => add_mul x y (star b)
          map_smul' := fun c x => by simp [Algebra.smul_def, mul_assoc] }
      map_one' := by apply LinearMap.ext; intro x; simp
      map_mul' := fun a b => by apply LinearMap.ext; intro x; simp [mul_assoc]
      map_zero' := by apply LinearMap.ext; intro x; simp
      map_add' := fun a b => by apply LinearMap.ext; intro x; simp [mul_add]
      commutes' := fun r => by
        apply LinearMap.ext; intro x
        change x * star (algebraMap ℝ (Quaternion ℝ) r) = r • x
        have hsr : star (algebraMap ℝ (Quaternion ℝ) r) = algebraMap ℝ (Quaternion ℝ) r := by
          ext <;> simp only [q_star_re, q_star_imI, q_star_imJ, q_star_imK,
            q_alg_re, q_alg_imI, q_alg_imJ, q_alg_imK, neg_zero]
        rw [hsr, Algebra.smul_def, Algebra.commutes] }
  have hcomm : ∀ a b : Quaternion ℝ, Commute (φL a) (φR b) := by
    intro a b
    apply LinearMap.ext; intro x
    change a * (x * star b) = (a * x) * star b
    exact (mul_assoc a x (star b)).symm
  let Φ : TensorProduct ℝ (Quaternion ℝ) (Quaternion ℝ) →ₐ[ℝ] Module.End ℝ (Quaternion ℝ) :=
    Algebra.TensorProduct.lift φL φR hcomm
  let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  let qk : Quaternion ℝ := ⟨0, 0, 0, 1⟩
  have hdecomp : ∀ t : TensorProduct ℝ (Quaternion ℝ) (Quaternion ℝ),
      ∃ b0 b1 b2 b3 : Quaternion ℝ,
        t = (1 : Quaternion ℝ) ⊗ₜ[ℝ] b0 + qi ⊗ₜ[ℝ] b1 + qj ⊗ₜ[ℝ] b2 + qk ⊗ₜ[ℝ] b3 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, 0, 0, by simp⟩
    | tmul a b =>
      have ha : a = a.re • (1 : Quaternion ℝ) + a.imI • qi + a.imJ • qj + a.imK • qk :=
        q_decomp a
      refine ⟨a.re • b, a.imI • b, a.imJ • b, a.imK • b, ?_⟩
      conv_lhs => rw [ha]
      simp only [TensorProduct.add_tmul, TensorProduct.smul_tmul]
    | add x y ihx ihy =>
      rcases ihx with ⟨a0, a1, a2, a3, rfl⟩
      rcases ihy with ⟨b0, b1, b2, b3, rfl⟩
      refine ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3, ?_⟩
      simp only [TensorProduct.tmul_add]
      abel
  have hΦ_inj : Function.Injective Φ := by
    change Function.Injective Φ.toLinearMap
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro t ht
    obtain ⟨b0, b1, b2, b3, rfl⟩ := hdecomp t
    have h0 : ∀ x : Quaternion ℝ,
        x * star b0 + qi * x * star b1 + qj * x * star b2 + qk * x * star b3 = 0 := by
      intro x
      have htx : Φ ((1 : Quaternion ℝ) ⊗ₜ b0 + qi ⊗ₜ b1 + qj ⊗ₜ b2 + qk ⊗ₜ b3) x = 0 := by
        have hker : Φ ((1 : Quaternion ℝ) ⊗ₜ b0 + qi ⊗ₜ b1 + qj ⊗ₜ b2 + qk ⊗ₜ b3) = 0 :=
          LinearMap.mem_ker.mp ht
        rw [hker]; rfl
      simpa [Φ, φL, φR, mul_assoc] using htx
    let c0 := star b0
    let c1 := star b1
    let c2 := star b2
    let c3 := star b3
    have e1 : c0 + qi * c1 + qj * c2 + qk * c3 = 0 := by simpa [c0, c1, c2, c3] using h0 1
    have e2 : qi * c0 + qi * qi * c1 + qj * qi * c2 + qk * qi * c3 = 0 := by
      simpa [c0, c1, c2, c3] using h0 qi
    have e3 : qj * c0 + qi * qj * c1 + qj * qj * c2 + qk * qj * c3 = 0 := by
      simpa [c0, c1, c2, c3] using h0 qj
    have e4 : qk * c0 + qi * qk * c1 + qj * qk * c2 + qk * qk * c3 = 0 := by
      simpa [c0, c1, c2, c3] using h0 qk
    have hii : qi * qi = -1 := by
      apply QuaternionAlgebra.ext
      · rw [q_mul_re, q_neg_re, q_one_re]; norm_num [qi]
      · rw [q_mul_imI, q_neg_imI, q_one_imI]; norm_num [qi]
      · rw [q_mul_imJ, q_neg_imJ, q_one_imJ]; norm_num [qi]
      · rw [q_mul_imK, q_neg_imK, q_one_imK]; norm_num [qi]
    have hjj : qj * qj = -1 := by
      apply QuaternionAlgebra.ext
      · rw [q_mul_re, q_neg_re, q_one_re]; norm_num [qj]
      · rw [q_mul_imI, q_neg_imI, q_one_imI]; norm_num [qj]
      · rw [q_mul_imJ, q_neg_imJ, q_one_imJ]; norm_num [qj]
      · rw [q_mul_imK, q_neg_imK, q_one_imK]; norm_num [qj]
    have hkk : qk * qk = -1 := by
      apply QuaternionAlgebra.ext
      · rw [q_mul_re, q_neg_re, q_one_re]; norm_num [qk]
      · rw [q_mul_imI, q_neg_imI, q_one_imI]; norm_num [qk]
      · rw [q_mul_imJ, q_neg_imJ, q_one_imJ]; norm_num [qk]
      · rw [q_mul_imK, q_neg_imK, q_one_imK]; norm_num [qk]
    have hij : qi * qj = qk := by
      apply QuaternionAlgebra.ext
      · rw [q_mul_re]; norm_num [qi, qj, qk]
      · rw [q_mul_imI]; norm_num [qi, qj, qk]
      · rw [q_mul_imJ]; norm_num [qi, qj, qk]
      · rw [q_mul_imK]; norm_num [qi, qj, qk]
    have hji : qj * qi = -qk := by
      apply QuaternionAlgebra.ext
      · rw [q_mul_re, q_neg_re]; norm_num [qi, qj, qk]
      · rw [q_mul_imI, q_neg_imI]; norm_num [qi, qj, qk]
      · rw [q_mul_imJ, q_neg_imJ]; norm_num [qi, qj, qk]
      · rw [q_mul_imK, q_neg_imK]; norm_num [qi, qj, qk]
    have hjk : qj * qk = qi := by
      apply QuaternionAlgebra.ext
      · rw [q_mul_re]; norm_num [qi, qj, qk]
      · rw [q_mul_imI]; norm_num [qi, qj, qk]
      · rw [q_mul_imJ]; norm_num [qi, qj, qk]
      · rw [q_mul_imK]; norm_num [qi, qj, qk]
    have hkj : qk * qj = -qi := by
      apply QuaternionAlgebra.ext
      · rw [q_mul_re, q_neg_re]; norm_num [qi, qj, qk]
      · rw [q_mul_imI, q_neg_imI]; norm_num [qi, qj, qk]
      · rw [q_mul_imJ, q_neg_imJ]; norm_num [qi, qj, qk]
      · rw [q_mul_imK, q_neg_imK]; norm_num [qi, qj, qk]
    have hki : qk * qi = qj := by
      apply QuaternionAlgebra.ext
      · rw [q_mul_re]; norm_num [qi, qj, qk]
      · rw [q_mul_imI]; norm_num [qi, qj, qk]
      · rw [q_mul_imJ]; norm_num [qi, qj, qk]
      · rw [q_mul_imK]; norm_num [qi, qj, qk]
    have hik : qi * qk = -qj := by
      apply QuaternionAlgebra.ext
      · rw [q_mul_re, q_neg_re]; norm_num [qi, qj, qk]
      · rw [q_mul_imI, q_neg_imI]; norm_num [qi, qj, qk]
      · rw [q_mul_imJ, q_neg_imJ]; norm_num [qi, qj, qk]
      · rw [q_mul_imK, q_neg_imK]; norm_num [qi, qj, qk]
    have e2' : c0 + qi * c1 - qj * c2 - qk * c3 = 0 := by
      have h := congrArg (fun z => -qi * z) e2
      simp only [mul_add, mul_zero, neg_mul, ← mul_assoc, hii, hji, hki, hik, hij,
        neg_neg, one_mul, mul_neg] at h
      simpa [sub_eq_add_neg, add_assoc] using h
    have e3' : c0 - qi * c1 + qj * c2 - qk * c3 = 0 := by
      have h := congrArg (fun z => -qj * z) e3
      simp only [mul_add, mul_zero, neg_mul, ← mul_assoc, hjj, hij, hkj, hjk, hji,
        neg_neg, one_mul, mul_neg] at h
      simpa [sub_eq_add_neg, add_assoc] using h
    have e4' : c0 - qi * c1 - qj * c2 + qk * c3 = 0 := by
      have h := congrArg (fun z => -qk * z) e4
      simp only [mul_add, mul_zero, neg_mul, ← mul_assoc, hkk, hik, hjk, hkj, hki,
        neg_neg, one_mul, mul_neg] at h
      simpa [sub_eq_add_neg, add_assoc] using h
    have hc4 : ∀ x : Quaternion ℝ, x + x + x + x = 0 → x = 0 := by
      intro x hx
      have h4x : (4 : ℝ) • x = 0 := by
        have h : (4 : ℝ) • x = x + x + x + x := by
          rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]
        rw [h, hx]
      exact (smul_eq_zero.mp h4x).resolve_left (by norm_num)
    have hc0 : c0 = 0 := hc4 c0 (by
      have h : (c0 + qi * c1 + qj * c2 + qk * c3) + (c0 + qi * c1 - qj * c2 - qk * c3) +
        (c0 - qi * c1 + qj * c2 - qk * c3) + (c0 - qi * c1 - qj * c2 + qk * c3) = 0 := by
        rw [e1, e2', e3', e4']; simp
      simpa [sub_eq_add_neg] using (by abel_nf at h ⊢; exact h : c0 + c0 + c0 + c0 = 0))
    have hc1 : c1 = 0 := by
      have hqi1 : qi * c1 = 0 := hc4 (qi * c1) (by
        have h : (c0 + qi * c1 + qj * c2 + qk * c3) + (c0 + qi * c1 - qj * c2 - qk * c3) -
          (c0 - qi * c1 + qj * c2 - qk * c3) - (c0 - qi * c1 - qj * c2 + qk * c3) = 0 := by
          rw [e1, e2', e3', e4']; simp
        abel_nf at h ⊢; exact h)
      have := congrArg (fun z => -qi * z) hqi1
      simp only [neg_mul, ← mul_assoc, hii, neg_neg, one_mul, mul_zero] at this
      exact this
    have hc2 : c2 = 0 := by
      have hqj2 : qj * c2 = 0 := hc4 (qj * c2) (by
        have h : (c0 + qi * c1 + qj * c2 + qk * c3) - (c0 + qi * c1 - qj * c2 - qk * c3) +
          (c0 - qi * c1 + qj * c2 - qk * c3) - (c0 - qi * c1 - qj * c2 + qk * c3) = 0 := by
          rw [e1, e2', e3', e4']; simp
        abel_nf at h ⊢; exact h)
      have := congrArg (fun z => -qj * z) hqj2
      simp only [neg_mul, ← mul_assoc, hjj, neg_neg, one_mul, mul_zero] at this
      exact this
    have hc3 : c3 = 0 := by
      have hqk3 : qk * c3 = 0 := hc4 (qk * c3) (by
        have h : (c0 + qi * c1 + qj * c2 + qk * c3) - (c0 + qi * c1 - qj * c2 - qk * c3) -
          (c0 - qi * c1 + qj * c2 - qk * c3) + (c0 - qi * c1 - qj * c2 + qk * c3) = 0 := by
          rw [e1, e2', e3', e4']; simp
        abel_nf at h ⊢; exact h)
      have := congrArg (fun z => -qk * z) hqk3
      simp only [neg_mul, ← mul_assoc, hkk, neg_neg, one_mul, mul_zero] at this
      exact this
    have hb0 : b0 = 0 := by rw [← star_star b0]; simpa [c0] using congrArg star hc0
    have hb1 : b1 = 0 := by rw [← star_star b1]; simpa [c1] using congrArg star hc1
    have hb2 : b2 = 0 := by rw [← star_star b2]; simpa [c2] using congrArg star hc2
    have hb3 : b3 = 0 := by rw [← star_star b3]; simpa [c3] using congrArg star hc3
    simp [hb0, hb1, hb2, hb3]
  have : FiniteDimensional ℝ (Quaternion ℝ) := qEquiv.symm.finiteDimensional
  have hΦ_bij : Function.Bijective Φ :=
    ⟨hΦ_inj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hfin_tens, hfin_end]) |>.mp hΦ_inj⟩
  let e1 : TensorProduct ℝ (Quaternion ℝ) (Quaternion ℝ) ≃ₐ[ℝ] Module.End ℝ (Quaternion ℝ) :=
    AlgEquiv.ofBijective Φ hΦ_bij
  let e2 : Module.End ℝ (Quaternion ℝ) ≃ₐ[ℝ] Module.End ℝ (Fin 4 → ℝ) :=
    { toFun := fun f => (qEquiv.toLinearMap.comp f).comp qEquiv.symm.toLinearMap
      invFun := fun g => (qEquiv.symm.toLinearMap.comp g).comp qEquiv.toLinearMap
      left_inv := fun f => by apply LinearMap.ext; intro x; simp
      right_inv := fun g => by apply LinearMap.ext; intro v; simp
      map_mul' := fun f₁ f₂ => by apply LinearMap.ext; intro v; simp
      map_add' := fun f₁ f₂ => by apply LinearMap.ext; intro v; simp
      commutes' := fun r => by apply LinearMap.ext; intro v; simp [Algebra.algebraMap_eq_smul_one] }
  let e3 : Module.End ℝ (Fin 4 → ℝ) ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
    LinearMap.toMatrixAlgEquiv'
  exact ⟨(e1.trans e2).trans e3⟩

private lemma part2e :
    Nonempty (TensorProduct ℝ ℂ (Quaternion ℝ) ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) := by
  let gR : Quaternion ℝ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun q =>
        !![(q.re : ℂ) + (q.imI : ℂ) * Complex.I, (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I;
           -(q.imJ : ℂ) + (q.imK : ℂ) * Complex.I, (q.re : ℂ) - (q.imI : ℂ) * Complex.I]
      map_one' := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [q_one_re, q_one_imI, q_one_imJ, q_one_imK]
      map_mul' := fun a b => by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        · linear_combination -((a.imI : ℂ) * b.imI + (a.imK : ℂ) * b.imK) * Complex.I_sq
        · linear_combination -((a.imI : ℂ) * b.imK - (a.imK : ℂ) * b.imI) * Complex.I_sq
        · linear_combination -((a.imK : ℂ) * b.imI - (a.imI : ℂ) * b.imK) * Complex.I_sq
        · linear_combination -((a.imI : ℂ) * b.imI + (a.imK : ℂ) * b.imK) * Complex.I_sq
      map_zero' := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [q_zero_re, q_zero_imI, q_zero_imJ, q_zero_imK]
      map_add' := fun a b => by
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
      commutes' := fun r => by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Algebra.algebraMap_eq_smul_one, q_one_re, q_one_imI, q_one_imJ, q_one_imK] }
  let fR : ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    (Algebra.ofId ℂ (Matrix (Fin 2) (Fin 2) ℂ)).restrictScalars ℝ
  have hcomm : ∀ z q, Commute (fR z) (gR q) := by
    intro z q
    change Algebra.ofId ℂ _ z * gR q = gR q * Algebra.ofId ℂ _ z
    exact Algebra.commutes z (gR q)
  let φR : TensorProduct ℝ ℂ (Quaternion ℝ) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    Algebra.TensorProduct.lift fR gR hcomm
  let φ : TensorProduct ℝ ℂ (Quaternion ℝ) →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { φR with
      commutes' := fun z => by
        change φR (z ⊗ₜ[ℝ] (1 : Quaternion ℝ)) = algebraMap ℂ _ z
        simp [φR, fR] }
  let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  let qk : Quaternion ℝ := ⟨0, 0, 0, 1⟩
  let ψFun : Matrix (Fin 2) (Fin 2) ℂ → TensorProduct ℝ ℂ (Quaternion ℝ) := fun M =>
    ((M 0 0 + M 1 1) / 2) ⊗ₜ[ℝ] (1 : Quaternion ℝ) +
    (-((M 0 0 - M 1 1) * Complex.I / 2)) ⊗ₜ[ℝ] qi +
    ((M 0 1 - M 1 0) / 2) ⊗ₜ[ℝ] qj +
    (-((M 0 1 + M 1 0) * Complex.I / 2)) ⊗ₜ[ℝ] qk
  have hright : ∀ M, φ (ψFun M) = M := by
    intro M
    change φR (ψFun M) = M
    simp only [ψFun, φR, map_add, Algebra.TensorProduct.lift_tmul, fR, gR]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qi, qj, qk, Algebra.algebraMap_eq_smul_one, q_one_re, q_one_imI, q_one_imJ, q_one_imK]
    · linear_combination -((M 0 0 - M 1 1) / 2) * Complex.I_sq
    · linear_combination -((M 0 1 + M 1 0) / 2) * Complex.I_sq
    · linear_combination -((M 0 1 + M 1 0) / 2) * Complex.I_sq
    · linear_combination ((M 0 0 - M 1 1) / 2) * Complex.I_sq
  have hleft : ∀ t, ψFun (φ t) = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp [ψFun]
    | tmul z q =>
      have hφ : φ (z ⊗ₜ[ℝ] q) = z • gR q := by
        change Algebra.ofId ℂ _ z * gR q = z • gR q
        simp [Algebra.algebraMap_eq_smul_one]
      rw [hφ]
      have hq : q = q.re • (1 : Quaternion ℝ) + q.imI • qi + q.imJ • qj + q.imK • qk :=
        q_decomp q
      conv_rhs => rw [hq]
      simp only [TensorProduct.tmul_add, TensorProduct.tmul_smul]
      simp only [ψFun, gR, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul]
      have h0 : (z * ((q.re : ℂ) + (q.imI : ℂ) * Complex.I) +
          z * ((q.re : ℂ) - (q.imI : ℂ) * Complex.I)) / 2 = q.re • z := by
        simp [Complex.real_smul]; ring
      have h1 : -((z * ((q.re : ℂ) + (q.imI : ℂ) * Complex.I) -
          z * ((q.re : ℂ) - (q.imI : ℂ) * Complex.I)) * Complex.I / 2) = q.imI • z := by
        simp only [Complex.real_smul]
        linear_combination -(z * (q.imI : ℂ)) * Complex.I_sq
      have h2 : (z * ((q.imJ : ℂ) + (q.imK : ℂ) * Complex.I) -
          z * (-(q.imJ : ℂ) + (q.imK : ℂ) * Complex.I)) / 2 = q.imJ • z := by
        simp [Complex.real_smul]; ring
      have h3 : -((z * ((q.imJ : ℂ) + (q.imK : ℂ) * Complex.I) +
          z * (-(q.imJ : ℂ) + (q.imK : ℂ) * Complex.I)) * Complex.I / 2) = q.imK • z := by
        simp only [Complex.real_smul]
        linear_combination -(z * (q.imK : ℂ)) * Complex.I_sq
      rw [h0, h1, h2, h3]
      simp only [TensorProduct.smul_tmul']
    | add x y ihx ihy =>
      rw [map_add]
      have hψ_add : ∀ A B, ψFun (A + B) = ψFun A + ψFun B := by
        intro A B
        simp only [ψFun, Matrix.add_apply]
        have h0 : (A 0 0 + B 0 0 + (A 1 1 + B 1 1)) / 2 =
            (A 0 0 + A 1 1) / 2 + (B 0 0 + B 1 1) / 2 := by ring
        have h1 : -((A 0 0 + B 0 0 - (A 1 1 + B 1 1)) * Complex.I / 2) =
            -((A 0 0 - A 1 1) * Complex.I / 2) + -((B 0 0 - B 1 1) * Complex.I / 2) := by ring
        have h2 : (A 0 1 + B 0 1 - (A 1 0 + B 1 0)) / 2 =
            (A 0 1 - A 1 0) / 2 + (B 0 1 - B 1 0) / 2 := by ring
        have h3 : -((A 0 1 + B 0 1 + (A 1 0 + B 1 0)) * Complex.I / 2) =
            -((A 0 1 + A 1 0) * Complex.I / 2) + -((B 0 1 + B 1 0) * Complex.I / 2) := by ring
        rw [h0, h1, h2, h3, TensorProduct.add_tmul, TensorProduct.add_tmul,
          TensorProduct.add_tmul, TensorProduct.add_tmul]
        abel
      rw [hψ_add, ihx, ihy]
  exact ⟨AlgEquiv.ofBijective φ ⟨Function.LeftInverse.injective hleft,
    Function.RightInverse.surjective hright⟩⟩

private lemma part3
    (M : Type) [CommMonoid M] :
    (∀ (G : Type) [CommGroup G] (f : M →* G),
      ∃! g : GrpCompletion M →* G, ∀ m : M, g (grpInc M m) = f m) ∧
    (Function.Injective (grpInc M) ↔ ∀ a b c : M, a * c = b * c → a = b) ∧
    (∀ (R : Type) [CommRing R] (f : MonoidAlgebra ℤ M →+* R),
      (∀ m : M, IsUnit (f (MonoidAlgebra.of ℤ M m))) →
      ∃! g : MonoidAlgebra ℤ (GrpCompletion M) →+* R,
        ∀ m : M, g (MonoidAlgebra.of ℤ (GrpCompletion M) (grpInc M m)) =
          f (MonoidAlgebra.of ℤ M m)) := by
  have huniv : ∀ (G : Type) [CommGroup G] (f : M →* G),
      ∃! g : GrpCompletion M →* G, ∀ m : M, g (grpInc M m) = f m := by
    intro G _ f
    let g₀ : M × M →* G :=
      { toFun := fun p => f p.1 * (f p.2)⁻¹
        map_one' := by simp
        map_mul' := fun p q => by
          simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_inv]
          ac_rfl }
    have hker : grpCon M ≤ Con.ker g₀ := by
      rintro p q ⟨e, h⟩
      change f p.1 * (f p.2)⁻¹ = f q.1 * (f q.2)⁻¹
      have hf : f (p.1 * q.2 * e) = f (q.1 * p.2 * e) := congrArg f h
      simp only [map_mul] at hf
      have hf' : f p.1 * f q.2 = f q.1 * f p.2 := mul_right_cancel hf
      calc f p.1 * (f p.2)⁻¹ = (f p.1 * f q.2) * (f q.2)⁻¹ * (f p.2)⁻¹ := by
            simp [mul_assoc]
        _ = (f q.1 * f p.2) * (f q.2)⁻¹ * (f p.2)⁻¹ := by rw [hf']
        _ = f q.1 * (f q.2)⁻¹ := by
            calc (f q.1 * f p.2) * (f q.2)⁻¹ * (f p.2)⁻¹
                = f q.1 * (f q.2)⁻¹ * (f p.2 * (f p.2)⁻¹) := by ac_rfl
              _ = f q.1 * (f q.2)⁻¹ := by simp
    let gLift := (grpCon M).lift g₀ hker
    let g : GrpCompletion M →* G :=
      { toFun := gLift
        map_one' := gLift.map_one
        map_mul' := gLift.map_mul }
    refine ⟨g, ?_, ?_⟩
    · intro m
      change f m * (f 1)⁻¹ = f m
      simp
    · intro g' hg'
      apply MonoidHom.ext
      intro x
      refine Quotient.inductionOn' x (fun p => ?_)
      have hsplit : ((grpCon M).toQuotient p : GrpCompletion M) =
          grpInc M p.1 * (grpInc M p.2)⁻¹ := by
        apply (grpCon M).eq.mpr
        exact ⟨1, by simp [mul_comm]⟩
      change g' ((grpCon M).toQuotient p) = g ((grpCon M).toQuotient p)
      rw [hsplit, map_mul, map_mul, map_inv, map_inv, hg' p.1, hg' p.2]
      have hgm : ∀ m, g (grpInc M m) = f m := fun m => by
        change f m * (f 1)⁻¹ = f m; simp
      rw [hgm p.1, hgm p.2]
  have hinj : Function.Injective (grpInc M) ↔ ∀ a b c : M, a * c = b * c → a = b := by
    constructor
    · intro h a b c habc
      apply h
      apply (grpCon M).eq.mpr
      exact ⟨c, by simpa using habc⟩
    · intro hcancel a b hab
      obtain ⟨e, he⟩ := (grpCon M).eq.mp hab
      exact hcancel a b e (by simpa using he)
  refine ⟨huniv, hinj, ?_⟩
  intro R _ f hunit
  let fU : M →* Rˣ :=
    { toFun := fun m => (hunit m).unit
      map_one' := by
        apply Units.ext
        change f (MonoidAlgebra.of ℤ M 1) = 1
        rw [map_one, map_one]
      map_mul' := fun a b => by
        apply Units.ext
        change f (MonoidAlgebra.of ℤ M (a * b)) =
          f (MonoidAlgebra.of ℤ M a) * f (MonoidAlgebra.of ℤ M b)
        rw [map_mul, map_mul] }
  obtain ⟨gU, hgU, hgU_uniq⟩ := huniv Rˣ fU
  let gMon : GrpCompletion M →* R := (Units.coeHom R).comp gU
  let g : MonoidAlgebra ℤ (GrpCompletion M) →+* R :=
    (MonoidAlgebra.lift ℤ R (GrpCompletion M) gMon).toRingHom
  have hg_of : ∀ x : GrpCompletion M, g (MonoidAlgebra.of ℤ (GrpCompletion M) x) = gMon x :=
    fun x => congrArg (fun h : GrpCompletion M →* R => h x)
      ((MonoidAlgebra.lift ℤ R (GrpCompletion M)).symm_apply_apply gMon)
  refine ⟨g, ?_, ?_⟩
  · intro m
    rw [hg_of (grpInc M m)]
    change ((gU (grpInc M m) : Rˣ) : R) = f (MonoidAlgebra.of ℤ M m)
    rw [hgU m]
    exact (hunit m).unit_spec
  · intro g' hg'
    let g'Mon : GrpCompletion M →* R :=
      g'.toMonoidHom.comp (MonoidAlgebra.of ℤ (GrpCompletion M))
    have hg'_units : ∀ x : GrpCompletion M, IsUnit (g'Mon x) := fun x =>
      (Group.isUnit x).map g'Mon
    let g'U : GrpCompletion M →* Rˣ :=
      { toFun := fun x => (hg'_units x).unit
        map_one' := by
          apply Units.ext
          change g'Mon 1 = 1
          exact map_one g'Mon
        map_mul' := fun x y => by
          apply Units.ext
          change g'Mon (x * y) = g'Mon x * g'Mon y
          exact map_mul g'Mon x y }
    have hg'U_eq : g'U = gU := by
      apply hgU_uniq
      intro m
      apply Units.ext
      change g' (MonoidAlgebra.of ℤ (GrpCompletion M) (grpInc M m)) =
        f (MonoidAlgebra.of ℤ M m)
      exact hg' m
    have hg'_mon : g'Mon = gMon := by
      ext x
      have hx := congrArg (fun h : GrpCompletion M →* Rˣ => (h x : R)) hg'U_eq
      simpa [g'U, gMon] using hx
    have h1 : g'.toIntAlgHom = MonoidAlgebra.lift ℤ R (GrpCompletion M) gMon := by
      apply (MonoidAlgebra.lift ℤ R (GrpCompletion M)).symm.injective
      rw [Equiv.symm_apply_apply]
      exact hg'_mon
    exact congrArg AlgHom.toRingHom h1

private lemma part4a
    (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (J : V →ₗ[ℝ] V) (hJ : J.comp J = -LinearMap.id) :
    2 ∣ Module.finrank ℝ V := by
  have hJJ : ∀ v : V, J (J v) = -v := fun v => congrArg (fun f : V →ₗ[ℝ] V => f v) hJ
  let : Module ℂ V :=
    { smul := fun z v => z.re • v + z.im • J v
      one_smul := fun v => by change (1 : ℂ).re • v + (1 : ℂ).im • J v = v; simp
      mul_smul := fun z w v => by
        change (z * w).re • v + (z * w).im • J v =
          z.re • (w.re • v + w.im • J v) + z.im • J (w.re • v + w.im • J v)
        simp only [Complex.mul_re, Complex.mul_im, map_add, map_smul, hJJ, smul_add, smul_neg,
          smul_smul, sub_smul, add_smul]
        abel
      smul_zero := fun z => by change z.re • (0 : V) + z.im • J 0 = 0; simp
      smul_add := fun z v w => by
        change z.re • (v + w) + z.im • J (v + w) =
          (z.re • v + z.im • J v) + (z.re • w + z.im • J w)
        simp [smul_add]; abel
      add_smul := fun z w v => by
        change (z + w).re • v + (z + w).im • J v =
          (z.re • v + z.im • J v) + (w.re • v + w.im • J v)
        simp [add_smul]; abel
      zero_smul := fun v => by change (0 : ℂ).re • v + (0 : ℂ).im • J v = 0; simp }
  let : IsScalarTower ℝ ℂ V :=
    { smul_assoc := fun r z v => by
        change (r • z).re • v + (r • z).im • J v = r • (z.re • v + z.im • J v)
        simp [smul_add, smul_smul] }
  have hmul := Module.finrank_mul_finrank ℝ ℂ V
  rw [Complex.finrank_real_complex] at hmul
  exact ⟨Module.finrank ℂ V, hmul.symm⟩

private lemma part4b
    (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (I J : V →ₗ[ℝ] V) (hI : I.comp I = -LinearMap.id) (hJ : J.comp J = -LinearMap.id)
    (hIJ : I.comp J = -(J.comp I)) :
    4 ∣ Module.finrank ℝ V := by
  have hII : ∀ v : V, I (I v) = -v := fun v => congrArg (fun f : V →ₗ[ℝ] V => f v) hI
  have hJJ : ∀ v : V, J (J v) = -v := fun v => congrArg (fun f : V →ₗ[ℝ] V => f v) hJ
  have hJI : ∀ v : V, J (I v) = -I (J v) := fun v => by
    have h := congrArg (fun f : V →ₗ[ℝ] V => f v) hIJ
    change I (J v) = -J (I v) at h
    rw [h, neg_neg]
  let : Module (Quaternion ℝ) V :=
    { smul := fun q v => q.re • v + q.imI • I v + q.imJ • J v + q.imK • I (J v)
      one_smul := fun v => by
        show (1 : ℝ) • v + (0 : ℝ) • I v + (0 : ℝ) • J v + (0 : ℝ) • I (J v) = v
        simp
      mul_smul := fun a b v => by
        change (a * b).re • v + (a * b).imI • I v + (a * b).imJ • J v + (a * b).imK • I (J v) =
          a.re • (b.re • v + b.imI • I v + b.imJ • J v + b.imK • I (J v)) +
          a.imI • I (b.re • v + b.imI • I v + b.imJ • J v + b.imK • I (J v)) +
          a.imJ • J (b.re • v + b.imI • I v + b.imJ • J v + b.imK • I (J v)) +
          a.imK • I (J (b.re • v + b.imI • I v + b.imJ • J v + b.imK • I (J v)))
        simp only [q_mul_re, q_mul_imI, q_mul_imJ, q_mul_imK,
          map_add, map_smul, map_neg, hII, hJJ, hJI, smul_add, smul_neg, smul_smul,
          add_smul, sub_smul, neg_neg]
        abel
      smul_zero := fun q => by
        change q.re • (0 : V) + q.imI • I 0 + q.imJ • J 0 + q.imK • I (J 0) = 0
        simp
      smul_add := fun q v w => by
        change q.re • (v + w) + q.imI • I (v + w) + q.imJ • J (v + w) + q.imK • I (J (v + w)) =
          (q.re • v + q.imI • I v + q.imJ • J v + q.imK • I (J v)) +
          (q.re • w + q.imI • I w + q.imJ • J w + q.imK • I (J w))
        simp [map_add, smul_add]; abel
      add_smul := fun a b v => by
        change (a + b).re • v + (a + b).imI • I v + (a + b).imJ • J v + (a + b).imK • I (J v) =
          (a.re • v + a.imI • I v + a.imJ • J v + a.imK • I (J v)) +
          (b.re • v + b.imI • I v + b.imJ • J v + b.imK • I (J v))
        simp only [q_add_re, q_add_imI, q_add_imJ, q_add_imK, add_smul]
        abel
      zero_smul := fun v => by
        show (0 : ℝ) • v + (0 : ℝ) • I v + (0 : ℝ) • J v + (0 : ℝ) • I (J v) = 0
        simp }
  let : IsScalarTower ℝ (Quaternion ℝ) V :=
    { smul_assoc := fun r q v => by
        change (r • q).re • v + (r • q).imI • I v + (r • q).imJ • J v + (r • q).imK • I (J v) =
          r • (q.re • v + q.imI • I v + q.imJ • J v + q.imK • I (J v))
        simp [smul_add, smul_smul] }
  let qEquiv : Quaternion ℝ ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun q => ![q.re, q.imI, q.imJ, q.imK]
      invFun := fun v => ⟨v 0, v 1, v 2, v 3⟩
      left_inv := fun q => by ext <;> rfl
      right_inv := fun v => by ext i; fin_cases i <;> rfl
      map_add' := fun a b => by ext i; fin_cases i <;> rfl
      map_smul' := fun c a => by ext i; fin_cases i <;> rfl }
  have hH : Module.finrank ℝ (Quaternion ℝ) = 4 := by
    rw [qEquiv.finrank_eq, Module.finrank_fin_fun]
  have : FiniteDimensional ℝ (Quaternion ℝ) := qEquiv.symm.finiteDimensional
  have hmul := Module.finrank_mul_finrank ℝ (Quaternion ℝ) V
  rw [hH] at hmul
  exact ⟨Module.finrank (Quaternion ℝ) V, hmul.symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_451321.main :=
  ⟨part1a, part1b, part2a, part2b, part2c, part2d, part2e, part3, part4a, part4b⟩
