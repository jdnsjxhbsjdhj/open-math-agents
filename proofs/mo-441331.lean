import OMAStatements.S_mo_441331

open OMA.S_mo_441331

namespace O264C

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem self_ortho (A : V →ₗ[ℝ] V) (hA : ∀ v w, inner ℝ (A v) w = -inner ℝ v (A w)) (v : V) :
    inner ℝ v (A v) = 0 := by
  have h := hA v v
  rw [real_inner_comm] at h
  linarith

theorem norm_img (A : V →ₗ[ℝ] V) (hA : ∀ v w, inner ℝ (A v) w = -inner ℝ v (A w))
    (hA2 : ∀ v, A (A v) = -v) (v : V) : inner ℝ (A v) (A v) = ‖v‖ ^ 2 := by
  rw [hA, hA2, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]

theorem cross (A B : V →ₗ[ℝ] V) (hA : ∀ v w, inner ℝ (A v) w = -inner ℝ v (A w))
    (hB : ∀ v w, inner ℝ (B v) w = -inner ℝ v (B w)) (hAB : ∀ v, A (B v) = -(B (A v))) (v : V) :
    inner ℝ (A v) (B v) = 0 := by
  have h1 : inner ℝ (A v) (B v) = inner ℝ v (B (A v)) := by
    rw [hA, hAB, inner_neg_right, neg_neg]
  have h2 := hB v (A v)
  have h3 : inner ℝ (B v) (A v) = inner ℝ (A v) (B v) := real_inner_comm _ _
  linarith

theorem gram {m : ℕ} (J : Fin m → V →ₗ[ℝ] V) (hJ : IsCliffordModule m J) (v : V) (i j : Fin m) :
    inner ℝ (J i v) (J j v) = if i = j then ‖v‖ ^ 2 else 0 := by
  obtain ⟨h1, h2, h3⟩ := hJ
  split_ifs with h
  · subst h
    exact norm_img _ (h1 i) (h2 i) v
  · exact cross _ _ (h1 i) (h1 j) (h3 i j h) v

theorem sum_inner_sum {m : ℕ} (J : Fin m → V →ₗ[ℝ] V) (hJ : IsCliffordModule m J) (v : V)
    (x : Fin m → ℝ) :
    inner ℝ (∑ i, x i • J i v) (∑ i, x i • J i v) = (∑ i, x i ^ 2) * ‖v‖ ^ 2 := by
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, gram J hJ v]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem cliff_norm {m : ℕ} (J : Fin m → V →ₗ[ℝ] V) (hJ : IsCliffordModule m J) (x0 : ℝ)
    (x : Fin m → ℝ) (v : V) : ‖cliff J x0 x v‖ ^ 2 = (x0 ^ 2 + ∑ i, x i ^ 2) * ‖v‖ ^ 2 := by
  have hS : inner ℝ v (∑ i, x i • J i v) = 0 := by
    simp [inner_sum, real_inner_smul_right, self_ortho _ (hJ.1 _)]
  unfold cliff
  rw [norm_add_sq_real, real_inner_smul_left, hS, norm_smul, ← real_inner_self_eq_norm_sq
    (∑ i, x i • J i v), sum_inner_sum J hJ v x, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem hopf_sphere {m : ℕ} (J : Fin m → V →ₗ[ℝ] V) (hJ : IsCliffordModule m J) (x0 : ℝ)
    (x : Fin m → ℝ) (v : V) :
    (hopfCon J x0 x v).1 ^ 2 + ‖(hopfCon J x0 x v).2‖ ^ 2 =
      (x0 ^ 2 + ∑ i, x i ^ 2 + ‖v‖ ^ 2) ^ 2 := by
  simp only [hopfCon]
  rw [norm_smul, mul_pow, cliff_norm J hJ]
  norm_num
  ring

theorem deform {m : ℕ} (J : Fin m → V →ₗ[ℝ] V) (hJ : IsCliffordModule m J) (J' : V →ₗ[ℝ] V)
    (s1 : ∀ v w, inner ℝ (J' v) w = -inner ℝ v (J' w)) (s2 : ∀ v, J' (J' v) = -v)
    (s3 : ∀ i v, J i (J' v) = -(J' (J i v))) (t x0 : ℝ) (x : Fin m → ℝ) (v : V)
    (hx : x0 ^ 2 + ∑ i, x i ^ 2 = 1) :
    ‖Real.cos t • cliff J x0 x v + Real.sin t • J' v‖ ^ 2 = ‖v‖ ^ 2 := by
  have hc : inner ℝ (cliff J x0 x v) (J' v) = 0 := by
    unfold cliff
    rw [inner_add_left, real_inner_smul_left, self_ortho _ s1, sum_inner]
    simp [real_inner_smul_left, cross _ _ (hJ.1 _) s1 (s3 _)]
  have hn : ‖J' v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, norm_img _ s1 s2]
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hc, norm_smul, norm_smul,
    mul_pow, mul_pow, cliff_norm J hJ, hx, hn, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]
  linear_combination ‖v‖ ^ 2 * Real.cos_sq_add_sin_sq t

theorem quat : IsCliffordModule 3 quatJ := by
  have hq : ∀ i v, quatJ i v = qunit i * v := fun i v => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i v w
    rw [hq, hq, Quaternion.inner_def, Quaternion.inner_def]
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    fin_cases i <;> simp [qunit] <;> ring
  · intro i v
    rw [hq, hq]
    ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg] <;>
    fin_cases i <;> simp [qunit] <;> ring
  · intro i j hij v
    rw [hq, hq, hq, hq]
    ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg] <;>
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp [qunit] <;> ring

end O264C

open O264C in
theorem OMA.solution : type_of% @OMA.S_mo_441331.main :=
  ⟨fun V _ _ m J hJ => ⟨cliff_norm J hJ, hopf_sphere J hJ, deform J hJ⟩, quat⟩
