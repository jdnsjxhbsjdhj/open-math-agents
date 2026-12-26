import OMAStatements.S_g_input_sparsity_spectral_lra

namespace SpectralLRAProof

open OMA.S_g_input_sparsity_spectral_lra

private lemma matVec_add {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matVec (M + N) x = matVec M x + matVec N x := by
  ext i
  simp [matVec, Matrix.add_mulVec]

private lemma matVec_sub {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matVec (M - N) x = matVec M x - matVec N x := by
  ext i
  simp [matVec, Matrix.sub_mulVec]

private lemma matVec_neg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matVec (-M) x = -matVec M x := by
  ext i
  simp [matVec, Matrix.neg_mulVec]

private lemma matVec_zero {m n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    matVec (0 : Matrix (Fin m) (Fin n) ℝ) x = 0 := by
  ext i
  simp [matVec]

private lemma matVec_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    matVec (1 : Matrix (Fin n) (Fin n) ℝ) x = x := by
  ext i
  simp [matVec]

private lemma matVec_mul {m p n : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (N : Matrix (Fin p) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matVec (M * N) x = matVec M (matVec N x) := by
  ext i
  simp [matVec, Matrix.mulVec_mulVec]

private lemma matVec_map_add {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    matVec M (x + y) = matVec M x + matVec M y := by
  ext i
  simp [matVec, Matrix.mulVec_add]

private lemma matVec_map_smul {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matVec M (c • x) = c • matVec M x := by
  ext i
  simp [matVec, Matrix.mulVec_smul]

private lemma matVec_sum {ι : Type*} {m n : ℕ} (s : Finset ι)
    (M : Matrix (Fin m) (Fin n) ℝ) (f : ι → EuclideanSpace ℝ (Fin n)) :
    matVec M (∑ j ∈ s, f j) = ∑ j ∈ s, matVec M (f j) := by
  classical
  induction s using Finset.induction with
  | empty =>
    ext i
    simp [matVec]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, matVec_map_add, ih]

private lemma inner_matVec_left {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (matVec M x) y = inner ℝ x (matVec M.transpose y) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matVec,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma opNorm_transpose {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hM : ∀ x : EuclideanSpace ℝ (Fin n), ‖matVec M x‖ ≤ C * ‖x‖) :
    ∀ y : EuclideanSpace ℝ (Fin m), ‖matVec M.transpose y‖ ≤ C * ‖y‖ := by
  intro y
  set w := matVec M.transpose y
  by_cases hw : ‖w‖ = 0
  · rw [hw]
    exact mul_nonneg hC (norm_nonneg y)
  · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    have h1 : ‖w‖ ^ 2 = inner ℝ y (matVec M w) := by
      rw [← real_inner_self_eq_norm_sq, show w = matVec M.transpose y from rfl,
        inner_matVec_left, Matrix.transpose_transpose]
    have h2 : inner ℝ y (matVec M w) ≤ ‖y‖ * ‖matVec M w‖ := real_inner_le_norm y (matVec M w)
    have h3 : ‖matVec M w‖ ≤ C * ‖w‖ := hM w
    have h4 : ‖w‖ ^ 2 ≤ C * ‖y‖ * ‖w‖ := by nlinarith [norm_nonneg y]
    nlinarith

private lemma norm_matVec_of_ortho {n m : ℕ} {Q : Matrix (Fin n) (Fin m) ℝ}
    (hQ : Q.transpose * Q = 1) (u : EuclideanSpace ℝ (Fin m)) :
    ‖matVec Q u‖ = ‖u‖ := by
  have hsq : ‖matVec Q u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_matVec_left, ← matVec_mul, hQ, matVec_one]
  nlinarith [norm_nonneg (matVec Q u), norm_nonneg u]

private lemma inner_proj_compl {n m : ℕ} {Q : Matrix (Fin n) (Fin m) ℝ}
    (hQ : Q.transpose * Q = 1) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (matVec (Q * Q.transpose) x) (matVec (1 - Q * Q.transpose) x) = 0 := by
  rw [inner_matVec_left, ← matVec_mul]
  have h0 : (Q * Q.transpose).transpose * (1 - Q * Q.transpose) = 0 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, Matrix.mul_assoc Q Q.transpose Q, hQ, Matrix.mul_one, sub_self]
  rw [h0, matVec_zero, inner_zero_right]

private lemma pythag_proj {n m : ℕ} {Q : Matrix (Fin n) (Fin m) ℝ}
    (hQ : Q.transpose * Q = 1) (x : EuclideanSpace ℝ (Fin n)) :
    ‖matVec (Q * Q.transpose) x‖ ^ 2 + ‖matVec (1 - Q * Q.transpose) x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hsum : matVec (Q * Q.transpose) x + matVec (1 - Q * Q.transpose) x = x := by
    rw [← matVec_add, add_sub_cancel, matVec_one]
  have hsq := norm_add_sq_real (matVec (Q * Q.transpose) x) (matVec (1 - Q * Q.transpose) x)
  rw [hsum, inner_proj_compl hQ x] at hsq
  linarith

private lemma norm_compl_proj_le {n m : ℕ} {Q : Matrix (Fin n) (Fin m) ℝ}
    (hQ : Q.transpose * Q = 1) (x : EuclideanSpace ℝ (Fin n)) :
    ‖matVec (1 - Q * Q.transpose) x‖ ≤ ‖x‖ := by
  have hp := pythag_proj hQ x
  nlinarith [norm_nonneg (matVec (1 - Q * Q.transpose) x), norm_nonneg x,
    sq_nonneg ‖matVec (Q * Q.transpose) x‖]

private lemma norm_proj_eq_transpose {n m : ℕ} {Q : Matrix (Fin n) (Fin m) ℝ}
    (hQ : Q.transpose * Q = 1) (x : EuclideanSpace ℝ (Fin n)) :
    ‖matVec (Q * Q.transpose) x‖ = ‖matVec Q.transpose x‖ := by
  rw [matVec_mul, norm_matVec_of_ortho hQ]

private lemma norm_sum_sq_of_orth {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (w : ι → EuclideanSpace ℝ (Fin n))
    (horth : ∀ i j, i ≠ j → inner ℝ (w i) (w j) = 0) :
    ‖∑ i : ι, w i‖ ^ 2 = ∑ i : ι, ‖w i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · exact real_inner_self_eq_norm_sq (w i)
  · intro j _ hji
    exact horth i j hji.symm
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma part1 (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ)
    (σ : ℝ) (v : Fin (k + 1) → EuclideanSpace ℝ (Fin n))
    (hσ : 0 ≤ σ) (_hZ : Z.transpose * Z = 1) (hv : Orthonormal ℝ v)
    (horth : ∀ i j : Fin (k + 1), i ≠ j → inner ℝ (matVec A (v i)) (matVec A (v j)) = 0)
    (hnorm : ∀ j : Fin (k + 1), σ ≤ ‖matVec A (v j)‖) :
    ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧ σ ≤ ‖matVec (A - Z * Z.transpose * A) x‖ := by
  let L : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun c => WithLp.ofLp (matVec (Z.transpose * A) (∑ j : Fin (k + 1), c j • v j))
      map_add' := fun c d => by
        ext i
        have hsum : ∑ j : Fin (k + 1), (c + d) j • v j =
            (∑ j : Fin (k + 1), c j • v j) + ∑ j : Fin (k + 1), d j • v j := by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        rw [hsum, matVec_map_add]
        rfl
      map_smul' := fun r c => by
        ext i
        have hsum : ∑ j : Fin (k + 1), (r • c) j • v j =
            r • ∑ j : Fin (k + 1), c j • v j := by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
        rw [hsum, matVec_map_smul]
        rfl }
  have hnot : ¬ ∀ c, L c = 0 → c = 0 := by
    intro hzero
    have hinj : Function.Injective L := by
      intro c₁ c₂ heq
      have hsub : L (c₁ - c₂) = 0 := by rw [map_sub, heq, sub_self]
      exact sub_eq_zero.mp (hzero (c₁ - c₂) hsub)
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
    omega
  rcases Classical.not_forall.mp hnot with ⟨c, hc⟩
  rcases Classical.not_imp.mp hc with ⟨hLc, hc0⟩
  set y : EuclideanSpace ℝ (Fin n) := ∑ j : Fin (k + 1), c j • v j
  have hy_sq : ‖y‖ ^ 2 = ∑ j : Fin (k + 1), (c j) ^ 2 := by
    rw [norm_sum_sq_of_orth]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_smul, Real.norm_eq_abs, hv.1 j, mul_one, sq_abs]
    · intro i j hij
      rw [inner_smul_left, inner_smul_right, hv.2 hij, mul_zero, mul_zero]
  have hy_sq_pos : 0 < ‖y‖ ^ 2 := by
    rw [hy_sq]
    have hex : ∃ j : Fin (k + 1), c j ≠ 0 :=
      Classical.not_forall.mp (fun hall => hc0 (funext hall))
    rcases hex with ⟨j0, hj0⟩
    have hpos : 0 < (c j0) ^ 2 := sq_pos_of_ne_zero hj0
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ => sq_nonneg (c j)) (Finset.mem_univ j0))
  have hy_pos : 0 < ‖y‖ := by nlinarith [norm_nonneg y]
  have hZTAy : matVec (Z.transpose * A) y = 0 := by
    ext i
    exact congr_fun hLc i
  refine ⟨‖y‖⁻¹ • y, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos), inv_mul_cancel₀ (ne_of_gt hy_pos)]
  · have hZTAx : matVec (Z.transpose * A) (‖y‖⁻¹ • y) = 0 := by
      rw [matVec_map_smul, hZTAy, smul_zero]
    have hdiff : matVec (A - Z * Z.transpose * A) (‖y‖⁻¹ • y) = matVec A (‖y‖⁻¹ • y) := by
      rw [matVec_sub, Matrix.mul_assoc, matVec_mul, hZTAx,
        show matVec Z 0 = 0 from by ext i; simp [matVec], sub_zero]
    rw [hdiff]
    have hAx : matVec A (‖y‖⁻¹ • y) = ∑ j : Fin (k + 1), (‖y‖⁻¹ * c j) • matVec A (v j) := by
      rw [matVec_map_smul, matVec_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [matVec_map_smul, smul_smul]
    have hAx_sq : ‖matVec A (‖y‖⁻¹ • y)‖ ^ 2 =
        ∑ j : Fin (k + 1), (‖y‖⁻¹ * c j) ^ 2 * ‖matVec A (v j)‖ ^ 2 := by
      rw [hAx, norm_sum_sq_of_orth]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      · intro i j hij
        rw [inner_smul_left, inner_smul_right, horth i j hij, mul_zero, mul_zero]
    have hge : σ ^ 2 ≤ ‖matVec A (‖y‖⁻¹ • y)‖ ^ 2 := by
      rw [hAx_sq]
      calc σ ^ 2
          = σ ^ 2 * (‖y‖⁻¹ ^ 2 * ‖y‖ ^ 2) := by
              rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hy_pos), one_pow, mul_one]
        _ = σ ^ 2 * (‖y‖⁻¹ ^ 2 * ∑ j : Fin (k + 1), (c j) ^ 2) := by rw [hy_sq]
        _ = ∑ j : Fin (k + 1), (‖y‖⁻¹ * c j) ^ 2 * σ ^ 2 := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
        _ ≤ ∑ j : Fin (k + 1), (‖y‖⁻¹ * c j) ^ 2 * ‖matVec A (v j)‖ ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hsq : σ ^ 2 ≤ ‖matVec A (v j)‖ ^ 2 := by nlinarith [hnorm j]
              exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    nlinarith [norm_nonneg (matVec A (‖y‖⁻¹ • y))]

private lemma part2 (n k : ℕ) (hk : k < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → EuclideanSpace ℝ (Fin n)) (s : Fin n → ℝ)
    (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (hs0 : ∀ j : Fin n, 0 ≤ s j) (hsanti : ∀ i j : Fin n, i ≤ j → s j ≤ s i)
    (hAv : ∀ j : Fin n, matVec A (v j) = s j • u j) :
    ∃ Z : Matrix (Fin n) (Fin k) ℝ,
      Z.transpose * Z = 1 ∧
      ∀ x : EuclideanSpace ℝ (Fin n), ‖matVec (A - Z * Z.transpose * A) x‖ ≤ s ⟨k, hk⟩ * ‖x‖ := by
  let Z : Matrix (Fin n) (Fin k) ℝ :=
    Matrix.of fun r j => WithLp.ofLp (u ⟨j.1, lt_trans j.2 hk⟩) r
  have hZ : Z.transpose * Z = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ∑ r : Fin n, Z.transpose i r * Z r j =
        inner ℝ (u ⟨i.1, lt_trans i.2 hk⟩) (u ⟨j.1, lt_trans j.2 hk⟩) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.transpose_apply,
        Matrix.of_apply, Z]
      refine Finset.sum_congr rfl fun r _ => mul_comm _ _
    rw [hinner]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, real_inner_self_eq_norm_sq, hu.1, one_pow]
    · have hne : (⟨i.1, lt_trans i.2 hk⟩ : Fin n) ≠ ⟨j.1, lt_trans j.2 hk⟩ := by
        intro h
        exact hij (Fin.ext (Fin.mk.inj h))
      simp only [hij, ↓reduceIte, hu.2 hne]
  refine ⟨Z, hZ, fun x => ?_⟩
  let c : Fin n → ℝ := fun j => inner ℝ (v j) x
  have hcx : ∑ j : Fin n, c j • v j = x := by
    set w : EuclideanSpace ℝ (Fin n) := x - ∑ j : Fin n, c j • v j
    have hw_orth : ∀ j : Fin n, inner ℝ (v j) w = 0 := by
      intro j
      simp only [w, inner_sub_right, inner_sum, inner_smul_right]
      rw [Finset.sum_eq_single j]
      · simp only [c, real_inner_self_eq_norm_sq, hv.1 j, one_pow, mul_one, sub_self]
      · intro i _ hij
        rw [hv.2 hij.symm, mul_zero]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have hw0 : w = 0 := by
      by_contra hne
      let M : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
        { toFun := fun a => WithLp.ofLp (a ⟨n, Nat.lt_succ_self n⟩ • w +
            ∑ j : Fin n, a ⟨j.1, Nat.lt_succ_of_lt j.2⟩ • v j)
          map_add' := fun a b => by
            ext i
            have hsum : (a + b) ⟨n, Nat.lt_succ_self n⟩ • w +
                ∑ j : Fin n, (a + b) ⟨j.1, Nat.lt_succ_of_lt j.2⟩ • v j =
                (a ⟨n, Nat.lt_succ_self n⟩ • w + ∑ j : Fin n, a ⟨j.1, Nat.lt_succ_of_lt j.2⟩ • v j) +
                (b ⟨n, Nat.lt_succ_self n⟩ • w + ∑ j : Fin n, b ⟨j.1, Nat.lt_succ_of_lt j.2⟩ • v j) := by
              simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
              abel
            rw [hsum]
            rfl
          map_smul' := fun r a => by
            ext i
            have hsum : (r • a) ⟨n, Nat.lt_succ_self n⟩ • w +
                ∑ j : Fin n, (r • a) ⟨j.1, Nat.lt_succ_of_lt j.2⟩ • v j =
                r • (a ⟨n, Nat.lt_succ_self n⟩ • w +
                  ∑ j : Fin n, a ⟨j.1, Nat.lt_succ_of_lt j.2⟩ • v j) := by
              simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, Finset.smul_sum]
            rw [hsum]
            rfl }
      have hnot : ¬ ∀ a, M a = 0 → a = 0 := by
        intro hzero
        have hinj : Function.Injective M := by
          intro a₁ a₂ heq
          have hsub : M (a₁ - a₂) = 0 := by rw [map_sub, heq, sub_self]
          exact sub_eq_zero.mp (hzero (a₁ - a₂) hsub)
        have hle := LinearMap.finrank_le_finrank_of_injective hinj
        rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
        omega
      rcases Classical.not_forall.mp hnot with ⟨a, ha⟩
      rcases Classical.not_imp.mp ha with ⟨hMa, ha0⟩
      have hvec : a ⟨n, Nat.lt_succ_self n⟩ • w +
          ∑ j : Fin n, a ⟨j.1, Nat.lt_succ_of_lt j.2⟩ • v j = 0 := by
        ext i
        exact congr_fun hMa i
      have hinner_wv : inner ℝ (a ⟨n, Nat.lt_succ_self n⟩ • w)
          (∑ j : Fin n, a ⟨j.1, Nat.lt_succ_of_lt j.2⟩ • v j) = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [inner_smul_left, inner_smul_right, real_inner_comm, hw_orth j, mul_zero, mul_zero]
      have hsq : ‖a ⟨n, Nat.lt_succ_self n⟩ • w‖ ^ 2 +
          ‖∑ j : Fin n, a ⟨j.1, Nat.lt_succ_of_lt j.2⟩ • v j‖ ^ 2 = 0 := by
        have h := norm_add_sq_real (a ⟨n, Nat.lt_succ_self n⟩ • w)
          (∑ j : Fin n, a ⟨j.1, Nat.lt_succ_of_lt j.2⟩ • v j)
        rw [hvec, norm_zero, hinner_wv] at h
        linarith
      have hsum_sq : ‖∑ j : Fin n, a ⟨j.1, Nat.lt_succ_of_lt j.2⟩ • v j‖ ^ 2 =
          ∑ j : Fin n, (a ⟨j.1, Nat.lt_succ_of_lt j.2⟩) ^ 2 := by
        rw [norm_sum_sq_of_orth]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_smul, Real.norm_eq_abs, hv.1 j, mul_one, sq_abs]
        · intro i j hij
          rw [inner_smul_left, inner_smul_right, hv.2 hij, mul_zero, mul_zero]
      have hw_sq : ‖a ⟨n, Nat.lt_succ_self n⟩ • w‖ ^ 2 =
          (a ⟨n, Nat.lt_succ_self n⟩) ^ 2 * ‖w‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hw_sq, hsum_sq] at hsq
      have hwnorm_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      have ha_last : a ⟨n, Nat.lt_succ_self n⟩ = 0 := by
        have hsum_nonneg : 0 ≤ ∑ j : Fin n, (a ⟨j.1, Nat.lt_succ_of_lt j.2⟩) ^ 2 :=
          Finset.sum_nonneg fun j _ => sq_nonneg _
        have hterm0 : (a ⟨n, Nat.lt_succ_self n⟩) ^ 2 * ‖w‖ ^ 2 = 0 := by
          nlinarith [sq_nonneg (a ⟨n, Nat.lt_succ_self n⟩)]
        rcases mul_eq_zero.mp hterm0 with h1 | h2
        · exact sq_eq_zero_iff.mp h1
        · linarith
      have ha_init : ∀ j : Fin n, a ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = 0 := by
        intro j
        have hsum0 : ∑ i : Fin n, (a ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ^ 2 = 0 := by
          rw [ha_last, zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_add] at hsq
          exact hsq
        have hle := Finset.single_le_sum (fun i _ => sq_nonneg (a ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
          (Finset.mem_univ j)
        have hsq0 : (a ⟨j.1, Nat.lt_succ_of_lt j.2⟩) ^ 2 = 0 := le_antisymm (hle.trans_eq hsum0) (sq_nonneg _)
        exact sq_eq_zero_iff.mp hsq0
      apply ha0
      ext i
      by_cases hi : i.1 < n
      · exact ha_init ⟨i.1, hi⟩
      · have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by change i.1 = n; have := i.2; omega)
        rw [heq]
        exact ha_last
    exact (sub_eq_zero.mp hw0).symm
  have hx_sq : ‖x‖ ^ 2 = ∑ j : Fin n, (c j) ^ 2 := by
    rw [← hcx, norm_sum_sq_of_orth]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_smul, Real.norm_eq_abs, hv.1 j, mul_one, sq_abs]
    · intro i j hij
      rw [inner_smul_left, inner_smul_right, hv.2 hij, mul_zero, mul_zero]
  have hZZTu : ∀ j : Fin n, matVec (Z * Z.transpose) (u j) = if j.1 < k then u j else 0 := by
    intro j
    have hZTu : ∀ i : Fin k, WithLp.ofLp (matVec Z.transpose (u j)) i =
        if (⟨i.1, lt_trans i.2 hk⟩ : Fin n) = j then 1 else 0 := by
      intro i
      have hinner : WithLp.ofLp (matVec Z.transpose (u j)) i =
          inner ℝ (u ⟨i.1, lt_trans i.2 hk⟩) (u j) := by
        simp only [matVec, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
          PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Z]
        refine Finset.sum_congr rfl fun r _ => mul_comm _ _
      rw [hinner]
      by_cases hij : (⟨i.1, lt_trans i.2 hk⟩ : Fin n) = j
      · rw [hij, if_pos rfl, real_inner_self_eq_norm_sq, hu.1 j, one_pow]
      · rw [if_neg hij, hu.2 hij]
    rw [matVec_mul]
    set y := matVec Z.transpose (u j)
    ext r
    simp only [matVec, Matrix.mulVec, dotProduct, Matrix.of_apply, Z]
    simp_rw [hZTu]
    split_ifs with hjk
    · rw [Finset.sum_eq_single (⟨j.1, hjk⟩ : Fin k)]
      · simp
      · intro i _ hi
        have hne : (⟨i.1, lt_trans i.2 hk⟩ : Fin n) ≠ j :=
          fun h => hi (Fin.ext (show i.1 = j.1 from congr_arg Fin.val h))
        rw [if_neg hne, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · rw [show (0 : EuclideanSpace ℝ (Fin n)).ofLp r = 0 from rfl]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : (⟨i.1, lt_trans i.2 hk⟩ : Fin n) ≠ j := by
        intro h
        have hlt : j.1 < k := by
          rw [← show i.1 = j.1 from congr_arg Fin.val h]
          exact i.2
        exact hjk hlt
      rw [if_neg hne, mul_zero]
  have hAx : matVec A x = ∑ j : Fin n, (c j * s j) • u j := by
    rw [← hcx, matVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [matVec_map_smul, hAv j, smul_smul]
  have hdiff : matVec (A - Z * Z.transpose * A) x =
      ∑ j : Fin n, (if j.1 < k then (0 : ℝ) else c j * s j) • u j := by
    rw [matVec_sub, matVec_mul, hAx, matVec_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [matVec_map_smul, hZZTu j]
    split_ifs
    · simp
    · simp
  have hdiff_sq : ‖matVec (A - Z * Z.transpose * A) x‖ ^ 2 =
      ∑ j : Fin n, (if j.1 < k then (0 : ℝ) else c j * s j) ^ 2 := by
    rw [hdiff, norm_sum_sq_of_orth]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_smul, Real.norm_eq_abs, hu.1 j, mul_one, sq_abs]
    · intro i j hij
      rw [inner_smul_left, inner_smul_right, hu.2 hij, mul_zero, mul_zero]
  have hle_sq : ‖matVec (A - Z * Z.transpose * A) x‖ ^ 2 ≤ (s ⟨k, hk⟩ * ‖x‖) ^ 2 := by
    rw [hdiff_sq, mul_pow, hx_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hjk
    · rw [zero_pow (by norm_num : 2 ≠ 0)]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    · have hkj : (⟨k, hk⟩ : Fin n) ≤ j := Nat.le_of_not_lt hjk
      have hsle : s j ≤ s ⟨k, hk⟩ := hsanti ⟨k, hk⟩ j hkj
      have hssq : (s j) ^ 2 ≤ (s ⟨k, hk⟩) ^ 2 := by nlinarith [hs0 j]
      calc (c j * s j) ^ 2
          = (s j) ^ 2 * (c j) ^ 2 := by ring
        _ ≤ (s ⟨k, hk⟩) ^ 2 * (c j) ^ 2 := mul_le_mul_of_nonneg_right hssq (sq_nonneg _)
  nlinarith [norm_nonneg (matVec (A - Z * Z.transpose * A) x), mul_nonneg (hs0 ⟨k, hk⟩) (norm_nonneg x)]

private lemma part3 (n k ℓ k' : ℕ) (A A_k A_tail : Matrix (Fin n) (Fin n) ℝ)
    (V₁ : Matrix (Fin n) (Fin k) ℝ) (Ω : Matrix (Fin n) (Fin ℓ) ℝ)
    (W : Matrix (Fin ℓ) (Fin k) ℝ) (Z : Matrix (Fin n) (Fin k') ℝ)
    (σ γ ε : ℝ)
    (hσ : 0 ≤ σ) (hγ : 0 ≤ γ) (hε : 0 < ε)
    (hA : A = A_k + A_tail)
    (hV₁ : V₁.transpose * V₁ = 1)
    (hAk : A_k * (V₁ * V₁.transpose) = A_k)
    (hAtailV : A_tail * V₁ = 0)
    (hAtail : ∀ x : EuclideanSpace ℝ (Fin n), ‖matVec A_tail x‖ ≤ σ * ‖x‖)
    (hW : (V₁.transpose * Ω) * W = 1)
    (hDist : ∀ u : EuclideanSpace ℝ (Fin k), ‖matVec (A_tail * Ω * W) u‖ ≤ γ * σ * ‖u‖)
    (hZ : Z.transpose * Z = 1)
    (hPAΩ : (1 - Z * Z.transpose) * (A * Ω) = 0) :
    (∀ x : EuclideanSpace ℝ (Fin n),
      ‖matVec (A - Z * Z.transpose * A) x‖ ≤ Real.sqrt (1 + γ ^ 2) * σ * ‖x‖) ∧
    (γ ^ 2 ≤ 2 * ε + ε ^ 2 →
      ∀ x : EuclideanSpace ℝ (Fin n),
        ‖matVec (A - Z * Z.transpose * A) x‖ ≤ (1 + ε) * σ * ‖x‖) := by
  set P : Matrix (Fin n) (Fin n) ℝ := 1 - Z * Z.transpose
  have hPt : P.transpose = P := by
    simp only [P, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hPA : P * A = A - Z * Z.transpose * A := by
    simp only [P, sub_mul, one_mul]
  have hPnorm : ∀ y : EuclideanSpace ℝ (Fin n), ‖matVec P y‖ ≤ ‖y‖ :=
    norm_compl_proj_le hZ
  have h1 : P * A * V₁ = -(P * (A_tail * Ω * W)) := by
    have hAV1 : A * V₁ = A_k * V₁ := by
      rw [hA, Matrix.add_mul, hAtailV, add_zero]
    have hAkV1 : A_k * V₁ = A_k * Ω * W := by
      calc A_k * V₁
          = A_k * V₁ * 1 := (Matrix.mul_one (A_k * V₁)).symm
        _ = A_k * V₁ * ((V₁.transpose * Ω) * W) := by rw [hW]
        _ = (A_k * (V₁ * V₁.transpose)) * Ω * W := by simp only [Matrix.mul_assoc]
        _ = A_k * Ω * W := by rw [hAk]
    have hAk_sub : A_k = A - A_tail := eq_sub_of_add_eq hA.symm
    calc P * A * V₁
        = P * (A * V₁) := Matrix.mul_assoc P A V₁
      _ = P * (A_k * V₁) := by rw [hAV1]
      _ = P * (A_k * Ω * W) := by rw [hAkV1]
      _ = P * ((A - A_tail) * Ω * W) := by rw [hAk_sub]
      _ = (P * (A * Ω)) * W - P * (A_tail * Ω * W) := by
            rw [Matrix.sub_mul A A_tail Ω, Matrix.sub_mul (A * Ω) (A_tail * Ω) W,
              Matrix.mul_sub P (A * Ω * W) (A_tail * Ω * W), ← Matrix.mul_assoc P (A * Ω) W]
      _ = (0 : Matrix (Fin n) (Fin ℓ) ℝ) * W - P * (A_tail * Ω * W) := by rw [hPAΩ]
      _ = -(P * (A_tail * Ω * W)) := by rw [Matrix.zero_mul, zero_sub]
  set Qperp : Matrix (Fin n) (Fin n) ℝ := 1 - V₁ * V₁.transpose
  have hQperpt : Qperp.transpose = Qperp := by
    simp only [Qperp, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have h2 : P * A * Qperp = P * A_tail * Qperp := by
    have hAQ : A * Qperp = A_tail * Qperp := by
      rw [hA, add_mul, show A_k * Qperp = 0 from by
        simp only [Qperp, mul_sub, mul_one, hAk, sub_self], zero_add]
    rw [Matrix.mul_assoc, hAQ, ← Matrix.mul_assoc]
  have hAtailT : ∀ y : EuclideanSpace ℝ (Fin n), ‖matVec A_tail.transpose y‖ ≤ σ * ‖y‖ :=
    opNorm_transpose hσ hAtail
  have hDistT : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖matVec (A_tail * Ω * W).transpose y‖ ≤ γ * σ * ‖y‖ :=
    opNorm_transpose (mul_nonneg hγ hσ) hDist
  have hPAT : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖matVec (P * A).transpose y‖ ≤ Real.sqrt (1 + γ ^ 2) * σ * ‖y‖ := by
    intro y
    set w := matVec (P * A).transpose y
    have hpyth := pythag_proj hV₁ w
    have hterm1 : ‖matVec (V₁ * V₁.transpose) w‖ ≤ γ * σ * ‖y‖ := by
      rw [norm_proj_eq_transpose hV₁]
      have heq : matVec V₁.transpose w = -matVec (A_tail * Ω * W).transpose (matVec P y) := by
        calc matVec V₁.transpose w
            = matVec (V₁.transpose * (P * A).transpose) y := (matVec_mul _ _ y).symm
          _ = matVec (P * A * V₁).transpose y := by rw [← Matrix.transpose_mul]
          _ = matVec (-(P * (A_tail * Ω * W))).transpose y := by rw [h1]
          _ = -matVec ((A_tail * Ω * W).transpose * P.transpose) y := by
                rw [Matrix.transpose_neg, matVec_neg, Matrix.transpose_mul]
          _ = -matVec (A_tail * Ω * W).transpose (matVec P y) := by rw [hPt, matVec_mul]
      rw [heq, norm_neg]
      calc ‖matVec (A_tail * Ω * W).transpose (matVec P y)‖
          ≤ γ * σ * ‖matVec P y‖ := hDistT (matVec P y)
        _ ≤ γ * σ * ‖y‖ := mul_le_mul_of_nonneg_left (hPnorm y) (mul_nonneg hγ hσ)
    have hterm2 : ‖matVec Qperp w‖ ≤ σ * ‖y‖ := by
      have heq : matVec Qperp w = matVec Qperp (matVec A_tail.transpose (matVec P y)) := by
        calc matVec Qperp w
            = matVec (Qperp.transpose * (P * A).transpose) y := by
                rw [hQperpt, ← matVec_mul]
          _ = matVec (P * A * Qperp).transpose y := by rw [← Matrix.transpose_mul]
          _ = matVec (P * A_tail * Qperp).transpose y := by rw [h2]
          _ = matVec (Qperp.transpose * (A_tail.transpose * P.transpose)) y := by
                rw [Matrix.transpose_mul, Matrix.transpose_mul]
          _ = matVec Qperp (matVec A_tail.transpose (matVec P y)) := by
                rw [hQperpt, hPt, matVec_mul, matVec_mul]
      rw [heq]
      calc ‖matVec Qperp (matVec A_tail.transpose (matVec P y))‖
          ≤ ‖matVec A_tail.transpose (matVec P y)‖ := norm_compl_proj_le hV₁ _
        _ ≤ σ * ‖matVec P y‖ := hAtailT (matVec P y)
        _ ≤ σ * ‖y‖ := mul_le_mul_of_nonneg_left (hPnorm y) hσ
    have hsq_le : ‖w‖ ^ 2 ≤ (Real.sqrt (1 + γ ^ 2) * σ * ‖y‖) ^ 2 := by
      have h1sq : ‖matVec (V₁ * V₁.transpose) w‖ ^ 2 ≤ (γ * σ * ‖y‖) ^ 2 := by
        nlinarith [norm_nonneg (matVec (V₁ * V₁.transpose) w), norm_nonneg y]
      have h2sq : ‖matVec Qperp w‖ ^ 2 ≤ (σ * ‖y‖) ^ 2 := by
        nlinarith [norm_nonneg (matVec Qperp w), norm_nonneg y]
      have hsqrt : (Real.sqrt (1 + γ ^ 2)) ^ 2 = 1 + γ ^ 2 :=
        Real.sq_sqrt (by positivity)
      calc ‖w‖ ^ 2
          = ‖matVec (V₁ * V₁.transpose) w‖ ^ 2 + ‖matVec Qperp w‖ ^ 2 := hpyth.symm
        _ ≤ (γ * σ * ‖y‖) ^ 2 + (σ * ‖y‖) ^ 2 := add_le_add h1sq h2sq
        _ = (1 + γ ^ 2) * (σ * ‖y‖) ^ 2 := by ring
        _ = (Real.sqrt (1 + γ ^ 2)) ^ 2 * (σ * ‖y‖) ^ 2 := by rw [hsqrt]
        _ = (Real.sqrt (1 + γ ^ 2) * σ * ‖y‖) ^ 2 := by ring
    have hrhs : 0 ≤ Real.sqrt (1 + γ ^ 2) * σ * ‖y‖ := by
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hσ) (norm_nonneg y)
    nlinarith [norm_nonneg w]
  have hmain : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖matVec (A - Z * Z.transpose * A) x‖ ≤ Real.sqrt (1 + γ ^ 2) * σ * ‖x‖ := by
    have h := opNorm_transpose (mul_nonneg (Real.sqrt_nonneg _) hσ) hPAT
    intro x
    have hx := h x
    rw [Matrix.transpose_transpose, hPA] at hx
    exact hx
  refine ⟨hmain, fun hγε x => ?_⟩
  have hsqrt_le : Real.sqrt (1 + γ ^ 2) ≤ 1 + ε := by
    calc Real.sqrt (1 + γ ^ 2)
        ≤ Real.sqrt ((1 + ε) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 + ε := Real.sqrt_sq (by linarith)
  calc ‖matVec (A - Z * Z.transpose * A) x‖
      ≤ Real.sqrt (1 + γ ^ 2) * σ * ‖x‖ := hmain x
    _ ≤ (1 + ε) * σ * ‖x‖ := by
          have h1 : Real.sqrt (1 + γ ^ 2) * σ ≤ (1 + ε) * σ :=
            mul_le_mul_of_nonneg_right hsqrt_le hσ
          exact mul_le_mul_of_nonneg_right h1 (norm_nonneg x)

end SpectralLRAProof

theorem OMA.solution : type_of% @OMA.S_g_input_sparsity_spectral_lra.main :=
  ⟨SpectralLRAProof.part1, SpectralLRAProof.part2, SpectralLRAProof.part3⟩
