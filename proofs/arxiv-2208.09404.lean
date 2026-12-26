import OMAStatements.S_arxiv_2208_09404

open OMA.S_arxiv_2208_09404 Matrix

namespace OMA.P_arxiv_2208_09404

abbrev Idx (n : ℕ) := Fin n ⊕ Fin n
abbrev Mat (n : ℕ) := Matrix (Idx n) (Idx n) ℝ

theorem j_blocks (n : ℕ) :
    stdJ n = fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 1 (-1) 0 := by
  ext (i | i) (j | j) <;> simp [stdJ, Matrix.one_apply, apply_ite]

theorem j_sq (n : ℕ) : stdJ n * stdJ n = -(1 : Mat n) := by
  rw [j_blocks, fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply, apply_ite]

theorem laws {n : ℕ} {c : ℝ} {M : Mat n} (hc : 0 < c)
    (h : IsConformalSymplectic c M) :
    M * stdJ n * M.transpose = c • stdJ n ∧ M.det ^ 2 = c ^ (2 * n) ∧
      ∃ N : Mat n, IsConformalSymplectic c⁻¹ N ∧ N * M = 1 ∧ M * N = 1 := by
  let J := stdJ n
  have hsq : J * J = -(1 : Mat n) := j_sq n
  change Mᵀ * J * M = c • J at h
  let N := c⁻¹ • -(J * (Mᵀ * J))
  have hNM : N * M = 1 := by
    simp [N, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ J M, h, hsq, smul_smul, inv_mul_cancel₀ hc.ne']
  have hMN : M * N = 1 := mul_eq_one_comm.mp hNM
  have hdual : M * J * Mᵀ = c • J := by
    have he := congrArg (fun X : Mat n => (c • X) * J) hMN
    simpa [N, smul_smul, mul_inv_cancel₀ hc.ne', ← Matrix.mul_assoc, Matrix.mul_assoc _ J J,
      hsq] using he
  have hJ : J.det ≠ 0 := by
    intro hz
    have he := congrArg Matrix.det hsq
    simp [det_mul, hz, det_neg] at he
  have hd := congrArg Matrix.det h
  simp only [det_mul, det_transpose, det_smul, Fintype.card_sum, Fintype.card_fin] at hd
  have hdet : M.det ^ 2 = c ^ (2 * n) := by
    apply mul_right_cancel₀ hJ
    rw [two_mul]
    linear_combination hd
  have hinv : IsConformalSymplectic c⁻¹ N := by
    have he := congrArg (fun X : Mat n => Nᵀ * X * N) h
    change Nᵀ * (Mᵀ * J * M) * N = Nᵀ * (c • J) * N at he
    rw [← Matrix.mul_assoc Nᵀ (Mᵀ * J) M, ← Matrix.mul_assoc Nᵀ Mᵀ J,
      ← Matrix.transpose_mul, hMN, transpose_one, Matrix.one_mul, Matrix.mul_assoc J M N,
      hMN, Matrix.mul_one, Matrix.mul_smul Nᵀ c J, Matrix.smul_mul] at he
    change Nᵀ * J * N = c⁻¹ • J
    calc
      Nᵀ * J * N = c⁻¹ • (c • (Nᵀ * J * N)) := by
        rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      _ = c⁻¹ • J := congrArg (fun X : Mat n => c⁻¹ • X) he.symm
  exact ⟨hdual, hdet, N, hinv, hNM, hMN⟩

theorem j_norm {n : ℕ} (v : Idx n → ℝ) : euclidNormSq ((stdJ n).mulVec v) = euclidNormSq v := by
  simp [j_blocks, fromBlocks_mulVec, euclidNormSq, Fintype.sum_sum_type, Matrix.neg_mulVec,
    add_comm]

theorem probe {n : ℕ} {hn : 0 < n} {r R : ℝ} {M : Mat n} {b : Idx n → ℝ}
    (h : ∀ x, inBall r x → inCylinder hn R (M.mulVec x + b)) (v : Idx n → ℝ)
    (i : Idx n) (hi : i = Sum.inl ⟨0, hn⟩ ∨ i = Sum.inr ⟨0, hn⟩) :
    (M.mulVec v i)^2 * r^2 ≤ R^2 * euclidNormSq v := by
  have hv : 0 ≤ euclidNormSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hz : euclidNormSq v = 0
  · have hvz : v = 0 := by
      ext j
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (v j)).mp hz j (Finset.mem_univ j)
      simpa using this
    rw [hz, mul_zero, hvz]
    simp
  let s := Real.sqrt (euclidNormSq v)
  have hs : s^2 = euclidNormSq v := Real.sq_sqrt hv
  have hs0 : s ≠ 0 := by intro h0; apply hz; rw [← hs, h0, zero_pow (by decide)]
  have hb (t : ℝ) (ht : t^2 = r^2) : inBall r ((t/s) • v) := by
    unfold inBall euclidNormSq
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    change (t/s)^2 * euclidNormSq v ≤ r^2
    rw [← hs, ← mul_pow, div_mul_cancel₀ _ hs0, ht]
  have bound (t : ℝ) (ht : t^2 = r^2) : (t/s * M.mulVec v i + b i)^2 ≤ R^2 := by
    have hc := h ((t/s) • v) (hb t ht)
    simp only [inCylinder, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc
    rcases hi with rfl | rfl
    · exact (le_add_of_nonneg_right (sq_nonneg _)).trans hc
    · exact (le_add_of_nonneg_left (sq_nonneg _)).trans hc
  have hp := bound r rfl
  have hm := bound (-r) (by ring)
  rw [neg_div, neg_mul] at hm
  have hh : (r/s * M.mulVec v i)^2 ≤ R^2 := by nlinarith only [hp, hm, sq_nonneg (b i)]
  calc
    _ = (r/s * M.mulVec v i)^2 * s^2 := by field_simp <;> ring
    _ ≤ _ := hs ▸ mul_le_mul_of_nonneg_right hh (sq_nonneg s)

theorem pair_le {n : ℕ} (i : Fin n) (x : Idx n → ℝ) :
    (x (Sum.inl i))^2 + (x (Sum.inr i))^2 ≤ euclidNormSq x := by
  simp only [euclidNormSq, Fintype.sum_sum_type]
  exact add_le_add
    (Finset.single_le_sum (fun j _ => sq_nonneg (x (Sum.inl j))) (Finset.mem_univ i))
    (Finset.single_le_sum (fun j _ => sq_nonneg (x (Sum.inr j))) (Finset.mem_univ i))

end OMA.P_arxiv_2208_09404

open OMA.P_arxiv_2208_09404

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_09404.main := by
  refine ⟨fun _ _ _ hc h => laws hc h, ?_, ?_, ?_⟩
  · intro n c₁ c₂ M₁ M₂ h₁ h₂
    unfold IsConformalSymplectic at *
    rw [transpose_mul]
    calc
      M₂ᵀ * M₁ᵀ * stdJ n * (M₁ * M₂) = M₂ᵀ * (M₁ᵀ * stdJ n * M₁) * M₂ := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [h₁, Matrix.mul_smul, Matrix.smul_mul, h₂, smul_smul]
  · intro n hn c r R hc hr hR
    let q : Idx n := Sum.inl ⟨0, hn⟩
    let p : Idx n := Sum.inr ⟨0, hn⟩
    constructor
    · rintro ⟨M, b, hM, h⟩
      have hd := (laws hc hM).1
      have he : M.mulVec ((stdJ n).mulVec (M p)) q = c := by
        have hh := congrArg (fun X : Mat n => X q p) hd
        rwa [mul_mul_apply, transpose_transpose, Matrix.smul_apply, smul_eq_mul,
          show stdJ n q p = 1 by simp [q, p, stdJ], mul_one] at hh
      have hp := probe h (M p) p (Or.inr rfl)
      have hpp : M.mulVec (M p) p = euclidNormSq (M p) := by
        simp [mulVec, dotProduct, euclidNormSq, pow_two]
      rw [hpp] at hp
      have hrow : euclidNormSq (M p) * r^2 ≤ R^2 := by
        have hn0 : 0 ≤ euclidNormSq (M p) := Finset.sum_nonneg fun _ _ => sq_nonneg _
        rcases hn0.eq_or_lt with h0 | h0
        · simp [← h0, sq_nonneg]
        · exact le_of_mul_le_mul_right (by nlinarith only [hp]) h0
      have hq := probe h ((stdJ n).mulVec (M p)) q (Or.inl rfl)
      rw [he, j_norm] at hq
      apply (sq_le_sq₀ (by positivity) (sq_nonneg R)).mp
      nlinarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg r),
        mul_le_mul_of_nonneg_left hrow (sq_nonneg R)]
    · intro h
      let s := Real.sqrt c
      have hs : s^2 = c := Real.sq_sqrt hc.le
      refine ⟨s • (1 : Mat n), 0, ?_, ?_⟩
      · simp [IsConformalSymplectic, transpose_smul, smul_smul, ← pow_two, hs]
      · intro x hx
        simp only [inCylinder, smul_mulVec, one_mulVec, add_zero, Pi.smul_apply, smul_eq_mul, mul_pow,
          ← mul_add, hs]
        exact (mul_le_mul_of_nonneg_left ((pair_le ⟨0, hn⟩ x).trans hx) hc.le).trans h
  · intro n hn r R hr hR
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by intro he; have := congrArg Fin.val he; simp [i, j] at this
    let s := R / r
    have hs : s ≠ 0 := div_ne_zero hR.ne' hr.ne'
    let f := Function.update (Function.update (fun _ : Fin n => (1 : ℝ)) i s) j s⁻¹
    have hf : ∏ k, f k = 1 := by
      rw [Finset.prod_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
      rw [Finset.prod_update_of_mem (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
      simp [hs]
    let A : Mat n := diagonal (Sum.elim f f)
    refine ⟨A, ?_, ?_⟩
    · simp [A, det_diagonal, Fintype.prod_sum_type, hf]
    · intro x hx
      have hi : f i = s := by simp [f, hij]
      change (A.mulVec x (Sum.inl i))^2 + (A.mulVec x (Sum.inr i))^2 ≤ R^2
      simp only [A, mulVec_diagonal, Sum.elim_inl, Sum.elim_inr, hi, mul_pow, ← mul_add]
      calc
        _ ≤ s^2 * r^2 :=
          mul_le_mul_of_nonneg_left ((pair_le i x).trans hx) (sq_nonneg s)
        _ = R^2 := by rw [← mul_pow, div_mul_cancel₀ _ hr.ne']
