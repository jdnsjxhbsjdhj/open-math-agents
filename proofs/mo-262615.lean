import OMAStatements.S_mo_262615

open OMA.S_mo_262615
open scoped BigOperators
open Matrix

private theorem oma_self {n : ℕ} (x : Fin n → ℂ) :
    dotProduct (star x) x = (↑(∑ k, Complex.normSq (x k)) : ℂ) := by
  simp only [dotProduct, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k _
  change star (x k) * x k = _
  exact (mul_comm _ _).trans (Complex.mul_conj _)

private theorem oma_pos {n : ℕ} (x : Fin n → ℂ) (hx : x ≠ 0) :
    0 < ∑ k, Complex.normSq (x k) := by
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  exact lt_of_lt_of_le (Complex.normSq_pos.mpr hk)
    (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (x j)) (Finset.mem_univ k))

private theorem oma_adj {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    dotProduct (star (B.mulVec x)) y = dotProduct (star x) (B.conjTranspose.mulVec y) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul,
    Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem oma_diag {n : ℕ} (l : Fin n → ℝ) (x : Fin n → ℂ) :
    (wildbergerPsi (Matrix.diagonal fun k => (l k : ℂ) * Complex.I) x).re =
      (∑ k, Complex.normSq (x k) * l k) / (∑ k, Complex.normSq (x k)) := by
  have hn : dotProduct (star x) ((Matrix.diagonal fun k => (l k : ℂ) * Complex.I).mulVec x) =
      (↑(∑ k, Complex.normSq (x k) * l k) : ℂ) * Complex.I := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Complex.ofReal_sum, Finset.sum_mul,
      Complex.ofReal_mul, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Complex.mul_conj (x k)]
    change (starRingEnd ℂ) (x k) * (_ * _ * _) = _
    ac_rfl
  rw [wildbergerPsi, hn, oma_self]
  have h (z : ℂ) : -Complex.I * (z * Complex.I) = z := by
    calc
      _ = -(z * (Complex.I * Complex.I)) := by ring
      _ = z := by rw [Complex.I_mul_I]; ring
  rw [h, ← Complex.ofReal_div, Complex.ofReal_re]

theorem OMA.solution : type_of% @OMA.S_mo_262615.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n A x ha hx
    let z := dotProduct (star x) (A.mulVec x)
    let s := ∑ k, Complex.normSq (x k)
    have hz : star z = -z := by
      change star (dotProduct (star x) (A.mulVec x)) = _
      rw [star_dotProduct, star_star, oma_adj, ha]
      rw [Matrix.neg_mulVec, dotProduct_neg]
    have hr : z.re = 0 := by
      have h := congrArg Complex.re hz
      simp at h
      linarith
    have he : -Complex.I * z = (z.im : ℂ) := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hr]
    change ((-Complex.I * z / dotProduct (star x) x).im = 0) ∧
      ((-Complex.I * z / dotProduct (star x) x).re = z.im / s)
    rw [he, oma_self]
    change ((↑z.im : ℂ) / (↑s : ℂ)).im = 0 ∧ ((↑z.im : ℂ) / (↑s : ℂ)).re = z.im / s
    rw [← Complex.ofReal_div]
    exact ⟨Complex.ofReal_im _, Complex.ofReal_re _⟩
  · intro n A x c hc
    have h (y : Fin n → ℂ) :
        dotProduct (star (c • x)) (c • y) = (star c * c) * dotProduct (star x) y := by
      simp only [dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      change star (c * x k) * (c * y k) = _
      rw [star_mul]
      ac_rfl
    rw [wildbergerPsi, wildbergerPsi, Matrix.mulVec_smul, h, h]
    have hn : star c * c ≠ 0 := mul_ne_zero (by simpa using hc) hc
    rw [← mul_left_comm (star c * c), mul_div_mul_left _ _ hn]
  · intro n A U x hu
    have hv : U.conjTranspose.mulVec (U.mulVec x) = x := by
      rw [Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]
    simp only [wildbergerPsi, ← Matrix.mulVec_mulVec, hv]
    rw [oma_adj, oma_adj, hv, Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]
  · intro n l x hx
    dsimp only
    let s := ∑ k, Complex.normSq (x k)
    have hs : 0 < s := oma_pos x hx
    have hp (k : Fin n) : 0 ≤ Complex.normSq (x k) / s :=
      div_nonneg (Complex.normSq_nonneg _) hs.le
    have ht : (∑ k, Complex.normSq (x k) / s) = 1 := by
      rw [← Finset.sum_div]
      exact div_self hs.ne'
    have hv : (wildbergerPsi (Matrix.diagonal fun k => (l k : ℂ) * Complex.I) x).re =
        ∑ k, Complex.normSq (x k) / s * l k := by
      rw [oma_diag, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      ring
    refine ⟨hp, ht, hv, ?_, ?_⟩
    · intro k
      rw [oma_diag]
      simp [Pi.single_apply, apply_ite]
    · intro lo hi hb
      rw [hv]
      constructor
      · calc
          lo = ∑ k, Complex.normSq (x k) / s * lo := by rw [← Finset.sum_mul, ht, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hb k).1 (hp k)
      · calc
          _ ≤ ∑ k, Complex.normSq (x k) / s * hi :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hb k).2 (hp k)
          _ = hi := by rw [← Finset.sum_mul, ht, one_mul]
