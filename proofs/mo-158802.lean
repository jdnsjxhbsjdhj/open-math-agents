import OMAStatements.S_mo_158802
import Mathlib

open OMA.S_mo_158802

private lemma logConn_diag_coeff {k : Type*} [CommRing k] {r : ℕ}
    (lam : Fin r → k) (v : Fin r → Polynomial k) (i : Fin r) (d : ℕ) :
    (logConn (Matrix.diagonal lam) v i).coeff d = ((d : k) + lam i) * (v i).coeff d := by
  unfold logConn
  rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · simp only [Matrix.diagonal_apply_eq, Polynomial.coeff_C_mul]
    cases d with
    | zero => simp
    | succ d =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      push_cast; ring
  · intro j _ hji
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

theorem OMA.solution : type_of% @OMA.S_mo_158802.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ r m A v
    funext i
    unfold logConn
    have hder : Polynomial.X * Polynomial.derivative (Polynomial.X ^ m * v i) =
        Polynomial.C (m : k) * (Polynomial.X ^ m * v i) +
        Polynomial.X ^ m * (Polynomial.X * Polynomial.derivative (v i)) := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow]
      cases m with
      | zero => simp
      | succ m =>
        rw [Polynomial.C_eq_natCast]
        have h1 : Polynomial.X * ((((m + 1 : ℕ) : Polynomial k) * Polynomial.X ^ m) * v i) =
            ((m + 1 : ℕ) : Polynomial k) * (Polynomial.X ^ (m + 1) * v i) := by
          rw [pow_succ]; ring
        have h2 : Polynomial.X * (Polynomial.X ^ (m + 1) * Polynomial.derivative (v i)) =
            Polynomial.X ^ (m + 1) * (Polynomial.X * Polynomial.derivative (v i)) := by ring
        rw [Nat.add_sub_cancel, mul_add, h1, h2]
    rw [hder]
    have hsum : ∑ j : Fin r, Polynomial.C ((A - (m : k) • (1 : Matrix (Fin r) (Fin r) k)) i j) *
          (Polynomial.X ^ m * v j) =
        Polynomial.X ^ m * (∑ j : Fin r, Polynomial.C (A i j) * v j) -
        Polynomial.C (m : k) * (Polynomial.X ^ m * v i) := by
      simp_rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        map_sub, sub_mul, Finset.sum_sub_distrib]
      have hs1 : ∑ j : Fin r, Polynomial.C (A i j) * (Polynomial.X ^ m * v j) =
          Polynomial.X ^ m * ∑ j : Fin r, Polynomial.C (A i j) * v j := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      have hs2 : ∑ j : Fin r, Polynomial.C ((m : k) * if i = j then 1 else 0) *
            (Polynomial.X ^ m * v j) = Polynomial.C (m : k) * (Polynomial.X ^ m * v i) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      rw [hs1, hs2]
    rw [hsum]; ring
  · intro k _ r g A v
    have hlin : logConn (g.val * A * g.inv) (fun i => ∑ j : Fin r, Polynomial.C (g.val i j) * v j) =
        fun i => ∑ j : Fin r, Polynomial.C (g.val i j) * logConn A v j := by
      funext i
      unfold logConn
      have hder : Polynomial.X * Polynomial.derivative (∑ j : Fin r, Polynomial.C (g.val i j) * v j) =
          ∑ j : Fin r, Polynomial.C (g.val i j) * (Polynomial.X * Polynomial.derivative (v j)) := by
        rw [map_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [Polynomial.derivative_C_mul]; ring
      have hmat : ∑ l : Fin r, Polynomial.C ((g.val * A * g.inv) i l) *
            (∑ j : Fin r, Polynomial.C (g.val l j) * v j) =
          ∑ j : Fin r, Polynomial.C (g.val i j) * (∑ l : Fin r, Polynomial.C (A j l) * v l) := by
        calc ∑ l : Fin r, Polynomial.C ((g.val * A * g.inv) i l) *
                (∑ j : Fin r, Polynomial.C (g.val l j) * v j)
            = ∑ l : Fin r, ∑ j : Fin r,
                Polynomial.C ((g.val * A * g.inv) i l * g.val l j) * v j := by
              apply Finset.sum_congr rfl; intro l _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
              rw [map_mul]; ring
          _ = ∑ j : Fin r, ∑ l : Fin r,
                Polynomial.C ((g.val * A * g.inv) i l * g.val l j) * v j := Finset.sum_comm
          _ = ∑ j : Fin r, Polynomial.C ((g.val * A * g.inv * g.val) i j) * v j := by
              apply Finset.sum_congr rfl; intro j _
              rw [← Finset.sum_mul, ← map_sum]; rfl
          _ = ∑ j : Fin r, Polynomial.C ((g.val * A) i j) * v j := by
              rw [mul_assoc (g.val * A), g.inv_val, mul_one]
          _ = ∑ j : Fin r, ∑ l : Fin r,
                Polynomial.C (g.val i l * A l j) * v j := by
              apply Finset.sum_congr rfl; intro j _
              simp only [Matrix.mul_apply, map_sum, Finset.sum_mul]
          _ = ∑ l : Fin r, ∑ j : Fin r,
                Polynomial.C (g.val i l) * (Polynomial.C (A l j) * v j) := by
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro l _
              apply Finset.sum_congr rfl; intro j _; rw [map_mul]; ring
          _ = ∑ j : Fin r, Polynomial.C (g.val i j) * (∑ l : Fin r, Polynomial.C (A j l) * v l) := by
              apply Finset.sum_congr rfl; intro j _; rw [← Finset.mul_sum]
      rw [hder, hmat, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    have htr : (g.val * A * g.inv).trace = A.trace := by
      rw [Matrix.trace_mul_comm (g.val * A) g.inv, ← mul_assoc, g.inv_val, one_mul]
    have hdet : (g.val * A * g.inv).det = A.det := by
      rw [Matrix.det_mul, Matrix.det_mul, mul_comm (g.val.det * A.det), ← mul_assoc,
        ← Matrix.det_mul, g.inv_val, Matrix.det_one, one_mul]
    exact ⟨hlin, htr, hdet⟩
  · intro k _ r A v
    have hev : ∀ i : Fin r, (logConn A v i).eval 0 = (A.mulVec (fun j => (v j).eval 0)) i := by
      intro i
      unfold logConn
      simp [Polynomial.eval_finsetSum, Matrix.mulVec, dotProduct]
    refine ⟨hev, ?_⟩
    constructor
    · intro hdvd; funext i
      rw [← hev i, ← Polynomial.coeff_zero_eq_eval_zero]
      obtain ⟨q, hq⟩ := hdvd i
      rw [hq]; simp
    · intro h0 i
      have hev0 : (logConn A v i).eval 0 = 0 := by rw [hev i, h0]; rfl
      have hroot : Polynomial.IsRoot (logConn A v i) 0 := hev0
      simpa using Polynomial.dvd_iff_isRoot.mpr hroot
  · intro k _ r lam hne
    refine ⟨?_, ?_⟩
    · intro u v huv
      funext i; ext d
      have h := congrArg (fun p : Polynomial k => p.coeff d) (congrFun huv i)
      rw [logConn_diag_coeff, logConn_diag_coeff] at h
      exact mul_left_cancel₀ (hne i d) h
    · intro w
      refine ⟨fun i => ∑ d ∈ (w i).support,
        Polynomial.C ((w i).coeff d / ((d : k) + lam i)) * Polynomial.X ^ d, ?_⟩
      funext i; ext d
      rw [logConn_diag_coeff, Polynomial.finsetSum_coeff]
      by_cases hmem : d ∈ (w i).support
      · rw [Finset.sum_eq_single d]
        · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
          exact mul_div_cancel₀ ((w i).coeff d) (hne i d)
        · intro e _ hed
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hed.symm]
        · intro hnot; exact absurd hmem hnot
      · rw [Finset.sum_eq_zero]
        · rw [mul_zero]; exact (Polynomial.notMem_support_iff.mp hmem).symm
        · intro e he
          have hed : e ≠ d := fun h => hmem (h ▸ he)
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hed.symm]
