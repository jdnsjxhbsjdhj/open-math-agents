import OMAStatements.S_mo_458188
import Mathlib

open OMA.S_mo_458188

theorem OMA.solution : type_of% @OMA.S_mo_458188.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Integrability iff pairwise commuting
    intro R E _ _ _ k φ
    constructor
    · intro h i j
      exact sub_eq_zero.mp (h i j)
    · intro h i j
      exact sub_eq_zero.mpr (h i j)
  · -- (2) Automatic integrability on a curve (k = 1)
    intro R E _ _ _ φ i j
    have hij : i = j := Subsingleton.elim i j
    rw [hij, sub_self]
  · -- (3) Higgs morphism category laws and ker/range invariance
    intro R E₁ E₂ E₃ _ _ _ _ _ _ _ k φ₁ φ₂ φ₃ f g
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro hf hg i
      ext x
      change g (f (φ₁ i x)) = φ₃ i (g (f x))
      have h1 : f (φ₁ i x) = φ₂ i (f x) := DFunLike.congr_fun (hf i) x
      have h2 : g (φ₂ i (f x)) = φ₃ i (g (f x)) := DFunLike.congr_fun (hg i) (f x)
      rw [h1, h2]
    · intro hf
      refine ⟨?_, ?_⟩
      · intro i x hx
        rw [LinearMap.mem_ker] at hx ⊢
        have := DFunLike.congr_fun (hf i) x
        change f (φ₁ i x) = φ₂ i (f x) at this
        rw [this, hx, map_zero]
      · rintro i _ ⟨x, rfl⟩
        have := DFunLike.congr_fun (hf i) x
        change f (φ₁ i x) = φ₂ i (f x) at this
        exact ⟨φ₁ i x, this⟩
  · -- (4) Gauge invariance of characteristic polynomial
    intro R _ n g φ
    calc ((g : Matrix (Fin n) (Fin n) R) * φ *
          ((g⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R)).charpoly
        = (((g⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) *
          ((g : Matrix (Fin n) (Fin n) R) * φ)).charpoly := Matrix.charpoly_mul_comm _ _
      _ = ((((g⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) *
          (g : Matrix (Fin n) (Fin n) R)) * φ).charpoly := by rw [Matrix.mul_assoc]
      _ = (1 * φ).charpoly := by
          have hg : ((g⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) *
              (g : Matrix (Fin n) (Fin n) R) = 1 := g.inv_mul
          rw [hg]
      _ = φ.charpoly := by rw [one_mul]
  · -- (5) Symmetric, nondegenerate, GL-invariant trace pairing
    intro K _ n A B g
    refine ⟨Matrix.trace_mul_comm A B, ?_, ?_⟩
    · intro h
      ext i j
      have h0 := h (Matrix.single j i (1 : K))
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply] at h0
      have hsum : (∑ x : Fin n, ∑ y : Fin n, A x y * if j = y ∧ i = x then (1 : K) else 0) = A i j := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro y _ hy; simp [Ne.symm hy]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro x _ hx
          refine Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rwa [hsum] at h0
    · calc ((g : Matrix (Fin n) (Fin n) K) * A *
            ((g⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) *
            ((g : Matrix (Fin n) (Fin n) K) * B *
            ((g⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K))).trace
          = ((g : Matrix (Fin n) (Fin n) K) * (A *
            (((g⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) *
            (g : Matrix (Fin n) (Fin n) K)) * B) *
            ((g⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K)).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((g : Matrix (Fin n) (Fin n) K) * (A * B) *
            ((g⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K)).trace := by
              have hg : ((g⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) *
                  (g : Matrix (Fin n) (Fin n) K) = 1 := g.inv_mul
              rw [hg, mul_one]
        _ = (((g⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) *
            ((g : Matrix (Fin n) (Fin n) K) * (A * B))).trace := Matrix.trace_mul_comm _ _
        _ = (A * B).trace := by
              rw [← Matrix.mul_assoc]
              have hg : ((g⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) *
                  (g : Matrix (Fin n) (Fin n) K) = 1 := g.inv_mul
              rw [hg, one_mul]
