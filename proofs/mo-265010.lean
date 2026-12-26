import OMAStatements.S_mo_265010
import Mathlib

open OMA.S_mo_265010

theorem OMA.solution : type_of% @OMA.S_mo_265010.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) SU(2) Weyl dim & Casimir
    intro μ; dsimp only; exact ⟨by ring, by ring, by ring⟩
  · -- (2) SU(3) Weyl dimension formula
    intro a b
    have hdvd : 2 ∣ (a + 1) * (b + 1) * (a + b + 2) := by
      rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rcases Nat.even_or_odd b with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨(2 * k + 1) * (2 * m + 1) * (k + m + 1), by ring⟩
        · exact ⟨(2 * k + 1) * (m + 1) * (2 * k + 2 * m + 3), by ring⟩
      · exact ⟨(k + 1) * (b + 1) * (2 * k + b + 3), by ring⟩
    refine ⟨hdvd, ?_, ?_, by decide, by decide, by decide⟩
    · unfold a2Dim
      obtain ⟨k, hk⟩ := hdvd
      rw [hk, Nat.mul_div_cancel_left _ two_pos]
      have hq : ((2 * k : ℕ) : ℚ) = ((a : ℚ) + 1) * ((b : ℚ) + 1) * ((a : ℚ) + (b : ℚ) + 2) := by
        rw [← hk]; push_cast; ring
      push_cast at hq
      linarith
    · unfold a2Dim; congr 1; ring
  · -- (3) Positivity of Delta(rho)
    intro n
    unfold weylVandermonde
    refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
    split_ifs with hij
    · unfold rhoVec
      have : (i.val : ℚ) < (j.val : ℚ) := Nat.cast_lt.mpr hij
      linarith
    · norm_num
  · -- (4) Exact values for n = 2, 3, 4
    refine ⟨?_, ?_, ?_⟩
    · unfold weylVandermonde rhoVec
      simp [Fin.prod_univ_two]
    · unfold weylVandermonde rhoVec
      simp [Fin.prod_univ_three]; norm_num
    · unfold weylVandermonde rhoVec
      simp [Fin.prod_univ_four]; norm_num
  · -- (5) Antisymmetry under Equiv.swap p q
    intro R _ n lam p q hpq
    have hpair_prod : ∀ μ : Fin n → R,
        weylVandermonde n μ =
          ∏ s ∈ (Finset.univ ×ˢ Finset.univ).filter (fun s : Fin n × Fin n => s.1.val < s.2.val),
            (μ s.1 - μ s.2) := fun μ => by
      unfold weylVandermonde
      rw [← Finset.prod_product', ← Finset.prod_filter]
    have hdet : ∀ μ : Fin n → R,
        (Matrix.vandermonde μ).det =
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (μ j - μ i) := Matrix.det_vandermonde
    have hrel : ∀ μ : Fin n → R,
        (Matrix.vandermonde μ).det =
          ∏ i : Fin n, ∏ j : Fin n, if i.val < j.val then μ j - μ i else 1 := fun μ => by
      rw [hdet μ]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_filter]
      congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi,
        Fin.lt_def]
    have hsign : ∀ μ : Fin n → R,
        weylVandermonde n μ =
          ((-1 : R) ^ ((Finset.univ ×ˢ Finset.univ).filter
            (fun s : Fin n × Fin n => s.1.val < s.2.val)).card) *
          (Matrix.vandermonde μ).det := fun μ => by
      rw [hpair_prod μ, hrel μ, ← Finset.prod_product', ← Finset.prod_filter]
      rw [show ((-1 : R) ^ _) = ∏ _s ∈ (Finset.univ ×ˢ Finset.univ).filter
            (fun s : Fin n × Fin n => s.1.val < s.2.val), (-1 : R) from
        (Finset.prod_const (-1 : R)).symm]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s _ => by ring
    rw [hsign (lam ∘ Equiv.swap p q), hsign lam]
    have hmat : Matrix.vandermonde (lam ∘ Equiv.swap p q) =
        (Matrix.vandermonde lam).submatrix (Equiv.swap p q) id := by
      ext i j; simp [Matrix.vandermonde_apply]
    have hne : p ≠ q := fun h => by subst h; exact Nat.lt_irrefl _ hpq
    rw [hmat, Matrix.det_permute, Equiv.Perm.sign_swap hne]
    simp
  · -- (6) Chern character homogeneity & constant term
    intro d m t w
    refine ⟨?_, ?_⟩
    · unfold chDeg
      have : (∑ j : Fin d, (t * w j) ^ m) = t ^ m * ∑ j : Fin d, (w j) ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [mul_pow]
      rw [this, mul_div_assoc]
    · unfold chDeg; simp
  · -- (7) Direct sum additivity of Chern character
    intro d₁ d₂ m w₁ w₂
    unfold chDeg
    rw [Fin.sum_univ_add, add_div]
    simp [Fin.append_left, Fin.append_right]
