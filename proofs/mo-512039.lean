import OMAStatements.S_mo_512039
import Mathlib

open OMA.S_mo_512039

theorem OMA.solution : type_of% @OMA.S_mo_512039.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Vandermonde identity and Poincare symmetry
    intro n k
    refine ⟨?_, fun hk => Nat.choose_symm hk⟩
    have hv := Nat.add_choose_eq n n k
    rw [← two_mul] at hv
    rw [hv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose n i * Nat.choose n j)]
  · -- (2) Total cohomology dim 4^n and vanishing Euler characteristic
    intro n
    constructor
    · rw [Nat.sum_range_choose, pow_mul]
      norm_num
    · intro hn
      have h := add_pow (-1 : ℤ) (1 : ℤ) (2 * n)
      simp only [neg_add_cancel, zero_pow (by omega : 2 * n ≠ 0), one_pow, mul_one] at h
      exact h.symm
  · -- (3) Strict intermediate Hodge-Betti gap C(n, p)^2 < C(2n, 2p) for 0 < p < n
    intro n p hp hpn
    have hv := Nat.add_choose_eq n n (2 * p)
    rw [← two_mul] at hv
    rw [hv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose n i * Nat.choose n j),
        Nat.succ_eq_add_one]
    have hmem1 : p ∈ Finset.range (2 * p + 1) := by simp; omega
    have hmem2 : p - 1 ∈ Finset.range (2 * p + 1) := by simp; omega
    have hne : p - 1 ≠ p := by omega
    have hsub : ({p - 1, p} : Finset ℕ) ⊆ Finset.range (2 * p + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset (f := fun i => Nat.choose n i * Nat.choose n (2 * p - i)) hsub
    rw [Finset.sum_pair hne] at hle
    have hsub_eq : 2 * p - p = p := by omega
    have hsub_eq2 : 2 * p - (p - 1) = p + 1 := by omega
    rw [hsub_eq, hsub_eq2, ← sq] at hle
    have hpos : 0 < Nat.choose n (p - 1) * Nat.choose n (p + 1) :=
      Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
    omega
  · -- (4) At least 2 intermediate degrees for n >= 3 and boundary equality
    intro n hn
    refine ⟨?_, by simp, by simp⟩
    have hcard : (Finset.Ioo 0 n).card = n - 1 := by
      simp [Nat.card_Ioo]
    omega
  · -- (5) Quotient descent of lattice-preserving linear maps
    intro n Λ f hf
    refine ⟨QuotientAddGroup.map Λ Λ f.toAddMonoidHom (fun v hv => hf v hv), fun v => rfl⟩
  · -- (6) Torsion-free lattice exclusion
    intro V _ _ W Λ hdisj m v hm hvΛ hvne hmem
    have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hvW : v ∈ W := by
      have := W.smul_mem (m : ℝ)⁻¹ hmem
      rwa [inv_smul_smul₀ hm_ne] at this
    exact hvne (hdisj v hvΛ hvW)
