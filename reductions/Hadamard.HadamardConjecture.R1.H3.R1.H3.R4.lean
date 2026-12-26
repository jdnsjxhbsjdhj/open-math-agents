import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1
import Mathlib

/-!
# Mathon's symmetric conference matrices and the remaining odd orders

A *conference matrix* of order `m` is an `m × m` matrix `C` with zero diagonal, `±1` entries off
the diagonal and `Cᵀ C = (m - 1) I`. If `C` is symmetric, the block matrix
`[[C + I, C - I], [C - I, -C - I]]` is a Hadamard matrix of order `2m`.

R. Mathon (*Symmetric conference matrices of order pq² + 1*, Canad. J. Math. 30 (1978))
constructed symmetric conference matrices of order `q²(q + 2) + 1` whenever `q ≡ 3 (mod 4)`
and `q + 2` are both prime powers. Then `2k = q²(q + 2) + 1` with `k` odd, and doubling gives a
Hadamard matrix of order `4k`. Since `2k - 1 = q²(q + 2)` is never a prime power, this
family lies outside Paley II. It also reaches orders outside Paley I and the twin prime
power family, for example `q = 11`: `k = 787`, `4k - 1 = 3 · 1049` and `2k - 1 = 11² · 13`.
(`q = 3` gives `k = 23`, the order-`92` case.)

* `H1` (known, Mathon 1978): symmetric conference matrices of order `q²(q + 2) + 1` for prime
  powers `q ≡ 3 (mod 4)` with `q + 2` a prime power.
* `H2` (open): every remaining odd order outside Paley I/II, `23`, `29` and Mathon's family.

`main` proves the symmetric conference doubling `C ↦ [[C + I, C - I], [C - I, -C - I]]`,
transports it to `Fin (m + m)`, and applies it on Mathon's orders.
-/

namespace OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R4

open Matrix Hadamard

/-- Mathon (1978): a symmetric conference matrix of order `q²(q + 2) + 1` for every prime power
`q ≡ 3 (mod 4)` such that `q + 2` is a prime power. -/
def H1 : Prop :=
  ∀ q : ℕ, IsPrimePow q → q % 4 = 3 → IsPrimePow (q + 2) →
    ∃ C : Matrix (Fin (q ^ 2 * (q + 2) + 1)) (Fin (q ^ 2 * (q + 2) + 1)) ℝ,
      Cᵀ = C ∧ (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) ∧
      Cᵀ * C = ((q ^ 2 * (q + 2) : ℕ) : ℝ) • (1 : Matrix _ _ ℝ)

/-- The odd orders reached by none of Paley I, Paley II, `k ∈ {23, 29}` and Mathon's family. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → k ≠ 23 → k ≠ 29 → ¬ IsPrimePow (4 * k - 1) → ¬ IsPrimePow (2 * k - 1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ IsPrimePow (q + 2) ∧ 2 * k = q ^ 2 * (q + 2) + 1) →
    ∃ M, IsHadamard' (n := 4 * k) M

/-- Doubling a symmetric conference matrix: `[[C + I, C - I], [C - I, -C - I]]` squares to
`2m · I` and has `±1` entries. -/
theorem fromBlocks_conference_mul_self {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ}
    (hs : Cᵀ = C) (h2 : Cᵀ * C = ((m : ℝ) - 1) • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    (fromBlocks (C + 1) (C - 1) (C - 1) (-C - 1))ᵀ * fromBlocks (C + 1) (C - 1) (C - 1) (-C - 1) =
      ((m + m : ℕ) : ℝ) • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) := by
  rw [hs] at h2
  rw [fromBlocks_transpose, fromBlocks_multiply]
  simp only [transpose_add, transpose_sub, transpose_neg, transpose_one, hs]
  have e1 : (C + 1) * (C + 1) + (C - 1) * (C - 1) =
      ((m + m : ℕ) : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    have : (C + 1) * (C + 1) + (C - 1) * (C - 1) = (2 : ℝ) • (C * C) + (2 : ℝ) • 1 := by
      rw [two_smul, two_smul]
      noncomm_ring
    rw [this, h2]
    push_cast
    module
  have e2 : (C + 1) * (C - 1) + (C - 1) * (-C - 1) = 0 := by noncomm_ring
  have e3 : (C - 1) * (C + 1) + (-C - 1) * (C - 1) = 0 := by noncomm_ring
  have e4 : (C - 1) * (C - 1) + (-C - 1) * (-C - 1) =
      ((m + m : ℕ) : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [← e1]
    noncomm_ring
  rw [e1, e2, e3, e4, ← fromBlocks_one, fromBlocks_smul, smul_zero]

/-- A symmetric conference matrix of order `m` yields a Hadamard matrix of order `m + m`. -/
theorem exists_isHadamard'_of_symm_conference {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ)
    (hs : Cᵀ = C) (h0 : ∀ i, C i i = 0) (h1 : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1)
    (h2 : Cᵀ * C = ((m : ℝ) - 1) • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    ∃ M, IsHadamard' (n := m + m) M := by
  set B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
    fromBlocks (C + 1) (C - 1) (C - 1) (-C - 1) with hB
  refine ⟨reindex finSumFinEquiv finSumFinEquiv B, ?_, ?_⟩
  · have key : ∀ i j, ((C + 1) i j = 1 ∨ (C + 1) i j = -1) ∧
        ((C - 1) i j = 1 ∨ (C - 1) i j = -1) ∧
        ((-C - 1) i j = 1 ∨ (-C - 1) i j = -1) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [h0]
      · rcases h1 i j hij with h | h <;> simp [h, Matrix.one_apply_ne hij]
    have hB' : ∀ a b, B a b = 1 ∨ B a b = -1 := by
      rintro (i | i) (j | j)
      · exact (key i j).1
      · exact (key i j).2.1
      · exact (key i j).2.1
      · exact (key i j).2.2
    intro i j
    simp only [reindex_apply, submatrix_apply, Finset.mem_insert, Finset.mem_singleton]
    exact hB' _ _
  · have hmul := fromBlocks_conference_mul_self hs h2
    rw [← hB] at hmul
    rw [reindex_apply, transpose_submatrix, submatrix_mul_equiv, hmul]
    ext i j
    simp [Matrix.one_apply, Matrix.natCast_apply,
      (finSumFinEquiv.symm.injective).eq_iff]

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R1_H3_R1.H3 := by
  intro hmathon hrest k hk h23 h29 h4 h2
  by_cases hm : ∃ q : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ IsPrimePow (q + 2) ∧
      2 * k = q ^ 2 * (q + 2) + 1
  · obtain ⟨q, hq, hq3, hq2, hkq⟩ := hm
    obtain ⟨C, hs, h0, h1, hC⟩ := hmathon q hq hq3 hq2
    have hC' : Cᵀ * C = (((q ^ 2 * (q + 2) + 1 : ℕ) : ℝ) - 1) • (1 : Matrix _ _ ℝ) := by
      rw [hC]
      push_cast
      ring_nf
    have hk4 : 4 * k = (q ^ 2 * (q + 2) + 1) + (q ^ 2 * (q + 2) + 1) := by omega
    rw [hk4]
    exact exists_isHadamard'_of_symm_conference C hs h0 h1 hC'
  · exact hrest k hk h23 h29 h4 h2 hm

end OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R4
