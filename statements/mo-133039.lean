import Mathlib

/-!
# Semisimplification Charpoly Invariance vs Non-Split Extensions of Representations

Source: https://mathoverflow.net/questions/133039 (question body noting that
automorphic representations are semisimple and cannot detect non-trivial
extensions between irreducible Galois representations).

This statement formalizes both halves of that phenomenon:
1. **Charpoly, trace, and determinant cannot see extensions:** for any field
   `K`, `m n : ℕ`, block upper-triangular matrix `M = Matrix.fromBlocks A B 0 D`
   (`A : Matrix (Fin m) (Fin m) K`, `B : Matrix (Fin m) (Fin n) K`,
   `D : Matrix (Fin n) (Fin n) K`), and its semisimplification
   `M_ss = Matrix.fromBlocks A 0 0 D`, we have
   `M.det = M_ss.det`, `M.trace = M_ss.trace`, and `M.charpoly = M_ss.charpoly`
   (equal to `A.charpoly * D.charpoly`) — independent of the extension class `B`.
2. **Non-split unipotent `ℤ`-representation counterexample:** for any field `K`
   with `CharZero K`, define `ρ_triv, ρ_unip : ℤ →* Matrix (Fin 2) (Fin 2) K`
   by `ρ_triv k = 1` and `ρ_unip k = !![1, (k : K); 0, 1]`. Then for every
   `k : ℤ`, `ρ_triv k` and `ρ_unip k` have identical trace (`2`), determinant
   (`1`), and characteristic polynomial (`(X - 1) ^ 2`), yet `ρ_triv` and
   `ρ_unip` are NOT isomorphic (no `U : GL (Fin 2) K` intertwines them).

What is not formalized: the global Langlands correspondence over function
fields or extensions in geometric Langlands.

Credit: @yhay81
-/

namespace OMA.S_mo_133039

theorem main : (∀ (K : Type) [Field K] (m n : ℕ) (A : Matrix (Fin m) (Fin m) K) (B : Matrix (Fin m) (Fin n) K) (D : Matrix (Fin n) (Fin n) K), let M := Matrix.fromBlocks A B 0 D; let Mss := Matrix.fromBlocks A 0 0 D; M.det = Mss.det ∧ M.trace = Mss.trace ∧ M.charpoly = A.charpoly * D.charpoly ∧ M.charpoly = Mss.charpoly) ∧ (∀ (K : Type) [Field K] [CharZero K], let ρt : ℤ → Matrix (Fin 2) (Fin 2) K := fun _ ↦ 1; let ρu : ℤ → Matrix (Fin 2) (Fin 2) K := fun k ↦ !![1, (k : K); 0, 1]; (∀ k : ℤ, (ρu k).trace = (ρt k).trace ∧ (ρu k).det = (ρt k).det ∧ (ρu k).charpoly = (ρt k).charpoly ∧ (ρu k).charpoly = (Polynomial.X - 1) ^ 2) ∧ (∀ j k : ℤ, ρu (j + k) = ρu j * ρu k) ∧ ¬ ∃ U : Matrix.GeneralLinearGroup (Fin 2) K, ∀ k : ℤ, U.1 * ρt k = ρu k * U.1) := by sorry

end OMA.S_mo_133039
