import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `mo-336798.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3` to single-equation algebraic targets:
- `H1`: Spherical Gram idempotent recognition of asymmetric `GQ(q, q^2)` adjacency matrices:
  any symmetric integer matrix `B` of order `n = (q + 1) * (q ^ 3 + 1)` (`q >= 2`) with diagonal
  `q ^ 2`, off-diagonal entries in `{1, -q}`, trivial permutation automorphism group, and
  homogeneous idempotent equation `B^2 = q * (q + 1) ^ 2 * B` automatically has constant row
  sum `0` and defines an asymmetric `GQ(q, q^2)` adjacency matrix `A`.
- `H2`: Pure star-triangle recognition of asymmetric regular symmetric Hadamard spin models:
  any symmetric `+-1` matrix `H` of order `n = 16 * m ^ 2` (`m != 0`) with diagonal `1`, trivial
  permutation automorphism group, and universal star-triangle equation
  `sum_v H x v * H y v * H z v = 4 * m * H x y * H y z * H z x` automatically satisfies
  constant row sum `4 * m` and orthogonality `H^2 = n * I` (via `H^3 = n * H` and the
  zero-trace identity `tr((H^2 - n * I)^2) = 0`).
- `H3`: Existence of either such an asymmetric spherical Gram idempotent `B` or such an
  asymmetric star-triangle sign matrix `H`.
-/

namespace OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

/-- Spherical Gram idempotent recognition for asymmetric `GQ(q, q^2)` adjacency matrices. -/
def H1 : Prop :=
  ∀ {n q : ℕ} (B : Fin n → Fin n → ℤ),
    2 ≤ q →
    n = (q + 1) * (q ^ 3 + 1) →
    (∀ x : Fin n, B x x = (q : ℤ) ^ 2) →
    (∀ x y : Fin n, x ≠ y → B x y = 1 ∨ B x y = -(q : ℤ)) →
    (∀ x y : Fin n, B x y = B y x) →
    (∀ x y : Fin n,
      ∑ v : Fin n, B x v * B v y = (q : ℤ) * ((q : ℤ) + 1) ^ 2 * B x y) →
    (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, B (σ x) (σ y) = B x y) → ∀ x : Fin n, σ x = x) →
    ∃ A : Fin n → Fin n → ℤ,
      2 ≤ q ∧
      n = (q + 1) * (q ^ 3 + 1) ∧
      (∀ x y : Fin n, A x y = 0 ∨ A x y = 1) ∧
      (∀ x : Fin n, A x x = 0) ∧
      (∀ x y : Fin n, A x y = A y x) ∧
      (∀ x y : Fin n,
        (∑ v : Fin n, A x v * A v y) + ((q : ℤ) ^ 2 - (q : ℤ) + 2) * A x y =
          ((q : ℤ) - 1) * ((q : ℤ) ^ 2 + 1) * (if x = y then 1 else 0) + ((q : ℤ) ^ 2 + 1)) ∧
      (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, A (σ x) (σ y) = A x y) → ∀ x : Fin n, σ x = x)

/-- Pure star-triangle recognition for asymmetric regular symmetric Hadamard spin models. -/
def H2 : Prop :=
  ∀ {n : ℕ} (m : ℤ) (H : Fin n → Fin n → ℤ),
    m ≠ 0 →
    (n : ℤ) = 16 * m ^ 2 →
    (∀ x y : Fin n, H x y = 1 ∨ H x y = -1) →
    (∀ x : Fin n, H x x = 1) →
    (∀ x y : Fin n, H x y = H y x) →
    (∀ x y z : Fin n,
      ∑ v : Fin n, H x v * H y v * H z v = 4 * m * H x y * H y z * H z x) →
    (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, H (σ x) (σ y) = H x y) → ∀ x : Fin n, σ x = x) →
    m ≠ 0 ∧
    (n : ℤ) = 16 * m ^ 2 ∧
    (∀ x y : Fin n, H x y = 1 ∨ H x y = -1) ∧
    (∀ x : Fin n, H x x = 1) ∧
    (∀ x y : Fin n, H x y = H y x) ∧
    (∀ x : Fin n, ∑ v : Fin n, H x v = 4 * m) ∧
    (∀ x y : Fin n, x ≠ y → ∑ v : Fin n, H x v * H y v = 0) ∧
    (∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
      H x y = -1 → H y z = -1 →
      ∑ v : Fin n, H x v * H y v * H z v = 4 * m * H x z) ∧
    (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, H (σ x) (σ y) = H x y) → ∀ x : Fin n, σ x = x)

/-- Existence of an asymmetric `GQ(q, q^2)` spherical Gram idempotent or star-triangle sign matrix. -/
def H3 : Prop :=
  (∃ (n q : ℕ) (B : Fin n → Fin n → ℤ),
    2 ≤ q ∧
    n = (q + 1) * (q ^ 3 + 1) ∧
    (∀ x : Fin n, B x x = (q : ℤ) ^ 2) ∧
    (∀ x y : Fin n, x ≠ y → B x y = 1 ∨ B x y = -(q : ℤ)) ∧
    (∀ x y : Fin n, B x y = B y x) ∧
    (∀ x y : Fin n,
      ∑ v : Fin n, B x v * B v y = (q : ℤ) * ((q : ℤ) + 1) ^ 2 * B x y) ∧
    (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, B (σ x) (σ y) = B x y) → ∀ x : Fin n, σ x = x)) ∨
  (∃ (n : ℕ) (m : ℤ) (H : Fin n → Fin n → ℤ),
    m ≠ 0 ∧
    (n : ℤ) = 16 * m ^ 2 ∧
    (∀ x y : Fin n, H x y = 1 ∨ H x y = -1) ∧
    (∀ x : Fin n, H x x = 1) ∧
    (∀ x y : Fin n, H x y = H y x) ∧
    (∀ x y z : Fin n,
      ∑ v : Fin n, H x v * H y v * H z v = 4 * m * H x y * H y z * H z x) ∧
    (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, H (σ x) (σ y) = H x y) → ∀ x : Fin n, σ x = x))

theorem main : H1 → H2 → H3 → OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  rintro h1 h2 (⟨n, q, B, hq, hn, hdiag, hoff, hsym, hidem, hasym⟩ |
    ⟨n, m, H, hm, hn, hpm, hdiag, hsym, hst, hasym⟩)
  · rcases h1 B hq hn hdiag hoff hsym hidem hasym with ⟨A, hA⟩
    exact Or.inl ⟨n, q, A, hA⟩
  · exact Or.inr ⟨n, m, H, h2 m H hm hn hpm hdiag hsym hst hasym⟩

end OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
