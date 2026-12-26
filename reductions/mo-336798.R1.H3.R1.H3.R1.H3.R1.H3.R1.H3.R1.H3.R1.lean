import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `mo-336798.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3` to scalar extremal inequalities:
- `H1`: Welch-bound extremal recognition of asymmetric `GQ(q, q^2)` spherical two-distance sets:
  any `n = (q + 1) * (q ^ 3 + 1)` vectors (`q >= 2`) in `R^d` (`d = q * (q ^ 2 - q + 1)`) of
  squared norm `q ^ 2` with pairwise inner products in `{1, -q}`, trivial Gram automorphism group,
  and frame potential `sum_{x, y} <u_x, u_y>^2 <= n * q ^ 3 * (q + 1) ^ 2` automatically attain
  the Welch lower bound `U^T U = q * (q + 1) ^ 2 * I_d` and yield an asymmetric spherical Gram
  idempotent `B` satisfying `B^2 = q * (q + 1) ^ 2 * B`.
- `H2`: Tetrahedron-sum extremal recognition of asymmetric symmetric Hadamard spin models:
  any symmetric `+-1` Hadamard matrix `H` of order `n = 16 * m ^ 2` (`m != 0`) with diagonal `1`,
  orthogonal distinct rows, trivial permutation automorphism group, and signed `K_4` tetrahedron
  sum `4 * m * sum_{x, y, z, v} H x y * H y z * H z x * H x v * H y v * H z v >= n ^ 4`
  automatically satisfies all `n ^ 3` star-triangle equations
  `sum_v H x v * H y v * H z v = 4 * m * H x y * H y z * H z x`
  via the exact sum-of-squares identity `2 * n ^ 4 - 8 * m * T(H) >= 0`.
- `H3`: Existence of either such an asymmetric Welch-extremal spherical two-distance set `u` or
  such an asymmetric tetrahedron-extremal symmetric Hadamard matrix `H`.
-/

namespace OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

/-- Welch-bound extremal recognition for asymmetric `GQ(q, q^2)` spherical Gram idempotents. -/
def H1 : Prop :=
  ∀ {n d q : ℕ} (u : Fin n → Fin d → ℝ),
    2 ≤ q →
    n = (q + 1) * (q ^ 3 + 1) →
    d = q * (q ^ 2 - q + 1) →
    (∀ x : Fin n, ∑ i : Fin d, u x i ^ 2 = (q : ℝ) ^ 2) →
    (∀ x y : Fin n, x ≠ y →
      (∑ i : Fin d, u x i * u y i = (1 : ℝ)) ∨
      (∑ i : Fin d, u x i * u y i = -(q : ℝ))) →
    (∑ x : Fin n, ∑ y : Fin n, (∑ i : Fin d, u x i * u y i) ^ 2 ≤
      (n : ℝ) * (q : ℝ) ^ 3 * ((q : ℝ) + 1) ^ 2) →
    (∀ σ : Equiv.Perm (Fin n),
      (∀ x y : Fin n, ∑ i : Fin d, u (σ x) i * u (σ y) i = ∑ i : Fin d, u x i * u y i) →
      ∀ x : Fin n, σ x = x) →
    ∃ B : Fin n → Fin n → ℤ,
      2 ≤ q ∧
      n = (q + 1) * (q ^ 3 + 1) ∧
      (∀ x : Fin n, B x x = (q : ℤ) ^ 2) ∧
      (∀ x y : Fin n, x ≠ y → B x y = 1 ∨ B x y = -(q : ℤ)) ∧
      (∀ x y : Fin n, B x y = B y x) ∧
      (∀ x y : Fin n,
        ∑ v : Fin n, B x v * B v y = (q : ℤ) * ((q : ℤ) + 1) ^ 2 * B x y) ∧
      (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, B (σ x) (σ y) = B x y) → ∀ x : Fin n, σ x = x)

/-- Tetrahedron-sum extremal recognition for asymmetric symmetric Hadamard spin models. -/
def H2 : Prop :=
  ∀ {n : ℕ} (m : ℤ) (H : Fin n → Fin n → ℤ),
    m ≠ 0 →
    (n : ℤ) = 16 * m ^ 2 →
    (∀ x y : Fin n, H x y = 1 ∨ H x y = -1) →
    (∀ x : Fin n, H x x = 1) →
    (∀ x y : Fin n, H x y = H y x) →
    (∀ x y : Fin n, x ≠ y → ∑ v : Fin n, H x v * H y v = 0) →
    ((n : ℤ) ^ 4 ≤ 4 * m *
      ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, ∑ v : Fin n,
        H x y * H y z * H z x * H x v * H y v * H z v) →
    (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, H (σ x) (σ y) = H x y) → ∀ x : Fin n, σ x = x) →
    m ≠ 0 ∧
    (n : ℤ) = 16 * m ^ 2 ∧
    (∀ x y : Fin n, H x y = 1 ∨ H x y = -1) ∧
    (∀ x : Fin n, H x x = 1) ∧
    (∀ x y : Fin n, H x y = H y x) ∧
    (∀ x y z : Fin n,
      ∑ v : Fin n, H x v * H y v * H z v = 4 * m * H x y * H y z * H z x) ∧
    (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, H (σ x) (σ y) = H x y) → ∀ x : Fin n, σ x = x)

/-- Existence of an asymmetric Welch-extremal two-distance set or tetrahedron-extremal Hadamard matrix. -/
def H3 : Prop :=
  (∃ (n d q : ℕ) (u : Fin n → Fin d → ℝ),
    2 ≤ q ∧
    n = (q + 1) * (q ^ 3 + 1) ∧
    d = q * (q ^ 2 - q + 1) ∧
    (∀ x : Fin n, ∑ i : Fin d, u x i ^ 2 = (q : ℝ) ^ 2) ∧
    (∀ x y : Fin n, x ≠ y →
      (∑ i : Fin d, u x i * u y i = (1 : ℝ)) ∨
      (∑ i : Fin d, u x i * u y i = -(q : ℝ))) ∧
    (∑ x : Fin n, ∑ y : Fin n, (∑ i : Fin d, u x i * u y i) ^ 2 ≤
      (n : ℝ) * (q : ℝ) ^ 3 * ((q : ℝ) + 1) ^ 2) ∧
    (∀ σ : Equiv.Perm (Fin n),
      (∀ x y : Fin n, ∑ i : Fin d, u (σ x) i * u (σ y) i = ∑ i : Fin d, u x i * u y i) →
      ∀ x : Fin n, σ x = x)) ∨
  (∃ (n : ℕ) (m : ℤ) (H : Fin n → Fin n → ℤ),
    m ≠ 0 ∧
    (n : ℤ) = 16 * m ^ 2 ∧
    (∀ x y : Fin n, H x y = 1 ∨ H x y = -1) ∧
    (∀ x : Fin n, H x x = 1) ∧
    (∀ x y : Fin n, H x y = H y x) ∧
    (∀ x y : Fin n, x ≠ y → ∑ v : Fin n, H x v * H y v = 0) ∧
    ((n : ℤ) ^ 4 ≤ 4 * m *
      ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, ∑ v : Fin n,
        H x y * H y z * H z x * H x v * H y v * H z v) ∧
    (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, H (σ x) (σ y) = H x y) → ∀ x : Fin n, σ x = x))

theorem main : H1 → H2 → H3 → OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  rintro h1 h2 (⟨n, d, q, u, hq, hn, hd, hnorm, hip, hwelch, hasym⟩ |
    ⟨n, m, H, hm, hn, hpm, hdiag, hsym, horth, htet, hasym⟩)
  · rcases h1 u hq hn hd hnorm hip hwelch hasym with ⟨B, hB⟩
    exact Or.inl ⟨n, q, B, hB⟩
  · exact Or.inr ⟨n, m, H, h2 m H hm hn hpm hdiag hsym horth htet hasym⟩

end OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
