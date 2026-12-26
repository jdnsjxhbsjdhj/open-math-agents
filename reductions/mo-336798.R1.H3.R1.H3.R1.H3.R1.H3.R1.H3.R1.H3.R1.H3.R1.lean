import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `mo-336798.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3` to tight frames
and triply-regular binary XOR codes:
- `H1`: Tight-frame recognition for asymmetric Welch-extremal `GQ(q, q^2)` spherical
  two-distance sets: any `n = (q + 1) * (q ^ 3 + 1)` vectors (`q >= 2`) in `R^d`
  (`d = q * (q ^ 2 - q + 1)`) of squared norm `q ^ 2` with pairwise inner products in
  `{1, -q}`, tight frame identity `U^T U = q * (q + 1) ^ 2 * I_d`, and asymmetric
  `(-q)`-adjacency relation attain the Welch frame potential bound with equality.
- `H2`: Binary XOR-weight recognition for asymmetric tetrahedron-extremal symmetric
  Hadamard matrices: any symmetric irreflexive Boolean matrix `A` of order `n = 16 * m ^ 2`
  (`m != 0`) with trivial permutation automorphism group, pairwise row Hamming distance
  `8 * m ^ 2`, and triple-XOR weight `8 * m ^ 2 +- 2 * m` controlled by the triangle
  XOR parity defines an asymmetric symmetric Hadamard matrix attaining `n ^ 4 <= 4 * m * T(H)`.
- `H3`: Existence of either such an asymmetric tight spherical two-distance frame `u` or
  such an asymmetric triply-regular binary XOR matrix `A`.
-/

namespace OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

/-- Tight-frame recognition for asymmetric Welch-extremal `GQ(q, q^2)` two-distance sets. -/
def H1 : Prop :=
  ∀ {n d q : ℕ} (u : Fin n → Fin d → ℝ),
    2 ≤ q →
    n = (q + 1) * (q ^ 3 + 1) →
    d = q * (q ^ 2 - q + 1) →
    (∀ x : Fin n, ∑ i : Fin d, u x i ^ 2 = (q : ℝ) ^ 2) →
    (∀ x y : Fin n, x ≠ y →
      (∑ i : Fin d, u x i * u y i = (1 : ℝ)) ∨
      (∑ i : Fin d, u x i * u y i = -(q : ℝ))) →
    (∀ i j : Fin d,
      ∑ x : Fin n, u x i * u x j =
        if i = j then (q : ℝ) * ((q : ℝ) + 1) ^ 2 else 0) →
    (∀ σ : Equiv.Perm (Fin n),
      (∀ x y : Fin n,
        (∑ i : Fin d, u (σ x) i * u (σ y) i = -(q : ℝ)) ↔
          (∑ i : Fin d, u x i * u y i = -(q : ℝ))) →
      ∀ x : Fin n, σ x = x) →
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
      ∀ x : Fin n, σ x = x)

/-- Binary XOR-weight recognition for asymmetric tetrahedron-extremal symmetric Hadamard matrices. -/
def H2 : Prop :=
  ∀ {n : ℕ} (m : ℤ) (A : Fin n → Fin n → Bool),
    m ≠ 0 →
    (n : ℤ) = 16 * m ^ 2 →
    (∀ x : Fin n, A x x = false) →
    (∀ x y : Fin n, A x y = A y x) →
    (∀ x y : Fin n, x ≠ y →
      ((Finset.univ.filter fun v : Fin n => Bool.xor (A x v) (A y v) = true).card : ℤ) =
        8 * m ^ 2) →
    (∀ x y z : Fin n,
      ((Finset.univ.filter fun v : Fin n =>
          Bool.xor (Bool.xor (A x v) (A y v)) (A z v) = true).card : ℤ) =
        if Bool.xor (Bool.xor (A x y) (A y z)) (A z x) then 8 * m ^ 2 + 2 * m
        else 8 * m ^ 2 - 2 * m) →
    (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, A (σ x) (σ y) = A x y) → ∀ x : Fin n, σ x = x) →
    ∃ H : Fin n → Fin n → ℤ,
      m ≠ 0 ∧
      (n : ℤ) = 16 * m ^ 2 ∧
      (∀ x y : Fin n, H x y = 1 ∨ H x y = -1) ∧
      (∀ x : Fin n, H x x = 1) ∧
      (∀ x y : Fin n, H x y = H y x) ∧
      (∀ x y : Fin n, x ≠ y → ∑ v : Fin n, H x v * H y v = 0) ∧
      ((n : ℤ) ^ 4 ≤ 4 * m *
        ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, ∑ v : Fin n,
          H x y * H y z * H z x * H x v * H y v * H z v) ∧
      (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, H (σ x) (σ y) = H x y) → ∀ x : Fin n, σ x = x)

/-- Existence of an asymmetric tight two-distance frame or triply-regular binary XOR matrix. -/
def H3 : Prop :=
  (∃ (n d q : ℕ) (u : Fin n → Fin d → ℝ),
    2 ≤ q ∧
    n = (q + 1) * (q ^ 3 + 1) ∧
    d = q * (q ^ 2 - q + 1) ∧
    (∀ x : Fin n, ∑ i : Fin d, u x i ^ 2 = (q : ℝ) ^ 2) ∧
    (∀ x y : Fin n, x ≠ y →
      (∑ i : Fin d, u x i * u y i = (1 : ℝ)) ∨
      (∑ i : Fin d, u x i * u y i = -(q : ℝ))) ∧
    (∀ i j : Fin d,
      ∑ x : Fin n, u x i * u x j =
        if i = j then (q : ℝ) * ((q : ℝ) + 1) ^ 2 else 0) ∧
    (∀ σ : Equiv.Perm (Fin n),
      (∀ x y : Fin n,
        (∑ i : Fin d, u (σ x) i * u (σ y) i = -(q : ℝ)) ↔
          (∑ i : Fin d, u x i * u y i = -(q : ℝ))) →
      ∀ x : Fin n, σ x = x)) ∨
  (∃ (n : ℕ) (m : ℤ) (A : Fin n → Fin n → Bool),
    m ≠ 0 ∧
    (n : ℤ) = 16 * m ^ 2 ∧
    (∀ x : Fin n, A x x = false) ∧
    (∀ x y : Fin n, A x y = A y x) ∧
    (∀ x y : Fin n, x ≠ y →
      ((Finset.univ.filter fun v : Fin n => Bool.xor (A x v) (A y v) = true).card : ℤ) =
        8 * m ^ 2) ∧
    (∀ x y z : Fin n,
      ((Finset.univ.filter fun v : Fin n =>
          Bool.xor (Bool.xor (A x v) (A y v)) (A z v) = true).card : ℤ) =
        if Bool.xor (Bool.xor (A x y) (A y z)) (A z x) then 8 * m ^ 2 + 2 * m
        else 8 * m ^ 2 - 2 * m) ∧
    (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, A (σ x) (σ y) = A x y) → ∀ x : Fin n, σ x = x))

theorem main : H1 → H2 → H3 → OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  rintro h1 h2 (⟨n, d, q, u, hq, hn, hd, hnorm, hip, hframe, hasym⟩ |
    ⟨n, m, A, hm, hn, hdiag, hsym, hpair, htri, hasym⟩)
  · exact Or.inl ⟨n, d, q, u, h1 u hq hn hd hnorm hip hframe hasym⟩
  · rcases h2 m A hm hn hdiag hsym hpair htri hasym with ⟨H, hH⟩
    exact Or.inr ⟨n, m, H, hH⟩

end OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
