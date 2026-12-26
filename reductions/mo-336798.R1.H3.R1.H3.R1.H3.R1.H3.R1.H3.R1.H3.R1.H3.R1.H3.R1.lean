import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `mo-336798.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3` to unit-sphere
Parseval two-distance codes and single-equation `ZMod 2` triple-weight matrices:

- `H1`: Unit-sphere Parseval two-distance recognition for asymmetric `GQ(q, q^2)` tight frames:
  any `n = (q + 1) * (q ^ 3 + 1)` unit vectors (`q >= 2`) in `R^d` (`d = q * (q ^ 2 - q + 1)`)
  whose pairwise squared Euclidean distances lie in `{2 - 2 / q^2, 2 + 2 / q}`, satisfying the
  quadratic Parseval frame identity `sum_x <v_x, w>^2 = ((q + 1)^2 / q) * ||w||^2` for all `w`,
  and whose maximum-distance relation `||v_x - v_y||^2 = 2 + 2 / q` is asymmetric, rescale to an
  asymmetric tight spherical two-distance frame `u = q * v`.
- `H2`: Single-equation `ZMod 2` triple-weight recognition for asymmetric triply-regular binary
  XOR matrices: any symmetric zero-diagonal matrix `C : Fin n -> Fin n -> ZMod 2` of order
  `n = 16 * m^2` (`m != 0`) with trivial permutation automorphism group satisfying only the
  triple-sum Hamming weight identity
  `card {v | C x v + C y v + C z v = 1} = 8 * m^2 +- 2 * m` (controlled by `C x y + C y z + C z x`)
  automatically satisfies pairwise row Hamming distance `8 * m^2` (via `H^3 = n * H` and the
  zero-trace identity `sum_{x, y} ((H^2)_{xy} - n * delta_{xy})^2 = 0`) and yields an asymmetric
  triply-regular Boolean XOR matrix `A`.
- `H3`: Existence of either such an asymmetric unit-sphere Parseval two-distance code `v` or
  such an asymmetric single-equation `ZMod 2` triple-weight matrix `C`.
-/

namespace OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

/-- Unit-sphere Parseval two-distance recognition for asymmetric `GQ(q, q^2)` tight frames. -/
def H1 : Prop :=
  ∀ {n d q : ℕ} (v : Fin n → Fin d → ℝ),
    2 ≤ q →
    n = (q + 1) * (q ^ 3 + 1) →
    d = q * (q ^ 2 - q + 1) →
    (∀ x : Fin n, ∑ i : Fin d, v x i ^ 2 = 1) →
    (∀ x y : Fin n, x ≠ y →
      (∑ i : Fin d, (v x i - v y i) ^ 2 = 2 - 2 / (q : ℝ) ^ 2) ∨
      (∑ i : Fin d, (v x i - v y i) ^ 2 = 2 + 2 / (q : ℝ))) →
    (∀ w : Fin d → ℝ,
      ∑ x : Fin n, (∑ i : Fin d, v x i * w i) ^ 2 =
        (((q : ℝ) + 1) ^ 2 / (q : ℝ)) * ∑ i : Fin d, w i ^ 2) →
    (∀ σ : Equiv.Perm (Fin n),
      (∀ x y : Fin n,
        (∑ i : Fin d, (v (σ x) i - v (σ y) i) ^ 2 = 2 + 2 / (q : ℝ)) ↔
          (∑ i : Fin d, (v x i - v y i) ^ 2 = 2 + 2 / (q : ℝ))) →
      ∀ x : Fin n, σ x = x) →
    ∃ u : Fin n → Fin d → ℝ,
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
        ∀ x : Fin n, σ x = x)

/-- Single-equation `ZMod 2` triple-weight recognition for asymmetric binary XOR matrices. -/
def H2 : Prop :=
  ∀ {n : ℕ} (m : ℤ) (C : Fin n → Fin n → ZMod 2),
    m ≠ 0 →
    (n : ℤ) = 16 * m ^ 2 →
    (∀ x : Fin n, C x x = 0) →
    (∀ x y : Fin n, C x y = C y x) →
    (∀ x y z : Fin n,
      ((Finset.univ.filter fun v : Fin n => C x v + C y v + C z v = 1).card : ℤ) =
        if C x y + C y z + C z x = 1 then 8 * m ^ 2 + 2 * m
        else 8 * m ^ 2 - 2 * m) →
    (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, C (σ x) (σ y) = C x y) → ∀ x : Fin n, σ x = x) →
    ∃ A : Fin n → Fin n → Bool,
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
      (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, A (σ x) (σ y) = A x y) → ∀ x : Fin n, σ x = x)

/-- Existence of an asymmetric unit-sphere Parseval two-distance code or `ZMod 2` triple-weight matrix. -/
def H3 : Prop :=
  (∃ (n d q : ℕ) (v : Fin n → Fin d → ℝ),
    2 ≤ q ∧
    n = (q + 1) * (q ^ 3 + 1) ∧
    d = q * (q ^ 2 - q + 1) ∧
    (∀ x : Fin n, ∑ i : Fin d, v x i ^ 2 = 1) ∧
    (∀ x y : Fin n, x ≠ y →
      (∑ i : Fin d, (v x i - v y i) ^ 2 = 2 - 2 / (q : ℝ) ^ 2) ∨
      (∑ i : Fin d, (v x i - v y i) ^ 2 = 2 + 2 / (q : ℝ))) ∧
    (∀ w : Fin d → ℝ,
      ∑ x : Fin n, (∑ i : Fin d, v x i * w i) ^ 2 =
        (((q : ℝ) + 1) ^ 2 / (q : ℝ)) * ∑ i : Fin d, w i ^ 2) ∧
    (∀ σ : Equiv.Perm (Fin n),
      (∀ x y : Fin n,
        (∑ i : Fin d, (v (σ x) i - v (σ y) i) ^ 2 = 2 + 2 / (q : ℝ)) ↔
          (∑ i : Fin d, (v x i - v y i) ^ 2 = 2 + 2 / (q : ℝ))) →
      ∀ x : Fin n, σ x = x)) ∨
  (∃ (n : ℕ) (m : ℤ) (C : Fin n → Fin n → ZMod 2),
    m ≠ 0 ∧
    (n : ℤ) = 16 * m ^ 2 ∧
    (∀ x : Fin n, C x x = 0) ∧
    (∀ x y : Fin n, C x y = C y x) ∧
    (∀ x y z : Fin n,
      ((Finset.univ.filter fun v : Fin n => C x v + C y v + C z v = 1).card : ℤ) =
        if C x y + C y z + C z x = 1 then 8 * m ^ 2 + 2 * m
        else 8 * m ^ 2 - 2 * m) ∧
    (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, C (σ x) (σ y) = C x y) → ∀ x : Fin n, σ x = x))

theorem main :
    H1 → H2 → H3 → OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  rintro h1 h2 (⟨n, d, q, v, hq, hn, hd, hunit, hdist, hparseval, hasym⟩ |
    ⟨n, m, C, hm, hn, hdiag, hsym, htri, hasym⟩)
  · rcases h1 v hq hn hd hunit hdist hparseval hasym with ⟨u, hu⟩
    exact Or.inl ⟨n, d, q, u, hu⟩
  · rcases h2 m C hm hn hdiag hsym htri hasym with ⟨A, hA⟩
    exact Or.inr ⟨n, m, A, hA⟩

end OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
