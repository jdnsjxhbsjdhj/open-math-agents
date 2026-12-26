import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `mo-336798.R1.H3.R1.H3.R1.H3.R1.H3` to pure integer matrix equations:
- `H1`: Matrix-equation recognition of asymmetric `GQ(q, q^2)` strongly regular graphs:
  any symmetric `{0, 1}` matrix `A` of order `n = (q + 1) * (q ^ 3 + 1)` (`q >= 2`) with zero
  diagonal and trivial permutation automorphism group satisfying
  `A^2 + (q^2 - q + 2) * A = (q - 1) * (q^2 + 1) * I + (q^2 + 1) * J`
  defines an asymmetric SRG with `GQ(q, q^2)` parameters.
- `H2`: Adjacent-pair star-triangle recognition of asymmetric locally-SRG Menon graphs:
  any symmetric `+-1` regular Hadamard matrix `H` of order `n = 16 * m^2` (`m != 0`) with
  diagonal `1`, row sum `4 * m`, pairwise orthogonal rows, trivial permutation automorphism group,
  and adjacent-pair star-triangle identity
  `sum_v H x v * H y v * H z v = 4 * m * H x z` whenever `H x y = -1` and `H y z = -1`
  defines an asymmetric locally-SRG Menon graph.
- `H3`: Existence of either such an asymmetric `GQ(q, q^2)` adjacency matrix `A` or such an
  asymmetric regular symmetric Hadamard matrix `H`.
-/

namespace OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1

/-- Matrix-equation recognition for asymmetric `GQ(q, q^2)` strongly regular graphs. -/
def H1 : Prop :=
  ∀ {n q : ℕ} (A : Fin n → Fin n → ℤ) (G : SimpleGraph (Fin n)),
    (∀ x y : Fin n, G.Adj x y ↔ A x y = 1) →
    2 ≤ q →
    n = (q + 1) * (q ^ 3 + 1) →
    (∀ x y : Fin n, A x y = 0 ∨ A x y = 1) →
    (∀ x : Fin n, A x x = 0) →
    (∀ x y : Fin n, A x y = A y x) →
    (∀ x y : Fin n,
      (∑ v : Fin n, A x v * A v y) + ((q : ℤ) ^ 2 - (q : ℤ) + 2) * A x y =
        ((q : ℤ) - 1) * ((q : ℤ) ^ 2 + 1) * (if x = y then 1 else 0) + ((q : ℤ) ^ 2 + 1)) →
    (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, A (σ x) (σ y) = A x y) → ∀ x : Fin n, σ x = x) →
    2 ≤ q ∧
    n = (q + 1) * (q ^ 3 + 1) ∧
    (∀ (f : G ≃g G) (v : Fin n), f v = v) ∧
    (∀ x : Fin n, {v : Fin n | G.Adj v x}.ncard = q * (q ^ 2 + 1)) ∧
    (∀ x y : Fin n, x ≠ y →
      (G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = q - 1) ∧
      (¬ G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = q ^ 2 + 1))

/-- Adjacent-pair star-triangle recognition for asymmetric locally-SRG Menon graphs. -/
def H2 : Prop :=
  ∀ {n : ℕ} (m : ℤ) (H : Fin n → Fin n → ℤ) (G : SimpleGraph (Fin n)),
    (∀ x y : Fin n, G.Adj x y ↔ H x y = -1) →
    m ≠ 0 →
    (n : ℤ) = 16 * m ^ 2 →
    (∀ x y : Fin n, H x y = 1 ∨ H x y = -1) →
    (∀ x : Fin n, H x x = 1) →
    (∀ x y : Fin n, H x y = H y x) →
    (∀ x : Fin n, ∑ v : Fin n, H x v = 4 * m) →
    (∀ x y : Fin n, x ≠ y → ∑ v : Fin n, H x v * H y v = 0) →
    (∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
      H x y = -1 → H y z = -1 →
      ∑ v : Fin n, H x v * H y v * H z v = 4 * m * H x z) →
    (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, H (σ x) (σ y) = H x y) → ∀ x : Fin n, σ x = x) →
    (∀ (f : G ≃g G) (v : Fin n), f v = v) ∧
    m ≠ 0 ∧
    (n : ℤ) = 16 * m ^ 2 ∧
    (∀ x : Fin n, ({v : Fin n | G.Adj v x}.ncard : ℤ) = 8 * m ^ 2 - 2 * m) ∧
    (∀ x y : Fin n, x ≠ y →
      ({v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard : ℤ) = 4 * m ^ 2 - 2 * m) ∧
    (∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
      G.Adj x y → G.Adj y z → G.Adj x z →
      ({v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard : ℤ) = 2 * m ^ 2 - m) ∧
    (∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
      G.Adj x y → G.Adj y z → ¬ G.Adj x z →
      ({v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard : ℤ) = 2 * m ^ 2 - 2 * m)

/-- Existence of an asymmetric `GQ(q, q^2)` adjacency matrix or an asymmetric locally-SRG Menon Hadamard matrix. -/
def H3 : Prop :=
  (∃ (n q : ℕ) (A : Fin n → Fin n → ℤ),
    2 ≤ q ∧
    n = (q + 1) * (q ^ 3 + 1) ∧
    (∀ x y : Fin n, A x y = 0 ∨ A x y = 1) ∧
    (∀ x : Fin n, A x x = 0) ∧
    (∀ x y : Fin n, A x y = A y x) ∧
    (∀ x y : Fin n,
      (∑ v : Fin n, A x v * A v y) + ((q : ℤ) ^ 2 - (q : ℤ) + 2) * A x y =
        ((q : ℤ) - 1) * ((q : ℤ) ^ 2 + 1) * (if x = y then 1 else 0) + ((q : ℤ) ^ 2 + 1)) ∧
    (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, A (σ x) (σ y) = A x y) → ∀ x : Fin n, σ x = x)) ∨
  (∃ (n : ℕ) (m : ℤ) (H : Fin n → Fin n → ℤ),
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
    (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, H (σ x) (σ y) = H x y) → ∀ x : Fin n, σ x = x))

theorem main : H1 → H2 → H3 → OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1.H3 := by
  rintro h1 h2 (⟨n, q, A, hq, hn, h01, hdiag, hsym, hmat, hasym⟩ |
    ⟨n, m, H, hm, hn, hpm, hdiag, hsym, hrow, horth, hst, hasym⟩)
  · let G : SimpleGraph (Fin n) :=
      { Adj := fun x y => A x y = 1
        symm := ⟨fun x y h => by rw [← hsym x y]; exact h⟩
        loopless := ⟨fun x h => by rw [hdiag x] at h; omega⟩ }
    exact Or.inl ⟨n, q, G, h1 A G (fun _ _ => Iff.rfl) hq hn h01 hdiag hsym hmat hasym⟩
  · let G : SimpleGraph (Fin n) :=
      { Adj := fun x y => H x y = -1
        symm := ⟨fun x y h => by rw [← hsym x y]; exact h⟩
        loopless := ⟨fun x h => by rw [hdiag x] at h; omega⟩ }
    exact Or.inr ⟨n, m, G, h2 m H G (fun _ _ => Iff.rfl) hm hn hpm hdiag hsym hrow horth hst hasym⟩

end OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1
