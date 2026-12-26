import OMAReductions.R_mo_336798_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of asymmetric 3-isoregular graph existence (`mo-336798.R1.H3`)
to the two structural families of 3-isoregular graphs:
- Krein-tight strongly regular graphs (`q^2_{22} = 0`, including all `GQ(q, q^2)`), and
- Symmetric `+-1` Hadamard spin models (`n = 4 * r^2` satisfying the star-triangle relation).

We split the proof into three pieces:
- `H1`: Every Krein-tight strongly regular graph is 3-isoregular (via the integer zero-tensor identity).
- `H2`: Every symmetric `+-1` Hadamard spin model defines a 3-isoregular graph.
- `H3`: Existence of a nontrivial finite asymmetric graph in either family.
-/

namespace OMA.R_mo_336798_R1_H3_R1

/-- Every Krein-tight strongly regular graph is 3-isoregular. -/
def H1 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), 2 ≤ n →
    (∃ (k lam mu : ℕ) (r s : ℤ),
      0 < k ∧ 0 < mu ∧ s < (k : ℤ) ∧
      (lam : ℤ) - (mu : ℤ) = r + s ∧
      (mu : ℤ) - (k : ℤ) = r * s ∧
      ((k : ℤ) + s) * (r + 1) ^ 2 = (s + 1) * ((k : ℤ) + s + 2 * r * s) ∧
      (∀ x : Fin n, {v : Fin n | G.Adj v x}.ncard = k) ∧
      (∀ x y : Fin n, x ≠ y →
        (G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = lam) ∧
        (¬ G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = mu))) →
    (∃ k : ℕ, ∀ x : Fin n, {v : Fin n | G.Adj v x}.ncard = k) ∧
    (∃ lam mu : ℕ, ∀ x y : Fin n, x ≠ y →
      (G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = lam) ∧
      (¬ G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = mu)) ∧
    (∃ a0 a1 a2 a3 : ℕ, ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
      (¬ G.Adj x y ∧ ¬ G.Adj y z ∧ ¬ G.Adj x z →
        {v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard = a0) ∧
      (((G.Adj x y ∧ ¬ G.Adj y z ∧ ¬ G.Adj x z) ∨
        (¬ G.Adj x y ∧ G.Adj y z ∧ ¬ G.Adj x z) ∨
        (¬ G.Adj x y ∧ ¬ G.Adj y z ∧ G.Adj x z)) →
        {v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard = a1) ∧
      (((G.Adj x y ∧ G.Adj y z ∧ ¬ G.Adj x z) ∨
        (G.Adj x y ∧ ¬ G.Adj y z ∧ G.Adj x z) ∨
        (¬ G.Adj x y ∧ G.Adj y z ∧ G.Adj x z)) →
        {v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard = a2) ∧
      (G.Adj x y ∧ G.Adj y z ∧ G.Adj x z →
        {v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard = a3))

/-- Every symmetric `+-1` Hadamard spin model defines a 3-isoregular graph. -/
def H2 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), 2 ≤ n →
    (∃ (r : ℤ) (H : Fin n → Fin n → ℤ),
      (n : ℤ) = 4 * r ^ 2 ∧
      (∀ x y : Fin n, H x y = 1 ∨ H x y = -1) ∧
      (∀ x : Fin n, H x x = 1) ∧
      (∀ x y : Fin n, H x y = H y x) ∧
      (∀ x y : Fin n, G.Adj x y ↔ H x y = -1) ∧
      (∀ x : Fin n, ∑ y : Fin n, H x y = 2 * r) ∧
      (∀ x y : Fin n, ∑ w : Fin n, H x w * H y w = if x = y then (n : ℤ) else 0) ∧
      (∀ x y z : Fin n, ∑ w : Fin n, H x w * H y w * H z w = 2 * r * H x y * H y z * H z x)) →
    (∃ k : ℕ, ∀ x : Fin n, {v : Fin n | G.Adj v x}.ncard = k) ∧
    (∃ lam mu : ℕ, ∀ x y : Fin n, x ≠ y →
      (G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = lam) ∧
      (¬ G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = mu)) ∧
    (∃ a0 a1 a2 a3 : ℕ, ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
      (¬ G.Adj x y ∧ ¬ G.Adj y z ∧ ¬ G.Adj x z →
        {v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard = a0) ∧
      (((G.Adj x y ∧ ¬ G.Adj y z ∧ ¬ G.Adj x z) ∨
        (¬ G.Adj x y ∧ G.Adj y z ∧ ¬ G.Adj x z) ∨
        (¬ G.Adj x y ∧ ¬ G.Adj y z ∧ G.Adj x z)) →
        {v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard = a1) ∧
      (((G.Adj x y ∧ G.Adj y z ∧ ¬ G.Adj x z) ∨
        (G.Adj x y ∧ ¬ G.Adj y z ∧ G.Adj x z) ∨
        (¬ G.Adj x y ∧ G.Adj y z ∧ G.Adj x z)) →
        {v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard = a2) ∧
      (G.Adj x y ∧ G.Adj y z ∧ G.Adj x z →
        {v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard = a3))

/-- Existence of a nontrivial finite asymmetric Krein-tight SRG or Hadamard spin model. -/
def H3 : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    2 ≤ n ∧ (∀ (f : G ≃g G) (v : Fin n), f v = v) ∧
    ((∃ (k lam mu : ℕ) (r s : ℤ),
        0 < k ∧ 0 < mu ∧ s < (k : ℤ) ∧
        (lam : ℤ) - (mu : ℤ) = r + s ∧
        (mu : ℤ) - (k : ℤ) = r * s ∧
        ((k : ℤ) + s) * (r + 1) ^ 2 = (s + 1) * ((k : ℤ) + s + 2 * r * s) ∧
        (∀ x : Fin n, {v : Fin n | G.Adj v x}.ncard = k) ∧
        (∀ x y : Fin n, x ≠ y →
          (G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = lam) ∧
          (¬ G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = mu))) ∨
     (∃ (r : ℤ) (H : Fin n → Fin n → ℤ),
        (n : ℤ) = 4 * r ^ 2 ∧
        (∀ x y : Fin n, H x y = 1 ∨ H x y = -1) ∧
        (∀ x : Fin n, H x x = 1) ∧
        (∀ x y : Fin n, H x y = H y x) ∧
        (∀ x y : Fin n, G.Adj x y ↔ H x y = -1) ∧
        (∀ x : Fin n, ∑ y : Fin n, H x y = 2 * r) ∧
        (∀ x y : Fin n, ∑ w : Fin n, H x w * H y w = if x = y then (n : ℤ) else 0) ∧
        (∀ x y z : Fin n, ∑ w : Fin n, H x w * H y w * H z w = 2 * r * H x y * H y z * H z x)))

theorem main : H1 → H2 → H3 → OMA.R_mo_336798_R1.H3 := by
  rintro h1 h2 ⟨n, G, hn, hasym, h | h⟩
  · exact ⟨n, G, hn, hasym, h1 G hn h⟩
  · exact ⟨n, G, hn, hasym, h2 G hn h⟩

end OMA.R_mo_336798_R1_H3_R1
