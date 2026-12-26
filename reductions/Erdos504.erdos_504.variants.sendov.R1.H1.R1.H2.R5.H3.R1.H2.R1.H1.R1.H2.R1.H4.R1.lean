import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Two opposite pairs at slot 0: second split by the cell pairs

Reduction of Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R5.H3.R1.H2.R1.H1.R1.H2.R1.H4.  The cell pairs `i < j` and `i' < j'` of the two
opposite pairs are not adjacent cells.  This file splits the group once more by
the sum and the difference of the widths `j - i`, `j' - i'` and by the distance of the centres.
Each part is closed under the exchange of the pairs and under the reflection of the slots, so each
part has its own certificate list of the size that one proof file can hold.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1

def H1 : Prop :=
  ∀ {N : ℕ} (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool) (s₀ : Bool) (i₀ j₀ k₀ : ℕ),
    (∀ x y, x ≠ y → d x y < 2 * 17) →
    (∀ x y, x ≠ y → d y x + 17 = d x y ∨ d x y + 17 = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * 17 - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ 17 ∧ 2 ≤ v ∧ v ≤ 17 ∧ 2 ≤ w ∧ w ≤ 17) ∨
      (17 ≤ u ∧ u + 2 ≤ 2 * 17 ∧ 17 ≤ v ∧ v + 2 ≤ 2 * 17 ∧ 17 ≤ w ∧ w + 2 ≤ 2 * 17)) →
    (∀ x t, b x (t + 17) = !(b x t)) →
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
    (∀ (s : Bool) (i j k : ℕ), i < j → j < k → k < 8 → (s, i, j, k) ≠ (s₀, i₀, j₀, k₀) →
      ∃ x, b x 0 = s ∧ ∀ m ≤ 8,
      b x (2 * m + 1) = (s ^^ (decide (i < m) ^^ (decide (j < m) ^^ decide (k < m))))) →
    ∀ i j i' j' : ℕ, i < j → j < 7 → i' < j' → j' < 7 → (i, j) ≠ (i', j') →
      i + 1 < j ∧ i' + 1 < j' ∧ j - i + (j' - i') = 8 ∧ j + i' ≤ i + j' + 2 ∧ i + j' ≤ j + i' + 2 ∧ ¬(j + i' ≤ i + j' + 0 ∧ i + j' ≤ j + i' + 0) ∧ i + j ≤ i' + j' + 2 ∧ i' + j' ≤ i + j + 2 ∧ ¬(i + j ≤ i' + j' + 0 ∧ i' + j' ≤ i + j + 0) →
      (∀ s : Bool, ∃ x, b x 0 = s ∧ b x 1 = !s ∧
        ∀ q ≤ 7, b x (2 + 2 * q) = (!s ^^ (decide (i < q) ^^ decide (j < q)))) →
      (∀ s : Bool, ∃ x, b x 0 = s ∧ b x 1 = !s ∧
        ∀ q ≤ 7, b x (2 + 2 * q) = (!s ^^ (decide (i' < q) ^^ decide (j' < q)))) →
    False

def H2 : Prop :=
  ∀ {N : ℕ} (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool) (s₀ : Bool) (i₀ j₀ k₀ : ℕ),
    (∀ x y, x ≠ y → d x y < 2 * 17) →
    (∀ x y, x ≠ y → d y x + 17 = d x y ∨ d x y + 17 = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * 17 - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ 17 ∧ 2 ≤ v ∧ v ≤ 17 ∧ 2 ≤ w ∧ w ≤ 17) ∨
      (17 ≤ u ∧ u + 2 ≤ 2 * 17 ∧ 17 ≤ v ∧ v + 2 ≤ 2 * 17 ∧ 17 ≤ w ∧ w + 2 ≤ 2 * 17)) →
    (∀ x t, b x (t + 17) = !(b x t)) →
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
    (∀ (s : Bool) (i j k : ℕ), i < j → j < k → k < 8 → (s, i, j, k) ≠ (s₀, i₀, j₀, k₀) →
      ∃ x, b x 0 = s ∧ ∀ m ≤ 8,
      b x (2 * m + 1) = (s ^^ (decide (i < m) ^^ (decide (j < m) ^^ decide (k < m))))) →
    ∀ i j i' j' : ℕ, i < j → j < 7 → i' < j' → j' < 7 → (i, j) ≠ (i', j') →
      i + 1 < j ∧ i' + 1 < j' ∧ j - i + (j' - i') = 8 ∧ i + j ≤ i' + j' + 3 ∧ i' + j' ≤ i + j + 3 ∧
      ¬(j + i' ≤ i + j' + 2 ∧ i + j' ≤ j + i' + 2 ∧ ¬(j + i' ≤ i + j' + 0 ∧ i + j' ≤ j + i' + 0) ∧ i + j ≤ i' + j' + 2 ∧ i' + j' ≤ i + j + 2 ∧ ¬(i + j ≤ i' + j' + 0 ∧ i' + j' ≤ i + j + 0)) →
      (∀ s : Bool, ∃ x, b x 0 = s ∧ b x 1 = !s ∧
        ∀ q ≤ 7, b x (2 + 2 * q) = (!s ^^ (decide (i < q) ^^ decide (j < q)))) →
      (∀ s : Bool, ∃ x, b x 0 = s ∧ b x 1 = !s ∧
        ∀ q ≤ 7, b x (2 + 2 * q) = (!s ^^ (decide (i' < q) ^^ decide (j' < q)))) →
    False

def H3 : Prop :=
  ∀ {N : ℕ} (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool) (s₀ : Bool) (i₀ j₀ k₀ : ℕ),
    (∀ x y, x ≠ y → d x y < 2 * 17) →
    (∀ x y, x ≠ y → d y x + 17 = d x y ∨ d x y + 17 = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * 17 - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ 17 ∧ 2 ≤ v ∧ v ≤ 17 ∧ 2 ≤ w ∧ w ≤ 17) ∨
      (17 ≤ u ∧ u + 2 ≤ 2 * 17 ∧ 17 ≤ v ∧ v + 2 ≤ 2 * 17 ∧ 17 ≤ w ∧ w + 2 ≤ 2 * 17)) →
    (∀ x t, b x (t + 17) = !(b x t)) →
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
    (∀ (s : Bool) (i j k : ℕ), i < j → j < k → k < 8 → (s, i, j, k) ≠ (s₀, i₀, j₀, k₀) →
      ∃ x, b x 0 = s ∧ ∀ m ≤ 8,
      b x (2 * m + 1) = (s ^^ (decide (i < m) ^^ (decide (j < m) ^^ decide (k < m))))) →
    ∀ i j i' j' : ℕ, i < j → j < 7 → i' < j' → j' < 7 → (i, j) ≠ (i', j') →
      i + 1 < j ∧ i' + 1 < j' ∧ (j - i + (j' - i') = 8 ∧ ¬(i + j ≤ i' + j' + 3 ∧ i' + j' ≤ i + j + 3) ∨ 10 ≤ j - i + (j' - i')) →
      (∀ s : Bool, ∃ x, b x 0 = s ∧ b x 1 = !s ∧
        ∀ q ≤ 7, b x (2 + 2 * q) = (!s ^^ (decide (i < q) ^^ decide (j < q)))) →
      (∀ s : Bool, ∃ x, b x 0 = s ∧ b x 1 = !s ∧
        ∀ q ≤ 7, b x (2 + 2 * q) = (!s ^^ (decide (i' < q) ^^ decide (j' < q)))) →
    False

def H4 : Prop :=
  ∀ {N : ℕ} (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool) (s₀ : Bool) (i₀ j₀ k₀ : ℕ),
    (∀ x y, x ≠ y → d x y < 2 * 17) →
    (∀ x y, x ≠ y → d y x + 17 = d x y ∨ d x y + 17 = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * 17 - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ 17 ∧ 2 ≤ v ∧ v ≤ 17 ∧ 2 ≤ w ∧ w ≤ 17) ∨
      (17 ≤ u ∧ u + 2 ≤ 2 * 17 ∧ 17 ≤ v ∧ v + 2 ≤ 2 * 17 ∧ 17 ≤ w ∧ w + 2 ≤ 2 * 17)) →
    (∀ x t, b x (t + 17) = !(b x t)) →
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
    (∀ (s : Bool) (i j k : ℕ), i < j → j < k → k < 8 → (s, i, j, k) ≠ (s₀, i₀, j₀, k₀) →
      ∃ x, b x 0 = s ∧ ∀ m ≤ 8,
      b x (2 * m + 1) = (s ^^ (decide (i < m) ^^ (decide (j < m) ^^ decide (k < m))))) →
    ∀ i j i' j' : ℕ, i < j → j < 7 → i' < j' → j' < 7 → (i, j) ≠ (i', j') →
      i + 1 < j ∧ i' + 1 < j' ∧ j - i + (j' - i') = 9 →
      (∀ s : Bool, ∃ x, b x 0 = s ∧ b x 1 = !s ∧
        ∀ q ≤ 7, b x (2 + 2 * q) = (!s ^^ (decide (i < q) ^^ decide (j < q)))) →
      (∀ s : Bool, ∃ x, b x 0 = s ∧ b x 1 = !s ∧
        ∀ q ≤ 7, b x (2 + 2 * q) = (!s ^^ (decide (i' < q) ^^ decide (j' < q)))) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 N d b s₀ i₀ j₀ k₀ bd rev tri anti isl fit pres
  intro i j i' j' hij hj hij' hj' ne hc sp sp'
  have hs : (i + 1 < j ∧ i' + 1 < j' ∧ j - i + (j' - i') = 8 ∧ j + i' ≤ i + j' + 2 ∧ i + j' ≤ j + i' + 2 ∧ ¬(j + i' ≤ i + j' + 0 ∧ i + j' ≤ j + i' + 0) ∧ i + j ≤ i' + j' + 2 ∧ i' + j' ≤ i + j + 2 ∧ ¬(i + j ≤ i' + j' + 0 ∧ i' + j' ≤ i + j + 0)) ∨
      (i + 1 < j ∧ i' + 1 < j' ∧ j - i + (j' - i') = 8 ∧ i + j ≤ i' + j' + 3 ∧ i' + j' ≤ i + j + 3 ∧
      ¬(j + i' ≤ i + j' + 2 ∧ i + j' ≤ j + i' + 2 ∧ ¬(j + i' ≤ i + j' + 0 ∧ i + j' ≤ j + i' + 0) ∧ i + j ≤ i' + j' + 2 ∧ i' + j' ≤ i + j + 2 ∧ ¬(i + j ≤ i' + j' + 0 ∧ i' + j' ≤ i + j + 0))) ∨
      (i + 1 < j ∧ i' + 1 < j' ∧ (j - i + (j' - i') = 8 ∧ ¬(i + j ≤ i' + j' + 3 ∧ i' + j' ≤ i + j + 3) ∨ 10 ≤ j - i + (j' - i'))) ∨
      (i + 1 < j ∧ i' + 1 < j' ∧ j - i + (j' - i') = 9) := by
    omega
  rcases hs with h | h | h | h
  · exact h1 d b s₀ i₀ j₀ k₀ bd rev tri anti isl fit pres i j i' j' hij hj hij' hj' ne h sp sp'
  · exact h2 d b s₀ i₀ j₀ k₀ bd rev tri anti isl fit pres i j i' j' hij hj hij' hj' ne h sp sp'
  · exact h3 d b s₀ i₀ j₀ k₀ bd rev tri anti isl fit pres i j i' j' hij hj hij' hj' ne h sp sp'
  · exact h4 d b s₀ i₀ j₀ k₀ bd rev tri anti isl fit pres i j i' j' hij hj hij' hj' ne h sp sp'

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
