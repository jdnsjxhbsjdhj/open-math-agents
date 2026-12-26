import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- The two cases use separate certificates to keep each check small.
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1

def H1 : Prop :=
  ∀ {n N : ℕ}, 10 ≤ n → ∀ (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool),
    let K := 2 * n - 1
    let W (p : Fin N) (s : Bool) (u v k : ℕ) : Prop := b p 0 = s ∧ ∀ m ≤ n - 1,
      b p (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m))))
    (∀ x y, x ≠ y → d x y < 2 * K) →
    (∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * K - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ K ∧ 2 ≤ v ∧ v ≤ K ∧ 2 ≤ w ∧ w ≤ K) ∨
      (K ≤ u ∧ u + 2 ≤ 2 * K ∧ K ≤ v ∧ v + 2 ≤ 2 * K ∧ K ≤ w ∧ w + 2 ≤ 2 * K)) →
    (∀ x t, b x (t + K) = !(b x t)) →
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
    (∀ x, ((Finset.range K).filter (fun t => b x t ≠ b x (t + 1))).card = 3) →
    ∀ i j, i + 1 < j → j < n - 2 → i = 0 →
    (∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (u = i ∨ u = i + 1 ∨ u = j ∨ u = j + 1) → (v = i ∨ v = i + 1 ∨ v = j ∨ v = j + 1) → ∃ x, W x s u v k) → ∀ x y,
    (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m))) →
    (∀ s k p, k < n - 1 → k ≠ i → k ≠ i + 1 → k ≠ j → k ≠ j + 1 →
      (W p s i (j + 1) k → (b p (2 * k + 2) = b p (2 * k + 1) ↔ s = true)) ∧
      (W p s (i + 1) j k → (b p (2 * k + 2) = b p (2 * k + 1) ↔ s = false))) →
    False

def H2 : Prop :=
  ∀ {n N : ℕ}, 10 ≤ n → ∀ (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool),
    let K := 2 * n - 1
    let W (p : Fin N) (s : Bool) (u v k : ℕ) : Prop := b p 0 = s ∧ ∀ m ≤ n - 1,
      b p (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m))))
    (∀ x y, x ≠ y → d x y < 2 * K) →
    (∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * K - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ K ∧ 2 ≤ v ∧ v ≤ K ∧ 2 ≤ w ∧ w ≤ K) ∨
      (K ≤ u ∧ u + 2 ≤ 2 * K ∧ K ≤ v ∧ v + 2 ≤ 2 * K ∧ K ≤ w ∧ w + 2 ≤ 2 * K)) →
    (∀ x t, b x (t + K) = !(b x t)) →
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
    (∀ x, ((Finset.range K).filter (fun t => b x t ≠ b x (t + 1))).card = 3) →
    ∀ i j, i + 1 < j → j < n - 2 → i = 1 →
    (∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (u = i ∨ u = i + 1 ∨ u = j ∨ u = j + 1) → (v = i ∨ v = i + 1 ∨ v = j ∨ v = j + 1) → ∃ x, W x s u v k) → ∀ x y,
    (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m))) →
    (∀ s k p, k < n - 1 → k ≠ i → k ≠ i + 1 → k ≠ j → k ≠ j + 1 →
      (W p s i (j + 1) k → (b p (2 * k + 2) = b p (2 * k + 1) ↔ s = true)) ∧
      (W p s (i + 1) j k → (b p (2 * k + 2) = b p (2 * k + 1) ↔ s = false))) →
    False

def H3 : Prop :=
  ∀ {n N : ℕ}, 10 ≤ n → ∀ (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool),
    let K := 2 * n - 1
    let W (p : Fin N) (s : Bool) (u v k : ℕ) : Prop := b p 0 = s ∧ ∀ m ≤ n - 1,
      b p (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m))))
    (∀ x y, x ≠ y → d x y < 2 * K) →
    (∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * K - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ K ∧ 2 ≤ v ∧ v ≤ K ∧ 2 ≤ w ∧ w ≤ K) ∨
      (K ≤ u ∧ u + 2 ≤ 2 * K ∧ K ≤ v ∧ v + 2 ≤ 2 * K ∧ K ≤ w ∧ w + 2 ≤ 2 * K)) →
    (∀ x t, b x (t + K) = !(b x t)) →
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
    (∀ x, ((Finset.range K).filter (fun t => b x t ≠ b x (t + 1))).card = 3) →
    ∀ i j, i + 1 < j → j < n - 2 → (2 ≤ i ∧ j ≤ i + 3) →
    (∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (u = i ∨ u = i + 1 ∨ u = j ∨ u = j + 1) → (v = i ∨ v = i + 1 ∨ v = j ∨ v = j + 1) → ∃ x, W x s u v k) → ∀ x y,
    (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m))) →
    (∀ s k p, k < n - 1 → k ≠ i → k ≠ i + 1 → k ≠ j → k ≠ j + 1 →
      (W p s i (j + 1) k → (b p (2 * k + 2) = b p (2 * k + 1) ↔ s = true)) ∧
      (W p s (i + 1) j k → (b p (2 * k + 2) = b p (2 * k + 1) ↔ s = false))) →
    False

def H4 : Prop :=
  ∀ {n N : ℕ}, 10 ≤ n → ∀ (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool),
    let K := 2 * n - 1
    let W (p : Fin N) (s : Bool) (u v k : ℕ) : Prop := b p 0 = s ∧ ∀ m ≤ n - 1,
      b p (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m))))
    (∀ x y, x ≠ y → d x y < 2 * K) →
    (∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * K - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ K ∧ 2 ≤ v ∧ v ≤ K ∧ 2 ≤ w ∧ w ≤ K) ∨
      (K ≤ u ∧ u + 2 ≤ 2 * K ∧ K ≤ v ∧ v + 2 ≤ 2 * K ∧ K ≤ w ∧ w + 2 ≤ 2 * K)) →
    (∀ x t, b x (t + K) = !(b x t)) →
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
    (∀ x, ((Finset.range K).filter (fun t => b x t ≠ b x (t + 1))).card = 3) →
    ∀ i j, i + 1 < j → j < n - 2 → (2 ≤ i ∧ i + 4 ≤ j) →
    (∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (u = i ∨ u = i + 1 ∨ u = j ∨ u = j + 1) → (v = i ∨ v = i + 1 ∨ v = j ∨ v = j + 1) → ∃ x, W x s u v k) → ∀ x y,
    (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m))) →
    (∀ s k p, k < n - 1 → k ≠ i → k ≠ i + 1 → k ≠ j → k ≠ j + 1 →
      (W p s i (j + 1) k → (b p (2 * k + 2) = b p (2 * k + 1) ↔ s = true)) ∧
      (W p s (i + 1) j k → (b p (2 * k + 2) = b p (2 * k + 1) ↔ s = false))) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 n N hn d b K W bd rev tri anti isl fit gr i j hij hj full x y hxy hc
  rcases (show i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ j ≤ i + 3) ∨ (2 ≤ i ∧ i + 4 ≤ j) by omega)
    with hi | hi | hi | hi
  · exact h1 hn d b bd rev tri anti isl fit gr i j hij hj hi full x y hxy hc
  · exact h2 hn d b bd rev tri anti isl fit gr i j hij hj hi full x y hxy hc
  · exact h3 hn d b bd rev tri anti isl fit gr i j hij hj hi full x y hxy hc
  · exact h4 hn d b bd rev tri anti isl fit gr i j hij hj hi full x y hxy hc

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
