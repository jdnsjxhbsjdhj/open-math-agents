import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Two opposite pairs and one empty class: nine positions of a pair, and one sign

Reduction of Erdos504.erdos_504.variants.sendov.R1.H1.R2.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H3.
The empty class has a sign and the cells a < b < c.  Two different opposite pairs are near it, and all other classes near one of
the two pairs have points.

* H1 is about one pair (i, j) only.  Its position is one of nine:
  center: (a, b), (a, c-1), (b-1, c-1);
  outer: (a-1, b), (a, b-1), (a, c), (a-1, c-1), (b, c-1), (b-1, c).
  So the third cell of the empty class is the only free cell, and a contraction to at most 13 cells is sufficient.
* H2: not two pairs in center position.
* H3: not one pair in center position and one pair in outer position.
* H4: not two pairs in outer position.  For n = 5, 6 (all cases) and n = 8 (cells 1, 3, 5) one late or early change that the
  two pairs force in opposite ways gives the contradiction.

Evidence (SAT solver).  H1: all cases up to symmetry for n = 5, .., 8, the pair (1, 4) for n = 9,
and the pair (2, 6) for n = 10.  H2, H3, H4: all cases of the
parent statement for n = 5, 6, 7, and 21 sampled cases for n = 9.
Proved here for every n: the sign of the empty class can be taken as true (negation of all words, which turns all
directions by a half turn and exchanges the two points of an opposite pair), and the case split.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1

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
    let near (i j u v : ℕ) := ({u, v} : Finset ℕ) ⊆ {i, i + 1, j, j + 1}
    ∀ i j, i < j → j < n - 2 → ∀ a c e, a < c → c < e → e < n - 1 → (∀ x, ¬ W x true a c e) →
    (near i j a c ∨ near i j a e ∨ near i j c e) →
    (∀ s u v k, u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v → near i j u v →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, c, e}) → ∃ x, W x s u v k) →
    ∀ x y, (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m))) →
    let C (i j : ℕ) := (i = a ∧ j = c) ∨ (i = a ∧ j + 1 = e) ∨ (i + 1 = c ∧ j + 1 = e)
    let O (i j : ℕ) := (i + 1 = a ∧ j = c) ∨ (i = a ∧ j + 1 = c) ∨ (i = a ∧ j = e) ∨
      (i + 1 = a ∧ j + 1 = e) ∨ (i = c ∧ j + 1 = e) ∨ (i + 1 = c ∧ j = e)
    C i j ∨ O i j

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
    let near (i j u v : ℕ) := ({u, v} : Finset ℕ) ⊆ {i, i + 1, j, j + 1}
    ∀ i j i' j', i < j → j < n - 2 → i' < j' → j' < n - 2 → ∀ a c e, a < c → c < e → e < n - 1 → (∀ x, ¬ W x true a c e) →
    (∀ s u v k, u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v → (near i j u v ∨ near i' j' u v) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, c, e}) → ∃ x, W x s u v k) →
    let C (i j : ℕ) := (i = a ∧ j = c) ∨ (i = a ∧ j + 1 = e) ∨ (i + 1 = c ∧ j + 1 = e)
    C i j → C i' j' → (i, j) ≠ (i', j') →
    ∀ x y x' y', (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m))) →
      ¬ (b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (i' < m) ^^ decide (j' < m)) ∧
        b y' (2 * m + 2) = !(decide (i' < m) ^^ decide (j' < m)))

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
    let near (i j u v : ℕ) := ({u, v} : Finset ℕ) ⊆ {i, i + 1, j, j + 1}
    ∀ i j i' j', i < j → j < n - 2 → i' < j' → j' < n - 2 → ∀ a c e, a < c → c < e → e < n - 1 → (∀ x, ¬ W x true a c e) →
    (∀ s u v k, u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v → (near i j u v ∨ near i' j' u v) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, c, e}) → ∃ x, W x s u v k) →
    let C (i j : ℕ) := (i = a ∧ j = c) ∨ (i = a ∧ j + 1 = e) ∨ (i + 1 = c ∧ j + 1 = e)
    let O (i j : ℕ) := (i + 1 = a ∧ j = c) ∨ (i = a ∧ j + 1 = c) ∨ (i = a ∧ j = e) ∨
      (i + 1 = a ∧ j + 1 = e) ∨ (i = c ∧ j + 1 = e) ∨ (i + 1 = c ∧ j = e)
    C i j → O i' j' → ¬ C i' j' →
    ∀ x y x' y', (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m))) →
      ¬ (b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (i' < m) ^^ decide (j' < m)) ∧
        b y' (2 * m + 2) = !(decide (i' < m) ^^ decide (j' < m)))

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
    let near (i j u v : ℕ) := ({u, v} : Finset ℕ) ⊆ {i, i + 1, j, j + 1}
    ∀ i j i' j', i < j → j < n - 2 → i' < j' → j' < n - 2 → ∀ a c e, a < c → c < e → e < n - 1 → (∀ x, ¬ W x true a c e) →
    (∀ s u v k, u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v → (near i j u v ∨ near i' j' u v) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, c, e}) → ∃ x, W x s u v k) →
    let O (i j : ℕ) := (i + 1 = a ∧ j = c) ∨ (i = a ∧ j + 1 = c) ∨ (i = a ∧ j = e) ∨
      (i + 1 = a ∧ j + 1 = e) ∨ (i = c ∧ j + 1 = e) ∨ (i + 1 = c ∧ j = e)
    O i j → O i' j' → (i, j) ≠ (i', j') →
    ∀ x y x' y', (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m))) →
      ¬ (b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (i' < m) ^^ decide (j' < m)) ∧
        b y' (2 * m + 2) = !(decide (i' < m) ^^ decide (j' < m)))

/-- The parent statement for an empty class with the sign `true`. -/
lemma core (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) {n N : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
    (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    (tri : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * (2 * n - 1) - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ (2 * n - 1) ∧ 2 ≤ v ∧ v ≤ (2 * n - 1) ∧ 2 ≤ w ∧ w ≤ (2 * n - 1)) ∨
      ((2 * n - 1) ≤ u ∧ u + 2 ≤ 2 * (2 * n - 1) ∧ (2 * n - 1) ≤ v ∧ v + 2 ≤ 2 * (2 * n - 1) ∧
        (2 * n - 1) ≤ w ∧ w + 2 ≤ 2 * (2 * n - 1)))
    (anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t))
    (isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    (gr : ∀ x, ((Finset.range (2 * n - 1)).filter (fun t => b x t ≠ b x (t + 1))).card = 3)
    (i j i' j' : ℕ) (hij : i < j) (hj : j < n - 2) (hij' : i' < j') (hj' : j' < n - 2) (hne : (i, j) ≠ (i', j'))
    (u₀ v₀ w₀ : ℕ) (e1 : u₀ < v₀) (e2 : v₀ < w₀) (e3 : w₀ < n - 1)
    (hem : ∀ x, ¬ (b x 0 = true ∧ ∀ m ≤ n - 1,
      b x (2 * m + 1) = (true ^^ (decide (u₀ < m) ^^ (decide (v₀ < m) ^^ decide (w₀ < m))))))
    (n1 : ({u₀, v₀} : Finset ℕ) ⊆ {i, i + 1, j, j + 1} ∨ ({u₀, w₀} : Finset ℕ) ⊆ {i, i + 1, j, j + 1} ∨
      ({v₀, w₀} : Finset ℕ) ⊆ {i, i + 1, j, j + 1})
    (n2 : ({u₀, v₀} : Finset ℕ) ⊆ {i', i' + 1, j', j' + 1} ∨ ({u₀, w₀} : Finset ℕ) ⊆ {i', i' + 1, j', j' + 1} ∨
      ({v₀, w₀} : Finset ℕ) ⊆ {i', i' + 1, j', j' + 1})
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {i, i + 1, j, j + 1} ∨ ({u, v} : Finset ℕ) ⊆ {i', i' + 1, j', j' + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {u₀, v₀, w₀}) → ∃ x, b x 0 = s ∧ ∀ m ≤ n - 1,
        b x (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m)))))
    (x y x' y' : Fin N)
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (i' < m) ^^ decide (j' < m)) ∧
        b y' (2 * m + 2) = !(decide (i' < m) ^^ decide (j' < m))) : False := by
  have t1 := h1 hn d b bd rev tri anti isl fit gr i j hij hj u₀ v₀ w₀ e1 e2 e3 hem n1
    (fun s u v k g1 g2 g3 g4 g5 g6 => full s u v k g1 g2 g3 g4 g5 (Or.inl g6)) x y hxy
  have t2 := h1 hn d b bd rev tri anti isl fit gr i' j' hij' hj' u₀ v₀ w₀ e1 e2 e3 hem n2
    (fun s u v k g1 g2 g3 g4 g5 g6 => full s u v k g1 g2 g3 g4 g5 (Or.inr g6)) x' y' hxy'
  have sw : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {i', i' + 1, j', j' + 1} ∨ ({u, v} : Finset ℕ) ⊆ {i, i + 1, j, j + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {u₀, v₀, w₀}) → ∃ x, b x 0 = s ∧ ∀ m ≤ n - 1,
        b x (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m)))) :=
    fun s u v k g1 g2 g3 g4 g5 g6 => full s u v k g1 g2 g3 g4 g5 g6.symm
  by_cases c1 : (i = u₀ ∧ j = v₀) ∨ (i = u₀ ∧ j + 1 = w₀) ∨ (i + 1 = v₀ ∧ j + 1 = w₀) <;>
    by_cases c2 : (i' = u₀ ∧ j' = v₀) ∨ (i' = u₀ ∧ j' + 1 = w₀) ∨ (i' + 1 = v₀ ∧ j' + 1 = w₀)
  · exact h2 hn d b bd rev tri anti isl fit gr i j i' j' hij hj hij' hj' u₀ v₀ w₀ e1 e2 e3 hem full c1 c2 hne
      x y x' y' hxy hxy'
  · exact h3 hn d b bd rev tri anti isl fit i j i' j' hij hj hij' hj' u₀ v₀ w₀ e1 e2 e3 hem full c1
      (t2.resolve_left c2) c2 x y x' y' hxy hxy'
  · exact h3 hn d b bd rev tri anti isl fit i' j' i j hij' hj' hij hj u₀ v₀ w₀ e1 e2 e3 hem sw c2
      (t1.resolve_left c1) c1 x' y' x y hxy' hxy
  · exact h4 hn d b bd rev tri anti isl fit i j i' j' hij hj hij' hj' u₀ v₀ w₀ e1 e2 e3 hem full
      (t1.resolve_left c1) (t2.resolve_left c2) hne x y x' y' hxy hxy'

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 n N hn d b K W bd rev tri anti isl fit gr i j i' j' hij hj hij' hj' hne near s₀ u₀ v₀ w₀ e1 e2 e3
    hem n1 n2 full x y x' y' hxy hxy'
  cases s₀ with
  | true =>
    exact core h1 h2 h3 h4 hn d b bd rev tri anti isl fit gr i j i' j' hij hj hij' hj' hne u₀ v₀ w₀ e1 e2 e3 hem n1 n2 full
      x y x' y' hxy hxy'
  | false =>
    have neg : ∀ (p : Fin N) (s : Bool) (u v k : ℕ),
        ((!(b p 0)) = s ∧ ∀ m ≤ n - 1, (!(b p (2 * m + 1))) =
          (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m))))) →
        (b p 0 = !s ∧ ∀ m ≤ n - 1, b p (2 * m + 1) =
          ((!s) ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m))))) := by
      intro p s u v k h
      refine ⟨by rw [← h.1, Bool.not_not], fun m hm => ?_⟩
      rw [Bool.not_xor, ← h.2 m hm, Bool.not_not]
    have opp : ∀ (i j : ℕ) (x y : Fin N), (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
        ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
          b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m))) →
        ((!(b y 0)) = true ∧ (!(b y 1)) = false ∧ (!(b x 0)) = false ∧ (!(b x 1)) = true ∧
        ∀ m ≤ n - 2, (!(b y (2 * m + 2))) = (decide (i < m) ^^ decide (j < m)) ∧
          (!(b x (2 * m + 2))) = !(decide (i < m) ^^ decide (j < m))) := by
      rintro i j x y ⟨x0, x1, y0, y1, hw⟩
      refine ⟨by rw [y0]; rfl, by rw [y1]; rfl, by rw [x0]; rfl, by rw [x1]; rfl, fun m hm => ⟨?_, ?_⟩⟩
      · rw [(hw m hm).2, Bool.not_not]
      · rw [(hw m hm).1]
    refine core h1 h2 h3 h4 hn (fun x y => d y x) (fun x t => !(b x t)) (fun x y h => bd y x h.symm)
      (fun x y h => rev y x h.symm) ?_ ?_ ?_ ?_ ?_ i j i' j' hij hj hij' hj' hne u₀ v₀ w₀ e1 e2 e3
      (fun x h => hem x (neg x true _ _ _ h)) n1 n2 ?_ y x y' x' (opp i j x y hxy) (opp i' j' x' y' hxy')
    · intro x y z h1 h2 h3
      have a1 := bd x y h1
      have a2 := bd y z h2
      have a3 := bd z x h3.symm
      have b1 := bd y x h1.symm
      have b2 := bd z y h2.symm
      have b3 := bd x z h3
      have c1 := rev x y h1
      have c2 := rev y z h2
      have c3 := rev z x h3.symm
      have t := tri x y z h1 h2 h3
      dsimp only at t ⊢
      have e : ∀ p q p' q', p < 2 * (2 * n - 1) → q < 2 * (2 * n - 1) →
          p' < 2 * (2 * n - 1) → q' < 2 * (2 * n - 1) →
          (p' + (2 * n - 1) = p ∨ p + (2 * n - 1) = p') → (q' + (2 * n - 1) = q ∨ q + (2 * n - 1) = q') →
          (if p' ≤ q' then q' - p' else q' + 2 * (2 * n - 1) - p')
            = (if p ≤ q then q - p else q + 2 * (2 * n - 1) - p) := by
        intro p q p' q' h1 h2 h3 h4 h5 h6
        split_ifs <;> omega
      rw [e _ _ _ _ a1 a2 b1 b2 c1 c2, e _ _ _ _ a2 a3 b2 b3 c2 c3, e _ _ _ _ a3 a1 b3 b1 c3 c1]
      exact t
    · intro x t
      show (!(b x (t + (2 * n - 1)))) = !(!(b x t))
      rw [anti]
    · intro x t h
      have := isl x t (fun h' => h (by simp only [h']))
      show (!(b x (t + 1))) = !(b x (t + 2))
      rw [this]
    · intro x y h
      obtain ⟨f1, f2⟩ := fit x y h
      show (!(b x (d y x))) = true ∧ (!(b x (d y x + 1))) = true
      rcases rev x y h with r | r
      · rw [← r, anti] at f1
        rw [← r, show d y x + (2 * n - 1) + 1 = d y x + 1 + (2 * n - 1) by ring, anti] at f2
        exact ⟨f1, f2⟩
      · rw [← r, anti, show d x y + (2 * n - 1) + 1 = d x y + 1 + (2 * n - 1) by ring, anti, f1, f2]
        exact ⟨rfl, rfl⟩
    · intro x
      rw [← gr x]
      refine congrArg Finset.card (Finset.filter_congr (fun t _ => ?_))
      cases b x t <;> cases b x (t + 1) <;> decide
    · intro s u v k g1 g2 g3 g4 g5 g6 g7
      obtain ⟨x, hx, hh⟩ := full (!s) u v k g1 g2 g3 g4 g5 g6 (fun h => g7 ⟨by simpa using h.1, h.2⟩)
      refine ⟨x, ?_, fun m hm => ?_⟩
      · show (!(b x 0)) = s
        rw [hx, Bool.not_not]
      · show (!(b x (2 * m + 1))) = _
        rw [hh m hm, Bool.not_xor, Bool.not_not]

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1
