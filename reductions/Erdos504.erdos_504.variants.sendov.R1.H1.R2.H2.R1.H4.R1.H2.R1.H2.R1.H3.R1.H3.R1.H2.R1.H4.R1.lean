import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
Split the separated center-position opposite-pairs case (a + 1 < c, c + 1 < e, e < n - 1;
pairs (a, c) and (c - 1, e - 1); empty class (true, a, c, e)) using tick reflection symmetry
(a, c, e) -> (n - 2 - e, n - 2 - c, n - 2 - a), which preserves the statement and enforces
c - a <= e - c (and when c = a + 2 and e = c + 2, also a <= n - 2 - e):
- H1: c = a + 2, e = c + 2, and a <= n - 2 - e (3 small layouts, all pure SAC UNSAT)
- H2: c = a + 2 and (e = c + 3 or e = c + 4) (narrow right-middle gap)
- H3: c = a + 2 and c + 4 < e (wide right-middle gap)
- H4: a + 2 < c and c - a <= e - c (both middle gaps at least 1)
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1

open OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
  (per2 refl_eval not_xor3 xor3_rot refl_W refl_pair set3_refl near_refl reflect_cfg)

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
    ∀ a c e, c = a + 2 → e = c + 2 → a ≤ n - 2 - e → e < n - 1 → (∀ x, ¬ W x true a c e) →
    (∀ s u v k, u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (near a c u v ∨ near (c - 1) (e - 1) u v) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, c, e}) → ∃ x, W x s u v k) →
    ∀ x y x' y', (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (c < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (c < m))) →
      ¬ (b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (c - 1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (c - 1 < m) ^^ decide (e - 1 < m)))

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
    ∀ a c e, c = a + 2 → (e = c + 3 ∨ e = c + 4) → e < n - 1 → (∀ x, ¬ W x true a c e) →
    (∀ s u v k, u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (near a c u v ∨ near (c - 1) (e - 1) u v) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, c, e}) → ∃ x, W x s u v k) →
    ∀ x y x' y', (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (c < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (c < m))) →
      ¬ (b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (c - 1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (c - 1 < m) ^^ decide (e - 1 < m)))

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
    let near (i j u v : ℕ) := ({u, v} : Finset ℕ) ⊆ {i, i + 1, j, j + 1}
    ∀ a c e, c = a + 2 → c + 4 < e → e < n - 1 → (∀ x, ¬ W x true a c e) →
    (∀ s u v k, u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (near a c u v ∨ near (c - 1) (e - 1) u v) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, c, e}) → ∃ x, W x s u v k) →
    ∀ x y x' y', (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (c < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (c < m))) →
      ¬ (b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (c - 1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (c - 1 < m) ^^ decide (e - 1 < m)))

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
    let near (i j u v : ℕ) := ({u, v} : Finset ℕ) ⊆ {i, i + 1, j, j + 1}
    ∀ a c e, a + 2 < c → c - a ≤ e - c → e < n - 1 → (∀ x, ¬ W x true a c e) →
    (∀ s u v k, u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (near a c u v ∨ near (c - 1) (e - 1) u v) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, c, e}) → ∃ x, W x s u v k) →
    ∀ x y x' y', (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (c < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (c < m))) →
      ¬ (b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (c - 1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (c - 1 < m) ^^ decide (e - 1 < m)))

lemma reflect_h4 {n N : ℕ} (hn : 10 ≤ n)
    (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (a c e : ℕ) (hac : a + 1 < c) (hce : c + 1 < e) (he : e < n - 1)
    (hem : ∀ x, ¬ (b x 0 = true ∧ ∀ m ≤ n - 1,
      b x (2 * m + 1) = (true ^^ (decide (a < m) ^^ (decide (c < m) ^^ decide (e < m))))))
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, c, c + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {c - 1, c - 1 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, c, e}) →
      ∃ x, b x 0 = s ∧ ∀ m ≤ n - 1,
        b x (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m)))))
    (x y x' y' : Fin N)
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (c < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (c < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (c - 1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (c - 1 < m) ^^ decide (e - 1 < m))) :
    let K := 2 * n - 1
    let d' (p q : Fin N) := if d p q = 0 then 0 else 2 * K - d p q
    let b' (p : Fin N) (t : ℕ) := b p (2 * K + 1 - t % (2 * K))
    let a' := n - 2 - e
    let c' := n - 2 - c
    let e' := n - 2 - a
    (∀ p q, p ≠ q → d' p q < 2 * K) ∧
    (∀ p q, p ≠ q → d' q p + K = d' p q ∨ d' p q + K = d' q p) ∧
    (∀ p q r, p ≠ q → q ≠ r → p ≠ r →
      let turn (s t : ℕ) := if s ≤ t then t - s else t + 2 * K - s
      let u := turn (d' p q) (d' q r)
      let v := turn (d' q r) (d' r p)
      let w := turn (d' r p) (d' p q)
      (2 ≤ u ∧ u ≤ K ∧ 2 ≤ v ∧ v ≤ K ∧ 2 ≤ w ∧ w ≤ K) ∨
      (K ≤ u ∧ u + 2 ≤ 2 * K ∧ K ≤ v ∧ v + 2 ≤ 2 * K ∧ K ≤ w ∧ w + 2 ≤ 2 * K)) ∧
    (∀ p t, b' p (t + K) = !(b' p t)) ∧
    (∀ p t, b' p t ≠ b' p (t + 1) → b' p (t + 1) = b' p (t + 2)) ∧
    (∀ p q, p ≠ q → b' p (d' p q) = true ∧ b' p (d' p q + 1) = true) ∧
    (∀ p, ((Finset.range K).filter (fun t => b' p t ≠ b' p (t + 1))).card = 3) ∧
    (∀ p, ¬ (b' p 0 = true ∧ ∀ m ≤ n - 1,
      b' p (2 * m + 1) = (true ^^ (decide (a' < m) ^^ (decide (c' < m) ^^ decide (e' < m)))))) ∧
    (∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a', a' + 1, c', c' + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {c' - 1, c' - 1 + 1, e' - 1, e' - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a', c', e'}) →
      ∃ p, b' p 0 = s ∧ ∀ m ≤ n - 1,
        b' p (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m))))) ∧
    (b' y' 0 = true ∧ b' y' 1 = false ∧ b' x' 0 = false ∧ b' x' 1 = true ∧
      ∀ m ≤ n - 2, b' y' (2 * m + 2) = (decide (a' < m) ^^ decide (c' < m)) ∧
        b' x' (2 * m + 2) = !(decide (a' < m) ^^ decide (c' < m))) ∧
    (b' y 0 = true ∧ b' y 1 = false ∧ b' x 0 = false ∧ b' x 1 = true ∧
      ∀ m ≤ n - 2, b' y (2 * m + 2) = (decide (c' - 1 < m) ^^ decide (e' - 1 < m)) ∧
        b' x (2 * m + 2) = !(decide (c' - 1 < m) ^^ decide (e' - 1 < m))) := by
  obtain ⟨bd', rev', tri', anti', isl', fit', gr'⟩ :=
    reflect_cfg hn d b bd rev tri anti isl fit gr
  have hK : 1 ≤ 2 * n - 1 := by omega
  have hem' : ∀ p, ¬ (b p (2 * (2 * n - 1) + 1 - 0 % (2 * (2 * n - 1))) = true ∧ ∀ m ≤ n - 1,
      b p (2 * (2 * n - 1) + 1 - (2 * m + 1) % (2 * (2 * n - 1))) =
        (true ^^ (decide (n - 2 - e < m) ^^ (decide (n - 2 - c < m) ^^ decide (n - 2 - a < m))))) := by
    intro p hp
    apply hem p
    refine ⟨?_, fun m hm => ?_⟩
    · have h0 := hp.2 0 (by omega)
      rw [refl_eval hK (anti p) 1 1 (by omega),
        show 2 * (2 * n - 1) * 1 + 1 - 1 = 0 + 2 * (2 * n - 1) by omega, per2 (anti p)] at h0
      simpa using h0
    · rcases Nat.eq_or_lt_of_le hm with rfl | hm'
      · have hb0 : b p 0 = true := by
          have h1 := hp.2 0 (by omega)
          rw [refl_eval hK (anti p) 1 1 (by omega),
            show 2 * (2 * n - 1) * 1 + 1 - 1 = 0 + 2 * (2 * n - 1) by omega, per2 (anti p)] at h1
          simpa using h1
        rw [show 2 * (n - 1) + 1 = 0 + (2 * n - 1) by omega, anti p, hb0,
          decide_eq_true (show a < n - 1 by omega), decide_eq_true (show c < n - 1 by omega),
          decide_eq_true (show e < n - 1 by omega)]
        rfl
      · have hstep := hp.2 (n - 1 - m) (by omega)
        rw [refl_eval hK (anti p) (2 * (n - 1 - m) + 1) 1 (by omega),
          show 2 * (2 * n - 1) * 1 + 1 - (2 * (n - 1 - m) + 1) = (2 * m + 1) + (2 * n - 1) by omega,
          anti p] at hstep
        have hneg := congrArg Bool.not hstep
        rw [Bool.not_not, not_xor3] at hneg
        have d1 : (!decide (n - 2 - a < n - 1 - m)) = decide (a < m) := by
          rw [← decide_not]; exact decide_eq_decide.mpr (by omega)
        have d2 : (!decide (n - 2 - c < n - 1 - m)) = decide (c < m) := by
          rw [← decide_not]; exact decide_eq_decide.mpr (by omega)
        have d3 : (!decide (n - 2 - e < n - 1 - m)) = decide (e < m) := by
          rw [← decide_not]; exact decide_eq_decide.mpr (by omega)
        rw [d1, d2, d3] at hneg
        exact hneg
  have full' : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {n - 2 - e, n - 2 - e + 1, n - 2 - c, n - 2 - c + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {n - 2 - c - 1, n - 2 - c - 1 + 1, n - 2 - a - 1, n - 2 - a - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {n - 2 - e, n - 2 - c, n - 2 - a}) →
      ∃ p, b p (2 * (2 * n - 1) + 1 - 0 % (2 * (2 * n - 1))) = s ∧ ∀ m ≤ n - 1,
        b p (2 * (2 * n - 1) + 1 - (2 * m + 1) % (2 * (2 * n - 1))) =
          (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m)))) := by
    intro s u v k g1 g2 g3 g4 g5 g6 g7
    have u1 : n - 2 - v < n - 2 - u := by omega
    have u2 : n - 2 - u < n - 1 := by omega
    have u3 : n - 2 - k < n - 1 := by omega
    have u4 : n - 2 - k ≠ n - 2 - v := by omega
    have u5 : n - 2 - k ≠ n - 2 - u := by omega
    have u6 : ({n - 2 - v, n - 2 - u} : Finset ℕ) ⊆ {a, a + 1, c, c + 1} ∨
        ({n - 2 - v, n - 2 - u} : Finset ℕ) ⊆ {c - 1, c - 1 + 1, e - 1, e - 1 + 1} := by
      rcases g6 with g6 | g6
      · right
        refine near_refl g1 g2 (show c - 1 < e - 1 by omega) (show e - 1 < n - 2 by omega) ?_
        intro z hz; have := g6 hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; omega
      · left
        refine near_refl g1 g2 (show a < c by omega) (show c < n - 2 by omega) ?_
        intro z hz; have := g6 hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; omega
    obtain ⟨p, hp⟩ := full s (n - 2 - v) (n - 2 - u) (n - 2 - k) u1 u2 u3 u4 u5 u6
      (fun h => g7 ⟨h.1, set3_refl g1 g2 g3 g4 g5 (by omega) (by omega) he h.2⟩)
    have hr := refl_W hn (anti p) (by omega) u2 u3 hp
    have hr' : b p (2 * (2 * n - 1) + 1 - 0 % (2 * (2 * n - 1))) = s ∧ ∀ m ≤ n - 1,
        b p (2 * (2 * n - 1) + 1 - (2 * m + 1) % (2 * (2 * n - 1))) =
          (s ^^ (decide (k < m) ^^ (decide (u < m) ^^ decide (v < m)))) := by
      simpa only [show n - 2 - (n - 2 - k) = k by omega, show n - 2 - (n - 2 - u) = u by omega,
        show n - 2 - (n - 2 - v) = v by omega] using hr
    refine ⟨p, hr'.1, fun m hm => ?_⟩
    rw [hr'.2 m hm, xor3_rot]
  have p1' := refl_pair hn (anti x) (anti y) (show a < c by omega) (show c < n - 2 by omega) hxy
  have p2' := refl_pair hn (anti x') (anti y') (show c - 1 < e - 1 by omega) (show e - 1 < n - 2 by omega) hxy'
  refine ⟨bd', rev', tri', anti', isl', fit', gr', hem', full', ?_, ?_⟩
  · simpa only [show n - 3 - (e - 1) = n - 2 - e by omega,
      show n - 3 - (c - 1) = n - 2 - c by omega] using p2'
  · simpa only [show n - 3 - c = n - 2 - c - 1 by omega,
      show n - 3 - a = n - 2 - a - 1 by omega] using p1'

lemma dispatch (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) {n N : ℕ} (hn : 10 ≤ n)
    (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (a c e : ℕ) (hac : a + 1 < c) (hce : c + 1 < e) (he : e < n - 1) (hle : c - a ≤ e - c)
    (hem : ∀ x, ¬ (b x 0 = true ∧ ∀ m ≤ n - 1,
      b x (2 * m + 1) = (true ^^ (decide (a < m) ^^ (decide (c < m) ^^ decide (e < m))))))
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, c, c + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {c - 1, c - 1 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, c, e}) →
      ∃ x, b x 0 = s ∧ ∀ m ≤ n - 1,
        b x (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m)))))
    (x y x' y' : Fin N)
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (c < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (c < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (c - 1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (c - 1 < m) ^^ decide (e - 1 < m))) : False := by
  rcases Nat.eq_or_lt_of_le (show a + 2 ≤ c by omega) with hca | hac2
  · have hc : c = a + 2 := hca.symm
    rcases (show e = c + 2 ∨ (e = c + 3 ∨ e = c + 4) ∨ c + 4 < e by omega) with he2 | he34 | he5
    · rcases le_total a (n - 2 - e) with hlr | hrl
      · exact h1 hn d b bd rev tri anti isl fit gr a c e hc he2 hlr he hem full x y x' y' hxy hxy'
      · obtain ⟨bd', rev', tri', anti', isl', fit', gr', hem', full', hxy1', hxy2'⟩ :=
          reflect_h4 hn d b bd rev tri anti isl fit gr a c e hac hce he hem full x y x' y' hxy hxy'
        exact h1 hn _ _ bd' rev' tri' anti' isl' fit' gr'
          (n - 2 - e) (n - 2 - c) (n - 2 - a) (by omega) (by omega) (by omega) (by omega)
          hem' full' y' x' y x hxy1' hxy2'
    · exact h2 hn d b bd rev tri anti isl fit gr a c e hc he34 he hem full x y x' y' hxy hxy'
    · exact h3 hn d b bd rev tri anti isl fit gr a c e hc he5 he hem full x y x' y' hxy hxy'
  · exact h4 hn d b bd rev tri anti isl fit gr a c e hac2 hle he hem full x y x' y' hxy hxy'

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 n N hn d b K W bd rev tri anti isl fit gr near a c e hac hce he hem full
    x y x' y' hxy hxy'
  rcases le_total (c - a) (e - c) with hle | hge
  · exact dispatch h1 h2 h3 h4 hn d b bd rev tri anti isl fit gr a c e hac hce he hle hem full
      x y x' y' hxy hxy'
  · obtain ⟨bd', rev', tri', anti', isl', fit', gr', hem', full', hxy1', hxy2'⟩ :=
      reflect_h4 hn d b bd rev tri anti isl fit gr a c e hac hce he hem full x y x' y' hxy hxy'
    exact dispatch h1 h2 h3 h4 hn _ _ bd' rev' tri' anti' isl' fit' gr'
      (n - 2 - e) (n - 2 - c) (n - 2 - a) (by omega) (by omega) (by omega) (by omega)
      hem' full' y' x' y x hxy1' hxy2'

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1
