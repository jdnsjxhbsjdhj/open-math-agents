import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
# One opposite pair and one empty class in a bad position

Reduction of Erdos504.erdos_504.variants.sendov.R1.H1.R2.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.
The empty class M = (a, c, e) has the sign true.  It is near the opposite pair (i, j), but it has none of the nine good
positions.  Then exactly two cells of M are in the window {i, i+1, j, j+1}, and M is one of these (r = the third cell):
(i, i+1 | r), (j, j+1 | r), (i, j | r < i), (i+1, j | i+1 < r < j), (i+1, j+1 | r > j+1).

The new point: it is not necessary to know M.  All these classes with the sign true can be empty at the same time.

* H1: j = i + 1.  The classes (i, i+1 | r < i) and (i+1, i+2 | r > i+2) with the sign true can be empty.
* H2: i + 1 < j, and all bad classes with the sign true can be empty, except the family (i+1, j | r) of the middle gap.
* H3: i + 1 < j, and one class (i+1, j | r) of the middle gap can be empty.

Evidence (SAT solver): with all bad classes of the sign true removed, all pairs up to symmetry are
impossible for n = 5, 6, 7, 8, and also 4 sampled pairs for n = 9 and 5 sampled pairs for n = 10.
Proved here for every n: the list of the bad positions, and that all other near classes have points.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1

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
    ∀ i, i + 1 < n - 2 →
    (∀ s u v k, u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v → i ≤ u → v ≤ i + 2 →
      ¬ (s = true ∧ ((v = i + 1 ∧ k < i) ∨ (u = i + 1 ∧ i + 2 < k))) → ∃ x, W x s u v k) →
    ∀ x y, ¬ (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (i + 1 < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (i + 1 < m)))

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
    ∀ i j, i + 1 < j → j < n - 2 →
    (∀ s u v k, u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (u = i ∨ u = i + 1 ∨ u = j ∨ u = j + 1) → (v = i ∨ v = i + 1 ∨ v = j ∨ v = j + 1) →
      ¬ (s = true ∧ ((v = i + 1 ∧ k ≠ j ∧ k ≠ j + 1) ∨ (u = j ∧ k ≠ i ∧ k ≠ i + 1) ∨
        (u = i ∧ v = j ∧ k < i) ∨ (u = i + 1 ∧ v = j + 1 ∧ j + 1 < k))) → ∃ x, W x s u v k) →
    ∀ x y, ¬ (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m)))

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
    ∀ i j, i + 1 < j → j < n - 2 → ∀ r, i + 1 < r → r < j →
    (∀ s u v k, u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (u = i ∨ u = i + 1 ∨ u = j ∨ u = j + 1) → (v = i ∨ v = i + 1 ∨ v = j ∨ v = j + 1) →
      ¬ (s = true ∧ u = i + 1 ∧ v = j ∧ k = r) → ∃ x, W x s u v k) →
    ∀ x y, ¬ (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m)))


/-- Equal sets of three cells. -/
lemma mem3 {u v k a c e : ℕ} (h : ({u, v, k} : Finset ℕ) = {a, c, e}) :
    (u = a ∨ u = c ∨ u = e) ∧ (v = a ∨ v = c ∨ v = e) ∧ (k = a ∨ k = c ∨ k = e) := by
  have g : ∀ z, z ∈ ({u, v, k} : Finset ℕ) → z = a ∨ z = c ∨ z = e := by
    intro z hz; rw [h] at hz; simpa using hz
  exact ⟨g u (by simp), g v (by simp), g k (by simp)⟩

lemma win {i j u v : ℕ} (h1 : u = i ∨ u = i + 1 ∨ u = j ∨ u = j + 1) (h2 : v = i ∨ v = i + 1 ∨ v = j ∨ v = j + 1) :
    ({u, v} : Finset ℕ) ⊆ {i, i + 1, j, j + 1} := by
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
  rcases hz with rfl | rfl <;> assumption

lemma win' {i j u v : ℕ} (h : ({u, v} : Finset ℕ) ⊆ {i, i + 1, j, j + 1}) :
    (u = i ∨ u = i + 1 ∨ u = j ∨ u = j + 1) ∧ (v = i ∨ v = i + 1 ∨ v = j ∨ v = j + 1) := by
  have a := h (show u ∈ ({u, v} : Finset ℕ) by simp)
  have b := h (show v ∈ ({u, v} : Finset ℕ) by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at a b
  exact ⟨a, b⟩

/-- The bad positions of the empty class. -/
lemma pos {i j a c e : ℕ} (hij : i < j) (h1 : a < c) (h2 : c < e)
    (hn : ({a, c} : Finset ℕ) ⊆ {i, i + 1, j, j + 1} ∨ ({a, e} : Finset ℕ) ⊆ {i, i + 1, j, j + 1} ∨
      ({c, e} : Finset ℕ) ⊆ {i, i + 1, j, j + 1})
    (hC : ¬ ((i = a ∧ j = c) ∨ (i = a ∧ j + 1 = e) ∨ (i + 1 = c ∧ j + 1 = e)))
    (hO : ¬ ((i + 1 = a ∧ j = c) ∨ (i = a ∧ j + 1 = c) ∨ (i = a ∧ j = e) ∨
      (i + 1 = a ∧ j + 1 = e) ∨ (i = c ∧ j + 1 = e) ∨ (i + 1 = c ∧ j = e))) :
    (a = i ∧ c = i + 1 ∧ c ≠ j ∧ e ≠ j ∧ e ≠ j + 1) ∨ (c = i ∧ e = i + 1) ∨ (a = j ∧ c = j + 1) ∨
      (c = j ∧ e = j + 1 ∧ c ≠ i + 1 ∧ a ≠ i ∧ a ≠ i + 1) ∨ (c = i ∧ e = j) ∨ (a = i + 1 ∧ e = j) ∨ (a = i + 1 ∧ c = j + 1) := by
  have k1 : a = i → c ≠ j := fun p q => hC (Or.inl ⟨p.symm, q.symm⟩)
  have k2 : a = i → e ≠ j + 1 := fun p q => hC (Or.inr (Or.inl ⟨p.symm, q.symm⟩))
  have k3 : c = i + 1 → e ≠ j + 1 := fun p q => hC (Or.inr (Or.inr ⟨p.symm, q.symm⟩))
  have k4 : a = i + 1 → c ≠ j := fun p q => hO (Or.inl ⟨p.symm, q.symm⟩)
  have k5 : a = i → c ≠ j + 1 := fun p q => hO (Or.inr (Or.inl ⟨p.symm, q.symm⟩))
  have k6 : a = i → e ≠ j := fun p q => hO (Or.inr (Or.inr (Or.inl ⟨p.symm, q.symm⟩)))
  have k7 : a = i + 1 → e ≠ j + 1 := fun p q => hO (Or.inr (Or.inr (Or.inr (Or.inl ⟨p.symm, q.symm⟩))))
  have k8 : c = i → e ≠ j + 1 := fun p q => hO (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p.symm, q.symm⟩)))))
  have k9 : c = i + 1 → e ≠ j := fun p q => hO (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p.symm, q.symm⟩)))))
  clear hC hO
  have w := hn.imp win' (Or.imp win' win')
  clear hn
  rcases w with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ <;> rcases p with p | p | p | p <;> rcases q with q | q | q | q <;>
  first
    | (exfalso; clear k1 k2 k3 k4 k5 k6 k7 k8 k9; omega)
    | exact absurd q (k1 p) | exact absurd q (k2 p) | exact absurd q (k3 p) | exact absurd q (k4 p) | exact absurd q (k5 p)
    | exact absurd q (k6 p) | exact absurd q (k7 p) | exact absurd q (k8 p) | exact absurd q (k9 p)
    | exact Or.inl ⟨p, q, k1 p, k6 p, k2 p⟩
    | exact Or.inr (Or.inl ⟨p, q⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨p, q⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, q, fun z => k3 z q, fun z => k2 z q, fun z => k7 z q⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, q⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, q⟩)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, q⟩)))))

/-- An increasing pair and a third cell. -/
lemma ord {u v k a c e : ℕ} (h1 : a < c) (h2 : c < e) (g1 : u < v) (g4 : k ≠ u) (g5 : k ≠ v)
    (m1 : u = a ∨ u = c ∨ u = e) (m2 : v = a ∨ v = c ∨ v = e) (m3 : k = a ∨ k = c ∨ k = e) :
    (u = a ∧ v = c ∧ k = e) ∨ (u = a ∧ v = e ∧ k = c) ∨ (u = c ∧ v = e ∧ k = a) := by
  rcases m1 with rfl | rfl | rfl <;> rcases m2 with rfl | rfl | rfl <;> first | (exfalso; omega) | skip <;>
  rcases m3 with rfl | rfl | rfl <;> first | (exfalso; omega) | simp

lemma pos1 {i u v k a c e : ℕ} (h1 : a < c) (h2 : c < e) (g1 : i ≤ u) (g2 : v ≤ i + 2)
    (P : (a = i ∧ c = i + 1 ∧ c ≠ i + 1 ∧ e ≠ i + 1 ∧ e ≠ i + 1 + 1) ∨ (c = i ∧ e = i + 1) ∨ (a = i + 1 ∧ c = i + 1 + 1) ∨
      (c = i + 1 ∧ e = i + 1 + 1 ∧ c ≠ i + 1 ∧ a ≠ i ∧ a ≠ i + 1) ∨ (c = i ∧ e = i + 1) ∨ (a = i + 1 ∧ e = i + 1) ∨
      (a = i + 1 ∧ c = i + 1 + 1))
    (m : (u = a ∧ v = c ∧ k = e) ∨ (u = a ∧ v = e ∧ k = c) ∨ (u = c ∧ v = e ∧ k = a)) :
    (v = i + 1 ∧ k < i) ∨ (u = i + 1 ∧ i + 2 < k) := by
  rcases P with P | P | P | P | P | P | P <;> rcases m with m | m | m <;>
  first
    | (exfalso; omega)
    | exact Or.inl ⟨by omega, by omega⟩
    | exact Or.inr ⟨by omega, by omega⟩

lemma pos2 {i j u v k a c e : ℕ} (hij : i + 1 < j) (h1 : a < c) (h2 : c < e) (mid : ¬ (a = i + 1 ∧ e = j))
    (g1 : u = i ∨ u = i + 1 ∨ u = j ∨ u = j + 1) (g2 : v = i ∨ v = i + 1 ∨ v = j ∨ v = j + 1)
    (P : (a = i ∧ c = i + 1 ∧ c ≠ j ∧ e ≠ j ∧ e ≠ j + 1) ∨ (c = i ∧ e = i + 1) ∨ (a = j ∧ c = j + 1) ∨
      (c = j ∧ e = j + 1 ∧ c ≠ i + 1 ∧ a ≠ i ∧ a ≠ i + 1) ∨ (c = i ∧ e = j) ∨ (a = i + 1 ∧ e = j) ∨ (a = i + 1 ∧ c = j + 1))
    (m : (u = a ∧ v = c ∧ k = e) ∨ (u = a ∧ v = e ∧ k = c) ∨ (u = c ∧ v = e ∧ k = a)) :
    (v = i + 1 ∧ k ≠ j ∧ k ≠ j + 1) ∨ (u = j ∧ k ≠ i ∧ k ≠ i + 1) ∨
        (u = i ∧ v = j ∧ k < i) ∨ (u = i + 1 ∧ v = j + 1 ∧ j + 1 < k) := by
  rcases P with P | P | P | P | P | P | P
  case inr.inr.inr.inr.inr.inl => exact absurd P mid
  all_goals
    clear mid
    rcases m with m | m | m <;>
    first
      | exact Or.inl ⟨by omega, by omega, by omega⟩
      | exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
      | (exfalso; omega)

lemma pos3 {i j u v k a c e : ℕ} (hij : i + 1 < j) (h1 : a < c) (h2 : c < e) (mid : a = i + 1 ∧ e = j)
    (g1 : u = i ∨ u = i + 1 ∨ u = j ∨ u = j + 1) (g2 : v = i ∨ v = i + 1 ∨ v = j ∨ v = j + 1)
    (m : (u = a ∧ v = c ∧ k = e) ∨ (u = a ∧ v = e ∧ k = c) ∨ (u = c ∧ v = e ∧ k = a)) :
    u = i + 1 ∧ v = j ∧ k = c := by
  rcases m with m | m | m
  · exfalso; omega
  · exact ⟨by omega, by omega, by omega⟩
  · exfalso; omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 n N hn d b K W bd rev tri anti isl fit gr near i j hij hj a c e hac hce he hem hnear full x y hxy C O
  by_contra hco
  rw [not_or] at hco
  have P := pos hij hac hce hnear hco.1 hco.2
  by_cases ad : j = i + 1
  · subst ad
    refine h1 hn d b bd rev tri anti isl fit gr i hj ?_ x y hxy
    intro s u v k g1 g2 g3 g4 g5 g6 g7 g8
    refine full s u v k g1 g2 g3 g4 g5 (win ((show u = i ∨ u = i + 1 ∨ u = i + 2 by omega).imp_right (Or.imp_right Or.inr)) ((show v = i ∨ v = i + 1 ∨ v = i + 2 by omega).imp_right (Or.imp_right Or.inr))) ?_
    rintro ⟨hs, hM⟩
    refine g8 ⟨hs, ?_⟩
    obtain ⟨m1, m2, m3⟩ := mem3 hM
    exact pos1 hac hce g6 g7 P (ord hac hce g1 g4 g5 m1 m2 m3)
  · by_cases mid : a = i + 1 ∧ e = j
    · refine h3 hn d b bd rev tri anti isl fit gr i j (by omega) hj c (by omega) (by omega) ?_ x y hxy
      intro s u v k g1 g2 g3 g4 g5 g6 g7 g8
      refine full s u v k g1 g2 g3 g4 g5 (win g6 g7) ?_
      rintro ⟨hs, hM⟩
      refine g8 ⟨hs, ?_⟩
      obtain ⟨m1, m2, m3⟩ := mem3 hM
      exact pos3 (by omega) hac hce mid g6 g7 (ord hac hce g1 g4 g5 m1 m2 m3)
    · refine h2 hn d b bd rev tri anti isl fit gr i j (by omega) hj ?_ x y hxy
      intro s u v k g1 g2 g3 g4 g5 g6 g7 g8
      refine full s u v k g1 g2 g3 g4 g5 (win g6 g7) ?_
      rintro ⟨hs, hM⟩
      refine g8 ⟨hs, ?_⟩
      obtain ⟨m1, m2, m3⟩ := mem3 hM
      exact pos2 (by omega) hac hce mid g6 g7 P (ord hac hce g1 g4 g5 m1 m2 m3)

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
