import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
import Mathlib

/-!
# One opposite pair, bad classes can be empty: the families that jump over a gap have no break

Reduction of Erdos504.erdos_504.variants.sendov.R1.H1.R2.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.R1.H2.
The opposite pair is (i, j) with i + 1 < j.  A class with two cells in {i, i+1, j, j+1} has a point, but these classes with the
sign true can be empty: (i, i+1 | k) and (j, j+1 | k) for k outside the window, (i, j | k) for k < i, (i+1, j+1 | k) for k > j+1.
The cells near the pair leave three gaps: before i, between i+1 and j, after j+1.

Fix a sign and two of these four cells, and move the third cell k through one gap.  The change in cell k
is early (slot 2k+1) or late (slot 2k+2).  The chain rule says: late at k implies late at k+1.

* H1: the family of the cells (i, j+1) has no break, that is, not early at k and late at k+1.
* H2: the same for the family of the cells (i+1, j).
* H3: if both families are constant on each gap, then all gaps have one common pattern: for a fixed sign c the
  family (i, j+1) is late exactly for the sign c, and the family (i+1, j) is late exactly for the sign !c.
* H4: this pattern is impossible, for each c.

Evidence: propagation certificates (not Lean) refute all 216 layouts of H1, all 216 of H2, and all 380 cases of H3, for every n.
For H4 a SAT solver refutes all pairs for n = 5 to 8, 4 sampled pairs for n = 9 and 5 for n = 10, with even more empty classes.
Proved here for every n: the chain rule, and that a family without a break is constant on each gap.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1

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
    ∀ i j, i + 1 < j → j < n - 2 →
    (∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (u = i ∨ u = i + 1 ∨ u = j ∨ u = j + 1) → (v = i ∨ v = i + 1 ∨ v = j ∨ v = j + 1) → 
      ¬ (s = true ∧ ((v = i + 1 ∧ k ≠ j ∧ k ≠ j + 1) ∨ (u = j ∧ k ≠ i ∧ k ≠ i + 1) ∨
        (u = i ∧ v = j ∧ k < i) ∨ (u = i + 1 ∧ v = j + 1 ∧ j + 1 < k))) → ∃ x, W x s u v k) → ∀ x y,
    (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m))) →
    ∀ s k p q, (k + 1 < i ∨ (i + 1 < k ∧ k + 1 < j) ∨ (j + 1 < k ∧ k + 1 < n - 1)) →
      W p s i (j + 1) k → W q s i (j + 1) (k + 1) →
      ¬ (b p (2 * k + 2) ≠ b p (2 * k + 1) ∧ b q (2 * k + 4) = b q (2 * k + 3))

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
    (∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (u = i ∨ u = i + 1 ∨ u = j ∨ u = j + 1) → (v = i ∨ v = i + 1 ∨ v = j ∨ v = j + 1) → 
      ¬ (s = true ∧ ((v = i + 1 ∧ k ≠ j ∧ k ≠ j + 1) ∨ (u = j ∧ k ≠ i ∧ k ≠ i + 1) ∨
        (u = i ∧ v = j ∧ k < i) ∨ (u = i + 1 ∧ v = j + 1 ∧ j + 1 < k))) → ∃ x, W x s u v k) → ∀ x y,
    (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m))) →
    ∀ s k p q, (k + 1 < i ∨ (i + 1 < k ∧ k + 1 < j) ∨ (j + 1 < k ∧ k + 1 < n - 1)) →
      W p s (i + 1) j k → W q s (i + 1) j (k + 1) →
      ¬ (b p (2 * k + 2) ≠ b p (2 * k + 1) ∧ b q (2 * k + 4) = b q (2 * k + 3))

def H3 : Prop :=
  ∀ {n N : ℕ}, 10 ≤ n → ∀ (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool),
 let K := 2 * n - 1
 let W (p : Fin N) (s : Bool) (u v k : ℕ) : Prop := b p 0 = s ∧ ∀ m ≤ n - 1,
 b p (2*m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m))))
 (∀ x y, x ≠ y → d x y < 2*K) →
 (∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
 (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
 let turn (p q : ℕ) := if p ≤ q then q - p else q + 2*K - p
 let u := turn (d x y) (d y z)
 let v := turn (d y z) (d z x)
 let w := turn (d z x) (d x y)
 (2 ≤ u ∧ u ≤ K ∧ 2 ≤ v ∧ v ≤ K ∧ 2 ≤ w ∧ w ≤ K) ∨
 (K ≤ u ∧ u + 2 ≤ 2*K ∧ K ≤ v ∧ v + 2 ≤ 2*K ∧ K ≤ w ∧ w + 2 ≤ 2*K)) →
 (∀ x t, b x (t + K) = !(b x t)) →
 (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
 (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
 ∀ i j, i + 1 < j → j < n - 2 →
 (∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
 (u = i ∨ u = i + 1 ∨ u = j ∨ u = j + 1) → (v = i ∨ v = i + 1 ∨ v = j ∨ v = j + 1) → 
 ¬ (s = true ∧ ((v = i + 1 ∧ k ≠ j ∧ k ≠ j + 1) ∨ (u = j ∧ k ≠ i ∧ k ≠ i + 1) ∨
 (u = i ∧ v = j ∧ k < i) ∨ (u = i + 1 ∧ v = j + 1 ∧ j + 1 < k))) → ∃ x, W x s u v k) → ∀ x y,
 (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
 ∀ m ≤ n - 2, b x (2*m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
 b y (2*m + 2) = !(decide (i < m) ^^ decide (j < m))) →
 (∀ s k l p q, k ≤ l → (l < i ∨ (i + 1 < k ∧ l < j) ∨ (j + 1 < k ∧ l < n - 1)) →
 W p s i (j + 1) k → W q s i (j + 1) l →
 (b p (2*k + 2) = b p (2*k + 1) ↔ b q (2*l + 2) = b q (2*l + 1))) →
 (∀ s k l p q, k ≤ l → (l < i ∨ (i + 1 < k ∧ l < j) ∨ (j + 1 < k ∧ l < n - 1)) →
 W p s (i + 1) j k → W q s (i + 1) j l →
 (b p (2*k + 2) = b p (2*k + 1) ↔ b q (2*l + 2) = b q (2*l + 1))) →
 ∃ c : Bool, ∀ s k p, k < n - 1 → k ≠ i → k ≠ i + 1 → k ≠ j → k ≠ j + 1 →
 (W p s i (j + 1) k → (b p (2*k + 2) = b p (2*k + 1) ↔ s = c)) ∧
 (W p s (i + 1) j k → (b p (2*k + 2) = b p (2*k + 1) ↔ s = !c))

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
    ∀ i j, i + 1 < j → j < n - 2 →
    (∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (u = i ∨ u = i + 1 ∨ u = j ∨ u = j + 1) → (v = i ∨ v = i + 1 ∨ v = j ∨ v = j + 1) → 
      ¬ (s = true ∧ ((v = i + 1 ∧ k ≠ j ∧ k ≠ j + 1) ∨ (u = j ∧ k ≠ i ∧ k ≠ i + 1) ∨
        (u = i ∧ v = j ∧ k < i) ∨ (u = i + 1 ∧ v = j + 1 ∧ j + 1 < k))) → ∃ x, W x s u v k) → ∀ x y,
    (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m))) →
    ∀ c : Bool, (∀ s k p, k < n - 1 → k ≠ i → k ≠ i + 1 → k ≠ j → k ≠ j + 1 →
      (W p s i (j + 1) k → (b p (2 * k + 2) = b p (2 * k + 1) ↔ s = c)) ∧
      (W p s (i + 1) j k → (b p (2 * k + 2) = b p (2 * k + 1) ↔ s = !c))) →
    False

/-- Two different points have opposite values at two consecutive ticks. -/
lemma differ {n N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    (anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) {x y : Fin N} (h : x ≠ y) :
    ∃ t < 2 * n - 1, b x t ≠ b y t ∧ b x (t + 1) ≠ b y (t + 1) := by
  have key : ∀ x y : Fin N, x ≠ y → d x y < 2 * n - 1 →
      ∃ t < 2 * n - 1, b x t ≠ b y t ∧ b x (t + 1) ≠ b y (t + 1) := by
    intro x y h hk
    obtain ⟨f1, f2⟩ := fit x y h
    obtain ⟨g1, g2⟩ := fit y x h.symm
    have e : d y x = d x y + (2 * n - 1) := by
      rcases rev x y h with r | r
      · omega
      · exact r.symm
    rw [e, anti] at g1
    rw [e, show d x y + (2 * n - 1) + 1 = d x y + 1 + (2 * n - 1) by ring, anti] at g2
    refine ⟨_, hk, ?_, ?_⟩
    · rw [f1]; intro c; rw [← c] at g1; simp at g1
    · rw [f2]; intro c; rw [← c] at g2; simp at g2
  by_cases hk : d x y < 2 * n - 1
  · exact key x y h hk
  · have := rev x y h
    have := bd x y h
    have := bd y x h.symm
    obtain ⟨t, ht, a, c⟩ := key y x h.symm (by omega)
    exact ⟨t, ht, a.symm, c.symm⟩

lemma dl {a b c d : ℕ} (h : a < b ↔ c < d) : decide (a < b) = decide (c < d) :=
  decide_eq_decide.mpr h

/-- A cell without a change is constant. -/
lemma fill {n : ℕ} {s : Bool} {u v k : ℕ} {f : ℕ → Bool}
    (h : f 0 = s ∧ ∀ m ≤ n - 1, f (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m)))))
    (isl : ∀ t, f t ≠ f (t + 1) → f (t + 1) = f (t + 2))
    {q : ℕ} (hq : q < n - 1) (h1 : q ≠ u) (h2 : q ≠ v) (h3 : q ≠ k) :
    f (2 * q + 2) = f (2 * q + 1) := by
  have e : f (2 * q + 3) = f (2 * q + 1) := by
    rw [show 2 * q + 3 = 2 * (q + 1) + 1 by ring, h.2 (q + 1) (by omega), h.2 q (by omega),
      dl (show u < q + 1 ↔ u < q by omega), dl (show v < q + 1 ↔ v < q by omega),
      dl (show k < q + 1 ↔ k < q by omega)]
  by_contra hne
  have := isl (2 * q + 1) (Ne.symm hne)
  exact hne (this.trans e)

/-- The chain rule: a late change in cell `k` forces a late change in cell `k + 1`. -/
lemma step {n N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    (anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t))
    (isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    {s : Bool} {u v k : ℕ} {x y : Fin N}
    (hx : (b x 0 = s ∧ ∀ m ≤ n - 1, b x (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m))))))
    (hy : (b y 0 = s ∧ ∀ m ≤ n - 1, b y (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k + 1 < m))))))
    (hk : k + 1 < n - 1) (h1 : u ≠ k) (h2 : u ≠ k + 1) (h3 : v ≠ k)
    (h4 : v ≠ k + 1) (hh : b x (2 * k + 2) = b x (2 * k + 1)) : b y (2 * k + 4) = b y (2 * k + 3) := by
  have odd : ∀ m ≤ n - 1, m ≠ k + 1 → b x (2 * m + 1) = b y (2 * m + 1) := by
    intro m hm hne
    rw [hx.2 m hm, hy.2 m hm, dl (show k < m ↔ k + 1 < m by omega)]
  have nk : b x (2 * k + 3) = !(b y (2 * k + 3)) := by
    rw [show 2 * k + 3 = 2 * (k + 1) + 1 by ring, hx.2 _ (by omega), hy.2 _ (by omega),
      decide_eq_true (show k < k + 1 by omega), decide_eq_false (show ¬ k + 1 < k + 1 by omega)]
    cases s <;> cases decide (u < k + 1) <;> cases decide (v < k + 1) <;> rfl
  have hne : x ≠ y := by
    rintro rfl
    cases h : b x (2 * k + 3) <;> rw [h] at nk <;> simp at nk
  have fy := fill hy (isl y) (q := k) (by omega) (Ne.symm h1) (Ne.symm h3) (by omega)
  have fx := fill hx (isl x) (q := k + 1) (by omega) (Ne.symm h2) (Ne.symm h4) (by omega)
  obtain ⟨t, ht, d1, d2⟩ := differ bd rev anti fit hne
  have : t = 2 * k + 2 ∨ t = 2 * k + 3 := by
    rcases Nat.even_or_odd' t with ⟨q, rfl | rfl⟩
    · by_cases c : q = k + 1
      · left; omega
      · exact absurd (odd q (by omega) c) d2
    · by_cases c : q = k + 1
      · right; omega
      · exact absurd (odd q (by omega) c) d1
  rcases this with rfl | rfl
  · exact absurd (by rw [hh, fy]; exact odd k (by omega) (by omega)) d1
  · rw [show 2 * k + 3 + 1 = 2 * (k + 1) + 2 by ring, fx, show 2 * (k + 1) + 1 = 2 * k + 3 by ring, nk] at d2
    rw [show 2 * (k + 1) + 2 = 2 * k + 4 by ring] at d2
    revert d2
    cases b y (2 * k + 3) <;> cases b y (2 * k + 4) <;> simp

/-- Without a break, a family is constant on a range of cells. -/
lemma const {n N : ℕ} (hn : 10 ≤ n) {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    (anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t))
    (isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    {s : Bool} {u v lo hi : ℕ} (full : ∀ k, lo ≤ k → k < hi → k < n - 1 → k ≠ u → k ≠ v → ∃ x, (b x 0 = s ∧ ∀ m ≤ n - 1, b x (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m)))))) (huv : u < v) (hv : v < n - 1) (hhi : hi ≤ n - 1)
    (hu : u < lo ∨ hi ≤ u) (hv' : v < lo ∨ hi ≤ v)
    (nb : ∀ k p q, lo ≤ k → k + 1 < hi →
      (b p 0 = s ∧ ∀ m ≤ n - 1, b p (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m))))) →
      (b q 0 = s ∧ ∀ m ≤ n - 1, b q (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k + 1 < m))))) →
      ¬ (b p (2 * k + 2) ≠ b p (2 * k + 1) ∧ b q (2 * k + 4) = b q (2 * k + 3)))
    (k l : ℕ) (hkl : k ≤ l) (hlo : lo ≤ k) (hl : l < hi) (p q : Fin N)
    (hp : (b p 0 = s ∧ ∀ m ≤ n - 1, b p (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m))))))
    (hq : (b q 0 = s ∧ ∀ m ≤ n - 1, b q (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (l < m)))))) :
    b p (2 * k + 2) = b p (2 * k + 1) ↔ b q (2 * l + 2) = b q (2 * l + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkl
  clear hkl
  induction j generalizing q with
  | zero =>
    have : p = q := by
      by_contra hne
      obtain ⟨t, ht, a1, a2⟩ := differ bd rev anti fit hne
      rcases Nat.even_or_odd' t with ⟨m, rfl | rfl⟩
      · exact a2 (by rw [hp.2 m (by omega), hq.2 m (by omega)]; rfl)
      · exact a1 (by rw [hp.2 m (by omega), hq.2 m (by omega)]; rfl)
    subst this
    exact Iff.rfl
  | succ j ih =>
    obtain ⟨z, hz⟩ := full (k + j) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [ih z (by omega) hz]
    have hq' : (b q 0 = s ∧ ∀ m ≤ n - 1, b q (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k + j + 1 < m))))) := hq
    have c := nb (k + j) z q (by omega) (by omega) hz hq'
    constructor
    · intro h
      have g1 : k + j + 1 < n - 1 := by omega
      have g2 : u ≠ k + j := by omega
      have g3 : u ≠ k + j + 1 := by omega
      have g4 : v ≠ k + j := by omega
      have g5 : v ≠ k + j + 1 := by omega
      exact step bd rev anti isl fit hz hq' g1 g2 g3 g4 g5 h
    · intro h
      by_contra h'
      exact c ⟨h', h⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 n N hn d b K W bd rev tri anti isl fit gr i j hij hj full x y hxy
  have b1 := h1 hn d b bd rev tri anti isl fit gr i j hij hj full x y hxy
  have b2 := h2 hn d b bd rev tri anti isl fit gr i j hij hj full x y hxy
  refine Exists.elim (h3 hn d b bd rev tri anti isl fit i j hij hj full x y hxy ?_ ?_)
    (fun c hc => h4 hn d b bd rev tri anti isl fit gr i j hij hj full x y hxy c hc)
  · intro s k l p q hkl hg hp hq
    rcases hg with c | c | c
    · exact const hn bd rev anti isl fit (fun k g1 g2 h1 h2 h3 => full s _ _ k (by omega) (by omega) h1 h2 h3 (by omega) (by omega) (fun h => by have := h.2; omega)) (lo := 0) (hi := i) (by omega) (by omega) (by omega)
        (by omega) (by omega) (fun k p q _ hk => b1 s k p q (by omega)) k l hkl (by omega) (by omega) p q hp hq
    · exact const hn bd rev anti isl fit (fun k g1 g2 h1 h2 h3 => full s _ _ k (by omega) (by omega) h1 h2 h3 (by omega) (by omega) (fun h => by have := h.2; omega)) (lo := i + 2) (hi := j) (by omega) (by omega) (by omega)
        (by omega) (by omega) (fun k p q _ hk => b1 s k p q (by omega)) k l hkl (by omega) (by omega) p q hp hq
    · exact const hn bd rev anti isl fit (fun k g1 g2 h1 h2 h3 => full s _ _ k (by omega) (by omega) h1 h2 h3 (by omega) (by omega) (fun h => by have := h.2; omega)) (lo := j + 2) (hi := n - 1) (by omega) (by omega) (by omega)
        (by omega) (by omega) (fun k p q _ hk => b1 s k p q (by omega)) k l hkl (by omega) (by omega) p q hp hq
  · intro s k l p q hkl hg hp hq
    rcases hg with c | c | c
    · exact const hn bd rev anti isl fit (fun k g1 g2 h1 h2 h3 => full s _ _ k (by omega) (by omega) h1 h2 h3 (by omega) (by omega) (fun h => by have := h.2; omega)) (lo := 0) (hi := i) (by omega) (by omega) (by omega)
        (by omega) (by omega) (fun k p q _ hk => b2 s k p q (by omega)) k l hkl (by omega) (by omega) p q hp hq
    · exact const hn bd rev anti isl fit (fun k g1 g2 h1 h2 h3 => full s _ _ k (by omega) (by omega) h1 h2 h3 (by omega) (by omega) (fun h => by have := h.2; omega)) (lo := i + 2) (hi := j) (by omega) (by omega) (by omega)
        (by omega) (by omega) (fun k p q _ hk => b2 s k p q (by omega)) k l hkl (by omega) (by omega) p q hp hq
    · exact const hn bd rev anti isl fit (fun k g1 g2 h1 h2 h3 => full s _ _ k (by omega) (by omega) h1 h2 h3 (by omega) (by omega) (fun h => by have := h.2; omega)) (lo := j + 2) (hi := n - 1) (by omega) (by omega) (by omega)
        (by omega) (by omega) (fun k p q _ hk => b2 s k p q (by omega)) k l hkl (by omega) (by omega) p q hp hq

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
