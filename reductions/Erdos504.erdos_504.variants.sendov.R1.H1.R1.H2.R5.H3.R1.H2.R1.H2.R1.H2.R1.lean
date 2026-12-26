import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Grade three, no empty class: the families that jump over a gap have no break

Reduction of Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R5.H3.R1.H2.R1.H2.R1.H2.
There is no empty class at slot 0, and there is an opposite pair with cells i, j, where i + 1 < j.
The odd cells near the pair are i, i+1, j, j+1.  They leave three gaps: before i, between i+1 and j, after j+1.

Fix a sign and two of these four cells, and move the third cell k through one gap.  The change in cell k
is early (slot 2k+1) or late (slot 2k+2).  The chain rule says: late at k implies late at k+1.

* H1: the family of the cells (i, j+1) has no break, that is, not early at k and late at k+1.
* H2: the same for the family of the cells (i+1, j).
* H3: if both families are constant on each gap, then all gaps have one common pattern: for a fixed sign c the
  family (i, j+1) is late exactly for the sign c, and the family (i+1, j) is late exactly for the sign !c.
* H4: the pattern with c = true is impossible.

H1 to H4 are open in Lean.  Each of them is about the points with at least two cells in i, i+1, j, j+1 only.
Evidence: a SAT solver finds no break for each type of gap (0 cells, 1 cell, first and last cell), with the ranges
between the selected cells contracted.  The parent claim is refuted by SAT with these points for n = 5, .., 9.
Proved here for every n: the chain rule, that a family without a break is constant on each gap, and the
symmetry b -> !b that reduces both patterns to one.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H2_R1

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
    (∀ (s : Bool) (i j k : ℕ), i < j → j < k → k < n - 1 → ∃ x, W x s i j k) →
    ∀ i j, i + 1 < j → j < n - 2 → ∀ x y,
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
    (∀ (s : Bool) (i j k : ℕ), i < j → j < k → k < n - 1 → ∃ x, W x s i j k) →
    ∀ i j, i + 1 < j → j < n - 2 → ∀ x y,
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
    (∀ (s : Bool) (i j k : ℕ), i < j → j < k → k < n - 1 → ∃ x, W x s i j k) →
    ∀ i j, i + 1 < j → j < n - 2 → ∀ x y,
    (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m))) →
    (∀ s k l p q, k ≤ l → (l < i ∨ (i + 1 < k ∧ l < j) ∨ (j + 1 < k ∧ l < n - 1)) →
      W p s i (j + 1) k → W q s i (j + 1) l →
      (b p (2 * k + 2) = b p (2 * k + 1) ↔ b q (2 * l + 2) = b q (2 * l + 1))) →
    (∀ s k l p q, k ≤ l → (l < i ∨ (i + 1 < k ∧ l < j) ∨ (j + 1 < k ∧ l < n - 1)) →
      W p s (i + 1) j k → W q s (i + 1) j l →
      (b p (2 * k + 2) = b p (2 * k + 1) ↔ b q (2 * l + 2) = b q (2 * l + 1))) →
    ∃ c : Bool, ∀ s k p, k < n - 1 → k ≠ i → k ≠ i + 1 → k ≠ j → k ≠ j + 1 →
      (W p s i (j + 1) k → (b p (2 * k + 2) = b p (2 * k + 1) ↔ s = c)) ∧
      (W p s (i + 1) j k → (b p (2 * k + 2) = b p (2 * k + 1) ↔ s = !c))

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
    (∀ (s : Bool) (i j k : ℕ), i < j → j < k → k < n - 1 → ∃ x, W x s i j k) →
    ∀ i j, i + 1 < j → j < n - 2 → ∀ x y,
    (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m))) →
    (∀ s k p, k < n - 1 → k ≠ i → k ≠ i + 1 → k ≠ j → k ≠ j + 1 →
      (W p s i (j + 1) k → (b p (2 * k + 2) = b p (2 * k + 1) ↔ s = true)) ∧
      (W p s (i + 1) j k → (b p (2 * k + 2) = b p (2 * k + 1) ↔ s = false))) →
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

/-- Every class with two fixed cells and a free third cell has a point. -/
lemma third {n N : ℕ} {b : Fin N → ℕ → Bool}
    (full : ∀ (s : Bool) (i j k : ℕ), i < j → j < k → k < n - 1 → ∃ x, (b x 0 = s ∧ ∀ m ≤ n - 1, b x (2 * m + 1) = (s ^^ (decide (i < m) ^^ (decide (j < m) ^^ decide (k < m))))))
    (s : Bool) {u v k : ℕ} (huv : u < v) (h1 : k ≠ u) (h2 : k ≠ v) (hv : v < n - 1) (hk : k < n - 1) :
    ∃ x, (b x 0 = s ∧ ∀ m ≤ n - 1, b x (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m))))) := by
  rcases Nat.lt_or_gt_of_ne h1 with c | c
  · obtain ⟨x, hx, h⟩ := full s k u v c huv hv
    refine ⟨x, hx, fun m hm => ?_⟩
    rw [h m hm]
    cases decide (u < m) <;> cases decide (v < m) <;> cases decide (k < m) <;> cases s <;> rfl
  · rcases Nat.lt_or_gt_of_ne h2 with c' | c'
    · obtain ⟨x, hx, h⟩ := full s u k v c c' hv
      refine ⟨x, hx, fun m hm => ?_⟩
      rw [h m hm]
      cases decide (u < m) <;> cases decide (v < m) <;> cases decide (k < m) <;> cases s <;> rfl
    · exact full s u v k huv c' hk

/-- Without a break, a family is constant on a range of cells. -/
lemma const {n N : ℕ} (hn : 10 ≤ n) {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    (anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t))
    (isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    (full : ∀ (s : Bool) (i j k : ℕ), i < j → j < k → k < n - 1 → ∃ x, (b x 0 = s ∧ ∀ m ≤ n - 1, b x (2 * m + 1) = (s ^^ (decide (i < m) ^^ (decide (j < m) ^^ decide (k < m))))))
    {s : Bool} {u v lo hi : ℕ} (huv : u < v) (hv : v < n - 1) (hhi : hi ≤ n - 1)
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
    obtain ⟨z, hz⟩ := third full s huv (show k + j ≠ u by omega) (show k + j ≠ v by omega) hv (by omega)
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

/-- The pattern H4 excludes is the general one, after negation of all words if necessary. -/
lemma finish (h4 : H4) {n N : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (full : ∀ (s : Bool) (i j k : ℕ), i < j → j < k → k < n - 1 → ∃ x, (b x 0 = s ∧ ∀ m ≤ n - 1, b x (2 * m + 1) = (s ^^ (decide (i < m) ^^ (decide (j < m) ^^ decide (k < m))))))
    (i j : ℕ) (hij : i + 1 < j) (hj : j < n - 2) (x y : Fin N)
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m)))
    (c : Bool) (hc : ∀ s k p, k < n - 1 → k ≠ i → k ≠ i + 1 → k ≠ j → k ≠ j + 1 →
      ((b p 0 = s ∧ ∀ m ≤ n - 1, b p (2 * m + 1) = (s ^^ (decide (i < m) ^^ (decide (j + 1 < m) ^^ decide (k < m))))) →
        (b p (2 * k + 2) = b p (2 * k + 1) ↔ s = c)) ∧
      ((b p 0 = s ∧ ∀ m ≤ n - 1, b p (2 * m + 1) = (s ^^ (decide (i + 1 < m) ^^ (decide (j < m) ^^ decide (k < m))))) →
        (b p (2 * k + 2) = b p (2 * k + 1) ↔ s = !c))) : False := by
  cases c with
  | true => exact h4 hn d b bd rev tri anti isl fit gr full i j hij hj x y hxy hc
  | false =>
    have neg : ∀ (p : Fin N) (s : Bool) (u v k : ℕ),
        ((!(b p 0)) = s ∧ ∀ m ≤ n - 1, (!(b p (2 * m + 1))) =
          (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m))))) →
        (b p 0 = !s ∧ ∀ m ≤ n - 1, b p (2 * m + 1) =
          ((!s) ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m))))) := by
      intro p s u v k h
      refine ⟨by rw [← h.1, Bool.not_not], fun m hm => ?_⟩
      rw [Bool.not_xor, ← h.2 m hm, Bool.not_not]
    obtain ⟨x0, x1, y0, y1, hw⟩ := hxy
    refine h4 hn (fun x y => d y x) (fun x t => !(b x t)) (fun x y h => bd y x h.symm)
      (fun x y h => rev y x h.symm) ?_ ?_ ?_ ?_ ?_ ?_ i j hij hj y x ?_ ?_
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
      congr 1
      ext t
      simp
    · intro s i j k h1 h2 h3
      obtain ⟨x, hx, hh⟩ := full (!s) i j k h1 h2 h3
      refine ⟨x, ?_, fun m hm => ?_⟩
      · show (!(b x 0)) = s
        rw [hx, Bool.not_not]
      · show (!(b x (2 * m + 1))) = _
        rw [hh m hm, Bool.not_xor, Bool.not_not]
    · refine ⟨?_, ?_, ?_, ?_, fun m hm => ⟨?_, ?_⟩⟩
      · show (!(b y 0)) = true
        rw [y0]; rfl
      · show (!(b y 1)) = false
        rw [y1]; rfl
      · show (!(b x 0)) = false
        rw [x0]; rfl
      · show (!(b x 1)) = true
        rw [x1]; rfl
      · show (!(b y (2 * m + 2))) = _
        rw [(hw m hm).2, Bool.not_not]
      · show (!(b x (2 * m + 2))) = _
        rw [(hw m hm).1]
    · intro s k p g1 g2 g3 g4 g5
      obtain ⟨r1, r2⟩ := hc (!s) k p g1 g2 g3 g4 g5
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := r1 (neg p s _ _ _ h)
        show ((!(b p (2 * k + 2))) = !(b p (2 * k + 1))) ↔ s = true
        revert this
        cases s <;> cases b p (2 * k + 2) <;> cases b p (2 * k + 1) <;> simp
      · have := r2 (neg p s _ _ _ h)
        show ((!(b p (2 * k + 2))) = !(b p (2 * k + 1))) ↔ s = false
        revert this
        cases s <;> cases b p (2 * k + 2) <;> cases b p (2 * k + 1) <;> simp

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n N hn d b bd rev tri anti isl fit gr full i j hij hj x y hxy
  have b1 := h1 hn d b bd rev tri anti isl fit gr full i j hij hj x y hxy
  have b2 := h2 hn d b bd rev tri anti isl fit gr full i j hij hj x y hxy
  refine Exists.elim (h3 hn d b bd rev tri anti isl fit gr full i j hij hj x y hxy ?_ ?_)
    (fun c hc => finish h4 hn d b bd rev tri anti isl fit gr full i j hij hj x y hxy c hc)
  · intro s k l p q hkl hg hp hq
    rcases hg with c | c | c
    · exact const hn bd rev anti isl fit full (lo := 0) (hi := i) (by omega) (by omega) (by omega)
        (by omega) (by omega) (fun k p q _ hk => b1 s k p q (by omega)) k l hkl (by omega) (by omega) p q hp hq
    · exact const hn bd rev anti isl fit full (lo := i + 2) (hi := j) (by omega) (by omega) (by omega)
        (by omega) (by omega) (fun k p q _ hk => b1 s k p q (by omega)) k l hkl (by omega) (by omega) p q hp hq
    · exact const hn bd rev anti isl fit full (lo := j + 2) (hi := n - 1) (by omega) (by omega) (by omega)
        (by omega) (by omega) (fun k p q _ hk => b1 s k p q (by omega)) k l hkl (by omega) (by omega) p q hp hq
  · intro s k l p q hkl hg hp hq
    rcases hg with c | c | c
    · exact const hn bd rev anti isl fit full (lo := 0) (hi := i) (by omega) (by omega) (by omega)
        (by omega) (by omega) (fun k p q _ hk => b2 s k p q (by omega)) k l hkl (by omega) (by omega) p q hp hq
    · exact const hn bd rev anti isl fit full (lo := i + 2) (hi := j) (by omega) (by omega) (by omega)
        (by omega) (by omega) (fun k p q _ hk => b2 s k p q (by omega)) k l hkl (by omega) (by omega) p q hp hq
    · exact const hn bd rev anti isl fit full (lo := j + 2) (hi := n - 1) (by omega) (by omega) (by omega)
        (by omega) (by omega) (fun k p q _ hk => b2 s k p q (by omega)) k l hkl (by omega) (by omega) p q hp hq

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H2_R1
