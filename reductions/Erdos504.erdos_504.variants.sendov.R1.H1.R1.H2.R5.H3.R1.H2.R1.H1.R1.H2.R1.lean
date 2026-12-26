import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1
import Mathlib

/-!
# Two opposite pairs at slot 0: split by the cell pairs

Reduction of Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R5.H3.R1.H2.R1.H1.R1.H2.

* A point that changes at slot 0 changes in two of the seven shifted cells (`cells`).  So the two
  opposite pairs give two different cell pairs `i < j` and `i' < j'`: 210 cases.
* H1 has the cases with two adjacent cells in one pair.  H2, H3, H4 split the other cases by the sum
  of the widths `j - i` and `j' - i'`.  Each group is closed
  under the exchange of the pairs and under the reflection of the slots.
* Each H is finite: at most 116 points and eight words for each class.  Constraint propagation with few
  splits refuted all cases that were run, for each possible empty class.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H2_R1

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
      j = i + 1 ∨ j' = i' + 1 →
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
      i + 1 < j ∧ i' + 1 < j' ∧ j - i + (j' - i') ≤ 6 →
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
      i + 1 < j ∧ i' + 1 < j' ∧ j - i + (j' - i') = 7 →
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
      i + 1 < j ∧ i' + 1 < j' ∧ 8 ≤ j - i + (j' - i') →
      (∀ s : Bool, ∃ x, b x 0 = s ∧ b x 1 = !s ∧
        ∀ q ≤ 7, b x (2 + 2 * q) = (!s ^^ (decide (i < q) ^^ decide (j < q)))) →
      (∀ s : Bool, ∃ x, b x 0 = s ∧ b x 1 = !s ∧
        ∀ q ≤ 7, b x (2 + 2 * q) = (!s ^^ (decide (i' < q) ^^ decide (j' < q)))) →
    False

open OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1 (still_window)

/-- The cells of a point that changes at slot 0. -/
lemma cells {f : ℕ → Bool} {s : Bool} (h0 : f 0 = s) (h1 : f 1 = !s)
    (anti : ∀ t, f (t + 17) = !(f t))
    (isl : ∀ t, f t ≠ f (t + 1) → f (t + 1) = f (t + 2))
    (gr : ((Finset.range 17).filter (fun t => f t ≠ f (t + 1))).card = 3) :
    ∃ i j, i < j ∧ j < 7 ∧
      ∀ q ≤ 7, f (2 + 2 * q) = (!s ^^ (decide (i < q) ^^ decide (j < q))) := by
  have hne : f 0 ≠ f (0 + 1) := by rw [h0, Nat.zero_add, h1]; cases s <;> simp
  have hw := still_window (n := 9) (by omega) rfl anti isl 0 hne
  rw [gr] at hw
  obtain ⟨u, v, huv, hF⟩ := Finset.card_eq_two.mp (Nat.succ_injective hw)
  have main : ∀ i j, i < j → (Finset.range (9 - 2)).filter
      (fun i => f (0 + 2 + 2 * i) ≠ f (0 + 2 + 2 * (i + 1))) = {i, j} → ∃ i j, i < j ∧ j < 7 ∧
      ∀ q ≤ 7, f (2 + 2 * q) = (!s ^^ (decide (i < q) ^^ decide (j < q))) := by
    intro i j hij hF
    have hj : j < 7 := by
      have : j ∈ (Finset.range (9 - 2)).filter
        (fun i => f (0 + 2 + 2 * i) ≠ f (0 + 2 + 2 * (i + 1))) := by rw [hF]; simp
      exact Finset.mem_range.mp (Finset.mem_filter.mp this).1
    refine ⟨i, j, hij, hj, ?_⟩
    intro q
    induction q with
    | zero =>
      intro _
      have := isl 0 hne
      simp only [Nat.zero_add] at this
      simp [← this, h1]
    | succ q ih =>
      intro hq
      have h := ih (by omega)
      have h2 := Finset.ext_iff.mp hF q
      simp only [Finset.mem_filter, Finset.mem_range, show q < 9 - 2 by omega, true_and,
        Finset.mem_insert, Finset.mem_singleton, Nat.zero_add] at h2
      by_cases c : q = i ∨ q = j
      · have h3 := h2.mpr c
        have h4 : f (2 + 2 * (q + 1)) = !(f (2 + 2 * q)) := by
          revert h3; cases f (2 + 2 * q) <;> cases f (2 + 2 * (q + 1)) <;> simp
        rw [h4, h]
        rcases c with c | c
        · subst c
          simp [show ¬ j < q by omega, show ¬ j < q + 1 by omega]
        · subst c
          simp [show i < q by omega, show i < q + 1 by omega]
      · have h4 : f (2 + 2 * (q + 1)) = f (2 + 2 * q) := by
          by_contra hh
          exact c (h2.mp (Ne.symm hh))
        rw [h4, h, show decide (i < q + 1) = decide (i < q) from decide_eq_decide.mpr (by omega),
          show decide (j < q + 1) = decide (j < q) from decide_eq_decide.mpr (by omega)]
  rcases Nat.lt_or_gt_of_ne huv with h | h
  · exact main u v h hF
  · exact main v u h (by rw [hF, Finset.pair_comm])

lemma cases_ok (i j i' j' : ℕ) (h : i < j) (h' : i' < j') :
    (j = i + 1 ∨ j' = i' + 1) ∨
    (i + 1 < j ∧ i' + 1 < j' ∧ j - i + (j' - i') ≤ 6) ∨
    (i + 1 < j ∧ i' + 1 < j' ∧ j - i + (j' - i') = 7) ∨
    (i + 1 < j ∧ i' + 1 < j' ∧ 8 ≤ j - i + (j' - i')) := by
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 N d b s₀ i₀ j₀ k₀ bd rev tri anti isl fit gr pres
  intro x y x' y' x0 x1 y0 y1 hop x0' x1' y0' y1' hop' hne
  have pair : ∀ x y, b x 0 = true → b x 1 = false → b y 0 = false → b y 1 = true →
      (∀ i ≤ 7, b y (2 + 2 * i) = !(b x (2 + 2 * i))) → ∃ i j, i < j ∧ j < 7 ∧
      (∀ q ≤ 7, b x (2 + 2 * q) = (!true ^^ (decide (i < q) ^^ decide (j < q)))) ∧
      ∀ s : Bool, ∃ x, b x 0 = s ∧ b x 1 = !s ∧
      ∀ q ≤ 7, b x (2 + 2 * q) = (!s ^^ (decide (i < q) ^^ decide (j < q))) := by
    intro x y x0 x1 y0 y1 hop
    obtain ⟨i, j, hij, hj, hc⟩ := cells x0 x1 (anti x) (isl x) (gr x)
    refine ⟨i, j, hij, hj, hc, ?_⟩
    intro s
    cases s with
    | true => exact ⟨x, x0, x1, hc⟩
    | false =>
      refine ⟨y, y0, y1, ?_⟩
      intro q hq
      rw [hop q hq, hc q hq]
      cases (decide (i < q) ^^ decide (j < q)) <;> rfl
  obtain ⟨i, j, hij, hj, hc, sp⟩ := pair x y x0 x1 y0 y1 hop
  obtain ⟨i', j', hij', hj', hc', sp'⟩ := pair x' y' x0' x1' y0' y1' hop'
  have ne : (i, j) ≠ (i', j') := by
    intro e
    rw [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨q, hq, h⟩ := hne
    exact h ((hc q hq).trans (hc' q hq).symm)
  rcases cases_ok i j i' j' hij hij' with h | h | h | h
  · exact h1 d b s₀ i₀ j₀ k₀ bd rev tri anti isl fit pres i j i' j' hij hj hij' hj' ne h sp sp'
  · exact h2 d b s₀ i₀ j₀ k₀ bd rev tri anti isl fit pres i j i' j' hij hj hij' hj' ne h sp sp'
  · exact h3 d b s₀ i₀ j₀ k₀ bd rev tri anti isl fit pres i j i' j' hij hj hij' hj' ne h sp sp'
  · exact h4 d b s₀ i₀ j₀ k₀ bd rev tri anti isl fit pres i j i' j' hij hj hij' hj' ne h sp sp'

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1_H2_R1
