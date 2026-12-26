import OMAReductions.R_Erdos120_erdos_120_R1_H2_R1_H1_R2

/-!
# Erdős 120 via weighted finite families on a single open scale interval

Write a copy with first point x as x + d (a k - a 0). A certificate for
(x,d) consists of a set B containing x and a list of cells each visited by
the copy. Neither the visits nor their indices need be uniform in (x,d).

H1 asks for certificates on just one box. Charge a cell its outer measure
times p. Charge a certificate with r cells the outer measure of B times
(1-p)^r. The latter discount allows the total mass of the B sets to grow
with r. No bound on the number of cells or on the scale resolution is needed.

H2 is proved here by conditional expectation. Selected cells and the anchor
sets of uncovered certificates form a hole of measure at most 2p. Rational
affine pullbacks, with a summable budget including the Jacobians, remove
all copies of either orientation. The construction of H1 remains open.

Source: https://www.erdosproblems.com/120
-/

-- Credit: @winsid96

namespace OMA.R_Erdos120_erdos_120_R1_H2_R1_H1_R2_H1_R1

open Filter Topology MeasureTheory Erdos120
open scoped ENNReal

/-- A pattern j certifies that each cell in T j contains a point of the copy.
The first point lies in B j. Multiple patterns and overlaps are allowed.
The empty pattern admits exceptional anchors at full cost. -/
def H1 : Prop :=
  ∀ a : ℕ → ℝ, StrictAnti a → (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
    (∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ᶠ n in atTop, a (n + 1) ≤ r * a n) →
    Summable a →
    ∃ u v : ℝ, 0 < u ∧ u < v ∧
      ∀ p : ℝ≥0∞, 0 < p → p ≤ 1 →
      ∃ (m n : ℕ) (C : Fin m → Set ℝ) (B : Fin n → Set ℝ) (T : Fin n → Finset (Fin m)),
        (∑ i, volume (C i)) ≤ 1 ∧
        (∑ j, (1 - p) ^ (T j).card * volume (B j)) ≤ p ∧
        ∀ x d : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 → d ∈ Set.Ioo u v →
          ∃ j, x ∈ B j ∧ ∀ i ∈ T j, ∃ k, x + d * (a k - a 0) ∈ C i

/-- Finite weighted alteration. Pay for selected vertices and uncovered edges. -/
def H2 : Prop :=
  ∀ (m n : ℕ) (C : Fin m → ℝ≥0∞) (B : Fin n → ℝ≥0∞) (T : Fin n → Finset (Fin m))
    (p : ℝ≥0∞), p ≤ 1 →
    ∃ s : Finset (Fin m),
      (∑ i ∈ s, C i) + (∑ j, if Disjoint s (T j) then B j else 0) ≤
        p * (∑ i, C i) + ∑ j, (1 - p) ^ (T j).card * B j

/-- Rational affine changes move any parameters into the given open box. -/
lemma move_to_box {u v d : ℝ} (hu : 0 < u) (huv : u < v) (hd : d ≠ 0) (x : ℝ) :
    ∃ q : {q : ℚ // q ≠ 0} × ℚ,
      ((q.1.val : ℝ) * x + q.2) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (q.1.val : ℝ) * d ∈ Set.Ioo u v := by
  have hex : ∃ r : ℚ, (r : ℝ) * d ∈ Set.Ioo u v := by
    rcases lt_or_gt_of_ne hd with h | h
    · obtain ⟨r, hr, hs⟩ := exists_rat_btwn (show v / d < u / d from
        (div_lt_iff_of_neg h).mpr (by rw [div_mul_cancel₀ _ hd]; exact huv))
      exact ⟨r, (lt_div_iff_of_neg h).mp hs, (div_lt_iff_of_neg h).mp hr⟩
    · obtain ⟨r, hr, hs⟩ := exists_rat_btwn (div_lt_div_of_pos_right huv h)
      exact ⟨r, (div_lt_iff₀ h).mp hr, (lt_div_iff₀ h).mp hs⟩
  obtain ⟨r, hr⟩ := hex
  have hn : r ≠ 0 := by
    intro h
    have hx := lt_trans hu hr.1
    simp [h] at hx
  obtain ⟨s, hs, ht⟩ := exists_rat_btwn (show -((r : ℝ) * x) < 1 - r * x by linarith)
  refine ⟨(⟨r, hn⟩, s), ?_, hr⟩
  change 0 < (r : ℝ) * x + s ∧ (r : ℝ) * x + s < 1
  constructor <;> linarith

/-- Cover the whole parameter plane with rational pullbacks. No regularity of
the local holes is needed. Take a measurable envelope after forming the union. -/
lemma transfer (a : ℕ → ℝ) {u v : ℝ} (hu : 0 < u) (huv : u < v)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ U : Set ℝ, volume U ≤ ε ∧
      ∀ x d : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 → d ∈ Set.Ioo u v →
        ∃ k, x + d * (a k - a 0) ∈ U) :
    Erdos120For (Set.range a) := by
  let I := {q : ℚ // q ≠ 0} × ℚ
  let w : I → ℝ≥0∞ := fun q => ENNReal.ofReal |(q.1.val : ℝ)⁻¹|
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable
    (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) w (fun _ => ENNReal.ofReal_ne_top)
  choose U hU hit using fun i => h (δ i) (by exact_mod_cast hδ i)
  let V : I → Set ℝ := fun q => (fun z : ℝ => (q.1.val : ℝ) * z + q.2) ⁻¹' U q
  have small : volume (⋃ q, V q) < 1 := by
    refine lt_of_le_of_lt (measure_iUnion_le V) (lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_) hsum)
    intro q
    have hn : (q.1.val : ℝ) ≠ 0 := by exact_mod_cast q.1.property
    change volume ((fun z : ℝ => (q.1.val : ℝ) * z) ⁻¹'
      ((fun z : ℝ => z + q.2) ⁻¹' U q)) ≤ _
    rw [Real.volume_preimage_mul_left hn, measure_preimage_add_right]
    exact mul_le_mul_of_nonneg_left (hU q) (by simp)
  let H := toMeasurable volume (⋃ q, V q)
  refine ⟨Set.Icc 0 1 \ H, measurableSet_Icc.diff (measurableSet_toMeasurable _ _), ?_, ?_⟩
  · refine lt_of_lt_of_le (tsub_pos_iff_lt.mpr ?_) le_measure_sdiff
    simpa [H, measure_toMeasurable, Real.volume_Icc] using small
  · intro d b hd hcopy
    obtain ⟨q, hx, hq⟩ := move_to_box hu huv hd (d * a 0 + b)
    obtain ⟨k, hk⟩ := hit q _ _ hx hq
    apply (hcopy ⟨a k, ⟨k, rfl⟩, rfl⟩).2
    apply subset_toMeasurable volume _
    refine Set.mem_iUnion.mpr ⟨q, ?_⟩
    change (q.1.val : ℝ) * (d * a k + b) + q.2 ∈ U q
    have heq : (q.1.val : ℝ) * (d * a k + b) + q.2 =
        (q.1.val : ℝ) * (d * a 0 + b) + q.2 + q.1.val * d * (a k - a 0) := by ring
    rw [heq]
    exact hk

/-- Either branch costs at most the weighted mean, even for infinite costs. -/
lemma choose_branch {p q : ℝ≥0∞} (hpq : p + q = 1) (x y : ℝ≥0∞) :
    x ≤ p * x + q * y ∨ y ≤ p * x + q * y := by
  rcases le_total x y with h | h
  · left
    calc
      x = p * x + q * x := by rw [← add_mul, hpq, one_mul]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by simp))
  · right
    calc
      y = p * y + q * y := by rw [← add_mul, hpq, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h (by simp)) le_rfl

/-- Conditional expectation with the remaining vertices in A. On selecting i,
set the charge of every edge containing i to zero. -/
lemma round_on {m n : ℕ} (C : Fin m → ℝ≥0∞) (B : Fin n → ℝ≥0∞)
    (T : Fin n → Finset (Fin m)) {p q : ℝ≥0∞} (hpq : p + q = 1)
    (A : Finset (Fin m)) :
    ∃ s ⊆ A, (∑ i ∈ s, C i) + (∑ j, if Disjoint s (T j) then B j else 0) ≤
      p * (∑ i ∈ A, C i) + ∑ j, q ^ (A ∩ T j).card * B j := by
  induction A using Finset.induction_on generalizing B with
  | empty => exact ⟨∅, by simp⟩
  | @insert i A hi ih =>
    let b : Fin n → ℝ≥0∞ := fun j => if i ∈ T j then 0 else B j
    let cost (D : Fin n → ℝ≥0∞) := p * (∑ k ∈ A, C k) + ∑ j, q ^ (A ∩ T j).card * D j
    have eq : p * (C i + cost b) + q * cost B =
        p * (∑ k ∈ insert i A, C k) + ∑ j, q ^ (insert i A ∩ T j).card * B j := by
      have term (j : Fin n) :
          p * (q ^ (A ∩ T j).card * b j) + q * (q ^ (A ∩ T j).card * B j) =
            q ^ (insert i A ∩ T j).card * B j := by
        by_cases hj : i ∈ T j
        · have hn : i ∉ A ∩ T j := fun h => hi (Finset.mem_inter.mp h).1
          rw [Finset.insert_inter_of_mem hj, Finset.card_insert_of_notMem hn, pow_succ']
          simp [b, hj, mul_assoc]
        · rw [Finset.insert_inter_of_notMem hj]
          simp only [b, if_neg hj, ← add_mul, hpq, one_mul]
      have agg : p * (∑ j, q ^ (A ∩ T j).card * b j) +
          q * (∑ j, q ^ (A ∩ T j).card * B j) =
          ∑ j, q ^ (insert i A ∩ T j).card * B j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => term j)
      let z := p * ∑ k ∈ A, C k
      rw [Finset.sum_insert hi, ← agg]
      unfold cost
      simp only [mul_add]
      have aux : p * z + q * z = z := by rw [← add_mul, hpq, one_mul]
      calc
        _ = p * C i + (p * z + q * z) + (p * (∑ j, q ^ (A ∩ T j).card * b j) +
            q * (∑ j, q ^ (A ∩ T j).card * B j)) := by unfold z; ac_rfl
        _ = _ := by rw [aux]
    rcases choose_branch hpq (C i + cost b) (cost B) with h | h
    · rw [eq] at h
      obtain ⟨s, hs, hs'⟩ := ih b
      refine ⟨insert i s, Finset.insert_subset_insert i hs, le_trans ?_ h⟩
      rw [Finset.sum_insert (show i ∉ s from fun hx => hi (hs hx)), add_assoc]
      refine add_le_add le_rfl (le_trans ?_ hs')
      apply add_le_add le_rfl
      apply le_of_eq
      refine Finset.sum_congr rfl ?_
      intro j _
      by_cases hj : i ∈ T j <;> simp [Finset.disjoint_insert_left, b, hj]
    · rw [eq] at h
      obtain ⟨s, hs, hs'⟩ := ih B
      exact ⟨s, hs.trans (Finset.subset_insert i A), hs'.trans h⟩

theorem alteration : H2 := by
  intro m n C B T p hp
  obtain ⟨s, _, hs⟩ := round_on C B T
    (show p + (1 - p) = 1 by rw [add_comm, tsub_add_cancel_of_le hp]) Finset.univ
  exact ⟨s, by simpa using hs⟩

/-- Turn the two budgets into one hole. The first point itself is available
to remove when none of the certified cells was selected. -/
lemma local_hole (h : H2) (a : ℕ → ℝ) (u v : ℝ)
    (cover : ∀ p : ℝ≥0∞, 0 < p → p ≤ 1 →
      ∃ (m n : ℕ) (C : Fin m → Set ℝ) (B : Fin n → Set ℝ) (T : Fin n → Finset (Fin m)),
        (∑ i, volume (C i)) ≤ 1 ∧
        (∑ j, (1 - p) ^ (T j).card * volume (B j)) ≤ p ∧
        ∀ x d : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 → d ∈ Set.Ioo u v →
          ∃ j, x ∈ B j ∧ ∀ i ∈ T j, ∃ k, x + d * (a k - a 0) ∈ C i)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ U : Set ℝ, volume U ≤ ε ∧
      ∀ x d : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 → d ∈ Set.Ioo u v →
        ∃ k, x + d * (a k - a 0) ∈ U := by
  let p := min (ε / 2) 1
  have hp : 0 < p := lt_min (ENNReal.half_pos hε.ne') zero_lt_one
  have hp' : p ≤ 1 := min_le_right _ _
  obtain ⟨m, n, C, B, T, hC, hB, hc⟩ := cover p hp hp'
  obtain ⟨s, hs⟩ := h m n (fun i => volume (C i)) (fun j => volume (B j)) T p hp'
  let R := Finset.univ.filter fun j => Disjoint s (T j)
  refine ⟨(⋃ i ∈ s, C i) ∪ (⋃ j ∈ R, B j), ?_, ?_⟩
  · refine le_trans (measure_union_le _ _) ?_
    refine le_trans (add_le_add (measure_biUnion_finset_le s C)
      (measure_biUnion_finset_le R B)) ?_
    unfold R
    rw [Finset.sum_filter]
    refine le_trans hs ?_
    have h' : p * (∑ i, volume (C i)) ≤ p := by
      simpa using mul_le_mul_of_nonneg_left hC (by simp)
    have hpe : p ≤ ε / 2 := min_le_left _ _
    exact (add_le_add (h'.trans hpe) (hB.trans hpe)).trans (ENNReal.add_halves ε).le
  · intro x d hx hd
    obtain ⟨j, hj, ht⟩ := hc x d hx hd
    by_cases hr : Disjoint s (T j)
    · refine ⟨0, Or.inr ?_⟩
      rw [sub_self, mul_zero, add_zero]
      exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, hj⟩
    · obtain ⟨i, hi, hi'⟩ := Finset.not_disjoint_iff.mp hr
      obtain ⟨k, hk⟩ := ht i hi'
      exact ⟨k, Or.inl (Set.mem_iUnion₂.mpr ⟨i, hi, hk⟩)⟩

theorem main : H1 → H2 → OMA.R_Erdos120_erdos_120_R1_H2_R1_H1_R2.H1 := by
  intro h₁ h₂ a ha hp ht hd hs
  obtain ⟨u, v, hu, huv, hc⟩ := h₁ a ha hp ht hd hs
  exact ⟨Set.range a, Set.Subset.rfl, transfer a hu huv (local_hole h₂ a u v hc)⟩

end OMA.R_Erdos120_erdos_120_R1_H2_R1_H1_R2_H1_R1
