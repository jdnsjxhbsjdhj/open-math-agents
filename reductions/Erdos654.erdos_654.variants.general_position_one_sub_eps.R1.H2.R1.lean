import OMAReductions.R_Erdos654_erdos_654_variants_general_position_one_sub_eps_R1

-- Reduction Erdos654.erdos_654.variants.general_position_one_sub_eps.R1.H2.R1 of step Erdos654.erdos_654.variants.general_position_one_sub_eps.R1.H2
-- Credit: @MacChan1203

namespace OMA.R_Erdos654_erdos_654_variants_general_position_one_sub_eps_R1_H2_R1

open EuclideanGeometry Filter Finset
open scoped Classical

/- Join two different endpoints if their perpendicular bisector meets A.
   C(p) counts common neighbours for an ordered pair p, including the diagonal.
   A shell with two points gives two oriented bases. Each oriented base has
   at most two possible centres by noncollinearity. Thus the shell count is
   bounded by the degree sum. Cauchy-Schwarz and double counting two-edge
   walks give the finite inequality below. -/
def H1 : Prop :=
  ∀ A : Finset ℝ², InGeneralPosition A →
    let E := fun y z : ℝ² => y ≠ z ∧ ∃ x ∈ A, dist y x = dist z x
    let C := fun p : ℝ² × ℝ² => #(A.filter fun z => E p.1 z ∧ E p.2 z)
    (((∑ x ∈ A,
      #(((A.erase x).image fun y ↦ dist y x).filter
        fun r ↦ #((A.erase x).filter fun y ↦ dist y x = r) = 2) : ℕ) : ℝ) ^ 2)
      ≤ (#A : ℝ) * ∑ p ∈ A ×ˢ A, (C p : ℝ)

/-- Only a small fraction of pairs have linearly many common neighbours.
The witnessing centres for the two edges may differ. -/
def H2 : Prop :=
  ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n → InGeneralPosition A →
    let E := fun y z : ℝ² => y ≠ z ∧ ∃ x ∈ A, dist y x = dist z x
    let C := fun p : ℝ² × ℝ² => #(A.filter fun z => E p.1 z ∧ E p.2 z)
    (#((A ×ˢ A).filter fun p => δ * (n : ℝ) < (C p : ℝ)) : ℝ) ≤ δ * (n : ℝ) ^ 2

lemma truncate_sum {α : Type} (s : Finset α) (f : α → ℝ) (t b : ℝ)
    (ht : 0 ≤ t) (hb : ∀ p ∈ s, f p ≤ b) :
    ∑ p ∈ s, f p ≤ (#s : ℝ) * t + (#(s.filter fun p => t < f p) : ℝ) * b := by
  calc
    _ ≤ ∑ p ∈ s, (t + if t < f p then b else 0) := by
      refine sum_le_sum fun p hp => ?_
      by_cases h : t < f p
      · rw [if_pos h]
        exact (hb p hp).trans (le_add_of_nonneg_left ht)
      · rw [if_neg h, add_zero]
        exact le_of_not_gt h
    _ = _ := by
      rw [sum_add_distrib, ← Finset.sum_filter]
      simp only [sum_const, nsmul_eq_mul]

theorem main : H1 → H2 → OMA.R_Erdos654_erdos_654_variants_general_position_one_sub_eps_R1.H2 := by
  intro hfin hs ε he
  let δ : ℝ := ε ^ 2 / 2
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [hs δ hd] with n hn
  intro A ha hg
  let E := fun y z : ℝ² => y ≠ z ∧ ∃ x ∈ A, dist y x = dist z x
  let C := fun p : ℝ² × ℝ² => #(A.filter fun z => E p.1 z ∧ E p.2 z)
  have hr : (#((A ×ˢ A).filter fun p => δ * (n : ℝ) < (C p : ℝ)) : ℝ)
      ≤ δ * (n : ℝ) ^ 2 := hn A ha hg
  have hb : ∀ p ∈ A ×ˢ A, (C p : ℝ) ≤ (n : ℝ) := by
    intro p _
    have h : C p ≤ n := (card_filter_le _ _).trans ha.le
    exact_mod_cast h
  have hu := truncate_sum (A ×ˢ A) (fun p => (C p : ℝ)) (δ * n) n
    (by positivity) hb
  rw [card_product, ha, Nat.cast_mul] at hu
  have hm : (n : ℝ) * (∑ p ∈ A ×ˢ A, (C p : ℝ)) ≤ (ε * (n : ℝ) ^ 2) ^ 2 := by
    calc
      _ ≤ (n : ℝ) * (((n : ℝ) * n) * (δ * n) + δ * (n : ℝ) ^ 2 * n) :=
        mul_le_mul_of_nonneg_left
          (hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hr (by positivity)))) (by positivity)
      _ = _ := by unfold δ; ring
  have hf := hfin A hg
  rw [ha] at hf
  have hsq := hf.trans hm
  exact le_of_sq_le_sq hsq (by positivity)

end OMA.R_Erdos654_erdos_654_variants_general_position_one_sub_eps_R1_H2_R1
