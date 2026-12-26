import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R3_H2_R2

open Filter Erdos142


/-- The dyadic extremum is attained. -/
def H1 : Prop :=
  ∀ k j : ℕ, 3 ≤ k → ∃ A : Finset ℕ, (A ⊆ Finset.Icc 1 (2 ^ j) ∧ (A : Set ℕ).IsAPOfLengthFree k) ∧ A.card = r k (2 ^ j)

lemma attainment : H1 := by
  intro k j hk
  let S := {m : ℕ | ∃ A : Finset ℕ, (A ⊆ Finset.Icc 1 (2 ^ j) ∧ (A : Set ℕ).IsAPOfLengthFree k) ∧ A.card = m}
  have hn : S.Nonempty := by
    refine ⟨0, ∅, ⟨by simp, ?_⟩, rfl⟩
    intro T hT hAP
    have he : T = ∅ := Set.eq_empty_of_subset_empty (by simpa using hT)
    subst T
    have hp : 0 < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hp hAP).elim
  have hb : BddAbove S := by
    refine ⟨(Finset.Icc 1 (2 ^ j : ℕ)).card, ?_⟩
    rintro m ⟨A, hA, rfl⟩
    exact Finset.card_le_card hA.1
  obtain ⟨A, hA, he⟩ := Nat.sSup_mem hn hb
  refine ⟨A, hA, he.trans ?_⟩
  unfold r Set.IsAPOfLengthFree.maxCard
  simp only [S, and_assoc, exists_prop]

/-- A single density increment. The shorter scale is chosen freely, with
a gain in reciprocal density proportional to the number of exponents lost. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 0 → ∀ C : ℝ, 0 < C →
    ∀ᶠ j : ℕ in atTop, ∀ A : Finset ℕ, (A ⊆ Finset.Icc 1 (2 ^ j) ∧ (A : Set ℕ).IsAPOfLengthFree k) → 0 < A.card →
      ∃ i : ℕ, i < j ∧ ∃ B : Finset ℕ, (B ⊆ Finset.Icc 1 (2 ^ i) ∧ (B : Set ℕ).IsAPOfLengthFree k) ∧ 0 < B.card ∧
        (2 : ℝ)^i / B.card + C * ((j : ℝ) - i) ≤ (2 : ℝ)^j / A.card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R3.H2 := by
  intro hmax hstep k hk he ε hε
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hstep k hk he (2 / ε) (by positivity))
  have bound (j : ℕ) (A : Finset ℕ) (ha : (A ⊆ Finset.Icc 1 (2 ^ j) ∧ (A : Set ℕ).IsAPOfLengthFree k)) (hp : 0 < A.card) :
      (2 / ε) * ((j : ℝ) - J) ≤ (2 : ℝ)^j / A.card := by
    induction j using Nat.strong_induction_on generalizing A with
    | h j ih =>
      by_cases hj : J ≤ j
      · obtain ⟨i, hi, B, hb, hpos, hg⟩ := hJ j hj A ha hp
        linarith [ih i hi B hb hpos]
      · have hj' : (j : ℝ) ≤ J := by exact_mod_cast (show j ≤ J by omega)
        exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (sub_nonpos.mpr hj')) (by positivity)
  filter_upwards [eventually_ge_atTop (2*J), eventually_gt_atTop (0 : ℕ)] with j hj hp
  apply le_trans (sub_le_self _ (by positivity))
  obtain ⟨A, ha, hcard⟩ := hmax k j hk
  rw [← hcard]
  by_cases h : 0 < A.card
  · have hj' : 2 * (J : ℝ) ≤ j := by exact_mod_cast hj
    have haux : (j : ℝ) / ε ≤ (2 : ℝ)^j / A.card := by
      apply le_trans _ (bound j A ha h)
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hε.le
    have hpos : (0 : ℝ) < A.card := by exact_mod_cast h
    have hjpos : (0 : ℝ) < j := by exact_mod_cast hp
    rw [div_le_div_iff₀ hε hpos] at haux
    rw [div_le_div_iff₀ (by positivity) hjpos]
    linarith
  · simp [Nat.eq_zero_of_not_pos h, div_nonneg hε.le (Nat.cast_nonneg j)]

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R3_H2_R2
