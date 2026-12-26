import OMAReductions.R_oeis_a288760_R1

namespace OMA.R_oeis_a288760_R1_H2_R1

open OMA.S_oeis_a288760

/-- Inclusion of the six-element second-round seed `{0, 1/2, 1, 2, 3, 4} ⊆ S 5`, together with its exact cardinality `6`. -/
def H1 : Prop :=
  ({0, (1 / 2 : ℚ), 1, 2, 3, 4} : Finset ℚ) ⊆ S 5 ∧
    ({0, (1 / 2 : ℚ), 1, 2, 3, 4} : Finset ℚ).card = 6

/-- Remaining bounded sixth-step outputs outside `{0, 1/2, 1, 2, 3, 4}` (`card = 108805486`). -/
def H2 : Prop :=
  ∃ t : Finset ℚ, ({0, (1 / 2 : ℚ), 1, 2, 3, 4} : Finset ℚ) ⊆ t ∧ t ⊆ S 5 ∧ t.card = 37761 ∧
    (((((t ×ˢ t).biUnion (fun xy => {xy.1 + xy.2, xy.1 - xy.2, xy.1 * xy.2, xy.1 / xy.2})).filter
        (fun q => 0 ≤ q ∧ q.num.natAbs ≤ 32768 ∧ q.den ≤ 32768)) \
      ({0, (1 / 2 : ℚ), 1, 2, 3, 4} : Finset ℚ)).card = 108805486)

lemma seed_in_bounded {t : Finset ℚ} (hs : ({0, (1 / 2 : ℚ), 1, 2, 3, 4} : Finset ℚ) ⊆ t) :
    ({0, (1 / 2 : ℚ), 1, 2, 3, 4} : Finset ℚ) ⊆
      (((t ×ˢ t).biUnion (fun xy => {xy.1 + xy.2, xy.1 - xy.2, xy.1 * xy.2, xy.1 / xy.2})).filter
        (fun q => 0 ≤ q ∧ q.num.natAbs ≤ 32768 ∧ q.den ≤ 32768)) := by
  have h1 : (1 : ℚ) ∈ t := hs (by simp)
  intro q hq
  have hqt : q ∈ t := hs hq
  have hmem : q ∈ (t ×ˢ t).biUnion (fun xy => {xy.1 + xy.2, xy.1 - xy.2, xy.1 * xy.2, xy.1 / xy.2}) := by
    refine Finset.mem_biUnion.mpr ⟨(q, 1), Finset.mem_product.mpr ⟨hqt, h1⟩, ?_⟩
    simp
  refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem main : H1 → H2 → OMA.R_oeis_a288760_R1.H2 := by
  rintro ⟨_, hcard6⟩ ⟨t, hst, ht5, hcardt, hdiff⟩
  refine ⟨t, ht5, hcardt, ?_⟩
  have hsub := seed_in_bounded hst
  have hsum := Finset.card_sdiff_add_card_eq_card hsub
  omega

end OMA.R_oeis_a288760_R1_H2_R1
