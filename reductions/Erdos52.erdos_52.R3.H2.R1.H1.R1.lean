import OMAReductions.R_Erdos52_erdos_52_R3_H2_R1

/-!
View each ordered pair as an edge between its sum and its product.
The remaining arithmetic problem asks for a low degree vertex even after
arbitrarily deleting up to half the edges. Degrees count ordered pairs.
The generic pruning argument maximizes edges minus a cost per active vertex.
-/

namespace OMA.R_Erdos52_erdos_52_R3_H2_R1_H1_R1

open Finset
open scoped Pointwise

/-- A dense collection of pairs has a sum or product of subpolynomial positive
multiplicity within that collection. -/
def H1 : Prop := ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ K : ℝ, 0 < K ∧
  ∀ A : Finset ℤ, (∀ a ∈ A, 0 < a) → ∀ E : Finset (ℤ × ℤ), E ⊆ A ×ˢ A →
  (A.card : ℝ)^2 / 2 < E.card →
  (∃ y ∈ E.image (fun p => p.1 + p.2),
    ((E.filter fun p => p.1 + p.2 = y).card : ℝ) < K * (A.card : ℝ)^ε) ∨
  (∃ y ∈ E.image (fun p => p.1 * p.2),
    ((E.filter fun p => p.1 * p.2 = y).card : ℝ) < K * (A.card : ℝ)^ε)

/-- Pruning for arbitrary pairs of labels. -/
def H2 : Prop := ∀ S : Finset (ℤ × ℤ), ∀ f g : ℤ × ℤ → ℤ, ∀ t : ℝ, 0 ≤ t →
  (∀ E ⊆ S, (S.card : ℝ) / 2 < E.card →
    (∃ y ∈ E.image f, ((E.filter fun p => f p = y).card : ℝ) < t) ∨
    (∃ y ∈ E.image g, ((E.filter fun p => g p = y).card : ℝ) < t)) →
  (S.card : ℝ) / 2 ≤ t * ((S.image f).card + ((S.image g).card : ℝ))

lemma remove_light (E : Finset (ℤ × ℤ)) (f g : ℤ × ℤ → ℤ) (t : ℝ)
    (ht : 0 ≤ t) (h : (∃ y ∈ E.image f, ((E.filter fun p => f p = y).card : ℝ) < t)) :
    ∃ D ⊆ E, (E.card : ℝ) - t * ((E.image f).card + ((E.image g).card : ℝ)) <
      (D.card : ℝ) - t * ((D.image f).card + ((D.image g).card : ℝ)) := by
  obtain ⟨y, hy, hl⟩ := h
  let D := E.filter fun p => ¬ f p = y
  have hd : D ⊆ E := filter_subset _ _
  refine ⟨D, hd, ?_⟩
  have hf : D.image f ⊆ (E.image f).erase y := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    exact mem_erase.mpr ⟨(mem_filter.mp hp).2, mem_image_of_mem _ (hd hp)⟩
  have h₁ : ((D.image f).card : ℝ) + 1 ≤ (E.image f).card := by
    exact_mod_cast (card_le_card hf |> Nat.succ_le_succ).trans_eq (card_erase_add_one hy)
  have h₂ : ((D.image g).card : ℝ) ≤ (E.image g).card := by
    exact_mod_cast card_le_card (image_subset_image hd (f := g))
  have he : ((E.filter fun p => f p = y).card : ℝ) + D.card = E.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := E) (fun p => f p = y)
  linarith [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) ht]

lemma pruning : H2 := by
  intro S f g t ht h
  let score := fun E : Finset (ℤ × ℤ) =>
    (E.card : ℝ) - t * ((E.image f).card + ((E.image g).card : ℝ))
  obtain ⟨E, he, hm⟩ := exists_max_image S.powerset score (powerset_nonempty S)
  have hs := mem_powerset.mp he
  have small : (E.card : ℝ) ≤ (S.card : ℝ) / 2 := by
    by_contra! hb
    rcases h E hs hb with hf | hg
    · obtain ⟨D, hd, hi⟩ := remove_light E f g t ht hf
      exact (hm D (mem_powerset.mpr (hd.trans hs))).not_gt hi
    · obtain ⟨D, hd, hi⟩ := remove_light E g f t ht hg
      apply (hm D (mem_powerset.mpr (hd.trans hs))).not_gt
      dsimp [score]
      linarith
  have best := hm S (mem_powerset.mpr (Subset.refl S))
  have upper : score E ≤ E.card := sub_le_self _ (by positivity)
  dsimp [score] at best upper
  linarith

theorem main : H1 → H2 → OMA.R_Erdos52_erdos_52_R3_H2_R1.H1 := by
  intro h prune ε hε hε'
  obtain ⟨K, hk, ha⟩ := h ε hε hε'
  refine ⟨1 / (4 * K), by positivity, ?_⟩
  intro A hp
  by_cases hz : A.card = 0
  · rw [hz, Nat.cast_zero, Real.zero_rpow (by linarith : 2 - ε ≠ 0), mul_zero]
    positivity
  have hn : 0 < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hc : ((A ×ˢ A).card : ℝ) = (A.card : ℝ)^2 := by
    rw [card_product, Nat.cast_mul, sq]
  have b := prune (A ×ˢ A) (fun p => p.1 + p.2) (fun p => p.1 * p.2)
    (K * (A.card : ℝ)^ε) (by positivity) (by rw [hc]; exact ha A hp)
  rw [hc, image_add_product, image_mul_product] at b
  have hm : ((A + A).card : ℝ) + (A * A).card ≤
      2 * (max (A + A).card (A * A).card : ℝ) := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have bound := b.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [Real.rpow_sub hn, Real.rpow_two]
  field_simp
  linarith

end OMA.R_Erdos52_erdos_52_R3_H2_R1_H1_R1
