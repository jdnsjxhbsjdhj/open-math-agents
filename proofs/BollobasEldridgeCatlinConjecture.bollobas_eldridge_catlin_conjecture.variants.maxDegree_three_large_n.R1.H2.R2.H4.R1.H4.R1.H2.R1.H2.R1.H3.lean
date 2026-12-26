import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Sum the pairwise candidate bounds and apply the error budget. -/

open scoped BigOperators

namespace OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3

private def candidateMass {α : Type} (S : Finset α) (A : α → Finset α) : ℕ :=
  ∑ x ∈ S, (A x).card

private def codegreeMass {α : Type} [DecidableEq α] (S : Finset α) (A : α → Finset α) : ℕ :=
  ∑ x ∈ S, ∑ z ∈ S, (A x ∩ A z).card

private def MomentReady {α : Type} [DecidableEq α]
    (X W Y : Finset α) (k : ℕ) (A : α → Finset α) : Prop :=
  X.card = Y.card ∧ Y ⊆ W ∧
  (∀ x ∈ X, A x ⊆ W ∧ k ≤ (A x ∩ Y).card) ∧
  (∀ y ∈ Y, k ≤ (X.filter fun x => y ∈ A x).card) ∧
  (∀ S ⊆ X, k ≤ S.card → k < Y.card →
    0 < codegreeMass S A ∧ (W.card - k) * codegreeMass S A ≤ candidateMass S A ^ 2)

private def PairBounds {α : Type} [DecidableEq α]
    (X W Y : Finset α) (k : ℕ) (A : α → Finset α) : Prop :=
  X.card = Y.card ∧ Y ⊆ W ∧ 0 < k ∧
  (∀ x ∈ X, A x ⊆ W ∧ k ≤ (A x ∩ Y).card) ∧
  (∀ y ∈ Y, k ≤ (X.filter fun x => y ∈ A x).card) ∧
  ∃ (L : α → ℕ) (B : Finset (α × α)) (a e : ℕ),
    0 < a ∧ (∀ x ∈ X, a ≤ L x ∧ L x ≤ (A x).card) ∧
    (∀ x ∈ X, ∀ z ∈ X, (x, z) ∉ B →
      W.card * (A x ∩ A z).card ≤ L x * L z + e) ∧
    W.card * (k ^ 2 * e + W.card ^ 2 * B.card) ≤ k ^ 3 * a ^ 2

theorem solve : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1.H3 := by
  classical
  intro α _ X W Y k A h
  obtain ⟨hXY, hYW, hk, hrow, hcol, L, B, a, e, ha, hL, hp, he⟩ := h
  refine ⟨hXY, hYW, hrow, hcol, ?_⟩
  intro S hS hkS hkY
  let w := W.card
  let t := ∑ x ∈ S, L x
  let P := S ×ˢ S
  have hkw : k ≤ w := hkY.le.trans (Finset.card_le_card hYW)
  have hw : 0 < w := hk.trans_le hkw
  have ht : S.card * a ≤ t := by
    calc
      S.card * a = ∑ _x ∈ S, a := by simp
      _ ≤ t := Finset.sum_le_sum fun x hx => (hL x (hS hx)).1
  have htm : t ≤ candidateMass S A := Finset.sum_le_sum fun x hx => (hL x (hS hx)).2
  have hpos : 0 < codegreeMass S A := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (hk.trans_le hkS)
    have hax : 0 < (A x).card := ha.trans_le ((hL x (hS hx)).1.trans (hL x (hS hx)).2)
    have hdiag : (A x).card ≤ ∑ z ∈ S, (A x ∩ A z).card := by
      simpa using Finset.single_le_sum (f := fun z => (A x ∩ A z).card)
        (fun z _ => Nat.zero_le _) hx
    exact hax.trans_le (hdiag.trans (Finset.single_le_sum (f := fun x => ∑ z ∈ S, (A x ∩ A z).card)
      (fun x _ => Nat.zero_le _) hx))
  refine ⟨hpos, ?_⟩
  let err := S.card ^ 2 * e + w ^ 2 * B.card
  have hsum : w * codegreeMass S A ≤ t ^ 2 + err := by
    calc
      w * codegreeMass S A = ∑ p ∈ P, w * (A p.1 ∩ A p.2).card := by
        simp [P, codegreeMass, Finset.sum_product, Finset.mul_sum]
      _ ≤ ∑ p ∈ P, ((L p.1 * L p.2 + e) + (if p ∈ B then w ^ 2 else 0)) := by
        refine Finset.sum_le_sum fun p hmem => ?_
        obtain ⟨hx, hz⟩ := Finset.mem_product.mp hmem
        by_cases hb : p ∈ B
        · have hcard : (A p.1 ∩ A p.2).card ≤ w :=
            Finset.card_le_card (fun z h => (hrow p.1 (hS hx)).1 (Finset.mem_inter.mp h).1)
          simp only [hb, if_true]
          calc
            w * (A p.1 ∩ A p.2).card ≤ w ^ 2 := by
              rw [pow_two]
              exact Nat.mul_le_mul_left _ hcard
            _ ≤ _ := Nat.le_add_left _ _
        · simpa [hb] using hp p.1 (hS hx) p.2 (hS hz) hb
      _ = t ^ 2 + S.card ^ 2 * e + (P ∩ B).card * w ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [P, t, pow_two, Finset.sum_product, Finset.mul_sum, Finset.sum_mul, Finset.filter_mem_eq_inter, Nat.mul_comm]
      _ ≤ t ^ 2 + err := by
        have hbad : (P ∩ B).card ≤ B.card :=
          Finset.card_le_card (fun p h => (Finset.mem_inter.mp h).2)
        dsimp only [err]
        rw [← Nat.add_assoc, mul_comm (w ^ 2) B.card]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hbad) _
  have herror : w * err ≤ k * t ^ 2 := by
    have hkpos : 0 < k ^ 2 := pow_pos hk _
    have hksq : k ^ 2 ≤ S.card ^ 2 := Nat.pow_le_pow_left hkS _
    apply Nat.le_of_mul_le_mul_left ?_ hkpos
    calc
      k ^ 2 * (w * err) = w * (S.card ^ 2 * (k ^ 2 * e) + k ^ 2 * (w ^ 2 * B.card)) := by
        dsimp [err]
        ring
      _ ≤ w * (S.card ^ 2 * (k ^ 2 * e) + S.card ^ 2 * (w ^ 2 * B.card)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hksq) _)
      _ = S.card ^ 2 * (w * (k ^ 2 * e + w ^ 2 * B.card)) := by ring
      _ ≤ S.card ^ 2 * (k ^ 3 * a ^ 2) := Nat.mul_le_mul_left _ he
      _ = k ^ 2 * (k * (S.card * a) ^ 2) := by ring
      _ ≤ k ^ 2 * (k * t ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))
  have hcancel : w * ((w - k) * codegreeMass S A) ≤ w * t ^ 2 := by
    calc
      _ = (w - k) * (w * codegreeMass S A) := by ring
      _ ≤ (w - k) * (t ^ 2 + err) := Nat.mul_le_mul_left _ hsum
      _ = (w - k) * t ^ 2 + (w - k) * err := by ring
      _ ≤ (w - k) * t ^ 2 + k * t ^ 2 :=
        Nat.add_le_add_left ((Nat.mul_le_mul_right _ (Nat.sub_le w k)).trans herror) _
      _ = w * t ^ 2 := by rw [← Nat.add_mul, Nat.sub_add_cancel hkw]
  exact (Nat.le_of_mul_le_mul_left hcancel hw).trans (Nat.pow_le_pow_left htm _)

end OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1.H3 := by
  exact OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3.solve
