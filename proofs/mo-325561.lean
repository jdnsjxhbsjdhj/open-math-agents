import OMAStatements.S_mo_325561
import Mathlib

open OMA.S_mo_325561

namespace OMAMo325561Proof

private lemma group_part :
    Fintype.card B2Elem = 8 ∧
    (∀ x y z : B2Elem, mulB2 (mulB2 x y) z = mulB2 x (mulB2 y z)) ∧
    (∀ x : B2Elem, mulB2 .e x = x ∧ mulB2 x .e = x ∧
      mulB2 x (invB2 x) = .e ∧ mulB2 (invB2 x) x = .e) ∧
    mulB2 .s0 .s0 = .e ∧ mulB2 .s1 .s1 = .e ∧
    mulB2 .s01 .s01 = mulB2 .s10 .s10 ∧
    mulB2 (mulB2 .s01 .s01) (mulB2 .s01 .s01) = .e := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma step_descR {x y : B2Elem} (h : klLeftStep x y) : descR y ⊆ descR x := by
  have hall : ∀ a b : B2Elem, klLeftStep a b → descR b ⊆ descR a := by
    intro a b hab
    cases a <;> cases b <;> first
    | decide
    | (exfalso; simp [klLeftStep, descL, lenB2, mulB2, mulSL, sGen] at hab)
  exact hall x y h

private lemma leL_descR {x y : B2Elem} (h : leL x y) : descR y ⊆ descR x := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | tail _ hstep ih => exact (step_descR hstep).trans ih

private lemma leL_imp_cell_le {x y : B2Elem} (h : leL x y) :
    descR y ⊆ descR x := leL_descR h

private lemma equivL_iff (x y : B2Elem) : equivL x y ↔ leftCellIdx x = leftCellIdx y := by
  have hs0_10 : klLeftStep .s0 .s10 := by
    refine ⟨⟨0, by decide, by decide⟩, Or.inl ⟨by decide, 1, by decide⟩⟩
  have h10_s0 : klLeftStep .s10 .s0 := by
    refine ⟨⟨1, by decide, by decide⟩, Or.inr ⟨by decide, 1, by decide⟩⟩
  have h10_010 : klLeftStep .s10 .s010 := by
    refine ⟨⟨1, by decide, by decide⟩, Or.inl ⟨by decide, 0, by decide⟩⟩
  have h010_10 : klLeftStep .s010 .s10 := by
    refine ⟨⟨0, by decide, by decide⟩, Or.inr ⟨by decide, 0, by decide⟩⟩
  have hs1_01 : klLeftStep .s1 .s01 := by
    refine ⟨⟨1, by decide, by decide⟩, Or.inl ⟨by decide, 0, by decide⟩⟩
  have h01_s1 : klLeftStep .s01 .s1 := by
    refine ⟨⟨0, by decide, by decide⟩, Or.inr ⟨by decide, 0, by decide⟩⟩
  have h01_101 : klLeftStep .s01 .s101 := by
    refine ⟨⟨0, by decide, by decide⟩, Or.inl ⟨by decide, 1, by decide⟩⟩
  have h101_01 : klLeftStep .s101 .s01 := by
    refine ⟨⟨1, by decide, by decide⟩, Or.inr ⟨by decide, 1, by decide⟩⟩
  have heq_of_step : ∀ {a b : B2Elem}, klLeftStep a b → klLeftStep b a → equivL a b :=
    fun h1 h2 => ⟨Relation.ReflTransGen.single h1, Relation.ReflTransGen.single h2⟩
  have heq_trans : ∀ {a b c : B2Elem}, equivL a b → equivL b c → equivL a c :=
    fun h1 h2 => ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩
  have hdesc_eq_cell : ∀ a b : B2Elem, descR a = descR b → leftCellIdx a = leftCellIdx b := by
    decide
  constructor
  · intro ⟨h1, h2⟩
    exact hdesc_eq_cell x y (Finset.Subset.antisymm (leL_descR h2) (leL_descR h1))
  · intro hidx
    have hcell1 : equivL .s0 .s10 := heq_of_step hs0_10 h10_s0
    have hcell1' : equivL .s10 .s010 := heq_of_step h10_010 h010_10
    have hcell2 : equivL .s1 .s01 := heq_of_step hs1_01 h01_s1
    have hcell2' : equivL .s01 .s101 := heq_of_step h01_101 h101_01
    cases x <;> cases y <;> simp [leftCellIdx] at hidx
    · exact ⟨.refl, .refl⟩
    · exact ⟨.refl, .refl⟩
    · exact hcell1
    · exact heq_trans hcell1 hcell1'
    · exact ⟨.refl, .refl⟩
    · exact hcell2
    · exact heq_trans hcell2 hcell2'
    · exact ⟨hcell2.2, hcell2.1⟩
    · exact ⟨.refl, .refl⟩
    · exact hcell2'
    · exact ⟨hcell1.2, hcell1.1⟩
    · exact ⟨.refl, .refl⟩
    · exact hcell1'
    · exact ⟨(heq_trans hcell1 hcell1').2, (heq_trans hcell1 hcell1').1⟩
    · exact ⟨hcell1'.2, hcell1'.1⟩
    · exact ⟨.refl, .refl⟩
    · exact ⟨(heq_trans hcell2 hcell2').2, (heq_trans hcell2 hcell2').1⟩
    · exact ⟨hcell2'.2, hcell2'.1⟩
    · exact ⟨.refl, .refl⟩
    · exact ⟨.refl, .refl⟩

private lemma equivL_descR (x y : B2Elem) (h : equivL x y) : descR x = descR y :=
  Finset.Subset.antisymm (leL_descR h.2) (leL_descR h.1)

private lemma equivLR_iff (x y : B2Elem) : equivLR x y ↔ twoSidedIdx x = twoSidedIdx y := by
  have hinv_idx : ∀ a : B2Elem, twoSidedIdx (invB2 a) = twoSidedIdx a := by decide
  have hleft_idx : ∀ a b : B2Elem, leftCellIdx a = leftCellIdx b → twoSidedIdx a = twoSidedIdx b := by decide
  have hmerge : equivLR .s0 .s01 :=
    Relation.EqvGen.rel _ _ (Or.inr ((equivL_iff _ _).mpr (by decide)))
  have hL : ∀ {a b : B2Elem}, leftCellIdx a = leftCellIdx b → equivLR a b :=
    fun h => Relation.EqvGen.rel _ _ (Or.inl ((equivL_iff _ _).mpr h))
  have hconn : ∀ w : B2Elem, twoSidedIdx w = 1 → equivLR w .s0 := by
    intro w hw
    cases w <;> simp [twoSidedIdx] at hw
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.trans _ _ _ (hL (b := .s01) (by decide)) (Relation.EqvGen.symm _ _ hmerge)
    · exact Relation.EqvGen.symm _ _ hmerge
    · exact hL (by decide)
    · exact hL (by decide)
    · exact Relation.EqvGen.trans _ _ _ (hL (b := .s01) (by decide)) (Relation.EqvGen.symm _ _ hmerge)
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      rcases hab with hl | hr
      · exact hleft_idx a b ((equivL_iff a b).mp hl)
      · rw [← hinv_idx a, ← hinv_idx b]
        exact hleft_idx (invB2 a) (invB2 b) ((equivL_iff _ _).mp hr)
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · intro hidx
    cases x <;> cases y <;> simp [twoSidedIdx] at hidx
    all_goals first
      | exact Relation.EqvGen.refl _
      | exact Relation.EqvGen.trans _ _ _ (hconn _ rfl) (Relation.EqvGen.symm _ _ (hconn _ rfl))

private lemma card_part :
    (Finset.univ.filter fun x : B2Elem => leftCellIdx x = 1).card = 3 ∧
    (Finset.univ.filter fun x : B2Elem => leftCellIdx x = 2).card = 3 ∧
    (Finset.univ.filter fun x : B2Elem => twoSidedIdx x = 1).card = 6 := by
  refine ⟨by decide, by decide, by decide⟩

end OMAMo325561Proof

theorem OMA.solution : type_of% @OMA.S_mo_325561.main :=
  ⟨OMAMo325561Proof.group_part,
   fun _ _ => OMAMo325561Proof.leL_descR,
   OMAMo325561Proof.equivL_iff,
   OMAMo325561Proof.equivL_descR,
   OMAMo325561Proof.equivLR_iff,
   OMAMo325561Proof.card_part⟩
