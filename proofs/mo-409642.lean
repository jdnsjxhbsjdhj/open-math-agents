import OMAStatements.S_mo_409642
import Mathlib

namespace OMA.S_mo_409642

open WeierstrassCurve.Affine

private theorem index_product {G F : Type} [AddCommGroup G] [AddCommGroup F]
    (r : G →+ F) (hr : Function.Surjective r) (H : AddSubgroup G) :
    H.index = (H.map r).index * H.relIndex r.ker := by
  rw [H.index_map, r.range_eq_top_of_surjective hr, AddSubgroup.index_top, mul_one]
  rw [← H.relIndex_mul_index (show H ≤ H ⊔ r.ker from le_sup_left)]
  rw [sup_comm H r.ker, AddSubgroup.relIndex_sup_right, mul_comm]

private theorem local_test : localTest := by
  intro G F _ _ r hr H _ p hp
  have h := index_product r hr H
  refine ⟨h, ?_⟩
  rw [← hp.out.dvd_mul, ← h, H.index_eq_card]
  constructor
  · rintro ⟨z, hz⟩
    exact hz ▸ addOrderOf_dvd_natCard z
  · exact exists_prime_addOrderOf_dvd_card' p

private theorem torsion_card : torsionCard := by
  intro G _ H _ p
  let C := G ⧸ H
  let π := QuotientAddGroup.mk' H
  let m := times C p
  have hcard := m.ker.card_mul_index
  rw [AddSubgroup.index_ker] at hcard
  have same : Nat.card m.ker = m.range.index :=
    Nat.eq_of_mul_eq_mul_right Nat.card_pos (hcard.trans m.range.index_mul_card.symm)
  have hr : m.range = (times G p).range.map π := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective H w
      exact ⟨p • v, ⟨v, rfl⟩, map_nsmul π p v⟩
    · rintro ⟨x, ⟨v, rfl⟩, rfl⟩
      exact ⟨π v, (map_nsmul π p v).symm⟩
  change Nat.card m.ker = _
  rw [same, hr, AddSubgroup.index_map, π.range_eq_top_of_surjective
    (QuotientAddGroup.mk'_surjective H), AddSubgroup.index_top, mul_one]
  change ((times G p).range ⊔ (QuotientAddGroup.mk' H).ker).index = _
  rw [QuotientAddGroup.ker_mk', sup_comm]

private instance redElliptic : (curve (ZMod 3)).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by decide +kernel)⟩

private theorem red_card : Nat.card (curve (ZMod 3)).Point = 6 := by
  let S := {w : ZMod 3 × ZMod 3 // (curve (ZMod 3)).Equation w.1 w.2}
  letI : DecidablePred (fun w : ZMod 3 × ZMod 3 => (curve (ZMod 3)).Equation w.1 w.2) :=
    fun w => decidable_of_iff' _ (WeierstrassCurve.Affine.equation_iff _ _)
  change Nat.card (curve (ZMod 3)).Point = 6
  rw [Nat.card_congr (curve (ZMod 3)).pointEquiv]
  change Nat.card (Option S) = 6
  rw [Nat.card_eq_fintype_card, Fintype.card_option]
  decide +kernel

private theorem red_order : addOrderOf redP = 2 := by
  apply addOrderOf_eq_prime
  · rw [two_nsmul]
    apply Point.add_self_of_Y_eq
    decide +kernel
  · exact Point.some_ne_zero _

private theorem doubled : globalP + globalP = twiceP := by
  unfold globalP twiceP
  rw [Point.add_self_of_Y_ne (by norm_num [curve, negY])]
  simp only [Point.some.injEq]
  norm_num [curve, WeierstrassCurve.Affine.slope, addX, addY, negAddY, negY]

private theorem formal_value : padicValRat 3 (-(349/9 : ℚ) / (-12878/27)) = 1 := by
  decide +kernel

private theorem example_quotient : exampleQuotient := by
  intro G _ r hr H hred hker
  have h := index_product r hr H
  rw [hred, hker, mul_one] at h
  have hc := (AddSubgroup.zmultiples redP).card_mul_index
  rw [Nat.card_zmultiples, red_order, red_card] at hc
  rw [← H.index_eq_card, h]
  omega

private instance targetEllipticThree : (rankFour (ZMod 3)).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by decide +kernel)⟩

private instance targetEllipticFive : (rankFour (ZMod 5)).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by decide +kernel)⟩

private theorem target_count (p : ℕ) [Fact p.Prime] [(rankFour (ZMod p)).IsElliptic] :
    Nat.card (rankFour (ZMod p)).Point =
      ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun w =>
        w.2 ^ 2 + w.1 * w.2 = w.1 ^ 3 - w.1 ^ 2 - 79 * w.1 + 289).card + 1 := by
  classical
  rw [Nat.card_congr (rankFour (ZMod p)).pointEquiv]
  change Nat.card (Option {w : ZMod p × ZMod p // (rankFour (ZMod p)).Equation w.1 w.2}) = _
  rw [Nat.card_eq_fintype_card]
  rw [Fintype.card_option, Fintype.card_subtype]
  congr 2
  ext v
  simp [WeierstrassCurve.Affine.equation_iff, rankFour, sub_eq_add_neg, add_assoc]

private theorem rank_four : rankFourCertificates := by
  unfold rankFourCertificates
  dsimp only
  refine ⟨(target_count 3).trans (by decide +kernel),
    (target_count 5).trans (by decide +kernel), ?_, ?_⟩
  · apply addOrderOf_eq_prime
    · change ((2 + 2) + 1) • rankFourRedFive = 0
      simp only [add_nsmul, two_nsmul, one_nsmul]
      decide +kernel
    · exact Point.some_ne_zero _
  · norm_num [rankFour, WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.slope,
      addX, addY, negAddY, negY]
    decide +kernel

theorem proofResult : type_of% @main :=
  ⟨local_test, torsion_card, red_card, red_order, doubled, formal_value, example_quotient, rank_four⟩

end OMA.S_mo_409642

theorem OMA.solution : type_of% @OMA.S_mo_409642.main :=
  OMA.S_mo_409642.proofResult
