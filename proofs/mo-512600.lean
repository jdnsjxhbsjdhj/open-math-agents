import OMAStatements.S_mo_512600
import Mathlib

namespace OMA.S_mo_512600

noncomputable section

variable {k : Type} [Field k] [Fintype k]

private theorem mem_forms (a : ℤ) (F : Binary k) :
    F ∈ formsAt k a ↔ ∃ (c : Presentation k a) (g : Change k), g • form c.val = F := by
  classical
  simp only [formsAt, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_image]
  constructor
  · rintro ⟨c, hc, g, hg⟩
    exact ⟨⟨c, hc⟩, g, hg⟩
  · rintro ⟨c, g, hg⟩
    exact ⟨c.val, c.property, g, hg⟩

private abbrev Active (k : Type) [Field k] [Fintype k] (a : ℤ) := ↥(formsAt k a)

private instance activeAction (a : ℤ) : MulAction (Change k) (Active k a) where
  smul h F := ⟨h • F.val, by
    obtain ⟨c, g, hg⟩ := (mem_forms a _).mp F.property
    exact (mem_forms a _).mpr ⟨c, h * g, by rw [mul_smul, hg]⟩⟩
  one_smul F := Subtype.ext (one_smul _ _)
  mul_smul g h F := Subtype.ext (mul_smul _ _ _)

private def present (a : ℤ) (c : Presentation k a) : Active k a :=
  ⟨form c.val, (mem_forms a _).mpr ⟨c, 1, one_smul _ _⟩⟩

private def orbitClass (a : ℤ) (c : Presentation k a) :
    MulAction.orbitRel.Quotient (Change k) (Active k a) := Quotient.mk _ (present a c)

private theorem class_surjective (a : ℤ) :
    Function.Surjective (orbitClass (k := k) a) := by
  intro q
  obtain ⟨F, rfl⟩ := Quotient.exists_rep q
  obtain ⟨c, g, hg⟩ := (mem_forms a _).mp F.property
  refine ⟨c, Eq.symm (Quotient.sound ?_)⟩
  exact ⟨g, Subtype.ext hg⟩

private theorem iso_kernel (a : ℤ) :
    modelIso (k := k) a = Setoid.ker (orbitClass a) := by
  ext c d
  change (∃ g : Change k, g • form d.val = form c.val) ↔
    Quotient.mk _ (present a c) = Quotient.mk _ (present a d)
  rw [Quotient.eq]
  constructor
  · rintro ⟨g, h⟩
    exact ⟨g, Subtype.ext h⟩
  · rintro ⟨g, h⟩
    exact ⟨g, congrArg Subtype.val h⟩

private theorem count_fixed (a : ℤ) (g : Change k) :
    Nat.card (MulAction.fixedBy (Active k a) g) = fixedCount a g := by
  classical
  let s := (formsAt k a).filter (fun F => g • F = F)
  let e : MulAction.fixedBy (Active k a) g ≃ ↥s := {
    toFun := fun x => ⟨x.val.val, Finset.mem_filter.mpr
      ⟨x.val.property, congrArg Subtype.val x.property⟩⟩
    invFun := fun y => ⟨⟨y.val, (Finset.mem_filter.mp y.property).1⟩,
      Subtype.ext (Finset.mem_filter.mp y.property).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe s))

private theorem count_models (a : ℤ) :
    Nat.card (Quotient (modelIso (k := k) a)) =
    (∑ g : Change k, fixedCount a g) / Nat.card (Change k) := by
  classical
  let Q := MulAction.orbitRel.Quotient (Change k) (Active k a)
  letI : Fintype Q := Fintype.ofFinite _
  have hq : Nat.card (Quotient (modelIso (k := k) a)) = Nat.card Q := by
    rw [iso_kernel a]
    exact Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ (class_surjective a))
  have hb : (∑ g : Change k, fixedCount a g) = Nat.card Q * Nat.card (Change k) := by
    simp_rw [← count_fixed]
    simp only [Nat.card_eq_fintype_card]
    exact MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Change k) (Active k a)
  rw [hq, hb, Nat.mul_div_cancel _ Nat.card_pos]

end

end OMA.S_mo_512600

theorem OMA.solution : type_of% @OMA.S_mo_512600.main := by
  intro p _ _ a
  exact OMA.S_mo_512600.count_models a
