import OMAStatements.S_mo_198226
open OMA.S_mo_198226

open CategoryTheory CategoryTheory.Limits MO198226
open CategoryTheory.Category Preadditive

noncomputable section
namespace Construction
variable {C : Type 1} [Category.{0} C] [Abelian C]
variable (d : ∀ X : C, Splitting X)

lemma fixed {X : C} {Y : Red C} (k : X ⟶ Y.obj) :
    (d X).p ≫ (d X).s ≫ k = k := by
  have h := congrArg (fun u : X ⟶ X => u ≫ k) (d X).ab
  rw [sub_comp, id_comp, assoc, assoc, Y.property _ (d X).inj ((d X).b ≫ k),
    comp_zero, sub_eq_zero] at h
  exact h.symm

def e (X : C) (Y : Red C) : ((d X).R ⟶ Y) ≃ (X ⟶ (reduced C).ι.obj Y) where
  toFun h := (d X).p ≫ h.hom
  invFun k := ObjectProperty.homMk ((d X).s ≫ k)
  left_inv h := by
    apply ObjectProperty.hom_ext
    change (d X).s ≫ (d X).p ≫ h.hom = h.hom
    rw [← assoc, (d X).sp, id_comp]
  right_inv k := fixed d (Y := Y) k

lemma nat (X : C) (Y Z : Red C) (g : Y ⟶ Z) (h : (d X).R ⟶ Y) :
    e d X Z (h ≫ g) = e d X Y h ≫ (reduced C).ι.map g :=
  (assoc _ _ _).symm

abbrev Q := Adjunction.leftAdjointOfEquiv (G := (reduced C).ι)
  (F_obj := fun X => (d X).R) (e d) (nat d)

def adj : Q d ⊣ (reduced C).ι := Adjunction.adjunctionOfEquivLeft (e d) (nat d)

lemma formula {X Y : C} (f : X ⟶ Y) :
    ((Q d).map f).hom = (d X).s ≫ f ≫ (d Y).p := by
  change (d X).s ≫ f ≫ (d Y).p ≫ 𝟙 _ = _
  rw [comp_id]

lemma fullQ : (Q d).Full where
  map_surjective {X Y} h := by
    refine ⟨(d X).p ≫ h.hom ≫ (d Y).s, ObjectProperty.hom_ext _ ?_⟩
    simp only [formula, assoc, (d Y).sp]
    rw [← assoc, (d X).sp, id_comp]
    exact Category.comp_id h.hom

lemma addQ : (Q d).Additive where
  map_add := by
    intro X Y f g
    apply ObjectProperty.hom_ext
    change _ = ((Q d).map f).hom + ((Q d).map g).hom
    rw [formula, formula, formula, add_comp, comp_add]

lemma kernelQ {X Y : C} (f : X ⟶ Y) : (Q d).map f = 0 ↔ ThroughInj f := by
  constructor
  · intro h
    have t : (d X).s ≫ f ≫ (d Y).p = 0 := by
      rw [← formula, h]
      rfl
    have hp : f ≫ (d Y).p = 0 := by
      rw [← fixed d (Y := (d Y).R) (f ≫ (d Y).p), t, comp_zero]
    refine ⟨(d Y).J, (d Y).inj, f ≫ (d Y).a, (d Y).b, ?_⟩
    rw [assoc, ← (d Y).ab, comp_sub, comp_id, ← assoc, hp, zero_comp, sub_zero]
  · rintro ⟨J, hj, a, b, rfl⟩
    apply ObjectProperty.hom_ext
    rw [formula, assoc, (d Y).R.property J hj (b ≫ (d Y).p), comp_zero, comp_zero]
    rfl

lemma stable : StableQuotient (Q d) := by
  have := addQ d
  refine ⟨fullQ d, ⟨fun Y => ⟨Y.obj, ⟨asIso ((adj d).counit.app Y)⟩⟩⟩,
    addQ d, ?_⟩
  intro X Y f g
  rw [← kernelQ d, (Q d).map_sub, sub_eq_zero]

lemma zero_iff (X : C) : IsZero ((Q d).obj X) ↔ Injective X := by
  rw [IsZero.iff_id_eq_zero, ← (Q d).map_id, kernelQ]
  constructor
  · rintro ⟨J, hj, a, b, hab⟩
    refine ⟨?_⟩
    intro U V g f hf
    obtain ⟨k, hk⟩ := Injective.factors (g ≫ a) f
    exact ⟨k ≫ b, by rw [← assoc, hk, assoc, ← hab, comp_id]⟩
  · intro h
    exact ⟨X, h, 𝟙 _, 𝟙 _, by simp⟩

lemma cone : ExampleCone (Q d) := by
  intro X I f hx hi _
  have z := (zero_iff d I).mpr hi
  refine ⟨fun h => hx.1 ((zero_iff d X).mp (z.of_iso (asIso ((Q d).map f)))), z, ?_⟩
  have : Epi ((Q d).map f) := ⟨fun _ _ _ => z.eq_of_src _ _⟩
  exact IsPushout.of_horiz_isIso_epi ⟨z.eq_of_tgt _ _⟩
end Construction

open Construction
theorem generalResult : GeneralCase := by
  intro C _ _ _ _ _ hd
  let d := fun X => Classical.choice (hd X)
  let : Reflective (reduced C).ι := { L := Q d, adj := adj d }
  have : HasLimits (Red C) := hasLimits_of_reflective (reduced C).ι
  have : HasColimits (Red C) := hasColimits_of_reflective (reduced C).ι
  have := (adj d).isLeftAdjoint
  refine ⟨⟨hasZeroObject_of_hasInitial_object, inferInstance, inferInstance, ?_⟩,
    Q d, stable d, ?_, cone d⟩
  · intro A B _ _ u F
    constructor <;> intro Y <;> infer_instance
  · intro W X Y Z f g h i sq
    exact (Q d).map_isPushout sq

namespace Groups
open AddCommGrpCat
lemma monoZ : Mono integersInRationals :=
  (AddCommGrpCat.mono_iff_injective _).mpr (Int.cast_injective (α := ℚ))

lemma extend (J : AddCommGrpCat.{0}) [Injective J] (x : J) :
    ∃ g : ℚ →+ J, g 1 = x := by
  have := monoZ
  obtain ⟨g, hg⟩ := Injective.factors (ofHom (zmultiplesHom J x)) integersInRationals
  refine ⟨g.hom, ?_⟩
  have h := ConcreteCategory.congr_hom hg (1 : ℤ)
  change g.hom ((1 : ℤ) : ℚ) = (1 : ℤ) • x at h
  simpa using h

def rad (X : AddCommGrpCat.{0}) : AddSubgroup X where
  carrier := {x | ∃ g : ℚ →+ X, g 1 = x}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f + g, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, rfl⟩
    exact ⟨-f, rfl⟩

lemma divRad (X : AddCommGrpCat.{0}) : Nonempty (DivisibleBy (rad X) ℤ) := by
  refine ⟨divisibleByOfSMulRightSurj _ _ ?_⟩
  intro n hn x
  obtain ⟨g, hg⟩ := x.property
  let q : ℚ := (n : ℚ)⁻¹
  let m : ℚ →+ ℚ := ⟨⟨fun t => q * t, mul_zero _⟩, mul_add q⟩
  refine ⟨⟨g q, g.comp m, by change g (q * 1) = _; rw [mul_one]⟩, ?_⟩
  apply Subtype.ext
  change n • g q = x.val
  rw [← map_zsmul, zsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hn), hg]

lemma split (X : AddCommGrpCat.{0}) : Nonempty (Splitting X) := by
  let := Classical.choice (divRad X)
  let b : of (rad X) ⟶ X := ofHom (rad X).subtype
  have : Mono b := (AddCommGrpCat.mono_iff_injective _).mpr Subtype.val_injective
  obtain ⟨a, ha⟩ := Injective.factors (𝟙 (of (rad X))) b
  have ret (x : rad X) : a.hom x.val = x := ConcreteCategory.congr_hom ha x
  let K := a.hom.ker
  have red : reduced AddCommGrpCat.{0} (of K) := by
    intro J hj u
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    obtain ⟨g, hg⟩ := extend J x
    let y : K := u.hom x
    have hy : y.val ∈ rad X := ⟨K.subtype.comp (u.hom.comp g), by
      change (u.hom (g 1) : K).val = _
      rw [hg]⟩
    have h : a.hom y.val = 0 := y.property
    have hz : (⟨y.val, hy⟩ : rad X) = 0 := (ret _).symm.trans h
    have hz' : y.val = (0 : X) := congrArg (fun t : rad X => t.val) hz
    exact Subtype.ext hz'
  let p : X →+ K := (AddMonoidHom.id X - (rad X).subtype.comp a.hom).codRestrict K
    (by
      intro x
      change a.hom (x - (a.hom x).val) = 0
      rw [map_sub, ret, sub_self])
  refine ⟨⟨⟨of K, red⟩, of (rad X), inferInstance, ofHom p, ofHom K.subtype, a, b, ?_, ?_⟩⟩
  · apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    change x.val - (a.hom x.val).val = x.val
    have hx : a.hom x.val = 0 := x.property
    rw [hx]
    exact sub_zero _
  · apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    change x - (x - (a.hom x).val) = (a.hom x).val
    abel

lemma dim : DimensionOne (of ℤ) := by
  refine ⟨?_, of ℚ, inferInstance, integersInRationals, monoZ, ?_⟩
  · intro h
    obtain ⟨g, hg⟩ := extend (of ℤ) 1
    have he : g (1/2) + g (1/2) = (1 : ℤ) := by
      rw [← map_add, show (1:ℚ)/2 + 1/2 = 1 by norm_num]
      exact hg
    change (g (1/2) : ℤ) + g (1/2) = 1 at he
    exact (show ∀ a : ℤ, a + a ≠ 1 by omega) _ he
  · let π := cokernel.π integersInRationals
    let : DivisibleBy (↥(cokernel (C := AddCommGrpCat.{0}) integersInRationals)) ℤ :=
      divisibleByOfSMulRightSurj _ _ (by
        intro n hn x
        obtain ⟨y, rfl⟩ := (AddCommGrpCat.epi_iff_surjective π).mp inferInstance x
        obtain ⟨z, hz⟩ := DivisibleBy.surjective_smul ℚ ℤ hn y
        exact ⟨π.hom z, (map_zsmul π.hom n (z : of ℚ)).symm.trans (congrArg π.hom hz)⟩)
    exact injective_of_divisible (↥(cokernel (C := AddCommGrpCat.{0}) integersInRationals))
end Groups

theorem OMA.solution : type_of% @OMA.S_mo_198226.main := by
    obtain ⟨hr, F, hs, hp, hc⟩ := generalResult AddCommGrpCat.{0} Groups.split
    exact ⟨generalResult, Groups.split, Groups.dim, inferInstance, Groups.monoZ,
      hr, F, hs, hp, hc integersInRationals Groups.dim inferInstance Groups.monoZ⟩
