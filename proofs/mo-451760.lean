import OMAStatements.S_mo_451760
import Mathlib
-- ID: mo-451760
-- UTC: 2026-12-25T12:57:10Z
-- SHA: e399d9f57cbbdecee6676eaf1d055c79ff2ab666
-- Model: GPT-6

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj OMA.S_mo_451760

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_451760.main := by
  intro V cat cart Pic Param A grp pt cube
  have comp {X Y Z : V} (f : X ⟶ Y) (g : Y ⟶ Z) (L : Pic.obj (Opposite.op Z)) :
      pb Pic f (pb Pic g L) = pb Pic (f ≫ g) L := by
    unfold pb
    rw [op_comp, Pic.map_comp]
    rfl
  have pid {X : V} (L : Pic.obj (Opposite.op X)) : pb Pic (𝟙 X) L = L := by
    unfold pb
    rw [op_id, Pic.map_id]
    rfl
  have constzero {B : V} (a : 𝟙_ V ⟶ A) (L : Pic.obj (Opposite.op A)) :
      pb Pic (toUnit B ≫ a) L = 0 := by
    rw [← comp, pt (pb Pic a L), map_zero]
  have add (L : Pic.obj (Opposite.op A)) (h : Primitive Pic A L)
      (B : V) (f g : B ⟶ A) :
      pb Pic (lift f g ≫ μ) L = pb Pic f L + pb Pic g L := by
    unfold Primitive at h
    rw [← comp, h, map_add, comp, comp, lift_fst, lift_snd]
  have inv (L : Pic.obj (Opposite.op A)) (h : Primitive Pic A L) :
      TranslationInvariant Pic A L := by
    intro a
    unfold translation
    rw [add L h, pid, constzero, add_zero]
  have family (T : V) (hT : Param T) (t₀ t : 𝟙_ V ⟶ T)
      (M : Pic.obj (Opposite.op (T ⊗ A))) (h : pb Pic (fibre A t₀) M = 0) :
      Primitive Pic A (pb Pic (fibre A t) M) := by
    let D := fun g : A ⊗ A ⟶ A => pb Pic (T ◁ g) M
    have restriction (u : 𝟙_ V ⟶ T) (g : A ⊗ A ⟶ A) :
        pb Pic (fibre (A ⊗ A) u) (D g) = pb Pic g (pb Pic (fibre A u) M) := by
      unfold D fibre
      rw [comp, comp, lift_whiskerLeft, comp_lift]
      simp
    have axis (i : A ⟶ A ⊗ A) (g : A ⊗ A ⟶ A) :
        pb Pic (T ◁ i) (D g) = pb Pic (T ◁ (i ≫ g)) M := by
      unfold D
      rw [comp, whiskerLeft_comp]
    have left : lift (toUnit A ≫ η) (𝟙 A) ≫ μ = 𝟙 A :=
      _root_.one_mul (𝟙 A)
    have right : lift (𝟙 A) (toUnit A ≫ η) ≫ μ = 𝟙 A :=
      _root_.mul_one (𝟙 A)
    -- The fourth term corrects the restriction along the zero section.
    have eq : D μ - D (fst A A) - D (snd A A) + D 1 = 0 := by
      apply cube T hT t₀
      · simp only [map_add, map_sub, restriction, h, map_zero, sub_zero, add_zero]
      · simp only [map_add, map_sub, axis, left, lift_fst, lift_snd, MonObj.comp_one]
        change pb Pic (T ◁ 𝟙 A) M - pb Pic (T ◁ (1 : A ⟶ A)) M -
          pb Pic (T ◁ 𝟙 A) M + pb Pic (T ◁ (1 : A ⟶ A)) M = 0
        abel
      · simp only [map_add, map_sub, axis, right, lift_fst, lift_snd, MonObj.comp_one]
        change pb Pic (T ◁ 𝟙 A) M - pb Pic (T ◁ 𝟙 A) M -
          pb Pic (T ◁ (1 : A ⟶ A)) M + pb Pic (T ◁ (1 : A ⟶ A)) M = 0
        abel
    have e := congrArg (pb Pic (fibre (A ⊗ A) t)) eq
    simp only [map_add, map_sub, restriction, map_zero] at e
    have z : pb Pic (1 : A ⊗ A ⟶ A) (pb Pic (fibre A t) M) = 0 := constzero η _
    rw [z, add_zero, sub_eq_zero, sub_eq_iff_eq_add'] at e
    exact e
  constructor
  · intro T hT t₀ t M h
    have hp := family T hT t₀ t M h
    exact ⟨hp, inv _ hp, add _ hp⟩
  intro hA K mum L
  have ap : AlgEquivZero Pic Param A L → Primitive Pic A L := by
    rintro ⟨T, hT, t₀, t, M, h, rfl⟩
    exact family T hT t₀ t M h
  have ia : TranslationInvariant Pic A L → AlgEquivZero Pic Param A L := by
    intro h
    obtain ⟨a, ha⟩ := mum L h
    let g := lift (snd A A) (fst A A) ≫ (μ : A ⊗ A ⟶ A)
    have val (u : 𝟙_ V ⟶ A) : pb Pic (fibre A u) (pb Pic g K - pb Pic (snd A A) K) =
        pb Pic (translation u) K - K := by
      unfold fibre g translation
      rw [map_sub, comp, comp, ← Category.assoc, comp_lift, lift_snd, lift_fst, pid]
    refine ⟨A, hA, η, a, pb Pic g K - pb Pic (snd A A) K, ?_, (val a).trans ha.symm⟩
    have unit : translation (η : 𝟙_ V ⟶ A) = 𝟙 A := _root_.mul_one (𝟙 A)
    rw [val, unit, pid, sub_self]
  exact ⟨⟨fun h => inv L (ap h), ia⟩, ⟨fun h => ap (ia h), inv L⟩⟩
