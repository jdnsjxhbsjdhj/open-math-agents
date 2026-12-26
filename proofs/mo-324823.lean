import OMAStatements.S_mo_324823
import Mathlib

namespace OMA.P_mo_324823

open CategoryTheory OMA.S_mo_324823

private lemma part_cat (𝒞 : Type u) [Category.{v} 𝒞] (S T : MorphismProperty 𝒞) :
    (S ≤ LLP T ↔ T ≤ RLP S) ∧ S ≤ LLP (RLP S) ∧ T ≤ RLP (LLP T) ∧
    LLP (RLP (LLP S)) = LLP S ∧ RLP (LLP (RLP S)) = RLP S ∧
    (∀ {A B : 𝒞} (f : A ⟶ B), IsIso f → LLP S f ∧ RLP S f) ∧
    (∀ {A B C : 𝒞} (f : A ⟶ B) (g : B ⟶ C), LLP S f → LLP S g → LLP S (f ≫ g)) ∧
    (∀ {A B C : 𝒞} (f : A ⟶ B) (g : B ⟶ C), RLP S f → RLP S g → RLP S (f ≫ g)) ∧
    (∀ {A B C D : 𝒞} (f : A ⟶ B) (g : C ⟶ D), IsRetractMor f g →
      (LLP S g → LLP S f) ∧ (RLP S g → RLP S f)) ∧
    (∀ {A B C D : 𝒞} (f : A ⟶ B) (t : A ⟶ C) (g : C ⟶ D) (b : B ⟶ D),
      IsPushout f t b g → LLP S f → LLP S g) ∧
    (∀ {A B C D : 𝒞} (t : A ⟶ C) (f : A ⟶ B) (g : C ⟶ D) (b : B ⟶ D),
      IsPullback f t b g → RLP S g → RLP S f) := by
  have hgal : ∀ (U V : MorphismProperty 𝒞), U ≤ LLP V ↔ V ≤ RLP U := fun U V =>
    ⟨fun h _ _ p hp _ _ i hi => h i hi p hp, fun h _ _ i hi _ _ p hp => h p hp i hi⟩
  have hS : S ≤ LLP (RLP S) := (hgal S (RLP S)).mpr le_rfl
  have hT : T ≤ RLP (LLP T) := (hgal (LLP T) T).mp le_rfl
  have hLLP_anti : ∀ {U V : MorphismProperty 𝒞}, U ≤ V → LLP V ≤ LLP U :=
    fun h _ _ i hi _ _ p hp => hi p (h p hp)
  have hRLP_anti : ∀ {U V : MorphismProperty 𝒞}, U ≤ V → RLP V ≤ RLP U :=
    fun h _ _ p hp _ _ i hi => hp i (h i hi)
  have hLLP_idem : LLP (RLP (LLP S)) = LLP S := by
    apply le_antisymm
    · exact hLLP_anti ((hgal (LLP S) S).mp le_rfl)
    · exact (hgal (LLP S) (RLP (LLP S))).mpr le_rfl
  have hRLP_idem : RLP (LLP (RLP S)) = RLP S := by
    apply le_antisymm
    · exact hRLP_anti ((hgal S (RLP S)).mpr le_rfl)
    · exact (hgal (LLP (RLP S)) (RLP S)).mp le_rfl
  refine ⟨hgal S T, hS, hT, hLLP_idem, hRLP_idem, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B f hf
    refine ⟨fun X Y p _ t b hsq => ⟨inv f ≫ t, ?_, ?_⟩,
            fun X Y i _ t b hsq => ⟨b ≫ inv f, ?_, ?_⟩⟩
    · rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
    · rw [Category.assoc, hsq, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
    · rw [← Category.assoc, ← hsq, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    · rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · intro A B C f g hf hg X Y p hp t b hsq
    have hsq1 : t ≫ p = f ≫ (g ≫ b) := by rw [hsq, Category.assoc]
    obtain ⟨l₁, hl₁_top, hl₁_bot⟩ := hf p hp t (g ≫ b) hsq1
    obtain ⟨l₂, hl₂_top, hl₂_bot⟩ := hg p hp l₁ b hl₁_bot
    exact ⟨l₂, by rw [Category.assoc, hl₂_top, hl₁_top], hl₂_bot⟩
  · intro A B C f g hf hg X Y i hi t b hsq
    have hsq1 : (t ≫ f) ≫ g = i ≫ b := by rw [Category.assoc, hsq]
    obtain ⟨l₁, hl₁_top, hl₁_bot⟩ := hg i hi (t ≫ f) b hsq1
    obtain ⟨l₂, hl₂_top, hl₂_bot⟩ := hf i hi t l₁ hl₁_top.symm
    exact ⟨l₂, hl₂_top, by rw [← Category.assoc, hl₂_bot, hl₁_bot]⟩
  · rintro A B C D f g ⟨sA, rA, sB, rB, hA, hB, hfs, hgr⟩
    refine ⟨fun hg X Y p hp t b hsq => ?_, fun hg X Y i hi t b hsq => ?_⟩
    · have hsq' : (rA ≫ t) ≫ p = g ≫ (rB ≫ b) := by
        rw [Category.assoc, hsq, ← Category.assoc, ← hgr, Category.assoc]
      obtain ⟨l, hl_top, hl_bot⟩ := hg p hp (rA ≫ t) (rB ≫ b) hsq'
      refine ⟨sB ≫ l, ?_, ?_⟩
      · rw [← Category.assoc, hfs, Category.assoc, hl_top, ← Category.assoc, hA, Category.id_comp]
      · rw [Category.assoc, hl_bot, ← Category.assoc, hB, Category.id_comp]
    · have hsq' : (t ≫ sA) ≫ g = i ≫ (b ≫ sB) := by
        rw [Category.assoc, ← hfs, ← Category.assoc, hsq, Category.assoc]
      obtain ⟨l, hl_top, hl_bot⟩ := hg i hi (t ≫ sA) (b ≫ sB) hsq'
      refine ⟨l ≫ rA, ?_, ?_⟩
      · rw [← Category.assoc, hl_top, Category.assoc, hA, Category.comp_id]
      · rw [Category.assoc, ← hgr, ← Category.assoc, hl_bot, Category.assoc, hB, Category.comp_id]
  · intro A B C D f t g b hpo hf X Y p hp u v hsq
    have hsq1 : (t ≫ u) ≫ p = f ≫ (b ≫ v) := by
      rw [Category.assoc, hsq, ← Category.assoc, ← hpo.w, Category.assoc]
    obtain ⟨l₀, hl₀_top, hl₀_bot⟩ := hf p hp (t ≫ u) (b ≫ v) hsq1
    refine ⟨hpo.desc l₀ u hl₀_top, hpo.inr_desc l₀ u hl₀_top, ?_⟩
    apply hpo.hom_ext
    · rw [← Category.assoc, hpo.inl_desc, hl₀_bot]
    · rw [← Category.assoc, hpo.inr_desc, hsq]
  · intro A B C D t f g b hpb hg X Y i hi u v hsq
    have hsq1 : (u ≫ t) ≫ g = i ≫ (v ≫ b) := by
      rw [Category.assoc, ← hpb.w, ← Category.assoc, hsq, Category.assoc]
    obtain ⟨l₀, hl₀_top, hl₀_bot⟩ := hg i hi (u ≫ t) (v ≫ b) hsq1
    refine ⟨hpb.lift v l₀ hl₀_bot.symm, ?_, hpb.lift_fst v l₀ hl₀_bot.symm⟩
    apply hpb.hom_ext
    · rw [Category.assoc, hpb.lift_fst, hsq]
    · rw [Category.assoc, hpb.lift_snd, hl₀_top]

private lemma part_inj {A B : Type u} (f : A → B) :
    Function.Injective f ↔
      ∀ (X Y : Type u) (p : X → Y), Function.Surjective p → HasLiftType f p := by
  constructor
  · intro hf X Y p hp t b hsq
    classical
    let l : B → X := fun y =>
      if h : ∃ a : A, f a = y then t h.choose
      else (hp (b y)).choose
    refine ⟨l, fun a => ?_, fun y => ?_⟩
    · have h : ∃ a' : A, f a' = f a := ⟨a, rfl⟩
      change (if h' : ∃ a' : A, f a' = f a then t h'.choose else (hp (b (f a))).choose) = t a
      rw [dif_pos h]
      exact congrArg t (hf h.choose_spec)
    · dsimp [l]
      split_ifs with h
      · rw [hsq, h.choose_spec]
      · exact (hp (b y)).choose_spec
  · intro hlift a₁ a₂ hfeq
    classical
    let t : A → ULift.{u} Bool := fun a => ULift.up (decide (a = a₁))
    let b : B → PUnit.{u + 1} := fun _ => PUnit.unit
    let p : ULift.{u} Bool → PUnit.{u + 1} := fun _ => PUnit.unit
    obtain ⟨l, hl_top, _⟩ := hlift (ULift.{u} Bool) PUnit.{u + 1} p
      (fun _ => ⟨ULift.up false, rfl⟩) t b (fun _ => rfl)
    have h1 : l (f a₁) = t a₁ := hl_top a₁
    have h2 : l (f a₂) = t a₂ := hl_top a₂
    rw [hfeq] at h1
    have : t a₁ = t a₂ := h1.symm.trans h2
    have hdec : decide (a₁ = a₁) = decide (a₂ = a₁) := congrArg ULift.down this
    simp at hdec
    exact hdec.symm

private lemma part_surj {X Y : Type u} (p : X → Y) :
    Function.Surjective p ↔
      ∀ (A B : Type u) (f : A → B), Function.Injective f → HasLiftType f p := by
  constructor
  · intro hp A B f hf t b hsq
    classical
    let l : B → X := fun y =>
      if h : ∃ a : A, f a = y then t h.choose
      else (hp (b y)).choose
    refine ⟨l, fun a => ?_, fun y => ?_⟩
    · have h : ∃ a' : A, f a' = f a := ⟨a, rfl⟩
      change (if h' : ∃ a' : A, f a' = f a then t h'.choose else (hp (b (f a))).choose) = t a
      rw [dif_pos h]
      exact congrArg t (hf h.choose_spec)
    · dsimp [l]
      split_ifs with h
      · rw [hsq, h.choose_spec]
      · exact (hp (b y)).choose_spec
  · intro hlift y
    let t : PEmpty.{u + 1} → X := PEmpty.elim
    let b : PUnit.{u + 1} → Y := fun _ => y
    let f : PEmpty.{u + 1} → PUnit.{u + 1} := PEmpty.elim
    obtain ⟨l, _, hl_bot⟩ := hlift PEmpty.{u + 1} PUnit.{u + 1} f
      (fun a => PEmpty.elim a) t b (fun a => PEmpty.elim a)
    exact ⟨l PUnit.unit, hl_bot PUnit.unit⟩

end OMA.P_mo_324823

theorem OMA.solution : type_of% @OMA.S_mo_324823.main :=
  ⟨OMA.P_mo_324823.part_cat, fun f => OMA.P_mo_324823.part_inj f,
   fun p => OMA.P_mo_324823.part_surj p⟩
