import OMAStatements.S_mo_288238
import Mathlib

namespace OMA.P_mo_288238

open CategoryTheory Opposite OMA.S_mo_288238

private def allEquiv (𝒞 : Type u) [Category.{v} 𝒞] (F : 𝒞ᵒᵖ ⥤ Type w) (X : 𝒞) :
    AllSections F X ≃ F.obj (op X) where
  toFun s := s.val (𝟙 X)
  invFun x :=
    { val := fun f => F.map f.op x
      compat := fun g f => by
        change F.map g.op (F.map f.op x) = F.map (g ≫ f).op x
        rw [op_comp, F.map_comp]
        rfl }
  left_inv s := by
    cases s with
    | mk val compat =>
      dsimp
      congr 1
      funext S f
      simpa using compat f (𝟙 X)
  right_inv x := by
    change F.map (𝟙 X).op x = x
    simp

private lemma part_descent (𝒞 : Type u) [Category.{v} 𝒞] (F : 𝒞ᵒᵖ ⥤ Type w) {X U W : 𝒞}
    (u : U ⟶ X) (p₁ p₂ : W ⟶ U) (hpu : p₁ ≫ u = p₂ ≫ u)
    (hdesc : ∀ a : F.obj (op U), F.map p₁.op a = F.map p₂.op a → ∃! x : F.obj (op X), F.map u.op x = a) :
    Nonempty (AllSections F X ≃ {a : F.obj (op U) // F.map p₁.op a = F.map p₂.op a}) ∧
    ∀ (P : ∀ {S : 𝒞}, (S ⟶ X) → Prop), P u → P (p₁ ≫ u) →
      (∀ {S : 𝒞} (f : S ⟶ X), P f →
        ∃ (T : 𝒞) (q : T ⟶ S) (r : T ⟶ U),
          q ≫ f = r ≫ u ∧ P (q ≫ f) ∧ Function.Injective (F.map q.op)) →
      Function.Bijective (fun s : AllSections F X =>
        (⟨fun f _ => s.val f, fun g f _ _ => s.compat g f⟩ : SubSections F X P)) := by
  have hcomp_eq : ∀ x : F.obj (op X),
      F.map p₁.op (F.map u.op x) = F.map p₂.op (F.map u.op x) := fun x => by
    have h1 : F.map p₁.op (F.map u.op x) = F.map (p₁ ≫ u).op x := by
      rw [op_comp, F.map_comp]; rfl
    have h2 : F.map p₂.op (F.map u.op x) = F.map (p₂ ≫ u).op x := by
      rw [op_comp, F.map_comp]; rfl
    rw [h1, h2, hpu]
  let eAll := allEquiv 𝒞 F X
  let eDesc : F.obj (op X) ≃ {a : F.obj (op U) // F.map p₁.op a = F.map p₂.op a} :=
    Equiv.ofBijective
      (fun x => ⟨F.map u.op x, hcomp_eq x⟩)
      ⟨fun x₁ x₂ hx => by
         have hx' : F.map u.op x₁ = F.map u.op x₂ := congrArg Subtype.val hx
         exact (hdesc (F.map u.op x₁) (hcomp_eq x₁)).unique rfl hx'.symm,
       fun ⟨a, ha⟩ => by
         obtain ⟨x, hx, _⟩ := hdesc a ha
         exact ⟨x, Subtype.ext hx⟩⟩
  refine ⟨⟨eAll.trans eDesc⟩, fun P hu hp hcov => ?_⟩
  have hp2 : P (p₂ ≫ u) := by rwa [← hpu]
  constructor
  · intro s₁ s₂ hs
    have hval : s₁.val u = s₂.val u := congrArg (fun t : SubSections F X P => t.val u hu) hs
    have hx1 : F.map u.op (s₁.val (𝟙 X)) = s₁.val u := by simpa using s₁.compat u (𝟙 X)
    have hx2 : F.map u.op (s₂.val (𝟙 X)) = s₂.val u := by simpa using s₂.compat u (𝟙 X)
    have hxeq : s₁.val (𝟙 X) = s₂.val (𝟙 X) :=
      (hdesc (s₁.val u) (hx1 ▸ hcomp_eq (s₁.val (𝟙 X)))).unique hx1 (hx2.trans hval.symm)
    exact eAll.injective hxeq
  · intro s
    have hcompat_u : F.map p₁.op (s.val u hu) = F.map p₂.op (s.val u hu) := by
      have h1 : F.map p₁.op (s.val u hu) = s.val (p₁ ≫ u) hp := s.compat p₁ u hu hp
      have h2 : F.map p₂.op (s.val u hu) = s.val (p₂ ≫ u) hp2 := s.compat p₂ u hu hp2
      rw [h1, h2]
      have : ∀ (k₁ k₂ : W ⟶ X) (hk : k₁ = k₂) (h1' : P k₁) (h2' : P k₂),
          s.val k₁ h1' = s.val k₂ h2' := by
        intro k₁ k₂ hk h1' h2'; subst hk; rfl
      exact this (p₁ ≫ u) (p₂ ≫ u) hpu hp hp2
    obtain ⟨x, hx, _⟩ := hdesc (s.val u hu) hcompat_u
    refine ⟨eAll.symm x, ?_⟩
    cases s with
    | mk sval scompat =>
      dsimp
      congr 1
      funext S f hf
      obtain ⟨T, q, r, hqr, hqf, hqinj⟩ := hcov f hf
      have hru : P (r ≫ u) := by rwa [← hqr]
      apply hqinj
      change F.map q.op (F.map f.op x) = F.map q.op (sval f hf)
      have hl : F.map q.op (F.map f.op x) = F.map r.op (F.map u.op x) := by
        have a1 : F.map q.op (F.map f.op x) = F.map (q ≫ f).op x := by
          rw [op_comp, F.map_comp]; rfl
        have a2 : F.map r.op (F.map u.op x) = F.map (r ≫ u).op x := by
          rw [op_comp, F.map_comp]; rfl
        rw [a1, a2, hqr]
      rw [hl, hx]
      have h1 : F.map q.op (sval f hf) = sval (q ≫ f) hqf := scompat q f hf hqf
      have h2 : F.map r.op (sval u hu) = sval (r ≫ u) hru := scompat r u hu hru
      rw [h1, h2]
      have : ∀ (k₁ k₂ : T ⟶ X) (hk : k₁ = k₂) (h1' : P k₁) (h2' : P k₂),
          sval k₂ h2' = sval k₁ h1' := by
        intro k₁ k₂ hk h1' h2'; subst hk; rfl
      exact this (q ≫ f) (r ≫ u) hqr hqf hru

private lemma part_witness :
    ∃ (𝒞 : Type) (_ : SmallCategory 𝒞) (F : 𝒞ᵒᵖ ⥤ Type) (X : 𝒞) (P : ∀ {S : 𝒞}, (S ⟶ X) → Prop),
      ¬ Function.Bijective (fun s : AllSections F X =>
        (⟨fun f _ => s.val f, fun g f _ _ => s.compat g f⟩ : SubSections F X P)) := by
  refine ⟨Discrete PUnit.{1}, inferInstance,
    (Functor.const (Discrete PUnit.{1})ᵒᵖ).obj Bool, ⟨PUnit.unit⟩, fun _ => False, ?_⟩
  intro hbij
  let F0 : (Discrete PUnit.{1})ᵒᵖ ⥤ Type :=
    (Functor.const (Discrete PUnit.{1})ᵒᵖ).obj Bool
  let X0 : Discrete PUnit.{1} := ⟨PUnit.unit⟩
  let s₁ : AllSections F0 X0 := { val := fun _ => true, compat := fun _ _ => rfl }
  let s₂ : AllSections F0 X0 := { val := fun _ => false, compat := fun _ _ => rfl }
  have heq : (⟨fun f _ => s₁.val f, fun g f _ _ => s₁.compat g f⟩ :
      SubSections F0 X0 (fun _ => False)) =
    ⟨fun f _ => s₂.val f, fun g f _ _ => s₂.compat g f⟩ := by
    congr 1
    funext S f hf
    exact False.elim hf
  have h12 : s₁ = s₂ := hbij.1 heq
  have htf : true = false := congrArg (fun s : AllSections F0 X0 => s.val (𝟙 X0)) h12
  exact Bool.noConfusion htf

end OMA.P_mo_288238

theorem OMA.solution : type_of% @OMA.S_mo_288238.main :=
  ⟨fun 𝒞 _ F X => ⟨OMA.P_mo_288238.allEquiv 𝒞 F X⟩,
   fun 𝒞 _ F _ _ _ u p₁ p₂ hpu hdesc => OMA.P_mo_288238.part_descent 𝒞 F u p₁ p₂ hpu hdesc,
   OMA.P_mo_288238.part_witness⟩
