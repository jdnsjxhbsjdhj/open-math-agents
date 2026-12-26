import OMAStatements.S_mo_97701
import Mathlib

open OMA.S_mo_97701

private def hfree_lift.{u} (M : TypeMonad.{u}) (X : Type u) (A : MAlg M) (g : X → A.carrier) :
    MAlgHom (freeAlg M X) A where
  toFun t := A.act (M.map g t)
  map_act tt := by
    have h := M.μ_nat g (show M.T (M.T X) from tt)
    change A.act (M.map g (M.μ (show M.T (M.T X) from tt))) =
      A.act (M.map (fun t : M.T X => A.act (M.map g t)) (show M.T (M.T X) from tt))
    rw [h, A.act_μ, ← M.map_comp]
    rfl

private theorem hfree_uniq.{u} (M : TypeMonad.{u}) (X : Type u) (A : MAlg M)
    (f : MAlgHom (freeAlg M X) A) (t : M.T X) :
    f.toFun t = A.act (M.map (fun x => f.toFun (M.η x)) t) := by
  calc f.toFun t = f.toFun (M.μ (M.map M.η t)) := by rw [M.μ_map_η]
    _ = A.act (M.map (show M.T X → A.carrier from f.toFun) (M.map M.η t)) := f.map_act (M.map M.η t)
    _ = A.act (M.map (fun x => f.toFun (M.η x)) t) := by
        rw [← M.map_comp]; rfl

theorem OMA.solution : type_of% @OMA.S_mo_97701.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M X A
    constructor
    · intro f₁ f₂ h
      cases f₁ with | mk g₁ m₁ =>
      cases f₂ with | mk g₂ m₂ =>
      have hg : g₁ = g₂ := funext fun (t : M.T X) => by
        have e1 := hfree_uniq M X A ⟨g₁, m₁⟩ t
        have e2 := hfree_uniq M X A ⟨g₂, m₂⟩ t
        exact e1.trans (by rw [show (fun x => g₁ (M.η x)) = (fun x => g₂ (M.η x)) from h]; exact e2.symm)
      subst hg; rfl
    · intro g
      refine ⟨hfree_lift M X A g, funext fun x => ?_⟩
      change A.act (M.map g (M.η x)) = g x
      rw [M.η_nat, A.act_η]
  · intro M X A B p hp u
    let g : X → A.carrier := fun x => Classical.choose (hp (u.toFun (M.η x)))
    have hg : ∀ x : X, p.toFun (g x) = u.toFun (M.η x) :=
      fun x => Classical.choose_spec (hp (u.toFun (M.η x)))
    refine ⟨hfree_lift M X A g, fun (t : M.T X) => ?_⟩
    change p.toFun (A.act (M.map g t)) = u.toFun t
    rw [p.map_act, ← M.map_comp]
    have hcomp : p.toFun ∘ g = fun x => u.toFun (M.η x) := funext hg
    rw [hcomp, ← hfree_uniq M X B u t]
  · intro M R X i r hri A B p hp u
    let g : X → A.carrier := fun x => Classical.choose (hp (u.toFun (r.toFun (M.η x))))
    have hg : ∀ x : X, p.toFun (g x) = u.toFun (r.toFun (M.η x)) :=
      fun x => Classical.choose_spec (hp (u.toFun (r.toFun (M.η x))))
    let l0 := hfree_lift M X A g
    let l : MAlgHom R A :=
      { toFun := fun x => l0.toFun (i.toFun x)
        map_act := fun t => by
          rw [i.map_act, l0.map_act, ← M.map_comp]; rfl }
    refine ⟨l, fun x => ?_⟩
    change p.toFun (A.act (M.map g (show M.T X from i.toFun x))) = u.toFun x
    rw [p.map_act, ← M.map_comp]
    have hcomp : p.toFun ∘ g = fun y => (u.toFun ∘ r.toFun) (M.η y) := funext hg
    rw [hcomp]
    let ur : MAlgHom (freeAlg M X) B :=
      { toFun := fun y => u.toFun (r.toFun y)
        map_act := fun t => by rw [r.map_act, u.map_act, ← M.map_comp]; rfl }
    have := hfree_uniq M X B ur (i.toFun x)
    exact this.symm.trans (congrArg u.toFun (hri x))
  · intro M A
    refine ⟨A.act_η, ?_, ?_, ?_, ?_⟩
    · intro x
      exact ⟨rfl, rfl, A.act_μ x⟩
    · intro n x
      cases n with
      | zero => exact M.μ_η x
      | succ k => exact M.μ_η x
    · intro n i x
      cases n with
      | zero =>
        change M.map (barFace A i) (M.η x) = M.η (barFace A i x)
        exact M.η_nat _ _
      | succ k =>
        change M.map (barFace A i) (M.η x) = M.η (barFace A i x)
        exact M.η_nat _ _
    · intro n j x
      cases n with
      | zero =>
        change M.map (barDegen A j) (M.η x) = M.η (barDegen A j x)
        exact M.η_nat _ _
      | succ k =>
        change M.map (barDegen A j) (M.η x) = M.η (barDegen A j x)
        exact M.η_nat _ _
  · intro G _ A a g₁ g₂
    refine ⟨A.act_η a, ?_⟩
    exact (A.act_μ ((a, g₁), g₂)).symm
