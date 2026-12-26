import OMAStatements.S_mo_41499

namespace OMA.S_mo_41499

universe u

def homCon (X : Type u) [TopologicalSpace X] : Con C(X, Circle) where
  toSetoid := circleHomotopySetoid X
  mul' := by
    intro a c b d h1 h2
    exact (ContinuousMap.Homotopic.refl (⟨fun p : Circle × Circle => p.1 * p.2,
        continuous_mul⟩ : C(Circle × Circle, Circle))).comp
      (ContinuousMap.Homotopic.prodMk (show ContinuousMap.Homotopic a c from h1)
      (show ContinuousMap.Homotopic b d from h2))

noncomputable def groupClasses (X : Type u) [TopologicalSpace X] : CommGroup (CircleClasses X) :=
  inferInstanceAs (CommGroup (homCon X).Quotient)

theorem wedgeFold_apply (z : CircleWedge) :
    wedgeFold z = wedgeLeft z * wedgeRight z := by
  classical
  obtain ⟨⟨a, b⟩, hz⟩ := z
  show (if a = 1 then b else a) = a * b
  rcases hz with h | h
  · have h : a = 1 := h
    simp [h]
  · have h : b = 1 := h
    by_cases h' : a = 1 <;> simp [h, h']

end OMA.S_mo_41499

open OMA.S_mo_41499

theorem OMA.solution : type_of% @OMA.S_mo_41499.main := by
  refine ⟨fun X t => groupClasses X, ?_, ?_⟩
  · intro X t
    letI := groupClasses X
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f g; rfl
    · rfl
    · intro f; rfl
    · intro f g w hf hg
      have e : wedgeFold.comp w = (wedgeLeft.comp w) * (wedgeRight.comp w) := by
        ext x
        exact congrArg _ (wedgeFold_apply (w x))
      rw [e]
      have h1 : classOf (wedgeLeft.comp w) = classOf f := Quotient.sound hf
      have h2 : classOf (wedgeRight.comp w) = classOf g := Quotient.sound hg
      rw [← h1, ← h2]
      rfl
  · intro X Y tX tY k
    letI := groupClasses X
    letI := groupClasses Y
    let φ : C(Y, Circle) →* C(X, Circle) :=
      { toFun := fun f => f.comp k
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    let ψ : C(Y, Circle) →* (homCon X).Quotient := (Con.mk' (homCon X)).comp φ
    have hψ : homCon Y ≤ Con.ker ψ := by
      intro a b h
      exact Quotient.sound ((show ContinuousMap.Homotopic a b from h).comp
        (ContinuousMap.Homotopic.refl k))
    exact ⟨Con.lift (homCon Y) ψ hψ, fun f => rfl⟩
