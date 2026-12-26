import OMAStatements.S_mo_410359

open CategoryTheory ConcreteCategory OMA.S_mo_410359
open scoped MonoidalCategory

private abbrev W := ofTypeMonad (Writer (Multiplicative ℕ))

private def lax : (W : Type ⥤ Type).LaxMonoidal where
  ε := ↾fun _ => (PUnit.unit, 1)
  μ X Y := ↾fun p => ((p.1.1, p.2.1), p.1.2 * p.2.2)
  μ_natural_left _ _ := rfl
  μ_natural_right _ _ := rfl
  associativity X Y Z := by
    apply hom_ext
    rintro ⟨⟨⟨x,a⟩,y,b⟩,z,c⟩
    exact congrArg (Prod.mk _) (mul_assoc a b c)
  left_unitality X := by
    apply hom_ext
    rintro ⟨_,x,a⟩
    exact congrArg (Prod.mk _) (one_mul a).symm
  right_unitality X := by
    apply hom_ext
    rintro ⟨⟨x,a⟩,_⟩
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_410359.main := by
  refine ⟨⟨fun _ => ↾fun _ => PUnit.unit, fun _ => ↾fun x => (x,x),
      fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩, W, lax, ?_⟩
  letI := lax
  refine ⟨⟨rfl, fun _ _ => rfl⟩, ⟨rfl, fun X Y => ?_⟩, ?_⟩
  · apply hom_ext
    rintro ⟨⟨⟨x,a⟩,b⟩,⟨y,c⟩,d⟩
    exact congrArg (Prod.mk _) (mul_mul_mul_comm b d a c)
  · rintro ⟨m, _, e, _, h, _⟩
    have := congrArg (fun f => (f.of ()).2.toAdd)
      (h (.mk W Unit) (.mk W Unit) ⟨↾fun _ => ((), Multiplicative.ofAdd 1)⟩)
    exact (by omega : ∀ q, 1 + q ≠ q) _ this
