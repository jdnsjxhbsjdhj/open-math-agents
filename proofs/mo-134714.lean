import OMAStatements.S_mo_134714

/-!
Source: https://mathoverflow.net/questions/134714
Credit: @Kay0k1

Descent for compatible formal laws interpreted on test objects. For two commutative monoid operations written in formal-law coordinates over a common base, the fiber product inherits the unique projected operation and satisfies the unit, symmetry and associativity identities. Only the operation and unit are required. No spectrum construction or comparison with MU.
-/

open OMA.S_mo_134714

theorem OMA.solution : type_of% @OMA.S_mo_134714.main := by
  intro A B C L R S f g fe ge hf hg
  let e : Fiber f g := ⟨(L.e, R.e), fe.trans ge.symm⟩
  let op : Fiber f g → Fiber f g → Fiber f g := fun x y =>
    ⟨(L.op x.val.1 y.val.1, R.op x.val.2 y.val.2), by
      change f (L.op _ _) = g (R.op _ _)
      rw [hf, hg, x.property, y.property]⟩
  have unit : ∀ x, op e x = x := by
    intro x; apply Subtype.ext; simp [op, e, L.unit, R.unit]
  have sym : ∀ x y, op x y = op y x := by
    intro x y; apply Subtype.ext
    exact Prod.ext (L.symm _ _) (R.symm _ _)
  have assoc : ∀ x y z, op (op x y) z = op x (op y z) := by
    intro x y z; apply Subtype.ext
    exact Prod.ext (L.assoc _ _ _) (R.assoc _ _ _)
  refine ⟨⟨e, op, unit, sym, assoc⟩, ⟨rfl, fun _ _ => rfl⟩, ?_⟩
  rintro ⟨e', op', u, s, a⟩ ⟨he, ho⟩
  have h₁ : e' = e := Subtype.ext he
  have h₂ : op' = op := funext fun x => funext fun y => Subtype.ext (ho x y)
  subst e'; subst op'; rfl
