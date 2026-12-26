import OMAStatements.S_mo_233677

open OMA.S_mo_233677

theorem OMA.solution : type_of% @OMA.S_mo_233677.main := by
  intro H F z sum sym hz unitSym gen h0 h1
  have h3 : ∀ x : H 3 3, x = z := by
    apply gen (fun x => x = z) rfl
    · intro a b c
      apply unitSym
      cases a with
      | mk v hv =>
        cases v with
        | false => exact False.elim (hv rfl)
        | true => rfl
    · intro x y hx hy
      rw [hx, hy, hz]
  have skip (p : Nat) (hp : p < 4)
      (h : ∀ x y : H (2 * (p : Int) - 3) p, x = y)
      (x : Fin 3) (hx : F.mem p x) : F.mem (p+1) x := by
    obtain ⟨a, _, ha⟩ := F.onto p hp x hx
    obtain ⟨b, _, hb⟩ := F.onto p hp 0 (F.zero p)
    apply F.kernel p x hx
    rw [← ha, ← hb, h a b]
  have top2 (x) : F.mem 2 x :=
    skip 1 (by decide) h1 x (skip 0 (by decide) h0 x (F.top x))
  have bot3 (x) (hx : F.mem 3 x) : x = 0 :=
    F.bottom x (skip 3 (by decide) (fun a b => (h3 a).trans (h3 b).symm) x hx)
  have reps := fun x => F.onto 2 (by decide) x (top2 x)
  refine ⟨fun x => Classical.choose (reps x), ?_⟩
  intro x y h
  apply F.separated 2 x y (top2 x) (top2 y) bot3
  exact (Classical.choose_spec (reps x)).2.symm.trans
    ((congrArg (F.code 2) h).trans (Classical.choose_spec (reps y)).2)
