import OMAStatements.S_mo_191940

open OMA.S_mo_191940

open MulAction

theorem OMA.solution : type_of% @OMA.S_mo_191940.main := by
  intro G X _ _
  have surj : ∀ (Y : Type) [MulAction G Y] (f : Y →[G] X), Function.Surjective (unit f) := by
    intro Y _ f ⟨⟨x, o⟩, h⟩
    induction o using Quotient.inductionOn' with
    | h y =>
      obtain ⟨g, hg⟩ := Quotient.exact' h
      refine ⟨g • y, Subtype.ext (Prod.ext ?_ (Quotient.sound' ⟨g, rfl⟩))⟩
      exact (map_smul f g y).trans hg
  refine ⟨surj, ⟨fun h g x hx => ?_, fun free Y _ f => ⟨?_, surj Y f⟩⟩, fun Z q => ⟨?_, ?_⟩⟩
  · let f : G × X →[G] X := ⟨Prod.snd, fun _ _ => rfl⟩
    have e : unit f (g, x) = unit f (1, x) := by
      refine Subtype.ext (Prod.ext rfl (Quotient.sound' ⟨g, ?_⟩))
      exact Prod.ext (mul_one g) hx
    exact congrArg Prod.fst ((h (G × X) f).1 e)
  · intro y y' h
    have h1 : f y = f y' := congrArg (fun p => p.1.1) h
    have h2 : (Quotient.mk'' y : orbitRel.Quotient G Y) = Quotient.mk'' y' :=
      congrArg (fun p => p.1.2) h
    obtain ⟨g, hg⟩ := Quotient.exact' h2
    have hg' : g • y' = y := hg
    have : g • f y' = f y' := by rw [← map_smul, hg', h1]
    rw [← hg', free g _ this, one_smul]
  · intro z
    exact ⟨(q z).out, Quotient.out_eq' _⟩
  · intro z x x' h h'
    obtain ⟨g, hg⟩ := Quotient.exact' (h'.trans h.symm)
    exact ⟨g, hg⟩
