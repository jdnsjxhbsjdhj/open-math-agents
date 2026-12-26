import OMAStatements.S_mo_497086
import Mathlib

section

open CategoryTheory OMA.S_mo_497086

def spanToHom {X Y : FinSpanObj} (s : RawSpan X Y) : (X.carrier → ℕ) →+ (Y.carrier → ℕ) where
  toFun f y := ∑ z, if s.right z = y then f (s.left z) else 0
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [ite_add_zero, Finset.sum_add_distrib]

def spanFunctor : FinSpanObj ⥤ FreeCommMonObj where
  obj X := ⟨X.carrier → ℕ, inferInstance, _, ⟨AddEquiv.arrowCongr (Fintype.equivFin _) (.refl _)⟩⟩
  map := Quotient.lift (β := (_ → ℕ) →+ (_ → ℕ)) spanToHom fun _ _ ⟨e, hl, hr⟩ => by ext; simp [spanToHom, ← e.sum_comp, hl, hr]
  map_id _ := AddMonoidHom.ext fun f => funext (Fintype.sum_ite_eq' · f)
  map_comp f g := Quotient.inductionOn₂ f g fun s₁ s₂ => AddMonoidHom.ext fun h => funext fun w =>
    (Finset.sum_subtype _ Finset.mem_filter_univ fun q : s₁.apex × s₂.apex =>
      if s₂.right q.2 = w then h (s₁.left q.1) else 0).symm.trans <| by
    rw [Finset.sum_filter, Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp [*, spanToHom]

def spanFunctorFF : spanFunctor.FullyFaithful where
  preimage (g : (_ → ℕ) →+ (_ → ℕ)) :=
    ⟦⟨Σ p : _ × _, Fin (g (Pi.single p.1 1) p.2), inferInstance, (·.1.1), (·.1.2)⟩⟧
  map_preimage (g : (_ → ℕ) →+ (_ → ℕ)) := by
    show spanToHom _ = g
    ext i y
    simp [spanToHom, Fintype.sum_sigma, Fintype.sum_prod_type, Pi.single_apply]
  preimage_map s := Quotient.inductionOn s fun r =>
    have h (p : _ × _) : Fintype.card (Fin (spanToHom r (Pi.single p.1 1) p.2)) =
        Fintype.card {z // (r.left z, r.right z) = p} := by
      simp [spanToHom, Fintype.card_subtype, Pi.single_apply, ← ite_and, Prod.ext_iff, and_comm]
    Quotient.sound ⟨(Equiv.sigmaCongrRight fun p => Fintype.equivOfCardEq (h p)).trans
      (Equiv.sigmaFiberEquiv _), fun z => congrArg Prod.fst (Fintype.equivOfCardEq (h z.1) z.2).2,
      fun z => congrArg Prod.snd (Fintype.equivOfCardEq (h z.1) z.2).2⟩

theorem OMA.solution : type_of% @OMA.S_mo_497086.main :=
  ⟨@Functor.asEquivalence _ _ _ _ spanFunctor ⟨spanFunctorFF.faithful, spanFunctorFF.full,
    ⟨fun M => M.isFreeFG.elim fun n ⟨e⟩ => ⟨⟨Fin n, inferInstance, inferInstance⟩,
      ⟨⟨e.symm.toAddMonoidHom, e.toAddMonoidHom, AddMonoidHom.ext e.apply_symm_apply,
        AddMonoidHom.ext e.symm_apply_apply⟩⟩⟩⟩⟩⟩

end
