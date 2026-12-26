import OMAReductions.R_mo_348340_R1

-- Credit: @jeonbik

-- Credit: @bigdegenenergy

namespace OMA.BoundedFiniteField

private abbrev Tables (K X : Type) :=
  (X → X → X) × (X → X → X) × (K → X)

/-- Record the two binary operations and the scalar embedding in carrier coordinates. -/
private def tables (K : Type) [Field K] {A X : Type} [Ring A] [Algebra K A]
    (e : A ≃ X) : Tables K X :=
  (fun x y => e (e.symm x + e.symm y),
   fun x y => e (e.symm x * e.symm y),
   fun c => e (algebraMap K A c))

private def algEquivOfTables (K : Type) [Field K] {A B X : Type}
    [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    (e : A ≃ X) (f : B ≃ X) (h : tables K e = tables K f) : A ≃ₐ[K] B where
  toEquiv := e.trans f.symm
  map_add' x y := by
    apply f.injective
    have he := congrArg (fun t : Tables K X => t.1 (e x) (e y)) h
    simpa [tables, Equiv.trans_apply] using he
  map_mul' x y := by
    apply f.injective
    have he := congrArg (fun t : Tables K X => t.2.1 (e x) (e y)) h
    simpa [tables, Equiv.trans_apply] using he
  commutes' c := by
    apply f.injective
    have he := congrArg (fun t : Tables K X => t.2.2 c) h
    simpa [tables, Equiv.trans_apply] using he

private abbrev Codes (K : Type) (D : ℕ) :=
  Σ d : Fin (D + 1), Tables K (Fin d.val → K)

private def Realized (K : Type) [Field K] (D : ℕ) (t : Codes K D) : Prop :=
  ∃ B : AlgCat.{0} K, ∃ e : B ≃ (Fin t.1.val → K), tables K e = t.2

end OMA.BoundedFiniteField

open OMA.BoundedFiniteField in
theorem OMA.solution : OMA.R_mo_348340_R1.H1 := by
  classical
  intro K _ _ D
  let T := {t : Codes K D // Realized K D t}
  letI : Finite (Codes K D) := inferInstance
  letI : Fintype T := Fintype.ofFinite T
  let q := Fintype.equivFin T
  let B : T → AlgCat.{0} K := fun t => t.property.choose
  refine ⟨Fintype.card T, fun k => B (q.symm k), ?_⟩
  intro A _ _ _ hA
  let d : Fin (D + 1) := ⟨Module.finrank K A, Nat.lt_succ_of_le hA⟩
  let e : A ≃ (Fin d.val → K) := (Module.finBasis K A).equivFun.toEquiv
  let t : T := ⟨⟨d, tables K e⟩, ⟨AlgCat.of K A, e, rfl⟩⟩
  have ht : ∃ f : B t ≃ (Fin d.val → K), tables K f = tables K e :=
    t.property.choose_spec
  obtain ⟨f, hf⟩ := ht
  refine ⟨q t, ?_⟩
  change Nonempty (A ≃ₐ[K] B (q.symm (q t)))
  rw [q.symm_apply_apply]
  exact ⟨algEquivOfTables K e f hf.symm⟩
