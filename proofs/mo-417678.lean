import OMAStatements.S_mo_417678

open CategoryTheory AlgebraicTopology Limits OMA.S_mo_417678

theorem OMA.solution : type_of% @OMA.S_mo_417678.main := by
  have h0 : ∀ X : TopCat.{0}, Nontrivial ((H 0).obj X) ↔ Nonempty X := by
    intro X
    constructor
    · intro hn
      by_contra he
      rw [not_nonempty_iff] at he
      have : IsEmpty (ZerothHomotopy X) :=
        ⟨fun z => Quotient.inductionOn z (fun x => he.false x)⟩
      have hz : IsZero (∐ (fun (_ : ZerothHomotopy X) => ModuleCat.of ℤ ℤ)) := by
        rw [IsZero.iff_id_eq_zero]
        ext1 b
        exact isEmptyElim b
      have hz' : IsZero ((H 0).obj X) :=
        hz.of_iso (TopCat.singularHomology₀Iso X (ModuleCat.of ℤ ℤ))
      have := ModuleCat.subsingleton_of_isZero hz'
      exact not_nontrivial _ hn
    · rintro ⟨x⟩
      let P : TopCat.{0} := TopCat.of PUnit
      let i : P ⟶ X := TopCat.ofHom (ContinuousMap.const PUnit x)
      let r : X ⟶ P := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
      have hir : i ≫ r = 𝟙 P := by
        ext
      have : PathConnectedSpace P := inferInstanceAs (PathConnectedSpace PUnit)
      have hP : Nontrivial ((H 0).obj P) := by
        let e := (asIso (P.singularHomology₀ε (ModuleCat.of ℤ ℤ))).toLinearEquiv
        exact e.toEquiv.nontrivial
      have hcomp : (H 0).map i ≫ (H 0).map r = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, hir]
        exact CategoryTheory.Functor.map_id (H 0) P
      have hinj : Function.Injective ((H 0).map i) := by
        intro a b hab
        have := congrArg ((H 0).map r) hab
        rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, hcomp] at this
        simpa using this
      exact hinj.nontrivial
  refine ⟨fun j X Y Z f g => (H j).map_comp f g, ?_, h0, ?_⟩
  · intro j X Y f g h
    exact h.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℤ ℤ) j
  · intro S hpar hstab hex
    classical
    have hex' : ∃ n : ℕ, Nonempty (S (1 - 2 * (n : ℤ))) := by
      obtain ⟨c, hc⟩ := hex
      obtain ⟨n, rfl⟩ := hpar c hc
      exact ⟨n, hc⟩
    refine ⟨Nat.find hex', fun c => ?_⟩
    rw [h0]
    constructor
    · intro hc
      obtain ⟨n, rfl⟩ := hpar c hc
      exact ⟨n, Nat.find_min' hex' hc, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      induction n, hn using Nat.le_induction with
      | base => exact Nat.find_spec hex'
      | succ n _ ih =>
          obtain ⟨f⟩ := hstab n
          exact ih.map f
