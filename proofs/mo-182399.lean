import OMAStatements.S_mo_182399

-- Product homotopy: only h and rel given, the h0/h1 fields close by their default cat_disch; Kan filler built factorwise.

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial

noncomputable def P {I : Type} {X Y : I → SSet.{0}} (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ X i)
    (H : ∀ i, SSet.Homotopy (f i ≫ g i) (𝟙 (X i))) : SSet.Homotopy (Limits.Pi.map f ≫ Limits.Pi.map g) (𝟙 _) where
  h := Pi.lift fun i => (Pi.π X i ▷ Δ[1]) ≫ (H i).h
  rel := by ext m k y; exact y.1.2.elim

lemma K {I : Type} (Y : I → SSet.{0}) (hY : ∀ i, SSet.KanComplex (Y i)) : SSet.KanComplex (∏ᶜ Y) :=
  SSet.KanComplex.iff.2 fun n k f hf => by
  obtain ⟨φ, h⟩ := hf.exists_desc
  choose ψ hψ using fun i => have := hY i; (SSet.horn.IsCompatible.of_hom (φ ≫ Pi.π Y i)).exists_lift_of_kanComplex
  exact ⟨Pi.lift ψ, fun j hj => Pi.hom_ext _ _ fun i => by simpa [← h j hj] using hψ i j hj⟩

theorem OMA.solution : type_of% @OMA.S_mo_182399.main := fun I X Y hY hXY => by
  choose f g a b using hXY
  exact ⟨K Y hY, Limits.Pi.map f, Limits.Pi.map g, ⟨P f g fun i => (a i).some⟩, ⟨P g f fun i => (b i).some⟩⟩
