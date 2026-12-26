import OMAStatements.S_mo_428193
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_428193.main := by
  intro G V _ _ _ ρ
  have hinv : ∀ W : Submodule ℂ V, OMA.S_mo_428193.IsInvariant ρ W ↔ W ∈ ρ.invtSubmodule := by
    intro W
    rw [Representation.mem_invtSubmodule]
    exact ⟨fun h g => h g, fun h g => h g⟩
  have hcompl : ∀ a b : ρ.invtSubmodule,
      IsCompl a b ↔ IsCompl (a : Submodule ℂ V) (b : Submodule ℂ V) := by
    intro a b
    constructor
    · intro h
      exact IsCompl.of_eq (congrArg Subtype.val h.inf_eq_bot) (congrArg Subtype.val h.sup_eq_top)
    · intro h
      exact IsCompl.of_eq (Subtype.ext h.inf_eq_bot) (Subtype.ext h.sup_eq_top)
  have hiSup : ∀ (ι : Type) (f : ι → Submodule ℂ V), (∀ i, f i ∈ ρ.invtSubmodule) →
      (⨆ i, f i) ∈ ρ.invtSubmodule := by
    intro ι f hf
    rw [Representation.mem_invtSubmodule]
    intro g
    show (⨆ i, f i) ≤ (⨆ i, f i).comap (ρ g)
    refine iSup_le (fun i => ?_)
    have h1 : f i ≤ (f i).comap (ρ g) := (ρ.mem_invtSubmodule.mp (hf i) g)
    exact h1.trans (Submodule.comap_mono (le_iSup f i))
  have hD2 : OMA.S_mo_428193.Def2 ρ
      ↔ ComplementedLattice (Submodule (MonoidAlgebra ℂ G) ρ.asModule) := by
    rw [← OrderIso.complementedLattice_iff ρ.mapSubmodule]
    constructor
    · intro h
      refine ⟨fun a => ?_⟩
      obtain ⟨U', hU', hc⟩ := h a.1 ((hinv _).mpr a.2)
      exact ⟨⟨U', (hinv _).mp hU'⟩, (hcompl _ _).mpr hc⟩
    · intro h U hU
      obtain ⟨b, hb⟩ := h.exists_isCompl ⟨U, (hinv _).mp hU⟩
      exact ⟨b.1, (hinv _).mpr b.2, (hcompl _ _).mp hb⟩
  have h12 : OMA.S_mo_428193.Def1 ρ
      → ComplementedLattice (Submodule (MonoidAlgebra ℂ G) ρ.asModule) := by
    rintro ⟨ι, _, W, hW, hint⟩
    apply complementedLattice_of_sSup_atoms_eq_top
    have hWmem : ∀ i, W i ∈ ρ.invtSubmodule := fun i => (hinv _).mp (hW i).1
    have hatom : ∀ i, IsAtom (ρ.mapSubmodule ⟨W i, hWmem i⟩) := by
      intro i
      rw [OrderIso.isAtom_iff]
      refine ⟨?_, ?_⟩
      · intro h
        exact (hW i).2.1 (congrArg Subtype.val h)
      · intro b hb
        rcases (hW i).2.2 b.1 ((hinv _).mpr b.2) hb.le with h | h
        · exact Subtype.ext h
        · exact absurd (Subtype.ext h) hb.ne
    obtain ⟨t, ht⟩ : ∃ t : ρ.invtSubmodule, ρ.mapSubmodule t
        = sSup {a : Submodule (MonoidAlgebra ℂ G) ρ.asModule | IsAtom a} :=
      ⟨ρ.mapSubmodule.symm _, ρ.mapSubmodule.apply_symm_apply _⟩
    have h1 : ∀ i, W i ≤ (t : Submodule ℂ V) := by
      intro i
      have h2 : ρ.mapSubmodule ⟨W i, hWmem i⟩ ≤ ρ.mapSubmodule t := by
        rw [ht]
        exact le_sSup (hatom i)
      exact ρ.mapSubmodule.le_iff_le.mp h2
    have h3 : (t : Submodule ℂ V) = ⊤ := by
      rw [eq_top_iff, ← hint.submodule_iSup_eq_top]
      exact iSup_le h1
    have h4 : t = ⊤ := Subtype.ext h3
    rw [← ht, h4, OrderIso.map_top]
  have h21 : ComplementedLattice (Submodule (MonoidAlgebra ℂ G) ρ.asModule)
      → OMA.S_mo_428193.Def1 ρ := by
    intro hc
    obtain ⟨s, hsind, hstop, hsatom⟩ := exists_sSupIndep_of_sSup_atoms_eq_top
      (sSup_atoms_eq_top (α := Submodule (MonoidAlgebra ℂ G) ρ.asModule))
    classical
    refine ⟨s, inferInstance,
      fun x => ((ρ.mapSubmodule.symm x.1 : ρ.invtSubmodule) : Submodule ℂ V), ?_, ?_⟩
    · intro x
      have ha : IsAtom (ρ.mapSubmodule.symm x.1) :=
        (OrderIso.isAtom_iff ρ.mapSubmodule.symm x.1).mpr (hsatom x.2)
      refine ⟨(hinv _).mpr (ρ.mapSubmodule.symm x.1).2, ?_, ?_⟩
      · intro h
        exact ha.1 (Subtype.ext h)
      · intro U hU hle'
        have hU' : (⟨U, (hinv _).mp hU⟩ : ρ.invtSubmodule) ≤ ρ.mapSubmodule.symm x.1 := hle'
        rcases ha.le_iff.mp hU' with h | h
        · left
          exact congrArg Subtype.val h
        · right
          exact congrArg Subtype.val h
    · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
      constructor
      · have hind := (sSupIndep_iff s).mp hsind
        intro x
        have hxy : (x.1 : Submodule (MonoidAlgebra ℂ G) ρ.asModule)
            ⊓ (⨆ (j : s) (_ : j ≠ x), (j.1 : Submodule (MonoidAlgebra ℂ G) ρ.asModule)) = ⊥ :=
          (hind x).eq_bot
        have h5 : ρ.mapSubmodule.symm x.1 ⊓ ρ.mapSubmodule.symm
            (⨆ (j : s) (_ : j ≠ x), (j.1 : Submodule (MonoidAlgebra ℂ G) ρ.asModule)) = ⊥ := by
          rw [← OrderIso.map_inf, hxy, OrderIso.map_bot]
        have h6 : Disjoint ((ρ.mapSubmodule.symm x.1 : ρ.invtSubmodule) : Submodule ℂ V)
            ((ρ.mapSubmodule.symm
              (⨆ (j : s) (_ : j ≠ x), (j.1 : Submodule (MonoidAlgebra ℂ G) ρ.asModule))
              : ρ.invtSubmodule) : Submodule ℂ V) :=
          disjoint_iff.mpr (congrArg Subtype.val h5)
        refine h6.mono_right (iSup₂_le (fun j hj => ?_))
        have h7 : ρ.mapSubmodule.symm j.1 ≤ ρ.mapSubmodule.symm
            (⨆ (j : s) (_ : j ≠ x), (j.1 : Submodule (MonoidAlgebra ℂ G) ρ.asModule)) :=
          ρ.mapSubmodule.symm.le_iff_le.mpr
            (le_iSup₂ (f := fun (j : s) (_ : j ≠ x) =>
              (j.1 : Submodule (MonoidAlgebra ℂ G) ρ.asModule)) j hj)
        exact h7
      · obtain ⟨t, ht⟩ : ∃ t : Submodule (MonoidAlgebra ℂ G) ρ.asModule,
            ρ.mapSubmodule.symm t
              = ⟨⨆ x : s, ((ρ.mapSubmodule.symm x.1 : ρ.invtSubmodule) : Submodule ℂ V),
                hiSup s _ (fun x => (ρ.mapSubmodule.symm x.1).2)⟩ :=
          ⟨ρ.mapSubmodule _, ρ.mapSubmodule.symm_apply_apply _⟩
        have h7 : ∀ x : s, x.1 ≤ t := by
          intro x
          rw [← ρ.mapSubmodule.symm.le_iff_le, ht]
          exact le_iSup (fun x : s =>
            ((ρ.mapSubmodule.symm x.1 : ρ.invtSubmodule) : Submodule ℂ V)) x
        have h8 : t = ⊤ := by
          rw [eq_top_iff, ← hstop]
          exact sSup_le (fun a ha => h7 ⟨a, ha⟩)
        have h9 := congrArg Subtype.val ht
        rw [h8, OrderIso.map_top] at h9
        exact h9.symm
  exact ⟨fun h => hD2.mpr (h12 h), fun h => h21 (hD2.mp h)⟩
