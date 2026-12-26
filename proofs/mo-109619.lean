import OMAStatements.S_mo_109619

open OMA.S_mo_109619 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_109619.main := by
  have hom_ext : ∀ {A : Type _} [CommRing A] {σ : A →+* A} {p : A}
      {X Y : FontaineTriple A σ p} {f g : X ⟶ Y},
      f.fL = g.fL → f.fM = g.fM → f = g := by
    intro A _ σ p X Y f g hL hM
    change FontaineTriple.Hom X Y at f g
    cases f; cases g; cases hL; cases hM; rfl
  have mk_mono_epi :
      ∀ {A : Type _} [CommRing A] [IsDomain A] (p : A) (hp : p ≠ 0),
        Mono (mulP A p hp) ∧ Epi (mulP A p hp) := by
    intro A _ _ p hp
    constructor
    · refine ⟨fun {Z} g₁ g₂ h => hom_ext ?_ ?_⟩
      · refine LinearMap.ext fun z => ?_
        let y₁ : A := g₁.fL z
        let y₂ : A := g₂.fL z
        have hl : p * y₁ = p * y₂ := congrArg (fun k => k.fL z) h
        exact (mul_left_cancel₀ hp hl : y₁ = y₂)
      · refine LinearMap.ext fun z => ?_
        let y₁ : A := g₁.fM z
        let y₂ : A := g₂.fM z
        have hm : p * y₁ = p * y₂ := congrArg (fun k => k.fM z) h
        exact (mul_left_cancel₀ hp hm : y₁ = y₂)
    · refine ⟨fun {Z} g₁ g₂ h => hom_ext ?_ ?_⟩
      · refine LinearMap.ext fun x => ?_
        have hdiff : p • (g₁.fL x - g₂.fL x) = 0 := by
          have h1 : g₁.fL (p • x) = g₂.fL (p • x) := congrArg (fun k => k.fL x) h
          have h2 : p • g₁.fL x = p • g₂.fL x := by
            simpa [map_smul] using h1
          rw [smul_sub, h2, sub_self]
        have hzero : g₁.fL x - g₂.fL x = 0 := by
          let b := Module.Free.chooseBasis A Z.L
          apply b.ext_elem
          intro i
          have hc : p * b.repr (g₁.fL x - g₂.fL x) i = 0 := by
            have := congrArg (fun y => b.repr y i) hdiff
            simpa [map_smul, smul_eq_mul] using this
          exact (by simpa using (mul_eq_zero.mp hc).resolve_left hp)
        exact sub_eq_zero.mp hzero
      · refine LinearMap.ext fun x => ?_
        have h1 : g₁.fM (p • x) = g₂.fM (p • x) :=
          congrArg (fun k => k.fM x) h
        have hF1 : Z.F (g₁.fM x) = g₁.fM (p • x) := (g₁.hfF x).symm
        have hF2 : Z.F (g₂.fM x) = g₂.fM (p • x) := (g₂.hfF x).symm
        exact Z.hF_inj (hF1.trans (h1.trans hF2.symm))
  have mk_not_iso :
      ∀ {A : Type _} [CommRing A] [IsDomain A] (p : A) (hp : p ≠ 0),
        ¬ IsUnit p → ¬ IsIso (mulP A p hp) := by
    intro A _ _ p hp hnu hiso
    obtain ⟨hinv, hid, _⟩ := hiso.out
    let v : A := hinv.fL (1 : A)
    have h1 : hinv.fL (p * (1 : A)) = (1 : A) :=
      congrArg (fun k => k.fL (1 : A)) hid
    have h2 : p * v = 1 := by
      have hs : hinv.fL (p • (1 : A)) = p • hinv.fL (1 : A) := hinv.fL.map_smul p (1 : A)
      exact (hs.symm.trans h1)
    exact hnu (IsUnit.of_mul_eq_one v h2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ σ p
    refine Limits.IsZero.mk ?_ ?_
    · intro X
      refine ⟨⟨{ fL := 0, fM := 0, hfF := fun _ => by simp, hfr := fun _ => by simp }⟩, ?_⟩
      intro f
      exact hom_ext
        (LinearMap.ext fun x => by cases x; exact f.fL.map_zero)
        (LinearMap.ext fun x => by cases x; exact f.fM.map_zero)
    · intro X
      refine ⟨⟨{ fL := 0, fM := 0, hfF := fun _ => by simp, hfr := fun _ => by simp }⟩, ?_⟩
      intro f
      exact hom_ext
        (LinearMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _)
        (LinearMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _)
  · intro A _ σ p X Y
    refine ⟨
      { fL := LinearMap.inl A X.L Y.L
        fM := LinearMap.inl A X.M Y.M
        hfF := fun _ => Prod.ext rfl (map_zero Y.F).symm
        hfr := fun _ => Prod.ext rfl (map_zero Y.r).symm },
      { fL := LinearMap.inr A X.L Y.L
        fM := LinearMap.inr A X.M Y.M
        hfF := fun _ => Prod.ext (map_zero X.F).symm rfl
        hfr := fun _ => Prod.ext (map_zero X.r).symm rfl },
      { fL := LinearMap.fst A X.L Y.L
        fM := LinearMap.fst A X.M Y.M
        hfF := fun m => rfl
        hfr := fun l => rfl },
      { fL := LinearMap.snd A X.L Y.L
        fM := LinearMap.snd A X.M Y.M
        hfF := fun m => rfl
        hfr := fun l => rfl },
      ?_, ?_, ?_, ?_, ?_⟩
    · exact hom_ext rfl rfl
    · exact hom_ext rfl rfl
    · exact hom_ext rfl rfl
    · exact hom_ext rfl rfl
    · exact hom_ext
        (LinearMap.ext fun ⟨x, y⟩ => by change (x, (0 : Y.L)) + ((0 : X.L), y) = (x, y); simp)
        (LinearMap.ext fun ⟨x, y⟩ => by change (x, (0 : Y.M)) + ((0 : X.M), y) = (x, y); simp)
  · intro A _ _ p hp
    exact ⟨(mk_mono_epi p hp).1, (mk_mono_epi p hp).2, mk_not_iso p hp⟩
  · intro p hp hbal
    have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hnu : ¬ IsUnit (p : ℤ_[p]) := by
      intro hu
      have hnorm : ‖(p : ℤ_[p])‖ = 1 := PadicInt.isUnit_iff.mp hu
      have hlt : ‖(p : ℤ_[p])‖ < 1 := by
        rw [PadicInt.norm_p]
        exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p)
      linarith
    have hom_ext_0 : ∀ {X Y : FontaineTriple ℤ_[p] (RingHom.id ℤ_[p]) (p : ℤ_[p])} {f g : X ⟶ Y},
        f.fL = g.fL → f.fM = g.fM → f = g := by
      intro X Y f g hL hM
      change FontaineTriple.Hom X Y at f g
      cases f; cases g; cases hL; cases hM; rfl
    have hmono : Mono (mulP ℤ_[p] (p : ℤ_[p]) hp0) := by
      refine ⟨fun {Z} g₁ g₂ h => hom_ext_0 ?_ ?_⟩
      · refine LinearMap.ext fun z => ?_
        let y₁ : ℤ_[p] := g₁.fL z
        let y₂ : ℤ_[p] := g₂.fL z
        have hl : (p : ℤ_[p]) * y₁ = (p : ℤ_[p]) * y₂ := congrArg (fun k => k.fL z) h
        exact (mul_left_cancel₀ hp0 hl : y₁ = y₂)
      · refine LinearMap.ext fun z => ?_
        let y₁ : ℤ_[p] := g₁.fM z
        let y₂ : ℤ_[p] := g₂.fM z
        have hm : (p : ℤ_[p]) * y₁ = (p : ℤ_[p]) * y₂ := congrArg (fun k => k.fM z) h
        exact (mul_left_cancel₀ hp0 hm : y₁ = y₂)
    have hepi : Epi (mulP ℤ_[p] (p : ℤ_[p]) hp0) := by
      refine ⟨fun {Z} g₁ g₂ h => hom_ext_0 ?_ ?_⟩
      · refine LinearMap.ext fun x => ?_
        have hdiff : (p : ℤ_[p]) • (g₁.fL x - g₂.fL x) = 0 := by
          have h1 : g₁.fL ((p : ℤ_[p]) • x) = g₂.fL ((p : ℤ_[p]) • x) := congrArg (fun k => k.fL x) h
          have h2 : (p : ℤ_[p]) • g₁.fL x = (p : ℤ_[p]) • g₂.fL x := by simpa [map_smul] using h1
          rw [smul_sub, h2, sub_self]
        have hzero : g₁.fL x - g₂.fL x = 0 := by
          let b := Module.Free.chooseBasis ℤ_[p] Z.L
          apply b.ext_elem
          intro i
          have hc : (p : ℤ_[p]) * b.repr (g₁.fL x - g₂.fL x) i = 0 := by
            have := congrArg (fun y => b.repr y i) hdiff
            simpa [map_smul, smul_eq_mul] using this
          exact (by simpa using (mul_eq_zero.mp hc).resolve_left hp0)
        exact sub_eq_zero.mp hzero
      · refine LinearMap.ext fun x => ?_
        have h1 : g₁.fM ((p : ℤ_[p]) • x) = g₂.fM ((p : ℤ_[p]) • x) := congrArg (fun k => k.fM x) h
        have hF1 : Z.F (g₁.fM x) = g₁.fM ((p : ℤ_[p]) • x) := (g₁.hfF x).symm
        have hF2 : Z.F (g₂.fM x) = g₂.fM ((p : ℤ_[p]) • x) := (g₂.hfF x).symm
        exact Z.hF_inj (hF1.trans (h1.trans hF2.symm))
    have hiso : IsIso (mulP ℤ_[p] (p : ℤ_[p]) hp0) :=
      @isIso_of_mono_of_epi _ _ _ _ _ _ hmono hepi
    obtain ⟨hinv, hid, _⟩ := hiso.out
    let v : ℤ_[p] := hinv.fL (1 : ℤ_[p])
    have h1 : hinv.fL ((p : ℤ_[p]) * (1 : ℤ_[p])) = (1 : ℤ_[p]) :=
      congrArg (fun k => k.fL (1 : ℤ_[p])) hid
    have h2 : (p : ℤ_[p]) * v = 1 := by
      have hs : hinv.fL ((p : ℤ_[p]) • (1 : ℤ_[p])) = (p : ℤ_[p]) • hinv.fL (1 : ℤ_[p]) :=
        hinv.fL.map_smul (p : ℤ_[p]) (1 : ℤ_[p])
      exact hs.symm.trans h1
    exact hnu (IsUnit.of_mul_eq_one v h2)
