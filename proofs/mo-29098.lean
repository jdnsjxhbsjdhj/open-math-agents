import OMAStatements.S_mo_29098
import Mathlib

open OMA.S_mo_29098

theorem OMA.solution : type_of% @OMA.S_mo_29098.main := by
  have hmapTerm_subst : ∀ {S₁ S₂ : Sig} (φ : SigHom S₁ S₂) {n m : ℕ}
      (t : Term S₁ n) (σ : Fin n → Term S₁ m),
      mapTerm φ (substTerm t σ) = substTerm (mapTerm φ t) (fun i => mapTerm φ (σ i)) := by
    intro S₁ S₂ φ n m t σ
    induction t with
    | var i => rfl
    | app o args ih =>
      dsimp only [substTerm, mapTerm]
      congr 1; funext j; exact ih _
  have hmapTerm_comp : ∀ {S₁ S₂ S₃ : Sig} (f : SigHom S₁ S₂) (g : SigHom S₂ S₃)
      {n : ℕ} (t : Term S₁ n),
      mapTerm (f.comp g) t = mapTerm g (mapTerm f t) := by
    intro S₁ S₂ S₃ f g n t
    induction t with
    | var i => rfl
    | app o args ih =>
      dsimp only [mapTerm, SigHom.comp]
      congr 1; funext j
      exact (ih (Fin.cast ((g.mapAr (f.mapOp o)).trans (f.mapAr o)) j)).trans rfl
  have hder_map : ∀ {T₁ T₂ : EqTheory} (h : ThHom T₁ T₂) {n : ℕ} {s t : Term T₁.sig n},
      Derives T₁ s t → Derives T₂ (mapTerm h.φ s) (mapTerm h.φ t) := by
    intro T₁ T₂ h n s t hd
    induction hd with
    | ax hax => exact h.pres hax
    | refl s => exact Derives.refl _
    | symm _ ih => exact Derives.symm ih
    | trans _ _ ih1 ih2 => exact Derives.trans ih1 ih2
    | cong o _ ih =>
      exact Derives.cong (h.φ.mapOp o) (fun j => ih (Fin.cast (h.φ.mapAr o) j))
    | subst σ _ ih =>
      rw [hmapTerm_subst, hmapTerm_subst]
      exact Derives.subst (fun i => mapTerm h.φ (σ i)) ih
  have hSigHom_ext : ∀ {S₁ S₂ : Sig} {f g : SigHom S₁ S₂},
      (∀ o : S₁.Op, f.mapOp o = g.mapOp o) → f = g := by
    rintro S₁ S₂ ⟨f, hf⟩ ⟨g, hg⟩ h
    have : f = g := funext h
    subst this; rfl
  have hThHom_ext : ∀ {T₁ T₂ : EqTheory} {f g : ThHom T₁ T₂},
      f.φ = g.φ → f = g := by
    rintro T₁ T₂ ⟨φ₁, p₁⟩ ⟨φ₂, p₂⟩ h
    subst h; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S n m k t σ τ
    constructor
    · induction t with
      | var i => rfl
      | app o args ih =>
        dsimp only [substTerm]; congr 1; funext j; exact ih j
    · induction t with
      | var i => rfl
      | app o args ih =>
        dsimp only [substTerm]; congr 1; funext j; exact ih j
  · exact hder_map
  · intro T
    refine ⟨⟨⟨PEmpty.elim, fun o => o.elim⟩, fun h => h.elim⟩, trivial, ?_⟩
    intro h _
    apply hThHom_ext; apply hSigHom_ext; intro o; exact o.elim
  · intro T₁ T₂
    let i₁ : ThHom T₁ (coprodTh T₁ T₂) :=
      ⟨inlSig T₁.sig T₂.sig, fun h => Derives.ax (Or.inl ⟨_, _, h, rfl, rfl⟩)⟩
    let i₂ : ThHom T₂ (coprodTh T₁ T₂) :=
      ⟨inrSig T₁.sig T₂.sig, fun h => Derives.ax (Or.inr ⟨_, _, h, rfl, rfl⟩)⟩
    refine ⟨i₁, i₂, ?_⟩
    intro T h₁ h₂
    let φ : SigHom (coprodTh T₁ T₂).sig T.sig :=
      { mapOp := Sum.elim h₁.φ.mapOp h₂.φ.mapOp
        mapAr := fun o => by cases o with | inl a => exact h₁.φ.mapAr a | inr b => exact h₂.φ.mapAr b }
    have hc1 : i₁.φ.comp φ = h₁.φ := hSigHom_ext fun _ => rfl
    have hc2 : i₂.φ.comp φ = h₂.φ := hSigHom_ext fun _ => rfl
    let h : ThHom (coprodTh T₁ T₂) T :=
      { φ := φ
        pres := by
          rintro n s t (⟨s₁, t₁, hax, rfl, rfl⟩ | ⟨s₂, t₂, hax, rfl, rfl⟩)
          · dsimp only [coprodTh] at φ ⊢
            rw [← hmapTerm_comp (inlSig T₁.sig T₂.sig) φ s₁, ← hmapTerm_comp (inlSig T₁.sig T₂.sig) φ t₁]
            have hc1' : (inlSig T₁.sig T₂.sig).comp φ = h₁.φ := hc1
            rw [hc1']; exact h₁.pres hax
          · dsimp only [coprodTh] at φ ⊢
            rw [← hmapTerm_comp (inrSig T₁.sig T₂.sig) φ s₂, ← hmapTerm_comp (inrSig T₁.sig T₂.sig) φ t₂]
            have hc2' : (inrSig T₁.sig T₂.sig).comp φ = h₂.φ := hc2
            rw [hc2']; exact h₂.pres hax }
    refine ⟨h, ⟨hc1, hc2⟩, ?_⟩
    · intro h' ⟨hh1, hh2⟩
      apply hThHom_ext; apply hSigHom_ext
      intro o; cases o with
      | inl a => exact congrArg (fun k : SigHom T₁.sig T.sig => k.mapOp a) hh1
      | inr b => exact congrArg (fun k : SigHom T₂.sig T.sig => k.mapOp b) hh2
  · intro T₀ T₁ T₂ f g
    let i₁ : ThHom T₁ (pushoutTh f g) :=
      ⟨pushInlSig f g, fun h => Derives.ax (Or.inl ⟨_, _, h, rfl, rfl⟩)⟩
    let i₂ : ThHom T₂ (pushoutTh f g) :=
      ⟨pushInrSig f g, fun h => Derives.ax (Or.inr ⟨_, _, h, rfl, rfl⟩)⟩
    have hcomm : f.φ.comp i₁.φ = g.φ.comp i₂.φ := hSigHom_ext fun o =>
      Quot.sound (Relation.EqvGen.rel _ _ ⟨o, rfl, rfl⟩)
    refine ⟨i₁, i₂, ?_, ?_⟩
    · exact hcomm
    · intro T h₁ h₂ hh
      let φ : SigHom (pushoutTh f g).sig T.sig :=
        { mapOp := Quot.lift (Sum.elim h₁.φ.mapOp h₂.φ.mapOp) (by
            intro x y hr
            induction hr with
            | rel a b hab =>
              rcases hab with ⟨o, rfl, rfl⟩
              exact congrArg (fun k : SigHom T₀.sig T.sig => k.mapOp o) hh
            | refl _ => rfl
            | symm _ _ _ ih => exact ih.symm
            | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)
          mapAr := fun q => by
            induction q using Quot.ind with | _ x =>
            cases x with
            | inl a => exact h₁.φ.mapAr a
            | inr b => exact h₂.φ.mapAr b }
      have hc1 : i₁.φ.comp φ = h₁.φ := hSigHom_ext fun _ => rfl
      have hc2 : i₂.φ.comp φ = h₂.φ := hSigHom_ext fun _ => rfl
      let h : ThHom (pushoutTh f g) T :=
        { φ := φ
          pres := by
            rintro n s t (⟨s₁, t₁, hax, rfl, rfl⟩ | ⟨s₂, t₂, hax, rfl, rfl⟩)
            · dsimp only [pushoutTh] at φ ⊢
              rw [← hmapTerm_comp (pushInlSig f g) φ s₁, ← hmapTerm_comp (pushInlSig f g) φ t₁]
              have hc1' : (pushInlSig f g).comp φ = h₁.φ := hc1
              rw [hc1']; exact h₁.pres hax
            · dsimp only [pushoutTh] at φ ⊢
              rw [← hmapTerm_comp (pushInrSig f g) φ s₂, ← hmapTerm_comp (pushInrSig f g) φ t₂]
              have hc2' : (pushInrSig f g).comp φ = h₂.φ := hc2
              rw [hc2']; exact h₂.pres hax }
      refine ⟨h, ⟨hc1, hc2⟩, ?_⟩
      intro h' ⟨hh1, hh2⟩
      apply hThHom_ext; apply hSigHom_ext
      intro q
      induction q using Quot.ind with | _ x =>
      cases x with
      | inl a => exact congrArg (fun k : SigHom T₁.sig T.sig => k.mapOp a) hh1
      | inr b => exact congrArg (fun k : SigHom T₂.sig T.sig => k.mapOp b) hh2
