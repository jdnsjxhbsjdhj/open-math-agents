import OMAStatements.S_mo_416141
import Mathlib

namespace OMA.P_mo_416141

open OMA.S_mo_416141 CategoryTheory

private lemma part_twoFiber (G : Type u) (X : Type u) [Group G] [MulAction G X] :
    Nonempty (Equivalence (TwoFiber G X) (Discrete X)) := by
  let F : TwoFiber G X ⥤ Discrete X :=
    { obj := fun a => Discrete.mk (a.g⁻¹ • a.pt)
      map := fun {a b} f => Discrete.eqToHom (by
        calc a.g⁻¹ • a.pt = a.g⁻¹ • (f.h⁻¹ • b.pt) := by rw [← f.eq_pt, inv_smul_smul]
          _ = (f.h * a.g)⁻¹ • b.pt := by rw [mul_inv_rev, mul_smul]
          _ = b.g⁻¹ • b.pt := by rw [f.eq_g])
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }
  let E : Discrete X ⥤ TwoFiber G X :=
    { obj := fun x => ⟨x.as, 1⟩
      map := fun {x y} f =>
        ⟨1, by rw [one_smul]; exact Discrete.eq_of_hom f, one_mul 1⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => by
        change TwoFiberHom.mk (1 : G) _ _ = TwoFiberHom.mk ((1 : G) * 1) _ _
        congr 1; exact (one_mul 1).symm }
  let unitIso : 𝟭 (TwoFiber G X) ≅ F ⋙ E :=
    NatIso.ofComponents
      (fun a =>
        { hom := ⟨a.g⁻¹, rfl, inv_mul_cancel a.g⟩
          inv := ⟨a.g, by change a.g • (a.g⁻¹ • a.pt) = a.pt; exact smul_inv_smul a.g a.pt, mul_one a.g⟩
          hom_inv_id := by
            change TwoFiberHom.mk (a.g * a.g⁻¹) _ _ = TwoFiberHom.mk 1 _ _
            congr 1
            exact mul_inv_cancel a.g
          inv_hom_id := by
            change TwoFiberHom.mk (a.g⁻¹ * a.g) _ _ = TwoFiberHom.mk 1 _ _
            congr 1
            exact inv_mul_cancel a.g })
      (fun {a b} f => by
        change TwoFiberHom.mk (b.g⁻¹ * f.h) _ _ = TwoFiberHom.mk (1 * a.g⁻¹) _ _
        congr 1
        rw [one_mul, ← f.eq_g, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one])
  let counitIso : E ⋙ F ≅ 𝟭 (Discrete X) :=
    NatIso.ofComponents
      (fun x => eqToIso (by
        change Discrete.mk ((1 : G)⁻¹ • x.as) = x
        simp))
      (fun _ => Subsingleton.elim _ _)
  exact ⟨{ functor := F, inverse := E, unitIso := unitIso, counitIso := counitIso }⟩

private lemma part_torsor (G : Type u) (X : Type u) [Group G] [MulAction G X]
    (P : Type u) [MulAction G P] (hPne : Nonempty P) (htors : ∀ p q : P, ∃! g : G, g • p = q) :
    (∃ e : (X × P) ≃ (AssocBundle G X P × P),
      (∀ (x : X) (p : P), e (x, p) = (Quotient.mk (assocSetoid G X P) (x, p), p)) ∧
      (∀ (g : G) (x : X) (p : P), e (g • x, g • p) = ((e (x, p)).1, g • (e (x, p)).2))) ∧
    Nonempty (AssocBundle G X P ≃ X) := by
  let S := assocSetoid G X P
  let invF : AssocBundle G X P × P → X × P := fun z =>
    (Quotient.liftOn z.1
      (fun a : X × P => (htors a.2 z.2).choose • a.1)
      (fun a b ⟨g, hx, hp⟩ => by
        dsimp only
        have huniq : (htors b.2 z.2).choose * g = (htors a.2 z.2).choose :=
          (htors a.2 z.2).unique
            (by rw [mul_smul, hp, (htors b.2 z.2).choose_spec.1])
            (htors a.2 z.2).choose_spec.1
        rw [← hx, ← mul_smul, huniq]),
     z.2)
  let e : (X × P) ≃ (AssocBundle G X P × P) :=
    { toFun := fun a => (Quotient.mk S a, a.2)
      invFun := invF
      left_inv := fun ⟨x, p⟩ => by
        dsimp only [invF]
        have h1 : (htors p p).choose = 1 :=
          (htors p p).unique (htors p p).choose_spec.1 (one_smul G p)
        ext
        · change (htors p p).choose • x = x
          rw [h1, one_smul]
        · rfl
      right_inv := fun ⟨q, p⟩ => by
        refine Quotient.inductionOn q fun ⟨x, p₀⟩ => ?_
        dsimp only [invF]
        ext
        · apply Quotient.sound
          let g : G := (htors p₀ p).choose
          have hgp : g • p₀ = p := (htors p₀ p).choose_spec.1
          refine ⟨g⁻¹, ?_, ?_⟩
          · change g⁻¹ • (g • x) = x
            exact inv_smul_smul g x
          · change g⁻¹ • p = p₀
            rw [← hgp, inv_smul_smul]
        · rfl }
  have he_eq : ∀ (g : G) (x : X) (p : P), e (g • x, g • p) = ((e (x, p)).1, g • (e (x, p)).2) := by
    intro g x p
    ext
    · apply Quotient.sound
      exact ⟨g⁻¹, inv_smul_smul g x, inv_smul_smul g p⟩
    · rfl
  obtain ⟨p₀⟩ := hPne
  let trivEquiv : AssocBundle G X P ≃ X :=
    { toFun := fun q => (e.symm (q, p₀)).1
      invFun := fun x => Quotient.mk S (x, p₀)
      left_inv := fun q => by
        have := congrArg Prod.fst (e.apply_symm_apply (q, p₀))
        have h2 := congrArg Prod.snd (e.apply_symm_apply (q, p₀))
        have hq : e (e.symm (q, p₀)) = (Quotient.mk S ((e.symm (q, p₀)).1, p₀), p₀) := by
          change (Quotient.mk S (e.symm (q, p₀)), (e.symm (q, p₀)).2) = _
          have hsnd : (e.symm (q, p₀)).2 = p₀ := h2
          have hpair : e.symm (q, p₀) = ((e.symm (q, p₀)).1, p₀) := Prod.ext rfl hsnd
          rw [hsnd, hpair]
        exact (congrArg Prod.fst hq).symm.trans this
      right_inv := fun x => by
        change (e.symm (e (x, p₀))).1 = x
        rw [e.symm_apply_apply] }
  exact ⟨⟨e, fun _ _ => rfl, he_eq⟩, ⟨trivEquiv⟩⟩

private lemma part_univ_torsor (G : Type u) (X : Type u) [Group G] [MulAction G X] :
    Nonempty (AssocBundle G X G ≃ X) :=
  (part_torsor G X G ⟨1⟩ fun p q =>
    ⟨q * p⁻¹, by simp [smul_eq_mul, inv_mul_cancel_right],
      fun g hg => by
        have : g * p = q := hg
        exact eq_mul_inv_of_mul_eq this⟩).2

private lemma part_base_descent (G : Type u) (X : Type u) [Group G] [MulAction G X]
    (B : Type u) (f : X → B) (hf : ∀ g : G, ∀ x : X, f (g • x) = f x) :
    ∃! fbar : Quotient (MulAction.orbitRel G X) → B, ∀ x : X, fbar (Quotient.mk _ x) = f x := by
  let fbar : Quotient (MulAction.orbitRel G X) → B :=
    Quotient.lift f fun a b ⟨g, hg⟩ => by
      have : g • b = a := hg
      rw [← this, hf]
  refine ⟨fbar, fun _ => rfl, fun hbar hh => ?_⟩
  funext q
  exact Quotient.inductionOn q fun x => hh x

end OMA.P_mo_416141

theorem OMA.solution : type_of% @OMA.S_mo_416141.main :=
  fun G X _ _ =>
    ⟨OMA.P_mo_416141.part_twoFiber G X,
     fun P _ hPne htors => OMA.P_mo_416141.part_torsor G X P hPne htors,
     OMA.P_mo_416141.part_univ_torsor G X,
     fun B f hf => OMA.P_mo_416141.part_base_descent G X B f hf⟩
