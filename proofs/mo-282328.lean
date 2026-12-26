import OMAStatements.S_mo_282328
import Mathlib.Tactic.Abel

open OMA.S_mo_282328

namespace OMA.S_mo_282328.Proof

private theorem genG_exact {Obj : Type} {SE : Obj → Obj → Obj → Prop}
    {A B C : Obj} (hse : SE A B C) :
    genG SE B = genG SE A + genG SE C := by
  have hmem : FreeAbelianGroup.of B - (FreeAbelianGroup.of A + FreeAbelianGroup.of C) ∈ relG SE :=
    AddSubgroup.subset_closure ⟨A, B, C, hse, rfl⟩
  have hq : (QuotientAddGroup.mk
      (FreeAbelianGroup.of B - (FreeAbelianGroup.of A + FreeAbelianGroup.of C)) : G0 SE) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 hmem
  have hsub : genG SE B - (genG SE A + genG SE C) = 0 := by
    simpa [genG] using hq
  exact sub_eq_zero.1 hsub

private theorem genK_exact {Obj : Type} {P : Obj → Prop} {SE : Obj → Obj → Obj → Prop}
    {A B C : {x : Obj // P x}} (hse : SE A.1 B.1 C.1) :
    genK P SE B = genK P SE A + genK P SE C := by
  have hmem : FreeAbelianGroup.of B - (FreeAbelianGroup.of A + FreeAbelianGroup.of C) ∈ relK P SE :=
    AddSubgroup.subset_closure ⟨A, B, C, hse, rfl⟩
  have hq : (QuotientAddGroup.mk
      (FreeAbelianGroup.of B - (FreeAbelianGroup.of A + FreeAbelianGroup.of C)) : K0 P SE) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 hmem
  have hsub : genK P SE B - (genK P SE A + genK P SE C) = 0 := by
    simpa [genK] using hq
  exact sub_eq_zero.1 hsub

private theorem addMonoidHom_K0_ext {Obj : Type} {P : Obj → Prop} {SE : Obj → Obj → Obj → Prop}
    {G : Type} [AddCommGroup G] {f g : K0 P SE →+ G}
    (h : ∀ Q : {x : Obj // P x}, f (genK P SE Q) = g (genK P SE Q)) : f = g := by
  apply QuotientAddGroup.addMonoidHom_ext
  apply FreeAbelianGroup.lift.symm.injective
  funext Q
  exact h Q

private theorem addMonoidHom_G0_ext {Obj : Type} {SE : Obj → Obj → Obj → Prop}
    {G : Type} [AddCommGroup G] {f g : G0 SE →+ G}
    (h : ∀ M : Obj, f (genG SE M) = g (genG SE M)) : f = g := by
  apply QuotientAddGroup.addMonoidHom_ext
  apply FreeAbelianGroup.lift.symm.injective
  funext M
  exact h M

private def mkCartan {Obj : Type} (P : Obj → Prop) (SE : Obj → Obj → Obj → Prop) :
    K0 P SE →+ G0 SE :=
  QuotientAddGroup.lift (relK P SE) (FreeAbelianGroup.lift (fun Q : {x : Obj // P x} => genG SE Q.1)) <| by
    intro x hx
    exact ((AddSubgroup.closure_le _).2 (by
      rintro _ ⟨A, B, C, hse, rfl⟩
      show (FreeAbelianGroup.lift (fun Q : {x : Obj // P x} => genG SE Q.1))
        (FreeAbelianGroup.of B - (FreeAbelianGroup.of A + FreeAbelianGroup.of C)) = 0
      simp [genG_exact hse])) hx

private theorem mkCartan_gen {Obj : Type} (P : Obj → Prop) (SE : Obj → Obj → Obj → Prop)
    (Q : {x : Obj // P x}) : mkCartan P SE (genK P SE Q) = genG SE Q.1 := by
  simp [mkCartan, genK]

private theorem cartan_altSum {Obj : Type} {P : Obj → Prop} {SE : Obj → Obj → Obj → Prop}
    {M : Obj} {L : List {x : Obj // P x}} (hres : HasRes P SE M L) :
    mkCartan P SE (altSum P SE L) = genG SE M := by
  induction hres with
  | base hM =>
    simp [altSum, mkCartan_gen]
  | step hQ hse _ ih =>
    simp only [altSum, map_sub, mkCartan_gen, ih]
    rw [genG_exact hse]
    abel

private theorem horseshoe_right_P {Obj : Type} (E : ResolvingExact Obj)
    {K W Q : Obj} {L : List {x : Obj // E.P x}}
    (hse : E.SE K W Q) (hQ : E.P Q) (hres : HasRes E.P E.SE K L) :
    ∃ L_W, HasRes E.P E.SE W L_W ∧ L_W.length = L.length ∧
      altSum E.P E.SE L_W = altSum E.P E.SE L + genK E.P E.SE ⟨Q, hQ⟩ := by
  cases hres with
  | base hK =>
    have hW : E.P W := E.ext_closed hse hK hQ
    refine ⟨[⟨W, hW⟩], HasRes.base hW, rfl, ?_⟩
    simp only [altSum, sub_zero]
    exact genK_exact (A := ⟨K, hK⟩) (B := ⟨W, hW⟩) (C := ⟨Q, hQ⟩) hse
  | @step K' R _ L' hR hseK hK' =>
    rcases E.ext_lift hR hQ hseK hse with ⟨Eobj, hREQ, hK'EW⟩
    have hE : E.P Eobj := E.ext_closed hREQ hR hQ
    refine ⟨⟨Eobj, hE⟩ :: L', HasRes.step hE hK'EW hK', rfl, ?_⟩
    simp only [altSum]
    have hEQ : genK E.P E.SE ⟨Eobj, hE⟩ = genK E.P E.SE ⟨R, hR⟩ + genK E.P E.SE ⟨Q, hQ⟩ :=
      genK_exact (A := ⟨R, hR⟩) (B := ⟨Eobj, hE⟩) (C := ⟨Q, hQ⟩) hREQ
    rw [hEQ]
    abel

private theorem resolution_indep_aux {Obj : Type} (E : ResolvingExact Obj) :
    ∀ (n : Nat) (M : Obj) (L₁ L₂ : List {x : Obj // E.P x}),
      L₁.length + L₂.length ≤ n →
      HasRes E.P E.SE M L₁ → HasRes E.P E.SE M L₂ →
      altSum E.P E.SE L₁ = altSum E.P E.SE L₂ := by
  intro n
  induction n with
  | zero =>
    intro M L₁ L₂ hlen h1 _
    cases h1 <;> simp at hlen
  | succ n ih =>
    intro M L₁ L₂ hlen h1 h2
    cases h1 with
    | base hM =>
      cases h2 with
      | base hM' =>
        simp [altSum]
      | @step K₂ Q₂ _ L₂' hQ₂ hse₂ hK₂ =>
        have hPK₂ : E.P K₂ := E.ker_closed hse₂ hQ₂ hM
        have hlen' : ([⟨K₂, hPK₂⟩] : List {x : Obj // E.P x}).length + L₂'.length ≤ n := by
          simp at hlen ⊢
          omega
        have heqK := ih K₂ [⟨K₂, hPK₂⟩] L₂' hlen' (HasRes.base hPK₂) hK₂
        simp only [altSum, sub_zero] at heqK ⊢
        rw [← heqK]
        have hQ₂eq : genK E.P E.SE ⟨Q₂, hQ₂⟩ =
            genK E.P E.SE ⟨K₂, hPK₂⟩ + genK E.P E.SE ⟨M, hM⟩ :=
          genK_exact (A := ⟨K₂, hPK₂⟩) (B := ⟨Q₂, hQ₂⟩) (C := ⟨M, hM⟩) hse₂
        rw [hQ₂eq]
        abel
    | @step K₁ Q₁ _ L₁' hQ₁ hse₁ hK₁ =>
      cases h2 with
      | base hM =>
        have hPK₁ : E.P K₁ := E.ker_closed hse₁ hQ₁ hM
        have hlen' : L₁'.length + ([⟨K₁, hPK₁⟩] : List {x : Obj // E.P x}).length ≤ n := by
          simp at hlen ⊢
          omega
        have heqK := ih K₁ L₁' [⟨K₁, hPK₁⟩] hlen' hK₁ (HasRes.base hPK₁)
        simp only [altSum, sub_zero] at heqK ⊢
        rw [heqK]
        have hQ₁eq : genK E.P E.SE ⟨Q₁, hQ₁⟩ =
            genK E.P E.SE ⟨K₁, hPK₁⟩ + genK E.P E.SE ⟨M, hM⟩ :=
          genK_exact (A := ⟨K₁, hPK₁⟩) (B := ⟨Q₁, hQ₁⟩) (C := ⟨M, hM⟩) hse₁
        rw [hQ₁eq]
        abel
      | @step K₂ Q₂ _ L₂' hQ₂ hse₂ hK₂ =>
        rcases E.pullback hse₁ hse₂ with ⟨W, hK₁WQ₂, hK₂WQ₁⟩
        rcases horseshoe_right_P E hK₁WQ₂ hQ₂ hK₁ with ⟨LW₁, hLW₁, hlen₁, hsum₁⟩
        rcases horseshoe_right_P E hK₂WQ₁ hQ₁ hK₂ with ⟨LW₂, hLW₂, hlen₂, hsum₂⟩
        have hlen' : LW₁.length + LW₂.length ≤ n := by
          rw [hlen₁, hlen₂]
          simp at hlen
          omega
        have hW := ih W LW₁ LW₂ hlen' hLW₁ hLW₂
        rw [hsum₁, hsum₂] at hW
        simp only [altSum]
        have hsub : genK E.P E.SE ⟨Q₁, hQ₁⟩ - altSum E.P E.SE L₁' =
            genK E.P E.SE ⟨Q₂, hQ₂⟩ - altSum E.P E.SE L₂' := by
          have h1 := congrArg (fun u => u - altSum E.P E.SE L₁' - altSum E.P E.SE L₂') hW
          have hL : altSum E.P E.SE L₁' + genK E.P E.SE ⟨Q₂, hQ₂⟩ -
              altSum E.P E.SE L₁' - altSum E.P E.SE L₂' =
              genK E.P E.SE ⟨Q₂, hQ₂⟩ - altSum E.P E.SE L₂' := by abel
          have hR : altSum E.P E.SE L₂' + genK E.P E.SE ⟨Q₁, hQ₁⟩ -
              altSum E.P E.SE L₁' - altSum E.P E.SE L₂' =
              genK E.P E.SE ⟨Q₁, hQ₁⟩ - altSum E.P E.SE L₁' := by abel
          rw [hL, hR] at h1
          exact h1.symm
        exact hsub

private theorem resolution_indep {Obj : Type} (E : ResolvingExact Obj)
    {M : Obj} {L₁ L₂ : List {x : Obj // E.P x}}
    (h1 : HasRes E.P E.SE M L₁) (h2 : HasRes E.P E.SE M L₂) :
    altSum E.P E.SE L₁ = altSum E.P E.SE L₂ :=
  resolution_indep_aux E (L₁.length + L₂.length) M L₁ L₂ (le_refl _) h1 h2

private theorem horseshoe {Obj : Type} (E : ResolvingExact Obj)
    {A B C : Obj} {L_A L_C : List {x : Obj // E.P x}}
    (hse : E.SE A B C) (hA : HasRes E.P E.SE A L_A) (hC : HasRes E.P E.SE C L_C) :
    ∃ L_B, HasRes E.P E.SE B L_B ∧
      altSum E.P E.SE L_B = altSum E.P E.SE L_A + altSum E.P E.SE L_C := by
  induction hC generalizing A B L_A with
  | @base C' hC' =>
    rcases horseshoe_right_P E hse hC' hA with ⟨L_B, hB, _, hsum⟩
    refine ⟨L_B, hB, ?_⟩
    simpa [altSum] using hsum
  | @step K Q C' L_C' hQ hseK hK ih =>
    rcases E.pullback hse hseK with ⟨W, hAWQ, hKWB⟩
    rcases horseshoe_right_P E hAWQ hQ hA with ⟨L_W, hW, _, hsumW⟩
    cases hW with
    | base hPW =>
      refine ⟨⟨W, hPW⟩ :: L_C', HasRes.step hPW hKWB hK, ?_⟩
      simp only [altSum, sub_zero] at hsumW ⊢
      rw [hsumW]
      abel
    | @step K_W Eobj _ L_W' hE hseKW hKW =>
      rcases E.epi_comp hseKW hKWB with ⟨K_B, hKWKBK, hKBEB⟩
      rcases ih hKWKBK hKW with ⟨L_KB, hKB, hsumKB⟩
      refine ⟨⟨Eobj, hE⟩ :: L_KB, HasRes.step hE hKBEB hKB, ?_⟩
      simp only [altSum] at hsumW ⊢
      rw [hsumKB]
      have hW' : genK E.P E.SE ⟨Eobj, hE⟩ - altSum E.P E.SE L_W' =
          altSum E.P E.SE L_A + genK E.P E.SE ⟨Q, hQ⟩ := hsumW
      calc
        genK E.P E.SE ⟨Eobj, hE⟩ - (altSum E.P E.SE L_W' + altSum E.P E.SE L_C')
            = (genK E.P E.SE ⟨Eobj, hE⟩ - altSum E.P E.SE L_W') - altSum E.P E.SE L_C' := by abel
        _ = (altSum E.P E.SE L_A + genK E.P E.SE ⟨Q, hQ⟩) - altSum E.P E.SE L_C' := by rw [hW']
        _ = altSum E.P E.SE L_A + (genK E.P E.SE ⟨Q, hQ⟩ - altSum E.P E.SE L_C') := by abel

private noncomputable def mkInv {Obj : Type} (E : ResolvingExact Obj)
    (hreg : ∀ M : Obj, ∃ L, HasRes E.P E.SE M L) :
    G0 E.SE →+ K0 E.P E.SE :=
  let chi : Obj → K0 E.P E.SE := fun M => altSum E.P E.SE (Classical.choose (hreg M))
  QuotientAddGroup.lift (relG E.SE) (FreeAbelianGroup.lift chi) <| by
    intro x hx
    exact ((AddSubgroup.closure_le _).2 (by
      rintro _ ⟨A, B, C, hse, rfl⟩
      show (FreeAbelianGroup.lift chi)
        (FreeAbelianGroup.of B - (FreeAbelianGroup.of A + FreeAbelianGroup.of C)) = 0
      simp only [map_sub, map_add]
      rw [show (FreeAbelianGroup.lift chi) (FreeAbelianGroup.of B) = chi B by simp,
        show (FreeAbelianGroup.lift chi) (FreeAbelianGroup.of A) = chi A by simp,
        show (FreeAbelianGroup.lift chi) (FreeAbelianGroup.of C) = chi C by simp]
      have hA := Classical.choose_spec (hreg A)
      have hB := Classical.choose_spec (hreg B)
      have hC := Classical.choose_spec (hreg C)
      rcases horseshoe E hse hA hC with ⟨L_B, hLB, hsumLB⟩
      have heqB : chi B = altSum E.P E.SE L_B := resolution_indep E hB hLB
      rw [heqB, hsumLB]
      change altSum E.P E.SE (Classical.choose (hreg A)) +
          altSum E.P E.SE (Classical.choose (hreg C)) -
          (chi A + chi C) = 0
      abel)) hx

private theorem mkInv_gen {Obj : Type} (E : ResolvingExact Obj)
    (hreg : ∀ M : Obj, ∃ L, HasRes E.P E.SE M L) (M : Obj) :
    mkInv E hreg (genG E.SE M) = altSum E.P E.SE (Classical.choose (hreg M)) := by
  simp [mkInv, genG]

end OMA.S_mo_282328.Proof

theorem OMA.solution : type_of% @OMA.S_mo_282328.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro Obj P SE
    refine ⟨Proof.mkCartan P SE, Proof.mkCartan_gen P SE, ?_⟩
    intro f hf
    apply Proof.addMonoidHom_K0_ext
    intro Q
    rw [hf Q, Proof.mkCartan_gen]
  · intro Obj E
    refine ⟨?_, ?_⟩
    · intro M L₁ L₂ h1 h2
      exact Proof.resolution_indep E h1 h2
    · intro A B C L_A L_C hse hA hC
      exact Proof.horseshoe E hse hA hC
  · intro Obj E hreg
    let cartan := Proof.mkCartan E.P E.SE
    let inv := Proof.mkInv E hreg
    have hinv_gen : ∀ M L, HasRes E.P E.SE M L → inv (genG E.SE M) = altSum E.P E.SE L := by
      intro M L hL
      have hM := Classical.choose_spec (hreg M)
      rw [show inv (genG E.SE M) = altSum E.P E.SE (Classical.choose (hreg M)) from
        Proof.mkInv_gen E hreg M]
      exact Proof.resolution_indep E hM hL
    have hleft : ∀ x, inv (cartan x) = x := by
      have hcomp : inv.comp cartan = AddMonoidHom.id (K0 E.P E.SE) := by
        apply Proof.addMonoidHom_K0_ext
        intro Q
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
        rw [Proof.mkCartan_gen, hinv_gen Q.1 [Q] (HasRes.base Q.2)]
        simp [altSum]
      intro x
      exact congrFun (congrArg DFunLike.coe hcomp) x
    have hright : ∀ y, cartan (inv y) = y := by
      have hcomp : cartan.comp inv = AddMonoidHom.id (G0 E.SE) := by
        apply Proof.addMonoidHom_G0_ext
        intro M
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
        rcases hreg M with ⟨L, hL⟩
        rw [hinv_gen M L hL]
        exact Proof.cartan_altSum hL
      intro y
      exact congrFun (congrArg DFunLike.coe hcomp) y
    have hbij : Function.Bijective cartan :=
      ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩
    refine ⟨cartan, inv, Proof.mkCartan_gen E.P E.SE, hinv_gen, hleft, hright, hbij, ?_⟩
    intro Ktop Gtop _ _ α β τ hsq
    have hβeq : ∀ y, β y = τ (α (inv y)) := by
      intro y
      rw [hsq (inv y), hright y]
    refine ⟨hβeq, ?_⟩
    intro hτ
    have hcomp_eq : (β : G0 E.SE → Gtop) ∘ (cartan : K0 E.P E.SE → G0 E.SE) =
        (τ : Ktop → Gtop) ∘ (α : K0 E.P E.SE → Ktop) := by
      funext x
      exact (hsq x).symm
    have hinj_iff : Function.Injective α ↔ Function.Injective β := by
      constructor
      · intro hα y₁ y₂ heq
        have h1 : τ (α (inv y₁)) = τ (α (inv y₂)) := by rw [← hβeq y₁, ← hβeq y₂, heq]
        have h2 : inv y₁ = inv y₂ := hα (hτ.1 h1)
        rw [← hright y₁, ← hright y₂, h2]
      · intro hβ x₁ x₂ heq
        have h1 : β (cartan x₁) = β (cartan x₂) := by rw [← hsq x₁, ← hsq x₂, heq]
        exact hbij.1 (hβ h1)
    have hsurj_iff : Function.Surjective α ↔ Function.Surjective β := by
      constructor
      · intro hα z
        rcases hτ.2 z with ⟨w, rfl⟩
        rcases hα w with ⟨x, rfl⟩
        exact ⟨cartan x, (hsq x).symm⟩
      · intro hβ w
        rcases hβ (τ w) with ⟨y, hy⟩
        refine ⟨inv y, hτ.1 ?_⟩
        rw [← hβeq y, hy]
    exact ⟨hinj_iff, hsurj_iff,
      ⟨fun h => ⟨hinj_iff.1 h.1, hsurj_iff.1 h.2⟩,
       fun h => ⟨hinj_iff.2 h.1, hsurj_iff.2 h.2⟩⟩⟩
