import OMAStatements.S_mo_142456
import Mathlib

namespace OMA_Helpers
open CategoryTheory MonoidalCategory TensorProduct DirectSum OMA.S_mo_142456
universe w u v

lemma basis_single {ι : Type} [DecidableEq ι] {R : Type*} [Semiring R] {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] {η : ι → Type} (b : ∀ i, Module.Basis (η i) R (M i)) (i : ι) (j : η i) :
    DFinsupp.basis b ⟨i, j⟩ = DFinsupp.single i (b i j) := by
  apply (DFinsupp.basis b).repr.injective
  rw [Module.Basis.repr_self]
  change _ = (sigmaFinsuppLequivDFinsupp R).symm (DFinsupp.mapRange.linearEquiv (fun i => (b i).repr) (DFinsupp.single i (b i j)))
  rw [LinearEquiv.eq_symm_apply]
  simp

section
variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable [MonoidalCategory C]
variable {V E L : Type}

omit [Preadditive C] in
lemma tmap_comp (B : L → C) {O O' O'' : E × Bool → C} (φ : ∀ h, O h ⟶ O' h) (ψ : ∀ h, O' h ⟶ O'' h) :
    ∀ s, tmap B (fun h => φ h ≫ ψ h) s = tmap B φ s ≫ tmap B ψ s
  | [] => by simp [tmap, Tens]
  | h :: s => by
      have : move B (fun h => φ h ≫ ψ h) h = move B φ h ≫ move B ψ h := by
        cases h <;> simp [move, Obj]
      simp only [tmap]
      rw [tmap_comp B φ ψ s, this]
      exact (tensorHom_comp_tensorHom _ _ _ _).symm

omit [Preadditive C] in
lemma tmap_id (B : L → C) (O : E × Bool → C) :
    ∀ s, tmap B (fun h => 𝟙 (O h)) s = 𝟙 (Tens B O s)
  | [] => rfl
  | h :: s => by
      have : move B (fun h => 𝟙 (O h)) h = 𝟙 (Obj B O h) := by
        cases h <;> rfl
      simp only [tmap]
      rw [tmap_id B O s, this]
      exact id_tensorHom_id _ _

omit [Preadditive C] in
open Classical in
lemma tmap_zero (B : L → C) {O O' : E × Bool → C} (φ : ∀ h, O h ⟶ O' h) (h : E × Bool) (a : O h ⟶ O' h) :
    ∀ s : List ((E × Bool) ⊕ L), s.countP (fun x => x = Sum.inl h) = 0 →
      tmap B (Function.update φ h a) s = tmap B φ s
  | [], _ => rfl
  | x :: s, hs => by
      rw [List.countP_cons] at hs
      have h1 : ¬ x = Sum.inl h := by
        intro hx
        simp [hx] at hs
      have : move B (Function.update φ h a) x = move B φ x := by
        cases x with
        | inr l => rfl
        | inl h' =>
          have : h' ≠ h := fun e => h1 (by rw [e])
          exact Function.update_of_ne this _ _
      simp only [tmap]
      rw [tmap_zero B φ h a s (by omega), this]

section
variable [MonoidalPreadditive C] [MonoidalLinear k C]

lemma smul_tens {W X Y Z : C} (c : k) (f : W ⟶ X) (g : Y ⟶ Z) : (c • f) ⊗ₘ g = c • (f ⊗ₘ g) := by
  simp [MonoidalCategory.tensorHom_def]

lemma tens_smul {W X Y Z : C} (c : k) (f : W ⟶ X) (g : Y ⟶ Z) : f ⊗ₘ (c • g) = c • (f ⊗ₘ g) := by
  simp [MonoidalCategory.tensorHom_def]

open Classical in
lemma tmap_one (B : L → C) {O O' : E × Bool → C} (φ : ∀ h, O h ⟶ O' h) (h : E × Bool) :
    ∀ s : List ((E × Bool) ⊕ L), s.countP (fun x => x = Sum.inl h) = 1 →
      ∃ T : (O h ⟶ O' h) →ₗ[k] (Tens B O s ⟶ Tens B O' s), ∀ a, tmap B (Function.update φ h a) s = T a
  | [], hs => by simp at hs
  | x :: s, hs => by
      rw [List.countP_cons] at hs
      by_cases hx : x = Sum.inl h
      · subst hx
        refine ⟨{ toFun := fun a => (show Obj B O (Sum.inl h) ⟶ Obj B O' (Sum.inl h) from a) ⊗ₘ tmap B φ s
                  map_add' := fun a b => MonoidalPreadditive.add_tensor _ _ _
                  map_smul' := fun c a => smul_tens k c _ _ }, fun a => ?_⟩
        have h2 : move B (Function.update φ h a) (Sum.inl h) = a := Function.update_self _ _ _
        simp only [tmap]
        rw [tmap_zero B φ h a s (by simpa using hs), h2]
        rfl
      · obtain ⟨T, hT⟩ := tmap_one B φ h s (by simpa [hx] using hs)
        have : ∀ a, move B (Function.update φ h a) x = move B φ x := by
          intro a
          cases x with
          | inr l => rfl
          | inl h' =>
            have : h' ≠ h := fun e => hx (by rw [e])
            exact Function.update_of_ne this _ _
        refine ⟨{ toFun := fun a => move B φ x ⊗ₘ T a
                  map_add' := fun a b => by
                    rw [map_add]; exact MonoidalPreadditive.tensor_add _ _ _
                  map_smul' := fun c a => by
                    rw [map_smul]; exact tens_smul k c _ _ }, fun a => ?_⟩
        simp only [tmap]
        rw [hT, this]
        rfl

open Classical in
/-- multilinear action on half-edges -/
noncomputable def H [Fintype V] (star : V → List ((E × Bool) ⊕ L)) (hs : Once star) (B : L → C) (O O' : E × Bool → C) :
    MultilinearMap k (fun h => O h ⟶ O' h)
      ((⨂[k] v : V, (𝟙_ C ⟶ Tens B O (star v))) →ₗ[k] (⨂[k] v : V, (𝟙_ C ⟶ Tens B O' (star v)))) :=
  have key : ∀ (φ : ∀ h, O h ⟶ O' h) (h : E × Bool), ∃ T : (O h ⟶ O' h) →ₗ[k] 
      ((⨂[k] v : V, (𝟙_ C ⟶ Tens B O (star v))) →ₗ[k] (⨂[k] v : V, (𝟙_ C ⟶ Tens B O' (star v)))),
      ∀ a, PiTensorProduct.map (fun v => Linear.rightComp k (𝟙_ C) (tmap B (Function.update φ h a) (star v))) = T a := by
    intro φ h
    have h1 := hs h
    obtain ⟨v, hv, hv'⟩ : ∃ v, (star v).countP (fun x => x = Sum.inl h) = 1 ∧
        ∀ v' ≠ v, (star v').countP (fun x => x = Sum.inl h) = 0 := by
      obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [h1]; exact one_ne_zero)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at h1
      refine ⟨v, by omega, fun v' hv' => ?_⟩
      have h2 : ∑ x ∈ Finset.univ.erase v, (star x).countP (fun x => x = Sum.inl h) = 0 := by omega
      exact Finset.sum_eq_zero_iff.1 h2 v' (by simp [hv'])
    obtain ⟨T, hT⟩ := tmap_one k B φ h (star v) hv
    refine ⟨((PiTensorProduct.mapMultilinear k (fun v => (𝟙_ C ⟶ Tens B O (star v))) (fun v => (𝟙_ C ⟶ Tens B O' (star v)))).toLinearMap 
      (fun v => Linear.rightComp k (𝟙_ C) (tmap B φ (star v))) v) ∘ₗ 
      ({ toFun := fun t => Linear.rightComp k (𝟙_ C) t
         map_add' := fun a b => by ext; simp
         map_smul' := fun a b => by ext; simp } : (Tens B O (star v) ⟶ Tens B O' (star v)) →ₗ[k] _) ∘ₗ T, fun a => ?_⟩
    simp only [LinearMap.comp_apply, MultilinearMap.toLinearMap_apply, PiTensorProduct.mapMultilinear_apply]
    congr 1
    funext v'
    by_cases hvv : v' = v
    · subst hvv
      simp [hT]
    · simp [hvv, tmap_zero B φ h a _ (hv' v' hvv)]
  { toFun := fun φ => PiTensorProduct.map (fun v => Linear.rightComp k (𝟙_ C) (tmap B φ (star v)))
    map_update_add' := by
      intro _ φ h a b
      obtain ⟨T, hT⟩ := key φ h
      have := (hT (a + b)).trans ((map_add T a b).trans (by rw [← hT, ← hT]))
      convert this
    map_update_smul' := by
      intro _ φ h c a
      obtain ⟨T, hT⟩ := key φ h
      have := (hT (c • a)).trans ((map_smul T c a).trans (by rw [← hT]))
      convert this }
end

variable [RightRigidCategory C]

lemma act_act (B : L → C) (star : V → List ((E × Bool) ⊕ L)) {X X' X'' Y Y' Y'' : E → C} (f : ∀ e, X' e ⟶ X e)
    (g : ∀ e, Y e ⟶ Y' e) (f' : ∀ e, X'' e ⟶ X' e) (g' : ∀ e, Y' e ⟶ Y'' e) (m : Cut k B star X Y) :
    act k B star f' g' (act k B star f g m) = act k B star (fun e => f' e ≫ f e) (fun e => g e ≫ g' e) m := by
  unfold act
  rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  congr 2
  funext v
  have : slide (fun e => f' e ≫ f e) (fun e => g e ≫ g' e) = fun h => slide f g h ≫ slide f' g' h := by
    funext ⟨e, t⟩
    cases t
    · exact comp_rightAdjointMate
    · rfl
  rw [this, tmap_comp]
  ext x
  simp

lemma act_id (B : L → C) (star : V → List ((E × Bool) ⊕ L)) (X Y : E → C) (m : Cut k B star X Y) :
    act k B star (fun e => 𝟙 (X e)) (fun e => 𝟙 (Y e)) m = m := by
  have : slide (fun e => 𝟙 (X e)) (fun e => 𝟙 (Y e)) = fun h => 𝟙 (ends X Y h) := by
    funext ⟨e, t⟩
    cases t
    · exact rightAdjointMate_id
    · rfl
  unfold act
  rw [this]
  have h2 : (fun v => Linear.rightComp k (𝟙_ C) (tmap B (fun h => 𝟙 (ends X Y h)) (star v))) = fun v => LinearMap.id := by
    funext v
    rw [tmap_id]
    ext x
    simp
  rw [h2, PiTensorProduct.map_id]
  rfl

omit [Preadditive C] in
lemma slide_f [DecidableEq E] {X X' Y Y' : E → C} (f : ∀ e, X' e ⟶ X e) (g : ∀ e, Y e ⟶ Y' e) (e : E) (a : X' e ⟶ X e) :
    slide (Function.update f e a) g =
      Function.update (β := fun h => ends X Y h ⟶ ends X' Y' h) (slide f g) (e, false) (aᘁ) := by
  funext ⟨e', t⟩
  cases t
  · by_cases he : e' = e
    · subst he
      refine Eq.trans ?_ (Function.update_self (β := fun h => ends X Y h ⟶ ends X' Y' h) (e', false) (aᘁ) (slide f g)).symm
      exact congrArg (fun z => rightAdjointMate z) (Function.update_self e' a f)
    · refine Eq.trans ?_ (Function.update_of_ne (β := fun h => ends X Y h ⟶ ends X' Y' h) (a := (e', false))
        (a' := (e, false)) (by simp [he]) (aᘁ) (slide f g)).symm
      exact congrArg (fun z => rightAdjointMate z) (Function.update_of_ne he a f)
  · exact (Function.update_of_ne (β := fun h => ends X Y h ⟶ ends X' Y' h) (a := (e', true))
        (a' := (e, false)) (by simp) (aᘁ) (slide f g)).symm

omit [Preadditive C] in
lemma slide_g [DecidableEq E] {X X' Y Y' : E → C} (f : ∀ e, X' e ⟶ X e) (g : ∀ e, Y e ⟶ Y' e) (e : E) (a : Y e ⟶ Y' e) :
    slide f (Function.update g e a) =
      Function.update (β := fun h => ends X Y h ⟶ ends X' Y' h) (slide f g) (e, true) a := by
  funext ⟨e', t⟩
  cases t
  · exact (Function.update_of_ne (β := fun h => ends X Y h ⟶ ends X' Y' h) (a := (e', false))
        (a' := (e, true)) (by simp) a (slide f g)).symm
  · by_cases he : e' = e
    · subst he
      refine Eq.trans ?_ (Function.update_self (β := fun h => ends X Y h ⟶ ends X' Y' h) (e', true) a (slide f g)).symm
      exact Function.update_self e' a g
    · refine Eq.trans ?_ (Function.update_of_ne (β := fun h => ends X Y h ⟶ ends X' Y' h) (a := (e', true))
        (a' := (e, true)) (by simp [he]) a (slide f g)).symm
      exact Function.update_of_ne he a g

variable [MonoidalPreadditive C] [MonoidalLinear k C]

lemma mate_add {X Y : C} (f g : X ⟶ Y) : (f + g)ᘁ = fᘁ + gᘁ := by
  simp [rightAdjointMate, MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight]

lemma mate_smul {X Y : C} (c : k) (f : X ⟶ Y) : (c • f)ᘁ = c • fᘁ := by
  simp [rightAdjointMate]

/-- f-multilinearity -/
noncomputable def F [Fintype V] (star : V → List ((E × Bool) ⊕ L)) (hs : Once star) (B : L → C) {X X' Y Y' : E → C}
    (g : ∀ e, Y e ⟶ Y' e) :
    MultilinearMap k (fun e => X' e ⟶ X e) (Cut k B star X Y →ₗ[k] Cut k B star X' Y') where
  toFun f := act k B star f g
  map_update_add' := by
    intro _ f e a b
    have h1 := (H k star hs B (ends X Y) (ends X' Y')).map_update_add (slide f g) (e, false) (aᘁ) (bᘁ)
    have h2 := (slide_f f g e (a + b)).trans (congrArg (Function.update (β := fun h => ends X Y h ⟶ ends X' Y' h)
      (slide f g) (e, false)) (mate_add a b))
    exact (congrArg (H k star hs B _ _) h2).trans (h1.trans (congrArg₂ (· + ·)
      (congrArg (H k star hs B _ _) (slide_f f g e a).symm) (congrArg (H k star hs B _ _) (slide_f f g e b).symm)))
  map_update_smul' := by
    intro _ f e c a
    have h1 := (H k star hs B (ends X Y) (ends X' Y')).map_update_smul (slide f g) (e, false) c (aᘁ)
    have h2 := (slide_f f g e (c • a)).trans (congrArg (Function.update (β := fun h => ends X Y h ⟶ ends X' Y' h)
      (slide f g) (e, false)) (mate_smul k c a))
    exact (congrArg (H k star hs B _ _) h2).trans (h1.trans (congrArg (c • ·)
      (congrArg (H k star hs B _ _) (slide_f f g e a).symm)))

/-- g-multilinearity -/
noncomputable def G [Fintype V] (star : V → List ((E × Bool) ⊕ L)) (hs : Once star) (B : L → C) {X X' Y Y' : E → C}
    (f : ∀ e, X' e ⟶ X e) :
    MultilinearMap k (fun e => Y e ⟶ Y' e) (Cut k B star X Y →ₗ[k] Cut k B star X' Y') where
  toFun g := act k B star f g
  map_update_add' := by
    intro _ g e a b
    have h1 := (H k star hs B (ends X Y) (ends X' Y')).map_update_add (slide f g) (e, true) a b
    exact (congrArg (H k star hs B _ _) (slide_g f g e (a + b))).trans (h1.trans (congrArg₂ (· + ·)
      (congrArg (H k star hs B _ _) (slide_g f g e a).symm) (congrArg (H k star hs B _ _) (slide_g f g e b).symm)))
  map_update_smul' := by
    intro _ g e c a
    have h1 := (H k star hs B (ends X Y) (ends X' Y')).map_update_smul (slide f g) (e, true) c a
    exact (congrArg (H k star hs B _ _) (slide_g f g e (c • a))).trans (h1.trans (congrArg (c • ·)
      (congrArg (H k star hs B _ _) (slide_g f g e a).symm)))

variable [Fintype V] [Fintype E] (star : V → List ((E × Bool) ⊕ L)) (hs : Once star) (B : L → C)

section
include hs

lemma sum_f {X X' Y Y' : E → C} {α : E → Type} [∀ e, Fintype (α e)] (f : ∀ e, α e → (X' e ⟶ X e))
    (g : ∀ e, Y e ⟶ Y' e) (m : Cut k B star X Y) [Fintype (∀ e, α e)] :
    act k B star (fun e => ∑ j, f e j) g m = ∑ r : ∀ e, α e, act k B star (fun e => f e (r e)) g m := by
  classical
  have := congrArg (fun T => T m) ((F k star hs B (X := X) (X' := X') g).map_sum f)
  simp only [LinearMap.sum_apply] at this
  refine Eq.trans this ?_
  convert rfl <;> rfl

lemma sum_g {X X' Y Y' : E → C} {α : E → Type} [∀ e, Fintype (α e)] (f : ∀ e, X' e ⟶ X e)
    (g : ∀ e, α e → (Y e ⟶ Y' e)) (m : Cut k B star X Y) [Fintype (∀ e, α e)] :
    act k B star f (fun e => ∑ j, g e j) m = ∑ r : ∀ e, α e, act k B star f (fun e => g e (r e)) m := by
  classical
  have := congrArg (fun T => T m) ((G k star hs B (Y := Y) (Y' := Y') f).map_sum g)
  simp only [LinearMap.sum_apply] at this
  refine Eq.trans this ?_
  convert rfl <;> rfl
end

variable {I : Type} (S : I → C)

/-- the simple summand -/
abbrev Wt (x : E → I) : Type (max w v) := Cut k B star (fun e => S (x e)) (fun e => S (x e))

open Classical in
/-- inclusion of a simple summand -/
noncomputable def inc (x : E → I) : Wt k star B S x →ₗ[k] ⨁ x : E → I, Wt k star B S x :=
  DirectSum.lof k (E → I) (fun x => Wt k star B S x) x

open Classical in
lemma ext_inc {N : Type*} [AddCommMonoid N] [Module k N] (f g : (⨁ x : E → I, Wt k star B S x) →ₗ[k] N)
    (h : ∀ x m, f (inc k star B S x m) = g (inc k star B S x m)) : f = g :=
  DirectSum.linearMap_ext k fun x => LinearMap.ext fun m => h x m

open Classical in
lemma basis_inc {η : (E → I) → Type} (b : ∀ x, Module.Basis (η x) k (Wt k star B S x)) (x : E → I) (j : η x) :
    (DFinsupp.basis b : Module.Basis _ k (⨁ x : E → I, Wt k star B S x)) ⟨x, j⟩ = inc k star B S x (b x j) :=
  basis_single b x j

include hs in
lemma swap (hS : IsSemisimple k S) (x y : E → I) (c : ∀ e, S (x e) ⟶ S (y e)) {X Y : E → C} (q : ∀ e, S (y e) ⟶ Y e)
    (p : ∀ e, X e ⟶ S (x e)) (m : Cut k B star Y X) :
    inc k star B S x (act k B star (fun e => c e ≫ q e) p m) = inc k star B S y (act k B star q (fun e => p e ≫ c e) m) := by
  by_cases hxy : x = y
  · subst hxy
    choose t ht using fun e => hS.2.1 (x e) (c e)
    have h1 : (fun e => c e ≫ q e) = fun e => t e • q e := by
      funext e; rw [ht e]; simp
    have h2 : (fun e => p e ≫ c e) = fun e => t e • p e := by
      funext e; rw [ht e]; simp
    rw [h1, h2]
    have h3 := congrArg (fun T => T m) ((F k star hs B (X := Y) p).map_smul_univ t q)
    have h4 := congrArg (fun T => T m) ((G k star hs B (Y := X) q).map_smul_univ t p)
    exact congrArg _ (h3.trans h4.symm)
  · obtain ⟨e, he⟩ := Function.ne_iff.1 hxy
    have h0 := hS.1 _ _ he (c e)
    have h3 := congrArg (fun T => T m) ((F k star hs B (X := Y) p).map_coord_zero (m := fun e => c e ≫ q e) e (by simp [h0]))
    have h4 := congrArg (fun T => T m) ((G k star hs B (Y := X) q).map_coord_zero (m := fun e => p e ≫ c e) e (by simp [h0]))
    exact (congrArg (inc k star B S x) h3).trans ((map_zero _).trans ((map_zero _).symm.trans (congrArg (inc k star B S y) h4.symm)))

end
end OMA_Helpers

open CategoryTheory MonoidalCategory TensorProduct DirectSum OMA.S_mo_142456 OMA_Helpers in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_142456.main := by
  classical
  intro k _ C _ _ _ _ _ _ _ I S hS V E L _ _ star hs B J b
  choose n idx i p hip using hS.2.2
  let Φ₀ : ∀ X : E → C, Cut k B star X X →ₗ[k] ⨁ x : E → I, Wt k star B S x := fun X =>
    ∑ a : ∀ e, Fin (n (X e)), inc k star B S (fun e => idx (X e) (a e)) ∘ₗ
      act k B star (fun e => i (X e) (a e)) (fun e => p (X e) (a e))
  have hΦ₀ : ∀ X m, Φ₀ X m = ∑ a : ∀ e, Fin (n (X e)), inc k star B S (fun e => idx (X e) (a e))
      (act k B star (fun e => i (X e) (a e)) (fun e => p (X e) (a e)) m) := by
    intro X m
    simp only [Φ₀, LinearMap.sum_apply, LinearMap.comp_apply]
  let Φ₁ : (⨁ X : E → C, Cut k B star X X) →ₗ[k] ⨁ x : E → I, Wt k star B S x :=
    DirectSum.toModule k _ _ Φ₀
  have hΦ₁ : ∀ X m, Φ₁ (graph k B star X m) = Φ₀ X m := by
    intro X m
    unfold graph
    convert DirectSum.toModule_lof k (φ := Φ₀) X m
  have hrel : relations k B star ≤ LinearMap.ker Φ₁ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨X, Y, f, m, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hΦ₁, hΦ₁, hΦ₀, hΦ₀, sub_eq_zero]
    simp only [act_act, Category.id_comp, Category.comp_id]
    have h1 : ∀ a : ∀ e, Fin (n (X e)), (fun e => i (X e) (a e) ≫ f e) =
        fun e => ∑ b, (i (X e) (a e) ≫ f e ≫ p (Y e) b) ≫ i (Y e) b := by
      intro a
      funext e
      simp only [Category.assoc]
      rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, hip, Category.comp_id]
    have h2 : ∀ b : ∀ e, Fin (n (Y e)), (fun e => f e ≫ p (Y e) (b e)) =
        fun e => ∑ a, p (X e) a ≫ (i (X e) a ≫ f e ≫ p (Y e) (b e)) := by
      intro b
      funext e
      simp only [← Category.assoc]
      rw [← Preadditive.sum_comp, ← Preadditive.sum_comp, hip, Category.id_comp]
    simp only [h1, h2]
    simp only [sum_f k star hs, sum_g k star hs, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    exact swap k star hs B S hS _ _ (fun e => i (X e) (a e) ≫ f e ≫ p (Y e) (b e)) _ _ m
  let Φ : Skein k B star →ₗ[k] ⨁ x : E → I, Wt k star B S x := (relations k B star).liftQ Φ₁ hrel
  have hΦ : ∀ z, Φ ((relations k B star).mkQ z) = Φ₁ z := fun z => Submodule.liftQ_apply _ _ _
  let Ψ : (⨁ x : E → I, Wt k star B S x) →ₗ[k] Skein k B star :=
    DirectSum.toModule k _ _ fun x => (relations k B star).mkQ ∘ₗ graph k B star (fun e => S (x e))
  have hΨ : ∀ x m, Ψ (inc k star B S x m) = (relations k B star).mkQ (graph k B star (fun e => S (x e)) m) := by
    intro x m
    unfold inc
    convert DirectSum.toModule_lof k (φ := fun x : E → I => (relations k B star).mkQ ∘ₗ graph k B star (fun e => S (x e))) x m <;> rfl
  have hrel' : ∀ (X Y : E → C) (f : ∀ e, X e ⟶ Y e) (m : Cut k B star Y X),
      (relations k B star).mkQ (graph k B star X (act k B star f (fun e => 𝟙 (X e)) m)) =
      (relations k B star).mkQ (graph k B star Y (act k B star (fun e => 𝟙 (Y e)) f m)) := by
    intro X Y f m
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨X, Y, f, m, rfl⟩)
  have hid : ∀ X : E → C, (fun e => 𝟙 (X e)) = fun e => ∑ a, p (X e) a ≫ i (X e) a := by
    intro X
    funext e
    rw [hip]
  have h12 : Φ ∘ₗ Ψ = LinearMap.id := by
    refine ext_inc k star B S _ _ fun x m => ?_
    rw [LinearMap.comp_apply, LinearMap.id_apply, hΨ, hΦ, hΦ₁, hΦ₀]
    conv_rhs => rw [← act_id k B star _ _ m]
    have := sum_f k star hs B (fun e a => p (S (x e)) a ≫ i (S (x e)) a) (fun e => 𝟙 (S (x e))) m
    rw [← hid (fun e => S (x e))] at this
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [swap k star hs B S hS]
    simp only [Category.id_comp]
  have h21 : Ψ ∘ₗ Φ = LinearMap.id := by
    letI : DecidableEq (E → C) := fun a b => Classical.propDecidable (a = b)
    refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext k fun X => LinearMap.ext fun m => ?_)
    have h1 : Ψ (Φ ((relations k B star).mkQ (graph k B star X m))) = (relations k B star).mkQ (graph k B star X m) := by
      rw [hΦ, hΦ₁, hΦ₀, map_sum]
      conv_rhs => rw [← act_id k B star _ _ m]
      have := sum_f k star hs B (fun e a => p (X e) a ≫ i (X e) a) (fun e => 𝟙 (X e)) m
      rw [← hid X] at this
      rw [this, map_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hΨ]
      have h3 := hrel' X _ (fun e => p (X e) (a e)) (act k B star (fun e => i (X e) (a e)) (fun e => 𝟙 (X e)) m)
      simp only [act_act, Category.id_comp, Category.comp_id] at h3
      exact h3.symm
    exact h1
  refine ⟨(DFinsupp.basis fun x => _root_.Basis.piTensorProduct (b x) :
    Module.Basis (Σ x : E → I, ∀ v, J x v) k (⨁ x : E → I, Wt k star B S x)).map
      (LinearEquiv.ofLinear Ψ Φ h21 h12), fun x j => ?_⟩
  rw [Module.Basis.map_apply, basis_inc, _root_.Basis.piTensorProduct_apply]
  exact hΨ _ _
