import Mathlib

/-!
# Stable Hopf invariants and restriction to the fibre

Source: https://mathoverflow.net/questions/434755

The post asks why the classes lambda_j of H^*(C(S^2;S^{2q})) lie in the image of j^*, where j is the
inclusion C(S^2;S^{2q}) -> E(eta;S^{2q}) followed by the total Hopf invariant
E(eta;S^{2q}) -> Q(\/_k D_k(eta;S^{2q})).

Here `Sp` stands for (the homotopy category of) pointed spaces, `St` for the stable homotopy category,
`L` for the suspension spectrum functor, `R` for the infinite loop space functor. `C` and `E` are the
fibre and the total space, `DC k` and `DE k` the stable summands, `hC` and `hE` the total Hopf
invariants, `d k` the inclusion of filtration quotients, and `H` is one degree of a cohomology theory.
The stable splitting theorem is the hypothesis that the adjoints of `hC` and `hE` are isomorphisms.
-/

namespace OMA.S_mo_434755

open CategoryTheory CategoryTheory.Limits Opposite

/-- The image of `f` in cohomology. -/
def im {St : Type*} [Category St] {F : Type*} [CommRing F] (H : Stᵒᵖ ⥤ ModuleCat F)
    {X Y : St} (f : X ⟶ Y) : Submodule F (H.obj (op X)) :=
  LinearMap.range (H.map f.op).hom

open Classical in
/-- The class on `L C` given by a class `x` on the summand `DC k` and the stable splitting `s`. -/
noncomputable def ext {St : Type*} [Category St] [HasZeroMorphisms St] {F : Type*} [CommRing F]
    (H : Stᵒᵖ ⥤ ModuleCat F) {K : Type*} (D : K → St) [HasCoproduct D] {X : St} (s : X ⟶ ∐ D)
    (k : K) (x : H.obj (op (D k))) : H.obj (op X) :=
  (H.map (s ≫ Limits.Sigma.π D k).op).hom x

theorem main :
    ∀ {Sp : Type*} [Category Sp] {St : Type*} [Category St] [HasZeroMorphisms St]
      (L : Sp ⥤ St) (R : St ⥤ Sp) (adj : L ⊣ R) {F : Type*} [CommRing F]
      (H : Stᵒᵖ ⥤ ModuleCat F)
      {K : Type*} (DC DE : K → St) [HasCoproduct DC] [HasCoproduct DE] (d : ∀ k, DC k ⟶ DE k)
      (C E : Sp) (i : C ⟶ E) (hC : C ⟶ R.obj (∐ DC)) (hE : E ⟶ R.obj (∐ DE)),
      -- the Hopf invariants are natural for the inclusion of the fibre
      hC ≫ R.map (Limits.Sigma.map d) = i ≫ hE →
      -- stable splitting of the fibre and of the total space
      IsIso ((adj.homEquiv _ _).symm hC) → IsIso ((adj.homEquiv _ _).symm hE) →
      -- the Hopf invariant of the total space is onto in cohomology
      im H (L.map hE) = ⊤ ∧
      -- the image of `j^*` is the image of restriction from the total space to the fibre
      im H (L.map (i ≫ hE)) = im H (L.map i) ∧
      -- a class coming from the summand `D_k` is in the image of `j^*` iff it is
      -- the restriction of a class on the corresponding summand of the total space
      ∀ (k : K) (x : H.obj (op (DC k))),
        ext H DC ((adj.homEquiv _ _).symm hC) k x ∈ im H (L.map (i ≫ hE)) ↔ x ∈ im H (d k) := by
  sorry

end OMA.S_mo_434755
