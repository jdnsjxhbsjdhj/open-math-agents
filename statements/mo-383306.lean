import Mathlib

/-!
# Rigidity for formal completions, the part of `K`-theory given by units and line bundles

Let `Z` be a closed subscheme of `X` and `X̂` the completion of `X` along `Z`. The structure sheaf
of `X̂` is the limit of the sheaves `O_X / I^(n+1)`, which are sheaves on the space `Z` and are
successive square zero extensions of `O_Z`. The definitions below state this for sheaves of rings
on any small site `(C, J)`, for example the open subsets or the étale site of `Z`.

The theorem is a global rigidity statement with finite coefficients for the sheaves of units
`O^*`, whose cohomology groups contain `H⁰` (global units) and `H¹` (the Picard groups of `X̂` and
`Z`, that is the formal line bundles on `X̂`).
-/

namespace OMA.S_mo_383306

open CategoryTheory Opposite

universe w u

/-- The structure sheaf `O` of a formal completion: the limit of a tower of sheaves of rings
`R 0 = O_Z`, `R 1`, ... in which `R (n + 1) → R n` has square zero kernel and is surjective on the
members of a basis (the affine open subsets). -/
structure FormalCompletion {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) where
  /-- the sheaf `O_X / I^(n+1)` on `Z` -/
  R : ℕ → Sheaf J CommRingCat.{u}
  p : ∀ n, R (n + 1) ⟶ R n
  square_zero : ∀ n U (x y : (R (n + 1)).obj.obj U),
    (p n).hom.app U x = 0 → (p n).hom.app U y = 0 → x * y = 0
  basis : ∀ U : C, ∃ S ∈ J U, ∀ (V : C) (f : V ⟶ U), S f →
    ∀ n, Function.Surjective ((p n).hom.app (op V))
  /-- the structure sheaf of `X̂` -/
  O : Sheaf J CommRingCat.{u}
  q : ∀ n, O ⟶ R n
  q_p : ∀ n U (x : O.obj.obj U), (p n).hom.app U ((q (n + 1)).hom.app U x) = (q n).hom.app U x
  limit : ∀ U (x : ∀ n, (R n).obj.obj U), (∀ n, (p n).hom.app U (x (n + 1)) = x n) →
    ∃! y : O.obj.obj U, ∀ n, (q n).hom.app U y = x n

/-- The functor `R ↦ Rˣ` to abelian groups, written additively. -/
noncomputable abbrev unitsFunctor : CommRingCat.{u} ⥤ AddCommGrpCat.{u} :=
  forget₂ CommRingCat CommSemiRingCat ⋙ forget₂ CommSemiRingCat CommMonCat ⋙ CommMonCat.units ⋙
    CommGrpCat.toAddCommGrp

instance : CommGrpCat.toAddCommGrp.{u}.IsEquivalence :=
  commGroupAddCommGroupEquivalence.isEquivalence_functor

instance : Limits.PreservesLimits (forget₂ CommSemiRingCat.{u} CommMonCat.{u}) :=
  haveI : Limits.ReflectsLimits (forget CommMonCat.{u}) :=
    Limits.reflectsLimits_of_reflectsIsomorphisms
  haveI : Limits.PreservesLimits
      (forget₂ CommSemiRingCat.{u} CommMonCat.{u} ⋙ forget CommMonCat.{u}) :=
    (inferInstance : Limits.PreservesLimits (forget CommSemiRingCat.{u}))
  Limits.preservesLimits_of_reflects_of_preserves _ (forget CommMonCat.{u})

instance : Limits.PreservesLimits unitsFunctor.{u} :=
  haveI : Limits.PreservesLimits CommGrpCat.toAddCommGrp.{u} := inferInstance
  haveI : Limits.PreservesLimits CommMonCat.units.{u} :=
    CommGrpCat.forget₂CommMonAdj.rightAdjoint_preservesLimits
  haveI : Limits.PreservesLimits (CommMonCat.units.{u} ⋙ CommGrpCat.toAddCommGrp.{u}) :=
    Limits.comp_preservesLimits _ _
  haveI : Limits.PreservesLimits (forget₂ CommSemiRingCat CommMonCat ⋙
      CommMonCat.units.{u} ⋙ CommGrpCat.toAddCommGrp.{u}) := Limits.comp_preservesLimits _ _
  Limits.comp_preservesLimits _ _

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}

instance : J.HasSheafCompose unitsFunctor.{u} := inferInstance

/-- The sheaf of units `R^*` of a sheaf of rings. -/
noncomputable abbrev Gm (R : Sheaf J CommRingCat.{u}) : Sheaf J AddCommGrpCat.{u} :=
  (sheafCompose J unitsFunctor).obj R

/-- The map `O^* → O_Z^*`. -/
noncomputable abbrev restr (X : FormalCompletion J) : Gm X.O ⟶ Gm (X.R 0) :=
  (sheafCompose J unitsFunctor).map (X.q 0)

/-- Let `l ≥ 1` be invertible on `X̂`.

(1) For every sheaf `Q` killed by `l`, such as the constant sheaf `ℤ/l`, and every `n` the map
`Extⁿ(Q, O^*) → Extⁿ(Q, O_Z^*)` is bijective.

(2) For every `n` the map `Hⁿ(O^*) → Hⁿ(O_Z^*)` is surjective on `l`-torsion and injective modulo
`l`. For `n = 1` these are statements on the Picard groups of `X̂` and `Z`. -/
theorem main :
    ∀ {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
      [HasExt.{w} (Sheaf J AddCommGrpCat.{u})] (X : FormalCompletion J) (l : ℕ),
      0 < l → (∀ U, IsUnit (l : X.O.obj.obj U)) →
      (∀ Q : Sheaf J AddCommGrpCat.{u}, l • 𝟙 Q = 0 → ∀ n : ℕ,
        Function.Bijective
          ((Abelian.Ext.mk₀ (restr X)).postcomp Q (add_zero n) :
            Abelian.Ext Q (Gm X.O) n →+ Abelian.Ext Q (Gm (X.R 0)) n)) ∧
      (∀ n : ℕ,
        (∀ z : (Gm (X.R 0)).H n, l • z = 0 →
          ∃ w : (Gm X.O).H n, l • w = 0 ∧ Sheaf.H.map (restr X) n w = z) ∧
        (∀ x : (Gm X.O).H n, (∃ z, Sheaf.H.map (restr X) n x = l • z) → ∃ w, x = l • w)) := by
  sorry

end OMA.S_mo_383306
