import Mathlib.Algebra.Category.HopfAlgCat.Basic
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.TensorAlgebra.Basic

/-!
# Integral Milnor-Moore theorem

Over a field `K`, the Milnor-Moore theorem states that the universal enveloping Hopf algebra
functor (ordinary in characteristic zero, restricted in positive characteristic) is a fully
faithful left adjoint to the primitive-elements functor. By a theorem of Fresse, equipping a
Lie algebra over `K` with divided powers (an algebra structure over the divided-power Lie
monad `Γ(Lie_K)(M) = ⨁_{n ≥ 1} (Lie_K(n) ⊗_K M^{⊗ n})^{S_n}`) recovers Lie algebras in
characteristic zero and restricted Lie algebras in positive characteristic.

Since divided-power Lie algebras make sense over any commutative ring `R`, Hadrian Heine
asked whether there is an embedding (fully faithful functor) from divided-power Lie algebras
over `R` into Hopf algebras over `R` left adjoint to taking primitive elements with their
canonical divided-power Lie algebra structure, especially for `R = ℤ`.

Reference: https://mathoverflow.net/questions/363288
-/

namespace OMA.S_mo_363288

universe u

/-- The `R`-submodule of primitive elements `{x ∈ H | Δ(x) = x ⊗ₜ 1 + 1 ⊗ₜ x}` of an
`R`-bialgebra `H`. -/
noncomputable def primitiveSubmodule (R : Type u) [CommRing R] (H : Type u) [Ring H]
    [Bialgebra R H] : Submodule R H :=
  LinearMap.ker
    (Coalgebra.comul - (TensorProduct.mk R H H).flip 1 - TensorProduct.mk R H H 1)

/-- Induced `R`-algebra homomorphism `T_R(M) →ₐ[R] T_R(N)` of `f : M →ₗ[R] N`. -/
noncomputable def tensorAlgebraMap (R : Type u) [CommRing R] {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    TensorAlgebra R M →ₐ[R] TensorAlgebra R N :=
  TensorAlgebra.lift R ((TensorAlgebra.ι R).comp f)

/-- Multilinear embedding of `Ass_R(n) = R[S_n]` into `T_R(R^n)` sending a permutation `σ`
to the multilinear monomial `e_{σ(0)} * ... * e_{σ(n - 1)}`. -/
noncomputable def permToTensor (R : Type u) [CommRing R] (n : ℕ) :
    (Equiv.Perm (Fin n) →₀ R) →ₗ[R] TensorAlgebra R (Fin n → R) :=
  Finsupp.linearCombination R (fun σ : Equiv.Perm (Fin n) =>
    (List.ofFn (fun i : Fin n =>
      TensorAlgebra.ι R (Pi.single (σ i) (1 : R)))).prod)

/-- The free Lie `R`-algebra on `n` generators inside `T_R(R^n)`, i.e. the smallest
`R`-submodule containing the generators `e_0, ..., e_{n - 1}` and closed under the
commutator bracket `[u, v] = u * v - v * u`. -/
noncomputable def freeLieSubmodule (R : Type u) [CommRing R] (n : ℕ) :
    Submodule R (TensorAlgebra R (Fin n → R)) :=
  sInf {S : Submodule R (TensorAlgebra R (Fin n → R)) |
    (∀ i : Fin n, TensorAlgebra.ι R (Pi.single i (1 : R)) ∈ S) ∧
    ∀ u ∈ S, ∀ v ∈ S, u * v - v * u ∈ S}

/-- Arity-`n` component `Lie_R(n)` of the Lie operad inside `Ass_R(n) = R[S_n]`, realized as
the multilinear part of the free Lie `R`-algebra on `n` generators. -/
noncomputable def lieOperad (R : Type u) [CommRing R] (n : ℕ) :
    Submodule R (Equiv.Perm (Fin n) →₀ R) :=
  Submodule.comap (permToTensor R n) (freeLieSubmodule R n)

/-- Diagonal `S_n`-action on `Ass_R(n) ⊗_R M^{⊗ n}`. -/
noncomputable def diagPermAction (R : Type u) [CommRing R] (M : Type u)
    [AddCommGroup M] [Module R M] (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    TensorProduct R (Equiv.Perm (Fin n) →₀ R) (PiTensorProduct R (fun _ : Fin n => M)) →ₗ[R]
    TensorProduct R (Equiv.Perm (Fin n) →₀ R) (PiTensorProduct R (fun _ : Fin n => M)) :=
  TensorProduct.map (Finsupp.lmapDomain R R (τ * ·))
    (PiTensorProduct.reindex R (fun _ : Fin n => M) τ).toLinearMap

/-- Fresse's arity-`n` divided-power Lie module `(Lie_R(n) ⊗_R M^{⊗ n})^{S_n}`. -/
noncomputable def gammaLieArity (R : Type u) [CommRing R] (M : Type u)
    [AddCommGroup M] [Module R M] (n : ℕ) :
    Submodule R (TensorProduct R (lieOperad R n)
      (PiTensorProduct R (fun _ : Fin n => M))) :=
  ⨅ τ : Equiv.Perm (Fin n), LinearMap.eqLocus
    ((diagPermAction R M n τ).comp
      (TensorProduct.map (lieOperad R n).subtype LinearMap.id))
    (TensorProduct.map (lieOperad R n).subtype LinearMap.id)

/-- Canonical embedding `M^{⊗ n} →ₗ[R] T_R(M)` onto the homogeneous degree-`n` summand. -/
noncomputable def tensorPowerToAlgebra (R : Type u) [CommRing R] (M : Type u)
    [AddCommGroup M] [Module R M] (n : ℕ) :
    PiTensorProduct R (fun _ : Fin n => M) →ₗ[R] TensorAlgebra R M :=
  PiTensorProduct.lift (MultilinearMap.compLinearMap
    (MultilinearMap.mkPiAlgebraFin R n (TensorAlgebra R M))
    (fun _ => TensorAlgebra.ι R))

/-- Canonical Fresse map `(Lie_R(n) ⊗_R M^{⊗ n})^{S_n} → (Ass_R(n) ⊗_R M^{⊗ n})^{S_n} ≃
M^{⊗ n} ↪ T_R(M)` induced by the operad inclusion `Lie_R ↪ Ass_R`. -/
noncomputable def gammaLieArityToTensor (R : Type u) [CommRing R] (M : Type u)
    [AddCommGroup M] [Module R M] (n : ℕ) :
    gammaLieArity R M n →ₗ[R] TensorAlgebra R M :=
  (tensorPowerToAlgebra R M n).comp
    ((TensorProduct.lid R (PiTensorProduct R (fun _ : Fin n => M))).toLinearMap.comp
      ((TensorProduct.map
        ((Finsupp.lapply (1 : Equiv.Perm (Fin n))).comp (lieOperad R n).subtype)
        LinearMap.id).comp (gammaLieArity R M n).subtype))

/-- Fresse's divided-power Lie functor `Γ(Lie_R)(M) = ⨁_{n ≥ 1} (Lie_R(n) ⊗_R M^{⊗ n})^{S_n}`,
identified with its canonical direct-sum image in `T_R(M)` under `Γ(Lie_R) ↪ Γ(Ass_R)`. -/
noncomputable def gammaLie (R : Type u) [CommRing R] (M : Type u)
    [AddCommGroup M] [Module R M] : Submodule R (TensorAlgebra R M) :=
  ⨆ n : ℕ, LinearMap.range (gammaLieArityToTensor R M (n + 1))

/-- Action of `Γ(Lie_R)` on `R`-linear maps `f : M →ₗ[R] N`. -/
noncomputable def gammaLieMap (R : Type u) [CommRing R] {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    gammaLie R M →ₗ[R] gammaLie R N :=
  { toFun := fun w => ⟨tensorAlgebraMap R f w.1,
      (iSup_le (fun n => LinearMap.range_le_iff_comap.mpr (eq_top_iff.mpr
        (fun (z : gammaLieArity R M (n + 1)) _ =>
          let m := n + 1
          let pf := PiTensorProduct.map (fun _ : Fin m => f)
          let tf := TensorProduct.map (LinearMap.id (R := R) (M := lieOperad R m)) pf
          let tfa := TensorProduct.map
            (LinearMap.id (R := R) (M := Equiv.Perm (Fin m) →₀ R)) pf
          let incM := TensorProduct.map (lieOperad R m).subtype
            (LinearMap.id (R := R) (M := PiTensorProduct R (fun _ : Fin m => M)))
          let incN := TensorProduct.map (lieOperad R m).subtype
            (LinearMap.id (R := R) (M := PiTensorProduct R (fun _ : Fin m => N)))
          let hz_inv : tf z.1 ∈ gammaLieArity R N m :=
            (Submodule.mem_iInf _).mpr (fun τ =>
              let hpf : (PiTensorProduct.reindex R (fun _ : Fin m => N) τ).toLinearMap.comp
                  pf = pf.comp
                  (PiTensorProduct.reindex R (fun _ : Fin m => M) τ).toLinearMap :=
                PiTensorProduct.ext (MultilinearMap.ext (fun x =>
                  (congrArg (PiTensorProduct.reindex R (fun _ : Fin m => N) τ)
                    (PiTensorProduct.map_tprod (fun _ : Fin m => f) x)).trans
                    ((PiTensorProduct.reindex_tprod τ (fun i => f (x i))).trans
                      (Eq.symm ((congrArg pf (PiTensorProduct.reindex_tprod (R := R) τ x)).trans
                        (PiTensorProduct.map_tprod (fun _ : Fin m => f)
                          (fun i => x (τ.symm i))))))))
              let h1 : ((diagPermAction R N m τ).comp incN).comp tf =
                  tfa.comp ((diagPermAction R M m τ).comp incM) :=
                TensorProduct.ext' (fun p v =>
                  congrArg (fun t => Finsupp.lmapDomain R R (τ * ·) p.1 ⊗ₜ[R] t)
                    (LinearMap.congr_fun hpf v))
              let h2 : incN.comp tf = tfa.comp incM :=
                TensorProduct.ext' (fun _ _ => rfl)
              (LinearMap.congr_fun h1 z.1).trans
                ((congrArg tfa ((Submodule.mem_iInf _).mp z.2 τ)).trans
                  (Eq.symm (LinearMap.congr_fun h2 z.1))))
          let htp : (tensorPowerToAlgebra R N m).comp pf =
              (tensorAlgebraMap R f).toLinearMap.comp (tensorPowerToAlgebra R M m) :=
            PiTensorProduct.ext (MultilinearMap.ext (fun x =>
              let h1 : tensorPowerToAlgebra R N m (pf (PiTensorProduct.tprod R x)) =
                  (List.ofFn (fun i => TensorAlgebra.ι R (f (x i)))).prod :=
                (congrArg (tensorPowerToAlgebra R N m)
                  (PiTensorProduct.map_tprod (fun _ : Fin m => f) x)).trans
                  (PiTensorProduct.lift.tprod (fun i => f (x i)))
              let h2 : tensorAlgebraMap R f
                  (tensorPowerToAlgebra R M m (PiTensorProduct.tprod R x)) =
                  (List.ofFn (fun i => TensorAlgebra.ι R (f (x i)))).prod :=
                (congrArg (tensorAlgebraMap R f) (PiTensorProduct.lift.tprod x)).trans
                  ((map_list_prod (tensorAlgebraMap R f)
                    (List.ofFn (fun i => TensorAlgebra.ι R (x i)))).trans
                    (congrArg List.prod
                      ((List.map_ofFn (f := fun i => TensorAlgebra.ι R (x i))
                        (g := tensorAlgebraMap R f)).trans
                        (congrArg List.ofFn (funext (fun i =>
                          TensorAlgebra.lift_ι_apply ((TensorAlgebra.ι R).comp f) (x i)))))))
              h1.trans (Eq.symm h2)))
          let gL : TensorProduct R (lieOperad R m)
              (PiTensorProduct R (fun _ : Fin m => M)) →ₗ[R] TensorAlgebra R N :=
            ((tensorPowerToAlgebra R N m).comp
              ((TensorProduct.lid R _).toLinearMap.comp
                (TensorProduct.map
                  ((Finsupp.lapply (1 : Equiv.Perm (Fin m))).comp (lieOperad R m).subtype)
                  LinearMap.id))).comp tf
          let gR : TensorProduct R (lieOperad R m)
              (PiTensorProduct R (fun _ : Fin m => M)) →ₗ[R] TensorAlgebra R N :=
            (tensorAlgebraMap R f).toLinearMap.comp
              ((tensorPowerToAlgebra R M m).comp
                ((TensorProduct.lid R _).toLinearMap.comp
                  (TensorProduct.map
                    ((Finsupp.lapply (1 : Equiv.Perm (Fin m))).comp (lieOperad R m).subtype)
                    LinearMap.id)))
          let hz_eq : gammaLieArityToTensor R N m ⟨tf z.1, hz_inv⟩ =
              tensorAlgebraMap R f (gammaLieArityToTensor R M m z) :=
            LinearMap.congr_fun
              (TensorProduct.ext' (fun p v =>
                (map_smul (tensorPowerToAlgebra R N m) (p.1 1) (pf v)).trans
                  ((congrArg (fun t => p.1 1 • t) (LinearMap.congr_fun htp v)).trans
                    ((Eq.symm (map_smul (tensorAlgebraMap R f).toLinearMap (p.1 1)
                      (tensorPowerToAlgebra R M m v))).trans
                      (Eq.symm (congrArg (tensorAlgebraMap R f)
                        (map_smul (tensorPowerToAlgebra R M m) (p.1 1) v)))))) : gL = gR)
              z.1
          le_iSup (fun k => LinearMap.range (gammaLieArityToTensor R N (k + 1))) n
            ⟨⟨tf z.1, hz_inv⟩, hz_eq⟩))) :
        gammaLie R M ≤ Submodule.comap (tensorAlgebraMap R f).toLinearMap (gammaLie R N))
        w.2⟩
    map_add' := fun u v => Subtype.ext (map_add (tensorAlgebraMap R f) u.1 v.1)
    map_smul' := fun r u => Subtype.ext (map_smul (tensorAlgebraMap R f) r u.1) }

/-- Associative flattening `T_R(Γ(Lie_R)(M)) →ₐ[R] T_R(M)`, whose restriction to
`Γ(Lie_R)(Γ(Lie_R)(M))` is the monad multiplication of Fresse's monad `Γ(Lie_R)`. -/
noncomputable def gammaLieFlatten (R : Type u) [CommRing R] (M : Type u)
    [AddCommGroup M] [Module R M] :
    TensorAlgebra R (gammaLie R M) →ₐ[R] TensorAlgebra R M :=
  TensorAlgebra.lift R (gammaLie R M).subtype

/-- A divided-power Lie algebra (`Γ(Lie_R)`-algebra in the sense of Fresse) over a
commutative ring `R`. -/
class DPLieAlgebra (R : Type u) [CommRing R] (L : Type u)
    [AddCommGroup L] [Module R L] where
  eval : gammaLie R L →ₗ[R] L
  eval_unit : ∀ (x : L) (hx : TensorAlgebra.ι R x ∈ gammaLie R L),
    eval ⟨TensorAlgebra.ι R x, hx⟩ = x
  eval_mul : ∀ (w : gammaLie R (gammaLie R L))
    (hflat : gammaLieFlatten R L w.1 ∈ gammaLie R L),
    eval ⟨gammaLieFlatten R L w.1, hflat⟩ = eval (gammaLieMap R eval w)

/-- Bundled category of divided-power Lie algebras over a commutative ring `R`. -/
structure DPLieAlgCat (R : Type u) [CommRing R] where
  carrier : Type u
  [instAddCommGroup : AddCommGroup carrier]
  [instModule : Module R carrier]
  [instDPLieAlgebra : DPLieAlgebra R carrier]

instance instAddCommGroupDPLieAlgCat {R : Type u} [CommRing R] (L : DPLieAlgCat.{u} R) :
    AddCommGroup L.carrier :=
  L.instAddCommGroup

instance instModuleDPLieAlgCat {R : Type u} [CommRing R] (L : DPLieAlgCat.{u} R) :
    Module R L.carrier :=
  L.instModule

instance instDPLieAlgebraDPLieAlgCat {R : Type u} [CommRing R] (L : DPLieAlgCat.{u} R) :
    DPLieAlgebra R L.carrier :=
  L.instDPLieAlgebra

/-- Morphisms of divided-power Lie algebras over `R`. -/
structure DPLieHom {R : Type u} [CommRing R] (L₁ L₂ : DPLieAlgCat.{u} R) where
  toLinearMap : L₁.carrier →ₗ[R] L₂.carrier
  map_eval : ∀ w : gammaLie R L₁.carrier,
    toLinearMap (DPLieAlgebra.eval w) = DPLieAlgebra.eval (gammaLieMap R toLinearMap w)

/-- Identity morphism in `DPLieAlgCat R`. -/
def DPLieHom.id {R : Type u} [CommRing R] (L : DPLieAlgCat.{u} R) : DPLieHom L L where
  toLinearMap := LinearMap.id
  map_eval w :=
    Eq.symm (congrArg DPLieAlgebra.eval (Subtype.ext
      (show tensorAlgebraMap R LinearMap.id w.1 = AlgHom.id R _ w.1 from
        AlgHom.congr_fun
          (TensorAlgebra.hom_ext (LinearMap.ext (fun x => TensorAlgebra.lift_ι_apply _ x)))
          w.1)))

/-- Composition of morphisms in `DPLieAlgCat R`. -/
def DPLieHom.comp {R : Type u} [CommRing R] {L₁ L₂ L₃ : DPLieAlgCat.{u} R}
    (g : DPLieHom L₂ L₃) (f : DPLieHom L₁ L₂) : DPLieHom L₁ L₃ where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_eval w :=
    (congrArg g.toLinearMap (f.map_eval w)).trans
      ((g.map_eval (gammaLieMap R f.toLinearMap w)).trans
        (Eq.symm (congrArg DPLieAlgebra.eval (Subtype.ext
          (show tensorAlgebraMap R (g.toLinearMap.comp f.toLinearMap) w.1 =
              ((tensorAlgebraMap R g.toLinearMap).comp
                (tensorAlgebraMap R f.toLinearMap)) w.1 from
            AlgHom.congr_fun
              (TensorAlgebra.hom_ext (LinearMap.ext (fun x =>
                (TensorAlgebra.lift_ι_apply _ x).trans
                  (Eq.symm ((congrArg (tensorAlgebraMap R g.toLinearMap)
                    (TensorAlgebra.lift_ι_apply _ x)).trans
                    (TensorAlgebra.lift_ι_apply _ (f.toLinearMap x)))))))
              w.1)))))

instance instCategoryDPLieAlgCat (R : Type u) [CommRing R] :
    CategoryTheory.Category (DPLieAlgCat.{u} R) where
  Hom L₁ L₂ := DPLieHom L₁ L₂
  id L := DPLieHom.id L
  comp f g := DPLieHom.comp g f
  id_comp f := DPLieHom.casesOn f (fun _ _ => rfl)
  comp_id f := DPLieHom.casesOn f (fun _ _ => rfl)
  assoc _ _ _ := rfl

/-- Predicate characterizing the primitive-elements functor `HopfAlgCat R ⥤ DPLieAlgCat R`
endowing `P(H)` with its canonical divided-power Lie algebra structure induced by the
multiplication of `H` and acting on Hopf algebra morphisms by restriction. -/
def IsPrimitivesFunctor (R : Type u) [CommRing R]
    (P : CategoryTheory.Functor (HopfAlgCat.{u, u} R) (DPLieAlgCat.{u} R)) : Prop :=
  ∃ e : ∀ H : HopfAlgCat.{u, u} R,
      (P.obj H).carrier ≃ₗ[R] primitiveSubmodule R H.carrier,
    (∀ (H : HopfAlgCat.{u, u} R) (w : gammaLie R (P.obj H).carrier),
      ((e H) (DPLieAlgebra.eval w)).1 =
        TensorAlgebra.lift R
          ((primitiveSubmodule R H.carrier).subtype.comp (e H).toLinearMap) w.1) ∧
    (∀ (H₁ H₂ : HopfAlgCat.{u, u} R) (f : H₁ ⟶ H₂) (x : (P.obj H₁).carrier),
      ((e H₂) (DPLieHom.toLinearMap (P.map f) x)).1 = f.toBialgHom' ((e H₁) x).1)

/-- Integral Milnor-Moore question (MathOverflow 363288): does the primitive-elements functor
from Hopf algebras over `ℤ` to divided-power Lie algebras over `ℤ` admit a fully faithful
left adjoint (an embedding)? -/
theorem main :
    ∀ P : CategoryTheory.Functor (HopfAlgCat.{0, 0} ℤ) (DPLieAlgCat.{0} ℤ),
      IsPrimitivesFunctor ℤ P →
      ∃ (U : CategoryTheory.Functor (DPLieAlgCat.{0} ℤ) (HopfAlgCat.{0, 0} ℤ))
        (_ : CategoryTheory.Adjunction U P),
        U.Full ∧ U.Faithful := by
  sorry

end OMA.S_mo_363288
