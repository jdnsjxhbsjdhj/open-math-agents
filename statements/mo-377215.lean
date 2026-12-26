import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Field.Defs
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/- Section: Codescent objects in Morita 2-category?

Source: https://mathoverflow.net/questions/377215

Let `Bimod` be the bicategory (weak `2`-category) of associative unital algebras, central
bimodules, and bimodule homomorphisms over a field `k`, with horizontal composition given by the
relative tensor product of bimodules. Let `X` be the codescent shape `2`-category with objects
`X₂, X₁, X₀`, generating `1`-cells `δ₀, δ₁, δ₂ : X₂ → X₁`, `δ₀, δ₁ : X₁ → X₀`, and
`ι : X₀ → X₁`, and generating invertible `2`-cells `σ_{i, j} : δ_i δ_j ≅ δ_{j - 1} δ_i` for
`i < j`, `n₀ : δ₀ ι ≅ 1`, and `n₁ : 1 ≅ δ₁ ι`, equipped with the contravariant weight
`J : Xᵒᵖ → Cat` sending `X₀, X₁, X₂` to the indiscrete groupoids `*`, `{0 ≅ 1}`, `{0 ≅ 1 ≅ 2}`
and the generating `2`-cells to identities. The primary question asks whether `Bimod` has
codescent objects (`J`-weighted colimits for all diagrams out of `X`).
-/

namespace OMA.S_mo_377215

open CategoryTheory Bicategory TensorProduct

universe u

/- Section: The Morita bicategory `Bimod` of `k`-algebras and `k`-central bimodules -/

/-- An object of `Bimod k`: a small associative unital `k`-algebra. -/
structure BimodObj (k : Type u) [Field k] : Type (u + 1) where
  Carrier : Type u
  [instRing : Ring Carrier]
  [instAlgebra : Algebra k Carrier]

section BimodInstances

variable {k : Type u} [Field k]

instance instRingCarrier (A : BimodObj.{u} k) : Ring A.Carrier := A.instRing

instance instAlgebraCarrier (A : BimodObj.{u} k) : Algebra k A.Carrier := A.instAlgebra

/-- A `1`-morphism `A → B` in `Bimod k`: a `k`-central `(A, B)`-bimodule. -/
structure Bimod1 (A B : BimodObj.{u} k) : Type (u + 1) where
  Carrier : Type u
  [instAddCommGroup : AddCommGroup Carrier]
  [instModuleK : Module k Carrier]
  [instModuleLeft : Module A.Carrier Carrier]
  [instModuleRight : Module B.Carrierᵐᵒᵖ Carrier]
  [instTowerLeft : IsScalarTower k A.Carrier Carrier]
  [instTowerRight : IsScalarTower k B.Carrierᵐᵒᵖ Carrier]
  [instSMulComm : SMulCommClass A.Carrier B.Carrierᵐᵒᵖ Carrier]

instance instAddCommGroupBimod1 {A B : BimodObj.{u} k} (M : Bimod1 A B) :
    AddCommGroup M.Carrier := M.instAddCommGroup

instance instModuleKBimod1 {A B : BimodObj.{u} k} (M : Bimod1 A B) :
    Module k M.Carrier := M.instModuleK

instance instModuleLeftBimod1 {A B : BimodObj.{u} k} (M : Bimod1 A B) :
    Module A.Carrier M.Carrier := M.instModuleLeft

instance instModuleRightBimod1 {A B : BimodObj.{u} k} (M : Bimod1 A B) :
    Module B.Carrierᵐᵒᵖ M.Carrier := M.instModuleRight

instance instTowerLeftBimod1 {A B : BimodObj.{u} k} (M : Bimod1 A B) :
    IsScalarTower k A.Carrier M.Carrier := M.instTowerLeft

instance instTowerRightBimod1 {A B : BimodObj.{u} k} (M : Bimod1 A B) :
    IsScalarTower k B.Carrierᵐᵒᵖ M.Carrier := M.instTowerRight

instance instSMulCommBimod1 {A B : BimodObj.{u} k} (M : Bimod1 A B) :
    SMulCommClass A.Carrier B.Carrierᵐᵒᵖ M.Carrier := M.instSMulComm

/-- A `2`-morphism `M ⇒ N` in `Bimod k`: an `(A, B)`-bimodule homomorphism (automatically
`k`-linear by `IsScalarTower k A M`). -/
structure Bimod2 {A B : BimodObj.{u} k} (M N : Bimod1 A B) : Type u where
  toLinearMap : M.Carrier →ₗ[k] N.Carrier
  map_smul_left : ∀ (a : A.Carrier) (m : M.Carrier), toLinearMap (a • m) = a • toLinearMap m
  map_smul_right : ∀ (b : B.Carrierᵐᵒᵖ) (m : M.Carrier),
    toLinearMap (b • m) = b • toLinearMap m

/-- Canonical subtype equivalence for `2`-morphisms in `Bimod k`. -/
def bimod2Sub {A B : BimodObj.{u} k} (M N : Bimod1 A B) :
    Bimod2 M N ≃
      { f : M.Carrier →ₗ[k] N.Carrier //
        (∀ (a : A.Carrier) (m : M.Carrier), f (a • m) = a • f m) ∧
          ∀ (b : B.Carrierᵐᵒᵖ) (m : M.Carrier), f (b • m) = b • f m } where
  toFun f := ⟨f.1, f.2, f.3⟩
  invFun f := ⟨f.1, f.2.1, f.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instCategoryBimod1 (A B : BimodObj.{u} k) : Category.{u} (Bimod1 A B) where
  Hom M N := Bimod2 M N
  id _ := ⟨LinearMap.id, fun _ _ => rfl, fun _ _ => rfl⟩
  comp f g :=
    ⟨g.toLinearMap.comp f.toLinearMap,
      fun a m => Eq.trans (congrArg g.toLinearMap (f.map_smul_left a m))
        (g.map_smul_left a (f.toLinearMap m)),
      fun b m => Eq.trans (congrArg g.toLinearMap (f.map_smul_right b m))
        (g.map_smul_right b (f.toLinearMap m))⟩
  id_comp _ := (bimod2Sub _ _).injective (Subtype.ext (LinearMap.ext fun _ => rfl))
  comp_id _ := (bimod2Sub _ _).injective (Subtype.ext (LinearMap.ext fun _ => rfl))
  assoc _ _ _ := (bimod2Sub _ _).injective (Subtype.ext (LinearMap.ext fun _ => rfl))

/-- The identity `(A, A)`-bimodule `A`. -/
def bimodId (A : BimodObj.{u} k) : Bimod1 A A where
  Carrier := A.Carrier
  instTowerRight :=
    ⟨fun c b m =>
      Eq.trans (congrArg (m * ·) (Algebra.smul_def c b.unop))
        (Eq.trans (Eq.symm (mul_assoc m (algebraMap k A.Carrier c) b.unop))
          (Eq.trans (congrArg (· * b.unop) (Eq.symm (Algebra.commutes c m)))
            (Eq.trans (mul_assoc (algebraMap k A.Carrier c) m b.unop)
              (Eq.symm (Algebra.smul_def c (m * b.unop))))))⟩
  instSMulComm := ⟨fun a b m => Eq.symm (mul_assoc a m b.unop)⟩

/-- Left `A`-action `a • -` on a `k`-central bimodule as a `k`-linear endomorphism. -/
def leftActLM {A B : BimodObj.{u} k} (M : Bimod1 A B) (a : A.Carrier) :
    M.Carrier →ₗ[k] M.Carrier where
  toFun m := a • m
  map_add' := smul_add a
  map_smul' c m :=
    show a • (c • m) = c • (a • m) from
      Eq.trans (congrArg (a • ·) (Eq.symm (algebraMap_smul A.Carrier c m)))
        (Eq.trans (Eq.symm (mul_smul a (algebraMap k A.Carrier c) m))
          (Eq.trans (congrArg (· • m) (Eq.symm (Algebra.commutes c a)))
            (Eq.trans (mul_smul (algebraMap k A.Carrier c) a m)
              (algebraMap_smul A.Carrier c (a • m)))))

/-- Right `B`-action `- • b` on a `k`-central bimodule as a `k`-linear endomorphism. -/
def rightActLM {A B : BimodObj.{u} k} (M : Bimod1 A B) (b : B.Carrierᵐᵒᵖ) :
    M.Carrier →ₗ[k] M.Carrier where
  toFun m := b • m
  map_add' := smul_add b
  map_smul' c m :=
    show b • (c • m) = c • (b • m) from
      Eq.trans (congrArg (b • ·) (Eq.symm (algebraMap_smul B.Carrierᵐᵒᵖ c m)))
        (Eq.trans (Eq.symm (mul_smul b (algebraMap k B.Carrierᵐᵒᵖ c) m))
          (Eq.trans (congrArg (· • m) (MulOpposite.unop_injective (Algebra.commutes c b.unop)))
            (Eq.trans (mul_smul (algebraMap k B.Carrierᵐᵒᵖ c) b m)
              (algebraMap_smul B.Carrierᵐᵒᵖ c (b • m)))))

/-- The `B`-balancing `k`-submodule of `M ⊗_k N`, generated by `(m • b) ⊗ n - m ⊗ (b • n)`. -/
def balSub {A B C : BimodObj.{u} k} (M : Bimod1 A B) (N : Bimod1 B C) :
    Submodule k (M.Carrier ⊗[k] N.Carrier) :=
  Submodule.span k
    {z | ∃ (b : B.Carrier) (m : M.Carrier) (n : N.Carrier),
      z = (MulOpposite.op b • m) ⊗ₜ[k] n - m ⊗ₜ[k] (b • n)}

/-- Underlying `k`-vector space `M ⊗_B N` of the relative tensor product of bimodules. -/
abbrev RelTensor {A B C : BimodObj.{u} k} (M : Bimod1 A B) (N : Bimod1 B C) : Type u :=
  (M.Carrier ⊗[k] N.Carrier) ⧸ balSub M N

/-- Pure relative tensor `m ⊗_B n`. -/
noncomputable def rtmul {A B C : BimodObj.{u} k} (M : Bimod1 A B) (N : Bimod1 B C)
    (m : M.Carrier) (n : N.Carrier) : RelTensor M N :=
  Submodule.Quotient.mk (m ⊗ₜ[k] n)

/-- Universal property of `M ⊗_B N` for `B`-balanced `k`-bilinear maps. -/
noncomputable def relLift {A B C : BimodObj.{u} k} {M : Bimod1 A B} {N : Bimod1 B C}
    {P : Type u} [AddCommGroup P] [Module k P]
    (f : M.Carrier →ₗ[k] N.Carrier →ₗ[k] P)
    (hbal : ∀ (b : B.Carrier) (m : M.Carrier) (n : N.Carrier),
      f (MulOpposite.op b • m) n = f m (b • n)) :
    RelTensor M N →ₗ[k] P :=
  Submodule.liftQ (balSub M N) (TensorProduct.lift f)
    (Submodule.span_le.mpr fun _ ⟨b, m, n, hz⟩ =>
      Eq.subst (motive := fun w => w ∈ LinearMap.ker (TensorProduct.lift f)) (Eq.symm hz)
        (Eq.trans (map_sub (TensorProduct.lift f) _ _) (sub_eq_zero.mpr (hbal b m n))))

/-- Bilinear `rtmul` as a `k`-linear map `M →ₗ[k] N →ₗ[k] M ⊗_B N`. -/
noncomputable def rtmulLM {A B C : BimodObj.{u} k} (M : Bimod1 A B) (N : Bimod1 B C) :
    M.Carrier →ₗ[k] N.Carrier →ₗ[k] RelTensor M N :=
  LinearMap.compr₂ (TensorProduct.mk k M.Carrier N.Carrier) (balSub M N).mkQ

/-- Left `A`-action on `M ⊗_B N`. -/
noncomputable def relLeftAct {A B C : BimodObj.{u} k} (M : Bimod1 A B) (N : Bimod1 B C)
    (a : A.Carrier) : RelTensor M N →ₗ[k] RelTensor M N :=
  relLift ((rtmulLM M N).comp (leftActLM M a)) fun b m n =>
    Eq.trans (congrArg (fun x => rtmul M N x n) (smul_comm a (MulOpposite.op b) m))
      (((Submodule.Quotient.eq (balSub M N)).mpr (Submodule.subset_span ⟨b, (a • m), n, rfl⟩)))

/-- Right `C`-action on `M ⊗_B N`. -/
noncomputable def relRightAct {A B C : BimodObj.{u} k} (M : Bimod1 A B) (N : Bimod1 B C)
    (c : C.Carrierᵐᵒᵖ) : RelTensor M N →ₗ[k] RelTensor M N :=
  relLift (LinearMap.compl₂ (rtmulLM M N) (rightActLM N c)) fun b m n =>
    Eq.trans ((Submodule.Quotient.eq (balSub M N)).mpr
        (Submodule.subset_span ⟨b, m, c • n, rfl⟩))
      (congrArg (rtmul M N m) (smul_comm b c n))

noncomputable instance instModuleLeftRelTensor {A B C : BimodObj.{u} k}
    (M : Bimod1 A B) (N : Bimod1 B C) : Module A.Carrier (RelTensor M N) where
  smul a z := relLeftAct M N a z
  one_smul := DFunLike.congr_fun (Submodule.linearMap_qext (balSub M N)
    (f := relLeftAct M N 1) (g := LinearMap.id)
    (TensorProduct.ext' fun m n => congrArg (fun x => rtmul M N x n) (one_smul A.Carrier m)))
  mul_smul a₁ a₂ := DFunLike.congr_fun (Submodule.linearMap_qext (balSub M N)
    (f := relLeftAct M N (a₁ * a₂)) (g := (relLeftAct M N a₁).comp (relLeftAct M N a₂))
    (TensorProduct.ext' fun m n => congrArg (fun x => rtmul M N x n) (mul_smul a₁ a₂ m)))
  smul_zero a := map_zero (relLeftAct M N a)
  smul_add a := map_add (relLeftAct M N a)
  add_smul a₁ a₂ := DFunLike.congr_fun (Submodule.linearMap_qext (balSub M N)
    (f := relLeftAct M N (a₁ + a₂)) (g := relLeftAct M N a₁ + relLeftAct M N a₂)
    (TensorProduct.ext' fun m n =>
      Eq.trans (congrArg (fun x => rtmul M N x n) (add_smul a₁ a₂ m))
        (Eq.trans (congrArg (balSub M N).mkQ (TensorProduct.add_tmul (a₁ • m) (a₂ • m) n))
          (map_add (balSub M N).mkQ _ _))))
  zero_smul := DFunLike.congr_fun (Submodule.linearMap_qext (balSub M N)
    (f := relLeftAct M N 0) (g := 0)
    (TensorProduct.ext' fun m n =>
      Eq.trans (congrArg (fun x => rtmul M N x n) (zero_smul A.Carrier m))
        (Eq.trans (congrArg (balSub M N).mkQ (TensorProduct.zero_tmul M.Carrier n))
          (map_zero (balSub M N).mkQ))))

noncomputable instance instModuleRightRelTensor {A B C : BimodObj.{u} k}
    (M : Bimod1 A B) (N : Bimod1 B C) : Module C.Carrierᵐᵒᵖ (RelTensor M N) where
  smul c z := relRightAct M N c z
  one_smul := DFunLike.congr_fun (Submodule.linearMap_qext (balSub M N)
    (f := relRightAct M N 1) (g := LinearMap.id)
    (TensorProduct.ext' fun m n => congrArg (rtmul M N m) (one_smul C.Carrierᵐᵒᵖ n)))
  mul_smul c₁ c₂ := DFunLike.congr_fun (Submodule.linearMap_qext (balSub M N)
    (f := relRightAct M N (c₁ * c₂)) (g := (relRightAct M N c₁).comp (relRightAct M N c₂))
    (TensorProduct.ext' fun m n => congrArg (rtmul M N m) (mul_smul c₁ c₂ n)))
  smul_zero c := map_zero (relRightAct M N c)
  smul_add c := map_add (relRightAct M N c)
  add_smul c₁ c₂ := DFunLike.congr_fun (Submodule.linearMap_qext (balSub M N)
    (f := relRightAct M N (c₁ + c₂)) (g := relRightAct M N c₁ + relRightAct M N c₂)
    (TensorProduct.ext' fun m n =>
      Eq.trans (congrArg (rtmul M N m) (add_smul c₁ c₂ n))
        (Eq.trans (congrArg (balSub M N).mkQ (TensorProduct.tmul_add m (c₁ • n) (c₂ • n)))
          (map_add (balSub M N).mkQ _ _))))
  zero_smul := DFunLike.congr_fun (Submodule.linearMap_qext (balSub M N)
    (f := relRightAct M N 0) (g := 0)
    (TensorProduct.ext' fun m n =>
      Eq.trans (congrArg (rtmul M N m) (zero_smul C.Carrierᵐᵒᵖ n))
        (Eq.trans (congrArg (balSub M N).mkQ (TensorProduct.tmul_zero N.Carrier m))
          (map_zero (balSub M N).mkQ))))

instance instTowerLeftRelTensor {A B C : BimodObj.{u} k}
    (M : Bimod1 A B) (N : Bimod1 B C) : IsScalarTower k A.Carrier (RelTensor M N) where
  smul_assoc r a := DFunLike.congr_fun (Submodule.linearMap_qext (balSub M N)
    (f := relLeftAct M N (r • a)) (g := r • relLeftAct M N a)
    (TensorProduct.ext' fun m n =>
      Eq.trans (congrArg (fun x => rtmul M N x n) (smul_assoc r a m))
        (Eq.trans (congrArg (balSub M N).mkQ (TensorProduct.smul_tmul' r (a • m) n))
          (map_smul (balSub M N).mkQ r ((a • m) ⊗ₜ[k] n)))))

instance instTowerRightRelTensor {A B C : BimodObj.{u} k}
    (M : Bimod1 A B) (N : Bimod1 B C) : IsScalarTower k C.Carrierᵐᵒᵖ (RelTensor M N) where
  smul_assoc r c := DFunLike.congr_fun (Submodule.linearMap_qext (balSub M N)
    (f := relRightAct M N (r • c)) (g := r • relRightAct M N c)
    (TensorProduct.ext' fun m n =>
      Eq.trans (congrArg (rtmul M N m) (smul_assoc r c n))
        (Eq.trans (congrArg (balSub M N).mkQ (TensorProduct.tmul_smul r m (c • n)))
          (map_smul (balSub M N).mkQ r (m ⊗ₜ[k] (c • n))))))

instance instSMulCommRelTensor {A B C : BimodObj.{u} k}
    (M : Bimod1 A B) (N : Bimod1 B C) :
    SMulCommClass A.Carrier C.Carrierᵐᵒᵖ (RelTensor M N) where
  smul_comm a c := DFunLike.congr_fun (Submodule.linearMap_qext (balSub M N)
    (f := (relLeftAct M N a).comp (relRightAct M N c))
    (g := (relRightAct M N c).comp (relLeftAct M N a))
    (TensorProduct.ext' fun _ _ => rfl))

/-- Horizontal composition `M ⊗_B N` of `1`-morphisms in `Bimod k`. -/
noncomputable def bimodComp {A B C : BimodObj.{u} k} (M : Bimod1 A B) (N : Bimod1 B C) :
    Bimod1 A C where
  Carrier := RelTensor M N

/-- Tensor product `f ⊗_B g` of two bimodule homomorphisms. -/
noncomputable def bimodTensorHom {A B C : BimodObj.{u} k} {M₁ M₂ : Bimod1 A B}
    {N₁ N₂ : Bimod1 B C} (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂) :
    bimodComp M₁ N₁ ⟶ bimodComp M₂ N₂ :=
  let toLM : RelTensor M₁ N₁ →ₗ[k] RelTensor M₂ N₂ :=
    relLift (LinearMap.compl₂ ((rtmulLM M₂ N₂).comp f.toLinearMap) g.toLinearMap) fun b m n =>
      Eq.trans (congrArg (fun x => rtmul M₂ N₂ x (g.toLinearMap n))
        (f.map_smul_right (MulOpposite.op b) m))
        (Eq.trans ((Submodule.Quotient.eq (balSub M₂ N₂)).mpr
            (Submodule.subset_span ⟨b, f.toLinearMap m, g.toLinearMap n, rfl⟩))
          (congrArg (rtmul M₂ N₂ (f.toLinearMap m)) (Eq.symm (g.map_smul_left b n))))
  { toLinearMap := toLM
    map_smul_left := fun a => DFunLike.congr_fun
      (Submodule.linearMap_qext (balSub M₁ N₁)
        (f := toLM.comp (relLeftAct M₁ N₁ a)) (g := (relLeftAct M₂ N₂ a).comp toLM)
        (TensorProduct.ext' fun m n =>
          congrArg (fun x => rtmul M₂ N₂ x (g.toLinearMap n)) (f.map_smul_left a m)))
    map_smul_right := fun c => DFunLike.congr_fun
      (Submodule.linearMap_qext (balSub M₁ N₁)
        (f := toLM.comp (relRightAct M₁ N₁ c)) (g := (relRightAct M₂ N₂ c).comp toLM)
        (TensorProduct.ext' fun m n =>
          congrArg (rtmul M₂ N₂ (f.toLinearMap m)) (g.map_smul_right c n))) }

/-- Forward associator `(M ⊗_B N) ⊗_C P → M ⊗_B (N ⊗_C P)` in `Bimod k`. -/
noncomputable def bimodAssocHom {A B C D : BimodObj.{u} k}
    (M : Bimod1 A B) (N : Bimod1 B C) (P : Bimod1 C D) :
    bimodComp (bimodComp M N) P ⟶ bimodComp M (bimodComp N P) :=
  let step :
      M.Carrier →ₗ[k] N.Carrier →ₗ[k] P.Carrier →ₗ[k] (bimodComp M (bimodComp N P)).Carrier :=
    { toFun := fun m =>
        LinearMap.compr₂ (rtmulLM N P) (rtmulLM M (bimodComp N P) m)
      map_add' := fun m₁ m₂ => LinearMap.ext fun n => LinearMap.ext fun p =>
        Eq.trans (congrArg (balSub M (bimodComp N P)).mkQ
          (TensorProduct.add_tmul m₁ m₂ (rtmul N P n p)))
          (map_add (balSub M (bimodComp N P)).mkQ (m₁ ⊗ₜ[k] rtmul N P n p)
            (m₂ ⊗ₜ[k] rtmul N P n p))
      map_smul' := fun r m => LinearMap.ext fun n => LinearMap.ext fun p =>
        Eq.trans (congrArg (balSub M (bimodComp N P)).mkQ
          (TensorProduct.smul_tmul' r m (rtmul N P n p)))
          (map_smul (balSub M (bimodComp N P)).mkQ r (m ⊗ₜ[k] rtmul N P n p)) }
  let inner :
      (bimodComp M N).Carrier →ₗ[k] P.Carrier →ₗ[k] (bimodComp M (bimodComp N P)).Carrier :=
    relLift step fun b m n => LinearMap.ext fun p =>
      (Submodule.Quotient.eq (balSub M (bimodComp N P))).mpr
        (Submodule.subset_span ⟨b, m, rtmul N P n p, rfl⟩)
  let toLM := relLift inner fun c z p =>
    DFunLike.congr_fun
      (Submodule.linearMap_qext (balSub _ _)
        (f := (LinearMap.applyₗ p).comp (inner.comp (relRightAct M N (MulOpposite.op c))))
        (g := (LinearMap.applyₗ (c • p)).comp inner)
        (TensorProduct.ext' fun m n =>
          congrArg (rtmul M (bimodComp N P) m)
            ((Submodule.Quotient.eq (balSub N P)).mpr
              (Submodule.subset_span ⟨c, n, p, rfl⟩)))) z
  { toLinearMap := toLM
    map_smul_left := fun a =>
      DFunLike.congr_fun
        (Submodule.linearMap_qext (balSub (bimodComp M N) P)
          (f := toLM.comp (relLeftAct (bimodComp M N) P a))
          (g := (relLeftAct M (bimodComp N P) a).comp toLM)
          (TensorProduct.ext' fun z p =>
            DFunLike.congr_fun
              (Submodule.linearMap_qext (balSub _ _)
                (f := (LinearMap.applyₗ p).comp (inner.comp (relLeftAct M N a)))
                (g := (relLeftAct M (bimodComp N P) a).comp ((LinearMap.applyₗ p).comp inner))
                (TensorProduct.ext' fun _ _ => rfl)) z))
    map_smul_right := fun d =>
      DFunLike.congr_fun
        (Submodule.linearMap_qext (balSub (bimodComp M N) P)
          (f := toLM.comp (relRightAct (bimodComp M N) P d))
          (g := (relRightAct M (bimodComp N P) d).comp toLM)
          (TensorProduct.ext' fun z p =>
            DFunLike.congr_fun
              (Submodule.linearMap_qext (balSub _ _)
                (f := (LinearMap.applyₗ (d • p)).comp inner)
                (g := (relRightAct M (bimodComp N P) d).comp ((LinearMap.applyₗ p).comp inner))
                (TensorProduct.ext' fun _ _ => rfl)) z)) }

/-- Inverse associator `M ⊗_B (N ⊗_C P) → (M ⊗_B N) ⊗_C P` in `Bimod k`. -/
noncomputable def bimodAssocInv {A B C D : BimodObj.{u} k}
    (M : Bimod1 A B) (N : Bimod1 B C) (P : Bimod1 C D) :
    bimodComp M (bimodComp N P) ⟶ bimodComp (bimodComp M N) P :=
  let inner (m : M.Carrier) :
      (bimodComp N P).Carrier →ₗ[k] (bimodComp (bimodComp M N) P).Carrier :=
    relLift ((rtmulLM (bimodComp M N) P).comp (rtmulLM M N m)) fun c n p =>
      (Submodule.Quotient.eq (balSub (bimodComp M N) P)).mpr
        (Submodule.subset_span ⟨c, rtmul M N m n, p, rfl⟩)
  let outer :
      M.Carrier →ₗ[k] (bimodComp N P).Carrier →ₗ[k] (bimodComp (bimodComp M N) P).Carrier :=
    { toFun := inner
      map_add' := fun m₁ m₂ =>
        Submodule.linearMap_qext (balSub _ _) <| TensorProduct.ext' fun n p =>
          Eq.trans (congrArg (fun x => rtmul (bimodComp M N) P x p)
              (DFunLike.congr_fun (map_add (rtmulLM M N) m₁ m₂) n))
            (map_add ((rtmulLM (bimodComp M N) P).flip p) _ _)
      map_smul' := fun r m =>
        Submodule.linearMap_qext (balSub _ _) <| TensorProduct.ext' fun n p =>
          Eq.trans (congrArg (fun x => rtmul (bimodComp M N) P x p)
              (DFunLike.congr_fun (map_smul (rtmulLM M N) r m) n))
            (map_smul ((rtmulLM (bimodComp M N) P).flip p) r _) }
  let toLM := relLift outer fun b m w =>
    DFunLike.congr_fun
      (Submodule.linearMap_qext (balSub _ _)
        (f := inner (MulOpposite.op b • m))
        (g := (inner m).comp (relLeftAct N P b))
        (TensorProduct.ext' fun n p =>
          congrArg (fun x => rtmul (bimodComp M N) P x p)
            ((Submodule.Quotient.eq (balSub M N)).mpr
              (Submodule.subset_span ⟨b, m, n, rfl⟩)))) w
  { toLinearMap := toLM
    map_smul_left := fun a =>
      DFunLike.congr_fun
        (Submodule.linearMap_qext (balSub M (bimodComp N P))
          (f := toLM.comp (relLeftAct M (bimodComp N P) a))
          (g := (relLeftAct (bimodComp M N) P a).comp toLM)
          (TensorProduct.ext' fun m w =>
            DFunLike.congr_fun
              (Submodule.linearMap_qext (balSub _ _)
                (f := inner (a • m))
                (g := (relLeftAct (bimodComp M N) P a).comp (inner m))
                (TensorProduct.ext' fun _ _ => rfl)) w))
    map_smul_right := fun d =>
      DFunLike.congr_fun
        (Submodule.linearMap_qext (balSub M (bimodComp N P))
          (f := toLM.comp (relRightAct M (bimodComp N P) d))
          (g := (relRightAct (bimodComp M N) P d).comp toLM)
          (TensorProduct.ext' fun m w =>
            DFunLike.congr_fun
              (Submodule.linearMap_qext (balSub _ _)
                (f := (inner m).comp (relRightAct N P d))
                (g := (relRightAct (bimodComp M N) P d).comp (inner m))
                (TensorProduct.ext' fun _ _ => rfl)) w)) }

/-- Left unitor `A ⊗_A M ≅ M` in `Bimod k`. -/
noncomputable def bimodLeftUnitor {A B : BimodObj.{u} k} (M : Bimod1 A B) :
    bimodComp (bimodId A) M ≅ M :=
  let homLM : RelTensor (bimodId A) M →ₗ[k] M.Carrier :=
    relLift (M := bimodId A) (N := M)
      { toFun := fun a : A.Carrier => leftActLM M a
        map_add' := fun (a₁ a₂ : A.Carrier) => LinearMap.ext fun m => add_smul a₁ a₂ m
        map_smul' := fun r (a : A.Carrier) => LinearMap.ext fun m => smul_assoc r a m }
      fun a₁ (a₂ : A.Carrier) m => mul_smul a₂ a₁ m
  { hom :=
      { toLinearMap := homLM
        map_smul_left := fun a => DFunLike.congr_fun
          (Submodule.linearMap_qext (balSub (bimodId A) M)
            (f := homLM.comp (relLeftAct (bimodId A) M a)) (g := (leftActLM M a).comp homLM)
            (TensorProduct.ext' fun (a' : A.Carrier) m => mul_smul a a' m))
        map_smul_right := fun b => DFunLike.congr_fun
          (Submodule.linearMap_qext (balSub (bimodId A) M)
            (f := homLM.comp (relRightAct (bimodId A) M b)) (g := (rightActLM M b).comp homLM)
            (TensorProduct.ext' fun (a : A.Carrier) m => smul_comm a b m)) }
    inv :=
      { toLinearMap := rtmulLM (bimodId A) M (1 : A.Carrier)
        map_smul_left := fun a m =>
          Eq.trans
            (Eq.symm ((Submodule.Quotient.eq (balSub (bimodId A) M)).mpr
              (Submodule.subset_span ⟨a, (1 : A.Carrier), m, rfl⟩)))
            (congrArg (fun x => rtmul (bimodId A) M x m)
              (Eq.trans (one_mul a) (Eq.symm (mul_one a))))
        map_smul_right := fun _ _ => rfl }
    hom_inv_id := (bimod2Sub _ _).injective (Subtype.ext
      (Submodule.linearMap_qext (balSub _ _) (TensorProduct.ext' fun (a : A.Carrier) m =>
        Eq.trans
          (Eq.symm ((Submodule.Quotient.eq (balSub (bimodId A) M)).mpr
            (Submodule.subset_span ⟨a, (1 : A.Carrier), m, rfl⟩)))
          (congrArg (fun x => rtmul (bimodId A) M x m) (one_mul a)))))
    inv_hom_id := (bimod2Sub _ _).injective
      (Subtype.ext (LinearMap.ext fun m => one_smul A.Carrier m)) }

/-- Right unitor `M ⊗_B B ≅ M` in `Bimod k`. -/
noncomputable def bimodRightUnitor {A B : BimodObj.{u} k} (M : Bimod1 A B) :
    bimodComp M (bimodId B) ≅ M :=
  let homLM : RelTensor M (bimodId B) →ₗ[k] M.Carrier :=
    relLift (M := M) (N := bimodId B)
      { toFun := fun m =>
          { toFun := fun b : B.Carrier => MulOpposite.op b • m
            map_add' := fun (b₁ b₂ : B.Carrier) =>
              add_smul (MulOpposite.op b₁) (MulOpposite.op b₂) m
            map_smul' := fun r (b : B.Carrier) =>
              show MulOpposite.op (r • b) • m = r • (MulOpposite.op b • m) from
                smul_assoc r (MulOpposite.op b) m }
        map_add' := fun m₁ m₂ => LinearMap.ext fun (b : B.Carrier) =>
          smul_add (MulOpposite.op b) m₁ m₂
        map_smul' := fun r m => LinearMap.ext fun (b : B.Carrier) =>
          map_smul (rightActLM M (MulOpposite.op b)) r m }
      fun b₁ m (b₂ : B.Carrier) => Eq.symm (mul_smul (MulOpposite.op b₂) (MulOpposite.op b₁) m)
  { hom :=
      { toLinearMap := homLM
        map_smul_left := fun a => DFunLike.congr_fun
          (Submodule.linearMap_qext (balSub M (bimodId B))
            (f := homLM.comp (relLeftAct M (bimodId B) a)) (g := (leftActLM M a).comp homLM)
            (TensorProduct.ext' fun m (b : B.Carrier) =>
              Eq.symm (smul_comm a (MulOpposite.op b) m)))
        map_smul_right := fun b => DFunLike.congr_fun
          (Submodule.linearMap_qext (balSub M (bimodId B))
            (f := homLM.comp (relRightAct M (bimodId B) b)) (g := (rightActLM M b).comp homLM)
            (TensorProduct.ext' fun m (b' : B.Carrier) =>
              mul_smul b (MulOpposite.op b') m)) }
    inv :=
      { toLinearMap := (rtmulLM M (bimodId B)).flip (1 : B.Carrier)
        map_smul_left := fun _ _ => rfl
        map_smul_right := fun b m =>
          Eq.trans
            ((Submodule.Quotient.eq (balSub M (bimodId B))).mpr
              (Submodule.subset_span ⟨b.unop, m, (1 : B.Carrier), rfl⟩))
            (congrArg (rtmul M (bimodId B) m)
              (Eq.trans (mul_one b.unop) (Eq.symm (one_mul b.unop)))) }
    hom_inv_id := (bimod2Sub _ _).injective (Subtype.ext
      (Submodule.linearMap_qext (balSub _ _) (TensorProduct.ext' fun m (b : B.Carrier) =>
        Eq.trans
          ((Submodule.Quotient.eq (balSub M (bimodId B))).mpr
            (Submodule.subset_span ⟨b, m, (1 : B.Carrier), rfl⟩))
          (congrArg (rtmul M (bimodId B) m) (mul_one b)))))
    inv_hom_id := (bimod2Sub _ _).injective
      (Subtype.ext (LinearMap.ext fun m => one_smul B.Carrierᵐᵒᵖ m)) }

/-- Left whiskering functor `M ⊗_B - : Bimod1 B C ⥤ Bimod1 A C`. -/
noncomputable def bimodWhiskerLeftF {A B : BimodObj.{u} k} (M : Bimod1 A B) (C : BimodObj.{u} k) :
    Bimod1 B C ⥤ Bimod1 A C where
  obj N := bimodComp M N
  map g := bimodTensorHom (𝟙 M) g
  map_id N := (bimod2Sub _ _).injective (Subtype.ext
    (Submodule.linearMap_qext (balSub M N) (TensorProduct.ext' fun _ _ => rfl)))
  map_comp _ _ := (bimod2Sub _ _).injective (Subtype.ext
    (Submodule.linearMap_qext (balSub M _) (TensorProduct.ext' fun _ _ => rfl)))

/-- Right whiskering functor `- ⊗_B N : Bimod1 A B ⥤ Bimod1 A C`. -/
noncomputable def bimodWhiskerRightF (A : BimodObj.{u} k) {B C : BimodObj.{u} k}
    (N : Bimod1 B C) : Bimod1 A B ⥤ Bimod1 A C where
  obj M := bimodComp M N
  map f := bimodTensorHom f (𝟙 N)
  map_id M := (bimod2Sub _ _).injective (Subtype.ext
    (Submodule.linearMap_qext (balSub M N) (TensorProduct.ext' fun _ _ => rfl)))
  map_comp _ _ := (bimod2Sub _ _).injective (Subtype.ext
    (Submodule.linearMap_qext (balSub _ N) (TensorProduct.ext' fun _ _ => rfl)))

/-- Associator isomorphism `(M ⊗_B N) ⊗_C P ≅ M ⊗_B (N ⊗_C P)` in `Bimod k`. -/
noncomputable def bimodAssociator {A B C D : BimodObj.{u} k}
    (M : Bimod1 A B) (N : Bimod1 B C) (P : Bimod1 C D) :
    bimodComp (bimodComp M N) P ≅ bimodComp M (bimodComp N P) where
  hom := bimodAssocHom M N P
  inv := bimodAssocInv M N P
  hom_inv_id :=
    let f := bimodAssocHom M N P ≫ bimodAssocInv M N P
    (bimod2Sub _ _).injective (Subtype.ext
      (Submodule.linearMap_qext (balSub (bimodComp M N) P) (TensorProduct.ext' fun z p =>
        DFunLike.congr_fun (Submodule.linearMap_qext (balSub M N)
          (f := (Bimod2.toLinearMap f).comp ((rtmulLM (bimodComp M N) P).flip p))
          (g := (rtmulLM (bimodComp M N) P).flip p)
          (TensorProduct.ext' fun _ _ => rfl)) z)))
  inv_hom_id :=
    let f := bimodAssocInv M N P ≫ bimodAssocHom M N P
    (bimod2Sub _ _).injective (Subtype.ext
      (Submodule.linearMap_qext (balSub M (bimodComp N P)) (TensorProduct.ext' fun m w =>
        DFunLike.congr_fun (Submodule.linearMap_qext (balSub N P)
          (f := (Bimod2.toLinearMap f).comp (rtmulLM M (bimodComp N P) m))
          (g := (rtmulLM M (bimodComp N P) m))
          (TensorProduct.ext' fun _ _ => rfl)) w)))

/-- Naturality of `bimodAssociator` in the right argument. -/
noncomputable def bimodAssocRight {A B C : BimodObj.{u} k} (M : Bimod1 A B) (N : Bimod1 B C)
    (D : BimodObj.{u} k) :
    bimodWhiskerLeftF (bimodComp M N) D ≅ bimodWhiskerLeftF N D ⋙ bimodWhiskerLeftF M D :=
  NatIso.ofComponents (fun P => bimodAssociator M N P) fun {P₁ P₂} h =>
    let lhs := bimodTensorHom (𝟙 (bimodComp M N)) h ≫ bimodAssocHom M N P₂
    let rhs := bimodAssocHom M N P₁ ≫ bimodTensorHom (𝟙 M) (bimodTensorHom (𝟙 N) h)
    (bimod2Sub _ _).injective (Subtype.ext
      (Submodule.linearMap_qext (balSub (bimodComp M N) P₁) (TensorProduct.ext' fun z p =>
        DFunLike.congr_fun (Submodule.linearMap_qext (balSub M N)
          (f := (Bimod2.toLinearMap lhs).comp ((rtmulLM (bimodComp M N) P₁).flip p))
          (g := (Bimod2.toLinearMap rhs).comp ((rtmulLM (bimodComp M N) P₁).flip p))
          (TensorProduct.ext' fun _ _ => rfl)) z)))

/-- Naturality of `bimodAssociator` in the middle argument. -/
noncomputable def bimodAssocMid {A B C D : BimodObj.{u} k} (M : Bimod1 A B) (P : Bimod1 C D) :
    bimodWhiskerLeftF M C ⋙ bimodWhiskerRightF A P ≅
      bimodWhiskerRightF B P ⋙ bimodWhiskerLeftF M D :=
  NatIso.ofComponents (fun N => bimodAssociator M N P) fun {N₁ N₂} g =>
    let lhs := bimodTensorHom (bimodTensorHom (𝟙 M) g) (𝟙 P) ≫ bimodAssocHom M N₂ P
    let rhs := bimodAssocHom M N₁ P ≫ bimodTensorHom (𝟙 M) (bimodTensorHom g (𝟙 P))
    (bimod2Sub _ _).injective (Subtype.ext
      (Submodule.linearMap_qext (balSub (bimodComp M N₁) P) (TensorProduct.ext' fun z p =>
        DFunLike.congr_fun (Submodule.linearMap_qext (balSub M N₁)
          (f := (Bimod2.toLinearMap lhs).comp ((rtmulLM (bimodComp M N₁) P).flip p))
          (g := (Bimod2.toLinearMap rhs).comp ((rtmulLM (bimodComp M N₁) P).flip p))
          (TensorProduct.ext' fun _ _ => rfl)) z)))

/-- Naturality of `bimodAssociator` in the left argument. -/
noncomputable def bimodAssocLeft (A : BimodObj.{u} k) {B C D : BimodObj.{u} k}
    (N : Bimod1 B C) (P : Bimod1 C D) :
    bimodWhiskerRightF A (bimodComp N P) ≅ bimodWhiskerRightF A N ⋙ bimodWhiskerRightF A P :=
  NatIso.ofComponents (fun M => (bimodAssociator M N P).symm) fun {M₁ M₂} f =>
    let lhs := bimodTensorHom f (𝟙 (bimodComp N P)) ≫ bimodAssocInv M₂ N P
    let rhs := bimodAssocInv M₁ N P ≫ bimodTensorHom (bimodTensorHom f (𝟙 N)) (𝟙 P)
    (bimod2Sub _ _).injective (Subtype.ext
      (Submodule.linearMap_qext (balSub M₁ (bimodComp N P)) (TensorProduct.ext' fun m w =>
        DFunLike.congr_fun (Submodule.linearMap_qext (balSub N P)
          (f := (Bimod2.toLinearMap lhs).comp (rtmulLM M₁ (bimodComp N P) m))
          (g := (Bimod2.toLinearMap rhs).comp (rtmulLM M₁ (bimodComp N P) m))
          (TensorProduct.ext' fun _ _ => rfl)) w)))

/-- Naturality of the left unitor `A ⊗_A M ≅ M`. -/
noncomputable def bimodLeftUnitorNat (A B : BimodObj.{u} k) :
    bimodWhiskerLeftF (bimodId A) B ≅ 𝟭 (Bimod1 A B) :=
  NatIso.ofComponents (fun M => bimodLeftUnitor M) fun {M₁ _} f =>
    (bimod2Sub _ _).injective (Subtype.ext
      (Submodule.linearMap_qext (balSub (bimodId A) M₁)
        (TensorProduct.ext' fun (a : A.Carrier) m => Eq.symm (Bimod2.map_smul_left f a m))))

/-- Naturality of the right unitor `M ⊗_B B ≅ M`. -/
noncomputable def bimodRightUnitorNat (A B : BimodObj.{u} k) :
    bimodWhiskerRightF A (bimodId B) ≅ 𝟭 (Bimod1 A B) :=
  NatIso.ofComponents (fun M => bimodRightUnitor M) fun {M₁ _} f =>
    (bimod2Sub _ _).injective (Subtype.ext
      (Submodule.linearMap_qext (balSub M₁ (bimodId B))
        (TensorProduct.ext' fun m (b : B.Carrier) =>
          Eq.symm (Bimod2.map_smul_right f (MulOpposite.op b) m))))

/-- Horizontal composition bifunctor `Bimod1 A B × Bimod1 B C ⥤ Bimod1 A C`. -/
noncomputable def bimodCompBifunctor (A B C : BimodObj.{u} k) :
    Bimod1 A B × Bimod1 B C ⥤ Bimod1 A C where
  obj X := bimodComp X.1 X.2
  map fg := bimodTensorHom fg.1 fg.2
  map_id X := (bimod2Sub _ _).injective (Subtype.ext
    (Submodule.linearMap_qext (balSub X.1 X.2) (TensorProduct.ext' fun _ _ => rfl)))
  map_comp {X _ _} _ _ := (bimod2Sub _ _).injective (Subtype.ext
    (Submodule.linearMap_qext (balSub X.1 X.2) (TensorProduct.ext' fun _ _ => rfl)))

/-- The Morita bicategory instance on `BimodObj k`. -/
noncomputable instance instBicategoryBimodObj : Bicategory (BimodObj.{u} k) where
  Hom := Bimod1
  id := bimodId
  comp M N := bimodComp M N
  whiskerLeft M _ _ g := bimodTensorHom (𝟙 M) g
  whiskerRight f N := bimodTensorHom f (𝟙 N)
  associator M N P := bimodAssociator M N P
  leftUnitor M := bimodLeftUnitor M
  rightUnitor M := bimodRightUnitor M
  whiskerLeft_id M N := (bimodWhiskerLeftF M _).map_id N
  whiskerLeft_comp M _ _ _ f g := (bimodWhiskerLeftF M _).map_comp f g
  id_whiskerLeft {A B _ _} f := Eq.symm (NatIso.naturality_2 (bimodLeftUnitorNat A B) f)
  comp_whiskerLeft {_ _ _ D} M N {_ _} h :=
    Eq.symm (NatIso.naturality_2 (bimodAssocRight M N D) h)
  id_whiskerRight M N := (bimodWhiskerRightF _ N).map_id M
  comp_whiskerRight f g N := (bimodWhiskerRightF _ N).map_comp f g
  whiskerRight_id {A B _ _} f := Eq.symm (NatIso.naturality_2 (bimodRightUnitorNat A B) f)
  whiskerRight_comp {A _ _ _ _ _} f N P := Eq.symm (NatIso.naturality_2 (bimodAssocLeft A N P) f)
  whisker_assoc {_ _ _ _} M {_ _} g P := Eq.symm (NatIso.naturality_2 (bimodAssocMid M P) g)
  whisker_exchange {A B C M₁ M₂ N₁ N₂} f g :=
    Eq.trans
      (Eq.symm ((bimodCompBifunctor A B C).map_comp
        (X := (M₁, N₁)) (Y := (M₁, N₂)) (Z := (M₂, N₂)) (𝟙 M₁, g) (f, 𝟙 N₂)))
      (Eq.trans
        (congrArg (bimodCompBifunctor A B C).map
          (Prod.ext (Eq.trans (Category.id_comp f) (Eq.symm (Category.comp_id f)))
            (Eq.trans (Category.comp_id g) (Eq.symm (Category.id_comp g)))))
        ((bimodCompBifunctor A B C).map_comp
          (X := (M₁, N₁)) (Y := (M₂, N₁)) (Z := (M₂, N₂)) (f, 𝟙 N₁) (𝟙 M₂, g)))
  pentagon M N P Q :=
    let lhs := bimodTensorHom (bimodAssocHom M N P) (𝟙 Q) ≫
      bimodAssocHom M (bimodComp N P) Q ≫ bimodTensorHom (𝟙 M) (bimodAssocHom N P Q)
    let rhs := bimodAssocHom (bimodComp M N) P Q ≫ bimodAssocHom M N (bimodComp P Q)
    let f2 (q : Q.Carrier) := (rtmulLM (bimodComp (bimodComp M N) P) Q).flip q
    let f1 (p : P.Carrier) := (rtmulLM (bimodComp M N) P).flip p
    (bimod2Sub _ _).injective (Subtype.ext
      (Submodule.linearMap_qext (balSub (bimodComp (bimodComp M N) P) Q)
        (TensorProduct.ext' fun u q =>
          DFunLike.congr_fun
            (Submodule.linearMap_qext (balSub (bimodComp M N) P)
              (f := (Bimod2.toLinearMap lhs).comp (f2 q))
              (g := (Bimod2.toLinearMap rhs).comp (f2 q))
              (TensorProduct.ext' fun z p =>
                DFunLike.congr_fun
                  (Submodule.linearMap_qext (balSub M N)
                    (f := ((Bimod2.toLinearMap lhs).comp (f2 q)).comp (f1 p))
                    (g := ((Bimod2.toLinearMap rhs).comp (f2 q)).comp (f1 p))
                    (TensorProduct.ext' fun _ _ => rfl)) z)) u)))
  triangle {_ B _} M N :=
    let lhs := bimodAssocHom M (bimodId B) N ≫ bimodTensorHom (𝟙 M) (bimodLeftUnitor N).hom
    let rhs := bimodTensorHom (bimodRightUnitor M).hom (𝟙 N)
    (bimod2Sub _ _).injective (Subtype.ext
      (Submodule.linearMap_qext (balSub (bimodComp M (bimodId B)) N)
        (TensorProduct.ext' fun z n =>
          DFunLike.congr_fun
            (Submodule.linearMap_qext (balSub M (bimodId B))
              (f := (Bimod2.toLinearMap lhs).comp ((rtmulLM (bimodComp M (bimodId B)) N).flip n))
              (g := (Bimod2.toLinearMap rhs).comp ((rtmulLM (bimodComp M (bimodId B)) N).flip n))
              (TensorProduct.ext' fun m (b : B.Carrier) =>
                Eq.symm ((Submodule.Quotient.eq (balSub M N)).mpr
                  (Submodule.subset_span ⟨b, m, n, rfl⟩)))) z)))

/- Section: The codescent shape `X`, weight `J : Xᵒᵖ → Cat`, and codescent objects -/

/-- The indiscrete groupoid `{0 ≅ ⋯ ≅ n - 1}` appearing in the codescent weight `J`. -/
structure Indisc (n : ℕ) : Type u where
  val : Fin n

instance instCategoryIndisc (n : ℕ) : SmallCategory (Indisc.{u} n) where
  Hom _ _ := PUnit.{u + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

/-- Functor `Indisc m ⥤ Indisc n` induced by a map `Fin m → Fin n`. -/
def indiscMap {m n : ℕ} (f : Fin m → Fin n) : Indisc.{u} m ⥤ Indisc.{u} n where
  obj x := ⟨f x.val⟩
  map _ := PUnit.unit

/-- `J(δ₀ : X₁ → X₀) : * ↦ 0`. -/
def weightDelta10 : Indisc.{u} 1 ⥤ Indisc.{u} 2 := indiscMap fun _ => 0

/-- `J(δ₁ : X₁ → X₀) : * ↦ 1`. -/
def weightDelta11 : Indisc.{u} 1 ⥤ Indisc.{u} 2 := indiscMap fun _ => 1

/-- `J(ι : X₀ → X₁) : {0 ≅ 1} → *`. -/
def weightIota : Indisc.{u} 2 ⥤ Indisc.{u} 1 := indiscMap fun _ => 0

/-- `J(δ₀ : X₂ → X₁) : {0 ≅ 1} → {0 ≅ 1 ≅ 2}` with image `0 ≅ 1`. -/
def weightDelta20 : Indisc.{u} 2 ⥤ Indisc.{u} 3 := indiscMap fun i => if i = 0 then 0 else 1

/-- `J(δ₁ : X₂ → X₁) : {0 ≅ 1} → {0 ≅ 1 ≅ 2}` with image `0 ≅ 2`. -/
def weightDelta21 : Indisc.{u} 2 ⥤ Indisc.{u} 3 := indiscMap fun i => if i = 0 then 0 else 2

/-- `J(δ₂ : X₂ → X₁) : {0 ≅ 1} → {0 ≅ 1 ≅ 2}` with image `1 ≅ 2`. -/
def weightDelta22 : Indisc.{u} 2 ⥤ Indisc.{u} 3 := indiscMap fun i => if i = 0 then 1 else 2

/-- A codescent diagram `D : X → Bimod k`: objects `X₂, X₁, X₀`, generating `1`-cells
`δ₀, δ₁, δ₂ : X₂ → X₁`, `δ₀, δ₁ : X₁ → X₀`, `ι : X₀ → X₁`, and invertible `2`-cells
`σ_{i, j} : δ_i ∘ δ_j ≅ δ_{j - 1} ∘ δ_i` (`i < j`), `n₀ : δ₀ ∘ ι ≅ 1`, `n₁ : 1 ≅ δ₁ ∘ ι`. -/
structure CodescentDiagram (k : Type u) [Field k] : Type (u + 1) where
  X₂ : BimodObj.{u} k
  X₁ : BimodObj.{u} k
  X₀ : BimodObj.{u} k
  δ₂₀ : X₂ ⟶ X₁
  δ₂₁ : X₂ ⟶ X₁
  δ₂₂ : X₂ ⟶ X₁
  δ₁₀ : X₁ ⟶ X₀
  δ₁₁ : X₁ ⟶ X₀
  ι : X₀ ⟶ X₁
  σ₀₁ : δ₂₁ ≫ δ₁₀ ≅ δ₂₀ ≫ δ₁₀
  σ₀₂ : δ₂₂ ≫ δ₁₀ ≅ δ₂₀ ≫ δ₁₁
  σ₁₂ : δ₂₂ ≫ δ₁₁ ≅ δ₂₁ ≫ δ₁₁
  n₀ : ι ≫ δ₁₀ ≅ 𝟙 X₀
  n₁ : 𝟙 X₀ ≅ ι ≫ δ₁₁

/-- Precomposition `M ≫ - : (B ⟶ R) ⥤ (A ⟶ R)` in `Bimod k`. -/
noncomputable def precompBimod {A B : BimodObj.{u} k} (M : A ⟶ B) (R : BimodObj.{u} k) :
    (B ⟶ R) ⥤ (A ⟶ R) where
  obj N := M ≫ N
  map φ := M ◁ φ
  map_id N := whiskerLeft_id M N
  map_comp φ ψ := whiskerLeft_comp M φ ψ

/-- Postcomposition `- ≫ N : (A ⟶ Q) ⥤ (A ⟶ R)` in `Bimod k`. -/
noncomputable def postcompBimod (A : BimodObj.{u} k) {Q R : BimodObj.{u} k} (N : Q ⟶ R) :
    (A ⟶ Q) ⥤ (A ⟶ R) where
  obj M := M ≫ N
  map φ := φ ▷ N
  map_id M := id_whiskerRight M N
  map_comp φ ψ := comp_whiskerRight φ ψ N

/-- A `J`-weighted codescent cocone on `D` with nadir `R`: a pseudonatural transformation
`J ⟹ Hom_{Bimod k}(D(-), R)`, where `J` sends the generating `2`-cells `σ_{i, j}, n₀, n₁` to
identities in `Cat`. -/
structure WeightedCocone (D : CodescentDiagram.{u} k) (R : BimodObj.{u} k) : Type (u + 1) where
  F₀ : Indisc.{u} 1 ⥤ (D.X₀ ⟶ R)
  F₁ : Indisc.{u} 2 ⥤ (D.X₁ ⟶ R)
  F₂ : Indisc.{u} 3 ⥤ (D.X₂ ⟶ R)
  ψ₁₀ : F₀ ⋙ precompBimod D.δ₁₀ R ≅ weightDelta10 ⋙ F₁
  ψ₁₁ : F₀ ⋙ precompBimod D.δ₁₁ R ≅ weightDelta11 ⋙ F₁
  ψι : F₁ ⋙ precompBimod D.ι R ≅ weightIota ⋙ F₀
  ψ₂₀ : F₁ ⋙ precompBimod D.δ₂₀ R ≅ weightDelta20 ⋙ F₂
  ψ₂₁ : F₁ ⋙ precompBimod D.δ₂₁ R ≅ weightDelta21 ⋙ F₂
  ψ₂₂ : F₁ ⋙ precompBimod D.δ₂₂ R ≅ weightDelta22 ⋙ F₂
  coh_σ₀₁ : ∀ x : Indisc.{u} 1,
    (α_ D.δ₂₁ D.δ₁₀ (F₀.obj x)).inv ≫ (D.σ₀₁.hom ▷ F₀.obj x) ≫
      (α_ D.δ₂₀ D.δ₁₀ (F₀.obj x)).hom ≫ (D.δ₂₀ ◁ ψ₁₀.hom.app x) ≫
      ψ₂₀.hom.app (weightDelta10.obj x) =
    (D.δ₂₁ ◁ ψ₁₀.hom.app x) ≫ ψ₂₁.hom.app (weightDelta10.obj x)
  coh_σ₀₂ : ∀ x : Indisc.{u} 1,
    (α_ D.δ₂₂ D.δ₁₀ (F₀.obj x)).inv ≫ (D.σ₀₂.hom ▷ F₀.obj x) ≫
      (α_ D.δ₂₀ D.δ₁₁ (F₀.obj x)).hom ≫ (D.δ₂₀ ◁ ψ₁₁.hom.app x) ≫
      ψ₂₀.hom.app (weightDelta11.obj x) =
    (D.δ₂₂ ◁ ψ₁₀.hom.app x) ≫ ψ₂₂.hom.app (weightDelta10.obj x)
  coh_σ₁₂ : ∀ x : Indisc.{u} 1,
    (α_ D.δ₂₂ D.δ₁₁ (F₀.obj x)).inv ≫ (D.σ₁₂.hom ▷ F₀.obj x) ≫
      (α_ D.δ₂₁ D.δ₁₁ (F₀.obj x)).hom ≫ (D.δ₂₁ ◁ ψ₁₁.hom.app x) ≫
      ψ₂₁.hom.app (weightDelta11.obj x) =
    (D.δ₂₂ ◁ ψ₁₁.hom.app x) ≫ ψ₂₂.hom.app (weightDelta11.obj x)
  coh_n₀ : ∀ x : Indisc.{u} 1,
    (D.ι ◁ ψ₁₀.hom.app x) ≫ ψι.hom.app (weightDelta10.obj x) =
    (α_ D.ι D.δ₁₀ (F₀.obj x)).inv ≫ (D.n₀.hom ▷ F₀.obj x) ≫
      (λ_ (F₀.obj x)).hom ≫
        eqToHom (congrArg F₀.obj (show x = ⟨0⟩ from match x with | ⟨⟨0, _⟩⟩ => rfl))
  coh_n₁ : ∀ x : Indisc.{u} 1,
    (λ_ (F₀.obj x)).inv ≫ (D.n₁.hom ▷ F₀.obj x) ≫ (α_ D.ι D.δ₁₁ (F₀.obj x)).hom ≫
      (D.ι ◁ ψ₁₁.hom.app x) ≫ ψι.hom.app (weightDelta11.obj x) =
    eqToHom (congrArg F₀.obj (show x = ⟨0⟩ from match x with | ⟨⟨0, _⟩⟩ => rfl))

/-- A morphism of `J`-weighted codescent cocones: a modification between pseudonatural
transformations `J ⟹ Hom_{Bimod k}(D(-), R)`. -/
structure WeightedCoconeHom {D : CodescentDiagram.{u} k} {R : BimodObj.{u} k}
    (c₁ c₂ : WeightedCocone D R) : Type u where
  m₀ : c₁.F₀ ⟶ c₂.F₀
  m₁ : c₁.F₁ ⟶ c₂.F₁
  m₂ : c₁.F₂ ⟶ c₂.F₂
  mod_δ₁₀ : ∀ x : Indisc.{u} 1,
    (D.δ₁₀ ◁ m₀.app x) ≫ c₂.ψ₁₀.hom.app x = c₁.ψ₁₀.hom.app x ≫ m₁.app (weightDelta10.obj x)
  mod_δ₁₁ : ∀ x : Indisc.{u} 1,
    (D.δ₁₁ ◁ m₀.app x) ≫ c₂.ψ₁₁.hom.app x = c₁.ψ₁₁.hom.app x ≫ m₁.app (weightDelta11.obj x)
  mod_ι : ∀ x : Indisc.{u} 2,
    (D.ι ◁ m₁.app x) ≫ c₂.ψι.hom.app x = c₁.ψι.hom.app x ≫ m₀.app (weightIota.obj x)
  mod_δ₂₀ : ∀ x : Indisc.{u} 2,
    (D.δ₂₀ ◁ m₁.app x) ≫ c₂.ψ₂₀.hom.app x = c₁.ψ₂₀.hom.app x ≫ m₂.app (weightDelta20.obj x)
  mod_δ₂₁ : ∀ x : Indisc.{u} 2,
    (D.δ₂₁ ◁ m₁.app x) ≫ c₂.ψ₂₁.hom.app x = c₁.ψ₂₁.hom.app x ≫ m₂.app (weightDelta21.obj x)
  mod_δ₂₂ : ∀ x : Indisc.{u} 2,
    (D.δ₂₂ ◁ m₁.app x) ≫ c₂.ψ₂₂.hom.app x = c₁.ψ₂₂.hom.app x ≫ m₂.app (weightDelta22.obj x)

/-- Forgetting the modification laws on `WeightedCoconeHom` as a subtype equivalence. -/
def coconeHomSub {D : CodescentDiagram.{u} k} {R : BimodObj.{u} k}
    (c₁ c₂ : WeightedCocone D R) :
    WeightedCoconeHom c₁ c₂ ≃
      { m : (c₁.F₀ ⟶ c₂.F₀) × (c₁.F₁ ⟶ c₂.F₁) × (c₁.F₂ ⟶ c₂.F₂) //
        (∀ x, (D.δ₁₀ ◁ m.1.app x) ≫ c₂.ψ₁₀.hom.app x =
          c₁.ψ₁₀.hom.app x ≫ m.2.1.app (weightDelta10.obj x)) ∧
        (∀ x, (D.δ₁₁ ◁ m.1.app x) ≫ c₂.ψ₁₁.hom.app x =
          c₁.ψ₁₁.hom.app x ≫ m.2.1.app (weightDelta11.obj x)) ∧
        (∀ x, (D.ι ◁ m.2.1.app x) ≫ c₂.ψι.hom.app x =
          c₁.ψι.hom.app x ≫ m.1.app (weightIota.obj x)) ∧
        (∀ x, (D.δ₂₀ ◁ m.2.1.app x) ≫ c₂.ψ₂₀.hom.app x =
          c₁.ψ₂₀.hom.app x ≫ m.2.2.app (weightDelta20.obj x)) ∧
        (∀ x, (D.δ₂₁ ◁ m.2.1.app x) ≫ c₂.ψ₂₁.hom.app x =
          c₁.ψ₂₁.hom.app x ≫ m.2.2.app (weightDelta21.obj x)) ∧
        (∀ x, (D.δ₂₂ ◁ m.2.1.app x) ≫ c₂.ψ₂₂.hom.app x =
          c₁.ψ₂₂.hom.app x ≫ m.2.2.app (weightDelta22.obj x)) } where
  toFun α := ⟨⟨α.1, α.2, α.3⟩, α.4, α.5, α.6, α.7, α.8, α.9⟩
  invFun α := ⟨α.1.1, α.1.2.1, α.1.2.2, α.2.1, α.2.2.1, α.2.2.2.1,
    α.2.2.2.2.1, α.2.2.2.2.2.1, α.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instCategoryWeightedCocone
    (D : CodescentDiagram.{u} k) (R : BimodObj.{u} k) :
    Category.{u} (WeightedCocone D R) where
  Hom := WeightedCoconeHom
  id c :=
    { m₀ := 𝟙 c.F₀
      m₁ := 𝟙 c.F₁
      m₂ := 𝟙 c.F₂
      mod_δ₁₀ := fun x => Eq.trans (congrArg (· ≫ c.ψ₁₀.hom.app x) (whiskerLeft_id _ _))
        (Eq.trans (Category.id_comp _) (Eq.symm (Category.comp_id _)))
      mod_δ₁₁ := fun _ => Eq.trans (congrArg (· ≫ _) (whiskerLeft_id _ _))
        (Eq.trans (Category.id_comp _) (Eq.symm (Category.comp_id _)))
      mod_ι := fun _ => Eq.trans (congrArg (· ≫ _) (whiskerLeft_id _ _))
        (Eq.trans (Category.id_comp _) (Eq.symm (Category.comp_id _)))
      mod_δ₂₀ := fun _ => Eq.trans (congrArg (· ≫ _) (whiskerLeft_id _ _))
        (Eq.trans (Category.id_comp _) (Eq.symm (Category.comp_id _)))
      mod_δ₂₁ := fun _ => Eq.trans (congrArg (· ≫ _) (whiskerLeft_id _ _))
        (Eq.trans (Category.id_comp _) (Eq.symm (Category.comp_id _)))
      mod_δ₂₂ := fun _ => Eq.trans (congrArg (· ≫ _) (whiskerLeft_id _ _))
        (Eq.trans (Category.id_comp _) (Eq.symm (Category.comp_id _))) }
  comp α β :=
    { m₀ := α.m₀ ≫ β.m₀
      m₁ := α.m₁ ≫ β.m₁
      m₂ := α.m₂ ≫ β.m₂
      mod_δ₁₀ := fun x => Eq.trans (congrArg (· ≫ _) (whiskerLeft_comp _ _ _))
        (Eq.trans (Category.assoc _ _ _) (Eq.trans (congrArg (_ ≫ ·) (β.mod_δ₁₀ x))
          (Eq.trans (Eq.symm (Category.assoc _ _ _))
            (Eq.trans (congrArg (· ≫ _) (α.mod_δ₁₀ x)) (Category.assoc _ _ _)))))
      mod_δ₁₁ := fun x => Eq.trans (congrArg (· ≫ _) (whiskerLeft_comp _ _ _))
        (Eq.trans (Category.assoc _ _ _) (Eq.trans (congrArg (_ ≫ ·) (β.mod_δ₁₁ x))
          (Eq.trans (Eq.symm (Category.assoc _ _ _))
            (Eq.trans (congrArg (· ≫ _) (α.mod_δ₁₁ x)) (Category.assoc _ _ _)))))
      mod_ι := fun x => Eq.trans (congrArg (· ≫ _) (whiskerLeft_comp _ _ _))
        (Eq.trans (Category.assoc _ _ _) (Eq.trans (congrArg (_ ≫ ·) (β.mod_ι x))
          (Eq.trans (Eq.symm (Category.assoc _ _ _))
            (Eq.trans (congrArg (· ≫ _) (α.mod_ι x)) (Category.assoc _ _ _)))))
      mod_δ₂₀ := fun x => Eq.trans (congrArg (· ≫ _) (whiskerLeft_comp _ _ _))
        (Eq.trans (Category.assoc _ _ _) (Eq.trans (congrArg (_ ≫ ·) (β.mod_δ₂₀ x))
          (Eq.trans (Eq.symm (Category.assoc _ _ _))
            (Eq.trans (congrArg (· ≫ _) (α.mod_δ₂₀ x)) (Category.assoc _ _ _)))))
      mod_δ₂₁ := fun x => Eq.trans (congrArg (· ≫ _) (whiskerLeft_comp _ _ _))
        (Eq.trans (Category.assoc _ _ _) (Eq.trans (congrArg (_ ≫ ·) (β.mod_δ₂₁ x))
          (Eq.trans (Eq.symm (Category.assoc _ _ _))
            (Eq.trans (congrArg (· ≫ _) (α.mod_δ₂₁ x)) (Category.assoc _ _ _)))))
      mod_δ₂₂ := fun x => Eq.trans (congrArg (· ≫ _) (whiskerLeft_comp _ _ _))
        (Eq.trans (Category.assoc _ _ _) (Eq.trans (congrArg (_ ≫ ·) (β.mod_δ₂₂ x))
          (Eq.trans (Eq.symm (Category.assoc _ _ _))
            (Eq.trans (congrArg (· ≫ _) (α.mod_δ₂₂ x)) (Category.assoc _ _ _))))) }
  id_comp _ := (coconeHomSub _ _).injective (Subtype.ext
    (Prod.ext (Category.id_comp _) (Prod.ext (Category.id_comp _) (Category.id_comp _))))
  comp_id _ := (coconeHomSub _ _).injective (Subtype.ext
    (Prod.ext (Category.comp_id _) (Prod.ext (Category.comp_id _) (Category.comp_id _))))
  assoc _ _ _ := (coconeHomSub _ _).injective (Subtype.ext
    (Prod.ext (Category.assoc _ _ _) (Prod.ext (Category.assoc _ _ _) (Category.assoc _ _ _))))

/-- Helper lifting a pseudonaturality component `ψ : F ⋙ (M ≫ -) ≅ w ⋙ G` along postcomposition
with `N : Q ⟶ R`. -/
noncomputable def whiskerPsi {m n : ℕ} {A B Q R : BimodObj.{u} k} (M : A ⟶ B) (N : Q ⟶ R)
    {F : Indisc.{u} m ⥤ (B ⟶ Q)} {G : Indisc.{u} n ⥤ (A ⟶ Q)} {w : Indisc.{u} m ⥤ Indisc.{u} n}
    (ψ : F ⋙ precompBimod M Q ≅ w ⋙ G) :
    (F ⋙ postcompBimod B N) ⋙ precompBimod M R ≅ w ⋙ (G ⋙ postcompBimod A N) :=
  NatIso.ofComponents
    (fun x => (α_ M (F.obj x) N).symm ≪≫ whiskerRightIso (ψ.app x) N)
    (fun {_ _} u =>
      Eq.trans (Eq.symm (Category.assoc _ _ _))
        (Eq.trans (congrArg (· ≫ _) (associator_inv_naturality_middle M (F.map u) N))
          (Eq.trans (Category.assoc _ _ _)
            (Eq.trans (congrArg (_ ≫ ·)
              (Eq.trans (Eq.symm (comp_whiskerRight _ _ N))
                (Eq.trans (congrArg (· ▷ N) (ψ.hom.naturality u)) (comp_whiskerRight _ _ N))))
              (Eq.symm (Category.assoc _ _ _))))))

/-- Canonical postcomposition functor `(Q ⟶ R) ⥤ WeightedCocone D R` induced by a `J`-weighted
cocone `c : WeightedCocone D Q`. -/
noncomputable def coconePostcomp (D : CodescentDiagram.{u} k) {Q : BimodObj.{u} k}
    (c : WeightedCocone D Q) (R : BimodObj.{u} k) :
    (Q ⟶ R) ⥤ WeightedCocone D R :=
  have modNat {A B : BimodObj.{u} k} (M : A ⟶ B) (X : B ⟶ Q) (Y : A ⟶ Q)
      (φ : M ≫ X ⟶ Y) {N₁ N₂ : Q ⟶ R} (θ : N₁ ⟶ N₂) :
      (M ◁ (X ◁ θ)) ≫ ((α_ M X N₂).inv ≫ (φ ▷ N₂)) =
        ((α_ M X N₁).inv ≫ (φ ▷ N₁)) ≫ (Y ◁ θ) :=
    Eq.trans (Eq.symm (Category.assoc _ _ _))
      (Eq.trans (congrArg (· ≫ (φ ▷ N₂)) (associator_inv_naturality_right M X θ))
        (Eq.trans (Category.assoc _ _ _)
          (Eq.trans (congrArg (_ ≫ ·) (whisker_exchange φ θ))
            (Eq.symm (Category.assoc _ _ _)))))
  have paste2 {A B C : BimodObj.{u} k} (P : A ⟶ B) (M : B ⟶ C) (X : C ⟶ Q)
      (Y : B ⟶ Q) (Z : A ⟶ Q) (N : Q ⟶ R) (φ : M ≫ X ⟶ Y) (θ : P ≫ Y ⟶ Z) :
      (P ◁ ((α_ M X N).inv ≫ (φ ▷ N))) ≫ ((α_ P Y N).inv ≫ (θ ▷ N)) =
        (P ◁ (α_ M X N).inv) ≫ (α_ P (M ≫ X) N).inv ≫ (((P ◁ φ) ≫ θ) ▷ N) :=
    Eq.trans (congrArg (· ≫ _) (whiskerLeft_comp P (α_ M X N).inv (φ ▷ N)))
      (Eq.trans (Category.assoc _ _ _)
        (congrArg ((P ◁ (α_ M X N).inv) ≫ ·)
          (Eq.trans (Eq.symm (Category.assoc _ _ _))
            (Eq.trans (congrArg (· ≫ (θ ▷ N)) (associator_inv_naturality_middle P φ N))
              (Eq.trans (Category.assoc _ _ _)
                (congrArg ((α_ P (M ≫ X) N).inv ≫ ·)
                  (Eq.symm (comp_whiskerRight (P ◁ φ) θ N))))))))
  have pent1 {A B C : BimodObj.{u} k} (P : A ⟶ B) (M : B ⟶ C) (X : C ⟶ Q) (N : Q ⟶ R) :
      (α_ P M (X ≫ N)).hom ≫ (P ◁ (α_ M X N).inv) ≫ (α_ P (M ≫ X) N).inv =
        (α_ (P ≫ M) X N).inv ≫ ((α_ P M X).hom ▷ N) :=
    let i₂ := whiskerLeftIso P (α_ M X N)
    let i₃ := α_ P (M ≫ X) N
    (α_ (P ≫ M) X N).eq_inv_comp.mpr
      (Eq.trans (Eq.symm (Category.assoc _ _ _))
        (Eq.trans (congrArg (· ≫ (i₂.inv ≫ i₃.inv)) (Eq.symm (pentagon P M X N)))
          (Eq.trans (Category.assoc ((α_ P M X).hom ▷ N) _ _)
            (Eq.trans (congrArg (((α_ P M X).hom ▷ N) ≫ ·) (i₃.trans i₂).hom_inv_id)
              (Category.comp_id _)))))
  have pent2 {A B C : BimodObj.{u} k} (P : A ⟶ B) (M : B ⟶ C) (X : C ⟶ Q) (N : Q ⟶ R) :
      (α_ P M (X ≫ N)).inv ≫ (α_ (P ≫ M) X N).inv =
        (P ◁ (α_ M X N).inv) ≫ (α_ P (M ≫ X) N).inv ≫ ((α_ P M X).inv ▷ N) :=
    Eq.symm
      (Eq.trans (Eq.symm (Category.assoc (P ◁ (α_ M X N).inv) (α_ P (M ≫ X) N).inv _))
        ((whiskerRightIso (α_ P M X) N).comp_inv_eq.mpr
          (Eq.symm
            (Eq.trans (Category.assoc (α_ P M (X ≫ N)).inv (α_ (P ≫ M) X N).inv _)
              ((α_ P M (X ≫ N)).inv_comp_eq.mpr (Eq.symm (pent1 P M X N)))))))
  have rAssoc {A B : BimodObj.{u} k} {U V : A ⟶ B} (σ : U ⟶ V) (X : B ⟶ Q)
      {Z : A ⟶ Q} (N : Q ⟶ R) (τ : V ≫ X ⟶ Z) :
      (σ ▷ (X ≫ N)) ≫ (α_ V X N).inv ≫ (τ ▷ N) =
        (α_ U X N).inv ≫ (((σ ▷ X) ≫ τ) ▷ N) :=
    Eq.trans (Eq.symm (Category.assoc _ _ _))
      (Eq.trans (congrArg (· ≫ (τ ▷ N)) (associator_inv_naturality_left σ X N))
        (Eq.trans (Category.assoc _ _ _)
          (congrArg ((α_ U X N).inv ≫ ·) (Eq.symm (comp_whiskerRight (σ ▷ X) τ N)))))
  have cohSigma {A B C : BimodObj.{u} k} (P₁ P₂ : A ⟶ B) (M₁ M₂ : B ⟶ C)
      (σ : P₂ ≫ M₂ ⟶ P₁ ≫ M₁) (X : C ⟶ Q) (Y₁ Y₂ : B ⟶ Q) (Z : A ⟶ Q) (N : Q ⟶ R)
      (φ₁ : M₁ ≫ X ⟶ Y₁) (φ₂ : M₂ ≫ X ⟶ Y₂) (θ₁ : P₁ ≫ Y₁ ⟶ Z) (θ₂ : P₂ ≫ Y₂ ⟶ Z)
      (h : (α_ P₂ M₂ X).inv ≫ (σ ▷ X) ≫ (α_ P₁ M₁ X).hom ≫ (P₁ ◁ φ₁) ≫ θ₁ =
        (P₂ ◁ φ₂) ≫ θ₂) :
      (α_ P₂ M₂ (X ≫ N)).inv ≫ (σ ▷ (X ≫ N)) ≫ (α_ P₁ M₁ (X ≫ N)).hom ≫
        (P₁ ◁ ((α_ M₁ X N).inv ≫ (φ₁ ▷ N))) ≫ ((α_ P₁ Y₁ N).inv ≫ (θ₁ ▷ N)) =
      (P₂ ◁ ((α_ M₂ X N).inv ≫ (φ₂ ▷ N))) ≫ ((α_ P₂ Y₂ N).inv ≫ (θ₂ ▷ N)) :=
    let t₁ := (P₁ ◁ φ₁) ≫ θ₁
    let t₂ := (α_ P₁ M₁ X).hom ≫ t₁
    let t₃ := (σ ▷ X) ≫ t₂
    have s₁ : (α_ P₁ M₁ (X ≫ N)).hom ≫ (P₁ ◁ ((α_ M₁ X N).inv ≫ (φ₁ ▷ N))) ≫
        ((α_ P₁ Y₁ N).inv ≫ (θ₁ ▷ N)) = (α_ (P₁ ≫ M₁) X N).inv ≫ (t₂ ▷ N) :=
      Eq.trans (congrArg ((α_ P₁ M₁ (X ≫ N)).hom ≫ ·) (paste2 P₁ M₁ X Y₁ Z N φ₁ θ₁))
        (Eq.trans (Eq.symm (Category.assoc _ _ (t₁ ▷ N)))
          (Eq.trans (congrArg (· ≫ (t₁ ▷ N))
            (Eq.trans (Category.assoc _ _ _) (pent1 P₁ M₁ X N)))
            (Eq.trans (Category.assoc _ _ _)
              (congrArg ((α_ (P₁ ≫ M₁) X N).inv ≫ ·)
                (Eq.symm (comp_whiskerRight (α_ P₁ M₁ X).hom t₁ N))))))
    Eq.trans (congrArg ((α_ P₂ M₂ (X ≫ N)).inv ≫ ·)
        (Eq.trans (congrArg ((σ ▷ (X ≫ N)) ≫ ·) s₁) (rAssoc σ X N t₂)))
      (Eq.trans (Eq.symm (Category.assoc _ _ (t₃ ▷ N)))
        (Eq.trans (congrArg (· ≫ (t₃ ▷ N)) (pent2 P₂ M₂ X N))
          (Eq.trans (Category.assoc (P₂ ◁ (α_ M₂ X N).inv) _ (t₃ ▷ N))
            (Eq.trans (congrArg ((P₂ ◁ (α_ M₂ X N).inv) ≫ ·)
              (Eq.trans (Category.assoc (α_ P₂ (M₂ ≫ X) N).inv _ (t₃ ▷ N))
                (congrArg ((α_ P₂ (M₂ ≫ X) N).inv ≫ ·)
                  (Eq.trans (Eq.symm (comp_whiskerRight (α_ P₂ M₂ X).inv t₃ N))
                    (congrArg (· ▷ N) h)))))
              (Eq.symm (paste2 P₂ M₂ X Y₂ Z N φ₂ θ₂))))))
  have lUnitComp {A : BimodObj.{u} k} (X : A ⟶ Q) (N : Q ⟶ R) :
      (λ_ (X ≫ N)).hom = (α_ (𝟙 A) X N).inv ≫ ((λ_ X).hom ▷ N) :=
    let X' : Bimod1 A Q := X
    let N' : Bimod1 Q R := N
    let lhs := Bimod2.toLinearMap (bimodLeftUnitor (bimodComp X' N')).hom
    let rhs := Bimod2.toLinearMap
      (bimodAssocInv (bimodId A) X' N' ≫ bimodTensorHom (bimodLeftUnitor X').hom (𝟙 N'))
    (bimod2Sub (bimodComp (bimodId A) (bimodComp X' N')) (bimodComp X' N')).injective
      (Subtype.ext (Submodule.linearMap_qext (balSub (bimodId A) (bimodComp X' N'))
        (TensorProduct.ext' fun (a : A.Carrier) w =>
          DFunLike.congr_fun
            (Submodule.linearMap_qext (balSub X' N')
              (f := lhs.comp (rtmulLM (bimodId A) (bimodComp X' N') a))
              (g := rhs.comp (rtmulLM (bimodId A) (bimodComp X' N') a))
              (TensorProduct.ext' fun x n =>
                Eq.trans (rfl : _ = rtmul X' N' (a • x) n)
                  (Eq.symm (Eq.trans
                    (congrArg (Bimod2.toLinearMap (bimodTensorHom (bimodLeftUnitor X').hom (𝟙 N')))
                      (rfl : _ = rtmul (bimodComp (bimodId A) X') N' (rtmul (bimodId A) X' a x) n))
                    rfl)))) w)))
  { obj := fun N =>
      { F₀ := c.F₀ ⋙ postcompBimod D.X₀ N
        F₁ := c.F₁ ⋙ postcompBimod D.X₁ N
        F₂ := c.F₂ ⋙ postcompBimod D.X₂ N
        ψ₁₀ := whiskerPsi D.δ₁₀ N c.ψ₁₀
        ψ₁₁ := whiskerPsi D.δ₁₁ N c.ψ₁₁
        ψι := whiskerPsi D.ι N c.ψι
        ψ₂₀ := whiskerPsi D.δ₂₀ N c.ψ₂₀
        ψ₂₁ := whiskerPsi D.δ₂₁ N c.ψ₂₁
        ψ₂₂ := whiskerPsi D.δ₂₂ N c.ψ₂₂
        coh_σ₀₁ := fun x =>
          cohSigma D.δ₂₀ D.δ₂₁ D.δ₁₀ D.δ₁₀ D.σ₀₁.hom (c.F₀.obj x) _ _ _ N
            (c.ψ₁₀.hom.app x) (c.ψ₁₀.hom.app x) (c.ψ₂₀.hom.app (weightDelta10.obj x))
            (c.ψ₂₁.hom.app (weightDelta10.obj x)) (c.coh_σ₀₁ x)
        coh_σ₀₂ := fun x =>
          cohSigma D.δ₂₀ D.δ₂₂ D.δ₁₁ D.δ₁₀ D.σ₀₂.hom (c.F₀.obj x) _ _ _ N
            (c.ψ₁₁.hom.app x) (c.ψ₁₀.hom.app x) (c.ψ₂₀.hom.app (weightDelta11.obj x))
            (c.ψ₂₂.hom.app (weightDelta10.obj x)) (c.coh_σ₀₂ x)
        coh_σ₁₂ := fun x =>
          cohSigma D.δ₂₁ D.δ₂₂ D.δ₁₁ D.δ₁₁ D.σ₁₂.hom (c.F₀.obj x) _ _ _ N
            (c.ψ₁₁.hom.app x) (c.ψ₁₁.hom.app x) (c.ψ₂₁.hom.app (weightDelta11.obj x))
            (c.ψ₂₂.hom.app (weightDelta11.obj x)) (c.coh_σ₁₂ x)
        coh_n₀ := fun ⟨⟨0, h0⟩⟩ =>
          let x₀ : Indisc.{u} 1 := ⟨⟨0, h0⟩⟩
          let X := c.F₀.obj x₀
          let u₀ := (D.n₀.hom ▷ X) ≫ (λ_ X).hom
          have hn₀ : (D.ι ◁ c.ψ₁₀.hom.app x₀) ≫ c.ψι.hom.app (weightDelta10.obj x₀) =
              (α_ D.ι D.δ₁₀ X).inv ≫ u₀ :=
            Eq.trans (c.coh_n₀ x₀)
              (congrArg ((α_ D.ι D.δ₁₀ X).inv ≫ (D.n₀.hom ▷ X) ≫ ·)
                (Eq.trans (congrArg ((λ_ X).hom ≫ ·) (eqToHom_refl X rfl))
                  (Category.comp_id (λ_ X).hom)))
          Eq.trans (paste2 D.ι D.δ₁₀ X (c.F₁.obj (weightDelta10.obj x₀)) X N (c.ψ₁₀.hom.app x₀)
              (c.ψι.hom.app (weightDelta10.obj x₀)))
            (Eq.trans (congrArg ((D.ι ◁ (α_ D.δ₁₀ X N).inv) ≫ (α_ D.ι (D.δ₁₀ ≫ X) N).inv ≫ ·)
                (Eq.trans (congrArg (· ▷ N) hn₀)
                  (comp_whiskerRight (α_ D.ι D.δ₁₀ X).inv u₀ N)))
              (Eq.trans
                (congrArg ((D.ι ◁ (α_ D.δ₁₀ X N).inv) ≫ ·)
                  (Eq.symm (Category.assoc (α_ D.ι (D.δ₁₀ ≫ X) N).inv
                    ((α_ D.ι D.δ₁₀ X).inv ▷ N) (u₀ ▷ N))))
                (Eq.trans (Eq.symm (Category.assoc (D.ι ◁ (α_ D.δ₁₀ X N).inv) _ (u₀ ▷ N)))
                  (Eq.trans (congrArg (· ≫ (u₀ ▷ N)) (Eq.symm (pent2 D.ι D.δ₁₀ X N)))
                    (Eq.trans (Category.assoc (α_ D.ι D.δ₁₀ (X ≫ N)).inv _ (u₀ ▷ N))
                      (congrArg ((α_ D.ι D.δ₁₀ (X ≫ N)).inv ≫ ·)
                        (Eq.trans (Eq.symm (rAssoc D.n₀.hom X N (λ_ X).hom))
                          (congrArg ((D.n₀.hom ▷ (X ≫ N)) ≫ ·)
                            (Eq.symm (Eq.trans (congrArg ((λ_ (X ≫ N)).hom ≫ ·)
                                (eqToHom_refl (X ≫ N) rfl))
                              (Eq.trans (Category.comp_id (λ_ (X ≫ N)).hom)
                                (lUnitComp X N))))))))))))
        coh_n₁ := fun ⟨⟨0, h0⟩⟩ =>
          let x₀ : Indisc.{u} 1 := ⟨⟨0, h0⟩⟩
          let X := c.F₀.obj x₀
          let φ₁ := c.ψ₁₁.hom.app x₀
          let θ₁ := c.ψι.hom.app (weightDelta11.obj x₀)
          let t₁ := (D.ι ◁ φ₁) ≫ θ₁
          let t₂ := (α_ D.ι D.δ₁₁ X).hom ≫ t₁
          have s₁ : (α_ D.ι D.δ₁₁ (X ≫ N)).hom ≫
              (D.ι ◁ ((α_ D.δ₁₁ X N).inv ≫ (φ₁ ▷ N))) ≫
                ((α_ D.ι (c.F₁.obj (weightDelta11.obj x₀)) N).inv ≫ (θ₁ ▷ N)) =
              (α_ (D.ι ≫ D.δ₁₁) X N).inv ≫ (t₂ ▷ N) :=
            Eq.trans (congrArg ((α_ D.ι D.δ₁₁ (X ≫ N)).hom ≫ ·)
                (paste2 D.ι D.δ₁₁ X (c.F₁.obj (weightDelta11.obj x₀)) X N φ₁ θ₁))
              (Eq.trans (Eq.symm (Category.assoc _ _ (t₁ ▷ N)))
                (Eq.trans (congrArg (· ≫ (t₁ ▷ N))
                    (Eq.trans (Category.assoc _ _ _) (pent1 D.ι D.δ₁₁ X N)))
                  (Eq.trans (Category.assoc _ _ _)
                    (congrArg ((α_ (D.ι ≫ D.δ₁₁) X N).inv ≫ ·)
                      (Eq.symm (comp_whiskerRight (α_ D.ι D.δ₁₁ X).hom t₁ N))))))
          have s₂ : (λ_ (X ≫ N)).inv = ((λ_ X).inv ▷ N) ≫ (α_ (𝟙 D.X₀) X N).hom :=
            (cancel_epi (λ_ (X ≫ N)).hom).mp (Eq.trans (λ_ (X ≫ N)).hom_inv_id (Eq.symm
              (Eq.trans (congrArg (· ≫ _) (lUnitComp X N))
                (Eq.trans (Category.assoc _ _ _)
                  (Eq.trans (congrArg ((α_ (𝟙 D.X₀) X N).inv ≫ ·)
                      (Eq.trans (Eq.symm (Category.assoc _ _ _))
                        (Eq.trans (congrArg (· ≫ _)
                            (Eq.trans (Eq.symm (comp_whiskerRight _ _ N))
                              (Eq.trans (congrArg (· ▷ N) (λ_ X).hom_inv_id)
                                (id_whiskerRight (𝟙 D.X₀ ≫ X) N))))
                          (Category.id_comp _))))
                    (α_ (𝟙 D.X₀) X N).inv_hom_id)))))
          Eq.trans (congrArg ((λ_ (X ≫ N)).inv ≫ (D.n₁.hom ▷ (X ≫ N)) ≫ ·) s₁)
            (Eq.trans (congrArg ((λ_ (X ≫ N)).inv ≫ ·) (rAssoc D.n₁.hom X N t₂))
              (Eq.trans (congrArg (· ≫ _) s₂)
                (Eq.trans (Category.assoc ((λ_ X).inv ▷ N) (α_ (𝟙 D.X₀) X N).hom _)
                  (Eq.trans (congrArg (((λ_ X).inv ▷ N) ≫ ·)
                      (Eq.trans (Eq.symm (Category.assoc _ _ _))
                        (Eq.trans (congrArg (· ≫ _) (α_ (𝟙 D.X₀) X N).hom_inv_id)
                          (Category.id_comp _))))
                    (Eq.trans (Eq.symm (comp_whiskerRight (λ_ X).inv _ N))
                      (Eq.trans (congrArg (· ▷ N) (c.coh_n₁ x₀))
                        (id_whiskerRight X N))))))) }
    map := fun θ =>
      { m₀ := { app := fun x => c.F₀.obj x ◁ θ
                naturality := fun _ _ u => Eq.symm (whisker_exchange (c.F₀.map u) θ) }
        m₁ := { app := fun x => c.F₁.obj x ◁ θ
                naturality := fun _ _ u => Eq.symm (whisker_exchange (c.F₁.map u) θ) }
        m₂ := { app := fun x => c.F₂.obj x ◁ θ
                naturality := fun _ _ u => Eq.symm (whisker_exchange (c.F₂.map u) θ) }
        mod_δ₁₀ := fun x => modNat D.δ₁₀ (c.F₀.obj x) _ (c.ψ₁₀.hom.app x) θ
        mod_δ₁₁ := fun x => modNat D.δ₁₁ (c.F₀.obj x) _ (c.ψ₁₁.hom.app x) θ
        mod_ι := fun x => modNat D.ι (c.F₁.obj x) _ (c.ψι.hom.app x) θ
        mod_δ₂₀ := fun x => modNat D.δ₂₀ (c.F₁.obj x) _ (c.ψ₂₀.hom.app x) θ
        mod_δ₂₁ := fun x => modNat D.δ₂₁ (c.F₁.obj x) _ (c.ψ₂₁.hom.app x) θ
        mod_δ₂₂ := fun x => modNat D.δ₂₂ (c.F₁.obj x) _ (c.ψ₂₂.hom.app x) θ }
    map_id := fun _ =>
      (coconeHomSub _ _).injective (Subtype.ext (Prod.ext
        (NatTrans.ext (funext fun x => whiskerLeft_id (c.F₀.obj x) _))
        (Prod.ext
          (NatTrans.ext (funext fun x => whiskerLeft_id (c.F₁.obj x) _))
          (NatTrans.ext (funext fun x => whiskerLeft_id (c.F₂.obj x) _)))))
    map_comp := fun φ ψ =>
      (coconeHomSub _ _).injective (Subtype.ext (Prod.ext
        (NatTrans.ext (funext fun x => whiskerLeft_comp (c.F₀.obj x) φ ψ))
        (Prod.ext
          (NatTrans.ext (funext fun x => whiskerLeft_comp (c.F₁.obj x) φ ψ))
          (NatTrans.ext (funext fun x => whiskerLeft_comp (c.F₂.obj x) φ ψ))))) }

end BimodInstances

/-- An algebra `Q` equipped with a `J`-weighted cocone `c : WeightedCocone D Q` is a codescent
object (`J`-weighted bicolimit) of `D` in `Bimod k` if postcomposition with `c` is an equivalence
of categories `(Q ⟶ R) ⥤ WeightedCocone D R` for every `k`-algebra `R`. -/
def IsCodescentObject {k : Type u} [Field k] (D : CodescentDiagram.{u} k) (Q : BimodObj.{u} k)
    (c : WeightedCocone D Q) : Prop :=
  ∀ R : BimodObj.{u} k, (coconePostcomp D c R).IsEquivalence

/-- `Bimod k` has codescent objects if every codescent diagram `D : X → Bimod k` has a
codescent object in `Bimod k`. -/
def HasCodescentObjects (k : Type u) [Field k] : Prop :=
  ∀ D : CodescentDiagram.{u} k,
    ∃ (Q : BimodObj.{u} k) (c : WeightedCocone D Q), IsCodescentObject D Q c

/-- Does the Morita `2`-category `Bimod` of algebras, bimodules, and bimodule homomorphisms over a
field `k` have codescent objects? -/
theorem main : ∀ (k : Type u) [Field k], HasCodescentObjects.{u} k := by
  sorry

end OMA.S_mo_377215
