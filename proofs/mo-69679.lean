import OMAStatements.S_mo_69679
import Mathlib

/-!
Proof of 2-representability of `Bilin R (Mod_A × Mod_B, -)` by `Mod_{A ⊗[R] B}`
(MO 69679).
-/

open CategoryTheory CategoryTheory.Limits OMA.S_mo_69679
open scoped TensorProduct ModuleCat.Algebra

namespace OMA.P_mo_69679

universe u v
noncomputable section

private abbrev resMod {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
    (M : ModuleCat.{u} A) : ModuleCat.{u} R :=
  (ModuleCat.restrictScalars (algebraMap R A)).obj M

private abbrev regMod (C : Type u) [Ring C] : ModuleCat.{u} C :=
  ModuleCat.of C C

private def leftMulHom {C : Type u} [Ring C] (M : ModuleCat.{u} C) (m : M) : regMod C ⟶ M :=
  ModuleCat.ofHom
    { toFun := fun x => x • m
      map_add' := fun x y => add_smul x y m
      map_smul' := fun c x => by
        change (c * x) • m = c • (x • m); exact mul_smul c x m }

private def rightMulHom {C : Type u} [Ring C] (c : C) : regMod C ⟶ regMod C :=
  ModuleCat.ofHom
    { toFun := fun x => x * c
      map_add' := fun x y => add_mul x y c
      map_smul' := fun d x => by
        change (d * x) * c = d * (x * c); exact mul_assoc d x c }

private lemma leftMulHom_add {C : Type u} [Ring C] (M : ModuleCat.{u} C) (m₁ m₂ : M) :
    leftMulHom M (m₁ + m₂) = leftMulHom M m₁ + leftMulHom M m₂ := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact smul_add x m₁ m₂

private lemma leftMulHom_smul {C : Type u} [Ring C] (M : ModuleCat.{u} C) (c : C) (m : M) :
    leftMulHom M (c • m) = rightMulHom c ≫ leftMulHom M m := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  change x • (c • m) = (x * c) • m; exact (mul_smul x c m).symm

private lemma leftMulHom_comp {C : Type u} [Ring C] {M N : ModuleCat.{u} C} (f : M ⟶ N) (m : M) :
    leftMulHom M m ≫ f = leftMulHom N (f m) := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  change f (x • m) = x • f m; exact f.hom.map_smul x m

private lemma leftMulHom_one {C : Type u} [Ring C] :
    leftMulHom (regMod C) (1 : C) = 𝟙 (regMod C) := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  change x * (1 : C) = x; exact mul_one x

private lemma rightMulHom_one {C : Type u} [Ring C] :
    rightMulHom (1 : C) = 𝟙 (regMod C) := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  change x * (1 : C) = x; exact mul_one x

private lemma rightMulHom_zero {C : Type u} [Ring C] :
    rightMulHom (0 : C) = 0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  change x * (0 : C) = 0; exact mul_zero x

private lemma rightMulHom_mul {C : Type u} [Ring C] (c₁ c₂ : C) :
    rightMulHom (c₁ * c₂) = rightMulHom c₁ ≫ rightMulHom c₂ := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  change x * (c₁ * c₂) = (x * c₁) * c₂; exact (mul_assoc x c₁ c₂).symm

private lemma rightMulHom_add {C : Type u} [Ring C] (c₁ c₂ : C) :
    rightMulHom (c₁ + c₂) = rightMulHom c₁ + rightMulHom c₂ := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact mul_add x c₁ c₂

private lemma rightMulHom_smul {R C : Type u} [CommRing R] [Ring C] [Algebra R C]
    (r : R) (c : C) : rightMulHom (r • c) = r • rightMulHom c := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  change x * (r • c) = r • (x * c); exact mul_smul_comm r x c

private lemma leftMulHom_apply {C : Type u} [Ring C] (M : ModuleCat.{u} C) (m : M) (x : C) :
    leftMulHom M m x = x • m := rfl

private lemma rightMulHom_apply {C : Type u} [Ring C] (c x : C) :
    rightMulHom c x = x * c := rfl

private def lsmulR {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
    (M : ModuleCat.{u} A) (a : A) : resMod (R := R) M →ₗ[R] resMod (R := R) M where
  toFun m := a • (show M from m)
  map_add' m₁ m₂ := smul_add a (show M from m₁) (show M from m₂)
  map_smul' r m := by
    change a • (algebraMap R A r • (show M from m)) = algebraMap R A r • (a • (show M from m))
    rw [← mul_smul, ← mul_smul, Algebra.commutes]

private def actLeftAlg {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (M : ModuleCat.{u} A) (N : ModuleCat.{u} B) :
    A →ₐ[R] Module.End R (resMod (R := R) M ⊗[R] resMod (R := R) N) where
  toFun a := (lsmulR (R := R) M a).rTensor (resMod (R := R) N)
  map_one' := TensorProduct.ext' fun m n => congrArg (· ⊗ₜ[R] n) (one_smul A (show M from m))
  map_mul' a₁ a₂ := TensorProduct.ext' fun m n =>
    congrArg (· ⊗ₜ[R] n) (mul_smul a₁ a₂ (show M from m))
  map_zero' := TensorProduct.ext' fun m n => by
    change ((0 : A) • (show M from m)) ⊗ₜ[R] n = 0; rw [zero_smul, TensorProduct.zero_tmul]
  map_add' a₁ a₂ := TensorProduct.ext' fun m n => by
    change ((a₁ + a₂) • (show M from m)) ⊗ₜ[R] n =
      (a₁ • (show M from m)) ⊗ₜ[R] n + (a₂ • (show M from m)) ⊗ₜ[R] n
    rw [add_smul, TensorProduct.add_tmul]
  commutes' r := TensorProduct.ext' fun m n => by
    change (algebraMap R A r • (show M from m)) ⊗ₜ[R] n = r • (m ⊗ₜ[R] n)
    rw [TensorProduct.smul_tmul']; rfl

private def actRightAlg {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (M : ModuleCat.{u} A) (N : ModuleCat.{u} B) :
    B →ₐ[R] Module.End R (resMod (R := R) M ⊗[R] resMod (R := R) N) where
  toFun b := (lsmulR (R := R) N b).lTensor (resMod (R := R) M)
  map_one' := TensorProduct.ext' fun m n => congrArg (m ⊗ₜ[R] ·) (one_smul B (show N from n))
  map_mul' b₁ b₂ := TensorProduct.ext' fun m n =>
    congrArg (m ⊗ₜ[R] ·) (mul_smul b₁ b₂ (show N from n))
  map_zero' := TensorProduct.ext' fun m n => by
    change m ⊗ₜ[R] ((0 : B) • (show N from n)) = 0; rw [zero_smul, TensorProduct.tmul_zero]
  map_add' b₁ b₂ := TensorProduct.ext' fun m n => by
    change m ⊗ₜ[R] ((b₁ + b₂) • (show N from n)) =
      m ⊗ₜ[R] (b₁ • (show N from n)) + m ⊗ₜ[R] (b₂ • (show N from n))
    rw [add_smul, TensorProduct.tmul_add]
  commutes' r := TensorProduct.ext' fun m n => by
    change m ⊗ₜ[R] (algebraMap R B r • (show N from n)) = r • (m ⊗ₜ[R] n)
    rw [← TensorProduct.tmul_smul]; rfl

private def actTensorAlg {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (M : ModuleCat.{u} A) (N : ModuleCat.{u} B) :
    (A ⊗[R] B) →ₐ[R] Module.End R (resMod (R := R) M ⊗[R] resMod (R := R) N) :=
  Algebra.TensorProduct.lift (actLeftAlg M N) (actRightAlg M N) fun _ _ =>
    TensorProduct.ext' fun _ _ => rfl

private abbrev tensorCarrier {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (M : ModuleCat.{u} A) (N : ModuleCat.{u} B) : Type u :=
  resMod (R := R) M ⊗[R] resMod (R := R) N

private def tensorObj {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (M : ModuleCat.{u} A) (N : ModuleCat.{u} B) :
    ModuleCat.{u} (A ⊗[R] B) :=
  letI : Module (A ⊗[R] B) (tensorCarrier (R := R) M N) :=
    Module.compHom _ (actTensorAlg M N).toRingHom
  ModuleCat.of (A ⊗[R] B) (tensorCarrier (R := R) M N)

private def tensorLiftHom {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    {P : ModuleCat.{u} (A ⊗[R] B)}
    (φ : tensorCarrier (R := R) M N →+ P)
    (hφ : ∀ (t : A ⊗[R] B) (x : tensorCarrier (R := R) M N),
      φ (actTensorAlg M N t x) = t • φ x) :
    tensorObj (R := R) M N ⟶ P :=
  ModuleCat.homMk (AddCommGrpCat.ofHom φ) fun t => by
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
    exact (hφ t x).symm

private lemma tensorHom_ext {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    {P : ModuleCat.{u} (A ⊗[R] B)} {u w : tensorObj (R := R) M N ⟶ P}
    (h : ∀ (m : M) (n : N),
      u (show tensorObj (R := R) M N from (show resMod (R := R) M from m) ⊗ₜ[R]
        (show resMod (R := R) N from n)) =
      w (show tensorObj (R := R) M N from (show resMod (R := R) M from m) ⊗ₜ[R]
        (show resMod (R := R) N from n))) : u = w := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  change u x = w x
  have hx : ∀ z : tensorCarrier (R := R) M N,
      u (show tensorObj (R := R) M N from z) = w (show tensorObj (R := R) M N from z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact (u.hom.map_zero).trans (w.hom.map_zero).symm
    | tmul m n => exact h m n
    | add z₁ z₂ hz₁ hz₂ =>
      exact (u.hom.map_add z₁ z₂).trans (by rw [hz₁, hz₂]; exact (w.hom.map_add z₁ z₂).symm)
  exact hx x

private def tensorEval {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    {P : ModuleCat.{u} (A ⊗[R] B)} (u : tensorObj (R := R) M N ⟶ P) (m : M) (n : N) : P :=
  u (show tensorObj (R := R) M N from (show resMod (R := R) M from m) ⊗ₜ[R]
    (show resMod (R := R) N from n))

private lemma tensorLiftHom_apply_tmul {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    {P : ModuleCat.{u} (A ⊗[R] B)}
    (φ : tensorCarrier (R := R) M N →+ P) (hφ) (m : M) (n : N) :
    tensorEval (tensorLiftHom φ hφ) m n =
      φ ((show resMod (R := R) M from m) ⊗ₜ[R] (show resMod (R := R) N from n)) := rfl

private def tensorMap {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {M M' : ModuleCat.{u} A} {N N' : ModuleCat.{u} B}
    (f : M ⟶ M') (g : N ⟶ N') :
    tensorObj (R := R) M N ⟶ tensorObj (R := R) M' N' :=
  let fR : resMod (R := R) M →ₗ[R] resMod (R := R) M' :=
    ((ModuleCat.restrictScalars (algebraMap R A)).map f).hom
  let gR : resMod (R := R) N →ₗ[R] resMod (R := R) N' :=
    ((ModuleCat.restrictScalars (algebraMap R B)).map g).hom
  let φ : tensorCarrier (R := R) M N →ₗ[R] tensorCarrier (R := R) M' N' :=
    TensorProduct.map fR gR
  tensorLiftHom φ.toAddMonoidHom fun t x => by
    change φ (actTensorAlg M N t x) = actTensorAlg M' N' t (φ x)
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | tmul a b =>
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul m n =>
        change ((f (a • (show M from m)) : resMod (R := R) M') ⊗ₜ[R]
            (g (b • (show N from n)) : resMod (R := R) N')) =
          ((a • f (show M from m) : resMod (R := R) M') ⊗ₜ[R]
            (b • g (show N from n) : resMod (R := R) N'))
        have hf : f (a • (show M from m)) = a • f (show M from m) := f.hom.map_smul a _
        have hg : g (b • (show N from n)) = b • g (show N from n) := g.hom.map_smul b _
        exact congrArg₂ (· ⊗ₜ[R] ·) hf hg
      | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]
    | add t₁ t₂ ht₁ ht₂ => simp only [map_add, LinearMap.add_apply, ht₁, ht₂]

private lemma tensorMap_eval {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {M M' : ModuleCat.{u} A} {N N' : ModuleCat.{u} B}
    (f : M ⟶ M') (g : N ⟶ N') (m : M) (n : N) :
    tensorEval (tensorMap (R := R) f g) m n =
      (show tensorObj (R := R) M' N' from (show resMod (R := R) M' from f m) ⊗ₜ[R]
        (show resMod (R := R) N' from g n)) := rfl

private lemma tensorEval_comp {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {M M' : ModuleCat.{u} A} {N N' : ModuleCat.{u} B}
    {P : ModuleCat.{u} (A ⊗[R] B)}
    (f : M ⟶ M') (g : N ⟶ N') (u : tensorObj (R := R) M' N' ⟶ P) (m : M) (n : N) :
    tensorEval (tensorMap (R := R) f g ≫ u) m n = tensorEval u (f m) (g n) := rfl

private lemma tensorEval_add {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    {P : ModuleCat.{u} (A ⊗[R] B)} (u w : tensorObj (R := R) M N ⟶ P) (m : M) (n : N) :
    tensorEval (u + w) m n = tensorEval u m n + tensorEval w m n := rfl

private lemma tensorEval_smul {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    {P : ModuleCat.{u} (A ⊗[R] B)} (r : R) (u : tensorObj (R := R) M N ⟶ P) (m : M) (n : N) :
    tensorEval (r • u) m n = r • tensorEval u m n := rfl

private lemma tensorEval_tmul_left_add {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    {P : ModuleCat.{u} (A ⊗[R] B)} (u : tensorObj (R := R) M N ⟶ P) (m₁ m₂ : M) (n : N) :
    tensorEval u (m₁ + m₂) n = tensorEval u m₁ n + tensorEval u m₂ n := by
  change u (show tensorObj (R := R) M N from
      ((show resMod (R := R) M from m₁) + (show resMod (R := R) M from m₂)) ⊗ₜ[R]
      (show resMod (R := R) N from n)) = _
  rw [TensorProduct.add_tmul]
  exact u.hom.map_add _ _

private lemma tensorEval_tmul_right_add {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    {P : ModuleCat.{u} (A ⊗[R] B)} (u : tensorObj (R := R) M N ⟶ P) (m : M) (n₁ n₂ : N) :
    tensorEval u m (n₁ + n₂) = tensorEval u m n₁ + tensorEval u m n₂ := by
  change u (show tensorObj (R := R) M N from (show resMod (R := R) M from m) ⊗ₜ[R]
      ((show resMod (R := R) N from n₁) + (show resMod (R := R) N from n₂))) = _
  rw [TensorProduct.tmul_add]
  exact u.hom.map_add _ _

private lemma tensorEval_tmul_smul_left {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    {P : ModuleCat.{u} (A ⊗[R] B)} (u : tensorObj (R := R) M N ⟶ P) (a : A) (m : M) (n : N) :
    tensorEval u (a • m) n = (a ⊗ₜ[R] (1 : B)) • tensorEval u m n := by
  have h : actTensorAlg M N (a ⊗ₜ[R] (1 : B))
      ((show resMod (R := R) M from m) ⊗ₜ[R] (show resMod (R := R) N from n)) =
      (show resMod (R := R) M from a • m) ⊗ₜ[R] (show resMod (R := R) N from n) := by
    change (a • m) ⊗ₜ[R] ((1 : B) • n) = (a • m) ⊗ₜ[R] n
    rw [one_smul]
  exact (congrArg u h).symm.trans (u.hom.map_smul _ _)

private lemma tensorEval_tmul_smul_right {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    {P : ModuleCat.{u} (A ⊗[R] B)} (u : tensorObj (R := R) M N ⟶ P) (b : B) (m : M) (n : N) :
    tensorEval u m (b • n) = ((1 : A) ⊗ₜ[R] b) • tensorEval u m n := by
  have h : actTensorAlg M N ((1 : A) ⊗ₜ[R] b)
      ((show resMod (R := R) M from m) ⊗ₜ[R] (show resMod (R := R) N from n)) =
      (show resMod (R := R) M from m) ⊗ₜ[R] (show resMod (R := R) N from b • n) := by
    change ((1 : A) • m) ⊗ₜ[R] (b • n) = m ⊗ₜ[R] (b • n)
    rw [one_smul]
  exact (congrArg u h).symm.trans (u.hom.map_smul _ _)

private lemma tensorEval_tmul_rsmul_left {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    {P : ModuleCat.{u} (A ⊗[R] B)} (u : tensorObj (R := R) M N ⟶ P) (r : R) (m : M) (n : N) :
    tensorEval u (algebraMap R A r • m) n = r • tensorEval u m n := by
  rw [tensorEval_tmul_smul_left]
  change (algebraMap R A r ⊗ₜ[R] (1 : B)) • tensorEval u m n =
    algebraMap R (A ⊗[R] B) r • tensorEval u m n
  congr 1

private lemma tensorEval_tmul_rsmul_right {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    {P : ModuleCat.{u} (A ⊗[R] B)} (u : tensorObj (R := R) M N ⟶ P) (r : R) (m : M) (n : N) :
    tensorEval u m (algebraMap R B r • n) = r • tensorEval u m n := by
  rw [tensorEval_tmul_smul_right]
  change ((1 : A) ⊗ₜ[R] algebraMap R B r) • tensorEval u m n =
    algebraMap R (A ⊗[R] B) r • tensorEval u m n
  congr 1
  rw [Algebra.algebraMap_eq_smul_one (A := B), Algebra.algebraMap_eq_smul_one (A := A ⊗[R] B),
    Algebra.TensorProduct.one_def, TensorProduct.tmul_smul]

private def tensorFunctor (R A B : Type u) [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] : ModuleCat.{u} A × ModuleCat.{u} B ⥤ ModuleCat.{u} (A ⊗[R] B) where
  obj p := tensorObj (R := R) p.1 p.2
  map fg := tensorMap fg.1 fg.2
  map_id p := tensorHom_ext fun _ _ => rfl
  map_comp _ _ := tensorHom_ext fun _ _ => rfl

private def tensorResIso {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (M : ModuleCat.{u} A) (N : ModuleCat.{u} B) :
    (ModuleCat.restrictScalars (algebraMap R (A ⊗[R] B))).obj (tensorObj (R := R) M N) ≅
      ModuleCat.of R (tensorCarrier (R := R) M N) :=
  let abIso : (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).obj
      ((ModuleCat.restrictScalars (algebraMap R (A ⊗[R] B))).obj (tensorObj (R := R) M N)) ≅
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).obj
        (ModuleCat.of R (tensorCarrier (R := R) M N)) :=
    { hom := AddCommGrpCat.ofHom (AddMonoidHom.id (tensorCarrier (R := R) M N))
      inv := AddCommGrpCat.ofHom (AddMonoidHom.id (tensorCarrier (R := R) M N))
      hom_inv_id := rfl
      inv_hom_id := rfl }
  ModuleCat.isoMk abIso fun r => by
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
    let z : tensorCarrier (R := R) M N := x
    change r • z = actTensorAlg M N (algebraMap R (A ⊗[R] B) r) z
    exact (LinearMap.congr_fun (AlgHom.commutes (actTensorAlg M N) r) z).symm

private def tensorRegLinearEquiv {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] :
    tensorCarrier (R := R) (regMod A) (regMod B) ≃ₗ[R] (A ⊗[R] B) :=
  let eA : resMod (R := R) (regMod A) ≃ₗ[R] A :=
    { toFun := fun a => a
      invFun := fun a => a
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r a => show algebraMap R A r * (show A from a) = r • (show A from a) from
        (Algebra.smul_def r (show A from a)).symm }
  let eB : resMod (R := R) (regMod B) ≃ₗ[R] B :=
    { toFun := fun b => b
      invFun := fun b => b
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r b => show algebraMap R B r * (show B from b) = r • (show B from b) from
        (Algebra.smul_def r (show B from b)).symm }
  TensorProduct.congr eA eB

private def tensorRegIso {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] :
    tensorObj (R := R) (regMod A) (regMod B) ≅ regMod (A ⊗[R] B) :=
  let e := tensorRegLinearEquiv (R := R) (A := A) (B := B)
  let abIso : (forget₂ (ModuleCat.{u} (A ⊗[R] B)) AddCommGrpCat.{u}).obj
      (tensorObj (R := R) (regMod A) (regMod B)) ≅
      (forget₂ (ModuleCat.{u} (A ⊗[R] B)) AddCommGrpCat.{u}).obj (regMod (A ⊗[R] B)) :=
    { hom := AddCommGrpCat.ofHom e.toAddEquiv.toAddMonoidHom
      inv := AddCommGrpCat.ofHom e.symm.toAddEquiv.toAddMonoidHom
      hom_inv_id := by
        apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x; exact e.symm_apply_apply x
      inv_hom_id := by
        apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x; exact e.apply_symm_apply x }
  ModuleCat.isoMk abIso fun t => by
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
    let z : tensorCarrier (R := R) (regMod A) (regMod B) := x
    change t * e z = e (actTensorAlg (regMod A) (regMod B) t z)
    induction t using TensorProduct.induction_on with
    | zero => simp only [zero_mul, map_zero, LinearMap.zero_apply]
    | tmul a b =>
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero, mul_zero]
      | tmul x₁ x₂ =>
        change (a ⊗ₜ[R] b) * ((show A from x₁) ⊗ₜ[R] (show B from x₂)) =
          (a * (show A from x₁)) ⊗ₜ[R] (b * (show B from x₂))
        exact Algebra.TensorProduct.tmul_mul_tmul a _ b _
      | add x₁ x₂ hx₁ hx₂ => simp only [map_add, mul_add, hx₁, hx₂]
    | add t₁ t₂ ht₁ ht₂ => simp only [map_add, LinearMap.add_apply, add_mul, ht₁, ht₂]

private lemma tensorRegIso_hom_eval {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (a : A) (b : B) :
    tensorEval (tensorRegIso (R := R) (A := A) (B := B)).hom a b = a ⊗ₜ[R] b := rfl

private lemma tensorRegIso_hom_comp_rightMul {R A B : Type u} [CommRing R]
    [Ring A] [Algebra R A] [Ring B] [Algebra R B] (a : A) (b : B) :
    tensorMap (R := R) (rightMulHom a) (rightMulHom b) ≫
      (tensorRegIso (R := R) (A := A) (B := B)).hom =
      (tensorRegIso (R := R) (A := A) (B := B)).hom ≫ rightMulHom (a ⊗ₜ[R] b) :=
  tensorHom_ext fun x₁ x₂ => by
    change ((show A from x₁) * a) ⊗ₜ[R] ((show B from x₂) * b) =
      ((show A from x₁) ⊗ₜ[R] (show B from x₂)) * (a ⊗ₜ[R] b)
    exact (Algebra.TensorProduct.tmul_mul_tmul _ a _ b).symm

private abbrev resRightB {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (P : ModuleCat.{u} (A ⊗[R] B)) : ModuleCat.{u} B :=
  (ModuleCat.restrictScalars
    (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom).obj P

private def rightAdjLeftObj {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (N : ModuleCat.{u} B) (P : ModuleCat.{u} (A ⊗[R] B)) :
    ModuleCat.{u} A :=
  letI : Module A (N →ₗ[B] resRightB (R := R) (A := A) P) :=
    { smul := fun a φ =>
        { toFun := fun n => (a ⊗ₜ[R] (1 : B)) • φ n
          map_add' := fun n₁ n₂ => by rw [map_add, smul_add]
          map_smul' := fun b n => by
            change (a ⊗ₜ[R] (1 : B)) • φ (b • n) =
              ((1 : A) ⊗ₜ[R] b) • ((a ⊗ₜ[R] (1 : B)) • φ n)
            have hφ : φ (b • n) = ((1 : A) ⊗ₜ[R] b) • φ n := φ.map_smul b n
            rw [hφ, ← mul_smul, ← mul_smul]; congr 1
            simp [Algebra.TensorProduct.tmul_mul_tmul] }
      one_smul := fun φ => LinearMap.ext fun n => by
        change ((1 : A) ⊗ₜ[R] (1 : B)) • φ n = φ n
        exact one_smul (A ⊗[R] B) (φ n)
      mul_smul := fun a₁ a₂ φ => LinearMap.ext fun n => by
        change ((a₁ * a₂) ⊗ₜ[R] (1 : B)) • φ n =
          (a₁ ⊗ₜ[R] (1 : B)) • ((a₂ ⊗ₜ[R] (1 : B)) • φ n)
        rw [← mul_smul]; congr 1; simp [Algebra.TensorProduct.tmul_mul_tmul]
      smul_zero := fun _ => LinearMap.ext fun _ => smul_zero _
      smul_add := fun _ _ _ => LinearMap.ext fun _ => smul_add _ _ _
      add_smul := fun a₁ a₂ φ => LinearMap.ext fun n => by
        change ((a₁ + a₂) ⊗ₜ[R] (1 : B)) • φ n =
          (a₁ ⊗ₜ[R] (1 : B)) • φ n + (a₂ ⊗ₜ[R] (1 : B)) • φ n
        rw [TensorProduct.add_tmul, add_smul]
      zero_smul := fun φ => LinearMap.ext fun n => by
        change ((0 : A) ⊗ₜ[R] (1 : B)) • φ n = 0
        rw [TensorProduct.zero_tmul, zero_smul] }
  ModuleCat.of A (N →ₗ[B] resRightB (R := R) (A := A) P)

private def rightAdjLeftEval {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    {P : ModuleCat.{u} (A ⊗[R] B)}
    (χ : M ⟶ rightAdjLeftObj (R := R) N P) (m : M) (n : N) : P :=
  (show N →ₗ[B] resRightB (R := R) (A := A) P from χ m) n

private lemma rightAdjLeft_hom_ext {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    {P : ModuleCat.{u} (A ⊗[R] B)} {χ₁ χ₂ : M ⟶ rightAdjLeftObj (R := R) N P}
    (h : ∀ m n, rightAdjLeftEval χ₁ m n = rightAdjLeftEval χ₂ m n) : χ₁ = χ₂ := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
  exact LinearMap.ext fun n => h m n

private def rightAdjLeftMk {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    {P : ModuleCat.{u} (A ⊗[R] B)} (f : M → N → P)
    (haddR : ∀ m n₁ n₂, f m (n₁ + n₂) = f m n₁ + f m n₂)
    (hsmulR : ∀ m (b : B) n, f m (b • n) = ((1 : A) ⊗ₜ[R] b) • f m n)
    (haddL : ∀ m₁ m₂ n, f (m₁ + m₂) n = f m₁ n + f m₂ n)
    (hsmulL : ∀ (a : A) m n, f (a • m) n = (a ⊗ₜ[R] (1 : B)) • f m n) :
    M ⟶ rightAdjLeftObj (R := R) N P :=
  let toB (m : M) : N →ₗ[B] resRightB (R := R) (A := A) P :=
    { toFun := f m
      map_add' := haddR m
      map_smul' := hsmulR m }
  ModuleCat.homMk
    (AddCommGrpCat.ofHom
      { toFun := fun m => (show rightAdjLeftObj (R := R) N P from toB m)
        map_zero' := LinearMap.ext fun n => by
          change f 0 n = 0
          have h := haddL 0 0 n; rw [add_zero] at h
          exact add_left_cancel (h.symm.trans (add_zero _).symm)
        map_add' := fun m₁ m₂ => LinearMap.ext fun n => haddL m₁ m₂ n })
    fun a => by
      apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro m
      exact LinearMap.ext fun n => (hsmulL a m n).symm

private def rightAdjLeft {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (N : ModuleCat.{u} B) :
    ModuleCat.{u} (A ⊗[R] B) ⥤ ModuleCat.{u} A where
  obj P := rightAdjLeftObj (R := R) N P
  map {P Q} h :=
    rightAdjLeftMk
      (fun φ n => h ((show N →ₗ[B] resRightB (R := R) (A := A) P from φ) n))
      (fun φ n₁ n₂ => by
        let ψ : N →ₗ[B] resRightB (R := R) (A := A) P := φ
        have hadd : (show P from ψ (n₁ + n₂)) = (show P from ψ n₁) + (show P from ψ n₂) :=
          ψ.map_add n₁ n₂
        change h (show P from ψ (n₁ + n₂)) = h (show P from ψ n₁) + h (show P from ψ n₂)
        rw [hadd, h.hom.map_add])
      (fun φ b n => by
        let ψ : N →ₗ[B] resRightB (R := R) (A := A) P := φ
        have hψ : (show P from ψ (b • n)) = ((1 : A) ⊗ₜ[R] b) • (show P from ψ n) :=
          ψ.map_smul b n
        change h (show P from ψ (b • n)) = ((1 : A) ⊗ₜ[R] b) • h (show P from ψ n)
        rw [hψ, h.hom.map_smul])
      (fun φ₁ φ₂ n => by
        let ψ₁ : N →ₗ[B] resRightB (R := R) (A := A) P := φ₁
        let ψ₂ : N →ₗ[B] resRightB (R := R) (A := A) P := φ₂
        exact h.hom.map_add (ψ₁ n) (ψ₂ n))
      (fun a φ n => by
        let ψ : N →ₗ[B] resRightB (R := R) (A := A) P := φ
        exact h.hom.map_smul (a ⊗ₜ[R] (1 : B)) (ψ n))
  map_id _ := rightAdjLeft_hom_ext fun _ _ => rfl
  map_comp _ _ := rightAdjLeft_hom_ext fun _ _ => rfl

private lemma algMap_tmul_left {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (r : R) :
    algebraMap R A r ⊗ₜ[R] (1 : B) = algebraMap R (A ⊗[R] B) r := by
  rw [Algebra.algebraMap_eq_smul_one (A := A), Algebra.algebraMap_eq_smul_one (A := A ⊗[R] B),
    Algebra.TensorProduct.one_def]
  exact TensorProduct.smul_tmul' r (1 : A) (1 : B)

private lemma algMap_tmul_right {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (r : R) :
    (1 : A) ⊗ₜ[R] algebraMap R B r = algebraMap R (A ⊗[R] B) r := by
  rw [Algebra.algebraMap_eq_smul_one (A := B), Algebra.algebraMap_eq_smul_one (A := A ⊗[R] B),
    Algebra.TensorProduct.one_def, TensorProduct.tmul_smul]

private def adjSliceLeft {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (N : ModuleCat.{u} B) :
    sliceLeft (tensorFunctor R A B) N ⊣ rightAdjLeft (R := R) (A := A) N :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M P =>
        { toFun := fun ψ => by
            change M ⟶ rightAdjLeftObj (R := R) N P
            exact rightAdjLeftMk (fun m n => tensorEval ψ m n)
              (tensorEval_tmul_right_add ψ)
              (fun m b n => tensorEval_tmul_smul_right ψ b m n)
              (tensorEval_tmul_left_add ψ)
              (fun a m n => tensorEval_tmul_smul_left ψ a m n)
          invFun := fun χ => by
            change M ⟶ rightAdjLeftObj (R := R) N P at χ
            let f := rightAdjLeftEval χ
            let hsmulR (m : M) (b : B) (n : N) : f m (b • n) = ((1 : A) ⊗ₜ[R] b) • f m n :=
              (show N →ₗ[B] resRightB (R := R) (A := A) P from χ m).map_smul b n
            let hsmulL (a : A) (m : M) (n : N) : f (a • m) n = (a ⊗ₜ[R] (1 : B)) • f m n :=
              congrArg (fun φ : N →ₗ[B] resRightB (R := R) (A := A) P => φ n) (χ.hom.map_smul a m)
            let bl : resMod (R := R) M →ₗ[R] resMod (R := R) N →ₗ[R] resMod (R := R) P :=
              { toFun := fun m =>
                  { toFun := fun n => f (show M from m) (show N from n)
                    map_add' := fun n₁ n₂ =>
                      (show N →ₗ[B] resRightB (R := R) (A := A) P from χ (show M from m)).map_add n₁ n₂
                    map_smul' := fun r n => by
                      change f (show M from m) (algebraMap R B r • (show N from n)) =
                        algebraMap R (A ⊗[R] B) r • f (show M from m) (show N from n)
                      rw [hsmulR (show M from m) (algebraMap R B r) (show N from n), algMap_tmul_right] }
                map_add' := fun m₁ m₂ => LinearMap.ext fun n => by
                  change f ((show M from m₁) + (show M from m₂)) (show N from n) =
                    f (show M from m₁) (show N from n) + f (show M from m₂) (show N from n)
                  have h := χ.hom.map_add (show M from m₁) (show M from m₂)
                  exact congrArg (fun φ : N →ₗ[B] resRightB (R := R) (A := A) P => φ (show N from n)) h
                map_smul' := fun r m => LinearMap.ext fun n => by
                  change f (algebraMap R A r • (show M from m)) (show N from n) =
                    algebraMap R (A ⊗[R] B) r • f (show M from m) (show N from n)
                  rw [hsmulL (algebraMap R A r) (show M from m) (show N from n), algMap_tmul_left] }
            let φ := TensorProduct.lift bl
            exact tensorLiftHom φ.toAddMonoidHom fun t x => by
              change φ (actTensorAlg M N t x) = t • φ x
              induction t using TensorProduct.induction_on with
              | zero => simp only [map_zero, LinearMap.zero_apply, zero_smul]
              | tmul a b =>
                induction x using TensorProduct.induction_on with
                | zero => simp only [map_zero, smul_zero]
                | tmul m n =>
                  change f (a • (show M from m)) (b • (show N from n)) =
                    (a ⊗ₜ[R] b) • f (show M from m) (show N from n)
                  rw [hsmulL a (show M from m) (b • (show N from n)),
                    hsmulR (show M from m) b (show N from n), ← mul_smul]
                  congr 1; simp [Algebra.TensorProduct.tmul_mul_tmul]
                | add x₁ x₂ hx₁ hx₂ => simp only [map_add, smul_add, hx₁, hx₂]
              | add t₁ t₂ ht₁ ht₂ => simp only [map_add, LinearMap.add_apply, add_smul, ht₁, ht₂]
          left_inv := fun _ => tensorHom_ext fun _ _ => rfl
          right_inv := fun _ => rightAdjLeft_hom_ext fun _ _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => tensorHom_ext fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rightAdjLeft_hom_ext fun _ _ => rfl }

private abbrev resLeftA {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (P : ModuleCat.{u} (A ⊗[R] B)) : ModuleCat.{u} A :=
  (ModuleCat.restrictScalars
    (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := B)).toRingHom).obj P

private def rightAdjRightObj {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (M : ModuleCat.{u} A) (P : ModuleCat.{u} (A ⊗[R] B)) :
    ModuleCat.{u} B :=
  letI : Module B (M →ₗ[A] resLeftA (R := R) (B := B) P) :=
    { smul := fun b φ =>
        { toFun := fun m => ((1 : A) ⊗ₜ[R] b) • φ m
          map_add' := fun m₁ m₂ => by rw [map_add, smul_add]
          map_smul' := fun a m => by
            change ((1 : A) ⊗ₜ[R] b) • φ (a • m) =
              (a ⊗ₜ[R] (1 : B)) • (((1 : A) ⊗ₜ[R] b) • φ m)
            have hφ : φ (a • m) = (a ⊗ₜ[R] (1 : B)) • φ m := φ.map_smul a m
            rw [hφ, ← mul_smul, ← mul_smul]; congr 1
            simp [Algebra.TensorProduct.tmul_mul_tmul] }
      one_smul := fun φ => LinearMap.ext fun m => by
        change ((1 : A) ⊗ₜ[R] (1 : B)) • φ m = φ m
        exact one_smul (A ⊗[R] B) (φ m)
      mul_smul := fun b₁ b₂ φ => LinearMap.ext fun m => by
        change ((1 : A) ⊗ₜ[R] (b₁ * b₂)) • φ m =
          ((1 : A) ⊗ₜ[R] b₁) • (((1 : A) ⊗ₜ[R] b₂) • φ m)
        rw [← mul_smul]; congr 1; simp [Algebra.TensorProduct.tmul_mul_tmul]
      smul_zero := fun _ => LinearMap.ext fun _ => smul_zero _
      smul_add := fun _ _ _ => LinearMap.ext fun _ => smul_add _ _ _
      add_smul := fun b₁ b₂ φ => LinearMap.ext fun m => by
        change ((1 : A) ⊗ₜ[R] (b₁ + b₂)) • φ m =
          ((1 : A) ⊗ₜ[R] b₁) • φ m + ((1 : A) ⊗ₜ[R] b₂) • φ m
        rw [TensorProduct.tmul_add, add_smul]
      zero_smul := fun φ => LinearMap.ext fun m => by
        change ((1 : A) ⊗ₜ[R] (0 : B)) • φ m = 0
        rw [TensorProduct.tmul_zero, zero_smul] }
  ModuleCat.of B (M →ₗ[A] resLeftA (R := R) (B := B) P)

private def rightAdjRightEval {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    {P : ModuleCat.{u} (A ⊗[R] B)}
    (χ : N ⟶ rightAdjRightObj (R := R) M P) (n : N) (m : M) : P :=
  (show M →ₗ[A] resLeftA (R := R) (B := B) P from χ n) m

private lemma rightAdjRight_hom_ext {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    {P : ModuleCat.{u} (A ⊗[R] B)} {χ₁ χ₂ : N ⟶ rightAdjRightObj (R := R) M P}
    (h : ∀ n m, rightAdjRightEval χ₁ n m = rightAdjRightEval χ₂ n m) : χ₁ = χ₂ := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro n
  exact LinearMap.ext fun m => h n m

private def rightAdjRightMk {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    {P : ModuleCat.{u} (A ⊗[R] B)} (f : N → M → P)
    (haddL : ∀ n m₁ m₂, f n (m₁ + m₂) = f n m₁ + f n m₂)
    (hsmulL : ∀ n (a : A) m, f n (a • m) = (a ⊗ₜ[R] (1 : B)) • f n m)
    (haddR : ∀ n₁ n₂ m, f (n₁ + n₂) m = f n₁ m + f n₂ m)
    (hsmulR : ∀ (b : B) n m, f (b • n) m = ((1 : A) ⊗ₜ[R] b) • f n m) :
    N ⟶ rightAdjRightObj (R := R) M P :=
  let toA (n : N) : M →ₗ[A] resLeftA (R := R) (B := B) P :=
    { toFun := f n
      map_add' := haddL n
      map_smul' := hsmulL n }
  ModuleCat.homMk
    (AddCommGrpCat.ofHom
      { toFun := fun n => (show rightAdjRightObj (R := R) M P from toA n)
        map_zero' := LinearMap.ext fun m => by
          change f 0 m = 0
          have h := haddR 0 0 m; rw [add_zero] at h
          exact add_left_cancel (h.symm.trans (add_zero _).symm)
        map_add' := fun n₁ n₂ => LinearMap.ext fun m => haddR n₁ n₂ m })
    fun b => by
      apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro n
      exact LinearMap.ext fun m => (hsmulR b n m).symm

private def rightAdjRight {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (M : ModuleCat.{u} A) :
    ModuleCat.{u} (A ⊗[R] B) ⥤ ModuleCat.{u} B where
  obj P := rightAdjRightObj (R := R) M P
  map {P Q} h :=
    rightAdjRightMk
      (fun φ m => h ((show M →ₗ[A] resLeftA (R := R) (B := B) P from φ) m))
      (fun φ m₁ m₂ => by
        let ψ : M →ₗ[A] resLeftA (R := R) (B := B) P := φ
        have hadd : (show P from ψ (m₁ + m₂)) = (show P from ψ m₁) + (show P from ψ m₂) :=
          ψ.map_add m₁ m₂
        change h (show P from ψ (m₁ + m₂)) = h (show P from ψ m₁) + h (show P from ψ m₂)
        rw [hadd, h.hom.map_add])
      (fun φ a m => by
        let ψ : M →ₗ[A] resLeftA (R := R) (B := B) P := φ
        have hψ : (show P from ψ (a • m)) = (a ⊗ₜ[R] (1 : B)) • (show P from ψ m) :=
          ψ.map_smul a m
        change h (show P from ψ (a • m)) = (a ⊗ₜ[R] (1 : B)) • h (show P from ψ m)
        rw [hψ, h.hom.map_smul])
      (fun φ₁ φ₂ m => by
        let ψ₁ : M →ₗ[A] resLeftA (R := R) (B := B) P := φ₁
        let ψ₂ : M →ₗ[A] resLeftA (R := R) (B := B) P := φ₂
        exact h.hom.map_add (ψ₁ m) (ψ₂ m))
      (fun b φ m => by
        let ψ : M →ₗ[A] resLeftA (R := R) (B := B) P := φ
        exact h.hom.map_smul ((1 : A) ⊗ₜ[R] b) (ψ m))
  map_id _ := rightAdjRight_hom_ext fun _ _ => rfl
  map_comp _ _ := rightAdjRight_hom_ext fun _ _ => rfl

private def adjSliceRight {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (M : ModuleCat.{u} A) :
    sliceRight (tensorFunctor R A B) M ⊣ rightAdjRight (R := R) (B := B) M :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun N P =>
        { toFun := fun ψ => by
            change N ⟶ rightAdjRightObj (R := R) M P
            exact rightAdjRightMk (fun n m => tensorEval ψ m n)
              (fun n m₁ m₂ => tensorEval_tmul_left_add ψ m₁ m₂ n)
              (fun n a m => tensorEval_tmul_smul_left ψ a m n)
              (fun n₁ n₂ m => tensorEval_tmul_right_add ψ m n₁ n₂)
              (fun b n m => tensorEval_tmul_smul_right ψ b m n)
          invFun := fun χ => by
            change N ⟶ rightAdjRightObj (R := R) M P at χ
            let f := rightAdjRightEval χ
            let hsmulL (n : N) (a : A) (m : M) : f n (a • m) = (a ⊗ₜ[R] (1 : B)) • f n m :=
              (show M →ₗ[A] resLeftA (R := R) (B := B) P from χ n).map_smul a m
            let hsmulR (b : B) (n : N) (m : M) : f (b • n) m = ((1 : A) ⊗ₜ[R] b) • f n m :=
              congrArg (fun φ : M →ₗ[A] resLeftA (R := R) (B := B) P => φ m) (χ.hom.map_smul b n)
            let bl : resMod (R := R) M →ₗ[R] resMod (R := R) N →ₗ[R] resMod (R := R) P :=
              { toFun := fun m =>
                  { toFun := fun n => f (show N from n) (show M from m)
                    map_add' := fun n₁ n₂ => by
                      have h := χ.hom.map_add (show N from n₁) (show N from n₂)
                      exact congrArg (fun φ : M →ₗ[A] resLeftA (R := R) (B := B) P => φ (show M from m)) h
                    map_smul' := fun r n => by
                      change f (algebraMap R B r • (show N from n)) (show M from m) =
                        algebraMap R (A ⊗[R] B) r • f (show N from n) (show M from m)
                      rw [hsmulR (algebraMap R B r) (show N from n) (show M from m), algMap_tmul_right] }
                map_add' := fun m₁ m₂ => LinearMap.ext fun n =>
                  (show M →ₗ[A] resLeftA (R := R) (B := B) P from χ (show N from n)).map_add m₁ m₂
                map_smul' := fun r m => LinearMap.ext fun n => by
                  change f (show N from n) (algebraMap R A r • (show M from m)) =
                    algebraMap R (A ⊗[R] B) r • f (show N from n) (show M from m)
                  rw [hsmulL (show N from n) (algebraMap R A r) (show M from m), algMap_tmul_left] }
            let φ := TensorProduct.lift bl
            exact tensorLiftHom φ.toAddMonoidHom fun t x => by
              change φ (actTensorAlg M N t x) = t • φ x
              induction t using TensorProduct.induction_on with
              | zero => simp only [map_zero, LinearMap.zero_apply, zero_smul]
              | tmul a b =>
                induction x using TensorProduct.induction_on with
                | zero => simp only [map_zero, smul_zero]
                | tmul m n =>
                  change f (b • (show N from n)) (a • (show M from m)) =
                    (a ⊗ₜ[R] b) • f (show N from n) (show M from m)
                  rw [hsmulR b (show N from n) (a • (show M from m)),
                    hsmulL (show N from n) a (show M from m), ← mul_smul]
                  congr 1; simp [Algebra.TensorProduct.tmul_mul_tmul]
                | add x₁ x₂ hx₁ hx₂ => simp only [map_add, smul_add, hx₁, hx₂]
              | add t₁ t₂ ht₁ ht₂ => simp only [map_add, LinearMap.add_apply, add_smul, ht₁, ht₂]
          left_inv := fun _ => tensorHom_ext fun _ _ => rfl
          right_inv := fun _ => rightAdjRight_hom_ext fun _ _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => tensorHom_ext fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rightAdjRight_hom_ext fun _ _ => rfl }

private def tensorBilin (R A B : Type u) [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] :
    Bilin R (ModuleCat.{u} A) (ModuleCat.{u} B) (ModuleCat.{u} (A ⊗[R] B)) where
  functor := tensorFunctor R A B
  additiveLeft N :=
    { map_add := fun {M₁ M₂} f₁ f₂ => tensorHom_ext fun m n =>
        tensorEval_tmul_left_add (𝟙 (tensorObj M₂ N)) (f₁ m) (f₂ m) n }
  linearLeft N :=
    { map_smul := fun {M₁ M₂} f r => tensorHom_ext fun m n =>
        tensorEval_tmul_rsmul_left (𝟙 (tensorObj M₂ N)) r (f m) n }
  preservesColimitsLeft N := (adjSliceLeft (R := R) (A := A) N).leftAdjoint_preservesColimits
  additiveRight M :=
    { map_add := fun {N₁ N₂} g₁ g₂ => tensorHom_ext fun m n =>
        tensorEval_tmul_right_add (𝟙 (tensorObj M N₂)) m (g₁ n) (g₂ n) }
  linearRight M :=
    { map_smul := fun {N₁ N₂} g r => tensorHom_ext fun m n =>
        tensorEval_tmul_rsmul_right (𝟙 (tensorObj M N₂)) r m (g n) }
  preservesColimitsRight M := (adjSliceRight (R := R) (B := B) M).leftAdjoint_preservesColimits

private abbrev RelIdx {C : Type u} [Ring C] (M : ModuleCat.{u} C) := (M × M) ⊕ (C × M)

private def presMap1 {C : Type u} [Ring C] (M : ModuleCat.{u} C) :
    ∐ (fun _ : RelIdx M => regMod C) ⟶ ∐ (fun _ : M => regMod C) :=
  Limits.Sigma.desc fun i =>
    match i with
    | Sum.inl (m₁, m₂) => Sigma.ι (fun _ : M => regMod C) (m₁ + m₂)
    | Sum.inr (c, m) => Sigma.ι (fun _ : M => regMod C) (c • m)

private def presMap2 {C : Type u} [Ring C] (M : ModuleCat.{u} C) :
    ∐ (fun _ : RelIdx M => regMod C) ⟶ ∐ (fun _ : M => regMod C) :=
  Limits.Sigma.desc fun i =>
    match i with
    | Sum.inl (m₁, m₂) =>
        Sigma.ι (fun _ : M => regMod C) m₁ + Sigma.ι (fun _ : M => regMod C) m₂
    | Sum.inr (c, m) =>
        rightMulHom c ≫ Sigma.ι (fun _ : M => regMod C) m

private def presPi {C : Type u} [Ring C] (M : ModuleCat.{u} C) :
    ∐ (fun _ : M => regMod C) ⟶ M :=
  Limits.Sigma.desc fun m => leftMulHom M m

private lemma pres_cond {C : Type u} [Ring C] (M : ModuleCat.{u} C) :
    presMap1 M ≫ presPi M = presMap2 M ≫ presPi M := by
  apply Limits.Sigma.hom_ext; intro i
  cases i with
  | inl p => rcases p with ⟨m₁, m₂⟩; simp [presMap1, presMap2, presPi, leftMulHom_add]
  | inr p => rcases p with ⟨c, m⟩; simp [presMap1, presMap2, presPi, leftMulHom_smul]

private def presCofork {C : Type u} [Ring C] (M : ModuleCat.{u} C) :
    Cofork (presMap1 M) (presMap2 M) :=
  Cofork.ofπ (presPi M) (pres_cond M)

private def presIsColimit {C : Type u} [Ring C] (M : ModuleCat.{u} C) :
    IsColimit (presCofork M) :=
  Cofork.IsColimit.mk' (presCofork M) fun s =>
    let ι := fun m : M => Sigma.ι (fun _ : M => regMod C) m
    let d : M ⟶ s.pt :=
      ModuleCat.ofHom
        { toFun := fun m => (ι m ≫ s.π) (1 : C)
          map_add' := fun m₁ m₂ => by
            have h' := congrArg (fun k => k (1 : C))
              (Sigma.ι (fun _ : RelIdx M => regMod C) (Sum.inl (m₁, m₂)) ≫= s.condition)
            simpa [presMap1, presMap2, ι] using h'
          map_smul' := fun c m => by
            have hstep : ι (c • m) ≫ s.π = rightMulHom c ≫ ι m ≫ s.π := by
              have hc := Sigma.ι (fun _ : RelIdx M => regMod C) (Sum.inr (c, m)) ≫= s.condition
              change (Sigma.ι (fun _ : RelIdx M => regMod C) (Sum.inr (c, m)) ≫ presMap1 M) ≫ s.π =
                (Sigma.ι (fun _ : RelIdx M => regMod C) (Sum.inr (c, m)) ≫ presMap2 M) ≫ s.π at hc
              dsimp only [presMap1, presMap2] at hc
              simp only [Sigma.ι_desc, Category.assoc] at hc
              exact hc
            have h1 : (ι (c • m) ≫ s.π) (1 : C) = (ι m ≫ s.π) c := by
              have hval := congrArg (fun k => k (1 : C)) hstep
              change (ι (c • m) ≫ s.π) (1 : C) = (ι m ≫ s.π) ((1 : C) * c) at hval
              rwa [one_mul] at hval
            have h2 : (ι m ≫ s.π) c = c • (ι m ≫ s.π) (1 : C) := by
              simpa [mul_one] using (ι m ≫ s.π).hom.map_smul c (1 : C)
            exact h1.trans h2 }
    ⟨d,
      by
        apply Limits.Sigma.hom_ext; intro m
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        have hstep : ι (x • m) ≫ s.π = rightMulHom x ≫ ι m ≫ s.π := by
          have hc := Sigma.ι (fun _ : RelIdx M => regMod C) (Sum.inr (x, m)) ≫= s.condition
          change (Sigma.ι (fun _ : RelIdx M => regMod C) (Sum.inr (x, m)) ≫ presMap1 M) ≫ s.π =
            (Sigma.ι (fun _ : RelIdx M => regMod C) (Sum.inr (x, m)) ≫ presMap2 M) ≫ s.π at hc
          dsimp only [presMap1, presMap2] at hc
          simp only [Sigma.ι_desc, Category.assoc] at hc
          exact hc
        have hval := congrArg (fun k => k (1 : C)) hstep
        have hval' : (ι (x • m) ≫ s.π) (1 : C) = (ι m ≫ s.π) ((1 : C) * x) := hval
        rw [one_mul] at hval'
        have hL : (Sigma.ι (fun _ : M => regMod C) m ≫ (presCofork M).π ≫ d) x =
            (ι (x • m) ≫ s.π) (1 : C) := by
          have h1 : Sigma.ι (fun _ : M => regMod C) m ≫ (presCofork M).π = leftMulHom M m :=
            Sigma.ι_desc (fun m => leftMulHom M m) m
          have h2 : (Sigma.ι (fun _ : M => regMod C) m ≫ (presCofork M).π ≫ d) x =
              d ((Sigma.ι (fun _ : M => regMod C) m ≫ (presCofork M).π) x) := rfl
          rw [h2, h1]; rfl
        have hR : (Sigma.ι (fun _ : M => regMod C) m ≫ s.π) x = (ι m ≫ s.π) x := rfl
        exact hL.trans (hval'.trans hR.symm),
      by
        intro g hg
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
        have h1 := congrArg (fun k => k (1 : C)) (ι m ≫= hg)
        have hL : (ι m ≫ (presCofork M).π ≫ g) (1 : C) = g m := by
          have h0 : ι m ≫ (presCofork M).π = leftMulHom M m :=
            Sigma.ι_desc (fun m => leftMulHom M m) m
          have h2 : (ι m ≫ (presCofork M).π ≫ g) (1 : C) = g ((ι m ≫ (presCofork M).π) (1 : C)) :=
            rfl
          rw [h2, h0]
          exact congrArg g (one_smul C (show M from m))
        exact hL.symm.trans h1⟩

private lemma mapCofork_hom_ext {C : Type u} [Ring C] {E : Type v} [Category.{u} E]
    (H : ModuleCat.{u} C ⥤ E) (M : ModuleCat.{u} C)
    (hc : IsColimit (H.mapCocone (presCofork M)))
    {Z : E} {u w : H.obj M ⟶ Z}
    (h : H.map (presPi M) ≫ u = H.map (presPi M) ≫ w) : u = w := by
  apply hc.hom_ext; intro j
  cases j with
  | zero =>
    change H.map (presMap1 M ≫ presPi M) ≫ u = H.map (presMap1 M ≫ presPi M) ≫ w
    rw [H.map_comp, Category.assoc, Category.assoc, h]
  | one => exact h

private def mapCoforkCocone {C : Type u} [Ring C] {E : Type v} [Category.{u} E]
    (H : ModuleCat.{u} C ⥤ E) (M : ModuleCat.{u} C) {Z : E}
    (π : H.obj (∐ fun _ : M => regMod C) ⟶ Z)
    (hw : H.map (presMap1 M) ≫ π = H.map (presMap2 M) ≫ π) :
    Cocone (parallelPair (presMap1 M) (presMap2 M) ⋙ H) where
  pt := Z
  ι :=
    { app := fun
        | WalkingParallelPair.zero => H.map (presMap1 M) ≫ π
        | WalkingParallelPair.one => π
      naturality := fun
        | WalkingParallelPair.zero, WalkingParallelPair.zero, WalkingParallelPairHom.id _ => by
          simp
        | WalkingParallelPair.one, WalkingParallelPair.one, WalkingParallelPairHom.id _ => by
          simp
        | WalkingParallelPair.zero, WalkingParallelPair.one, WalkingParallelPairHom.left => by
          simp
        | WalkingParallelPair.zero, WalkingParallelPair.one, WalkingParallelPairHom.right => by
          simpa using hw.symm }

private def mapCofanCocone {C : Type u} [Ring C] {E : Type v} [Category.{u} E]
    (H : ModuleCat.{u} C ⥤ E) {I : Type u} {Z : E}
    (f : I → (H.obj (regMod C) ⟶ Z)) :
    Cocone (Discrete.functor (fun _ : I => regMod C) ⋙ H) where
  pt := Z
  ι :=
    { app := fun j => f j.as
      naturality := fun j₁ j₂ g => by
        rcases j₁ with ⟨a⟩; rcases j₂ with ⟨b⟩
        have h : a = b := Discrete.eq_of_hom g
        subst h; simp }

private lemma mapCofork_desc_fac {C : Type u} [Ring C] {E : Type v} [Category.{u} E]
    (H : ModuleCat.{u} C ⥤ E) (M : ModuleCat.{u} C)
    (hc : IsColimit (H.mapCocone (presCofork M)))
    {Z : E} (π : H.obj (∐ fun _ : M => regMod C) ⟶ Z)
    (hw : H.map (presMap1 M) ≫ π = H.map (presMap2 M) ≫ π) :
    H.map (presPi M) ≫ hc.desc (mapCoforkCocone H M π hw) = π :=
  hc.fac (mapCoforkCocone H M π hw) WalkingParallelPair.one

private lemma mapCoprod_hom_ext {C : Type u} [Ring C] {E : Type v} [Category.{u} E]
    (H : ModuleCat.{u} C ⥤ E) {I : Type u}
    (hc : IsColimit (H.mapCocone (Cofan.mk (∐ fun _ : I => regMod C)
      (Sigma.ι (fun _ : I => regMod C)))))
    {Z : E} {u w : H.obj (∐ fun _ : I => regMod C) ⟶ Z}
    (h : ∀ i : I, H.map (Sigma.ι (fun _ : I => regMod C) i) ≫ u =
      H.map (Sigma.ι (fun _ : I => regMod C) i) ≫ w) : u = w := by
  apply hc.hom_ext; intro j; exact h j.as

private lemma natTrans_eq_of_app_reg {R C : Type u} [CommRing R] [Ring C] [Algebra R C]
    {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E]
    {H₁ H₂ : LinCocont R (ModuleCat.{u} C) E} {α β : H₁.functor ⟶ H₂.functor}
    (h : α.app (regMod C) = β.app (regMod C)) : α = β := by
  letI := H₁.preservesColimits
  apply NatTrans.ext; funext M
  have hc1 := isColimitOfPreserves H₁.functor (presIsColimit M)
  have hcop1 := isColimitOfPreserves H₁.functor (coproductIsCoproduct (fun _ : M => regMod C))
  apply mapCofork_hom_ext H₁.functor M hc1
  apply mapCoprod_hom_ext H₁.functor hcop1
  intro m
  have hm (γ : H₁.functor ⟶ H₂.functor) :
      H₁.functor.map (Sigma.ι (fun _ : M => regMod C) m) ≫
        H₁.functor.map (presPi M) ≫ γ.app M =
      γ.app (regMod C) ≫ H₂.functor.map (leftMulHom M m) := by
    rw [← Category.assoc, ← H₁.functor.map_comp, presPi, Sigma.ι_desc, γ.naturality]
  rw [hm α, hm β, h]

private lemma isIso_coprod_app {R C : Type u} [CommRing R] [Ring C] [Algebra R C]
    {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E]
    {H₁ H₂ : LinCocont R (ModuleCat.{u} C) E} (α : H₁.functor ⟶ H₂.functor)
    (h : IsIso (α.app (regMod C))) (I : Type u) :
    IsIso (α.app (∐ fun _ : I => regMod C)) := by
  letI := H₁.preservesColimits
  letI := H₂.preservesColimits
  have hcop1 := isColimitOfPreserves H₁.functor (coproductIsCoproduct (fun _ : I => regMod C))
  have hcop2 := isColimitOfPreserves H₂.functor (coproductIsCoproduct (fun _ : I => regMod C))
  let s := mapCofanCocone H₂.functor fun i : I =>
    inv (α.app (regMod C)) ≫ H₁.functor.map (Sigma.ι (fun _ : I => regMod C) i)
  let invCop : H₂.functor.obj (∐ fun _ : I => regMod C) ⟶
      H₁.functor.obj (∐ fun _ : I => regMod C) := hcop2.desc s
  have hfac : ∀ i : I, H₂.functor.map (Sigma.ι (fun _ : I => regMod C) i) ≫ invCop =
      inv (α.app (regMod C)) ≫ H₁.functor.map (Sigma.ι (fun _ : I => regMod C) i) := fun i =>
    hcop2.fac s ⟨i⟩
  exact ⟨invCop,
    mapCoprod_hom_ext H₁.functor hcop1 fun i => by
      rw [Category.comp_id, ← Category.assoc, α.naturality, Category.assoc, hfac i,
        ← Category.assoc, IsIso.hom_inv_id, Category.id_comp],
    mapCoprod_hom_ext H₂.functor hcop2 fun i => by
      rw [Category.comp_id, ← Category.assoc, hfac i, Category.assoc, α.naturality,
        ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]⟩

private lemma isIso_of_app_reg {R C : Type u} [CommRing R] [Ring C] [Algebra R C]
    {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E]
    {H₁ H₂ : LinCocont R (ModuleCat.{u} C) E} (α : H₁.functor ⟶ H₂.functor)
    (h : IsIso (α.app (regMod C))) : IsIso α := by
  letI := H₁.preservesColimits
  letI := H₂.preservesColimits
  haveI : ∀ M : ModuleCat.{u} C, IsIso (α.app M) := fun M => by
    haveI := isIso_coprod_app α h M
    haveI := isIso_coprod_app α h (RelIdx M)
    have hcf1 := isColimitOfPreserves H₁.functor (presIsColimit M)
    have hcf2 := isColimitOfPreserves H₂.functor (presIsColimit M)
    have hnat_inv (p : (∐ fun _ : RelIdx M => regMod C) ⟶ (∐ fun _ : M => regMod C)) :
        H₂.functor.map p ≫ inv (α.app (∐ fun _ : M => regMod C)) =
        inv (α.app (∐ fun _ : RelIdx M => regMod C)) ≫ H₁.functor.map p := by
      rw [← cancel_epi (α.app (∐ fun _ : RelIdx M => regMod C)),
        ← cancel_mono (α.app (∐ fun _ : M => regMod C))]
      calc (α.app _ ≫ H₂.functor.map p ≫ inv (α.app _)) ≫ α.app _
        _ = (α.app _ ≫ H₂.functor.map p) ≫ (inv (α.app _) ≫ α.app _) := by
            simp only [Category.assoc]
        _ = H₁.functor.map p ≫ α.app _ := by
            rw [IsIso.inv_hom_id, Category.comp_id, α.naturality p]
        _ = (α.app _ ≫ inv (α.app _)) ≫ H₁.functor.map p ≫ α.app _ := by
            rw [IsIso.hom_inv_id, Category.id_comp]
        _ = (α.app _ ≫ inv (α.app _) ≫ H₁.functor.map p) ≫ α.app _ := by
            simp only [Category.assoc]
    let π : H₂.functor.obj (∐ fun _ : M => regMod C) ⟶ H₁.functor.obj M :=
      inv (α.app (∐ fun _ : M => regMod C)) ≫ H₁.functor.map (presPi M)
    have hw : H₂.functor.map (presMap1 M) ≫ π = H₂.functor.map (presMap2 M) ≫ π := by
      dsimp only [π]
      rw [← Category.assoc, hnat_inv (presMap1 M), Category.assoc, ← H₁.functor.map_comp,
        pres_cond M, H₁.functor.map_comp, ← Category.assoc, ← hnat_inv (presMap2 M), Category.assoc]
    let invM : H₂.functor.obj M ⟶ H₁.functor.obj M :=
      hcf2.desc (mapCoforkCocone H₂.functor M π hw)
    have hfac : H₂.functor.map (presPi M) ≫ invM = π :=
      mapCofork_desc_fac H₂.functor M hcf2 π hw
    exact ⟨invM,
      mapCofork_hom_ext H₁.functor M hcf1 (by
        rw [Category.comp_id, ← Category.assoc, α.naturality, Category.assoc, hfac]; simp [π]),
      mapCofork_hom_ext H₂.functor M hcf2 (by
        rw [Category.comp_id, ← Category.assoc, hfac]; simp [π, α.naturality])⟩
  exact NatIso.isIso_of_isIso_app α

private def liftNatTrans {R C : Type u} [CommRing R] [Ring C] [Algebra R C]
    {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E]
    (H₁ H₂ : LinCocont R (ModuleCat.{u} C) E)
    (f : H₁.functor.obj (regMod C) ⟶ H₂.functor.obj (regMod C))
    (hf : ∀ c : C, H₁.functor.map (rightMulHom c) ≫ f = f ≫ H₂.functor.map (rightMulHom c)) :
    { α : H₁.functor ⟶ H₂.functor // α.app (regMod C) = f } :=
  let mkApp (M : ModuleCat.{u} C) :
      { g : H₁.functor.obj M ⟶ H₂.functor.obj M //
          ∀ m : M, H₁.functor.map (leftMulHom M m) ≫ g = f ≫ H₂.functor.map (leftMulHom M m) } :=
    letI := H₁.preservesColimits
    letI := H₁.additive
    letI := H₂.additive
    let hcop1 := isColimitOfPreserves H₁.functor (coproductIsCoproduct (fun _ : M => regMod C))
    let hcopR1 := isColimitOfPreserves H₁.functor
      (coproductIsCoproduct (fun _ : RelIdx M => regMod C))
    let hcf1 := isColimitOfPreserves H₁.functor (presIsColimit M)
    let s := mapCofanCocone H₁.functor fun m : M => f ≫ H₂.functor.map (leftMulHom M m)
    let π : H₁.functor.obj (∐ fun _ : M => regMod C) ⟶ H₂.functor.obj M := hcop1.desc s
    have hfac : ∀ m : M, H₁.functor.map (Sigma.ι (fun _ : M => regMod C) m) ≫ π =
        f ≫ H₂.functor.map (leftMulHom M m) := fun m => hcop1.fac s ⟨m⟩
    have hw : H₁.functor.map (presMap1 M) ≫ π = H₁.functor.map (presMap2 M) ≫ π :=
      mapCoprod_hom_ext H₁.functor hcopR1 fun i => by
        rw [← Category.assoc, ← Category.assoc, ← H₁.functor.map_comp, ← H₁.functor.map_comp]
        cases i with
        | inl p =>
          rcases p with ⟨m₁, m₂⟩
          simp only [presMap1, presMap2, Sigma.ι_desc, Functor.map_add, Preadditive.add_comp,
            hfac, leftMulHom_add, Preadditive.comp_add]
        | inr p =>
          rcases p with ⟨c, m⟩
          simp only [presMap1, presMap2, Sigma.ι_desc, H₁.functor.map_comp, Category.assoc,
            hfac, leftMulHom_smul, H₂.functor.map_comp]
          rw [← Category.assoc (H₁.functor.map (rightMulHom c)) f, hf c, Category.assoc]
    ⟨hcf1.desc (mapCoforkCocone H₁.functor M π hw), fun m => by
      have h1 : H₁.functor.map (presPi M) ≫ hcf1.desc (mapCoforkCocone H₁.functor M π hw) = π :=
        mapCofork_desc_fac H₁.functor M hcf1 π hw
      have h2 := H₁.functor.map (Sigma.ι (fun _ : M => regMod C) m) ≫= h1
      have h2' : (H₁.functor.map (Sigma.ι (fun _ : M => regMod C) m) ≫ H₁.functor.map (presPi M)) ≫
          hcf1.desc (mapCoforkCocone H₁.functor M π hw) =
          H₁.functor.map (Sigma.ι (fun _ : M => regMod C) m) ≫ π :=
        (Category.assoc _ _ _).trans h2
      rw [← H₁.functor.map_comp, presPi, Sigma.ι_desc] at h2'
      exact h2'.trans (hfac m)⟩
  ⟨{ app := fun M => (mkApp M).val
     naturality := fun {M N} g => by
       letI := H₁.preservesColimits
       let hcop1 := isColimitOfPreserves H₁.functor (coproductIsCoproduct (fun _ : M => regMod C))
       let hcf1 := isColimitOfPreserves H₁.functor (presIsColimit M)
       apply mapCofork_hom_ext H₁.functor M hcf1
       apply mapCoprod_hom_ext H₁.functor hcop1
       intro m
       have hL : H₁.functor.map (Sigma.ι (fun _ : M => regMod C) m) ≫
           H₁.functor.map (presPi M) ≫ (mkApp M).val ≫ H₂.functor.map g =
           f ≫ H₂.functor.map (leftMulHom N (g m)) := by
         rw [← Category.assoc, ← H₁.functor.map_comp, presPi, Sigma.ι_desc,
           ← Category.assoc, (mkApp M).property m, Category.assoc,
           ← H₂.functor.map_comp, leftMulHom_comp]
       have hR : H₁.functor.map (Sigma.ι (fun _ : M => regMod C) m) ≫
           H₁.functor.map (presPi M) ≫ H₁.functor.map g ≫ (mkApp N).val =
           f ≫ H₂.functor.map (leftMulHom N (g m)) := by
         rw [← Category.assoc, ← H₁.functor.map_comp, presPi, Sigma.ι_desc,
           ← Category.assoc, ← H₁.functor.map_comp, leftMulHom_comp, (mkApp N).property (g m)]
       exact hR.trans hL.symm },
   by
     have h := (mkApp (regMod C)).property (1 : C)
     rw [leftMulHom_one, H₁.functor.map_id, Category.id_comp, H₂.functor.map_id,
       Category.comp_id] at h
     exact h⟩

private def homObj {R C : Type u} [CommRing R] [Ring C] [Algebra R C]
    {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E]
    (X : E) (ρ : Cᵐᵒᵖ →ₐ[R] End X) (Y : E) : ModuleCat.{u} C :=
  letI : Module C (X ⟶ Y) :=
    { smul := fun c h => ρ (MulOpposite.op c) ≫ h
      one_smul := fun h => by change ρ 1 ≫ h = h; rw [map_one]; exact Category.id_comp h
      mul_smul := fun c₁ c₂ h => by
        change ρ (MulOpposite.op (c₁ * c₂)) ≫ h =
          ρ (MulOpposite.op c₁) ≫ (ρ (MulOpposite.op c₂) ≫ h)
        rw [MulOpposite.op_mul, map_mul, End.mul_def, Category.assoc]
      smul_zero := fun _ => Limits.comp_zero
      smul_add := fun _ _ _ => Preadditive.comp_add _ _ _ _ _ _
      add_smul := fun c₁ c₂ h => by
        change ρ (MulOpposite.op (c₁ + c₂)) ≫ h =
          ρ (MulOpposite.op c₁) ≫ h + ρ (MulOpposite.op c₂) ≫ h
        rw [MulOpposite.op_add, map_add, Preadditive.add_comp]
      zero_smul := fun h => by change ρ 0 ≫ h = 0; rw [map_zero]; exact Limits.zero_comp }
  ModuleCat.of C (X ⟶ Y)

private def homFunctor {R C : Type u} [CommRing R] [Ring C] [Algebra R C]
    {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E]
    (X : E) (ρ : Cᵐᵒᵖ →ₐ[R] End X) : E ⥤ ModuleCat.{u} C where
  obj Y := homObj X ρ Y
  map {Y₁ Y₂} g :=
    ModuleCat.homMk
      (AddCommGrpCat.ofHom
        { toFun := fun h => (show homObj X ρ Y₂ from (show X ⟶ Y₁ from h) ≫ g)
          map_zero' := show (0 : X ⟶ Y₁) ≫ g = 0 from Limits.zero_comp
          map_add' := fun h₁ h₂ =>
            show ((show X ⟶ Y₁ from h₁) + (show X ⟶ Y₁ from h₂)) ≫ g =
              (show X ⟶ Y₁ from h₁) ≫ g + (show X ⟶ Y₁ from h₂) ≫ g from
            Preadditive.add_comp _ _ _ _ _ _ })
      fun c => by
        apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro (h : X ⟶ Y₁)
        exact (Category.assoc (ρ (MulOpposite.op c)) h g).symm
  map_id _ := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro (h : X ⟶ _); exact Category.comp_id h
  map_comp g₁ g₂ := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro (h : X ⟶ _)
    exact (Category.assoc h g₁ g₂).symm

private def freeRel1 {C : Type u} [Ring C] {E : Type v} [Category.{u} E] [Preadditive E]
    [HasColimitsOfSize.{u, u} E] (X : E) (M : ModuleCat.{u} C) :
    ∐ (fun _ : RelIdx M => X) ⟶ ∐ (fun _ : M => X) :=
  Limits.Sigma.desc fun i =>
    match i with
    | Sum.inl (m₁, m₂) => Sigma.ι (fun _ : M => X) (m₁ + m₂)
    | Sum.inr (c, m) => Sigma.ι (fun _ : M => X) (c • m)

private def freeRel2 {R C : Type u} [CommRing R] [Ring C] [Algebra R C]
    {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E] [HasColimitsOfSize.{u, u} E]
    (X : E) (ρ : Cᵐᵒᵖ →ₐ[R] End X) (M : ModuleCat.{u} C) :
    ∐ (fun _ : RelIdx M => X) ⟶ ∐ (fun _ : M => X) :=
  Limits.Sigma.desc fun i =>
    match i with
    | Sum.inl (m₁, m₂) => Sigma.ι (fun _ : M => X) m₁ + Sigma.ι (fun _ : M => X) m₂
    | Sum.inr (c, m) => ρ (MulOpposite.op c) ≫ Sigma.ι (fun _ : M => X) m

private abbrev freeObj {R C : Type u} [CommRing R] [Ring C] [Algebra R C]
    {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E] [HasColimitsOfSize.{u, u} E]
    (X : E) (ρ : Cᵐᵒᵖ →ₐ[R] End X) (M : ModuleCat.{u} C) : E :=
  coequalizer (freeRel1 X M) (freeRel2 X ρ M)

private def freeIn {R C : Type u} [CommRing R] [Ring C] [Algebra R C]
    {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E] [HasColimitsOfSize.{u, u} E]
    (X : E) (ρ : Cᵐᵒᵖ →ₐ[R] End X) (M : ModuleCat.{u} C) (m : M) : X ⟶ freeObj X ρ M :=
  Sigma.ι (fun _ : M => X) m ≫ coequalizer.π (freeRel1 X M) (freeRel2 X ρ M)

private lemma freeIn_add {R C : Type u} [CommRing R] [Ring C] [Algebra R C]
    {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E] [HasColimitsOfSize.{u, u} E]
    (X : E) (ρ : Cᵐᵒᵖ →ₐ[R] End X) (M : ModuleCat.{u} C) (m₁ m₂ : M) :
    freeIn X ρ M (m₁ + m₂) = freeIn X ρ M m₁ + freeIn X ρ M m₂ := by
  have h := Sigma.ι (fun _ : RelIdx M => X) (Sum.inl (m₁, m₂)) ≫=
    coequalizer.condition (freeRel1 X M) (freeRel2 X ρ M)
  rw [← Category.assoc, ← Category.assoc] at h
  change (Sigma.ι (fun _ : RelIdx M => X) (Sum.inl (m₁, m₂)) ≫ freeRel1 X M) ≫
      coequalizer.π (freeRel1 X M) (freeRel2 X ρ M) =
    (Sigma.ι (fun _ : RelIdx M => X) (Sum.inl (m₁, m₂)) ≫ freeRel2 X ρ M) ≫
      coequalizer.π (freeRel1 X M) (freeRel2 X ρ M) at h
  rw [freeRel1, Sigma.ι_desc, freeRel2, Sigma.ι_desc, Preadditive.add_comp] at h
  exact h

private lemma freeIn_smul {R C : Type u} [CommRing R] [Ring C] [Algebra R C]
    {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E] [HasColimitsOfSize.{u, u} E]
    (X : E) (ρ : Cᵐᵒᵖ →ₐ[R] End X) (M : ModuleCat.{u} C) (c : C) (m : M) :
    freeIn X ρ M (c • m) = ρ (MulOpposite.op c) ≫ freeIn X ρ M m := by
  have h := Sigma.ι (fun _ : RelIdx M => X) (Sum.inr (c, m)) ≫=
    coequalizer.condition (freeRel1 X M) (freeRel2 X ρ M)
  rw [← Category.assoc, ← Category.assoc] at h
  change (Sigma.ι (fun _ : RelIdx M => X) (Sum.inr (c, m)) ≫ freeRel1 X M) ≫
      coequalizer.π (freeRel1 X M) (freeRel2 X ρ M) =
    (Sigma.ι (fun _ : RelIdx M => X) (Sum.inr (c, m)) ≫ freeRel2 X ρ M) ≫
      coequalizer.π (freeRel1 X M) (freeRel2 X ρ M) at h
  rw [freeRel1, Sigma.ι_desc, freeRel2, Sigma.ι_desc, Category.assoc] at h
  exact h

private lemma freeIn_zero {R C : Type u} [CommRing R] [Ring C] [Algebra R C]
    {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E] [HasColimitsOfSize.{u, u} E]
    (X : E) (ρ : Cᵐᵒᵖ →ₐ[R] End X) (M : ModuleCat.{u} C) :
    freeIn X ρ M 0 = 0 := by
  have h := freeIn_add X ρ M 0 0; rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private lemma freeObj_hom_ext {R C : Type u} [CommRing R] [Ring C] [Algebra R C]
    {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E] [HasColimitsOfSize.{u, u} E]
    (X : E) (ρ : Cᵐᵒᵖ →ₐ[R] End X) (M : ModuleCat.{u} C)
    {Y : E} {u w : freeObj X ρ M ⟶ Y}
    (h : ∀ m : M, freeIn X ρ M m ≫ u = freeIn X ρ M m ≫ w) : u = w := by
  apply coequalizer.hom_ext; apply Limits.Sigma.hom_ext; intro m
  rw [← Category.assoc, ← Category.assoc]; exact h m

private def freeDesc {R C : Type u} [CommRing R] [Ring C] [Algebra R C]
    {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E] [HasColimitsOfSize.{u, u} E]
    (X : E) (ρ : Cᵐᵒᵖ →ₐ[R] End X) (M : ModuleCat.{u} C) {Y : E}
    (α : M → (X ⟶ Y))
    (hadd : ∀ m₁ m₂, α (m₁ + m₂) = α m₁ + α m₂)
    (hsmul : ∀ c m, α (c • m) = ρ (MulOpposite.op c) ≫ α m) :
    freeObj X ρ M ⟶ Y :=
  coequalizer.desc (Limits.Sigma.desc α)
    (Limits.Sigma.hom_ext _ _ fun i => by
      cases i with
      | inl p =>
        rcases p with ⟨m₁, m₂⟩
        simp only [freeRel1, freeRel2, ← Category.assoc, Sigma.ι_desc, Preadditive.add_comp]
        exact hadd m₁ m₂
      | inr p =>
        rcases p with ⟨c, m⟩
        dsimp only [freeRel1, freeRel2]
        rw [← Category.assoc, Sigma.ι_desc, Sigma.ι_desc, ← Category.assoc, Sigma.ι_desc,
          Category.assoc, Sigma.ι_desc]
        exact hsmul c m)

private lemma freeIn_freeDesc {R C : Type u} [CommRing R] [Ring C] [Algebra R C]
    {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E] [HasColimitsOfSize.{u, u} E]
    (X : E) (ρ : Cᵐᵒᵖ →ₐ[R] End X) (M : ModuleCat.{u} C) {Y : E}
    (α : M → (X ⟶ Y))
    (hadd : ∀ m₁ m₂, α (m₁ + m₂) = α m₁ + α m₂)
    (hsmul : ∀ c m, α (c • m) = ρ (MulOpposite.op c) ≫ α m) (m : M) :
    freeIn X ρ M m ≫ freeDesc X ρ M α hadd hsmul = α m := by
  dsimp only [freeIn, freeDesc]
  rw [Category.assoc, coequalizer.π_desc, Sigma.ι_desc]

private def freeMap {R C : Type u} [CommRing R] [Ring C] [Algebra R C]
    {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E] [HasColimitsOfSize.{u, u} E]
    (X : E) (ρ : Cᵐᵒᵖ →ₐ[R] End X) {M N : ModuleCat.{u} C} (f : M ⟶ N) :
    freeObj X ρ M ⟶ freeObj X ρ N :=
  freeDesc X ρ M (fun m => freeIn X ρ N (f m))
    (fun m₁ m₂ => by rw [f.hom.map_add, freeIn_add])
    (fun c m => by rw [f.hom.map_smul, freeIn_smul])

private lemma freeIn_freeMap {R C : Type u} [CommRing R] [Ring C] [Algebra R C]
    {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E] [HasColimitsOfSize.{u, u} E]
    (X : E) (ρ : Cᵐᵒᵖ →ₐ[R] End X) {M N : ModuleCat.{u} C} (f : M ⟶ N) (m : M) :
    freeIn X ρ M m ≫ freeMap X ρ f = freeIn X ρ N (f m) :=
  freeIn_freeDesc X ρ M _ _ _ m

private def freeFunctor {R C : Type u} [CommRing R] [Ring C] [Algebra R C]
    {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E] [HasColimitsOfSize.{u, u} E]
    (X : E) (ρ : Cᵐᵒᵖ →ₐ[R] End X) : ModuleCat.{u} C ⥤ E where
  obj M := freeObj X ρ M
  map f := freeMap X ρ f
  map_id M := freeObj_hom_ext X ρ M fun m => by rw [freeIn_freeMap, Category.comp_id]; rfl
  map_comp f g := freeObj_hom_ext X ρ _ fun m => by
    rw [freeIn_freeMap, ← Category.assoc, freeIn_freeMap, freeIn_freeMap]; rfl

private def freeAdj {R C : Type u} [CommRing R] [Ring C] [Algebra R C]
    {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E] [HasColimitsOfSize.{u, u} E]
    (X : E) (ρ : Cᵐᵒᵖ →ₐ[R] End X) : freeFunctor X ρ ⊣ homFunctor X ρ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M Y =>
        { toFun := fun h =>
            ModuleCat.homMk
              (AddCommGrpCat.ofHom
                { toFun := fun m => (show homObj X ρ Y from freeIn X ρ M m ≫ h)
                  map_zero' := show freeIn X ρ M 0 ≫ h = 0 by
                    rw [freeIn_zero]; exact Limits.zero_comp
                  map_add' := fun m₁ m₂ => show freeIn X ρ M (m₁ + m₂) ≫ h =
                      freeIn X ρ M m₁ ≫ h + freeIn X ρ M m₂ ≫ h by
                    rw [freeIn_add]; exact Preadditive.add_comp _ _ _ _ _ _ })
              fun c => by
                apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro m
                change ρ (MulOpposite.op c) ≫ (freeIn X ρ M (show M from m) ≫ h) =
                  freeIn X ρ M (c • (show M from m)) ≫ h
                rw [freeIn_smul]; exact (Category.assoc _ _ _).symm
          invFun := fun α =>
            freeDesc X ρ M (fun m => (show X ⟶ Y from α m))
              (fun m₁ m₂ => α.hom.map_add m₁ m₂)
              (fun c m => α.hom.map_smul c m)
          left_inv := fun h => freeObj_hom_ext X ρ M fun m => freeIn_freeDesc X ρ M _ _ _ m
          right_inv := fun α => by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
            exact freeIn_freeDesc X ρ M _ _ _ m }
      homEquiv_naturality_left_symm := fun {M N} {Y} f α =>
        freeObj_hom_ext X ρ M fun m => by
          have hL : freeIn X ρ M m ≫
              freeDesc X ρ M (fun m' => (show X ⟶ Y from (f ≫ α) m'))
                (fun m₁ m₂ => (f ≫ α).hom.map_add m₁ m₂)
                (fun c m' => (f ≫ α).hom.map_smul c m') = (show X ⟶ Y from α (f m)) :=
            freeIn_freeDesc X ρ M _ _ _ m
          have hR : freeIn X ρ M m ≫ freeMap X ρ f ≫
              freeDesc X ρ N (fun m' => (show X ⟶ Y from α m'))
                (fun m₁ m₂ => α.hom.map_add m₁ m₂)
                (fun c m' => α.hom.map_smul c m') = (show X ⟶ Y from α (f m)) := by
            rw [← Category.assoc, freeIn_freeMap]
            exact freeIn_freeDesc X ρ N (fun m' => (show X ⟶ Y from α m'))
              (fun m₁ m₂ => α.hom.map_add m₁ m₂)
              (fun c m' => α.hom.map_smul c m') (f m)
          exact hL.trans hR.symm
      homEquiv_naturality_right := fun h g => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
        exact (Category.assoc (freeIn X ρ _ m) h g).symm }

private def freeLinCocont {R C : Type u} [CommRing R] [Ring C] [Algebra R C]
    {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E] [HasColimitsOfSize.{u, u} E]
    (X : E) (ρ : Cᵐᵒᵖ →ₐ[R] End X) : LinCocont R (ModuleCat.{u} C) E where
  functor := freeFunctor X ρ
  additive :=
    { map_add := fun {M N} f₁ f₂ => freeObj_hom_ext X ρ M fun m => by
        change freeIn X ρ M m ≫ freeMap X ρ (f₁ + f₂) =
          freeIn X ρ M m ≫ (freeMap X ρ f₁ + freeMap X ρ f₂)
        rw [Preadditive.comp_add, freeIn_freeMap, freeIn_freeMap, freeIn_freeMap,
          show (f₁ + f₂) m = f₁ m + f₂ m from rfl, freeIn_add] }
  linear :=
    { map_smul := fun {M N} f r => freeObj_hom_ext X ρ M fun m => by
        change freeIn X ρ M m ≫ freeMap X ρ (r • f) =
          freeIn X ρ M m ≫ (r • freeMap X ρ f)
        rw [Linear.comp_smul, freeIn_freeMap, freeIn_freeMap]
        change freeIn X ρ N (algebraMap R C r • f m) = r • freeIn X ρ N (f m)
        rw [freeIn_smul]
        change ρ (algebraMap R Cᵐᵒᵖ r) ≫ freeIn X ρ N (f m) = r • freeIn X ρ N (f m)
        rw [AlgHom.commutes]
        change (r • 𝟙 X) ≫ freeIn X ρ N (f m) = r • freeIn X ρ N (f m)
        rw [Linear.smul_comp, Category.id_comp] }
  preservesColimits := (freeAdj X ρ).leftAdjoint_preservesColimits

private def freeRegIso {R C : Type u} [CommRing R] [Ring C] [Algebra R C]
    {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E] [HasColimitsOfSize.{u, u} E]
    (X : E) (ρ : Cᵐᵒᵖ →ₐ[R] End X) :
    (freeFunctor X ρ).obj (regMod C) ≅ X where
  hom := freeDesc X ρ (regMod C) (fun c => ρ (MulOpposite.op c))
    (fun c₁ c₂ => by rw [MulOpposite.op_add, map_add])
    (fun c₁ c₂ => by
      change ρ (MulOpposite.op (c₁ * c₂)) = ρ (MulOpposite.op c₁) ≫ ρ (MulOpposite.op c₂)
      rw [MulOpposite.op_mul, map_mul, End.mul_def])
  inv := freeIn X ρ (regMod C) (1 : C)
  hom_inv_id := freeObj_hom_ext X ρ (regMod C) fun c => by
    dsimp only [freeFunctor]
    rw [Category.comp_id, ← Category.assoc, freeIn_freeDesc]
    have h := freeIn_smul X ρ (regMod C) c (1 : C)
    simpa [mul_one] using h.symm
  inv_hom_id := by
    dsimp only [freeFunctor]
    rw [freeIn_freeDesc]; change ρ 1 = 𝟙 X; exact map_one ρ

private lemma freeIn_freeRegIso_hom {R C : Type u} [CommRing R] [Ring C] [Algebra R C]
    {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E] [HasColimitsOfSize.{u, u} E]
    (X : E) (ρ : Cᵐᵒᵖ →ₐ[R] End X) (c : C) :
    freeIn X ρ (regMod C) c ≫ (freeRegIso X ρ).hom = ρ (MulOpposite.op c) :=
  freeIn_freeDesc X ρ (regMod C) (fun x => ρ (MulOpposite.op x))
    (fun c₁ c₂ => by rw [MulOpposite.op_add, map_add])
    (fun c₁ c₂ => by
      change ρ (MulOpposite.op (c₁ * c₂)) = ρ (MulOpposite.op c₁) ≫ ρ (MulOpposite.op c₂)
      rw [MulOpposite.op_mul, map_mul, End.mul_def]) c

private def rightMulAlgHom {R C : Type u} [CommRing R] [Ring C] [Algebra R C]
    {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E]
    (F : ModuleCat.{u} C ⥤ E) [F.Additive] [F.Linear R] :
    Cᵐᵒᵖ →ₐ[R] End (F.obj (regMod C)) where
  toFun c := F.map (rightMulHom c.unop)
  map_one' := by change F.map (rightMulHom (1 : C)) = 𝟙 _; rw [rightMulHom_one, F.map_id]
  map_mul' c₁ c₂ := by
    change F.map (rightMulHom (c₂.unop * c₁.unop)) =
      F.map (rightMulHom c₂.unop) ≫ F.map (rightMulHom c₁.unop)
    rw [rightMulHom_mul, F.map_comp]
  map_zero' := by change F.map (rightMulHom (0 : C)) = 0; rw [rightMulHom_zero, F.map_zero]
  map_add' c₁ c₂ := by
    change F.map (rightMulHom (c₁.unop + c₂.unop)) =
      F.map (rightMulHom c₁.unop) + F.map (rightMulHom c₂.unop)
    rw [rightMulHom_add, F.map_add]
  commutes' r := by
    change F.map (rightMulHom (algebraMap R C r)) = r • 𝟙 (F.obj (regMod C))
    have hmap := Functor.Linear.map_smul (R := R) (F := F) (𝟙 (regMod C)) r
    refine (congrArg F.map ?_).trans (hmap.trans (by rw [F.map_id]))
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    exact (Algebra.commutes r x).symm

private def prodRightAlg {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E]
    (G : Bilin R (ModuleCat.{u} A) (ModuleCat.{u} B) E) :
    (A ⊗[R] B)ᵐᵒᵖ →ₐ[R] End (G.functor.obj (regMod A, regMod B)) :=
  let X := G.functor.obj (regMod A, regMod B)
  letI := G.additiveLeft (regMod B)
  letI := G.linearLeft (regMod B)
  letI := G.additiveRight (regMod A)
  letI := G.linearRight (regMod A)
  let ρA : Aᵐᵒᵖ →ₐ[R] End X := rightMulAlgHom (sliceLeft G.functor (regMod B))
  let ρB : Bᵐᵒᵖ →ₐ[R] End X := rightMulAlgHom (sliceRight G.functor (regMod A))
  let fA : A →ₐ[R] (End X)ᵐᵒᵖ :=
    { toFun := fun a => MulOpposite.op (ρA (MulOpposite.op a))
      map_one' := by simp
      map_mul' := fun a₁ a₂ => by rw [MulOpposite.op_mul, map_mul, MulOpposite.op_mul]
      map_zero' := by simp
      map_add' := fun _ _ => by simp
      commutes' := fun r => by
        change MulOpposite.op (ρA (algebraMap R Aᵐᵒᵖ r)) = algebraMap R (End X)ᵐᵒᵖ r
        rw [AlgHom.commutes]; rfl }
  let fB : B →ₐ[R] (End X)ᵐᵒᵖ :=
    { toFun := fun b => MulOpposite.op (ρB (MulOpposite.op b))
      map_one' := by simp
      map_mul' := fun b₁ b₂ => by rw [MulOpposite.op_mul, map_mul, MulOpposite.op_mul]
      map_zero' := by simp
      map_add' := fun _ _ => by simp
      commutes' := fun r => by
        change MulOpposite.op (ρB (algebraMap R Bᵐᵒᵖ r)) = algebraMap R (End X)ᵐᵒᵖ r
        rw [AlgHom.commutes]; rfl }
  have hcomm : ∀ a b, Commute (fA a) (fB b) := fun a b => by
    change MulOpposite.op (ρA (MulOpposite.op a)) * MulOpposite.op (ρB (MulOpposite.op b)) =
      MulOpposite.op (ρB (MulOpposite.op b)) * MulOpposite.op (ρA (MulOpposite.op a))
    apply congrArg MulOpposite.op
    let p₁ : (regMod A, regMod B) ⟶ (regMod A, regMod B) := (rightMulHom a, 𝟙 (regMod B))
    let p₂ : (regMod A, regMod B) ⟶ (regMod A, regMod B) := (𝟙 (regMod A), rightMulHom b)
    change G.functor.map p₁ ≫ G.functor.map p₂ = G.functor.map p₂ ≫ G.functor.map p₁
    rw [← G.functor.map_comp, ← G.functor.map_comp]
    exact congrArg G.functor.map
      (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm))
  let h : (A ⊗[R] B) →ₐ[R] (End X)ᵐᵒᵖ := Algebra.TensorProduct.lift fA fB hcomm
  { toFun := fun t => (h t.unop).unop
    map_one' := by
      change (h (1 : A ⊗[R] B)).unop = 1
      rw [map_one]; rfl
    map_mul' := fun t₁ t₂ => by
      change (h (t₂.unop * t₁.unop)).unop = (h t₁.unop).unop * (h t₂.unop).unop
      rw [map_mul, MulOpposite.unop_mul]
    map_zero' := by simp
    map_add' := fun _ _ => by simp
    commutes' := fun r => by
      change (h (algebraMap R (A ⊗[R] B) r)).unop = algebraMap R (End X) r
      rw [AlgHom.commutes]; rfl }

private lemma prodRightAlg_tmul {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E]
    (G : Bilin R (ModuleCat.{u} A) (ModuleCat.{u} B) E) (a : A) (b : B) :
    prodRightAlg G (MulOpposite.op (a ⊗ₜ[R] b)) =
      G.functor.map ((rightMulHom a, rightMulHom b) :
        (regMod A, regMod B) ⟶ (regMod A, regMod B)) := by
  let p₁ : (regMod A, regMod B) ⟶ (regMod A, regMod B) := (rightMulHom a, 𝟙 (regMod B))
  let p₂ : (regMod A, regMod B) ⟶ (regMod A, regMod B) := (𝟙 (regMod A), rightMulHom b)
  change G.functor.map p₁ ≫ G.functor.map p₂ =
    G.functor.map ((rightMulHom a, rightMulHom b) :
      (regMod A, regMod B) ⟶ (regMod A, regMod B))
  rw [← G.functor.map_comp]
  exact congrArg G.functor.map (Prod.ext (Category.comp_id _) (Category.id_comp _))

private def composeSliceLeft {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E]
    (U : Bilin R (ModuleCat.{u} A) (ModuleCat.{u} B) (ModuleCat.{u} (A ⊗[R] B)))
    (H : LinCocont R (ModuleCat.{u} (A ⊗[R] B)) E) (N : ModuleCat.{u} B) :
    LinCocont R (ModuleCat.{u} A) E where
  functor := sliceLeft (U.functor ⋙ H.functor) N
  additive := by
    let := U.additiveLeft N; let := H.additive
    exact inferInstanceAs (Functor.Additive (sliceLeft U.functor N ⋙ H.functor))
  linear := by
    let := U.additiveLeft N; let := U.linearLeft N; let := H.additive; let := H.linear
    exact inferInstanceAs (Functor.Linear R (sliceLeft U.functor N ⋙ H.functor))
  preservesColimits := by
    let := U.preservesColimitsLeft N; let := H.preservesColimits
    exact inferInstanceAs (PreservesColimitsOfSize.{u, u} (sliceLeft U.functor N ⋙ H.functor))

private def composeSliceRight {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E]
    (U : Bilin R (ModuleCat.{u} A) (ModuleCat.{u} B) (ModuleCat.{u} (A ⊗[R] B)))
    (H : LinCocont R (ModuleCat.{u} (A ⊗[R] B)) E) (M : ModuleCat.{u} A) :
    LinCocont R (ModuleCat.{u} B) E where
  functor := sliceRight (U.functor ⋙ H.functor) M
  additive := by
    let := U.additiveRight M; let := H.additive
    exact inferInstanceAs (Functor.Additive (sliceRight U.functor M ⋙ H.functor))
  linear := by
    let := U.additiveRight M; let := U.linearRight M; let := H.additive; let := H.linear
    exact inferInstanceAs (Functor.Linear R (sliceRight U.functor M ⋙ H.functor))
  preservesColimits := by
    let := U.preservesColimitsRight M; let := H.preservesColimits
    exact inferInstanceAs (PreservesColimitsOfSize.{u, u} (sliceRight U.functor M ⋙ H.functor))

private def bilinSliceLeft {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E]
    (G : Bilin R (ModuleCat.{u} A) (ModuleCat.{u} B) E) (N : ModuleCat.{u} B) :
    LinCocont R (ModuleCat.{u} A) E :=
  ⟨sliceLeft G.functor N, G.additiveLeft N, G.linearLeft N, G.preservesColimitsLeft N⟩

private def bilinSliceRight {R A B : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E]
    (G : Bilin R (ModuleCat.{u} A) (ModuleCat.{u} B) E) (M : ModuleCat.{u} A) :
    LinCocont R (ModuleCat.{u} B) E :=
  ⟨sliceRight G.functor M, G.additiveRight M, G.linearRight M, G.preservesColimitsRight M⟩

private def whiskerSliceLeft {A B E : Type*} [Category A] [Category B] [Category E]
    {F G : A × B ⥤ E} (α : F ⟶ G) (N : B) : sliceLeft F N ⟶ sliceLeft G N where
  app M := α.app (M, N)
  naturality X Y f := by
    let p : (X, N) ⟶ (Y, N) := (f, 𝟙 N)
    exact α.naturality p

private def whiskerSliceRight {A B E : Type*} [Category A] [Category B] [Category E]
    {F G : A × B ⥤ E} (α : F ⟶ G) (M : A) : sliceRight F M ⟶ sliceRight G M where
  app N := α.app (M, N)
  naturality X Y g := by
    let p : (M, X) ⟶ (M, Y) := (𝟙 M, g)
    exact α.naturality p

private def precompIsEquivalence {R A B : Type u} [CommRing R]
    [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    {E : Type v} [Category.{u} E] [Preadditive E] [Linear R E] [HasColimitsOfSize.{u, u} E] :
    (precomp (E := E) (tensorBilin R A B)).IsEquivalence := by
  let U := tensorBilin R A B
  let P := precomp (E := E) U
  let eAB : tensorObj (R := R) (regMod A) (regMod B) ≅ regMod (A ⊗[R] B) := tensorRegIso
  have hFaith : P.Faithful :=
    { map_injective := fun {H₁ H₂} α β h => by
        apply natTrans_eq_of_app_reg (H₁ := H₁) (H₂ := H₂)
        have h' : Functor.whiskerLeft U.functor α = Functor.whiskerLeft U.functor β := h
        have h0 : α.app (tensorObj (R := R) (regMod A) (regMod B)) =
            β.app (tensorObj (R := R) (regMod A) (regMod B)) :=
          congrArg (fun γ => γ.app (regMod A, regMod B)) h'
        rw [← cancel_epi (H₁.functor.map eAB.hom), α.naturality, β.naturality, h0] }
  have hFull : P.Full :=
    { map_surjective := fun {H₁ H₂} γ => by
        letI := H₁.additive; letI := H₁.linear; letI := H₂.additive; letI := H₂.linear
        let γ' : U.functor ⋙ H₁.functor ⟶ U.functor ⋙ H₂.functor := γ
        let f : H₁.functor.obj (regMod (A ⊗[R] B)) ⟶ H₂.functor.obj (regMod (A ⊗[R] B)) :=
          H₁.functor.map eAB.inv ≫ γ'.app (regMod A, regMod B) ≫ H₂.functor.map eAB.hom
        have hf : ∀ t : A ⊗[R] B,
            H₁.functor.map (rightMulHom t) ≫ f = f ≫ H₂.functor.map (rightMulHom t) := by
          intro t
          induction t using TensorProduct.induction_on with
          | zero => simp [rightMulHom_zero]
          | tmul a b =>
            have hAB := tensorRegIso_hom_comp_rightMul (R := R) a b
            have h1 : eAB.inv ≫ tensorMap (R := R) (rightMulHom a) (rightMulHom b) =
                rightMulHom (a ⊗ₜ[R] b) ≫ eAB.inv := by
              rw [← cancel_epi eAB.hom, ← cancel_mono eAB.hom]
              simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
              exact hAB
            have hnat : H₁.functor.map (tensorMap (R := R) (rightMulHom a) (rightMulHom b)) ≫
                γ'.app (regMod A, regMod B) =
                γ'.app (regMod A, regMod B) ≫
                  H₂.functor.map (tensorMap (R := R) (rightMulHom a) (rightMulHom b)) :=
              γ'.naturality ((rightMulHom a, rightMulHom b) :
                (regMod A, regMod B) ⟶ (regMod A, regMod B))
            have hAB' : tensorMap (R := R) (rightMulHom a) (rightMulHom b) ≫ eAB.hom =
                eAB.hom ≫ rightMulHom (a ⊗ₜ[R] b) := hAB
            change H₁.functor.map (rightMulHom (a ⊗ₜ[R] b)) ≫ H₁.functor.map eAB.inv ≫
                γ'.app (regMod A, regMod B) ≫ H₂.functor.map eAB.hom =
              (H₁.functor.map eAB.inv ≫ γ'.app (regMod A, regMod B) ≫ H₂.functor.map eAB.hom) ≫
                H₂.functor.map (rightMulHom (a ⊗ₜ[R] b))
            have hL1 : H₁.functor.map (rightMulHom (a ⊗ₜ[R] b)) ≫ H₁.functor.map eAB.inv =
                H₁.functor.map eAB.inv ≫
                  H₁.functor.map (tensorMap (R := R) (rightMulHom a) (rightMulHom b)) := by
              rw [← H₁.functor.map_comp, ← h1, H₁.functor.map_comp]
            have hR1 : H₂.functor.map (tensorMap (R := R) (rightMulHom a) (rightMulHom b)) ≫
                H₂.functor.map eAB.hom =
                H₂.functor.map eAB.hom ≫ H₂.functor.map (rightMulHom (a ⊗ₜ[R] b)) := by
              rw [← H₂.functor.map_comp, hAB', H₂.functor.map_comp]
            let g : H₁.functor.obj (tensorObj (R := R) (regMod A) (regMod B)) ⟶
                H₂.functor.obj (tensorObj (R := R) (regMod A) (regMod B)) :=
              γ'.app (regMod A, regMod B)
            have hnat' : H₁.functor.map (tensorMap (R := R) (rightMulHom a) (rightMulHom b)) ≫ g =
                g ≫ H₂.functor.map (tensorMap (R := R) (rightMulHom a) (rightMulHom b)) := hnat
            calc H₁.functor.map (rightMulHom (a ⊗ₜ[R] b)) ≫ H₁.functor.map eAB.inv ≫ g ≫
                    H₂.functor.map eAB.hom
              _ = (H₁.functor.map (rightMulHom (a ⊗ₜ[R] b)) ≫ H₁.functor.map eAB.inv) ≫ g ≫
                    H₂.functor.map eAB.hom := (Category.assoc _ _ _).symm
              _ = (H₁.functor.map eAB.inv ≫
                    H₁.functor.map (tensorMap (R := R) (rightMulHom a) (rightMulHom b))) ≫ g ≫
                    H₂.functor.map eAB.hom := congrArg (· ≫ _) hL1
              _ = H₁.functor.map eAB.inv ≫
                    (H₁.functor.map (tensorMap (R := R) (rightMulHom a) (rightMulHom b)) ≫ g) ≫
                    H₂.functor.map eAB.hom := by simp only [Category.assoc]
              _ = H₁.functor.map eAB.inv ≫
                    (g ≫ H₂.functor.map (tensorMap (R := R) (rightMulHom a) (rightMulHom b))) ≫
                    H₂.functor.map eAB.hom :=
                  congrArg (H₁.functor.map eAB.inv ≫ ·) (congrArg (· ≫ H₂.functor.map eAB.hom) hnat')
              _ = H₁.functor.map eAB.inv ≫ g ≫
                    H₂.functor.map (tensorMap (R := R) (rightMulHom a) (rightMulHom b)) ≫
                    H₂.functor.map eAB.hom := by simp only [Category.assoc]
              _ = H₁.functor.map eAB.inv ≫ g ≫ H₂.functor.map eAB.hom ≫
                    H₂.functor.map (rightMulHom (a ⊗ₜ[R] b)) :=
                  congrArg (H₁.functor.map eAB.inv ≫ ·) (congrArg (g ≫ ·) hR1)
              _ = (H₁.functor.map eAB.inv ≫ g ≫ H₂.functor.map eAB.hom) ≫
                    H₂.functor.map (rightMulHom (a ⊗ₜ[R] b)) := by simp only [Category.assoc]
          | add t₁ t₂ ht₁ ht₂ =>
            rw [rightMulHom_add, H₁.functor.map_add, H₂.functor.map_add,
              Preadditive.add_comp, Preadditive.comp_add, ht₁, ht₂]
        obtain ⟨α, hα⟩ := liftNatTrans H₁ H₂ f hf
        refine ⟨α, ?_⟩
        apply NatTrans.ext; funext p
        rcases p with ⟨M, N⟩
        have hstep1 : ∀ M' : ModuleCat.{u} A,
            (P.map α).app (M', regMod B) = γ.app (M', regMod B) := fun M' => by
          have hEq := natTrans_eq_of_app_reg
            (H₁ := composeSliceLeft U H₁ (regMod B))
            (H₂ := composeSliceLeft U H₂ (regMod B))
            (α := whiskerSliceLeft (P.map α) (regMod B))
            (β := whiskerSliceLeft γ (regMod B)) (by
              have hgoal : α.app (tensorObj (R := R) (regMod A) (regMod B)) =
                  γ'.app (regMod A, regMod B) := by
                apply (cancel_mono (H₂.functor.map eAB.hom)).1
                have hn : α.app (tensorObj (R := R) (regMod A) (regMod B)) ≫
                    H₂.functor.map eAB.hom =
                    H₁.functor.map eAB.hom ≫ α.app (regMod (A ⊗[R] B)) :=
                  (α.naturality eAB.hom).symm
                rw [hn, hα]
                dsimp only [f]
                rw [← Category.assoc, ← H₁.functor.map_comp, eAB.hom_inv_id,
                  H₁.functor.map_id, Category.id_comp]
                rfl
              exact hgoal)
          exact congrArg (fun η => η.app M') hEq
        have hEq2 := natTrans_eq_of_app_reg
          (H₁ := composeSliceRight U H₁ M)
          (H₂ := composeSliceRight U H₂ M)
          (α := whiskerSliceRight (P.map α) M)
          (β := whiskerSliceRight γ M) (hstep1 M)
        exact congrArg (fun η => η.app N) hEq2 }
  have hEss : P.EssSurj :=
    { mem_essImage := fun G => by
        let X := G.functor.obj (regMod A, regMod B)
        let ρ := prodRightAlg G
        let H := freeLinCocont X ρ
        let mkPhi (M : ModuleCat.{u} A) (N : ModuleCat.{u} B) :
            { g : tensorObj (R := R) M N ⟶ homObj X ρ (G.functor.obj (M, N)) //
                ∀ (m : M) (n : N), (show X ⟶ G.functor.obj (M, N) from tensorEval g m n) =
                  G.functor.map ((leftMulHom M m, leftMulHom N n) :
                    (regMod A, regMod B) ⟶ (M, N)) } :=
          let bl : resMod (R := R) M →ₗ[R] resMod (R := R) N →ₗ[R]
              resMod (R := R) (homObj X ρ (G.functor.obj (M, N))) :=
            { toFun := fun m =>
                { toFun := fun n =>
                    (show homObj X ρ (G.functor.obj (M, N)) from
                      G.functor.map ((leftMulHom M m, leftMulHom N n) :
                        (regMod A, regMod B) ⟶ (M, N)))
                  map_add' := fun n₁ n₂ => by
                    letI := G.additiveRight M
                    have hfac (k : N) :
                        G.functor.map ((leftMulHom M m, leftMulHom N k) :
                          (regMod A, regMod B) ⟶ (M, N)) =
                        G.functor.map ((leftMulHom M m, 𝟙 (regMod B)) :
                          (regMod A, regMod B) ⟶ (M, regMod B)) ≫
                        (sliceRight G.functor M).map (leftMulHom N k) := by
                      change _ = G.functor.map _ ≫ G.functor.map _
                      rw [← G.functor.map_comp]
                      exact congrArg G.functor.map (Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm)
                    have hadd : (sliceRight G.functor M).map
                        (leftMulHom N ((show N from n₁) + (show N from n₂))) =
                        (sliceRight G.functor M).map (leftMulHom N (show N from n₁)) +
                        (sliceRight G.functor M).map (leftMulHom N (show N from n₂)) := by
                      have h1 : leftMulHom N ((show N from n₁) + (show N from n₂)) =
                          leftMulHom N (show N from n₁) + leftMulHom N (show N from n₂) :=
                        leftMulHom_add N _ _
                      exact (congrArg (sliceRight G.functor M).map h1).trans
                        (sliceRight G.functor M).map_add
                    change G.functor.map _ = G.functor.map _ + G.functor.map _
                    rw [hfac (n₁ + n₂), hfac n₁, hfac n₂]
                    exact (congrArg (G.functor.map ((leftMulHom M m, 𝟙 (regMod B)) :
                      (regMod A, regMod B) ⟶ (M, regMod B)) ≫ ·) hadd).trans
                      (Preadditive.comp_add _ _ _ _ _ _)
                  map_smul' := fun r n => by
                    letI := G.additiveRight M; letI := G.linearRight M
                    change G.functor.map ((leftMulHom M m, leftMulHom N (algebraMap R B r • n)) :
                        (regMod A, regMod B) ⟶ (M, N)) =
                      ρ (algebraMap R (A ⊗[R] B)ᵐᵒᵖ r) ≫
                        G.functor.map ((leftMulHom M m, leftMulHom N n) :
                          (regMod A, regMod B) ⟶ (M, N))
                    rw [AlgHom.commutes]
                    change _ = (r • 𝟙 X) ≫ G.functor.map _
                    rw [Linear.smul_comp, Category.id_comp]
                    have hfac (k : N) :
                        G.functor.map ((leftMulHom M m, leftMulHom N k) :
                          (regMod A, regMod B) ⟶ (M, N)) =
                        G.functor.map ((leftMulHom M m, 𝟙 (regMod B)) :
                          (regMod A, regMod B) ⟶ (M, regMod B)) ≫
                        (sliceRight G.functor M).map (leftMulHom N k) := by
                      change _ = G.functor.map _ ≫ G.functor.map _
                      rw [← G.functor.map_comp]
                      exact congrArg G.functor.map (Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm)
                    have hsm : leftMulHom N (algebraMap R B r • (show N from n)) =
                        r • leftMulHom N (show N from n) := by
                      apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
                      change y • (algebraMap R B r • (show N from n)) =
                        r • (y • (show N from n))
                      rw [← mul_smul, ← Algebra.commutes, mul_smul]; rfl
                    have hmapsm : (sliceRight G.functor M).map
                        (leftMulHom N (algebraMap R B r • (show N from n))) =
                        r • (sliceRight G.functor M).map (leftMulHom N (show N from n)) :=
                      (congrArg (sliceRight G.functor M).map hsm).trans
                        (Functor.Linear.map_smul (R := R) (F := sliceRight G.functor M) _ r)
                    rw [hfac (algebraMap R B r • n), hfac n]
                    exact (congrArg (G.functor.map ((leftMulHom M m, 𝟙 (regMod B)) :
                      (regMod A, regMod B) ⟶ (M, regMod B)) ≫ ·) hmapsm).trans
                      (Linear.comp_smul _ _ _ _ _ _) }
              map_add' := fun m₁ m₂ => LinearMap.ext fun n => by
                letI := G.additiveLeft N
                have hfac (k : M) :
                    G.functor.map ((leftMulHom M k, leftMulHom N n) :
                      (regMod A, regMod B) ⟶ (M, N)) =
                    G.functor.map ((𝟙 (regMod A), leftMulHom N n) :
                      (regMod A, regMod B) ⟶ (regMod A, N)) ≫
                    (sliceLeft G.functor N).map (leftMulHom M k) := by
                  change _ = G.functor.map _ ≫ G.functor.map _
                  rw [← G.functor.map_comp]
                  exact congrArg G.functor.map (Prod.ext (Category.id_comp _).symm (Category.comp_id _).symm)
                have hadd : (sliceLeft G.functor N).map
                    (leftMulHom M ((show M from m₁) + (show M from m₂))) =
                    (sliceLeft G.functor N).map (leftMulHom M (show M from m₁)) +
                    (sliceLeft G.functor N).map (leftMulHom M (show M from m₂)) := by
                  have h1 : leftMulHom M ((show M from m₁) + (show M from m₂)) =
                      leftMulHom M (show M from m₁) + leftMulHom M (show M from m₂) :=
                    leftMulHom_add M _ _
                  exact (congrArg (sliceLeft G.functor N).map h1).trans
                    (sliceLeft G.functor N).map_add
                change G.functor.map _ = G.functor.map _ + G.functor.map _
                rw [hfac (m₁ + m₂), hfac m₁, hfac m₂]
                exact (congrArg (G.functor.map ((𝟙 (regMod A), leftMulHom N n) :
                  (regMod A, regMod B) ⟶ (regMod A, N)) ≫ ·) hadd).trans
                  (Preadditive.comp_add _ _ _ _ _ _)
              map_smul' := fun r m => LinearMap.ext fun n => by
                letI := G.additiveLeft N; letI := G.linearLeft N
                change G.functor.map ((leftMulHom M (algebraMap R A r • m), leftMulHom N n) :
                    (regMod A, regMod B) ⟶ (M, N)) =
                  ρ (algebraMap R (A ⊗[R] B)ᵐᵒᵖ r) ≫
                    G.functor.map ((leftMulHom M m, leftMulHom N n) :
                      (regMod A, regMod B) ⟶ (M, N))
                rw [AlgHom.commutes]
                change _ = (r • 𝟙 X) ≫ G.functor.map _
                rw [Linear.smul_comp, Category.id_comp]
                have hfac (k : M) :
                    G.functor.map ((leftMulHom M k, leftMulHom N n) :
                      (regMod A, regMod B) ⟶ (M, N)) =
                    G.functor.map ((𝟙 (regMod A), leftMulHom N n) :
                      (regMod A, regMod B) ⟶ (regMod A, N)) ≫
                    (sliceLeft G.functor N).map (leftMulHom M k) := by
                  change _ = G.functor.map _ ≫ G.functor.map _
                  rw [← G.functor.map_comp]
                  exact congrArg G.functor.map (Prod.ext (Category.id_comp _).symm (Category.comp_id _).symm)
                have hsm : leftMulHom M (algebraMap R A r • (show M from m)) =
                    r • leftMulHom M (show M from m) := by
                  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
                  change x • (algebraMap R A r • (show M from m)) =
                    r • (x • (show M from m))
                  rw [← mul_smul, ← Algebra.commutes, mul_smul]; rfl
                have hmapsm : (sliceLeft G.functor N).map
                    (leftMulHom M (algebraMap R A r • (show M from m))) =
                    r • (sliceLeft G.functor N).map (leftMulHom M (show M from m)) :=
                  (congrArg (sliceLeft G.functor N).map hsm).trans
                    (Functor.Linear.map_smul (R := R) (F := sliceLeft G.functor N) _ r)
                rw [hfac (algebraMap R A r • m), hfac m]
                exact (congrArg (G.functor.map ((𝟙 (regMod A), leftMulHom N n) :
                  (regMod A, regMod B) ⟶ (regMod A, N)) ≫ ·) hmapsm).trans
                  (Linear.comp_smul _ _ _ _ _ _) }
          let ψ := TensorProduct.lift bl
          ⟨tensorLiftHom ψ.toAddMonoidHom fun t z => by
            change (show X ⟶ G.functor.obj (M, N) from ψ (actTensorAlg M N t z)) =
              ρ (MulOpposite.op t) ≫ (show X ⟶ G.functor.obj (M, N) from ψ z)
            induction t using TensorProduct.induction_on with
            | zero =>
              simp only [map_zero, LinearMap.zero_apply, MulOpposite.op_zero]
              exact Limits.zero_comp.symm
            | tmul a b =>
              induction z using TensorProduct.induction_on with
              | zero => simp only [map_zero]; exact Limits.comp_zero.symm
              | tmul m n =>
                change G.functor.map ((leftMulHom M (a • m), leftMulHom N (b • n)) :
                    (regMod A, regMod B) ⟶ (M, N)) =
                  ρ (MulOpposite.op (a ⊗ₜ[R] b)) ≫
                    G.functor.map ((leftMulHom M m, leftMulHom N n) :
                      (regMod A, regMod B) ⟶ (M, N))
                rw [prodRightAlg_tmul, ← G.functor.map_comp]
                exact congrArg G.functor.map
                  (Prod.ext (leftMulHom_smul M a m) (leftMulHom_smul N b n))
              | add z₁ z₂ hz₁ hz₂ =>
                have hA : (show X ⟶ G.functor.obj (M, N) from
                    ψ (actTensorAlg M N (a ⊗ₜ[R] b) (z₁ + z₂))) =
                  (show X ⟶ G.functor.obj (M, N) from ψ (actTensorAlg M N (a ⊗ₜ[R] b) z₁)) +
                  (show X ⟶ G.functor.obj (M, N) from ψ (actTensorAlg M N (a ⊗ₜ[R] b) z₂)) := by
                  rw [map_add, ψ.map_add]; rfl
                have hB : (show X ⟶ G.functor.obj (M, N) from ψ (z₁ + z₂)) =
                  (show X ⟶ G.functor.obj (M, N) from ψ z₁) +
                  (show X ⟶ G.functor.obj (M, N) from ψ z₂) := by
                  rw [ψ.map_add]; rfl
                rw [hA, hB, Preadditive.comp_add, hz₁, hz₂]
            | add t₁ t₂ ht₁ ht₂ =>
              have hA : (show X ⟶ G.functor.obj (M, N) from
                  ψ (actTensorAlg M N (t₁ + t₂) z)) =
                (show X ⟶ G.functor.obj (M, N) from ψ (actTensorAlg M N t₁ z)) +
                (show X ⟶ G.functor.obj (M, N) from ψ (actTensorAlg M N t₂ z)) := by
                rw [map_add, LinearMap.add_apply, ψ.map_add]; rfl
              rw [hA, MulOpposite.op_add, map_add, Preadditive.add_comp, ht₁, ht₂],
           fun _ _ => rfl⟩
        let φapp (M : ModuleCat.{u} A) (N : ModuleCat.{u} B) :
            freeObj X ρ (tensorObj (R := R) M N) ⟶ G.functor.obj (M, N) :=
          let g := (mkPhi M N).val
          freeDesc X ρ (tensorObj (R := R) M N)
            (fun z => (show X ⟶ G.functor.obj (M, N) from g z))
            (fun z₁ z₂ => g.hom.map_add z₁ z₂)
            (fun t z => g.hom.map_smul t z)
        have hφapp (M : ModuleCat.{u} A) (N : ModuleCat.{u} B) (m : M) (n : N) :
            freeIn X ρ (tensorObj (R := R) M N)
              (show tensorObj (R := R) M N from (show resMod (R := R) M from m) ⊗ₜ[R]
                (show resMod (R := R) N from n)) ≫ φapp M N =
              G.functor.map ((leftMulHom M m, leftMulHom N n) :
                (regMod A, regMod B) ⟶ (M, N)) :=
          (freeIn_freeDesc X ρ _ _ _ _ _).trans ((mkPhi M N).property m n)
        let φ : (P.obj H).functor ⟶ G.functor :=
          { app := fun p => φapp p.1 p.2
            naturality := fun {p q} fg => by
              rcases p with ⟨M, N⟩; rcases q with ⟨M', N'⟩; rcases fg with ⟨f, g⟩
              apply freeObj_hom_ext X ρ (tensorObj (R := R) M N)
              intro z
              have hz : ∀ w : tensorCarrier (R := R) M N,
                  freeIn X ρ (tensorObj (R := R) M N) (show tensorObj (R := R) M N from w) ≫
                    freeMap X ρ (tensorMap f g) ≫ φapp M' N' =
                  freeIn X ρ (tensorObj (R := R) M N) (show tensorObj (R := R) M N from w) ≫
                    φapp M N ≫ G.functor.map ((f, g) : (M, N) ⟶ (M', N')) := by
                intro w
                induction w using TensorProduct.induction_on with
                | zero =>
                  change freeIn X ρ (tensorObj (R := R) M N) 0 ≫ _ =
                    freeIn X ρ (tensorObj (R := R) M N) 0 ≫ _
                  rw [freeIn_zero, Limits.zero_comp, Limits.zero_comp]
                | tmul m n =>
                  have htmul : tensorMap f g (show tensorObj (R := R) M N from
                      (show resMod (R := R) M from m) ⊗ₜ[R] (show resMod (R := R) N from n)) =
                      (show tensorObj (R := R) M' N' from
                        (show resMod (R := R) M' from f m) ⊗ₜ[R] (show resMod (R := R) N' from g n)) :=
                    tensorMap_eval f g m n
                  rw [← Category.assoc, freeIn_freeMap, htmul, hφapp M' N' (f m) (g n),
                    ← Category.assoc, hφapp M N m n, ← G.functor.map_comp]
                  exact congrArg G.functor.map
                    (Prod.ext (leftMulHom_comp f m).symm (leftMulHom_comp g n).symm)
                | add w₁ w₂ hw₁ hw₂ =>
                  rw [show (show tensorObj (R := R) M N from w₁ + w₂) =
                      (show tensorObj (R := R) M N from w₁) +
                      (show tensorObj (R := R) M N from w₂) from rfl,
                    freeIn_add, Preadditive.add_comp, Preadditive.add_comp, hw₁, hw₂]
              exact hz z }
        have hφAB : φ.app (regMod A, regMod B) =
            freeMap X ρ eAB.hom ≫ (freeRegIso X ρ).hom := by
          apply freeObj_hom_ext X ρ (tensorObj (R := R) (regMod A) (regMod B))
          intro z
          have hz : ∀ w : tensorCarrier (R := R) (regMod A) (regMod B),
              freeIn X ρ (tensorObj (R := R) (regMod A) (regMod B))
                (show tensorObj (R := R) (regMod A) (regMod B) from w) ≫ φapp (regMod A) (regMod B) =
              freeIn X ρ (tensorObj (R := R) (regMod A) (regMod B))
                (show tensorObj (R := R) (regMod A) (regMod B) from w) ≫
                freeMap X ρ eAB.hom ≫ (freeRegIso X ρ).hom := by
            intro w
            induction w using TensorProduct.induction_on with
            | zero =>
              change freeIn X ρ (tensorObj (R := R) (regMod A) (regMod B)) 0 ≫ _ =
                freeIn X ρ (tensorObj (R := R) (regMod A) (regMod B)) 0 ≫ _
              rw [freeIn_zero, Limits.zero_comp, Limits.zero_comp]
            | tmul a b =>
              have he : eAB.hom (show tensorObj (R := R) (regMod A) (regMod B) from
                  (show resMod (R := R) (regMod A) from a) ⊗ₜ[R]
                  (show resMod (R := R) (regMod B) from b)) =
                  (((show A from a) ⊗ₜ[R] (show B from b)) : A ⊗[R] B) := rfl
              rw [hφapp (regMod A) (regMod B) a b]
              symm
              calc freeIn X ρ (tensorObj (R := R) (regMod A) (regMod B))
                    (show tensorObj (R := R) (regMod A) (regMod B) from a ⊗ₜ[R] b) ≫
                    freeMap X ρ eAB.hom ≫ (freeRegIso X ρ).hom
                _ = (freeIn X ρ (tensorObj (R := R) (regMod A) (regMod B))
                    (show tensorObj (R := R) (regMod A) (regMod B) from a ⊗ₜ[R] b) ≫
                    freeMap X ρ eAB.hom) ≫ (freeRegIso X ρ).hom := (Category.assoc _ _ _).symm
                _ = freeIn X ρ (regMod (A ⊗[R] B)) (((show A from a) ⊗ₜ[R] (show B from b)) : A ⊗[R] B) ≫
                    (freeRegIso X ρ).hom := by rw [freeIn_freeMap, he]
                _ = ρ (MulOpposite.op (((show A from a) ⊗ₜ[R] (show B from b)) : A ⊗[R] B)) :=
                    freeIn_freeRegIso_hom X ρ _
                _ = G.functor.map ((leftMulHom (regMod A) (show A from a),
                    leftMulHom (regMod B) (show B from b)) :
                    (regMod A, regMod B) ⟶ (regMod A, regMod B)) := prodRightAlg_tmul G _ _
            | add w₁ w₂ hw₁ hw₂ =>
              rw [show (show tensorObj (R := R) (regMod A) (regMod B) from w₁ + w₂) =
                  (show tensorObj (R := R) (regMod A) (regMod B) from w₁) +
                  (show tensorObj (R := R) (regMod A) (regMod B) from w₂) from rfl,
                freeIn_add, Preadditive.add_comp, Preadditive.add_comp, hw₁, hw₂]
          exact hz z
        have hIsoAB : IsIso (φ.app (regMod A, regMod B)) := by
          rw [hφAB]; exact inferInstanceAs (IsIso ((freeFunctor X ρ).map eAB.hom ≫ (freeRegIso X ρ).hom))
        have hIsoLeft : ∀ M : ModuleCat.{u} A, IsIso (φ.app (M, regMod B)) := fun M => by
          haveI : IsIso (whiskerSliceLeft φ (regMod B)) :=
            isIso_of_app_reg (H₁ := composeSliceLeft U H (regMod B))
              (H₂ := bilinSliceLeft G (regMod B))
              (whiskerSliceLeft φ (regMod B)) hIsoAB
          exact NatIso.isIso_app_of_isIso (whiskerSliceLeft φ (regMod B)) M
        haveI : ∀ p : ModuleCat.{u} A × ModuleCat.{u} B, IsIso (φ.app p) := fun ⟨M, N⟩ => by
          haveI : IsIso (whiskerSliceRight φ M) :=
            isIso_of_app_reg (H₁ := composeSliceRight U H M)
              (H₂ := bilinSliceRight G M)
              (whiskerSliceRight φ M) (hIsoLeft M)
          exact NatIso.isIso_app_of_isIso (whiskerSliceRight φ M) N
        haveI : IsIso φ := NatIso.isIso_of_isIso_app φ
        let e : (P.obj H).functor ≅ G.functor := asIso φ
        refine ⟨H, ⟨?_⟩⟩
        exact Iso.mk e.hom e.inv e.hom_inv_id e.inv_hom_id }
  exact { faithful := hFaith, full := hFull, essSurj := hEss }

end
end OMA.P_mo_69679

theorem OMA.solution : type_of% @OMA.S_mo_69679.main := by
  intro R _ A B _ _ _ _
  refine ⟨OMA.P_mo_69679.tensorBilin R A B, ?_, ?_⟩
  · intro M N
    have h := OMA.P_mo_69679.tensorResIso (R := R) M N
    exact ⟨h⟩
  · intro E _ _ _ _
    exact OMA.P_mo_69679.precompIsEquivalence
