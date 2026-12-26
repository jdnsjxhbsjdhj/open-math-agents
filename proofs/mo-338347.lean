import OMAStatements.S_mo_338347
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Proof of `mo-338347`

-- Statement: @deepqntm
-- Credit: @laurilehtinen

Proves that for every finite-dimensional Nakayama algebra `A` over any field `K` (not assumed
algebraically closed, allowing arbitrary skew-automorphisms around cycles and arbitrary acyclic
tails feeding into cycles), if `M` is the direct sum of one representative of each isomorphism
class of finitely generated indecomposable non-rigid left `A`-modules, then `B = End_A(M)` is an
Auslander-Solberg algebra (`InjDimLE B 2 ∧ DomDimGE B 2`).

Proof outline:
1. Build the basic deduplicated Nakayama skeleton `NakSkel K A` (primitive orthogonal idempotents,
   uniserial projectives and injectives, Kupisch series, partial injection `next`).
2. Classify all nonzero finite indecomposable modules as `QMod i l = P_i / rad^l P_i`, and prove
   via `ProjectiveResolution.extMk` that `QMod i l` is non-rigid iff `i` lies in a cycle of period
   `n` with `n ≤ l ≤ c_i - n`.
3. Show `End_A(P_i) → End_A(rad^s P_i / rad^{s+1} P_i)` is surjective on cycles and all division
   ring endomorphism dimensions `finrank_K End_A(Top i)` coincide on each cycle.
4. Establish the offset filtration on `Hom_A(QMod i a, QMod j b)`, exact dimension counting, and
   the coordinate-free bilinear pairing injectivity lemma `pairMap_injective`.
5. Construct projective-injective pairings `Hom_A(Q_i, M) ≃ₗ[B] DualR K B (Hom_A(M, R_i))`
   both for `c_i > 2n` (`R_i = I_i^{cyc} / soc^n`) and `c_i = 2n` (`R_i = QMod (next_S i) n`),
   and the exact 4-term sequence `0 → Hom(X, M) → Hom(Q_i, M) → Hom(Q_j, M) → DualR (Hom(M, τ X)) → 0`
   for `n ≤ l < c_i - n`. Take the finite product over all non-rigid summands `N t`.
-/

-- ===== MO338347/Base.lean =====
/-!
# Base utilities for `mo-338347`: duality, primitive idempotents, and `InjDimLE`
-/

namespace MO338347

open CategoryTheory CategoryTheory.Limits OMA.S_mo_338347

/-! ### Left/right `K`-linear duals -/

/-- `K`-linear dual of a left `A`-module, carrying the right `A`-action `(φ • a)(x) = φ(a • x)`. -/
def DualL (K A : Type) [Field K] [Ring A] [Algebra K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M] : Type :=
  M →ₗ[K] K

instance (K A : Type) [Field K] [Ring A] [Algebra K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M] :
    FunLike (DualL K A M) M K :=
  inferInstanceAs (FunLike (M →ₗ[K] K) M K)

instance (K A : Type) [Field K] [Ring A] [Algebra K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M] :
    LinearMapClass (DualL K A M) K M K :=
  inferInstanceAs (LinearMapClass (M →ₗ[K] K) K M K)

instance (K A : Type) [Field K] [Ring A] [Algebra K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M] :
    AddCommGroup (DualL K A M) :=
  inferInstanceAs (AddCommGroup (M →ₗ[K] K))

instance (K A : Type) [Field K] [Ring A] [Algebra K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M] :
    Module K (DualL K A M) :=
  inferInstanceAs (Module K (M →ₗ[K] K))

instance (K A : Type) [Field K] [Ring A] [Algebra K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M] :
    Module Aᵐᵒᵖ (DualL K A M) where
  smul a φ :=
    { toFun := fun m => φ (a.unop • m)
      map_add' := fun x y => by rw [smul_add, map_add]
      map_smul' := fun c m => by
        change φ (a.unop • (c • m)) = c • φ (a.unop • m)
        rw [smul_comm, map_smul] }
  one_smul φ := LinearMap.ext fun m => by change φ ((1 : A) • m) = φ m; rw [one_smul]
  mul_smul a b φ := LinearMap.ext fun m => by
    change φ ((b.unop * a.unop) • m) = φ (b.unop • (a.unop • m))
    rw [mul_smul]
  smul_zero _ := LinearMap.ext fun _ => rfl
  smul_add _ _ _ := LinearMap.ext fun _ => rfl
  add_smul a b φ := LinearMap.ext fun m => by
    change φ ((a.unop + b.unop) • m) = φ (a.unop • m) + φ (b.unop • m)
    rw [add_smul, map_add]
  zero_smul φ := LinearMap.ext fun m => by
    change φ ((0 : A) • m) = 0; rw [zero_smul, map_zero]

instance (K A : Type) [Field K] [Ring A] [Algebra K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M] :
    IsScalarTower K Aᵐᵒᵖ (DualL K A M) where
  smul_assoc c a φ := LinearMap.ext fun m => by
    change φ ((c • a.unop) • m) = c • φ (a.unop • m)
    rw [smul_assoc, map_smul]

/-- `K`-linear dual of a right `A`-module, carrying the left `A`-action `(a • φ)(x) = φ(op a • x)`. -/
def DualR (K A : Type) [Field K] [Ring A] [Algebra K A]
    (N : Type) [AddCommGroup N] [Module Aᵐᵒᵖ N] [Module K N] [IsScalarTower K Aᵐᵒᵖ N] : Type :=
  N →ₗ[K] K

instance (K A : Type) [Field K] [Ring A] [Algebra K A]
    (N : Type) [AddCommGroup N] [Module Aᵐᵒᵖ N] [Module K N] [IsScalarTower K Aᵐᵒᵖ N] :
    FunLike (DualR K A N) N K :=
  inferInstanceAs (FunLike (N →ₗ[K] K) N K)

instance (K A : Type) [Field K] [Ring A] [Algebra K A]
    (N : Type) [AddCommGroup N] [Module Aᵐᵒᵖ N] [Module K N] [IsScalarTower K Aᵐᵒᵖ N] :
    LinearMapClass (DualR K A N) K N K :=
  inferInstanceAs (LinearMapClass (N →ₗ[K] K) K N K)

instance (K A : Type) [Field K] [Ring A] [Algebra K A]
    (N : Type) [AddCommGroup N] [Module Aᵐᵒᵖ N] [Module K N] [IsScalarTower K Aᵐᵒᵖ N] :
    AddCommGroup (DualR K A N) :=
  inferInstanceAs (AddCommGroup (N →ₗ[K] K))

instance (K A : Type) [Field K] [Ring A] [Algebra K A]
    (N : Type) [AddCommGroup N] [Module Aᵐᵒᵖ N] [Module K N] [IsScalarTower K Aᵐᵒᵖ N] :
    Module K (DualR K A N) :=
  inferInstanceAs (Module K (N →ₗ[K] K))

instance (K A : Type) [Field K] [Ring A] [Algebra K A]
    (N : Type) [AddCommGroup N] [Module Aᵐᵒᵖ N] [Module K N] [IsScalarTower K Aᵐᵒᵖ N] :
    Module A (DualR K A N) where
  smul a φ :=
    { toFun := fun n => φ (MulOpposite.op a • n)
      map_add' := fun x y => by rw [smul_add, map_add]
      map_smul' := fun c n => by
        change φ (MulOpposite.op a • (c • n)) = c • φ (MulOpposite.op a • n)
        rw [smul_comm, map_smul] }
  one_smul φ := LinearMap.ext fun n => by change φ ((1 : Aᵐᵒᵖ) • n) = φ n; rw [one_smul]
  mul_smul a b φ := LinearMap.ext fun n => by
    change φ (MulOpposite.op (a * b) • n) = φ (MulOpposite.op b • (MulOpposite.op a • n))
    rw [MulOpposite.op_mul, mul_smul]
  smul_zero _ := LinearMap.ext fun _ => rfl
  smul_add _ _ _ := LinearMap.ext fun _ => rfl
  add_smul a b φ := LinearMap.ext fun n => by
    change φ (MulOpposite.op (a + b) • n) = φ (MulOpposite.op a • n) + φ (MulOpposite.op b • n)
    rw [MulOpposite.op_add, add_smul, map_add]
  zero_smul φ := LinearMap.ext fun n => by
    change φ ((0 : Aᵐᵒᵖ) • n) = 0; rw [zero_smul, map_zero]

instance (K A : Type) [Field K] [Ring A] [Algebra K A]
    (N : Type) [AddCommGroup N] [Module Aᵐᵒᵖ N] [Module K N] [IsScalarTower K Aᵐᵒᵖ N] :
    IsScalarTower K A (DualR K A N) where
  smul_assoc c a φ := LinearMap.ext fun n => by
    change φ (MulOpposite.op (c • a) • n) = c • φ (MulOpposite.op a • n)
    rw [MulOpposite.op_smul, smul_assoc, map_smul]

/-- Restricted `K`-module structure on a left `A`-module. -/
def kModL (K A : Type) [Field K] [Ring A] [Algebra K A]
    (M : Type) [AddCommGroup M] [Module A M] : Module K M :=
  Module.compHom M (algebraMap K A)

lemma kModL_tower (K A : Type) [Field K] [Ring A] [Algebra K A]
    (M : Type) [AddCommGroup M] [Module A M] :
    @IsScalarTower K A M _ _ (kModL K A M).toSMul :=
  letI := kModL K A M
  ⟨fun c a m => by
    change (c • a) • m = algebraMap K A c • (a • m)
    rw [Algebra.smul_def, mul_smul]⟩

/-- Every `A`-linear map is `K`-linear for the restricted scalar actions. -/
def linToKL {K A : Type} [Field K] [Ring A] [Algebra K A]
    {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (f : M →ₗ[A] N) :
    @LinearMap K K _ _ (RingHom.id K) M N _ _ (kModL K A M) (kModL K A N) :=
  letI := kModL K A M
  letI := kModL K A N
  { toFun := f
    map_add' := map_add f
    map_smul' := fun c m => f.map_smul (algebraMap K A c) m }

lemma finite_k_of_finite_A {K A : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    @Module.Finite K M _ _ (kModL K A M) :=
  letI := kModL K A M
  haveI := kModL_tower K A M
  Module.Finite.trans A M

lemma finite_A_of_finite_k {K A : Type} [Field K] [Ring A] [Algebra K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
    [Module.Finite K M] : Module.Finite A M :=
  Module.Finite.of_restrictScalars_finite K A M

/-- `DualR K A Aᵐᵒᵖ` represents `DualL K A M`. -/
def homDualRegEquiv {K A : Type} [Field K] [Ring A] [Algebra K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M] :
    (M →ₗ[A] DualR K A Aᵐᵒᵖ) ≃ DualL K A M where
  toFun f :=
    { toFun := fun m => f m 1
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun c m => by
        have h := f.map_smul (algebraMap K A c) m
        have h1 : f (c • m) 1 = (algebraMap K A c • f m) 1 := by
          rw [show c • m = algebraMap K A c • m from (algebraMap_smul A c m).symm, h]
        change f (c • m) 1 = c • f m 1
        rw [h1]
        change f m (MulOpposite.op (algebraMap K A c) • (1 : Aᵐᵒᵖ)) = c • f m 1
        rw [show MulOpposite.op (algebraMap K A c) • (1 : Aᵐᵒᵖ) = c • (1 : Aᵐᵒᵖ) from by
          rw [← algebraMap_smul Aᵐᵒᵖ c (1 : Aᵐᵒᵖ)]; rfl, map_smul] }
  invFun ℓ :=
    { toFun := fun m =>
        { toFun := fun x => ℓ (x.unop • m)
          map_add' := fun x y => by change ℓ ((x.unop + y.unop) • m) = _; rw [add_smul, map_add]
          map_smul' := fun c x => by
            change ℓ ((c • x.unop) • m) = c • ℓ (x.unop • m)
            rw [smul_assoc, map_smul] }
      map_add' := fun x y => LinearMap.ext fun b => by
        change ℓ (b.unop • (x + y)) = ℓ (b.unop • x) + ℓ (b.unop • y)
        rw [smul_add, map_add]
      map_smul' := fun a m => LinearMap.ext fun b => by
        change ℓ (b.unop • (a • m)) = ℓ ((MulOpposite.op a * b).unop • m)
        rw [MulOpposite.unop_mul, MulOpposite.unop_op, mul_smul] }
  left_inv f := LinearMap.ext fun m => LinearMap.ext fun b => by
    change f (b.unop • m) 1 = f m b
    rw [f.map_smul b.unop m]
    change f m (MulOpposite.op b.unop • (1 : Aᵐᵒᵖ)) = f m b
    simp
  right_inv ℓ := LinearMap.ext fun m => by change ℓ ((1 : A) • m) = ℓ m; rw [one_smul]

/-- `DualR K A Aᵐᵒᵖ` is an injective left `A`-module. -/
lemma dualReg_injective {K A : Type} [Field K] [Ring A] [Algebra K A] :
    Module.Injective A (DualR K A Aᵐᵒᵖ) where
  out X Y _ _ _ _ f hf g := by
    letI := kModL K A X
    letI := kModL K A Y
    haveI := kModL_tower K A X
    haveI := kModL_tower K A Y
    let ℓ : X →ₗ[K] K := homDualRegEquiv X g
    let fk : X →ₗ[K] Y := linToKL f
    have hfk : Function.Injective fk := hf
    obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective fk (LinearMap.ker_eq_bot.mpr hfk)
    let μ : DualL K A Y := ℓ.comp r
    refine ⟨(homDualRegEquiv Y).symm μ, fun x => LinearMap.ext fun b => ?_⟩
    change ℓ (r (b.unop • f x)) = g x b
    have h1 : b.unop • f x = f (b.unop • x) := (f.map_smul b.unop x).symm
    rw [h1, show r (f (b.unop • x)) = b.unop • x from LinearMap.congr_fun hr (b.unop • x)]
    exact LinearMap.congr_fun (LinearMap.congr_fun ((homDualRegEquiv X).left_inv g) x) b

/-- Dual of a right `A`-linear map is a left `A`-linear map. -/
def dualRMap {K A : Type} [Field K] [Ring A] [Algebra K A]
    {M N : Type} [AddCommGroup M] [Module Aᵐᵒᵖ M] [Module K M] [IsScalarTower K Aᵐᵒᵖ M]
    [AddCommGroup N] [Module Aᵐᵒᵖ N] [Module K N] [IsScalarTower K Aᵐᵒᵖ N]
    (f : M →ₗ[Aᵐᵒᵖ] N) : DualR K A N →ₗ[A] DualR K A M where
  toFun φ :=
    { toFun := fun m => φ (f m)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun c m => by
        have h : f (c • m) = c • f m := by
          rw [show c • m = algebraMap K Aᵐᵒᵖ c • m from (algebraMap_smul Aᵐᵒᵖ c m).symm,
              f.map_smul, algebraMap_smul]
        change φ (f (c • m)) = c • φ (f m)
        rw [h, map_smul] }
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' a φ := LinearMap.ext fun m => by
    show φ (MulOpposite.op a • f m) = φ (f (MulOpposite.op a • m))
    exact congrArg φ (f.map_smul (MulOpposite.op a) m).symm

/-- A retract of an injective module is injective. -/
lemma injective_of_retract {A M I : Type} [Ring A]
    [AddCommGroup M] [Module A M] [AddCommGroup I] [Module A I]
    (hI : Module.Injective A I) (i : M →ₗ[A] I) (p : I →ₗ[A] M) (hpi : p.comp i = LinearMap.id) :
    Module.Injective A M where
  out X Y _ _ _ _ f hf g := by
    obtain ⟨h, hh⟩ := hI.out f hf (i.comp g)
    refine ⟨p.comp h, fun x => ?_⟩
    change p (h (f x)) = g x
    rw [hh x]
    exact LinearMap.congr_fun hpi (g x)

/-- Product of two injective modules is injective. -/
lemma injective_prod {A M N : Type} [Ring A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (hM : Module.Injective A M) (hN : Module.Injective A N) :
    Module.Injective A (M × N) where
  out X Y _ _ _ _ f hf g := by
    obtain ⟨h1, hh1⟩ := hM.out f hf ((LinearMap.fst A M N).comp g)
    obtain ⟨h2, hh2⟩ := hN.out f hf ((LinearMap.snd A M N).comp g)
    exact ⟨h1.prod h2, fun x => Prod.ext (hh1 x) (hh2 x)⟩

/-- Finite product of injective modules is injective. -/
lemma injective_pi {A : Type} [Ring A] {ι : Type} [Fintype ι]
    (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]
    (hM : ∀ i, Module.Injective A (M i)) :
    Module.Injective A ((i : ι) → M i) where
  out X Y _ _ _ _ f hf g := by
    have hex : ∀ i, ∃ h : Y →ₗ[A] M i, ∀ x, h (f x) = (g x) i := fun i =>
      (hM i).out f hf ((LinearMap.proj i).comp g)
    choose h hh using hex
    exact ⟨LinearMap.pi h, fun x => funext fun i => hh i x⟩

/-- Finite product of projective modules is projective. -/
lemma projective_pi {A : Type} [Ring A] {ι : Type} [Fintype ι]
    (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]
    (hM : ∀ i, Module.Projective A (M i)) :
    Module.Projective A ((i : ι) → M i) := by
  classical
  have hret : ∀ i, ∃ (s : M i →ₗ[A] (M i →₀ A)) (p : (M i →₀ A) →ₗ[A] M i),
      p.comp s = LinearMap.id := fun i => by
    obtain ⟨s, hs⟩ := (hM i).out
    exact ⟨s, Finsupp.linearCombination A id, LinearMap.ext hs⟩
  choose s p hps using hret
  let σ : ((i : ι) → M i) →ₗ[A] ((Σ i : ι, M i) →₀ A) :=
    { toFun := fun x => ∑ i : ι, (Finsupp.lmapDomain A A (Sigma.mk i)) (s i (x i))
      map_add' := fun x y => by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun a x => by simp [map_smul, Finset.smul_sum] }
  let π : ((Σ i : ι, M i) →₀ A) →ₗ[A] ((i : ι) → M i) :=
    Finsupp.linearCombination A (fun q => Pi.single q.1 (p q.1 (Finsupp.single q.2 1)))
  have hcomp : π.comp σ = LinearMap.id := by
    refine LinearMap.ext fun x => funext fun j => ?_
    change (π (∑ i : ι, Finsupp.lmapDomain A A (Sigma.mk i) (s i (x i)))) j = x j
    rw [map_sum, Finset.sum_apply]
    have hterm : ∀ i : ι, (π (Finsupp.lmapDomain A A (Sigma.mk i) (s i (x i)))) j =
        if i = j then p j (s j (x j)) else 0 := fun i => by
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        refine Finsupp.induction_linear (s i (x i)) (by simp) ?_ ?_
        · intro a b ha hb; rw [map_add, map_add, Pi.add_apply, map_add, ha, hb]
        · intro c a
          rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
          simp only [π, Finsupp.linearCombination_single, Pi.smul_apply, Pi.single_eq_same]
          rw [show a • p i (Finsupp.single c 1) = p i (a • Finsupp.single c 1) from
            (map_smul _ _ _).symm, Finsupp.smul_single, smul_eq_mul, mul_one]
      · rw [if_neg hij]
        refine Finsupp.induction_linear (s i (x i)) (by simp) ?_ ?_
        · intro a b ha hb; rw [map_add, map_add, Pi.add_apply, ha, hb, add_zero]
        · intro c a
          rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
          simp [π, Finsupp.linearCombination_single, Pi.single_eq_of_ne (Ne.symm hij)]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact LinearMap.congr_fun (hps j) (x j)
  exact Module.Projective.of_split σ π hcomp

/-- A retract of a projective module is projective. -/
lemma projective_of_retract {A M P : Type} [Ring A]
    [AddCommGroup M] [Module A M] [AddCommGroup P] [Module A P]
    (hP : Module.Projective A P) (i : M →ₗ[A] P) (p : P →ₗ[A] M) (hpi : p.comp i = LinearMap.id) :
    Module.Projective A M := by
  haveI := hP
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (Finsupp.linearCombination A (id : P → P)) (LinearMap.id : P →ₗ[A] P)
    (fun y => ⟨Finsupp.single y 1, by simp⟩)
  exact Module.Projective.of_split (s.comp i) (p.comp (Finsupp.linearCombination A id)) (by
    ext x
    change p ((Finsupp.linearCombination A id) (s (i x))) = x
    have h1 := LinearMap.congr_fun hs (i x)
    change (Finsupp.linearCombination A id) (s (i x)) = i x at h1
    rw [h1]
    exact LinearMap.congr_fun hpi x)

/-- `Module.Injective` transports across a linear equivalence. -/
lemma injective_of_equiv {A M N : Type} [Ring A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (hM : Module.Injective A M) (e : M ≃ₗ[A] N) : Module.Injective A N :=
  injective_of_retract hM e.symm.toLinearMap e.toLinearMap (by ext; simp)

/-- `Module.Projective` transports across a linear equivalence. -/
lemma projective_of_equiv {A M N : Type} [Ring A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (hM : Module.Projective A M) (e : M ≃ₗ[A] N) : Module.Projective A N :=
  projective_of_retract hM e.symm.toLinearMap e.toLinearMap (by ext; simp)

/-! ### Fitting lemma and primitive idempotents -/

lemma fitting_local {K A : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hM : IsIndecomposable A M) :
    (∀ f : M →ₗ[A] M, Function.Bijective f ∨ ∃ n : ℕ, f ^ n = 0) ∧
    (∀ f g : M →ₗ[A] M, ¬ Function.Bijective f → ¬ Function.Bijective g →
      ¬ Function.Bijective (f + g)) := by
  letI := kModL K A M
  haveI := kModL_tower K A M
  haveI : Module.Finite K M := finite_k_of_finite_A M
  let d : ℕ := Module.finrank K M
  have hfit : ∀ f : M →ₗ[A] M, Function.Bijective f ∨ ∃ n : ℕ, f ^ n = 0 := fun f => by
    let fk : M →ₗ[K] M := linToKL f
    have hker_mono : Monotone (fun n : ℕ => LinearMap.ker (fk ^ n)) := fun a b hab x hx => by
      have hx' : (fk ^ a) x = 0 := hx
      show (fk ^ b) x = 0
      have : b = (b - a) + a := by omega
      rw [this, pow_add]; change (fk ^ (b - a)) ((fk ^ a) x) = 0; rw [hx', map_zero]
    have hker_bd : ∃ k : ℕ, k ≤ d ∧ LinearMap.ker (fk ^ k) = LinearMap.ker (fk ^ (k + 1)) := by
      by_contra h
      push Not at h
      have hinc : ∀ k, k ≤ d + 1 → k ≤ Module.finrank K (LinearMap.ker (fk ^ k)) := by
        intro k hk
        induction k with
        | zero => exact Nat.zero_le _
        | succ k ih =>
          have hlt : LinearMap.ker (fk ^ k) < LinearMap.ker (fk ^ (k + 1)) :=
            lt_of_le_of_ne (hker_mono (Nat.le_succ k)) (h k (by omega))
          have hfl := Submodule.finrank_lt_finrank_of_lt hlt
          have := ih (by omega); omega
      have h1 := hinc (d + 1) le_rfl
      have h2 := Submodule.finrank_le (LinearMap.ker (fk ^ (d + 1)))
      omega
    obtain ⟨k, _, hk⟩ := hker_bd
    have hpow_eq : ∀ n : ℕ, ∀ z : M, (fk ^ n) z = (f ^ n) z := fun n => by
      induction n with
      | zero => intro z; rfl
      | succ n ih => intro z; change (fk ^ n) (f z) = (f ^ n) (f z); exact ih (f z)
    have hdisj : Disjoint (LinearMap.ker (f ^ k)) (LinearMap.range (f ^ k)) := by
      rw [Submodule.disjoint_def]
      rintro x hx ⟨y, rfl⟩
      have hx' : (f ^ k) ((f ^ k) y) = 0 := hx
      have h1 : (fk ^ (k + k)) y = 0 := by
        rw [pow_add]; change (fk ^ k) ((fk ^ k) y) = 0; rw [hpow_eq, hpow_eq, hx']
      have hstep : ∀ t : ℕ, LinearMap.ker (fk ^ (k + t)) = LinearMap.ker (fk ^ k) := fun t => by
        induction t with
        | zero => simp
        | succ t ih =>
          refine le_antisymm ?_ (hker_mono (by omega))
          intro z hz
          have hz0 : (fk ^ (k + (t + 1))) z = 0 := hz
          have hz1 : (fk ^ (k + 1)) ((fk ^ t) z) = 0 := by
            have : k + (t + 1) = (k + 1) + t := by omega
            rw [this, pow_add] at hz0; exact hz0
          have hz2 : (fk ^ k) ((fk ^ t) z) = 0 := by
            have : (fk ^ t) z ∈ LinearMap.ker (fk ^ (k + 1)) := hz1
            rw [← hk] at this; exact this
          have : (fk ^ (k + t)) z = 0 := by rw [pow_add]; exact hz2
          show z ∈ LinearMap.ker (fk ^ k)
          rw [← ih]; exact this
      have hy : (fk ^ k) y = 0 := by
        have : y ∈ LinearMap.ker (fk ^ (k + k)) := h1
        rw [hstep k] at this; exact this
      rw [← hpow_eq]; exact hy
    have hcod : LinearMap.ker (f ^ k) ⊔ LinearMap.range (f ^ k) = ⊤ := by
      have hsum : Module.finrank K (LinearMap.range (fk ^ k)) +
          Module.finrank K (LinearMap.ker (fk ^ k)) = d :=
        LinearMap.finrank_range_add_finrank_ker (fk ^ k)
      have hdisjk : Disjoint (LinearMap.ker (fk ^ k)) (LinearMap.range (fk ^ k)) := by
        rw [Submodule.disjoint_def]
        rintro x h1 ⟨y, rfl⟩
        have h1' : (f ^ k) ((f ^ k) y) = 0 := by
          have : (fk ^ k) ((fk ^ k) y) = 0 := h1
          rwa [hpow_eq, hpow_eq] at this
        have := Submodule.disjoint_def.mp hdisj ((f ^ k) y) h1' ⟨y, rfl⟩
        rwa [hpow_eq]
      have hsupk : Module.finrank K (LinearMap.ker (fk ^ k) ⊔ LinearMap.range (fk ^ k) : Submodule K M) = d := by
        have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (fk ^ k)) (LinearMap.range (fk ^ k))
        rw [hdisjk.eq_bot, finrank_bot, add_zero] at this
        omega
      have htopK : (LinearMap.ker (fk ^ k) ⊔ LinearMap.range (fk ^ k) : Submodule K M) = ⊤ :=
        Submodule.eq_top_of_finrank_eq hsupk
      rw [eq_top_iff]; intro x _
      have hx : x ∈ (LinearMap.ker (fk ^ k) ⊔ LinearMap.range (fk ^ k) : Submodule K M) := by
        rw [htopK]; trivial
      rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
      have ha' : a ∈ LinearMap.ker (f ^ k) := by
        have : (fk ^ k) a = 0 := ha; rwa [hpow_eq] at this
      have hb' : b ∈ LinearMap.range (f ^ k) := by
        obtain ⟨y, hy⟩ := hb; exact ⟨y, by rwa [← hpow_eq]⟩
      exact Submodule.add_mem_sup ha' hb'
    rcases hM.2 (LinearMap.ker (f ^ k)) (LinearMap.range (f ^ k)) ⟨hdisj, codisjoint_iff.mpr hcod⟩ with hker | hran
    · left
      have hinj : Function.Injective (fk ^ k) := by
        refine LinearMap.ker_eq_bot.mp (Submodule.eq_bot_iff _ |>.mpr fun x hx => ?_)
        have : (f ^ k) x = 0 := by have : (fk ^ k) x = 0 := hx; rwa [hpow_eq] at this
        exact (Submodule.eq_bot_iff _).mp hker x this
      have hbij : Function.Bijective (fk ^ k) :=
        ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      by_cases hk0 : k = 0
      · subst hk0
        have hker1 : LinearMap.ker fk = ⊥ := by
          rw [show LinearMap.ker fk = LinearMap.ker (fk ^ 1) from rfl, ← hk]
          exact (Submodule.eq_bot_iff _).mpr fun x hx => by
            have : (f ^ 0) x = 0 := by have : (fk ^ 0) x = 0 := hx; rwa [hpow_eq] at this
            exact (Submodule.eq_bot_iff _).mp hker x this
        have hinj1 : Function.Injective fk := LinearMap.ker_eq_bot.mp hker1
        exact ⟨hinj1, LinearMap.injective_iff_surjective.mp hinj1⟩
      · have hfk_inj : Function.Injective fk := fun x y hxy => by
          apply hbij.1
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          rw [pow_succ]; change (fk ^ m) (fk x) = (fk ^ m) (fk y); rw [hxy]
        exact ⟨hfk_inj, LinearMap.injective_iff_surjective.mp hfk_inj⟩
    · right
      refine ⟨k, LinearMap.ext fun x => ?_⟩
      have : (f ^ k) x ∈ LinearMap.range (f ^ k) := ⟨x, rfl⟩
      rw [hran] at this; exact this
  refine ⟨hfit, fun f g hf hg hfg => ?_⟩
  let u : M ≃ₗ[A] M := LinearEquiv.ofBijective (f + g) hfg
  let f' : M →ₗ[A] M := u.symm.toLinearMap.comp f
  let g' : M →ₗ[A] M := u.symm.toLinearMap.comp g
  have hnf' : ¬ Function.Bijective f' := fun h =>
    hf (by
      have heq : f = u.toLinearMap.comp f' := by ext x; simp [f']
      rw [heq]; exact u.bijective.comp h)
  obtain ⟨n, hn⟩ := (hfit f').resolve_left hnf'
  have hsum : f' + g' = LinearMap.id := by
    ext x; change u.symm (f x) + u.symm (g x) = x
    rw [← map_add]; exact u.symm_apply_apply x
  have hg'_eq : g' = LinearMap.id - f' := by
    ext x; have := LinearMap.congr_fun hsum x
    change f' x + g' x = x at this
    exact eq_sub_of_add_eq' this
  let inv : M →ₗ[A] M := ∑ i ∈ Finset.range n, f' ^ i
  have hmul : g'.comp inv = LinearMap.id := by
    rw [hg'_eq]
    have ht : (LinearMap.id - f') * ∑ i ∈ Finset.range n, f' ^ i = 1 - f' ^ n := by
      have h := mul_geom_sum f' n
      have hneg := congrArg Neg.neg h
      rw [neg_sub, ← neg_mul, neg_sub] at hneg
      exact hneg
    change (LinearMap.id - f') * inv = 1
    rw [ht, hn, sub_zero]
  have hginj : Function.Injective g' := by
    have hcomm : inv * g' = 1 := by
      rw [hg'_eq]
      have ht : (∑ i ∈ Finset.range n, f' ^ i) * (LinearMap.id - f') = 1 - f' ^ n := by
        have h := geom_sum_mul f' n
        have hneg := congrArg Neg.neg h
        rw [neg_sub, ← mul_neg, neg_sub] at hneg
        exact hneg
      change inv * (LinearMap.id - f') = 1
      rw [ht, hn, sub_zero]
    exact Function.LeftInverse.injective (fun x => LinearMap.congr_fun hcomm x)
  have hg'bij : Function.Bijective g' :=
    ⟨hginj, fun y => ⟨inv y, LinearMap.congr_fun hmul y⟩⟩
  exact hg (by
    have heq : g = u.toLinearMap.comp g' := by ext x; simp [g']
    rw [heq]; exact u.bijective.comp hg'bij)

def IsPrimIdem {A : Type} [Ring A] (e : A) : Prop :=
  e * e = e ∧ e ≠ 0 ∧ ∀ x : A, x * x = x → e * x = x → x * e = x → x = 0 ∨ x = e

private lemma exists_prim_idem_decomp_aux {K A : Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] :
    ∀ (d : ℕ) (e : A), e * e = e →
      Module.finrank K (Submodule.span K {a : A | e * a = a ∧ a * e = a}) ≤ d →
      ∃ (m : ℕ) (es : Fin m → A),
        (∀ i, IsPrimIdem (es i)) ∧
        (∀ i, e * es i = es i ∧ es i * e = es i) ∧
        (∀ i j, i ≠ j → es i * es j = 0) ∧
        ∑ i, es i = e := by
  intro d
  induction d with
  | zero =>
    intro e he hd
    have hsub : Subsingleton (Submodule.span K {a : A | e * a = a ∧ a * e = a}) :=
      Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hd)
    have hmem : e ∈ Submodule.span K {a : A | e * a = a ∧ a * e = a} :=
      Submodule.subset_span ⟨he, he⟩
    have he0 : e = 0 := congrArg Subtype.val (Subsingleton.elim ⟨e, hmem⟩ 0)
    exact ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp [he0]⟩
  | succ d ih =>
    intro e he hd
    by_cases he0 : e = 0
    · exact ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp [he0]⟩
    by_cases hp : ∀ x : A, x * x = x → e * x = x → x * e = x → x = 0 ∨ x = e
    · exact ⟨1, fun _ => e, fun _ => ⟨he, he0, hp⟩, fun _ => ⟨he, he⟩,
        fun i j hij => absurd (Subsingleton.elim i j) hij, by simp⟩
    push Not at hp
    obtain ⟨x, hx2, hex, hxe, hx0, hxne⟩ := hp
    let y : A := e - x
    have hy2 : y * y = y := by
      show (e - x) * (e - x) = e - x
      rw [mul_sub, sub_mul, sub_mul, he, hxe, hex, hx2]; abel
    have hey : e * y = y := by show e * (e - x) = e - x; rw [mul_sub, he, hex]
    have hye : y * e = y := by show (e - x) * e = e - x; rw [sub_mul, he, hxe]
    have hy0 : y ≠ 0 := fun h => hxne (sub_eq_zero.mp h).symm
    have hxy : x * y = 0 := by show x * (e - x) = 0; rw [mul_sub, hxe, hx2, sub_self]
    have hyx : y * x = 0 := by show (e - x) * x = 0; rw [sub_mul, hex, hx2, sub_self]
    let Ce : Submodule K A :=
      { carrier := {a : A | e * a = a ∧ a * e = a}
        zero_mem' := ⟨mul_zero e, zero_mul e⟩
        add_mem' := fun ha hb => ⟨by rw [mul_add, ha.1, hb.1], by rw [add_mul, ha.2, hb.2]⟩
        smul_mem' := fun c a ha => ⟨by rw [mul_smul_comm, ha.1], by rw [smul_mul_assoc, ha.2]⟩ }
    let Cx : Submodule K A :=
      { carrier := {a : A | x * a = a ∧ a * x = a}
        zero_mem' := ⟨mul_zero x, zero_mul x⟩
        add_mem' := fun ha hb => ⟨by rw [mul_add, ha.1, hb.1], by rw [add_mul, ha.2, hb.2]⟩
        smul_mem' := fun c a ha => ⟨by rw [mul_smul_comm, ha.1], by rw [smul_mul_assoc, ha.2]⟩ }
    let Cy : Submodule K A :=
      { carrier := {a : A | y * a = a ∧ a * y = a}
        zero_mem' := ⟨mul_zero y, zero_mul y⟩
        add_mem' := fun ha hb => ⟨by rw [mul_add, ha.1, hb.1], by rw [add_mul, ha.2, hb.2]⟩
        smul_mem' := fun c a ha => ⟨by rw [mul_smul_comm, ha.1], by rw [smul_mul_assoc, ha.2]⟩ }
    have hCx_le : Cx ≤ Ce := fun a ha =>
      ⟨by rw [← ha.1, ← mul_assoc, hex], by rw [← ha.2, mul_assoc, hxe]⟩
    have hCy_le : Cy ≤ Ce := fun a ha =>
      ⟨by rw [← ha.1, ← mul_assoc, hey], by rw [← ha.2, mul_assoc, hye]⟩
    have hlt_x : Cx < Ce := lt_of_le_of_ne hCx_le fun heq => by
      have hym : y ∈ Cx := heq ▸ ⟨hey, hye⟩
      exact hy0 (by rw [← hym.1, hxy])
    have hlt_y : Cy < Ce := lt_of_le_of_ne hCy_le fun heq => by
      have hxm : x ∈ Cy := heq ▸ ⟨hex, hxe⟩
      exact hx0 (by rw [← hxm.1, hyx])
    have hspan_e : Submodule.span K {a : A | e * a = a ∧ a * e = a} = Ce := Submodule.span_eq Ce
    have hspan_x : Submodule.span K {a : A | x * a = a ∧ a * x = a} = Cx := Submodule.span_eq Cx
    have hspan_y : Submodule.span K {a : A | y * a = a ∧ a * y = a} = Cy := Submodule.span_eq Cy
    have hfx_lt : Module.finrank K Cx < Module.finrank K Ce := Submodule.finrank_lt_finrank_of_lt hlt_x
    have hfy_lt : Module.finrank K Cy < Module.finrank K Ce := Submodule.finrank_lt_finrank_of_lt hlt_y
    rw [hspan_e] at hd
    obtain ⟨mx, ex, hex_p, hex_b, hex_o, hex_s⟩ := ih x hx2 (by rw [hspan_x]; omega)
    obtain ⟨my, ey, hey_p, hey_b, hey_o, hey_s⟩ := ih y hy2 (by rw [hspan_y]; omega)
    let es : Fin (mx + my) → A := Fin.addCases ex ey
    refine ⟨mx + my, es, ?_, ?_, ?_, ?_⟩
    · intro k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simpa [es] using hex_p i
      · simpa [es] using hey_p j
    · intro k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · have hb := hex_b i
        simp only [es, Fin.addCases_left]
        exact ⟨by rw [← hb.1, ← mul_assoc, hex], by rw [← hb.2, mul_assoc, hxe]⟩
      · have hb := hey_b j
        simp only [es, Fin.addCases_right]
        exact ⟨by rw [← hb.1, ← mul_assoc, hey], by rw [← hb.2, mul_assoc, hye]⟩
    · intro k1 k2 hne
      induction k1 using Fin.addCases with
      | left i1 =>
        induction k2 using Fin.addCases with
        | left i2 =>
          simp only [es, Fin.addCases_left]
          exact hex_o i1 i2 (fun h => hne (by rw [h]))
        | right j2 =>
          simp only [es, Fin.addCases_left, Fin.addCases_right]
          rw [← (hex_b i1).2, ← (hey_b j2).1, mul_assoc, ← mul_assoc x y, hxy, zero_mul, mul_zero]
      | right j1 =>
        induction k2 using Fin.addCases with
        | left i2 =>
          simp only [es, Fin.addCases_right, Fin.addCases_left]
          rw [← (hey_b j1).2, ← (hex_b i2).1, mul_assoc, ← mul_assoc y x, hyx, zero_mul, mul_zero]
        | right j2 =>
          simp only [es, Fin.addCases_right]
          exact hey_o j1 j2 (fun h => hne (by rw [h]))
    · rw [Fin.sum_univ_add]
      simp only [es, Fin.addCases_left, Fin.addCases_right, hex_s, hey_s]
      exact add_sub_cancel x e

lemma exists_prim_idem_decomp {K A : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] :
    ∃ (m : ℕ) (es : Fin m → A),
      (∀ i, IsPrimIdem (es i)) ∧
      (∀ i j, i ≠ j → es i * es j = 0) ∧
      ∑ i, es i = 1 := by
  obtain ⟨m, es, hp, _, ho, hs⟩ := exists_prim_idem_decomp_aux (K := K) (A := A)
    (Module.finrank K (Submodule.span K {a : A | (1 : A) * a = a ∧ a * 1 = a})) 1 (mul_one 1) le_rfl
  exact ⟨m, es, hp, ho, hs⟩

def leftProj {A : Type} [Ring A] (e : A) : Submodule A A where
  carrier := {a : A | a * e = a}
  zero_mem' := zero_mul e
  add_mem' ha hb := by change (_ + _) * e = _; rw [add_mul, ha, hb]
  smul_mem' r a ha := by change (r * a) * e = r * a; rw [mul_assoc, ha]

def rightProj {A : Type} [Ring A] (e : A) : Submodule Aᵐᵒᵖ Aᵐᵒᵖ where
  carrier := {a : Aᵐᵒᵖ | a * MulOpposite.op e = a}
  zero_mem' := zero_mul _
  add_mem' ha hb := by change (_ + _) * MulOpposite.op e = _; rw [add_mul, ha, hb]
  smul_mem' r a ha := by change (r * a) * MulOpposite.op e = r * a; rw [mul_assoc, ha]

lemma leftProj_finite_and_proj {A : Type} [Ring A] {e : A} (he : e * e = e) :
    Module.Finite A (leftProj e) ∧ Module.Projective A (leftProj e) := by
  let p : A →ₗ[A] leftProj e :=
    { toFun := fun a => ⟨a * e, by change (a * e) * e = a * e; rw [mul_assoc, he]⟩
      map_add' := fun x y => Subtype.ext (add_mul x y e)
      map_smul' := fun r a => Subtype.ext (mul_assoc r a e) }
  have hps : p.comp (leftProj e).subtype = LinearMap.id :=
    LinearMap.ext fun ⟨_, ha⟩ => Subtype.ext ha
  exact ⟨Module.Finite.of_surjective p (fun x => ⟨x.1, LinearMap.congr_fun hps x⟩),
    Module.Projective.of_split (leftProj e).subtype p hps⟩

lemma rightProj_finite_and_proj {A : Type} [Ring A] {e : A} (he : e * e = e) :
    Module.Finite Aᵐᵒᵖ (rightProj e) ∧ Module.Projective Aᵐᵒᵖ (rightProj e) := by
  let p : Aᵐᵒᵖ →ₗ[Aᵐᵒᵖ] rightProj e :=
    { toFun := fun a => ⟨a * MulOpposite.op e, by
        change (a * MulOpposite.op e) * MulOpposite.op e = a * MulOpposite.op e
        rw [mul_assoc, ← MulOpposite.op_mul, he]⟩
      map_add' := fun x y => Subtype.ext (add_mul x y _)
      map_smul' := fun r a => Subtype.ext (mul_assoc r a _) }
  have hps : p.comp (rightProj e).subtype = LinearMap.id :=
    LinearMap.ext fun ⟨_, ha⟩ => Subtype.ext ha
  exact ⟨Module.Finite.of_surjective p (fun x => ⟨x.1, LinearMap.congr_fun hps x⟩),
    Module.Projective.of_split (rightProj e).subtype p hps⟩

lemma isIndecomposable_leftProj {A : Type} [Ring A] {e : A} (he : IsPrimIdem e) :
    IsIndecomposable A (leftProj e) := by
  refine ⟨⟨⟨e, he.1⟩, 0, fun h => he.2.1 (congrArg Subtype.val h)⟩, fun N₁ N₂ hc => ?_⟩
  let φ : leftProj e →ₗ[A] leftProj e := N₁.subtype.comp (N₁.projectionOnto N₂ hc)
  have hφ : ∀ u, φ (φ u) = φ u := fun u => by
    change (N₁.projectionOnto N₂ hc ((N₁.projectionOnto N₂ hc u) : leftProj e) : leftProj e) = _
    rw [Submodule.projectionOnto_apply_left hc (N₁.projectionOnto N₂ hc u)]; rfl
  let x : A := (φ ⟨e, he.1⟩).1
  have hxe : x * e = x := (φ ⟨e, he.1⟩).2
  have hex : e * x = x := by
    have h1 := φ.map_smul e ⟨e, he.1⟩
    rw [show e • (⟨e, he.1⟩ : leftProj e) = ⟨e, he.1⟩ from Subtype.ext he.1] at h1
    exact (congrArg Subtype.val h1).symm
  have hx2 : x * x = x := by
    have h1 := φ.map_smul x ⟨e, he.1⟩
    rw [show x • (⟨e, he.1⟩ : leftProj e) = ⟨x, hxe⟩ from Subtype.ext hxe, hφ ⟨e, he.1⟩] at h1
    exact (congrArg Subtype.val h1).symm
  have hφ_eq : ∀ u : leftProj e, (φ u).1 = u.1 * x := fun ⟨a, ha⟩ => by
    have h1 := φ.map_smul a ⟨e, he.1⟩
    rw [show a • (⟨e, he.1⟩ : leftProj e) = ⟨a, ha⟩ from Subtype.ext ha] at h1
    exact congrArg Subtype.val h1
  rcases he.2.2 x hx2 hex hxe with hx0 | hxe_eq
  · left; rw [eq_bot_iff]; intro u hu
    have h1 : φ u = u := congrArg Subtype.val (Submodule.projectionOnto_apply_left hc ⟨u, hu⟩)
    have h2 : u.1 = u.1 * x := by rw [← hφ_eq u, h1]
    rw [hx0, mul_zero] at h2
    exact Subtype.ext h2
  · right; rw [eq_bot_iff]; intro u hu
    have h1 : φ u = 0 := congrArg Subtype.val (Submodule.projectionOnto_apply_right hc ⟨u, hu⟩)
    have h2 : (0 : A) = u.1 * x := by rw [← hφ_eq u, h1]; rfl
    rw [hxe_eq, u.2] at h2
    exact Subtype.ext h2.symm

/-- `DualR K A (rightProj e)` is finite-dimensional over `K`, injective over `A`, and indecomposable. -/
lemma dualRightProj_props {K A : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    {e : A} (he : IsPrimIdem e) :
    Module.Finite A (DualR K A (rightProj e)) ∧
    Module.Injective A (DualR K A (rightProj e)) ∧
    IsIndecomposable A (DualR K A (rightProj e)) := by
  let pR : Aᵐᵒᵖ →ₗ[Aᵐᵒᵖ] rightProj e :=
    { toFun := fun a => ⟨a * MulOpposite.op e, by
        change (a * MulOpposite.op e) * MulOpposite.op e = a * MulOpposite.op e
        rw [mul_assoc, ← MulOpposite.op_mul, he.1]⟩
      map_add' := fun x y => Subtype.ext (add_mul x y _)
      map_smul' := fun r a => Subtype.ext (mul_assoc r a _) }
  have hpR_comp : pR.comp (rightProj e).subtype = LinearMap.id :=
    LinearMap.ext fun ⟨_, ha⟩ => Subtype.ext ha
  have hret : (dualRMap (K := K) (rightProj e).subtype).comp (dualRMap (K := K) pR) = LinearMap.id :=
    LinearMap.ext fun φ => LinearMap.ext fun x => by
      change φ (pR x) = φ x
      have := LinearMap.congr_fun hpR_comp x; change pR x = x at this; rw [this]
  have hinj : Module.Injective A (DualR K A (rightProj e)) :=
    injective_of_retract dualReg_injective (dualRMap pR) (dualRMap (rightProj e).subtype) hret
  let pRK : Aᵐᵒᵖ →ₗ[K] rightProj e :=
    { toFun := pR, map_add' := pR.map_add,
      map_smul' := fun c a => by
        change pR (c • a) = c • pR a
        rw [← algebraMap_smul Aᵐᵒᵖ c a, pR.map_smul, algebraMap_smul] }
  haveI : Module.Finite K (rightProj e) :=
    Module.Finite.of_surjective pRK (fun x => ⟨x.1, LinearMap.congr_fun hpR_comp x⟩)
  have hfinK : Module.Finite K (DualR K A (rightProj e)) :=
    inferInstanceAs (Module.Finite K (rightProj e →ₗ[K] K))
  have hfinA : Module.Finite A (DualR K A (rightProj e)) := finite_A_of_finite_k (K := K) _
  -- Indecomposability: any idempotent endomorphism of `DualR (rightProj e)` dualizes to an idempotent of `e A e`
  have he_op : MulOpposite.op e ∈ rightProj e := by
    change MulOpposite.op e * MulOpposite.op e = MulOpposite.op e
    rw [← MulOpposite.op_mul, he.1]
  have hnt : Nontrivial (DualR K A (rightProj e)) := by
    have hne : (⟨MulOpposite.op e, he_op⟩ : rightProj e) ≠ 0 :=
      fun h => he.2.1 (MulOpposite.op_injective (congrArg Subtype.val h))
    have hinjK : LinearMap.ker (LinearMap.toSpanSingleton K (rightProj e) ⟨MulOpposite.op e, he_op⟩) = ⊥ :=
      LinearMap.ker_eq_bot.mpr fun a b hab => by
        by_contra h
        have h0 : (a - b) • (⟨MulOpposite.op e, he_op⟩ : rightProj e) = 0 := by
          have : LinearMap.toSpanSingleton K (rightProj e) ⟨MulOpposite.op e, he_op⟩ (a - b) = 0 := by
            rw [map_sub, sub_eq_zero]; exact hab
          exact this
        exact hne ((smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr h))
    obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective _ hinjK
    exact ⟨⟨r, 0, fun h => one_ne_zero (show (1 : K) = 0 from by
      have := LinearMap.congr_fun hr 1
      change r ((1 : K) • ⟨MulOpposite.op e, he_op⟩) = 1 at this
      rw [h] at this; exact this.symm)⟩⟩
  refine ⟨hfinA, hinj, hnt, fun N₁ N₂ hc => ?_⟩
  let φ : DualR K A (rightProj e) →ₗ[A] DualR K A (rightProj e) :=
    N₁.subtype.comp (N₁.projectionOnto N₂ hc)
  have hφ : ∀ u, φ (φ u) = φ u := fun u => by
    change (N₁.projectionOnto N₂ hc ((N₁.projectionOnto N₂ hc u) : DualR K A (rightProj e)) :
      DualR K A (rightProj e)) = _
    rw [Submodule.projectionOnto_apply_left hc (N₁.projectionOnto N₂ hc u)]; rfl
  let ev : rightProj e ≃ₗ[K] (DualR K A (rightProj e) →ₗ[K] K) :=
    Module.evalEquiv K (rightProj e)
  -- Dualize `φ` to an `Aᵐᵒᵖ`-linear idempotent `ψ` on `rightProj e`
  let φK : DualR K A (rightProj e) →ₗ[K] DualR K A (rightProj e) :=
    { toFun := φ, map_add' := φ.map_add,
      map_smul' := fun c u => by
        have h1 : c • u = algebraMap K A c • u := LinearMap.ext fun r => by
          change c • u r = u (MulOpposite.op (algebraMap K A c) • r)
          rw [show MulOpposite.op (algebraMap K A c) • r = c • r from by
            rw [← algebraMap_smul Aᵐᵒᵖ c r]; rfl, map_smul]
        have h2 : c • φ u = algebraMap K A c • φ u := LinearMap.ext fun r => by
          change c • φ u r = φ u (MulOpposite.op (algebraMap K A c) • r)
          rw [show MulOpposite.op (algebraMap K A c) • r = c • r from by
            rw [← algebraMap_smul Aᵐᵒᵖ c r]; rfl, map_smul]
        change φ (c • u) = c • φ u
        rw [h1, φ.map_smul, ← h2] }
  let ψ : rightProj e →ₗ[Aᵐᵒᵖ] rightProj e :=
    { toFun := fun r => ev.symm ((ev r).comp φK)
      map_add' := fun r₁ r₂ => by
        apply ev.injective; exact LinearMap.ext fun u => by
          rw [ev.apply_symm_apply, map_add ev, map_add ev, LinearMap.add_apply,
              ev.apply_symm_apply, ev.apply_symm_apply]
          rfl
      map_smul' := fun a r => by
        apply ev.injective; exact LinearMap.ext fun u => by
          have h1 : φ (a.unop • u) = a.unop • φ u := φ.map_smul a.unop u
          rw [ev.apply_symm_apply]
          change (φ u) (a • r) = (a.unop • u) (ev.symm ((ev r).comp φK))
          change (φ u) (a • r) = (ev (ev.symm ((ev r).comp φK))) (a.unop • u)
          rw [ev.apply_symm_apply]
          change (φ u) (a • r) = (φ (a.unop • u)) r
          rw [h1]; rfl }
  have hψ_eval : ∀ (r : rightProj e) (u : DualR K A (rightProj e)),
      (u : rightProj e →ₗ[K] K) (ψ r) = (φ u : rightProj e →ₗ[K] K) r := fun r u => by
    change ev (ev.symm ((ev r).comp φK)) u = (φ u : rightProj e →ₗ[K] K) r
    exact LinearMap.congr_fun (ev.apply_symm_apply ((ev r).comp φK)) u
  have hψ_idem : ∀ r, ψ (ψ r) = ψ r := fun r => by
    apply ev.injective; exact LinearMap.ext fun u => by
      change (u : rightProj e →ₗ[K] K) (ψ (ψ r)) = (u : rightProj e →ₗ[K] K) (ψ r)
      rw [hψ_eval (ψ r) u, hψ_eval r (φ u), hφ u, ← hψ_eval r u]
  let x : A := (ψ ⟨MulOpposite.op e, he_op⟩).1.unop
  have hex : e * x = x := congrArg MulOpposite.unop (ψ ⟨MulOpposite.op e, he_op⟩).2
  have hxe : x * e = x := by
    have h1 := ψ.map_smul (MulOpposite.op e) ⟨MulOpposite.op e, he_op⟩
    rw [show MulOpposite.op e • (⟨MulOpposite.op e, he_op⟩ : rightProj e) = ⟨MulOpposite.op e, he_op⟩
      from Subtype.ext he_op] at h1
    exact (congrArg (fun p : rightProj e => p.1.unop) h1).symm
  have hx2 : x * x = x := by
    have h1 := ψ.map_smul (MulOpposite.op x) ⟨MulOpposite.op e, he_op⟩
    have h2 : MulOpposite.op x • (⟨MulOpposite.op e, he_op⟩ : rightProj e) =
        ψ ⟨MulOpposite.op e, he_op⟩ := Subtype.ext (by
      change MulOpposite.op x * MulOpposite.op e = (ψ ⟨MulOpposite.op e, he_op⟩).1
      rw [← MulOpposite.op_mul, hex]; rfl)
    rw [h2, hψ_idem] at h1
    exact (congrArg (fun p : rightProj e => p.1.unop) h1).symm
  have hψ_eq : ∀ r : rightProj e, (ψ r).1 = r.1 * MulOpposite.op x := fun ⟨a, ha⟩ => by
    have h1 := ψ.map_smul a ⟨MulOpposite.op e, he_op⟩
    rw [show a • (⟨MulOpposite.op e, he_op⟩ : rightProj e) = ⟨a, ha⟩ from Subtype.ext ha] at h1
    exact congrArg Subtype.val h1
  rcases he.2.2 x hx2 hex hxe with hx0 | hxe_eq
  · left; rw [eq_bot_iff]; intro u hu
    have h1 : φ u = u := congrArg Subtype.val (Submodule.projectionOnto_apply_left hc ⟨u, hu⟩)
    exact LinearMap.ext fun r => by
      have h2 : (u : rightProj e →ₗ[K] K) r = (u : rightProj e →ₗ[K] K) (ψ r) := by
        rw [hψ_eval, h1]
      have h3 : ψ r = 0 := Subtype.ext (by rw [hψ_eq r, hx0, MulOpposite.op_zero, mul_zero]; rfl)
      change (u : rightProj e →ₗ[K] K) r = 0
      rw [h2, h3, map_zero]
  · right; rw [eq_bot_iff]; intro u hu
    have h1 : φ u = 0 := congrArg Subtype.val (Submodule.projectionOnto_apply_right hc ⟨u, hu⟩)
    exact LinearMap.ext fun r => by
      have h2 : (0 : K) = (u : rightProj e →ₗ[K] K) (ψ r) := by rw [hψ_eval, h1]; rfl
      have h3 : ψ r = r := Subtype.ext (by rw [hψ_eq r, hxe_eq]; exact r.2)
      rw [h3] at h2; exact h2.symm

/-! ### `InjDimLE B 2` from a 4-term exact sequence with injective terms -/

lemma injDimLE_two_of_exact_four {B : Type} [Ring B]
    (I₀ I₁ I₂ : Type)
    [AddCommGroup I₀] [Module B I₀]
    [AddCommGroup I₁] [Module B I₁]
    [AddCommGroup I₂] [Module B I₂]
    (hI₀ : Module.Injective B I₀) (hI₁ : Module.Injective B I₁) (hI₂ : Module.Injective B I₂)
    (ι : B →ₗ[B] I₀) (d₀ : I₀ →ₗ[B] I₁) (d₁ : I₁ →ₗ[B] I₂)
    (hι : Function.Injective ι) (he0 : Function.Exact ι d₀)
    (he1 : Function.Exact d₀ d₁) (hd1 : Function.Surjective d₁) :
    InjDimLE B 2 := by
  let obj : ℕ → ModuleCat.{0} B
    | 0 => ModuleCat.of B I₀
    | 1 => ModuleCat.of B I₁
    | 2 => ModuleCat.of B I₂
    | _ + 3 => ModuleCat.of B PUnit
  let diff : ∀ n : ℕ, obj n ⟶ obj (n + 1)
    | 0 => ModuleCat.ofHom d₀
    | 1 => ModuleCat.ofHom d₁
    | _ + 2 => 0
  have hcomp : ∀ n : ℕ, diff n ≫ diff (n + 1) = 0
    | 0 => ModuleCat.hom_ext (LinearMap.ext fun x => he1.apply_apply_eq_zero x)
    | 1 => by apply CategoryTheory.Limits.comp_zero
    | _ + 2 => by apply CategoryTheory.Limits.comp_zero
  let C : CochainComplex (ModuleCat.{0} B) ℕ := CochainComplex.of obj diff hcomp
  let ιHom : ModuleCat.of B B ⟶ obj 0 := ModuleCat.ofHom ι
  have hι_comp : ιHom ≫ C.d 0 1 = 0 := by
    rw [show C.d 0 1 = diff 0 from CochainComplex.of_d obj diff 0]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => he0.apply_apply_eq_zero x)
  have hI₀' : Injective (ModuleCat.of B I₀) :=
    @Module.injective_object_of_injective_module B I₀ _ _ _ hI₀
  have hI₁' : Injective (ModuleCat.of B I₁) :=
    @Module.injective_object_of_injective_module B I₁ _ _ _ hI₁
  have hI₂' : Injective (ModuleCat.of B I₂) :=
    @Module.injective_object_of_injective_module B I₂ _ _ _ hI₂
  have hIZ' : Injective (ModuleCat.of B PUnit.{1}) :=
    @Module.injective_object_of_injective_module B PUnit.{1} _ _ _
      ⟨fun _ _ _ _ _ _ _ _ _ => ⟨0, fun _ => rfl⟩⟩
  let R : InjectiveResolution (ModuleCat.of B B) :=
    { cocomplex := C
      ι := (CochainComplex.fromSingle₀Equiv C (ModuleCat.of B B)).symm ⟨ιHom, hι_comp⟩
      injective := fun n => by
        match n with
        | 0 => exact hI₀'
        | 1 => exact hI₁'
        | 2 => exact hI₂'
        | _ + 3 => exact hIZ'
      quasiIso := ⟨fun n => by
        cases n with
        | zero =>
          rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
          · refine (ShortComplex.exact_and_mono_f_iff_of_iso
              (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
                (by dsimp; rw [Category.id_comp, Category.comp_id])
                (by dsimp; rw [Category.id_comp, Category.comp_id]))).2 ?_
            refine ⟨?_, (ModuleCat.mono_iff_injective (ModuleCat.ofHom ι)).mpr hι⟩
            rw [ShortComplex.moduleCat_exact_iff]
            intro x hx
            have hx' : d₀ x = 0 := by
              have := congrArg (fun f => f x) (CochainComplex.of_d obj diff 0)
              exact this.symm.trans hx
            exact (he0 x).mp hx'
          all_goals rfl
        | succ n =>
          rw [quasiIsoAt_iff_exactAt]
          · rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
            rw [ShortComplex.moduleCat_exact_iff]
            match n with
            | 0 =>
              intro x hx
              have hx' : d₁ x = 0 := by
                have := congrArg (fun f => f x) (CochainComplex.of_d obj diff 1)
                exact this.symm.trans hx
              obtain ⟨y, hy⟩ := (he1 x).mp hx'
              refine ⟨y, ?_⟩
              have := congrArg (fun f => f y) (CochainComplex.of_d obj diff 0)
              exact this.trans hy
            | 1 =>
              intro x _
              obtain ⟨y, hy⟩ := hd1 x
              refine ⟨y, ?_⟩
              have := congrArg (fun f => f y) (CochainComplex.of_d obj diff 1)
              exact this.trans hy
            | _ + 2 =>
              intro x _; exact ⟨0, rfl⟩
          · exact CochainComplex.exactAt_succ_single_obj _ _⟩ }
  intro X
  refine ⟨fun α β => ?_⟩
  obtain ⟨f, _, rfl⟩ := R.extMk_surjective α 4 rfl
  obtain ⟨g, _, rfl⟩ := R.extMk_surjective β 4 rfl
  have hf0 : f = 0 := by ext x
  have hg0 : g = 0 := by ext x
  simp [hf0, hg0]

/-- Trivial case when `B` is subsingleton. -/
lemma isAuslanderSolberg_of_subsingleton {B : Type} [Ring B] [Subsingleton B] :
    IsAuslanderSolberg B := by
  have hI : Module.Injective B B := ⟨fun _ _ _ _ _ _ _ _ _ => ⟨0, fun _ => Subsingleton.elim _ _⟩⟩
  have hP : Module.Projective B B := inferInstance
  refine ⟨injDimLE_two_of_exact_four B B B hI hI hI LinearMap.id 0 0
    (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => rfl⟩)
    (fun _ => ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => rfl⟩)
    (fun _ => ⟨0, Subsingleton.elim _ _⟩),
    ⟨fun _ => ModuleCat.of B B, fun _ => 0, LinearMap.id,
      fun _ _ _ => Subsingleton.elim _ _,
      fun _ _ => ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => rfl⟩,
      fun _ _ _ => ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => rfl⟩,
      fun _ _ => ⟨hP, hI⟩⟩⟩

end MO338347

-- ===== MO338347/NakayamaStruct.lean =====
/-!
# Structure of finite-dimensional Nakayama algebras and non-rigidity criterion

Given `[Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]` and `IsNakayama A`:
1. Jacobson radical powers `radPow A k M` classify every submodule of a finite uniserial module.
2. Deduplicated primitive idempotents give `m` pairwise non-isomorphic indecomposable projectives
   `P_i = leftProj (e_i)` and simple tops `S_i = P_i ⧸ radPow A 1 P_i`.
3. Partial injection `next : Fin m → Option (Fin m)` from `rad P_i ⧸ rad^2 P_i ≃ S_j`,
   with Kupisch inequality `c_i ≤ c_j + 1` and injectivity via uniseriality of `DualR (rightProj e_j)`.
4. Every nonzero finite indecomposable left `A`-module is isomorphic to `QMod i l = P_i ⧸ rad^l P_i`
   for a unique `(i, l)` with `1 ≤ l ≤ c_i`.
5. Non-rigidity criterion via `ProjectiveResolution.extMk`:
   - Acyclic `i`: `¬ NonRigid A (QMod i l)`.
   - Cyclic `i` of period `n`: `NonRigid A (QMod i l) ↔ n ≤ l ∧ l + n ≤ c_i`.
-/

namespace MO338347

open CategoryTheory CategoryTheory.Limits OMA.S_mo_338347

/-! ### Jacobson radical powers -/

def radPow (A : Type) [Ring A] (k : ℕ) (M : Type) [AddCommGroup M] [Module A M] : Submodule A M :=
  ((Ring.jacobson A) ^ k) • (⊤ : Submodule A M)

lemma jac_isTwoSided (A : Type) [Ring A] : (Ring.jacobson A).IsTwoSided := by
  rw [← Ideal.jacobson_bot]; infer_instance

lemma radPow_zero (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] :
    radPow A 0 M = ⊤ := by
  unfold radPow
  rw [Submodule.pow_zero, Ideal.one_eq_top]
  exact le_antisymm le_top (fun m _ => by
    have : (1 : A) • m ∈ (⊤ : Ideal A) • (⊤ : Submodule A M) :=
      Submodule.smul_mem_smul trivial trivial
    rwa [one_smul] at this)

lemma radPow_antitone {A : Type} [Ring A] {M : Type} [AddCommGroup M] [Module A M] :
    Antitone (fun k => radPow A k M) := by
  intro a b hab
  unfold radPow
  exact Submodule.smul_mono_left (Ideal.pow_le_pow_right hab)

lemma radPow_map_eq {A : Type} [Ring A] {M N : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (f : M →ₗ[A] N) (k : ℕ) :
    (radPow A k M).map f = ((Ring.jacobson A) ^ k) • LinearMap.range f := by
  rw [radPow, Submodule.map_smul'']
  congr 1
  exact (LinearMap.range_eq_map f).symm

lemma radPow_map_le {A : Type} [Ring A] {M N : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (f : M →ₗ[A] N) (k : ℕ) :
    (radPow A k M).map f ≤ radPow A k N := by
  rw [radPow_map_eq]
  exact Submodule.smul_mono le_rfl le_top

lemma radPow_map_of_surj {A : Type} [Ring A] {M N : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] {f : M →ₗ[A] N} (hf : Function.Surjective f) (k : ℕ) :
    (radPow A k M).map f = radPow A k N := by
  rw [radPow_map_eq, LinearMap.range_eq_top.mpr hf, radPow]

lemma radPow_smul_radPow {A : Type} [Ring A] {M : Type} [AddCommGroup M] [Module A M] (j k : ℕ) :
    ((Ring.jacobson A) ^ j) • (radPow A k M) = radPow A (j + k) M := by
  haveI : (Ring.jacobson A).IsTwoSided := jac_isTwoSided A
  unfold radPow
  rw [Ideal.IsTwoSided.pow_add j k (I := Ring.jacobson A)]
  refine le_antisymm ?_ ?_
  · refine Submodule.smul_le.mpr fun a ha m hm => ?_
    refine Submodule.smul_induction_on hm ?_ ?_
    · intro b hb x hx
      rw [← mul_smul]
      exact Submodule.smul_mem_smul (Submodule.mul_mem_mul ha hb) hx
    · intro x y hx hy
      rw [smul_add]; exact Submodule.add_mem _ hx hy
  · refine Submodule.smul_le.mpr fun c hc m hm => ?_
    refine Submodule.mul_induction_on hc ?_ ?_
    · intro a ha b hb
      rw [mul_smul]
      exact Submodule.smul_mem_smul ha (Submodule.smul_mem_smul hb hm)
    · intro x y hx hy
      rw [add_smul]; exact Submodule.add_mem _ hx hy

lemma radPow_subtype_eq {A : Type} [Ring A] {M : Type} [AddCommGroup M] [Module A M]
    (s k : ℕ) :
    (radPow A k (radPow A s M)).map (radPow A s M).subtype = radPow A (s + k) M := by
  rw [radPow_map_eq, Submodule.range_subtype, radPow_smul_radPow, Nat.add_comm]

lemma radPow_quot_eq {A : Type} [Ring A] {M : Type} [AddCommGroup M] [Module A M]
    (k l : ℕ) :
    radPow A k (M ⧸ radPow A l M) = (radPow A k M).map (radPow A l M).mkQ :=
  (radPow_map_of_surj (Submodule.mkQ_surjective _) k).symm

lemma radPow_quot_eq_bot {A : Type} [Ring A] {M : Type} [AddCommGroup M] [Module A M]
    {k l : ℕ} (hlk : l ≤ k) :
    radPow A k (M ⧸ radPow A l M) = ⊥ := by
  rw [radPow_quot_eq, eq_bot_iff]
  rintro _ ⟨x, hx, rfl⟩
  rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact radPow_antitone hlk hx

lemma radPow_equiv_map {A : Type} [Ring A] {M N : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) (k : ℕ) :
    (radPow A k M).map e.toLinearMap = radPow A k N :=
  radPow_map_of_surj e.surjective k

lemma jacobson_smul_eq_zero_of_simple {A S : Type} [Ring A] [AddCommGroup S] [Module A S]
    [IsSimpleModule A S] {a : A} (ha : a ∈ Ring.jacobson A) (s : S) : a • s = 0 := by
  by_cases hs : s = 0
  · rw [hs, smul_zero]
  · have hmax : Ideal.IsMaximal (LinearMap.ker (LinearMap.toSpanSingleton A S s)) :=
      IsSimpleModule.ker_toSpanSingleton_isMaximal A hs
    have hmem : a ∈ LinearMap.ker (LinearMap.toSpanSingleton A S s) := by
      rw [← Ideal.jacobson_bot] at ha
      exact Ideal.mem_sInf.mp ha ⟨bot_le, hmax⟩
    exact hmem

lemma radPow_one_le_of_simple_quot {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    {N : Submodule A M} (hN : IsCoatom N) : radPow A 1 M ≤ N := by
  haveI : IsSimpleModule A (M ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN
  rw [radPow, Submodule.pow_one]
  refine Submodule.smul_le.mpr fun a ha m _ => ?_
  have := jacobson_smul_eq_zero_of_simple ha (N.mkQ m)
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
  exact this

lemma isNilpotent_ring_jacobson {K A : Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] : ∃ N : ℕ, (Ring.jacobson A) ^ N = ⊥ := by
  haveI : IsArtinianRing A := isArtinian_of_tower K inferInstance
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
  rw [Ideal.jacobson_bot] at hN
  exact ⟨N, hN⟩

lemma exists_radPow_eq_bot {K A : Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] (M : Type) [AddCommGroup M] [Module A M] :
    ∃ N : ℕ, radPow A N M = ⊥ := by
  obtain ⟨N, hN⟩ := isNilpotent_ring_jacobson (K := K) (A := A)
  exact ⟨N, by rw [radPow, hN, Submodule.bot_smul]⟩

/-! ### Uniserial modules and `maxSubmodL` -/

lemma isIndecomposable_of_isUniserial {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    [Nontrivial M] (hU : IsUniserial A M) : IsIndecomposable A M := by
  refine ⟨inferInstance, fun N₁ N₂ hc => ?_⟩
  rcases hU N₁ N₂ with h | h
  · left; exact le_bot_iff.mp (by rw [← hc.inf_eq_bot]; exact le_inf le_rfl h)
  · right; exact le_bot_iff.mp (by rw [← hc.inf_eq_bot]; exact le_inf h le_rfl)

lemma isUniserial_of_surj {A M N : Type} [Ring A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (hU : IsUniserial A M) {f : M →ₗ[A] N}
    (hf : Function.Surjective f) : IsUniserial A N := fun U V => by
  rcases hU (U.comap f) (V.comap f) with h | h
  · left; intro y hy; obtain ⟨x, rfl⟩ := hf y; exact h hy
  · right; intro y hy; obtain ⟨x, rfl⟩ := hf y; exact h hy

lemma isUniserial_of_equiv {A M N : Type} [Ring A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (hU : IsUniserial A M) (e : M ≃ₗ[A] N) :
    IsUniserial A N :=
  isUniserial_of_surj hU e.surjective

lemma isUniserial_submodule {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    (hU : IsUniserial A M) (S : Submodule A M) : IsUniserial A S := fun U V => by
  rcases hU (U.map S.subtype) (V.map S.subtype) with h | h
  · left; intro x hx
    have : x.1 ∈ V.map S.subtype := h ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := this
    exact (Subtype.ext hyx : y = x) ▸ hy
  · right; intro x hx
    have : x.1 ∈ U.map S.subtype := h ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := this
    exact (Subtype.ext hyx : y = x) ▸ hy

lemma exists_unique_coatom_of_uniserial {K A M : Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] [AddCommGroup M] [Module A M] [Module.Finite A M] [Nontrivial M]
    (hU : IsUniserial A M) :
    ∃ N : Submodule A M, IsCoatom N ∧ ∀ L : Submodule A M, L ≠ ⊤ → L ≤ N := by
  letI := kModL K A M
  haveI := kModL_tower K A M
  haveI : Module.Finite K M := finite_k_of_finite_A M
  let d := Module.finrank K M
  let P : ℕ → Prop := fun k => ∃ L : Submodule A M, L ≠ ⊤ ∧
    Module.finrank K (Submodule.restrictScalars K L) = k
  have hbot : P 0 := ⟨⊥, bot_ne_top, by
    change Module.finrank K (⊥ : Submodule K M) = 0; exact finrank_bot K M⟩
  classical
  have hbd : ∀ k, P k → k < d := by
    rintro k ⟨L, hL, rfl⟩
    have hne : (Submodule.restrictScalars K L : Submodule K M) ≠ ⊤ := fun h =>
      hL (eq_top_iff.mpr fun x _ => show x ∈ (Submodule.restrictScalars K L : Submodule K M) from h ▸ trivial)
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
    rwa [finrank_top] at hlt
  let S : Finset ℕ := (Finset.range d).filter P
  have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hbd 0 hbot), hbot⟩⟩
  let m := S.max' hSne
  have hm : P m := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  obtain ⟨N, hNtop, hNdim⟩ := hm
  have hle : ∀ L : Submodule A M, L ≠ ⊤ → L ≤ N := fun L hL => by
    rcases hU L N with h | h
    · exact h
    · have hdim : Module.finrank K (Submodule.restrictScalars K L) ≤ m :=
        Finset.le_max' S _ (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (hbd _ ⟨L, hL, rfl⟩), ⟨L, hL, rfl⟩⟩)
      have hsub : (Submodule.restrictScalars K N : Submodule K M) ≤
          Submodule.restrictScalars K L := h
      have heq : (Submodule.restrictScalars K N : Submodule K M) =
          Submodule.restrictScalars K L := by
        have h1 : Module.finrank K (Submodule.restrictScalars K N) ≤
            Module.finrank K (Submodule.restrictScalars K L) := Submodule.finrank_mono hsub
        exact Submodule.eq_of_le_of_finrank_eq hsub (by omega)
      exact fun x hx => show x ∈ (Submodule.restrictScalars K N : Submodule K M) from heq ▸ hx
  exact ⟨N, ⟨hNtop, fun L hNL => by_contra fun hL => (not_le_of_gt hNL) (hle L hL)⟩, hle⟩

/-- Unique maximal submodule of `leftProj e` for a primitive idempotent `e`. -/
def maxSubmodL {K A : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    {e : A} (he : IsPrimIdem e) : Submodule A (leftProj e) where
  carrier := {x | ¬ ∃ b : A, b * x.1 = e}
  zero_mem' := by rintro ⟨b, hb⟩; rw [show (0 : leftProj e).1 = 0 from rfl, mul_zero] at hb; exact he.2.1 hb.symm
  add_mem' := fun {x1 x2} hx1 hx2 ⟨b, hb⟩ => by
    haveI : Module.Finite A (leftProj e) := (leftProj_finite_and_proj he.1).1
    have hfit := (fitting_local (K := K) (leftProj e) (isIndecomposable_leftProj he)).2
    let f1 : leftProj e →ₗ[A] leftProj e :=
      { toFun := fun r => ⟨r.1 * (b * x1.1), by change (r.1 * (b * x1.1)) * e = _; rw [mul_assoc, mul_assoc, x1.2]⟩
        map_add' := fun u v => Subtype.ext (add_mul u.1 v.1 _)
        map_smul' := fun a r => Subtype.ext (mul_assoc a r.1 _) }
    let f2 : leftProj e →ₗ[A] leftProj e :=
      { toFun := fun r => ⟨r.1 * (b * x2.1), by change (r.1 * (b * x2.1)) * e = _; rw [mul_assoc, mul_assoc, x2.2]⟩
        map_add' := fun u v => Subtype.ext (add_mul u.1 v.1 _)
        map_smul' := fun a r => Subtype.ext (mul_assoc a r.1 _) }
    have hnf1 : ¬ Function.Bijective f1 := fun h => by
      obtain ⟨c, hc⟩ := h.2 ⟨e, he.1⟩
      exact hx1 ⟨c.1 * b, by rw [mul_assoc]; exact congrArg Subtype.val hc⟩
    have hnf2 : ¬ Function.Bijective f2 := fun h => by
      obtain ⟨c, hc⟩ := h.2 ⟨e, he.1⟩
      exact hx2 ⟨c.1 * b, by rw [mul_assoc]; exact congrArg Subtype.val hc⟩
    have hsum : f1 + f2 = LinearMap.id := LinearMap.ext fun r => Subtype.ext (by
      change r.1 * (b * x1.1) + r.1 * (b * x2.1) = r.1
      rw [← mul_add, ← mul_add, show x1.1 + x2.1 = (x1 + x2).1 from rfl, hb, r.2])
    have := hfit f1 f2 hnf1 hnf2; rw [hsum] at this; exact this Function.bijective_id
  smul_mem' := fun a {x} hx ⟨b, hb⟩ => hx ⟨b * a, by rw [mul_assoc]; exact hb⟩

lemma maxSubmodL_coatom {K A : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    {e : A} (he : IsPrimIdem e) : IsCoatom (maxSubmodL (K := K) he) := by
  refine ⟨fun h => ?_, fun L hlt => ?_⟩
  · have hmem : (⟨e, he.1⟩ : leftProj e) ∈ maxSubmodL (K := K) he := h ▸ trivial
    exact hmem ⟨e, he.1⟩
  · rw [eq_top_iff]; intro z _
    obtain ⟨x, hxL, hxM⟩ := SetLike.exists_of_lt hlt
    change ¬ ¬ ∃ b : A, b * x.1 = e at hxM
    push Not at hxM
    obtain ⟨b, hb⟩ := hxM
    have heq : (z.1 * b) • x = z := Subtype.ext (by change (z.1 * b) * x.1 = z.1; rw [mul_assoc, hb, z.2])
    exact heq ▸ L.smul_mem (z.1 * b) hxL

lemma le_maxSubmodL_of_ne_top {K A : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    {e : A} (he : IsPrimIdem e) {L : Submodule A (leftProj e)} (hL : L ≠ ⊤) :
    L ≤ maxSubmodL (K := K) he := by
  intro x hx ⟨b, hb⟩
  apply hL; rw [eq_top_iff]; intro z _
  have heq : (z.1 * b) • x = z := Subtype.ext (by change (z.1 * b) * x.1 = z.1; rw [mul_assoc, hb, z.2])
  exact heq ▸ L.smul_mem (z.1 * b) hx

lemma radPow_one_leftProj_eq_maxSubmodL {K A : Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] {e : A} (he : IsPrimIdem e) :
    radPow A 1 (leftProj e) = maxSubmodL (K := K) he := by
  refine le_antisymm (radPow_one_le_of_simple_quot (maxSubmodL_coatom (K := K) he)) ?_
  intro x hx
  -- Show `x.1 ∈ Ring.jacobson A`: for every `y : A`, `y * x.1 + 1` is a unit.
  have hxJ : x.1 ∈ Ring.jacobson A := by
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro y
    haveI : Module.Finite A (leftProj e) := (leftProj_finite_and_proj he.1).1
    have hfit := (fitting_local (K := K) (leftProj e) (isIndecomposable_leftProj he)).2
    let f : leftProj e →ₗ[A] leftProj e :=
      { toFun := fun r => ⟨r.1 * (e * y * x.1), by
          change (r.1 * (e * y * x.1)) * e = _; rw [mul_assoc, mul_assoc, x.2]⟩
        map_add' := fun u v => Subtype.ext (add_mul u.1 v.1 _)
        map_smul' := fun r u => Subtype.ext (mul_assoc r u.1 _) }
    let g : leftProj e →ₗ[A] leftProj e := LinearMap.id + f
    have hnf : ¬ Function.Bijective f := fun h => by
      obtain ⟨c, hc⟩ := h.2 ⟨e, he.1⟩
      exact hx ⟨c.1 * e * y, by
        have := congrArg Subtype.val hc
        change c.1 * (e * y * x.1) = e at this
        simpa [mul_assoc] using this⟩
    have hg_bij : Function.Bijective g := by
      by_contra hng
      have := hfit (-f) g (fun h => hnf (by
        have heq : f = -(-f) := by ext; simp
        rw [heq]; exact ⟨fun u v huv => h.1 (neg_injective huv), fun u => by
          obtain ⟨v, hv⟩ := h.2 (-u)
          exact ⟨v, neg_injective (by simpa using hv)⟩⟩)) hng
      have hsum : (-f) + g = LinearMap.id := LinearMap.ext fun u => by
        show -(f u) + (u + f u) = u; abel
      rw [hsum] at this; exact this Function.bijective_id
    obtain ⟨u, hu⟩ := hg_bij.2 ⟨e, he.1⟩
    have hu_eq : u.1 * (e + e * y * x.1) = e := by
      have := congrArg Subtype.val hu
      change u.1 + u.1 * (e * y * x.1) = e at this
      rwa [mul_add, u.2]
    refine ⟨1 - y * x.1 * u.1, ?_⟩
    rw [Submodule.mem_bot]
    calc (1 - y * x.1 * u.1) * y * x.1 + (1 - y * x.1 * u.1) - 1
        = y * x.1 - y * x.1 * (u.1 * (e + e * y * x.1)) := by
            rw [mul_add, show u.1 * e = u.1 from u.2, sub_mul, sub_mul, one_mul]
            have hassoc : u.1 * (e * y * x.1) = u.1 * y * x.1 := by
              rw [show e * y * x.1 = e * (y * x.1) from mul_assoc e y x.1, ← mul_assoc u.1 e, u.2, mul_assoc]
            rw [hassoc]; noncomm_ring
      _ = y * x.1 - y * x.1 * e := by rw [hu_eq]
      _ = 0 := by rw [mul_assoc, x.2, sub_self]
  -- Now `x = x.1 • ⟨e, he.1⟩ ∈ radPow A 1 (leftProj e)`
  have hmem : x.1 • (⟨e, he.1⟩ : leftProj e) ∈ ((Ring.jacobson A) ^ 1) • (⊤ : Submodule A (leftProj e)) :=
    Submodule.smul_mem_smul (by rw [Submodule.pow_one]; exact hxJ) trivial
  have heq : x.1 • (⟨e, he.1⟩ : leftProj e) = x := Subtype.ext x.2
  rw [heq] at hmem; exact hmem

/-! ### Complete classification of submodules of finite uniserial modules -/

lemma exists_surj_from_leftProj_of_uniserial {K A M : Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] {m : ℕ} {es : Fin m → A}
    (hp : ∀ i, IsPrimIdem (es i)) (hs : ∑ i, es i = 1)
    [AddCommGroup M] [Module A M] [Module.Finite A M] [Nontrivial M]
    (hU : IsUniserial A M) :
    ∃ (i : Fin m) (f : leftProj (es i) →ₗ[A] M), Function.Surjective f := by
  obtain ⟨N, hNcoat, hNle⟩ := exists_unique_coatom_of_uniserial (K := K) hU
  obtain ⟨x, hx⟩ : ∃ x : M, x ∉ N := by
    by_contra h; push Not at h; exact hNcoat.1 (eq_top_iff.mpr fun x _ => h x)
  have hex : ∃ i : Fin m, es i • x ∉ N := by
    by_contra h; push Not at h
    apply hx
    have hsum : ∑ i : Fin m, es i • x = x := by rw [← Finset.sum_smul, hs, one_smul]
    rw [← hsum]
    exact N.sum_mem fun i _ => h i
  obtain ⟨i, hi⟩ := hex
  let f : leftProj (es i) →ₗ[A] M :=
    { toFun := fun a => a.1 • x
      map_add' := fun a b => add_smul a.1 b.1 x
      map_smul' := fun r a => mul_smul r a.1 x }
  refine ⟨i, f, ?_⟩
  rw [← LinearMap.range_eq_top]
  by_contra hne
  exact hi (hNle (LinearMap.range f) hne ⟨⟨es i, (hp i).1⟩, rfl⟩)

lemma radPow_one_coatom_of_uniserial {K A M : Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] [AddCommGroup M] [Module A M] [Module.Finite A M] [Nontrivial M]
    (hU : IsUniserial A M) :
    IsCoatom (radPow A 1 M) ∧ ∀ L : Submodule A M, L ≠ ⊤ → L ≤ radPow A 1 M := by
  obtain ⟨m, es, hp, _, hs⟩ := exists_prim_idem_decomp (K := K) (A := A)
  obtain ⟨i, f, hf⟩ := exists_surj_from_leftProj_of_uniserial (K := K) hp hs hU
  obtain ⟨N, hNcoat, hNle⟩ := exists_unique_coatom_of_uniserial (K := K) hU
  have h1 : radPow A 1 M ≤ N := radPow_one_le_of_simple_quot hNcoat
  have h2 : N ≤ radPow A 1 M := by
    have hcomap_ne : N.comap f ≠ ⊤ := fun h => hNcoat.1 (eq_top_iff.mpr fun y _ => by
      obtain ⟨x, rfl⟩ := hf y
      have : x ∈ N.comap f := by rw [h]; trivial
      exact this)
    have hleM : N.comap f ≤ maxSubmodL (K := K) (hp i) := le_maxSubmodL_of_ne_top (hp i) hcomap_ne
    intro y hy
    obtain ⟨x, rfl⟩ := hf y
    have hx : x ∈ maxSubmodL (K := K) (hp i) := hleM hy
    rw [← radPow_one_leftProj_eq_maxSubmodL (K := K) (hp i)] at hx
    rw [← radPow_map_of_surj hf 1]
    exact ⟨x, hx, rfl⟩
  have heq : radPow A 1 M = N := le_antisymm h1 h2
  rw [heq]; exact ⟨hNcoat, hNle⟩

lemma radPow_eq_all_submodules {K A M : Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hU : IsUniserial A M) :
    ∀ L : Submodule A M, ∃ k : ℕ, L = radPow A k M := by
  suffices h : ∀ d : ℕ, ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M],
      IsUniserial A M →
      (letI := kModL K A M; haveI := kModL_tower K A M; Module.finrank K M) ≤ d →
      ∀ L : Submodule A M, ∃ k : ℕ, L = radPow A k M from
    h _ M hU le_rfl
  intro d
  induction d with
  | zero =>
    intro M _ _ _ _ hd L
    letI := kModL K A M; haveI := kModL_tower K A M
    haveI : Module.Finite K M := finite_k_of_finite_A M
    haveI : Subsingleton M := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hd)
    exact ⟨0, Subsingleton.elim _ _⟩
  | succ d ih =>
    intro M _ _ _ hU hd L
    by_cases htop : L = ⊤
    · exact ⟨0, by rw [htop, radPow_zero]⟩
    haveI : Nontrivial M := by
      by_contra hnt; rw [not_nontrivial_iff_subsingleton] at hnt
      exact htop (Subsingleton.elim _ _)
    obtain ⟨hcoat, hle⟩ := radPow_one_coatom_of_uniserial (K := K) hU
    have hLle : L ≤ radPow A 1 M := hle L htop
    let R := radPow A 1 M
    haveI : Module.Finite A R := by
      letI : Module K M := kModL K A M
      haveI : IsScalarTower K A M := kModL_tower K A M
      haveI : Module.Finite K M := finite_k_of_finite_A M
      haveI : Module.Finite K (Submodule.restrictScalars K R) := inferInstance
      let eR : (Submodule.restrictScalars K R) ≃ₗ[K] R :=
        { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      haveI : Module.Finite K R := Module.Finite.equiv eR
      exact Module.Finite.of_restrictScalars_finite K A R
    have hRdim : (letI := kModL K A R; haveI := kModL_tower K A R; Module.finrank K R) ≤ d := by
      letI := kModL K A M; haveI := kModL_tower K A M
      haveI : Module.Finite K M := finite_k_of_finite_A M
      have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (show
        (Submodule.restrictScalars K R : Submodule K M) ≠ ⊤ from fun h =>
          hcoat.1 (eq_top_iff.mpr fun x _ => show x ∈ (Submodule.restrictScalars K R : Submodule K M) from h ▸ trivial)))
      rw [finrank_top] at hlt
      change Module.finrank K (Submodule.restrictScalars K R : Submodule K M) ≤ d
      omega
    obtain ⟨k, hk⟩ := ih R (isUniserial_submodule hU R) hRdim (L.comap R.subtype)
    refine ⟨k + 1, ?_⟩
    have h1 : (L.comap R.subtype).map R.subtype = L := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx; exact ⟨⟨x, hLle hx⟩, hx, rfl⟩
    rw [← h1, hk, radPow_subtype_eq, Nat.add_comm]

/-- The composition length of a finite uniserial module: least `l` with `radPow A l M = ⊥`. -/
noncomputable def uLen (K A M : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    [AddCommGroup M] [Module A M] : ℕ :=
  by classical exact Nat.find (exists_radPow_eq_bot (K := K) (A := A) M)

lemma radPow_uLen {K A M : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    [AddCommGroup M] [Module A M] : radPow A (uLen K A M) M = ⊥ := by
  classical exact Nat.find_spec (exists_radPow_eq_bot (K := K) (A := A) M)

lemma radPow_ne_bot_of_lt_uLen {K A M : Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] [AddCommGroup M] [Module A M] {k : ℕ} (hk : k < uLen K A M) :
    radPow A k M ≠ ⊥ := by
  classical exact Nat.find_min (exists_radPow_eq_bot (K := K) (A := A) M) hk

lemma uLen_le_iff {K A M : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    [AddCommGroup M] [Module A M] {k : ℕ} :
    uLen K A M ≤ k ↔ radPow A k M = ⊥ := by
  constructor
  · intro h; exact le_bot_iff.mp (by rw [← radPow_uLen (K := K) (A := A) (M := M)]; exact radPow_antitone h)
  · intro h; by_contra hlt; push Not at hlt; exact radPow_ne_bot_of_lt_uLen hlt h

lemma uLen_eq_zero_iff {K A M : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    [AddCommGroup M] [Module A M] : uLen K A M = 0 ↔ Subsingleton M := by
  rw [show uLen K A M = 0 ↔ uLen K A M ≤ 0 from by omega, uLen_le_iff, radPow_zero]
  exact ⟨fun h => ⟨fun x y => sub_eq_zero.mp ((Submodule.mem_bot A).mp (h ▸ (trivial : x - y ∈ ⊤)))⟩,
    fun _ => eq_bot_iff.mpr fun x _ => Subsingleton.elim x 0⟩

lemma uLen_pos_iff {K A M : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    [AddCommGroup M] [Module A M] : 0 < uLen K A M ↔ Nontrivial M := by
  rw [Nat.pos_iff_ne_zero, not_iff_comm, not_nontrivial_iff_subsingleton, uLen_eq_zero_iff]

lemma uLen_equiv {K A M N : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) :
    uLen K A M = uLen K A N := by
  refine le_antisymm ?_ ?_
  · rw [uLen_le_iff, ← radPow_equiv_map e.symm, radPow_uLen, Submodule.map_bot]
  · rw [uLen_le_iff, ← radPow_equiv_map e, radPow_uLen, Submodule.map_bot]

lemma uLen_radPow {K A M : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    [AddCommGroup M] [Module A M] (s : ℕ) :
    uLen K A (radPow A s M) = uLen K A M - s := by
  refine le_antisymm ?_ ?_
  · rw [uLen_le_iff]
    have hmap : (radPow A (uLen K A M - s) (radPow A s M)).map (radPow A s M).subtype = ⊥ := by
      rw [radPow_subtype_eq]
      exact le_bot_iff.mp (by rw [← radPow_uLen (K := K) (A := A) (M := M)]; exact radPow_antitone (by omega))
    exact eq_bot_iff.mpr fun x hx => Subtype.ext ((Submodule.mem_bot A).mp (hmap ▸ ⟨x, hx, rfl⟩))
  · by_contra hlt; push Not at hlt
    have hb : radPow A (uLen K A (radPow A s M)) (radPow A s M) = ⊥ := radPow_uLen
    have hmap : (radPow A (uLen K A (radPow A s M)) (radPow A s M)).map (radPow A s M).subtype = ⊥ := by
      rw [hb, Submodule.map_bot]
    rw [radPow_subtype_eq] at hmap
    exact radPow_ne_bot_of_lt_uLen (K := K) (by omega) hmap

lemma uLen_quot_radPow {K A M : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    [AddCommGroup M] [Module A M] {l : ℕ} (hl : l ≤ uLen K A M) :
    uLen K A (M ⧸ radPow A l M) = l := by
  refine le_antisymm (uLen_le_iff.mpr (radPow_quot_eq_bot le_rfl)) ?_
  by_contra hlt; push Not at hlt
  set k := uLen K A (M ⧸ radPow A l M)
  have hk : radPow A k (M ⧸ radPow A l M) = ⊥ := radPow_uLen
  rw [radPow_quot_eq] at hk
  have hle : radPow A k M ≤ radPow A l M := fun x hx => by
    have : (radPow A l M).mkQ x ∈ (⊥ : Submodule A (M ⧸ radPow A l M)) := hk ▸ ⟨x, hx, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mp this
  have hstep : radPow A k M = radPow A (k + 1) M :=
    le_antisymm (le_trans hle (radPow_antitone (by omega))) (radPow_antitone (Nat.le_succ k))
  have hall : ∀ t : ℕ, radPow A (k + t) M = radPow A k M := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      have : radPow A (k + (t + 1)) M = (Ring.jacobson A) ^ 1 • radPow A (k + t) M := by
        rw [radPow_smul_radPow]; congr 1; omega
      rw [this, ih, radPow_smul_radPow, Nat.add_comm 1 k, ← hstep]
  obtain ⟨N, hN⟩ := isNilpotent_ring_jacobson (K := K) (A := A)
  have hbot : radPow A k M = ⊥ := by
    rw [← hall N, radPow]
    have hpow : (Ring.jacobson A) ^ (k + N) = ⊥ :=
      le_bot_iff.mp (by rw [← hN]; exact Ideal.pow_le_pow_right (by omega))
    rw [hpow, Submodule.bot_smul]
  exact radPow_ne_bot_of_lt_uLen (K := K) (by omega) hbot

lemma radPow_strictAnti {K A M : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    [AddCommGroup M] [Module A M] {a b : ℕ} (ha : a < b) (hb : b ≤ uLen K A M) :
    radPow A b M < radPow A a M := by
  refine lt_of_le_of_ne (radPow_antitone (le_of_lt ha)) fun heq => ?_
  have h := congrArg (fun S : Submodule A M => uLen K A S) heq
  rw [uLen_radPow, uLen_radPow] at h
  omega

lemma radPow_eq_iff {K A M : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    [AddCommGroup M] [Module A M] {a b : ℕ} (ha : a ≤ uLen K A M) (hb : b ≤ uLen K A M) :
    radPow A a M = radPow A b M ↔ a = b := by
  constructor
  · intro heq
    rcases lt_trichotomy a b with h | h | h
    · exact absurd heq.symm (ne_of_lt (radPow_strictAnti h hb))
    · exact h
    · exact absurd heq (ne_of_lt (radPow_strictAnti h ha))
  · rintro rfl; rfl

lemma radPow_le_iff {K A M : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    [AddCommGroup M] [Module A M] {a b : ℕ} (ha : a ≤ uLen K A M) (hb : b ≤ uLen K A M) :
    radPow A b M ≤ radPow A a M ↔ a ≤ b := by
  constructor
  · intro h; by_contra hba; push Not at hba
    exact not_le_of_gt (radPow_strictAnti hba ha) h
  · exact fun h => radPow_antitone h

/-- Submodule classification: every submodule `L` of a finite uniserial `M` is `radPow A k M`
    with `k = uLen M - uLen L ≤ uLen M`. -/
lemma eq_radPow_uLen_sub {K A M : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] (hU : IsUniserial A M) (L : Submodule A M) :
    L = radPow A (uLen K A M - uLen K A L) M := by
  obtain ⟨k, hk⟩ := radPow_eq_all_submodules (K := K) hU L
  have h1 : uLen K A L = uLen K A M - k := by rw [hk, uLen_radPow]
  by_cases hkl : k ≤ uLen K A M
  · rwa [show uLen K A M - uLen K A L = k from by omega]
  · have hb : radPow A k M = ⊥ :=
      le_bot_iff.mp (by rw [← radPow_uLen (K := K) (A := A) (M := M)]; exact radPow_antitone (by omega))
    have hLbot : L = ⊥ := hk.trans hb
    have hL0 : uLen K A L = 0 := (uLen_eq_zero_iff (K := K)).mpr (by rw [hLbot]; infer_instance)
    rw [hL0, Nat.sub_zero, radPow_uLen]
    exact hLbot

/-- Every subquotient `radPow A k M ⧸ radPow A (k+1) M` (for `k < uLen M`) is simple. -/
lemma isSimpleModule_radQuot {K A M : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] (hU : IsUniserial A M)
    {k : ℕ} (hk : k < uLen K A M) :
    IsSimpleModule A (radPow A k M ⧸ radPow A 1 (radPow A k M)) := by
  letI : Module K M := kModL K A M
  haveI : IsScalarTower K A M := kModL_tower K A M
  haveI : Module.Finite K M := finite_k_of_finite_A M
  haveI : Module.Finite A (radPow A k M) := by
    haveI : Module.Finite K (radPow A k M) :=
      Module.Finite.of_injective ((radPow A k M).subtype.restrictScalars K) Subtype.val_injective
    exact Module.Finite.of_restrictScalars_finite K A (radPow A k M)
  haveI : Nontrivial (radPow A k M) := (uLen_pos_iff (K := K)).mp (by rw [uLen_radPow (K := K)]; omega)
  exact isSimpleModule_iff_isCoatom.mpr (radPow_one_coatom_of_uniserial (K := K) (isUniserial_submodule hU _)).1

/-- A quotient of `radPow A k M` by `radPow A l M` (for `k ≤ l ≤ uLen M`) is isomorphic to
    `P_j ⧸ radPow A (l - k) P_j` whenever `radQuot k ≃ S_j`. -/
lemma quot_radPow_sub_equiv_of_surj {K A P M : Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] [AddCommGroup P] [Module A P] [Module.Finite A P]
    [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hP : IsUniserial A P) (hM : IsUniserial A M)
    {f : P →ₗ[A] M} (hf : Function.Surjective f) :
    Nonempty ((P ⧸ radPow A (uLen K A M) P) ≃ₗ[A] M) := by
  have hker := eq_radPow_uLen_sub (K := K) hP (LinearMap.ker f)
  have hlen : uLen K A (P ⧸ radPow A (uLen K A P - uLen K A (LinearMap.ker f)) P) = uLen K A M := by
    rw [← hker]
    exact uLen_equiv (LinearMap.quotKerEquivOfSurjective f hf)
  have hle : uLen K A P - uLen K A (LinearMap.ker f) ≤ uLen K A P := Nat.sub_le _ _
  rw [uLen_quot_radPow hle] at hlen
  refine ⟨(Submodule.quotEquivOfEq _ _ (by rw [← hlen, ← hker])).trans
    (LinearMap.quotKerEquivOfSurjective f hf)⟩

/-- Any nonzero morphism from `P_j` into a uniserial `M` with `range f = radPow A s M`
    induces a surjection `P_j ⧸ radPow A (uLen M - s) P_j ≃ₗ[A] radPow A s M`. -/
lemma lift_to_radPow_of_top_equiv {K A P M : Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P]
    [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hP : IsUniserial A P) (hM : IsUniserial A M)
    {s : ℕ} (hs : s < uLen K A M)
    (e : (P ⧸ radPow A 1 P) ≃ₗ[A] (radPow A s M ⧸ radPow A 1 (radPow A s M))) :
    ∃ f : P →ₗ[A] M, LinearMap.range f = radPow A s M ∧
      (∀ x, f x ∈ radPow A s M) := by
  let R := radPow A s M
  haveI : Module.Finite A R := by
    letI : Module K M := kModL K A M
    haveI : IsScalarTower K A M := kModL_tower K A M
    haveI : Module.Finite K M := finite_k_of_finite_A M
    haveI : Module.Finite K R :=
      Module.Finite.of_injective (R.subtype.restrictScalars K) Subtype.val_injective
    exact Module.Finite.of_restrictScalars_finite K A R
  haveI : Nontrivial R := (uLen_pos_iff (K := K)).mp (by rw [uLen_radPow (K := K)]; omega)
  obtain ⟨hcoat, hle⟩ := radPow_one_coatom_of_uniserial (K := K) (isUniserial_submodule hM R)
  obtain ⟨g, hg⟩ := Module.projective_lifting_property (radPow A 1 R).mkQ
    (e.toLinearMap.comp (radPow A 1 P).mkQ) (Submodule.mkQ_surjective _)
  have hgsurj : Function.Surjective g := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    have hrg : LinearMap.range g ≤ radPow A 1 R := hle _ hne
    have hcomp : (radPow A 1 R).mkQ.comp g = 0 := by
      ext x; exact (Submodule.Quotient.mk_eq_zero _).mpr (hrg ⟨x, rfl⟩)
    rw [hg] at hcomp
    have h0 : ∀ q : P ⧸ radPow A 1 P, e q = 0 := fun q => by
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      exact LinearMap.congr_fun hcomp x
    have hnt : Nontrivial (R ⧸ radPow A 1 R) :=
      Submodule.Quotient.nontrivial_iff.mpr hcoat.1
    obtain ⟨y, hy⟩ := exists_ne (0 : R ⧸ radPow A 1 R)
    exact hy (by rw [← e.apply_symm_apply y, h0])
  refine ⟨R.subtype.comp g, ?_, fun x => (g x).2⟩
  rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hgsurj, Submodule.map_top, Submodule.range_subtype]

/-! ### Socle of `DualR (rightProj e)` and injectivity of `next` -/

lemma exists_dual_ne_zero {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {v : V} (hv : v ≠ 0) : ∃ ℓ : V →ₗ[K] K, ℓ v ≠ 0 := by
  have hinj : LinearMap.ker (LinearMap.toSpanSingleton K V v) = ⊥ :=
    LinearMap.ker_eq_bot.mpr fun a b hab => by
      by_contra h
      have h0 : (a - b) • v = 0 := by rw [sub_smul]; exact sub_eq_zero.mpr hab
      exact hv ((smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr h))
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  exact ⟨r, fun h0 => one_ne_zero (by
    have := LinearMap.congr_fun hr 1
    change r ((1 : K) • v) = 1 at this
    rw [one_smul, h0] at this; exact this.symm)⟩

lemma hom_leftProj_simple_equiv {K A : Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] {e : A} (he : IsPrimIdem e)
    (S : Type) [AddCommGroup S] [Module A S] [IsSimpleModule A S] :
    Nonempty ((leftProj e ⧸ radPow A 1 (leftProj e)) ≃ₗ[A] S) ↔
      ∃ s : S, e • s ≠ 0 := by
  constructor
  · rintro ⟨iso⟩
    have hnt : Nontrivial (leftProj e ⧸ radPow A 1 (leftProj e)) := by
      rw [radPow_one_leftProj_eq_maxSubmodL (K := K) he]
      exact Submodule.Quotient.nontrivial_iff.mpr (maxSubmodL_coatom (K := K) he).1
    let s := iso ((radPow A 1 (leftProj e)).mkQ ⟨e, he.1⟩)
    refine ⟨s, fun h0 => ?_⟩
    have h1 : (radPow A 1 (leftProj e)).mkQ ⟨e, he.1⟩ = 0 := by
      apply iso.injective
      rw [map_zero, ← h0, ← map_smul, ← map_smul,
          show e • (⟨e, he.1⟩ : leftProj e) = ⟨e, he.1⟩ from Subtype.ext he.1]
    have hmem : (⟨e, he.1⟩ : leftProj e) ∈ maxSubmodL (K := K) he := by
      rw [← radPow_one_leftProj_eq_maxSubmodL (K := K) he]
      exact (Submodule.Quotient.mk_eq_zero _).mp h1
    exact hmem ⟨e, he.1⟩
  · rintro ⟨s, hs⟩
    let f : leftProj e →ₗ[A] S :=
      { toFun := fun a => a.1 • s
        map_add' := fun a b => add_smul a.1 b.1 s
        map_smul' := fun r a => mul_smul r a.1 s }
    have hfne : f ≠ 0 := fun h => hs (LinearMap.congr_fun h ⟨e, he.1⟩)
    have hsurj : Function.Surjective f := LinearMap.surjective_of_ne_zero hfne
    have hcoat : IsCoatom (LinearMap.ker f) := LinearMap.isCoatom_ker_of_surjective hsurj
    have hle : LinearMap.ker f ≤ maxSubmodL (K := K) he := le_maxSubmodL_of_ne_top he hcoat.1
    have heq' : LinearMap.ker f = maxSubmodL (K := K) he := by
      by_contra hne
      exact (maxSubmodL_coatom (K := K) he).1 (hcoat.2 _ (lt_of_le_of_ne hle hne))
    exact ⟨(Submodule.quotEquivOfEq _ _ (by rw [radPow_one_leftProj_eq_maxSubmodL (K := K) he, ← heq'])).trans
      (LinearMap.quotKerEquivOfSurjective f hsurj)⟩

/-- Any simple module `S` with `e • S ≠ 0` embeds into `DualR K A (rightProj e)`. -/
lemma embed_simple_in_dualRightProj {K A S : Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] {e : A} (he : IsPrimIdem e)
    [AddCommGroup S] [Module A S] [IsSimpleModule A S]
    (hS : ∃ s : S, e • s ≠ 0) :
    ∃ g : S →ₗ[A] DualR K A (rightProj e), Function.Injective g := by
  obtain ⟨s, hs⟩ := hS
  letI := kModL K A S; haveI := kModL_tower K A S
  obtain ⟨ℓ, hℓ⟩ := exists_dual_ne_zero (K := K) hs
  let g : S →ₗ[A] DualR K A (rightProj e) :=
    { toFun := fun t =>
        { toFun := fun r => ℓ (r.1.unop • t)
          map_add' := fun r₁ r₂ => by
            change ℓ ((r₁.1.unop + r₂.1.unop) • t) = _; rw [add_smul, map_add]
          map_smul' := fun c r => by
            change ℓ ((c • r.1.unop) • t) = c • ℓ (r.1.unop • t)
            rw [smul_assoc, map_smul] }
      map_add' := fun t₁ t₂ => LinearMap.ext fun r => by
        change ℓ (r.1.unop • (t₁ + t₂)) = ℓ (r.1.unop • t₁) + ℓ (r.1.unop • t₂)
        rw [smul_add, map_add]
      map_smul' := fun a t => LinearMap.ext fun r => by
        change ℓ (r.1.unop • (a • t)) = ℓ ((MulOpposite.op a * r.1).unop • t)
        rw [MulOpposite.unop_mul, MulOpposite.unop_op, mul_smul] }
  have hgne : g ≠ 0 := fun h => hℓ (by
    have := LinearMap.congr_fun (LinearMap.congr_fun h s)
      ⟨MulOpposite.op e, by change MulOpposite.op e * MulOpposite.op e = _; rw [← MulOpposite.op_mul, he.1]⟩
    exact this)
  exact ⟨g, LinearMap.injective_of_ne_zero hgne⟩

/-- The socle of `DualR K A (rightProj e)` contains only copies of `S_e`. -/
lemma dualRightProj_simple_submod_equiv {K A S : Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] {e : A} (he : IsPrimIdem e)
    [AddCommGroup S] [Module A S] [IsSimpleModule A S]
    (g : S →ₗ[A] DualR K A (rightProj e)) (hg : Function.Injective g) :
    ∃ s : S, e • s ≠ 0 := by
  by_contra h; push Not at h
  haveI : Nontrivial S := IsSimpleModule.nontrivial A S
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  have h0 : g s = 0 := LinearMap.ext fun r => by
    change (g s : rightProj e →ₗ[K] K) r = 0
    have he_mem : MulOpposite.op e ∈ rightProj e := by
      change MulOpposite.op e * MulOpposite.op e = MulOpposite.op e
      rw [← MulOpposite.op_mul, he.1]
    have h1 : (g s : rightProj e →ₗ[K] K) r =
        (g (r.1.unop • s) : rightProj e →ₗ[K] K) ⟨MulOpposite.op e, he_mem⟩ := by
      rw [g.map_smul r.1.unop s]
      change (g s : rightProj e →ₗ[K] K) r =
        (g s : rightProj e →ₗ[K] K) (MulOpposite.op r.1.unop • ⟨MulOpposite.op e, he_mem⟩)
      congr 1; apply Subtype.ext
      change r.1 = MulOpposite.op r.1.unop * MulOpposite.op e
      rw [← MulOpposite.op_mul, show e * r.1.unop = r.1.unop from congrArg MulOpposite.unop r.2,
          MulOpposite.op_unop]
    rw [h1]
    have h2 : (g (r.1.unop • s) : rightProj e →ₗ[K] K) ⟨MulOpposite.op e, he_mem⟩ =
        (g (e • (r.1.unop • s)) : rightProj e →ₗ[K] K) ⟨MulOpposite.op e, he_mem⟩ := by
      rw [g.map_smul e (r.1.unop • s)]
      change (g (r.1.unop • s) : rightProj e →ₗ[K] K) ⟨MulOpposite.op e, he_mem⟩ =
        (g (r.1.unop • s) : rightProj e →ₗ[K] K) (MulOpposite.op e • ⟨MulOpposite.op e, he_mem⟩)
      congr 1; apply Subtype.ext
      change MulOpposite.op e = MulOpposite.op e * MulOpposite.op e
      rw [← MulOpposite.op_mul, he.1]
    rw [h2, h (r.1.unop • s), map_zero]; rfl
  exact hs (hg (h0.trans (map_zero g).symm))

/-- A finite uniserial module with socle embedding into `I = DualR (rightProj e)` embeds into `I`. -/
lemma embed_uniserial_in_dualRightProj {K A M : Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] {e : A} (he : IsPrimIdem e)
    [AddCommGroup M] [Module A M] [Module.Finite A M] [Nontrivial M]
    (hU : IsUniserial A M)
    (hsoc : ∃ s : radPow A (uLen K A M - 1) M, e • s ≠ 0) :
    ∃ f : M →ₗ[A] DualR K A (rightProj e), Function.Injective f := by
  let S := radPow A (uLen K A M - 1) M
  have hMpos : 0 < uLen K A M := (uLen_pos_iff (K := K)).mpr inferInstance
  have hSlen : uLen K A S = 1 := by rw [uLen_radPow]; omega
  haveI : Nontrivial S := (uLen_pos_iff (K := K)).mp (by rw [hSlen]; omega)
  haveI : IsSimpleModule A S := by
    have hM := isSimpleModule_radQuot (K := K) hU (k := uLen K A M - 1) (by omega)
    have hbot : radPow A 1 S = ⊥ := uLen_le_iff.mp (by rw [hSlen])
    have eS : S ≃ₗ[A] (S ⧸ radPow A 1 S) :=
      ((Submodule.quotEquivOfEq _ _ hbot).trans (Submodule.quotEquivOfEqBot ⊥ rfl)).symm
    exact IsSimpleModule.congr eS
  obtain ⟨g, hg⟩ := embed_simple_in_dualRightProj (K := K) he hsoc
  have hI : Module.Injective A (DualR K A (rightProj e)) := (dualRightProj_props (K := K) he).2.1
  obtain ⟨f, hf⟩ := hI.out S.subtype Subtype.val_injective g
  refine ⟨f, ?_⟩
  rw [← LinearMap.ker_eq_bot]
  by_contra hne
  have hkle : S ≤ LinearMap.ker f := by
    rcases hU S (LinearMap.ker f) with h | h
    · exact h
    · exfalso
      have hker_eq := eq_radPow_uLen_sub (K := K) hU (LinearMap.ker f)
      have hkpos : 0 < uLen K A (LinearMap.ker f) :=
        uLen_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
      have hlt : uLen K A (LinearMap.ker f) ≤ uLen K A S := by
        rw [hker_eq] at h
        have h1 : uLen K A (radPow A (uLen K A M - uLen K A (LinearMap.ker f)) M) ≤ uLen K A S := by
          have := (radPow_le_iff (K := K) (by omega) (by omega)).mp h
          rw [uLen_radPow]; omega
        rw [← hker_eq] at h1; exact h1
      rw [hSlen] at hlt
      have heq_len : uLen K A (LinearMap.ker f) = uLen K A S := by omega
      have hSeq : S = LinearMap.ker f := by
        rw [hker_eq, heq_len, hSlen]
      obtain ⟨s, hs⟩ := exists_ne (0 : S)
      have : f s.1 = 0 := by have hmem : s.1 ∈ LinearMap.ker f := hSeq ▸ s.2; exact hmem
      have : g s = 0 := (hf s).symm.trans this
      exact hs (hg (this.trans (map_zero g).symm))
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  have : f s.1 = 0 := hkle s.2
  exact hs (hg (((hf s).symm.trans this).trans (map_zero g).symm))

end MO338347

-- ===== MO338347/NakayamaCycles.lean =====
/-!
# Basic Nakayama skeleton, Kupisch series, cycles, and `NonRigid` criterion

Given `hNak : IsNakayama A`, `[FiniteDimensional K A]`, and `[Nontrivial A]`:
- `NakSkel K A` holds deduplicated primitive orthogonal idempotents `e : Fin m → A`,
  projectives `P i := leftProj (e i)`, lengths `c i := uLen K A (P i) ≥ 1`,
  simple tops `S i := P i ⧸ radPow A 1 (P i)`, and partial injection `next : Fin m → Option (Fin m)`.
- Uniserial modules `QMod i l := P i ⧸ radPow A l (P i)` (`1 ≤ l ≤ c i`) classify all
  nonzero finite indecomposable left `A`-modules uniquely up to isomorphism.
- `next` is a partial injection on `Fin m`, decomposing `Fin m` into acyclic chains and cycles.
- In any cycle `C` of period `n ≥ 1`, `c_i ≥ 2`, `c_i ≤ c_{next i} + 1`, and
  `End_A(P_i) → End_A(rad^s P_i ⧸ rad^{s+1} P_i)` is surjective (and all `finrank_K D_i` coincide).
- `NonRigid A (QMod i l)` holds iff `i` lies in a cycle of period `n` and `n ≤ l ∧ l + n ≤ c i`.
-/

namespace MO338347

open CategoryTheory CategoryTheory.Limits OMA.S_mo_338347

/-! ### Helper: `uLen` and `radPow` transfer along surjections and subquotients -/

/-- `M ⧸ radPow A 1 M ≃ₗ[A] N ⧸ radPow A 1 N` whenever `M ≃ₗ[A] N`. -/
noncomputable def topEquivOfEquiv {A M N : Type} [Ring A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) :
    (M ⧸ radPow A 1 M) ≃ₗ[A] (N ⧸ radPow A 1 N) :=
  let g : M →ₗ[A] N ⧸ radPow A 1 N := (radPow A 1 N).mkQ.comp e.toLinearMap
  have hker : LinearMap.ker g = radPow A 1 M := by
    ext x; constructor
    · intro hx
      have h1 : e x ∈ radPow A 1 N := (Submodule.Quotient.mk_eq_zero _).mp hx
      rw [← radPow_equiv_map e 1] at h1
      obtain ⟨y, hy, hyx⟩ := h1
      exact (e.injective hyx) ▸ hy
    · intro hx
      exact (Submodule.Quotient.mk_eq_zero _).mpr (radPow_map_le e.toLinearMap 1 ⟨x, hx, rfl⟩)
  (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective g ((Submodule.mkQ_surjective _).comp e.surjective))

/-- Any surjection `f : M →ₗ[A] N` with `N ≠ 0` induces an isomorphism of tops when `M` is uniserial. -/
noncomputable def topEquivOfSurj {K A M N : Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] [AddCommGroup M] [Module A M] [Module.Finite A M] [Nontrivial M]
    [AddCommGroup N] [Module A N] [Module.Finite A N] [Nontrivial N]
    (hUM : IsUniserial A M) (hUN : IsUniserial A N)
    {f : M →ₗ[A] N} (hf : Function.Surjective f) :
    (M ⧸ radPow A 1 M) ≃ₗ[A] (N ⧸ radPow A 1 N) :=
  let g : M →ₗ[A] N ⧸ radPow A 1 N := (radPow A 1 N).mkQ.comp f
  have hgsurj : Function.Surjective g := (Submodule.mkQ_surjective _).comp hf
  have hker_ne : LinearMap.ker g ≠ ⊤ := fun h => by
    have hcoat := (radPow_one_coatom_of_uniserial (K := K) hUN).1
    exact hcoat.1 (eq_top_iff.mpr fun y _ => by
      obtain ⟨x, rfl⟩ := hf y
      have : g x = 0 := by have hm : x ∈ LinearMap.ker g := h ▸ trivial; exact hm
      exact (Submodule.Quotient.mk_eq_zero _).mp this)
  have hle : LinearMap.ker g ≤ radPow A 1 M :=
    (radPow_one_coatom_of_uniserial (K := K) hUM).2 _ hker_ne
  have hcoatG : IsCoatom (LinearMap.ker g) := by
    haveI : IsSimpleModule A (N ⧸ radPow A 1 N) :=
      isSimpleModule_iff_isCoatom.mpr (radPow_one_coatom_of_uniserial (K := K) hUN).1
    exact LinearMap.isCoatom_ker_of_surjective hgsurj
  have hker_eq : LinearMap.ker g = radPow A 1 M := by
    by_contra hne
    exact (radPow_one_coatom_of_uniserial (K := K) hUM).1.1 (hcoatG.2 _ (lt_of_le_of_ne hle hne))
  (Submodule.quotEquivOfEq _ _ hker_eq.symm).trans (LinearMap.quotKerEquivOfSurjective g hgsurj)

/-- For a quotient `Q = M ⧸ radPow A l M` and `s < l ≤ uLen M`,
    the `s`-th radical subquotient of `Q` is isomorphic to that of `M`. -/
noncomputable def radQuotEquivQuot {K A M : Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hU : IsUniserial A M) {s l : ℕ} (hs : s < l) (hl : l ≤ uLen K A M) :
    (radPow A s (M ⧸ radPow A l M) ⧸ radPow A 1 (radPow A s (M ⧸ radPow A l M))) ≃ₗ[A]
    (radPow A s M ⧸ radPow A 1 (radPow A s M)) := by
  let Q := M ⧸ radPow A l M
  let q : M →ₗ[A] Q := (radPow A l M).mkQ
  have hmap : (radPow A s M).map q = radPow A s Q := (radPow_quot_eq s l).symm
  let f : radPow A s M →ₗ[A] radPow A s Q :=
    { toFun := fun x => ⟨q x.1, hmap ▸ ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add q x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul q r x.1) }
  have hf : Function.Surjective f := fun ⟨y, hy⟩ => by
    rw [← hmap] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩
  haveI : Module.Finite A (radPow A s M) := by
    letI : Module K M := kModL K A M
    haveI : IsScalarTower K A M := kModL_tower K A M
    haveI : Module.Finite K M := finite_k_of_finite_A M
    haveI : Module.Finite K (radPow A s M) :=
      Module.Finite.of_injective ((radPow A s M).subtype.restrictScalars K) Subtype.val_injective
    exact Module.Finite.of_restrictScalars_finite K A (radPow A s M)
  haveI : Module.Finite A Q := Module.Finite.of_surjective q (Submodule.mkQ_surjective _)
  haveI : Module.Finite A (radPow A s Q) := by
    letI : Module K Q := kModL K A Q
    haveI : IsScalarTower K A Q := kModL_tower K A Q
    haveI : Module.Finite K Q := finite_k_of_finite_A Q
    haveI : Module.Finite K (radPow A s Q) :=
      Module.Finite.of_injective ((radPow A s Q).subtype.restrictScalars K) Subtype.val_injective
    exact Module.Finite.of_restrictScalars_finite K A (radPow A s Q)
  haveI : Nontrivial (radPow A s M) := (uLen_pos_iff (K := K)).mp (by rw [uLen_radPow (K := K)]; omega)
  haveI : Nontrivial (radPow A s Q) := (uLen_pos_iff (K := K)).mp (by
    rw [uLen_radPow (K := K), uLen_quot_radPow (K := K) hl]; omega)
  exact (topEquivOfSurj (K := K) (isUniserial_submodule hU _)
    (isUniserial_submodule (isUniserial_of_surj hU (Submodule.mkQ_surjective _)) _) hf).symm

/-- For a submodule `N = radPow A t M` and `s + t < uLen M`,
    the `s`-th radical subquotient of `N` is isomorphic to the `(t + s)`-th of `M`. -/
noncomputable def radQuotEquivRadPow {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    (t s : ℕ) :
    (radPow A s (radPow A t M) ⧸ radPow A 1 (radPow A s (radPow A t M))) ≃ₗ[A]
    (radPow A (t + s) M ⧸ radPow A 1 (radPow A (t + s) M)) := by
  let g : radPow A s (radPow A t M) →ₗ[A] M := (radPow A t M).subtype.comp (radPow A s (radPow A t M)).subtype
  have hginj : Function.Injective g := Subtype.val_injective.comp Subtype.val_injective
  have hgran : LinearMap.range g = radPow A (t + s) M := by
    ext x; constructor
    · rintro ⟨y, rfl⟩
      have hm : (y.1 : M) ∈ (radPow A s (radPow A t M)).map (radPow A t M).subtype :=
        ⟨y.1, y.2, rfl⟩
      rwa [radPow_subtype_eq] at hm
    · intro hx
      rw [← radPow_subtype_eq t s] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨⟨y, hy⟩, rfl⟩
  let e1 : radPow A s (radPow A t M) ≃ₗ[A] radPow A (t + s) M :=
    (LinearEquiv.ofInjective g hginj).trans (LinearEquiv.ofEq _ _ hgran)
  exact topEquivOfEquiv e1

/-! ### `NakSkel`: basic deduplicated skeleton of a Nakayama algebra -/

structure NakSkel (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] where
  m : ℕ
  e : Fin m → A
  prim : ∀ i, IsPrimIdem (e i)
  noniso : ∀ i j, Nonempty (leftProj (e i) ≃ₗ[A] leftProj (e j)) → i = j
  cover : ∀ f : A, IsPrimIdem f → ∃ i, Nonempty (leftProj f ≃ₗ[A] leftProj (e i))
  uniserial_P : ∀ i, IsUniserial A (leftProj (e i))
  uniserial_I : ∀ i, IsUniserial A (DualR K A (rightProj (e i)))
  c : Fin m → ℕ
  hc_def : ∀ i, c i = uLen K A (leftProj (e i))
  hc_pos : ∀ i, 1 ≤ c i
  next : Fin m → Option (Fin m)
  next_none : ∀ i, next i = none ↔ c i = 1
  next_some : ∀ i j, next i = some j ↔
    2 ≤ c i ∧ Nonempty ((leftProj (e j) ⧸ radPow A 1 (leftProj (e j))) ≃ₗ[A]
      (radPow A 1 (leftProj (e i)) ⧸ radPow A 1 (radPow A 1 (leftProj (e i)))))
  kupisch : ∀ i j, next i = some j → c i ≤ c j + 1
  next_inj : ∀ i₁ i₂ j, next i₁ = some j → next i₂ = some j → i₁ = i₂

namespace NakSkel

variable {K A : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
variable (S : NakSkel K A)

abbrev P (i : Fin S.m) : Type := leftProj (S.e i)
abbrev QMod (i : Fin S.m) (l : ℕ) : Type := S.P i ⧸ radPow A l (S.P i)
abbrev Top (i : Fin S.m) : Type := S.P i ⧸ radPow A 1 (S.P i)

instance (i : Fin S.m) : Module.Finite A (S.P i) := (leftProj_finite_and_proj (S.prim i).1).1
instance (i : Fin S.m) : Module.Projective A (S.P i) := (leftProj_finite_and_proj (S.prim i).1).2
instance (i : Fin S.m) (l : ℕ) : Module.Finite A (S.QMod i l) :=
  Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)
instance (i : Fin S.m) : IsSimpleModule A (S.Top i) := by
  haveI : Nontrivial (S.P i) := uLen_pos_iff.mp (by rw [← S.hc_def i]; have := S.hc_pos i; omega)
  exact isSimpleModule_iff_isCoatom.mpr (radPow_one_coatom_of_uniserial (K := K) (S.uniserial_P i)).1

lemma uniserial_QMod (i : Fin S.m) (l : ℕ) : IsUniserial A (S.QMod i l) :=
  isUniserial_of_surj (S.uniserial_P i) (Submodule.mkQ_surjective _)

lemma uLen_QMod {i : Fin S.m} {l : ℕ} (hl : l ≤ S.c i) : uLen K A (S.QMod i l) = l :=
  uLen_quot_radPow (by rw [← S.hc_def i]; exact hl)

lemma isIndecomposable_QMod {i : Fin S.m} {l : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ S.c i) :
    IsIndecomposable A (S.QMod i l) := by
  haveI : Nontrivial (S.QMod i l) := uLen_pos_iff.mp (by rw [S.uLen_QMod hl2]; omega)
  exact isIndecomposable_of_isUniserial (S.uniserial_QMod i l)

lemma top_equiv_iff {i j : Fin S.m} : Nonempty (S.Top i ≃ₗ[A] S.Top j) ↔ i = j := by
  constructor
  · rintro ⟨iso⟩
    obtain ⟨s, hs⟩ := (hom_leftProj_simple_equiv (K := K) (S.prim i) (S.Top j)).mp ⟨iso⟩
    -- Actually lift `iso : P i ⧸ rad P i ≃ P j ⧸ rad P j` to `P i → P j` and show it is bijective!
    have lift_surj : ∀ a b : Fin S.m, (S.Top a ≃ₗ[A] S.Top b) →
        ∃ f : S.P a →ₗ[A] S.P b, Function.Surjective f := fun a b eab => by
      obtain ⟨f, hf⟩ := Module.projective_lifting_property (radPow A 1 (S.P b)).mkQ
        (eab.toLinearMap.comp (radPow A 1 (S.P a)).mkQ) (Submodule.mkQ_surjective _)
      refine ⟨f, ?_⟩
      rw [← LinearMap.range_eq_top]; by_contra hne
      haveI : Nontrivial (S.P b) := uLen_pos_iff.mp (by rw [← S.hc_def b]; have := S.hc_pos b; omega)
      have hle := (radPow_one_coatom_of_uniserial (K := K) (S.uniserial_P b)).2 _ hne
      have h0 : (radPow A 1 (S.P b)).mkQ.comp f = 0 := by
        ext x; exact (Submodule.Quotient.mk_eq_zero _).mpr (hle ⟨x, rfl⟩)
      rw [hf] at h0
      haveI : Nontrivial (S.Top b) := IsSimpleModule.nontrivial A (S.Top b)
      obtain ⟨y, hy⟩ := exists_ne (0 : S.Top b)
      obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (eab.symm y)
      have := LinearMap.congr_fun h0 x
      change eab ((radPow A 1 (S.P a)).mkQ x) = 0 at this
      rw [hx, eab.apply_symm_apply] at this
      exact hy this
    obtain ⟨f, hf⟩ := lift_surj i j iso
    obtain ⟨g, hg⟩ := lift_surj j i iso.symm
    haveI : Module.Finite K (leftProj (S.e i)) :=
      Module.Finite.of_injective ((leftProj (S.e i)).subtype.restrictScalars K) Subtype.val_injective
    haveI : Module.Finite K (leftProj (S.e j)) :=
      Module.Finite.of_injective ((leftProj (S.e j)).subtype.restrictScalars K) Subtype.val_injective
    let fk : S.P i →ₗ[K] S.P j := f.restrictScalars K
    let gk : S.P j →ₗ[K] S.P i := g.restrictScalars K
    have hbij : Function.Bijective f := by
      have h1 : Module.finrank K (S.P j) ≤ Module.finrank K (S.P i) :=
        LinearMap.finrank_le_finrank_of_surjective (f := fk) hf
      have h2 : Module.finrank K (S.P i) ≤ Module.finrank K (S.P j) :=
        LinearMap.finrank_le_finrank_of_surjective (f := gk) hg
      have hinj : Function.Injective fk := by
        have hrr := LinearMap.finrank_range_add_finrank_ker fk
        have hran : Module.finrank K (LinearMap.range fk) = Module.finrank K (S.P j) := by
          rw [LinearMap.range_eq_top.mpr (show Function.Surjective fk from hf), finrank_top]
        have hk0 : Module.finrank K (LinearMap.ker fk) = 0 := by omega
        exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk0)
      exact ⟨hinj, hf⟩
    exact S.noniso i j ⟨LinearEquiv.ofBijective f hbij⟩
  · rintro rfl; exact ⟨LinearEquiv.refl A _⟩

/-- Iterate `S.next` `k` times. -/
def nextIter : ℕ → Fin S.m → Option (Fin S.m)
  | 0, i => some i
  | k + 1, i => (S.next i).bind (nextIter k)

lemma nextIter_add (a b : ℕ) (i : Fin S.m) :
    S.nextIter (a + b) i = (S.nextIter a i).bind (S.nextIter b) := by
  induction a generalizing i with
  | zero => simp [nextIter]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 from by omega]
    simp only [nextIter]
    cases S.next i with
    | none => rfl
    | some j => exact ih j

/-- Composition factors of `P i`: for every `k < c i`, `nextIter k i = some j` and
    `rad^k P_i ⧸ rad^{k+1} P_i ≃ S_j`. -/
lemma comp_factor (i : Fin S.m) :
    ∀ k : ℕ, k < S.c i →
      ∃ j : Fin S.m, S.nextIter k i = some j ∧
        Nonempty (S.Top j ≃ₗ[A] (radPow A k (S.P i) ⧸ radPow A 1 (radPow A k (S.P i)))) := by
  intro k
  induction k generalizing i with
  | zero =>
    intro _
    refine ⟨i, rfl, ⟨?_⟩⟩
    exact (topEquivOfEquiv (LinearEquiv.ofEq _ _ (radPow_zero A (S.P i)).symm |> fun e =>
      (Submodule.topEquiv (R := A) (M := S.P i)).symm.trans e))
  | succ k ih =>
    intro hk
    have hc2 : 2 ≤ S.c i := by omega
    have hnn : S.next i ≠ none := fun h => by
      have := (S.next_none i).mp h; omega
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hnn
    obtain ⟨_, ⟨ej⟩⟩ := (S.next_some i j).mp hj
    -- Lift `ej : Top j ≃ rad P_i ⧸ rad^2 P_i` to a surjection `P_j ↠ rad P_i`
    obtain ⟨f, hf_ran, _⟩ := lift_to_radPow_of_top_equiv (K := K) (S.uniserial_P j) (S.uniserial_P i)
      (s := 1) (by rw [← S.hc_def i]; omega) ej
    let g : S.P j →ₗ[A] radPow A 1 (S.P i) :=
      { toFun := fun x => ⟨f x, by rw [← hf_ran]; exact ⟨x, rfl⟩⟩
        map_add' := fun x y => Subtype.ext (map_add f x y)
        map_smul' := fun r x => Subtype.ext (map_smul f r x) }
    have hg : Function.Surjective g := fun ⟨y, hy⟩ => by
      rw [← hf_ran] at hy; obtain ⟨x, rfl⟩ := hy; exact ⟨x, rfl⟩
    haveI : Module.Finite A (radPow A 1 (S.P i)) := by
      haveI : Module.Finite K (radPow A 1 (S.P i)) :=
        Module.Finite.of_injective ((radPow A 1 (S.P i)).subtype.restrictScalars K) Subtype.val_injective
      exact Module.Finite.of_restrictScalars_finite K A (radPow A 1 (S.P i))
    obtain ⟨eqv⟩ := quot_radPow_sub_equiv_of_surj (K := K) (S.uniserial_P j)
      (isUniserial_submodule (S.uniserial_P i) _) hg
    have hlenR : uLen K A (radPow A 1 (S.P i)) = S.c i - 1 := by
      rw [uLen_radPow (K := K), ← S.hc_def i]
    rw [hlenR] at eqv
    have hkj : k < S.c j := by have := S.kupisch i j hj; omega
    obtain ⟨t, ht_next, ⟨et⟩⟩ := ih j hkj
    refine ⟨t, by simp [nextIter, hj, ht_next], ?_⟩
    -- Map `rad^k P_j ⧸ rad^{k+1} P_j` through `QMod j (c_i - 1) ≃ rad^1 P_i` to `rad^{k+1} P_i ⧸ rad^{k+2} P_i`
    let eQ := (radQuotEquivQuot (K := K) (S.uniserial_P j) (s := k) (l := S.c i - 1)
      (by omega) (by rw [← S.hc_def j]; have := S.kupisch i j hj; omega)).symm
    let eR0 : radPow A k (S.QMod j (S.c i - 1)) ≃ₗ[A] radPow A k (radPow A 1 (S.P i)) :=
      LinearEquiv.ofBijective
        ({ toFun := fun x => ⟨eqv x.1, by
             have hm : eqv x.1 ∈ (radPow A k (S.QMod j (S.c i - 1))).map eqv.toLinearMap := ⟨x.1, x.2, rfl⟩
             rwa [radPow_equiv_map eqv k] at hm⟩
           map_add' := fun x y => Subtype.ext (map_add eqv x.1 y.1)
           map_smul' := fun r x => Subtype.ext (map_smul eqv r x.1) } :
          radPow A k (S.QMod j (S.c i - 1)) →ₗ[A] radPow A k (radPow A 1 (S.P i)))
        ⟨fun x y h => Subtype.ext (eqv.injective (congrArg Subtype.val h)),
         fun ⟨y, hy⟩ => by
           rw [← radPow_equiv_map eqv k] at hy
           obtain ⟨x, hx, rfl⟩ := hy
           exact ⟨⟨x, hx⟩, rfl⟩⟩
    let eR := @topEquivOfEquiv A (radPow A k (S.QMod j (S.c i - 1))) (radPow A k (radPow A 1 (S.P i)))
      _ _ _ _ _ eR0
    let eS := radQuotEquivRadPow (A := A) (M := S.P i) 1 k
    exact ⟨((et.trans eQ).trans eR).trans (eS.trans (topEquivOfEquiv
      (LinearEquiv.ofEq _ _ (by rw [Nat.add_comm]))))⟩

lemma qmod_equiv_iff {i₁ i₂ : Fin S.m} {l₁ l₂ : ℕ}
    (h1a : 1 ≤ l₁) (h1b : l₁ ≤ S.c i₁) (h2a : 1 ≤ l₂) (h2b : l₂ ≤ S.c i₂) :
    Nonempty (S.QMod i₁ l₁ ≃ₗ[A] S.QMod i₂ l₂) ↔ i₁ = i₂ ∧ l₁ = l₂ := by
  constructor
  · rintro ⟨e⟩
    have hl : l₁ = l₂ := by
      have := uLen_equiv (K := K) e
      rwa [S.uLen_QMod h1b, S.uLen_QMod h2b] at this
    have hi : i₁ = i₂ := S.top_equiv_iff.mp (by
      have h1 : Nonempty (S.Top i₁ ≃ₗ[A] (S.QMod i₁ l₁ ⧸ radPow A 1 (S.QMod i₁ l₁))) := by
        haveI : Nontrivial (S.P i₁) := (uLen_pos_iff (K := K)).mp (by rw [← S.hc_def i₁]; omega)
        haveI : Nontrivial (S.QMod i₁ l₁) := (uLen_pos_iff (K := K)).mp (by rw [S.uLen_QMod h1b]; omega)
        exact ⟨topEquivOfSurj (K := K) (S.uniserial_P i₁) (S.uniserial_QMod i₁ l₁)
          (Submodule.mkQ_surjective _)⟩
      have h2 : Nonempty (S.Top i₂ ≃ₗ[A] (S.QMod i₂ l₂ ⧸ radPow A 1 (S.QMod i₂ l₂))) := by
        haveI : Nontrivial (S.P i₂) := (uLen_pos_iff (K := K)).mp (by rw [← S.hc_def i₂]; omega)
        haveI : Nontrivial (S.QMod i₂ l₂) := (uLen_pos_iff (K := K)).mp (by rw [S.uLen_QMod h2b]; omega)
        exact ⟨topEquivOfSurj (K := K) (S.uniserial_P i₂) (S.uniserial_QMod i₂ l₂)
          (Submodule.mkQ_surjective _)⟩
      obtain ⟨e1⟩ := h1; obtain ⟨e2⟩ := h2
      exact ⟨(e1.trans (topEquivOfEquiv e)).trans e2.symm⟩)
    exact ⟨hi, hl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨LinearEquiv.refl A _⟩

lemma exists_qmod_equiv_of_indec {X : Type} [AddCommGroup X] [Module A X]
    [Module.Finite A X] (hX : IsIndecomposable A X) (hU : IsUniserial A X) :
    ∃ (i : Fin S.m) (l : ℕ), 1 ≤ l ∧ l ≤ S.c i ∧ Nonempty (X ≃ₗ[A] S.QMod i l) := by
  haveI : Nontrivial X := hX.1
  obtain ⟨k, es, hp, _, hs⟩ := exists_prim_idem_decomp (K := K) (A := A)
  obtain ⟨t, f, hf⟩ := exists_surj_from_leftProj_of_uniserial (K := K) hp hs hU
  obtain ⟨i, ⟨ei⟩⟩ := S.cover (es t) (hp t)
  have hf' : Function.Surjective (f.comp ei.symm.toLinearMap) := hf.comp ei.symm.surjective
  obtain ⟨eqv⟩ := quot_radPow_sub_equiv_of_surj (K := K) (S.uniserial_P i) hU hf'
  have hl1 : 1 ≤ uLen K A X := (uLen_pos_iff (K := K)).mpr inferInstance
  have hl2 : uLen K A X ≤ S.c i := by
    rw [S.hc_def i]
    have h1 : uLen K A (S.P i ⧸ radPow A (uLen K A X) (S.P i)) = uLen K A X := uLen_equiv (K := K) eqv
    by_contra hgt; push Not at hgt
    have hb : radPow A (uLen K A X) (S.P i) = ⊥ :=
      le_bot_iff.mp (by rw [← radPow_uLen (K := K) (A := A) (M := S.P i)]; exact radPow_antitone (le_of_lt hgt))
    have hlt : uLen K A (S.P i ⧸ radPow A (uLen K A X) (S.P i)) = uLen K A (S.P i) :=
      uLen_equiv (K := K) ((Submodule.quotEquivOfEq _ _ hb).trans (Submodule.quotEquivOfEqBot ⊥ rfl))
    have hci : uLen K A (S.P i) = uLen K A (leftProj (S.e i)) := rfl
    omega
  exact ⟨i, uLen K A X, hl1, hl2, ⟨eqv.symm⟩⟩

/-! ### Acyclic vs cyclic classification of `next` -/

/-- `i` belongs to a cycle of period `n ≥ 1`. -/
def InCycle (i : Fin S.m) (n : ℕ) : Prop :=
  1 ≤ n ∧ S.nextIter n i = some i ∧ ∀ k, 1 ≤ k → k < n → S.nextIter k i ≠ some i

lemma nextIter_of_inCycle {i : Fin S.m} {n : ℕ} (hc : S.InCycle i n) :
    ∀ k : ℕ, ∃ j : Fin S.m, S.nextIter k i = some j ∧ S.InCycle j n := by
  intro k
  induction k with
  | zero => exact ⟨i, rfl, hc⟩
  | succ k ih =>
    obtain ⟨j, hj, hjc⟩ := ih
    have hstep : ∃ j' : Fin S.m, S.next j = some j' := by
      by_contra h; push Not at h
      have hnone : S.next j = none := Option.eq_none_iff_forall_not_mem.mpr fun x hx => h x hx
      have hni : S.nextIter n j = none := by
        obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by have h := hjc.1; omega : n ≠ 0)
        rw [hr]; simp [nextIter, hnone]
      rw [hjc.2.1] at hni; cases hni
    obtain ⟨j', hj'⟩ := hstep
    refine ⟨j', ?_, ?_⟩
    · rw [S.nextIter_add k 1 i, hj]; simp [nextIter, hj']
    · refine ⟨hjc.1, ?_, ?_⟩
      · have h1 : S.nextIter (1 + n) j = S.nextIter (n + 1) j := by rw [Nat.add_comm]
        rw [S.nextIter_add 1 n j, S.nextIter_add n 1 j, hjc.2.1] at h1
        simpa [nextIter, hj'] using h1
      · intro r hr1 hrn hrr
        apply hjc.2.2 r hr1 hrn
        have h1 : S.nextIter (r + 1) j = some j' := by
          rw [Nat.add_comm, S.nextIter_add 1 r j]; simpa [nextIter, hj'] using hrr
        rw [S.nextIter_add r 1 j] at h1
        cases hrz : S.nextIter r j with
        | none => simp [hrz] at h1
        | some w =>
          rw [hrz] at h1; simp [nextIter] at h1
          have hweq : w = j := S.next_inj w j j' h1 hj'
          exact congrArg some hweq

lemma nextIter_mod_inCycle {i : Fin S.m} {n : ℕ} (hc : S.InCycle i n) (k : ℕ) :
    S.nextIter k i = S.nextIter (k % n) i := by
  have hdiv : k = n * (k / n) + k % n := (Nat.div_add_mod k n).symm
  conv_lhs => rw [hdiv]
  have hmul : ∀ q : ℕ, S.nextIter (n * q) i = some i := fun q => by
    induction q with
    | zero => simp [nextIter]
    | succ q ih =>
      rw [Nat.mul_succ, S.nextIter_add (n * q) n i, ih]; simpa using hc.2.1
  rw [S.nextIter_add (n * (k / n)) (k % n) i, hmul]; dsimp

lemma nextIter_inCycle_eq_iff {i : Fin S.m} {n : ℕ} (hc : S.InCycle i n) {a b : ℕ} :
    S.nextIter a i = S.nextIter b i ↔ a % n = b % n := by
  rw [S.nextIter_mod_inCycle hc a, S.nextIter_mod_inCycle hc b]
  constructor
  · intro heq
    have hlt_a : a % n < n := Nat.mod_lt a (by have := hc.1; omega)
    have hlt_b : b % n < n := Nat.mod_lt b (by have := hc.1; omega)
    -- Use `nextIter_inj` backward: if `a % n < b % n`, cancel `a % n` steps to get `nextIter (b%n - a%n) i = some i`!
    have cancel : ∀ x y : ℕ, x < y → y < n → S.nextIter x i = S.nextIter y i → False :=
      fun x y hxy hyn h => by
        obtain ⟨d, rfl⟩ : ∃ d, y = d + x := ⟨y - x, by omega⟩
        rw [S.nextIter_add d x i] at h
        have hstep_inj : ∀ t u v, S.nextIter t u = S.nextIter t v →
            S.nextIter t u ≠ none → u = v := fun t => by
          induction t with
          | zero => intro u v huv _; exact Option.some.inj huv
          | succ t ih =>
            intro u v huv hne
            have h1 : S.nextIter (t + 1) u = (S.nextIter t u).bind S.next := by
              rw [S.nextIter_add t 1 u]; cases S.nextIter t u with
              | none => rfl | some w => simp [nextIter]
            have h2 : S.nextIter (t + 1) v = (S.nextIter t v).bind S.next := by
              rw [S.nextIter_add t 1 v]; cases S.nextIter t v with
              | none => rfl | some w => simp [nextIter]
            cases hu : S.nextIter t u with
            | none => rw [h1, hu] at hne; exact absurd rfl hne
            | some w₁ =>
              cases hv : S.nextIter t v with
              | none => rw [h1, hu, h2, hv] at huv; rw [h1, hu] at hne; exact absurd huv hne
              | some w₂ =>
                rw [h1, hu, h2, hv] at huv; rw [h1, hu] at hne; dsimp at huv hne
                cases hw : S.next w₁ with
                | none => exact absurd hw hne
                | some z =>
                  rw [hw] at huv
                  exact ih u v (hu.trans ((congrArg some (S.next_inj w₁ w₂ z hw huv.symm)).trans hv.symm))
                    (by rw [hu]; simp)
        cases hdi : S.nextIter d i with
        | none =>
          rw [hdi] at h; dsimp at h
          obtain ⟨j, hj, _⟩ := S.nextIter_of_inCycle hc x
          rw [hj] at h; cases h
        | some w =>
          rw [hdi] at h; dsimp at h
          have hne : S.nextIter x i ≠ none := by
            obtain ⟨j, hj, _⟩ := S.nextIter_of_inCycle hc x; rw [hj]; simp
          have hwi : w = i := hstep_inj x w i h.symm (by rw [← h]; exact hne)
          exact hc.2.2 d (by omega) (by omega) (hdi.trans (congrArg some hwi))
    rcases lt_trichotomy (a % n) (b % n) with h | h | h
    · exact absurd heq (fun e => cancel _ _ h hlt_b e)
    · exact h
    · exact absurd heq.symm (fun e => cancel _ _ h hlt_a e)
  · intro h; rw [h]

/-- Dichotomy: every vertex `i : Fin S.m` either lies in a unique cycle of period `n`,
    or all vertices `nextIter k i` (`k < c i`) are pairwise distinct (acyclic). -/
lemma cycle_or_acyclic (i : Fin S.m) :
    (∃ n : ℕ, S.InCycle i n) ∨
    (∀ a b : ℕ, a < S.c i → b < S.c i → S.nextIter a i = S.nextIter b i → a = b) := by
  by_cases hcyc : ∃ n : ℕ, S.InCycle i n
  · exact Or.inl hcyc
  · right
    intro a b ha hb hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b a hb ha hab.symm (Ne.symm hne) (by omega)
    -- `a < b < c i` and `nextIter a i = nextIter b i = some j`
    obtain ⟨j, hj, _⟩ := S.comp_factor i a ha
    have hbj : S.nextIter b i = some j := hab.symm.trans hj
    -- First show `j` lies in a cycle of period dividing `b - a`!
    have hj_ret : S.nextIter (b - a) j = some j := by
      have : S.nextIter b i = (S.nextIter a i).bind (S.nextIter (b - a)) := by
        rw [← S.nextIter_add, show a + (b - a) = b from by omega]
      rw [hj, hbj] at this; exact this.symm
    -- Now cancel `a` steps backwards using `next_inj`: since `nextIter (b - a) j = some j`,
    -- `j` has a predecessor `j'` in the cycle (`next j' = some j`). If `a > 0`, `nextIter (a-1) i`
    -- also maps to `j`, so `nextIter (a-1) i = some j'`, hence by induction `i` is in that cycle!
    have hback : ∀ t : ℕ, ∀ u : Fin S.m, ∀ v : Fin S.m,
        S.nextIter t u = some v → S.nextIter (b - a) v = some v → S.nextIter (b - a) u = some u := by
      intro t
      induction t with
      | zero => intro u v huv hv; have := Option.some.inj huv; subst this; exact hv
      | succ t ih =>
        intro u v huv hv
        rw [S.nextIter_add t 1 u] at huv
        cases htu : S.nextIter t u with
        | none => simp [htu] at huv
        | some w =>
          rw [htu] at huv; simp [nextIter] at huv
          -- `next w = some v` and `nextIter (b - a) v = some v`.
          -- Write `b - a = (b - a - 1) + 1`, so `next (nextIter (b-a-1) v) = some v`!
          have hd : 1 ≤ b - a := by omega
          have h1 : S.nextIter (b - a) v = (S.nextIter (b - a - 1) v).bind S.next := by
            let r := b - a - 1
            have hr : b - a = r + 1 := by omega
            have heq : S.nextIter (b - a) v = S.nextIter (r + 1) v := by rw [hr]
            rw [heq, S.nextIter_add r 1 v]
            cases S.nextIter r v with
            | none => rfl | some p => simp [nextIter]
          rw [hv] at h1
          cases hp : S.nextIter (b - a - 1) v with
          | none => simp [hp] at h1
          | some p =>
            rw [hp] at h1; dsimp at h1
            have hwp : w = p := S.next_inj w p v huv h1.symm
            have hw_ret : S.nextIter (b - a) w = some w := by
              have hr : b - a = 1 + (b - a - 1) := by omega
              rw [hr, S.nextIter_add 1 (b - a - 1) w]
              rw [show S.nextIter 1 w = S.next w from by simp [nextIter], huv]
              dsimp; rw [hp, hwp]
            exact ih u w htu hw_ret
    have hi_ret : S.nextIter (b - a) i = some i := hback a i j hj hj_ret
    -- Take the smallest `n ≥ 1` with `nextIter n i = some i`
    have hex : ∃ n : ℕ, 1 ≤ n ∧ S.nextIter n i = some i := ⟨b - a, by omega, hi_ret⟩
    classical
    let n := Nat.find hex
    have hn := Nat.find_spec hex
    exact hcyc ⟨n, hn.1, hn.2, fun k hk1 hkn hk =>
      Nat.find_min hex hkn ⟨hk1, hk⟩⟩

lemma kupisch_iter_cycle {i j : Fin S.m} {n : ℕ} (hc : S.InCycle i n) (k : ℕ)
    (hk : S.nextIter k i = some j) : S.c i ≤ S.c j + k := by
  induction k generalizing i with
  | zero =>
    have : i = j := Option.some.inj hk; subst this; omega
  | succ k ih =>
    simp only [nextIter] at hk
    cases hni : S.next i with
    | none => simp [hni] at hk
    | some w =>
      rw [hni] at hk; dsimp at hk
      obtain ⟨_, hwc⟩ := S.nextIter_of_inCycle hc 1
      have hwc' : S.InCycle w n := by
        obtain ⟨w', hw', hwc'⟩ := S.nextIter_of_inCycle hc 1
        have heq : w = w' := Option.some.inj (by
          have : S.nextIter 1 i = some w := by simpa [nextIter] using hni
          exact this.symm.trans hw')
        exact heq ▸ hwc'
      have h1 := S.kupisch i w hni
      have h2 := ih hwc' hk
      omega

lemma two_le_c_of_inCycle {i : Fin S.m} {n : ℕ} (hc : S.InCycle i n) : 2 ≤ S.c i := by
  have hnn : S.next i ≠ none := fun h => by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hc.1; omega : n ≠ 0)
    have h1 := hc.2.1; rw [hr] at h1; simp [nextIter, h] at h1
  have hc1 : S.c i ≠ 1 := fun h => hnn ((S.next_none i).mpr h)
  have := S.hc_pos i; omega

/-! ### Cycle endomorphism surjectivity (works over ANY field `K` and ANY skew-automorphism!) -/

/-- For any `i : Fin S.m` and `k < S.c i`, there is a `K`-linear map
    `End_A(P_i) → End_A(rad^k P_i ⧸ rad^{k+1} P_i)` which is surjective whenever `i` lies in a cycle. -/
lemma end_P_surj_on_radQuot {i j : Fin S.m} {n : ℕ} (hc : S.InCycle i n)
    {k : ℕ} (hk : S.nextIter k i = some j) (hkc : k < S.c i) :
    Module.Finite K (S.Top i →ₗ[A] S.Top i) ∧
    Module.Finite K (S.Top j →ₗ[A] S.Top j) ∧
    Module.finrank K (S.Top i →ₗ[A] S.Top i) = Module.finrank K (S.Top j →ₗ[A] S.Top j) ∧
    ∀ (e : S.Top j ≃ₗ[A] (radPow A k (S.P i) ⧸ radPow A 1 (radPow A k (S.P i))))
      (u : (radPow A k (S.P i) ⧸ radPow A 1 (radPow A k (S.P i))) →ₗ[A]
           (radPow A k (S.P i) ⧸ radPow A 1 (radPow A k (S.P i)))),
      ∃ φ : S.P i →ₗ[A] S.P i,
        ∀ x : radPow A k (S.P i),
          (radPow A 1 (radPow A k (S.P i))).mkQ ⟨φ x.1, radPow_map_le φ k ⟨x.1, x.2, rfl⟩⟩ =
          u ((radPow A 1 (radPow A k (S.P i))).mkQ x) := by
  -- First build for ANY `a : Fin S.m` and `t < S.c a` with `nextIter t a = some b`,
  -- the induced `K`-algebra map `α : End_A(Top a) →ₗ[K] End_A(Top b)` and show it is injective!
  -- `S.Top a` inherits canonical `Module K` and `IsScalarTower K A` from `leftProj (S.e a)`.
  have hfin_end : ∀ a : Fin S.m, Module.Finite K (S.Top a →ₗ[A] S.Top a) := fun a => by
    haveI : Module.Finite K (leftProj (S.e a)) :=
      Module.Finite.of_injective ((leftProj (S.e a)).subtype.restrictScalars K) Subtype.val_injective
    let mkqK : leftProj (S.e a) →ₗ[K] S.Top a :=
      { toFun := (radPow A 1 (S.P a)).mkQ
        map_add' := (radPow A 1 (S.P a)).mkQ.map_add'
        map_smul' := fun c x => by
          rw [← algebraMap_smul A c x, RingHom.id_apply, ← algebraMap_smul A c _]
          exact (radPow A 1 (S.P a)).mkQ.map_smul (algebraMap K A c) x }
    haveI : Module.Finite K (S.Top a) := by
      classical
      obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K) (M := leftProj (S.e a))
      refine Module.Finite.of_fg_top ⟨s.image mkqK, eq_top_iff.mpr fun y _ => ?_⟩
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
      have hx : x ∈ Submodule.span K (s : Set (leftProj (S.e a))) := hs ▸ trivial
      change mkqK x ∈ _
      exact Submodule.span_induction
        (fun v hv => Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv)))
        (by rw [map_zero]; exact zero_mem _)
        (fun u v _ _ hu hv => by rw [map_add]; exact add_mem hu hv)
        (fun c u _ hu => by rw [map_smul]; exact Submodule.smul_mem _ c hu) hx
    let emb : (S.Top a →ₗ[A] S.Top a) →ₗ[K] (S.Top a →ₗ[K] S.Top a) :=
      { toFun := fun f =>
          { toFun := f
            map_add' := f.map_add'
            map_smul' := fun c x => by
              rw [← algebraMap_smul A c x, RingHom.id_apply, ← algebraMap_smul A c _]
              exact f.map_smul (algebraMap K A c) x }
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Module.Finite.of_injective emb (fun f g h => LinearMap.ext fun x => LinearMap.congr_fun h x)
  have mk_alg_map : ∀ (a b : Fin S.m) (t : ℕ), t < S.c a → S.nextIter t a = some b →
      ∀ (eb : S.Top b ≃ₗ[A] (radPow A t (S.P a) ⧸ radPow A 1 (radPow A t (S.P a)))),
      ∃ ψ : (S.Top a →ₗ[A] S.Top a) →ₗ[K] (S.Top b →ₗ[A] S.Top b),
        Function.Injective ψ ∧
        (∀ φ : S.P a →ₗ[A] S.P a, ∀ v : S.Top a →ₗ[A] S.Top a,
          (∀ x : S.P a, (radPow A 1 (S.P a)).mkQ (φ x) = v ((radPow A 1 (S.P a)).mkQ x)) →
          ∀ x : radPow A t (S.P a),
            (radPow A 1 (radPow A t (S.P a))).mkQ ⟨φ x.1, radPow_map_le φ t ⟨x.1, x.2, rfl⟩⟩ =
            eb (ψ v (eb.symm ((radPow A 1 (radPow A t (S.P a))).mkQ x)))) := by
    intro a b t htc htab eb
    -- Every `v : End_A(Top a)` lifts to `φ : End_A(P a)` (by projectivity), and any two lifts differ by `rad`
    let liftOf : (S.Top a →ₗ[A] S.Top a) → (S.P a →ₗ[A] S.P a) := fun v =>
      Classical.choose (Module.projective_lifting_property (radPow A 1 (S.P a)).mkQ
        (v.comp (radPow A 1 (S.P a)).mkQ) (Submodule.mkQ_surjective _))
    have hlift : ∀ v x, (radPow A 1 (S.P a)).mkQ (liftOf v x) = v ((radPow A 1 (S.P a)).mkQ x) :=
      fun v x => LinearMap.congr_fun
        (Classical.choose_spec (Module.projective_lifting_property (radPow A 1 (S.P a)).mkQ
          (v.comp (radPow A 1 (S.P a)).mkQ) (Submodule.mkQ_surjective _))) x
    let ind : (S.P a →ₗ[A] S.P a) → (S.Top b →ₗ[A] S.Top b) := fun φ =>
      let φR : radPow A t (S.P a) →ₗ[A] radPow A t (S.P a) :=
        { toFun := fun x => ⟨φ x.1, radPow_map_le φ t ⟨x.1, x.2, rfl⟩⟩
          map_add' := fun x y => Subtype.ext (map_add φ x.1 y.1)
          map_smul' := fun r x => Subtype.ext (map_smul φ r x.1) }
      eb.symm.toLinearMap.comp
        ((Submodule.mapQ (radPow A 1 (radPow A t (S.P a))) (radPow A 1 (radPow A t (S.P a))) φR
          (fun x hx => by
            show φR x ∈ radPow A 1 (radPow A t (S.P a))
            have h1 : x.1 ∈ radPow A (t + 1) (S.P a) := by
              have hm : x.1 ∈ (radPow A 1 (radPow A t (S.P a))).map (radPow A t (S.P a)).subtype :=
                ⟨x, hx, rfl⟩
              rwa [radPow_subtype_eq] at hm
            have h2 : φ x.1 ∈ radPow A (t + 1) (S.P a) :=
              radPow_map_le φ (t + 1) ⟨x.1, h1, rfl⟩
            rw [← radPow_subtype_eq t 1] at h2
            obtain ⟨y, hy, hyx⟩ := h2
            exact (Subtype.ext hyx : y = φR x) ▸ hy)).comp eb.toLinearMap)
    have hind_apply : ∀ (φ : S.P a →ₗ[A] S.P a) (x : radPow A t (S.P a)),
        eb (ind φ (eb.symm ((radPow A 1 (radPow A t (S.P a))).mkQ x))) =
        (radPow A 1 (radPow A t (S.P a))).mkQ ⟨φ x.1, radPow_map_le φ t ⟨x.1, x.2, rfl⟩⟩ :=
      fun φ x => by simp [ind, eb.apply_symm_apply]
    have hind_zero : ∀ φ : S.P a →ₗ[A] S.P a,
        (∀ x, φ x ∈ radPow A 1 (S.P a)) → ind φ = 0 := fun φ hφ => by
      have hmap : ∀ x : radPow A t (S.P a), φ x.1 ∈ radPow A (t + 1) (S.P a) := fun x => by
        have hx : x.1 ∈ (Ring.jacobson A) ^ t • (⊤ : Submodule A (S.P a)) := x.2
        have hle : (radPow A t (S.P a)).map φ ≤ radPow A (t + 1) (S.P a) := by
          rw [radPow_map_eq, ← radPow_smul_radPow t 1]
          exact Submodule.smul_mono le_rfl (fun z hz => by
            obtain ⟨w, _, rfl⟩ := hz; exact hφ w)
        exact hle ⟨x.1, hx, rfl⟩
      refine LinearMap.ext fun q => ?_
      obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (eb q)
      apply eb.injective
      change eb (ind φ q) = eb 0
      rw [map_zero, show q = eb.symm ((radPow A 1 (radPow A t (S.P a))).mkQ x) from by
        rw [hx, eb.symm_apply_apply], hind_apply]
      have h2 := hmap x
      rw [← radPow_subtype_eq t 1] at h2
      obtain ⟨y, hy, hyx⟩ := h2
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        ((Subtype.ext (show y.1 = φ x.1 from hyx) : y = ⟨φ x.1, radPow_map_le φ t ⟨x.1, x.2, rfl⟩⟩) ▸ hy)
    have hind_eq : ∀ φ₁ φ₂ : S.P a →ₗ[A] S.P a,
        (∀ x, (radPow A 1 (S.P a)).mkQ (φ₁ x) = (radPow A 1 (S.P a)).mkQ (φ₂ x)) →
        ind φ₁ = ind φ₂ := fun φ₁ φ₂ h => by
      have hsub : ind (φ₁ - φ₂) = 0 := hind_zero (φ₁ - φ₂) fun x =>
        (Submodule.Quotient.mk_eq_zero _).mp (by
          change (radPow A 1 (S.P a)).mkQ (φ₁ x - φ₂ x) = 0
          rw [map_sub, sub_eq_zero]; exact h x)
      refine LinearMap.ext fun q => ?_
      obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (eb q)
      apply eb.injective
      have hq' : q = eb.symm ((radPow A 1 (radPow A t (S.P a))).mkQ x) := by
        rw [hx, eb.symm_apply_apply]
      rw [hq', hind_apply, hind_apply]
      have hz := congrArg eb (LinearMap.congr_fun hsub q)
      change eb (ind (φ₁ - φ₂) q) = eb 0 at hz
      rw [map_zero, hq', hind_apply] at hz
      exact sub_eq_zero.mp (by rw [← map_sub]; exact hz)
    let ψ : (S.Top a →ₗ[A] S.Top a) →ₗ[K] (S.Top b →ₗ[A] S.Top b) :=
      { toFun := fun v => ind (liftOf v)
        map_add' := fun v₁ v₂ => by
          have := hind_eq (liftOf (v₁ + v₂)) (liftOf v₁ + liftOf v₂) fun x => by
            rw [hlift]
            change (v₁ + v₂) _ = (radPow A 1 (S.P a)).mkQ (liftOf v₁ x + liftOf v₂ x)
            rw [map_add, hlift, hlift]; rfl
          rw [this]; refine LinearMap.ext fun q => ?_
          obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (eb q)
          apply eb.injective
          have hq' : q = eb.symm ((radPow A 1 (radPow A t (S.P a))).mkQ x) := by
            rw [hx, eb.symm_apply_apply]
          rw [hq', LinearMap.add_apply, map_add, hind_apply, hind_apply, hind_apply, ← map_add]; rfl
        map_smul' := fun c v => by
          let scLift : S.P a →ₗ[A] S.P a :=
            { toFun := fun x => c • liftOf v x
              map_add' := fun x y => by rw [map_add, smul_add]
              map_smul' := fun r x => by
                rw [map_smul, RingHom.id_apply, ← algebraMap_smul A c (r • liftOf v x),
                  ← algebraMap_smul A c (liftOf v x), smul_smul, smul_smul, Algebra.commutes] }
          have := hind_eq (liftOf (c • v)) scLift fun x => by
            rw [hlift, LinearMap.smul_apply]
            change c • v ((radPow A 1 (S.P a)).mkQ x) = (radPow A 1 (S.P a)).mkQ (c • liftOf v x)
            rw [← algebraMap_smul A c (liftOf v x), map_smul, algebraMap_smul, hlift]
          change ind (liftOf (c • v)) = c • ind (liftOf v)
          rw [this]; refine LinearMap.ext fun q => ?_
          obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (eb q)
          apply eb.injective
          have hq' : q = eb.symm ((radPow A 1 (radPow A t (S.P a))).mkQ x) := by
            rw [hx, eb.symm_apply_apply]
          have heb_smul : ∀ (w : S.Top b), eb (c • w) = c • eb w := fun w => by
            rw [← algebraMap_smul A c w, map_smul, algebraMap_smul]
          rw [hq', LinearMap.smul_apply, heb_smul, hind_apply, hind_apply]
          change (radPow A 1 (radPow A t (S.P a))).mkQ ⟨c • liftOf v x.1, _⟩ =
            c • (radPow A 1 (radPow A t (S.P a))).mkQ ⟨liftOf v x.1, _⟩
          have hrhs : c • (radPow A 1 (radPow A t (S.P a))).mkQ ⟨liftOf v x.1, radPow_map_le (liftOf v) t ⟨x.1, x.2, rfl⟩⟩ =
              (radPow A 1 (radPow A t (S.P a))).mkQ (algebraMap K A c • ⟨liftOf v x.1, radPow_map_le (liftOf v) t ⟨x.1, x.2, rfl⟩⟩) := by
            rw [← algebraMap_smul A c, map_smul]
          rw [hrhs]; congr 1
          exact Subtype.ext (algebraMap_smul A c (liftOf v x.1)).symm }
    have hψ_inj : Function.Injective ψ := by
      refine LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun v hv => ?_)
      by_contra hv0
      have hvbij : Function.Bijective v := LinearMap.bijective_of_ne_zero hv0
      haveI : Nontrivial (S.P a) := (uLen_pos_iff (K := K)).mp (by rw [← S.hc_def a]; have := S.hc_pos a; omega)
      have hφ_surj : Function.Surjective (liftOf v) := by
        rw [← LinearMap.range_eq_top]; by_contra hne
        have hle := (radPow_one_coatom_of_uniserial (K := K) (S.uniserial_P a)).2 _ hne
        haveI : Nontrivial (S.Top a) := IsSimpleModule.nontrivial A (S.Top a)
        obtain ⟨y, hy⟩ := exists_ne (0 : S.Top a)
        obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ ((LinearEquiv.ofBijective v hvbij).symm y)
        have h0 : (radPow A 1 (S.P a)).mkQ (liftOf v x) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr (hle ⟨x, rfl⟩)
        rw [hlift, hx] at h0
        exact hy ((LinearEquiv.ofBijective v hvbij).apply_symm_apply y ▸ h0)
      haveI : Module.Finite K (leftProj (S.e a)) :=
        Module.Finite.of_injective ((leftProj (S.e a)).subtype.restrictScalars K) Subtype.val_injective
      have hφ_bij : Function.Bijective (liftOf v) := by
        let fk : leftProj (S.e a) →ₗ[K] leftProj (S.e a) := (liftOf v).restrictScalars K
        have hrr := LinearMap.finrank_range_add_finrank_ker fk
        have hran : Module.finrank K (LinearMap.range fk) =
            Module.finrank K (leftProj (S.e a)) := by
          rw [LinearMap.range_eq_top.mpr (show Function.Surjective fk from hφ_surj), finrank_top]
        have hk0 : Module.finrank K (LinearMap.ker fk) = 0 := by omega
        have hinj : Function.Injective fk := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk0)
        exact ⟨hinj, hφ_surj⟩
      let φe : S.P a ≃ₗ[A] S.P a := LinearEquiv.ofBijective (liftOf v) hφ_bij
      have h0 : ind (liftOf v) = 0 := hv
      have hinv := hind_eq ((liftOf v).comp φe.symm.toLinearMap) LinearMap.id (fun _ => by simp [φe])
      have hid_nz : ind (LinearMap.id : S.P a →ₗ[A] S.P a) ≠ 0 := fun hz => by
        haveI : Nontrivial (S.Top b) := IsSimpleModule.nontrivial A (S.Top b)
        obtain ⟨q, hq⟩ := exists_ne (0 : S.Top b)
        have h1 := LinearMap.congr_fun hz q
        have h2 : ind (LinearMap.id : S.P a →ₗ[A] S.P a) q = q := by
          obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (eb q)
          apply eb.injective
          have hq' : q = eb.symm ((radPow A 1 (radPow A t (S.P a))).mkQ x) := by
            rw [hx, eb.symm_apply_apply]
          rw [hq', hind_apply, eb.apply_symm_apply]; rfl
        rw [h2] at h1; exact hq h1
      have hcomp_0 : ind (liftOf v) = 0 → ind LinearMap.id = 0 := fun hz => by
        refine LinearMap.ext fun q => ?_
        obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (eb q)
        apply eb.injective
        have hq' : q = eb.symm ((radPow A 1 (radPow A t (S.P a))).mkQ x) := by
          rw [hx, eb.symm_apply_apply]
        have hy : φe.symm x.1 ∈ radPow A t (S.P a) :=
          radPow_map_le φe.symm.toLinearMap t ⟨x.1, x.2, rfl⟩
        have hstep := congrArg eb (LinearMap.congr_fun hz (eb.symm ((radPow A 1 (radPow A t (S.P a))).mkQ ⟨φe.symm x.1, hy⟩)))
        change eb (ind (liftOf v) _) = eb 0 at hstep
        rw [map_zero, hind_apply] at hstep
        change eb (ind LinearMap.id q) = eb 0
        rw [map_zero, hq', ← hinv, hind_apply]
        exact hstep
      exact hid_nz (hcomp_0 h0)
    refine ⟨ψ, hψ_inj, fun φ v hv x => ?_⟩
    have heq := hind_eq φ (liftOf v) (fun y => (hv y).trans (hlift v y).symm)
    rw [← hind_apply φ x, heq]; rfl
  -- Use the cycle to show `finrank_K End(Top a) ≤ finrank_K End(Top b)` for all cycle edges, hence equal!
  have hdim_step : ∀ a b : Fin S.m, S.next a = some b →
      Module.finrank K (S.Top a →ₗ[A] S.Top a) ≤ Module.finrank K (S.Top b →ₗ[A] S.Top b) := by
    intro a b hab
    obtain ⟨hc2, ⟨eb⟩⟩ := (S.next_some a b).mp hab
    obtain ⟨ψ, hψ_inj, _⟩ := mk_alg_map a b 1 (by omega)
      (by simp [nextIter, hab]) eb
    haveI : Module.Finite K (S.Top b →ₗ[A] S.Top b) := hfin_end b
    exact LinearMap.finrank_le_finrank_of_injective hψ_inj
  have hdim_eq : ∀ a b : Fin S.m, (∃ t, S.nextIter t a = some b) → S.InCycle a n →
      Module.finrank K (S.Top a →ₗ[A] S.Top a) = Module.finrank K (S.Top b →ₗ[A] S.Top b) := by
    intro a b ⟨t, htab⟩ ha
    have hmono : ∀ r u v, S.nextIter r u = some v →
        Module.finrank K (S.Top u →ₗ[A] S.Top u) ≤ Module.finrank K (S.Top v →ₗ[A] S.Top v) := by
      intro r; induction r with
      | zero => intro u v h; have := Option.some.inj h; subst this; exact le_rfl
      | succ r ih =>
        intro u v h
        simp only [nextIter] at h
        cases hu : S.next u with
        | none => simp [hu] at h
        | some w =>
          rw [hu] at h; dsimp at h
          exact le_trans (hdim_step u w hu) (ih w v h)
    have h1 := hmono t a b htab
    have hback : S.nextIter (n - t % n) b = some a := by
      have hdiv : S.nextIter (t % n) a = some b := by rw [← S.nextIter_mod_inCycle ha t]; exact htab
      have htot : S.nextIter (t % n + (n - t % n)) a = some a := by
        have hlt : t % n < n := Nat.mod_lt t (by have := ha.1; omega)
        rw [show t % n + (n - t % n) = n from by omega]
        exact ha.2.1
      rw [S.nextIter_add, hdiv] at htot; exact htot
    exact le_antisymm h1 (hmono _ b a hback)
  refine ⟨hfin_end i, hfin_end j, hdim_eq i j ⟨k, hk⟩ hc, fun e u => ?_⟩
  obtain ⟨ψ, hψ_inj, hψ_act⟩ := mk_alg_map i j k hkc hk e
  haveI : Module.Finite K (S.Top i →ₗ[A] S.Top i) := hfin_end i
  haveI : Module.Finite K (S.Top j →ₗ[A] S.Top j) := hfin_end j
  have hfeq := hdim_eq i j ⟨k, hk⟩ hc
  have hψ_surj : Function.Surjective ψ := by
    have := LinearMap.finrank_range_add_finrank_ker ψ
    rw [LinearMap.ker_eq_bot.mpr hψ_inj, finrank_bot, add_zero] at this
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))
  let uj : S.Top j →ₗ[A] S.Top j := e.symm.toLinearMap.comp (u.comp e.toLinearMap)
  obtain ⟨v, hv⟩ := hψ_surj uj
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property (radPow A 1 (S.P i)).mkQ
    (v.comp (radPow A 1 (S.P i)).mkQ) (Submodule.mkQ_surjective _)
  refine ⟨φ, fun x => ?_⟩
  rw [hψ_act φ v (fun y => LinearMap.congr_fun hφ y) x, hv]
  change e (e.symm (u (e (e.symm _)))) = u _
  simp [e.apply_symm_apply]

/-! ### `NonRigid A (QMod i l)` criterion via `ProjectiveResolution.extMk` -/

lemma nonRigid_qmod_iff {i : Fin S.m} {l : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ S.c i) :
    NonRigid A (ModuleCat.of A (S.QMod i l)) ↔
      ∃ n : ℕ, S.InCycle i n ∧ n ≤ l ∧ l + n ≤ S.c i := by
  let X := S.QMod i l
  let q : S.P i →ₗ[A] X := (radPow A l (S.P i)).mkQ
  have hq : Function.Surjective q := Submodule.mkQ_surjective _
  let Ω := radPow A l (S.P i)
  have hΩ_len : uLen K A Ω = S.c i - l := by rw [uLen_radPow, ← S.hc_def i]
  haveI : Module.Finite A Ω := by
    haveI : Module.Finite K Ω :=
      Module.Finite.of_injective (Ω.subtype.restrictScalars K) Subtype.val_injective
    exact Module.Finite.of_restrictScalars_finite K A Ω
  -- Build a projective resolution of `X` with `X_0 = P i`, `X_1 = P j` (or `0` if `l = c i`)
  have hstep1 : ∃ (P₁ : Type) (_ : AddCommGroup P₁) (_ : Module A P₁) (_ : Module.Projective A P₁)
      (p₁ : P₁ →ₗ[A] Ω), Function.Surjective p₁ := by
    by_cases hfull : l = S.c i
    · have hbot : Ω = ⊥ := by
        show radPow A l (S.P i) = ⊥; rw [hfull, S.hc_def i, radPow_uLen]
      have hP0 : Module.Projective A PUnit.{1} :=
        Module.Projective.of_split (0 : PUnit.{1} →ₗ[A] PUnit.{1}) (0 : PUnit.{1} →ₗ[A] PUnit.{1})
          (LinearMap.ext fun _ => rfl)
      exact ⟨PUnit.{1}, inferInstance, inferInstance, hP0, 0,
        fun ⟨y, hy⟩ => ⟨PUnit.unit, Subtype.ext (by rw [hbot] at hy; exact hy.symm)⟩⟩
    · have hlt : l < S.c i := by omega
      obtain ⟨j, hj, ⟨ej⟩⟩ := S.comp_factor i l (by omega)
      obtain ⟨f, hf_ran, _⟩ := lift_to_radPow_of_top_equiv (K := K) (S.uniserial_P j) (S.uniserial_P i)
        (s := l) (by rw [← S.hc_def i]; omega) ej
      refine ⟨S.P j, inferInstance, inferInstance, inferInstance,
        { toFun := fun x => ⟨f x, show f x ∈ radPow A l (S.P i) by rw [← hf_ran]; exact ⟨x, rfl⟩⟩
          map_add' := fun x y => Subtype.ext (map_add f x y)
          map_smul' := fun r x => Subtype.ext (map_smul f r x) },
        fun ⟨y, hy⟩ => by
          have hy' : y ∈ LinearMap.range f := by rw [hf_ran]; exact hy
          obtain ⟨x, rfl⟩ := hy'; exact ⟨x, rfl⟩⟩
  obtain ⟨P₁, _, _, hP₁, p₁, hp₁⟩ := hstep1
  -- Build the rest of the projective resolution using `EnoughProjectives`
  let d₁ : P₁ →ₗ[A] S.P i := Ω.subtype.comp p₁
  have build_res : ∃ (R : ProjectiveResolution (ModuleCat.of A X))
      (hX0 : R.complex.X 0 = ModuleCat.of A (S.P i))
      (hX1 : R.complex.X 1 = ModuleCat.of A P₁),
      R.complex.d 1 0 = eqToHom hX1 ≫ ModuleCat.ofHom d₁ ≫ eqToHom hX0.symm := by
    letI : Module.Projective A P₁ := hP₁
    let step : ℕ → Σ (Z : ModuleCat.{0} A), Σ (P : ModuleCat.{0} A),
        { f : P ⟶ Z // Projective P ∧ Epi f } :=
      Nat.rec
        ⟨ModuleCat.of A X, ModuleCat.of A (S.P i),
          ModuleCat.ofHom q, inferInstance,
          (ModuleCat.epi_iff_surjective _).mpr hq⟩
        (fun n prev =>
          match n with
          | 0 => ⟨ModuleCat.of A Ω, ModuleCat.of A P₁,
              ModuleCat.ofHom p₁, inferInstance,
              (ModuleCat.epi_iff_surjective _).mpr hp₁⟩
          | _ + 1 =>
            let K := kernel prev.2.2.1
            ⟨K, Projective.over K, Projective.π K, inferInstance, inferInstance⟩)
    let incl : ∀ n : ℕ, (step (n + 1)).1 ⟶ (step n).2.1
      | 0 => ModuleCat.ofHom Ω.subtype
      | n + 1 => kernel.ι (step (n + 1)).2.2.1
    let obj : ℕ → ModuleCat.{0} A := fun n => (step n).2.1
    let diff : ∀ n : ℕ, obj (n + 1) ⟶ obj n := fun n => (step (n + 1)).2.2.1 ≫ incl n
    have hcomp : ∀ n : ℕ, diff (n + 1) ≫ diff n = 0 := fun n => by
      change ((step (n + 2)).2.2.1 ≫ kernel.ι (step (n + 1)).2.2.1) ≫
        ((step (n + 1)).2.2.1 ≫ incl n) = 0
      rw [Category.assoc, kernel.condition_assoc, zero_comp, comp_zero]
    let C : ChainComplex (ModuleCat.{0} A) ℕ := ChainComplex.of obj diff hcomp
    have hπ_comp : C.d 1 0 ≫ ModuleCat.ofHom q = 0 := by
      rw [show C.d 1 0 = diff 0 from ChainComplex.of_d obj diff 0]
      change (ModuleCat.ofHom p₁ ≫ ModuleCat.ofHom Ω.subtype) ≫ ModuleCat.ofHom q = 0
      rw [Category.assoc]
      have : ModuleCat.ofHom Ω.subtype ≫ ModuleCat.ofHom q = 0 :=
        ModuleCat.hom_ext (LinearMap.ext fun ⟨x, hx⟩ => (Submodule.Quotient.mk_eq_zero _).mpr hx)
      rw [this, comp_zero]
    let R : ProjectiveResolution (ModuleCat.of A X) :=
      { complex := C
        projective := fun n => (step n).2.2.2.1
        π := (ChainComplex.toSingle₀Equiv C (ModuleCat.of A X)).symm ⟨ModuleCat.ofHom q, hπ_comp⟩
        quasiIso := ⟨fun n => by
          cases n with
          | zero =>
            rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
            · refine (ShortComplex.exact_and_epi_g_iff_of_iso
                (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
                  (by dsimp; rw [Category.id_comp, Category.comp_id])
                  (by dsimp; rw [Category.id_comp, Category.comp_id]))).2 ?_
              refine ⟨?_, (ModuleCat.epi_iff_surjective _).mpr hq⟩
              rw [ShortComplex.moduleCat_exact_iff]
              intro x hx
              have hx' : x ∈ Ω := (Submodule.Quotient.mk_eq_zero _).mp hx
              obtain ⟨y, hy⟩ := hp₁ ⟨x, hx'⟩
              refine ⟨y, ?_⟩
              have hd := congrArg (fun f => f y) (ChainComplex.of_d obj diff 0)
              exact hd.trans (congrArg Subtype.val hy)
            all_goals rfl
          | succ n =>
            rw [quasiIsoAt_iff_exactAt']
            · rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
              have hd1 : C.d (n + 2) (n + 1) = diff (n + 1) := ChainComplex.of_d obj diff (n + 1)
              have hd0 : C.d (n + 1) n = diff n := ChainComplex.of_d obj diff n
              refine (ShortComplex.exact_iff_of_iso
                (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
                  (by dsimp; rw [Category.id_comp, Category.comp_id])
                  (by dsimp; rw [Category.id_comp, Category.comp_id]))).2 ?_
              have hmono : Mono (incl n) := match n with
                | 0 => (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
                | n + 1 => inferInstance
              rw [ShortComplex.moduleCat_exact_iff]
              intro y hy
              have hgy : (diff n) y = 0 := by
                have := congrArg (fun φ => φ y) hd0
                exact this.symm.trans hy
              have hpy : (step (n + 1)).2.2.1 y = 0 := by
                have hinj := (ModuleCat.mono_iff_injective (incl n)).mp hmono
                apply hinj
                exact (show (incl n) ((step (n + 1)).2.2.1 y) = 0 from hgy).trans (map_zero _).symm
              obtain ⟨k, hk⟩ := (ShortComplex.moduleCat_exact_iff _).mp
                (ShortComplex.exact_kernel (step (n + 1)).2.2.1) y hpy
              have hepi := (step (n + 2)).2.2.2.2
              obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (step (n + 2)).2.2.1).mp hepi k
              refine ⟨z, ?_⟩
              have := congrArg (fun φ => φ z) hd1
              exact this.trans (by change (incl (n + 1)) ((step (n + 2)).2.2.1 z) = y; rw [hz, hk])
            · exact ChainComplex.exactAt_succ_single_obj _ _⟩ }
    have hd0 : C.d 1 0 = diff 0 := ChainComplex.of_d obj diff 0
    exact ⟨R, rfl, rfl, by
      show C.d 1 0 = 𝟙 (obj 1) ≫ ModuleCat.ofHom d₁ ≫ 𝟙 (obj 0)
      rw [Category.id_comp, hd0]; exact (Category.comp_id _).symm⟩
  obtain ⟨R, hX0, hX1, hd1⟩ := build_res
  -- Key fact: `Ext^1(X, X)` is trivial iff `∀ h : Ω →ₗ[A] X, h = 0`!
  have hext_iff : Subsingleton (Abelian.Ext.{0} (ModuleCat.of A X) (ModuleCat.of A X) 1) ↔
      ∀ h : Ω →ₗ[A] X, h = 0 := by
    have hcob_zero : ∀ g : R.complex.X 0 ⟶ ModuleCat.of A X, R.complex.d 1 0 ≫ g = 0 := fun g => by
      have hg' : R.complex.d 1 0 ≫ g = eqToHom hX1 ≫ ModuleCat.ofHom d₁ ≫ eqToHom hX0.symm ≫ g := by
        rw [hd1, Category.assoc, Category.assoc]
      have hvan : ∀ x : P₁, (eqToHom hX0.symm ≫ g) (d₁ x) = 0 := fun x => by
        have hx : d₁ x ∈ radPow A l (S.P i) := (p₁ x).2
        have hg_map : (eqToHom hX0.symm ≫ g).hom (d₁ x) ∈ radPow A l X :=
          radPow_map_le (eqToHom hX0.symm ≫ g).hom l ⟨d₁ x, hx, rfl⟩
        rw [radPow_quot_eq_bot le_rfl] at hg_map
        exact hg_map
      rw [hg']
      ext x
      exact hvan ((eqToHom hX1) x)
    constructor
    · intro hsub h
      let f : R.complex.X 1 ⟶ ModuleCat.of A X := eqToHom hX1 ≫ ModuleCat.ofHom (h.comp p₁)
      have hf : R.complex.d 2 1 ≫ f = 0 := by
        have hcomp0 : R.complex.d 2 1 ≫ R.complex.d 1 0 = 0 := R.complex.d_comp_d 2 1 0
        have hinj : Function.Injective (Ω.subtype) := Subtype.val_injective
        ext z
        have h0 : (R.complex.d 2 1 ≫ R.complex.d 1 0 ≫ eqToHom hX0) z = 0 := by
          rw [← Category.assoc, hcomp0, zero_comp]; rfl
        have h1 : d₁ ((eqToHom hX1) (R.complex.d 2 1 z)) = 0 := by
          rw [hd1] at h0; simpa [Category.assoc] using h0
        have h2 : p₁ ((eqToHom hX1) (R.complex.d 2 1 z)) = 0 :=
          hinj (h1.trans (map_zero _).symm)
        change h (p₁ ((eqToHom hX1) (R.complex.d 2 1 z))) = 0
        rw [h2, map_zero]
      have hzero : R.extMk f 2 rfl hf = 0 := Subsingleton.elim _ _
      obtain ⟨g, hg⟩ := (R.extMk_eq_zero_iff f 2 rfl hf 0 rfl).mp hzero
      rw [hcob_zero g] at hg
      ext ω
      obtain ⟨x, rfl⟩ := hp₁ ω
      have hpt : (eqToHom hX1.symm ≫ f) x = 0 := by
        rw [hg.symm, comp_zero]; rfl
      simpa [f] using hpt
    · intro hall
      refine ⟨fun α β => ?_⟩
      suffices h0 : ∀ γ : Abelian.Ext.{0} (ModuleCat.of A X) (ModuleCat.of A X) 1, γ = 0 by
        rw [h0 α, h0 β]
      intro γ
      obtain ⟨f, hf, rfl⟩ := R.extMk_surjective γ 2 rfl
      -- Show `f` vanishes on `ker p₁`, hence factors through `Ω`!
      have hf_ker : ∀ x : P₁, p₁ x = 0 → f (eqToHom hX1.symm x) = 0 := fun x hx => by
        have hdx : d₁ x = 0 := by change (p₁ x).1 = 0; rw [hx]; rfl
        have hx' : (R.complex.d 1 0 ≫ eqToHom hX0) (eqToHom hX1.symm x) = 0 := by
          rw [hd1]
          have hcat : (eqToHom hX1.symm ≫ eqToHom hX1 ≫ ModuleCat.ofHom d₁ ≫ eqToHom hX0.symm ≫ eqToHom hX0) =
              ModuleCat.ofHom d₁ := by simp
          exact (congrArg (fun φ => φ x) hcat).trans hdx
        have hx'' : (R.complex.d 1 0) (eqToHom hX1.symm x) = 0 := by
          have hx1 : (eqToHom hX0) ((R.complex.d 1 0) (eqToHom hX1.symm x)) = 0 := hx'
          have hcat : ∀ z, (eqToHom hX0.symm) ((eqToHom hX0) z) = z := fun z =>
            congrArg (fun φ => φ z) (by simp : eqToHom hX0 ≫ eqToHom hX0.symm = 𝟙 _)
          exact (hcat _).symm.trans ((congrArg (eqToHom hX0.symm) hx1).trans (map_zero _))
        have hex := R.exact_succ 0
        rw [ShortComplex.moduleCat_exact_iff] at hex
        obtain ⟨z, hz⟩ := hex (eqToHom hX1.symm x) hx''
        have h0 : (R.complex.d 2 1 ≫ f) z = 0 := by rw [hf]; rfl
        change f (R.complex.d 2 1 z) = 0 at h0
        rwa [hz] at h0
      let f' : P₁ →ₗ[A] X := (eqToHom hX1.symm ≫ f).hom
      have hker_le : LinearMap.ker p₁ ≤ LinearMap.ker f' := fun x hx => hf_ker x hx
      let h : Ω →ₗ[A] X := (Submodule.liftQ (LinearMap.ker p₁) f' hker_le).comp
        (LinearMap.quotKerEquivOfSurjective p₁ hp₁).symm.toLinearMap
      have hh0 : h = 0 := hall h
      have hf0 : f = 0 := by
        ext y
        have h1 : h (p₁ (eqToHom hX1 y)) = f y := by
          have : (LinearMap.quotKerEquivOfSurjective p₁ hp₁).symm (p₁ (eqToHom hX1 y)) =
              (LinearMap.ker p₁).mkQ (eqToHom hX1 y) := by
            apply (LinearMap.quotKerEquivOfSurjective p₁ hp₁).injective
            rw [LinearEquiv.apply_symm_apply]; rfl
          change Submodule.liftQ _ f' hker_le ((LinearMap.quotKerEquivOfSurjective p₁ hp₁).symm _) = _
          rw [this]; change f' (eqToHom hX1 y) = f y
          exact congrArg (fun φ => φ y) (by simp : eqToHom hX1 ≫ eqToHom hX1.symm ≫ f = f)
        rw [hh0] at h1; exact h1.symm
      simp [hf0]
  rw [NonRigid, hext_iff]; push Not
  -- Characterize `∃ h : Ω →ₗ[A] X, h ≠ 0`!
  have hhom_iff : (∃ h : Ω →ₗ[A] X, h ≠ 0) ↔
      ∃ s : ℕ, s < l ∧ l - s ≤ S.c i - l ∧ S.nextIter s i = S.nextIter l i := by
    constructor
    · rintro ⟨h, hh⟩
      have hne : LinearMap.range h ≠ ⊥ := fun hb => hh (LinearMap.ext fun x =>
        Submodule.eq_bot_iff _ |>.mp hb (h x) ⟨x, rfl⟩)
      have hlenX : uLen K A X = l := S.uLen_QMod hl2
      have hreq := eq_radPow_uLen_sub (K := K) (S.uniserial_QMod i l) (LinearMap.range h)
      set s := l - uLen K A (LinearMap.range h)
      have hlenR_pos : 0 < uLen K A (LinearMap.range h) :=
        uLen_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
      have hs_lt : s < l := by omega
      have hreq' : LinearMap.range h = radPow A s X := by rwa [hlenX] at hreq
      -- Length inequality: `l - s = uLen (range h) ≤ uLen Ω = c i - l`
      have hlen_le : l - s ≤ S.c i - l := by
        rw [← hΩ_len]
        have hsurj : Function.Surjective h.rangeRestrict := h.surjective_rangeRestrict
        by_contra hgt; push Not at hgt
        have hbot : radPow A (uLen K A Ω) (LinearMap.range h) = ⊥ := by
          rw [← radPow_map_of_surj hsurj, radPow_uLen, Submodule.map_bot]
        have := uLen_le_iff (K := K).mpr hbot; omega
      -- Top comparison: `Top (nextIter l i) ≃ Top Ω ≃ Top (range h) ≃ rad^s X / rad^{s+1} X ≃ Top (nextIter s i)`
      have hlt_ci : l < S.c i := by omega
      obtain ⟨jl, hjl, ⟨ejl⟩⟩ := S.comp_factor i l (by omega)
      obtain ⟨js, hjs, ⟨ejs⟩⟩ := S.comp_factor i s (by omega)
      haveI : Nontrivial Ω := uLen_pos_iff.mp (by rw [hΩ_len]; omega)
      haveI : Nontrivial (LinearMap.range h) := uLen_pos_iff.mp hlenR_pos
      haveI : Module.Finite A (LinearMap.range h) := Module.Finite.of_surjective _ h.surjective_rangeRestrict
      have heq_top := topEquivOfSurj (K := K) (isUniserial_submodule (S.uniserial_P i) _)
        (isUniserial_submodule (S.uniserial_QMod i l) _) h.surjective_rangeRestrict
      have heq_s := radQuotEquivQuot (K := K) (S.uniserial_P i) hs_lt (by rw [← S.hc_def i]; exact hl2)
      have heq_r : (LinearMap.range h ⧸ radPow A 1 (LinearMap.range h)) ≃ₗ[A]
          (radPow A s X ⧸ radPow A 1 (radPow A s X)) :=
        topEquivOfEquiv (LinearEquiv.ofEq _ _ hreq')
      have hjl_js : jl = js := S.top_equiv_iff.mp ⟨(((ejl.trans heq_top).trans heq_r).trans heq_s).trans ejs.symm⟩
      exact ⟨s, hs_lt, by omega, hjs.trans (congrArg some hjl_js.symm |>.trans hjl.symm)⟩
    · rintro ⟨s, hs_lt, hlen_le, hnext_eq⟩
      have hlt_ci : l < S.c i := by omega
      obtain ⟨jl, hjl, ⟨ejl⟩⟩ := S.comp_factor i l (by omega)
      obtain ⟨js, hjs, ⟨ejs⟩⟩ := S.comp_factor i s (by omega)
      have hjl_eq : jl = js := Option.some.inj (hjl.symm.trans hnext_eq.symm |>.trans hjs)
      subst hjl_eq
      -- Lift `S.P jl → rad^s X` with range `rad^s X`!
      have heq_s := (radQuotEquivQuot (K := K) (S.uniserial_P i) hs_lt (by rw [← S.hc_def i]; exact hl2)).symm
      obtain ⟨f, hf_ran, _⟩ := lift_to_radPow_of_top_equiv (K := K) (S.uniserial_P jl) (S.uniserial_QMod i l)
        (s := s) (by rw [S.uLen_QMod hl2]; exact hs_lt) (ejs.trans heq_s)
      -- Surjection `Ω ≃ S.P jl ⧸ rad^{c_i - l} P_jl ↠ S.P jl ⧸ rad^{l - s} P_jl ≃ rad^s X ↪ X`
      have hΩ_surj : ∃ g : S.P jl →ₗ[A] Ω, Function.Surjective g := by
        obtain ⟨f', hf'_ran, _⟩ := lift_to_radPow_of_top_equiv (K := K) (S.uniserial_P jl) (S.uniserial_P i)
          (s := l) (by rw [← S.hc_def i]; exact hlt_ci) ejl
        exact ⟨{ toFun := fun x => ⟨f' x, show f' x ∈ radPow A l (S.P i) by rw [← hf'_ran]; exact ⟨x, rfl⟩⟩
                 map_add' := fun x y => Subtype.ext (map_add f' x y)
                 map_smul' := fun r x => Subtype.ext (map_smul f' r x) },
          fun ⟨y, hy⟩ => by
            have hy' : y ∈ LinearMap.range f' := by rw [hf'_ran]; exact hy
            obtain ⟨x, rfl⟩ := hy'; exact ⟨x, rfl⟩⟩
      obtain ⟨g, hg⟩ := hΩ_surj
      obtain ⟨eΩ⟩ := quot_radPow_sub_equiv_of_surj (K := K) (S.uniserial_P jl)
        (isUniserial_submodule (S.uniserial_P i) _) hg
      have hker_f : radPow A (S.c i - l) (S.P jl) ≤ LinearMap.ker f := by
        intro x hx
        have h1 : f x ∈ (radPow A (S.c i - l) (S.P jl)).map f := ⟨x, hx, rfl⟩
        rw [radPow_map_eq, hf_ran] at h1
        have h2 : f x ∈ radPow A (s + (S.c i - l)) X := by
          have := radPow_smul_radPow (A := A) (S.c i - l) s (M := X)
          rw [Nat.add_comm] at this; exact this ▸ h1
        have hbot : radPow A (s + (S.c i - l)) X = ⊥ :=
          le_bot_iff.mp (by rw [← radPow_quot_eq_bot (M := S.P i) (l := l) (k := l) le_rfl]; exact radPow_antitone (by omega))
        rw [hbot] at h2; exact h2
      let h : Ω →ₗ[A] X :=
        (Submodule.liftQ (radPow A (uLen K A Ω) (S.P jl)) f (by rw [hΩ_len]; exact hker_f)).comp eΩ.symm.toLinearMap
      have hne : h ≠ 0 := fun h0 => by
        have hbot : radPow A s X = ⊥ := by
          rw [← hf_ran, eq_bot_iff]; rintro _ ⟨x, rfl⟩
          have := LinearMap.congr_fun h0 (eΩ ((radPow A (uLen K A Ω) (S.P jl)).mkQ x))
          rw [LinearMap.zero_apply] at this
          simpa [h, eΩ.symm_apply_apply] using this
        exact radPow_ne_bot_of_lt_uLen (by rw [S.uLen_QMod hl2]; exact hs_lt) hbot
      exact ⟨h, hne⟩
  rw [hhom_iff]
  constructor
  · rintro ⟨s, hs_lt, hlen_le, hnext_eq⟩
    rcases S.cycle_or_acyclic i with ⟨n, hn⟩ | hacyc
    · have hmod := (S.nextIter_inCycle_eq_iff hn).mp hnext_eq
      have hnl : n ≤ l := by
        by_contra hlt; push Not at hlt
        have h1 : s % n = s := Nat.mod_eq_of_lt (by omega)
        have h2 : l % n = l := Nat.mod_eq_of_lt hlt
        omega
      have hdvd : n ∣ (l - s) := by
        have : s ≡ l [MOD n] := hmod
        exact (Nat.modEq_iff_dvd' (le_of_lt hs_lt)).mp this
      have hn_le_sub : n ≤ l - s := Nat.le_of_dvd (by omega) hdvd
      exact ⟨n, hn, hnl, by omega⟩
    · have := hacyc s l (by omega) (by omega) hnext_eq; omega
  · rintro ⟨n, hn, hnl, hlc⟩
    refine ⟨l - n, by have := hn.1; omega, by omega, ?_⟩
    exact (S.nextIter_inCycle_eq_iff hn).mpr (by
      have := Nat.add_mod_right (l - n) n
      rw [show l - n + n = l from by omega] at this
      exact this.symm)

end NakSkel

/-! ### Existence of `NakSkel` from `IsNakayama A` -/

lemma exists_nakSkel {K A : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    (hNak : IsNakayama A) : Nonempty (NakSkel K A) := by
  classical
  obtain ⟨m₀, es₀, hp₀, _, hs₀⟩ := exists_prim_idem_decomp (K := K) (A := A)
  let rel : Fin m₀ → Fin m₀ → Prop := fun a b => Nonempty (leftProj (es₀ a) ≃ₗ[A] leftProj (es₀ b))
  letI st : Setoid (Fin m₀) :=
    { r := rel
      iseqv := ⟨fun _ => ⟨LinearEquiv.refl A _⟩,
        fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e1⟩ ⟨e2⟩ => ⟨e1.trans e2⟩⟩ }
  let Q := Quotient st
  haveI : Fintype Q := Quotient.fintype st
  let eqv : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let m := Fintype.card Q
  let e : Fin m → A := fun i => es₀ (Quotient.out (eqv.symm i))
  have prim : ∀ i, IsPrimIdem (e i) := fun i => hp₀ _
  have noniso : ∀ i j, Nonempty (leftProj (e i) ≃ₗ[A] leftProj (e j)) → i = j := fun i j hij => by
    have hq : Quotient.mk _ (Quotient.out (eqv.symm i)) = Quotient.mk _ (Quotient.out (eqv.symm j)) :=
      Quotient.sound hij
    simp only [Quotient.out_eq] at hq
    exact eqv.symm.injective hq
  have uniserial_P : ∀ i, IsUniserial A (leftProj (e i)) := fun i => by
    haveI : Module.Finite A (leftProj (e i)) := (leftProj_finite_and_proj (prim i).1).1
    exact hNak (ModuleCat.of A (leftProj (e i))) inferInstance (isIndecomposable_leftProj (prim i))
  have uniserial_I : ∀ i, IsUniserial A (DualR K A (rightProj (e i))) := fun i => by
    obtain ⟨hfin, _, hind⟩ := dualRightProj_props (K := K) (prim i)
    exact hNak (ModuleCat.of A (DualR K A (rightProj (e i)))) hfin hind
  have cover : ∀ f : A, IsPrimIdem f → ∃ i, Nonempty (leftProj f ≃ₗ[A] leftProj (e i)) := by
    intro f hf
    haveI : Module.Finite A (leftProj f) := (leftProj_finite_and_proj hf.1).1
    haveI : Module.Projective A (leftProj f) := (leftProj_finite_and_proj hf.1).2
    have hUf : IsUniserial A (leftProj f) :=
      hNak (ModuleCat.of A (leftProj f)) inferInstance (isIndecomposable_leftProj hf)
    haveI : Nontrivial (leftProj f) := (isIndecomposable_leftProj hf).1
    obtain ⟨a, g, hg⟩ := exists_surj_from_leftProj_of_uniserial (K := K) hp₀ hs₀ hUf
    obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
    have hdisj : Disjoint (LinearMap.ker g) (LinearMap.range s) := by
      rw [Submodule.disjoint_def]
      rintro x hx ⟨y, rfl⟩
      have h1 : g (s y) = y := LinearMap.congr_fun hs y
      rw [show g (s y) = 0 from hx] at h1
      rw [← h1, map_zero]
    have hsup : LinearMap.ker g ⊔ LinearMap.range s = ⊤ := by
      rw [eq_top_iff]; intro x _
      have h1 : x - s (g x) ∈ LinearMap.ker g := by
        show g (x - s (g x)) = 0
        rw [map_sub]
        have hgs : g (s (g x)) = g x := LinearMap.congr_fun hs (g x)
        rw [hgs, sub_self]
      have h2 : s (g x) ∈ LinearMap.range s := ⟨g x, rfl⟩
      simpa using Submodule.add_mem_sup h1 h2
    have hker : LinearMap.ker g = ⊥ := by
      rcases (isIndecomposable_leftProj (hp₀ a)).2 (LinearMap.ker g) (LinearMap.range s)
          ⟨hdisj, codisjoint_iff.mpr hsup⟩ with h | h
      · exact h
      · exfalso
        obtain ⟨y, hy⟩ := exists_ne (0 : leftProj f)
        have : s y = 0 := (Submodule.mem_bot A).mp (h ▸ ⟨y, rfl⟩)
        have hgy : g (s y) = y := LinearMap.congr_fun hs y
        rw [this, map_zero] at hgy; exact hy hgy.symm
    let eg : leftProj (es₀ a) ≃ₗ[A] leftProj f := LinearEquiv.ofBijective g ⟨LinearMap.ker_eq_bot.mp hker, hg⟩
    let i := eqv (Quotient.mk st a)
    have hq : Quotient.mk st a = Quotient.mk st (Quotient.out (eqv.symm i)) := by
      simp [i, Quotient.out_eq]
    obtain ⟨ea⟩ := Quotient.exact hq
    exact ⟨i, ⟨eg.symm.trans ea⟩⟩
  let c : Fin m → ℕ := fun i => uLen K A (leftProj (e i))
  have hc_pos : ∀ i, 1 ≤ c i := fun i =>
    (uLen_pos_iff (K := K)).mpr (isIndecomposable_leftProj (prim i)).1
  have top_noniso : ∀ i j : Fin m,
      Nonempty ((leftProj (e i) ⧸ radPow A 1 (leftProj (e i))) ≃ₗ[A]
        (leftProj (e j) ⧸ radPow A 1 (leftProj (e j)))) → i = j := by
    intro i j ⟨iso⟩
    have lift_surj : ∀ a b : Fin m,
        ((leftProj (e a) ⧸ radPow A 1 (leftProj (e a))) ≃ₗ[A]
         (leftProj (e b) ⧸ radPow A 1 (leftProj (e b)))) →
        ∃ f : leftProj (e a) →ₗ[A] leftProj (e b), Function.Surjective f := fun a b eab => by
      haveI := (leftProj_finite_and_proj (prim a).1).2
      haveI := (leftProj_finite_and_proj (prim b).1).1
      haveI : Nontrivial (leftProj (e b)) := (isIndecomposable_leftProj (prim b)).1
      obtain ⟨f, hf⟩ := Module.projective_lifting_property (radPow A 1 (leftProj (e b))).mkQ
        (eab.toLinearMap.comp (radPow A 1 (leftProj (e a))).mkQ) (Submodule.mkQ_surjective _)
      refine ⟨f, ?_⟩
      rw [← LinearMap.range_eq_top]; by_contra hne
      have hle := (radPow_one_coatom_of_uniserial (K := K) (uniserial_P b)).2 _ hne
      have h0 : (radPow A 1 (leftProj (e b))).mkQ.comp f = 0 := by
        ext x; exact (Submodule.Quotient.mk_eq_zero _).mpr (hle ⟨x, rfl⟩)
      rw [hf] at h0
      haveI : Nontrivial (leftProj (e b) ⧸ radPow A 1 (leftProj (e b))) :=
        Submodule.Quotient.nontrivial_iff.mpr (radPow_one_coatom_of_uniserial (K := K) (uniserial_P b)).1.1
      obtain ⟨y, hy⟩ := exists_ne (0 : leftProj (e b) ⧸ radPow A 1 (leftProj (e b)))
      obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (eab.symm y)
      have := LinearMap.congr_fun h0 x
      change eab ((radPow A 1 (leftProj (e a))).mkQ x) = 0 at this
      rw [hx, eab.apply_symm_apply] at this; exact hy this
    obtain ⟨f, hf⟩ := lift_surj i j iso
    obtain ⟨g, hg⟩ := lift_surj j i iso.symm
    haveI : Module.Finite A (leftProj (e i)) := (leftProj_finite_and_proj (prim i).1).1
    haveI : Module.Finite A (leftProj (e j)) := (leftProj_finite_and_proj (prim j).1).1
    haveI : Module.Finite K (leftProj (e i)) :=
      Module.Finite.of_injective ((leftProj (e i)).subtype.restrictScalars K) Subtype.val_injective
    haveI : Module.Finite K (leftProj (e j)) :=
      Module.Finite.of_injective ((leftProj (e j)).subtype.restrictScalars K) Subtype.val_injective
    let fk : leftProj (e i) →ₗ[K] leftProj (e j) := f.restrictScalars K
    let gk : leftProj (e j) →ₗ[K] leftProj (e i) := g.restrictScalars K
    have h1 := LinearMap.finrank_le_finrank_of_surjective (f := fk) hf
    have h2 := LinearMap.finrank_le_finrank_of_surjective (f := gk) hg
    have hinj : Function.Injective fk := by
      have hrr := LinearMap.finrank_range_add_finrank_ker fk
      rw [LinearMap.range_eq_top.mpr (show Function.Surjective fk from hf), finrank_top] at hrr
      exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
    exact noniso i j ⟨LinearEquiv.ofBijective f ⟨hinj, hf⟩⟩
  have hex_next : ∀ i : Fin m, 2 ≤ c i →
      ∃ j : Fin m, Nonempty ((leftProj (e j) ⧸ radPow A 1 (leftProj (e j))) ≃ₗ[A]
        (radPow A 1 (leftProj (e i)) ⧸ radPow A 1 (radPow A 1 (leftProj (e i))))) := by
    intro i hi
    haveI : Module.Finite A (leftProj (e i)) := (leftProj_finite_and_proj (prim i).1).1
    haveI : IsSimpleModule A
        (radPow A 1 (leftProj (e i)) ⧸ radPow A 1 (radPow A 1 (leftProj (e i)))) :=
      isSimpleModule_radQuot (K := K) (uniserial_P i) (by show 1 < c i; omega)
    let S := radPow A 1 (leftProj (e i)) ⧸ radPow A 1 (radPow A 1 (leftProj (e i)))
    haveI : Nontrivial S := IsSimpleModule.nontrivial A S
    obtain ⟨s, hs⟩ := exists_ne (0 : S)
    have hne : ∃ a : Fin m₀, es₀ a • s ≠ 0 := by
      by_contra h; push Not at h
      have hsum : ∑ a : Fin m₀, es₀ a • s = s := by rw [← Finset.sum_smul, hs₀, one_smul]
      rw [← hsum, Finset.sum_eq_zero (fun a _ => h a)] at hs; exact hs rfl
    obtain ⟨a, ha⟩ := hne
    obtain ⟨ea⟩ := (hom_leftProj_simple_equiv (K := K) (hp₀ a) S).mpr ⟨s, ha⟩
    obtain ⟨j, ⟨ej⟩⟩ := cover (es₀ a) (hp₀ a)
    exact ⟨j, ⟨(topEquivOfEquiv ej.symm).trans ea⟩⟩
  let next : Fin m → Option (Fin m) := fun i =>
    if h : 2 ≤ c i then some (Classical.choose (hex_next i h)) else none
  have next_none : ∀ i, next i = none ↔ c i = 1 := fun i => by
    unfold next; split_ifs with h
    · constructor
      · intro hh; cases hh
      · intro h1; omega
    · constructor
      · intro _; have := hc_pos i; omega
      · intro _; rfl
  have next_some : ∀ i j, next i = some j ↔
      2 ≤ c i ∧ Nonempty ((leftProj (e j) ⧸ radPow A 1 (leftProj (e j))) ≃ₗ[A]
        (radPow A 1 (leftProj (e i)) ⧸ radPow A 1 (radPow A 1 (leftProj (e i))))) := fun i j => by
    unfold next; split_ifs with h
    · constructor
      · intro hj; have hjeq := Option.some.inj hj; subst hjeq
        exact ⟨h, Classical.choose_spec (hex_next i h)⟩
      · rintro ⟨_, hj⟩
        congr 1
        obtain ⟨e1⟩ := Classical.choose_spec (hex_next i h)
        obtain ⟨e2⟩ := hj
        exact top_noniso _ j ⟨e1.trans e2.symm⟩
    · constructor
      · intro hh; cases hh
      · rintro ⟨h2, _⟩; exact absurd h2 h
  have kupisch : ∀ i j, next i = some j → c i ≤ c j + 1 := fun i j hij => by
    obtain ⟨hc2, ⟨ej⟩⟩ := (next_some i j).mp hij
    haveI := (leftProj_finite_and_proj (prim i).1).1
    haveI := (leftProj_finite_and_proj (prim j).1).1
    haveI := (leftProj_finite_and_proj (prim j).1).2
    obtain ⟨f, hf_ran, _⟩ := lift_to_radPow_of_top_equiv (K := K) (uniserial_P j) (uniserial_P i)
      (s := 1) (show 1 < uLen K A (leftProj (e i)) by change 1 < c i; omega) ej
    let g : leftProj (e j) →ₗ[A] radPow A 1 (leftProj (e i)) :=
      { toFun := fun x => ⟨f x, by rw [← hf_ran]; exact ⟨x, rfl⟩⟩
        map_add' := fun x y => Subtype.ext (map_add f x y)
        map_smul' := fun r x => Subtype.ext (map_smul f r x) }
    have hg : Function.Surjective g := fun ⟨y, hy⟩ => by
      rw [← hf_ran] at hy; obtain ⟨x, rfl⟩ := hy; exact ⟨x, rfl⟩
    by_contra hgt; push Not at hgt
    have hbot : radPow A (c j) (radPow A 1 (leftProj (e i))) = ⊥ := by
      rw [← radPow_map_of_surj hg (c j), radPow_uLen (K := K), Submodule.map_bot]
    have hle := uLen_le_iff (K := K).mpr hbot
    rw [uLen_radPow (K := K)] at hle
    change c i - 1 ≤ c j at hle
    exact absurd hle (by omega)
  have next_inj : ∀ i₁ i₂ j, next i₁ = some j → next i₂ = some j → i₁ = i₂ := by
    intro i₁ i₂ j h1 h2
    obtain ⟨hc1, ⟨e1⟩⟩ := (next_some i₁ j).mp h1
    obtain ⟨hc2, ⟨e2⟩⟩ := (next_some i₂ j).mp h2
    have mk_embed : ∀ (i : Fin m), 2 ≤ c i →
        ((leftProj (e j) ⧸ radPow A 1 (leftProj (e j))) ≃ₗ[A]
         (radPow A 1 (leftProj (e i)) ⧸ radPow A 1 (radPow A 1 (leftProj (e i))))) →
        ∃ f : (leftProj (e i) ⧸ radPow A 2 (leftProj (e i))) →ₗ[A] DualR K A (rightProj (e j)),
          Function.Injective f := fun i hci ei => by
      let U := leftProj (e i) ⧸ radPow A 2 (leftProj (e i))
      haveI : Module.Finite A (leftProj (e i)) := (leftProj_finite_and_proj (prim i).1).1
      haveI : Module.Finite A U := Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)
      have hUU : IsUniserial A U := isUniserial_of_surj (uniserial_P i) (Submodule.mkQ_surjective _)
      have hUlen : uLen K A U = 2 := uLen_quot_radPow hci
      haveI : Nontrivial U := (uLen_pos_iff (K := K)).mp (by rw [hUlen]; omega)
      have hSlen : uLen K A (radPow A (uLen K A U - 1) U) = 1 := by
        rw [uLen_radPow (K := K), hUlen]
      have hSbot : radPow A 1 (radPow A (uLen K A U - 1) U) = ⊥ :=
        uLen_le_iff.mp (by rw [hSlen])
      let eS1 : (radPow A 1 U ⧸ radPow A 1 (radPow A 1 U)) ≃ₗ[A]
          (radPow A 1 (leftProj (e i)) ⧸ radPow A 1 (radPow A 1 (leftProj (e i)))) :=
        radQuotEquivQuot (K := K) (uniserial_P i) (s := 1) (l := 2) (by omega) hci
      have hSbot1 : radPow A 1 (radPow A 1 U) = ⊥ :=
        uLen_le_iff.mp (by rw [uLen_radPow (K := K), hUlen])
      let eS2 : radPow A (uLen K A U - 1) U ≃ₗ[A] (radPow A 1 U ⧸ radPow A 1 (radPow A 1 U)) :=
        (LinearEquiv.ofEq _ _ (by rw [hUlen])).trans
          ((Submodule.quotEquivOfEqBot ⊥ rfl).symm.trans (Submodule.quotEquivOfEq _ _ hSbot1.symm))
      haveI : IsSimpleModule A (radPow A (uLen K A U - 1) U) := by
        have hS := isSimpleModule_radQuot (K := K) hUU (k := 1) (by rw [hUlen]; omega)
        exact IsSimpleModule.congr eS2
      have hsoc := (hom_leftProj_simple_equiv (K := K) (prim j)
        (radPow A (uLen K A U - 1) U)).mp ⟨(ei.trans eS1.symm).trans eS2.symm⟩
      exact embed_uniserial_in_dualRightProj (K := K) (prim j) hUU hsoc
    obtain ⟨f1, hf1⟩ := mk_embed i₁ hc1 e1
    obtain ⟨f2, hf2⟩ := mk_embed i₂ hc2 e2
    let U₁ := leftProj (e i₁) ⧸ radPow A 2 (leftProj (e i₁))
    let U₂ := leftProj (e i₂) ⧸ radPow A 2 (leftProj (e i₂))
    have hlen1 : uLen K A (LinearMap.range f1) = 2 := by
      rw [← uLen_equiv (LinearEquiv.ofInjective f1 hf1), uLen_quot_radPow hc1]
    have hlen2 : uLen K A (LinearMap.range f2) = 2 := by
      rw [← uLen_equiv (LinearEquiv.ofInjective f2 hf2), uLen_quot_radPow hc2]
    haveI : Module.Finite A (DualR K A (rightProj (e j))) := (dualRightProj_props (K := K) (prim j)).1
    have hran_eq : LinearMap.range f1 = LinearMap.range f2 := by
      have h1 := eq_radPow_uLen_sub (K := K) (uniserial_I j) (LinearMap.range f1)
      have h2 := eq_radPow_uLen_sub (K := K) (uniserial_I j) (LinearMap.range f2)
      rw [h1, h2, hlen1, hlen2]
    let isoU : U₁ ≃ₗ[A] U₂ :=
      ((LinearEquiv.ofInjective f1 hf1).trans (LinearEquiv.ofEq _ _ hran_eq)).trans
        (LinearEquiv.ofInjective f2 hf2).symm
    haveI : Module.Finite A (leftProj (e i₁)) := (leftProj_finite_and_proj (prim i₁).1).1
    haveI : Module.Finite A (leftProj (e i₂)) := (leftProj_finite_and_proj (prim i₂).1).1
    haveI : Module.Finite A U₁ := Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)
    haveI : Module.Finite A U₂ := Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)
    haveI : Nontrivial (leftProj (e i₁)) := (isIndecomposable_leftProj (prim i₁)).1
    haveI : Nontrivial (leftProj (e i₂)) := (isIndecomposable_leftProj (prim i₂)).1
    haveI : Nontrivial U₁ := (uLen_pos_iff (K := K)).mp (by rw [uLen_quot_radPow hc1]; omega)
    haveI : Nontrivial U₂ := (uLen_pos_iff (K := K)).mp (by rw [uLen_quot_radPow hc2]; omega)
    let t1 := topEquivOfSurj (K := K) (N := U₁) (uniserial_P i₁)
      (isUniserial_of_surj (uniserial_P i₁) (Submodule.mkQ_surjective _))
      (f := (radPow A 2 (leftProj (e i₁))).mkQ) (Submodule.mkQ_surjective _)
    let t2 := topEquivOfSurj (K := K) (N := U₂) (uniserial_P i₂)
      (isUniserial_of_surj (uniserial_P i₂) (Submodule.mkQ_surjective _))
      (f := (radPow A 2 (leftProj (e i₂))).mkQ) (Submodule.mkQ_surjective _)
    exact top_noniso i₁ i₂ ⟨(t1.trans (topEquivOfEquiv isoU)).trans t2.symm⟩
  exact ⟨⟨m, e, prim, noniso, cover, uniserial_P, uniserial_I, c, fun _ => rfl, hc_pos,
    next, next_none, next_some, kupisch, next_inj⟩⟩

end MO338347

-- ===== MO338347/HomFilt.lean =====
/-!
# Hom filtration, lifting endomorphisms, and bilinear pairing criterion

For a `NakSkel K A`:
- `homFilt S i a j b s` is the `K`-subspace of `S.QMod i a →ₗ[A] S.QMod j b` whose image lies
  in `radPow A s (S.QMod j b)`.
- For `s < b`, the quotient `F_s / F_{s+1}` is `K`-linearly isomorphic to `End_A(S.Top i)` when
  `b - s ≤ a ∧ S.nextIter s j = some i`, and trivial otherwise.
- This yields:
  1. `finrank_hom_qmod`: exact `K`-dimension counting formula for `Hom_A(QMod i a, QMod j b)`.
  2. `exists_hom_exact_range`: explicit map `QMod i a →ₗ[A] QMod j b` with image `radPow A s`.
  3. `exists_lift_end_QMod`: in a cycle, every endomorphism of `rad^s V ⧸ rad^{s+1} V` lifts to `V`.
  4. `surj_comp_left` and `pair_injective`: injectivity of `(f ↦ (g ↦ μ (g ∘ₗ f)))` over any field.
  5. `projective_hom_to_M` and `injective_dual_hom_from_M`: retract proofs for `Hom(Q, M)` and
     `DualR K B (Hom(M, R))` as left `B`-modules (`B = Module.End A M`).
-/

namespace MO338347

open CategoryTheory CategoryTheory.Limits OMA.S_mo_338347

/-! ### `K`-module helpers on `S.QMod` and `Module.End A M` -/

namespace NakSkel

section HomFilt

variable {K A : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
variable (S : NakSkel K A)

lemma qmod_algebraMap_smul (i : Fin S.m) (a : ℕ) (c : K) (x : S.QMod i a) :
    c • x = algebraMap K A c • x := by
  exact (algebraMap_smul A c x).symm

lemma qmod_smul_comm (i : Fin S.m) (a : ℕ) (r : A) (c : K) (x : S.QMod i a) :
    r • (c • x) = c • (r • x) := by
  rw [← algebraMap_smul A c x, ← algebraMap_smul A c (r • x), smul_smul, smul_smul,
    Algebra.commutes]

/-- `K`-module structure on `U →ₗ[A] V` when `V = S.QMod j b` (avoids `SMulCommClass` search). -/
def homKMod (U : Type) [AddCommGroup U] [Module A U] (j : Fin S.m) (b : ℕ) :
    Module K (U →ₗ[A] S.QMod j b) where
  smul c f :=
    { toFun := fun u => c • f u
      map_add' := fun u v => by rw [map_add, smul_add]
      map_smul' := fun r u => by rw [map_smul, RingHom.id_apply, qmod_smul_comm] }
  one_smul f := LinearMap.ext fun u => one_smul K (f u)
  mul_smul c₁ c₂ f := LinearMap.ext fun u => mul_smul c₁ c₂ (f u)
  smul_zero c := LinearMap.ext fun u => smul_zero c
  smul_add c f g := LinearMap.ext fun u => smul_add c (f u) (g u)
  add_smul c₁ c₂ f := LinearMap.ext fun u => add_smul c₁ c₂ (f u)
  zero_smul f := LinearMap.ext fun u => zero_smul K (f u)

lemma finite_k_qmod (i : Fin S.m) (a : ℕ) : Module.Finite K (S.QMod i a) := by
  classical
  haveI : Module.Finite K (leftProj (S.e i)) :=
    Module.Finite.of_injective ((leftProj (S.e i)).subtype.restrictScalars K) Subtype.val_injective
  let mkqK : leftProj (S.e i) →ₗ[K] S.QMod i a :=
    { toFun := (radPow A a (S.P i)).mkQ
      map_add' := (radPow A a (S.P i)).mkQ.map_add'
      map_smul' := fun c x => by
        rw [← algebraMap_smul A c x, RingHom.id_apply, ← algebraMap_smul A c _]
        exact (radPow A a (S.P i)).mkQ.map_smul (algebraMap K A c) x }
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K) (M := leftProj (S.e i))
  refine Module.Finite.of_fg_top ⟨s.image mkqK, eq_top_iff.mpr fun y _ => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
  have hx : x ∈ Submodule.span K (s : Set (leftProj (S.e i))) := hs ▸ trivial
  change mkqK x ∈ _
  exact Submodule.span_induction
    (fun v hv => Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv)))
    (by rw [map_zero]; exact zero_mem _)
    (fun u v _ _ hu hv => by rw [map_add]; exact add_mem hu hv)
    (fun c u _ hu => by rw [map_smul]; exact Submodule.smul_mem _ c hu) hx

lemma finite_k_hom_qmod (i : Fin S.m) (a : ℕ) (j : Fin S.m) (b : ℕ) :
    letI := homKMod S (S.QMod i a) j b
    Module.Finite K (S.QMod i a →ₗ[A] S.QMod j b) := by
  letI := homKMod S (S.QMod i a) j b
  haveI : Module.Finite K (S.QMod i a) := finite_k_qmod S i a
  haveI : Module.Finite K (S.QMod j b) := finite_k_qmod S j b
  let emb : (S.QMod i a →ₗ[A] S.QMod j b) →ₗ[K] (S.QMod i a →ₗ[K] S.QMod j b) :=
    { toFun := fun f =>
        { toFun := f
          map_add' := f.map_add'
          map_smul' := fun c x => by
            rw [← algebraMap_smul A c x, RingHom.id_apply, ← algebraMap_smul A c _]
            exact f.map_smul (algebraMap K A c) x }
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective emb (fun _ _ h => LinearMap.ext fun x => LinearMap.congr_fun h x)

/-- Offset filtration on `Hom_A(QMod i a, QMod j b)`. -/
def homFilt (i : Fin S.m) (a : ℕ) (j : Fin S.m) (b s : ℕ) :
    @Submodule K (S.QMod i a →ₗ[A] S.QMod j b) _ _ (homKMod S (S.QMod i a) j b) :=
  letI := homKMod S (S.QMod i a) j b
  { carrier := {f | LinearMap.range f ≤ radPow A s (S.QMod j b)}
    zero_mem' := fun _ ⟨_, h⟩ => by rw [← h]; exact zero_mem _
    add_mem' := fun hf hg _ ⟨x, h⟩ => by
      rw [← h]; exact add_mem (hf ⟨x, rfl⟩) (hg ⟨x, rfl⟩)
    smul_mem' := fun c f hf _ ⟨x, h⟩ => by
      rw [← h]
      change c • f x ∈ radPow A s (S.QMod j b)
      rw [← algebraMap_smul A c (f x)]
      exact Submodule.smul_mem _ (algebraMap K A c) (hf ⟨x, rfl⟩) }

lemma homFilt_zero (i : Fin S.m) (a : ℕ) (j : Fin S.m) (b : ℕ) :
    homFilt S i a j b 0 = ⊤ := by
  ext f; constructor
  · intro _; trivial
  · intro _ _ _; rw [radPow_zero]; trivial

lemma homFilt_eq_bot (i : Fin S.m) (a : ℕ) (j : Fin S.m) (b : ℕ) {s : ℕ} (hs : b ≤ s) :
    homFilt S i a j b s = ⊥ := by
  ext f; constructor
  · intro hf
    exact LinearMap.ext fun x => by
      have hm : f x ∈ radPow A s (S.QMod j b) := hf ⟨x, rfl⟩
      rw [radPow_quot_eq_bot hs] at hm
      exact hm
  · intro hf
    have h0 : f = 0 := hf
    subst h0; exact (homFilt S i a j b s).zero_mem

lemma homFilt_antitone (i : Fin S.m) (a : ℕ) (j : Fin S.m) (b : ℕ) {s t : ℕ} (hst : s ≤ t) :
    homFilt S i a j b t ≤ homFilt S i a j b s :=
  fun _ hf => le_trans hf (radPow_antitone hst)

/-- For `U = QMod i a` (`1 ≤ a ≤ c i`), canonical iso `S.Top i ≃ₗ[A] U ⧸ radPow A 1 U`. -/
noncomputable def qmodTopEquiv {i : Fin S.m} {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ S.c i) :
    S.Top i ≃ₗ[A] (S.QMod i a ⧸ radPow A 1 (S.QMod i a)) := by
  haveI : Nontrivial (S.P i) := (uLen_pos_iff (K := K)).mp (by rw [← S.hc_def i]; have := S.hc_pos i; omega)
  haveI : Nontrivial (S.QMod i a) := (uLen_pos_iff (K := K)).mp (by rw [S.uLen_QMod ha2]; omega)
  exact topEquivOfSurj (K := K) (S.uniserial_P i) (S.uniserial_QMod i a) (Submodule.mkQ_surjective _)

/-- For `V = QMod j b` (`s < b ≤ c j`) with `nextIter s j = some i`,
    canonical iso `S.Top i ≃ₗ[A] rad^s V ⧸ rad^{s+1} V`. -/
noncomputable def qmodRadQuotEquiv {i j : Fin S.m} {b s : ℕ}
    (hs : s < b) (hb : b ≤ S.c j) (hnext : S.nextIter s j = some i) :
    S.Top i ≃ₗ[A] (radPow A s (S.QMod j b) ⧸ radPow A 1 (radPow A s (S.QMod j b))) := by
  have h1 := S.comp_factor j s (by omega)
  have hi_eq : Classical.choose h1 = i :=
    Option.some.inj ((Classical.choose_spec h1).1.symm.trans hnext)
  let e1 : S.Top i ≃ₗ[A] (radPow A s (S.P j) ⧸ radPow A 1 (radPow A s (S.P j))) :=
    Classical.choice (hi_eq ▸ (Classical.choose_spec h1).2)
  exact e1.trans (radQuotEquivQuot (K := K) (S.uniserial_P j) hs (by rw [← S.hc_def j]; exact hb)).symm

/-- Any nonzero `f : QMod i a →ₗ[A] QMod j b` with `range f ≤ rad^s V` and `¬ range f ≤ rad^{s+1} V`
    has exact range `rad^s V`. -/
lemma range_eq_radPow_of_mem_diff {i j : Fin S.m} {a b s : ℕ}
    (hb : b ≤ S.c j) (hs : s < b) {f : S.QMod i a →ₗ[A] S.QMod j b}
    (h1 : LinearMap.range f ≤ radPow A s (S.QMod j b))
    (h2 : ¬ LinearMap.range f ≤ radPow A (s + 1) (S.QMod j b)) :
    LinearMap.range f = radPow A s (S.QMod j b) := by
  have hlenV : uLen K A (S.QMod j b) = b := S.uLen_QMod hb
  have hreq := eq_radPow_uLen_sub (K := K) (S.uniserial_QMod j b) (LinearMap.range f)
  set t := b - uLen K A (LinearMap.range f)
  have hreq' : LinearMap.range f = radPow A t (S.QMod j b) := by rwa [hlenV] at hreq
  have ht_le_b : t ≤ b := Nat.sub_le _ _
  have hs_le_t : s ≤ t :=
    (radPow_le_iff (K := K) (M := S.QMod j b) (by rw [hlenV]; exact le_of_lt hs)
      (by rw [hlenV]; exact ht_le_b)).mp (hreq' ▸ h1)
  have hnot : ¬ (s + 1 ≤ t) := fun h => h2 (hreq' ▸ radPow_antitone h)
  have hteq : t = s := by omega
  rwa [hteq] at hreq'

/-- Every map `f : QMod i a →ₗ[A] QMod j b` with `range f ≤ rad^s V` maps `rad^1` into `rad^{s+1}`. -/
lemma map_rad_one_le_rad_succ {i j : Fin S.m} {a b s : ℕ}
    {f : S.QMod i a →ₗ[A] S.QMod j b} (hf : LinearMap.range f ≤ radPow A s (S.QMod j b))
    {x : S.QMod i a} (hx : x ∈ radPow A 1 (S.QMod i a)) :
    f x ∈ radPow A (s + 1) (S.QMod j b) := by
  have h1 : f x ∈ (radPow A 1 (S.QMod i a)).map f := ⟨x, hx, rfl⟩
  rw [radPow_map_eq] at h1
  have h2 : (Ring.jacobson A) ^ 1 • LinearMap.range f ≤ (Ring.jacobson A) ^ 1 • radPow A s (S.QMod j b) :=
    Submodule.smul_mono le_rfl hf
  have h3 := h2 h1
  have h3' : f x ∈ radPow A (1 + s) (S.QMod j b) := by
    rw [← radPow_smul_radPow (A := A) 1 s]
    exact h3
  rwa [Nat.add_comm] at h3'

/-- Necessary condition for `homFilt s ≠ homFilt (s + 1)`. -/
lemma cond_of_exact_range {i j : Fin S.m} {a b s : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ S.c i) (hb : b ≤ S.c j) (hs : s < b)
    {f : S.QMod i a →ₗ[A] S.QMod j b} (hf : LinearMap.range f = radPow A s (S.QMod j b)) :
    b - s ≤ a ∧ S.nextIter s j = some i := by
  have hlenU : uLen K A (S.QMod i a) = a := S.uLen_QMod ha2
  have hlenV : uLen K A (S.QMod j b) = b := S.uLen_QMod hb
  haveI : Module.Finite A (LinearMap.range f) := Module.Finite.of_surjective _ f.surjective_rangeRestrict
  have hlenR : uLen K A (LinearMap.range f) = b - s := by
    have heq := uLen_equiv (K := K) (A := A) (LinearEquiv.ofEq (LinearMap.range f) (radPow A s (S.QMod j b)) hf)
    rw [heq, uLen_radPow (K := K), hlenV]
  have hlen_le : b - s ≤ a := by
    by_contra hgt; push Not at hgt
    have hbot : radPow A a (LinearMap.range f) = ⊥ := by
      rw [← radPow_map_of_surj f.surjective_rangeRestrict a]
      have h0 : radPow A a (S.QMod i a) = ⊥ := radPow_quot_eq_bot le_rfl
      rw [h0, Submodule.map_bot]
    have hle := uLen_le_iff (K := K).mpr hbot
    rw [hlenR] at hle; omega
  obtain ⟨k, hk, ⟨ek⟩⟩ := S.comp_factor j s (by omega)
  haveI : Nontrivial (S.QMod i a) := (uLen_pos_iff (K := K)).mp (by rw [hlenU]; omega)
  haveI : Nontrivial (LinearMap.range f) := (uLen_pos_iff (K := K)).mp (by rw [hlenR]; omega)
  have eTopU := S.qmodTopEquiv ha1 ha2
  have eSurj := topEquivOfSurj (K := K) (S.uniserial_QMod i a)
    (isUniserial_submodule (S.uniserial_QMod j b) _) f.surjective_rangeRestrict
  have eEq := topEquivOfEquiv (LinearEquiv.ofEq _ _ hf)
  have eQ := radQuotEquivQuot (K := K) (S.uniserial_P j) hs (by rw [← S.hc_def j]; exact hb)
  have hik : i = k := S.top_equiv_iff.mp ⟨(((eTopU.trans eSurj).trans eEq).trans eQ).trans ek.symm⟩
  exact ⟨hlen_le, hik ▸ hk⟩

/-- Existence of a map `QMod i a →ₗ[A] QMod j b` with exact range `radPow A s`. -/
lemma exists_hom_exact_range {i j : Fin S.m} {a b s : ℕ}
    (ha2 : a ≤ S.c i) (hb : b ≤ S.c j) (hs : s < b)
    (hlen : b - s ≤ a) (hnext : S.nextIter s j = some i) :
    ∃ f : S.QMod i a →ₗ[A] S.QMod j b, LinearMap.range f = radPow A s (S.QMod j b) := by
  have eQ := S.qmodRadQuotEquiv hs hb hnext
  obtain ⟨g, hg_ran, _⟩ := lift_to_radPow_of_top_equiv (K := K) (S.uniserial_P i)
    (S.uniserial_QMod j b) (s := s) (by rw [S.uLen_QMod hb]; exact hs) eQ
  have hker : radPow A a (S.P i) ≤ LinearMap.ker g := by
    intro x hx
    have h1 : g x ∈ (radPow A a (S.P i)).map g := ⟨x, hx, rfl⟩
    rw [radPow_map_eq, hg_ran] at h1
    have h2 : g x ∈ radPow A (s + a) (S.QMod j b) := by
      have := radPow_smul_radPow (A := A) a s (M := S.QMod j b)
      rw [Nat.add_comm] at this; exact this ▸ h1
    have hbot : radPow A (s + a) (S.QMod j b) = ⊥ :=
      le_bot_iff.mp (by rw [← radPow_quot_eq_bot (M := S.P j) (l := b) (k := b) le_rfl]
                        exact radPow_antitone (by omega))
    rw [hbot] at h2; exact h2
  let f : S.QMod i a →ₗ[A] S.QMod j b := Submodule.liftQ (radPow A a (S.P i)) g hker
  refine ⟨f, ?_⟩
  ext y; constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    exact hg_ran ▸ ⟨x, rfl⟩
  · intro hy
    rw [← hg_ran] at hy; obtain ⟨x, rfl⟩ := hy
    exact ⟨(radPow A a (S.P i)).mkQ x, rfl⟩

/-- Induced `A`-linear map on tops `S.Top i →ₗ[A] S.Top i` from `f ∈ homFilt s`. -/
noncomputable def homFiltTopMap {i j : Fin S.m} {a b s : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ S.c i) (hb : b ≤ S.c j) (hs : s < b)
    (hnext : S.nextIter s j = some i)
    (f : S.QMod i a →ₗ[A] S.QMod j b) (hf : LinearMap.range f ≤ radPow A s (S.QMod j b)) :
    S.Top i →ₗ[A] S.Top i :=
  let eTop := S.qmodTopEquiv ha1 ha2
  let eRad := S.qmodRadQuotEquiv hs hb hnext
  let fR : S.QMod i a →ₗ[A] radPow A s (S.QMod j b) :=
    { toFun := fun x => ⟨f x, hf ⟨x, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add f x y)
      map_smul' := fun r x => Subtype.ext (map_smul f r x) }
  let g : S.QMod i a →ₗ[A] (radPow A s (S.QMod j b) ⧸ radPow A 1 (radPow A s (S.QMod j b))) :=
    (radPow A 1 (radPow A s (S.QMod j b))).mkQ.comp fR
  have hker : radPow A 1 (S.QMod i a) ≤ LinearMap.ker g := fun x hx => by
    have h2 : f x ∈ radPow A (s + 1) (S.QMod j b) := map_rad_one_le_rad_succ S hf hx
    rw [← radPow_subtype_eq s 1] at h2
    obtain ⟨y, hy, hyx⟩ := h2
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((Subtype.ext (show y.1 = f x from hyx) : y = fR x) ▸ hy)
  eRad.symm.toLinearMap.comp ((Submodule.liftQ (radPow A 1 (S.QMod i a)) g hker).comp eTop.toLinearMap)

lemma homFiltTopMap_apply {i j : Fin S.m} {a b s : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ S.c i) (hb : b ≤ S.c j) (hs : s < b)
    (hnext : S.nextIter s j = some i)
    (f : S.QMod i a →ₗ[A] S.QMod j b) (hf : LinearMap.range f ≤ radPow A s (S.QMod j b))
    (x : S.P i) :
    (S.qmodRadQuotEquiv hs hb hnext)
      (S.homFiltTopMap ha1 ha2 hb hs hnext f hf ((radPow A 1 (S.P i)).mkQ x)) =
    (radPow A 1 (radPow A s (S.QMod j b))).mkQ
      ⟨f ((radPow A a (S.P i)).mkQ x), hf (LinearMap.mem_range_self f _)⟩ := by
  have heTop : (S.qmodTopEquiv ha1 ha2) ((radPow A 1 (S.P i)).mkQ x) =
      (radPow A 1 (S.QMod i a)).mkQ ((radPow A a (S.P i)).mkQ x) := rfl
  simp only [homFiltTopMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, heTop, Submodule.liftQ_apply]
  exact congrArg (radPow A 1 (radPow A s (S.QMod j b))).mkQ (Subtype.ext rfl)

lemma homFiltTopMap_eq_zero_iff {i j : Fin S.m} {a b s : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ S.c i) (hb : b ≤ S.c j) (hs : s < b)
    (hnext : S.nextIter s j = some i)
    (f : S.QMod i a →ₗ[A] S.QMod j b) (hf : LinearMap.range f ≤ radPow A s (S.QMod j b)) :
    S.homFiltTopMap ha1 ha2 hb hs hnext f hf = 0 ↔
      LinearMap.range f ≤ radPow A (s + 1) (S.QMod j b) := by
  constructor
  · intro hz _ ⟨q, hq⟩
    rw [← hq]
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    have h1 := S.homFiltTopMap_apply ha1 ha2 hb hs hnext f hf x
    rw [hz, show (0 : S.Top i →ₗ[A] S.Top i) ((radPow A 1 (S.P i)).mkQ x) = 0 from rfl, map_zero] at h1
    have hmem : (⟨f ((radPow A a (S.P i)).mkQ x), hf (LinearMap.mem_range_self f _)⟩ : radPow A s (S.QMod j b)) ∈
        radPow A 1 (radPow A s (S.QMod j b)) := (Submodule.Quotient.mk_eq_zero _).mp h1.symm
    have h2 : f ((radPow A a (S.P i)).mkQ x) ∈
        (radPow A 1 (radPow A s (S.QMod j b))).map (radPow A s (S.QMod j b)).subtype :=
      ⟨_, hmem, rfl⟩
    rwa [radPow_subtype_eq] at h2
  · intro hle
    refine LinearMap.ext fun q => ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    apply (S.qmodRadQuotEquiv hs hb hnext).injective
    rw [S.homFiltTopMap_apply, show (0 : S.Top i →ₗ[A] S.Top i) _ = 0 from rfl, map_zero]
    have h2 : f ((radPow A a (S.P i)).mkQ x) ∈ radPow A (s + 1) (S.QMod j b) := hle (LinearMap.mem_range_self f _)
    rw [← radPow_subtype_eq s 1] at h2
    obtain ⟨y, hy, hyx⟩ := h2
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((Subtype.ext (show y.1 = f _ from hyx) : y = ⟨f _, hf (LinearMap.mem_range_self f _)⟩) ▸ hy)

/-- Step dimension: `finrank_K (F_s) = finrank_K (F_{s+1}) + finrank_K (End_A(Top i))`
    when `b - s ≤ a ∧ nextIter s j = some i`, else `F_s = F_{s+1}`. -/
lemma finrank_homFilt_step {i j : Fin S.m} {a b s : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ S.c i) (hb : b ≤ S.c j) (hs : s < b) :
    letI := homKMod S (S.QMod i a) j b
    Module.finrank K (homFilt S i a j b s) =
      Module.finrank K (homFilt S i a j b (s + 1)) +
        (if b - s ≤ a ∧ S.nextIter s j = some i then
          Module.finrank K (S.Top i →ₗ[A] S.Top i)
        else 0) := by
  letI := homKMod S (S.QMod i a) j b
  haveI : Module.Finite K (S.QMod i a →ₗ[A] S.QMod j b) := finite_k_hom_qmod S i a j b
  split_ifs with hcond
  · obtain ⟨hlen, hnext⟩ := hcond
    let φ : homFilt S i a j b s →ₗ[K] (S.Top i →ₗ[A] S.Top i) :=
      { toFun := fun f => S.homFiltTopMap ha1 ha2 hb hs hnext f.1 f.2
        map_add' := fun f g => LinearMap.ext fun q => by
          obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
          apply (S.qmodRadQuotEquiv hs hb hnext).injective
          have h1 := S.homFiltTopMap_apply ha1 ha2 hb hs hnext (f.1 + g.1) ((homFilt S i a j b s).add_mem f.2 g.2) x
          have h2 := S.homFiltTopMap_apply ha1 ha2 hb hs hnext f.1 f.2 x
          have h3 := S.homFiltTopMap_apply ha1 ha2 hb hs hnext g.1 g.2 x
          rw [LinearMap.add_apply, map_add, h2, h3, ← map_add]
          exact h1
        map_smul' := fun c f => LinearMap.ext fun q => by
          obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
          apply (S.qmodRadQuotEquiv hs hb hnext).injective
          have h1 := S.homFiltTopMap_apply ha1 ha2 hb hs hnext (c • f.1) ((homFilt S i a j b s).smul_mem c f.2) x
          have h2 := S.homFiltTopMap_apply ha1 ha2 hb hs hnext f.1 f.2 x
          change (S.qmodRadQuotEquiv hs hb hnext)
            (S.homFiltTopMap ha1 ha2 hb hs hnext (c • f.1) _ ((radPow A 1 (S.P i)).mkQ x)) =
            (S.qmodRadQuotEquiv hs hb hnext)
            (c • S.homFiltTopMap ha1 ha2 hb hs hnext f.1 f.2 ((radPow A 1 (S.P i)).mkQ x))
          rw [h1, ← algebraMap_smul A c (S.homFiltTopMap ha1 ha2 hb hs hnext f.1 f.2 _),
            map_smul, h2, ← map_smul]
          congr 1; exact Subtype.ext (algebraMap_smul A c _).symm }
    have hsurj : Function.Surjective φ := fun v => by
      let eRad := S.qmodRadQuotEquiv hs hb hnext
      let target : S.P i →ₗ[A] (radPow A s (S.QMod j b) ⧸ radPow A 1 (radPow A s (S.QMod j b))) :=
        eRad.toLinearMap.comp (v.comp (radPow A 1 (S.P i)).mkQ)
      obtain ⟨g0, hg0⟩ := Module.projective_lifting_property
        (radPow A 1 (radPow A s (S.QMod j b))).mkQ target (Submodule.mkQ_surjective _)
      let g : S.P i →ₗ[A] S.QMod j b := (radPow A s (S.QMod j b)).subtype.comp g0
      have hg_ran : LinearMap.range g ≤ radPow A s (S.QMod j b) := fun _ ⟨x, hx⟩ =>
        hx ▸ (g0 x).2
      have hker : radPow A a (S.P i) ≤ LinearMap.ker g := fun x hx => by
        have h1 : g x ∈ (radPow A a (S.P i)).map g := ⟨x, hx, rfl⟩
        rw [radPow_map_eq] at h1
        have h2 : (Ring.jacobson A) ^ a • LinearMap.range g ≤
            (Ring.jacobson A) ^ a • radPow A s (S.QMod j b) :=
          Submodule.smul_mono le_rfl hg_ran
        have h3 := h2 h1
        have h3' : g x ∈ radPow A (a + s) (S.QMod j b) := by
          rw [← radPow_smul_radPow (A := A) a s]
          exact h3
        rw [Nat.add_comm] at h3'
        have hbot : radPow A (s + a) (S.QMod j b) = ⊥ :=
          le_bot_iff.mp (by rw [← radPow_quot_eq_bot (M := S.P j) (l := b) (k := b) le_rfl]
                            exact radPow_antitone (by omega))
        rw [hbot] at h3'; exact h3'
      let f : S.QMod i a →ₗ[A] S.QMod j b := Submodule.liftQ (radPow A a (S.P i)) g hker
      have hf_mem : LinearMap.range f ≤ radPow A s (S.QMod j b) := fun _ ⟨q, hq⟩ => by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        rw [← hq]; exact hg_ran ⟨x, rfl⟩
      refine ⟨⟨f, hf_mem⟩, LinearMap.ext fun q => ?_⟩
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      apply eRad.injective
      exact (S.homFiltTopMap_apply ha1 ha2 hb hs hnext f hf_mem x).trans (LinearMap.congr_fun hg0 x)
    have hker_eq : LinearMap.ker φ =
        (homFilt S i a j b (s + 1)).comap (homFilt S i a j b s).subtype := by
      ext ⟨f, hf⟩
      exact S.homFiltTopMap_eq_zero_iff ha1 ha2 hb hs hnext f hf
    obtain ⟨sec, hsec⟩ := φ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
    have hsec_apply : ∀ v, φ (sec v) = v := fun v => LinearMap.congr_fun hsec v
    letI : Module K (S.QMod i a →ₗ[A] S.QMod j b) := homKMod S (S.QMod i a) j b
    let W : Submodule K (S.QMod i a →ₗ[A] S.QMod j b) := homFilt S i a j b (s + 1)
    let embSec : (S.Top i →ₗ[A] S.Top i) →ₗ[K] (S.QMod i a →ₗ[A] S.QMod j b) :=
      (homFilt S i a j b s).subtype.comp sec
    let T : Submodule K (S.QMod i a →ₗ[A] S.QMod j b) := LinearMap.range embSec
    have hsup : W ⊔ T = homFilt S i a j b s := by
      refine le_antisymm (sup_le (homFilt_antitone S i a j b (Nat.le_succ s)) ?_) ?_
      · rintro _ ⟨v, rfl⟩; exact (sec v).2
      · intro f hf
        let fs : homFilt S i a j b s := ⟨f, hf⟩
        have h0 : φ (fs - sec (φ fs)) = 0 := by
          rw [show φ (fs - sec (φ fs)) = φ fs - φ (sec (φ fs)) from φ.map_sub fs (sec (φ fs)),
            hsec_apply, sub_self]
        have hm : fs - sec (φ fs) ∈ LinearMap.ker φ := h0
        rw [hker_eq] at hm
        have hW : f - (sec (φ fs)).1 ∈ W := hm
        have hT : (sec (φ fs)).1 ∈ T := ⟨φ fs, rfl⟩
        simpa [sub_add_cancel] using Submodule.add_mem_sup hW hT
    have hinf : W ⊓ T = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr ?_
      rintro g ⟨hgW, v, rfl⟩
      have hv0 : φ (sec v) = 0 := by
        have hm : sec v ∈ LinearMap.ker φ := by rw [hker_eq]; exact hgW
        exact hm
      rw [hsec_apply] at hv0
      change (sec v).1 = 0
      rw [hv0]; exact congrArg Subtype.val (map_zero sec)
    have hT_dim : Module.finrank K T = Module.finrank K (S.Top i →ₗ[A] S.Top i) := by
      have hinj : Function.Injective embSec := fun v₁ v₂ hv => by
        have h1 : sec v₁ = sec v₂ := Subtype.ext hv
        rw [← hsec_apply v₁, ← hsec_apply v₂, h1]
      exact (LinearEquiv.ofInjective embSec hinj).symm.finrank_eq
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq W T
    rw [hsup, hinf, finrank_bot, add_zero, hT_dim] at hmod
    exact hmod
  · have heq : homFilt S i a j b s = homFilt S i a j b (s + 1) :=
      le_antisymm (fun f hf => by
        by_contra hnot
        have hnot' : ¬ LinearMap.range f ≤ radPow A (s + 1) (S.QMod j b) := hnot
        have hran := S.range_eq_radPow_of_mem_diff hb hs hf hnot'
        exact hcond (S.cond_of_exact_range ha1 ha2 hb hs hran))
        (homFilt_antitone S i a j b (Nat.le_succ s))
    rw [heq, add_zero]

/-- Exact `K`-dimension counting formula for `Hom_A(QMod i a, QMod j b)`. -/
lemma finrank_hom_qmod {i j : Fin S.m} {a b : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ S.c i) (hb : b ≤ S.c j) :
    letI := homKMod S (S.QMod i a) j b
    Module.finrank K (S.QMod i a →ₗ[A] S.QMod j b) =
      ((Finset.range b).filter (fun s => b - s ≤ a ∧ S.nextIter s j = some i)).card *
        Module.finrank K (S.Top i →ₗ[A] S.Top i) := by
  letI := homKMod S (S.QMod i a) j b
  have hsum : ∀ k ≤ b,
      Module.finrank K (homFilt S i a j b 0) =
        Module.finrank K (homFilt S i a j b k) +
          ((Finset.range k).filter (fun s => b - s ≤ a ∧ S.nextIter s j = some i)).card *
            Module.finrank K (S.Top i →ₗ[A] S.Top i) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := S.finrank_homFilt_step ha1 ha2 hb (by omega : k < b)
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with hc
      · rw [Finset.card_insert_of_notMem (by simp), add_mul, one_mul]
        rw [if_pos hc] at h2; omega
      · rw [if_neg hc, add_zero] at h2; omega
  have htot := hsum b le_rfl
  rw [homFilt_zero, finrank_top, homFilt_eq_bot S i a j b le_rfl, finrank_bot, zero_add] at htot
  exact htot

/-- Lifting an endomorphism of `rad^s V ⧸ rad^{s+1} V` to an endomorphism of `V = QMod j b`. -/
lemma exists_lift_end_QMod {j : Fin S.m} {n b s : ℕ}
    (hc : S.InCycle j n) (hb : b ≤ S.c j) (hs : s < b)
    (u : (radPow A s (S.QMod j b) ⧸ radPow A 1 (radPow A s (S.QMod j b))) →ₗ[A]
         (radPow A s (S.QMod j b) ⧸ radPow A 1 (radPow A s (S.QMod j b)))) :
    ∃ α : S.QMod j b →ₗ[A] S.QMod j b,
      ∀ x : radPow A s (S.QMod j b),
        (radPow A 1 (radPow A s (S.QMod j b))).mkQ ⟨α x.1, radPow_map_le α s ⟨x.1, x.2, rfl⟩⟩ =
        u ((radPow A 1 (radPow A s (S.QMod j b))).mkQ x) := by
  obtain ⟨k, hk, ⟨ek⟩⟩ := S.comp_factor j s (by omega)
  let eQ := radQuotEquivQuot (K := K) (S.uniserial_P j) hs (by rw [← S.hc_def j]; exact hb)
  let uP := eQ.toLinearMap.comp (u.comp eQ.symm.toLinearMap)
  obtain ⟨_, _, _, hsurj⟩ := S.end_P_surj_on_radQuot hc hk (by omega)
  obtain ⟨φ, hφ⟩ := hsurj ek uP
  let α : S.QMod j b →ₗ[A] S.QMod j b :=
    Submodule.mapQ (radPow A b (S.P j)) (radPow A b (S.P j)) φ
      (fun x hx => radPow_map_le φ b ⟨x, hx, rfl⟩)
  refine ⟨α, fun ⟨y, hy⟩ => ?_⟩
  have hmap : (radPow A s (S.P j)).map (radPow A b (S.P j)).mkQ = radPow A s (S.QMod j b) :=
    (radPow_quot_eq s b).symm
  rw [← hmap] at hy; obtain ⟨x, hx, rfl⟩ := hy
  have hcomm : eQ ((radPow A 1 (radPow A s (S.QMod j b))).mkQ
      ⟨(radPow A b (S.P j)).mkQ x, hmap ▸ ⟨x, hx, rfl⟩⟩) =
      (radPow A 1 (radPow A s (S.P j))).mkQ ⟨x, hx⟩ := by
    apply eQ.symm.injective
    rw [eQ.symm_apply_apply]; rfl
  have hcomm2 : ∀ (z : S.P j) (hz : z ∈ radPow A s (S.P j)),
      eQ ((radPow A 1 (radPow A s (S.QMod j b))).mkQ
        ⟨(radPow A b (S.P j)).mkQ z, hmap ▸ ⟨z, hz, rfl⟩⟩) =
      (radPow A 1 (radPow A s (S.P j))).mkQ ⟨z, hz⟩ := fun z hz => by
    apply eQ.symm.injective
    rw [eQ.symm_apply_apply]; rfl
  apply eQ.injective
  have hα : α ((radPow A b (S.P j)).mkQ x) = (radPow A b (S.P j)).mkQ (φ x) := rfl
  have hLHS : eQ ((radPow A 1 (radPow A s (S.QMod j b))).mkQ
      ⟨α ((radPow A b (S.P j)).mkQ x), radPow_map_le α s ⟨_, hmap ▸ ⟨x, hx, rfl⟩, rfl⟩⟩) =
      (radPow A 1 (radPow A s (S.P j))).mkQ ⟨φ x, radPow_map_le φ s ⟨x, hx, rfl⟩⟩ :=
    hcomm2 (φ x) (radPow_map_le φ s ⟨x, hx, rfl⟩)
  rw [hLHS, hφ ⟨x, hx⟩]
  change eQ (u (eQ.symm ((radPow A 1 (radPow A s (S.P j))).mkQ ⟨x, hx⟩))) =
    eQ (u ((radPow A 1 (radPow A s (S.QMod j b))).mkQ ⟨(radPow A b (S.P j)).mkQ x, _⟩))
  rw [← hcomm, eQ.symm_apply_apply]

/-- Key composition surjectivity lemma: for `f : U → V` with exact range `rad^{s₁} V`,
    `g₀ : V → W` with exact range `rad^{s₂} W`, `s₁ + s₂ < d`, `j` in a cycle, and
    `μ : (U →ₗ[A] W) →ₗ[K] K` nonzero on `F_{s₁+s₂}` and zero on `F_{s₁+s₂+1}`,
    there exists `α : V →ₗ[A] V` with `μ ((g₀ ∘ₗ α) ∘ₗ f) ≠ 0`. -/
lemma surj_comp_left {i j k : Fin S.m} {a b d s₁ s₂ n : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ S.c i) (hb : b ≤ S.c j) (hd : d ≤ S.c k)
    (hcj : S.InCycle j n) (hs1 : s₁ < b) (hs2 : s₂ < d) (hs : s₁ + s₂ < d)
    {f : S.QMod i a →ₗ[A] S.QMod j b} (hf : LinearMap.range f = radPow A s₁ (S.QMod j b))
    {g₀ : S.QMod j b →ₗ[A] S.QMod k d} (hg₀ : LinearMap.range g₀ = radPow A s₂ (S.QMod k d))
    {μ : @LinearMap K K _ _ (RingHom.id K) (S.QMod i a →ₗ[A] S.QMod k d) K
      _ _ (homKMod S (S.QMod i a) k d) _}
    (hμ_nz : ∃ h ∈ homFilt S i a k d (s₁ + s₂), μ h ≠ 0)
    (hμ_zero : ∀ h ∈ homFilt S i a k d (s₁ + s₂ + 1), μ h = 0) :
    ∃ α : S.QMod j b →ₗ[A] S.QMod j b, μ ((g₀.comp α).comp f) ≠ 0 := by
  letI := homKMod S (S.QMod i a) k d
  obtain ⟨h, hh_mem, hh_nz⟩ := hμ_nz
  have hh_not : ¬ LinearMap.range h ≤ radPow A (s₁ + s₂ + 1) (S.QMod k d) :=
    fun hle => hh_nz (hμ_zero h hle)
  have hh_ran : LinearMap.range h = radPow A (s₁ + s₂) (S.QMod k d) :=
    S.range_eq_radPow_of_mem_diff hd hs hh_mem hh_not
  have hgf_ran : LinearMap.range (g₀.comp f) = radPow A (s₁ + s₂) (S.QMod k d) := by
    rw [LinearMap.range_comp, hf, radPow_map_eq, hg₀, ← radPow_smul_radPow s₁ s₂]
  have hgf_mem : g₀.comp f ∈ homFilt S i a k d (s₁ + s₂) := le_of_eq hgf_ran
  -- Get `nextIter (s₁ + s₂) k = some i` and `Top i`
  obtain ⟨_, hnext⟩ := S.cond_of_exact_range ha1 ha2 hd hs hh_ran
  let eTop := S.qmodTopEquiv ha1 ha2
  let eRadW := S.qmodRadQuotEquiv hs hd hnext
  -- `g₀` restricts to a surjection `rad^{s₁} V ↠ rad^{s₁+s₂} W`, giving an iso on top quotients!
  have hg₀_map : (radPow A s₁ (S.QMod j b)).map g₀ = radPow A (s₁ + s₂) (S.QMod k d) := by
    rw [radPow_map_eq, hg₀, ← radPow_smul_radPow s₁ s₂]
  let gR : radPow A s₁ (S.QMod j b) →ₗ[A] radPow A (s₁ + s₂) (S.QMod k d) :=
    { toFun := fun x => ⟨g₀ x.1, hg₀_map ▸ ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add g₀ x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul g₀ r x.1) }
  have hgR_surj : Function.Surjective gR := fun ⟨y, hy⟩ => by
    rw [← hg₀_map] at hy; obtain ⟨x, hx, rfl⟩ := hy; exact ⟨⟨x, hx⟩, rfl⟩
  haveI : Module.Finite A (radPow A s₁ (S.QMod j b)) := by
    letI := kModL K A (radPow A s₁ (S.QMod j b))
    haveI := kModL_tower K A (radPow A s₁ (S.QMod j b))
    haveI : Module.Finite K (S.QMod j b) := finite_k_qmod S j b
    haveI : Module.Finite K (radPow A s₁ (S.QMod j b)) :=
      Module.Finite.of_injective
        ({ toFun := Subtype.val, map_add' := fun _ _ => rfl,
           map_smul' := fun c x => by
             change x.1 |> fun y => (algebraMap K A c • y) = c • y
             exact algebraMap_smul A c x.1 } :
          radPow A s₁ (S.QMod j b) →ₗ[K] S.QMod j b) Subtype.val_injective
    exact Module.Finite.of_restrictScalars_finite K A _
  haveI : Module.Finite A (radPow A (s₁ + s₂) (S.QMod k d)) := by
    letI := kModL K A (radPow A (s₁ + s₂) (S.QMod k d))
    haveI := kModL_tower K A (radPow A (s₁ + s₂) (S.QMod k d))
    haveI : Module.Finite K (S.QMod k d) := finite_k_qmod S k d
    haveI : Module.Finite K (radPow A (s₁ + s₂) (S.QMod k d)) :=
      Module.Finite.of_injective
        ({ toFun := Subtype.val, map_add' := fun _ _ => rfl,
           map_smul' := fun c x => by
             change x.1 |> fun y => (algebraMap K A c • y) = c • y
             exact algebraMap_smul A c x.1 } :
          radPow A (s₁ + s₂) (S.QMod k d) →ₗ[K] S.QMod k d) Subtype.val_injective
    exact Module.Finite.of_restrictScalars_finite K A _
  haveI : Nontrivial (radPow A s₁ (S.QMod j b)) := (uLen_pos_iff (K := K)).mp (by
    rw [uLen_radPow (K := K), S.uLen_QMod hb]; omega)
  haveI : Nontrivial (radPow A (s₁ + s₂) (S.QMod k d)) := (uLen_pos_iff (K := K)).mp (by
    rw [uLen_radPow (K := K), S.uLen_QMod hd]; omega)
  let eG := topEquivOfSurj (K := K) (isUniserial_submodule (S.uniserial_QMod j b) _)
    (isUniserial_submodule (S.uniserial_QMod k d) _) hgR_surj
  -- Both `h` and `g₀ ∘ f` give nonzero (hence bijective!) endomorphisms of `S.Top i`
  let vh := S.homFiltTopMap ha1 ha2 hd hs hnext h hh_mem
  let vgf := S.homFiltTopMap ha1 ha2 hd hs hnext (g₀.comp f) hgf_mem
  have hvh_ne : vh ≠ 0 := fun hz =>
    hh_not ((S.homFiltTopMap_eq_zero_iff ha1 ha2 hd hs hnext h hh_mem).mp hz)
  have hvgf_ne : vgf ≠ 0 := fun hz => by
    have hle := (S.homFiltTopMap_eq_zero_iff ha1 ha2 hd hs hnext (g₀.comp f) hgf_mem).mp hz
    rw [hgf_ran] at hle
    have := (radPow_le_iff (K := K) (M := S.QMod k d)
      (by rw [S.uLen_QMod hd]; omega) (by rw [S.uLen_QMod hd]; omega)).mp hle
    omega
  let eh := LinearEquiv.ofBijective vh (LinearMap.bijective_of_ne_zero hvh_ne)
  let egf := LinearEquiv.ofBijective vgf (LinearMap.bijective_of_ne_zero hvgf_ne)
  let uW := (eRadW.toLinearMap.comp (eh.toLinearMap.comp (egf.symm.toLinearMap.comp eRadW.symm.toLinearMap)))
  let uV := eG.symm.toLinearMap.comp (uW.comp eG.toLinearMap)
  obtain ⟨α, hα⟩ := S.exists_lift_end_QMod hcj hb hs1 uV
  refine ⟨α, ?_⟩
  have hdiff_mem : LinearMap.range ((g₀.comp α).comp f - h) ≤ radPow A (s₁ + s₂) (S.QMod k d) := by
    have h1 : (g₀.comp α).comp f ∈ homFilt S i a k d (s₁ + s₂) := fun _ ⟨u, hu⟩ => by
      rw [← hu]
      have hfu : f u ∈ radPow A s₁ (S.QMod j b) := hf ▸ ⟨u, rfl⟩
      have hαu : α (f u) ∈ radPow A s₁ (S.QMod j b) := radPow_map_le α s₁ ⟨f u, hfu, rfl⟩
      exact hg₀_map ▸ ⟨α (f u), hαu, rfl⟩
    exact (homFilt S i a k d (s₁ + s₂)).sub_mem h1 hh_mem
  have hdiff_zero : S.homFiltTopMap ha1 ha2 hd hs hnext ((g₀.comp α).comp f - h) hdiff_mem = 0 := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    apply eRadW.injective
    have h0 := S.homFiltTopMap_apply ha1 ha2 hd hs hnext ((g₀.comp α).comp f - h) hdiff_mem x
    rw [h0, show (0 : S.Top i →ₗ[A] S.Top i) _ = 0 from rfl, map_zero]
    have h1 := S.homFiltTopMap_apply ha1 ha2 hd hs hnext h hh_mem x
    have h2 := S.homFiltTopMap_apply ha1 ha2 hd hs hnext (g₀.comp f) hgf_mem x
    let fx : radPow A s₁ (S.QMod j b) := ⟨f ((radPow A a (S.P i)).mkQ x), hf ▸ ⟨_, rfl⟩⟩
    have hαx := hα fx
    have heG_apply : ∀ z : radPow A s₁ (S.QMod j b),
        eG ((radPow A 1 (radPow A s₁ (S.QMod j b))).mkQ z) =
        (radPow A 1 (radPow A (s₁ + s₂) (S.QMod k d))).mkQ (gR z) := fun _ => rfl
    have hact : (radPow A 1 (radPow A (s₁ + s₂) (S.QMod k d))).mkQ
        (gR ⟨α fx.1, radPow_map_le α s₁ ⟨fx.1, fx.2, rfl⟩⟩) =
        (radPow A 1 (radPow A (s₁ + s₂) (S.QMod k d))).mkQ ⟨h ((radPow A a (S.P i)).mkQ x), hh_mem ⟨_, rfl⟩⟩ := by
      rw [← heG_apply, hαx]
      have huV_app : uV ((radPow A 1 (radPow A s₁ (S.QMod j b))).mkQ fx) =
          eG.symm (uW (eG ((radPow A 1 (radPow A s₁ (S.QMod j b))).mkQ fx))) := by
        simp only [uV, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [huV_app, eG.apply_symm_apply, heG_apply]
      have huW_app : ∀ z, uW z = eRadW (eh (egf.symm (eRadW.symm z))) := fun _ => by
        simp only [uW, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [huW_app]
      have hgf_eq : (radPow A 1 (radPow A (s₁ + s₂) (S.QMod k d))).mkQ (gR fx) =
          eRadW (egf ((radPow A 1 (S.P i)).mkQ x)) := h2.symm
      rw [hgf_eq, eRadW.symm_apply_apply, egf.symm_apply_apply]
      exact h1
    have hsub : (radPow A 1 (radPow A (s₁ + s₂) (S.QMod k d))).mkQ
        ⟨((g₀.comp α).comp f - h) ((radPow A a (S.P i)).mkQ x),
          hdiff_mem (LinearMap.mem_range_self _ _)⟩ =
        (radPow A 1 (radPow A (s₁ + s₂) (S.QMod k d))).mkQ
          (gR ⟨α fx.1, radPow_map_le α s₁ ⟨fx.1, fx.2, rfl⟩⟩) -
        (radPow A 1 (radPow A (s₁ + s₂) (S.QMod k d))).mkQ
          ⟨h ((radPow A a (S.P i)).mkQ x), hh_mem ⟨_, rfl⟩⟩ := by
      rw [← map_sub]; rfl
    rw [hsub, hact, sub_self]
  have hmem_succ : (g₀.comp α).comp f - h ∈ homFilt S i a k d (s₁ + s₂ + 1) :=
    (S.homFiltTopMap_eq_zero_iff ha1 ha2 hd hs hnext _ _).mp hdiff_zero
  have hz : μ ((g₀.comp α).comp f - h) = 0 := hμ_zero _ hmem_succ
  rw [map_sub, sub_eq_zero] at hz
  rw [hz]; exact hh_nz

end HomFilt

end NakSkel

/-! ### `K`-algebra structure on `B = Module.End A M` and pairing/retract lemmas -/

section EndAlgebra

variable {K A M : Type} [Field K] [Ring A] [Algebra K A] [AddCommGroup M] [Module A M]

/-- Canonical `K`-algebra structure on `B = Module.End A M`. -/
def endAlgK : Algebra K (Module.End A M) where
  smul c f :=
    { toFun := fun m => algebraMap K A c • f m
      map_add' := fun x y => by rw [map_add, smul_add]
      map_smul' := fun r x => by
        rw [map_smul, RingHom.id_apply, smul_smul, smul_smul, Algebra.commutes] }
  algebraMap :=
    { toFun := fun c =>
        { toFun := fun m => algebraMap K A c • m
          map_add' := fun x y => smul_add _ x y
          map_smul' := fun r x => by
            rw [RingHom.id_apply, smul_smul, smul_smul, Algebra.commutes] }
      map_one' := LinearMap.ext fun m => by simp
      map_mul' := fun c₁ c₂ => LinearMap.ext fun m => by
        change algebraMap K A (c₁ * c₂) • m = algebraMap K A c₁ • (algebraMap K A c₂ • m)
        rw [map_mul, mul_smul]
      map_zero' := LinearMap.ext fun m => by simp
      map_add' := fun c₁ c₂ => LinearMap.ext fun m => by
        change algebraMap K A (c₁ + c₂) • m = algebraMap K A c₁ • m + algebraMap K A c₂ • m
        rw [map_add, add_smul] }
  commutes' := fun c f => LinearMap.ext fun m => by
    change algebraMap K A c • f m = f (algebraMap K A c • m)
    exact (f.map_smul (algebraMap K A c) m).symm
  smul_def' := fun _ _ => rfl

/-- Left `B`-module structure on `U →ₗ[A] M` via postcomposition. -/
def homLeftB (U : Type) [AddCommGroup U] [Module A U] :
    Module (Module.End A M) (U →ₗ[A] M) where
  smul b f := b.comp f
  one_smul f := LinearMap.ext fun _ => rfl
  mul_smul b₁ b₂ f := LinearMap.ext fun _ => rfl
  smul_zero b := LinearMap.ext fun u => map_zero b
  smul_add b f g := LinearMap.ext fun u => map_add b (f u) (g u)
  add_smul b₁ b₂ f := LinearMap.ext fun _ => rfl
  zero_smul f := LinearMap.ext fun _ => rfl

/-- Right `B`-module (i.e. left `Bᵐᵒᵖ`-module) structure on `M →ₗ[A] W` via precomposition. -/
def homRightB (W : Type) [AddCommGroup W] [Module A W] :
    Module (Module.End A M)ᵐᵒᵖ (M →ₗ[A] W) where
  smul b g := g.comp b.unop
  one_smul g := LinearMap.ext fun _ => rfl
  mul_smul b₁ b₂ g := LinearMap.ext fun _ => rfl
  smul_zero b := LinearMap.ext fun _ => rfl
  smul_add b g₁ g₂ := LinearMap.ext fun _ => rfl
  add_smul b₁ b₂ g := LinearMap.ext fun m => map_add g (b₁.unop m) (b₂.unop m)
  zero_smul g := LinearMap.ext fun m => map_zero g

/-- `K`-module structure on `M →ₗ[A] W` compatible with `homRightB`. -/
def homRightK (W : Type) [AddCommGroup W] [Module A W] :
    Module K (M →ₗ[A] W) where
  smul c g :=
    { toFun := fun m => algebraMap K A c • g m
      map_add' := fun x y => by rw [map_add, smul_add]
      map_smul' := fun r x => by
        rw [map_smul, RingHom.id_apply, smul_smul, smul_smul, Algebra.commutes] }
  one_smul g := LinearMap.ext fun m => by change algebraMap K A 1 • g m = g m; simp
  mul_smul c₁ c₂ g := LinearMap.ext fun m => by
    change algebraMap K A (c₁ * c₂) • g m = algebraMap K A c₁ • (algebraMap K A c₂ • g m)
    rw [map_mul, mul_smul]
  smul_zero c := LinearMap.ext fun m => by change algebraMap K A c • (0 : W) = 0; simp
  smul_add c g₁ g₂ := LinearMap.ext fun m => by
    change algebraMap K A c • (g₁ m + g₂ m) = algebraMap K A c • g₁ m + algebraMap K A c • g₂ m
    rw [smul_add]
  add_smul c₁ c₂ g := LinearMap.ext fun m => by
    change algebraMap K A (c₁ + c₂) • g m = algebraMap K A c₁ • g m + algebraMap K A c₂ • g m
    rw [map_add, add_smul]
  zero_smul g := LinearMap.ext fun m => by change algebraMap K A 0 • g m = 0; simp

lemma homRightTower (W : Type) [AddCommGroup W] [Module A W] :
    letI := endAlgK (K := K) (A := A) (M := M)
    letI := homRightB (A := A) (M := M) W
    letI := homRightK (K := K) (A := A) (M := M) W
    IsScalarTower K (Module.End A M)ᵐᵒᵖ (M →ₗ[A] W) := by
  letI := endAlgK (K := K) (A := A) (M := M)
  letI := homRightB (A := A) (M := M) W
  letI := homRightK (K := K) (A := A) (M := M) W
  refine ⟨fun c b g => LinearMap.ext fun m => ?_⟩
  change g (algebraMap K A c • b.unop m) = algebraMap K A c • g (b.unop m)
  exact g.map_smul (algebraMap K A c) (b.unop m)

/-- Left `B`-linear pairing `(U →ₗ[A] M) →ₗ[B] DualR K B (M →ₗ[A] W)` induced by `μ`. -/
def pairMap {U W : Type} [AddCommGroup U] [Module A U] [AddCommGroup W] [Module A W]
    (μ : (U →ₗ[A] W) →+ K)
    (hμ_smul : ∀ (c : K) (h : U →ₗ[A] W),
      μ { toFun := fun u => algebraMap K A c • h u
          map_add' := fun x y => by rw [map_add, smul_add]
          map_smul' := fun r x => by rw [map_smul, RingHom.id_apply, smul_smul, smul_smul, Algebra.commutes] } = c * μ h) :
    letI := endAlgK (K := K) (A := A) (M := M)
    letI := homLeftB (A := A) (M := M) U
    letI := homRightB (A := A) (M := M) W
    letI := homRightK (K := K) (A := A) (M := M) W
    haveI := homRightTower (K := K) (A := A) (M := M) W
    (U →ₗ[A] M) →ₗ[Module.End A M] DualR K (Module.End A M) (M →ₗ[A] W) :=
  letI := endAlgK (K := K) (A := A) (M := M)
  letI := homLeftB (A := A) (M := M) U
  letI := homRightB (A := A) (M := M) W
  letI := homRightK (K := K) (A := A) (M := M) W
  haveI := homRightTower (K := K) (A := A) (M := M) W
  { toFun := fun f =>
      { toFun := fun g => μ (g.comp f)
        map_add' := fun g₁ g₂ => by
          have : (g₁ + g₂).comp f = g₁.comp f + g₂.comp f := rfl
          rw [this, map_add]
        map_smul' := fun c g => by
          have heq : (c • g).comp f =
              { toFun := fun u => algebraMap K A c • (g.comp f) u
                map_add' := fun x y => by rw [map_add, smul_add]
                map_smul' := fun r x => by rw [map_smul, RingHom.id_apply, smul_smul, smul_smul, Algebra.commutes] } :=
            LinearMap.ext fun _ => rfl
          rw [heq, hμ_smul]; rfl }
    map_add' := fun f₁ f₂ => LinearMap.ext fun g => by
      change μ (g.comp (f₁ + f₂)) = μ (g.comp f₁) + μ (g.comp f₂)
      have : g.comp (f₁ + f₂) = g.comp f₁ + g.comp f₂ := LinearMap.ext fun u => map_add g (f₁ u) (f₂ u)
      rw [this, map_add]
    map_smul' := fun b f => LinearMap.ext fun g => by
      change μ (g.comp (b.comp f)) = μ ((g.comp b).comp f)
      rfl }

end EndAlgebra

section ProductRetracts

open NakSkel

variable {K A : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
variable {r : ℕ} {N : Fin r → ModuleCat.{0} A}

/-- `Hom_A(U, Π t, N t)` is a projective left `B`-module when `U ≃ₗ[A] N t` for some `t`. -/
lemma projective_hom_to_M {U : Type} [AddCommGroup U] [Module A U]
    {t : Fin r} (e : U ≃ₗ[A] N t) :
    letI := homLeftB (A := A) (M := (s : Fin r) → N s) U
    Module.Projective (Module.End A ((s : Fin r) → N s)) (U →ₗ[A] ((s : Fin r) → N s)) := by
  let M := (s : Fin r) → N s
  let B := Module.End A M
  letI := homLeftB (A := A) (M := M) U
  let p : M →ₗ[A] U := e.symm.toLinearMap.comp (LinearMap.proj t)
  let s : U →ₗ[A] M := (LinearMap.single A (fun i => N i) t).comp e.toLinearMap
  let ι : (U →ₗ[A] M) →ₗ[B] B :=
    { toFun := fun f => f.comp p
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let π : B →ₗ[B] (U →ₗ[A] M) :=
    { toFun := fun b => b.comp s
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hps : ∀ u : U, p (s u) = u := fun u => by
    change e.symm ((LinearMap.single A (fun i => N i) t (e u)) t) = u
    simp [LinearMap.single_apply]
  have hret : ∀ f : U →ₗ[A] M, π (ι f) = f := fun f => LinearMap.ext fun u => by
    change f (p (s u)) = f u; rw [hps]
  exact projective_of_retract inferInstance ι π (LinearMap.ext hret)

/-- `DualR K B (Hom_A(Π t, N t, W))` is an injective left `B`-module when `W ≃ₗ[A] N t` for some `t`. -/
lemma injective_dual_hom_from_M {W : Type} [AddCommGroup W] [Module A W]
    {t : Fin r} (e : W ≃ₗ[A] N t) :
    letI := endAlgK (K := K) (A := A) (M := (s : Fin r) → N s)
    letI := homRightB (A := A) (M := (s : Fin r) → N s) W
    letI := homRightK (K := K) (A := A) (M := (s : Fin r) → N s) W
    haveI := homRightTower (K := K) (A := A) (M := (s : Fin r) → N s) W
    Module.Injective (Module.End A ((s : Fin r) → N s))
      (DualR K (Module.End A ((s : Fin r) → N s)) (((s : Fin r) → N s) →ₗ[A] W)) := by
  let M := (s : Fin r) → N s
  let B := Module.End A M
  letI := endAlgK (K := K) (A := A) (M := M)
  letI := homRightB (A := A) (M := M) W
  letI := homRightK (K := K) (A := A) (M := M) W
  haveI := homRightTower (K := K) (A := A) (M := M) W
  let p : M →ₗ[A] W := e.symm.toLinearMap.comp (LinearMap.proj t)
  let s : W →ₗ[A] M := (LinearMap.single A (fun i => N i) t).comp e.toLinearMap
  have hps : ∀ w : W, p (s w) = w := fun w => by
    change e.symm ((LinearMap.single A (fun i => N i) t (e w)) t) = w
    simp [LinearMap.single_apply]
  let ιR : (M →ₗ[A] W) →ₗ[Bᵐᵒᵖ] Bᵐᵒᵖ :=
    { toFun := fun g => MulOpposite.op (s.comp g)
      map_add' := fun _ _ => by
        apply MulOpposite.unop_injective; exact LinearMap.ext fun m => map_add s _ _
      map_smul' := fun _ _ => rfl }
  let πR : Bᵐᵒᵖ →ₗ[Bᵐᵒᵖ] (M →ₗ[A] W) :=
    { toFun := fun b => p.comp b.unop
      map_add' := fun _ _ => LinearMap.ext fun m => map_add p _ _
      map_smul' := fun _ _ => rfl }
  have hret : ∀ g : M →ₗ[A] W, πR (ιR g) = g := fun g => LinearMap.ext fun m => by
    change p (s (g m)) = g m; rw [hps]
  let πB : DualR K B Bᵐᵒᵖ →ₗ[B] DualR K B (M →ₗ[A] W) := dualRMap ιR
  let ιB : DualR K B (M →ₗ[A] W) →ₗ[B] DualR K B Bᵐᵒᵖ := dualRMap πR
  have hretB : ∀ φ : DualR K B (M →ₗ[A] W), πB (ιB φ) = φ := fun φ => by
    apply LinearMap.ext; intro g
    change (φ : (M →ₗ[A] W) →ₗ[K] K) (πR (ιR g)) = (φ : (M →ₗ[A] W) →ₗ[K] K) g
    rw [hret]
  exact injective_of_retract (dualReg_injective (K := K) (A := B)) ιB πB (LinearMap.ext hretB)

/-- Finite `K`-dimension helper for `Hom_A(U, Π t, N t)` and `Hom_A(Π t, N t, W)`. -/
lemma finrank_hom_pi_left {U : Type} [AddCommGroup U] [Module A U]
    [Module K U] [IsScalarTower K A U]
    (S : NakSkel K A) (idx : Fin r → Fin S.m) (len : Fin r → ℕ)
    (eN : ∀ t, N t ≃ₗ[A] S.QMod (idx t) (len t))
    (i : Fin S.m) (a : ℕ) (eU : U ≃ₗ[A] S.QMod i a) :
    letI := homLeftB (A := A) (M := (s : Fin r) → N s) U
    letI := endAlgK (K := K) (A := A) (M := (s : Fin r) → N s)
    letI : Module K (U →ₗ[A] ((s : Fin r) → N s)) :=
      { smul := fun c f => (algebraMap K (Module.End A ((s : Fin r) → N s)) c).comp f
        one_smul := fun f => LinearMap.ext fun u => by change algebraMap K A 1 • f u = f u; simp
        mul_smul := fun c₁ c₂ f => LinearMap.ext fun u => by
          change algebraMap K A (c₁ * c₂) • f u = algebraMap K A c₁ • (algebraMap K A c₂ • f u)
          rw [map_mul, mul_smul]
        smul_zero := fun c => LinearMap.ext fun _ => smul_zero (algebraMap K A c)
        smul_add := fun c f g => LinearMap.ext fun u => by
          change algebraMap K A c • (f u + g u) = algebraMap K A c • f u + algebraMap K A c • g u
          rw [smul_add]
        add_smul := fun c₁ c₂ f => LinearMap.ext fun u => by
          change algebraMap K A (c₁ + c₂) • f u = algebraMap K A c₁ • f u + algebraMap K A c₂ • f u
          rw [map_add, add_smul]
        zero_smul := fun f => LinearMap.ext fun u => by change algebraMap K A 0 • f u = 0; simp }
    Module.Finite K (U →ₗ[A] ((s : Fin r) → N s)) ∧
    Module.finrank K (U →ₗ[A] ((s : Fin r) → N s)) =
      ∑ t : Fin r,
        (letI := homKMod S (S.QMod i a) (idx t) (len t)
         Module.finrank K (S.QMod i a →ₗ[A] S.QMod (idx t) (len t))) := by
  let M := (s : Fin r) → N s
  letI := endAlgK (K := K) (A := A) (M := M)
  letI modL : Module K (U →ₗ[A] M) :=
    { smul := fun c f => (algebraMap K (Module.End A M) c).comp f
      one_smul := fun f => LinearMap.ext fun u => by change algebraMap K A 1 • f u = f u; simp
      mul_smul := fun c₁ c₂ f => LinearMap.ext fun u => by
        change algebraMap K A (c₁ * c₂) • f u = algebraMap K A c₁ • (algebraMap K A c₂ • f u)
        rw [map_mul, mul_smul]
      smul_zero := fun c => LinearMap.ext fun _ => smul_zero (algebraMap K A c)
      smul_add := fun c f g => LinearMap.ext fun u => by
        change algebraMap K A c • (f u + g u) = algebraMap K A c • f u + algebraMap K A c • g u
        rw [smul_add]
      add_smul := fun c₁ c₂ f => LinearMap.ext fun u => by
        change algebraMap K A (c₁ + c₂) • f u = algebraMap K A c₁ • f u + algebraMap K A c₂ • f u
        rw [map_add, add_smul]
      zero_smul := fun f => LinearMap.ext fun u => by change algebraMap K A 0 • f u = 0; simp }
  letI : ∀ t, Module K (S.QMod i a →ₗ[A] S.QMod (idx t) (len t)) :=
    fun t => homKMod S (S.QMod i a) (idx t) (len t)
  haveI : ∀ t, Module.Finite K (S.QMod i a →ₗ[A] S.QMod (idx t) (len t)) :=
    fun t => finite_k_hom_qmod S i a (idx t) (len t)
  let e : (U →ₗ[A] M) ≃ₗ[K] ((t : Fin r) → (S.QMod i a →ₗ[A] S.QMod (idx t) (len t))) :=
    { toFun := fun f t => (eN t).toLinearMap.comp ((LinearMap.proj t).comp (f.comp eU.symm.toLinearMap))
      invFun := fun g =>
        { toFun := fun u t => (eN t).symm (g t (eU u))
          map_add' := fun u v => funext fun t => by
            change (eN t).symm (g t (eU (u + v))) = (eN t).symm (g t (eU u)) + (eN t).symm (g t (eU v))
            rw [map_add, map_add, map_add]
          map_smul' := fun r u => funext fun t => by
            change (eN t).symm (g t (eU (r • u))) = r • (eN t).symm (g t (eU u))
            rw [map_smul, map_smul, map_smul] }
      left_inv := fun f => LinearMap.ext fun u => funext fun t => by
        simp [LinearEquiv.symm_apply_apply]
      right_inv := fun g => funext fun t => LinearMap.ext fun q => by
        simp [LinearEquiv.apply_symm_apply]
      map_add' := fun f g => funext fun t => LinearMap.ext fun q =>
        map_add (eN t) (f (eU.symm q) t) (g (eU.symm q) t)
      map_smul' := fun c f => funext fun t => LinearMap.ext fun q => by
        change (eN t) ((algebraMap K A c • f (eU.symm q)) t) =
          c • (eN t) ((f (eU.symm q)) t)
        change (eN t) (algebraMap K A c • (f (eU.symm q)) t) = _
        rw [map_smul, algebraMap_smul] }
  exact ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans (Module.finrank_pi_fintype K)⟩

lemma finrank_hom_pi_right {W : Type} [AddCommGroup W] [Module A W]
    (S : NakSkel K A) (idx : Fin r → Fin S.m) (len : Fin r → ℕ)
    (eN : ∀ t, N t ≃ₗ[A] S.QMod (idx t) (len t))
    (k : Fin S.m) (d : ℕ) (eW : W ≃ₗ[A] S.QMod k d) :
    letI := homRightK (K := K) (A := A) (M := (s : Fin r) → N s) W
    Module.Finite K (((s : Fin r) → N s) →ₗ[A] W) ∧
    Module.finrank K (((s : Fin r) → N s) →ₗ[A] W) =
      ∑ t : Fin r,
        (letI := homKMod S (S.QMod (idx t) (len t)) k d
         Module.finrank K (S.QMod (idx t) (len t) →ₗ[A] S.QMod k d)) := by
  let M := (s : Fin r) → N s
  letI := homRightK (K := K) (A := A) (M := M) W
  letI : ∀ t, Module K (S.QMod (idx t) (len t) →ₗ[A] S.QMod k d) :=
    fun t => homKMod S (S.QMod (idx t) (len t)) k d
  haveI : ∀ t, Module.Finite K (S.QMod (idx t) (len t) →ₗ[A] S.QMod k d) :=
    fun t => finite_k_hom_qmod S (idx t) (len t) k d
  let e : (M →ₗ[A] W) ≃ₗ[K] ((t : Fin r) → (S.QMod (idx t) (len t) →ₗ[A] S.QMod k d)) :=
    { toFun := fun g t => eW.toLinearMap.comp (g.comp ((LinearMap.single A (fun s => N s) t).comp (eN t).symm.toLinearMap))
      invFun := fun h => ∑ t : Fin r, eW.symm.toLinearMap.comp ((h t).comp ((eN t).toLinearMap.comp (LinearMap.proj t)))
      left_inv := fun g => LinearMap.ext fun m => by
        have h1 : ∀ t : Fin r, (eW.symm.toLinearMap.comp ((eW.toLinearMap.comp (g.comp ((LinearMap.single A (fun s => N s) t).comp (eN t).symm.toLinearMap))).comp ((eN t).toLinearMap.comp (LinearMap.proj t)))) m =
            g (LinearMap.single A (fun s => N s) t (m t)) := fun t => by
          change eW.symm (eW (g (LinearMap.single A (fun s => N s) t ((eN t).symm ((eN t) (m t)))))) = _
          rw [eW.symm_apply_apply, (eN t).symm_apply_apply]
        simp only [LinearMap.sum_apply, h1, ← map_sum]
        congr 1; funext s
        rw [Finset.sum_apply, Finset.sum_eq_single s]
        · simp [LinearMap.single_apply]
        · intro t _ hts; simp [LinearMap.single_apply, hts.symm]
        · intro hs; exact absurd (Finset.mem_univ s) hs
      right_inv := fun h => funext fun t => LinearMap.ext fun q => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.sum_apply, map_sum]
        rw [Finset.sum_eq_single t]
        · rw [LinearMap.proj_apply, LinearMap.single_apply, Pi.single_eq_same,
            (eN t).apply_symm_apply, eW.apply_symm_apply]
        · intro s _ hst
          rw [LinearMap.proj_apply]
          have : (LinearMap.single A (fun u => N u) t ((eN t).symm q)) s = 0 := by
            simp [LinearMap.single_apply, hst]
          rw [this, map_zero, map_zero, map_zero, map_zero]
        · intro ht; exact absurd (Finset.mem_univ t) ht
      map_add' := fun g₁ g₂ => funext fun t => LinearMap.ext fun q =>
        map_add eW (g₁ _) (g₂ _)
      map_smul' := fun c g => funext fun t => LinearMap.ext fun q => by
        change eW (algebraMap K A c • g _) = c • eW (g _)
        rw [map_smul, algebraMap_smul] }
  exact ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans (Module.finrank_pi_fintype K)⟩

/-- Helper: pick a `K`-linear functional `μ` nonzero on `F_{s*}` and zero on `F_{s*+1}`. -/
lemma exists_filt_functional (S : NakSkel K A) {i k : Fin S.m} {a d s : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ S.c i) (hd : d ≤ S.c k) (hs : s < d)
    (hlen : d - s ≤ a) (hnext : S.nextIter s k = some i) :
    ∃ (μ : (S.QMod i a →ₗ[A] S.QMod k d) →+ K),
      (∀ (c : K) (h : S.QMod i a →ₗ[A] S.QMod k d),
        μ { toFun := fun u => algebraMap K A c • h u
            map_add' := fun x y => by rw [map_add, smul_add]
            map_smul' := fun r x => by rw [map_smul, RingHom.id_apply, smul_smul, smul_smul, Algebra.commutes] } = c * μ h) ∧
      (∃ h ∈ homFilt S i a k d s, μ h ≠ 0) ∧
      (∀ h ∈ homFilt S i a k d (s + 1), μ h = 0) := by
  letI := homKMod S (S.QMod i a) k d
  haveI : Module.Finite K (S.QMod i a →ₗ[A] S.QMod k d) := finite_k_hom_qmod S i a k d
  obtain ⟨f₀, hf₀⟩ := S.exists_hom_exact_range ha2 hd hs hlen hnext
  have hf₀_not : f₀ ∉ homFilt S i a k d (s + 1) := fun hle => by
    have hle' : LinearMap.range f₀ ≤ radPow A (s + 1) (S.QMod k d) := hle
    rw [hf₀] at hle'
    have := (radPow_le_iff (K := K) (M := S.QMod k d)
      (by rw [S.uLen_QMod hd]; omega) (by rw [S.uLen_QMod hd]; omega)).mp hle'
    omega
  let q := (homFilt S i a k d (s + 1)).mkQ
  have hne : q f₀ ≠ 0 := fun hz => hf₀_not ((Submodule.Quotient.mk_eq_zero _).mp hz)
  obtain ⟨ν, hν⟩ := exists_dual_ne_zero (K := K) hne
  let μL := ν.comp q
  refine ⟨μL.toAddMonoidHom, fun c h => ?_, ⟨f₀, le_of_eq hf₀, hν⟩, fun h hh => ?_⟩
  · have : ({ toFun := fun u => algebraMap K A c • h u
              map_add' := fun x y => by rw [map_add, smul_add]
              map_smul' := fun r x => by rw [map_smul, RingHom.id_apply, smul_smul, smul_smul, Algebra.commutes] } :
        S.QMod i a →ₗ[A] S.QMod k d) = c • h :=
      LinearMap.ext fun u => algebraMap_smul A c (h u)
    change μL _ = c * μL h
    rw [this, map_smul]; rfl
  · change ν ((homFilt S i a k d (s + 1)).mkQ h) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hh, map_zero]

/-- Shared injectivity theorem for `pairMap μ`! -/
lemma pairMap_injective (S : NakSkel K A) {idx : Fin r → Fin S.m} {len : Fin r → ℕ}
    (hcyc : ∀ t, ∃ n, S.InCycle (idx t) n)
    (hlen_pos : ∀ t, 1 ≤ len t) (hlen_le : ∀ t, len t ≤ S.c (idx t))
    (eN : ∀ t, N t ≃ₗ[A] S.QMod (idx t) (len t))
    {i k : Fin S.m} {a d sstar : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ S.c i) (hd : d ≤ S.c k) (hs : sstar < d)
    {μ : (S.QMod i a →ₗ[A] S.QMod k d) →+ K}
    (hμ_smul : ∀ (c : K) (h : S.QMod i a →ₗ[A] S.QMod k d),
      μ { toFun := fun u => algebraMap K A c • h u
          map_add' := fun x y => by rw [map_add, smul_add]
          map_smul' := fun r x => by rw [map_smul, RingHom.id_apply, smul_smul, smul_smul, Algebra.commutes] } = c * μ h)
    (hμ_nz : ∃ h ∈ homFilt S i a k d sstar, μ h ≠ 0)
    (hμ_zero : ∀ h ∈ homFilt S i a k d (sstar + 1), μ h = 0)
    (hcond : ∀ t s₁, s₁ < len t → len t - s₁ ≤ a → S.nextIter s₁ (idx t) = some i →
      s₁ ≤ sstar ∧ d - (sstar - s₁) ≤ len t ∧ S.nextIter (sstar - s₁) k = some (idx t)) :
    letI := endAlgK (K := K) (A := A) (M := (s : Fin r) → N s)
    letI := homLeftB (A := A) (M := (s : Fin r) → N s) (S.QMod i a)
    letI := homRightB (A := A) (M := (s : Fin r) → N s) (S.QMod k d)
    letI := homRightK (K := K) (A := A) (M := (s : Fin r) → N s) (S.QMod k d)
    haveI := homRightTower (K := K) (A := A) (M := (s : Fin r) → N s) (S.QMod k d)
    Function.Injective (pairMap (K := K) (M := (s : Fin r) → N s) μ hμ_smul) := by
  let M := (s : Fin r) → N s
  letI := endAlgK (K := K) (A := A) (M := M)
  letI := homLeftB (A := A) (M := M) (S.QMod i a)
  letI := homRightB (A := A) (M := M) (S.QMod k d)
  letI := homRightK (K := K) (A := A) (M := M) (S.QMod k d)
  haveI := homRightTower (K := K) (A := A) (M := M) (S.QMod k d)
  refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
  by_contra hne
  have hex_t : ∃ t : Fin r, (eN t).toLinearMap.comp ((LinearMap.proj t).comp f) ≠ 0 := by
    by_contra h; push Not at h
    apply hne; refine LinearMap.ext fun u => funext fun t => ?_
    have := LinearMap.congr_fun (h t) u
    exact (eN t).injective (this.trans (map_zero _).symm)
  obtain ⟨t, ht⟩ := hex_t
  let ft := (eN t).toLinearMap.comp ((LinearMap.proj t).comp f)
  have hran_ne : LinearMap.range ft ≠ ⊥ := fun hb => ht (LinearMap.ext fun u =>
    (Submodule.eq_bot_iff _).mp hb (ft u) ⟨u, rfl⟩)
  have hlenV := S.uLen_QMod (hlen_le t)
  have hle_ft : uLen K A (LinearMap.range ft) ≤ len t := by
    apply uLen_le_iff (K := K).mpr
    rw [eq_bot_iff]; intro ⟨y, hy⟩ hy'
    have h0 : y ∈ radPow A (len t) (S.QMod (idx t) (len t)) :=
      radPow_map_le (LinearMap.range ft).subtype (len t) ⟨⟨y, hy⟩, hy', rfl⟩
    rw [radPow_quot_eq_bot le_rfl] at h0
    exact Subtype.ext h0
  have hreq := eq_radPow_uLen_sub (K := K) (S.uniserial_QMod (idx t) (len t)) (LinearMap.range ft)
  set s₁ := len t - uLen K A (LinearMap.range ft)
  have hpos : 0 < uLen K A (LinearMap.range ft) :=
    (uLen_pos_iff (K := K)).mpr (Submodule.nontrivial_iff_ne_bot.mpr hran_ne)
  have hs1 : s₁ < len t := by omega
  have hft_ran : LinearMap.range ft = radPow A s₁ (S.QMod (idx t) (len t)) := by rwa [hlenV] at hreq
  obtain ⟨h1_len, h1_next⟩ := S.cond_of_exact_range ha1 ha2 (hlen_le t) hs1 hft_ran
  obtain ⟨hs1_le, h2_len, h2_next⟩ := hcond t s₁ hs1 h1_len h1_next
  set s₂ := sstar - s₁
  have hs_eq : s₁ + s₂ = sstar := by omega
  obtain ⟨g₀, hg₀⟩ := S.exists_hom_exact_range (hlen_le t) hd (by omega : s₂ < d) h2_len h2_next
  obtain ⟨nt, hnt⟩ := hcyc t
  letI := homKMod S (S.QMod i a) k d
  let μL : (S.QMod i a →ₗ[A] S.QMod k d) →ₗ[K] K :=
    { toFun := μ
      map_add' := μ.map_add'
      map_smul' := fun c h => by
        change μ (c • h) = c * μ h
        have heq : c • h = { toFun := fun u => algebraMap K A c • h u
                             map_add' := fun x y => by rw [map_add, smul_add]
                             map_smul' := fun r x => by rw [map_smul, RingHom.id_apply, smul_smul, smul_smul, Algebra.commutes] } :=
          LinearMap.ext fun u => (algebraMap_smul A c (h u)).symm
        rw [heq]; exact hμ_smul c h }
  obtain ⟨α, hα⟩ := S.surj_comp_left (μ := μL) ha1 ha2 (hlen_le t) hd hnt hs1 (by omega : s₂ < d)
    (by omega : s₁ + s₂ < d) hft_ran hg₀ (hs_eq ▸ hμ_nz) (hs_eq ▸ hμ_zero)
  let g : M →ₗ[A] S.QMod k d := (g₀.comp α).comp ((eN t).toLinearMap.comp (LinearMap.proj t))
  have h0 : (pairMap (K := K) (M := M) μ hμ_smul f : (M →ₗ[A] S.QMod k d) →ₗ[K] K) g = 0 := by
    rw [hf]; rfl
  exact hα h0

end ProductRetracts

end MO338347

-- ===== MO338347/HomPairing.lean =====
/-!
# Nakayama duality pairings and 4-term exact sequences

Given `S : NakSkel K A` and a complete irredundant list `N : Fin r → ModuleCat.{0} A` of all
finite indecomposable non-rigid left `A`-modules (each `N t ≃ₗ[A] S.QMod (idx t) (len t)`):
1. `dualHomPairing_c_gt`: for `i` in a cycle of period `n` with `c_i > 2n`, there is a non-rigid
   `R_i = QMod itop (ilen - n)` in the same cycle with `(Q_i →ₗ[A] M) ≃ₗ[B] DualR K B (M →ₗ[A] R_i)`.
2. `dualHomPairing_c_eq`: for `i` in a cycle of period `n` with `c_i = 2n`, letting `k` be the
   next vertex in `{t | c_t ≥ 2n}` cyclically after `i`, `R_i = QMod k n` is non-rigid and
   `(Q_i →ₗ[A] M) ≃ₗ[B] DualR K B (M →ₗ[A] R_i)`.
3. `four_term_exact_of_lt`: for `X = QMod i l` with `n ≤ l < c_i - n`, letting `j = nextIter l i`
   and `τ X = QMod (next i) l`, there is an exact sequence of left `B`-modules
   `0 → Hom_A(X, M) → Hom_A(Q_i, M) → Hom_A(Q_j, M) → DualR K B (Hom_A(M, τ X)) → 0`.
-/

namespace MO338347

open CategoryTheory CategoryTheory.Limits OMA.S_mo_338347 NakSkel

/-! ### Cycle arithmetic helpers -/

namespace NakSkel

section CycleHelpers

variable {K A : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
variable (S : NakSkel K A)

lemma inCycle_unique {i : Fin S.m} {n₁ n₂ : ℕ} (h1 : S.InCycle i n₁) (h2 : S.InCycle i n₂) :
    n₁ = n₂ := by
  rcases lt_trichotomy n₁ n₂ with h | h | h
  · exact absurd h1.2.1 (h2.2.2 n₁ h1.1 h)
  · exact h
  · exact absurd h2.2.1 (h1.2.2 n₂ h2.1 h)

lemma inCycle_exists_back {i j : Fin S.m} {n t : ℕ}
    (hc : S.InCycle i n) (ht : S.nextIter t i = some j) :
    S.nextIter ((n - t % n) % n) j = some i := by
  have hlt : t % n < n := Nat.mod_lt t (by have := hc.1; omega)
  have hdiv : S.nextIter (t % n) i = some j := by
    rw [← S.nextIter_mod_inCycle hc t]; exact ht
  have htot : S.nextIter (t % n + (n - t % n)) i = some i := by
    rw [show t % n + (n - t % n) = n from by omega]; exact hc.2.1
  rw [S.nextIter_add, hdiv] at htot
  have hjc : S.InCycle j n := by
    obtain ⟨j', hj', hjc⟩ := S.nextIter_of_inCycle hc t
    exact (Option.some.inj (ht.symm.trans hj')) ▸ hjc
  rw [← S.nextIter_mod_inCycle hjc (n - t % n)]
  exact htot

lemma same_cycle_of_path {i j : Fin S.m} {n₁ n₂ t : ℕ}
    (h1 : S.InCycle i n₁) (h2 : S.InCycle j n₂) (ht : S.nextIter t j = some i) :
    n₁ = n₂ ∧ ∃ s < n₁, S.nextIter s i = some j := by
  have hback : S.nextIter ((n₂ - t % n₂) % n₂) i = some j := S.inCycle_exists_back h2 ht
  have hi2 : S.InCycle i n₂ := by
    obtain ⟨i', hi', hi2⟩ := S.nextIter_of_inCycle h2 t
    exact (Option.some.inj (ht.symm.trans hi')) ▸ hi2
  have hn : n₁ = n₂ := S.inCycle_unique h1 hi2
  subst hn
  exact ⟨rfl, (n₁ - t % n₁) % n₁, Nat.mod_lt _ (by have := h1.1; omega), hback⟩

lemma inCycle_nextIter_cancel_right {a b : Fin S.m} {n t : ℕ}
    (ha : S.InCycle a n) (hb : S.InCycle b n)
    (heq : S.nextIter t a = S.nextIter t b) : a = b := by
  induction t generalizing a b with
  | zero => exact Option.some.inj heq
  | succ t ih =>
    obtain ⟨a', ha', ha'c⟩ := S.nextIter_of_inCycle ha 1
    obtain ⟨b', hb', hb'c⟩ := S.nextIter_of_inCycle hb 1
    have ha1 : S.nextIter (1 + t) a = S.nextIter t a' := by
      rw [S.nextIter_add 1 t a, ha']; rfl
    have hb1 : S.nextIter (1 + t) b = S.nextIter t b' := by
      rw [S.nextIter_add 1 t b, hb']; rfl
    have hstep : S.nextIter t a' = S.nextIter t b' := by
      rw [← ha1, ← hb1, Nat.add_comm 1 t]; exact heq
    have hab' : a' = b' := ih ha'c hb'c hstep
    rw [show S.nextIter 1 a = S.next a from by simp [nextIter]] at ha'
    rw [show S.nextIter 1 b = S.next b from by simp [nextIter]] at hb'
    exact S.next_inj a b b' (ha'.trans (congrArg some hab')) hb'

lemma finrank_topEnd_eq_of_path {i j : Fin S.m} {n t : ℕ}
    (hc : S.InCycle i n) (ht : S.nextIter t i = some j) :
    Module.finrank K (S.Top i →ₗ[A] S.Top i) = Module.finrank K (S.Top j →ₗ[A] S.Top j) := by
  induction t generalizing i with
  | zero => have := Option.some.inj ht; subst this; rfl
  | succ t ih =>
    obtain ⟨w, hw, hwc⟩ := S.nextIter_of_inCycle hc 1
    have h1 : S.nextIter (1 + t) i = S.nextIter t w := by
      rw [S.nextIter_add 1 t i, hw]; rfl
    have hwt : S.nextIter t w = some j := by rw [← h1, Nat.add_comm 1 t]; exact ht
    have h2 : 2 ≤ S.c i := S.two_le_c_of_inCycle hc
    have hd := (S.end_P_surj_on_radQuot hc hw (by omega)).2.2.1
    exact hd.trans (ih hwc hwt)

lemma finrank_topEnd_eq_of_nextIter_symm {i j : Fin S.m} {n t : ℕ}
    (hc : S.InCycle j n) (ht : S.nextIter t j = some i) :
    Module.finrank K (S.Top i →ₗ[A] S.Top i) = Module.finrank K (S.Top j →ₗ[A] S.Top j) :=
  (S.finrank_topEnd_eq_of_path hc ht).symm

lemma finrank_hom_eq_zero_of_no_path {i j : Fin S.m} {a b : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ S.c i) (hb : b ≤ S.c j)
    (hno : ∀ s < b, b - s ≤ a → S.nextIter s j ≠ some i) :
    letI := homKMod S (S.QMod i a) j b
    Module.finrank K (S.QMod i a →ₗ[A] S.QMod j b) = 0 := by
  letI := homKMod S (S.QMod i a) j b
  rw [S.finrank_hom_qmod ha1 ha2 hb]
  have hempty : (Finset.range b).filter (fun s => b - s ≤ a ∧ S.nextIter s j = some i) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro s hs ⟨hlen, hpath⟩
    exact hno s (Finset.mem_range.mp hs) hlen hpath
  rw [hempty, Finset.card_empty, zero_mul]

lemma finrank_dualR_eq {B W : Type} [Ring B] [Algebra K B]
    [AddCommGroup W] [Module Bᵐᵒᵖ W] [Module K W] [IsScalarTower K Bᵐᵒᵖ W]
    [Module.Finite K W] :
    Module.finrank K (DualR K B W) = Module.finrank K W :=
  Subspace.dual_finrank_eq

end CycleHelpers

end NakSkel

/-! ### Common setup for the three main pairing / exactness theorems -/

section Pairings

variable {K A : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
variable (S : NakSkel K A)
variable {r : ℕ} {N : Fin r → ModuleCat.{0} A}
variable {idx : Fin r → Fin S.m} {len : Fin r → ℕ}
variable (hcyc : ∀ t, ∃ n, S.InCycle (idx t) n)
variable (hlen_pos : ∀ t, 1 ≤ len t)
variable (hlen_le : ∀ t, len t ≤ S.c (idx t))
variable (hnonrig : ∀ t n, S.InCycle (idx t) n → n ≤ len t ∧ len t + n ≤ S.c (idx t))
variable (eN : ∀ t, N t ≃ₗ[A] S.QMod (idx t) (len t))

/-- Helper: build `Module K (U →ₗ[A] M)` matching `homLeftB` and `endAlgK`. -/
def homLeftK (U : Type) [AddCommGroup U] [Module A U] :
    Module K (U →ₗ[A] ((s : Fin r) → N s)) where
  smul c f :=
    letI := endAlgK (K := K) (A := A) (M := (s : Fin r) → N s)
    (algebraMap K (Module.End A ((s : Fin r) → N s)) c).comp f
  one_smul f := LinearMap.ext fun u => by change algebraMap K A 1 • f u = f u; simp
  mul_smul c₁ c₂ f := LinearMap.ext fun u => by
    change algebraMap K A (c₁ * c₂) • f u = algebraMap K A c₁ • (algebraMap K A c₂ • f u)
    rw [map_mul, mul_smul]
  smul_zero c := LinearMap.ext fun _ => smul_zero (algebraMap K A c)
  smul_add c f g := LinearMap.ext fun u => by
    change algebraMap K A c • (f u + g u) = algebraMap K A c • f u + algebraMap K A c • g u
    rw [smul_add]
  add_smul c₁ c₂ f := LinearMap.ext fun u => by
    change algebraMap K A (c₁ + c₂) • f u = algebraMap K A c₁ • f u + algebraMap K A c₂ • f u
    rw [map_add, add_smul]
  zero_smul f := LinearMap.ext fun u => by change algebraMap K A 0 • f u = 0; simp

include hcyc hlen_pos hlen_le hnonrig eN in
/-- Case 1 (`c_i > 2n`): `Hom_A(Q_i, M) ≃ₗ[B] DualR K B (Hom_A(M, R_i))` with `R_i` non-rigid. -/
lemma dualHomPairing_c_gt {i : Fin S.m} {n : ℕ}
    (hc : S.InCycle i n) (hgt : 2 * n < S.c i) :
    ∃ (itop : Fin S.m) (ilen : ℕ),
      S.InCycle itop n ∧ n ≤ ilen - n ∧ (ilen - n) + n ≤ S.c itop ∧
      letI := endAlgK (K := K) (A := A) (M := (s : Fin r) → N s)
      letI := homLeftB (A := A) (M := (s : Fin r) → N s) (S.QMod i (S.c i - n))
      letI := homRightB (A := A) (M := (s : Fin r) → N s) (S.QMod itop (ilen - n))
      letI := homRightK (K := K) (A := A) (M := (s : Fin r) → N s) (S.QMod itop (ilen - n))
      haveI := homRightTower (K := K) (A := A) (M := (s : Fin r) → N s) (S.QMod itop (ilen - n))
      Nonempty ((S.QMod i (S.c i - n) →ₗ[A] ((s : Fin r) → N s)) ≃ₗ[Module.End A ((s : Fin r) → N s)]
        DualR K (Module.End A ((s : Fin r) → N s)) (((s : Fin r) → N s) →ₗ[A] S.QMod itop (ilen - n))) := by
  classical
  let maxC := Finset.univ.sup S.c
  let cand : Finset (Fin S.m × ℕ) :=
    (Finset.univ.product (Finset.range (maxC + 1))).filter
      (fun p => S.InCycle p.1 n ∧ 1 ≤ p.2 ∧ p.2 ≤ S.c p.1 ∧ S.nextIter (p.2 - 1) p.1 = some i)
  have hmem_self : (i, 2 * n + 1) ∈ cand := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_range.mpr ?_⟩,
      hc, by omega, show 2 * n + 1 ≤ S.c i by omega, ?_⟩
    · have : S.c i ≤ maxC := Finset.le_sup (Finset.mem_univ i); omega
    · rw [S.nextIter_mod_inCycle hc (2 * n + 1 - 1)]
      have : (2 * n + 1 - 1) % n = 0 := by
        rw [show 2 * n + 1 - 1 = n * 2 from by omega]; exact Nat.mul_mod_right n 2
      rw [this]; rfl
  let lens : Finset ℕ := cand.image Prod.snd
  have hlens_ne : lens.Nonempty := ⟨2 * n + 1, Finset.mem_image_of_mem Prod.snd hmem_self⟩
  let ilen := lens.max' hlens_ne
  have hilen_ge : 2 * n + 1 ≤ ilen :=
    Finset.le_max' lens (2 * n + 1) (Finset.mem_image_of_mem Prod.snd hmem_self)
  obtain ⟨⟨itop, ilen'⟩, hmem_top, hsnd⟩ := Finset.mem_image.mp (Finset.max'_mem lens hlens_ne)
  dsimp at hsnd; subst hsnd
  obtain ⟨_, hitop_cyc, _, hilen_le_c, htop_next⟩ := Finset.mem_filter.mp hmem_top
  have hilen_max : ∀ k l, S.InCycle k n → 1 ≤ l → l ≤ S.c k →
      S.nextIter (l - 1) k = some i → l ≤ ilen := fun k l hkc hl1 hlc hkn =>
    Finset.le_max' lens l (Finset.mem_image.mpr ⟨(k, l),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ k,
        Finset.mem_range.mpr (by have := Finset.le_sup (f := S.c) (Finset.mem_univ k); omega)⟩,
        hkc, hl1, hlc, hkn⟩, rfl⟩)
  set a := S.c i - n
  set d := ilen - n
  have ha1 : 1 ≤ a := by have := hc.1; omega
  have ha2 : a ≤ S.c i := by omega
  have hd1 : 1 ≤ d := by have := hc.1; omega
  have hd2 : d ≤ S.c itop := le_trans (Nat.sub_le _ _) hilen_le_c
  have hnext_d : S.nextIter (d - 1) itop = some i := by
    rw [S.nextIter_mod_inCycle hitop_cyc (d - 1),
      show (d - 1) % n = (ilen - 1) % n from by
        have := Nat.add_mod_right (d - 1) n
        rw [show d - 1 + n = ilen - 1 from by have := hc.1; have := hilen_ge; omega] at this
        exact this.symm,
      ← S.nextIter_mod_inCycle hitop_cyc (ilen - 1)]
    exact htop_next
  obtain ⟨μ, hμ_smul, hμ_nz, hμ_zero⟩ :=
    exists_filt_functional (K := K) S ha1 ha2 hd2 (by omega : d - 1 < d) (by omega : d - (d - 1) ≤ a) hnext_d
  let M := (s : Fin r) → N s
  let B := Module.End A M
  letI := endAlgK (K := K) (A := A) (M := M)
  letI := homLeftB (A := A) (M := M) (S.QMod i a)
  letI := homRightB (A := A) (M := M) (S.QMod itop d)
  letI := homRightK (K := K) (A := A) (M := M) (S.QMod itop d)
  haveI := homRightTower (K := K) (A := A) (M := M) (S.QMod itop d)
  let Ψ : (S.QMod i a →ₗ[A] M) →ₗ[B] DualR K B (M →ₗ[A] S.QMod itop d) :=
    pairMap (K := K) (M := M) μ hμ_smul
  have hΨ_inj : Function.Injective Ψ :=
    pairMap_injective S hcyc hlen_pos hlen_le eN ha1 ha2 hd2 (by omega : d - 1 < d)
      hμ_smul hμ_nz hμ_zero (fun t s₁ hs1 hlen1 hnext1 => by
        obtain ⟨nt, hnt⟩ := hcyc t
        have ⟨hnt_eq, _⟩ := S.same_cycle_of_path hc hnt hnext1
        subst hnt_eq
        have hnr := hnonrig t n hnt
        have hs1_max : s₁ + n + 1 ≤ ilen := hilen_max (idx t) (s₁ + n + 1) hnt (by omega)
          (by omega) (by
            rw [show s₁ + n + 1 - 1 = s₁ + n from by omega,
              S.nextIter_mod_inCycle hnt (s₁ + n), Nat.add_mod_right,
              ← S.nextIter_mod_inCycle hnt s₁]
            exact hnext1)
        refine ⟨by omega, by omega, ?_⟩
        obtain ⟨m', hm', hm'c⟩ := S.nextIter_of_inCycle hitop_cyc (d - 1 - s₁)
        have hm'_eq : m' = idx t := S.inCycle_nextIter_cancel_right hm'c hnt (by
          have h1 : S.nextIter (d - 1 - s₁ + s₁) itop = S.nextIter s₁ m' := by
            rw [S.nextIter_add, hm']; rfl
          rw [show d - 1 - s₁ + s₁ = d - 1 from by omega, hnext_d] at h1
          exact h1.symm.trans hnext1.symm)
        exact hm'_eq ▸ hm')
  -- Show `finrank_K (Q_i →ₗ[A] M) = finrank_K (DualR K B (M →ₗ[A] R_i))`!
  letI := homLeftK (K := K) (N := N) (S.QMod i a)
  have hleft_fin := finrank_hom_pi_left (K := K) (N := N) S idx len eN i a (LinearEquiv.refl A _)
  have hright_fin := finrank_hom_pi_right (K := K) (N := N) S idx len eN itop d (LinearEquiv.refl A _)
  haveI : Module.Finite K (S.QMod i a →ₗ[A] M) := hleft_fin.1
  haveI : Module.Finite K (M →ₗ[A] S.QMod itop d) := hright_fin.1
  have hdim_eq : Module.finrank K (S.QMod i a →ₗ[A] M) =
      Module.finrank K (DualR K B (M →ₗ[A] S.QMod itop d)) := by
    rw [finrank_dualR_eq (K := K) (B := B)]
    rw [show Module.finrank K (S.QMod i a →ₗ[A] M) = _ from hleft_fin.2,
        show Module.finrank K (M →ₗ[A] S.QMod itop d) = _ from hright_fin.2]
    refine Finset.sum_congr rfl fun t _ => ?_
    letI := homKMod S (S.QMod i a) (idx t) (len t)
    letI := homKMod S (S.QMod (idx t) (len t)) itop d
    obtain ⟨nt, hnt⟩ := hcyc t
    by_cases hpath : ∃ s < len t, S.nextIter s (idx t) = some i
    · obtain ⟨s₀, _, hs₀⟩ := hpath
      have ⟨hnt_eq, _⟩ := S.same_cycle_of_path hc hnt hs₀
      subst hnt_eq
      have hnr := hnonrig t n hnt
      rw [S.finrank_hom_qmod ha1 ha2 (hlen_le t),
        S.finrank_hom_qmod (hlen_pos t) (hlen_le t) hd2]
      have hd_eq : Module.finrank K (S.Top i →ₗ[A] S.Top i) =
          Module.finrank K (S.Top (idx t) →ₗ[A] S.Top (idx t)) :=
        S.finrank_topEnd_eq_of_nextIter_symm hnt hs₀
      rw [hd_eq]
      congr 1
      refine Finset.card_bij (fun s₁ _ => d - 1 - s₁) ?_ ?_ ?_
      · intro s₁ hs₁
        obtain ⟨hs1_lt, _, hnext1⟩ := Finset.mem_filter.mp hs₁
        have hs1_lt' : s₁ < len t := Finset.mem_range.mp hs1_lt
        have hs1_max : s₁ + n + 1 ≤ ilen := hilen_max (idx t) (s₁ + n + 1) hnt (by omega)
          (by omega) (by
            rw [show s₁ + n + 1 - 1 = s₁ + n from by omega,
              S.nextIter_mod_inCycle hnt (s₁ + n), Nat.add_mod_right,
              ← S.nextIter_mod_inCycle hnt s₁]
            exact hnext1)
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
        obtain ⟨m', hm', hm'c⟩ := S.nextIter_of_inCycle hitop_cyc (d - 1 - s₁)
        have hm'_eq : m' = idx t := S.inCycle_nextIter_cancel_right hm'c hnt (by
          have h1 : S.nextIter (d - 1 - s₁ + s₁) itop = S.nextIter s₁ m' := by
            rw [S.nextIter_add, hm']; rfl
          rw [show d - 1 - s₁ + s₁ = d - 1 from by omega, hnext_d] at h1
          exact h1.symm.trans hnext1.symm)
        exact hm'_eq ▸ hm'
      · intro s₁ hs₁ s₁' hs₁' heq
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hs₁).1
        have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hs₁').1
        have h1m := hilen_max (idx t) (s₁ + n + 1) hnt (by omega) (by omega) (by
          rw [show s₁ + n + 1 - 1 = s₁ + n from by omega, S.nextIter_mod_inCycle hnt (s₁ + n), Nat.add_mod_right, ← S.nextIter_mod_inCycle hnt s₁]
          exact (Finset.mem_filter.mp hs₁).2.2)
        have h2m := hilen_max (idx t) (s₁' + n + 1) hnt (by omega) (by omega) (by
          rw [show s₁' + n + 1 - 1 = s₁' + n from by omega, S.nextIter_mod_inCycle hnt (s₁' + n), Nat.add_mod_right, ← S.nextIter_mod_inCycle hnt s₁']
          exact (Finset.mem_filter.mp hs₁').2.2)
        omega
      · intro s₂ hs₂
        obtain ⟨hs2_lt, hs2_len, hnext2⟩ := Finset.mem_filter.mp hs₂
        have hs2_lt' : s₂ < d := Finset.mem_range.mp hs2_lt
        have hnext1 : S.nextIter (d - 1 - s₂) (idx t) = some i := by
          have h1 : S.nextIter (s₂ + (d - 1 - s₂)) itop = S.nextIter (d - 1 - s₂) (idx t) := by
            rw [S.nextIter_add, hnext2]; rfl
          rw [show s₂ + (d - 1 - s₂) = d - 1 from by omega, hnext_d] at h1
          exact h1.symm
        have hkup := S.kupisch_iter_cycle hnt (d - 1 - s₂) hnext1
        exact ⟨d - 1 - s₂, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          by omega, hnext1⟩, by omega⟩
    · push Not at hpath
      rw [S.finrank_hom_eq_zero_of_no_path ha1 ha2 (hlen_le t) (fun s hs _ => hpath s hs),
        S.finrank_hom_eq_zero_of_no_path (hlen_pos t) (hlen_le t) hd2]
      intro s₂ hs₂ hs2_len hnext2
      have ⟨hnt_eq, _⟩ := S.same_cycle_of_path hnt hitop_cyc hnext2
      subst hnt_eq
      have hnr := hnonrig t nt hnt
      have hnext1 : S.nextIter (d - 1 - s₂) (idx t) = some i := by
        have h1 : S.nextIter (s₂ + (d - 1 - s₂)) itop = S.nextIter (d - 1 - s₂) (idx t) := by
          rw [S.nextIter_add, hnext2]; rfl
        rw [show s₂ + (d - 1 - s₂) = d - 1 from by omega, hnext_d] at h1
        exact h1.symm
      exact hpath (d - 1 - s₂) (by omega) hnext1
  let ΨK : (S.QMod i a →ₗ[A] M) →ₗ[K] DualR K B (M →ₗ[A] S.QMod itop d) :=
    { toFun := Ψ
      map_add' := Ψ.map_add'
      map_smul' := fun c f => LinearMap.ext fun g => by
        have heq : g.comp (c • f) =
            { toFun := fun u => algebraMap K A c • (g.comp f) u
              map_add' := fun x y => by rw [map_add, smul_add]
              map_smul' := fun r x => by rw [map_smul, RingHom.id_apply, smul_smul, smul_smul, Algebra.commutes] } :=
          LinearMap.ext fun u => g.map_smul (algebraMap K A c) (f u)
        change μ (g.comp (c • f)) = c * μ (g.comp f)
        rw [heq]; exact hμ_smul c (g.comp f) }
  have hΨ_surj : Function.Surjective Ψ := by
    have hK_surj : Function.Surjective ΨK := by
      haveI : Module.Finite K (DualR K B (M →ₗ[A] S.QMod itop d)) :=
        show Module.Finite K (Module.Dual K (M →ₗ[A] S.QMod itop d)) from inferInstance
      have hfin := LinearMap.finrank_range_add_finrank_ker ΨK
      rw [LinearMap.ker_eq_bot.mpr (show Function.Injective ΨK from hΨ_inj), finrank_bot, add_zero] at hfin
      exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (hfin.trans hdim_eq))
    exact hK_surj
  exact ⟨itop, ilen, hitop_cyc, by omega,
    show (ilen - n) + n ≤ S.c itop by rw [Nat.sub_add_cancel (by omega : n ≤ ilen)]; exact hilen_le_c,
    ⟨LinearEquiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩⟩⟩

include hcyc hlen_pos hlen_le hnonrig eN in
/-- Case 2 (`c_i = 2n`): `Hom_A(Q_i, M) ≃ₗ[B] DualR K B (Hom_A(M, R_i))` with `R_i = QMod k n`
    where `k` is the next vertex in `{t | c_t ≥ 2n}` cyclically after `i`. -/
lemma dualHomPairing_c_eq {i : Fin S.m} {n : ℕ}
    (hc : S.InCycle i n) (heq : S.c i = 2 * n) :
    ∃ k : Fin S.m,
      S.InCycle k n ∧ n ≤ n ∧ n + n ≤ S.c k ∧
      letI := endAlgK (K := K) (A := A) (M := (s : Fin r) → N s)
      letI := homLeftB (A := A) (M := (s : Fin r) → N s) (S.QMod i n)
      letI := homRightB (A := A) (M := (s : Fin r) → N s) (S.QMod k n)
      letI := homRightK (K := K) (A := A) (M := (s : Fin r) → N s) (S.QMod k n)
      haveI := homRightTower (K := K) (A := A) (M := (s : Fin r) → N s) (S.QMod k n)
      Nonempty ((S.QMod i n →ₗ[A] ((s : Fin r) → N s)) ≃ₗ[Module.End A ((s : Fin r) → N s)]
        DualR K (Module.End A ((s : Fin r) → N s)) (((s : Fin r) → N s) →ₗ[A] S.QMod k n)) := by
  classical
  -- `S_cyc` = vertices `t` in `i`'s cycle with `c_t ≥ 2n`.
  let cycDist : Finset ℕ := (Finset.range n).filter (fun d =>
    ∃ t : Fin S.m, S.nextIter d i = some t ∧ 2 * n ≤ S.c t)
  have hpos_dist : ∃ sstar : ℕ, sstar < n ∧
      (∃ k : Fin S.m, S.nextIter sstar k = some i ∧ 2 * n ≤ S.c k ∧ S.InCycle k n ∧
        ∀ d, 1 ≤ d → d < n → (∃ t, S.nextIter d i = some t ∧ 2 * n ≤ S.c t) →
          1 ≤ sstar ∧ n - sstar ≤ d) := by
    let posD := cycDist.filter (fun d => 1 ≤ d)
    by_cases hne : posD.Nonempty
    · let dk := posD.min' hne
      have hdk_mem := Finset.mem_filter.mp (posD.min'_mem hne)
      have hdk_lt : dk < n := Finset.mem_range.mp (Finset.mem_filter.mp hdk_mem.1).1
      have hdk_ge : 1 ≤ dk := hdk_mem.2
      obtain ⟨k, hki, hkc⟩ := (Finset.mem_filter.mp hdk_mem.1).2
      have hk_cyc : S.InCycle k n := by
        obtain ⟨k', hk', hk'c⟩ := S.nextIter_of_inCycle hc dk
        exact (Option.some.inj (hki.symm.trans hk')) ▸ hk'c
      have hback : S.nextIter (n - dk) k = some i := by
        have htot : S.nextIter (dk + (n - dk)) i = some i := by
          rw [show dk + (n - dk) = n from by omega]; exact hc.2.1
        rw [S.nextIter_add, hki] at htot; exact htot
      refine ⟨n - dk, by omega, k, hback, hkc, hk_cyc, fun d hd1 hdn htd => ⟨by omega, ?_⟩⟩
      have hd_mem : d ∈ posD := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hdn, htd⟩, hd1⟩
      have := Finset.min'_le posD d hd_mem
      omega
    · refine ⟨0, by have := hc.1; omega, i, rfl, by omega, hc, fun d hd1 hdn htd =>
        absurd (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hdn, htd⟩, hd1⟩)
          (fun hm => hne ⟨d, hm⟩)⟩
  obtain ⟨sstar, hsstar_lt, k, hk_next, hkc, hk_cyc, hmin⟩ := hpos_dist
  have hn1 : 1 ≤ n := hc.1
  have ha2 : n ≤ S.c i := by omega
  have hd2 : n ≤ S.c k := by omega
  obtain ⟨μ, hμ_smul, hμ_nz, hμ_zero⟩ :=
    exists_filt_functional (K := K) S hn1 ha2 hd2 hsstar_lt (by omega : n - sstar ≤ n) hk_next
  let M := (s : Fin r) → N s
  let B := Module.End A M
  letI := endAlgK (K := K) (A := A) (M := M)
  letI := homLeftB (A := A) (M := M) (S.QMod i n)
  letI := homRightB (A := A) (M := M) (S.QMod k n)
  letI := homRightK (K := K) (A := A) (M := M) (S.QMod k n)
  haveI := homRightTower (K := K) (A := A) (M := M) (S.QMod k n)
  let Ψ : (S.QMod i n →ₗ[A] M) →ₗ[B] DualR K B (M →ₗ[A] S.QMod k n) :=
    pairMap (K := K) (M := M) μ hμ_smul
  have hΨ_inj : Function.Injective Ψ :=
    pairMap_injective S hcyc hlen_pos hlen_le eN hn1 ha2 hd2 hsstar_lt
      hμ_smul hμ_nz hμ_zero (fun t s₁ hs1 hlen1 hnext1 => by
        obtain ⟨nt, hnt⟩ := hcyc t
        have ⟨hnt_eq, _⟩ := S.same_cycle_of_path hc hnt hnext1
        subst hnt_eq
        have hnr := hnonrig t n hnt
        have hnext1_mod : S.nextIter (s₁ % n) (idx t) = some i := by
          rw [← S.nextIter_mod_inCycle hnt s₁]; exact hnext1
        have hkup_mod := S.kupisch_iter_cycle hnt (s₁ % n) hnext1_mod
        have hs1_lt_n : s₁ < n := by
          by_contra hge; push Not at hge
          have hmod_lt : s₁ % n < n := Nat.mod_lt s₁ (by omega : 0 < n)
          have hle_s : s₁ % n + n ≤ s₁ := by
            have := Nat.div_add_mod s₁ n
            have hq : 1 ≤ s₁ / n := Nat.div_pos hge (by omega)
            nlinarith
          omega
        have hle_sstar : s₁ ≤ sstar := by
          by_cases hmi : idx t = i
          · subst hmi
            have h0 : s₁ % n = 0 := by
              have h0i : S.nextIter 0 (idx t) = some (idx t) := rfl
              exact (S.nextIter_inCycle_eq_iff hc).mp (hnext1.trans h0i.symm)
            have : s₁ = 0 := by rwa [Nat.mod_eq_of_lt hs1_lt_n] at h0
            omega
          · have hs1_pos : 1 ≤ s₁ := by
              by_contra h0; push Not at h0
              have : s₁ = 0 := by omega
              subst this; exact hmi (Option.some.inj hnext1)
            have hback : S.nextIter (n - s₁) i = some (idx t) := by
              have htot : S.nextIter (s₁ + (n - s₁)) (idx t) = some (idx t) := by
                rw [show s₁ + (n - s₁) = n from by omega]; exact hnt.2.1
              rw [S.nextIter_add, hnext1] at htot; exact htot
            have hle := (hmin (n - s₁) (by omega) (by omega) ⟨idx t, hback, by omega⟩).2
            omega
        refine ⟨hle_sstar, by omega, ?_⟩
        obtain ⟨m', hm', hm'c⟩ := S.nextIter_of_inCycle hk_cyc (sstar - s₁)
        have hm'_eq : m' = idx t := S.inCycle_nextIter_cancel_right hm'c hnt (by
          have h1 : S.nextIter (sstar - s₁ + s₁) k = S.nextIter s₁ m' := by
            rw [S.nextIter_add, hm']; rfl
          rw [show sstar - s₁ + s₁ = sstar from by omega, hk_next] at h1
          exact h1.symm.trans hnext1.symm)
        exact hm'_eq ▸ hm')
  letI := homLeftK (K := K) (N := N) (S.QMod i n)
  have hleft_fin := finrank_hom_pi_left (K := K) (N := N) S idx len eN i n (LinearEquiv.refl A _)
  have hright_fin := finrank_hom_pi_right (K := K) (N := N) S idx len eN k n (LinearEquiv.refl A _)
  haveI : Module.Finite K (S.QMod i n →ₗ[A] M) := hleft_fin.1
  haveI : Module.Finite K (M →ₗ[A] S.QMod k n) := hright_fin.1
  have hdim_eq : Module.finrank K (S.QMod i n →ₗ[A] M) =
      Module.finrank K (DualR K B (M →ₗ[A] S.QMod k n)) := by
    rw [finrank_dualR_eq (K := K) (B := B)]
    rw [show Module.finrank K (S.QMod i n →ₗ[A] M) = _ from hleft_fin.2,
        show Module.finrank K (M →ₗ[A] S.QMod k n) = _ from hright_fin.2]
    refine Finset.sum_congr rfl fun t _ => ?_
    letI := homKMod S (S.QMod i n) (idx t) (len t)
    letI := homKMod S (S.QMod (idx t) (len t)) k n
    obtain ⟨nt, hnt⟩ := hcyc t
    by_cases hpath : ∃ s, S.nextIter s (idx t) = some i
    · obtain ⟨s₀, hs₀⟩ := hpath
      have ⟨hnt_eq, _⟩ := S.same_cycle_of_path hc hnt hs₀
      subst hnt_eq
      have hnr := hnonrig t n hnt
      rw [S.finrank_hom_qmod hn1 ha2 (hlen_le t),
        S.finrank_hom_qmod (hlen_pos t) (hlen_le t) hd2]
      have hd_eq := S.finrank_topEnd_eq_of_nextIter_symm hnt hs₀
      rw [hd_eq]; congr 1
      -- Both filtered sets are singletons!
      set s₁ := s₀ % n
      have hs1_lt : s₁ < n := Nat.mod_lt s₀ (by omega)
      have hs1_next : S.nextIter s₁ (idx t) = some i := by
        rw [← S.nextIter_mod_inCycle hnt s₀]; exact hs₀
      have hkup := S.kupisch_iter_cycle hnt s₁ hs1_next
      have hf1 : (Finset.range (len t)).filter (fun s => len t - s ≤ n ∧ S.nextIter s (idx t) = some i) = {s₁} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hs_lt, _, hsn⟩
          have hsn_mod : S.nextIter (s % n) (idx t) = some i := by
            rw [← S.nextIter_mod_inCycle hnt s]; exact hsn
          have hks := S.kupisch_iter_cycle hnt (s % n) hsn_mod
          have hs_lt_n : s < n := by
            by_contra hge; push Not at hge
            have hle_s : s % n + n ≤ s := by
              have := Nat.div_add_mod s n
              have hq : 1 ≤ s / n := Nat.div_pos hge (by omega)
              nlinarith
            omega
          have hmod := (S.nextIter_inCycle_eq_iff hnt).mp (hsn.trans hs1_next.symm)
          rwa [Nat.mod_eq_of_lt hs_lt_n, Nat.mod_eq_of_lt hs1_lt] at hmod
        · rintro rfl; exact ⟨by omega, by omega, hs1_next⟩
      set s₂ := (n - (s₁ + (n - sstar))) % n
      obtain ⟨s₂', hs₂'_lt, hs₂'_next⟩ : ∃ s₂' < n, S.nextIter s₂' k = some (idx t) := by
        have h1 : S.nextIter (s₁ + (n - sstar)) (idx t) = some k := by
          have : S.nextIter (n - sstar) i = some k := by
            by_cases hs0 : sstar = 0
            · have hki : k = i := Option.some.inj (by rwa [hs0] at hk_next)
              subst hki; rw [hs0, Nat.sub_zero]; exact hc.2.1
            · have h := S.inCycle_exists_back hk_cyc hk_next
              rwa [Nat.mod_eq_of_lt hsstar_lt, Nat.mod_eq_of_lt (by omega : n - sstar < n)] at h
          rw [S.nextIter_add, hs1_next]; exact this
        exact ⟨(n - (s₁ + (n - sstar)) % n) % n, Nat.mod_lt _ (by omega), S.inCycle_exists_back hnt h1⟩
      have hf2 : (Finset.range n).filter (fun s => n - s ≤ len t ∧ S.nextIter s k = some (idx t)) = {s₂'} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hs_lt, _, hsn⟩
          have hmod := (S.nextIter_inCycle_eq_iff hk_cyc).mp (hsn.trans hs₂'_next.symm)
          rwa [Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt hs₂'_lt] at hmod
        · rintro rfl; exact ⟨hs₂'_lt, by omega, hs₂'_next⟩
      rw [hf1, hf2, Finset.card_singleton, Finset.card_singleton]
    · push Not at hpath
      rw [S.finrank_hom_eq_zero_of_no_path hn1 ha2 (hlen_le t) (fun s _ _ => hpath s),
        S.finrank_hom_eq_zero_of_no_path (hlen_pos t) (hlen_le t) hd2]
      intro s₂ _ _ hnext2
      exact hpath ((n - s₂ % n) % n + sstar) (by
        rw [S.nextIter_add, S.inCycle_exists_back hk_cyc hnext2]; exact hk_next)
  let ΨK : (S.QMod i n →ₗ[A] M) →ₗ[K] DualR K B (M →ₗ[A] S.QMod k n) :=
    { toFun := Ψ
      map_add' := Ψ.map_add'
      map_smul' := fun c f => LinearMap.ext fun g => by
        have heq : g.comp (c • f) =
            { toFun := fun u => algebraMap K A c • (g.comp f) u
              map_add' := fun x y => by rw [map_add, smul_add]
              map_smul' := fun r x => by rw [map_smul, RingHom.id_apply, smul_smul, smul_smul, Algebra.commutes] } :=
          LinearMap.ext fun u => g.map_smul (algebraMap K A c) (f u)
        change μ (g.comp (c • f)) = c * μ (g.comp f)
        rw [heq]; exact hμ_smul c (g.comp f) }
  have hΨ_surj : Function.Surjective Ψ := by
    have hK_surj : Function.Surjective ΨK := by
      haveI : Module.Finite K (DualR K B (M →ₗ[A] S.QMod k n)) :=
        show Module.Finite K (Module.Dual K (M →ₗ[A] S.QMod k n)) from inferInstance
      have hfin := LinearMap.finrank_range_add_finrank_ker ΨK
      rw [LinearMap.ker_eq_bot.mpr (show Function.Injective ΨK from hΨ_inj), finrank_bot, add_zero] at hfin
      exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (hfin.trans hdim_eq))
    exact hK_surj
  exact ⟨k, hk_cyc, le_rfl, by omega, ⟨LinearEquiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩⟩⟩

include hcyc hlen_pos hlen_le hnonrig eN in
/-- Case 3 (`n ≤ l < c_i - n`): exact 4-term sequence of left `B`-modules
    `0 → Hom_A(X, M) → Hom_A(Q_i, M) → Hom_A(Q_j, M) → DualR K B (Hom_A(M, τ X)) → 0`
    where `Q_i = QMod i (c_i - n)`, `Q_j = QMod j (c_j - n)`, `τ X = QMod i₁ l`. -/
lemma four_term_exact_of_lt {i : Fin S.m} {n l : ℕ}
    (hc : S.InCycle i n) (hnl : n ≤ l) (hlt : l + n < S.c i) :
    ∃ (j i₁ : Fin S.m),
      S.InCycle j n ∧ 2 * n + 1 ≤ S.c j ∧
      S.InCycle i₁ n ∧ n ≤ l ∧ l + n ≤ S.c i₁ ∧
      letI := endAlgK (K := K) (A := A) (M := (s : Fin r) → N s)
      letI := homLeftB (A := A) (M := (s : Fin r) → N s) (S.QMod i l)
      letI := homLeftB (A := A) (M := (s : Fin r) → N s) (S.QMod i (S.c i - n))
      letI := homLeftB (A := A) (M := (s : Fin r) → N s) (S.QMod j (S.c j - n))
      letI := homRightB (A := A) (M := (s : Fin r) → N s) (S.QMod i₁ l)
      letI := homRightK (K := K) (A := A) (M := (s : Fin r) → N s) (S.QMod i₁ l)
      haveI := homRightTower (K := K) (A := A) (M := (s : Fin r) → N s) (S.QMod i₁ l)
      ∃ (d0 : (S.QMod i l →ₗ[A] ((s : Fin r) → N s)) →ₗ[Module.End A ((s : Fin r) → N s)]
              (S.QMod i (S.c i - n) →ₗ[A] ((s : Fin r) → N s)))
        (d1 : (S.QMod i (S.c i - n) →ₗ[A] ((s : Fin r) → N s)) →ₗ[Module.End A ((s : Fin r) → N s)]
              (S.QMod j (S.c j - n) →ₗ[A] ((s : Fin r) → N s)))
        (d2 : (S.QMod j (S.c j - n) →ₗ[A] ((s : Fin r) → N s)) →ₗ[Module.End A ((s : Fin r) → N s)]
              DualR K (Module.End A ((s : Fin r) → N s)) (((s : Fin r) → N s) →ₗ[A] S.QMod i₁ l)),
        Function.Injective d0 ∧ Function.Exact d0 d1 ∧ Function.Exact d1 d2 ∧ Function.Surjective d2 := by
  obtain ⟨j, hj, hjc⟩ := S.nextIter_of_inCycle hc l
  obtain ⟨i₁, hi₁, hi₁c⟩ := S.nextIter_of_inCycle hc 1
  have hnext_ln : S.nextIter (l - n) i = some j := by
    rw [S.nextIter_mod_inCycle hc (l - n)]
    have : (l - n) % n = l % n := by
      have := Nat.add_mod_right (l - n) n
      rw [show l - n + n = l from by omega] at this; exact this.symm
    rw [this, ← S.nextIter_mod_inCycle hc l]; exact hj
  have hcj_ge : 2 * n + 1 ≤ S.c j := by
    have := S.kupisch_iter_cycle hc (l - n) hnext_ln; omega
  have hci₁_ge : l + n ≤ S.c i₁ := by
    have := S.kupisch_iter_cycle hc 1 hi₁; omega
  have hnext_i₁_j : S.nextIter (l - 1) i₁ = some j := by
    have h1 : S.nextIter (1 + (l - 1)) i = S.nextIter (l - 1) i₁ := by
      rw [S.nextIter_add 1 (l - 1) i, hi₁]; rfl
    rw [show 1 + (l - 1) = l from by have := hc.1; omega] at h1
    exact h1.symm.trans hj
  set qi := S.c i - n
  set qj := S.c j - n
  have hn1 : 1 ≤ n := hc.1
  have hqi_gt : l < qi := by omega
  have hqi_le : qi ≤ S.c i := by omega
  have hqj_le : qj ≤ S.c j := by omega
  have hqi_sub_le : qi - l ≤ qj := by
    have := S.kupisch_iter_cycle hc l hj; omega
  -- Maps `π : Q_i ↠ X` and `φ : Q_j → Q_i` with `range φ = radPow A l Q_i = ker π`.
  let π : S.QMod i qi →ₗ[A] S.QMod i l :=
    Submodule.factor (radPow_antitone (le_of_lt hqi_gt))
  have hπ_surj : Function.Surjective π := fun q => by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    exact ⟨(radPow A qi (S.P i)).mkQ x, rfl⟩
  have hker_π : LinearMap.ker π = radPow A l (S.QMod i qi) := by
    ext q; obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    constructor
    · intro hx
      have h1 : x ∈ radPow A l (S.P i) := (Submodule.Quotient.mk_eq_zero _).mp hx
      have hmap : (radPow A l (S.P i)).map (radPow A qi (S.P i)).mkQ = radPow A l (S.QMod i qi) :=
        (radPow_quot_eq l qi).symm
      rw [← hmap]; exact ⟨x, h1, rfl⟩
    · intro hx
      have hmap : (radPow A l (S.P i)).map (radPow A qi (S.P i)).mkQ = radPow A l (S.QMod i qi) :=
        (radPow_quot_eq l qi).symm
      rw [← hmap] at hx; obtain ⟨y, hy, hyx⟩ := hx
      have hdiff : x - y ∈ radPow A qi (S.P i) := (Submodule.Quotient.eq _).mp hyx.symm
      have hx_in : x ∈ radPow A l (S.P i) := by
        simpa [sub_add_cancel] using add_mem (radPow_antitone (le_of_lt hqi_gt) hdiff) hy
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx_in
  obtain ⟨φ, hφ_ran⟩ := S.exists_hom_exact_range hqj_le hqi_le hqi_gt hqi_sub_le hj
  obtain ⟨μ, hμ_smul, hμ_nz, hμ_zero⟩ :=
    exists_filt_functional (K := K) S (by omega : 1 ≤ qj) hqj_le (by omega : l ≤ S.c i₁)
      (by omega : l - 1 < l) (by omega : l - (l - 1) ≤ qj) hnext_i₁_j
  let M := (s : Fin r) → N s
  let B := Module.End A M
  letI := endAlgK (K := K) (A := A) (M := M)
  letI := homLeftB (A := A) (M := M) (S.QMod i l)
  letI := homLeftB (A := A) (M := M) (S.QMod i qi)
  letI := homLeftB (A := A) (M := M) (S.QMod j qj)
  letI := homRightB (A := A) (M := M) (S.QMod i₁ l)
  letI := homRightK (K := K) (A := A) (M := M) (S.QMod i₁ l)
  haveI := homRightTower (K := K) (A := A) (M := M) (S.QMod i₁ l)
  let d0 : (S.QMod i l →ₗ[A] M) →ₗ[B] (S.QMod i qi →ₗ[A] M) :=
    { toFun := fun f => f.comp π, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let d1 : (S.QMod i qi →ₗ[A] M) →ₗ[B] (S.QMod j qj →ₗ[A] M) :=
    { toFun := fun f => f.comp φ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let d2 : (S.QMod j qj →ₗ[A] M) →ₗ[B] DualR K B (M →ₗ[A] S.QMod i₁ l) :=
    pairMap (K := K) (M := M) μ hμ_smul
  have hd0_inj : Function.Injective d0 := fun f₁ f₂ h => LinearMap.ext fun x => by
    obtain ⟨q, rfl⟩ := hπ_surj x; exact LinearMap.congr_fun h q
  have hex01 : Function.Exact d0 d1 := fun g => by
    constructor
    · intro hg
      have hker_le : LinearMap.ker π ≤ LinearMap.ker g := fun x hx => by
        rw [hker_π, ← hφ_ran] at hx; obtain ⟨y, rfl⟩ := hx
        exact LinearMap.congr_fun hg y
      refine ⟨(Submodule.liftQ (LinearMap.ker π) g hker_le).comp
        (LinearMap.quotKerEquivOfSurjective π hπ_surj).symm.toLinearMap, LinearMap.ext fun q => ?_⟩
      have : (LinearMap.quotKerEquivOfSurjective π hπ_surj).symm (π q) = (LinearMap.ker π).mkQ q := by
        apply (LinearMap.quotKerEquivOfSurjective π hπ_surj).injective
        rw [LinearEquiv.apply_symm_apply]; rfl
      change Submodule.liftQ _ g hker_le ((LinearMap.quotKerEquivOfSurjective π hπ_surj).symm (π q)) = g q
      rw [this]; rfl
    · rintro ⟨f, rfl⟩
      refine LinearMap.ext fun y => ?_
      have : φ y ∈ LinearMap.ker π := by rw [hker_π, ← hφ_ran]; exact ⟨y, rfl⟩
      change f (π (φ y)) = 0
      rw [show π (φ y) = 0 from this, map_zero]
  -- Characterize `ker d2` = `{f | ∀ t, range (eN t ∘ proj t ∘ f) ≤ radPow A l _}`!
  have hker_d2_iff : ∀ f : S.QMod j qj →ₗ[A] M, d2 f = 0 ↔
      ∀ t : Fin r, LinearMap.range ((eN t).toLinearMap.comp ((LinearMap.proj t).comp f)) ≤
        radPow A l (S.QMod (idx t) (len t)) := fun f => by
    constructor
    · intro hf t
      by_contra hnot
      let ft := (eN t).toLinearMap.comp ((LinearMap.proj t).comp f)
      have hlenV := S.uLen_QMod (hlen_le t)
      have hle_ft : uLen K A (LinearMap.range ft) ≤ len t := by
        apply uLen_le_iff (K := K).mpr
        rw [eq_bot_iff]; intro ⟨y, hy⟩ hy'
        have h0 : y ∈ radPow A (len t) (S.QMod (idx t) (len t)) :=
          radPow_map_le (LinearMap.range ft).subtype (len t) ⟨⟨y, hy⟩, hy', rfl⟩
        rw [radPow_quot_eq_bot le_rfl] at h0; exact Subtype.ext h0
      have hreq := eq_radPow_uLen_sub (K := K) (S.uniserial_QMod (idx t) (len t)) (LinearMap.range ft)
      set s₂ := len t - uLen K A (LinearMap.range ft)
      have hft_ran : LinearMap.range ft = radPow A s₂ (S.QMod (idx t) (len t)) := by rwa [hlenV] at hreq
      have hs2_lt_l : s₂ < l := by
        by_contra hge; push Not at hge
        exact hnot (hft_ran ▸ radPow_antitone hge)
      have hs2_lt_b : s₂ < len t := by
        by_contra hge; push Not at hge
        have hbot : radPow A s₂ (S.QMod (idx t) (len t)) = ⊥ := radPow_quot_eq_bot hge
        exact hnot (hft_ran ▸ hbot ▸ bot_le)
      obtain ⟨h2_len, h2_next⟩ := S.cond_of_exact_range (by omega : 1 ≤ qj) hqj_le (hlen_le t) hs2_lt_b hft_ran
      obtain ⟨nt, hnt⟩ := hcyc t
      have ⟨hnt_eq, _⟩ := S.same_cycle_of_path hjc hnt h2_next
      subst hnt_eq
      set s₃ := l - 1 - s₂
      have hs3_next : S.nextIter s₃ i₁ = some (idx t) := by
        obtain ⟨m', hm', hm'c⟩ := S.nextIter_of_inCycle hi₁c s₃
        have hm'_eq : m' = idx t := S.inCycle_nextIter_cancel_right hm'c hnt (by
          have h1 : S.nextIter (s₃ + s₂) i₁ = S.nextIter s₂ m' := by
            rw [S.nextIter_add, hm']; rfl
          rw [show s₃ + s₂ = l - 1 from by omega, hnext_i₁_j] at h1
          exact h1.symm.trans h2_next.symm)
        exact hm'_eq ▸ hm'
      obtain ⟨g₀, hg₀⟩ := S.exists_hom_exact_range (hlen_le t) (by omega : l ≤ S.c i₁)
        (by omega : s₃ < l) (by omega : l - s₃ ≤ len t) hs3_next
      letI := homKMod S (S.QMod j qj) i₁ l
      let μL : (S.QMod j qj →ₗ[A] S.QMod i₁ l) →ₗ[K] K :=
        { toFun := μ
          map_add' := μ.map_add'
          map_smul' := fun c h => by
            change μ (c • h) = c * μ h
            have heq : c • h = { toFun := fun u => algebraMap K A c • h u
                                 map_add' := fun x y => by rw [map_add, smul_add]
                                 map_smul' := fun r x => by rw [map_smul, RingHom.id_apply, smul_smul, smul_smul, Algebra.commutes] } :=
              LinearMap.ext fun u => (algebraMap_smul A c (h u)).symm
            rw [heq]; exact hμ_smul c h }
      have hs_eq : s₂ + s₃ = l - 1 := by omega
      obtain ⟨α, hα⟩ := S.surj_comp_left (μ := μL) (by omega : 1 ≤ qj) hqj_le (hlen_le t)
        (by omega : l ≤ S.c i₁) hnt hs2_lt_b (by omega : s₃ < l) (by omega : s₂ + s₃ < l)
        hft_ran hg₀ (hs_eq ▸ hμ_nz) (hs_eq ▸ hμ_zero)
      let g : M →ₗ[A] S.QMod i₁ l := (g₀.comp α).comp ((eN t).toLinearMap.comp (LinearMap.proj t))
      have h0 : (d2 f : (M →ₗ[A] S.QMod i₁ l) →ₗ[K] K) g = 0 := by rw [hf]; rfl
      exact hα h0
    · intro hle
      refine LinearMap.ext fun g => ?_
      change μ (g.comp f) = 0
      refine hμ_zero (g.comp f) ?_
      have hrange_f : LinearMap.range f ≤ radPow A l M := fun m hm => by
        obtain ⟨u, rfl⟩ := hm
        have hcomp : ∀ t : Fin r, (eN t) (f u t) ∈ radPow A l (S.QMod (idx t) (len t)) :=
          fun t => hle t ⟨u, rfl⟩
        -- Express `f u` as sum of single components, each in `radPow A l M`!
        have hsum : ∑ t : Fin r, LinearMap.single A (fun s => N s) t (f u t) = f u := by
          funext s; rw [Finset.sum_apply, Finset.sum_eq_single s]
          · simp [LinearMap.single_apply]
          · intro t _ hts; simp [LinearMap.single_apply, hts.symm]
          · intro hs; exact absurd (Finset.mem_univ s) hs
        rw [← hsum]
        refine sum_mem fun t _ => ?_
        have := radPow_map_le ((LinearMap.single A (fun s => N s) t).comp (eN t).symm.toLinearMap) l
          ⟨(eN t) (f u t), hcomp t, rfl⟩
        simpa [LinearEquiv.symm_apply_apply] using this
      have h1 : LinearMap.range (g.comp f) ≤ radPow A l (S.QMod i₁ l) := fun _ ⟨u, hu⟩ => by
        rw [← hu]; exact radPow_map_le g l ⟨f u, hrange_f ⟨u, rfl⟩, rfl⟩
      rw [show l - 1 + 1 = l from by omega]
      exact h1
  -- Exactness at `Q_j → M`!
  have hex12 : Function.Exact d1 d2 := fun f => by
    constructor
    · intro hf
      have hle_all := (hker_d2_iff f).mp hf
      -- Factor each component `ft : Q_j → QMod m b` with `range ft ≤ rad^l` through `φ` by downward induction!
      have hfactor_comp : ∀ (t : Fin r),
          ∃ ht : S.QMod i qi →ₗ[A] S.QMod (idx t) (len t),
            ht.comp φ = (eN t).toLinearMap.comp ((LinearMap.proj t).comp f) := fun t => by
        obtain ⟨nt, hnt⟩ := hcyc t
        have hstep : ∀ k : ℕ, ∀ (ft : S.QMod j qj →ₗ[A] S.QMod (idx t) (len t)),
            LinearMap.range ft ≤ radPow A (len t - k) (S.QMod (idx t) (len t)) →
            l ≤ len t - k →
            ∃ ht : S.QMod i qi →ₗ[A] S.QMod (idx t) (len t), ht.comp φ = ft := by
          intro k; induction k with
          | zero =>
            intro ft hft _
            refine ⟨0, LinearMap.ext fun u => ?_⟩
            have hm : ft u ∈ radPow A (len t) (S.QMod (idx t) (len t)) := by
              have := hft ⟨u, rfl⟩; simpa using this
            rw [radPow_quot_eq_bot le_rfl] at hm; exact hm.symm
          | succ k ih =>
            intro ft hft hlk
            set s₂ := len t - (k + 1)
            by_cases hnext_le : LinearMap.range ft ≤ radPow A (s₂ + 1) (S.QMod (idx t) (len t))
            · by_cases hlt_b : len t - k = s₂ + 1
              · exact ih ft (hlt_b ▸ hnext_le) (by omega)
              · exact ih ft (le_trans hnext_le (radPow_antitone (by omega))) (by omega)
            · have hs2_lt_b : s₂ < len t := by
                by_contra hge; push Not at hge
                exact hnext_le (fun _ ⟨u, hu⟩ => by
                  rw [← hu]
                  have := hft ⟨u, rfl⟩
                  rw [radPow_quot_eq_bot hge] at this; rw [this]; exact zero_mem _)
              have hft_ran := S.range_eq_radPow_of_mem_diff (hlen_le t) hs2_lt_b hft hnext_le
              obtain ⟨h2_len, h2_next⟩ := S.cond_of_exact_range (by omega : 1 ≤ qj) hqj_le (hlen_le t) hs2_lt_b hft_ran
              have ⟨hnt_eq, _⟩ := S.same_cycle_of_path hjc hnt h2_next
              subst hnt_eq
              have hnr := hnonrig t n hnt
              have hs1_next : S.nextIter (s₂ - l) (idx t) = some i := by
                obtain ⟨m', hm', hm'c⟩ := S.nextIter_of_inCycle hnt (s₂ - l)
                have hm'_eq : m' = i := S.inCycle_nextIter_cancel_right hm'c hc (by
                  have h1 : S.nextIter (s₂ - l + l) (idx t) = S.nextIter l m' := by
                    rw [S.nextIter_add, hm']; rfl
                  rw [show s₂ - l + l = s₂ from by omega, h2_next] at h1
                  exact h1.symm.trans hj.symm)
                exact hm'_eq ▸ hm'
              have hkup := S.kupisch_iter_cycle hnt (s₂ - l) hs1_next
              obtain ⟨h₀, hh₀_ran⟩ := S.exists_hom_exact_range hqi_le (hlen_le t)
                (by omega : s₂ - l < len t) (by omega : len t - (s₂ - l) ≤ qi) hs1_next
              have hcomp_ran : LinearMap.range (h₀.comp φ) = radPow A s₂ (S.QMod (idx t) (len t)) := by
                rw [LinearMap.range_comp, hφ_ran, radPow_map_eq, hh₀_ran, radPow_smul_radPow (A := A) l (s₂ - l),
                  show l + (s₂ - l) = s₂ from by omega]
              -- Match top maps of `h₀ ∘ φ` and `ft` via `exists_lift_end_QMod`!
              let vft := S.homFiltTopMap (by omega : 1 ≤ qj) hqj_le (hlen_le t) hs2_lt_b h2_next ft hft
              let vh0 := S.homFiltTopMap (by omega : 1 ≤ qj) hqj_le (hlen_le t) hs2_lt_b h2_next (h₀.comp φ) (le_of_eq hcomp_ran)
              have hvft_ne : vft ≠ 0 := fun hz =>
                hnext_le ((S.homFiltTopMap_eq_zero_iff (by omega) hqj_le (hlen_le t) hs2_lt_b h2_next ft hft).mp hz)
              have hvh0_ne : vh0 ≠ 0 := fun hz => by
                have hle := (S.homFiltTopMap_eq_zero_iff (by omega) hqj_le (hlen_le t) hs2_lt_b h2_next (h₀.comp φ) (le_of_eq hcomp_ran)).mp hz
                rw [hcomp_ran] at hle
                have := (radPow_le_iff (K := K) (M := S.QMod (idx t) (len t))
                  (by rw [S.uLen_QMod (hlen_le t)]; omega) (by rw [S.uLen_QMod (hlen_le t)]; omega)).mp hle
                omega
              let eRad := S.qmodRadQuotEquiv hs2_lt_b (hlen_le t) h2_next
              let eft := LinearEquiv.ofBijective vft (LinearMap.bijective_of_ne_zero hvft_ne)
              let eh0 := LinearEquiv.ofBijective vh0 (LinearMap.bijective_of_ne_zero hvh0_ne)
              let uV := eRad.toLinearMap.comp (eft.toLinearMap.comp (eh0.symm.toLinearMap.comp eRad.symm.toLinearMap))
              obtain ⟨α, hα⟩ := S.exists_lift_end_QMod hnt (hlen_le t) hs2_lt_b uV
              have hrem_mem : LinearMap.range (ft - (α.comp h₀).comp φ) ≤ radPow A s₂ (S.QMod (idx t) (len t)) := by
                have h2 : LinearMap.range ((α.comp h₀).comp φ) ≤ radPow A s₂ (S.QMod (idx t) (len t)) := by
                  rintro _ ⟨u, rfl⟩
                  exact radPow_map_le α s₂ ⟨h₀ (φ u), hcomp_ran ▸ ⟨u, rfl⟩, rfl⟩
                exact (homFilt S j qj (idx t) (len t) s₂).sub_mem hft h2
              have hrem_succ : LinearMap.range (ft - (α.comp h₀).comp φ) ≤ radPow A (s₂ + 1) (S.QMod (idx t) (len t)) := by
                refine (S.homFiltTopMap_eq_zero_iff (by omega) hqj_le (hlen_le t) hs2_lt_b h2_next _ hrem_mem).mp ?_
                refine LinearMap.ext fun q => ?_
                obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
                apply eRad.injective
                have h0 := S.homFiltTopMap_apply (by omega : 1 ≤ qj) hqj_le (hlen_le t) hs2_lt_b h2_next (ft - (α.comp h₀).comp φ) hrem_mem x
                have h1 := S.homFiltTopMap_apply (by omega : 1 ≤ qj) hqj_le (hlen_le t) hs2_lt_b h2_next ft hft x
                have h2 := S.homFiltTopMap_apply (by omega : 1 ≤ qj) hqj_le (hlen_le t) hs2_lt_b h2_next (h₀.comp φ) (le_of_eq hcomp_ran) x
                rw [h0, show (0 : S.Top j →ₗ[A] S.Top j) _ = 0 from rfl, map_zero]
                let z : radPow A s₂ (S.QMod (idx t) (len t)) := ⟨h₀ (φ ((radPow A qj (S.P j)).mkQ x)), hcomp_ran ▸ ⟨_, rfl⟩⟩
                have hαz := hα z
                have huV_app : ∀ w, uV w = eRad (eft (eh0.symm (eRad.symm w))) := fun _ => by
                  simp only [uV, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
                have hact : (radPow A 1 (radPow A s₂ (S.QMod (idx t) (len t)))).mkQ
                    ⟨α z.1, radPow_map_le α s₂ ⟨z.1, z.2, rfl⟩⟩ =
                    (radPow A 1 (radPow A s₂ (S.QMod (idx t) (len t)))).mkQ
                    ⟨ft ((radPow A qj (S.P j)).mkQ x), hft ⟨_, rfl⟩⟩ := by
                  rw [hαz, huV_app, show (radPow A 1 (radPow A s₂ (S.QMod (idx t) (len t)))).mkQ z =
                      eRad (eh0 ((radPow A 1 (S.P j)).mkQ x)) from h2.symm,
                    eRad.symm_apply_apply, eh0.symm_apply_apply]
                  exact h1
                have hsub : (radPow A 1 (radPow A s₂ (S.QMod (idx t) (len t)))).mkQ
                    ⟨(ft - (α.comp h₀).comp φ) ((radPow A qj (S.P j)).mkQ x), hrem_mem ⟨_, rfl⟩⟩ =
                    (radPow A 1 (radPow A s₂ (S.QMod (idx t) (len t)))).mkQ
                      ⟨ft ((radPow A qj (S.P j)).mkQ x), hft ⟨_, rfl⟩⟩ -
                    (radPow A 1 (radPow A s₂ (S.QMod (idx t) (len t)))).mkQ
                      ⟨α z.1, radPow_map_le α s₂ ⟨z.1, z.2, rfl⟩⟩ := by
                  rw [← map_sub]; rfl
                rw [hsub, hact, sub_self]
              by_cases hlt_b : len t - k = s₂ + 1
              · obtain ⟨h', hh'⟩ := ih (ft - (α.comp h₀).comp φ) (hlt_b ▸ hrem_succ) (by omega)
                exact ⟨h' + α.comp h₀, LinearMap.ext fun u => by
                  have hu : h' (φ u) = ft u - α (h₀ (φ u)) := LinearMap.congr_fun hh' u
                  change h' (φ u) + α (h₀ (φ u)) = ft u
                  rw [hu]; exact sub_add_cancel _ _⟩
              · obtain ⟨h', hh'⟩ := ih (ft - (α.comp h₀).comp φ)
                  (le_trans hrem_succ (radPow_antitone (by omega))) (by omega)
                exact ⟨h' + α.comp h₀, LinearMap.ext fun u => by
                  have hu : h' (φ u) = ft u - α (h₀ (φ u)) := LinearMap.congr_fun hh' u
                  change h' (φ u) + α (h₀ (φ u)) = ft u
                  rw [hu]; exact sub_add_cancel _ _⟩
        by_cases hlt_l : len t ≤ l
        · refine ⟨0, LinearMap.ext fun u => ?_⟩
          have hm : (eN t) (f u t) ∈ radPow A l (S.QMod (idx t) (len t)) := hle_all t ⟨u, rfl⟩
          rw [radPow_quot_eq_bot hlt_l] at hm
          exact hm.symm
        · exact hstep (len t - l) _ (by rw [Nat.sub_sub_self (by omega : l ≤ len t)]; exact hle_all t)
            (by rw [Nat.sub_sub_self (by omega : l ≤ len t)])
      choose hs hhs using hfactor_comp
      let g : S.QMod i qi →ₗ[A] M :=
        { toFun := fun x t => (eN t).symm (hs t x)
          map_add' := fun x y => funext fun t => by
            change (eN t).symm (hs t (x + y)) = (eN t).symm (hs t x) + (eN t).symm (hs t y)
            rw [map_add, map_add]
          map_smul' := fun r x => funext fun t => by
            change (eN t).symm (hs t (r • x)) = r • (eN t).symm (hs t x)
            rw [map_smul, map_smul] }
      refine ⟨g, LinearMap.ext fun u => funext fun t => ?_⟩
      change (eN t).symm (hs t (φ u)) = f u t
      rw [show hs t (φ u) = (eN t) (f u t) from LinearMap.congr_fun (hhs t) u, (eN t).symm_apply_apply]
    · rintro ⟨g, rfl⟩
      rw [hker_d2_iff]
      intro t _ ⟨u, hu⟩
      rw [← hu]
      have hφu : φ u ∈ radPow A l (S.QMod i qi) := hφ_ran ▸ ⟨u, rfl⟩
      exact radPow_map_le ((eN t).toLinearMap.comp ((LinearMap.proj t).comp g)) l ⟨φ u, hφu, rfl⟩
  -- Surjectivity of `d2` by `K`-dimension count on `Q_j → M` minus `ker d2`!
  have hd2_surj : Function.Surjective d2 := by
    letI := homLeftK (K := K) (N := N) (S.QMod j qj)
    have hleft_fin := finrank_hom_pi_left (K := K) (N := N) S idx len eN j qj (LinearEquiv.refl A _)
    have hright_fin := finrank_hom_pi_right (K := K) (N := N) S idx len eN i₁ l (LinearEquiv.refl A _)
    haveI : Module.Finite K (S.QMod j qj →ₗ[A] M) := hleft_fin.1
    haveI : Module.Finite K (M →ₗ[A] S.QMod i₁ l) := hright_fin.1
    let d2K : (S.QMod j qj →ₗ[A] M) →ₗ[K] DualR K B (M →ₗ[A] S.QMod i₁ l) :=
      { toFun := d2
        map_add' := d2.map_add'
        map_smul' := fun c f => LinearMap.ext fun g => by
          have heq : g.comp (c • f) =
              { toFun := fun u => algebraMap K A c • (g.comp f) u
                map_add' := fun x y => by rw [map_add, smul_add]
                map_smul' := fun r x => by rw [map_smul, RingHom.id_apply, smul_smul, smul_smul, Algebra.commutes] } :=
            LinearMap.ext fun u => g.map_smul (algebraMap K A c) (f u)
          change μ (g.comp (c • f)) = c * μ (g.comp f)
          rw [heq]; exact hμ_smul c (g.comp f) }
    -- `ker d2K ≃ₗ[K] Π t, homFilt S j qj (idx t) (len t) l`!
    letI : ∀ t, Module K (S.QMod j qj →ₗ[A] S.QMod (idx t) (len t)) :=
      fun t => homKMod S (S.QMod j qj) (idx t) (len t)
    haveI : ∀ t, Module.Finite K (S.QMod j qj →ₗ[A] S.QMod (idx t) (len t)) :=
      fun t => finite_k_hom_qmod S j qj (idx t) (len t)
    let eKer : LinearMap.ker d2K ≃ₗ[K] ((t : Fin r) → homFilt S j qj (idx t) (len t) l) :=
      { toFun := fun f t =>
          ⟨(eN t).toLinearMap.comp ((LinearMap.proj t).comp f.1), (hker_d2_iff f.1).mp f.2 t⟩
        invFun := fun g =>
          ⟨{ toFun := fun u t => (eN t).symm ((g t).1 u)
             map_add' := fun u v => funext fun t => by
               change (eN t).symm ((g t).1 (u + v)) = (eN t).symm ((g t).1 u) + (eN t).symm ((g t).1 v)
               rw [map_add, map_add]
             map_smul' := fun r u => funext fun t => by
               change (eN t).symm ((g t).1 (r • u)) = r • (eN t).symm ((g t).1 u)
               rw [map_smul, map_smul] },
           (hker_d2_iff _).mpr fun t => by
             have hmem : ∀ u, (g t).1 u ∈ radPow A l (S.QMod (idx t) (len t)) :=
               fun u => (g t).2 ⟨u, rfl⟩
             rintro _ ⟨u, rfl⟩
             simpa [(eN t).apply_symm_apply] using hmem u⟩
        left_inv := fun f => Subtype.ext (LinearMap.ext fun u => funext fun t => by
          simp [(eN t).symm_apply_apply])
        right_inv := fun g => funext fun t => Subtype.ext (LinearMap.ext fun u => by
          simp [(eN t).apply_symm_apply])
        map_add' := fun f g => funext fun t => Subtype.ext (LinearMap.ext fun u =>
          map_add (eN t) (f.1 u t) (g.1 u t))
        map_smul' := fun c f => funext fun t => Subtype.ext (LinearMap.ext fun u => by
          change (eN t) (algebraMap K A c • f.1 u t) = c • (eN t) (f.1 u t)
          rw [map_smul, algebraMap_smul]) }
    have hfilt_dim : ∀ t : Fin r,
        Module.finrank K (homFilt S j qj (idx t) (len t) l) =
          ((Finset.range (len t)).filter (fun s => l ≤ s ∧ len t - s ≤ qj ∧ S.nextIter s (idx t) = some j)).card *
            Module.finrank K (S.Top j →ₗ[A] S.Top j) := fun t => by
      have hsum : ∀ k, l + k ≤ len t →
          Module.finrank K (homFilt S j qj (idx t) (len t) l) =
            Module.finrank K (homFilt S j qj (idx t) (len t) (l + k)) +
              ((Finset.range (l + k)).filter (fun s => l ≤ s ∧ len t - s ≤ qj ∧ S.nextIter s (idx t) = some j)).card *
                Module.finrank K (S.Top j →ₗ[A] S.Top j) := by
        intro k; induction k with
        | zero =>
          intro _
          have he : (Finset.range l).filter (fun s => l ≤ s ∧ len t - s ≤ qj ∧ S.nextIter s (idx t) = some j) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro s hs ⟨hl, _⟩; exact absurd (Finset.mem_range.mp hs) (by omega)
          rw [add_zero, he, Finset.card_empty, zero_mul, add_zero]
        | succ k ih =>
          intro hk
          have hlt_b : l + k < len t := by omega
          have h1 := ih (by omega)
          have h2 := S.finrank_homFilt_step (by omega : 1 ≤ qj) hqj_le (hlen_le t) hlt_b
          rw [show l + (k + 1) = (l + k) + 1 from by omega, Finset.range_add_one, Finset.filter_insert]
          split_ifs with hcond
          · rw [Finset.card_insert_of_notMem (by simp), add_mul, one_mul]
            rw [if_pos ⟨hcond.2.1, hcond.2.2⟩] at h2; omega
          · have hn : ¬ (len t - (l + k) ≤ qj ∧ S.nextIter (l + k) (idx t) = some j) :=
              fun hc => hcond ⟨by omega, hc.1, hc.2⟩
            rw [if_neg hn, add_zero] at h2; omega
      by_cases hl_le : l ≤ len t
      · have htot := hsum (len t - l) (by omega)
        rw [show l + (len t - l) = len t from by omega, homFilt_eq_bot S _ _ _ _ le_rfl, finrank_bot, zero_add] at htot
        exact htot
      · rw [homFilt_eq_bot S _ _ _ _ (by omega), finrank_bot]
        have he : (Finset.range (len t)).filter (fun s => l ≤ s ∧ len t - s ≤ qj ∧ S.nextIter s (idx t) = some j) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro s hs ⟨hl, _⟩; exact absurd (Finset.mem_range.mp hs) (by omega)
        rw [he, Finset.card_empty, zero_mul]
    haveI : ∀ t : Fin r, Module.Finite K (homFilt S j qj (idx t) (len t) l) :=
      fun t => Module.Finite.of_injective (homFilt S j qj (idx t) (len t) l).subtype Subtype.val_injective
    have hpi_fin : ∀ {α : Type} [Fintype α] (V : α → Type) [∀ a, AddCommGroup (V a)]
        [∀ a, Module K (V a)] [∀ a, Module.Finite K (V a)],
        Module.finrank K ((a : α) → V a) = ∑ a : α, Module.finrank K (V a) := by
      intro α _ V _ _ _
      exact Module.finrank_pi_fintype K
    have hker_dim : Module.finrank K (LinearMap.ker d2K) =
        ∑ t : Fin r,
          ((Finset.range (len t)).filter (fun s => l ≤ s ∧ len t - s ≤ qj ∧ S.nextIter s (idx t) = some j)).card *
            Module.finrank K (S.Top j →ₗ[A] S.Top j) := by
      rw [eKer.finrank_eq, hpi_fin (fun t => homFilt S j qj (idx t) (len t) l)]
      exact Finset.sum_congr rfl fun t _ => hfilt_dim t
    have hrange_dim : Module.finrank K (LinearMap.range d2K) =
        Module.finrank K (DualR K B (M →ₗ[A] S.QMod i₁ l)) := by
      have hrr := LinearMap.finrank_range_add_finrank_ker d2K
      rw [show Module.finrank K (S.QMod j qj →ₗ[A] M) = _ from hleft_fin.2, hker_dim] at hrr
      rw [finrank_dualR_eq (K := K) (B := B),
        show Module.finrank K (M →ₗ[A] S.QMod i₁ l) = _ from hright_fin.2]
      have hsum_eq : ∑ t : Fin r,
            (letI := homKMod S (S.QMod j qj) (idx t) (len t)
             Module.finrank K (S.QMod j qj →ₗ[A] S.QMod (idx t) (len t))) =
          ∑ t : Fin r,
            ((Finset.range (len t)).filter (fun s => l ≤ s ∧ len t - s ≤ qj ∧ S.nextIter s (idx t) = some j)).card *
              Module.finrank K (S.Top j →ₗ[A] S.Top j) +
          ∑ t : Fin r,
            (letI := homKMod S (S.QMod (idx t) (len t)) i₁ l
             Module.finrank K (S.QMod (idx t) (len t) →ₗ[A] S.QMod i₁ l)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        letI := homKMod S (S.QMod j qj) (idx t) (len t)
        letI := homKMod S (S.QMod (idx t) (len t)) i₁ l
        rw [S.finrank_hom_qmod (by omega : 1 ≤ qj) hqj_le (hlen_le t),
          S.finrank_hom_qmod (hlen_pos t) (hlen_le t) (by omega : l ≤ S.c i₁)]
        obtain ⟨nt, hnt⟩ := hcyc t
        by_cases hpath : ∃ s, S.nextIter s (idx t) = some j
        · obtain ⟨s₀, hs₀⟩ := hpath
          have ⟨hnt_eq, _⟩ := S.same_cycle_of_path hjc hnt hs₀
          subst hnt_eq
          have hnr := hnonrig t n hnt
          have hd_eq := S.finrank_topEnd_eq_of_nextIter_symm hnt hs₀
          rw [hd_eq, ← add_mul]; congr 1
          have hpart : (Finset.range (len t)).filter (fun s => len t - s ≤ qj ∧ S.nextIter s (idx t) = some j) =
              (Finset.range (len t)).filter (fun s => l ≤ s ∧ len t - s ≤ qj ∧ S.nextIter s (idx t) = some j) ∪
              (Finset.range (len t)).filter (fun s => s < l ∧ len t - s ≤ qj ∧ S.nextIter s (idx t) = some j) := by
            ext s; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range]
            constructor
            · rintro ⟨h1, h2⟩
              rcases lt_or_ge s l with hlt | hge
              · exact Or.inr ⟨h1, hlt, h2⟩
              · exact Or.inl ⟨h1, hge, h2⟩
            · rintro (⟨h1, _, h2⟩ | ⟨h1, _, h2⟩) <;> exact ⟨h1, h2⟩
          have hdisj : Disjoint
              ((Finset.range (len t)).filter (fun s => l ≤ s ∧ len t - s ≤ qj ∧ S.nextIter s (idx t) = some j))
              ((Finset.range (len t)).filter (fun s => s < l ∧ len t - s ≤ qj ∧ S.nextIter s (idx t) = some j)) := by
            rw [Finset.disjoint_left]
            intro s hs1 hs2
            have h1 := (Finset.mem_filter.mp hs1).2.1
            have h2 := (Finset.mem_filter.mp hs2).2.1
            omega
          rw [hpart, Finset.card_union_of_disjoint hdisj]; congr 1
          refine Finset.card_bij (fun s₂ _ => l - 1 - s₂) ?_ ?_ ?_
          · intro s₂ hs₂
            obtain ⟨hs2_b, hs2_l, _, hs2_n⟩ := Finset.mem_filter.mp hs₂
            have hs2_b' := Finset.mem_range.mp hs2_b
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
            obtain ⟨m', hm', hm'c⟩ := S.nextIter_of_inCycle hi₁c (l - 1 - s₂)
            have hm'_eq : m' = idx t := S.inCycle_nextIter_cancel_right hm'c hnt (by
              have h1 : S.nextIter (l - 1 - s₂ + s₂) i₁ = S.nextIter s₂ m' := by
                rw [S.nextIter_add, hm']; rfl
              rw [show l - 1 - s₂ + s₂ = l - 1 from by omega, hnext_i₁_j] at h1
              exact h1.symm.trans hs2_n.symm)
            exact hm'_eq ▸ hm'
          · intro s₂ hs₂ s₂' hs₂' heq
            have h1 := (Finset.mem_filter.mp hs₂).2.1
            have h2 := (Finset.mem_filter.mp hs₂').2.1
            omega
          · intro s₃ hs₃
            obtain ⟨hs3_l, hs3_b, hs3_n⟩ := Finset.mem_filter.mp hs₃
            have hs3_l' := Finset.mem_range.mp hs3_l
            have hs2_n : S.nextIter (l - 1 - s₃) (idx t) = some j := by
              have h1 : S.nextIter (s₃ + (l - 1 - s₃)) i₁ = S.nextIter (l - 1 - s₃) (idx t) := by
                rw [S.nextIter_add, hs3_n]; rfl
              rw [show s₃ + (l - 1 - s₃) = l - 1 from by omega, hnext_i₁_j] at h1
              exact h1.symm
            have hkup := S.kupisch_iter_cycle hnt (l - 1 - s₃) hs2_n
            exact ⟨l - 1 - s₃, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
              by omega, by omega, hs2_n⟩, by omega⟩
        · push Not at hpath
          have he1 : (Finset.range (len t)).filter (fun s => len t - s ≤ qj ∧ S.nextIter s (idx t) = some j) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro s _ ⟨_, hn⟩; exact hpath s hn
          have he2 : (Finset.range (len t)).filter (fun s => l ≤ s ∧ len t - s ≤ qj ∧ S.nextIter s (idx t) = some j) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro s _ ⟨_, _, hn⟩; exact hpath s hn
          have he3 : (Finset.range l).filter (fun s => l - s ≤ len t ∧ S.nextIter s i₁ = some (idx t)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro s hs ⟨_, hs3_n⟩
            have hs' := Finset.mem_range.mp hs
            have h1 : S.nextIter (s + (l - 1 - s)) i₁ = S.nextIter (l - 1 - s) (idx t) := by
              rw [S.nextIter_add, hs3_n]; rfl
            rw [show s + (l - 1 - s) = l - 1 from by omega, hnext_i₁_j] at h1
            exact hpath (l - 1 - s) h1.symm
          rw [he1, he2, he3]; simp
      omega
    haveI : Module.Finite K (DualR K B (M →ₗ[A] S.QMod i₁ l)) :=
      show Module.Finite K (Module.Dual K (M →ₗ[A] S.QMod i₁ l)) from inferInstance
    have hK_surj : Function.Surjective d2K :=
      LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrange_dim)
    exact hK_surj
  exact ⟨j, i₁, hjc, hcj_ge, hi₁c, hnl, hci₁_ge, d0, d1, d2, hd0_inj, hex01, hex12, hd2_surj⟩

end Pairings

end MO338347

-- ===== MO338347/Main.lean =====
/-!
# Proof of `mo-338347`

Assembles the main theorem `OMA.S_mo_338347.main`:
for any finite-dimensional Nakayama algebra `A` over a field `K` and any complete irredundant
list `N : Fin r → ModuleCat.{0} A` of all finitely generated indecomposable non-rigid left
`A`-modules, `B = Module.End A (Π t, N t)` satisfies `IsAuslanderSolberg B`, i.e.
`InjDimLE B 2 ∧ DomDimGE B 2`.
-/

namespace MO338347

open CategoryTheory CategoryTheory.Limits OMA.S_mo_338347 NakSkel

/-- `NonRigid` is invariant under `A`-linear isomorphism. -/
lemma nonRigid_of_equiv {A X Y : Type} [Ring A] [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] (e : X ≃ₗ[A] Y) (hX : NonRigid A (ModuleCat.of A X)) :
    NonRigid A (ModuleCat.of A Y) := by
  intro hY
  apply hX
  let iso : ModuleCat.of A X ≅ ModuleCat.of A Y := e.toModuleIso
  let eqv : Abelian.Ext.{0} (ModuleCat.of A X) (ModuleCat.of A X) 1 ≃
      Abelian.Ext.{0} (ModuleCat.of A Y) (ModuleCat.of A Y) 1 :=
    { toFun := fun α => (Abelian.Ext.mk₀ iso.inv).comp (α.comp (Abelian.Ext.mk₀ iso.hom) (add_zero 1)) (zero_add 1)
      invFun := fun β => (Abelian.Ext.mk₀ iso.hom).comp (β.comp (Abelian.Ext.mk₀ iso.inv) (add_zero 1)) (zero_add 1)
      left_inv := fun α => by
        dsimp only
        rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.comp_assoc_of_third_deg_zero,
          Abelian.Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Abelian.Ext.comp_mk₀_id,
          ← Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ iso.hom) (Abelian.Ext.mk₀ iso.inv) α
            (zero_add 0) (zero_add 1) (by omega),
          Abelian.Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Abelian.Ext.mk₀_id_comp]
      right_inv := fun β => by
        dsimp only
        rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.comp_assoc_of_third_deg_zero,
          Abelian.Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Abelian.Ext.comp_mk₀_id,
          ← Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ iso.inv) (Abelian.Ext.mk₀ iso.hom) β
            (zero_add 0) (zero_add 1) (by omega),
          Abelian.Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Abelian.Ext.mk₀_id_comp] }
  exact eqv.subsingleton

/-- `PUnit.{1}` is projective and injective over any ring `B`. -/
lemma punit_proj_inj (B : Type) [Ring B] :
    Module.Projective B PUnit.{1} ∧ Module.Injective B PUnit.{1} :=
  ⟨Module.Projective.of_split (0 : PUnit.{1} →ₗ[B] PUnit.{1}) (0 : PUnit.{1} →ₗ[B] PUnit.{1})
    (LinearMap.ext fun _ => rfl),
   ⟨fun _ _ _ _ _ _ _ _ _ => ⟨0, fun _ => rfl⟩⟩⟩

/-- Bundled 4-term exact sequence for a single summand `N t →ₗ[A] M`. -/
structure SummandRes (B : Type) [Ring B] (L : Type) [AddCommGroup L] [Module B L] where
  I0 : Type
  I1 : Type
  I2 : Type
  instAG0 : AddCommGroup I0
  instM0 : Module B I0
  instAG1 : AddCommGroup I1
  instM1 : Module B I1
  instAG2 : AddCommGroup I2
  instM2 : Module B I2
  hP0 : @Module.Projective B _ I0 instAG0.toAddCommMonoid instM0
  hI0 : @Module.Injective B _ I0 instAG0 instM0
  hP1 : @Module.Projective B _ I1 instAG1.toAddCommMonoid instM1
  hI1 : @Module.Injective B _ I1 instAG1 instM1
  hI2 : @Module.Injective B _ I2 instAG2 instM2
  ι : @LinearMap B B _ _ (RingHom.id B) L I0 _ instAG0.toAddCommMonoid _ instM0
  d0 : @LinearMap B B _ _ (RingHom.id B) I0 I1 instAG0.toAddCommMonoid instAG1.toAddCommMonoid instM0 instM1
  d1 : @LinearMap B B _ _ (RingHom.id B) I1 I2 instAG1.toAddCommMonoid instAG2.toAddCommMonoid instM1 instM2
  hι : Function.Injective ι
  he0 : Function.Exact ι d0
  he1 : Function.Exact d0 d1
  hd1 : Function.Surjective d1

theorem main_thm :
    ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A], IsNakayama A →
      ∀ (r : ℕ) (N : Fin r → ModuleCat.{0} A),
        (∀ i, Module.Finite A (N i) ∧ IsIndecomposable A (N i) ∧ NonRigid A (N i)) →
        (∀ i j, Nonempty (N i ≃ₗ[A] N j) → i = j) →
        (∀ X : ModuleCat.{0} A, Module.Finite A X → IsIndecomposable A X → NonRigid A X →
          ∃ i, Nonempty (X ≃ₗ[A] N i)) →
        IsAuslanderSolberg (Module.End A ((i : Fin r) → N i)) := by
  intro K A _ _ _ _ hNak r N hprops _ hcomp
  let M := (i : Fin r) → N i
  let B := Module.End A M
  by_cases htriv : Subsingleton A ∨ r = 0
  · haveI : Subsingleton B := by
      rcases htriv with hA | hr
      · haveI : Subsingleton M := by
          refine ⟨fun x y => funext fun t => ?_⟩
          haveI : Subsingleton A := hA
          have h1 : (1 : A) = 0 := Subsingleton.elim 1 0
          calc x t = (1 : A) • x t := (one_smul A _).symm
            _ = (0 : A) • x t := by rw [h1]
            _ = 0 := zero_smul A _
            _ = (0 : A) • y t := (zero_smul A _).symm
            _ = (1 : A) • y t := by rw [h1]
            _ = y t := one_smul A _
        exact ⟨fun f g => LinearMap.ext fun m => Subsingleton.elim _ _⟩
      · haveI : IsEmpty (Fin r) := hr ▸ inferInstance
        haveI : Subsingleton M := ⟨fun _ _ => funext fun t => isEmptyElim t⟩
        exact ⟨fun f g => LinearMap.ext fun m => Subsingleton.elim _ _⟩
    exact isAuslanderSolberg_of_subsingleton
  push Not at htriv
  haveI : Nontrivial A := htriv.1
  obtain ⟨S⟩ := exists_nakSkel (K := K) (A := A) hNak
  -- Classify each `N t ≃ₗ[A] S.QMod (idx t) (len t)` and extract cycle data.
  have hclass : ∀ t : Fin r, ∃ (i : Fin S.m) (l n : ℕ),
      1 ≤ l ∧ l ≤ S.c i ∧ S.InCycle i n ∧ n ≤ l ∧ l + n ≤ S.c i ∧
      Nonempty (N t ≃ₗ[A] S.QMod i l) := fun t => by
    obtain ⟨hfin, hind, hnr⟩ := hprops t
    haveI : Module.Finite A (N t) := hfin
    have hU : IsUniserial A (N t) := hNak (N t) hfin hind
    obtain ⟨i, l, hl1, hl2, ⟨et⟩⟩ := S.exists_qmod_equiv_of_indec hind hU
    have hnrQ : NonRigid A (ModuleCat.of A (S.QMod i l)) := nonRigid_of_equiv et hnr
    obtain ⟨n, hinc, hnl, hlc⟩ := (S.nonRigid_qmod_iff hl1 hl2).mp hnrQ
    exact ⟨i, l, n, hl1, hl2, hinc, hnl, hlc, ⟨et⟩⟩
  choose idx len cycP hlen_pos hlen_le hcycP hnl hlc heN using hclass
  have hcyc : ∀ t, ∃ n, S.InCycle (idx t) n := fun t => ⟨cycP t, hcycP t⟩
  have hnonrig : ∀ t n, S.InCycle (idx t) n → n ≤ len t ∧ len t + n ≤ S.c (idx t) :=
    fun t n hnt => by
      have heq := S.inCycle_unique hnt (hcycP t)
      subst heq; exact ⟨hnl t, hlc t⟩
  let eN : ∀ t, N t ≃ₗ[A] S.QMod (idx t) (len t) := fun t => Classical.choice (heN t)
  -- Completeness: every non-rigid `QMod i l` appears among `N`.
  have hfind : ∀ (i : Fin S.m) (n l : ℕ), S.InCycle i n → n ≤ l → l + n ≤ S.c i →
      ∃ s : Fin r, Nonempty (S.QMod i l ≃ₗ[A] N s) := fun i n l hc hnl' hlc' => by
    have hl1 : 1 ≤ l := by have := hc.1; omega
    have hl2 : l ≤ S.c i := by omega
    have hnr := (S.nonRigid_qmod_iff hl1 hl2).mpr ⟨n, hc, hnl', hlc'⟩
    exact hcomp (ModuleCat.of A (S.QMod i l)) inferInstance
      (S.isIndecomposable_QMod hl1 hl2) hnr
  -- Every `Hom_A(Q_i, M)` (`i` in a cycle of period `n`, `2n ≤ c_i`) is projective AND injective!
  have hPI_Q : ∀ (i : Fin S.m) (n : ℕ), S.InCycle i n → 2 * n ≤ S.c i →
      letI := homLeftB (A := A) (M := M) (S.QMod i (S.c i - n))
      Module.Projective B (S.QMod i (S.c i - n) →ₗ[A] M) ∧
      Module.Injective B (S.QMod i (S.c i - n) →ₗ[A] M) := fun i n hc h2n => by
    letI := endAlgK (K := K) (A := A) (M := M)
    letI := homLeftB (A := A) (M := M) (S.QMod i (S.c i - n))
    obtain ⟨tQ, ⟨eQ⟩⟩ := hfind i n (S.c i - n) hc (by omega) (by omega)
    have hP : Module.Projective B (S.QMod i (S.c i - n) →ₗ[A] M) :=
      projective_hom_to_M eQ
    have hI : Module.Injective B (S.QMod i (S.c i - n) →ₗ[A] M) := by
      rcases lt_or_eq_of_le h2n with hgt | heq
      · obtain ⟨itop, ilen, htc, hnlR, hlcR, ⟨epair⟩⟩ :=
          dualHomPairing_c_gt S hcyc hlen_pos hlen_le hnonrig eN hc hgt
        letI := homRightB (A := A) (M := M) (S.QMod itop (ilen - n))
        letI := homRightK (K := K) (A := A) (M := M) (S.QMod itop (ilen - n))
        haveI := homRightTower (K := K) (A := A) (M := M) (S.QMod itop (ilen - n))
        obtain ⟨tR, ⟨eR⟩⟩ := hfind itop n (ilen - n) htc hnlR hlcR
        exact injective_of_equiv (injective_dual_hom_from_M (K := K) eR) epair.symm
      · have hci : S.c i - n = n := by omega
        obtain ⟨k, hkc, hnlR, hlcR, ⟨epair⟩⟩ :=
          dualHomPairing_c_eq S hcyc hlen_pos hlen_le hnonrig eN hc heq.symm
        letI := homRightB (A := A) (M := M) (S.QMod k n)
        letI := homRightK (K := K) (A := A) (M := M) (S.QMod k n)
        haveI := homRightTower (K := K) (A := A) (M := M) (S.QMod k n)
        obtain ⟨tR, ⟨eR⟩⟩ := hfind k n n hkc hnlR hlcR
        let eqQ : S.QMod i (S.c i - n) ≃ₗ[A] S.QMod i n :=
          Submodule.quotEquivOfEq _ _ (congrArg (fun m => radPow A m (S.P i)) hci)
        letI := homLeftB (A := A) (M := M) (S.QMod i n)
        let ecast : (S.QMod i (S.c i - n) →ₗ[A] M) ≃ₗ[B] (S.QMod i n →ₗ[A] M) :=
          { toFun := fun f => f.comp eqQ.symm.toLinearMap
            invFun := fun g => g.comp eqQ.toLinearMap
            left_inv := fun f => LinearMap.ext fun x => by simp [eqQ.symm_apply_apply]
            right_inv := fun g => LinearMap.ext fun x => by simp [eqQ.apply_symm_apply]
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact injective_of_equiv (injective_dual_hom_from_M (K := K) eR) (ecast.trans epair).symm
    exact ⟨hP, hI⟩
  -- Build a `SummandRes B (N t →ₗ[A] M)` for every `t : Fin r`.
  letI : ∀ t : Fin r, Module B (N t →ₗ[A] M) := fun t => homLeftB (A := A) (M := M) (N t)
  have hres : ∀ t : Fin r, Nonempty (SummandRes B (N t →ₗ[A] M)) := fun t => by
    letI := endAlgK (K := K) (A := A) (M := M)
    letI := homLeftB (A := A) (M := M) (S.QMod (idx t) (len t))
    let eHom : (N t →ₗ[A] M) ≃ₗ[B] (S.QMod (idx t) (len t) →ₗ[A] M) :=
      { toFun := fun f => f.comp (eN t).symm.toLinearMap
        invFun := fun g => g.comp (eN t).toLinearMap
        left_inv := fun f => LinearMap.ext fun x => by simp [(eN t).symm_apply_apply]
        right_inv := fun g => LinearMap.ext fun q => by simp [(eN t).apply_symm_apply]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rcases lt_or_eq_of_le (hlc t) with hlt | heq
    · obtain ⟨j, i₁, hjc, hcj_ge, hi₁c, hnl₁, hlc₁, d0, d1, d2, hd0, he01, he12, hd2⟩ :=
        four_term_exact_of_lt S hcyc hlen_pos hlen_le hnonrig eN (hcycP t) (hnl t) hlt
      letI := homLeftB (A := A) (M := M) (S.QMod (idx t) (S.c (idx t) - cycP t))
      letI := homLeftB (A := A) (M := M) (S.QMod j (S.c j - cycP t))
      letI := homRightB (A := A) (M := M) (S.QMod i₁ (len t))
      letI := homRightK (K := K) (A := A) (M := M) (S.QMod i₁ (len t))
      haveI := homRightTower (K := K) (A := A) (M := M) (S.QMod i₁ (len t))
      obtain ⟨hP0, hI0⟩ := hPI_Q (idx t) (cycP t) (hcycP t) (by have := hnl t; omega)
      obtain ⟨hP1, hI1⟩ := hPI_Q j (cycP t) hjc (by omega)
      obtain ⟨tτ, ⟨eτ⟩⟩ := hfind i₁ (cycP t) (len t) hi₁c hnl₁ hlc₁
      have hI2 := injective_dual_hom_from_M (K := K) eτ
      exact ⟨⟨S.QMod (idx t) (S.c (idx t) - cycP t) →ₗ[A] M,
        S.QMod j (S.c j - cycP t) →ₗ[A] M,
        DualR K B (M →ₗ[A] S.QMod i₁ (len t)),
        inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        hP0, hI0, hP1, hI1, hI2, d0.comp eHom.toLinearMap, d1, d2,
        hd0.comp eHom.injective,
        fun x => by
          constructor
          · intro hx; obtain ⟨q, hq⟩ := (he01 x).mp hx; exact ⟨eHom.symm q, by simpa using hq⟩
          · rintro ⟨y, rfl⟩; exact (he01 _).mpr ⟨eHom y, rfl⟩,
        he12, hd2⟩⟩
    · have hlen_eq : len t = S.c (idx t) - cycP t := by omega
      letI := homLeftB (A := A) (M := M) (S.QMod (idx t) (S.c (idx t) - cycP t))
      obtain ⟨hP0, hI0⟩ := hPI_Q (idx t) (cycP t) (hcycP t) (by have := hnl t; omega)
      obtain ⟨hP1, hI1⟩ := punit_proj_inj B
      let eqQ : S.QMod (idx t) (len t) ≃ₗ[A] S.QMod (idx t) (S.c (idx t) - cycP t) :=
        Submodule.quotEquivOfEq _ _ (congrArg (fun m => radPow A m (S.P (idx t))) hlen_eq)
      let eEq : (S.QMod (idx t) (len t) →ₗ[A] M) ≃ₗ[B]
          (S.QMod (idx t) (S.c (idx t) - cycP t) →ₗ[A] M) :=
        { toFun := fun f => f.comp eqQ.symm.toLinearMap
          invFun := fun g => g.comp eqQ.toLinearMap
          left_inv := fun f => LinearMap.ext fun x => by simp [eqQ.symm_apply_apply]
          right_inv := fun g => LinearMap.ext fun x => by simp [eqQ.apply_symm_apply]
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let ι := (eHom.trans eEq).toLinearMap
      exact ⟨⟨S.QMod (idx t) (S.c (idx t) - cycP t) →ₗ[A] M,
        PUnit.{1}, PUnit.{1},
        inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        hP0, hI0, hP1, hI1, hI1, ι, 0, 0,
        (eHom.trans eEq).injective,
        fun x => ⟨fun _ => ⟨(eHom.trans eEq).symm x, (eHom.trans eEq).apply_symm_apply x⟩, fun _ => rfl⟩,
        fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩,
        fun _ => ⟨0, rfl⟩⟩⟩
  let R : ∀ t : Fin r, SummandRes B (N t →ₗ[A] M) := fun t => Classical.choice (hres t)
  letI : ∀ t, AddCommGroup (R t).I0 := fun t => (R t).instAG0
  letI : ∀ t, Module B (R t).I0 := fun t => (R t).instM0
  letI : ∀ t, AddCommGroup (R t).I1 := fun t => (R t).instAG1
  letI : ∀ t, Module B (R t).I1 := fun t => (R t).instM1
  letI : ∀ t, AddCommGroup (R t).I2 := fun t => (R t).instAG2
  letI : ∀ t, Module B (R t).I2 := fun t => (R t).instM2
  let I0 := (t : Fin r) → (R t).I0
  let I1 := (t : Fin r) → (R t).I1
  let I2 := (t : Fin r) → (R t).I2
  have hP0_tot : Module.Projective B I0 := projective_pi (fun t => (R t).I0) (fun t => (R t).hP0)
  have hI0_tot : Module.Injective B I0 := injective_pi (fun t => (R t).I0) (fun t => (R t).hI0)
  have hP1_tot : Module.Projective B I1 := projective_pi (fun t => (R t).I1) (fun t => (R t).hP1)
  have hI1_tot : Module.Injective B I1 := injective_pi (fun t => (R t).I1) (fun t => (R t).hI1)
  have hI2_tot : Module.Injective B I2 := injective_pi (fun t => (R t).I2) (fun t => (R t).hI2)
  -- Canonical left `B`-module isomorphism `B ≃ₗ[B] Π t, (N t →ₗ[A] M)`.
  let eB : B ≃ₗ[B] ((t : Fin r) → (N t →ₗ[A] M)) :=
    { toFun := fun b t => b.comp (LinearMap.single A (fun s => N s) t)
      invFun := fun f => ∑ t : Fin r, (f t).comp (LinearMap.proj t)
      left_inv := fun b => LinearMap.ext fun m => by
        change (∑ t : Fin r, (b.comp (LinearMap.single A (fun s => N s) t)).comp (LinearMap.proj t)) m = b m
        simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, ← map_sum]
        congr 1; funext s
        rw [Finset.sum_apply, Finset.sum_eq_single s]
        · rw [LinearMap.single_apply, Pi.single_eq_same]
        · intro t _ hts; rw [LinearMap.single_apply, Pi.single_eq_of_ne hts.symm]
        · intro hs; exact absurd (Finset.mem_univ s) hs
      right_inv := fun f => funext fun t => LinearMap.ext fun x => by
        change (∑ s : Fin r, (f s).comp (LinearMap.proj s)) (LinearMap.single A (fun u => N u) t x) = f t x
        rw [LinearMap.sum_apply, Finset.sum_eq_single t]
        · rw [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply, Pi.single_eq_same]
        · intro s _ hst
          rw [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply]
          rw [show Pi.single (M := fun u => N u) t x s = 0 from
            @Pi.single_eq_of_ne _ (fun u => N u) _ _ t s hst x, map_zero]
        · intro ht; exact absurd (Finset.mem_univ t) ht
      map_add' := fun _ _ => funext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => rfl }
  let ι : B →ₗ[B] I0 :=
    { toFun := fun b t => (R t).ι (eB b t)
      map_add' := fun b₁ b₂ => funext fun t => map_add (R t).ι (eB b₁ t) (eB b₂ t)
      map_smul' := fun a b => funext fun t => (R t).ι.map_smul a (eB b t) }
  let d0 : I0 →ₗ[B] I1 :=
    { toFun := fun x t => (R t).d0 (x t)
      map_add' := fun x y => funext fun t => map_add (R t).d0 (x t) (y t)
      map_smul' := fun a x => funext fun t => (R t).d0.map_smul a (x t) }
  let d1 : I1 →ₗ[B] I2 :=
    { toFun := fun x t => (R t).d1 (x t)
      map_add' := fun x y => funext fun t => map_add (R t).d1 (x t) (y t)
      map_smul' := fun a x => funext fun t => (R t).d1.map_smul a (x t) }
  have hι : Function.Injective ι := fun b₁ b₂ h =>
    eB.injective (funext fun t => (R t).hι (congrFun h t))
  have he0 : Function.Exact ι d0 := fun x => by
    constructor
    · intro hx
      have hex : ∀ t, ∃ y, (R t).ι y = x t := fun t => ((R t).he0 (x t)).mp (congrFun hx t)
      choose y hy using hex
      exact ⟨eB.symm y, funext fun t => by change (R t).ι (eB (eB.symm y) t) = x t; rw [eB.apply_symm_apply, hy t]⟩
    · rintro ⟨b, rfl⟩
      exact funext fun t => ((R t).he0 _).mpr ⟨eB b t, rfl⟩
  have he1 : Function.Exact d0 d1 := fun x => by
    constructor
    · intro hx
      have hex : ∀ t, ∃ y, (R t).d0 y = x t := fun t => ((R t).he1 (x t)).mp (congrFun hx t)
      choose y hy using hex
      exact ⟨y, funext hy⟩
    · rintro ⟨y, rfl⟩
      exact funext fun t => ((R t).he1 _).mpr ⟨y t, rfl⟩
  have hd1 : Function.Surjective d1 := fun z => by
    have hex : ∀ t, ∃ y, (R t).d1 y = z t := fun t => (R t).hd1 (z t)
    choose y hy using hex
    exact ⟨y, funext hy⟩
  refine ⟨injDimLE_two_of_exact_four I0 I1 I2 hI0_tot hI1_tot hI2_tot ι d0 d1 hι he0 he1 hd1, ?_⟩
  let seqObj : ℕ → ModuleCat.{0} B
    | 0 => ModuleCat.of B I0
    | _ + 1 => ModuleCat.of B I1
  let seqD : ∀ j : ℕ, seqObj j →ₗ[B] seqObj (j + 1)
    | 0 => d0
    | _ + 1 => 0
  exact ⟨seqObj, seqD, ι, hι, fun _ => he0, fun j hj => by omega,
    fun j hj => by
      match j with
      | 0 => exact ⟨hP0_tot, hI0_tot⟩
      | 1 => exact ⟨hP1_tot, hI1_tot⟩
      | j + 2 => omega⟩

end MO338347

theorem OMA.solution : type_of% @OMA.S_mo_338347.main :=
  @MO338347.main_thm
