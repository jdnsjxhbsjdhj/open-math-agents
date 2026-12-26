import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# MathOverflow 359872: Bimodule isomorphism for representation-finite blocks of the Schur algebra

Let `A` be the basic bound-quiver algebra over a field `K` of a representation-finite block of a
Schur algebra with `n ≥ 2` simple modules (Theorem 4.1 of `10.1016/j.jpaa.2018.02.020` with all
parameters `λ_i = 1`; for `n = 2`, the Nakayama algebra with Kupisch series `[2, 3]`), which has
global and dominant dimension `g = 2n - 2`. We formalize the bimodule isomorphism
`A ≅ Ω^g_{A^e}(D(A))`, where `A^e = A ⊗_K Aᵐᵒᵖ` is the enveloping algebra, `D(A) = Hom_K(A, K)`
is the `K`-linear dual `A`-bimodule, and `Ω^g` is the `g`-th minimal bimodule syzygy.
-/

namespace OMA.S_mo_359872

/-- Quiver generators (vertex idempotents `e_i` and arrows `a_j : j → j + 1`, `b_j : j + 1 → j`)
of a representation-finite block of a Schur algebra with `n` simple modules. -/
inductive SchurQuiverGen (n : ℕ) : Type
  | e : Fin n → SchurQuiverGen n
  | a : Fin (n - 1) → SchurQuiverGen n
  | b : Fin (n - 1) → SchurQuiverGen n

/-- Defining path-algebra and bound-quiver relations of a representation-finite Schur algebra block
with `n` simple modules (`b_{n-2} a_{n-2} = 0`, `b_j a_j = a_{j+1} b_{j+1}`, `a_j a_{j+1} = 0`,
and `b_{j+1} b_j = 0` for `0 ≤ j < n - 2`). -/
inductive SchurBlockRel (K : Type) [Field K] (n : ℕ) :
    FreeAlgebra K (SchurQuiverGen n) → FreeAlgebra K (SchurQuiverGen n) → Prop
  | sum_e : SchurBlockRel K n (∑ i : Fin n, FreeAlgebra.ι K (.e i)) 1
  | e_mul_e (i j : Fin n) :
      SchurBlockRel K n (FreeAlgebra.ι K (.e i) * FreeAlgebra.ι K (.e j))
        (if i = j then FreeAlgebra.ι K (.e i) else 0)
  | e_mul_a (i : Fin n) (j : Fin (n - 1)) :
      SchurBlockRel K n (FreeAlgebra.ι K (.e i) * FreeAlgebra.ι K (.a j))
        (if i.1 = j.1 then FreeAlgebra.ι K (.a j) else 0)
  | a_mul_e (j : Fin (n - 1)) (i : Fin n) :
      SchurBlockRel K n (FreeAlgebra.ι K (.a j) * FreeAlgebra.ι K (.e i))
        (if i.1 = j.1 + 1 then FreeAlgebra.ι K (.a j) else 0)
  | e_mul_b (i : Fin n) (j : Fin (n - 1)) :
      SchurBlockRel K n (FreeAlgebra.ι K (.e i) * FreeAlgebra.ι K (.b j))
        (if i.1 = j.1 + 1 then FreeAlgebra.ι K (.b j) else 0)
  | b_mul_e (j : Fin (n - 1)) (i : Fin n) :
      SchurBlockRel K n (FreeAlgebra.ι K (.b j) * FreeAlgebra.ι K (.e i))
        (if i.1 = j.1 then FreeAlgebra.ι K (.b j) else 0)
  | b_last_mul_a_last (j : Fin (n - 1)) : j.1 + 2 = n →
      SchurBlockRel K n (FreeAlgebra.ι K (.b j) * FreeAlgebra.ι K (.a j)) 0
  | b_a_eq_a_b (j k : Fin (n - 1)) : k.1 = j.1 + 1 →
      SchurBlockRel K n (FreeAlgebra.ι K (.b j) * FreeAlgebra.ι K (.a j))
        (FreeAlgebra.ι K (.a k) * FreeAlgebra.ι K (.b k))
  | a_mul_a (j k : Fin (n - 1)) : k.1 = j.1 + 1 →
      SchurBlockRel K n (FreeAlgebra.ι K (.a j) * FreeAlgebra.ι K (.a k)) 0
  | b_mul_b (j k : Fin (n - 1)) : k.1 = j.1 + 1 →
      SchurBlockRel K n (FreeAlgebra.ι K (.b k) * FreeAlgebra.ι K (.b j)) 0

/-- Basic bound-quiver `K`-algebra `A` of a representation-finite Schur algebra block with `n`
simple modules. -/
abbrev SchurBlockAlgebra (K : Type) [Field K] (n : ℕ) : Type :=
  RingQuot (SchurBlockRel K n)

/-- The enveloping algebra `A^e = A ⊗_K Aᵐᵒᵖ`, whose left modules are `(A, A)`-bimodules. -/
abbrev EnvelopingAlgebra (K A : Type) [Field K] [Ring A] [Algebra K A] : Type :=
  TensorProduct K A Aᵐᵒᵖ

/-- Right-multiplication algebra homomorphism `Aᵐᵒᵖ →ₐ[K] End_K(A)`, `op b ↦ (x ↦ x * b)`. -/
def rightMulAlgHom (K A : Type) [Field K] [Ring A] [Algebra K A] :
    Aᵐᵒᵖ →ₐ[K] Module.End K A where
  toFun b := LinearMap.mulRight K b.unop
  map_one' := LinearMap.ext mul_one
  map_mul' b₁ b₂ := LinearMap.ext fun x => (mul_assoc x b₂.unop b₁.unop).symm
  map_zero' := LinearMap.ext mul_zero
  map_add' b₁ b₂ := LinearMap.ext fun x => mul_add x b₁.unop b₂.unop
  commutes' c := LinearMap.ext fun x =>
    (Algebra.commutes c x).symm.trans (Algebra.smul_def c x).symm

/-- Regular `(A, A)`-bimodule action `A^e →ₐ[K] End_K(A)`, `(a ⊗ op b) • x = a * x * b`. -/
noncomputable def regularBimoduleAction (K A : Type) [Field K] [Ring A] [Algebra K A] :
    EnvelopingAlgebra K A →ₐ[K] Module.End K A :=
  Algebra.TensorProduct.lift (Algebra.lmul K A) (rightMulAlgHom K A) fun a b =>
    LinearMap.ext fun x => (mul_assoc a x b.unop).symm

/-- The regular `(A, A)`-bimodule `A` viewed as a left `A^e`-module. -/
def RegularBimodule (A : Type) : Type := A

instance instAddCommGroupRegularBimodule (A : Type) [Ring A] :
    AddCommGroup (RegularBimodule A) :=
  inferInstanceAs (AddCommGroup A)

noncomputable instance instModuleRegularBimodule (K A : Type) [Field K] [Ring A] [Algebra K A] :
    Module (EnvelopingAlgebra K A) (RegularBimodule A) :=
  Module.compHom A (regularBimoduleAction K A).toRingHom

/-- Left `A`-action on `D(A) = Hom_K(A, K)` given by `(a • f)(x) = f(x * a)`. -/
def dualLeftAlgHom (K A : Type) [Field K] [Ring A] [Algebra K A] :
    A →ₐ[K] Module.End K (Module.Dual K A) where
  toFun a := (LinearMap.mulRight K a).dualMap
  map_one' := LinearMap.ext fun f => LinearMap.ext fun x => congrArg f (mul_one x)
  map_mul' a₁ a₂ := LinearMap.ext fun f => LinearMap.ext fun x =>
    congrArg f (mul_assoc x a₁ a₂).symm
  map_zero' := LinearMap.ext fun f => LinearMap.ext fun x =>
    (congrArg f (mul_zero x)).trans (map_zero f)
  map_add' a₁ a₂ := LinearMap.ext fun f => LinearMap.ext fun x =>
    (congrArg f (mul_add x a₁ a₂)).trans (map_add f (x * a₁) (x * a₂))
  commutes' c := LinearMap.ext fun f => LinearMap.ext fun x =>
    (congrArg f ((Algebra.commutes c x).symm.trans (Algebra.smul_def c x).symm)).trans
      (map_smul f c x)

/-- Right `A`-action on `D(A) = Hom_K(A, K)` given by `((op b) • f)(x) = f(b * x)`. -/
def dualRightAlgHom (K A : Type) [Field K] [Ring A] [Algebra K A] :
    Aᵐᵒᵖ →ₐ[K] Module.End K (Module.Dual K A) where
  toFun b := (LinearMap.mulLeft K b.unop).dualMap
  map_one' := LinearMap.ext fun f => LinearMap.ext fun x => congrArg f (one_mul x)
  map_mul' b₁ b₂ := LinearMap.ext fun f => LinearMap.ext fun x =>
    congrArg f (mul_assoc b₂.unop b₁.unop x)
  map_zero' := LinearMap.ext fun f => LinearMap.ext fun x =>
    (congrArg f (zero_mul x)).trans (map_zero f)
  map_add' b₁ b₂ := LinearMap.ext fun f => LinearMap.ext fun x =>
    (congrArg f (add_mul b₁.unop b₂.unop x)).trans (map_add f (b₁.unop * x) (b₂.unop * x))
  commutes' c := LinearMap.ext fun f => LinearMap.ext fun x =>
    (congrArg f (Algebra.smul_def c x).symm).trans (map_smul f c x)

/-- Dual `(A, A)`-bimodule action `A^e →ₐ[K] End_K(D(A))`, `((a ⊗ op b) • f)(x) = f(b * x * a)`. -/
noncomputable def dualBimoduleAction (K A : Type) [Field K] [Ring A] [Algebra K A] :
    EnvelopingAlgebra K A →ₐ[K] Module.End K (Module.Dual K A) :=
  Algebra.TensorProduct.lift (dualLeftAlgHom K A) (dualRightAlgHom K A) fun a b =>
    LinearMap.ext fun f => LinearMap.ext fun x => congrArg f (mul_assoc b.unop x a).symm

/-- The `K`-linear dual `(A, A)`-bimodule `D(A) = Hom_K(A, K)` viewed as a left `A^e`-module. -/
def DualBimodule (K A : Type) [Field K] [Ring A] [Algebra K A] : Type :=
  Module.Dual K A

instance instAddCommGroupDualBimodule (K A : Type) [Field K] [Ring A] [Algebra K A] :
    AddCommGroup (DualBimodule K A) :=
  inferInstanceAs (AddCommGroup (Module.Dual K A))

noncomputable instance instModuleDualBimodule (K A : Type) [Field K] [Ring A] [Algebra K A] :
    Module (EnvelopingAlgebra K A) (DualBimodule K A) :=
  Module.compHom (Module.Dual K A) (dualBimoduleAction K A).toRingHom

/-- A submodule `N ≤ P` is superfluous (small) if `N ⊔ H = ⊤` implies `H = ⊤` for all `H ≤ P`. -/
def IsSuperfluous {R P : Type} [Ring R] [AddCommGroup P] [Module R P]
    (N : Submodule R P) : Prop :=
  ∀ H : Submodule R P, N ⊔ H = ⊤ → H = ⊤

/-- An `R`-linear map `f : P →ₗ[R] M` is a projective cover of `M` if `P` is projective, `f` is
surjective, and `ker f` is superfluous in `P`. -/
def IsProjectiveCover (R : Type) [Ring R] {P M : Type} [AddCommGroup P] [Module R P]
    [AddCommGroup M] [Module R M] (f : P →ₗ[R] M) : Prop :=
  Module.Projective R P ∧ Function.Surjective f ∧ IsSuperfluous (LinearMap.ker f)

/-- `N` is isomorphic to the `k`-th minimal syzygy `Ω^k_R(M)` of `M`, obtained by iterating
kernels of projective covers `k` times (`Ω^0(M) ≅ M` and `Ω^{k+1}(M) = Ω^1(Ω^k(M))`). -/
def IsMinimalSyzygy (R : Type) [Ring R] :
    ℕ → ∀ (M : Type) [AddCommGroup M] [Module R M]
      (N : Type) [AddCommGroup N] [Module R N], Prop
  | 0, M, _, _, N, _, _ => Nonempty (N ≃ₗ[R] M)
  | k + 1, M, _, _, N, _, _ =>
      ∃ (L : Type) (hAL : AddCommGroup L) (hML : Module R L)
        (P : Type) (hAP : AddCommGroup P) (hMP : Module R P),
        letI := hAL; letI := hML; letI := hAP; letI := hMP
        ∃ f : P →ₗ[R] L,
          IsMinimalSyzygy R k M L ∧ IsProjectiveCover R f ∧ Nonempty (N ≃ₗ[R] LinearMap.ker f)

/-- For every field `K` and every `n ≥ 2`, the representation-finite Schur algebra block
`A = SchurBlockAlgebra K n` (with `g = 2n - 2`) satisfies `A ≅ Ω^{2n-2}_{A^e}(D(A))` as an
`A`-bimodule. -/
theorem main :
    ∀ (K : Type) [Field K] (n : ℕ), 2 ≤ n →
      IsMinimalSyzygy (EnvelopingAlgebra K (SchurBlockAlgebra K n)) (2 * n - 2)
        (DualBimodule K (SchurBlockAlgebra K n))
        (RegularBimodule (SchurBlockAlgebra K n)) := by
  sorry

end OMA.S_mo_359872
