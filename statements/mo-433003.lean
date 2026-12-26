import Mathlib

/-!
# A derived version of affine Schur-Weyl duality

Source: https://mathoverflow.net/questions/433003

Affine Schur-Weyl duality gives a fully faithful functor from modules over the affine Hecke algebra
of type A_r to modules over the affine Lie algebra of sl_n, for r < n. The post asks whether it
extends to an embedding of derived categories, that is whether the extension groups agree.

Main treats the first case r = 1 in characteristic zero at q = 1. The affine Hecke algebra of GL_1 is
H = K[T, T^(-1)], the affine side is the loop algebra L of sl_n with n >= 2, and the functor sends M
to M tensor K^n, where p tensor x acts by p on M and by x on K^n. Main proves that the functor is
fully faithful, that Ext^i over H vanishes for i >= 2 on finite-dimensional M, and that on the loop
side H^2(L, End (M tensor K^n)), which is Ext^2 of M tensor K^n with itself over the enveloping
algebra of L, is nonzero for every finite-dimensional M that is not zero. The nonzero class is the
residue cocycle that defines the central extension of the loop algebra, times the identity.
-/

namespace OMA.S_mo_433003

open TensorProduct LieModule.Cohomology

/-- The affine Hecke algebra of GL_1, the ring of Laurent polynomials. -/
abbrev H (K : Type) [Field K] : Type := AddMonoidAlgebra K ℤ

instance (K : Type) [Field K] (n : ℕ) : LieRing (Matrix (Fin n) (Fin n) K) :=
  LieRing.ofAssociativeRing

instance (K : Type) [Field K] (n : ℕ) : LieAlgebra K (Matrix (Fin n) (Fin n) K) :=
  LieAlgebra.ofAssociativeAlgebra

/-- The Lie algebra sl_n. -/
abbrev sl (K : Type) [Field K] (n : ℕ) : LieSubalgebra K (Matrix (Fin n) (Fin n) K) :=
  LieAlgebra.SpecialLinear.sl (Fin n) K

/-- The loop algebra of sl_n. -/
abbrev Loop (K : Type) [Field K] (n : ℕ) : Type := LieAlgebra.loopAlgebra K ℤ (sl K n)

/-- The space M tensor K^n. -/
def SW (K : Type) [Field K] (n : ℕ) (M : Type) [AddCommGroup M] [Module K M] : Type :=
  M ⊗[K] (Fin n → K)

section
variable (K : Type) [Field K] (n : ℕ) (M : Type) [AddCommGroup M] [Module K M]

noncomputable instance : AddCommGroup (SW K n M) := inferInstanceAs (AddCommGroup (M ⊗[K] (Fin n → K)))
noncomputable instance : Module K (SW K n M) := inferInstanceAs (Module K (M ⊗[K] (Fin n → K)))

variable [Module (H K) M] [IsScalarTower K (H K) M]

/-- The action of the loop algebra: p tensor x sends m tensor v to p m tensor x v. -/
noncomputable def act : Loop K n →ₗ[K] SW K n M →ₗ[K] SW K n M :=
  TensorProduct.lift ((TensorProduct.mapBilinear (RingHom.id K) M (Fin n → K) M (Fin n → K)).compl₁₂
    (Algebra.lsmul K K M : H K →ₐ[K] Module.End K M).toLinearMap
    ((Matrix.toLin' : Matrix (Fin n) (Fin n) K ≃ₗ[K] _).toLinearMap ∘ₗ (sl K n).toSubmodule.subtype))

/-- With the action act, the space M tensor K^n is a module over the loop algebra. -/
noncomputable instance : LieRingModule (Loop K n) (SW K n M) where
  bracket x w := act K n M x w
  add_lie x y w := by
    change act K n M (x + y) w = act K n M x w + act K n M y w
    rw [map_add, LinearMap.add_apply]
  lie_add x w w₂ := (act K n M x).map_add w w₂
  leibniz_lie x y w := by
    change act K n M x (act K n M y w) = act K n M ⁅x, y⁆ w + act K n M y (act K n M x w)
    have A : ∀ (x₁ x₂ : Loop K n) (u : SW K n M),
        act K n M (x₁ + x₂) u = act K n M x₁ u + act K n M x₂ u :=
      fun x₁ x₂ u => LinearMap.congr_fun (map_add (act K n M) x₁ x₂) u
    have Z : ∀ u : SW K n M, act K n M 0 u = 0 :=
      fun u => LinearMap.congr_fun (map_zero (act K n M)) u
    induction x using TensorProduct.induction_on with
    | zero =>
      refine (Z _).trans (Eq.symm ?_)
      refine (congrArg₂ (· + ·) ((congrArg (fun t => act K n M t w) (zero_lie y)).trans (Z w))
        ((congrArg (act K n M y) (Z w)).trans (map_zero _))).trans (add_zero 0)
    | add x₁ x₂ h₁ h₂ =>
      refine (A x₁ x₂ _).trans ((congrArg₂ (· + ·) h₁ h₂).trans (Eq.symm ?_))
      refine (congrArg₂ (· + ·)
        ((congrArg (fun t => act K n M t w) (add_lie x₁ x₂ y)).trans (A _ _ w))
        ((congrArg (act K n M y) (A x₁ x₂ w)).trans (map_add _ _ _))).trans ?_
      exact add_add_add_comm _ _ _ _
    | tmul p a =>
      induction y using TensorProduct.induction_on with
      | zero =>
        refine ((congrArg _ (Z w)).trans (map_zero _)).trans (Eq.symm ?_)
        refine (congrArg₂ (· + ·)
          ((congrArg (fun t => act K n M t w) (lie_zero (p ⊗ₜ[K] a : Loop K n))).trans (Z w))
          (Z _)).trans (add_zero 0)
      | add y₁ y₂ h₁ h₂ =>
        refine ((congrArg _ (A y₁ y₂ w)).trans (map_add _ _ _)).trans
          ((congrArg₂ (· + ·) h₁ h₂).trans (Eq.symm ?_))
        refine (congrArg₂ (· + ·)
          ((congrArg (fun t => act K n M t w) (lie_add (p ⊗ₜ[K] a : Loop K n) y₁ y₂)).trans
            (A _ _ w)) (A y₁ y₂ _)).trans ?_
        exact add_add_add_comm _ _ _ _
      | tmul q b =>
        induction w using TensorProduct.induction_on with
        | zero =>
          refine ((congrArg _ (map_zero _)).trans (map_zero _)).trans (Eq.symm ?_)
          exact (congrArg₂ (· + ·) (map_zero _)
            ((congrArg _ (map_zero _)).trans (map_zero _))).trans (add_zero 0)
        | add w₁ w₂ h₁ h₂ =>
          refine ((congrArg _ (map_add _ _ _)).trans (map_add _ _ _)).trans ?_
          refine (congrArg₂ (· + ·) h₁ h₂).trans ?_
          refine Eq.trans ?_ (congrArg₂ (· + ·) (map_add _ _ _).symm
            ((congrArg _ (map_add _ _ _)).trans (map_add _ _ _)).symm)
          exact add_add_add_comm _ _ _ _
        | tmul m v =>
          change ((p • q • m) ⊗ₜ[K] (a.1.mulVec (b.1.mulVec v)) : M ⊗[K] (Fin n → K)) =
            ((p * q) • m) ⊗ₜ[K] ((a.1 * b.1 - b.1 * a.1).mulVec v) +
              (q • p • m) ⊗ₜ[K] (b.1.mulVec (a.1.mulVec v))
          rw [Matrix.sub_mulVec, TensorProduct.tmul_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            smul_smul, smul_smul, mul_comm q p]
          abel

noncomputable instance : LieModule K (Loop K n) (SW K n M) where
  smul_lie t x w := by
    change act K n M (t • x) w = t • act K n M x w
    rw [map_smul, LinearMap.smul_apply]
  lie_smul t x w := (act K n M x).map_smul t w

variable (N : Type) [AddCommGroup N] [Module K N] [Module (H K) N] [IsScalarTower K (H K) N]

/-- The Schur-Weyl functor on morphisms, f goes to f tensor id. -/
noncomputable def swMap (f : M →ₗ[H K] N) : SW K n M →ₗ⁅K, Loop K n⁆ SW K n N :=
  { (LinearMap.rTensor (Fin n → K) (f.restrictScalars K) :
      M ⊗[K] (Fin n → K) →ₗ[K] N ⊗[K] (Fin n → K)) with
    map_lie' := by
      intro x w
      let T : SW K n M →ₗ[K] SW K n N :=
        (LinearMap.rTensor (Fin n → K) (f.restrictScalars K) :
          M ⊗[K] (Fin n → K) →ₗ[K] N ⊗[K] (Fin n → K))
      change T (act K n M x w) = act K n N x (T w)
      induction x using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
      | add x₁ x₂ h₁ h₂ =>
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, h₁, h₂]
      | tmul p a =>
        induction w using TensorProduct.induction_on with
        | zero =>
          exact ((congrArg T (map_zero _)).trans (map_zero T)).trans
            ((congrArg _ (map_zero T)).trans (map_zero _)).symm
        | add w₁ w₂ h₁ h₂ =>
          refine ((congrArg _ (map_add _ _ _)).trans (map_add _ _ _)).trans ?_
          refine (congrArg₂ (· + ·) h₁ h₂).trans ?_
          exact ((congrArg _ (map_add _ _ _)).trans (map_add _ _ _)).symm
        | tmul m v =>
          change (f (p • m)) ⊗ₜ[K] (a.1.mulVec v) = (p • f m) ⊗ₜ[K] (a.1.mulVec v)
          rw [map_smul] }

end

/-- The invariant form trace (x y) on sl_n. -/
def trForm (K : Type) [Field K] (n : ℕ) : LinearMap.BilinForm K (sl K n) :=
  LinearMap.mk₂ K (fun x y => (x.1 * y.1).trace)
    (fun x y z => by
      change ((x.1 + y.1) * z.1).trace = _
      rw [add_mul, Matrix.trace_add])
    (fun c x y => by
      change ((c • x.1) * y.1).trace = _
      rw [smul_mul_assoc, Matrix.trace_smul])
    (fun x y z => by
      change (x.1 * (y.1 + z.1)).trace = _
      rw [mul_add, Matrix.trace_add])
    (fun c x y => by
      change (x.1 * (c • y.1)).trace = _
      rw [mul_smul_comm, Matrix.trace_smul])

theorem main : ∀ (K : Type) [Field K] [CharZero K] (n : ℕ), 2 ≤ n →
    (∀ (M N : Type) [AddCommGroup M] [Module K M] [Module (H K) M] [IsScalarTower K (H K) M]
      [AddCommGroup N] [Module K N] [Module (H K) N] [IsScalarTower K (H K) N],
      Function.Bijective (swMap K n M N)) ∧
    (∀ (M N : Type) [AddCommGroup M] [Module K M] [Module (H K) M] [IsScalarTower K (H K) M]
      [Module.Finite K M] [AddCommGroup N] [Module (H K) N] (i : ℕ), 2 ≤ i →
      Subsingleton (CategoryTheory.Abelian.Ext.{0} (ModuleCat.of (H K) M) (ModuleCat.of (H K) N) i)) ∧
    (∀ (M : Type) [AddCommGroup M] [Module K M] [Module (H K) M] [IsScalarTower K (H K) M]
      [Module.Finite K M] [Nontrivial M],
      ∃ c ∈ twoCocycle K (Loop K n) (SW K n M →ₗ[K] SW K n M),
        (∀ x y, c x y =
          LieAlgebra.LoopAlgebra.residuePairing K ℤ (sl K n) (trForm K n) x y • LinearMap.id) ∧
        c ∉ LinearMap.range (d₁₂ K (Loop K n) (SW K n M →ₗ[K] SW K n M))) := by
  sorry

end OMA.S_mo_433003
