import Mathlib

/- Model computations for D modules on a closed subvariety. Point in the affine line: a module over the Weyl algebra on which the coordinate x acts locally nilpotently is supported at the point, and the forgetful functor is the shriek restriction, computed by the two term complex given by x. Then x is surjective, the module is the free Fourier tail on the kernel of x, and exactness can be tested on the kernels of x, so the heart is detected by the forgetful functor. Arbitrary closed subschemes: the zeroth cohomology of the forgetful functor, the sections annihilated by the ideal, is nonzero for every nonzero supported module. The derived category of a singular subvariety is not constructed. -/
namespace OMA.S_mo_431208

def Supported {k V : Type} [Field k] [AddCommGroup V] [Module k V] (x d : Module.End k V) : Prop :=
  d * x - x * d = 1 ∧ ∀ v, ∃ n : ℕ, (x ^ n) v = 0

theorem main :
    (∀ (k : Type) [Field k] [CharZero k] (V : Type) [AddCommGroup V] [Module k V]
      (x d : Module.End k V), Supported x d →
      Function.Surjective x ∧
      (∃ e : (ℕ →₀ LinearMap.ker x) ≃ₗ[k] V,
        ∀ (n : ℕ) (u : LinearMap.ker x), e (Finsupp.single n u) = (d ^ n) u.1)) ∧
    (∀ (k : Type) [Field k] [CharZero k] (U V W : Type) [AddCommGroup U] [Module k U]
      [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
      (xU dU : Module.End k U) (xV dV : Module.End k V) (xW dW : Module.End k W),
      Supported xU dU → Supported xV dV → Supported xW dW →
      ∀ (f : U →ₗ[k] V) (g : V →ₗ[k] W),
      (∀ u, f (xU u) = xV (f u)) → (∀ u, f (dU u) = dV (f u)) →
      (∀ v, g (xV v) = xW (g v)) → (∀ v, g (dV v) = dW (g v)) → (∀ u, g (f u) = 0) →
      ((∀ v, g v = 0 → ∃ u, f u = v) ↔
        ∀ v, xV v = 0 → g v = 0 → ∃ u, xU u = 0 ∧ f u = v)) ∧
    (∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (s : Finset R),
      (∀ r ∈ s, ∀ m : M, ∃ n : ℕ, r ^ n • m = 0) → (∃ m : M, m ≠ 0) →
      ∃ m : M, m ≠ 0 ∧ ∀ r ∈ Ideal.span (s : Set R), r • m = 0) := by
  sorry

end OMA.S_mo_431208
