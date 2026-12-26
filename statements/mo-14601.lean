import Mathlib

/- Serre intersection multiplicity with a Cartier divisor f, computed directly from commutative algebra (mo-14601). For f a non-zero-divisor on the ambient ring, Tor_0(R/f, M) = M/fM and Tor_1(R/f, M) = M[f], so Serre's alternating length is len(M/fM) - len(M[f]). The theorem proves, without moving lemmas or deformation to the normal cone: (1) additivity of this difference in short exact sequences of modules, (2) its vanishing on modules of finite length, (3) additivity in the divisor, e(fg) = e(f) + e(g). All identities are written without subtraction and hold in the extended natural numbers. The comparison with the K-cohomology product is not formalized. -/
namespace OMA.S_mo_14601

/-- Length of M[f], the first Tor of R/f and M. -/
noncomputable def tor1 (R : Type) [CommRing R] (f : R) (M : Type) [AddCommGroup M] [Module R M] : ℕ∞ :=
  Module.length R (LinearMap.ker (LinearMap.lsmul R M f))

/-- Length of M/fM, the zeroth Tor of R/f and M. -/
noncomputable def tor0 (R : Type) [CommRing R] (f : R) (M : Type) [AddCommGroup M] [Module R M] : ℕ∞ :=
  Module.length R (M ⧸ LinearMap.range (LinearMap.lsmul R M f))

theorem main :
    ∀ (R : Type) [CommRing R],
      (∀ (f : R) (M' M M'' : Type) [AddCommGroup M'] [Module R M'] [AddCommGroup M] [Module R M]
          [AddCommGroup M''] [Module R M''] (i : M' →ₗ[R] M) (p : M →ₗ[R] M''),
          Function.Injective i → Function.Exact i p → Function.Surjective p →
          tor0 R f M + (tor1 R f M' + tor1 R f M'') = tor1 R f M + (tor0 R f M' + tor0 R f M'')) ∧
      (∀ (f : R) (M : Type) [AddCommGroup M] [Module R M],
          IsFiniteLength R M → tor0 R f M = tor1 R f M) ∧
      (∀ (f g : R) (M : Type) [AddCommGroup M] [Module R M],
          tor0 R (f * g) M + (tor1 R f M + tor1 R g M) = tor1 R (f * g) M + (tor0 R f M + tor0 R g M)) := by
  sorry

end OMA.S_mo_14601
