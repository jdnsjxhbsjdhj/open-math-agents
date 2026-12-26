import Mathlib

/-!
MO-424596: Cohomology of coherent sheaves on Deligne-Mumford stacks.
Formalizes the local model of a tame Deligne-Mumford stack [Spec A / G] over its
coarse moduli space Spec(A^G), where G is a finite group whose order is invertible
in the base commutative ring R:
1. The Reynolds (averaging) operator is an R-linear idempotent projection onto the
   G-invariants submodule M^G, yielding a direct-sum decomposition M = M^G + ker(rho).
2. The invariants (pushforward) functor (-)^G is exact on G-equivariant short exact
   sequences of R-modules.
3. First group cohomology vanishes: every 1-cocycle c : G -> M satisfying
   c(g * h) = c(g) + g • c(h) is a 1-coboundary c(g) = g • m - m.
-/

namespace OMA.S_mo_424596

/-- The R-submodule of G-invariant elements of a G-module M. -/
def invariantsSubmodule (G R M : Type*) [Group G] [CommRing R]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M] :
    Submodule R M where
  carrier := {m : M | ∀ g : G, g • m = m}
  add_mem' ha hb g := by rw [smul_add, ha g, hb g]
  zero_mem' g := smul_zero g
  smul_mem' r m hm g := by rw [smul_comm, hm g]

/-- The Reynolds (averaging) operator associated to a unit u representing |G| in R. -/
def reynolds (G R M : Type*) [Group G] [Fintype G] [CommRing R]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    (u : Rˣ) : M →ₗ[R] M where
  toFun m := (↑u⁻¹ : R) • ∑ g : G, g • m
  map_add' x y := by
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [RingHom.id_apply]
    have hsum : ∑ g : G, g • (r • x) = r • ∑ g : G, g • x := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      exact smul_comm g r x
    rw [hsum, smul_comm]

theorem main :
    ∀ (G R : Type) [Group G] [Fintype G] [CommRing R]
      (u : Rˣ), (u : R) = (Fintype.card G : R) →
      (∀ (M : Type) [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M],
        let ρ := reynolds G R M u
        (∀ m : M, ρ m ∈ invariantsSubmodule G R M) ∧
        (∀ m : M, m ∈ invariantsSubmodule G R M → ρ m = m) ∧
        (∀ m : M, ρ (ρ m) = ρ m) ∧
        IsCompl (invariantsSubmodule G R M) (LinearMap.ker ρ) ∧
        (∀ c : G → M, (∀ g h : G, c (g * h) = c g + g • c h) →
          ∃ m : M, ∀ g : G, c g = g • m - m)) ∧
      (∀ (A B C : Type)
        [AddCommGroup A] [Module R A] [DistribMulAction G A] [SMulCommClass G R A]
        [AddCommGroup B] [Module R B] [DistribMulAction G B] [SMulCommClass G R B]
        [AddCommGroup C] [Module R C] [DistribMulAction G C] [SMulCommClass G R C]
        (i : A →ₗ[R] B) (p : B →ₗ[R] C),
        (∀ g : G, ∀ a : A, i (g • a) = g • i a) →
        (∀ g : G, ∀ b : B, p (g • b) = g • p b) →
        Function.Injective i →
        Function.Surjective p →
        LinearMap.ker p = LinearMap.range i →
        (∀ c ∈ invariantsSubmodule G R C, ∃ b ∈ invariantsSubmodule G R B, p b = c) ∧
        (∀ b ∈ invariantsSubmodule G R B, p b = 0 →
          ∃ a ∈ invariantsSubmodule G R A, i a = b)) := by
  sorry

end OMA.S_mo_424596
