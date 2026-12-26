import Mathlib

/- Sheaf Euler characteristic of cyclic quotients. In characteristic zero the cohomology of the structure sheaf of T mod Z_n is the invariant part of the cohomology of T. For a finite group acting on the three cohomology spaces of a surface this gives the Lefschetz formula |G| chi(quotient) = chi(T) + sum over nontrivial g of L(g), so the proposed inequality chi(T) >= n chi(S) is false: with H1 = H2 = 0 and trivial H0 (for example the projective plane with a cyclic action and rational quotient) chi(T) = chi(S) = 1 < n. The geometric identification of quotient cohomology with invariants is not formalized. -/
namespace OMA.S_mo_68857

/-- Alternating sum of dimensions of the invariants in the cohomology of a surface. -/
noncomputable def chiInv {G V0 V1 V2 : Type} [Group G]
    [AddCommGroup V0] [Module ℂ V0] [AddCommGroup V1] [Module ℂ V1] [AddCommGroup V2] [Module ℂ V2]
    (ρ0 : Representation ℂ G V0) (ρ1 : Representation ℂ G V1) (ρ2 : Representation ℂ G V2) : ℤ :=
  (Module.finrank ℂ ρ0.invariants : ℤ) - Module.finrank ℂ ρ1.invariants
    + Module.finrank ℂ ρ2.invariants

/-- Holomorphic Lefschetz number of `g`. -/
noncomputable def lef {G V0 V1 V2 : Type} [Group G]
    [AddCommGroup V0] [Module ℂ V0] [AddCommGroup V1] [Module ℂ V1] [AddCommGroup V2] [Module ℂ V2]
    (ρ0 : Representation ℂ G V0) (ρ1 : Representation ℂ G V1) (ρ2 : Representation ℂ G V2)
    (g : G) : ℂ :=
  LinearMap.trace ℂ V0 (ρ0 g) - LinearMap.trace ℂ V1 (ρ1 g) + LinearMap.trace ℂ V2 (ρ2 g)

theorem main : (∀ (G V0 V1 V2 : Type) [Group G] [Fintype G]
      [AddCommGroup V0] [Module ℂ V0] [FiniteDimensional ℂ V0]
      [AddCommGroup V1] [Module ℂ V1] [FiniteDimensional ℂ V1]
      [AddCommGroup V2] [Module ℂ V2] [FiniteDimensional ℂ V2]
      (ρ0 : Representation ℂ G V0) (ρ1 : Representation ℂ G V1) (ρ2 : Representation ℂ G V2),
      (Fintype.card G : ℂ) * (chiInv ρ0 ρ1 ρ2 : ℂ) = ∑ g : G, lef ρ0 ρ1 ρ2 g) ∧
    (∀ n : ℕ, 2 ≤ n →
      let G := Multiplicative (ZMod n)
      let ρ0 : Representation ℂ G ℂ := 1
      let ρ : Representation ℂ G (Fin 0 → ℂ) := 1
      chiInv ρ0 ρ ρ = 1 ∧
      (Module.finrank ℂ ℂ : ℤ) - Module.finrank ℂ (Fin 0 → ℂ) + Module.finrank ℂ (Fin 0 → ℂ) = 1 ∧
      ¬ ((n : ℤ) * chiInv ρ0 ρ ρ ≤ 1)) := by
  sorry

end OMA.S_mo_68857
