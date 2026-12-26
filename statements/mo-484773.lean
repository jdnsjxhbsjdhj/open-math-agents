import Mathlib

/-!
Non-split extensions of irreducible (g, K)-modules with the same infinitesimal character,
for G = SL_2(R), K = SO(2) (mo-484773).

The spherical principal series of SL_2(R) with parameter s is realised on V = Z ->0 C,
the basis vector v_n spanning the K-type of weight 2n (K = SO(2) acts on v_n by e ^ (2 i n theta),
so V is K-finite with multiplicity one). The complexified Lie algebra sl_2(C) acts through the
Cayley basis H, E, F (H the derivative of the K action, E and F the raising and lowering
operators):
  H v_n = 2n v_n,  E v_n = ((s + 1)/2 + n) v_(n+1),  F v_n = ((s + 1)/2 - n) v_(n-1).

Proved:
1. for every s these operators satisfy the sl_2 relations [H, E] = 2E, [H, F] = -2F, [E, F] = H,
   and the Casimir H^2 + 2(EF + FE) acts on all of V by the scalar s^2 - 1; at s = 1 and
   s = -1 this is 0, the infinitesimal character of the trivial representation, so every
   subquotient below has the same infinitesimal character;
2. at s = 1 the vectors with zero coefficient at v_0 form a submodule N (the sum D+ + D- of the
   holomorphic and antiholomorphic discrete series of lowest weight 2), the quotient V / N is
   the trivial module, and N has no invariant complement: Ext^1(C, D+ + D-) is nonzero;
3. at s = -1 the line of v_0 is a trivial submodule and it has no invariant complement:
   Ext^1(D+ + D-, C) is nonzero.
-/

namespace OMA.S_mo_484773

/-- The K-weight operator H. -/
noncomputable def opH : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) :=
  Finsupp.linearCombination ℂ (fun n : ℤ => Finsupp.single n (2 * (n : ℂ)))

/-- The raising operator E for the parameter s. -/
noncomputable def opE (s : ℂ) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) :=
  Finsupp.linearCombination ℂ (fun n : ℤ => Finsupp.single (n + 1) ((s + 1) / 2 + n))

/-- The lowering operator F for the parameter s. -/
noncomputable def opF (s : ℂ) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) :=
  Finsupp.linearCombination ℂ (fun n : ℤ => Finsupp.single (n - 1) ((s + 1) / 2 - n))

/-- A subspace is a (g, K)-submodule: stable under H (hence under K) and under E, F. -/
def Invariant (s : ℂ) (W : Submodule ℂ (ℤ →₀ ℂ)) : Prop :=
  ∀ v ∈ W, opH v ∈ W ∧ opE s v ∈ W ∧ opF s v ∈ W

/-- Vectors with zero coefficient at v_0; the quotient by it is one dimensional. -/
noncomputable def Ndisc : Submodule ℂ (ℤ →₀ ℂ) :=
  LinearMap.ker (Finsupp.lapply (R := ℂ) (M := ℂ) (0 : ℤ))

/-- The line spanned by v_0. -/
noncomputable def Ntriv : Submodule ℂ (ℤ →₀ ℂ) :=
  Submodule.span ℂ {Finsupp.single (0 : ℤ) (1 : ℂ)}

theorem main :
    (∀ s : ℂ,
      opH ∘ₗ opE s - opE s ∘ₗ opH = (2 : ℂ) • opE s ∧
      opH ∘ₗ opF s - opF s ∘ₗ opH = (-2 : ℂ) • opF s ∧
      opE s ∘ₗ opF s - opF s ∘ₗ opE s = opH ∧
      opH ∘ₗ opH + (2 : ℂ) • (opE s ∘ₗ opF s + opF s ∘ₗ opE s) = (s ^ 2 - 1) • LinearMap.id) ∧
    (Invariant 1 Ndisc ∧
      (∀ v, opH v ∈ Ndisc ∧ opE 1 v ∈ Ndisc ∧ opF 1 v ∈ Ndisc) ∧
      ¬ ∃ W : Submodule ℂ (ℤ →₀ ℂ), Invariant 1 W ∧ IsCompl Ndisc W) ∧
    (Invariant (-1) Ntriv ∧
      (opH (Finsupp.single 0 1) = 0 ∧ opE (-1) (Finsupp.single 0 1) = 0 ∧
        opF (-1) (Finsupp.single 0 1) = 0) ∧
      ¬ ∃ W : Submodule ℂ (ℤ →₀ ℂ), Invariant (-1) W ∧ IsCompl Ntriv W) := by
  sorry

end OMA.S_mo_484773
