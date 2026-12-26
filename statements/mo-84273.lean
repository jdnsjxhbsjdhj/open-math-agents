import Mathlib

/-!
# Deformations of ordinary p-divisible groups via Grothendieck-Messing: where the splitting argument fails

Source: https://mathoverflow.net/questions/84273

The post gives a false proof that every ordinary p-divisible group G over W(k) is the product of its multiplicative
part and its etale part, and asks for the error. By Messing, the lifts of the special fibre G_0 to W = W(k) are the
lifts L of the Hodge filtration of G_0 inside D = D(G_0)(W). Since G_0 is split, D = M x E with M = D(G_0^m)(W) and
E = D(G_0^et)(W), and the Hodge filtration of G_0 is M / p M. The argument of the post compares the lifts L of G and
L' of the product only through the isomorphisms of L and L' with M (the pull-back to the multiplicative part) and
concludes that L = L' inside D.

This file states the linear algebra of that step. `IsLift p L` says that the projection of L to M is bijective and
that L and M have the same image in D / p D. `main` states, when p is not a zero divisor on E:
1. the graph of p φ is a lift for every linear map φ from M to E;
2. every lift is the graph of p φ for exactly one φ;
3. the lift is the split one M x 0 only for φ = 0;
4. between two lifts there is exactly one isomorphism that commutes with the projections to M (the composite used in
   the post), and it commutes with the inclusions in D only if the two lifts are equal;
5. for W the ring of p-adic integers and M = E = W, the lifts correspond to the elements a of W, and the lift for
   a = 1 is not the split one.
-/

namespace OMA.S_mo_84273

/-- The submodules `L` and `L'` of `D = M × E` have the same image in `D / p D`. -/
def SameModP {W M E : Type} [CommRing W] [AddCommGroup M] [Module W M] [AddCommGroup E] [Module W E]
    (p : W) (L L' : Submodule W (M × E)) : Prop :=
  (∀ x ∈ L, ∃ y ∈ L', ∃ d : M × E, x = y + p • d) ∧ (∀ x ∈ L', ∃ y ∈ L, ∃ d : M × E, x = y + p • d)

/-- `L` is a lift of the Hodge filtration `M / p M` of the split special fibre: the projection of `L` to `M` is
bijective, and `L` and `M × 0` have the same image in `D / p D`. -/
def IsLift {W M E : Type} [CommRing W] [AddCommGroup M] [Module W M] [AddCommGroup E] [Module W E]
    (p : W) (L : Submodule W (M × E)) : Prop :=
  Function.Bijective (fun x : L => (x : M × E).1) ∧ SameModP p L (0 : M →ₗ[W] E).graph

theorem main :
    (∀ (W M E : Type) [CommRing W] [AddCommGroup M] [Module W M] [AddCommGroup E] [Module W E] (p : W),
      (∀ e : E, p • e = 0 → e = 0) →
      -- 1. the graphs of p φ are lifts
      (∀ φ : M →ₗ[W] E, IsLift p (p • φ).graph) ∧
      -- 2. every lift is one of them, for exactly one φ
      (∀ L : Submodule W (M × E), IsLift p L → ∃! φ : M →ₗ[W] E, L = (p • φ).graph) ∧
      -- 3. the split lift is the case φ = 0
      (∀ φ : M →ₗ[W] E, (p • φ).graph = (0 : M →ₗ[W] E).graph ↔ φ = 0) ∧
      -- 4. the comparison isomorphism over M exists and is unique, but it respects the inclusions in D only if L = L'
      (∀ L L' : Submodule W (M × E), IsLift p L → IsLift p L' →
        (∃! e : L ≃ₗ[W] L', ∀ x : L, (e x : M × E).1 = (x : M × E).1) ∧
        ((∃ e : L ≃ₗ[W] L', (∀ x : L, (e x : M × E).1 = (x : M × E).1) ∧
            ∀ x : L, (e x : M × E) = (x : M × E)) ↔ L = L'))) ∧
    -- 5. rank one over the p-adic integers
    (∀ (q : ℕ) [Fact q.Prime],
      (∀ a : PadicInt q, IsLift (q : PadicInt q)
        ((q : PadicInt q) • (a • (LinearMap.id : PadicInt q →ₗ[PadicInt q] PadicInt q))).graph) ∧
      (∀ L : Submodule (PadicInt q) (PadicInt q × PadicInt q), IsLift (q : PadicInt q) L →
        ∃! a : PadicInt q,
          L = ((q : PadicInt q) • (a • (LinearMap.id : PadicInt q →ₗ[PadicInt q] PadicInt q))).graph) ∧
      ((q : PadicInt q) • (LinearMap.id : PadicInt q →ₗ[PadicInt q] PadicInt q)).graph ≠
        (0 : PadicInt q →ₗ[PadicInt q] PadicInt q).graph) := by
  sorry

end OMA.S_mo_84273
