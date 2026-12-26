import Mathlib

/-!
# Expanded degenerations: the torus quotient is etale but not separated, so not finite, over the stack

Source: https://mathoverflow.net/questions/136829
Credit: @Kay0k1

Jun Li's standard family W[n] of expanded degenerations lies over the affine space A^(n+1), and W[n] is pulled back from W → C along
the product map A^(n+1) → A^1 away from the expanded fibres.  The torus (C^*)^n acts on it, and on the base it acts as the group of
all (σ_0, ..., σ_n) in (C^*)^(n+1) with product 1.  The post asks why the map
  M(W[n], Γ)^st / (C^*)^n → M(𝔐, Γ)
is finite, and if the quotient on the left is proper.

main computes the base of this picture and shows that finiteness and properness fail for n ≥ 1.  Let U be the open
set of points of C^(n+1) with at most one zero coordinate.  Over U the fibres of W[n] are not expanded, they are the fibres of W.
The part of the stack 𝔐 of expanded degenerations without expansions is the curve C itself, locally A^1, and the map
U / torus → A^1 is the product of the coordinates.
1. The torus acts freely on U.
2. The map U / torus → A^1 is a surjective local homeomorphism: this is the etale claim.
3. Its fibre over s ≠ 0 is one point, and its fibre over 0 has n + 1 points.
4. In all of C^(n+1) there are 2^(n+1) - 1 orbits over 0, one for each nonempty set of zero coordinates.
5. If n ≥ 1, let M be a space with maps act σ, an equivariant continuous map p to C^(n+1), and an equivariant continuous
   section of p over U.  Then the quotient of M is not separated over A^1.
For 5 take M = M(W[n], Γ)^st.  A family of stable maps to the fibres of W → C, whose member over 0 is a stable map to W_0 which needs
no expansion, pulls back to such a section over U.  A finite map is separated, and so is a proper stack, so in
this case the quotient is not proper and not finite over M(𝔐, Γ).  For M = U this is the statement on the base itself.

Scope: moduli of stable maps and algebraic stacks are not formalized; spaces carry the classical topology.
-/

namespace OMA.S_mo_136829

/-- The equivalence relation of the action of the torus of all σ with product 1. -/
def rel {n : ℕ} {M : Type} (act : (Fin (n + 1) → ℂˣ) → M → M) (x y : M) : Prop :=
  ∃ σ : Fin (n + 1) → ℂˣ, ∏ i, σ i = 1 ∧ y = act σ x

/-- The action on the base C^(n+1). -/
def actBase {n : ℕ} (σ : Fin (n + 1) → ℂˣ) (t : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ := fun i => (σ i : ℂ) * t i

/-- Points with at most one zero coordinate. -/
abbrev U (n : ℕ) : Type := {t : Fin (n + 1) → ℂ // ∀ i j, t i = 0 → t j = 0 → i = j}

/-- The action on U. -/
def actU {n : ℕ} (σ : Fin (n + 1) → ℂˣ) (t : U n) : U n :=
  ⟨actBase σ t.1, fun i j hi hj => t.2 i j (by simpa [actBase] using hi) (by simpa [actBase] using hj)⟩

theorem main :
    ∀ n : ℕ,
      (∀ (σ : Fin (n + 1) → ℂˣ) (t : U n), ∏ i, σ i = 1 → actU σ t = t → σ = 1) ∧
      (∃ q : Quot (rel (actU (n := n))) → ℂ, (∀ t : U n, q (Quot.mk _ t) = ∏ i, t.1 i) ∧
        Function.Surjective q ∧ IsLocalHomeomorph q ∧
        (∀ s ≠ 0, Nat.card (q ⁻¹' {s}) = 1) ∧ Nat.card (q ⁻¹' {0}) = n + 1) ∧
      Nat.card {z : Quot (rel (actBase (n := n))) // ∃ t, z = Quot.mk _ t ∧ ∏ i, t i = 0} = 2 ^ (n + 1) - 1 ∧
      (1 ≤ n → ∀ (M : Type) [TopologicalSpace M] (act : (Fin (n + 1) → ℂˣ) → M → M)
        (p : M → (Fin (n + 1) → ℂ)) (s : U n → M), Continuous p → Continuous s →
        (∀ σ m, ∏ i, σ i = 1 → p (act σ m) = actBase σ (p m)) →
        (∀ σ t, ∏ i, σ i = 1 → s (actU σ t) = act σ (s t)) → (∀ t, p (s t) = t.1) →
        ∀ q : Quot (rel act) → ℂ, (∀ m, q (Quot.mk _ m) = ∏ i, p m i) → ¬ IsSeparatedMap q) := by
  sorry

end OMA.S_mo_136829
