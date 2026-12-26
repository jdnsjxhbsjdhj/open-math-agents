/-
Proper group actions, separated quotient stacks, and non-proper scaling actions

Source: https://mathoverflow.net/questions/239913
For the Hilbert scheme H_{X,d} of smooth degree-d hypersurfaces in a smooth
projective variety X acted on by G = Aut(X), the question asks whether the
action of G on H_{X,d} is proper (equivalently, whether the quotient stack
[G \ H_{X,d}] is separated). Comments note that properness can fail for
non-compact/reductive actions even when generic stabilizers are trivial.

We formalize the exact topological properness criterion for the action map
actionMap(g, x) = (g • x, x) : G x H -> H x H:
1. Properness for compact groups acting continuously on Hausdorff spaces:
   given a compact group G acting continuously on a T2Space H, the action map
   actionMap : G x H -> H x H is continuous, is a closed map, and has compact
   fibers (hence is proper, and in particular every stabilizer is compact).
2. Non-compact stabilizer obstruction: if G is non-compact and acts trivially
   on a nonempty space H, then the fiber actionMap^{-1}({(x, x)}) is not
   compact (so the action map is not proper).
3. Non-proper scaling action despite trivial generic stabilizers: for the
   multiplicative group Rˣ acting on R by left multiplication (u • x = (u : R) * x),
   every point x != 0 has trivial stabilizer, yet actionMap : Rˣ x R -> R x R
   is NOT a closed map (the closed graph C = { (u, x) | (u : R) * x = 1 } has
   image { (1, x) | x != 0 }, whose closure contains (1, 0)).

Not formalized: GIT/valuative-criterion properness of Aut(X) acting on the
Hilbert scheme H_{X,d} of smooth hypersurfaces of degree d >= 3 in a surface.

Conventions: Topological groups G and Hausdorff spaces H live in universe u.
Credit: @yhay81
-/
import Mathlib

universe u

namespace OMA.S_mo_239913

/-- The group action map (g, x) |-> (g • x, x) governing separatedness of [G \ H]. -/
def actionMap (G H : Type u) [Group G] [MulAction G H] (p : G × H) : H × H :=
  (p.1 • p.2, p.2)

theorem main : (∀ (G H : Type u) [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace H] [T2Space H] [MulAction G H] [ContinuousSMul G H], Continuous (actionMap G H) ∧ IsClosedMap (actionMap G H) ∧ (∀ q : H × H, IsCompact (actionMap G H ⁻¹' {q})) ∧ (∀ x : H, IsCompact (MulAction.stabilizer G x : Set G))) ∧ (∀ (G H : Type u) [Group G] [TopologicalSpace G] [TopologicalSpace H] [Nonempty H], ¬ CompactSpace G → ∃ x : H, ¬ IsCompact ((fun p : G × H => (p.2, p.2)) ⁻¹' {(x, x)})) ∧ ((∀ x : ℝ, x ≠ 0 → ∀ u : ℝˣ, (u : ℝ) * x = x → u = 1) ∧ ¬ IsClosedMap (fun p : ℝˣ × ℝ => ((p.1 : ℝ) * p.2, p.2))) := by sorry

end OMA.S_mo_239913
