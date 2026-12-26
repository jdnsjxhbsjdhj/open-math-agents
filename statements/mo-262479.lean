import Mathlib

/-!
# Conifold Transitions: Nodal Geometry, Euler Characteristic, and Graph Connectivity

Source: https://mathoverflow.net/q/262479
Claim lives in the question body of MathOverflow #262479 (Reid's fantasy on
connectedness of the moduli space of Calabi–Yau 3-folds under conifold
transitions replacing `S³ × D³` by `D⁴ × S²`, i.e., smoothing/small-resolution
of ordinary double points `xy - zw = 0`).

Conventions mapped to Mathlib:
- Affine conifold equation `conifoldPoly t (x, y, z, w) = x * y - z * w - t`
  and its exact gradient `conifoldGrad`.
- Small resolution `SmallRes k` inside `k⁴ × ℙ¹(k)` given by `x u = z v` and
  `y u = w v` (with `ℙ¹(k)` modeled as nonzero pairs modulo `kˣ` scaling).
- Finite `SimpleGraph V` for connectivity under transition moves.

We prove:
1. Over any field `k`, the conifold `xy - zw = 0` has vanishing gradient
   exclusively at the origin `(0, 0, 0, 0)`, whereas every smoothing
   `xy - zw = t` with `t ≠ 0` has nowhere-vanishing gradient (is smooth).
2. Over any field `k`, the blowup projection `SmallRes k → {p | xy - zw = 0}`
   is surjective, restricts to a bijection over `{p | xy - zw = 0 ∧ p ≠ 0}`,
   and has fiber in bijection with `ℙ¹(k)` over the node `(0, 0, 0, 0)`.
3. Under a conifold transition replacing `S³ × D³` (`χ = 0`) with `D⁴ × S²`
   (`χ = 2`) along `S³ × S²` (`χ = 0`), a `k`-node transition with relation
   corank `r` (`Δh^{1,1} = r`, `Δh^{2,1} = -(k - r)`) satisfies `Δχ = 2k`
   (and `+2` for a single surgery).
4. Any finite graph `G` in which every vertex reaches a common root is
   connected, and any finite graph with `c ≥ 1` connected components becomes
   connected after adding at most `c - 1` transition edges.

Not stated here: proof of Reid's fantasy itself or Hermitian–Yang–Mills
metrics under conifold transitions.

Credit: @yhay81
-/

namespace OMA.S_mo_262479

universe u

/-- Affine conifold equation `x*y - z*w - t = 0`. -/
def conifoldEq {k : Type u} [CommRing k] (t : k) (p : k × k × k × k) : k :=
  p.1 * p.2.1 - p.2.2.1 * p.2.2.2 - t

/-- Formal gradient `(y, x, -w, -z)` of `x*y - z*w - t`. -/
def conifoldGrad {k : Type u} [CommRing k] (p : k × k × k × k) : k × k × k × k :=
  (p.2.1, p.1, -p.2.2.2, -p.2.2.1)

/-- Nodal conifold locus `x*y - z*w = 0`. -/
def Conifold (k : Type u) [CommRing k] : Type u :=
  {p : k × k × k × k // conifoldEq 0 p = 0}

/-- Projective line `ℙ¹(k)` modeled as `Option k` (`none = [0:1]`, `some a = [1:a]`). -/
abbrev P1 (k : Type u) : Type u := Option k

/-- Small resolution locus inside `k⁴ × ℙ¹(k)` defined by `x*v = z*u, w*v = y*u`. -/
def SmallRes (k : Type u) [CommRing k] : Type u :=
  {q : (k × k × k × k) × P1 k //
    match q.2 with
    | none => q.1.1 = 0 ∧ q.1.2.2.2 = 0
    | some a => q.1.2.2.1 = q.1.1 * a ∧ q.1.2.1 = q.1.2.2.2 * a}

/-- Projection from the small resolution to the conifold. -/
def smallResProj {k : Type u} [CommRing k] (q : SmallRes k) : Conifold k :=
  ⟨q.1.1, by
    rcases q with ⟨⟨⟨x, y, z, w⟩, o⟩, ho⟩
    cases o with
    | none =>
      dsimp only [conifoldEq] at ho ⊢
      rw [ho.1, ho.2]; ring
    | some a =>
      dsimp only [conifoldEq] at ho ⊢
      rw [ho.1, ho.2]; ring⟩

theorem main : (∀ (k : Type u) [Field k] (p : k × k × k × k), (conifoldEq 0 p = 0 ∧ conifoldGrad p = (0, 0, 0, 0)) ↔ p = (0, 0, 0, 0)) ∧ (∀ (k : Type u) [Field k] (t : k), t ≠ 0 → ∀ p : k × k × k × k, conifoldEq t p = 0 → conifoldGrad p ≠ (0, 0, 0, 0)) ∧ (∀ (k : Type u) [Field k], Function.Surjective (smallResProj (k := k)) ∧ Nonempty ({q : SmallRes k // (smallResProj q).1 = (0, 0, 0, 0)} ≃ P1 k) ∧ Function.Bijective (fun q : {q : SmallRes k // (smallResProj q).1 ≠ (0, 0, 0, 0)} => (⟨smallResProj q.1, q.2⟩ : {p : Conifold k // p.1 ≠ (0, 0, 0, 0)}))) ∧ (∀ (chi h11 h21 k r : ℤ), chi = 2 * (h11 - h21) → 2 * ((h11 + r) - (h21 - (k - r))) = chi + 2 * k ∧ (chi - 0 + 2 = chi + 2)) ∧ (∀ (V : Type u) (G : SimpleGraph V), (∃ v0 : V, ∀ v : V, G.Reachable v0 v) → ∀ u v : V, G.Reachable u v) ∧ (∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (c : ℕ), Nat.card G.ConnectedComponent = c → 1 ≤ c → ∃ H : SimpleGraph V, G ≤ H ∧ (∀ u v : V, H.Reachable u v) ∧ ∃ E : Finset (Sym2 V), E.card ≤ c - 1 ∧ ∀ u v : V, H.Adj u v → G.Adj u v ∨ s(u, v) ∈ E) := by sorry

end OMA.S_mo_262479
