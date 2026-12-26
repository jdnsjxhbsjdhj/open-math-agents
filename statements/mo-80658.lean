import Mathlib

/-!
Lusztig perverse sheaves and nilpotent characteristic cycles for the Kronecker quiver (MathOverflow 80658).

The post asks whether Lusztig simple perverse sheaves are the only equivariant
perverse sheaves with nilpotent characteristic cycle (singular support in the
nilpotent variety of the doubled quiver), highlighting the Kronecker quiver Q
with dimension vector (1, 1) as the key non-finite-type example: there are
infinitely many equivariant perverse sheaves, yet Lusztig selects only the
constant sheaf on the 0 representation and the constant sheaf on all reps.

We formalize the exact algebra and geometry of the Kronecker quiver (1, 1)
over any field K:
1. Under the torus action of G = Kˣ × Kˣ on Rep(Q, (1,1)) = K × K given by
   (t1, t2) • (a, b) = ((t2 * t1⁻¹ : Kˣ) * a, (t2 * t1⁻¹ : Kˣ) * b),
   the origin (0, 0) is a fixed point (singleton closed orbit).
2. Two nonzero representations (a, b) and (a', b') lie in the same G-orbit
   iff a * b' = b * a', so the nonzero orbits are parameterized by P^1(K)
   (in particular, the points (1, lam) for lam : K lie in pairwise distinct
   orbits, yielding infinitely many orbits when K is infinite).
3. In the doubled quiver T* Rep(Q, (1,1)) = (K × K) × (K × K), the nilpotent
   variety Lambda (where all length-2 cycles a*a', a*b', b*a', b*b' vanish)
   decomposes exactly as
     ((a, b) = (0, 0)) ∨ ((a', b') = (0, 0)),
   i.e. strictly the union of the conormal bundle to {0} and the zero section
   (conormal bundle to all of K × K).
4. Consequently, for every intermediate orbit (1, lam), its intersection with
   the nilpotent variety has trivial conormal fiber (a', b') = (0, 0), so no
   intermediate orbit contributes a conormal component to Lambda.

Caveat: This formalizes the exact orbit classification and nilpotent doubled-quiver
variety decomposition for the Kronecker quiver at dimension vector (1, 1). It
does not formalize perverse sheaves, microlocal singular support, or higher
dimension vectors / general quivers.
-/
namespace OMA.S_mo_80658

theorem main : ∀ (K : Type) [Field K],
    let act : (Kˣ × Kˣ) → (K × K) → (K × K) :=
      fun t p => (((t.2 * t.1⁻¹ : Kˣ) : K) * p.1, ((t.2 * t.1⁻¹ : Kˣ) : K) * p.2)
    let sameOrbit : (K × K) → (K × K) → Prop := fun p q => ∃ t : Kˣ × Kˣ, act t p = q
    (∀ t : Kˣ × Kˣ, act t (0, 0) = (0, 0)) ∧
    (∀ p q : K × K, p ≠ (0, 0) → q ≠ (0, 0) →
      (sameOrbit p q ↔ p.1 * q.2 = p.2 * q.1)) ∧
    (∀ lam mu : K, sameOrbit (1, lam) (1, mu) ↔ lam = mu) ∧
    (∀ (p q : K × K),
      (p.1 * q.1 = 0 ∧ p.1 * q.2 = 0 ∧ p.2 * q.1 = 0 ∧ p.2 * q.2 = 0) ↔
        (p = (0, 0) ∨ q = (0, 0))) ∧
    (∀ (lam : K) (q : K × K),
      ((1 : K) * q.1 = 0 ∧ (1 : K) * q.2 = 0 ∧ lam * q.1 = 0 ∧ lam * q.2 = 0) ↔
        q = (0, 0)) := by
  sorry

end OMA.S_mo_80658
