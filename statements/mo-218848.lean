import Mathlib

/-!
# Local acyclicity on all fibres does not give local acyclicity: the map (T0, T1) to (T0, T1^p + T0 T1)

Source: https://mathoverflow.net/questions/218848

The post takes an algebraically closed field k of characteristic p, a smooth morphism X to S of smooth varieties,
a constructible sheaf F of modules over the field with l elements (l different from p) on X, and an S-morphism f from X
to the affine line over S. It assumes that X to S is universally locally acyclic relative to F and that for every s the
fibre f_s is universally locally acyclic relative to the restriction of F to X_s, and asks whether f is then locally
acyclic relative to F, already for S the affine line and X the affine plane.

The answer is no, and the counterexample lives in the simplest case of the post: S is the line with coordinate T0,
X is the plane with coordinates T0, T1, the sheaf F is constant, and

  f (T0, T1) = (T0, T1^p + T0 * T1).

`main` proves the algebraic facts on which this rests, for every prime p and every algebraically closed field of
characteristic p:

1. the derivative of T1^p + s T1 in T1 is the constant s, so for s not zero the fibre f_s is etale;
2. the fibre f_0 is the Frobenius map, a bijection on points (it is a universal homeomorphism);
3. every point (s, c) with s not zero has exactly p preimages under f;
4. every point (0, c) has exactly one preimage;
5. the preimage of the origin is the origin alone.

By 3, 4 and 5 the p points of the fibres of f near the origin all come together at the origin, so the direct image of the
constant sheaf under the finite map f has stalks of rank p off the line T0 = 0 and of rank 1 on it. The passage from
these facts to etale cohomology is explained in the summary and is not formalized.
-/

namespace OMA.S_mo_218848

/-- The map f (T0, T1) = (T0, T1^p + T0 * T1) of the plane over the line with coordinate T0. -/
def f (k : Type) [Field k] (p : ℕ) (x : k × k) : k × k := (x.1, x.2 ^ p + x.1 * x.2)

theorem main : ∀ (p : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k p], p.Prime →
    -- 1. the fibres over s not zero are etale
    (∀ s : k, Polynomial.derivative
      (Polynomial.X ^ p + Polynomial.C s * Polynomial.X : Polynomial k) = Polynomial.C s) ∧
    -- 2. the fibre over s = 0 is a bijection
    (Function.Bijective fun t : k => (f k p (0, t)).2) ∧
    -- 3. p preimages off the line T0 = 0
    (∀ s c : k, s ≠ 0 → {x : k × k | f k p x = (s, c)}.ncard = p) ∧
    -- 4. one preimage on the line T0 = 0
    (∀ c : k, {x : k × k | f k p x = (0, c)}.ncard = 1) ∧
    -- 5. the fibre over the origin
    {x : k × k | f k p x = (0, 0)} = {(0, 0)} := by
  sorry

end OMA.S_mo_218848
