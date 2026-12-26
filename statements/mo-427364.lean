import Mathlib

/-!
# Split torus classes span: Manin unimodular symbols connect all cusps

Source: https://mathoverflow.net/questions/427364
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The question asks for the span of homology classes of tori in locally symmetric spaces, and
recalls that for GL_2 the split torus classes (modular symbols) generate. Scope formalized here:
the GL_2 split case over Z. Cusps are coprime integer pairs (a, c) (the fraction a / c, with
(1, 0) infinity); two cusps are adjacent when their determinant is 1 or -1, i.e. when they are
the endpoints of a GL_2(Z)-translate of the split torus geodesic from 0 to infinity.
main proves Manin's continued fraction lemma: every cusp is joined to infinity by a finite chain
of adjacent cusps. Hence every modular symbol is an integral combination of translates of the
split torus class. Higher rank groups and anisotropic tori are not treated.
-/

namespace OMA.S_mo_427364

def adj (p q : ℤ × ℤ) : Prop :=
  p.1 * q.2 - p.2 * q.1 = 1 ∨ p.1 * q.2 - p.2 * q.1 = -1

theorem main :
    ∀ a c : ℤ, IsCoprime a c → Relation.ReflTransGen adj ((1 : ℤ), (0 : ℤ)) (a, c) := by
  sorry

end OMA.S_mo_427364
