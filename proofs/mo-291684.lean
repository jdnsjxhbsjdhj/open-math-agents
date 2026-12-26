import OMAStatements.S_mo_291684

/-!
# Differences of invariant Euler derivations and their generators

Source: https://mathoverflow.net/questions/291684
Credit: @Kay0k1

The question asks whether the invariant Deligne class of a star product invariant under a Lie
algebra can be computed from invariant local nu-Euler derivations. Main formalizes the algebraic
mechanism behind that construction, in any ring A with a formal parameter nu. A nu-Euler derivation
is an additive derivation E with E(nu) = nu, and an invariance direction is a derivation L with
L(nu) = 0 commuting with the Euler derivations. Then: (1) the difference of two nu-Euler
derivations is a derivation, (2) it is nu-linear, (3) it commutes with L, and (4) whenever
nu times this difference is the inner derivation of an element d, the element L(d) is central.
Point (4) is why the Cech cochain of generators d built from invariant local Euler derivations is
invariant only modulo the centre, which is where the extra invariant (Lie algebra cohomology)
component of the class comes from. Scope: only this ring level mechanism is proved. Star products,
symplectic manifolds, the Deligne class and its invariant refinement are not defined, and the
question whether the class is computed this way is not answered. WEAK to partial fit.
-/

open OMA.S_mo_291684

theorem OMA.solution : type_of% @OMA.S_mo_291684.main := by
  intro A _ ν E₁ E₂ L h1 h2 hL e1 e2 l0 c1 c2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    simp only [AddMonoidHom.sub_apply, h1, h2, sub_mul, mul_sub]
    abel
  · intro a
    simp only [AddMonoidHom.sub_apply, h1, h2, e1, e2, mul_sub]
    abel
  · intro a
    simp only [AddMonoidHom.sub_apply, map_sub, c1, c2]
  · intro d hd a
    have k1 := congrArg L (hd a)
    rw [hL, l0, zero_mul, zero_add, map_sub, c1, c2, hd (L a), map_sub, hL, hL] at k1
    have k3 : L d * a - a * L d
        = (L d * a + d * L a - (L a * d + a * L d)) - (d * L a - L a * d) := by abel
    rw [← k1, sub_self] at k3
    exact sub_eq_zero.mp k3
