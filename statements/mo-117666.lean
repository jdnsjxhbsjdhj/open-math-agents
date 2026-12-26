import Mathlib

/-!
# Contracting a rational curve and getting a non-projective surface

Source: https://mathoverflow.net/questions/117666

Classical example (Hironaka type, for a rational curve). Let C be the cuspidal cubic
y^2 z = x^3 in P^2. Its points other than the cusp [0 : 0 : 1] are exactly [t : 1 : t^3].
Blow up n >= 10 distinct points p_i = [t_i : 1 : t_i^3] of the smooth locus. The proper
transform C' is a rational curve with C'^2 = 9 - n < 0, so it contracts analytically
(Grauert); resolving the cusp, C' is replaced by a tree of four smooth rational curves.
The contraction is projective only if there is an effective curve D disjoint from C' with
D^2 > 0; pushed to P^2, D is a plane curve G = 0 of some degree m >= 1, not through the cusp,
meeting C only at the p_i, with multiplicity a_i at p_i, i.e. with
G(t, 1, t^3) = c * prod (t - t_i)^(a_i).

main proves the plane curve side of this criterion (Abel theorem for the cuspidal cubic,
Pic^0 = additive group):
1. the parametrization of the smooth locus;
2. for G homogeneous of degree m >= 1, G(t, 1, t^3) has degree at most 3m, its t^(3m)
   coefficient is G(0, 0, 1), and its t^(3m - 1) coefficient vanishes;
3. conversely every polynomial of degree at most 3m without t^(3m - 1) term is G(t, 1, t^3)
   for a form G of degree m;
4. a degree m curve not through the cusp cuts C exactly in the points with parameters s
   (with multiplicity) only if card s = 3m and sum s = 0, and every such s is cut out;
5. hence over the complex numbers, points with positive real parameters t_i are never cut
   out by such a curve: the contraction is not projective, while for parameters such as
   1, -1, 2, -2, ..., 6, -6 the same numerical configuration is cut out by a quartic.
-/

namespace OMA.S_mo_117666

open Polynomial

/-- The restriction G(t, 1, t^3) of a ternary form to the cuspidal cubic y^2 z = x^3. -/
noncomputable def restrictCusp {K : Type} [Field K] (G : MvPolynomial (Fin 3) K) : K[X] :=
  MvPolynomial.aeval ![X, 1, X ^ 3] G

/-- The value of a ternary form at the cusp [0 : 0 : 1]. -/
noncomputable def atCusp {K : Type} [Field K] (G : MvPolynomial (Fin 3) K) : K :=
  MvPolynomial.eval ![0, 0, 1] G

/-- The monic polynomial with roots the parameters in s, counted with multiplicity. -/
noncomputable def rootPoly {K : Type} [Field K] (s : Multiset K) : K[X] :=
  (s.map fun t => X - C t).prod

theorem main :
    -- 1. the smooth locus of y^2 z = x^3 is parametrized by [t : 1 : t^3]
    (∀ (K : Type) [Field K] (x y z : K), y ^ 2 * z = x ^ 3 →
      (y = 0 → x = 0) ∧ (y ≠ 0 → ∃ t : K, x = y * t ∧ z = y * t ^ 3)) ∧
    (∀ (K : Type) [Field K] (G : MvPolynomial (Fin 3) K) (t : K),
      (restrictCusp G).eval t = MvPolynomial.eval ![t, 1, t ^ 3] G) ∧
    -- 2. shape of the restriction of a form of degree m
    (∀ (K : Type) [Field K] (m : ℕ) (G : MvPolynomial (Fin 3) K), 1 ≤ m →
      G.IsHomogeneous m →
      (restrictCusp G).natDegree ≤ 3 * m ∧ (restrictCusp G).coeff (3 * m) = atCusp G ∧
        (restrictCusp G).coeff (3 * m - 1) = 0) ∧
    -- 3. every admissible polynomial is a restriction
    (∀ (K : Type) [Field K] (m : ℕ) (g : K[X]), 1 ≤ m → g.natDegree ≤ 3 * m →
      g.coeff (3 * m - 1) = 0 →
      ∃ G : MvPolynomial (Fin 3) K, G.IsHomogeneous m ∧ restrictCusp G = g) ∧
    -- 4. Abel theorem: which divisors of the smooth locus are cut out by degree m curves
    (∀ (K : Type) [Field K] (m : ℕ) (G : MvPolynomial (Fin 3) K) (c : K) (s : Multiset K),
      1 ≤ m → G.IsHomogeneous m → atCusp G ≠ 0 → c ≠ 0 →
      restrictCusp G = C c * rootPoly s → Multiset.card s = 3 * m ∧ s.sum = 0) ∧
    (∀ (K : Type) [Field K] (m : ℕ) (s : Multiset K), 1 ≤ m → Multiset.card s = 3 * m →
      s.sum = 0 →
      ∃ G : MvPolynomial (Fin 3) K, G.IsHomogeneous m ∧ atCusp G = 1 ∧
        restrictCusp G = rootPoly s) ∧
    -- 5. positive real parameters: no curve D disjoint from C', the obstruction to projectivity
    (∀ (s : Multiset ℝ), (∀ t ∈ s, 0 < t) → ∀ (m : ℕ) (G : MvPolynomial (Fin 3) ℂ) (c : ℂ),
      1 ≤ m → G.IsHomogeneous m → atCusp G ≠ 0 → c ≠ 0 →
      restrictCusp G ≠ C c * rootPoly (s.map Complex.ofReal)) ∧
    -- the twelve parameters 1, -1, ..., 6, -6 are cut out by a quartic not through the cusp
    (∃ G : MvPolynomial (Fin 3) ℂ, G.IsHomogeneous 4 ∧ atCusp G = 1 ∧
      restrictCusp G = rootPoly (([1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6] : List ℂ) :
        Multiset ℂ)) := by
  sorry

end OMA.S_mo_117666
