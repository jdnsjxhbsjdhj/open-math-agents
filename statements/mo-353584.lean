import Mathlib

/-!
# Singularity of complete intersection lying on a plane

Source: https://mathoverflow.net/questions/353584

Let `X` be a very general hypersurface of degree `d ≥ 5` and `Y` be an irreducible cubic
hypersurface in `ℙ³` (over `ℂ`). While any hyperplane section `X ∩ H` of a very general
hypersurface `X` of degree `d ≥ 5` has at most `3` nodes, this problem asks whether the complete
intersection curve `X ∩ Y` can have more than `3` nodes (ordinary double points) lying on a
plane `H ⊂ ℙ³`.

We model hypersurfaces in `ℙ³_ℂ` by nonzero homogeneous polynomials in `ℂ[x₀, x₁, x₂, x₃]`, a
very general degree-`d` hypersurface by the complement of a countable union of proper
Zariski-closed subsets of the projective linear system `|𝒪_{ℙ³}(d)|`, and a node (ordinary double
point, `A₁` singularity) of the complete intersection curve `X ∩ Y = V_+(F, G)` at `[p] ∈ ℙ³(ℂ)`
by its exact Jacobian-Hessian characterization (vanishing of `F` and `G` at `p`, Jacobian rank `1`,
and nondegeneracy of the induced Hessian bilinear form on the `2`-dimensional Zariski tangent plane
`T_{[p]}(X ∩ Y)` modulo `ℂ · p`, equivalently `𝒪̂_{X ∩ Y, [p]} ≅ ℂ[[s, t]] / (s t)`).
-/

namespace OMA.S_mo_353584

/-- Homogeneous polynomials in four variables `x₀, x₁, x₂, x₃` over `ℂ`. -/
abbrev Poly4 : Type := MvPolynomial (Fin 4) ℂ

/-- Degree-`d` monomials in four variables, indexing the coefficients of degree-`d` forms. -/
abbrev DegreeMonomial (d : ℕ) : Type :=
  {m : Fin 4 →₀ ℕ // (m.sum fun _ e => e) = d}

/-- A subset `Z` of nonzero degree-`d` homogeneous forms is the cone over a proper Zariski-closed
subset of `|𝒪_{ℙ³}(d)|` if it is cut out by a family of positive-degree homogeneous polynomials in
the degree-`d` coefficients that do not simultaneously vanish on all degree-`d` forms. -/
def IsProperZariskiClosedInDeg (d : ℕ) (Z : Set Poly4) : Prop :=
  ∃ S : Set (MvPolynomial (DegreeMonomial d) ℂ),
    (∀ Φ ∈ S, ∃ k : ℕ, k ≠ 0 ∧ Φ.IsHomogeneous k) ∧
    (∃ F₀ : Poly4, F₀.IsHomogeneous d ∧ F₀ ≠ 0 ∧
      ∃ Φ ∈ S, MvPolynomial.eval (fun m => MvPolynomial.coeff m.1 F₀) Φ ≠ 0) ∧
    Z = {F : Poly4 | F.IsHomogeneous d ∧ F ≠ 0 ∧
      ∀ Φ ∈ S, MvPolynomial.eval (fun m => MvPolynomial.coeff m.1 F) Φ = 0}

/-- A property `P` holds for a very general hypersurface of degree `d` in `ℙ³_ℂ` if there is a
countable family of proper Zariski-closed subsets of `|𝒪_{ℙ³}(d)|` outside whose union `P` holds
for every nonzero degree-`d` homogeneous polynomial. -/
def HoldsForVeryGeneralHypersurface (d : ℕ) (P : Poly4 → Prop) : Prop :=
  ∃ Z : ℕ → Set Poly4,
    (∀ n : ℕ, IsProperZariskiClosedInDeg d (Z n)) ∧
    ∀ F : Poly4, F.IsHomogeneous d → F ≠ 0 → (∀ n : ℕ, F ∉ Z n) → P F

/-- Two nonzero homogeneous coordinate vectors represent distinct points of `ℙ³(ℂ)`. -/
def ProjDistinct (p q : Fin 4 → ℂ) : Prop :=
  ∀ c : ℂ, p ≠ c • q

/-- The affine cone in `ℂ⁴` over the projective Zariski tangent space of `V_+(F, G)` at `[p]`. -/
def TangentConeAt (F G : Poly4) (p : Fin 4 → ℂ) : Set (Fin 4 → ℂ) :=
  {v : Fin 4 → ℂ |
    (∑ i : Fin 4, MvPolynomial.eval p (MvPolynomial.pderiv i F) * v i) = 0 ∧
    (∑ i : Fin 4, MvPolynomial.eval p (MvPolynomial.pderiv i G) * v i) = 0}

/-- `[p] ∈ ℙ³(ℂ)` is a node (ordinary double point) of the complete intersection curve `V_+(F, G)`:
`p` lies on `V_+(F, G)`, the Jacobian `(dF_p, dG_p)` has rank `1` (so the Zariski tangent space
`TangentConeAt F G p / ℂ · p` is `2`-dimensional), and for every nontrivial linear dependence
`a · dF_p + b · dG_p = 0` the Hessian bilinear form of `a F + b G` restricted to
`TangentConeAt F G p` has radical strictly `ℂ · p`. -/
def IsNodeOfIntersection (F G : Poly4) (p : Fin 4 → ℂ) : Prop :=
  p ≠ 0 ∧
  MvPolynomial.eval p F = 0 ∧
  MvPolynomial.eval p G = 0 ∧
  ((∃ i : Fin 4, MvPolynomial.eval p (MvPolynomial.pderiv i F) ≠ 0) ∨
    (∃ i : Fin 4, MvPolynomial.eval p (MvPolynomial.pderiv i G) ≠ 0)) ∧
  (∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧
    ∀ i : Fin 4,
      a * MvPolynomial.eval p (MvPolynomial.pderiv i F) +
        b * MvPolynomial.eval p (MvPolynomial.pderiv i G) = 0) ∧
  ∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) →
    (∀ i : Fin 4,
      a * MvPolynomial.eval p (MvPolynomial.pderiv i F) +
        b * MvPolynomial.eval p (MvPolynomial.pderiv i G) = 0) →
    ∀ v ∈ TangentConeAt F G p,
      (∀ w ∈ TangentConeAt F G p,
        (∑ i : Fin 4, ∑ j : Fin 4,
          (a * MvPolynomial.eval p (MvPolynomial.pderiv i (MvPolynomial.pderiv j F)) +
            b * MvPolynomial.eval p (MvPolynomial.pderiv i (MvPolynomial.pderiv j G))) *
          v i * w j) = 0) →
      ∃ c : ℂ, v = c • p

/-- There exist an irreducible cubic hypersurface `Y = V_+(G) ⊂ ℙ³_ℂ` not contained in `X = V_+(F)`
and a hyperplane `H = V_+(L) ⊂ ℙ³_ℂ` such that the complete intersection curve `X ∩ Y` has more
than `3` distinct nodes lying on `H`. -/
def HasMoreThanThreeCoplanarNodesWithIrreducibleCubic (F : Poly4) : Prop :=
  ∃ (G L : Poly4) (S : Finset (Fin 4 → ℂ)),
    G.IsHomogeneous 3 ∧
    Irreducible G ∧
    ¬ (G ∣ F) ∧
    L.IsHomogeneous 1 ∧
    L ≠ 0 ∧
    3 < S.card ∧
    (∀ p ∈ S, p ≠ 0 ∧ MvPolynomial.eval p L = 0 ∧ IsNodeOfIntersection F G p) ∧
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → ProjDistinct p q)

theorem main :
    ∀ d : ℕ, 5 ≤ d →
      HoldsForVeryGeneralHypersurface d
        HasMoreThanThreeCoplanarNodesWithIrreducibleCubic := by
  sorry

end OMA.S_mo_353584
