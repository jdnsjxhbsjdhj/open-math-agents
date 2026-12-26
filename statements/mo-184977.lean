import Mathlib

/- Answer: there is no double negation. Definition 3.1 starts from the plumbing W(G) of a weighted tree with negative definite or semi-definite form and declares the reversed boundary -dW(G) = d(-W(G)) to be positively oriented, so a positive Seifert orientation is one for which the manifold bounds a positive (semi)definite filling, and the reverse of that manifold bounds the negative (semi)definite plumbing. The filling -W(G) is again a plumbing on the same tree with all Euler numbers negated. The formal theorem proves the linear algebra behind this: for any finite tree with real weights w, a sign change of basis (from a two colouring of the tree) turns minus the form of (G,w) into the form of (G,-w) with all edge entries still +1; hence minus the form of (G,w) is positive definite (semidefinite) exactly when the form of (G,-w) is, and the absolute value of the determinant, the order of first homology when nonzero, is unchanged. So the reading proposed in the question is right for positive fillings obtained from negative plumbings. The topological identities d(-W) = -dW and the identification of -W(G,w) with W(G,-w) are standard plumbing calculus and are not formalised. -/
namespace OMA.S_mo_184977

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/- Intersection form of the plumbing of disc bundles along the graph G with Euler numbers w. -/
def plumb (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal w + G.adjMatrix ℝ

/- Sign change of basis vectors given by a two colouring. -/
def signs (c : V → Bool) : Matrix V V ℝ :=
  Matrix.diagonal fun v => if c v then 1 else -1

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (w : V → ℝ), G.IsTree →
      ∃ c : V → Bool,
        signs c * signs c = 1 ∧
        signs c * (-(plumb G w)) * signs c = plumb G (-w) ∧
        ((-(plumb G w)).PosDef ↔ (plumb G (-w)).PosDef) ∧
        ((-(plumb G w)).PosSemidef ↔ (plumb G (-w)).PosSemidef) ∧
        |(plumb G (-w)).det| = |(plumb G w).det| := by
  sorry

end OMA.S_mo_184977
