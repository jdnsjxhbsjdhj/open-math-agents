import Mathlib

/-!
# Filling braided links with trisected surfaces (arXiv:2010.11135)

Source: https://arxiv.org/abs/2010.11135

This file formalizes the bridge-trisection and core-trisection parameter calculus for shadow
diagrams of a neatly embedded surface `ℱ` in a compact four-manifold `X` (whose boundary has
`n` components and fixed boundary open-book genus sum `p`) from Jeffrey Meier's paper
*Filling braided links with trisected surfaces* (Definitions 2.7, 2.8, Remark 4, Section 9).

Specifically, a `ShadowParams n p` record encodes the parameters `(g, m; b, c, v)` of a shadow
diagram: core genus `g`, interior sector complexities `m : Fin 3 → ℕ` satisfying `m i + p ≤ g`,
bridge number `b`, flat patch counts `c : Fin 3 → ℕ` satisfying `c i ≤ b`, and boundary braid
indices `v : Fin n → ℕ`.

We formalize Meier's forward stabilization and perturbation moves (core `i`-stabilization,
interior `i`-perturbation, and Markov `j`-perturbation) and their inverses, and state that two
parameter tuples are move-equivalent if and only if they share the same ambient trisection
invariant `g - (m 0 + m 1 + m 2)` and surface Euler characteristic
`χ(ℱ) = c 0 + c 1 + c 2 + ∑ j, v j - b`, if and only if they admit a coordinatewise-minimal
common forward stabilization/perturbation.
-/

namespace OMA.S_arxiv_2010_11135

/-- Parameters `(g, m; b, c, v)` of a shadow diagram for a bridge trisection of a neatly embedded
surface in a compact four-manifold with `n` boundary components and fixed boundary page genus
sum `p`. -/
structure ShadowParams (n p : ℕ) where
  g : ℕ
  m : Fin 3 → ℕ
  b : ℕ
  c : Fin 3 → ℕ
  v : Fin n → ℕ
  hm : ∀ i : Fin 3, m i + p ≤ g
  hc : ∀ i : Fin 3, c i ≤ b

/-- The surface Euler characteristic `χ(ℱ) = c₁ + c₂ + c₃ + ∑ vⱼ - b` of a bridge trisection
(Remark 4 after Definition 2.8 of arXiv:2010.11135). -/
def surfaceEuler {n p : ℕ} (D : ShadowParams n p) : ℤ :=
  (D.c 0 : ℤ) + (D.c 1 : ℤ) + (D.c 2 : ℤ) + (∑ j : Fin n, (D.v j : ℤ)) - (D.b : ℤ)

/-- The ambient trisection invariant `g - (m₁ + m₂ + m₃)` preserved by core stabilization. -/
def ambientInvariant {n p : ℕ} (D : ShadowParams n p) : ℤ :=
  (D.g : ℤ) - ((D.m 0 : ℤ) + (D.m 1 : ℤ) + (D.m 2 : ℤ))

/-- Coordinatewise partial order on shadow diagram parameters. -/
def ParamLe {n p : ℕ} (D₁ D₂ : ShadowParams n p) : Prop :=
  D₁.g ≤ D₂.g ∧ (∀ i : Fin 3, D₁.m i ≤ D₂.m i) ∧
  D₁.b ≤ D₂.b ∧ (∀ i : Fin 3, D₁.c i ≤ D₂.c i) ∧
  (∀ j : Fin n, D₁.v j ≤ D₂.v j)

/-- A single forward stabilization or perturbation move on shadow diagram parameters:
core `i`-stabilization, interior (Whitney/finger) `i`-perturbation, or Markov `j`-perturbation. -/
inductive ForwardMove {n p : ℕ} : ShadowParams n p → ShadowParams n p → Prop
  | coreStab (D : ShadowParams n p) (i : Fin 3) (D' : ShadowParams n p) :
      D'.g = D.g + 1 →
      D'.m = Function.update D.m i (D.m i + 1) →
      D'.b = D.b →
      D'.c = D.c →
      D'.v = D.v →
      ForwardMove D D'
  | interiorPert (D : ShadowParams n p) (i : Fin 3) (D' : ShadowParams n p) :
      D'.g = D.g →
      D'.m = D.m →
      D'.b = D.b + 1 →
      D'.c = Function.update D.c i (D.c i + 1) →
      D'.v = D.v →
      ForwardMove D D'
  | markovPert (D : ShadowParams n p) (j : Fin n) (D' : ShadowParams n p) :
      D'.g = D.g →
      D'.m = D.m →
      D'.b = D.b + 1 →
      D'.c = D.c →
      D'.v = Function.update D.v j (D.v j + 1) →
      ForwardMove D D'

/-- A bidirectional move (stabilization/destabilization or perturbation/deperturbation). -/
def ShadowMove {n p : ℕ} (D₁ D₂ : ShadowParams n p) : Prop :=
  ForwardMove D₁ D₂ ∨ ForwardMove D₂ D₁

/-- Equivalence of shadow diagram parameters under finite sequences of core stabilizations,
interior perturbations, Markov perturbations, and their inverses. -/
def MoveEquiv {n p : ℕ} (D₁ D₂ : ShadowParams n p) : Prop :=
  Relation.ReflTransGen ShadowMove D₁ D₂

/-- Exact classification of move-equivalence for shadow diagram parameters: two parameter tuples
are related by Meier's stabilization/perturbation moves iff they share the same ambient invariant
and surface Euler characteristic, iff they admit a unique coordinatewise-minimal common forward
stabilization/perturbation. -/
theorem main :
    ∀ (n p : ℕ) (D₁ D₂ : ShadowParams n p),
      (MoveEquiv D₁ D₂ ↔
        ambientInvariant D₁ = ambientInvariant D₂ ∧
        surfaceEuler D₁ = surfaceEuler D₂) ∧
      (MoveEquiv D₁ D₂ ↔
        ∃ D₃ : ShadowParams n p,
          Relation.ReflTransGen ForwardMove D₁ D₃ ∧
          Relation.ReflTransGen ForwardMove D₂ D₃ ∧
          ∀ R : ShadowParams n p,
            Relation.ReflTransGen ForwardMove D₁ R →
            Relation.ReflTransGen ForwardMove D₂ R →
            ParamLe D₃ R) := by
  sorry

end OMA.S_arxiv_2010_11135
