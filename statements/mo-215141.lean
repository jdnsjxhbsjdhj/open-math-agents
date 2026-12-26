import Mathlib

/-!
# Theorem 1.2 of Deligne and Mumford for stable curves with rational components

Source: https://mathoverflow.net/questions/215141

The theorem says that for a stable curve `C` over an algebraically closed field `H¹(C, ω^n) = 0` for
`n ≥ 2`, and that `ω^n` is very ample for `n ≥ 3`. `main` proves both statements, for every
algebraically closed field `k` and in every characteristic, for the stable curves all of whose
components have normalization `ℙ¹`. These are the curves obtained from finitely many copies of `ℙ¹`
by gluing pairs of points, with at least three glued points on every copy.

## Encoding

* `StableGluing k V H` is the gluing datum. `V` is the set of components, `H` the set of branches of
  nodes, `comp h` the component containing the branch `h`, `pos h` its coordinate, and `σ` exchanges
  the two branches of a node. The coordinates are chosen so that no node lies at infinity. The arithmetic
  genus is `#H / 2 - #V + 1`, and it is at least `2` by stability.
* `ω` is the dualizing sheaf: forms on the copies of `ℙ¹` with at most simple poles at the branches
  and opposite residues at the two branches of a node. A section of `ω^n` on the component `v` is
  written `p(t) (dt / ∏ (t - a_h)) ^ n`, the product over the branches on `v`. It is regular at
  infinity iff `deg p ≤ n (#branches - 2)`. The leading coefficients at the two branches of a node
  agree up to the sign `(-1) ^ n`, since `dx / x = - dy / y` on `x y = 0`.
* `H¹` is computed by the Čech complex of the cover by the two affine opens `U` (the complement of the
  points at infinity) and `U'` (the complement of the nodes).
* Very ampleness is expressed by the usual criterion for a projective curve over an algebraically closed
  field: global sections separate points, and at each point `P` the sections vanishing at `P` generate
  the cotangent space `m_P / m_P²`, which has dimension two at a node.

Not covered: stable curves with a component whose normalization has positive genus. The equivalence
of the criterion with very ampleness and the computation of cohomology by a Čech complex are standard
and are not formalized.
-/

namespace OMA.S_mo_215141

open Polynomial

/-- A connected stable curve glued from copies of the projective line. -/
structure StableGluing (k V H : Type) [Field k] [Fintype H] [DecidableEq V] where
  /-- the component containing a branch -/
  comp : H → V
  /-- the coordinate of a branch on its component -/
  pos : H → k
  /-- the other branch of the same node -/
  σ : H → H
  pos_injective : ∀ h h', comp h = comp h' → pos h = pos h' → h = h'
  σ_σ : ∀ h, σ (σ h) = h
  σ_ne : ∀ h, σ h ≠ h
  /-- every component contains at least three branches -/
  stable : ∀ v, 3 ≤ (Finset.univ.filter fun h => comp h = v).card
  /-- the curve is connected -/
  connected : ∀ S : Set V, S.Nonempty → (∀ h, comp h ∈ S → comp (σ h) ∈ S) → S = Set.univ

namespace StableGluing

variable {k V H : Type} [Field k] [Fintype H] [DecidableEq V] [DecidableEq H]
  (C : StableGluing k V H) (n : ℕ)

/-- the branches on the component `v` -/
def branches (v : V) : Finset H := Finset.univ.filter fun h => C.comp h = v

/-- the degree of `ω^n` on the component `v` -/
def deg (v : V) : ℕ := n * ((C.branches v).card - 2)

/-- the leading coefficient at the branch `h`, with respect to `(dt / (t - a_h)) ^ n`, of the form
given on the component of `h` by the polynomial `p` -/
noncomputable def lead (h : H) (p : k[X]) : k :=
  p.eval (C.pos h) / (∏ j ∈ (C.branches (C.comp h)).erase h, (C.pos h - C.pos j)) ^ n

/-- the gluing condition at all nodes -/
def Glues (p : V → k[X]) : Prop :=
  ∀ h, C.lead n h (p (C.comp h)) = (-1) ^ n * C.lead n (C.σ h) (p (C.comp (C.σ h)))

/-- global sections of `ω^n` -/
def IsSection (p : V → k[X]) : Prop :=
  (∀ v, (p v).natDegree ≤ C.deg n v) ∧ C.Glues n p

/-! ### Čech cohomology -/

/-- sections of `ω^n` over `U ∩ U'`: rational functions with poles at the branches and at infinity -/
def IsSectionUU' (f : V → RatFunc k) : Prop :=
  ∀ v, ∃ (q : k[X]) (m : ℕ),
    f v = algebraMap k[X] (RatFunc k) q /
      algebraMap k[X] (RatFunc k) (∏ h ∈ C.branches v, (X - Polynomial.C (C.pos h))) ^ m

/-- sections of `ω^n` over the complement `U` of the points at infinity -/
def IsSectionU (f : V → RatFunc k) : Prop :=
  ∃ p : V → k[X], C.Glues n p ∧ ∀ v, f v = algebraMap k[X] (RatFunc k) (p v)

/-- sections of `ω^n` over the complement `U'` of the nodes: regular away from the branches, also at
infinity -/
def IsSectionU' (f : V → RatFunc k) : Prop :=
  C.IsSectionUU' f ∧ ∀ v, f v = 0 ∨ (f v).intDegree ≤ C.deg n v

/-- the Čech cohomology group `H¹(C, ω^n)` vanishes -/
def H1Vanishes : Prop :=
  ∀ f : V → RatFunc k, C.IsSectionUU' f → ∃ a b, C.IsSectionU n a ∧ C.IsSectionU' n b ∧ f = a - b

/-! ### Points and tangent vectors -/

/-- the value of a section at a point of the component `v`; the point `none` is infinity -/
def value (p : V → k[X]) (v : V) : Option k → k
  | some z => (p v).eval z
  | none => (p v).coeff (C.deg n v)

/-- the derivative of a section at a point of the component `v`; the point `none` is infinity -/
noncomputable def slope (p : V → k[X]) (v : V) : Option k → k
  | some z => (derivative (p v)).eval z
  | none => (p v).coeff (C.deg n v - 1)

/-- the point `z` of the component `v` is not a branch of a node -/
def IsSmoothPoint (v : V) (z : Option k) : Prop := ∀ h, C.comp h = v → z ≠ some (C.pos h)

/-- two points of the disjoint union of the components have the same image in the curve -/
def SamePoint (x y : V × Option k) : Prop :=
  x = y ∨ ∃ h, x = (C.comp h, some (C.pos h)) ∧ y = (C.comp (C.σ h), some (C.pos (C.σ h)))

/-- global sections of `ω^n` separate points -/
def SeparatesPoints : Prop :=
  ∀ x y : V × Option k, ¬ C.SamePoint x y →
    ∃ p, C.IsSection n p ∧ C.value n p x.1 x.2 = 0 ∧ C.value n p y.1 y.2 ≠ 0

/-- global sections of `ω^n` vanishing at a point generate its cotangent space: at a smooth point some
section vanishes to order exactly one, at a node the derivatives along both branches are arbitrary -/
def SeparatesTangents : Prop :=
  (∀ v z, C.IsSmoothPoint v z → ∃ p, C.IsSection n p ∧ C.value n p v z = 0 ∧ C.slope n p v z ≠ 0) ∧
  ∀ h, ∀ α β : k, ∃ p, C.IsSection n p ∧
    C.value n p (C.comp h) (some (C.pos h)) = 0 ∧
    C.value n p (C.comp (C.σ h)) (some (C.pos (C.σ h))) = 0 ∧
    C.slope n p (C.comp h) (some (C.pos h)) = α ∧
    C.slope n p (C.comp (C.σ h)) (some (C.pos (C.σ h))) = β

end StableGluing

theorem main : ∀ (k V H : Type) [Field k] [IsAlgClosed k] [Fintype H] [DecidableEq V] [DecidableEq H]
    (C : StableGluing k V H) (n : ℕ),
    (2 ≤ n → C.H1Vanishes n) ∧ (3 ≤ n → C.SeparatesPoints n ∧ C.SeparatesTangents n) := by
  sorry

end OMA.S_mo_215141
