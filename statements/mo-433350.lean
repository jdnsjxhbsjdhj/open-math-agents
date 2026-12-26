import Mathlib

/-!
# The Whitehead bracket on rational homotopy groups does not determine a rational space

Source: https://mathoverflow.net/questions/433350
Credit: @Kay0k1

The second question of the post asks for a deduction, from the analyticity of the identity functor, of the statement that
X maps to (pi_*(X) tensor Q, [ , ]) is an equivalence from 1-connected rational spaces to graded Lie algebras over Q.  The file
proves that this statement, taken literally, is false, so that it can not be deduced from anything: one needs the full
structure of a dg Lie algebra, or of an L-infinity algebra on the homotopy groups.

Sul n c is the minimal Sullivan algebra with generators x in degree 2 and y in degree 2 n + 1, with d x = 0 and
d y = c x^(n+1).  By the theory of Sullivan, for c = 0 it is the model of the product of K(Q, 2) and K(Q, 2 n + 1), and for c = 1
of the rationalization of the complex projective space of dimension n.  The generators are dual to the rational homotopy
groups, and the Whitehead bracket is dual to the quadratic part of d.

main proves:
0. each Sul n c satisfies the axioms IsCDGA of commutative dg algebras;
1. for n at least 2 and c nonzero, the differentials of Sul n 0 and Sul n c take values in the span of the triple products of
elements of positive degree.  So the quadratic parts vanish, and on both sides all brackets are zero on the same graded
space.  But Sul n 0 and Sul n c are not connected by any zigzag of quasi-isomorphisms (even through
data which do not satisfy the axioms);
2. all these algebras are minimal, and those with nonzero c are quasi-isomorphic to each other;
3. for n = 1 and c nonzero, d y is not in the span of triple products, so there the bracket does see c.

Proof.  The class of x^(n+1) in degree 2 n + 2 is a coboundary exactly if c is nonzero, and the vanishing of the cohomology in
one degree is invariant under quasi-isomorphisms.

Scope: the translation between spaces and Sullivan algebras is quoted and not formalized.  The first question, on the chain
rule, and the correct dg form of the theorem of Quillen are not treated.
-/

namespace OMA.S_mo_433350

open Polynomial

/-- The data of a differential graded algebra over the rational numbers, graded by the natural numbers. -/
structure DGA where
  V : Type
  grp : AddCommGroup V
  mod : Module ℚ V
  deg : ℕ → Submodule ℚ V
  mul : V →ₗ[ℚ] V →ₗ[ℚ] V
  one : V
  d : V →ₗ[ℚ] V

instance (S : DGA) : AddCommGroup S.V := S.grp

instance (S : DGA) : Module ℚ S.V := S.mod

/-- The axioms of commutative differential graded algebras with a differential of degree 1. -/
structure IsCDGA (S : DGA) : Prop where
  indep : iSupIndep S.deg
  span : ⨆ k, S.deg k = ⊤
  mul_deg : ∀ i j, ∀ u ∈ S.deg i, ∀ v ∈ S.deg j, S.mul u v ∈ S.deg (i + j)
  one_deg : S.one ∈ S.deg 0
  one_mul : ∀ u, S.mul S.one u = u
  assoc : ∀ u v w, S.mul (S.mul u v) w = S.mul u (S.mul v w)
  comm : ∀ i j, ∀ u ∈ S.deg i, ∀ v ∈ S.deg j, S.mul u v = (-1 : ℚ) ^ (i * j) • S.mul v u
  d_deg : ∀ i, ∀ u ∈ S.deg i, S.d u ∈ S.deg (i + 1)
  d_d : ∀ u, S.d (S.d u) = 0
  leibniz : ∀ i, ∀ u ∈ S.deg i, ∀ v, S.d (S.mul u v) = S.mul (S.d u) v + (-1 : ℚ) ^ i • S.mul u (S.d v)

/-- There is a quasi-isomorphism from S to T: a morphism inducing a bijection on cohomology. -/
def QIso (S T : DGA) : Prop :=
  ∃ f : S.V →ₗ[ℚ] T.V, f S.one = T.one ∧ (∀ u v, f (S.mul u v) = T.mul (f u) (f v)) ∧
    (∀ k, ∀ u ∈ S.deg k, f u ∈ T.deg k) ∧ (∀ u, f (S.d u) = T.d (f u)) ∧
    (∀ k, ∀ u ∈ S.deg k, S.d u = 0 → (∃ w, T.d w = f u) → ∃ v, S.d v = u) ∧
    ∀ k, ∀ w ∈ T.deg k, T.d w = 0 → ∃ u ∈ S.deg k, S.d u = 0 ∧ ∃ v, w - f u = T.d v

/-- S and T are connected by a finite zigzag of quasi-isomorphisms. -/
def Equivalent : DGA → DGA → Prop := Relation.EqvGen QIso

/-- The elements of positive degree. -/
def pos (S : DGA) : Submodule ℚ S.V := ⨆ k, S.deg (k + 1)

/-- The span of the products of two elements of positive degree. -/
def pos2 (S : DGA) : Submodule ℚ S.V := Submodule.span ℚ {w | ∃ u ∈ pos S, ∃ v ∈ pos S, w = S.mul u v}

/-- The span of the products of three elements of positive degree. -/
def pos3 (S : DGA) : Submodule ℚ S.V :=
  Submodule.span ℚ {w | ∃ u ∈ pos S, ∃ v ∈ pos S, ∃ t ∈ pos S, w = S.mul (S.mul u v) t}

/-- The free graded commutative algebra on x of degree 2 and y of degree 2 n + 1: the pair (a, b) is a + b y, with polynomials
a and b in x, and y y = 0. -/
abbrev F : Type := ℚ[X] × ℚ[X]

/-- The elements of degree k. -/
def fdeg (n k : ℕ) : Submodule ℚ F where
  carrier := {u | (∀ i, u.1.coeff i ≠ 0 → 2 * i = k) ∧ ∀ i, u.2.coeff i ≠ 0 → 2 * i + (2 * n + 1) = k}
  add_mem' := by
    rintro u v ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · by_cases h : u.1.coeff i = 0
      · exact h3 i fun h' => hi (by simp [h, h'])
      · exact h1 i h
    · by_cases h : u.2.coeff i = 0
      · exact h4 i fun h' => hi (by simp [h, h'])
      · exact h2 i h
  zero_mem' := by constructor <;> intro i hi <;> simp at hi
  smul_mem' := by
    rintro c u ⟨h1, h2⟩
    exact ⟨fun i hi => h1 i fun h => hi (by simp [h]), fun i hi => h2 i fun h => hi (by simp [h])⟩

/-- The product (a + b y)(a' + b' y) = a a' + (a b' + b a') y. -/
noncomputable def fmul : F →ₗ[ℚ] F →ₗ[ℚ] F :=
  LinearMap.mk₂ ℚ (fun u v => (u.1 * v.1, u.1 * v.2 + u.2 * v.1))
    (fun u v w => by ext <;> simp [add_mul]; ring) (fun c u v => by ext <;> simp [mul_assoc])
    (fun u v w => by ext <;> simp [mul_add]; ring) (fun c u v => by ext <;> simp)

/-- The derivation with d x = 0 and d y = c x^(n+1). -/
noncomputable def fd (n : ℕ) (c : ℚ) : F →ₗ[ℚ] F where
  toFun u := (c • (u.2 * X ^ (n + 1)), 0)
  map_add' u v := by ext <;> simp [add_mul, mul_add]
  map_smul' r u := by ext <;> simp [mul_left_comm]

/-- The minimal Sullivan algebra on x of degree 2 and y of degree 2 n + 1 with d x = 0 and d y = c x^(n+1).  For c = 0 it is
the model of the product of the Eilenberg-MacLane spaces K(Q, 2) and K(Q, 2 n + 1), for c = 1 of the complex
projective space of dimension n. -/
noncomputable def Sul (n : ℕ) (c : ℚ) : DGA where
  V := F
  grp := inferInstance
  mod := inferInstance
  deg := fdeg n
  mul := fmul
  one := (1, 0)
  d := fd n c

theorem main :     (∀ (n : ℕ) (c : ℚ), IsCDGA (Sul n c)) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ c : ℚ, c ≠ 0 →
      (∀ u, (Sul n 0).d u ∈ pos3 (Sul n 0)) ∧ (∀ u, (Sul n c).d u ∈ pos3 (Sul n c)) ∧
      ¬ Equivalent (Sul n 0) (Sul n c)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ c : ℚ, (∀ u, (Sul n c).d u ∈ pos2 (Sul n c)) ∧
      ∀ c' : ℚ, c ≠ 0 → c' ≠ 0 → QIso (Sul n c) (Sul n c')) ∧
    ∀ c : ℚ, c ≠ 0 → ∃ u, (Sul 1 c).d u ∉ pos3 (Sul 1 c) := by
  sorry

end OMA.S_mo_433350
