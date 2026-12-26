import Mathlib

/-!
# The lowest brace relation for the brace algebra of an operad

Source: https://mathoverflow.net/questions/307570
Credit: @Kay0k1

Point 2a of the post (Gerstenhaber-Voronov): for any operad P, the suspension of
V = sum of the P(n) carries a brace algebra structure; for the endomorphism operad this is the
Hochschild complex with the braces of point 1. The higher-brace question asks for the analogue
of this construction for Br_n.

Here an operad is encoded, as in Gerstenhaber's original treatment, by a pre-Lie system: graded
pieces hom m (operations of arity m + 1, in suspended degree m) and partial compositions
comp i f g = f with g inserted in input i, satisfying the parallel and sequential
associativity axioms of an operad. We define, with the Koszul signs of the suspension,

* the Gerstenhaber composition gcomp m n f g = sum over i of (-1)^(i n) f o_i g, i.e. the
  one-input brace f{g};
* the two-input brace brace m n q f g h = f{g, h}, the signed sum of (f o_i g) o_j h over
  slots j of f lying to the right of g.

main proves the first brace relation of Gerstenhaber-Voronov,
  f{g}{h} = f{g{h}} + f{g, h} + (-1)^(|g| |h|) f{h, g},
for homogeneous f, g, h, and its consequence that the composition is graded right pre-Lie
(the associator is graded symmetric in its last two arguments), which yields the Gerstenhaber
bracket on the deformation complex.
-/

namespace OMA.S_mo_307570

/-- An operad presented as a pre-Lie system: hom m are the operations of arity m + 1. -/
structure PreLieSystem (V : Type) [AddCommGroup V] where
  hom : ℕ → Set V
  comp : ℕ → V →+ V →+ V
  comp_hom : ∀ (m n i : ℕ) (f g : V), f ∈ hom m → g ∈ hom n → i ≤ m → comp i f g ∈ hom (m + n)
  parallel : ∀ (m n q i j : ℕ) (f g h : V), f ∈ hom m → g ∈ hom n → h ∈ hom q →
    j < i → i ≤ m → comp j (comp i f g) h = comp (i + q) (comp j f h) g
  sequential : ∀ (m n q i j : ℕ) (f g h : V), f ∈ hom m → g ∈ hom n → h ∈ hom q →
    i ≤ j → j ≤ i + n → i ≤ m → comp j (comp i f g) h = comp i f (comp (j - i) g h)

variable {V : Type} [AddCommGroup V]

/-- The Gerstenhaber composition f{g} of f in degree m and g in degree n. -/
def gcomp (S : PreLieSystem V) (m n : ℕ) (f g : V) : V :=
  ∑ i ∈ Finset.range (m + 1), ((-1 : ℤ) ^ (i * n)) • S.comp i f g

/-- The two-input brace f{g, h}: h inserted in a slot of f to the right of g. -/
def brace (S : PreLieSystem V) (m n q : ℕ) (f g h : V) : V :=
  ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.Ico (i + n + 1) (m + n + 1),
    ((-1 : ℤ) ^ (i * n + j * q)) • S.comp j (S.comp i f g) h

theorem main : ∀ (V : Type) [AddCommGroup V] (S : PreLieSystem V) (m n q : ℕ) (f g h : V),
    f ∈ S.hom m → g ∈ S.hom n → h ∈ S.hom q →
    gcomp S (m + n) q (gcomp S m n f g) h =
        gcomp S m (n + q) f (gcomp S n q g h) + brace S m n q f g h +
          ((-1 : ℤ) ^ (n * q)) • brace S m q n f h g ∧
    gcomp S (m + n) q (gcomp S m n f g) h - gcomp S m (n + q) f (gcomp S n q g h) =
      ((-1 : ℤ) ^ (n * q)) •
        (gcomp S (m + q) n (gcomp S m q f h) g - gcomp S m (q + n) f (gcomp S q n h g)) := by
  sorry

end OMA.S_mo_307570
