import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Order.Filter.Cofinite

/-!
# Finding a finite presentation for an infinite cyclic kernel

Source: https://mathoverflow.net/questions/142096
Question by Ryan Budney, answer by @siddsg7.

The question asks for a systematic alternative to eliminating the highest
and lowest lifts of individual cells. Here is a search which succeeds on
*every positive instance*, and produces the requested semidirect product.
It need not terminate on negative instances. The author acknowledges
the issue of undecidability in the comments.

Enumerate finite presentations S and the following finite data, dovetailing
the searches for equality derivations along with the data.

* Give forward and backward word substitutions for the monodromy. Check
  relators and that both composites fix the generators.
* Give images of the original generators in the proposed semidirect product,
  images of the S-generators in the original group, and a stable letter.
  Check the relators and the four generator tests below.

Entries in a presented group are represented by free words. A pair of
a word and an integer represents an entry in the semidirect product.
Multiplication and inversion of these pairs use finitely many substitutions
since both directions are provided. Equality splits into integer equality
and word equality. The first clause of Claim justifies using finite trees of
free word calculations to witness every true word equality, so the search
requires no decision procedure for the word problem. For example, at round k
bound all alphabets, counts, integer magnitudes, word lengths and tree sizes
by k, and check proposed proofs by free reduction. At success the output
is S, the first substitution in the twist, and the two coordinate changes.
This is a finite certificate criterion. The enumeration itself is informal.

The free product test below gives the obstruction to a total decision
algorithm. Adjoin a new generator with no relations and send it to 1 in
ℤ, killing the old group H. The kernel is finitely presented exactly
when H is trivial. A total decision procedure would therefore decide
triviality of finite presentations, contrary to the classical Adian–Rabin
theorem (M. O. Rabin, Annals of Mathematics 67 (1958), 172–194,
https://doi.org/10.2307/1969933). Lean proves the reduction independently
of the undecidability theorem.
-/

namespace OMA.S_mo_142096

open PresentedGroup SemidirectProduct

abbrev Z := Multiplicative ℤ
def step : Z := Multiplicative.ofAdd 1

variable {n m : ℕ} {R : Set (FreeGroup (Fin n))} {S : Set (FreeGroup (Fin m))}

inductive Derives (R : Set (FreeGroup (Fin n))) : FreeGroup (Fin n) → Prop
  | one : Derives R 1
  | rel (w) : w ∈ R → Derives R w
  | inv (x) : Derives R x → Derives R x⁻¹
  | mul (x y) : Derives R x → Derives R y → Derives R (x * y)
  | conj (x g) : Derives R x → Derives R (g * x * g⁻¹)

structure Table (R : Set (FreeGroup (Fin n))) (H : Type) [Group H] where
  entry : Fin n → H
  rel : ∀ r ∈ R, FreeGroup.lift entry r = 1

def Table.hom {H : Type} [Group H] (t : Table R H) : PresentedGroup R →* H :=
  PresentedGroup.toGroup t.rel

structure Twist (S : Set (FreeGroup (Fin m))) where
  f : Table S (PresentedGroup S)
  g : Table S (PresentedGroup S)
  gf : ∀ i, g.hom (f.hom (of i)) = of i
  fg : ∀ i, f.hom (g.hom (of i)) = of i

def Twist.aut (t : Twist S) : MulAut (PresentedGroup S) where
  toFun := t.f.hom
  invFun := t.g.hom
  map_mul' := map_mul t.f.hom
  left_inv := DFunLike.congr_fun
    (show t.g.hom.comp t.f.hom = MonoidHom.id _ from PresentedGroup.ext t.gf)
  right_inv := DFunLike.congr_fun
    (show t.f.hom.comp t.g.hom = MonoidHom.id _ from PresentedGroup.ext t.fg)

def Twist.act (t : Twist S) : Z →* MulAut (PresentedGroup S) :=
  zpowersHom _ t.aut

structure Candidate (R : Set (FreeGroup (Fin n))) (S : Set (FreeGroup (Fin m))) where
  twist : Twist S
  forward : Table R (PresentedGroup S ⋊[twist.act] Z)
  incl : Table S (PresentedGroup R)
  letter : PresentedGroup R

def Candidate.back (c : Candidate R S) (x : PresentedGroup S ⋊[c.twist.act] Z) :
    PresentedGroup R := c.incl.hom x.left * c.letter ^ x.right.toAdd

def Pass (p : PresentedGroup R →* Z) (c : Candidate R S) : Prop :=
  (∀ i, (c.forward.hom (of i)).right = p (of i)) ∧
  (∀ j, c.incl.hom (c.twist.aut (of j)) = c.letter * c.incl.hom (of j) * c.letter⁻¹) ∧
  (∀ i, c.back (c.forward.hom (of i)) = of i) ∧
  ((∀ j, c.forward.hom (c.incl.hom (of j)) = inl (of j)) ∧ c.forward.hom c.letter = inr step)

def Claim : Prop :=
  (∀ {n : ℕ} (R : Set (FreeGroup (Fin n))) (x y : FreeGroup (Fin n)),
    PresentedGroup.mk R x = PresentedGroup.mk R y ↔ Derives R (x * y⁻¹)) ∧
  (∀ (H : Type) [Group H] [Group.IsFinitelyPresented H],
    Group.IsFinitelyPresented (Monoid.Coprod H Z) ∧
    Function.Surjective (Monoid.Coprod.snd : Monoid.Coprod H Z →* Z) ∧
    (Group.IsFinitelyPresented (Monoid.Coprod.snd : Monoid.Coprod H Z →* Z).ker ↔
      Subsingleton H)) ∧
  ∀ {n : ℕ} (R : Set (FreeGroup (Fin n))), R.Finite →
  ∀ (p : PresentedGroup R →* Z), Function.Surjective p →
    (Group.IsFinitelyPresented p.ker ↔
      ∃ (m : ℕ) (S : Set (FreeGroup (Fin m))), S.Finite ∧ ∃ c : Candidate R S, Pass p c) ∧
    ∀ {m : ℕ} {S : Set (FreeGroup (Fin m))} (c : Candidate R S), Pass p c →
      Nonempty (PresentedGroup S ≃* p.ker) ∧
      ∃ e : PresentedGroup R ≃* (PresentedGroup S ⋊[c.twist.act] Z),
        (∀ x, e x = c.forward.hom x) ∧ (∀ y, e.symm y = c.back y) ∧ ∀ x, (e x).right = p x

theorem main : Claim := by
  sorry
end OMA.S_mo_142096
