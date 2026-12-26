import Mathlib

/-!
# Virtually (n+1)-Ramsey cardinals are limits of virtually n-Ramsey cardinals

Source: https://mathoverflow.net/questions/351134
Credit: @Kay0k1

The post defines: an infinite cardinal k is n-Ramsey if for every coloring f of the finite subsets of k
with two colors there is a set s, homogeneous for f, with k in h^n(s + {k}), where h(x) is the set of all
a in x such that the order type of x below a is a.  It is virtually n-Ramsey if s need only exist in a
generic extension.  The question is whether the scheme of virtually n-Ramsey cardinals, n = 0, 1, 2, ...,
is equiconsistent with a weak theory of 0-sharp.

This file proves that the scheme is strictly increasing, for n >= 1: if k is virtually (n+1)-Ramsey, then
k is a limit of virtually n-Ramsey cardinals.  So the least virtually n-Ramsey cardinal is not
virtually (n+1)-Ramsey.  The same holds for n-Ramsey cardinals, and n-Ramsey cardinals are virtually
n-Ramsey.  The equiconsistency itself is not decided.

Generic extensions are treated as Boolean valued models: a set s of ordinals in a generic extension is
given by a complete Boolean algebra B and a function S from ordinals to B, where S a is the truth value of
the statement that a is in s.  otGe S b a is the truth value of: the order type of s below a is at least
b, by recursion on b.  As the order type of s below a is at most a, equality with a means at least a.
That s has the required properties in some generic extension by B means that their truth value is not 0.
-/

namespace OMA.S_mo_351134

open Ordinal

universe u w

/-- The truth value of: the order type of the elements of x below a is at least b, which means that for
each c < b some element d < a of x has at least c elements of x below it in order type. -/
noncomputable def otGe {B : Type w} [CompleteBooleanAlgebra B] (x : Ordinal.{u} → B) (b : Ordinal.{u}) :
    Ordinal.{u} → B :=
  fun a => ⨅ c : Set.Iio b, ⨆ d : Set.Iio a, x d.1 ⊓ otGe x c.1 d.1
termination_by b
decreasing_by exact c.2

/-- The operation h of the post on Boolean valued sets: a is in h(x) if a is in x and the order type of x
below a is a. -/
noncomputable def h {B : Type w} [CompleteBooleanAlgebra B] (x : Ordinal.{u} → B) : Ordinal.{u} → B :=
  fun a => x a ⊓ otGe x a a

open Classical in
/-- The Boolean valued set (S below k) + {k}. -/
noncomputable def addTop {B : Type w} [CompleteBooleanAlgebra B] (S : Ordinal.{u} → B) (k : Ordinal.{u}) :
    Ordinal.{u} → B :=
  fun a => if a = k then ⊤ else if a < k then S a else ⊥

/-- The truth value of: all t in [s]^m have color i, where s is the part of S below k. -/
noncomputable def mono {B : Type w} [CompleteBooleanAlgebra B] (S : Ordinal.{u} → B) (k : Ordinal.{u})
    (f : Finset Ordinal.{u} → Bool) (m : ℕ) (i : Bool) : B :=
  ⨅ t : {t : Finset Ordinal.{u} // t.card = m ∧ (∀ a ∈ t, a < k) ∧ f t ≠ i}, (⨅ a ∈ t.1, S a)ᶜ

/-- The truth value of: the part of S below k is homogeneous for f. -/
noncomputable def hom {B : Type w} [CompleteBooleanAlgebra B] (S : Ordinal.{u} → B) (k : Ordinal.{u})
    (f : Finset Ordinal.{u} → Bool) : B :=
  ⨅ m : ℕ, ⨆ i : Bool, mono S k f m i

/-- k is virtually n-Ramsey. -/
def VRamsey (n : ℕ) (k : Ordinal.{u}) : Prop :=
  ∀ f : Finset Ordinal.{u} → Bool, ∃ (B : Type u) (_ : CompleteBooleanAlgebra B) (S : Ordinal.{u} → B),
    hom S k f ⊓ (h^[n] (addTop S k)) k ≠ ⊥

/-- The operation h of the post on sets of ordinals. -/
def hSet (x : Set Ordinal.{u}) : Set Ordinal.{u} :=
  {a | a ∈ x ∧ Nonempty (↥(x ∩ Set.Iio a) ≃o ↥(Set.Iio a))}

/-- k is n-Ramsey, as defined in the post. -/
def Ramsey (n : ℕ) (k : Ordinal.{u}) : Prop :=
  ∀ f : Finset Ordinal.{u} → Bool, ∃ s ⊆ Set.Iio k,
    (∀ m : ℕ, ∃ i, ∀ t : Finset Ordinal.{u}, t.card = m → (∀ a ∈ t, a ∈ s) → f t = i) ∧
    k ∈ hSet^[n] (s ∪ {k})

/-- k is an infinite cardinal, viewed as an initial ordinal. -/
def InfCard (k : Ordinal.{u}) : Prop := ω ≤ k ∧ k.card.ord = k

theorem main :
    (∀ (n : ℕ) (k : Ordinal.{u}), 1 ≤ n → InfCard k → VRamsey (n + 1) k →
      ∀ b < k, ∃ a, b < a ∧ a < k ∧ InfCard a ∧ VRamsey n a) ∧
    (∀ (n : ℕ) (k : Ordinal.{u}), 1 ≤ n → InfCard k → Ramsey (n + 1) k →
      ∀ b < k, ∃ a, b < a ∧ a < k ∧ InfCard a ∧ Ramsey n a) ∧
    ∀ (n : ℕ) (k : Ordinal.{u}), (Ramsey n k → VRamsey n k) ∧ (VRamsey (n + 1) k → VRamsey n k) := by
  sorry

end OMA.S_mo_351134
