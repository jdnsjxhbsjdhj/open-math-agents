import Mathlib

/-!
# Taking invariants and formal unramifiedness of maps of coarse spaces

Source: https://mathoverflow.net/questions/256171

A map of coarse moduli spaces is studied by finding the map on deformation rings and then taking
invariants under the finite automorphism groups. The question asks what happens to this
technique in positive characteristic. In ring terms: a finite group `G` acts on `A` and `B`, the
ring map `f : A → B` is equivariant, and one wants `A ^ G → B ^ G` to be formally unramified.

`main` states, for `f` surjective (a closed immersion of quotient stacks):
1. if the order of `G` is invertible in `B`, then `A ^ G → B ^ G` is again surjective, so it is
   formally unramified;
2. with no assumption on the order, every invariant `b` of `B` satisfies: `b ^ |G|` lifts to an
   invariant of `A`;
3. over every field of every characteristic `p > 0` formal unramifiedness fails: the cyclic group
   of order `p` permutes the coordinates of affine `p`-space and `f` is restriction to the
   diagonal line.
Part 4 shows that surjectivity cannot be weakened to `f` étale, even in characteristic zero.
-/

namespace OMA.S_mo_256171

open Polynomial

universe u v w

/-- The ring of invariants of an action by ring automorphisms. -/
def inv {G : Type w} [Group G] {A : Type u} [CommRing A] (ρ : G →* (A ≃+* A)) : Subring A where
  carrier := {a | ∀ g, ρ g a = a}
  mul_mem' ha hb g := by rw [map_mul, ha g, hb g]
  one_mem' g := map_one _
  add_mem' ha hb g := by rw [map_add, ha g, hb g]
  zero_mem' g := map_zero _
  neg_mem' ha g := by rw [map_neg, ha g]

/-- The map on invariants induced by an equivariant ring map. -/
def invMap {G : Type w} [Group G] {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    (ρ : G →* (A ≃+* A)) (σ : G →* (B ≃+* B)) (f : A →+* B)
    (h : ∀ g a, f (ρ g a) = σ g (f a)) : inv ρ →+* inv σ :=
  (f.comp (inv ρ).subtype).codRestrict (inv σ) (fun a g => by
    have ha : ρ g (a : A) = a := a.2 g
    change σ g (f a) = f a
    rw [← h, ha])

theorem main :
    (∀ (G : Type w) [Group G] [Finite G] (A : Type u) (B : Type v) [CommRing A] [CommRing B]
      (ρ : G →* (A ≃+* A)) (σ : G →* (B ≃+* B)) (f : A →+* B)
      (h : ∀ g a, f (ρ g a) = σ g (f a)), Function.Surjective f →
        (IsUnit (Nat.card G : B) →
          Function.Surjective (invMap ρ σ f h) ∧ (invMap ρ σ f h).FormallyUnramified) ∧
        (∀ b : inv σ, ∃ a : inv ρ, invMap ρ σ f h a = b ^ Nat.card G)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p],
      ∃ (ρ : Multiplicative (ZMod p) →*
            (MvPolynomial (ZMod p) k ≃+* MvPolynomial (ZMod p) k))
        (f : MvPolynomial (ZMod p) k →+* k[X])
        (h : ∀ g a, f (ρ g a) = (1 : Multiplicative (ZMod p) →* (k[X] ≃+* k[X])) g (f a)),
        (∀ g i, ρ g (MvPolynomial.X i) = MvPolynomial.X (g.toAdd + i)) ∧
        (∀ g c, ρ g (MvPolynomial.C c) = MvPolynomial.C c) ∧
        (∀ i, f (MvPolynomial.X i) = X) ∧ (∀ c, f (MvPolynomial.C c) = C c) ∧
        Function.Surjective f ∧ ¬ (invMap ρ 1 f h).FormallyUnramified) ∧
    (∀ (k : Type u) [Field k], (2 : k) ≠ 0 →
      ∃ (ρ : ℤˣ →* (k[X] ≃+* k[X])) (σ : ℤˣ →* ((ℤˣ → k[X]) ≃+* (ℤˣ → k[X])))
        (f : k[X] →+* (ℤˣ → k[X])) (h : ∀ g a, f (ρ g a) = σ g (f a)),
        ρ (-1) X = -X ∧ (∀ g c, ρ g (C c) = C c) ∧ (∀ a u, f a u = a) ∧
        f.Etale ∧ ¬ (invMap ρ σ f h).FormallyUnramified) := by
  sorry

end OMA.S_mo_256171
