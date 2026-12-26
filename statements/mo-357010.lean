import Mathlib

/-!
# Deformations of a group action to first order and restriction to a normal subgroup

Source: https://mathoverflow.net/questions/357010

The post considers a G-Galois extension k[[z]] / k[[x]] in characteristic p, the deformation functor Def_G of
Bertin and Mezard, a normal subgroup H, and asks how the deformation rings for G, H and G / H are related. It
recalls that on tangent spaces the restriction map from Def_G to the invariant part of Def_H is the restriction
map H^1(G, Der) → H^1(H, Der)^(G/H) of group cohomology. `main` treats this tangent level.

Part I. A is a commutative k-algebra with an action ρ of G (in the post A = k[[z]]). A first order lift of ρ g
to the dual numbers A[ε] (pairs (a, b) standing for a + ε b) is `lift ρ D g` for a derivation D g.
a. Every such lift respects the multiplication of dual numbers.
b. The lifts form an action of G if and only if D is a 1-cocycle for the conjugation action on derivations.
c. Conjugating by the automorphism a + ε b ↦ a + ε (b + E a) changes D by the coboundary of E.

Part II. M is a k-vector space with a linear action of G (M = Der), H a normal subgroup, f a 1-cocycle.
d. The class of the restriction of f to H is invariant under G / H.
e. The restriction of f to H is a coboundary if and only if f is cohomologous to a cocycle inflated
   from G / H with values in the H-invariants.
f. If the index of H is invertible in k (a tame quotient), restriction to H is injective on classes.
-/

namespace OMA.S_mo_357010

/-- 1-cocycles of G with values in M. -/
def IsCocycle {G M : Type} [Group G] [AddCommGroup M] [DistribMulAction G M] (f : G → M) : Prop :=
  ∀ g h : G, f (g * h) = f g + g • f h

/-- The first order lift of the automorphism `ρ g` attached to the derivation `D g`. A pair `(a, b)` stands
for the dual number `a + ε b`. -/
def lift {k G A : Type} [Field k] [Group G] [CommRing A] [Algebra k A] (ρ : G →* (A ≃ₐ[k] A))
    (D : G → Derivation k A A) (g : G) (x : A × A) : A × A :=
  (ρ g x.1, ρ g x.2 + D g (ρ g x.1))

/-- The automorphism `a + ε b ↦ a + ε (b + E a)` of the dual numbers, which is the identity modulo ε. -/
def shear {k A : Type} [Field k] [CommRing A] [Algebra k A] (E : Derivation k A A) (x : A × A) : A × A :=
  (x.1, x.2 + E x.1)

theorem main :
    (∀ (k G A : Type) [Field k] [Group G] [CommRing A] [Algebra k A] (ρ : G →* (A ≃ₐ[k] A))
        (D : G → Derivation k A A),
      -- a. the lift respects the multiplication of dual numbers
      (∀ (g : G) (x y : A × A),
        lift ρ D g (x.1 * y.1, x.1 * y.2 + x.2 * y.1) =
          ((lift ρ D g x).1 * (lift ρ D g y).1,
            (lift ρ D g x).1 * (lift ρ D g y).2 + (lift ρ D g x).2 * (lift ρ D g y).1)) ∧
      -- b. lifts of the action are the 1-cocycles
      ((∀ (g h : G) (x : A × A), lift ρ D (g * h) x = lift ρ D g (lift ρ D h x)) ↔
        ∀ (g h : G) (a : A), D (g * h) a = D g a + ρ g (D h ((ρ g).symm a))) ∧
      -- c. equivalent lifts differ by a coboundary
      (∀ (E : Derivation k A A) (D' : G → Derivation k A A),
        (∀ (g : G) (a : A), D' g a = D g a + (E a - ρ g (E ((ρ g).symm a)))) →
        ∀ (g : G) (x : A × A), shear E (lift ρ D g (shear (-E) x)) = lift ρ D' g x)) ∧
    (∀ (k G M : Type) [Field k] [Group G] [AddCommGroup M] [Module k M] [DistribMulAction G M]
        [SMulCommClass G k M] (H : Subgroup G) [H.Normal] (f : G → M), IsCocycle f →
      -- d. the restricted class is invariant
      (∀ g : G, ∃ m : M, ∀ h ∈ H, g • f (g⁻¹ * h * g) - f h = h • m - m) ∧
      -- e. the kernel of restriction is the inflation
      ((∃ m : M, ∀ h ∈ H, f h = h • m - m) ↔
        ∃ (m : M) (c : G → M), IsCocycle c ∧ (∀ g : G, f g = c g + (g • m - m)) ∧
          (∀ g : G, ∀ h ∈ H, c (g * h) = c g) ∧ (∀ g : G, ∀ h ∈ H, h • c g = c g)) ∧
      -- f. a tame quotient: restriction is injective
      ((H.index : k) ≠ 0 → (∃ m : M, ∀ h ∈ H, f h = h • m - m) → ∃ m : M, ∀ g : G, f g = g • m - m)) := by
  sorry

end OMA.S_mo_357010
