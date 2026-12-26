import Mathlib

/-!
# The Kummer map with coefficients: torsion of rank one and the Weil-Chatelet obstruction

Source: https://mathoverflow.net/questions/22171

The post asks for an analogue of the Beilinson picture (Ext groups of Tate motives, K-theory, polylogarithms,
L-values) for motives over a number field F with coefficients in F, with Tate motives replaced by motives of
F-linear rank one. Its only worked case is an imaginary quadratic field F of class number one and the elliptic
curve E with complex multiplication by F: the Kummer map from E(L) to H^1(G_L, T_l E) should replace the Kummer
map from K_1(L) = L^* to H^1(G_L, Z_l(1)), and the post supposes that a Weil-Chatelet obstruction prevents it
from being an isomorphism. `main` proves the algebra of this case, linearly over the coefficient ring O.

1. For a domain O inside a field C and α ≠ 0 in O, the α-torsion of C / O is isomorphic to O / α as an O-module.
   For C the complex numbers and O = O_F this is E[α] for E = C / O_F: the torsion is free of rank one.
2. For an O-module A with a commuting action of a group G (A = E(separable closure of L), G = G_L) and α in O:
   the Kummer cocycle g ↦ g b - b of an invariant point a = α b has values in A[α], is a cocycle, is
   independent of b up to a coboundary of A[α], is O-linear in a, and is a coboundary of A[α] exactly when a
   is α times an invariant point.
3. A cocycle with values in A[α] is a coboundary in A exactly when it is a Kummer cocycle, and if α is
   surjective on A, every cocycle of A whose class is killed by α is cohomologous to one with values in A[α].
   So the cokernel of the Kummer map is the α-torsion of H^1(G, A), the Weil-Chatelet group.
-/

namespace OMA.S_mo_22171

/-- 1-cocycles of G with values in A. -/
def IsCocycle {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A] (f : G → A) : Prop :=
  ∀ g h : G, f (g * h) = f g + g • f h

theorem main :
    -- 1. the torsion of C / O is of rank one
    (∀ (O C : Type) [CommRing O] [Field C] [Algebra O C], Function.Injective (algebraMap O C) →
      ∀ α : O, α ≠ 0 →
        Nonempty (Submodule.torsionBy O (C ⧸ LinearMap.range (Algebra.linearMap O C)) α ≃ₗ[O]
          (O ⧸ Ideal.span {α}))) ∧
    (∀ (O G A : Type) [CommRing O] [Group G] [AddCommGroup A] [Module O A] [DistribMulAction G A]
        [SMulCommClass G O A] (α : O),
      -- 2a. the Kummer cocycle has values in the α-torsion and is a cocycle
      (∀ a b : A, (∀ g : G, g • a = a) → α • b = a →
        (∀ g : G, α • (g • b - b) = 0) ∧ IsCocycle (fun g : G => g • b - b)) ∧
      -- 2b. another choice of b changes it by a coboundary of the α-torsion
      (∀ a b b' : A, α • b = a → α • b' = a →
        ∃ c : A, α • c = 0 ∧ ∀ g : G, g • b' - b' = (g • b - b) + (g • c - c)) ∧
      -- 2c. linearity over O
      (∀ (r : O) (b b' : A) (g : G),
        g • (r • b + b') - (r • b + b') = r • (g • b - b) + (g • b' - b')) ∧
      -- 2d. injectivity of the Kummer map
      (∀ a b : A, (∀ g : G, g • a = a) → α • b = a →
        ((∃ c : A, α • c = 0 ∧ ∀ g : G, g • b - b = g • c - c) ↔
          ∃ d : A, (∀ g : G, g • d = d) ∧ α • d = a)) ∧
      -- 3a. exactness: torsion valued cocycles that die in A are the Kummer cocycles
      (∀ f : G → A, (∀ g : G, α • f g = 0) →
        ((∃ b : A, ∀ g : G, f g = g • b - b) ↔
          ∃ a b : A, (∀ g : G, g • a = a) ∧ α • b = a ∧ ∀ g : G, f g = g • b - b)) ∧
      -- 3b. the cokernel is the α-torsion of H^1(G, A)
      ((∀ a : A, ∃ b : A, α • b = a) →
        ∀ φ : G → A, IsCocycle φ → (∃ e : A, ∀ g : G, α • φ g = g • e - e) →
          ∃ (f : G → A) (c : A), IsCocycle f ∧ (∀ g : G, α • f g = 0) ∧
            ∀ g : G, φ g = f g + (g • c - c))) := by
  sorry

end OMA.S_mo_22171
