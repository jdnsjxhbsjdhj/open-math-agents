import Mathlib

/-
MathOverflow 309868: for G = (SU(N)_A x SU(N)_B1 x SU(N)_B2 x U(1)) / (Z_N)^2 and
H = PSU(N) x Z_2 the post feeds the known homotopy groups (N = 3) into the long exact sequence
of H -> G -> G/H and asks whether its tentative answers pi_3 = Z^2, pi_5 = Z^2, pi_6 = (Z_6)^2
and pi_1 = Z x Z_2 are justified; for pi_1 it leaves open Z x Z_2, Z and the semidirect product.

The statement takes the exact sequences (a-2), (b-2), (b-3) of the post as hypotheses.
(1) pi_3: if 0 -> Z -> Z^3 -> P -> 0 is exact and some coordinate of the image of 1 is 1 or -1
    (H maps isomorphically to one of the three SU(N) factors on this group) then P = Z^2.
(2) pi_5 and pi_6: under the same condition on both maps P5 = Z^2 and P6 = (Z_6)^2.
(3) The condition is needed: for every g there is an exact sequence 0 -> Z -> Z^3 -> P -> 0 with
    P = Z^2 x Z_g, which is not Z^2 for g > 1.  So exactness alone does not give the answer.
(4) pi_1, written additively: in an exact sequence 0 -> Z_N -> Z x Z_N -> P -> Z_2 -> 0 with
    central image of the middle group, P is abelian, so the infinite dihedral group is excluded.
    If x in P is any element outside the image, then 2x is the image of some (t, c), and P = Z if
    t is odd, P = Z x Z_2 if t is even.  So pi_1 is decided by the square of one lift of the
    generator of Z_2 (a path in G from 1 to that generator).
(5) The centrality used in (4): a discrete normal subgroup of a connected topological group is
    central.  Here pi_1(G) is such a subgroup of the universal cover of G, and pi_1(G/H) is the
    group of components of the preimage of H in that cover.

Caveats: the homotopy groups of H and G, the long exact sequence and the last sentence of (5) are
quoted, not proved.  The post does not specify how Z_2 sits in G, so the parity in (4) is not
evaluated, and G/H is not identified with a familiar manifold.
-/

namespace OMA.S_mo_309868

/-- Exactness at the middle of A -> B -> C. -/
def Ex {A B C : Type} [AddGroup A] [AddGroup B] [AddGroup C] (f : A →+ B) (g : B →+ C) : Prop :=
  ∀ b, g b = 0 ↔ ∃ a, f a = b

theorem main : (∀ (P : Type) [AddCommGroup P] (f : ℤ →+ (Fin 3 → ℤ)) (g : (Fin 3 → ℤ) →+ P),
      Ex f g → Function.Surjective g → (∃ i, IsUnit (f 1 i)) → Nonempty (P ≃+ (Fin 2 → ℤ))) ∧
    (∀ (P5 P6 : Type) [AddCommGroup P5] [AddCommGroup P6]
      (f6 : ZMod 6 →+ (Fin 3 → ZMod 6)) (g6 : (Fin 3 → ZMod 6) →+ P6) (del : P6 →+ ℤ)
      (f5 : ℤ →+ (Fin 3 → ℤ)) (g5 : (Fin 3 → ℤ) →+ P5),
      Ex f6 g6 → Ex g6 del → Ex del f5 → Ex f5 g5 → Function.Surjective g5 →
      (∃ i, IsUnit (f6 1 i)) → (∃ i, IsUnit (f5 1 i)) →
        Nonempty (P6 ≃+ (Fin 2 → ZMod 6)) ∧ Nonempty (P5 ≃+ (Fin 2 → ℤ))) ∧
    (∀ n : ℕ, 1 < n → (∃ (f : ℤ →+ (Fin 3 → ℤ)) (g : (Fin 3 → ℤ) →+ (Fin 2 → ℤ) × ZMod n),
        Function.Injective f ∧ Ex f g ∧ Function.Surjective g) ∧
      IsEmpty ((Fin 2 → ℤ) × ZMod n ≃+ (Fin 2 → ℤ))) ∧
    (∀ (N : ℕ) [NeZero N] (P : Type) [AddGroup P] (i : ZMod N →+ ℤ × ZMod N)
      (j : ℤ × ZMod N →+ P) (del : P →+ ZMod 2),
      Function.Injective i → Ex i j → Ex j del → Function.Surjective del →
      (∀ a x, j a + x = x + j a) →
        (∀ x y : P, x + y = y + x) ∧
        ∀ x, del x ≠ 0 → ∃ a : ℤ × ZMod N, j a = x + x ∧
          (Odd a.1 → Nonempty (ℤ ≃+ P)) ∧ (Even a.1 → Nonempty (ℤ × ZMod 2 ≃+ P))) ∧
    (∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [ConnectedSpace E]
      (D : Subgroup E) [D.Normal] [DiscreteTopology D], D ≤ Subgroup.center E) := by
  sorry

end OMA.S_mo_309868
