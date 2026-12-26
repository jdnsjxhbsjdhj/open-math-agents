import Mathlib

/-!
# Is the moonshine module in the image of the Brauer lift?

Source: https://mathoverflow.net/questions/420771
Credit: @Kay0k1

The post recalls the Brauer lift from representations of a finite group G over a finite field to
complex representations and asks whether the moonshine module is in the image of this map.

Conventions. Let k be a field of characteristic p and θ a homomorphism from the units of an
algebraic closure of k to the units of the complex numbers (in practice an embedding). The Brauer
lift of a representation of G over k is the class function sending g to the sum of the images
under θ of the eigenvalues of g, counted with multiplicity. A class function is in the span of
the Brauer lift if it is a finite combination of such functions. Arbitrary complex coefficients
are allowed, so integral virtual characters are included.

The theorem states, for a finite group G:
1. The Brauer lift does not change when g is multiplied by a commuting element of p-power order.
2. For finite k with q elements it takes the same value at g and at the q-th power of g.
3. If the character of a finite dimensional complex representation W is in the span of the Brauer
   lift, then every element of p-power order acts trivially on W.
4. If G is simple and p divides the order of G, then no W with nontrivial action has its
   character in the span of the Brauer lift.

Part 4 applies to the Monster at each prime dividing its order and to every graded piece of the
moonshine module on which it acts nontrivially, for instance the piece of dimension 196884. The
Monster and the moonshine module are not constructed here, and the first question of the post,
about the equivariant q-expansion map of tmf, is not addressed.
-/

namespace OMA.S_mo_420771

/-- The extension by zero of a homomorphism on the units of a field. -/
noncomputable def extendZero {K : Type} [Field K] (θ : Kˣ →* ℂˣ) (x : K) : ℂ :=
  open Classical in if h : x = 0 then 0 else ((θ (Units.mk0 x h) : ℂˣ) : ℂ)

/-- The Brauer lift of `ρ` at `g`: the sum of the lifts of the eigenvalues of `ρ g`. -/
noncomputable def brauerLift {k : Type} [Field k] {G : Type} [Group G]
    (θ : (AlgebraicClosure k)ˣ →* ℂˣ) {d : ℕ} (ρ : Representation k G (Fin d → k)) (g : G) : ℂ :=
  ((((ρ g).charpoly.map (algebraMap k (AlgebraicClosure k))).roots).map (extendZero θ)).sum

/-- `χ` is a finite linear combination of Brauer lifts of representations of `G` over `k`. -/
def InBrauerSpan {k : Type} [Field k] {G : Type} [Group G]
    (θ : (AlgebraicClosure k)ˣ →* ℂˣ) (χ : G → ℂ) : Prop :=
  ∃ (r : ℕ) (d : Fin r → ℕ) (ρ : ∀ i, Representation k G (Fin (d i) → k)) (c : Fin r → ℂ),
    ∀ g, χ g = ∑ i, c i * brauerLift θ (ρ i) g

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (G : Type) [Group G] [Finite G]
      (θ : (AlgebraicClosure k)ˣ →* ℂˣ),
      (∀ (d : ℕ) (ρ : Representation k G (Fin d → k)) (x u : G), Commute x u →
        (∃ m : ℕ, u ^ p ^ m = 1) → brauerLift θ ρ (x * u) = brauerLift θ ρ x) ∧
      (∀ [Fintype k] (d : ℕ) (ρ : Representation k G (Fin d → k)) (g : G),
        brauerLift θ ρ (g ^ Fintype.card k) = brauerLift θ ρ g) ∧
      (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (W : Representation ℂ G V), InBrauerSpan θ W.character →
          ∀ u : G, (∃ m : ℕ, u ^ p ^ m = 1) → W u = 1) ∧
      (IsSimpleGroup G → p ∣ Nat.card G →
        ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
          (W : Representation ℂ G V), (∃ g, W g ≠ 1) → ¬ InBrauerSpan θ W.character) := by
  sorry

end OMA.S_mo_420771
