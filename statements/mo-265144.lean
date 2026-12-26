import Mathlib

/-!
# Lifting the mapping class group to the fundamental group of the space of stable maps

Source: https://mathoverflow.net/questions/265144

For F = (ev, Phi) from the space of stable maps to X^r x M_(g,r) the question asks which conditions on
the fibres allow one to lift classes from the orbifold fundamental group of M_(g,r), in particular
when the fibres are good only outside a subset of complex codimension one.

Part 1 is the fibration argument: if a map E → Y x M lifts paths and lifts squares relative to three
sides (as Serre fibrations do), has path connected and simply connected fibre and Y is simply connected
(Y = X^r with X rationally connected), then the map on fundamental groups to M is an isomorphism.

Part 2 treats a bad divisor. Let G be the common fundamental group over the good open part, let mu i be
the meridian of the i-th component D i of the bad divisor, and let the preimage of D i have components
D i j of multiplicity m i j; the meridian of D i j maps to a conjugate of mu i ^ (m i j). Filling in the
divisors divides G by the normal closures of these elements (upstairs) and of the mu i (downstairs).
The upstairs subgroup depends only on the gcd over j of the multiplicities; gcd one for every i gives an
isomorphism, and the condition is sharp.
-/

open unitInterval

namespace OMA.S_mo_265144

/-- Three sides of the square: the bottom and the two vertical sides. -/
def ThreeSides : Set (I × I) := {x | x.2 = 0 ∨ x.1 = 0 ∨ x.1 = 1}

/-- Lifting of paths, and of squares relative to three sides: the cases n = 0 and n = 1 of the
relative lifting property defining Serre fibrations. -/
structure LowSerre {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (p : C(E, B)) : Prop where
  path : ∀ (e : E) (c : C(I, B)), c 0 = p e → ∃ c' : C(I, E), c' 0 = e ∧ ∀ t, p (c' t) = c t
  square : ∀ (h : C(I × I, B)) (f : C(ThreeSides, E)), (∀ x, p (f x) = h x) →
    ∃ h' : C(I × I, E), (∀ x : ThreeSides, h' x = f x) ∧ ∀ x, p (h' x) = h x

/-- Normal closure of the meridians upstairs. -/
def upstairs {G ι : Type} [Group G] {κ : ι → Type} (mu : ι → G) (m : ∀ i, κ i → ℕ)
    (c : ∀ i, κ i → G) : Subgroup G :=
  Subgroup.normalClosure {x | ∃ i j, x = c i j * mu i ^ m i j * (c i j)⁻¹}

/-- Normal closure of the meridians downstairs. -/
def downstairs {G ι : Type} [Group G] (mu : ι → G) : Subgroup G :=
  Subgroup.normalClosure (Set.range mu)

theorem main :
    -- Part 1: the fibration argument
    (∀ (E B : Type) [TopologicalSpace E] [TopologicalSpace B] (p : C(E, B)), LowSerre p → ∀ e : E,
      (PathConnectedSpace (p ⁻¹' {p e}) → Function.Surjective (FundamentalGroup.map p e)) ∧
      (SimplyConnectedSpace (p ⁻¹' {p e}) → Function.Bijective (FundamentalGroup.map p e))) ∧
    (∀ (E Y M : Type) [TopologicalSpace E] [TopologicalSpace Y] [TopologicalSpace M]
      [SimplyConnectedSpace Y] (p : C(E, Y × M)), LowSerre p → ∀ e : E,
      SimplyConnectedSpace (p ⁻¹' {p e}) →
      Function.Bijective (FundamentalGroup.map (ContinuousMap.snd.comp p) e)) ∧
    -- Part 2: filling in the bad divisor
    (∀ (G ι : Type) [Group G] (κ : ι → Type) [∀ i, Fintype (κ i)] (mu : ι → G)
      (m : ∀ i, κ i → ℕ) (c : ∀ i, κ i → G),
      upstairs mu m c = downstairs (fun i => mu i ^ (Finset.univ.gcd (m i))) ∧
      upstairs mu m c ≤ downstairs mu ∧
      ((∀ i, Finset.univ.gcd (m i) = 1) → upstairs mu m c = downstairs mu)) ∧
    -- the gcd condition is sharp, already for one divisor and infinite cyclic G
    (∀ (κ : Type) [Fintype κ] (m : κ → ℕ) (c : κ → Multiplicative ℤ),
      upstairs (ι := Unit) (fun _ => Multiplicative.ofAdd (1 : ℤ)) (fun _ => m) (fun _ => c)
        = downstairs (ι := Unit) (fun _ => Multiplicative.ofAdd (1 : ℤ)) ↔
      Finset.univ.gcd m = 1) := by
  sorry

end OMA.S_mo_265144
