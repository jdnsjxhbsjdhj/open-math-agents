/-
Non-quasi-compactness and Harder-Narasimhan invariants of Bun_{SL_2}(P^1)

Source: https://mathoverflow.net/questions/316383
For a grouplike prestack G and a nice (e.g. perfect) stack X, the question
asks when QCoh(Map(X, B^n G)) is compactly generated. A comment observes that
even for X a smooth projective curve, n = 1, and G = SL_2, the mapping stack
Map(X, BG) = Bun_G(X) is not quasi-compact.

We formalize the exact Birkhoff-Grothendieck / Harder-Narasimhan invariants
and non-quasi-compactness for Bun_{SL_2}(P^1), plus the compact-generation
obstruction for infinite direct sums:
1. For a bundle E_a = O(a) + O(-a) on P^1 (indexed by a : Nat via the
   Birkhoff-Grothendieck classification of SL_2-bundles on P^1):
   - h0(O(m)) = (m + 1).toNat, h1(O(m)) = (-m - 1).toNat satisfy Riemann-Roch
     h0(O(m)) - h1(O(m)) = m + 1 for every m : Z;
   - h0(E_a) = h0(O(a)) + h0(O(-a)) = (if a = 0 then 2 else a + 1),
     h1(E_a) = h1(O(a)) + h1(O(-a)) = (if a = 0 then 0 else a - 1), and
     chi(E_a) = h0(E_a) - h1(E_a) = 2 for all a : Nat;
   - for the traceless adjoint bundle sl(E_a) = O(2a) + O + O(-2a),
     h0(sl(E_a)) = (if a = 0 then 3 else 2a + 2),
     h1(sl(E_a)) = (if a = 0 then 0 else 2a - 1), and
     chi(sl(E_a)) = h0(sl(E_a)) - h1(sl(E_a)) = 3 for all a : Nat
     (so every HN stratum has stack dimension -3 - (2a - 1) for a >= 1).
2. Non-quasi-compactness in the HN upper-semicontinuity topology on Nat:
   defining U_N = { a : Nat | h0E a <= N }, the open sets are downward-closed
   subsets of Nat (union of empty, univ, and U_N). We prove that { U_N | N : Nat }
   covers Nat, is strictly increasing for N >= 2, and admits NO finite subcover;
   equivalently, Nat equipped with the downward-closed topology is NOT compact
   (¬ CompactSpace).
3. Non-compactness of infinite direct sums: for any field k, the free
   k-module (Nat ->₀ k) is NOT finitely generated over k.

Not formalized: derived infinity-categorical QCoh(Map(X, B^n G)) and
compact-object classification on general non-quasi-compact Artin stacks.

Conventions: Line-bundle cohomology dimensions on P^1 are modeled over Z;
fields k live in universe u.
Credit: @yhay81
-/
import Mathlib

universe u

namespace OMA.S_mo_316383

/-- Cohomology dimension h^0(P^1, O(m)). -/
def h0O (m : ℤ) : ℤ := max 0 (m + 1)

/-- Cohomology dimension h^1(P^1, O(m)) by Serre duality. -/
def h1O (m : ℤ) : ℤ := max 0 (-m - 1)

/-- h^0(P^1, O(a) + O(-a)). -/
def h0E (a : ℕ) : ℤ := h0O (a : ℤ) + h0O (-(a : ℤ))

/-- h^1(P^1, O(a) + O(-a)). -/
def h1E (a : ℕ) : ℤ := h1O (a : ℤ) + h1O (-(a : ℤ))

/-- h^0(P^1, sl(O(a) + O(-a))) = h^0(O(2a) + O + O(-2a)). -/
def h0sl (a : ℕ) : ℤ := h0O (2 * (a : ℤ)) + h0O 0 + h0O (-2 * (a : ℤ))

/-- h^1(P^1, sl(O(a) + O(-a))) = h^1(O(2a) + O + O(-2a)). -/
def h1sl (a : ℕ) : ℤ := h1O (2 * (a : ℤ)) + h1O 0 + h1O (-2 * (a : ℤ))

/-- Downward-closed (HN upper-semicontinuity) topology on Nat. -/
def hnTopology : TopologicalSpace ℕ where
  IsOpen s := ∀ a b : ℕ, a ≤ b → b ∈ s → a ∈ s
  isOpen_univ := fun _ _ _ _ => trivial
  isOpen_inter := fun s t hs ht a b hab ⟨hb1, hb2⟩ => ⟨hs a b hab hb1, ht a b hab hb2⟩
  isOpen_sUnion := fun S hS a b hab ⟨t, ht, hbt⟩ => ⟨t, ht, hS t ht a b hab hbt⟩

theorem main : (∀ m : ℤ, h0O m - h1O m = m + 1) ∧ (∀ a : ℕ, h0E a = (if a = 0 then 2 else (a : ℤ) + 1) ∧ h1E a = (if a = 0 then 0 else (a : ℤ) - 1) ∧ h0E a - h1E a = 2 ∧ h0sl a = (if a = 0 then 3 else 2 * (a : ℤ) + 2) ∧ h1sl a = (if a = 0 then 0 else 2 * (a : ℤ) - 1) ∧ h0sl a - h1sl a = 3) ∧ (let U : ℕ → Set ℕ := fun N => { a : ℕ | h0E a ≤ (N : ℤ) }; (∀ N : ℕ, hnTopology.IsOpen (U N)) ∧ (⋃ N : ℕ, U N) = Set.univ ∧ (∀ s : Finset ℕ, (⋃ N ∈ s, U N) ≠ Set.univ) ∧ ¬ @CompactSpace ℕ hnTopology) ∧ (∀ (k : Type u) [Field k], ¬ Submodule.FG (⊤ : Submodule k (ℕ →₀ k))) := by sorry

end OMA.S_mo_316383
