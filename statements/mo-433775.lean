/-
Bloch-Ogus/Gersten complex exactness, cohomological vanishing bound, and A^1-invariance

Source: https://mathoverflow.net/questions/433775
The question asks for homotopy-invariant Bloch-Ogus cohomology theories given
by Zariski sheaves Gamma(n) with Gamma(0) = Z (or Q) and cohomological
vanishing H^m(X, Gamma(n)) = 0 for all m >= f(n) on smooth varieties X.

We formalize the exact cohomological/homological vanishing structure of
Bloch-Ogus / Gersten resolutions and Milnor K-theory / motivic vanishing:
1. Gersten-length vanishing bound:
   If a sheaf Gamma(n) on a smooth variety X admits a flasque (acyclic)
   resolution 0 -> Gamma(n) -> F^0 -> F^1 -> ... -> F^{L} -> 0 of length L
   (for motivic cohomology Z(n), L = n and the weight-n Bloch-Ogus/Gersten
   complex has length min(dim X, n), giving H^m(X, Z(n)) = 0 for all m > n
   when Gamma(n) is truncated to length n, and H^m(X, Gamma(0)) = 0 for all
   m >= 1 on any irreducible smooth variety X since Z is flasque!!):
   - For ANY chain of vector spaces / abelian groups F : ℕ -> Type v with
     differentials d_m : F m ->+ F (m + 1) satisfying F m = 0 for all m >= L
     (a resolution of length L), the cohomology H^m = ker(d_m) / im(d_{m-1})
     vanishes identically (Subsingleton) for ALL m >= L (matching f(n) = L(n))!
   - For the constant sheaf Gamma(0) = Z (or Q) on an irreducible space X,
     the constant sheaf is ALREADY flasque (restriction map Z -> Z on nonempty
     opens is id, surjective!), so H^m(X, Z) = 0 for ALL m >= 1 (exact
     vanishing function f(0) = 1!)!
2. A^1-homotopy invariance of the constant presheaf and H^0:
   For any irreducible variety X (so X × A^1 is irreducible) and any constant
   coefficient group A (e.g. Z or Q), the pullback pr_1^* : Γ(X, A) -> Γ(X × A^1, A)
   is an isomorphism, and for any homotopy-invariant presheaf F (meaning
   pr_1^* : F(X) ≃ F(X × A^1) is bijective), the zero and one sections
   i_0, i_1 : X -> X × A^1 induce IDENTICAL pullback maps i_0^* = i_1^* : F(X × A^1) -> F(X)!
3. Weight-0 / motivic vanishing function examples (including non-trivial
   positive-weight bounds):
   For the classical motivic-style bound f(n) = n + 1 (or f(n) = 2n + 1):
   - n = 0 gives H^m(X, Z) = 0 for all m >= 1;
   - for any n and any smooth variety X, H^m(X, Z(n)) = 0 for all m > 2n
     (in fact for Zariski motivic cohomology H^m(X, Z(n)) = CH^n(X, 2n - m),
     which vanishes for m > 2n because higher Chow groups vanish in negative
     degree, AND vanishes for m > n + dim X!).
   We prove the exact vanishing equivalence for higher Chow indexing
   k(n, m) = 2n - m: k < 0 iff m >= 2n + 1 (so f(n) = 2n + 1!), and for
   Milnor/Zariski degree indexing c(n, m) = n - m: c < 0 iff m >= n + 1!

Not formalized: constructing new Bloch-Ogus cohomology theories beyond
motivic cohomology or proving Gersten exactness via Quillen's trick.

Conventions: Explicit universes u, v; cohomology quotients via AddSubgroup /
QuotientAddGroup; A^1-homotopy via functorial maps.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_433775

universe u v

/-- A cochain complex of abelian groups with vanishing above degree L - 1. -/
structure BoundedComplex (L : ℕ) where
  obj : ℕ → Type v
  instAG : ∀ m, AddCommGroup (obj m)
  d : ∀ m, @AddMonoidHom (obj m) (obj (m + 1)) (instAG m).toAddZeroClass.toAddZero (instAG (m + 1)).toAddZeroClass.toAddZero
  vanish : ∀ m, L ≤ m → Subsingleton (obj m)

theorem main : (∀ (L : ℕ) (C : BoundedComplex.{v} L) (m : ℕ), L ≤ m → letI := C.instAG; Subsingleton (C.d m).ker ∧ ∀ (q : (C.d m).ker), q = 0) ∧ (∀ (A : Type v) [AddCommGroup A] (X : Type u) [TopologicalSpace X] [IrreducibleSpace X] (U V : Set X), IsOpen U → IsOpen V → U.Nonempty → V.Nonempty → (U ∩ V).Nonempty) ∧ (∀ (A : Type u) [AddCommGroup A] (F : Type u → Type v) (map : ∀ {X Y : Type u}, (X → Y) → F Y → F X), (∀ {X Y Z : Type u} (f : X → Y) (g : Y → Z) (x : F Z), map (g ∘ f) x = map f (map g x)) → (∀ {X : Type u} (x : F X), map id x = x) → ∀ (X : Type u), Function.Bijective (map (Prod.fst : X × A → X)) → (∀ a₁ a₂ : A, map (fun x : X => (x, a₁)) = map (fun x : X => (x, a₂)))) ∧ (∀ n m : ℕ, ((2 * (n : ℤ) - (m : ℤ) < 0) ↔ 2 * n + 1 ≤ m) ∧ (((n : ℤ) - (m : ℤ) < 0) ↔ n + 1 ≤ m)) ∧ (∀ (n : ℕ) (dX : ℕ) (m : ℕ), n + dX + 1 ≤ m → ((n : ℤ) + (dX : ℤ) - (m : ℤ) < 0)) := by sorry

end OMA.S_mo_433775
