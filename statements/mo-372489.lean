import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Verschiebung

/-!
# Why diamonds are only defined in characteristic p

Source: https://mathoverflow.net/questions/372489

Partial formalization of the core algebraic and categorical obstructions explaining
why Scholze's diamonds are defined as sheaves on characteristic-p perfectoid spaces
rather than on all (mixed-characteristic) perfectoid spaces:

1. Characteristic-p exclusivity of Frobenius: for any prime p and any commutative ring
   R of characteristic p, x ↦ x^p is a ring endomorphism, whereas in any commutative
   ring of characteristic 0 (for p ≥ 2), x ↦ x^p is never additive.
2. Subterminality collapse on mixed-characteristic bases: for every commutative ring R,
   there is at most one ring homomorphism ℚ →+* R (`Subsingleton (ℚ →+* R)`), and for
   any subterminal object Q in a site/category, the Yoneda diagonal h_Q → h_Q × h_Q is
   bijective (collapsing Spa(ℚ_p) ×_{Spa(ℤ_p)} Spa(ℚ_p) ≃ Spa(ℚ_p) over all spaces).
3. Inverse-limit perfection (tilting) in characteristic p: for any commutative ring R
   of characteristic p, the inverse limit R^♭ = lim_{x ↦ x^p} R carries a canonical
   commutative ring structure of characteristic p with bijective Frobenius, and satisfies
   the universal property (A →+* R^♭) ≃ (A →+* R) for every perfect characteristic-p ring A.
4. Infinite Frobenius orbit of distinct characteristic-0 untilt kernels in W(R):
   for every prime p, there exists a perfect integral domain R of characteristic p with
   a nonzero non-unit t (explicitly the p-divisible polynomial ring 𝔽_p[t^{ℕ[1/p]}]),
   and for any integral domain R of characteristic p and any nonzero non-unit t ∈ R,
   the degree-1 primitive Witt elements ξ_n = p + [t^{p^n}] ∈ W(R) satisfy
   W(Φ)(ξ_n) = ξ_{n+1} and generate pairwise distinct ideals (ξ_n) ⊂ W(R) for all n ∈ ℕ
   (so the fiber of characteristic-0 untilts over R is infinite and its diagonal
   U → U × U is strictly non-surjective).
-/

namespace OMA.S_mo_372489

/-- Inverse-limit perfection (algebraic tilt) `R^♭ = lim_{x ↦ x^p} R` of a ring `R`
of prime characteristic `p`. -/
def CharPPerfection (R : Type*) [CommRing R] (p : ℕ) : Type _ :=
  { x : ℕ → R // ∀ n, x (n + 1) ^ p = x n }

/-- The 0-th projection `R^♭ → R`. -/
def perfectionProj {R : Type*} [CommRing R] {p : ℕ} (x : CharPPerfection R p) : R :=
  x.1 0

/-- The degree-1 primitive Witt elements `ξ_n = p + [t^{p^n}]` in `W(R)`. -/
noncomputable def untiltElem (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    (t : R) (n : ℕ) : WittVector p R :=
  (p : WittVector p R) + WittVector.teichmuller p (t ^ (p ^ n))

/-- The characteristic-p obstructions and untilt-orbit theorem answering why diamonds
are defined on characteristic-p perfectoid spaces. -/
theorem main :
    -- (1) Frobenius is a ring endomorphism in char p, and never additive in char 0 (p ≥ 2).
    (∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p],
      ∃ f : R →+* R, ∀ x : R, f x = x ^ p) ∧
    (∀ (p : ℕ), 2 ≤ p → ∀ (R : Type) [CommRing R] [CharZero R],
      ∃ x y : R, (x + y) ^ p ≠ x ^ p + y ^ p) ∧
    -- (2) ℚ is subterminal in CommRing^op, and any subterminal object has bijective diagonal.
    (∀ (R : Type) [CommRing R], Subsingleton (ℚ →+* R)) ∧
    (∀ (Obj : Type) (Hom : Obj → Obj → Type) (Q : Obj),
      (∀ X, Subsingleton (Hom X Q)) →
      ∀ X, Function.Bijective (fun f : Hom X Q => (f, f))) ∧
    -- (3) Inverse-limit perfection R^♭ in char p is a perfect char-p ring with universal property.
    (∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p],
      ∃ (instCR : CommRing (CharPPerfection R p))
        (π : @RingHom (CharPPerfection R p) R instCR.toNonAssocSemiring _),
        (∀ x, π x = perfectionProj x) ∧
        @CharP (CharPPerfection R p) instCR.toAddMonoidWithOne p ∧
        Function.Bijective (fun x : CharPPerfection R p => @HPow.hPow _ _ _ (@instHPow _ _ instCR.toMonoid.toPow) x p) ∧
        (∀ (A : Type) [CommRing A] [CharP A p],
          Function.Bijective (fun a : A => a ^ p) →
          Function.Bijective (fun (g : @RingHom A (CharPPerfection R p) _ instCR.toNonAssocSemiring) => π.comp g))) ∧
    -- (4) Infinite Frobenius orbit of pairwise distinct untilt ideals in W(R) over a perfect char-p domain.
    (∀ (p : ℕ) [Fact p.Prime],
      (∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : CharP R p) (t : R),
        Function.Bijective (fun x : R => x ^ p) ∧ t ≠ 0 ∧ ¬ IsUnit t) ∧
      (∀ (R : Type) [CommRing R] [IsDomain R] [CharP R p] (t : R),
        t ≠ 0 → ¬ IsUnit t →
        (∀ n : ℕ, WittVector.map (frobenius R p) (untiltElem p t n) = untiltElem p t (n + 1)) ∧
        Function.Injective (fun n : ℕ => Ideal.span ({untiltElem p t n} : Set (WittVector p R))) ∧
        ¬ Function.Surjective (fun (I : Set.range (fun n : ℕ => Ideal.span ({untiltElem p t n} : Set (WittVector p R)))) => (I, I)))) := by
  sorry

end OMA.S_mo_372489
