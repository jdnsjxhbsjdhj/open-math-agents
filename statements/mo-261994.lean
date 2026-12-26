import Mathlib

/-!
# A signed root-string branching rule for Hall–Littlewood polynomials

Source: https://mathoverflow.net/questions/261994 (Igor Makhlin)
Related work: van Diejen and Emsiz, Branching formula for
Macdonald–Koornwinder polynomials, arXiv:1408.2280.
Credit: @asieke

Work on the whole weight lattice, including central directions.
Use the positive roots eᵢ ± eⱼ for i < j, adding the eᵢ in B and
2eᵢ in C, with all signed permutations in B and C and even signed
permutations in D. Keep the roots not involving the first coordinate
for the smaller rank. Its Weyl group fixes the first coordinate, so
a lower Hall polynomial indexed by (m,μ) already contains the
monomial x₁^m. In particular the last coordinate of a dominant D
weight may have either sign. One can double the lattice coordinates
and the roots together to include half-integral weights. Use ordinary
dot product and height (n,n-1,...,1) dotted with the coordinates.
These choices have the usual chamber properties listed below.
The same proof works for other compatible parabolic data.

Read an exponential polynomial by its coefficient at x. Write Sₐ
for the shift f(x) ↦ f(x+a). A string is multiplication by
(u-v exp(-a))/(1-c exp(-a)), expanded geometrically toward lower
weights. All sums in a walk from one weight are finite at a given
coefficient. Its first term has weight u, and a drop by j copies of
the root has weight (uc-v)c^(j-1) for j positive.

With A empty, the walk is exactly the Weyl symmetrization in the
question. Changing wα from negative to positive in the exponent
fraction changes the numerator pair from (1,t) to (t,1).
The normalizer is the stabilizer Poincaré sum, since each inversion
contributes t. With A the lower positives, the very same walk gives
the branching coefficient at a lower dominant weight. On lower
roots, only inversions can give nonzero drops, now of weight
(t²-1)t^(j-1). No lower Hall polynomials have to be computed to
obtain these coefficients. This is a signed rule. It can be
iterated down a chain of ranks.
-/

namespace OMA.S_mo_261994
open Finset
open scoped Classical
noncomputable section

structure WeightSpace (L : Type) [AddCommGroup L] where
  h : L →+ ℤ
  dot : L →+ L →+ ℤ
  symm : ∀ x y, dot x y = dot y x
  definite : ∀ x, x ≠ 0 → 0 < dot x x
  ball : ℤ → Finset L
  inside : ∀ x m, x ∈ ball m ↔ dot x x ≤ m

structure Chamber (L : Type) [AddCommGroup L] where
  roots : Finset L
  simple : Finset L
  refl : L → (L ≃+ L)
  weyl : Finset (L ≃+ L)

variable {L K : Type} [AddCommGroup L] [Field K] (D : WeightSpace L) (R : Chamber L)

def Dom (x : L) := ∀ a ∈ R.roots, 0 ≤ D.dot x a

structure Based : Prop where
  positive : ∀ a ∈ R.roots, 0 < D.h a
  subset : R.simple ⊆ R.roots
  reverse : ∀ a ∈ R.simple, R.refl a a = -a
  square : ∀ a ∈ R.simple, Function.Involutive (R.refl a)
  string : ∀ a ∈ R.simple, ∀ x, ∃ k : ℤ, R.refl a x = x + k • a
  others : ∀ a ∈ R.simple, ∀ b ∈ R.roots, b ≠ a → R.refl a b ∈ R.roots
  raises : ∀ x, ¬ Dom D R x → ∃ a ∈ R.simple, D.h x < D.h (R.refl a x)
  norm : ∀ a ∈ R.simple, ∀ x, D.dot (R.refl a x) (R.refl a x) = D.dot x x
  identity : AddEquiv.refl L ∈ R.weyl
  left : ∀ a ∈ R.simple, ∀ w ∈ R.weyl, w.trans (R.refl a) ∈ R.weyl
  orthogonal : ∀ w ∈ R.weyl, ∀ x y, D.dot (w x) (w y) = D.dot x y
  signs : ∀ w ∈ R.weyl, ∀ a ∈ R.roots, w.symm a ∈ R.roots ∨ -w.symm a ∈ R.roots
  fundamental : ∀ w ∈ R.weyl, ∀ x, Dom D R x → Dom D R (w x) → w x = x

structure Parabolic (S : Chamber L) : Prop where
  roots : S.roots ⊆ R.roots
  generators : ∀ a ∈ S.simple, a ∈ R.simple ∧ S.refl a = R.refl a

structure Factor (K : Type) where
  c : K
  u : K
  v : K

def stringOp (a : L) (z : Factor K) (f : L → K) (x : L) : K :=
  z.u * f x + (z.u * z.c - z.v) *
    ∑ᶠ k : ℕ, z.c ^ k * f (x + (k+1) • a)

def walk (z : L → Factor K) (f : L → K) : List L → L → K
  | [] => f
  | a :: l => stringOp a (z a) (walk z f l)

def atom (y : L) (x : L) : K := if x = y then 1 else 0

def factor (t : K) (A : Finset L) (w : L ≃+ L) (a : L) : Factor K :=
  ⟨if a ∈ A then t else 1,
   if w.symm a ∈ R.roots then 1 else t,
   if w.symm a ∈ R.roots then t else 1⟩

def poincare (t : K) (y : L) : K :=
  ∑ w ∈ R.weyl, if w y = y then ∏ a ∈ R.roots, (factor R t ∅ w a).u else 0

def flow (t : K) (A : Finset L) (y x : L) : K :=
  (poincare R t y)⁻¹ * ∑ w ∈ R.weyl,
    walk (factor R t A w) (atom (w y)) R.roots.toList x

def hall (t : K) (y : L) := flow R t ∅ y

def labels (y : L) := (D.ball (D.dot y y)).filter (Dom D R)

/-- Multiply by a finite product of binomials with coefficient pairs p(a).
This uses no series expansions. -/
def binomials (p : L → K × K) (f : L → K) : List L → L → K
  | [] => f
  | a::l => fun x => (p a).1 * binomials p f l x - (p a).2 * binomials p f l (x+a)

/-- Numerator from the source formula after clearing the common denominator. -/
def numerator (t : K) (y x : L) :=
  ∑ w ∈ R.weyl, binomials
    (fun a => if w.symm a ∈ R.roots then (1,t) else (t,1))
    (atom (w y)) R.roots.toList x

theorem main :
    ∀ {L K : Type} [AddCommGroup L] [Field K] [CharZero K]
      (D : WeightSpace L) (R S : Chamber L), Based D R → Based D S → Parabolic R S →
      ∀ t : K,
      (Transcendental ℚ t → (∀ y, poincare R t y ≠ 0) ∧ (∀ y, poincare S t y ≠ 0)) ∧
      ∀ y, Dom D R y → poincare R t y ≠ 0 →
        (∀ m ∈ labels D S y, poincare S t m ≠ 0) →
          (∀ x, poincare R t y *
            binomials (fun _ => (1,1)) (hall R t y) R.roots.toList x = numerator R t y x) ∧
          (∀ x, D.dot y y < D.dot x x → hall R t y x = 0) ∧
          (∀ x, hall R t y x =
            ∑ m ∈ labels D S y, flow R t S.roots y m * hall S t m x) := by
  sorry

end
end OMA.S_mo_261994
