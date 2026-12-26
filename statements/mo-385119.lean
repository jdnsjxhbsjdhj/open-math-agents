/-
Formal completions and Galois descent for vector bundles over general fields

Source: https://mathoverflow.net/questions/385119
For a smooth projective variety X over a non-algebraically closed field k and
a subvariety Y (e.g. an ample divisor with dim X >= 3), the question asks
whether Grothendieck's Lefschetz condition Leff(Y, X) holds (equivalence of
vector bundles on a neighborhood of Y and on the formal neighborhood Y_hat).

We formalize the exact commutative-algebra and Galois-descent foundations
governing formal neighborhoods and descent from k_bar to k:
1. I-adic formal completion as inverse limit: for any commutative ring R and
   ideal I, the subring Rhat I of prod_n (R / I^n) consisting of compatible
   sequences carries a canonical ring homomorphism toHat I : R ->+* Rhat I
   whose kernel is precisely inf_n I^n.
2. Krull intersection injectivity: when R is a Noetherian domain and I != top
   (or when R is a Noetherian local ring and I <= maximalIdeal R), toHat I is
   injective; hence for any r, s : Nat, the induced map
   Matrix (Fin r) (Fin s) R -> Matrix (Fin r) (Fin s) (Rhat I) is injective
   (morphisms of finite free bundles on a neighborhood are uniquely determined
   by their formal restrictions).
3. Galois descent for matrices (vector-bundle morphisms) over any field k:
   for any Galois extension L / k, a matrix A : Matrix (Fin r) (Fin s) L is
   fixed entrywise by every sigma in Gal(L / k) if and only if there exists
   a unique matrix B : Matrix (Fin r) (Fin s) k such that
   B.map (algebraMap k L) = A.

Not formalized: Grothendieck algebraization / Leff(Y, X) equivalence for
arbitrary coherent locally free sheaves on ample divisors over arbitrary fields.

Conventions: Commutative rings R and fields k, L live in universe u.
Credit: @yhay81
-/
import Mathlib

universe u

namespace OMA.S_mo_385119

/-- The I-adic formal completion of R as the inverse-limit subring of prod_n (R / I^n). -/
def formalComp (R : Type u) [CommRing R] (I : Ideal R) :
    Subring (∀ n : ℕ, R ⧸ I ^ n) where
  carrier := { f | ∀ n : ℕ,
    Ideal.Quotient.factor (Ideal.pow_le_pow_right n.le_succ) (f (n + 1)) = f n }
  one_mem' := fun _ => map_one _
  zero_mem' := fun _ => map_zero _
  mul_mem' := fun {a b} ha hb n => by
    change Ideal.Quotient.factor _ (a (n + 1) * b (n + 1)) = a n * b n
    rw [map_mul, ha n, hb n]
  add_mem' := fun {a b} ha hb n => by
    change Ideal.Quotient.factor _ (a (n + 1) + b (n + 1)) = a n + b n
    rw [map_add, ha n, hb n]
  neg_mem' := fun {a} ha n => by
    change Ideal.Quotient.factor _ (- a (n + 1)) = - a n
    rw [map_neg, ha n]

/-- Canonical map from R into its I-adic formal completion. -/
def toFormalComp (R : Type u) [CommRing R] (I : Ideal R) :
    R →+* formalComp R I where
  toFun r := ⟨fun n => Ideal.Quotient.mk (I ^ n) r, fun _ => rfl⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' a b := Subtype.ext (funext fun _ => map_mul _ a b)
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' a b := Subtype.ext (funext fun _ => map_add _ a b)

theorem main : (∀ (R : Type u) [CommRing R] (I : Ideal R), RingHom.ker (toFormalComp R I) = ⨅ n : ℕ, I ^ n) ∧ (∀ (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] (I : Ideal R), I ≠ ⊤ → Function.Injective (toFormalComp R I) ∧ ∀ (r s : ℕ), Function.Injective (fun M : Matrix (Fin r) (Fin s) R => M.map (toFormalComp R I))) ∧ (∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (I : Ideal R), I ≤ IsLocalRing.maximalIdeal R → Function.Injective (toFormalComp R I)) ∧ (∀ (k L : Type u) [Field k] [Field L] [Algebra k L] [IsGalois k L] (r s : ℕ) (A : Matrix (Fin r) (Fin s) L), (∀ (σ : L ≃ₐ[k] L) (i : Fin r) (j : Fin s), σ (A i j) = A i j) ↔ ∃! (B : Matrix (Fin r) (Fin s) k), B.map (algebraMap k L) = A) := by sorry

end OMA.S_mo_385119
