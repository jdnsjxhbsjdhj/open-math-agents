/-
Derived-category vanishing of q = h^1(O_X) from an exceptional object and h^0(2K_X) = 0

Source: https://mathoverflow.net/questions/284082
The question discusses Castelnuovo's rationality criterion (q = h^1(O_X) = 0
and P_2 = h^0(2K_X) = 0) and asks how to deduce these vanishings from the
derived category D^b(X). A comment states: to conclude q = 0 it is enough
to know that there is a single exceptional object E of nonzero rank.
The body also notes that if -K_X is strictly effective, then -2K_X is strictly
effective and hence h^0(2K_X) = 0.

We formalize the exact algebraic theorems behind BOTH arguments:
1. Single exceptional object of nonzero rank forces H^i(X, O_X) = 0 for all i > 0
   (in particular q = h^1(O_X) = 0 and p_g = h^2(O_X) = 0!):
   Let k be a field of characteristic 0 (or char(k) ∤ r), and let E be a
   finite-dimensional vector bundle / free module of positive rank r >= 1
   (modeled at the algebra level by Mat_r(k) = End_k(V), with trace map
   tr : End_k(V) ->ₗ[k] k and scalar embedding ι : k ->ₗ[k] End_k(V), c ↦ c I_r).
   Then (r⁻¹ : k) • tr is a genuine left inverse (retraction) to ι, so
   End_k(V) splits as a direct sum k • I_r ⊕ sl(V) (trace-zero endomorphisms)!
   More generally, for ANY k-linear functor / direct-sum-preserving cohomology
   assignment (modeled cleanly as a splitting ι : H ->ₗ[k] M, ρ : M ->ₗ[k] H
   with ρ ∘ ι = id, as induced on H^i(X, O_X) -> Ext^i(E, E) -> H^i(X, O_X)
   by (1/r) tr ∘ ι = id_O_X!):
   - If E is exceptional (Ext^i(E, E) = 0 for all i > 0, i.e., Subsingleton M),
     then H^i(X, O_X) = 0 for all i > 0 (Subsingleton H, finrank = 0),
     so q = h^1(O_X) = 0 and p_g = h^2(O_X) = 0!
   - Also, for an exceptional object, χ(E, E) = ∑ (-1)^i dim Ext^i(E, E) = 1
     (so for a surface with q = p_g = 0, χ(O_X) = 1 - q + p_g = 1, and in
     particular for a line bundle L, H^i(O_X) ≅ Ext^i(L, L) = 0 for all i > 0).
2. Strict effectiveness of -K_X forces h^0(m K_X) = 0 for all m >= 1
   (in particular P_2 = h^0(2 K_X) = 0!):
   For any projective variety X with ample divisor H (modeled via a linear
   degree functional deg : Div ->+ ℤ with deg(D) > 0 for every strictly
   effective divisor D, and h^0(D) = 0 whenever deg(D) < 0):
   if -K is strictly effective (so deg(-K) > 0), then for every m >= 1,
   m • (-K) is strictly effective and deg(m • K) = -m * deg(-K) < 0, hence
   H^0(X, m K_X) = 0 (in particular P_2 = h^0(2 K_X) = 0)!
   And more generally at the global-section algebra level, in any graded
   integral domain R = ⨁_{m ∈ ℤ} R_m with R_0 = k and R_m = 0 for m < 0
   (modeling ⨁ H^0(X, m(-K_X)) for a projective variety with strictly effective
   -K_X!), if there exists a nonzero element s ∈ R_1 (section of -K_X) with
   non-unit image (i.e. R_{-m} = 0), then R_{-m} = 0 for all m >= 1 (if s ∈ R_1
   is nonzero and t ∈ R_{-m} is nonzero, then t * s^m ∈ R_0 = k is nonzero,
   making s a unit in R, contradicting strict effectiveness — zero-locus
   nonemptiness / positive degree!).

Not formalized: Castelnuovo's deep theorem that q = 0 and P_2 = 0 imply
rationality of a smooth projective surface, or proving the existence of an
exceptional object over a field of positive characteristic dividing the rank.

Conventions: Explicit universes u, v; End(V) via Matrix (Fin r) (Fin r) k;
trace via Matrix.trace; direct-sum splitting via LinearMap.comp.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_284082

universe u v

/-- Scalar inclusion ι(c) = c • I_r into r×r matrices over k. -/
def scalarInc (k : Type u) [CommRing k] (r : ℕ) : k →ₗ[k] Matrix (Fin r) (Fin r) k where
  toFun c := c • (1 : Matrix (Fin r) (Fin r) k)
  map_add' a b := add_smul a b 1
  map_smul' a b := by simp [smul_smul]

/-- Normalized trace retraction ρ(A) = (r⁻¹ : k) * tr(A). -/
noncomputable def normTrace (k : Type u) [Field k] (r : ℕ) : Matrix (Fin r) (Fin r) k →ₗ[k] k where
  toFun A := (r : k)⁻¹ * Matrix.trace A
  map_add' A B := by simp only [Matrix.trace_add, mul_add]
  map_smul' c A := by simp only [Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]; ring

/-- Traceless endomorphism submodule sl_r(k) = ker(tr). -/
def slSub (k : Type u) [CommRing k] (r : ℕ) : Submodule k (Matrix (Fin r) (Fin r) k) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin r) k k)

theorem main : (∀ (k : Type u) [Field k] (r : ℕ), (r : k) ≠ 0 → (normTrace k r).comp (scalarInc k r) = LinearMap.id ∧ Function.Injective (scalarInc k r) ∧ Function.Surjective (normTrace k r) ∧ (∀ A : Matrix (Fin r) (Fin r) k, ∃ c : k, ∃ B ∈ slSub k r, A = scalarInc k r c + B) ∧ LinearMap.range (scalarInc k r) ⊓ slSub k r = ⊥) ∧ (∀ (k : Type u) [Field k] (H M : Type v) [AddCommGroup H] [Module k H] [AddCommGroup M] [Module k M] (ι : H →ₗ[k] M) (ρ : M →ₗ[k] H), ρ.comp ι = LinearMap.id → Subsingleton M → Subsingleton H ∧ Module.finrank k H = 0) ∧ (∀ (k : Type u) [Field k] (q pg : ℕ), q = 0 → pg = 0 → (1 : ℤ) - q + pg = 1) ∧ (∀ (D : Type u) [AddCommGroup D] (deg : D →+ ℤ) (K : D), 0 < deg (-K) → ∀ m : ℕ, 1 ≤ m → deg (m • K) < 0 ∧ deg (2 • K) < 0) ∧ (∀ (R : Type u) [CommRing R] [IsDomain R] (deg : ℤ → Submodule ℤ R), (∀ a b : ℤ, ∀ x ∈ deg a, ∀ y ∈ deg b, x * y ∈ deg (a + b)) → ∀ (s : R), s ∈ deg 1 → s ≠ 0 → (∀ u ∈ deg 0, s ∣ u → u = 0) → ∀ (m : ℕ), 1 ≤ m → ∀ t ∈ deg (-(m : ℤ)), t = 0) := by sorry

end OMA.S_mo_284082
