/-
Calabi-Yau threefold projectivity via density of H^2(X, Q) and Hodge diamond

Source: https://mathoverflow.net/questions/409648
A Calabi-Yau threefold is a compact simply connected Kahler threefold with
trivial canonical bundle. A comment notes that such manifolds are automatically
projective because H^2(X, C) is purely (1, 1), H^2(X, Q) is dense in H^2(X, R),
and the Kahler cone is open, so it contains a rational (hence after clearing
denominators an integral ample) class.

We formalize BOTH this exact topological density/denominator-clearing
projectivity criterion AND the CY3 Hodge-diamond Euler characteristic:
1. Density of rational classes and integral class in any nonempty open cone:
   for any b2 : Nat, the cast map qCast : (Fin b2 -> Q) -> (Fin b2 -> R) has
   DenseRange in the product topology; hence for ANY nonempty open set
   K subset (Fin b2 -> R) closed under positive real scaling
   (0 < r -> v in K -> r • v in K, modeling the Kahler cone):
   - K contains a rational class qCast q;
   - clearing denominators by the positive integer D = prod_i (q i).den yields
     an integral class m : Fin b2 -> Z with (fun i => (m i : R)) in K!
   (Moreover, if 0 not in K, this integral class m is nonzero.)
2. CY3 Hodge diamond and mirror symmetry: given h11, h21 : Nat with
   Betti numbers b0 = b6 = 1, b1 = b5 = 0, b2 = b4 = h11 (purely (1, 1)!),
   and b3 = 2 + 2 * h21:
   - Euler characteristic chi = b0 - b1 + b2 - b3 + b4 - b5 + b6 = 2 * (h11 - h21);
   - mirror symmetry (h11, h21) |-> (h21, h11) negates chi;
   - quintic CY3 (h11 = 1, h21 = 101) has b2 = 1, b3 = 204, chi = -200.

Not formalized: Kodaira embedding theorem turning an integral Kahler class
into a projective embedding of a compact Kahler manifold.

Conventions: Rational/real/integral cohomology classes live in Fin b2 -> Q/R/Z.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_409648

/-- Cast rational cohomology classes H^2(X, Q) into real classes H^2(X, R). -/
def qCast {b2 : ℕ} (q : Fin b2 → ℚ) : Fin b2 → ℝ := fun i => (q i : ℝ)

/-- Cast integral cohomology classes H^2(X, Z) into real classes H^2(X, R). -/
def zCast {b2 : ℕ} (m : Fin b2 → ℤ) : Fin b2 → ℝ := fun i => (m i : ℝ)

theorem main : (∀ b2 : ℕ, DenseRange (qCast (b2 := b2))) ∧ (∀ (b2 : ℕ) (K : Set (Fin b2 → ℝ)), IsOpen K → K.Nonempty → (∀ (r : ℝ) (v : Fin b2 → ℝ), 0 < r → v ∈ K → r • v ∈ K) → (∃ q : Fin b2 → ℚ, qCast q ∈ K) ∧ (∃ m : Fin b2 → ℤ, zCast m ∈ K ∧ ((0 : Fin b2 → ℝ) ∉ K → m ≠ 0))) ∧ (∀ (h11 h21 : ℕ), let b0 : ℤ := 1; let b1 : ℤ := 0; let b2 : ℤ := (h11 : ℤ); let b3 : ℤ := 2 + 2 * (h21 : ℤ); let b4 : ℤ := (h11 : ℤ); let b5 : ℤ := 0; let b6 : ℤ := 1; (b0 - b1 + b2 - b3 + b4 - b5 + b6 = 2 * ((h11 : ℤ) - (h21 : ℤ))) ∧ (2 * ((h21 : ℤ) - (h11 : ℤ)) = -(2 * ((h11 : ℤ) - (h21 : ℤ)))) ∧ ((2 + 2 * (101 : ℤ) = 204) ∧ 2 * ((1 : ℤ) - 101) = -200)) := by sorry

end OMA.S_mo_409648
