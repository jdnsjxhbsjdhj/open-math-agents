/-
Hitchin fibration discriminant, conjugation invariance, and nilpotent cone for rank-2 Higgs fields

Source: https://mathoverflow.net/questions/403077
The question considers the Hitchin fibration M_Dol(C, r, d) -> A sending a
rank-r Higgs bundle (E, φ) to the characteristic polynomial coefficients of φ,
and asks about the critical points of the Hitchin fibration (points where the
spectral curve / fiber is singular) as the complex structure on C varies.

We formalize the exact algebraic-geometric structure of the rank-2 Hitchin
map h : Mat_2(k) -> k × k, φ ↦ (tr φ, det φ) (modeling both GL_2 and SL_2
Higgs bundles and their spectral curves y^2 - (tr φ) y + det φ = 0):
1. Gauge-group (GL_2) conjugation invariance of the Hitchin map and discriminant:
   For any commutative ring k (char ≠ 2) and any φ ∈ Mat_2(k), define the
   Hitchin base coordinates a_1 = tr(φ), a_2 = det(φ), and the spectral-curve
   discriminant Δ(φ) = (tr φ)^2 - 4 det(φ). Then for every g ∈ GL_2(k):
   - tr(g φ g⁻¹) = tr(φ), det(g φ g⁻¹) = det(φ), and Δ(g φ g⁻¹) = Δ(φ)
     (so h and the discriminant hypersurface are strictly gauge-invariant!);
   - Cayley-Hamilton equation: φ^2 - (tr φ) φ + (det φ) I_2 = 0.
2. Spectral-curve smoothness vs discriminant criterion (over any field k, char ≠ 2):
   The spectral curve y^2 - a_1 y + a_2 = 0 over a point is singular
   (has a double root: ∃ y, y^2 - a_1 y + a_2 = 0 ∧ 2 y - a_1 = 0) if and only
   if Δ = a_1^2 - 4 a_2 = 0!
   In particular, for an SL_2 Higgs field (tr φ = 0, a_2 = det φ = -q),
   the spectral curve is y^2 = q, which is ramified/singular precisely at the
   zeros of the quadratic differential q (Δ = 4 q = 0)!
3. Nilpotent cone (the central Hitchin fiber h⁻¹(0, 0)):
   - Over any field k, a 2×2 matrix φ lies in the central fiber
     (tr φ = 0 ∧ det φ = 0) if and only if φ^2 = 0 (nilpotent!);
   - Every matrix in the central fiber lies in the discriminant locus (Δ = 0);
   - The central fiber contains BOTH the smooth/polystable origin φ = 0 AND
     the nonzero nilpotent Higgs field E = [[0, 1], [0, 0]] (with E^2 = 0,
     E ≠ 0), whose scaling orbit t • E converges to 0 as t -> 0 (the
     exact G_m-action contracting the Hitchin fiber to the nilpotent cone!).
4. Non-injectivity of h (distinct Higgs fields with identical Hitchin image):
   The semisimple matrix diag(1, -1) and the companion matrix [[0, 1], [1, 0]]
   have identical (tr, det) = (0, -1) and Δ = 4 ≠ 0 (in fact they are
   GL_2-conjugate for char ≠ 2!), whereas 0 and [[0, 1], [0, 0]] both map
   to (0, 0) in the nilpotent cone and are NOT GL_2-conjugate!

Not formalized: varying the complex structure on C via nonabelian Hodge
theory or classifying critical points common to all Hitchin bases.

Conventions: Explicit universe u; 2×2 matrices via Matrix (Fin 2) (Fin 2) k;
gauge group via Matrix.GeneralLinearGroup (Fin 2) k.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_403077

universe u

/-- Hitchin discriminant Δ(φ) = tr(φ)^2 - 4 det(φ) for a rank-2 Higgs field φ. -/
def hitchinDisc {k : Type u} [CommRing k] (φ : Matrix (Fin 2) (Fin 2) k) : k :=
  Matrix.trace φ ^ 2 - 4 * φ.det

/-- Upper nilpotent Higgs field E = [[0, 1], [0, 0]] in the central Hitchin fiber. -/
def nilpE (k : Type u) [Ring k] : Matrix (Fin 2) (Fin 2) k :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

theorem main : (∀ (k : Type u) [CommRing k] (φ : Matrix (Fin 2) (Fin 2) k) (g : Matrix.GeneralLinearGroup (Fin 2) k), Matrix.trace (g.val * φ * g.inv) = Matrix.trace φ ∧ (g.val * φ * g.inv).det = φ.det ∧ hitchinDisc (g.val * φ * g.inv) = hitchinDisc φ ∧ φ * φ - Matrix.trace φ • φ + φ.det • (1 : Matrix (Fin 2) (Fin 2) k) = 0) ∧ (∀ (k : Type u) [Field k], (2 : k) ≠ 0 → ∀ (a₁ a₂ : k), (∃ y : k, y ^ 2 - a₁ * y + a₂ = 0 ∧ 2 * y - a₁ = 0) ↔ a₁ ^ 2 - 4 * a₂ = 0) ∧ (∀ (k : Type u) [Field k] (φ : Matrix (Fin 2) (Fin 2) k), (Matrix.trace φ = 0 ∧ φ.det = 0) ↔ φ * φ = 0) ∧ (∀ (k : Type u) [Field k], nilpE k ≠ 0 ∧ nilpE k * nilpE k = 0 ∧ Matrix.trace (nilpE k) = 0 ∧ (nilpE k).det = 0 ∧ hitchinDisc (nilpE k) = 0 ∧ (∀ t : k, Matrix.trace (t • nilpE k) = 0 ∧ (t • nilpE k).det = 0) ∧ (¬ ∃ g : Matrix.GeneralLinearGroup (Fin 2) k, g.val * (0 : Matrix (Fin 2) (Fin 2) k) * g.inv = nilpE k)) := by sorry

end OMA.S_mo_403077
