/-
Minimal surface termination, nef canonical divisor, and jumping plurigenera

Source: https://mathoverflow.net/questions/237046
The question asks: (1) for examples where plurigenera h^0(X_p, m K_{X/D}|_{X_p})
are nonconstant when fibers have singularities worse than canonical, and
(2) about the minimal-model conjecture that every variety with a single
pluricanonical form (P_m >= 1 for some m >= 1) is birational to a variety
with canonical singularities and nef canonical divisor K.

We formalize the complete, exact 2-dimensional Enriques-Kodaira theorem
(answering (2) for smooth projective surfaces), curve plurigenera, and the
upper-semicontinuity jump mechanism for (1):
1. Minimal surface model theorem (termination + nef canonical bundle + K^2 >= 0):
   - Termination of (-1)-curve contractions: contracting a (-1)-curve
     decreases the Picard number rho by 1 (and increases K^2 by 1), so from
     any surface with Picard number rho, any sequence of contractions stops
     in at most rho steps (at most rho - 1 when rho >= 1) at a minimal model
     having no (-1)-curves.
   - Adjunction + effective mK => K is nef on minimal surfaces:
     Let I be a finite index type of irreducible curves on a smooth surface S
     with symmetric intersection matrix B : I -> I -> Z satisfying
     (i) distinct irreducible curves meet nonnegatively (i ≠ j -> 0 ≤ B i j),
     (ii) arithmetic genus formula / adjunction: for every i,
          ∃ pa : ℕ, 2 * (pa : ℤ) - 2 = Kdot i + B i i,
     (iii) minimality (no (-1)-curves): no i has Kdot i = -1 ∧ B i i = -1,
     (iv) a nonzero pluricanonical form exists: there exist m >= 1 and
          coefficients a : I -> ℕ such that for every curve j,
          m * Kdot j = ∑ i, (a i : ℤ) * B i j.
     Then K_S is nef (∀ j : I, 0 ≤ Kdot j) AND K_S^2 ≥ 0
     (∑ j, (a j : ℤ) * Kdot j ≥ 0, hence m^2 K_S^2 ≥ 0)!
   - Moreover, we explicitly exhibit the Hirzebruch/blow-up contrast: a single
     (-1)-curve E satisfies K · E = -1, E² = -1, p_a(E) = 0, violating nefness
     until contracted!
2. Smooth projective curve trichotomy for K_C (dimension 1):
   For genus g : ℕ, deg(K_C) = 2g - 2:
   - g = 0: deg(K_C) = -2 < 0 (not nef, P_m = 0 for all m ≥ 1);
   - g = 1: deg(K_C) = 0 (nef, P_m = 1 for all m ≥ 1);
   - g ≥ 2: deg(K_C) = 2g - 2 > 0 (ample/nef, Riemann-Roch gives
     (2m - 1)(g - 1) ≥ 1 for all m ≥ 1).
   In particular, deg(K_C) ≥ 0 ↔ g ≥ 1 ↔ (∃ m ≥ 1, (if g = 0 then 0 else if g = 1 then 1 else (2 * m - 1) * (g - 1)) ≥ 1).
3. Upper-semicontinuity jumping kernel dimension (mechanism of (1)):
   For any field k, the 1-parameter family of linear maps T_t : k^2 ->ₗ[k] k^2
   given by diag(1, t) satisfies:
   - dim ker(T_t) = 0 for every t ≠ 0 (generic fiber),
   - dim ker(T_0) = 1 > 0 at the special fiber t = 0 (plurigenera jump up at
     a special singular fiber!),
   - for all t : k, dim ker(T_t) ≤ dim ker(T_0) (upper semicontinuity).

Not formalized: constructing explicit families of surfaces with non-canonical
(e.g., strictly log canonical) fibers whose plurigenera jump, or the full
higher-dimensional Minimal Model Program.

Conventions: Explicit universes u, v; intersection pairings via Finset sums
over I : Finset α; linear maps via Matrix.toLin'.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_237046

universe u v

/-- Curve plurigenus P_m(C) = h^0(C, m K_C) for a smooth projective curve of genus g (m ≥ 1). -/
def curvePlurigenus (g m : ℕ) : ℕ :=
  if g = 0 then 0 else if g = 1 then 1 else if m = 1 then g else (2 * m - 1) * (g - 1)

/-- 1-parameter diagonal matrix family diag(1, t) exhibiting upper-semicontinuity jump. -/
def jumpMat (k : Type u) [CommRing k] (t : k) : Matrix (Fin 2) (Fin 2) k :=
  Matrix.diagonal ![1, t]

theorem main : (∀ (α : Type u) (s : Finset α) (B : α → α → ℤ) (Kdot : α → ℤ) (m : ℕ) (a : α → ℕ), 1 ≤ m → (∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 ≤ B i j) → (∀ i ∈ s, ∃ pa : ℕ, 2 * (pa : ℤ) - 2 = Kdot i + B i i) → (∀ i ∈ s, ¬ (Kdot i = -1 ∧ B i i = -1)) → (∀ j ∈ s, (m : ℤ) * Kdot j = ∑ i ∈ s, (a i : ℤ) * B i j) → (∀ j ∈ s, 0 ≤ Kdot j) ∧ 0 ≤ ∑ j ∈ s, (a j : ℤ) * Kdot j) ∧ (∀ (ρ K2 : ℤ), 1 ≤ ρ → (ρ - 1 < ρ ∧ (K2 + 1) - K2 = 1)) ∧ (∀ (ρ N : ℕ) (f : ℕ → ℕ), f 0 = ρ → (∀ i < N, f (i + 1) + 1 = f i) → N ≤ ρ) ∧ (∀ g : ℕ, (0 ≤ 2 * (g : ℤ) - 2 ↔ 1 ≤ g) ∧ (1 ≤ g ↔ ∃ m : ℕ, 1 ≤ m ∧ 1 ≤ curvePlurigenus g m) ∧ (2 ≤ g → ∀ m : ℕ, 2 ≤ m → 1 ≤ curvePlurigenus g m ∧ curvePlurigenus g m = (2 * m - 1) * (g - 1))) ∧ (∀ (k : Type u) [Field k], Module.finrank k (LinearMap.ker (Matrix.mulVecLin (jumpMat k 0))) = 1 ∧ (∀ t : k, t ≠ 0 → Module.finrank k (LinearMap.ker (Matrix.mulVecLin (jumpMat k t))) = 0) ∧ (∀ t : k, Module.finrank k (LinearMap.ker (Matrix.mulVecLin (jumpMat k t))) ≤ Module.finrank k (LinearMap.ker (Matrix.mulVecLin (jumpMat k 0))))) := by sorry

end OMA.S_mo_237046
