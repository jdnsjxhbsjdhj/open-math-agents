/-
Self-dual / anti-self-dual instanton decomposition and flat connections

Source: https://mathoverflow.net/questions/313778
Discussing moduli spaces of flat connections (such as E / S_n ~= P^{n-1} for
SU(n) flat connections on a 2-torus) versus moduli spaces of instantons,
the question asks for the exact difference and relation between flat
connections and instantons. A comment states that instantons on an oriented
Riemannian 4-manifold satisfy F_A^+ = 0 (vanishing self-dual curvature),
whereas flat connections satisfy F_A = 0.

We formalize the exact Hodge-star self-dual / anti-self-dual decomposition
on Lambda^2 R^4 ~= R^6, the instanton energy inequality, and the S_n-invariant
Cartan torus model for SU(2):
1. Hodge star operator hodge2 on Lambda^2 R^4 (basis e_{12}, e_{13}, e_{14},
   e_{34}, e_{42}, e_{23}, so * swaps i <-> i + 3 mod 6):
   - hodge2 is an involution (hodge2 (hodge2 F) = F);
   - unique decomposition F = sdPart F + asdPart F where
     sdPart F = (1/2) • (F + hodge2 F) is self-dual (hodge2 = +id) and
     asdPart F = (1/2) • (F - hodge2 F) is anti-self-dual (hodge2 = -id);
   - flatness vs instanton: F = 0 <-> sdPart F = 0 /\ asdPart F = 0, so
     every flat 2-form is an ASD instanton (F = 0 -> sdPart F = 0);
   - strictness: there exists a nonzero ASD instanton F = ![1, 0, 0, -1, 0, 0]
     with sdPart F = 0 and F != 0 (showing instantons strictly generalize flat
     connections!).
2. Yang-Mills energy / topological charge inequality:
   defining normSq F = sum_i (F i)^2 and topCharge F = sum_i F i * hodge2 F i,
     normSq F = normSq (sdPart F) + normSq (asdPart F),
     topCharge F = normSq (sdPart F) - normSq (asdPart F),
   hence |topCharge F| <= normSq F, with equality when F is ASD (sdPart F = 0)
   or SD (asdPart F = 0).
3. S_n permutation invariance on the SU(n) Cartan hyperplane { x | sum x_i = 0 }:
   every sigma : Equiv.Perm (Fin n) preserves sum_i x_i = 0, and for n = 2
   the unique nontrivial swap negates (t, -t) to (-t, t) while preserving t^2.

Not formalized: Looijenga's isomorphism (E x_... / S_n) ~= P^{n-1} and
non-abelian gauge-theoretic moduli spaces of instantons on 4-manifolds.

Conventions: 2-forms on R^4 are modeled as Fin 6 -> R.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_313778

/-- Hodge star on Lambda^2 R^4 in basis (e12, e13, e14, e34, e42, e23). -/
def hodge2 (F : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![F 3, F 4, F 5, F 0, F 1, F 2]

/-- Self-dual projection F^+ = (F + *F) / 2. -/
noncomputable def sdPart (F : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun i => (F i + hodge2 F i) / 2

/-- Anti-self-dual projection F^- = (F - *F) / 2. -/
noncomputable def asdPart (F : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun i => (F i - hodge2 F i) / 2

/-- Squared L^2 norm on Lambda^2 R^4. -/
def normSq (F : Fin 6 → ℝ) : ℝ := ∑ i : Fin 6, (F i) ^ 2

/-- Topological charge pairing <F, *F> on Lambda^2 R^4. -/
def topCharge (F : Fin 6 → ℝ) : ℝ := ∑ i : Fin 6, F i * hodge2 F i

theorem main : (∀ F : Fin 6 → ℝ, hodge2 (hodge2 F) = F ∧ F = sdPart F + asdPart F ∧ hodge2 (sdPart F) = sdPart F ∧ hodge2 (asdPart F) = -asdPart F ∧ (F = 0 ↔ sdPart F = 0 ∧ asdPart F = 0)) ∧ (∃ F : Fin 6 → ℝ, F ≠ 0 ∧ sdPart F = 0) ∧ (∀ F : Fin 6 → ℝ, normSq F = normSq (sdPart F) + normSq (asdPart F) ∧ topCharge F = normSq (sdPart F) - normSq (asdPart F) ∧ |topCharge F| ≤ normSq F ∧ (sdPart F = 0 → topCharge F = -normSq F)) ∧ (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), (∑ i : Fin n, x i = 0) → ∑ i : Fin n, x (σ i) = 0) ∧ (∀ t : ℝ, let p : Fin 2 → ℝ := ![t, -t]; p ∘ Equiv.swap 0 1 = -p ∧ (p 0) ^ 2 = (p (Equiv.swap 0 1 0)) ^ 2) := by sorry

end OMA.S_mo_313778
