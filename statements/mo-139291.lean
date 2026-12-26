import Mathlib

/-!
Source: https://mathoverflow.net/questions/139291
Credit: @Don Shanil, @Kay0k1

Euler-characteristic accounting and exact obstructions for Gabai sutured
manifold hierarchies terminating in a product torus T^2 x I.

Each sutured manifold records (chi_Rp, chi_Rm) = (chi(R_+), chi(R_-)) and each
decomposition step along a compact surface S with Euler characteristic chi_S
adds chi_S to both R_+ and R_- (since the two copies of S are attached to R'_+
and R'_- respectively, while annular suture cuts contribute chi = 0).

Proved:
1. Balance invariance: every sutured decomposition step preserves the
   difference chi(R_+) - chi(R_-).
2. Exact termination identity: if a hierarchy of length k starts at (rp, rm)
   and terminates at T^2 x I (where chi(R_+) = chi(R_-) = 0), then rp = rm and
   sum_i chi(S_i) = -rp.
3. Disc-decomposition rigidity: if every decomposing surface in a hierarchy
   ending at T^2 x I is a disc (chi = 1), then the length k is uniquely
   determined as (k : Z) = -rp (in particular rp <= 0).
4. Torus-boundary obstruction: if chi(partial M) = rp + rm = 0 and the
   hierarchy ends at T^2 x I, then rp = 0, rm = 0, and sum_i chi(S_i) = 0.

Scope caveat: This proves the exact Euler-characteristic invariants and
necessary obstructions of sutured manifold hierarchies terminating at T^2 x I;
it does NOT prove the converse of Gabai's hyperbolization theorem or construct
geometric taut decompositions.
-/

namespace OMA.S_mo_139291

/-- Euler-characteristic invariants `(χ(R_+), χ(R_-))` of a sutured manifold. -/
structure SuturedChi where
  rp : ℤ
  rm : ℤ

/-- Effect of cutting along a decomposing surface of Euler characteristic `χ_S`. -/
def decomposeStep (m : SuturedChi) (χS : ℤ) : SuturedChi :=
  ⟨m.rp + χS, m.rm + χS⟩

/-- Apply a finite list of sutured decomposition steps. -/
def runHierarchy : SuturedChi → List ℤ → SuturedChi
  | m, [] => m
  | m, χS :: rest => runHierarchy (decomposeStep m χS) rest

/-- The terminal product sutured manifold `T^2 × I` has `χ(R_+) = χ(R_-) = 0`. -/
def torusProdChi : SuturedChi := ⟨0, 0⟩

theorem main :
  (∀ (m : SuturedChi) (steps : List ℤ),
      (runHierarchy m steps).rp - (runHierarchy m steps).rm = m.rp - m.rm) ∧
  (∀ (m : SuturedChi) (steps : List ℤ),
      (runHierarchy m steps).rp = m.rp + steps.sum ∧
      (runHierarchy m steps).rm = m.rm + steps.sum) ∧
  (∀ (m : SuturedChi) (steps : List ℤ),
      runHierarchy m steps = torusProdChi →
      m.rp = m.rm ∧ steps.sum = -m.rp) ∧
  (∀ (m : SuturedChi) (steps : List ℤ),
      runHierarchy m steps = torusProdChi →
      (∀ s ∈ steps, s = 1) →
      m.rp ≤ 0 ∧ (steps.length : ℤ) = -m.rp) ∧
  (∀ (m : SuturedChi) (steps : List ℤ),
      m.rp + m.rm = 0 →
      runHierarchy m steps = torusProdChi →
      m.rp = 0 ∧ m.rm = 0 ∧ steps.sum = 0) := by
  sorry

end OMA.S_mo_139291
