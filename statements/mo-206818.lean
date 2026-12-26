import Mathlib

/- Test of the proposed stably complex structures on the glued manifold for a blown up point, where the manifold is projective n-space with the orientation of the blow-up and must have Euler number n-1 and Todd genus 0 (the differences of these invariants between the blow-up and the original manifold). The structure proposed for odd codimension, (n+1) copies of the dual tautological line, has top Chern number of absolute value n+1 and Todd genus of absolute value 1 for either orientation, so it is wrong. The mixed structure n dual copies plus one tautological copy gives n-1 and 0 for every n, and the proposed even codimension structure gives n-1 and 0 for even n. Chern numbers are written as power series coefficients in the hyperplane class. -/
namespace OMA.S_mo_206818

open PowerSeries

/- (1 - exp(-x)) / x -/
noncomputable def S : ℚ⟦X⟧ := PowerSeries.mk fun k => (-1) ^ k / (Nat.factorial (k + 1) : ℚ)

/- Todd factor x / (1 - exp(-x)) of a Chern root x -/
noncomputable def T : ℚ⟦X⟧ := S⁻¹

/- Coefficient of h^n in the total Chern class of a copies of the dual tautological line (root h) plus b copies of the tautological line (root -h). -/
noncomputable def chernTop (a b n : ℕ) : ℚ := coeff n (((1 : ℚ⟦X⟧) + X) ^ a * (1 - X) ^ b)

noncomputable def toddTop (a b n : ℕ) : ℚ := coeff n (T ^ a * (rescale (-1 : ℚ) T) ^ b)

theorem main :
    X * S = 1 - rescale (-1 : ℚ) (exp ℚ) ∧ T * S = 1 ∧
    ∀ n : ℕ, 1 ≤ n →
      (∀ e : ℚ, e = 1 ∨ e = -1 →
        e * chernTop (n + 1) 0 n ≠ (n : ℚ) - 1 ∧ e * toddTop (n + 1) 0 n ≠ 0) ∧
      (-chernTop n 1 n = (n : ℚ) - 1 ∧ -toddTop n 1 n = 0) ∧
      (Even n → -chernTop 1 n n = (n : ℚ) - 1 ∧ -toddTop 1 n n = 0) := by
  sorry

end OMA.S_mo_206818
