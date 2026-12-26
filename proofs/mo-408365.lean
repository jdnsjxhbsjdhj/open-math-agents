import OMAStatements.S_mo_408365
import Mathlib

section
open OMA.S_mo_408365 Polynomial

lemma chAd (m : ℕ) : ∀ n, chebS (m+1) * chebS (n+1) = chebS m * chebS n + chebS (m+n+2) := by
  induction m with
  | zero => simp [chebS]
  | succ m ih =>
    intro n
    have := ih (n+1)
    rw [chebS] at *
    linear_combination (norm := ring_nf) this

lemma chPar (n : ℕ) : (chebS n).comp (-X) = (-1) ^ n * chebS n := by
  induction n using Nat.twoStepInduction <;> simp [chebS, *]; ring

lemma chTwo (n : ℕ) : (chebS n).eval 2 = n+1 := by
  induction n using Nat.twoStepInduction <;> simp [chebS, *]; ring

theorem OMA.solution : type_of% @OMA.S_mo_408365.main := by
  refine ⟨⟨fun n => ?_, chPar, fun n q hq => ?_,
    fun n => ⟨chTwo n, by simpa [chTwo] using congrArg (eval 2) (chPar n)⟩, fun m => ?_⟩, ?_,
    fun q h => by simp [chebS, inv_eq_of_mul_eq_one_right (by linear_combination -h : q * (1 - q) = 1)]⟩
  · induction n using Nat.twoStepInduction with
    | zero | one => simp [chebS]
    | more n h0 h1 =>
      have h := natDegree_X_mul (Monic.ne_zero h1.2)
      have h2 : (chebS n).natDegree < (X * chebS (n+1)).natDegree := by omega
      rw [chebS, natDegree_sub_eq_left_of_natDegree_lt h2]
      exact ⟨by omega, (monic_X.mul h1.2).sub_of_left (degree_lt_degree h2)⟩
  · induction n using Nat.twoStepInduction with
    | zero | one => simp [chebS] <;> ring
    | more n h0 h1 =>
      simp [chebS]
      linear_combination (q + q⁻¹) * h1 - h0 + (q^(n+1) - q⁻¹^(n+1)) * mul_inv_cancel₀ hq
  · induction m with
    | zero => simp [chebS]
    | succ m ih =>
      rintro (_ | n)
      · simp [chebS]
      rw [chAd, min_add_add_right, Finset.sum_range_succ', ih]
      congr 1
      · exact Finset.sum_congr rfl fun k _ => by congr 1; omega
      · congr 1; omega
  norm_num [jonesTrefoil, jonesMirrorTrefoil, polyTrefoil, jonesFig8, polyFig8Shifted, derivative_pow]
  intro t _
  ring

end
