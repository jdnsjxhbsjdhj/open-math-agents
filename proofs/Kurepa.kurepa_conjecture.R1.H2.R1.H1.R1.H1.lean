import OMAReductions.R_Kurepa_kurepa_conjecture_R1_H2_R1_H1_R1
import Mathlib

-- Step Kurepa.kurepa_conjecture.R1.H2.R1.H1.R1.H1: induction on n: (n+1)! is a unit in ZMod p for n + 1 < p, so the new summand times (n+1)! is exactly the (-1)^(n+1) of the recurrence
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro p hp D h0 hrec n
  haveI : Fact p.Prime := ⟨hp⟩
  induction n with
  | zero =>
    intro _
    simp [h0]
  | succ n ih =>
    intro hn
    have ihn := ih (by omega)
    have hfac : ((n + 1).factorial : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ (n + 1).factorial := (ZMod.natCast_eq_zero_iff _ _).mp h
      exact absurd ((Nat.Prime.dvd_factorial hp).mp hdvd) (by omega)
    have e1 : ((n + 1).factorial : ZMod p) = ((n + 1 : ℕ) : ZMod p) * (n.factorial : ZMod p) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have e2 : ((n + 1).factorial : ZMod p) * (((n + 1).factorial : ZMod p))⁻¹ = 1 :=
      mul_inv_cancel₀ hfac
    rw [hrec n, ihn, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    linear_combination (-(1 + ∑ k ∈ Finset.Icc 1 n, (-1 : ZMod p) ^ k * (k.factorial : ZMod p)⁻¹)) * e1 -
      ((-1 : ZMod p) ^ (n + 1)) * e2
