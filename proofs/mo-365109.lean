import OMAStatements.S_mo_365109
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_365109.main := by
  intro n U hU hne
  have key : ∀ p q : MvPolynomial (Fin n) ℝ,
      (∀ x ∈ U, MvPolynomial.eval x p = MvPolynomial.eval x q) → p = q := by
    intro p q h
    obtain ⟨x, hx⟩ := hne
    obtain ⟨e, he, hb⟩ := Metric.isOpen_iff.mp hU x hx
    refine MvPolynomial.funext_set (fun i => Metric.ball (x i) e) (fun i => ?_) ?_
    · rw [Real.ball_eq_Ioo]
      exact Set.Ioo_infinite (by linarith)
    · intro y hy
      apply h y
      apply hb
      rw [ball_pi x he]
      exact hy
  exact ⟨fun p h => key p 0 (fun x hx => by rw [h x hx, map_zero]), key⟩
