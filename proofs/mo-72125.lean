import OMAStatements.S_mo_72125
import Mathlib

open OMA.S_mo_72125

theorem OMA.solution : type_of% @OMA.S_mo_72125.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) CR annihilation of z and w on the quadric Q^2
    intro x y t
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · unfold lewyOp; ring_nf; rw [Complex.I_sq]; ring
    · unfold lewyOp; ring_nf
    · simp [Complex.normSq_apply, Complex.mul_im, Complex.add_im, Complex.ofReal_re, sq]
  · -- (2) Levi bracket [L, Lbar](f) = i * f_t
    intro x y ft fxx fxy fyy fxt fyt
    dsimp only
    unfold lewyOp lewyOpBar
    ring_nf
  · -- (3) Hill-Penrose-Sparling vertical twist trivialization equivalence
    intro x y f fx fy ft g
    dsimp only
    unfold lewyOp
    have hfac : (1 / 2 : ℂ) * (-fx * Complex.exp (-f) + Complex.I * (-fy * Complex.exp (-f))) -
          Complex.I / 2 * ((x : ℂ) + Complex.I * (y : ℂ)) * (-ft * Complex.exp (-f)) +
          g * Complex.exp (-f) =
        (g - ((1 / 2 : ℂ) * (fx + Complex.I * fy) -
          Complex.I / 2 * ((x : ℂ) + Complex.I * (y : ℂ)) * ft)) * Complex.exp (-f) := by ring
    rw [hfac, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _), sub_eq_zero]
    exact eq_comm
