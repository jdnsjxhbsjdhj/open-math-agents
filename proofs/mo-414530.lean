import OMAStatements.S_mo_414530
import Mathlib

section
open Complex Finset OMA.S_mo_414530

-- A double sum vanishes when its symmetrization equals that of a kernel `B` whose rows sum to zero.
lemma U {n} {F : Fin n → Fin n → ℝ} (B : Fin n → Fin n → ℝ) (h : ∀ j k, F j k + F k j = B j k + B k j)
    (g : ∀ j, ∑ k, B j k = 0) : ∑ j, ∑ k, F j k = 0 := by
  rw [← add_self_eq_zero]; nth_rw 2 [sum_comm]; simp only [← sum_add_distrib, h]
  simp [sum_add_distrib, g]; rw [sum_comm]; simp [g]

theorem OMA.solution : type_of% @OMA.S_mo_414530.main := by
  -- (4) Linearized unitary Schrödinger flow norm conservation
  refine ⟨?_, ?_, ?_, by simp [cMass, normSq_eq_norm_sq, norm_exp]⟩
  · -- (1) Exact L^2 mass conservation: the hopping part is antisymmetric, the potential part vanishes
    intro n a L V ψ h
    simp only [mul_add, mul_sum, add_re, re_sum, sum_add_distrib]
    rw [U fun _ _ => 0, sum_eq_zero] <;> intros <;> simp [Matrix.IsSymm.apply h] <;> ring
  · -- (2) Exact Schrödinger-Newton Hamiltonian conservation: symmetrize, then each row gives Re(conj(iH) H) = 0
    intro n a L W ψ h g V d
    simp only [mul_sum, ← sum_sub_distrib]
    refine U (fun j k => (star (-2 * d j) * (a * (L j k * ψ k) + ψ j * (W j k * normSq (ψ k)))).re) ?_ ?_ <;> intros
    · simp [Matrix.IsSymm.apply h, Matrix.IsSymm.apply g]; ring
    · simp only [← re_sum, ← mul_sum, sum_add_distrib]
      simp [d, V]; ring
  · -- (3) U(1) phase symmetry and zero Lyapunov mode
    intro _ _ _ θ _ _ _
    set c := exp (I * θ)
    have p : ∀ z u w, star c * z * u * (c * w) = z * u * w := fun z u w => by
      linear_combination z * u * w * (by simp [c, conj_mul'] : star c * c = 1)
    refine ⟨?_, ?_, by simpa using ((hasDerivAt_id (0:ℝ)).ofReal_comp.const_mul I).cexp.mul_const _⟩ <;>
      simp only [cMass, snHam, star_mul', p] <;> simp [c, normSq_eq_norm_sq]

end
