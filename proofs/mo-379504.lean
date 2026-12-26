import OMAStatements.S_mo_379504
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379504.main := by
  intro R _
  have hmul : ∀ (a b : R) (x y : QuaternionAlgebra R a 0 b),
      (x * y).re ^ 2 - a * (x * y).imI ^ 2 - b * (x * y).imJ ^ 2 + a * b * (x * y).imK ^ 2 =
      (x.re ^ 2 - a * x.imI ^ 2 - b * x.imJ ^ 2 + a * b * x.imK ^ 2) *
      (y.re ^ 2 - a * y.imI ^ 2 - b * y.imJ ^ 2 + a * b * y.imK ^ 2) := fun a b x y ↦ by
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
    ring
  have hone : ∀ (a b : R),
      (1 : QuaternionAlgebra R a 0 b).re ^ 2 - a * (1 : QuaternionAlgebra R a 0 b).imI ^ 2 -
        b * (1 : QuaternionAlgebra R a 0 b).imJ ^ 2 +
        a * b * (1 : QuaternionAlgebra R a 0 b).imK ^ 2 = 1 := fun a b ↦ by
    simp
  refine ⟨fun a b ↦ ⟨hmul a b, hone a b⟩, fun a b u g hu ↦ ?_, ?_⟩
  · dsimp only
    change (g.1 * u.1 * g⁻¹.1).re ^ 2 - a * (g.1 * u.1 * g⁻¹.1).imI ^ 2 -
      b * (g.1 * u.1 * g⁻¹.1).imJ ^ 2 + a * b * (g.1 * u.1 * g⁻¹.1).imK ^ 2 = 1
    have hu' : u.1.re ^ 2 - a * u.1.imI ^ 2 - b * u.1.imJ ^ 2 + a * b * u.1.imK ^ 2 = 1 := hu
    rw [hmul a b (g.1 * u.1) g⁻¹.1, hmul a b g.1 u.1, hu', mul_one, ← hmul a b g.1 g⁻¹.1]
    have hg : g.1 * g⁻¹.1 = 1 := congrArg Units.val (mul_inv_cancel g)
    rw [hg]
    exact hone a b
  · have hsurj : Function.Surjective
        (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin 2) R →* Rˣ) := by
      intro u
      let M : Matrix (Fin 2) (Fin 2) R := !![u.1, 0; 0, 1]
      let Minv : Matrix (Fin 2) (Fin 2) R := !![u⁻¹.1, 0; 0, 1]
      have h1 : M * Minv = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two]
      have h2 : Minv * M = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two]
      refine ⟨⟨M, Minv, h1, h2⟩, ?_⟩
      apply Units.ext
      change M.det = u.1
      rw [Matrix.det_fin_two]
      simp [M]
    exact ⟨hsurj, ⟨QuotientGroup.quotientKerEquivOfSurjective _ hsurj⟩⟩
