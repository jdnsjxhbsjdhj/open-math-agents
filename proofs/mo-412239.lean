import OMAStatements.S_mo_412239
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_412239.main := by
  intro u v a
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext1
    · simp only [OMA.S_mo_412239.sigma, Prod.fst_add, Prod.snd_add, map_add]
      ring
    · simp only [OMA.S_mo_412239.sigma, Prod.fst_add, Prod.snd_add, map_add]
  · ext1
    · simp only [OMA.S_mo_412239.sigma, map_mul]
      ring
    · simp only [OMA.S_mo_412239.sigma, map_mul]
  · simp [OMA.S_mo_412239.sigma]
  · simp only [OMA.S_mo_412239.sigma, OMA.S_mo_412239.hnormSq, Complex.normSq_neg,
      Complex.normSq_conj]
    ring
  · intro hv lam h
    apply hv
    have h1 : -(starRingEnd ℂ v.2) = lam * v.1 := congrArg Prod.fst h
    have h2 : starRingEnd ℂ v.1 = lam * v.2 := congrArg Prod.snd h
    have h3 : v.1 * starRingEnd ℂ v.1 + v.2 * starRingEnd ℂ v.2 = 0 := by
      linear_combination v.1 * h2 - v.2 * h1
    rw [Complex.mul_conj, Complex.mul_conj] at h3
    have h4 : Complex.normSq v.1 + Complex.normSq v.2 = 0 := by exact_mod_cast h3
    have p1 := Complex.normSq_nonneg v.1
    have p2 := Complex.normSq_nonneg v.2
    exact Prod.ext (Complex.normSq_eq_zero.mp (by linarith))
      (Complex.normSq_eq_zero.mp (by linarith))
