import OMAStatements.S_mo_440690
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_440690.main := by
  intro R _ φ p
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x; simp
  · intro r s hrs x hx
    exact (pow_dvd_pow p hrs).trans hx
  · intro r s x y hx hy
    change p ^ (r + s) ∣ φ (x * y)
    rw [pow_add, map_mul]
    exact mul_dvd_mul hx hy
  · intro hp r
    rw [Ideal.span_singleton_le_iff_mem]
    change p ^ r ∣ φ (p ^ r)
    rw [map_pow]
    exact pow_dvd_pow_of_dvd hp r
