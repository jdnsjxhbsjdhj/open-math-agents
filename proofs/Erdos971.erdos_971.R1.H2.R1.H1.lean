import OMAReductions.R_Erdos971_erdos_971_R1_H2_R1
import Mathlib

-- Step Erdos971.erdos_971.R1.H2.R1.H1: hypothesis H1 of reduction Erdos971.erdos_971.R1.H2.R1

/-!
Bridge. For `d ≥ max N 1`, taking logarithms in `d ^ ((m + 1) φ(d)) < exp (m p)` gives
`(m + 1) φ(d) log d < m p`, that is `(1 + 1 / m) φ(d) log d < p`. So the first filtered set is
contained in the second and the counting bound carries over.
-/

theorem OMA.solution : OMA.R_Erdos971_erdos_971_R1_H2_R1.H1 := by
  rintro ⟨m, M, N, hm, hM, h⟩
  refine ⟨m, M, hm, hM, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun d hd => ?_⟩
  refine le_trans (h d (le_of_max_le_left hd)) (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro a ha
  simp only [Finset.mem_filter] at ha ⊢
  refine ⟨ha.1, ha.2.1, fun p hp hpa => ?_⟩
  have h1 := ha.2.2 p hp hpa
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (le_of_max_le_right hd)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog := (Real.log_lt_iff_lt_exp (by positivity : (0 : ℝ) < (d : ℝ) ^ ((m + 1) * d.totient))).mpr h1
  rw [Real.log_pow] at hlog
  push_cast at hlog
  field_simp
  linarith
