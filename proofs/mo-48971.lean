import OMAStatements.S_mo_48971
import Mathlib.Tactic.Linarith

open MeasureTheory OMA.S_mo_48971 in
theorem OMA.solution : type_of% @OMA.S_mo_48971.main := by
  intro X _ _ P a b hab hP hPa hPb
  have happ : ∀ (p : ℝ) (s : Set X), boundaryMix a b p s =
      ENNReal.ofReal p * Measure.dirac a s + ENNReal.ofReal (1 - p) * Measure.dirac b s := by
    intro p s
    simp [boundaryMix]
  refine ⟨fun p hp0 hp1 => ⟨⟨?_⟩, ?_⟩, ?_⟩
  · rw [happ]
    simp only [measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hp0 (by linarith)]
    simp
  · ext s hs
    rw [Measure.bind_apply hs hP.aemeasurable, happ]
    unfold boundaryMix
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
      lintegral_dirac, hPa, hPb, smul_eq_mul, smul_eq_mul]
  · intro p q hp0 hp1 hq0 hq1 h
    have h1 := congrArg (fun μ => μ {a}) h
    simp only [happ] at h1
    have hb : b ∉ ({a} : Set X) := by simpa using hab.symm
    simp [hb] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff hp0 hq0).mp h1
