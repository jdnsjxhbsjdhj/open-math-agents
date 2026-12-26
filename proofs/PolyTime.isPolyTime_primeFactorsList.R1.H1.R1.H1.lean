import OMAReductions.R_PolyTime_isPolyTime_primeFactorsList_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_PolyTime_isPolyTime_primeFactorsList_R1_H1_R1.H1 := by
  rintro ⟨query, hq, h⟩
  refine ⟨query, hq, fun n b h3 h2 hb hbb => (h n b h3 h2 hb hbb).trans ?_⟩
  rw [Nat.Prime.not_coprime_iff_dvd]
  constructor
  · rintro ⟨p, pp, p3, pb, pn⟩
    exact ⟨p, pp, pn, (Nat.Prime.dvd_factorial pp).mpr pb⟩
  · rintro ⟨p, pp, pn, pf⟩
    refine ⟨p, pp, ?_, (Nat.Prime.dvd_factorial pp).mp pf, pn⟩
    have hp2 := pp.two_le
    have hne : p ≠ 2 := by
      rintro rfl
      exact h2 pn
    omega
