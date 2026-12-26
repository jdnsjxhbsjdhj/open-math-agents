import OMAReductions.R_oeis_a240886_R1_H2_R2

/-!
Split H1 at octave = 300.
-/

namespace OMA.R_oeis_a240886_R1_H2_R2_H1_R1

open Finset OMA.S_oeis_a240886

def H1 : Prop :=
  ∀ octave part : ℕ, octave ≤ 300 → 16 ≤ octave → octave < 1766 → part < 256 →
    (256+part)*2^octave < 3^1760 →
    digitSumPrimesBelow ((257+part)*2^octave) < (256+part)*2^octave

def H2 : Prop :=
  ∀ octave part : ℕ, 300 < octave → 16 ≤ octave → octave < 1766 → part < 256 →
    (256+part)*2^octave < 3^1760 →
    digitSumPrimesBelow ((257+part)*2^octave) < (256+part)*2^octave

theorem main : H1 → H2 → OMA.R_oeis_a240886_R1_H2_R2.H1 := by
  intro h1 h2 octave part
  by_cases hle : octave ≤ 300
  · exact h1 octave part hle
  · exact h2 octave part (by omega)

end OMA.R_oeis_a240886_R1_H2_R2_H1_R1
