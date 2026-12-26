import OMAReductions.R_oeis_a234972_R1_H1_R1_H2_R1

-- Credit: @Furanmai (Codex, gpt-6.3-astra)
-- Finite case of https://oeis.org/A234972, reduction #142163 by @walterreade.
-- The same exponent works even without the mod 31 and prime-pair exclusions.

private theorem smallSafePrimes :
    ∀ t : Fin 37, 7 < 8*t.val+7 →
      (8*t.val+7) % 7 ≠ 1 → (8*t.val+7) % 7 ≠ 2 → (8*t.val+7) % 7 ≠ 4 →
      (4*t.val+3).Prime → (8*t.val+7).Prime → 8*t.val+7 = 47 ∨ 8*t.val+7 = 167 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a234972_R1_H1_R1_H2_R1.H1 := by
  intro q r hb hq hr he hlo h1 h2 h4 h8 _ _
  let t : Fin 37 := ⟨q / 8, by omega⟩
  have et : 8*t.val+7 = q := by dsimp [t]; omega
  have er : 4*t.val+3 = r := by omega
  have casesQ := smallSafePrimes t
  rw [et, er] at casesQ
  rcases casesQ hlo h1 h2 h4 hr hq with rfl | rfl
  · refine ⟨11, by decide, by decide, fun hs => ?_⟩
    have hn : ((2^11-1 : ℕ) : ZMod 47) ≠ 0 := by decide +kernel
    have hpow : ((2^11-1 : ℕ) : ZMod 47) ^ (47/2 : ℕ) ≠ 1 := by decide +kernel
    let _ : Fact (Nat.Prime 47) := ⟨hq⟩
    exact hpow ((ZMod.euler_criterion 47 hn).mp hs)
  · refine ⟨11, by decide, by decide, fun hs => ?_⟩
    have hn : ((2^11-1 : ℕ) : ZMod 167) ≠ 0 := by decide +kernel
    have hpow : ((2^11-1 : ℕ) : ZMod 167) ^ (167/2 : ℕ) ≠ 1 := by decide +kernel
    let _ : Fact (Nat.Prime 167) := ⟨hq⟩
    exact hpow ((ZMod.euler_criterion 167 hn).mp hs)
