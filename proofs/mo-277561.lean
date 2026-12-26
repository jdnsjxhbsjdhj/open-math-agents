import OMAStatements.S_mo_277561
import Mathlib

open OMA.S_mo_277561 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_277561.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V₁ V₂ _ _ R₁ R₂ hR₁ hR₂
    constructor
    · intro h
      refine ⟨fun u₁ v₁ => ?_, fun u₂ v₂ => ?_⟩
      · have h1 := h (u₁, 0) (v₁, 0)
        simpa [bilSum, (hR₂ 0).1] using h1
      · have h2 := h (0, u₂) (0, v₂)
        simpa [bilSum, (hR₁ 0).1] using h2
    · rintro ⟨h1, h2⟩ u v
      simp [bilSum, h1, h2]
  · intro V₁ V₂ B₁ B₂ g₁ g₂ hg₁ hg₂ u v
    simp [bilSum, hg₁, hg₂]
  · intro C₁ C₂ _ _ E₁ E₂ p₁ p₂ h01 h02 hp1 hp2
    constructor
    · intro h
      refine ⟨fun c₁ hc₁ => ?_, fun c₂ hc₂ => ?_⟩
      · simpa [hp2] using h c₁ hc₁ 0 h02
      · simpa [hp1] using h 0 h01 c₂ hc₂
    · rintro ⟨h1, h2⟩ c₁ hc₁ c₂ hc₂
      linarith [h1 c₁ hc₁, h2 c₂ hc₂]
  · intro f0
    refine ⟨fun t => by simpa using hasDerivAt_const t f0, ?_⟩
    dsimp only
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro t
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        have hc := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
        rw [mul_neg_one] at hc
        exact hc
      have hmul : HasDerivAt (fun s : ℝ => (f0 - 1) * Real.exp (-s))
          ((f0 - 1) * (-Real.exp (-t))) t := hexp.const_mul (f0 - 1)
      have hadd := (hasDerivAt_const t (1 : ℝ)).add hmul
      rw [zero_add] at hadd
      exact hadd.congr_deriv (by ring)
    · have htend : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa using tendsto_const_nhds.add (htend.const_mul (f0 - 1))
    · intro hf0 t ht
      have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hpos : 0 < Real.exp (-t) := Real.exp_pos (-t)
      nlinarith
