import OMAStatements.S_mo_166186
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_166186.main := by
  constructor
  · dsimp only
    have hsinh_pos : ∀ ℓ : ℝ, 0 < ℓ → 0 < Real.sinh (ℓ / 2) := fun ℓ hℓ ↦
      Real.sinh_pos_iff.mpr (by linarith)
    refine ⟨fun ℓ hℓ ↦ ?_, fun ℓ₁ ℓ₂ h1 h12 ↦ ?_, ?_⟩
    · have hs := hsinh_pos ℓ hℓ
      refine ⟨Real.arsinh_pos_iff.mpr (by positivity), ?_⟩
      rw [Real.sinh_arsinh, mul_one_div_cancel hs.ne']
    · have hs1 := hsinh_pos ℓ₁ h1
      have hslt : Real.sinh (ℓ₁ / 2) < Real.sinh (ℓ₂ / 2) :=
        Real.sinh_strictMono (by linarith)
      have hdiv : 1 / Real.sinh (ℓ₂ / 2) < 1 / Real.sinh (ℓ₁ / 2) :=
        one_div_lt_one_div_of_lt hs1 hslt
      exact Real.arsinh_strictMono hdiv
    · have hsinh0 : Filter.Tendsto (fun ℓ : ℝ ↦ Real.sinh (ℓ / 2))
          (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : ContinuousAt (fun ℓ : ℝ ↦ Real.sinh (ℓ / 2)) 0 :=
            Real.continuous_sinh.continuousAt.comp (continuousAt_id.div_const 2)
          simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        · filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
          exact hsinh_pos ℓ hℓ
      have hinv : Filter.Tendsto (fun ℓ : ℝ ↦ (Real.sinh (ℓ / 2))⁻¹)
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
        tendsto_inv_nhdsGT_zero.comp hsinh0
      have harsinh : Filter.Tendsto Real.arsinh Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        refine ⟨Real.sinh b, fun x hx ↦ ?_⟩
        calc b = Real.arsinh (Real.sinh b) := (Real.arsinh_sinh b).symm
          _ ≤ Real.arsinh x := Real.arsinh_strictMono.monotone hx
      simpa [one_div, Function.comp_def] using harsinh.comp hinv
  · intro g g₁ g₂ hg; omega
