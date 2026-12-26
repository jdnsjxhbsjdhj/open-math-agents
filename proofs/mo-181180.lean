import OMAStatements.S_mo_181180

open OMA.S_mo_181180
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_181180.main := by
  intro a a' B L L' M M' t ha hL hM hTan hSupp hca hcL hcM' hcL'
  have hzero : ∀ f : ℝ → ℝ, f 0 = 0 →
      ∀ s, a' (L s) * L' s * f (B s) = 0 := by
    intro f hf s
    rcases hSupp s with hs | hs
    · rw [hs, mul_zero, zero_mul]
    · rw [hs, hf, mul_zero]
  have hmax := hzero (fun x => max x 0) (max_self 0)
  have hderiv : ∀ s, HasDerivAt (fun r => a (L r) * max (B r) 0)
      (a (L s) * M' s + (1 / 2 : ℝ) * a (L s) * L' s) s := by
    intro s
    have hpos : HasDerivAt (fun r => max (B r) 0)
        (0 + M' s + (1 / 2 : ℝ) * L' s) s := by
      rw [show (fun r => max (B r) 0) =
          (fun r => max (B 0) 0 + M r + (1 / 2 : ℝ) * L r) from funext hTan]
      exact (((hasDerivAt_const s (max (B 0) 0)).add (hM s)).add
        ((hL s).const_mul (1 / 2 : ℝ)))
    have heq : a' (L s) * L' s * max (B s) 0 +
        a (L s) * (0 + M' s + (1 / 2 : ℝ) * L' s) =
        a (L s) * M' s + (1 / 2 : ℝ) * a (L s) * L' s := by
      rw [hmax s]
      ring
    rw [← heq]
    exact (((ha (L s)).comp s (hL s)).mul hpos)
  have hg : Continuous (fun s => a (L s) * M' s) := (hca.comp hcL).mul hcM'
  have hh : Continuous (fun s => a (L s) * L' s) := (hca.comp hcL).mul hcL'
  have hi₁ : IntervalIntegrable (fun s => a (L s) * M' s) MeasureTheory.volume 0 t := hg.intervalIntegrable 0 t
  have hi₂ : IntervalIntegrable (fun s => a (L s) * L' s) MeasureTheory.volume 0 t := hh.intervalIntegrable 0 t
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => by simpa only [mul_assoc] using hderiv s) (hi₁.add (hi₂.const_mul (1 / 2 : ℝ)))
  rw [intervalIntegral.integral_add hi₁ (hi₂.const_mul (1 / 2 : ℝ)),
    intervalIntegral.integral_const_mul] at hi
  exact ⟨hmax, hderiv, hi.symm, hzero⟩
