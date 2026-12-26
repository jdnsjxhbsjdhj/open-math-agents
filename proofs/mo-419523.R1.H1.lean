import OMAReductions.R_mo_419523_R1

open OMA.S_mo_419523

theorem OMA.solution : OMA.R_mo_419523_R1.H1 := by
  have hall : Summable (fun n : ℕ => (1 : ℝ) / (n.factorial : ℝ)) := by
    simpa using Real.summable_pow_div_factorial (1 : ℝ)
  have hsub : ∀ A : Set ℕ, Summable (fun n : A => (1 : ℝ) / ((n : ℕ).factorial : ℝ)) :=
    fun A => hall.subtype A
  refine ⟨hsub, fun A hinf => ?_⟩
  obtain ⟨a₀, ha₀⟩ := hinf.nonempty
  unfold x
  let i₀ : A := ⟨a₀, ha₀⟩
  have hle : (1 : ℝ) / ((i₀ : ℕ).factorial : ℝ) ≤
      ∑' n : A, (1 : ℝ) / ((n : ℕ).factorial : ℝ) := by
    simpa using (hsub A).sum_le_tsum ({i₀} : Finset A) (fun n _ => by positivity)
  have hfac_pos : (0 : ℝ) < ((i₀ : ℕ).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (i₀ : ℕ)
  have hterm_pos : (0 : ℝ) < (1 : ℝ) / ((i₀ : ℕ).factorial : ℝ) := div_pos one_pos hfac_pos
  linarith
