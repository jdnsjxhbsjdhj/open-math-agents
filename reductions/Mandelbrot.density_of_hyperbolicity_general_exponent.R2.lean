import FormalConjectures.Wikipedia.Mandelbrot

-- Reduction Mandelbrot.density_of_hyperbolicity_general_exponent.R2
-- Credit: @winsid96

namespace OMA.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R2

/-- Open step. At each scale one common cutoff suffices, for both escape tests
and strict returns. For fixed n, q and N there are only finite iterates and
real algebraic inequalities (expand complex numbers into coordinates). -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ q : ℕ, ∃ N : ℕ, ∀ c : ℂ,
    (∀ k : ℕ, k ≤ N → ‖(fun x : ℂ ↦ x ^ n + c)^[k] 0‖ ≤ 2) →
    ∃ (a z : ℂ) (r : ℝ) (m : ℕ), ‖c - a‖ < 1 / (q + 1 : ℝ) ∧
      0 < m ∧ m ≤ N ∧ 0 < r ∧
      let step : ℂ × ℝ → ℂ × ℝ := fun s ↦
        (s.1 ^ n + a, n * (‖s.1‖ + r * s.2) ^ (n - 1) * s.2)
      let w := step^[m] (z, 1)
      ‖w.1 - z‖ + r * w.2 < r

/-- Analytic step. The second coordinate bounds accumulated expansion on
the original disk. A strict return certifies an attracting periodic point. -/
def H2 : Prop :=
  ∀ (n : ℕ) (a z : ℂ) (r : ℝ) (m : ℕ), 0 < m → 0 < r →
    (let step : ℂ × ℝ → ℂ × ℝ := fun s ↦
       (s.1 ^ n + a, n * (‖s.1‖ + r * s.2) ^ (n - 1) * s.2)
     let w := step^[m] (z, 1)
     ‖w.1 - z‖ + r * w.2 < r) →
    ∃ x, Mandelbrot.IsAttractingCycle (fun y ↦ y ^ n + a) m x

theorem main : H1 → H2 → type_of% @Mandelbrot.density_of_hyperbolicity_general_exponent := by
  intro test trap n hn c hc
  rw [Mandelbrot.multibrotSet_eq hn] at hc
  have h₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : (2 : ℝ) ^ (n - 1 : ℝ)⁻¹ ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (inv_le_one_of_one_le₀ (by linarith))
      _ = 2 := Real.rpow_one _
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := test n hn q
  obtain ⟨a, z, r, m, ha, hm, _, hr, hw⟩ := hN c (fun k _ ↦ (hc k).trans hb)
  obtain ⟨x, hx⟩ := trap n a z r m hm hr hw
  exact ⟨a, ⟨m, x, hx⟩, by rw [dist_eq_norm]; exact ha.trans hq⟩

end OMA.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R2
