import OMAReductions.R_Erdos50_erdos_50_R2_H2_R2

namespace OMA.R_Erdos50_erdos_50_R2_H2_R2_H2_R1

/- The denominator condition also admits irrational x. We work with the finite law
of the ratio contributed by primes up to m, sampled over one complete period. -/
/-- Truncation estimate. The ratio can only decrease on restoring the omitted
primes. Its mean drop is at most the sum of 1/p² for p > m, at most 1/m.
Markov's inequality at threshold h then costs at most h². -/
def H1 : Prop :=
  let wheel := fun (m : ℕ) (t : ℝ) =>
    let P := (Finset.range (m + 1)).filter Nat.Prime
    let M := ∏ p ∈ P, p
    (((Finset.range M).filter fun n =>
      (∏ p ∈ P.filter (fun p => p ∣ n), (1 - (p : ℝ)⁻¹)) < t).card : ℝ) / M
  ∀ f : ℝ → ℝ,
  (∀ c ∈ Set.Icc (0 : ℝ) 1, {n : ℕ | (Nat.totient n : ℝ) < c * n}.HasDensity (f c)) →
  ∀ m : ℕ, ∀ h : ℝ, 0 < h → 1 ≤ (m : ℝ) * h ^ 3 →
  ∀ t ∈ Set.Icc (0 : ℝ) 1, wheel m t ≤ f t ∧ f t ≤ wheel m (t + h) + h ^ 2

/-- Find a light interval of width 2h containing x in a finite period.
The scale and cutoff may both be chosen, subject to the tail budget. -/
def H2 : Prop :=
  let wheel := fun (m : ℕ) (t : ℝ) =>
    let P := (Finset.range (m + 1)).filter Nat.Prime
    let M := ∏ p ∈ P, p
    (((Finset.range M).filter fun n =>
      (∏ p ∈ P.filter (fun p => p ∣ n), (1 - (p : ℝ)⁻¹)) < t).card : ℝ) / M
  ∀ x ∈ Set.Ioo (0 : ℝ) 1, (¬∃ d : ℕ, 0 < d ∧ x = (d.totient : ℝ) / d) →
      (∀ q : ℚ, (q : ℝ) = x → 4 ≤ q.den) →
      (∃ C > (0 : ℝ), ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ → ∀ D : Finset ℕ,
        (∀ d ∈ D, 0 < d) → (∀ d ∈ D, ∏ p ∈ d.primeFactors, p = d) →
        (∀ d ∈ D, ∀ p ∈ d.primeFactors, h * (p : ℝ) < 1) →
        (∀ d ∈ D, |(d.totient : ℝ) / d - x| ≤ h) →
        (∑ d ∈ D, (d : ℝ)⁻¹) ≤ C * h * (1 + Real.log h⁻¹)) →
      ∀ ε > (0 : ℝ), ∀ r > (0 : ℝ), ∃ h : ℝ, 0 < h ∧ h < r ∧
        ∃ m : ℕ, 1 ≤ (m : ℝ) * h ^ 3 ∧ ∃ a : ℝ, x - 2*h ≤ a ∧ a ≤ x ∧
          wheel m (a + 2*h) - wheel m a ≤ ε*h

theorem main : H1 → H2 → OMA.R_Erdos50_erdos_50_R2_H2_R2.H2 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  rintro f hf x hx hn hden hb ⟨y, hy, hd⟩
  have he : 0 < y / 8 := by positivity
  obtain ⟨δ, hδ, hloc⟩ := Metric.mem_nhdsWithin_iff.mp (hd.isLittleO.def he)
  obtain ⟨h, hp, hr, m, hm, a, ha, ha' , hw⟩ :=
    h2 x hx hn hden hb (y / 8) he
      (min (y / 8) (min (δ / 2) (min (x / 2) (1 - x))))
      (lt_min he (lt_min (half_pos hδ) (lt_min (half_pos hx.1) (sub_pos.mpr hx.2))))
  simp only [lt_min_iff] at hr
  have ha0 : a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.2]⟩
  have ha1 : a + h ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ha0.1], by linarith⟩
  have err (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (hz' : |z - x| ≤ 2*h) :
      |f z - f x - (z - x) * y| ≤ y / 8 * (2*h) := by
    have hball : z ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      linarith
    have hh := hloc ⟨hball, hz⟩
    change ‖f z - f x - (z - x) • y‖ ≤ y / 8 * ‖z - x‖ at hh
    simp only [Real.norm_eq_abs, smul_eq_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hz' he.le)
  have ea := (abs_le.mp (err a ha0 (abs_le.mpr ⟨by linarith, by linarith⟩))).2
  have eb := (abs_le.mp (err (a+h) ha1 (abs_le.mpr ⟨by linarith, by linarith⟩))).1
  have upper := (h1 f hf m h hp hm (a+h) ha1).2
  rw [show a+h+h = a+2*h by ring] at upper
  have lower := (h1 f hf m h hp hm a ha0).1
  linarith [mul_lt_mul_of_pos_right hr.1 hp, mul_pos hy hp]

end OMA.R_Erdos50_erdos_50_R2_H2_R2_H2_R1
