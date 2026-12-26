import OMAReductions.R_Erdos50_erdos_50_R1_H2_R1

open Filter Set Topology

namespace OMA.R_Erdos50_erdos_50_R1_H2_R1_H1_R1

-- The product over primes up to m dividing n is periodic modulo m!.
-- Removing larger primes increases the ratio by at most the sum of their
-- reciprocals. Their mean contribution is bounded by the sum of 1/k²
-- for k > m, hence at most 1/m. Markov's inequality gives the error below.
/-- Compare an interval increment with a finite count enlarged on the right. -/
def H1 : Prop :=
  ∀ f : ℝ → ℝ,
    (∀ c ∈ Icc (0 : ℝ) 1, {n : ℕ | (Nat.totient n : ℝ) < c * n}.HasDensity (f c)) →
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → ∀ h : ℝ, 0 < h → ∀ m : ℕ, 0 < m →
      f b - f a ≤
        (((Finset.range m.factorial).filter fun n =>
          (∏ p ∈ (Finset.range (m+1)).filter (fun p => Nat.Prime p ∧ p ∣ n),
            (1 - (p : ℝ)⁻¹)) ∈ Ico a (b+h)).card : ℝ) / m.factorial +
          1 / ((m : ℝ) * h)

/-- Find arbitrarily small right-hand annuli with sparse truncated products.
The cutoff condition makes the omitted-prime error at most εh. -/
def H2 : Prop :=
  ∀ x ∈ Ioo (0 : ℝ) 1, ¬ Irrational x →
    x ∈ closure {r : ℝ | ∃ n : ℕ, r = (Nat.totient n : ℝ) / n} →
    ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      ∃ h : ℝ, 0 < h ∧ h < δ ∧ ∃ m : ℕ, 0 < m ∧ 1 ≤ ε * (m : ℝ) * h ^ 2 ∧
        (((Finset.range m.factorial).filter fun n =>
          (∏ p ∈ (Finset.range (m+1)).filter (fun p => Nat.Prime p ∧ p ∣ n),
            (1 - (p : ℝ)⁻¹)) ∈ Ico (x+h) (x+3*h)).card : ℝ) / m.factorial ≤ ε * h

theorem main : H1 → H2 → OMA.R_Erdos50_erdos_50_R1_H2_R1.H1 := by
  rintro h1 h2 f hf x hx hrat hcl ⟨y, hy, hd⟩
  have he : 0 < y / 6 := by positivity
  obtain ⟨d, hdpos, hlim⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hasDerivWithinAt_iff_tendsto_slope.mp hd) _ he
  obtain ⟨h, hh, hsmall, m, hm, hcut, hcount⟩ :=
    h2 x hx hrat hcl (y/6) (min (d/2) ((1-x)/2)) he
      (lt_min (by positivity) (by linarith [hx.2]))
  obtain ⟨hdist, hend⟩ := lt_min_iff.mp hsmall
  have hs (z : ℝ) (hz : x < z) (hz' : z ≤ x + 2*h) :
      (y - y/6) * (z-x) < f z - f x ∧ f z - f x < (y + y/6) * (z-x) := by
    have hz0 : 0 < z-x := by linarith
    have hmem : z ∈ Icc (0 : ℝ) 1 \ {x} :=
      ⟨⟨by linarith [hx.1], by linarith⟩, ne_of_gt hz⟩
    have ht := hlim hmem (by rw [Real.dist_eq, abs_of_pos hz0]; linarith)
    rw [Real.dist_eq, abs_lt, slope_def_field] at ht
    exact ⟨(lt_div_iff₀ hz0).mp (by linarith), (div_lt_iff₀ hz0).mp (by linarith)⟩
  have ha := (hs (x+h) (by linarith) (by linarith)).2
  have hb := (hs (x+2*h) (by linarith) le_rfl).1
  have hu := h1 f hf (x+h) (x+2*h) (by linarith [hx.1]) (by linarith)
    (by linarith) h hh m hm
  rw [show x+2*h+h = x+3*h by ring] at hu
  have herr : 1 / ((m : ℝ) * h) ≤ y/6 * h := by
    rw [div_le_iff₀ (by positivity : 0 < (m : ℝ) * h)]
    exact hcut.trans_eq (by ring)
  linarith only [ha, hb, hu.trans (add_le_add hcount herr), mul_pos hy hh]

end OMA.R_Erdos50_erdos_50_R1_H2_R1_H1_R1
