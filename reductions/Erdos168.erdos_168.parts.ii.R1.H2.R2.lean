import OMAReductions.R_Erdos168_erdos_168_parts_ii_R1

namespace OMA.R_Erdos168_erdos_168_parts_ii_R1_H2_R2

open Filter
open scoped Topology Classical

/-- Existence of the ordinary density. -/
def H1 : Prop :=
  ∃ x : ℝ, Tendsto (fun n : ℕ => (Erdos168.F n : ℝ) / n) atTop (𝓝 x)

/-- Finite truncation estimate. The omitted rows and columns cost at most
2^(-m) + 3^(-m) in density. Allow a bounded counting error for each retained cell. -/
def H2 : Prop :=
  let localMax (n : ℕ) : ℕ :=
    ((Erdos168.IntervalNonTernarySets n).filter
      (fun S => ∀ x ∈ S, ∃ a b : ℕ, x = 2 ^ a * 3 ^ b)).sup Finset.card
  let weight (m : ℕ) : ℕ :=
    ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
      let d := 2 ^ a * 3 ^ b
      (localMax d - localMax (d - 1)) * 2 ^ (m - a) * 3 ^ (m - b)
  ∀ m n : ℕ, 0 < n →
    |(3 * 6 ^ m : ℝ) * ((Erdos168.F n : ℝ) / n) - weight m| ≤
      6 * 3 ^ m + (6 * 6 ^ m * (m : ℝ) ^ 2) / n

/-- For each denominator find a rectangle whose scaled numerator stays
outside the error radius around every multiple of the common denominator. -/
def H3 : Prop :=
  let localMax (n : ℕ) : ℕ :=
    ((Erdos168.IntervalNonTernarySets n).filter
      (fun S => ∀ x ∈ S, ∃ a b : ℕ, x = 2 ^ a * 3 ^ b)).sup Finset.card
  let weight (m : ℕ) : ℕ :=
    ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
      let d := 2 ^ a * 3 ^ b
      (localMax d - localMax (d - 1)) * 2 ^ (m - a) * 3 ^ (m - b)
  ∀ q : ℕ, 0 < q → ∃ m : ℕ, ∀ p : ℤ,
    6 * 3 ^ m * (q : ℤ) < |3 * 6 ^ m * p - (weight m : ℤ) * q|

theorem main : H1 → H2 → H3 → OMA.R_Erdos168_erdos_168_parts_ii_R1.H2 := by
  rintro ⟨x, hx⟩ hfin hsep
  let localMax (n : ℕ) : ℕ :=
    ((Erdos168.IntervalNonTernarySets n).filter
      (fun S => ∀ x ∈ S, ∃ a b : ℕ, x = 2 ^ a * 3 ^ b)).sup Finset.card
  let weight (m : ℕ) : ℕ :=
    ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
      let d := 2 ^ a * 3 ^ b
      (localMax d - localMax (d - 1)) * 2 ^ (m - a) * 3 ^ (m - b)
  change ∀ m n : ℕ, 0 < n → |(3 * 6 ^ m : ℝ) * ((Erdos168.F n : ℝ) / n) - weight m| ≤ 6 * 3 ^ m + (6 * 6 ^ m * (m : ℝ) ^ 2) / n at hfin
  unfold OMA.R_Erdos168_erdos_168_parts_ii_R1.H2
  have hs := hx.comp (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
  rw [show (fun k : ℕ => (Erdos168.F (k ^ 2) : ℝ) / ↑(k ^ 2 : ℕ)) =
    (fun n : ℕ => (Erdos168.F n : ℝ) / n) ∘ (fun k : ℕ => k ^ 2) from rfl, hs.limsup_eq]
  rintro ⟨r, rfl⟩
  obtain ⟨m, hm⟩ := hsep r.den r.den_pos
  have hl := ((hx.const_mul (3 * 6 ^ m : ℝ)).sub_const (weight m : ℝ)).abs
  have hr := (tendsto_const_nhds (x := (6 * 3 ^ m : ℝ))).add
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (6 * 6 ^ m * (m : ℝ) ^ 2) / n) atTop (𝓝 (0 : ℝ)))
  have hb := le_of_tendsto_of_tendsto hl hr
    (eventually_atTop.2 ⟨1, fun n hn => hfin m n hn⟩)
  rw [add_zero] at hb
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have he := mul_le_mul_of_nonneg_right hb hd.le
  rw [← abs_of_pos hd, ← abs_mul, sub_mul, mul_assoc, abs_of_pos hd,
    Rat.cast_def, div_mul_cancel₀ _ hd.ne'] at he
  exact (not_lt_of_ge he) (by exact_mod_cast hm r.num)

end OMA.R_Erdos168_erdos_168_parts_ii_R1_H2_R2
