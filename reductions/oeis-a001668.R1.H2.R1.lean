import OMAReductions.R_oeis_a001668_R1

namespace OMA.R_oeis_a001668_R1_H2_R1

/-- Absolute summability after shifting the index by `1` implies summability of the full sequence. -/
def H1 : Prop :=
  ∀ g : ℕ → ℝ, Summable (fun k : ℕ => |g (k + 1)|) → Summable g

/-- Absolute summability of the relative positive-atmosphere errors starting at walk length `2`. -/
def H2 : Prop :=
  let μ := Real.sqrt (2 + Real.sqrt 2)
  let p := (11 : ℝ) / 32
  Summable (fun k : ℕ =>
    let n := (k + 1) + 1
    let extensions := Nat.card
      {t : OMA.S_oeis_a001668.SAW n × (ℤ × ℤ) //
        OMA.S_oeis_a001668.HexAdj (t.1.val (Fin.last n)) t.2 ∧ t.2 ∉ Set.range t.1.val}
    |(extensions : ℝ) / OMA.S_oeis_a001668.a n / (μ * (((n : ℝ) + 1) / n) ^ p) - 1|)

theorem main : H1 → H2 → OMA.R_oeis_a001668_R1.H2 := by
  intro h1 h2
  exact h1 _ h2

end OMA.R_oeis_a001668_R1_H2_R1
