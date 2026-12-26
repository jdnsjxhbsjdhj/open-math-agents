import OMAReductions.R_oeis_a011754_R1

namespace OMA.R_oeis_a011754_R1_H2_R1

open Filter Topology

/-- Partition of the binary expansion of `3^n` into `0`-bits and `1`-bits. -/
def H1 : Prop :=
  ∀ n : ℕ,
    ((Nat.digits 2 (3 ^ n)).filter (· = 0)).length + OMA.S_oeis_a011754.a n =
      (Nat.digits 2 (3 ^ n)).length

/-- Vanishing normalized bit-imbalance between `1`-bits and `0`-bits of `3^n`. -/
def H2 : Prop :=
  Tendsto
    (fun n : ℕ =>
      ((OMA.S_oeis_a011754.a n : ℝ) -
        (((Nat.digits 2 (3 ^ n)).filter (· = 0)).length : ℝ)) /
        ((Nat.digits 2 (3 ^ n)).length : ℝ))
    atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_oeis_a011754_R1.H2 := by
  intro h1 h2
  have hcomb :
      Tendsto
        (fun n : ℕ =>
          (((OMA.S_oeis_a011754.a n : ℝ) -
              (((Nat.digits 2 (3 ^ n)).filter (· = 0)).length : ℝ)) /
              ((Nat.digits 2 (3 ^ n)).length : ℝ) + 1) / 2)
        atTop (𝓝 (1 / 2)) := by
    simpa only [zero_add] using (h2.add (tendsto_const_nhds (x := (1 : ℝ)))).div_const (2 : ℝ)
  refine hcomb.congr fun n => ?_
  have h3 : 3 ^ n ≠ 0 := by positivity
  have hne : Nat.digits 2 (3 ^ n) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr h3
  have hL_pos : 0 < (Nat.digits 2 (3 ^ n)).length := List.length_pos_iff_ne_nil.mpr hne
  have hL : ((Nat.digits 2 (3 ^ n)).length : ℝ) ≠ 0 := by exact_mod_cast hL_pos.ne'
  have hpart :
      (((Nat.digits 2 (3 ^ n)).filter (· = 0)).length : ℝ) + (OMA.S_oeis_a011754.a n : ℝ) =
        ((Nat.digits 2 (3 ^ n)).length : ℝ) := by
    exact_mod_cast h1 n
  field_simp [hL]
  linarith

end OMA.R_oeis_a011754_R1_H2_R1
