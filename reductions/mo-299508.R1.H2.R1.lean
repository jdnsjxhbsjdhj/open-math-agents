import OMAReductions.R_mo_299508_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Sub-reduction of mo-299508.R1.H2 (huge prime squares p^2 > floor(m^(1/k)) in [m, m + floor(m^(1/k))])
-- by splitting on the cofactor q = n / p^2 at threshold Q = floor(m^(1/(k+1))):
--   H1: small cofactors n / p^2 <= floor(m^(1/(k+1))) (very large prime squares; elementary bound <= Q = o(m^(1/k))).
--   H2: large cofactors n / p^2 > floor(m^(1/(k+1))) (intermediate prime squares, the Filaseta-Trifonov / Granville core).

namespace OMA.R_mo_299508_R1_H2_R1

open Filter Real
open scoped Topology

/-- Small-cofactor huge prime-square multiples: `n / p ^ 2 ≤ ⌊m ^ (1 / (k + 1))⌋₊`. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    Tendsto
      (fun m : ℕ =>
        (Set.ncard {n : ℕ | m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ ∧
          ∃ p : ℕ, p.Prime ∧ ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ < p ^ 2 ∧ p ^ 2 ∣ n ∧
            n / p ^ 2 ≤ ⌊(m : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))⌋₊} : ℝ) /
        (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
      atTop (𝓝 0)

/-- Large-cofactor huge prime-square multiples: `⌊m ^ (1 / (k + 1))⌋₊ < n / p ^ 2`. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    Tendsto
      (fun m : ℕ =>
        (Set.ncard {n : ℕ | m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ ∧
          ∃ p : ℕ, p.Prime ∧ ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ < p ^ 2 ∧ p ^ 2 ∣ n ∧
            ⌊(m : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))⌋₊ < n / p ^ 2} : ℝ) /
        (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
      atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_mo_299508_R1.H2 := by
  intro h1 h2 k hk
  have hsum : Tendsto
      (fun m : ℕ =>
        (Set.ncard {n : ℕ | m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ ∧
          ∃ p : ℕ, p.Prime ∧ ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ < p ^ 2 ∧ p ^ 2 ∣ n ∧
            n / p ^ 2 ≤ ⌊(m : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))⌋₊} : ℝ) /
          (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) +
        (Set.ncard {n : ℕ | m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ ∧
          ∃ p : ℕ, p.Prime ∧ ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ < p ^ 2 ∧ p ^ 2 ∣ n ∧
            ⌊(m : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))⌋₊ < n / p ^ 2} : ℝ) /
          (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
      atTop (𝓝 0) := by
    simpa using (h1 k hk).add (h2 k hk)
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    set h := ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊
    set Q := ⌊(m : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))⌋₊
    set S := {n : ℕ | m ≤ n ∧ n ≤ m + h ∧ ∃ p : ℕ, p.Prime ∧ h < p ^ 2 ∧ p ^ 2 ∣ n}
    set S1 := {n : ℕ | m ≤ n ∧ n ≤ m + h ∧ ∃ p : ℕ, p.Prime ∧ h < p ^ 2 ∧ p ^ 2 ∣ n ∧ n / p ^ 2 ≤ Q}
    set S2 := {n : ℕ | m ≤ n ∧ n ≤ m + h ∧ ∃ p : ℕ, p.Prime ∧ h < p ^ 2 ∧ p ^ 2 ∣ n ∧ Q < n / p ^ 2}
    have hfin1 : S1.Finite :=
      (Set.finite_Icc m (m + h)).subset (fun n hn => ⟨hn.1, hn.2.1⟩)
    have hfin2 : S2.Finite :=
      (Set.finite_Icc m (m + h)).subset (fun n hn => ⟨hn.1, hn.2.1⟩)
    have hsub : S ⊆ S1 ∪ S2 := by
      intro n hn
      rcases hn with ⟨hn1, hn2, p, hp, hgt, hdvd⟩
      rcases le_or_gt (n / p ^ 2) Q with hle | hlt
      · exact Or.inl ⟨hn1, hn2, p, hp, hgt, hdvd, hle⟩
      · exact Or.inr ⟨hn1, hn2, p, hp, hgt, hdvd, hlt⟩
    have hcard : S.ncard ≤ S1.ncard + S2.ncard :=
      (Set.ncard_le_ncard hsub (hfin1.union hfin2)).trans (Set.ncard_union_le S1 S2)
    have hcard_r : (S.ncard : ℝ) ≤ (S1.ncard : ℝ) + (S2.ncard : ℝ) := by
      exact_mod_cast hcard
    rw [← add_div]
    exact div_le_div_of_nonneg_right hcard_r (Real.rpow_nonneg (Nat.cast_nonneg m) _)

end OMA.R_mo_299508_R1_H2_R1
