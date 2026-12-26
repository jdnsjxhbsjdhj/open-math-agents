import OMAReductions.R_oeis_a006512_R1

open Filter Finset Real
open scoped Topology BigOperators ArithmeticFunction.Moebius

namespace OMA.R_oeis_a006512_R1_H2_R1

/-- Dyadic logarithm lower-envelope inequality on `(N, 2N]` for nonnegative weights. -/
def H1 : Prop :=
  ∀ (N : ℕ) (w : ℕ → ℝ), 1 ≤ N → (∀ n ∈ Ioc N (2 * N), 0 ≤ w n) →
    (∑ n ∈ Ioc N (2 * N),
      ((if n.Prime then (1 : ℝ) else 0) + (if (n + 2).Prime then (1 : ℝ) else 0)) * w n) *
        log (N : ℝ) ≤
    ∑ n ∈ Ioc N (2 * N),
      ((if n.Prime then log (n : ℝ) else 0) +
       (if (n + 2).Prime then log ((n + 2 : ℕ) : ℝ) else 0)) * w n

/-- Unweighted prime-indicator `{0, 2}` Selberg moment lower bound exceeding `S2`. -/
def H2 : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 / 4 ∧ ∃ l : ℕ, 0 < l ∧ ∃ δ : ℝ, 0 < δ ∧
  let R (N : ℕ) : ℝ := (N : ℝ) ^ r
  let S : Finset ℕ := {0, 2}
  let w (N n : ℕ) : ℝ :=
    ((∑ d ∈ (Icc 1 ⌊R N⌋₊).filter (fun d => d ∣ ∏ a ∈ S, (n + a)),
        (μ d : ℝ) * (log (R N / d)) ^ (2 + l)) / (Nat.factorial (2 + l) : ℝ)) ^ 2
  let C (N : ℕ) : ℝ := (N : ℝ) * (log (R N)) ^ (2 + 2 * l) *
    (Nat.choose (2 * l) l : ℝ) / (Nat.factorial (2 + 2 * l) : ℝ)
  let S2 : ℝ := ∏' p : Nat.Primes,
    (1 - ((S.image (fun a => a % (p : ℕ))).card : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2
  ∃ᶠ N : ℕ in atTop,
    1 ≤ N ∧
    (S2 + δ) * C N ≤
      ∑ n ∈ Ioc N (2 * N),
        ((if n.Prime then (1 : ℝ) else 0) + (if (n + 2).Prime then (1 : ℝ) else 0)) * w N n

theorem main : H1 → H2 → OMA.R_oeis_a006512_R1.H2 := by
  intro h1 ⟨r, hr0, hr4, l, hl, δ, hδ, hfreq⟩
  refine ⟨r, hr0, hr4, l, hl, δ, hδ, ?_⟩
  refine hfreq.mono fun N ⟨hN1, hbound⟩ => ?_
  have hlog_nn : 0 ≤ log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  exact (mul_le_mul_of_nonneg_right hbound hlog_nn).trans
    (h1 N _ hN1 (fun _ _ => sq_nonneg _))

end OMA.R_oeis_a006512_R1_H2_R1
