import OMAReductions.R_oeis_a256963_R1
import Mathlib

/-!
# Finite memory of the two adjacent transfer weights
Credit: @Zihanbubu. Source: https://oeis.org/A256963.
The R1 parent mentions binary normality as an approach. We isolate
the exact predictor property it would need to supply.

At depth k the two weights starting at i and i+1 use only the
2k signs strictly before the tested sign. Consequently both
averages involve the same unweighted finite-history test.
The polynomial weight in the second average can be treated
separately by partial summation.
-/

namespace OMA.R_oeis_a256963_R1_H3_R1
open Filter Finset OMA.S_oeis_a256963
open scoped Topology

def H1 : Prop :=
  ∀ (s : ℕ → ℝ) (w : ℕ → ℕ → ℝ), (∀ i, w 0 i = 1) →
  (∀ k i, w (k+1) i = (s (i+2*k) * w k i - w k (i+1))/2) →
  ∀ k i j : ℕ, (∀ a : ℕ, a < 2*k → s (i+a) = s (j+a)) →
    w k i = w k j ∧ w k (i+1) = w k (j+1)

def H2 : Prop :=
  let s := fun i : ℕ => if 0 ≤ f (i+1) + 2*f i - ((i:ℤ)+3) then (1:ℝ) else -1
  ∀ (d : ℕ) (u : ℕ → ℝ),
    (∀ i j : ℕ, (∀ a : ℕ, a < d → s (i+a) = s (j+a)) → u i = u j) →
    Tendsto (fun n : ℕ => (∑ i ∈ range n, s (i+d) * u i) / (n:ℝ))
      atTop (𝓝 0)

def H3 : Prop :=
  ∀ (v : ℕ → ℝ) (A B : ℝ),
    Tendsto (fun n : ℕ => (∑ i ∈ range n, v i) / (n:ℝ)) atTop (𝓝 0) →
    Tendsto (fun n : ℕ => (∑ i ∈ range n, v i * (A * (i:ℝ) + B)) / (n:ℝ)^2)
      atTop (𝓝 0)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a256963_R1.H3 := by
  intro memory test weight
  let s := fun i : ℕ => if 0 ≤ f (i+1) + 2*f i - ((i:ℤ)+3) then (1:ℝ) else -1
  intro w base step k
  have loc := memory s w base step k
  have cancel : ∀ u : ℕ → ℝ,
      (∀ i j : ℕ, (∀ a : ℕ, a < 2*k → s (i+a) = s (j+a)) → u i = u j) →
      Tendsto (fun n : ℕ => (∑ i ∈ range n, s (i+2*k) * u i) / (n:ℝ))
        atTop (𝓝 0) := test (2*k)
  constructor
  · have h := cancel (fun i => w k i * w k (i+1)) (by
      intro i j e
      rw [(loc i j e).1, (loc i j e).2])
    simpa only [mul_assoc] using h
  · have h := cancel (w k) (fun i j e => (loc i j e).1)
    have t := weight (fun i => s (i+2*k) * w k i) 3 (6*(k:ℝ)+14) h
    apply Tendsto.congr' _ t
    filter_upwards with n
    apply congrArg (fun a : ℝ => a / (n:ℝ)^2)
    apply sum_congr rfl
    intro i _
    change s (i+2*k) * w k i * (3 * (i:ℝ) + (6*(k:ℝ)+14)) =
      s (i+2*k) * w k i * (3*((i+2*k:ℕ):ℝ)+14)
    push_cast
    ring

end OMA.R_oeis_a256963_R1_H3_R1
