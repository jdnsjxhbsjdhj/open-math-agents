import OMAReductions.R_oeis_a284187_R1
import Mathlib

/-!
# Truncating backward aliquot paths for the fifth image
Credit: @Zihanbubu. Source: Anton Mosunov, https://oeis.org/A284187.
Formalization by Sudharsan Rajendiran. Parent reduction by @gawydion.

Each retained output has a finite witness search. At each of the five
transitions require a bounded backward ratio, except at inputs with
at most four divisors (where even a quadratic-size jump is natural).
The overall search cap uses the fifth iterate of squaring. No claim
is made that every input satisfies it. We charge a missing output
only once, regardless of how many long paths reach it. No rate of
convergence uniform in the cutoff is assumed.
-/

namespace OMA.R_oeis_a284187_R1_H2_R1
open Filter Finset OMA.S_oeis_a284187
open scoped Topology

def H1 : Prop :=
  let T := fun K x : ℕ => {m : ℕ | m ≤ x ∧ ∃ n ≤ (K + m + 2)^32, s^[5] n = m ∧
    ∀ j : ℕ, j < 5 → s^[j] n ≤ K * (s^[j+1] n + 1) ∨ (s^[j] n).divisors.card ≤ 4}
  ∀ K : ℕ, ∃ d : ℝ, Tendsto (fun x => ((T K x).ncard : ℝ) / x) atTop (𝓝 d)

def H2 : Prop :=
  let T := fun K x : ℕ => {m : ℕ | m ≤ x ∧ ∃ n ≤ (K + m + 2)^32, s^[5] n = m ∧
    ∀ j : ℕ, j < 5 → s^[j] n ≤ K * (s^[j+1] n + 1) ∨ (s^[j] n).divisors.card ≤ 4}
  let U := fun x : ℕ => {m : ℕ | m ≤ x ∧ ∃ n : ℕ, s^[5] n = m}
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ᶠ x : ℕ in atTop,
    ((U x \ T K x).ncard : ℝ) ≤ ε * x

theorem main : H1 → H2 → OMA.R_oeis_a284187_R1.H2 := by
  intro hd ht
  let T := fun K x : ℕ => {m : ℕ | m ≤ x ∧ ∃ n ≤ (K + m + 2)^32, s^[5] n = m ∧
    ∀ j : ℕ, j < 5 → s^[j] n ≤ K * (s^[j+1] n + 1) ∨ (s^[j] n).divisors.card ≤ 4}
  let U := fun x : ℕ => {m : ℕ | m ≤ x ∧ ∃ n : ℕ, s^[5] n = m}
  let f := fun x : ℕ => ((U x).ncard : ℝ) / x
  let g := fun K x : ℕ => ((T K x).ncard : ℝ) / x
  change ∀ K : ℕ, ∃ d : ℝ, Tendsto (g K) atTop (𝓝 d) at hd
  change ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ᶠ x : ℕ in atTop,
    ((U x \ T K x).ncard : ℝ) ≤ ε * x at ht
  have diff (K x : ℕ) : dist (f x) (g K x) = ((U x \ T K x).ncard : ℝ) / x := by
    have sub : T K x ⊆ U x := by
      rintro m ⟨hm,n,_,hn,_⟩
      exact ⟨hm,n,hn⟩
    have fin : (U x).Finite := (Set.finite_Iic x).subset fun _ h => h.1
    have eq : ((U x \ T K x).ncard : ℝ) + (T K x).ncard = (U x).ncard :=
      by exact_mod_cast Set.ncard_sdiff_add_ncard_of_subset sub fin
    rw [Real.dist_eq]
    unfold f g
    rw [← eq, add_div, add_sub_cancel_right, abs_of_nonneg (by positivity)]
  change ∃ d : ℝ, Tendsto f atTop (𝓝 d)
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := ht (ε/4) (by positivity)
  obtain ⟨d, hlim⟩ := hd K
  have hd' : ∀ᶠ x in atTop, dist (f x) d < ε / 2 := by
    filter_upwards [hK, Metric.tendsto_nhds.mp hlim (ε/4) (by positivity),
        eventually_gt_atTop 0] with x hx hx' hpos
    have hbound : dist (f x) (g K x) ≤ ε / 4 := by
      rw [diff]
      exact (div_le_iff₀ (by exact_mod_cast hpos : (0 : ℝ) < x)).mpr hx
    linarith [dist_triangle (f x) (g K x) d]
  obtain ⟨N, hN⟩ := eventually_atTop.1 hd'
  exact ⟨N, fun m hm n hn => by
    linarith [hN m hm, hN n hn, dist_triangle_right (f m) (f n) d]⟩

end OMA.R_oeis_a284187_R1_H2_R1
