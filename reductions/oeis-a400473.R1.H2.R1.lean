import OMAReductions.R_oeis_a400473_R1
import Mathlib

/-!
# A weighted two-moment test for the primorial race

Credit: @Zihanbubu. Source: Alain Rocchelli, https://oeis.org/A400473.
See also the exceptional-index split proposed in note #2587319.
Here the inputs are a coarse witness bound and two prime-weighted
moments of small-witness counts, normalized at a common scale in each
dyadic block. Neither moment involves the minimum. The first bound
can in particular come from the sibling conjecture, but permits a
constant loss. A zero count costs a full unit of squared error.
-/

namespace OMA.R_oeis_a400473_R1_H2_R1
open OMA.S_oeis_a400473 Finset Filter
open scoped Topology Classical

def H1 : Prop :=
  ∀ (s : Finset ℕ) (t C : ℝ) (X : ℕ → ℝ), 0 ≤ t → 0 ≤ C →
    (∀ n ∈ s, (a n : ℝ) ≤ C * primeAt n) →
    (∀ n ∈ s, X n ≠ 0 → ∃ d, Qualifies (OMA.S_oeis_a400473.primorial n) d ∧ (d : ℝ) ≤ t * primeAt n) →
    (∑ n ∈ s, (a n : ℝ)) ≤ t * (∑ n ∈ s, (primeAt n : ℝ)) +
      C * ((∑ n ∈ s, (primeAt n : ℝ)) - 2 * (∑ n ∈ s, (primeAt n : ℝ) * X n) +
        ∑ n ∈ s, (primeAt n : ℝ) * (X n)^2)

def H2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ d, Qualifies (OMA.S_oeis_a400473.primorial n) d ∧ (d : ℝ) ≤ C * primeAt n

def H3 : Prop :=
  ∀ t : ℝ, 0 < t → ∃ w : ℕ → ℝ,
    let X (n : ℕ) := w (Nat.log 2 n) *
      (((Icc 1 (primeAt n)).filter (fun d => Qualifies (OMA.S_oeis_a400473.primorial n) d ∧
        (d : ℝ) ≤ t * primeAt n)).card : ℝ)
    let P (N : ℕ) := ∑ n ∈ Icc 1 N, (primeAt n : ℝ)
    Tendsto (fun N => (∑ n ∈ Icc 1 N, (primeAt n : ℝ) * X n) / P N) atTop (𝓝 1) ∧
    Tendsto (fun N => (∑ n ∈ Icc 1 N, (primeAt n : ℝ) * (X n)^2) / P N) atTop (𝓝 1)

theorem majorant : H1 := by
  intro s t C X ht hc bound hit
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  have e : 0 ≤ C * (primeAt n : ℝ) * (1 - X n)^2 := by positivity
  by_cases hz : X n = 0
  · rw [hz]
    have : 0 ≤ t * (primeAt n : ℝ) := by positivity
    nlinarith [bound n hn]
  obtain ⟨d,hd,hdt⟩ := hit n hn hz
  have l : a n ≤ d := Nat.sInf_le (s := {d | Qualifies (OMA.S_oeis_a400473.primorial n) d}) hd
  have l' : (a n : ℝ) ≤ d := by exact_mod_cast l
  linarith

theorem main : H1 → H2 → H3 → OMA.R_oeis_a400473_R1.H2 := by
  intro estimate coarse moments
  obtain ⟨C,hC,hc⟩ := coarse
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let t := ε/2
  have ht : 0 < t := half_pos hε
  obtain ⟨w,h₁,h₂⟩ := moments t ht
  let X (n : ℕ) := w (Nat.log 2 n) *
      (((Icc 1 (primeAt n)).filter (fun d => Qualifies (OMA.S_oeis_a400473.primorial n) d ∧
        (d : ℝ) ≤ t * primeAt n)).card : ℝ)
  let P (N : ℕ) := ∑ n ∈ Icc 1 N, (primeAt n : ℝ)
  let A (N : ℕ) := ∑ n ∈ Icc 1 N, (primeAt n : ℝ) * X n
  let B (N : ℕ) := ∑ n ∈ Icc 1 N, (primeAt n : ℝ) * (X n)^2
  have limit : Tendsto (fun N => t + C * (1 - 2 * (A N / P N) + B N / P N))
      atTop (𝓝 (t + C * (1 - 2 * 1 + 1))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul
      ((tendsto_const_nhds.sub (tendsto_const_nhds.mul h₁)).add h₂))
  have lt : t + C * (1 - 2 * 1 + 1) < ε := by unfold t; linarith
  filter_upwards [eventually_ge_atTop 1, limit.eventually (gt_mem_nhds lt)] with N hN he
  have hp : 0 < P N := by
    apply sum_pos
    · intro n _
      have hn : (primeAt n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _
      exact_mod_cast hn.pos
    · exact ⟨1,mem_Icc.mpr ⟨le_rfl,hN⟩⟩
  have major : (∑ n ∈ Icc 1 N, (a n : ℝ)) ≤
      t * P N + C * (P N - 2 * A N + B N) := by
    apply estimate (Icc 1 N) t C X ht.le hC
    · intro n hn
      obtain ⟨d,hd,hl⟩ := hc n (mem_Icc.mp hn).1
      have l : a n ≤ d := Nat.sInf_le (s := {d | Qualifies (OMA.S_oeis_a400473.primorial n) d}) hd
      exact (show (a n : ℝ) ≤ d by exact_mod_cast l).trans hl
    · intro n _ hn
      let S := (Icc 1 (primeAt n)).filter (fun d => Qualifies (OMA.S_oeis_a400473.primorial n) d ∧
          (d : ℝ) ≤ t * primeAt n)
      have sp : 0 < S.card := by
        by_contra! hz
        apply hn
        change w (Nat.log 2 n) * (S.card : ℝ) = 0
        rw [Nat.eq_zero_of_le_zero hz]
        simp
      obtain ⟨d,hd⟩ := card_pos.mp sp
      exact ⟨d,(mem_filter.mp hd).2⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  apply lt_of_le_of_lt _ he
  change _ / P N ≤ t + C * (1 - 2 * (A N / P N) + B N / P N)
  apply (div_le_iff₀ hp).mpr
  exact major.trans (le_of_eq (by field_simp <;> ring))

end OMA.R_oeis_a400473_R1_H2_R1
