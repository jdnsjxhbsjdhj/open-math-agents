import OMAReductions.R_arxiv_2608_27058_R1_H3_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2608_27058_R1_H3_R1_H1_R2_H2

open Finset

private def alternatingMoment (q : ℕ) (b : ZMod q) (n : ℕ) : ZMod q :=
  ∑ j ∈ range q, (-1) ^ j * (2 * (j : ZMod q) + b) ^ n

private def moment (q n : ℕ) : ZMod q :=
  if Even n then alternatingMoment q 1 n else -alternatingMoment q 0 n

private def convolution {q : ℕ} (f : ℕ → ZMod q) (n : ℕ) : ZMod q :=
  ∑ k ∈ range (n + 1), (1 + (-1) ^ k) * (n.choose k : ZMod q) * f (n - k)

private def initial (q n : ℕ) : ZMod q :=
  if Even n then 2 * (0 : ZMod q) ^ n else 2

private theorem alternating_telescope {R : Type*} [CommRing R] (g : ℕ → R) (m : ℕ) :
    (∑ j ∈ range m, (-1) ^ j * (g j + g (j + 1))) = g 0 - (-1) ^ m * g m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

private theorem binomial_kernel {R : Type*} [CommRing R] (b : R) (n : ℕ) :
    (∑ k ∈ range (n + 1), (1 + (-1) ^ k) * (n.choose k : R) * b ^ (n - k)) =
      (1 + b) ^ n + (-1 + b) ^ n := by
  rw [add_pow (1 : R) b, add_pow (-1 : R) b, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  simp only [one_pow]
  ring

private theorem alternating_binomial {q : ℕ} (hq : Odd q) (b : ZMod q) (n : ℕ) :
    convolution (alternatingMoment q b) n = (b - 1) ^ n + (b - 1) ^ n := by
  unfold convolution alternatingMoment
  simp only [mul_sum]
  rw [sum_comm]
  trans ∑ j ∈ range q, (-1 : ZMod q) ^ j *
      ((1 + (2 * (j : ZMod q) + b)) ^ n + (-1 + (2 * (j : ZMod q) + b)) ^ n)
  · apply sum_congr rfl
    intro j _
    rw [← binomial_kernel, mul_sum]
    apply sum_congr rfl
    intro k _
    ring
  let g (j : ℕ) := (2 * (j : ZMod q) + b - 1) ^ n
  have shift : ∀ j : ℕ, (1 + (2 * (j : ZMod q) + b)) ^ n = g (j + 1) := by
    intro j
    congr 1
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  have here : ∀ j : ℕ, (-1 + (2 * (j : ZMod q) + b)) ^ n = g j := by
    intro j
    congr 1
    ring
  simp only [shift, here, add_comm (g (_ + 1)) (g _), alternating_telescope]
  simp [g, hq.neg_one_pow]

private theorem convolution_eq_of_even {q n : ℕ} {f g : ℕ → ZMod q}
    (h : ∀ k ≤ n, Even k → f (n - k) = g (n - k)) :
    convolution f n = convolution g n := by
  unfold convolution
  apply sum_congr rfl
  intro k hk
  by_cases ek : Even k
  · rw [h k (Nat.lt_succ_iff.mp (mem_range.mp hk)) ek]
  · simp [neg_one_pow_eq_ite, ek]

private theorem convolution_neg {q : ℕ} (f : ℕ → ZMod q) (n : ℕ) :
    convolution (fun t => -f t) n = -convolution f n := by
  simp only [convolution, mul_neg, sum_neg_distrib]

theorem proved_moment_recurrence : ∀ q, Odd q → ∀ n, convolution (moment q) n = initial q n := by
  intro q hq n
  by_cases en : Even n
  · trans convolution (alternatingMoment q 1) n
    · apply convolution_eq_of_even
      intro k hk ek
      simp [moment, (Nat.even_sub hk).2 (by simp [en, ek])]
    · simp [alternating_binomial hq, initial, en, two_mul]
  · trans convolution (fun t => -alternatingMoment q 0 t) n
    · apply convolution_eq_of_even
      intro k hk ek
      have hn : ¬ Even (n-k) := fun h => en (((Nat.even_sub hk).mp h).2 ek)
      simp [moment, hn]
    · simp [convolution_neg, alternating_binomial hq, initial, en, neg_one_pow_eq_ite,
        ← two_mul]

end OMA.P_arxiv_2608_27058_R1_H3_R1_H1_R2_H2

theorem OMA.solution : OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R2.H2 :=
  OMA.P_arxiv_2608_27058_R1_H3_R1_H1_R2_H2.proved_moment_recurrence
