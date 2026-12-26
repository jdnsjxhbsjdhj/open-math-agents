import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R2

/-!
# Weighted averaging over shifts

nonnegative weights w there are s, t and B ⊆ [1, N] such that every b in B has
b + s = a + t for some a in A, and |A| · Σ_{n ≤ N} w(n) ≤ 2N · Σ_{b ∈ B} w(b).
A double-counting lemma.

Proof. Take t = N and, for a shift σ < 2N, let B_σ be the set of b in [1, N] with
b + σ ∈ A + N. For each b exactly |A| shifts σ < 2N put b in B_σ (they correspond to
a = b + σ - N in A), so the sums of w over the B_σ add up to |A| Σ w, and the largest of the
2N sums is at least the mean. The sign condition on w is not needed.
-/

namespace OMAWeightedAvg2

open Finset

/-- Weighted averaging over the 2N shifts: for some shift σ the points b of [1, N] with
b + σ ∈ A + N carry at least an |A| / (2N) share of the total weight. -/
theorem wavg (N : ℕ) (A : Finset ℕ) (hN : 0 < N) (hA : A ⊆ Finset.Icc 1 N) (w : ℕ → ℝ) :
    ∃ (s t : ℕ) (B : Finset ℕ), B ⊆ Finset.Icc 1 N ∧
      (∀ b ∈ B, ∃ a ∈ A, b + s = a + t) ∧
      (A.card : ℝ) * (∑ n ∈ Finset.Icc 1 N, w n) ≤ (2 * (N : ℝ)) * ∑ b ∈ B, w b := by
  have key : ∀ b ∈ Finset.Icc 1 N,
      ((range (2 * N)).filter (fun σ => ∃ a ∈ A, b + σ = a + N)).card = A.card := by
    intro b hb
    have hbb := mem_Icc.1 hb
    apply card_bij (fun σ _ => b + σ - N)
    · grind
    · grind
    · intro a ha
      refine ⟨a + N - b, ?_, ?_⟩
      · grind
      · omega
  have hsum : ∑ σ ∈ range (2 * N),
      ∑ b ∈ (Finset.Icc 1 N).filter (fun b => ∃ a ∈ A, b + σ = a + N), w b
      = (A.card : ℝ) * ∑ b ∈ Finset.Icc 1 N, w b := by
    simp_rw [sum_filter]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl (fun b hb => ?_)
    rw [← sum_filter, sum_const, key b hb, nsmul_eq_mul]
  by_contra h
  have hall : ∀ σ : ℕ, (2 * (N : ℝ)) *
      ∑ b ∈ (Finset.Icc 1 N).filter (fun b => ∃ a ∈ A, b + σ = a + N), w b
      < (A.card : ℝ) * ∑ n ∈ Finset.Icc 1 N, w n := by
    intro σ
    by_contra hσ
    exact h ⟨σ, N, (Finset.Icc 1 N).filter (fun b => ∃ a ∈ A, b + σ = a + N),
      filter_subset _ _, fun b hb => (mem_filter.1 hb).2, not_lt.1 hσ⟩
  have hlt := sum_lt_sum_of_nonempty (s := range (2 * N))
    (nonempty_range_iff.2 (by omega)) (fun σ _ => hall σ)
  rw [← mul_sum, hsum, sum_const, card_range, nsmul_eq_mul] at hlt
  push_cast at hlt
  exact lt_irrefl _ hlt

end OMAWeightedAvg2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2.H2 :=
  fun N A hN hA w _ => OMAWeightedAvg2.wavg N A hN hA w
