import OMAReductions.R_mse_4632595_R1

-- Reduction mse-4632595.R1.H2.R2 of step mse-4632595.R1.H2
-- Credit: @Genbox

/-!
For fixed m, the gaps F(m+n) - F(n) satisfy the same recurrence as F.
H1 specializes the perfect-power theorem of Pethő and Shorey–Stewart
to the Fibonacci recurrence. See Michael A. Bennett, Powers in recurrence
sequences, Theorem 1.1, https://personal.math.ubc.ca/~bennett/paper31.pdf
The two characteristic roots have different absolute values, and positive
integer initial values cannot yield a single geometric progression.

H2 asks for a negative Möbius divisor sum on some arbitrarily late block.
This is a sufficient strengthening. It would yield infinitely many prime
gaps for each shift. No quantitative lower bound on their density is needed.
-/

namespace OMA.R_mse_4632595_R1_H2_R2

open Finset ArithmeticFunction

-- The three representation lemmas below are adapted from the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e8c14e2494518cb36102668c37174461cc525f54/reductions/mse-4632595.R1.lean
-- Credit: @perturbedmuffin

private theorem pattern_sum (k i : ℕ) :
    ((((List.range k).reverse.map (fun j => i + 3 + 2 * j)) ++ [i]).map Nat.fib).sum
      + Nat.fib (i + 1) = Nat.fib (i + 2 * k + 2) := by
  induction k with
  | zero =>
    simpa using (Nat.fib_add_two (n := i)).symm
  | succ k ih =>
    rw [List.range_succ, List.reverse_append]
    simp only [List.reverse_singleton, List.nil_append, List.map_cons, List.cons_append,
      List.sum_cons]
    rw [add_assoc, ih, show i + 2 * (k + 1) + 2 = (i + 2*k+2) + 2 by omega,
      show i + 3 + 2 * k = (i + 2 * k + 2) + 1 by omega]
    exact (add_comm _ _).trans (Nat.fib_add_two (n := i + 2*k+2)).symm

private theorem pattern_rep (k i : ℕ) (hi : 2 ≤ i) :
    List.IsZeckendorfRep ((List.range k).reverse.map (fun j => i + 3 + 2 * j) ++ [i]) := by
  let : IsTrans ℕ (fun a b => b + 2 ≤ a) := ⟨by intro a b c h₁ h₂; omega⟩
  induction k with
  | zero =>
    simpa [List.IsZeckendorfRep]
  | succ k ih =>
    rw [List.range_succ, List.reverse_append]
    simp only [List.reverse_singleton, List.nil_append, List.map_cons, List.cons_append,
      List.IsZeckendorfRep, List.isChain_iff_pairwise, List.pairwise_cons] at *
    refine ⟨?_, ih⟩
    intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · rcases List.mem_append.mp hj with hj | hj
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hj
        exact (by simp at hl; omega)
      · simp at hj
        omega
    · simp at hj
      omega

private theorem zeckendorf_gap (k i : ℕ) (hi : 2 ≤ i) :
    (Nat.fib ((2 * k + 1) + (i + 1)) - Nat.fib (i + 1)).zeckendorf =
      (List.range k).reverse.map (fun j => i + 3 + 2 * j) ++ [i] := by
  have h := pattern_sum k i
  have he : Nat.fib ((2 * k + 1) + (i + 1)) - Nat.fib (i + 1) =
      ((((List.range k).reverse.map (fun j => i + 3 + 2 * j)) ++ [i]).map Nat.fib).sum := by
    rw [show (2 * k + 1) + (i+1) = i + 2*k+2 by omega]
    omega
  rw [he]
  exact Nat.zeckendorf_sum_fib (pattern_rep k i hi)


private lemma gap_rec (m n : ℕ) :
    Nat.fib (m + (n + 2)) - Nat.fib (n + 2) =
      (Nat.fib (m + n) - Nat.fib n) + (Nat.fib (m + (n + 1)) - Nat.fib (n + 1)) := by
  have h := Nat.fib_mono (Nat.le_add_left n m)
  have h' := Nat.fib_mono (Nat.le_add_left (n + 1) m)
  rw [← add_assoc, Nat.fib_add_two, Nat.fib_add_two (n := n), add_assoc m n 1]
  omega

/-- Eventual exclusion of proper powers for positive Fibonacci recurrences. -/
def H1 : Prop :=
  ∀ u : ℕ → ℕ, 0 < u 0 → 0 < u 1 → (∀ n, u (n + 2) = u n + u (n + 1)) →
    ∃ B : ℕ, ∀ n ≥ B, ∀ x e : ℕ, 1 < x → 1 < e → x ^ e ≠ u n

/-- The signed sum is evaluated only on admissible indices of the gap sequence. -/
def H2 : Prop :=
  ∀ k : ℕ, 1500 ≤ k → ¬3 ∣ (2 * k + 1) →
    let m := 2 * k + 1
    ∀ B : ℕ, ∃ X : ℕ,
      (∑ n ∈ (Ico B X).filter (fun n => Nat.Coprime m n ∧ n % 3 ≠ m % 3),
        ∑ d ∈ (Nat.fib (m + n) - Nat.fib n).divisors,
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.log d) < 0

theorem main : H1 → H2 → OMA.R_mse_4632595_R1.H2 := by
  intro powers masses k hk h3
  let m := 2 * k + 1
  let u := fun n => Nat.fib (m + n) - Nat.fib n
  have u₀ : 0 < u 0 := by
    simp only [u, Nat.fib_zero, tsub_zero, add_zero]
    exact Nat.fib_pos.mpr (by unfold m; omega)
  have u₁ : 0 < u 1 := by
    have := (by decide : 1 < Nat.fib 3).trans_le (Nat.fib_mono
      (show 3 ≤ m + 1 by unfold m; omega))
    simp only [u, Nat.fib_one]
    omega
  obtain ⟨B, exclude⟩ := powers u u₀ u₁ (gap_rec m)
  obtain ⟨X, neg⟩ := masses k hk h3 (B + 3)
  let S := (Ico (B + 3) X).filter (fun n => Nat.Coprime m n ∧ n % 3 ≠ m % 3)
  have somePower : ∃ n ∈ S, IsPrimePow (u n) := by
    by_contra! h
    apply neg.not_ge
    apply sum_nonneg
    intro n hn
    rw [sum_moebius_mul_log_eq, vonMangoldt_eq_zero_iff.mpr (h n hn), neg_zero]
  obtain ⟨n, hn, pp⟩ := somePower
  obtain ⟨interval, cop, rem⟩ := mem_filter.mp hn
  have late := (mem_Ico.mp interval).1
  obtain ⟨p, e, prime, pos, pe⟩ := (isPrimePow_nat_iff _).mp pp
  have e1 : e = 1 := by
    by_contra h
    exact exclude n (by omega) p e prime.one_lt (by omega) pe
  rw [e1, pow_one] at pe
  refine ⟨p, n - 1, prime, by omega, ?_, ?_, ?_⟩
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact cop
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact rem
  · have z := zeckendorf_gap k (n - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at z
    rw [pe]
    exact z

end OMA.R_mse_4632595_R1_H2_R2