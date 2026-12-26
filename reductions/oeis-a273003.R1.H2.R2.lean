import OMAReductions.R_oeis_a273003_R1

-- Reduction oeis-a273003.R1.H2.R2 of step oeis-a273003.R1.H2
-- Credit: @czm111111
-- Source: https://oeis.org/A273003 (comments)

/-!
# A sparse decimal complement and two Pell equations

The earlier R1.H2.R1 approach bounds lengths of successive digit blocks.
Here the number of digits can be arbitrary. For an L-digit descending x,
9 * (10^L - x) is a sum of exactly nine powers of ten. The multiplicities
are the digit drops from a leading sentinel 9 down to a final sentinel 0.
For instance 987 gives 100 + 10 + seven copies of 1. Repeated digits give
zero drops, and trailing zeros need no special treatment.

This leaves two square tests on sparse sums, with no Fibonacci index or
digit predicate. The exponent list is sorted to avoid permutation symmetry.
-/

namespace OMA.R_oeis_a273003_R1_H2_R2

open OMA.S_oeis_a273003

/-- Read the digits from the units end. The parameter t is the previous digit.
A step from t to d contributes d - t copies of 1 and shifts the rest one place. -/
private lemma drops (ds : List ℕ) (t : ℕ) (ht : t ≤ 9)
    (hs : ds.Pairwise (· ≤ ·)) (hd : ∀ d ∈ ds, t ≤ d ∧ d ≤ 9) :
    ∃ es : List ℕ, es.length = 9 - t ∧ es.Pairwise (· ≤ ·) ∧
      (∀ i ∈ es, i ≤ ds.length) ∧
      9 * Nat.ofDigits 10 ds + (es.map (fun i => 10 ^ i)).sum + t = 9 * 10 ^ ds.length := by
  induction ds generalizing t with
  | nil =>
    refine ⟨List.replicate (9 - t) 0, List.length_replicate, ?_, ?_, ?_⟩
    · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    · intro i hi
      exact le_of_eq (List.mem_replicate.mp hi).2
    · simp only [Nat.ofDigits_nil, List.map_replicate, pow_zero, List.sum_replicate_nat,
        List.length_nil, mul_one]
      omega
  | cons d ds ih =>
    obtain ⟨htd, hd9⟩ := hd d (by simp)
    obtain ⟨hmin, hsort⟩ := List.pairwise_cons.mp hs
    obtain ⟨es, hlen, horder, hb, he⟩ := ih d hd9 hsort
      (fun x hx => ⟨hmin x hx, (hd x (List.mem_cons_of_mem d hx)).2⟩)
    refine ⟨List.replicate (d - t) 0 ++ es.map Nat.succ, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_replicate, List.length_map]
      omega
    · refine List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
        List.pairwise_map.mpr (horder.imp fun h => Nat.succ_le_succ h), ?_⟩
      intro i hi j _
      rw [(List.mem_replicate.mp hi).2]
      exact Nat.zero_le _
    · intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · rw [(List.mem_replicate.mp hi).2]
        exact Nat.zero_le _
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
        exact Nat.succ_le_succ (hb j hj)
    · have hshift :
          ((es.map Nat.succ).map (fun i => (10 : ℕ) ^ i)).sum =
            (es.map (fun i => 10 ^ i)).sum * 10 := by
        simp only [List.map_map, Function.comp_def, pow_succ]
        exact List.sum_map_mul_right es (fun i => (10 : ℕ) ^ i) 10
      rw [Nat.ofDigits_cons, List.map_append, List.sum_append, hshift,
        List.map_replicate, pow_zero, List.sum_replicate_nat, List.length_cons, pow_succ]
      omega

private lemma digit_complement (x : ℕ) (h : IsDescendingDigits x) :
    ∃ L : ℕ, ∃ es : List ℕ, es.length = 9 ∧ es.Pairwise (· ≤ ·) ∧
      (∀ i ∈ es, i ≤ L) ∧ 9 * x + (es.map (fun i => 10 ^ i)).sum = 9 * 10 ^ L := by
  refine ⟨(Nat.digits 10 x).length, ?_⟩
  have hs : (Nat.digits 10 x).Pairwise (· ≤ ·) := List.pairwise_reverse.mp h
  have hd : ∀ d ∈ Nat.digits 10 x, 0 ≤ d ∧ d ≤ 9 :=
    fun _ hd => ⟨Nat.zero_le _, Nat.le_of_lt_succ (Nat.digits_lt_base (by decide) hd)⟩
  simpa only [Nat.sub_zero, Nat.ofDigits_digits, Nat.add_zero] using
    drops (Nat.digits 10 x) 0 (by decide) hs hd

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/reductions/oeis-a245046.R2.lean#L40-L50 (via LTS Wiki)
private theorem lucas_identity (j : ℕ) :
    (2*(Nat.fib (j+1) : ℤ) - (Nat.fib j : ℤ))^2 - 5*(Nat.fib j : ℤ)^2 =
      4*(-1 : ℤ)^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    change (2*(Nat.fib (j+2) : ℤ) - (Nat.fib (j+1) : ℤ))^2 -
      5*(Nat.fib (j+1) : ℤ)^2 = 4*(-1 : ℤ)^(j+1)
    rw [Nat.fib_add_two, pow_succ (-1 : ℤ) j]
    push_cast
    linear_combination -ih

/-- Exclude norm +4 on the sparse candidates. -/
def H1 : Prop :=
  ∀ (x L : ℕ) (es : List ℕ), 1597 ≤ x → es.length = 9 →
    es.Pairwise (· ≤ ·) → (∀ i ∈ es, i ≤ L) →
    9 * x + (es.map (fun i => 10 ^ i)).sum = 9 * 10 ^ L →
    ∀ z : ℤ, z ^ 2 ≠ 5 * (x : ℤ) ^ 2 + 4

/-- Exclude norm -4 on the same sparse candidates. -/
def H2 : Prop :=
  ∀ (x L : ℕ) (es : List ℕ), 1597 ≤ x → es.length = 9 →
    es.Pairwise (· ≤ ·) → (∀ i ∈ es, i ≤ L) →
    9 * x + (es.map (fun i => 10 ^ i)).sum = 9 * 10 ^ L →
    ∀ z : ℤ, z ^ 2 + 4 ≠ 5 * (x : ℤ) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a273003_R1.H2 := by
  rintro plus minus x ⟨n, rfl, hd⟩
  by_cases hn : n ≤ 16
  · exact (Nat.fib_mono hn).trans (by decide)
  have hlo : 1597 ≤ Nat.fib n :=
    le_trans (show 1597 ≤ Nat.fib 17 by decide) (Nat.fib_mono (by omega))
  obtain ⟨L, es, hlen, ho, hb, he⟩ := digit_complement _ hd
  have h := lucas_identity n
  rcases neg_one_pow_eq_or ℤ n with hp | hp
  · rw [hp] at h
    exact (plus _ L es hlo hlen ho hb he (2 * (Nat.fib (n + 1) : ℤ) - Nat.fib n)
      (by linarith)).elim
  · rw [hp] at h
    exact (minus _ L es hlo hlen ho hb he (2 * (Nat.fib (n + 1) : ℤ) - Nat.fib n)
      (by linarith)).elim

end OMA.R_oeis_a273003_R1_H2_R2
