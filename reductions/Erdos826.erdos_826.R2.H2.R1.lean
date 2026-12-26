import OMAReductions.R_Erdos826_erdos_826_R2

namespace OMA.R_Erdos826_erdos_826_R2_H2_R1

open scoped ArithmeticFunction.sigma

/-- The elementary hyperbola bound, obtained by pairing d with m / d. -/
def H1 : Prop :=
  ∀ m : ℕ, σ 0 m ≤ 2 * (m.divisors.filter (fun d : ℕ => d * d ≤ m)).card

/-- A short interval second moment for truncated divisor counts. Expanding
the square counts pairs of small divisors, hence simultaneous congruences
on n modulo their lcm. Only shifts with k² < n enter the sum. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ N : ℕ, ∃ n : ℕ, N < n ∧
    (∑ k ∈ (Finset.Icc 1 n).filter (fun k : ℕ => k * k < n),
      (((n + k).divisors.filter (fun d : ℕ => d * d ≤ n + k)).card / (k : ℚ)) ^ 2)
      ≤ (B : ℚ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos826_erdos_826_R2.H2 := by
  intro pair moment
  obtain ⟨B, hb⟩ := moment
  refine ⟨2 * (B + 1), by omega, Set.infinite_of_forall_exists_gt ?_⟩
  intro N
  obtain ⟨n, hn, hsum⟩ := hb N
  refine ⟨n, ?_, hn⟩
  intro k hk
  let S := (n + k).divisors.filter (fun d : ℕ => d * d ≤ n + k)
  rw [mul_assoc]
  apply (pair (n + k)).trans
  apply Nat.mul_le_mul_left
  change S.card ≤ (B + 1) * k
  by_cases h : k * k < n
  · have hkn : k ≤ n := by nlinarith
    have hm : k ∈ (Finset.Icc 1 n).filter (fun j : ℕ => j * j < n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, hkn⟩, h⟩
    have hs : (S.card / (k : ℚ)) ^ 2 ≤ (B : ℚ) ^ 2 :=
      le_trans (Finset.single_le_sum (f := fun j : ℕ =>
        (((n + j).divisors.filter (fun d : ℕ => d * d ≤ n + j)).card / (j : ℚ)) ^ 2)
        (fun j _ => sq_nonneg _) hm) hsum
    have hr : S.card / (k : ℚ) ≤ (B : ℚ) := by
      nlinarith [Nat.cast_nonneg (α := ℚ) B]
    have he := (div_le_iff₀ (show (0 : ℚ) < k by positivity)).mp hr
    have hc : S.card ≤ B * k := by exact_mod_cast he
    exact hc.trans (Nat.mul_le_mul_right k (by omega))
  · have sub : S ⊆ Finset.Icc 1 k := by
      intro d hd
      obtain ⟨hdv, hd2⟩ := Finset.mem_filter.mp hd
      refine Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdv, ?_⟩
      by_contra! hdk
      nlinarith
    have hc : S.card ≤ k := by simpa using Finset.card_le_card sub
    exact hc.trans (by nlinarith)

end OMA.R_Erdos826_erdos_826_R2_H2_R1
