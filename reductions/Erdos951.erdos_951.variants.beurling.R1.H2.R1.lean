import OMAReductions.R_Erdos951_erdos_951_variants_beurling_R1

namespace OMA.R_Erdos951_erdos_951_variants_beurling_R1_H2_R1

/-- A collision at x yields k+1 representations of x^k by mixing the
two exponent vectors in all proportions. Record the resulting unit-bin spike. -/
def H1 : Prop :=
  ∀ a : ℕ → ℝ, 1 < a 0 → StrictMono a → (∀ M : ℕ, ∃ i : ℕ, (M : ℝ) < a i) →
    ¬ Function.Injective (beurlingInteger a) →
    ∃ b : ℕ, 0 < b ∧ ∀ N : ℕ, ∃ k u : ℕ, 0 < k ∧ N ≤ u ∧ u + 1 ≤ 2 ^ (b * k) ∧
      k + 1 ≤ {l : ℕ →₀ ℕ | (u : ℝ) < beurlingInteger a l ∧
        beurlingInteger a l ≤ ((u + 1 : ℕ) : ℝ)}.ncard

/-- In the multiplicatively independent case, seek intervals with a surplus
or deficit of k products within an exponential search range. -/
def H2 : Prop :=
  ∀ a : ℕ → ℝ, 1 < a 0 → StrictMono a → (∀ M : ℕ, ∃ i : ℕ, (M : ℝ) < a i) →
    Function.Injective (beurlingInteger a) →
    (∃ i : ℕ, a i ≠ (Nat.nth Nat.Prime i : ℝ)) →
    ∃ b : ℕ, 0 < b ∧ ∀ N : ℕ, ∃ k u v : ℕ, 0 < k ∧ N ≤ u ∧ u ≤ v ∧ v ≤ 2 ^ (b * k) ∧
      let c := {l : ℕ →₀ ℕ | (u : ℝ) < beurlingInteger a l ∧ beurlingInteger a l ≤ (v : ℝ)}.ncard
      v + k ≤ u + c ∨ u + c + k ≤ v

theorem main : H1 → H2 → OMA.R_Erdos951_erdos_951_variants_beurling_R1.H2 := by
  intro h1 h2 a ha hm hu hd
  have intervals : ∃ b : ℕ, 0 < b ∧ ∀ N : ℕ, ∃ k u v : ℕ, 0 < k ∧ N ≤ u ∧
      u ≤ v ∧ v ≤ 2 ^ (b * k) ∧
      let c := {l : ℕ →₀ ℕ | (u : ℝ) < beurlingInteger a l ∧ beurlingInteger a l ≤ (v : ℝ)}.ncard
      v + k ≤ u + c ∨ u + c + k ≤ v := by
    by_cases hi : Function.Injective (beurlingInteger a)
    · exact h2 a ha hm hu hi hd
    obtain ⟨b, hb, h⟩ := h1 a ha hm hu hi
    refine ⟨b, hb, fun N => ?_⟩
    obtain ⟨k, u, hk, hn, hv, hc⟩ := h N
    exact ⟨k, u, u+1, hk, hn, by omega, hv, Or.inl (by omega)⟩
  obtain ⟨b, hb, h⟩ := intervals
  refine ⟨2*b+1, by omega, fun N => ?_⟩
  obtain ⟨k, u, v, hk, hn, huv, hv, hc⟩ := h (N+1)
  let S := fun n : ℕ => {l : ℕ →₀ ℕ | beurlingInteger a l ≤ (n : ℝ)}
  let D := fun n : ℕ => Int.natAbs (((S n).ncard : ℤ) - (n : ℤ))
  change ∃ n ≥ N, Nat.log 2 n < D n * (2*b+1)
  by_cases hf : (S v).Finite
  · have hs : S u ⊆ S v := fun _ hl => le_trans hl (by exact_mod_cast huv : (u : ℝ) ≤ v)
    have he := Set.ncard_sdiff_add_ncard_of_subset hs hf
    have eq : S v \ S u = {l : ℕ →₀ ℕ | (u : ℝ) < beurlingInteger a l ∧
        beurlingInteger a l ≤ (v : ℝ)} := by
      ext l
      simp [S, and_comm]
    rw [eq] at he
    dsimp only at hc
    have big : k ≤ 2 * D u ∨ k ≤ 2 * D v := by
      unfold D
      omega
    have finish : ∀ n : ℕ, N ≤ n → n ≤ v → k ≤ 2 * D n →
        Nat.log 2 n < D n * (2*b+1) := by
      intro n _ hnv hd'
      have hl := Nat.log_mono_right (b := 2) (hnv.trans hv)
      rw [Nat.log_pow (by decide : 1 < 2)] at hl
      nlinarith [Nat.mul_le_mul_left b hd', show 0 < D n by omega]
    rcases big with hdu | hdv
    · exact ⟨u, by omega, finish u (by omega) huv hdu⟩
    · exact ⟨v, by omega, finish v (by omega) le_rfl hdv⟩
  · refine ⟨v, by omega, ?_⟩
    have hz : (S v).ncard = 0 := Set.Infinite.ncard hf
    simp only [D, hz, Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
    exact lt_of_le_of_lt (Nat.log_le_self 2 v) (by nlinarith)

end OMA.R_Erdos951_erdos_951_variants_beurling_R1_H2_R1
