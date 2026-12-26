import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R2_H2_R1

open Real

/-- The diagonal contributes at most one point's worth of weighted density. -/
def H1 : Prop :=
  ∀ p : ℝ, 1 ≤ p → p ≤ 2 → ∀ M : ℕ, 2 ≤ M → log (M : ℝ) ^ p ≤ 4 * M

lemma log_bound : H1 := by
  intro p hp hp' M hM
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hl := log_nonneg hm
  rcases le_total (log (M : ℝ)) 1 with h | h
  · have := rpow_le_rpow_of_exponent_ge' hl h (by norm_num : (0 : ℝ) ≤ 0)
      (show 0 ≤ p by linarith)
    rw [rpow_zero] at this
    linarith
  · apply (rpow_le_rpow_of_exponent_le h hp').trans
    rw [rpow_two]
    have hs := log_le_rpow_div (show (0 : ℝ) ≤ M by positivity)
      (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← sqrt_eq_rpow] at hs
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ M by positivity)]

lemma base_count (B : Finset ℕ) : (((B ×ˢ B).filter fun z ↦ ∀ i ∈ Finset.range 2,
    min z.1 z.2 + i * (max z.1 z.2 - min z.1 z.2) ∈ B)).card = B.card ^ 2 := by
  have he : ((B ×ˢ B).filter fun z ↦ ∀ i ∈ Finset.range 2,
    min z.1 z.2 + i * (max z.1 z.2 - min z.1 z.2) ∈ B) = B ×ˢ B := by
    apply Finset.filter_true_of_mem
    rintro ⟨x,y⟩ hz i hi
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz
    change x ∈ B at hx
    change y ∈ B at hy
    simp only [Finset.mem_range] at hi
    change min x y + i * (max x y - min x y) ∈ B
    rcases le_total x y with h | h
    · interval_cases i <;> simp [min_eq_left h, max_eq_right h, Nat.add_sub_of_le h, hx, hy]
    · interval_cases i <;> simp [min_eq_right h, max_eq_left h, Nat.add_sub_of_le h, hx, hy]
  rw [he, Finset.card_product, pow_two]

/-- One-step supersaturation. At length j we ask for b^(1+1/(j-1))
ordered pairs, where b is the size of B. The next step may lose a power
of b. Each step has its own threshold, with a common logarithmic exponent. -/
def H2 : Prop :=
  let pairs (B : Finset ℕ) (j : ℕ) :=
    (B ×ˢ B).filter fun z ↦ ∀ i ∈ Finset.range j,
      min z.1 z.2 + i * (max z.1 z.2 - min z.1 z.2) ∈ B
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ j : ℕ, 2 ≤ j → ∃ C : ℝ,
    ∀ (M : ℕ), 2 ≤ M → ∀ B : Finset ℕ, B ⊆ Finset.range M →
      (∀ u d L : ℕ, 0 < d → M ≤ L ^ 2 → u + (L - 1) * d < M →
        M * ((Finset.range L).filter (fun i ↦ u + i * d ∈ B)).card ≤ 4 * L * B.card) →
      C < (B.card : ℝ) * log (M : ℝ) ^ (1 + δ) / M →
      B.card ^ j ≤ (pairs B j).card ^ (j - 1) →
      B.card ^ (j + 1) ≤ (pairs B (j + 1)).card ^ j

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R2.H2 := by
  let pairs (B : Finset ℕ) (j : ℕ) :=
    (B ×ˢ B).filter fun z ↦ ∀ i ∈ Finset.range j,
      min z.1 z.2 + i * (max z.1 z.2 - min z.1 z.2) ∈ B
  rintro bound ⟨δ, hd, hd', step⟩
  refine ⟨δ, hd, hd', ?_⟩
  intro k hk _
  choose C hC using fun j : ℕ => step (j + 2) (by omega)
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image (Finset.range k) C
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  refine ⟨max 4 (C m), ?_⟩
  intro M hM B hB reg dense
  have hb : 1 < B.card := by
    by_contra! h
    have hl := bound (1 + δ) (by linarith) (by linarith) M hM
    have hpos : (0 : ℝ) < M := by positivity
    have h' := (lt_div_iff₀ hpos).mp ((le_max_left _ _).trans_lt dense)
    have hc : (B.card : ℝ) ≤ 1 := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) B.card)]
  have many (j : ℕ) (hj : j ≤ k) :
      B.card ^ (j + 2) ≤ (pairs B (j + 2)).card ^ (j + 1) := by
    induction j with
    | zero => change B.card ^ 2 ≤ (pairs B 2).card ^ 1; rw [pow_one]; exact (base_count B).symm.le
    | succ j ih =>
      have hc := hm j (Finset.mem_range.mpr (show j < k by omega))
      exact hC j M hM B hB reg (hc.trans_lt ((le_max_right _ _).trans_lt dense))
        (ih (by omega))
  have h := many (k - 2) (by omega)
  rw [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] at h
  by_contra no
  have sub : pairs B k ⊆ B.image (fun x ↦ (x,x)) := by
    rintro ⟨x,y⟩ hz
    obtain ⟨hxy, ht⟩ := Finset.mem_filter.mp hz
    have he : x = y := by
      by_contra ne
      apply no
      refine ⟨min x y, max x y - min x y, by omega, ?_⟩
      intro i hi
      exact ht i (Finset.mem_range.mpr hi)
    exact Finset.mem_image.mpr ⟨x, (Finset.mem_product.mp hxy).1, by simp [he]⟩
  have hc := (Finset.card_le_card sub).trans Finset.card_image_le
  exact (pow_lt_pow_right₀ hb (show k - 1 < k by omega)).not_ge
    (h.trans (Nat.pow_le_pow_left hc _))

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R2_H2_R1
