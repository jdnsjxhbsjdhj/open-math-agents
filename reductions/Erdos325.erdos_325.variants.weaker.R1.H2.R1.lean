import OMAReductions.R_Erdos325_erdos_325_variants_weaker_R1

namespace OMA.R_Erdos325_erdos_325_variants_weaker_R1_H2_R1

open Finset

/-- The projective counting problem, counting only primitive representatives. -/
def H1 : Prop :=
  let Point := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
  let scale (d : ℕ) (p : Point) : Point :=
    ((d*p.1.1, d*p.1.2.1, d*p.1.2.2), (d*p.2.1, d*p.2.2.1, d*p.2.2.2))
  let solutions (k B : ℕ) : Finset Point :=
      (((Finset.Icc 1 B ×ˢ Finset.Icc 1 B ×ˢ Finset.Icc 1 B) ×ˢ
          (Finset.Icc 1 B ×ˢ Finset.Icc 1 B ×ˢ Finset.Icc 1 B)).filter
        fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
          p.1.1 ^ k + p.1.2.1 ^ k + p.1.2.2 ^ k = p.2.1 ^ k + p.2.2.1 ^ k + p.2.2.2 ^ k ∧
            ¬ [p.2.1, p.2.2.1, p.2.2.2].Perm [p.1.1, p.1.2.1, p.1.2.2])
  /- Remove all integer dilates of solutions of smaller height. -/
  let primitive (k B : ℕ) : Finset Point :=
    (solutions k B).filter fun p =>
      ¬ ∃ d ∈ Icc 2 B, ∃ q ∈ solutions k (B / d), scale d q = p
  ∀ k : ℕ, 26 ≤ k → ∃ s : ℝ, 1 < s ∧ s < 3 ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ B : ℕ, ((primitive k B).card : ℝ) ≤ C * (B : ℝ) ^ s

/-- Uniform boundedness of partial sums of the convergent p-series. -/
def H2 : Prop :=
  ∀ s : ℝ, 1 < s → ∃ M : ℝ, ∀ B : ℕ, ∑ d ∈ Icc 1 B, ((d : ℝ) ^ s)⁻¹ ≤ M

lemma cover {α : Type} (S : ℕ → Finset α) (f : ℕ → α → α)
    (one : ∀ x : α, f 1 x = x)
    (mul : ∀ (d e : ℕ) (x : α), f (d * e) x = f d (f e x))
    (pos : ∀ (n : ℕ) (x : α), x ∈ S n → 1 ≤ n)
    (B : ℕ) (p : α) (hp : p ∈ S B) :
    ∃ d ∈ Icc 1 B, ∃ q ∈ S (B / d),
      (¬ ∃ e ∈ Icc 2 (B / d), ∃ r ∈ S (B / d / e), f e r = q) ∧ f d q = p := by
  induction B using Nat.strong_induction_on generalizing p with
  | h B ih =>
    by_cases h : ∃ d ∈ Icc 2 B, ∃ q ∈ S (B / d), f d q = p
    · obtain ⟨d, hd, q, hq, rfl⟩ := h
      obtain ⟨hd1, hd2⟩ := mem_Icc.mp hd
      obtain ⟨e, he, r, hr, hn, rfl⟩ :=
        ih (B / d) (Nat.div_lt_self (by omega) (by omega)) q hq
      obtain ⟨he1, he2⟩ := mem_Icc.mp he
      refine ⟨d * e, mem_Icc.mpr ⟨by exact Nat.mul_pos (by omega) he1, ?_⟩,
        r, ?_⟩
      · rw [mul_comm]
        exact (Nat.le_div_iff_mul_le (by omega)).mp he2
      · rw [← Nat.div_div_eq_div_mul]
        exact ⟨hr, hn, mul d e r⟩
    · refine ⟨1, mem_Icc.mpr ⟨le_rfl, pos B p hp⟩, p, ?_⟩
      rw [Nat.div_one]
      exact ⟨hp, h, one p⟩

theorem main : H1 → H2 → OMA.R_Erdos325_erdos_325_variants_weaker_R1.H2 := by
  intro h1 h2 k hk
  classical
  let Point := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
  let scale (d : ℕ) (p : Point) : Point :=
    ((d*p.1.1, d*p.1.2.1, d*p.1.2.2), (d*p.2.1, d*p.2.2.1, d*p.2.2.2))
  let solutions (k B : ℕ) : Finset Point :=
      (((Finset.Icc 1 B ×ˢ Finset.Icc 1 B ×ˢ Finset.Icc 1 B) ×ˢ
          (Finset.Icc 1 B ×ˢ Finset.Icc 1 B ×ˢ Finset.Icc 1 B)).filter
        fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
          p.1.1 ^ k + p.1.2.1 ^ k + p.1.2.2 ^ k = p.2.1 ^ k + p.2.2.1 ^ k + p.2.2.2 ^ k ∧
            ¬ [p.2.1, p.2.2.1, p.2.2.2].Perm [p.1.1, p.1.2.1, p.1.2.2])
  /- Remove all integer dilates of solutions of smaller height. -/
  let primitive (k B : ℕ) : Finset Point :=
    (solutions k B).filter fun p =>
      ¬ ∃ d ∈ Icc 2 B, ∃ q ∈ solutions k (B / d), scale d q = p
  obtain ⟨s, hs, hs3, C, hc, bound⟩ := h1 k hk
  obtain ⟨M, hm⟩ := h2 s hs
  refine ⟨3 - s, sub_pos.mpr hs3, C * M, fun B => ?_⟩
  rw [sub_sub_cancel]
  let F := fun d => (primitive k (B / d)).image (scale d)
  have sub : solutions k B ⊆ (Icc 1 B).biUnion F := by
    intro p hp
    have pos : ∀ (n : ℕ) (x : Point), x ∈ solutions k n → 1 ≤ n := by
      intro n x hx
      have ha := mem_Icc.mp (mem_product.mp (mem_product.mp (mem_filter.mp hx).1).1).1
      exact ha.1.trans ha.2
    obtain ⟨d, hd, q, hq, hn, eq⟩ := cover (solutions k) scale
      (by simp [scale]) (by simp [scale, mul_assoc]) pos B p hp
    exact mem_biUnion.mpr ⟨d, hd, mem_image.mpr ⟨q, mem_filter.mpr ⟨hq, hn⟩, eq⟩⟩
  calc
    ((solutions k B).card : ℝ) ≤ ∑ d ∈ Icc 1 B, ((F d).card : ℝ) := by
      exact_mod_cast (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ d ∈ Icc 1 B, C * (B : ℝ) ^ s * ((d : ℝ) ^ s)⁻¹ := by
      refine sum_le_sum fun d hd => ?_
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
      have div : ((B / d : ℕ) : ℝ) ≤ (B : ℝ) / d := by
        apply (le_div_iff₀ hd0).mpr
        exact_mod_cast Nat.div_mul_le_self B d
      calc
        ((F d).card : ℝ) ≤ ((primitive k (B / d)).card : ℝ) := by
          exact_mod_cast card_image_le
        _ ≤ _ := (bound _).trans (by
          rw [mul_assoc, ← div_eq_mul_inv, ← Real.div_rpow (by positivity) hd0.le]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) div (by linarith)) hc)
    _ ≤ C * M * (B : ℝ) ^ s := by
      rw [← mul_sum, mul_right_comm C M]
      exact mul_le_mul_of_nonneg_left (hm B) (by positivity)

end OMA.R_Erdos325_erdos_325_variants_weaker_R1_H2_R1
