import OMAReductions.R_Erdos912_erdos_912_variants_tao_R2

namespace OMA.R_Erdos912_erdos_912_variants_tao_R2_H1_R1

open Filter Finset
noncomputable section

/-- A Chebyshev upper bound suffices for primes up to sqrt n. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    (((range (n + 1)).filter fun p => p.Prime ∧ p ^ 2 ≤ n)).card ≤ δ * (((n : ℝ) / Real.log n) ^ (1 / 2 : ℝ))

/-- One-sided averaged empty interval estimate. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    (∑ k ∈ Icc 1 n, Real.exp (-(2 * (n : ℝ)) / (Real.log n * (k : ℝ)^2))) -
      δ * (((n : ℝ) / Real.log n) ^ (1 / 2 : ℝ)) ≤
      (((Icc 1 n) \ ((Icc 1 n).filter fun k => k ∈ ((range (n + 1)).filter Nat.Prime).image (fun p => n / p))).card : ℝ)

/-- Pure quadrature bound from integrating 1 - exp(-2/x²) on the positive ray. -/
def H3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    (n : ℝ) - (∑ k ∈ Icc 1 n, Real.exp (-(2 * (n : ℝ)) / (Real.log n * (k : ℝ)^2))) ≤
      (Real.sqrt (2 * Real.pi) + δ) * (((n : ℝ) / Real.log n) ^ (1 / 2 : ℝ))

lemma cover (n : ℕ) (hn : 0 < n) :
    Erdos912.h n ≤ (((range (n + 1)).filter fun p => p.Prime ∧ p ^ 2 ≤ n)).card +
      (((Icc 1 n).filter fun k => k ∈ ((range (n + 1)).filter Nat.Prime).image (fun p => n / p))).card := by
  let f := (Nat.factorial n).factorization
  let occupied := ((Icc 1 n).filter fun k => k ∈ ((range (n + 1)).filter Nat.Prime).image (fun p => n / p))
  let small := ((range (n + 1)).filter fun p => p.Prime ∧ p ^ 2 ≤ n)
  have hs : f.frange ⊆ small.image f ∪ occupied := by
    intro k hk
    obtain ⟨hne, p, rfl⟩ := Finsupp.mem_frange.mp hk
    have hp : p.Prime := by
      by_contra h
      exact hne (Nat.factorization_eq_zero_of_not_prime _ h)
    have hpn : p ≤ n := by
      by_contra! h
      exact hne (Nat.factorization_factorial_eq_zero_of_lt h)
    have hr := mem_range.mpr (Nat.lt_succ_of_le hpn)
    apply mem_union.mpr
    by_cases h : p ^ 2 ≤ n
    · exact Or.inl (mem_image.mpr ⟨p, mem_filter.mpr ⟨hr, hp, h⟩, rfl⟩)
    have he : f p = n / p := by
      change (Nat.factorial n).factorization p = _
      rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow hn.ne' (lt_of_not_ge h))]
      rw [show Ico 1 2 = ({1} : Finset ℕ) by decide]
      simp
    exact Or.inr (mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.one_le_iff_ne_zero.mpr hne, he.trans_le (Nat.div_le_self _ _)⟩,
      mem_image.mpr ⟨p, mem_filter.mpr ⟨hr, hp⟩, he.symm⟩⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right card_image_le _))

theorem main : H1 → H2 → H3 → OMA.R_Erdos912_erdos_912_variants_tao_R2.H1 := by
  intro h₁ h₂ h₃ ε hε
  have hd : 0 < ε / 3 := by positivity
  filter_upwards [h₁ _ hd, h₂ _ hd, h₃ _ hd, eventually_gt_atTop 0] with n a b c hn
  let occupied := ((Icc 1 n).filter fun k => k ∈ ((range (n + 1)).filter Nat.Prime).image (fun p => n / p))
  let small := ((range (n + 1)).filter fun p => p.Prime ∧ p ^ 2 ≤ n)
  have hs : occupied ⊆ Icc 1 n := filter_subset _ _
  have hc := card_sdiff_add_card_eq_card hs
  rw [Nat.card_Icc] at hc
  have he : (((Icc 1 n) \ occupied).card : ℝ) + (occupied).card = n := by
    exact_mod_cast (show ((Icc 1 n) \ occupied).card + (occupied).card = n by omega)
  have hu : (Erdos912.h n : ℝ) ≤ (small).card + (occupied).card := by
    exact_mod_cast cover n hn

  linarith only [a, b, c, he, hu]

end
end OMA.R_Erdos912_erdos_912_variants_tao_R2_H1_R1
