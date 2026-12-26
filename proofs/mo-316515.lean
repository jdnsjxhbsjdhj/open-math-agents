import OMAStatements.S_mo_316515

open OMA.S_mo_316515

theorem OMA.solution : type_of% @OMA.S_mo_316515.main := by
  intro ι κ _ _ F f hF hf1 hf2
  have hcyc : ∀ a b d, f a b d = f b d a := by
    intro a b d
    rw [hf1 a b d, hf2 b a d, neg_neg]
  have hself : ∀ a b, f a b b = 0 := fun a b => by linarith [hf2 a b b]
  have hFself : ∀ a μ, F a μ μ = 0 := fun a μ => by linarith [hF a μ μ]
  have hself' : ∀ a b, f a b a = 0 := fun a b => by
    rw [hcyc]; exact hself b a
  have trace : ∀ j m, Γ (c F f) j j m = 0 := by
    intro j m
    rcases j with μ | a <;> rcases m with ν | b <;> simp [Γ, c, hFself]
    have h1 : f a b a = 0 := hself' a b
    have h2 : f b a a = 0 := hself b a
    have h3 : f a a b = 0 := by rw [hcyc]; exact hself' a b
    simp [h1, h2, h3]
  have main : scalar (c F f) = -(1/4) * (∑ a, ∑ μ, ∑ ν, F a μ ν ^ 2)
        + (1/4) * (∑ a, ∑ b, ∑ d, f a b d ^ 2) := by
    unfold scalar
    simp only [trace, zero_mul, zero_sub]
    have mixed : ∑ a : κ, ∑ μ : ι, ∑ ν : ι, F a μ ν * F a μ ν
        = ∑ a, ∑ μ, ∑ ν, F a μ ν ^ 2 := by simp only [sq]
    -- evaluate each block of indices
    have E1 : ∀ (μ ν : ι), (∑ m, (-(Γ (c F f) (.inl μ) (.inl ν) m * Γ (c F f) (.inl ν) m (.inl μ))
          - c F f (.inl μ) (.inl ν) m * Γ (c F f) m (.inl ν) (.inl μ)))
        = ∑ a, (-(3/4)) * F a μ ν ^ 2 := by
      intro μ ν
      rw [Fintype.sum_sum_type]
      simp only [Γ, c]
      rw [Finset.sum_eq_zero (fun x _ => by ring), zero_add]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hF a ν μ]; ring
    have E2 : ∀ (μ : ι) (b : κ), (∑ m, (-(Γ (c F f) (.inl μ) (.inr b) m * Γ (c F f) (.inr b) m (.inl μ))
          - c F f (.inl μ) (.inr b) m * Γ (c F f) m (.inr b) (.inl μ)))
        = ∑ ν, (1/4) * F b μ ν ^ 2 := by
      intro μ b
      rw [Fintype.sum_sum_type]
      simp only [Γ, c]
      rw [Finset.sum_eq_zero (s := (Finset.univ : Finset κ)) (fun x _ => by ring), add_zero]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [hF b ν μ]; ring
    have E3 : ∀ (a : κ) (ν : ι), (∑ m, (-(Γ (c F f) (.inr a) (.inl ν) m * Γ (c F f) (.inl ν) m (.inr a))
          - c F f (.inr a) (.inl ν) m * Γ (c F f) m (.inl ν) (.inr a)))
        = ∑ μ, (1/4) * F a ν μ ^ 2 := by
      intro a ν
      rw [Fintype.sum_sum_type]
      simp only [Γ, c]
      rw [Finset.sum_eq_zero (s := (Finset.univ : Finset κ)) (fun x _ => by ring), add_zero]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [hF a μ ν]; ring
    have E4 : ∀ (a b : κ), (∑ m, (-(Γ (c F f) (.inr a) (.inr b) m * Γ (c F f) (.inr b) m (.inr a))
          - c F f (.inr a) (.inr b) m * Γ (c F f) m (.inr b) (.inr a)))
        = ∑ d, (1/4) * f a b d ^ 2 := by
      intro a b
      rw [Fintype.sum_sum_type]
      simp only [Γ, c]
      rw [Finset.sum_eq_zero (s := (Finset.univ : Finset ι)) (fun x _ => by ring), zero_add]
      refine Finset.sum_congr rfl fun d _ => ?_
      have r1 : f b d a = f a b d := (hcyc a b d).symm
      have r2 : f d a b = f a b d := by rw [hcyc d a b]
      have r3 : f b a d = -f a b d := by rw [hf1 a b d, neg_neg]
      have r4 : f a d b = -f a b d := by rw [hf2 a b d, neg_neg]
      have r5 : f d b a = -f a b d := by rw [hf1 d b a, r1]
      rw [r1, r2, r3, r4, r5]; ring
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_sum_type (f := fun j => ∑ m, _)]
    simp only [E1, E2, E3, E4, Finset.sum_add_distrib]
    have s1 : ∑ μ : ι, ∑ ν : ι, ∑ a : κ, F a μ ν ^ 2 = ∑ a, ∑ μ, ∑ ν, F a μ ν ^ 2 := by
      conv_lhs => enter [2, μ]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    have s2 : ∑ μ : ι, ∑ a : κ, ∑ ν : ι, F a μ ν ^ 2 = ∑ a, ∑ μ, ∑ ν, F a μ ν ^ 2 :=
      Finset.sum_comm
    simp only [← Finset.mul_sum]
    rw [s1, s2]; ring
  refine ⟨main, ?_⟩
  rw [main]
  constructor
  · intro h a b d
    have h0 : ∑ a, ∑ b, ∑ d, f a b d ^ 2 = 0 := by linarith
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)).1 h0 a (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)).1 h1 b (Finset.mem_univ _)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h2 d (Finset.mem_univ _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3
  · intro h
    simp [h]
