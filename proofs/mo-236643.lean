import OMAStatements.S_mo_236643

open OMA.S_mo_236643

theorem OMA.solution : type_of% @OMA.S_mo_236643.main := by
  intro G _ _
  have hn : (Fintype.card G : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := G)).ne'
  have shift : ∀ (F : G → ℚ) (g : G), ∑ k, F (g * k) = ∑ k, F k := fun F g =>
    Equiv.sum_comp (Equiv.mulLeft g) F
  have homzero : ∀ d : G → ℚ, (∀ g h, d (g * h) = d g + d h) → ∀ g, d g = 0 := by
    intro d hd g
    have h1 := shift d g
    rw [Finset.sum_congr rfl (fun k _ => hd g k), Finset.sum_add_distrib] at h1
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have h2 : (Fintype.card G : ℚ) * d g = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left hn
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    let F : G → ℚ := fun g => ∑ k, (c g k : ℚ)
    have ex : Transgresses G c (fun g => F g / Fintype.card G) := by
      intro g h
      have key : ∑ k, ((c h k : ℚ) - c (g * h) k + c g (h * k) - c g h) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        exact_mod_cast hc g h k
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        shift (fun k => (c g k : ℚ)) h] at key
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
      simp only [F]
      field_simp
      linear_combination -key
    refine ⟨_, ex, ?_⟩
    intro f hf
    funext g
    have := homzero (fun g => f g - F g / Fintype.card G) (fun a b => by
      have h1 := hf a b
      have h2 := ex a b
      simp only at h2 ⊢
      linear_combination h1 - h2) g
    linarith
  · intro c f hf
    constructor
    · intro g h k
      have : (c h k : ℚ) - c (g * h) k + c g (h * k) - c g h = 0 := by
        rw [hf, hf, hf, hf, mul_assoc]
        ring
      exact_mod_cast this
    · constructor
      · rintro ⟨b, hb⟩ g
        have := homzero (fun g => f g - b g) (fun x y => by
          have h1 := hf x y
          rw [hb] at h1
          push_cast at h1
          linear_combination h1) g
        exact ⟨b g, by linarith⟩
      · intro h
        choose b hb using h
        refine ⟨b, fun x y => ?_⟩
        have h1 := hf x y
        rw [hb, hb, hb] at h1
        exact_mod_cast h1
  · intro f hf
    choose c hc using hf
    exact ⟨c, fun g h => (hc g h).symm⟩
