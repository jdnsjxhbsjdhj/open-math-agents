import OMAStatements.S_mo_132353
import Mathlib

open OMA.S_mo_132353

theorem OMA.solution : type_of% @OMA.S_mo_132353.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Twisted convolution is associative and unital
    intro G _ _ ω ⟨hcc, hnorm⟩
    refine ⟨?_, ?_⟩
    · intro f₁ f₂ f₃
      ext g
      simp only [twistConv, Finset.sum_mul, Finset.mul_sum]
      refine (Finset.sum_comm).trans ?_
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Fintype.sum_equiv (Equiv.mulLeft a⁻¹) _ _ fun b => ?_
      simp only [Equiv.coe_mulLeft]
      have hbg : b⁻¹ * g = (a⁻¹ * b)⁻¹ * (a⁻¹ * g) := by group
      have hcoc := congrArg (fun u : ℂˣ => (u : ℂ)) (hcc a (a⁻¹ * b) (b⁻¹ * g))
      simp only [Units.val_mul] at hcoc
      have hab : a * (a⁻¹ * b) = b := by group
      have hbc : (a⁻¹ * b) * (b⁻¹ * g) = a⁻¹ * g := by group
      rw [hab, hbc] at hcoc
      rw [← hbg]
      calc f₁ a * f₂ (a⁻¹ * b) * (ω a (a⁻¹ * b) : ℂ) * f₃ (b⁻¹ * g) * (ω b (b⁻¹ * g) : ℂ)
          = f₁ a * f₂ (a⁻¹ * b) * f₃ (b⁻¹ * g) * ((ω a (a⁻¹ * b) : ℂ) * (ω b (b⁻¹ * g) : ℂ)) := by ring
        _ = f₁ a * f₂ (a⁻¹ * b) * f₃ (b⁻¹ * g) * ((ω (a⁻¹ * b) (b⁻¹ * g) : ℂ) * (ω a (a⁻¹ * g) : ℂ)) := by rw [hcoc]
        _ = f₁ a * (f₂ (a⁻¹ * b) * f₃ (b⁻¹ * g) * (ω (a⁻¹ * b) (b⁻¹ * g) : ℂ)) * (ω a (a⁻¹ * g) : ℂ) := by ring
    · intro f
      classical
      constructor
      · ext g
        unfold twistConv deltaOne
        rw [Finset.sum_eq_single 1]
        · simp [(hnorm g).1]
        · intro h _ hh; simp [hh]
        · intro h1; exact absurd (Finset.mem_univ 1) h1
      · ext g
        unfold twistConv deltaOne
        rw [Finset.sum_eq_single g]
        · simp [(hnorm g).2]
        · intro h _ hh
          have hne : h⁻¹ * g ≠ 1 := by
            intro h1
            exact hh (eq_of_inv_mul_eq_one h1)
          simp [hne]
        · intro hg; exact absurd (Finset.mem_univ g) hg
  · -- (2) Coboundary equivalence
    intro G _ _ ω c ⟨hcc, hnorm⟩ hc1
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro g h k
      have h1 := congrArg (fun u : ℂˣ => (u : ℂ)) (hcc g h k)
      simp only [Units.val_mul] at h1
      apply Units.ext
      unfold cobound
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, mul_assoc] at h1 ⊢
      have hn1 : (c (g * h) : ℂ) ≠ 0 := (c (g * h)).ne_zero
      have hn2 : (c (h * k) : ℂ) ≠ 0 := (c (h * k)).ne_zero
      have hn3 : (c (g * h * k) : ℂ) ≠ 0 := (c (g * h * k)).ne_zero
      field_simp [hn1, hn2, hn3]
      rw [h1]
    · intro g
      unfold cobound
      simp [(hnorm g).1, (hnorm g).2, hc1]
    · refine ⟨?_, ?_⟩
      · intro f₁ f₂ h
        ext g
        have hg := congrFun h g
        exact mul_left_cancel₀ (c g).ne_zero hg
      · intro f
        refine ⟨fun g => ((c g)⁻¹ : ℂ) * f g, ?_⟩
        ext g
        change (c g : ℂ) * (((c g)⁻¹ : ℂ) * f g) = f g
        rw [← mul_assoc]
        have : (c g : ℂ) * ((c g)⁻¹ : ℂ) = 1 := mul_inv_cancel₀ (c g).ne_zero
        rw [this, one_mul]
    · dsimp only
      classical
      ext g
      unfold deltaOne
      by_cases hg : g = 1
      · subst hg; simp [hc1]
      · simp [hg]
    · dsimp only
      intro f₁ f₂
      ext g
      unfold twistConv cobound
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      have hmul : h * (h⁻¹ * g) = g := by group
      have hc : (c g : ℂ) * ((c g)⁻¹ : ℂ) = 1 := by
        rw [mul_inv_cancel₀ (c g).ne_zero]
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, hmul]
      calc (c g : ℂ) * (f₁ h * f₂ (h⁻¹ * g) * ((ω h (h⁻¹ * g) : ℂ) *
            ((c h : ℂ) * (c (h⁻¹ * g) : ℂ) * ((c g)⁻¹ : ℂ))))
          = ((c g : ℂ) * ((c g)⁻¹ : ℂ)) * (((c h : ℂ) * f₁ h) * ((c (h⁻¹ * g) : ℂ) * f₂ (h⁻¹ * g)) *
            (ω h (h⁻¹ * g) : ℂ)) := by ring
        _ = (c h : ℂ) * f₁ h * ((c (h⁻¹ * g) : ℂ) * f₂ (h⁻¹ * g)) * (ω h (h⁻¹ * g) : ℂ) := by rw [hc, one_mul]
  · -- (3) Pullback of twists along a group homomorphism
    intro H G _ _ φ ω ⟨hcc, hnorm⟩
    refine ⟨?_, ?_⟩
    · intro h₁ h₂ h₃
      simp only [map_mul]
      exact hcc (φ h₁) (φ h₂) (φ h₃)
    · intro h
      simp only [map_one]
      exact hnorm (φ h)
  · -- (4) Gysin pushforward degree additivity
    intro dX dY dZ
    omega
