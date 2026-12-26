import OMAStatements.S_mo_158034
import Mathlib

open OMA.S_mo_158034

theorem OMA.solution : type_of% @OMA.S_mo_158034.main := by
  have hinv : ∀ x : Fin 5 → ℂ, sigmaVec (sigmaVec x) = x := by
    intro x
    funext i
    fin_cases i <;> simp [sigmaVec]
  refine ⟨?_, ?_, ?_⟩
  · intro x y c
    refine ⟨hinv x, ?_, ?_, ?_, ?_⟩
    · funext i; fin_cases i <;> simp [sigmaVec]
    · funext i; fin_cases i <;> simp [sigmaVec]
    · simp only [Fin.sum_univ_five, sigmaVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, star_add, star_pow]
      ring
    · intro hx hcx
      have h2 : x = (star c * c) • x := by
        calc x = sigmaVec (sigmaVec x) := (hinv x).symm
          _ = sigmaVec (c • x) := by rw [hcx]
          _ = star c • sigmaVec x := by funext i; fin_cases i <;> simp [sigmaVec]
          _ = star c • (c • x) := by rw [hcx]
          _ = (star c * c) • x := smul_smul _ _ _
      obtain ⟨i, hi⟩ : ∃ i : Fin 5, x i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx (funext hall)
      have hi2 := congrFun h2 i
      have hmul : (star c * c) * x i = 1 * x i := by
        simpa [Pi.smul_apply, smul_eq_mul] using hi2.symm
      exact mul_right_cancel₀ hi hmul
  · intro x
    constructor
    · intro hx
      have h0 : star (x 1) = x 0 := congrFun hx 0
      have h2 : star (x 3) = x 2 := congrFun hx 2
      have h4 : star (x 4) = x 4 := congrFun hx 4
      let v : Fin 5 → ℝ := ![(x 0).re, (x 0).im, (x 2).re, (x 2).im, (x 4).re]
      refine ⟨v, ?_, ?_⟩
      · funext i
        fin_cases i
        · change fixedEmbed v 0 = x 0; apply Complex.ext <;> simp [fixedEmbed, v]
        · change fixedEmbed v 1 = x 1
          have hx1 : x 1 = star (x 0) := by rw [← h0, star_star]
          rw [hx1]; apply Complex.ext <;> simp [fixedEmbed, v]
        · change fixedEmbed v 2 = x 2; apply Complex.ext <;> simp [fixedEmbed, v]
        · change fixedEmbed v 3 = x 3
          have hx3 : x 3 = star (x 2) := by rw [← h2, star_star]
          rw [hx3]; apply Complex.ext <;> simp [fixedEmbed, v]
        · change fixedEmbed v 4 = x 4
          have him : (x 4).im = 0 := by
            have := congrArg Complex.im h4
            simp at this
            linarith
          apply Complex.ext <;> simp [fixedEmbed, v, him]
      · intro w hw
        have hw0 : (w 0 : ℂ) + Complex.I * (w 1 : ℂ) = x 0 := congrFun hw 0
        have hw2 : (w 2 : ℂ) + Complex.I * (w 3 : ℂ) = x 2 := congrFun hw 2
        have hw4 : (w 4 : ℂ) = x 4 := congrFun hw 4
        funext i
        fin_cases i
        · have := congrArg Complex.re hw0; simpa [v] using this
        · have := congrArg Complex.im hw0; simpa [v] using this
        · have := congrArg Complex.re hw2; simpa [v] using this
        · have := congrArg Complex.im hw2; simpa [v] using this
        · have := congrArg Complex.re hw4; simpa [v] using this
    · rintro ⟨v, rfl, _⟩
      funext i
      fin_cases i <;> apply Complex.ext <;> simp [sigmaVec, fixedEmbed]
  · intro S X Ω hΩ τ hτ f hfeq
    have hpt : ∀ s : S, f (Ω s) = τ (f s) := fun s => congrFun hfeq s
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      rw [← hpt s, hs]
    · intro α β hα hβ
      funext s
      have hαs : α (Ω s) = Ω (α s) := congrFun hα s
      have hβx : β (τ (f (α s))) = τ (β (f (α s))) := congrFun hβ (f (α s))
      change β (f (α (Ω s))) = τ (β (f (α s)))
      rw [hαs, hpt (α s), hβx]
    · let fbar : Quotient (invSetoid Ω hΩ) → Quotient (invSetoid τ hτ) :=
        Quotient.lift (fun s => Quotient.mk (invSetoid τ hτ) (f s)) fun a b hab => by
          apply Quotient.sound
          rcases hab with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (hpt b)
      refine ⟨fbar, fun _ => rfl, fun g hg => ?_⟩
      funext q
      refine Quotient.inductionOn q fun s => ?_
      exact hg s
