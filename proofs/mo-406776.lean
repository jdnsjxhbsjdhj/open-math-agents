import OMAStatements.S_mo_406776
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_406776.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · intro G _ s t h1 h2
    have h1' : Abelianization.of s ^ 2 = (Abelianization.of s * Abelianization.of t) ^ 3 := by
      have := congrArg (Abelianization.of : G →* Abelianization G) h1
      simpa [map_pow, map_mul] using this
    have h2' : Abelianization.of s ^ 4 = 1 := by
      have := congrArg (Abelianization.of : G →* Abelianization G) h2
      simpa [map_pow] using this
    have hcube : Abelianization.of s * Abelianization.of t ^ 3 = 1 := by
      rw [mul_pow] at h1'
      have h3 : Abelianization.of s ^ 3 = Abelianization.of s ^ 2 * Abelianization.of s := by
        rw [pow_succ]
      rw [h3, mul_assoc] at h1'
      have h1'' : Abelianization.of s ^ 2 * 1 = Abelianization.of s ^ 2 * (Abelianization.of s * Abelianization.of t ^ 3) := by rw [mul_one]; exact h1'
      exact (mul_left_cancel h1'').symm
    have hs : Abelianization.of s = (Abelianization.of t ^ 3)⁻¹ :=
      eq_inv_of_mul_eq_one_left hcube
    rw [hs, inv_pow, ← pow_mul] at h2'
    exact inv_eq_one.mp h2'
  · intro G G₀ _ _ π hsurj hcomm
    have hconj_mem : ∀ (g : G) (n : π.ker), g * (n : G) * g⁻¹ ∈ π.ker := by
      intro g n
      change π (g * (n : G) * g⁻¹) = 1
      have hn : π (n : G) = 1 := n.2
      simp [map_mul, map_inv, hn]
    let act : G →* MulAut π.ker :=
      { toFun := fun g ↦
          { toFun := fun n ↦ ⟨g * n * g⁻¹, hconj_mem g n⟩
            invFun := fun n ↦ ⟨g⁻¹ * n * g, by simpa using hconj_mem g⁻¹ n⟩
            left_inv := fun n ↦ Subtype.ext (by group)
            right_inv := fun n ↦ Subtype.ext (by group)
            map_mul' := fun a b ↦ Subtype.ext (by push_cast; group) }
        map_one' := by ext n; simp
        map_mul' := fun g h ↦ by ext n; simp [mul_assoc] }
    have hker : π.ker ≤ act.ker := by
      intro g hg
      change act g = 1
      ext n
      change g * (n : G) * g⁻¹ = (n : G)
      have hc := congrArg Subtype.val (hcomm ⟨g, hg⟩ n)
      dsimp at hc
      rw [hc]; group
    let iso : (G ⧸ π.ker) ≃* G₀ := QuotientGroup.quotientKerEquivOfSurjective π hsurj
    let desc : (G ⧸ π.ker) →* MulAut π.ker := QuotientGroup.lift π.ker act hker
    refine ⟨desc.comp iso.symm.toMulHom, fun g n ↦ ?_⟩
    have hq : iso.symm (π g) = QuotientGroup.mk g := by
      apply iso.injective
      rw [iso.apply_symm_apply]
      rfl
    simp [desc, hq, act]
