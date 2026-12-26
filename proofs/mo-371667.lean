import OMAStatements.S_mo_371667
import Mathlib

open OMA.S_mo_371667

theorem OMA.solution : type_of% @OMA.S_mo_371667.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M _ e₁ e₂ h1 h2
    calc e₁ = e₁ * e₂ := (h2 e₁).symm
      _ = e₂ := h1 e₂
  · intro M _ N _ f
    have hunit : IsUnit (f 1) → f 1 = 1 := fun ⟨u, hu⟩ => by
      have hidem : f 1 * f 1 = f 1 := by rw [← map_mul, one_mul]
      have := congrArg (fun x : N => ((u⁻¹ : Nˣ) : N) * x) hidem
      rw [← hu] at this
      simp only [← mul_assoc, Units.inv_mul, one_mul] at this
      rw [← hu, this]
    have hsurj : Function.Surjective f → f 1 = 1 := fun hs => by
      obtain ⟨x, hx⟩ := hs 1
      calc f 1 = f 1 * 1 := (mul_one _).symm
        _ = f 1 * f x := by rw [hx]
        _ = f (1 * x) := (map_mul f 1 x).symm
        _ = f x := by rw [one_mul]
        _ = 1 := hx
    have hlift : ∀ h : f 1 = 1, ∃! g : M →* N, ∀ x, g x = f x := fun h => by
      refine ⟨{ toFun := f, map_one' := h, map_mul' := map_mul f }, fun _ => rfl, ?_⟩
      intro g hg
      ext x
      exact hg x
    exact ⟨hunit, hsurj, hlift⟩
  · intro M _ G _ f
    have h1 : f 1 = 1 := by
      have hidem : f 1 * f 1 = f 1 := by rw [← map_mul, one_mul]
      have := congrArg (fun x : G => (f 1)⁻¹ * x) hidem
      rw [← mul_assoc, inv_mul_cancel, one_mul] at this
      exact this
    refine ⟨{ toFun := f, map_one' := h1, map_mul' := map_mul f }, fun _ => rfl, ?_⟩
    intro g hg
    ext x
    exact hg x
  · refine ⟨{ toFun := fun _ => (0 : ℕ), map_mul' := fun _ _ => by simp }, ?_⟩
    rintro ⟨g, hg⟩
    have h0 : g 1 = 0 := hg 1
    rw [map_one] at h0
    exact one_ne_zero h0
  · intro P Q cP cQ
    refine ⟨fun e hL hR => ?_, fun φ hmul ⟨v, hv⟩ => ?_⟩
    · rw [← cP.mul₁_one e, hL cP.unit₁]
    · set e : Q 1 := φ ⟨1, Nat.one_pos⟩ cP.unit₁
      have hidem : cQ.mul₁ e e = e := by
        dsimp only [e]
        rw [← hmul, cP.one_mul₁]
      rw [← cQ.one_mul₁ e, ← hv, cQ.mul₁_assoc, hidem, hv]
