import OMAStatements.S_mo_21751
open TensorProduct Complex

private def ev (f : ℂ →ₐ[ℝ] ℂ) : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ :=
  Algebra.TensorProduct.lift (.id ℝ ℂ) f fun _ _ => .all _ _

private def pt (f : ℂ →ₐ[ℝ] ℂ) : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) :=
  ⟨RingHom.ker (ev f).toRingHom, RingHom.ker_isPrime _⟩

theorem OMA.solution : type_of% @OMA.S_mo_21751.main := by
  intro h
  have e : pt (.id ℝ ℂ) = pt conjAe.toAlgHom := h (Subsingleton.elim _ _)
  let x : ℂ ⊗[ℝ] ℂ := I ⊗ₜ[ℝ] 1 - 1 ⊗ₜ[ℝ] I
  have hx : x ∈ (pt (.id ℝ ℂ)).asIdeal := by
    change ev _ x = 0
    simp [ev, x]
  rw [e] at hx
  change ev conjAe.toAlgHom x = 0 at hx
  simp [ev, x] at hx
