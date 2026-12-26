import OMAStatements.S_mo_511923
import Mathlib

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_511923.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k A B C _ _ _ _ _ _ _ f g
    refine ⟨Algebra.TensorProduct.lift f g (fun a b => Commute.all (f a) (g b)), ⟨?_, ?_⟩, ?_⟩
    · ext a
      change Algebra.TensorProduct.lift f g (fun a b => Commute.all (f a) (g b)) (a ⊗ₜ[k] 1) = f a
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    · ext b
      change Algebra.TensorProduct.lift f g (fun a b => Commute.all (f a) (g b)) (1 ⊗ₜ[k] b) = g b
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    · intro h ⟨hf, hg⟩
      apply Algebra.TensorProduct.ext
      · ext a
        have ha : h (a ⊗ₜ[k] 1) = f a := congrArg (fun φ : A →ₐ[k] C => φ a) hf
        change h (a ⊗ₜ[k] 1) = Algebra.TensorProduct.lift f g (fun a b => Commute.all (f a) (g b)) (a ⊗ₜ[k] 1)
        rw [ha, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      · ext b
        have hb : h (1 ⊗ₜ[k] b) = g b := congrArg (fun φ : B →ₐ[k] C => φ b) hg
        change h (1 ⊗ₜ[k] b) = Algebra.TensorProduct.lift f g (fun a b => Commute.all (f a) (g b)) (1 ⊗ₜ[k] b)
        rw [hb, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  · let E01 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
    let E10 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
    let f : Polynomial ℤ →ₐ[ℤ] Matrix (Fin 2) (Fin 2) ℤ := Polynomial.aeval E01
    let g : Polynomial ℤ →ₐ[ℤ] Matrix (Fin 2) (Fin 2) ℤ := Polynomial.aeval E10
    refine ⟨f, g, ?_⟩
    rintro ⟨h, hf, hg⟩
    have hcomm : E01 * E10 = E10 * E01 := by
      have h1 : h (Polynomial.X ⊗ₜ[ℤ] (1 : Polynomial ℤ)) = E01 := by
        have := congrArg (fun φ : Polynomial ℤ →ₐ[ℤ] Matrix (Fin 2) (Fin 2) ℤ => φ Polynomial.X) hf
        simpa [f] using this
      have h2 : h ((1 : Polynomial ℤ) ⊗ₜ[ℤ] Polynomial.X) = E10 := by
        have := congrArg (fun φ : Polynomial ℤ →ₐ[ℤ] Matrix (Fin 2) (Fin 2) ℤ => φ Polynomial.X) hg
        simpa [g] using this
      rw [← h1, ← h2, ← map_mul, ← map_mul]
      congr 1
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) hcomm
    simp [E01, E10, Matrix.mul_apply] at h00
  · intro A B C _ _ _ f g
    let h : A × B →* C :=
      { toFun := fun p => f p.1 * g p.2
        map_one' := by simp
        map_mul' := fun p q => by
          change f (p.1 * q.1) * g (p.2 * q.2) = (f p.1 * g p.2) * (f q.1 * g q.2)
          rw [map_mul, map_mul]
          ac_rfl }
    refine ⟨h, ⟨?_, ?_⟩, ?_⟩
    · ext a; simp [h]
    · ext b; simp [h]
    · intro h' ⟨hf, hg⟩
      ext ⟨a, b⟩
      have hmul : (a, b) = (a, (1 : B)) * ((1 : A), b) := by simp
      rw [hmul, map_mul]
      have ha : h' (a, 1) = f a := congrArg (fun φ : A →* C => φ a) hf
      have hb : h' (1, b) = g b := congrArg (fun φ : B →* C => φ b) hg
      rw [ha, hb]
      simp [h]
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let f : Multiplicative ℤ →* Equiv.Perm (Fin 3) :=
      { toFun := fun n => σ ^ (Multiplicative.toAdd n)
        map_one' := by simp
        map_mul' := fun a b => by
          change σ ^ (Multiplicative.toAdd a + Multiplicative.toAdd b) = _
          exact zpow_add σ _ _ }
    let g : Multiplicative ℤ →* Equiv.Perm (Fin 3) :=
      { toFun := fun n => τ ^ (Multiplicative.toAdd n)
        map_one' := by simp
        map_mul' := fun a b => by
          change τ ^ (Multiplicative.toAdd a + Multiplicative.toAdd b) = _
          exact zpow_add τ _ _ }
    refine ⟨f, g, ?_⟩
    rintro ⟨h, hf, hg⟩
    have hcomm : σ * τ = τ * σ := by
      have h1 : h (Multiplicative.ofAdd 1, 1) = σ := by
        have := congrArg (fun φ : Multiplicative ℤ →* Equiv.Perm (Fin 3) => φ (Multiplicative.ofAdd 1)) hf
        simpa [f] using this
      have h2 : h (1, Multiplicative.ofAdd 1) = τ := by
        have := congrArg (fun φ : Multiplicative ℤ →* Equiv.Perm (Fin 3) => φ (Multiplicative.ofAdd 1)) hg
        simpa [g] using this
      rw [← h1, ← h2, ← map_mul, ← map_mul]
      exact congrArg h (by simp)
    have h0 := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) hcomm
    revert h0; decide
  · intro M e m₁ m₂ hun hinter
    have heq : ∀ a b, m₁ a b = m₂ a b := by
      intro a b
      have h := hinter a e e b
      rw [(hun a).2.2.2, (hun b).2.2.1, (hun a).2.1, (hun b).1] at h
      exact h
    have hfun : m₁ = m₂ := funext fun a => funext fun b => heq a b
    have hcomm : ∀ a b, m₁ a b = m₁ b a := by
      intro a b
      have h := hinter e a b e
      rw [(hun a).2.2.1, (hun b).2.2.2, (hun b).1, (hun a).2.1] at h
      rw [h, heq b a]
    have hassoc : ∀ a b c, m₁ (m₁ a b) c = m₁ a (m₁ b c) := by
      intro a b c
      have h := hinter a b e c
      rw [(hun c).2.2.1, (hun a).2.1] at h
      rw [heq a b, h, ← heq a (m₁ b c)]
    exact ⟨hfun, hcomm, hassoc⟩
