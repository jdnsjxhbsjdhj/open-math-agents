import OMAStatements.S_mo_334009
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_334009.main := by
  intro R _ A B _ _ _ _ dA dB r hdA hdB hr
  let castLin : ∀ {k₁ k₂ : ℤ}, k₁ = k₂ → B k₁ ≃ₗ[R] B k₂ := fun h ↦ by
    subst h; exact LinearEquiv.refl R _
  have hcastLin_apply : ∀ {k₁ k₂ : ℤ} (h : k₁ = k₂) (x : B k₁),
      castLin h x = cast (congrArg B h) x := fun h x ↦ by subst h; rfl
  let eB : ∀ n : ℤ, B n ≃ₗ[R] B ((n + 1) - 1) := fun n ↦ castLin (add_sub_cancel_right n 1).symm
  let eB' : ∀ n : ℤ, B (n - 1 + 1) ≃ₗ[R] B ((n + 1) - 1) := fun n ↦ castLin (by omega)
  let δ : ∀ n : ℤ, (A n × B (n - 1)) →ₗ[R] (A (n + 1) × B ((n + 1) - 1)) := fun n ↦
    { toFun := fun p ↦ (dA n p.1, eB n (r n p.1) - eB' n (dB (n - 1) p.2))
      map_add' := fun p q ↦ by
        apply Prod.ext
        · exact map_add (dA n) p.1 q.1
        · simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
      map_smul' := fun c p ↦ by
        apply Prod.ext
        · exact map_smul (dA n) c p.1
        · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_sub, RingHom.id_apply] }
  let incl : ∀ n : ℤ, B (n - 1) →ₗ[R] (A n × B (n - 1)) := fun n ↦ LinearMap.inr R (A n) (B (n - 1))
  let proj : ∀ n : ℤ, (A n × B (n - 1)) →ₗ[R] A n := fun n ↦ LinearMap.fst R (A n) (B (n - 1))
  have hcast_dB : ∀ (n : ℤ) (x : B (n - 1)),
      eB' (n + 1) (dB ((n + 1) - 1) (eB' n (dB (n - 1) x))) = 0 := fun n x ↦ by
    have h1 : (n + 1) - 1 = n - 1 + 1 := by omega
    have hgen : ∀ (k₁ k₂ : ℤ) (hk : k₁ = k₂) (y : B k₁),
        dB k₂ (cast (congrArg B hk) y) = cast (congrArg B (by omega : k₁ + 1 = k₂ + 1)) (dB k₁ y) := by
      intro k₁ k₂ hk y; subst hk; rfl
    have hstep : dB ((n + 1) - 1) (eB' n (dB (n - 1) x)) =
        cast (congrArg B (by omega : (n - 1 + 1) + 1 = ((n + 1) - 1) + 1))
          (dB (n - 1 + 1) (dB (n - 1) x)) := by
      rw [show eB' n (dB (n - 1) x) = cast (congrArg B h1.symm) (dB (n - 1) x) from hcastLin_apply _ _]
      exact hgen (n - 1 + 1) ((n + 1) - 1) h1.symm (dB (n - 1) x)
    rw [hstep, hdB (n - 1) x]
    have hcast0 : ∀ (k₁ k₂ : ℤ) (hk : k₁ = k₂), cast (congrArg B hk) (0 : B k₁) = 0 := by
      intro k₁ k₂ hk; subst hk; rfl
    rw [hcast0 _ _ (by omega), map_zero]
  have hcast_r : ∀ (n : ℤ) (a : A n),
      eB' (n + 1) (dB ((n + 1) - 1) (eB n (r n a))) = eB (n + 1) (r (n + 1) (dA n a)) := fun n a ↦ by
    have hgen : ∀ (k₁ k₂ : ℤ) (hk : k₁ = k₂) (y : B k₁),
        dB k₂ (cast (congrArg B hk) y) = cast (congrArg B (by omega : k₁ + 1 = k₂ + 1)) (dB k₁ y) := by
      intro k₁ k₂ hk y; subst hk; rfl
    have hstep : dB ((n + 1) - 1) (eB n (r n a)) =
        cast (congrArg B (by omega : n + 1 = ((n + 1) - 1) + 1)) (dB n (r n a)) := by
      rw [show eB n (r n a) = cast (congrArg B (add_sub_cancel_right n 1).symm) (r n a) from hcastLin_apply _ _]
      exact hgen n ((n + 1) - 1) (add_sub_cancel_right n 1).symm (r n a)
    rw [hstep, hr n a]
    rw [hcastLin_apply, hcastLin_apply]
    have hcomp : ∀ (k₁ k₂ k₃ : ℤ) (h12 : k₁ = k₂) (h23 : k₂ = k₃) (y : B k₁),
        cast (congrArg B h23) (cast (congrArg B h12) y) = cast (congrArg B (h12.trans h23)) y := by
      intro k₁ k₂ k₃ h12 h23 y; subst h12; subst h23; rfl
    exact hcomp (n + 1) (((n + 1) - 1) + 1) ((n + 1 + 1) - 1) (by omega) (by omega) (r (n + 1) (dA n a))
  refine ⟨δ, incl, proj, ?_, fun n a b h ↦ congrArg Prod.snd h, fun n a ↦ ⟨(a, 0), rfl⟩,
    ?_, fun _ _ _ ↦ rfl, ?_⟩
  · intro n ⟨a, b⟩
    apply Prod.ext
    · exact hdA n a
    · change eB (n + 1) (r (n + 1) (dA n a)) -
        eB' (n + 1) (dB ((n + 1) - 1) (eB n (r n a) - eB' n (dB (n - 1) b))) = 0
      rw [map_sub, map_sub, hcast_r n a, hcast_dB n b, sub_zero, sub_self]
  · intro n
    ext ⟨a, b⟩; constructor
    · rintro ⟨x, hx⟩; have ha := congrArg Prod.fst hx; exact ha.symm
    · intro ha; exact ⟨b, Prod.ext (ha.symm) rfl⟩
  · intro n b
    apply Prod.ext
    · change dA n 0 = 0; exact map_zero (dA n)
    · change eB n (r n 0) - eB' n (dB (n - 1) b) = -cast (congrArg B (by omega : n - 1 + 1 = (n + 1) - 1)) (dB (n - 1) b)
      rw [map_zero, map_zero, zero_sub, hcastLin_apply]
