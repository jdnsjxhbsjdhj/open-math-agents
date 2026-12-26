import OMAStatements.S_mo_173279
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_173279.main := by
  intro K H _ _ _ r hr
  dsimp only
  let P := {p : Fin r × Fin r // p.2 < p.1}
  let actP : Equiv.Perm (Fin r) → P → P := fun σ p ↦
    ⟨(max (σ p.1.1) (σ p.1.2), min (σ p.1.1) (σ p.1.2)),
      min_lt_max.mpr (σ.injective.ne (ne_of_gt p.2))⟩
  let invSub : Submodule K ((Fin r → H) × (P → K)) :=
    { carrier := {x | ∀ σ : Equiv.Perm (Fin r), (fun i ↦ x.1 (σ i)) = x.1 ∧ (fun p ↦ x.2 (actP σ p)) = x.2}
      add_mem' := fun hx hy σ ↦ ⟨by ext i; exact congrArg₂ (· + ·) (congrFun (hx σ).1 i) (congrFun (hy σ).1 i),
        by ext p; exact congrArg₂ (· + ·) (congrFun (hx σ).2 p) (congrFun (hy σ).2 p)⟩
      zero_mem' := fun _ ↦ ⟨rfl, rfl⟩
      smul_mem' := fun a _ hx σ ↦ ⟨by ext i; exact congrArg (a • ·) (congrFun (hx σ).1 i),
        by ext p; exact congrArg (a • ·) (congrFun (hx σ).2 p)⟩ }
  have htrans : ∀ p q : P, ∃ σ : Equiv.Perm (Fin r), actP σ p = q := fun p q ↦ by
    let τ₁ : Equiv.Perm (Fin r) := Equiv.swap p.1.2 q.1.2
    let τ₂ : Equiv.Perm (Fin r) := Equiv.swap (τ₁ p.1.1) q.1.1
    refine ⟨τ₂ * τ₁, ?_⟩
    have hne : τ₁ p.1.1 ≠ q.1.2 := by
      intro heq
      have h1 : τ₁ p.1.1 = τ₁ p.1.2 := by simp [τ₁, heq]
      exact ne_of_gt p.2 (τ₁.injective h1)
    have h2 : (τ₂ * τ₁) p.1.2 = q.1.2 := by
      change τ₂ (τ₁ p.1.2) = q.1.2
      simp only [τ₁, Equiv.swap_apply_left, τ₂]
      exact Equiv.swap_apply_of_ne_of_ne hne.symm (ne_of_lt q.2)
    have h1 : (τ₂ * τ₁) p.1.1 = q.1.1 := by
      change τ₂ (τ₁ p.1.1) = q.1.1
      simp only [τ₂, Equiv.swap_apply_left]
    apply Subtype.ext
    apply Prod.ext
    · change max ((τ₂ * τ₁) p.1.1) ((τ₂ * τ₁) p.1.2) = q.1.1
      rw [h1, h2, max_eq_left (le_of_lt q.2)]
    · change min ((τ₂ * τ₁) p.1.1) ((τ₂ * τ₁) p.1.2) = q.1.2
      rw [h1, h2, min_eq_right (le_of_lt q.2)]
  have hchar : ∀ x : (Fin r → H) × (P → K),
      x ∈ invSub ↔ (∀ i j : Fin r, x.1 i = x.1 j) ∧ (∀ p q : P, x.2 p = x.2 q) := fun x ↦ by
    constructor
    · intro hx
      refine ⟨fun i j ↦ ?_, fun p q ↦ ?_⟩
      · have h := congrFun (hx (Equiv.swap j i)).1 j
        simpa [Equiv.swap_apply_left] using h
      · obtain ⟨σ, hσ⟩ := htrans p q
        have h := congrFun (hx σ).2 p
        simpa [hσ] using h.symm
    · rintro ⟨hf, hc⟩ σ
      exact ⟨funext fun i ↦ hf (σ i) i, funext fun p ↦ hc (actP σ p) p⟩
  let i0 : Fin r := ⟨0, by omega⟩
  let p0 : P := ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), by change 0 < 1; omega⟩
  let e : invSub ≃ₗ[K] H × K :=
    { toFun := fun x ↦ (x.1.1 i0, x.1.2 p0)
      invFun := fun hk ↦ ⟨(fun _ ↦ hk.1, fun _ ↦ hk.2),
        (hchar _).mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        obtain ⟨hf, hc⟩ := (hchar x).mp hx
        apply Subtype.ext; apply Prod.ext
        · ext i; exact hf i0 i
        · ext p; exact hc p0 p
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨hchar, ⟨e⟩, fun _ ↦ ?_⟩
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]
