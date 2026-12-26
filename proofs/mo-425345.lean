import OMAStatements.S_mo_425345
import Mathlib

open OMA.S_mo_425345 in
theorem OMA.solution : type_of% @OMA.S_mo_425345.main := by
  intro G M _ _ Γ A H hA hΓ hb
  let e : A ≃* M := MulEquiv.ofBijective (H.comp A.subtype) hb
  let s : G →* A := e.symm.toMonoidHom.comp H
  have hs : ∀ g, H (s g : G) = H g := fun g => e.apply_symm_apply (H g)
  have hsa : ∀ a : A, s (a : G) = a := fun a => e.symm_apply_apply a
  have hsk : ∀ g, g ∈ H.ker → s g = 1 := by
    intro g hg
    have h1 : H g = 1 := hg
    change e.symm (H g) = 1
    rw [h1, map_one]
  have hc : ∀ (a : A) (g : G), g * (a : G) = a * g := fun a g =>
    Subgroup.mem_center_iff.mp (hA a.2) g
  have hker : ∀ g, g * ((s g)⁻¹ : A) ∈ H.ker := by
    intro g
    rw [MonoidHom.mem_ker, map_mul, Subgroup.coe_inv, map_inv, hs, mul_inv_cancel]
  let p : G →* H.ker := MonoidHom.mk' (fun g => ⟨g * ((s g)⁻¹ : A), hker g⟩) (by
    intro x y
    apply Subtype.ext
    change x * y * (((s (x * y))⁻¹ : A) : G) = x * ((s x)⁻¹ : A) * (y * ((s y)⁻¹ : A))
    rw [map_mul, mul_inv_rev, Subgroup.coe_mul, mul_assoc x (((s x)⁻¹ : A) : G),
      ← hc (s x)⁻¹ (y * _)]
    simp only [mul_assoc])
  have hp : ∀ g, (p g : G) = g * ((s g)⁻¹ : A) := fun g => rfl
  have hps : ∀ g, (p g : G) * s g = g := by
    intro g
    rw [hp, Subgroup.coe_inv, inv_mul_cancel_right]
  have hpk : ∀ k : H.ker, p (k : G) = k := by
    intro k
    apply Subtype.ext
    rw [hp, hsk _ k.2]
    simp
  have hpa : ∀ a : A, p (a : G) = 1 := by
    intro a
    apply Subtype.ext
    rw [hp, hsa]
    simp
  have hle : Γ ⊔ A ≤ (Γ.subgroupOf H.ker).comap p := by
    refine sup_le (fun γ hγ => ?_) (fun a ha => ?_)
    · rw [Subgroup.mem_comap, hpk ⟨γ, hΓ hγ⟩]
      exact hγ
    · rw [Subgroup.mem_comap, hpa ⟨a, ha⟩]
      exact Subgroup.one_mem _
  let i₁ : RightCosets (Γ.subgroupOf H.ker) → RightCosets Γ :=
    Quotient.map' (fun k => (k : G)) (by
      rintro x y ⟨γ, hγ, h⟩
      exact ⟨γ, hγ, congrArg Subtype.val h⟩)
  let i₂ : RightCosets (Γ.subgroupOf H.ker) → RightCosets (Γ ⊔ A) :=
    Quotient.map' (fun k => (k : G)) (by
      rintro x y ⟨γ, hγ, h⟩
      exact ⟨γ, Subgroup.mem_sup_left hγ, congrArg Subtype.val h⟩)
  let q₂ : RightCosets (Γ ⊔ A) → RightCosets (Γ.subgroupOf H.ker) :=
    Quotient.map' p (by
      rintro x y ⟨γ, hγ, h⟩
      exact ⟨p γ, hle hγ, by rw [← map_mul, h]⟩)
  let q₁ : RightCosets Γ → RightCosets (Γ.subgroupOf H.ker) :=
    Quotient.map' p (by
      rintro x y ⟨γ, hγ, h⟩
      exact ⟨p γ, hle (Subgroup.mem_sup_left hγ), by rw [← map_mul, h]⟩)
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · exact
    { toFun := fun g => (p g, s g)
      invFun := fun x => (x.1 : G) * x.2
      left_inv := hps
      right_inv := by
        rintro ⟨k, a⟩
        refine Prod.ext ?_ ?_
        · change p ((k : G) * a) = k
          rw [map_mul, hpk, hpa, mul_one]
        · change s ((k : G) * a) = a
          rw [map_mul, hsk _ k.2, hsa, one_mul]
      map_mul' := fun x y => by simp only [map_mul, Prod.mk_mul_mk] }
  · refine ⟨i₂, q₂, ?_, ?_⟩
    · rintro ⟨k⟩
      exact congrArg (Quotient.mk _) (hpk k)
    · rintro ⟨g⟩
      exact Quotient.sound ⟨(s g : G), Subgroup.mem_sup_right (s g).2, by
        rw [← hc]; exact hps g⟩
  · exact
    { toFun := fun f x => f.1 (i₁ x)
      invFun := fun F => ⟨fun x => F (q₁ x), by
        intro g a
        change F (Quotient.mk _ (p (g * a))) = F (Quotient.mk _ (p g))
        rw [map_mul, hpa, mul_one]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := by
        intro f
        apply Subtype.ext
        funext x
        obtain ⟨g⟩ := x
        have h := f.2 (p g : G) (s g)
        rw [hps] at h
        exact h.symm
      right_inv := by
        intro F
        funext x
        obtain ⟨k⟩ := x
        exact congrArg (fun z => F (Quotient.mk _ z)) (hpk k) }
