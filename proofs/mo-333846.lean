import OMAStatements.S_mo_333846

open OMA.S_mo_333846

namespace OMA.S_mo_333846

private noncomputable def fiberEquiv {A : Type*} [Group A] (Γ : Subgroup A) {H₁ H₂ : Subgroup A}
    (hle : H₁ ≤ H₂) (a : A) :
    {x : DoubleCoset Γ H₁ // proj Γ hle x = Quotient.mk (doubleCosetSetoid Γ H₂) a} ≃
      DoubleCoset (stabSubgroup Γ H₂ a) (inclSubgroup (H₁ := H₁) (H₂ := H₂)) where
  toFun := fun ⟨x, hx⟩ => by
    refine Quotient.hrecOn x (motive := fun q =>
      proj Γ hle q = Quotient.mk (doubleCosetSetoid Γ H₂) a →
      DoubleCoset (stabSubgroup Γ H₂ a) (inclSubgroup (H₁ := H₁) (H₂ := H₂)))
      (fun y hy => by
        have hrel : (doubleCosetSetoid Γ H₂).r y a := Quotient.exact hy
        -- Choose witnesses gamma in Gamma, k in H2 with a = gamma * y * k, i.e. y = gamma^{-1} * a * k^{-1}.
        let γ := Classical.choose hrel
        have hγ_spec := Classical.choose_spec hrel
        let hγ : γ ∈ Γ := hγ_spec.1
        let k := Classical.choose hγ_spec.2
        have hk_spec := Classical.choose_spec hγ_spec.2
        let hk : k ∈ H₂ := hk_spec.1
        exact Quotient.mk (doubleCosetSetoid _ _) ⟨k⁻¹, H₂.inv_mem hk⟩)
      (fun y₁ y₂ hy => by
        apply Function.hfunext
        · have : proj Γ hle (Quotient.mk (doubleCosetSetoid Γ H₁) y₁) =
                 proj Γ hle (Quotient.mk (doubleCosetSetoid Γ H₁) y₂) := by
            congr 1; exact Quotient.sound hy
          rw [this]
        · intro h₁ h₂ _
          apply heq_of_eq
          apply Quotient.sound
          rcases hy with ⟨δ, hδ, h, hh, hy12⟩
          -- Simplify using witnesses
          have hrel1 : (doubleCosetSetoid Γ H₂).r y₁ a := Quotient.exact h₁
          have hrel2 : (doubleCosetSetoid Γ H₂).r y₂ a := Quotient.exact h₂
          have hs1 := Classical.choose_spec (Classical.choose_spec hrel1).2
          have hs2 := Classical.choose_spec (Classical.choose_spec hrel2).2
          set γ₁ := Classical.choose hrel1
          set k₁ := Classical.choose (Classical.choose_spec hrel1).2
          set γ₂ := Classical.choose hrel2
          set k₂ := Classical.choose (Classical.choose_spec hrel2).2
          have hγ1 : γ₁ ∈ Γ := (Classical.choose_spec hrel1).1
          have hγ2 : γ₂ ∈ Γ := (Classical.choose_spec hrel2).1
          have hk1 : k₁ ∈ H₂ := hs1.1
          have hk2 : k₂ ∈ H₂ := hs2.1
          have ha1 : a = γ₁ * y₁ * k₁ := hs1.2
          have ha2 : a = γ₂ * y₂ * k₂ := hs2.2
          refine ⟨⟨k₂⁻¹ * h⁻¹ * k₁, H₂.mul_mem (H₂.mul_mem (H₂.inv_mem hk2) (hle (H₁.inv_mem hh))) hk1⟩,
            ?_, ⟨h, hle hh⟩, hh, ?_⟩
          · change a * (k₂⁻¹ * h⁻¹ * k₁) * a⁻¹ ∈ Γ
            have hcalc : a * (k₂⁻¹ * h⁻¹ * k₁) * a⁻¹ = γ₂ * δ * γ₁⁻¹ := by
              calc a * (k₂⁻¹ * h⁻¹ * k₁) * a⁻¹
                  = (γ₂ * y₂ * k₂) * (k₂⁻¹ * h⁻¹ * k₁) * (γ₁ * y₁ * k₁)⁻¹ := by
                    rw [← ha2, ← ha1]
                _ = (γ₂ * (δ * y₁ * h) * k₂) * (k₂⁻¹ * h⁻¹ * k₁) * (γ₁ * y₁ * k₁)⁻¹ := by
                    rw [hy12]
                _ = γ₂ * δ * γ₁⁻¹ := by group
            rw [hcalc]
            exact Γ.mul_mem (Γ.mul_mem hγ2 hδ) (Γ.inv_mem hγ1)
          · apply Subtype.ext
            change k₂⁻¹ = (k₂⁻¹ * h⁻¹ * k₁) * k₁⁻¹ * h
            group)
      hx
  invFun := Quotient.lift
    (fun k : H₂ =>
      ⟨Quotient.mk (doubleCosetSetoid Γ H₁) (a * (k : A)),
        Quotient.sound ⟨1, Γ.one_mem, (k : A)⁻¹, H₂.inv_mem k.2, by group⟩⟩)
    (fun k₁ k₂ ⟨s, hs, h, hh, hk⟩ => by
      apply Subtype.ext
      apply Quotient.sound
      refine ⟨a * (s : A) * a⁻¹, hs, (h : A), hh, ?_⟩
      have hk' : (k₂ : A) = (s : A) * (k₁ : A) * (h : A) := congrArg Subtype.val hk
      rw [hk']; group)
  left_inv := fun ⟨x, hx⟩ => by
    refine Quotient.inductionOn x (fun y hy => ?_) hx
    apply Subtype.ext
    apply Quotient.sound
    have hrel : (doubleCosetSetoid Γ H₂).r y a := Quotient.exact hy
    set γ := Classical.choose hrel
    set k := Classical.choose (Classical.choose_spec hrel).2
    have hγ : γ ∈ Γ := (Classical.choose_spec hrel).1
    have ha : a = γ * y * k := (Classical.choose_spec (Classical.choose_spec hrel).2).2
    refine ⟨γ⁻¹, Γ.inv_mem hγ, 1, H₁.one_mem, ?_⟩
    calc y = γ⁻¹ * (γ * y * k) * k⁻¹ := by group
      _ = γ⁻¹ * a * k⁻¹ := by rw [← ha]
      _ = γ⁻¹ * (a * k⁻¹) * 1 := by group
  right_inv := fun z => by
    refine Quotient.inductionOn z fun k => ?_
    apply Quotient.sound
    have hrel : (doubleCosetSetoid Γ H₂).r (a * (k : A)) a :=
      ⟨1, Γ.one_mem, (k : A)⁻¹, H₂.inv_mem k.2, by group⟩
    set γ := Classical.choose hrel
    set m := Classical.choose (Classical.choose_spec hrel).2
    have hγ : γ ∈ Γ := (Classical.choose_spec hrel).1
    have hm : m ∈ H₂ := (Classical.choose_spec (Classical.choose_spec hrel).2).1
    have ha : a = γ * (a * (k : A)) * m := (Classical.choose_spec (Classical.choose_spec hrel).2).2
    refine ⟨⟨(k : A) * m, H₂.mul_mem k.2 hm⟩, ?_, 1, H₁.one_mem, ?_⟩
    · change a * ((k : A) * m) * a⁻¹ ∈ Γ
      have hcalc : a * ((k : A) * m) * a⁻¹ = γ⁻¹ := by
        calc a * ((k : A) * m) * a⁻¹
            = γ⁻¹ * (γ * (a * (k : A)) * m) * a⁻¹ := by group
          _ = γ⁻¹ * a * a⁻¹ := by rw [← ha]
          _ = γ⁻¹ := by group
      rw [hcalc]; exact Γ.inv_mem hγ
    · apply Subtype.ext
      change (k : A) = ((k : A) * m) * m⁻¹ * 1
      group

end OMA.S_mo_333846

theorem OMA.solution : type_of% @OMA.S_mo_333846.main := by
  intro A _ Γ H₁ H₂ hle
  have hsurj : Function.Surjective (proj Γ hle) := by
    intro q
    refine Quotient.inductionOn q fun a => ?_
    exact ⟨Quotient.mk (doubleCosetSetoid Γ H₁) a, rfl⟩
  refine ⟨hsurj, fun a => ⟨fiberEquiv Γ hle a⟩, ?_⟩
  constructor
  · intro hbij a k hk
    have hinj := hbij.1
    have heq : proj Γ hle (Quotient.mk (doubleCosetSetoid Γ H₁) (a * k)) =
               proj Γ hle (Quotient.mk (doubleCosetSetoid Γ H₁) a) :=
      Quotient.sound ⟨1, Γ.one_mem, k⁻¹, H₂.inv_mem hk, by group⟩
    have hq := hinj heq
    exact Quotient.exact hq |> fun ⟨γ, hγ, h, hh, he⟩ => ⟨γ⁻¹, Γ.inv_mem hγ, h⁻¹, H₁.inv_mem hh, by
      calc a * k = γ⁻¹ * (γ * (a * k) * h) * h⁻¹ := by group
        _ = γ⁻¹ * a * h⁻¹ := by rw [← he]⟩
  · intro hcond
    refine ⟨?_, hsurj⟩
    intro x y hxy
    refine Quotient.inductionOn₂ x y (fun a b hab => ?_) hxy
    have hrel : (doubleCosetSetoid Γ H₂).r a b := Quotient.exact hab
    rcases hrel with ⟨γ, hγ, k, hk, hb⟩
    rcases hcond a k hk with ⟨δ, hδ, h, hh, hak⟩
    apply Quotient.sound
    refine ⟨γ * δ, Γ.mul_mem hγ hδ, h, hh, ?_⟩
    rw [hb, mul_assoc, hak]; group
