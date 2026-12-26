import OMAStatements.S_mo_271129
import Mathlib

namespace OMA_Helpers

theorem loop_inv {X : Type*} [TopologicalSpace X] (x₀ : X) (γ : Path.Homotopic.Quotient x₀ x₀) :
    ∃ δ : Path.Homotopic.Quotient x₀ x₀, γ.trans δ = Path.Homotopic.Quotient.refl x₀ ∧
      δ.trans γ = Path.Homotopic.Quotient.refl x₀ := by
  induction γ using Quotient.inductionOn with | h p =>
  exact ⟨Quotient.mk _ p.symm,
    Quotient.sound ⟨(Path.Homotopy.reflTransSymm p).symm⟩,
    Quotient.sound ⟨(Path.Homotopy.reflSymmTrans p).symm⟩⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_271129.main := by
  refine ⟨fun x₀ γ => OMA_Helpers.loop_inv x₀ γ, ?_, ?_, ?_, ?_⟩
  · intro M _ _ _ X _ x₀ φ hφ h1 hm a
    obtain ⟨δ, h, h'⟩ := OMA_Helpers.loop_inv x₀ (φ a)
    obtain ⟨b, rfl⟩ := hφ.2 δ
    exact ⟨b, hφ.1 (by rw [hm, h, h1]), hφ.1 (by rw [hm, h', h1])⟩
  · rintro ⟨X, _, x₀, φ, hφ, h1, hm⟩
    obtain ⟨δ, h, -⟩ := OMA_Helpers.loop_inv x₀ (φ (Multiplicative.ofAdd 1))
    obtain ⟨b, rfl⟩ := hφ.2 δ
    have h2 := hφ.1 (((hm _ _).trans h).trans h1.symm)
    have h3 : 1 + Multiplicative.toAdd b = 0 := congrArg Multiplicative.toAdd h2
    omega
  · intro M H₁ H₂ he hi
    have l : ∀ x, H₂.mul H₁.one x = x := fun x => by rw [he, H₂.one_mul]
    have r : ∀ x, H₂.mul x H₁.one = x := fun x => by rw [he, H₂.mul_one]
    have e : ∀ a b, H₁.mul a b = H₂.mul a b := fun a b => by
      have := hi a H₁.one H₁.one b
      rwa [l, r, H₁.one_mul, H₁.mul_one] at this
    have c : ∀ a b, H₁.mul a b = H₂.mul b a := fun a b => by
      have := hi H₁.one a b H₁.one
      rwa [l, r, H₁.one_mul, H₁.mul_one] at this
    refine ⟨e, fun a b => (c a b).trans (e b a).symm, fun a b d => ?_⟩
    have := hi a b H₁.one d
    rwa [l, H₁.mul_one, ← e, ← e] at this
  · intro M _ h
    choose f hf using h
    exact ⟨{ (inferInstance : Monoid M) with
      inv := f
      inv_mul_cancel := fun a => (hf a).2 }⟩
