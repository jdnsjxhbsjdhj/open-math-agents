import OMAStatements.S_mo_351575
import Mathlib

namespace OMA_Helpers

theorem tarski {L : FirstOrder.Language.{0, 0}} {M : Type*} [L.Structure M] (n : ℕ)
    (code : L.Formula (Fin (n + 1)) → M) (q : Fin n → M) :
    ¬ ∃ ψ : L.Formula (Fin (n + 2)), ∀ (φ : L.Formula (Fin (n + 1))) (a : M),
      ψ.Realize (Fin.cons (code φ) (Fin.cons a q : Fin (n + 1) → M) : Fin (n + 2) → M) ↔
        φ.Realize (Fin.cons a q : Fin (n + 1) → M) := by
  rintro ⟨ψ, h⟩
  let f : Fin (n + 2) → Fin (n + 1) := Fin.cons 0 id
  let φ : L.Formula (Fin (n + 1)) := (FirstOrder.Language.Formula.relabel f ψ).not
  have h1 := h φ (code φ)
  have h2 : φ.Realize (Fin.cons (code φ) q : Fin (n + 1) → M) ↔
      ¬ ψ.Realize ((Fin.cons (code φ) q : Fin (n + 1) → M) ∘ f) := by
    rw [← FirstOrder.Language.Formula.realize_relabel]
    exact FirstOrder.Language.Formula.realize_not
  have h3 : ((Fin.cons (code φ) q : Fin (n + 1) → M) ∘ f) =
      (Fin.cons (code φ) (Fin.cons (code φ) q : Fin (n + 1) → M) : Fin (n + 2) → M) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [f]
    · simp [f]
  rw [h3] at h2
  tauto

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_351575.main := by
  refine ⟨fun L M _ n code q => OMA_Helpers.tarski n code q, ?_, ?_,
    fun n code q => OMA_Helpers.tarski n code q⟩
  · intro L M _ n code hc
    refine ⟨fun m v => ∃ φ, code φ = m ∧ φ.Realize v, fun φ v => ⟨?_, fun h => ⟨φ, rfl, h⟩⟩⟩
    rintro ⟨φ', h, h'⟩
    exact hc h ▸ h'
  · rintro L M _ n code S hS q ⟨θ, hθ⟩
    have h1 := hθ (code θ)
    have h2 := hS θ (Fin.cons (code θ) q : Fin (n + 1) → M)
    tauto
