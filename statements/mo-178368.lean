import Mathlib

namespace OMA.S_mo_178368

open scoped ContDiff TensorProduct

/- The ring of smooth real functions on the line. -/
def Sm : Subring (ℝ → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => (0 : ℝ))
  one_mem' := (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => (1 : ℝ))
  add_mem' := fun {f g} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) => hf.add hg
  mul_mem' := fun {f g} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) => hf.mul hg
  neg_mem' := fun {f} (hf : ContDiff ℝ ∞ f) => hf.neg

/- The coordinate function, cutting out the point 0. -/
def t : Sm := ⟨id, (contDiff_id : ContDiff ℝ ∞ (id : ℝ → ℝ))⟩

theorem main :
    Function.Injective (LinearMap.mulLeft Sm t) ∧
    (∀ f : Sm, t ∣ f ↔ f.1 0 = 0) ∧
    Nontrivial ((Sm ⧸ Ideal.span {t}) ⊗[Sm] Sm) ∧
    (LinearMap.mulLeft Sm t).lTensor (Sm ⧸ Ideal.span {t}) = 0 ∧
    ¬ Function.Injective ((LinearMap.mulLeft Sm t).lTensor (Sm ⧸ Ideal.span {t})) := by
  sorry

end OMA.S_mo_178368
