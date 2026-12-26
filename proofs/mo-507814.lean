import OMAStatements.S_mo_507814
import Mathlib

open OMA.S_mo_507814

theorem OMA.solution : type_of% @OMA.S_mo_507814.main := by
  constructor
  · intro R G M N _ _ _ _ _ _ ρM ρN f heq
    refine ⟨?_, ?_⟩
    · intro m hm g
      rw [← heq g m, hm g]
    · intro hinj m₁ _ m₂ _ hfm
      exact hinj hfm
  · refine ⟨?_, ?_, ?_⟩
    · intro g ⟨a, b⟩
      have hg : Multiplicative.toAdd g = 0 ∨ Multiplicative.toAdd g = 1 := by
        generalize Multiplicative.toAdd g = x
        fin_cases x
        · left; rfl
        · right; rfl
      rcases hg with h0 | h1
      · simp only [swapRep, MonoidHom.coe_mk, OneHom.coe_mk, h0, ↓reduceIte,
          LinearMap.id_coe, id_eq, trivRep, augMap, LinearMap.coe_mk, AddHom.coe_mk]
      · simp only [swapRep, MonoidHom.coe_mk, OneHom.coe_mk, h1, one_ne_zero, ↓reduceIte,
          trivRep, LinearMap.id_coe, id_eq, augMap, LinearMap.coe_mk, AddHom.coe_mk, add_comm]
    · intro y
      exact ⟨(y, 0), by simp [augMap]⟩
    · refine ⟨(1 : ZMod 2), fun _ => rfl, ?_⟩
      intro ⟨a, b⟩ hp
      have hswap := hp (Multiplicative.ofAdd (1 : ZMod 2))
      have hab : b = a := by
        have h1 : (b, a) = (a, b) := by
          simpa [swapRep] using hswap
        exact congrArg Prod.fst h1
      rw [hab]
      change a + a ≠ (1 : ZMod 2)
      fin_cases a <;> decide
