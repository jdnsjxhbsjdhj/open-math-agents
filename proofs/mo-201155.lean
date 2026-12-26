import OMAStatements.S_mo_201155
import Mathlib

namespace OMA_Helpers
open ComplexConjugate OMA.S_mo_201155

lemma levi_cont : Continuous (fun p : (ℂ × ℂ) × (Fin 2 → Fin 2 → ℂ) => levi p.1 p.2) := by
  simp only [levi, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  fun_prop

lemma unif {X : Type*} [PseudoMetricSpace X] {S U : Set X} (hS : IsCompact S)
    (hU : IsOpen U) (h : S ⊆ U) :
    ∃ δ > 0, ∀ p ∈ S, ∀ q, dist q p < δ → q ∈ U := by
  obtain ⟨δ, hδ, hsub⟩ := hS.exists_thickening_subset_open hU h
  exact ⟨δ, hδ, fun p hp q hq => hsub (Metric.mem_thickening_iff.2 ⟨p, hp, hq⟩)⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_201155.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ g H hg hH hpos
    have hU : IsOpen {p : (ℂ × ℂ) × (Fin 2 → Fin 2 → ℂ) | 0 < OMA.S_mo_201155.levi p.1 p.2} :=
      isOpen_lt continuous_const OMA_Helpers.levi_cont
    have hK : IsCompact (Set.range fun x => (g x, H x)) :=
      isCompact_range (hg.prodMk hH)
    obtain ⟨δ, hδ, hsub⟩ := OMA_Helpers.unif hK hU (by
      rintro _ ⟨x, rfl⟩
      exact hpos x)
    refine ⟨δ, hδ, fun g' H' h1 h2 x => ?_⟩
    exact hsub (g x, H x) ⟨x, rfl⟩ (g' x, H' x) (by
      rw [Prod.dist_eq]
      exact max_lt (h1 x) (h2 x))
  · intro g H h
    have hU : IsOpen {p : (ℂ × ℂ) × (Fin 2 → Fin 2 → ℂ) | OMA.S_mo_201155.levi p.1 p.2 < 0} :=
      isOpen_lt OMA_Helpers.levi_cont continuous_const
    obtain ⟨δ, hδ, hsub⟩ := OMA_Helpers.unif (isCompact_singleton (x := (g, H))) hU (by
      rintro _ rfl
      exact h)
    refine ⟨δ, hδ, fun g' H' h1 h2 => ?_⟩
    exact hsub (g, H) rfl (g', H') (by
      rw [Prod.dist_eq]
      exact max_lt h1 h2)
  · intro z w h
    simp only [Complex.normSq_apply] at h
    constructor
    · simp [OMA.S_mo_201155.levi, Fin.sum_univ_two]
      linarith
    · simp [OMA.S_mo_201155.levi, Fin.sum_univ_two]
      linarith
