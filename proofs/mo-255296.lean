import OMAStatements.S_mo_255296

open OMA.S_mo_255296

namespace OMA.P255296

open FirstOrder FirstOrder.Language

theorem mono {L : FirstOrder.Language.{0, 0}} {A B : L.Theory} (h : A ⊆ B) {φ : L.Sentence}
    (hφ : A ⊨ᵇ φ) : B ⊨ᵇ φ :=
  Theory.models_of_models_theory (fun _ hψ => Theory.models_sentence_of_mem (h hψ)) hφ

theorem finset_bound {L : FirstOrder.Language.{0, 0}} (T : ℕ → L.Theory) (hT : Monotone T)
    (T0 : Finset L.Sentence) (h : (T0 : L.Theory) ⊆ ⋃ i, T i) : ∃ N, (T0 : L.Theory) ⊆ T N := by
  have h' : ∀ x ∈ T0, ∃ i, x ∈ T i := fun x hx => Set.mem_iUnion.1 (h hx)
  choose! j hj using h'
  refine ⟨T0.sup j, fun x hx => ?_⟩
  exact hT (Finset.le_sup (f := j) hx) (hj x hx)

theorem part1 (L : FirstOrder.Language.{0, 0}) (T : ℕ → L.Theory) (hT : Monotone T)
    (F : Finset L.Sentence)
    (hF : ∀ φ : L.Sentence, (⋃ i, T i) ⊨ᵇ φ ↔ (F : L.Theory) ⊨ᵇ φ) :
    ∃ i : ℕ, ∀ φ : L.Sentence, (⋃ j, T j) ⊨ᵇ φ ↔ T i ⊨ᵇ φ := by
  have hψ : ∀ ψ ∈ F, ∃ N, T N ⊨ᵇ ψ := by
    intro ψ hψ
    have hU : (⋃ i, T i) ⊨ᵇ ψ := (hF ψ).2 (Theory.models_sentence_of_mem hψ)
    obtain ⟨T0, hT0, hT0ψ⟩ := Theory.models_iff_finset_models.1 hU
    obtain ⟨N, hN⟩ := finset_bound T hT T0 hT0
    exact ⟨N, mono hN hT0ψ⟩
  choose! N hN using hψ
  refine ⟨F.sup N, fun φ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hFφ := (hF φ).1 h
    refine Theory.models_of_models_theory (fun ψ hψ' => ?_) hFφ
    exact mono (hT (Finset.le_sup (f := N) hψ')) (hN ψ hψ')
  · exact mono (Set.subset_iUnion T (F.sup N)) h

theorem part2 (L : FirstOrder.Language.{0, 0}) (T : ℕ → L.Theory) (hT : Monotone T)
    (h : ∀ i : ℕ, ∃ φ : L.Sentence, (⋃ j, T j) ⊨ᵇ φ ∧ ¬ T i ⊨ᵇ φ) :
    ¬ ∃ F : Finset L.Sentence, ∀ φ : L.Sentence, (⋃ i, T i) ⊨ᵇ φ ↔ (F : L.Theory) ⊨ᵇ φ := by
  rintro ⟨F, hF⟩
  obtain ⟨i, hi⟩ := part1 L T hT F hF
  obtain ⟨φ, h1, h2⟩ := h i
  exact h2 ((hi φ).1 h1)

end OMA.P255296

open OMA.P255296 in
theorem OMA.solution : type_of% @OMA.S_mo_255296.main :=
  fun L T hT => ⟨part1 L T hT, part2 L T hT⟩
