import OMAStatements.S_mo_136113
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_136113.main := by
  intro R ι _ A B C _ _ _ _ _ _ f g
  dsimp only
  intro hf hg hex
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    funext i
    exact hf i (congrFun hab i)
  · intro c
    choose b hb using fun i ↦ hg i (c i)
    exact ⟨b, funext hb⟩
  · ext b
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨a, rfl⟩
      funext i
      have hi : f i (a i) ∈ LinearMap.ker (g i) := by
        rw [← hex i]; exact ⟨a i, rfl⟩
      exact LinearMap.mem_ker.mp hi
    · intro hb
      have hmem : ∀ i, b i ∈ LinearMap.range (f i) := fun i ↦ by
        rw [hex i, LinearMap.mem_ker]; exact congrFun hb i
      choose a ha using fun i ↦ hmem i
      exact ⟨a, funext ha⟩
