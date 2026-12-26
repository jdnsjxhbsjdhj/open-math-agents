import OMAStatements.S_mo_294944
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_294944.main := by
  refine ⟨?_, ?_⟩
  · intro ℓ Y U _ jShriek kStar
    refine ⟨?_, ?_, ?_⟩
    · intro f g h
      funext y
      have h1 := congrFun h y.1
      have hy : y.1 ∈ U := y.2
      simpa [jShriek, hy] using h1
    · intro g
      refine ⟨fun y => if hy : y ∈ U then 0 else g ⟨y, hy⟩, ?_⟩
      funext y
      have hy : y.1 ∉ U := y.2
      simp [kStar, hy]
    · ext h
      rw [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨g, rfl⟩
        funext y
        have hy : y.1 ∉ U := y.2
        simp [kStar, jShriek, hy]
      · intro hk
        refine ⟨fun y => h y.1, ?_⟩
        funext y
        by_cases hy : y ∈ U
        · simp [jShriek, hy]
        · have h1 : h y = 0 := congrFun hk ⟨y, hy⟩
          simp [jShriek, hy, h1]
  · intro R _ HX HY HU HcX HcU _ _ _ _ _ _ _ _ _ _ fStar iStar jStar iShriek jShriek pushI pairX pairU h1 h2 h3
    subst h1 h2
    exact ⟨fun α β => h3 _ _, fun β γ => h3 _ _⟩
