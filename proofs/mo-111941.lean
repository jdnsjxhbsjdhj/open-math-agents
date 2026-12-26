import OMAStatements.S_mo_111941

open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_111941.main := by
  intro A _ _ _
  dsimp only
  refine ⟨fun X dX Y dY f hX hY hf => ⟨fun n => ?_, fun n => ?_, fun n => by simp, fun n => by simp [hX (n+1)]⟩,
    fun X Y X' Y' dX dY dX' dY' f f' α β hα hβ hc => ⟨fun n => ?_, fun n => by simp, fun n => by simp⟩,
    fun X Y n => ?_, fun X Y X' Y' X'' Y'' a b c d n => ?_,
    fun X Y X' Y' dX dY dX' dY' f f' α β hf hf' hc ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
  · ext <;> simp [hX (n+1), hf (n+1), hY n]
  · ext <;> simp
  · ext <;> simp [hα (n+1), hc (n+1), hβ n]
  · ext <;> simp
  · ext <;> simp
  simp only [sub_zero] at ha hb
  refine ⟨fun n => a n ≫ f' n - f (n+1) ≫ b n, fun n => ?_, fun n => biprod.map (-a (n+1)) (b n), fun n => ?_⟩
  · have e1 : a n ≫ dX' n = α (n+1) - dX (n+1) ≫ a (n+1) := by rw [ha n]; abel
    have e2 : b n ≫ dY' n = β (n+1) - dY (n+1) ≫ b (n+1) := by rw [hb n]; abel
    have e3 : f (n+1) ≫ dY (n+1) = dX (n+1) ≫ f (n+1+1) := hf (n+1)
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.neg_comp, Category.assoc]
    rw [hf' n, reassoc_of% e1, e2]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc]
    rw [reassoc_of% e3, hc (n+1)]
    abel
  · ext <;> simp [ha (n+1), hb n] <;> abel
