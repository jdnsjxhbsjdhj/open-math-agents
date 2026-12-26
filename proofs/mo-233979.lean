import OMAStatements.S_mo_233979

open OMA.S_mo_233979

private lemma foldr_map_eq_zero {α : Type} (l : List α) (f : α → Int)
    (h : ∀ a ∈ l, f a = 0) :
    (l.map f).foldr (· + ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_233979.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n B
    cases B with
    | mk wt hodge =>
      unfold tateTwist
      simp only [Int.mul_zero, Int.sub_zero]
  · intro n B r s
    cases B with
    | mk wt hodge =>
      unfold tateTwist
      simp only
      congr 1
      · funext i
        omega
      · funext i
        omega
  · intro n A B M
    unfold isMHSMorphism tateTwist
    constructor
    · intro h i j hne
      have hij := h i j hne
      dsimp only at hij
      omega
    · intro h i j hne
      have hij := h i j hne
      dsimp only
      omega
  · intro n A B C M N hM hN i j hne
    have hcases : C.wt i ≤ A.wt j ∧ A.hodge j ≤ C.hodge i := by
      by_cases hbad : C.wt i ≤ A.wt j ∧ A.hodge j ≤ C.hodge i
      · exact hbad
      · exfalso
        have hzero : matMul M N i j = 0 := by
          unfold matMul
          refine foldr_map_eq_zero _ _ ?_
          intro k _hk
          by_cases hMk : M i k = 0
          · rw [hMk]; simp
          · by_cases hNk : N k j = 0
            · rw [hNk]; simp
            · exfalso
              have h1 := hM i k hMk
              have h2 := hN k j hNk
              apply hbad
              omega
        exact hne hzero
    exact hcases
