import OMAStatements.S_b2_tcs_6588

open OMA.S_b2_tcs_6588

private theorem reach_mono {n : Nat} {F₁ F₂ : List (Arc n)}
    (hsub : ∀ e ∈ F₁, e ∈ F₂) {u v : Fin n} (hr : Reach F₁ u v) : Reach F₂ u v := by
  induction hr with
  | refl u => exact Reach.refl u
  | step e he hs hd _ ih => exact Reach.step e (hsub e he) hs hd ih

private theorem arcCost_append {n : Nat} : ∀ (F₁ F₂ : List (Arc n)),
    arcCost (F₁ ++ F₂) = arcCost F₁ + arcCost F₂
  | [], F₂ => by simp [arcCost]
  | e :: es, F₂ => by
    simp only [List.cons_append, arcCost, arcCost_append es F₂, Nat.add_assoc]

private theorem mem_unionPaths_of_mem {n : Nat} :
    ∀ (T : List (Fin n)) (P : Fin n → List (Arc n)) (t : Fin n) (e : Arc n),
      t ∈ T → e ∈ P t → e ∈ unionPaths T P
  | [], _, _, _, ht, _ => by cases ht
  | t' :: ts, P, t, e, ht, he => by
    simp only [unionPaths, List.mem_append]
    rcases List.mem_cons.mp ht with rfl | hts
    · exact Or.inl he
    · exact Or.inr (mem_unionPaths_of_mem ts P t e hts he)

private theorem mem_of_mem_unionPaths {n : Nat} :
    ∀ (T : List (Fin n)) (P : Fin n → List (Arc n)) (e : Arc n),
      e ∈ unionPaths T P → ∃ t ∈ T, e ∈ P t
  | [], _, _, he => by cases he
  | t' :: ts, P, e, he => by
    simp only [unionPaths, List.mem_append] at he
    rcases he with h1 | h2
    · exact ⟨t', List.mem_cons_self, h1⟩
    · rcases mem_of_mem_unionPaths ts P e h2 with ⟨t, ht, hpt⟩
      exact ⟨t, List.mem_cons_of_mem t' ht, hpt⟩

private theorem arcCost_unionPaths_le {n : Nat} :
    ∀ (T : List (Fin n)) (P : Fin n → List (Arc n)) (opt : Nat),
      (∀ t ∈ T, arcCost (P t) ≤ opt) →
      arcCost (unionPaths T P) ≤ T.length * opt
  | [], _, _, _ => by simp [unionPaths, arcCost]
  | t :: ts, P, opt, h => by
    simp only [unionPaths, List.length_cons]
    rw [arcCost_append, Nat.succ_mul]
    have h1 := h t List.mem_cons_self
    have h2 := arcCost_unionPaths_le ts P opt (fun t' ht' => h t' (List.mem_cons_of_mem t ht'))
    omega

theorem OMA.solution : type_of% @OMA.S_b2_tcs_6588.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n F₁ F₂ u v hsub hr
    exact reach_mono hsub hr
  · intro n F₁ F₂
    exact arcCost_append F₁ F₂
  · intro n I P hsub hreach
    refine ⟨?_, ?_⟩
    · intro e he
      rcases mem_of_mem_unionPaths I.terminals P e he with ⟨t, ht, hpt⟩
      exact hsub t ht e hpt
    · intro t ht
      exact reach_mono (fun e he => mem_unionPaths_of_mem I.terminals P t e ht he) (hreach t ht)
  · intro n T P opt h
    exact arcCost_unionPaths_le T P opt h
  · intro n I t P opt hterm hsub hreach hcost
    refine ⟨⟨hsub, ?_⟩, hcost⟩
    intro t' ht'
    rw [hterm] at ht'
    have hEq : t' = t := by simpa using ht'
    subst hEq
    exact hreach

