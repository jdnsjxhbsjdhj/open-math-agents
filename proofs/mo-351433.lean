import OMAStatements.S_mo_351433

theorem OMA.solution : type_of% @OMA.S_mo_351433.main := by
  have shift (W : Multiset ℤ) (j : ℤ) :
      (W.map (fun k ↦ k + j)).sum = W.sum + (W.card : ℤ) * j := by
    induction W using Multiset.induction_on with
    | empty => simp
    | cons a W ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
        Nat.cast_one, ih]
      ring
  have neg (W : Multiset ℤ) : (W.map Neg.neg).sum = -W.sum := by
    induction W using Multiset.induction_on with
    | empty => simp
    | cons a W ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih]
      ring
  refine ⟨fun W j ↦ ⟨shift W j, Multiset.card_map _ W⟩, neg, ?_, ?_⟩
  · intro W₁ W₂
    induction W₁ using Multiset.induction_on with
    | empty => simp
    | cons a W₁ ih =>
      simp only [Multiset.cons_bind, Multiset.sum_add, Multiset.sum_cons, Multiset.card_cons,
        Nat.cast_add, Nat.cast_one, ih]
      rw [show (fun b : ℤ ↦ a + b) = (fun b : ℤ ↦ b + a) from
        funext (fun b ↦ add_comm a b), shift]
      ring
  · intro W i h
    have hsum : (W.map (fun k ↦ i - k)).sum = -W.sum + (W.card : ℤ) * i := by
      calc
        _ = ((W.map Neg.neg).map (fun k ↦ k + i)).sum := by
          rw [Multiset.map_map]
          simp only [Function.comp_def, sub_eq_add_neg, add_comm i]
        _ = _ := by rw [shift, neg, Multiset.card_map]
    rw [h] at hsum
    linarith
