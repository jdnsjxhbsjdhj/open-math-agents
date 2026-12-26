import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/03a88a47f1511e4483551abe94ae2fbd09e213ba/proofs/Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H1.lean
-- Shorter version of bennybuoy's independent-set cut argument.
open SimpleGraph Finset OMA.R_Erdos23_erdos_23_variants_n5_R1

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1.H1 := by
  classical
  intro G _ A T ind dis
  let N := G.neighborFinset
  let S := T ∪ A.filter (fun x => (N x ∩ T).card ≤ (N x \ T).card)
  have out (x) (hx : x ∉ A) : x ∈ S ↔ x ∈ T := by simp [S, hx]
  have dt := disjoint_left.mp dis
  refine ⟨S, ?_, ?_⟩
  · ext x
    rw [mem_sdiff]
    grind
  -- Direct every crossing edge away from A if possible, otherwise away from T.
  let F := fun x => if x ∈ A then
    (if x ∈ S then N x \ T else N x ∩ T) else N x \ (A ∪ T)
  let D := (A ∪ T).sigma F
  have orient (x y : Fin 25) : (⟨x,y⟩ : Σ _ : Fin 25, Fin 25) ∈ D ↔
      G.Adj x y ∧ ¬ (x ∈ S ↔ y ∈ S) ∧ y ∉ A ∧ (x ∈ A ∨ x ∈ T) := by
    simp only [D, mem_sigma, F, N, mem_union]
    split_ifs <;> simp only [mem_sdiff, mem_inter, mem_union, mem_neighborFinset] <;> grind
  let P := fun e : Sym2 (Fin 25) => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S)
  have count : D.card = (G.edgeFinset.filter (fun e => ¬ P e)).card := by
    apply card_bij (fun p _ => s(p.1,p.2))
    · rintro ⟨x,y⟩ h
      rw [orient] at h
      simp only [mem_filter, mem_edgeFinset, mem_edgeSet, P, same_mk]
      exact ⟨h.1, h.2.1⟩
    · rintro ⟨x,y⟩ h ⟨u,v⟩ k eq
      change s(x,y) = s(u,v) at eq
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      rw [orient] at h k
      grind
    · intro e he
      induction e using Sym2.ind with
      | h x y =>
        simp only [mem_filter, mem_edgeFinset, mem_edgeSet, P, same_mk] at he
        by_cases h : x ∈ A ∨ y ∉ A ∧ x ∈ T
        · exact ⟨⟨x,y⟩, (orient x y).mpr (by grind), rfl⟩
        exact ⟨⟨y,x⟩, (orient y x).mpr ⟨he.1.symm, by grind⟩, Sym2.eq_swap⟩
  have gain : (∑ x ∈ A, (F x).card) +
      (∑ x ∈ A, min (N x ∩ T).card (N x \ T).card) = ∑ x ∈ A, G.degree x := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have part := card_sdiff_add_card_inter (N x) T
    change _ = (N x).card
    simp only [F, S, hx, mem_union, mem_filter, dt hx, if_true, false_or, true_and]
    split <;> omega
  have rest : (∑ x ∈ T, (F x).card) = ∑ x ∈ T, (N x \ (A ∪ T)).card := by
    refine sum_congr rfl fun x hx => ?_
    simp [F, show x ∉ A from fun ha => dt ha hx]
  unfold D at count
  rw [card_sigma, sum_union dis, rest] at count
  have total := card_filter_add_card_filter_not (s := G.edgeFinset) P
  unfold N at gain count
  unfold P at total count
  omega
