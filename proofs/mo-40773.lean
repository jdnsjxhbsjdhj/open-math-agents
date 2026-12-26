import OMAStatements.S_mo_40773
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_40773.main := by
  intro d₁ d₂ E hvan
  refine ⟨fun p q hgt ↦ hvan p q (by omega), ?_, ?_⟩
  · intro p q heq hne
    refine hvan p q ?_
    by_contra hle; push Not at hle
    exact hne (Prod.ext (by omega) (by omega))
  · let emb : (Fin (d₂ + 1) × Fin (d₁ + 1)) ↪ (Fin (d₁ + d₂ + 1) × Fin (d₁ + d₂ + 1)) :=
      ⟨fun pq ↦ (⟨pq.1.val, by have := pq.1.2; omega⟩, ⟨pq.2.val, by have := pq.2.2; omega⟩),
        fun a b h ↦ by
          have h1 := congrArg (fun x ↦ x.1.val) h
          have h2 := congrArg (fun x ↦ x.2.val) h
          exact Prod.ext (Fin.ext h1) (Fin.ext h2)⟩
    have hset : Finset.univ.filter (fun pq : Fin (d₁ + d₂ + 1) × Fin (d₁ + d₂ + 1) ↦
        pq.1.val ≤ d₂ ∧ pq.2.val ≤ d₁) = Finset.univ.map emb := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro ⟨ha, hb⟩
        exact ⟨(⟨a.val, by omega⟩, ⟨b.val, by omega⟩), rfl⟩
      · rintro ⟨⟨x, y⟩, heq⟩
        have h1 : x.val = a.val := congrArg (fun z ↦ z.1.val) heq
        have h2 : y.val = b.val := congrArg (fun z ↦ z.2.val) heq
        have := x.2; have := y.2
        omega
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
