import OMAReductions.R_Erdos1174_erdos_1174_parts_ii_R1

namespace OMA.R_Erdos1174_erdos_1174_parts_ii_R1_H2_R1

-- The bound may depend on the colouring and the selected clique.
def H1 : Prop :=
  ∃ (V : Type) (E : V → V → Prop),
    (∀ x, ¬ E x x) ∧
    (∀ x y, E x y → E y x) ∧
    (∀ S : Set V, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → E x y) → S.Countable) ∧
    ∀ c : V → V → ℕ, (∀ x y, c x y = c y x) →
      ∃ f : ℕ → V, Function.Injective f ∧
        (∀ i j, i ≠ j → E (f i) (f j)) ∧
        ∃ b : ℕ, ∀ i j, i ≠ j → c (f i) (f j) ≤ b

-- Binary infinite Ramsey theorem on the natural numbers.
def H2 : Prop :=
  ∀ R : ℕ → ℕ → Prop, (∀ i j, R i j → R j i) →
    ∃ g : ℕ → ℕ, Function.Injective g ∧
      ((∀ i j, i ≠ j → R (g i) (g j)) ∨
       (∀ i j, i ≠ j → ¬ R (g i) (g j)))

theorem main : H1 → H2 → OMA.R_Erdos1174_erdos_1174_parts_ii_R1.H2 := by
  rintro ⟨V, E, irr, sym, small, bounded⟩ ramsey
  refine ⟨V, E, irr, sym, small, ?_⟩
  intro c hc
  obtain ⟨f, inj, edges, b, bound⟩ := bounded c hc
  induction b generalizing f with
  | zero =>
    exact ⟨f, inj, edges, 0, fun i j h => Nat.eq_zero_of_le_zero (bound i j h)⟩
  | succ b ih =>
    obtain ⟨g, gi, yes | no⟩ := ramsey (fun i j => c (f i) (f j) = b + 1)
      (fun i j h => (hc (f j) (f i)).trans h)
    · exact ⟨f ∘ g, inj.comp gi, fun i j h => edges _ _ (gi.ne h), b + 1, yes⟩
    · refine ih (f ∘ g) (inj.comp gi) (fun i j h => edges _ _ (gi.ne h)) ?_
      intro i j h
      exact Nat.le_of_lt_succ (lt_of_le_of_ne (bound _ _ (gi.ne h)) (no i j h))

end OMA.R_Erdos1174_erdos_1174_parts_ii_R1_H2_R1
