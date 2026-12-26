import OMAReductions.R_Erdos1174_erdos_1174_parts_ii_R1_H2_R1

open Filter

theorem OMA.solution : OMA.R_Erdos1174_erdos_1174_parts_ii_R1_H2_R1.H2 := by
  intro R sym
  let U := Filter.hyperfilter ℕ
  -- For a fixed colour, keep vertices with a large neighbourhood of that colour.
  have build (C : ℕ → ℕ → Prop) (cs : ∀ x y, C x y → C y x)
      (large : ∀ᶠ x in U, ∀ᶠ y in U, C x y) :
      ∃ g : ℕ → ℕ, Function.Injective g ∧ ∀ i j, i ≠ j → C (g i) (g j) := by
    obtain ⟨g, _, pairs⟩ := exists_seq_of_forall_finset_exists
      (fun x => ∀ᶠ y in U, C x y) (fun x y => x < y ∧ C x y) (by
        intro s hs
        refine (large.and ((eventually_all_finset s).2 ?_)).exists
        intro x hx
        exact ((eventually_gt_atTop x).filter_mono Nat.hyperfilter_le_atTop).and (hs x hx))
    have inc : StrictMono g := fun i j h => (pairs i j h).1
    refine ⟨g, inc.injective, ?_⟩
    intro i j h
    rcases lt_or_gt_of_ne h with hij | hji
    · exact (pairs i j hij).2
    · exact cs _ _ (pairs j i hji).2
  rcases U.em (fun x => ∀ᶠ y in U, R x y) with yes | no
  · obtain ⟨g, inj, edges⟩ := build R sym yes
    exact ⟨g, inj, Or.inl edges⟩
  · obtain ⟨g, inj, edges⟩ := build (fun x y => ¬ R x y)
      (fun x y h e => h (sym y x e)) (no.mono fun _ h => Ultrafilter.eventually_not.mpr h)
    exact ⟨g, inj, Or.inr edges⟩
