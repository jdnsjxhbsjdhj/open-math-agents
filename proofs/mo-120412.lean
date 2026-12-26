import OMAStatements.S_mo_120412

open OMA.S_mo_120412

theorem OMA.solution : type_of% @OMA.S_mo_120412.main := by
  intro C T _ f x y
  let H := AddSubgroup.closure (Set.range (boundary f))
  constructor
  · intro h
    change y - x ∈ H
    induction h with
    | rel a b h =>
      obtain ⟨t, ht⟩ := h
      have he : b - a = boundary f t := by
        unfold boundary
        linear_combination (norm := abel) ht
      rw [he]
      exact AddSubgroup.subset_closure ⟨t, rfl⟩
    | refl a => rw [sub_self]; exact H.zero_mem
    | symm a b _ ih => rw [← neg_sub]; exact H.neg_mem ih
    | trans a b c _ _ ih ij =>
      rw [← sub_add_sub_cancel c b a]
      exact H.add_mem ij ih
  · intro h
    have aux : ∀ z ∈ H, ∀ a : C, Relation.EqvGen (Move f) a (a + z) := by
      intro z hz
      induction hz using AddSubgroup.closure_induction with
      | mem z hz =>
        obtain ⟨t, rfl⟩ := hz
        intro a
        apply Relation.EqvGen.rel
        exact ⟨t, by unfold boundary; abel⟩
      | zero => intro a; rw [add_zero]; exact .refl _
      | add u v _ _ hu hv =>
        intro a
        rw [← add_assoc]
        exact .trans _ _ _ (hu a) (hv (a + u))
      | neg u _ hu =>
        intro a
        have hh := hu (a + -u)
        rw [add_assoc, neg_add_cancel, add_zero] at hh
        exact .symm _ _ hh
    simpa using aux (y - x) h x
