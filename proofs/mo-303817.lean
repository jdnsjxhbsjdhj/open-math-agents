import OMAStatements.S_mo_303817

open OMA.S_mo_303817 OMA.S_mo_303817.Surf

theorem OMA.solution : type_of% @OMA.S_mo_303817.main := by
  have unit : ∀ s : Surf, graft leaf s = s := by
    intro s; induction s <;> simp_all [graft]
  have assoc : ∀ (f g : ℕ → Surf) (s : Surf), graft g (graft f s) = graft (fun i => graft g (f i)) s := by
    intro f g s; induction s <;> simp_all [graft]
  have lv : ∀ (f : ℕ → Surf) (s : Surf), leaves (graft f s) = (leaves s).flatMap (fun i => leaves (f i)) := by
    intro f s; induction s <;> simp_all [graft, leaves]
  have gn : ∀ (f : ℕ → Surf) (s : Surf), genus (graft f s) = genus s + ((leaves s).map (fun i => genus (f i))).sum := by
    intro f s; induction s <;> simp_all [graft, leaves, genus] <;> omega
  have eu : ∀ s : Surf, euler s = 1 - 2 * (genus s : ℤ) - ((leaves s).length : ℤ) := by
    intro s
    induction s <;> simp_all [euler, leaves, genus] <;> omega
  refine ⟨unit, fun f i => rfl, assoc, lv, gn, eu, ?_⟩
  intro g n
  have real : ∀ g n : ℕ, ∃ s : Surf, genus s = g ∧ (leaves s).length = n := by
    intro g n
    have hn : ∃ s : Surf, genus s = 0 ∧ (leaves s).length = n := by
      induction n with
      | zero => exact ⟨D, rfl, rfl⟩
      | succ n ih =>
        obtain ⟨s, hs, hl⟩ := ih
        exact ⟨P (leaf 0) s, by simp [genus, hs], by simp [leaves, hl, Nat.add_comm]⟩
    induction g with
    | zero => exact hn
    | succ g ih =>
      obtain ⟨s, hs, hl⟩ := ih
      exact ⟨T s, by simp [genus, hs], by simpa [leaves] using hl⟩
  obtain ⟨s, hs, hl⟩ := real g n
  let pad : ℕ → Surf := fun k => Nat.rec s (fun _ t => P D t) k
  have size : ∀ k, sizeOf (pad k) = sizeOf s + 2 * k := by
    intro k
    induction k with
    | zero => simp [pad]
    | succ k ih =>
      have : pad (k+1) = P D (pad k) := rfl
      rw [this]; simp [ih]; omega
  refine Set.infinite_of_injective_forall_mem (f := pad) ?_ ?_
  · intro a b h
    have := congrArg sizeOf h
    rw [size, size] at this
    omega
  · intro k
    induction k with
    | zero => exact ⟨hs, hl⟩
    | succ k ih =>
      have : pad (k+1) = P D (pad k) := rfl
      simp only [Set.mem_setOf_eq] at ih ⊢
      rw [this]
      exact ⟨by simp [genus, ih.1], by simp [leaves, ih.2]⟩
