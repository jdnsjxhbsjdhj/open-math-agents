import OMAReductions.R_Erdos322_erdos_322_R1_H2_R2

-- Step Erdos322.erdos_322.R1.H2.R2.H1
-- Credit: @AlexZander-666
-- The box bound follows @bennybuoy's suggestion in reduction #277125.
-- Keeping the coordinates in order recovers the tuple, and their powers recover the sum.
theorem OMA.solution : OMA.R_Erdos322_erdos_322_R1_H2_R2.H1 := by
  classical
  intro k hk X
  have hk' : k ≠ 0 := by omega
  let R (n : ℕ) := (Finset.univ : Finset (Fin k → Fin (n + 1))).filter
    (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ k = n)
  let M := Nat.nthRoot k X
  let box := Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 1 M)
  let S := (Finset.Icc 1 X).sigma R
  let f : (Σ n : ℕ, Fin k → Fin (n + 1)) → Fin k → ℕ := fun p i ↦ (p.2 i : ℕ)
  have spec (p) (hp : p ∈ S) :
      (∀ i, 0 < f p i) ∧ (∑ i, f p i ^ k) = p.1 :=
    (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
  calc
    _ = S.card := (Finset.card_sigma (Finset.Icc 1 X) R).symm
    _ ≤ box.card := by
      apply Finset.card_le_card_of_injOn f
      · intro p hp
        obtain ⟨pos, sum⟩ := spec p hp
        refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ⟨pos i, ?_⟩
        apply (Nat.le_nthRoot_iff hk').mpr
        calc
          _ ≤ ∑ j, f p j ^ k :=
            Finset.single_le_sum (fun j _ ↦ Nat.zero_le (f p j ^ k)) (Finset.mem_univ i)
          _ = p.1 := sum
          _ ≤ X := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).2
      · rintro ⟨n, a⟩ ha ⟨m, b⟩ hb he
        have hnm : n = m := (spec _ ha).2.symm.trans
          ((congrArg (fun u : Fin k → ℕ ↦ ∑ i, u i ^ k) he).trans (spec _ hb).2)
        subst m
        have hab : a = b := funext fun i ↦ Fin.ext (congrFun he i)
        rw [hab]
    _ = M ^ k := by simp [box, Nat.card_Icc]
    _ ≤ X := Nat.pow_nthRoot_le_iff.mpr (Or.inl hk')
