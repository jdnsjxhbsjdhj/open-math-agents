import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Step mo-198749.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2: hypothesis H2 of reduction mo-198749.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1
-- Credit: @xmx-114514
-- H2 := ∀ (n : ℕ) (ta tc : ℕ → ℕ),     0 < n →     (∀ i < n, ta i < n) →     (∀ i < n, tc i < n) →     (∀ i < n, ta (ta i) = i) →     (∀ i < n, ∃ w : List Bool,       w.foldr (fun bit acc => if bit then tc acc else ta acc) 0 = i) →     let tb : ℕ → ℕ := fun y => ta (tc y)     ∃ (td tpar : ℕ → ℕ),       (∀ i < n, tpar i < n) ∧       td 0 = 0 ∧       ∀ i < n, i ≠ 0 → td (tpar i) < td i ∧ (ta (tpar i) = i ∨ tb (tpar i) = i)

theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro n a c hn ha hc haa reach
  let b (i : ℕ) := a (c i)
  let run (g : ℕ → ℕ) (w : List Bool) :=
    w.foldr (fun bit acc => if bit then g acc else a acc) 0
  have bound (w : List Bool) : run b w < n := by
    induction w with
    | nil => exact hn
    | cons bit w ih =>
      cases bit
      · exact ha _ ih
      · exact ha _ (hc _ ih)
  -- Replace each c-step by b followed by a.
  have translate (w : List Bool) : ∃ v, run b v = run c w := by
    induction w with
    | nil => exact ⟨[], rfl⟩
    | cons bit w ih =>
      obtain ⟨v, hv⟩ := ih
      cases bit
      · exact ⟨false :: v, congrArg a hv⟩
      · refine ⟨false :: true :: v, ?_⟩
        change a (a (c (run b v))) = c (run c w)
        rw [haa _ (hc _ (bound v)), hv]
  let lengths (i : ℕ) := {k : ℕ | ∃ w : List Bool, run b w = i ∧ w.length = k}
  let depth (i : ℕ) := sInf (lengths i)
  have root : depth 0 = 0 :=
    Nat.eq_zero_of_le_zero (Nat.sInf_le (s := lengths 0) ⟨[], rfl, rfl⟩)
  -- Deleting the outer letter of a shortest word gives a parent.
  have parent (i : ℕ) : ∃ p, p < n ∧
      (i < n → i ≠ 0 → depth p < depth i ∧ (a p = i ∨ b p = i)) := by
    by_cases h : i < n ∧ i ≠ 0
    · obtain ⟨w, hw⟩ := reach i h.1
      obtain ⟨v, hv⟩ := translate w
      have ex : (lengths i).Nonempty := ⟨v.length, v, hv.trans hw, rfl⟩
      obtain ⟨u, hu, hlen⟩ := Nat.sInf_mem ex
      cases u with
      | nil => exact (h.2 hu.symm).elim
      | cons bit u =>
        refine ⟨run b u, bound u, fun _ _ => ⟨?_, ?_⟩⟩
        · have le : depth (run b u) ≤ u.length :=
            Nat.sInf_le (s := lengths (run b u)) ⟨u, rfl, rfl⟩
          change u.length + 1 = depth i at hlen
          omega
        · cases bit
          · exact Or.inl hu
          · exact Or.inr hu
    · exact ⟨0, hn, fun hi hi0 => (h ⟨hi, hi0⟩).elim⟩
  choose par hp step using parent
  exact ⟨depth, par, fun i _ => hp i, root, step⟩
