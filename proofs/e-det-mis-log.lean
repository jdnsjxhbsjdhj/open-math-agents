import OMAStatements.S_e_det_mis_log

open OMA.S_e_det_mis_log

private theorem colorMIS_supp {n c : Nat} (G : SGraph n) (col : Fin n → Fin c) :
    ∀ (k : Nat) (v : Fin n), colorMIS G col k v = true → (col v).1 < k
  | 0, v, h => by simp [colorMIS] at h
  | k + 1, v, h => by
    simp only [colorMIS] at h
    by_cases hcv : (col v).1 = k
    · omega
    · rw [if_neg hcv] at h
      have ih := colorMIS_supp G col k v h
      omega

private theorem colorMIS_step_mono {n c : Nat} (G : SGraph n) (col : Fin n → Fin c)
    (k : Nat) (v : Fin n) (h : colorMIS G col k v = true) :
    colorMIS G col (k + 1) v = true := by
  have hlt := colorMIS_supp G col k v h
  simp only [colorMIS]
  rw [if_neg (by omega)]
  exact h

private theorem colorMIS_mono_le {n c : Nat} (G : SGraph n) (col : Fin n → Fin c)
    {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) (v : Fin n) (h : colorMIS G col k₁ v = true) :
    colorMIS G col k₂ v = true := by
  induction k₂ with
  | zero =>
    have hk : k₁ = 0 := by omega
    subst hk; exact h
  | succ m ih =>
    by_cases hkm : k₁ ≤ m
    · exact colorMIS_step_mono G col m v (ih hkm)
    · have hk : k₁ = m + 1 := by omega
      subst hk; exact h

private theorem colorMIS_isIS {n c : Nat} (G : SGraph n) (col : Fin n → Fin c)
    (hcol : isProperColoring G col) : ∀ k : Nat, isIS G (colorMIS G col k)
  | 0 => by
    intro u v hu _
    simp [colorMIS] at hu
  | k + 1 => by
    have ih := colorMIS_isIS G col hcol k
    intro u v hu hv
    simp only [colorMIS] at hu hv
    by_cases hcu : (col u).1 = k <;> by_cases hcv : (col v).1 = k
    · cases hadj : G.adj u v
      · rfl
      · exact False.elim (hcol u v hadj (Fin.ext (by omega)))
    · rw [if_pos hcu] at hu
      rw [if_neg hcv] at hv
      cases hadj : G.adj u v
      · rfl
      · exfalso
        have hany : (List.finRange n |>.any fun w => colorMIS G col k w && G.adj u w) = true := by
          rw [List.any_eq_true]
          exact ⟨v, List.mem_finRange v, by rw [hv, hadj]; rfl⟩
        rw [hany] at hu
        simp at hu
    · rw [if_neg hcu] at hu
      rw [if_pos hcv] at hv
      cases hadj : G.adj u v
      · rfl
      · exfalso
        have hadj' : G.adj v u = true := by rw [G.symm v u]; exact hadj
        have hany : (List.finRange n |>.any fun w => colorMIS G col k w && G.adj v w) = true := by
          rw [List.any_eq_true]
          exact ⟨u, List.mem_finRange u, by rw [hu, hadj']; rfl⟩
        rw [hany] at hv
        simp at hv
    · rw [if_neg hcu] at hu
      rw [if_neg hcv] at hv
      exact ih u v hu hv

private theorem colorMIS_isMIS {n c : Nat} (G : SGraph n) (col : Fin n → Fin c)
    (hcol : isProperColoring G col) : isMIS G (colorMIS G col c) := by
  refine ⟨colorMIS_isIS G col hcol c, ?_⟩
  intro v hv
  have hlt : (col v).1 < c := (col v).2
  have hfalse : colorMIS G col ((col v).1 + 1) v = false := by
    cases h : colorMIS G col ((col v).1 + 1) v
    · rfl
    · exfalso
      have hc := colorMIS_mono_le (k₁ := (col v).1 + 1) (k₂ := c) G col (by omega) v h
      rw [hc] at hv
      simp at hv
  simp only [colorMIS, ↓reduceIte] at hfalse
  have hany : (List.finRange n |>.any fun u => colorMIS G col (col v).1 u && G.adj v u) = true := by
    cases h : (List.finRange n |>.any fun u => colorMIS G col (col v).1 u && G.adj v u)
    · rw [h] at hfalse; simp at hfalse
    · rfl
  rw [List.any_eq_true] at hany
  rcases hany with ⟨u, _, hand⟩
  have hu1 : colorMIS G col (col v).1 u = true := by
    cases h1 : colorMIS G col (col v).1 u
    · rw [h1] at hand; simp at hand
    · rfl
  have hu2 : G.adj v u = true := by
    cases h2 : G.adj v u
    · rw [h2] at hand; simp at hand
    · rfl
  exact ⟨u, colorMIS_mono_le (k₁ := (col v).1) (k₂ := c) G col (by omega) u hu1, hu2⟩

theorem OMA.solution : type_of% @OMA.S_e_det_mis_log.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n c G col k v h
    exact colorMIS_supp G col k v h
  · intro n c G col k v h
    exact colorMIS_step_mono G col k v h
  · intro n c G col hcol k
    exact colorMIS_isIS G col hcol k
  · intro n c G col hcol
    exact colorMIS_isMIS G col hcol

