import OMAStatements.S_bigfoot_bb33

open OMA.S_bigfoot_bb33

private theorem step_eq_none_iff (s : State) :
    step s = none ↔ s.b % 6 = 2 ∧ s.a = 0 := by
  unfold step
  dsimp only
  have hmod : s.b % 6 < 6 := Nat.mod_lt s.b (by omega)
  generalize hr : s.b % 6 = r at hmod ⊢
  match r with
  | 0 => simp
  | 1 => simp
  | 2 =>
    by_cases ha : s.a = 0
    · simp [ha]
    · simp [ha]
  | 3 => simp
  | 4 => simp
  | n + 5 =>
    have hn : n = 0 := by omega
    subst hn
    simp

private theorem step_validC (s s' : State) (h : step s = some s') : validC s'.c := by
  unfold step at h
  dsimp only at h
  generalize hr : s.b % 6 = r at h
  match r with
  | 0 => injection h with hs; subst hs; exact Or.inl rfl
  | 1 => injection h with hs; subst hs; exact Or.inr (Or.inl rfl)
  | 2 =>
    by_cases ha : s.a = 0
    · simp [ha] at h
    · simp [ha] at h; subst h; exact Or.inl rfl
  | 3 => injection h with hs; subst hs; exact Or.inr (Or.inr rfl)
  | 4 => injection h with hs; subst hs; exact Or.inl rfl
  | _ + 5 => injection h with hs; subst hs; exact Or.inr (Or.inl rfl)

private theorem run_validC : ∀ (t : Nat) (s : State), run t = some s → validC s.c
  | 0, s, h => by
    simp only [run] at h
    injection h with hs
    subst hs
    exact Or.inl rfl
  | t + 1, s, h => by
    simp only [run] at h
    cases hr : run t with
    | none => rw [hr] at h; cases h
    | some s0 =>
      rw [hr] at h
      exact step_validC s0 s h

private theorem step_b_pos (s s' : State) (hc : validC s.c) (h : step s = some s') :
    1 ≤ s'.b := by
  have hc2 : 2 ≤ s.c := by
    rcases hc with h1 | h2 | h3 <;> omega
  unfold step at h
  dsimp only at h
  generalize hr : s.b % 6 = r at h
  match r with
  | 0 => injection h with hs; subst hs; dsimp; omega
  | 1 => injection h with hs; subst hs; dsimp; omega
  | 2 =>
    by_cases ha : s.a = 0
    · simp [ha] at h
    · simp [ha] at h; subst h; dsimp; omega
  | 3 => injection h with hs; subst hs; dsimp; omega
  | 4 => injection h with hs; subst hs; dsimp; omega
  | _ + 5 => injection h with hs; subst hs; dsimp; omega

private theorem run_b_pos : ∀ (t : Nat) (s : State), run t = some s → 1 ≤ s.b
  | 0, s, h => by
    simp only [run] at h
    injection h with hs
    subst hs
    decide
  | t + 1, s, h => by
    simp only [run] at h
    cases hr : run t with
    | none => rw [hr] at h; cases h
    | some s0 =>
      rw [hr] at h
      exact step_b_pos s0 s (run_validC t s0 hr) h

private theorem step_b_linear (s s' : State) (hc : validC s.c) (h : step s = some s') :
    4 * s.b ≤ 3 * s'.b + 17 := by
  have hc2 : 2 ≤ s.c := by
    rcases hc with h1 | h2 | h3 <;> omega
  have hdiv : 6 * (s.b / 6) + s.b % 6 = s.b := Nat.div_add_mod s.b 6
  have hmod : s.b % 6 < 6 := Nat.mod_lt s.b (by omega)
  unfold step at h
  dsimp only at h
  generalize hr : s.b % 6 = r at hdiv hmod h
  match r with
  | 0 => injection h with hs; subst hs; dsimp; omega
  | 1 => injection h with hs; subst hs; dsimp; omega
  | 2 =>
    by_cases ha : s.a = 0
    · simp [ha] at h
    · simp [ha] at h; subst h; dsimp; omega
  | 3 => injection h with hs; subst hs; dsimp; omega
  | 4 => injection h with hs; subst hs; dsimp; omega
  | n + 5 =>
    have hn : n = 0 := by omega
    subst hn
    injection h with hs; subst hs; dsimp; omega

private theorem step_b_mono (s s' : State) (hc : validC s.c) (hb : 18 ≤ s.b)
    (h : step s = some s') : s.b + 2 ≤ s'.b := by
  have hc2 : 2 ≤ s.c := by
    rcases hc with h1 | h2 | h3 <;> omega
  have hdiv : 6 * (s.b / 6) + s.b % 6 = s.b := Nat.div_add_mod s.b 6
  have hmod : s.b % 6 < 6 := Nat.mod_lt s.b (by omega)
  unfold step at h
  dsimp only at h
  generalize hr : s.b % 6 = r at hdiv hmod h
  match r with
  | 0 => injection h with hs; subst hs; dsimp; omega
  | 1 => injection h with hs; subst hs; dsimp; omega
  | 2 =>
    by_cases ha : s.a = 0
    · simp [ha] at h
    · simp [ha] at h; subst h; dsimp; omega
  | 3 => injection h with hs; subst hs; dsimp; omega
  | 4 => injection h with hs; subst hs; dsimp; omega
  | n + 5 =>
    have hn : n = 0 := by omega
    subst hn
    injection h with hs; subst hs; dsimp; omega

private theorem step_a_lip (s s' : State) (h : step s = some s') : s.a ≤ s'.a + 1 := by
  unfold step at h
  dsimp only at h
  generalize hr : s.b % 6 = r at h
  match r with
  | 0 => injection h with hs; subst hs; dsimp; omega
  | 1 => injection h with hs; subst hs; dsimp; omega
  | 2 =>
    by_cases ha : s.a = 0
    · simp [ha] at h
    · simp [ha] at h; subst h; dsimp; omega
  | 3 => injection h with hs; subst hs; dsimp; omega
  | 4 => injection h with hs; subst hs; dsimp; omega
  | _ + 5 => injection h with hs; subst hs; dsimp; omega

private theorem run_a_lip : ∀ (t : Nat) (s : State), run t = some s → 2 ≤ s.a + t
  | 0, s, h => by
    simp only [run] at h
    injection h with hs
    subst hs
    decide
  | t + 1, s, h => by
    simp only [run] at h
    cases hr : run t with
    | none => rw [hr] at h; cases h
    | some s0 =>
      rw [hr] at h
      have ih := run_a_lip t s0 hr
      have hlip := step_a_lip s0 s h
      omega

private theorem run_six : run 6 = some ⟨3, 18, 3⟩ := by decide

private theorem run_b_ge_18 : ∀ (t : Nat) (s : State), 6 ≤ t → run t = some s → 18 ≤ s.b
  | 0, _, ht, _ => by omega
  | t + 1, s, ht, h => by
    by_cases h6 : t + 1 = 6
    · rw [h6, run_six] at h
      injection h with hs
      subst hs
      decide
    · simp only [run] at h
      cases hr : run t with
      | none => rw [hr] at h; cases h
      | some s0 =>
        rw [hr] at h
        have ih := run_b_ge_18 t s0 (by omega) hr
        have hstep := step_b_mono s0 s (run_validC t s0 hr) ih h
        omega

private theorem run_le_24_isSome : ∀ t : Nat, t ≤ 24 → (run t).isSome = true := by
  have h25 : ∀ i : Fin 25, (run i.1).isSome = true := by decide
  intro t ht
  exact h25 ⟨t, by omega⟩

theorem OMA.solution : type_of% @OMA.S_bigfoot_bb33.main :=
  ⟨step_eq_none_iff, run_validC, run_b_pos, step_b_linear, step_b_mono,
   run_a_lip, run_six, run_b_ge_18, run_le_24_isSome⟩

