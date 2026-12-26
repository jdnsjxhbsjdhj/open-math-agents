import OMAStatements.S_mo_187356

open OMA.S_mo_187356

namespace OMA.P187356

open Classical

section Finite

variable {S : Type} (mv : S → S → Prop) (lost : S → Prop)

theorem winIn_succ (n : ℕ) (s : S) :
    WinIn mv lost (n + 1) s ↔
      ∃ t, mv s t ∧ (lost t ∨ ((∃ u, mv t u) ∧ ∀ u, mv t u → WinIn mv lost n u)) := Iff.rfl

theorem winIn_mono : ∀ (n : ℕ) (s : S), WinIn mv lost n s → WinIn mv lost (n + 1) s
  | 0, _, h => h.elim
  | n + 1, s, h => by
    obtain ⟨t, hst, h⟩ := (winIn_succ mv lost n s).1 h
    refine (winIn_succ mv lost (n + 1) s).2 ⟨t, hst, ?_⟩
    rcases h with h | ⟨hu, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨hu, fun u hu' => winIn_mono n u (h u hu')⟩

theorem winIn_le {m n : ℕ} (hmn : m ≤ n) (s : S) (h : WinIn mv lost m s) : WinIn mv lost n s := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact winIn_mono mv lost _ s ih

theorem winIn_wins : ∀ (n : ℕ) (s : S), WinIn mv lost n s → Wins mv lost s
  | 0, _, h => h.elim
  | n + 1, s, h => by
    obtain ⟨t, hst, h⟩ := (winIn_succ mv lost n s).1 h
    rcases h with h | ⟨hu, h⟩
    · exact Wins.mate hst h
    · exact Wins.step hst hu (fun u hu' => winIn_wins n u (h u hu'))

theorem winIn_stable (k : ℕ) (h : WinIn mv lost k = WinIn mv lost (k + 1)) :
    WinIn mv lost (k + 1) = WinIn mv lost (k + 2) := by
  funext s
  apply propext
  rw [winIn_succ, winIn_succ, h]

variable [Fintype S]

/-- The set of positions won within `n` moves. -/
noncomputable def A (n : ℕ) : Finset S := Finset.univ.filter (fun s => WinIn mv lost n s)

theorem A_sub (n : ℕ) : A mv lost n ⊆ A mv lost (n + 1) := by
  intro s hs
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  exact winIn_mono mv lost n s hs

theorem A_eq_iff (n : ℕ) : A mv lost n = A mv lost (n + 1) ↔ WinIn mv lost n = WinIn mv lost (n + 1) := by
  constructor
  · intro h
    funext s
    apply propext
    have := congrArg (fun X => s ∈ X) h
    simpa [A] using this
  · intro h
    simp only [A, h]

theorem card_grow : ∀ k : ℕ, A mv lost k ≠ A mv lost (k + 1) → k + 1 ≤ (A mv lost (k + 1)).card
  | 0, h => by
    have h0 : A mv lost 0 = ∅ := by
      unfold A
      exact Finset.filter_eq_empty_iff.2 (fun _ _ h => h)
    rw [h0] at h
    have : (A mv lost 1).Nonempty := Finset.nonempty_iff_ne_empty.2 (Ne.symm h)
    simpa using Finset.card_pos.2 this
  | k + 1, h => by
    have hk : A mv lost k ≠ A mv lost (k + 1) := by
      intro hk
      apply h
      rw [A_eq_iff] at hk ⊢
      exact winIn_stable mv lost k hk
    have ih := card_grow k hk
    have hss : A mv lost (k + 1) ⊂ A mv lost (k + 1 + 1) :=
      Finset.ssubset_iff_subset_ne.2 ⟨A_sub mv lost (k + 1), h⟩
    have := Finset.card_lt_card hss
    omega

theorem stable_at_card :
    WinIn mv lost (Fintype.card S) = WinIn mv lost (Fintype.card S + 1) := by
  rw [← A_eq_iff]
  by_contra h
  have h1 := card_grow mv lost _ h
  have h2 : (A mv lost (Fintype.card S + 1)).card ≤ Fintype.card S := Finset.card_le_univ _
  omega

theorem wins_winIn (s : S) (h : Wins mv lost s) : WinIn mv lost (Fintype.card S) s := by
  induction h with
  | @mate s t hst ht =>
    rw [stable_at_card]
    exact (winIn_succ mv lost _ s).2 ⟨t, hst, Or.inl ht⟩
  | @step s t hst hu _ ih =>
    rw [stable_at_card]
    exact (winIn_succ mv lost _ s).2 ⟨t, hst, Or.inr ⟨hu, ih⟩⟩

end Finite

/-! ### An infinite game with a won position of value omega -/

inductive Pos : Type
  | root
  | ask
  | w (k : ℕ)
  | b (k : ℕ)

def pmv : Pos → Pos → Prop
  | Pos.root, t => t = Pos.ask
  | Pos.ask, t => ∃ k : ℕ, t = Pos.w (k + 1)
  | Pos.w 0, _ => False
  | Pos.w (k + 1), t => t = Pos.b k
  | Pos.b 0, _ => False
  | Pos.b (k + 1), t => t = Pos.w (k + 1)

def plost (t : Pos) : Prop := t = Pos.b 0

theorem w_wins : ∀ k : ℕ, Wins pmv plost (Pos.w (k + 1))
  | 0 => Wins.mate (t := Pos.b 0) (by simp [pmv]) (by simp [plost])
  | k + 1 => by
    refine Wins.step (t := Pos.b (k + 1)) (by simp [pmv]) ⟨Pos.w (k + 1), by simp [pmv]⟩ ?_
    intro u hu
    simp only [pmv] at hu
    subst hu
    exact w_wins k

theorem w_bound : ∀ (n k : ℕ), WinIn pmv plost n (Pos.w k) → k ≤ n
  | 0, _, h => h.elim
  | n + 1, k, h => by
    obtain ⟨t, hst, h⟩ := (winIn_succ pmv plost n _).1 h
    cases k with
    | zero => simp [pmv] at hst
    | succ k =>
      simp only [pmv] at hst
      subst hst
      rcases h with h | ⟨_, h⟩
      · simp only [plost, Pos.b.injEq] at h
        omega
      · cases k with
        | zero => omega
        | succ j =>
          have := w_bound n (j + 1) (h (Pos.w (j + 1)) (by simp [pmv]))
          omega

theorem root_wins : Wins pmv plost Pos.root := by
  refine Wins.step (t := Pos.ask) (by simp [pmv]) ⟨Pos.w 1, ⟨0, rfl⟩⟩ ?_
  intro u hu
  simp only [pmv] at hu
  obtain ⟨k, rfl⟩ := hu
  exact w_wins k

theorem root_unbounded (n : ℕ) : ¬ WinIn pmv plost n Pos.root := by
  intro h
  cases n with
  | zero => exact h
  | succ n =>
    obtain ⟨t, hst, h⟩ := (winIn_succ pmv plost n _).1 h
    simp only [pmv] at hst
    subst hst
    rcases h with h | ⟨_, h⟩
    · simp [plost] at h
    · have := w_bound n (n + 1) (h (Pos.w (n + 1)) ⟨n, rfl⟩)
      omega

end OMA.P187356

open OMA.P187356 in
theorem OMA.solution : type_of% @OMA.S_mo_187356.main := by
  refine ⟨?_, ⟨Pos, pmv, plost, Pos.root, root_wins, root_unbounded⟩⟩
  intro S _ mv lost s
  exact ⟨wins_winIn mv lost s, winIn_wins mv lost _ s⟩
