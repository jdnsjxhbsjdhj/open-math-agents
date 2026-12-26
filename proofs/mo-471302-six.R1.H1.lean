import OMAReductions.R_mo_471302_six_R1

-- Step mo-471302-six.R1.H1: hypothesis H1 of reduction mo-471302-six.R1
-- Credit: @SkylerIreland
-- H1 := ¬ CanForceWin 6 (fun _ => ∅) false true
-- Strategy stealing: Black plays a spare stone, then answers as the assumed winning White strategy
-- would in a virtual game without it, replacing the spare whenever that strategy asks for its cell.
-- Both players would then complete six in a row first in the same play, which is impossible.

namespace OMA.Steal_mo_471302_six

open OMA.S_mo_471302_six (Cell HasLine turn vacantInOpening stonesAfter CanForceWin)

/-- A cell outside the list `h`. -/
noncomputable def fresh (h : List Cell) : Cell := (Infinite.exists_notMem_finset h.toFinset).choose

variable (σ : List Cell → Cell)

/-- After `t + 1` real moves: the real history, and the history of the `t` moves of the virtual
game in which the real Black answers as the second player with `σ` (the real White's moves are
the virtual Black's moves, shifted by one). -/
noncomputable def P : ℕ → List Cell × List Cell
  | 0 => ([fresh []], [])
  | t + 1 =>
    let c := σ (if t % 2 = 0 then (P t).1 else (P t).2)
    ((P t).1.concat (if c ∈ (P t).1 then fresh (P t).1 else c), (P t).2.concat c)

/-- The virtual move number `t`. -/
noncomputable def vm (t : ℕ) : Cell := σ (if t % 2 = 0 then (P σ t).1 else (P σ t).2)

/-- The real move number `t`. -/
noncomputable def mv : ℕ → Cell
  | 0 => fresh []
  | t + 1 => if vm σ t ∈ (P σ t).1 then fresh (P σ t).1 else vm σ t

lemma P_succ (t : ℕ) : P σ (t + 1) = ((P σ t).1.concat (mv σ (t + 1)), (P σ t).2.concat (vm σ t)) :=
  rfl

lemma hist (t : ℕ) : (P σ t).1 = List.ofFn (fun j : Fin (t + 1) => mv σ j) ∧
    (P σ t).2 = List.ofFn (fun j : Fin t => vm σ j) := by
  induction t with
  | zero => simp [P, mv]
  | succ t ih => simp [P_succ, ih, List.ofFn_succ_last, -List.ofFn_succ]

/-- Transport of a line between two plays along a map of the stones. -/
lemma tr {f g : ℕ → Cell} {a b : ℕ} {p q : Bool}
    (h : ∀ i < a, turn false i = p → ∃ j < b, turn false j = q ∧ g j = f i) :
    HasLine 6 (stonesAfter (fun _ => ∅) false f a p) →
      HasLine 6 (stonesAfter (fun _ => ∅) false g b q) := by
  rintro ⟨s, dx, dy, hd, hj⟩
  refine ⟨s, dx, dy, hd, fun j => ?_⟩
  have := hj j
  simp [stonesAfter] at this ⊢
  obtain ⟨i, hi, hp, e⟩ := this
  exact (h i hi hp).imp fun k ⟨hk, hq, e'⟩ => ⟨hk, hq, e'.trans e⟩

/-- Strategy stealing: the second player cannot force a win at six-in-a-row. -/
theorem white_cannot_win : ¬ CanForceWin 6 (fun _ => ∅) false true := by
  rintro ⟨σ, hlegal, hwin⟩
  have hl : ∀ h : List Cell, h.Nodup → h.length % 2 = 1 → σ h ∉ h := fun h hnd hlen =>
    (hlegal h hnd (fun _ _ => by simp [vacantInOpening]) (by simp [turn, hlen])).2
  -- the histories have no repetition, and the virtual stones are real stones
  have hinv : ∀ t, (P σ t).1.Nodup ∧ (P σ t).2.Nodup ∧ (P σ t).2 ⊆ (P σ t).1 := by
    intro t
    induction t with
    | zero => simp [P]
    | succ t ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have hc : vm σ t ∉ (P σ t).2 := by
        rw [vm]
        split_ifs with h
        · exact fun hm => hl _ h1 (by simp [(hist σ t).1]; omega) (h3 hm)
        · exact hl _ h2 (by simp [(hist σ t).2]; omega)
      simp only [P_succ, mv]
      split_ifs with hm <;> refine ⟨h1.concat ?_, h2.concat hc, by simp [h3, hm]⟩
      exacts [by simpa [fresh] using (Infinite.exists_notMem_finset (P σ t).1.toFinset).choose_spec,
        hm]
  -- the real White's moves are the virtual Black's moves
  have hm : ∀ t, t % 2 = 0 → mv σ (t + 1) = vm σ t := fun t ht => by
    rw [mv, if_neg]
    rw [vm, if_pos ht]
    exact hl _ (hinv t).1 (by simp [(hist σ t).1]; omega)
  have inj : ∀ f : ℕ → Cell, (∀ t, (List.ofFn fun j : Fin (t + 1) => f j).Nodup) → f.Injective := by
    intro f h a b e
    have := List.nodup_ofFn.1 (h (a + b))
    simpa using @this ⟨a, by omega⟩ ⟨b, by omega⟩ e
  have hvinj := inj (vm σ) fun t => (hist σ (t + 1)).2 ▸ (hinv (t + 1)).2.1
  obtain ⟨n, hWn, hBn⟩ := hwin (mv σ) (inj (mv σ) fun t => (hist σ t).1 ▸ (hinv t).1)
    (fun _ => by simp [vacantInOpening]) (by
      rintro (_ | t) hi <;> simp [turn] at hi
      rw [hm t (by omega), vm, if_pos (by omega), (hist σ t).1])
  obtain ⟨n', hVW, hVB⟩ := hwin (vm σ) hvinj (fun _ => by simp [vacantInOpening]) (by
      intro i hi
      simp [turn] at hi
      rw [vm, if_neg (by omega), (hist σ i).2])
  -- the virtual White's line is a line of the real Black
  have h1 : ¬ n' + 1 - n' % 2 < n := fun h => hBn _ h (tr (fun i hi hp => by
    simp [turn] at hp
    have : vm σ i ∈ (P σ (i + 1)).1 := (hinv _).2.2 (by simp [P_succ])
    rw [(hist σ _).1, List.mem_ofFn] at this
    obtain ⟨⟨s, hs⟩, e⟩ := this
    refine ⟨s, by omega, ?_, e⟩
    simp [turn]
    by_contra hs'
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have := hvinj ((hm t (by omega)).symm.trans e)
    omega) hVW)
  -- the real White's line is a line of the virtual Black
  have h2 : ¬ n - 1 - n % 2 < n' := fun h => hVB _ h (tr (fun i hi hp => by
    simp [turn] at hp
    obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
    exact ⟨t, by omega, by simp [turn]; omega, (hm t (by omega)).symm⟩) hWn)
  have h3 : n' ≠ 0 := by
    rintro rfl
    obtain ⟨s, dx, dy, hd, hj⟩ := hVW
    simpa [stonesAfter] using hj 0
  omega

end OMA.Steal_mo_471302_six

theorem OMA.solution : OMA.R_mo_471302_six_R1.H1 := OMA.Steal_mo_471302_six.white_cannot_win
