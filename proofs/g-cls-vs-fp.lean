import OMAStatements.S_g_cls_vs_fp

open OMA.S_g_cls_vs_fp

private theorem pls_mono {α : Type} (p : α → Nat) (next : α → α)
    (hpls : isPLS p next) : ∀ (k : Nat) (x : α), p (iter next k x) ≤ p x
  | 0, _ => Nat.le_refl _
  | k + 1, x => by
    simp only [iter]
    rcases hpls x with hfix | hlt
    · rw [hfix]
      exact pls_mono p next hpls k x
    · have ih := pls_mono p next hpls k (next x)
      omega

private theorem localOpt_iter {α : Type} (next : α → α) (x : α)
    (hopt : isLocalOpt next x) : ∀ k : Nat, iter next k x = x
  | 0 => rfl
  | k + 1 => by
    simp only [iter]
    rw [hopt]
    exact localOpt_iter next x hopt k

private theorem pls_term_aux {α : Type} (p : α → Nat) (next : α → α)
    (hpls : isPLS p next) : ∀ (n : Nat) (x : α), p x ≤ n →
      ∃ k ≤ p x, isLocalOpt next (iter next k x)
  | 0, x, hpx => by
    rcases hpls x with hfix | hlt
    · exact ⟨0, Nat.zero_le _, hfix⟩
    · omega
  | n + 1, x, hpx => by
    rcases hpls x with hfix | hlt
    · exact ⟨0, Nat.zero_le _, hfix⟩
    · have ⟨k, hk, hloc⟩ := pls_term_aux p next hpls n (next x) (by omega)
      exact ⟨k + 1, by omega, hloc⟩

theorem OMA.solution : type_of% @OMA.S_g_cls_vs_fp.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α p next hpls k x
    exact pls_mono p next hpls k x
  · intro α next x hopt k
    exact localOpt_iter next x hopt k
  · intro α p next hpls x
    exact pls_term_aux p next hpls (p x) x (Nat.le_refl _)
  · intro α p next isSink hpls hsink x
    have ⟨k, hk, hloc⟩ := pls_term_aux p next hpls (p x) x (Nat.le_refl _)
    exact ⟨k, hk, hsink _ hloc⟩

