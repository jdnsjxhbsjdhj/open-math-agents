import OMAStatements.S_mo_364650

open OMA.S_mo_364650

theorem OMA.solution : type_of% @OMA.S_mo_364650.main := by
  have vanish (z : ℕ → ℤ) (h : ∀ n, D z n = 0) (n : ℕ) : z n = 0 := by
    suffices ∀ k : ℕ, ∀ i, (z i).natAbs ≤ k → z i = 0 from this _ n le_rfl
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      have e := h i
      unfold D at e
      have t := ih (i+1) (by omega)
      omega
  have localSol (m : ℕ) : ∃ x : ℕ → ℤ, ∀ n < m, D x n = 1 := by
    induction m with
    | zero => exact ⟨fun _ => 0, fun n hn => by omega⟩
    | succ m ih =>
      obtain ⟨x,hx⟩ := ih
      refine ⟨fun n => Nat.casesOn n (1 + 3*x 0) x, ?_⟩
      intro n hn
      cases n with
      | zero => change 1 + 3*x 0 - 3*x 0 = 1; omega
      | succ n => exact hx n (by omega)
  refine ⟨fun _ => -1, fun _ => 1, fun _ => by rfl, ?_, localSol, ?_, ?_⟩
  · rintro ⟨x,hx⟩
    have hz := vanish (fun n => 2*x n + 1) (by
      intro n
      have e := hx n
      simp only [D] at e ⊢
      omega) 0
    omega
  · intro m
    obtain ⟨x,hx⟩ := localSol m
    refine ⟨fun n => 2*x n + 1, fun n => by change (2*x n+1)%2 = (-1 : ℤ)%2; omega, ?_⟩
    intro n hn
    have e := hx n hn
    simp only [D] at e ⊢
    omega
  · rintro ⟨z,hz,h⟩
    have := hz 0
    rw [vanish z h 0] at this
    exact (by decide : ¬ (0 : ℤ)%2 = (-1 : ℤ)%2) this
