import OMAStatements.S_mo_491702

theorem OMA.solution : type_of% @OMA.S_mo_491702.main := by
  have sq (p : ℕ) (hp : p.Prime) (h : 5 ≤ p) : p ^ 2 % 24 = 1 := by
    have h2 : ¬ 2 ∣ p := fun hc => absurd ((Nat.dvd_prime hp).mp hc) (by omega)
    have h3 : ¬ 3 ∣ p := fun hc => absurd ((Nat.dvd_prime hp).mp hc) (by omega)
    have table : ∀ r : Fin 24, ¬ 2 ∣ r.val → ¬ 3 ∣ r.val → r.val^2 % 24 = 1 := by decide
    rw [Nat.pow_mod]
    exact table ⟨p%24,by omega⟩ (by dsimp; omega) (by dsimp; omega)
  have sums {s d : ℕ} (f : Fin s → ℕ) (h : ∀ i, f i ≡ 1 [MOD d]) :
      (∑ i, f i) % d = s % d := by
    suffices q : ∀ t : Finset (Fin s), ∑ i ∈ t, f i ≡ t.card [MOD d] by
      simpa [Nat.ModEq] using q Finset.univ
    intro t
    induction t using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.add_comm t.card]
      exact (h i).add ih
  refine ⟨sq, ?_, ?_, ?_⟩
  · intro s p h
    exact sums (fun i => p i ^ 2) (fun i => sq _ (h i).1 (h i).2)
  · intro s k p h
    apply sums
    intro i
    have a : p i ≡ 1 [MOD 2] := (h i).1.eq_two_or_odd.resolve_left (by have := (h i).2; omega)
    simpa using a.pow k
  · rintro s _ ⟨k,rfl⟩ p h
    apply sums
    intro i
    rw [pow_mul]
    have q := sq _ (h i).1 (h i).2
    have a : p i ^ 2 ≡ 1 [MOD 3] := by unfold Nat.ModEq; omega
    simpa using a.pow k
