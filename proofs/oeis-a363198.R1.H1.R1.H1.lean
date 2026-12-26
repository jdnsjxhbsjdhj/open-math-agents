import OMAReductions.R_oeis_a363198_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/27e49af5d5533844ff8ac2ad2115b78a694ce4c8/proofs/oeis-a363198.R1.H1.R1.H1.lean
-- A small explicit table transports all four parity patterns without repeated solving.

theorem OMA.solution : OMA.R_oeis_a363198_R1_H1_R1.H1 := by
  intro f _ N hN ho
  have p (n) (hn : N ≤ n) : f n % 2 = f (n-3) % 2 := by
    have a := ho n hn
    have c := ho (n+1) (by omega)
    rw [show n+1-1=n by omega, show n+1-2=n-1 by omega,
      show n+1-3=n-2 by omega] at c
    omega
  refine ⟨p, ?_⟩
  let b := N-3
  have h := ho N (Nat.le_refl N)
  rw [show N-1=b+2 by dsimp [b]; omega, show N-2=b+1 by dsimp [b]; omega] at h
  change ¬ 2 ∣ f (b+2) + f (b+1) + f b at h
  have g (k : ℕ) : f (b+k)%2 = f (b+k%3)%2 := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases e : k < 3
      · rw [Nat.mod_eq_of_lt e]
      · calc
          _ = f (b+(k-3))%2 := by
            have q := p (b+k) (by dsimp [b]; omega)
            rwa [show b+k-3=b+(k-3) by omega] at q
          _ = _ := by rw [ih (k-3) (by omega), show (k-3)%3=k%3 by omega]
  have v (n : ℕ) (hn : b ≤ n) : f n%2 = f (b+(n-b)%3)%2 := by
    simpa only [Nat.add_sub_of_le hn] using g (n-b)
  have tab (a : ℕ → ℕ) (h0 : f b%2 = a 0)
      (h1 : f (b+1)%2 = a 1) (h2 : f (b+2)%2 = a 2)
      (j : ℕ) (hj : j < 3) : f (b+j)%2 = a j := by
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
    · simpa only [Nat.add_zero] using h0
    · exact h1
    · exact h2
  have one (i : ℕ) (hi : i < 3)
      (e : ∀ j < 3, f (b+j)%2 = if j=i then 1 else 0) :
      ∃ r < 3, ∀ n, b ≤ n → f n%2 = if n%3=r then 1 else 0 := by
    refine ⟨(b+i)%3, by omega, fun n hn => ?_⟩
    rw [v n hn, e _ (by omega)]
    split <;> split <;> omega
  have c :
    (f b%2=1 ∧ f (b+1)%2=1 ∧ f (b+2)%2=1) ∨
    (f b%2=1 ∧ f (b+1)%2=0 ∧ f (b+2)%2=0) ∨
    (f b%2=0 ∧ f (b+1)%2=1 ∧ f (b+2)%2=0) ∨
    (f b%2=0 ∧ f (b+1)%2=0 ∧ f (b+2)%2=1) := by omega
  rcases c with ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
  · exact .inl fun n hn => (v n hn).trans (tab (fun _ => 1) h0 h1 h2 _ (by omega))
  · exact .inr (one 0 (by decide) (tab _ h0 h1 h2))
  · exact .inr (one 1 (by decide) (tab _ h0 h1 h2))
  · exact .inr (one 2 (by decide) (tab _ h0 h1 h2))
