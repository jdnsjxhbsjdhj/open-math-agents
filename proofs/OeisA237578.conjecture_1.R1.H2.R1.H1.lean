import OMAReductions.R_OeisA237578_conjecture_1_R1_H2_R1

-- Step OeisA237578.conjecture_1.R1.H2.R1.H1: hypothesis H1 of reduction OeisA237578.conjecture_1.R1.H2.R1
-- Credit: @MonMothma1ABY
-- H1 := ∀ n : ℕ, 2000 < n → n = 2001 → 0 < OeisA237578.a n

-- Zhi-Wei Sun's table records a(2001) = 153. One positive summand suffices.
-- Source: https://oeis.org/A237578/b237578.txt
private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
   67, 71, 73, 79, 83, 89, 97]

private theorem smallPrimes_spec : ∀ p : Fin 101, p.val ∈ smallPrimes ↔ p.val.Prime := by
  decide +kernel

private def passes (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes.all fun p => p == n || n % p != 0

private theorem passes_iff (n : ℕ) (hn : n < 10006) : passes n = true ↔ n.Prime := by
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hp
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hp
    have hl : n.minFac < 101 := by
      by_contra! hge
      nlinarith
    have hm : n.minFac ∈ smallPrimes :=
      (smallPrimes_spec ⟨n.minFac,hl⟩).mpr (Nat.minFac_prime (by change n ≠ 1; omega))
    exact (h _ hm).elim (Nat.not_prime_iff_minFac_lt h2 |>.mp hp).ne
      (fun hd => hd (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n)))
  · intro hp
    refine ⟨hp.two_le, fun p h => ?_⟩
    have hgt : 1 < p := by
      by_contra! hle
      have := (smallPrimes_spec ⟨p, by omega⟩).mp h
      exact this.one_lt.not_ge hle
    by_cases hd : p ∣ n
    · exact Or.inl ((Nat.prime_def.mp hp).2 _ hd |>.resolve_left (by omega))
    · exact Or.inr (fun he => hd (Nat.dvd_iff_mod_eq_zero.mpr he))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4500000 in
private theorem count10005 : Nat.primeCounting 10005 = 1229 := by
  have check : Nat.count (fun k => passes k = true) 10006 = 1229 := by decide +kernel
  change Nat.count Nat.Prime 10006 = 1229
  rw [Nat.count_eq_card_filter_range] at check ⊢
  rw [Finset.filter_congr (p := Nat.Prime) (q := fun k => passes k = true)
    (fun k hk => (passes_iff k (Finset.mem_range.mp hk)).symm)]
  exact check

theorem OMA.solution : OMA.R_OeisA237578_conjecture_1_R1_H2_R1.H1 := by
  rintro _ _ rfl
  unfold OeisA237578.a
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, Finset.mem_Ico.mpr ⟨by decide, by decide⟩, ?_⟩
  have hp : (Nat.primeCounting (5 * 2001)).Prime := by
    change (Nat.primeCounting 10005).Prime
    rw [count10005]
    exact (passes_iff 1229 (by decide)).mp (by decide +kernel)
  rw [if_pos hp]
  exact Nat.zero_lt_one
