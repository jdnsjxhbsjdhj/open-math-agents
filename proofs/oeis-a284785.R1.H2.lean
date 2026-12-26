import OMAReductions.R_oeis_a284785_R1

private theorem stopRun {f : ℕ → ℕ} (hf : OMA.S_oeis_a284785.Valid f) {p : ℕ} (hp : p.Prime) :
    ∀ i, p ∣ f i → p ∣ f (i+1) → ¬ p ∣ f (i+2)
  | 0, h, _ => (hf.2.2 p hp 0 h (.inl rfl)).2
  | i+1, h, j => (hf.2.2 p hp _ h (.inr fun o => stopRun hf hp i o h j)).2

theorem OMA.solution : OMA.R_oeis_a284785_R1.H2 := by
  classical
  intro greedy f hf E hE even
  by_contra miss
  have pos := hf.1.1
  have h := hf.1.2.1.nat_tendsto_atTop
  obtain ⟨N,high⟩ := Filter.eventually_atTop.1 (h.eventually_gt_atTop E)
  generalize hB : (Finset.range N.succ).sup f + E + 2 = B
  have large : ∃ j p : ℕ, p.Prime ∧ B < p ∧ p ∣ f j := by
    by_contra no
    obtain ⟨q,hq,pq⟩ := Nat.exists_infinite_primes (B+1)
    obtain ⟨i,hi⟩ := Filter.eventually_atTop.1 (h.eventually_gt_atTop (q * B.factorial))
    refine (hi _ i.le_succ).not_ge ((greedy f hf i (q * (f (i+1)).gcd B.factorial)
      (Nat.mul_pos pq.pos (Nat.gcd_pos_of_pos_left _ (pos _)))
      (fun j _ e => no ⟨j,q,pq,by omega,e ▸ dvd_mul_right _ _⟩) fun p pp dp => ?_).trans
      (Nat.mul_le_mul_left q (Nat.gcd_le_right _ B.factorial_pos)))
    have := not_lt.1 fun h => no ⟨i,p,pp,h,dp⟩
    rw [((Nat.coprime_primes pp pq).2 (by omega)).dvd_mul_left, Nat.dvd_gcd_iff,
      and_iff_left (Nat.dvd_factorial pp.pos this)]
  obtain ⟨p,hp,bp,dp⟩ := Nat.find_spec large
  have early k (h : k < Nat.find large) : ¬ p ∣ f k := fun d => Nat.find_min large h ⟨p,hp,bp,d⟩
  have lateJ : N < Nat.find large := not_le.1 fun l => by
    have := Finset.le_sup (f := f) (Finset.mem_range_succ_iff.2 l)
    have := Nat.le_of_dvd (pos _) dp
    omega
  obtain ⟨i,e⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt lateJ)
  rw [e] at dp lateJ early
  have fresh := early i (by omega)
  have pair : p ∣ f (i+2) ∧ ¬ p ∣ f (i+3) := hf.1.2.2 p hp (i+1) dp (.inr fresh)
  have iii q (hq : q.Prime) (d1 : q ∣ f (i+1)) (d2 : q ∣ f (i+2)) : q = p :=
    (hq.dvd_mul.1 (le_antisymm
      (greedy f hf i _ (Nat.mul_pos hp.pos (Nat.gcd_pos_of_pos_left _ (pos _)))
        (fun k l e => early k (by omega) (e ▸ dvd_mul_right _ _)) fun q hq dq => by
        rw [((Nat.coprime_primes hq hp).2 fun e => fresh (e ▸ dq)).dvd_mul_left, Nat.dvd_gcd_iff,
          and_iff_left dq])
      (Nat.le_of_dvd (pos _) (Nat.Coprime.mul_dvd_of_dvd_of_dvd
        (hp.coprime_iff_not_dvd.2 fun d => fresh (d.trans (Nat.gcd_dvd_right _ _))) dp
        (Nat.gcd_dvd_left _ _))) ▸ d1)).elim (Nat.prime_dvd_prime_iff_eq hq hp).1 fun h =>
      (stopRun hf.1 hq i (h.trans (Nat.gcd_dvd_right _ _)) (h.trans (Nat.gcd_dvd_left _ _)) d2).elim
  have G u (hu : p ∣ u) (h1 : f (i+1) ≠ u) (h2 : ∀ q, q.Prime → q ∣ f (i+1) → q ∣ u → q = p) :
      0 < u → f (i+2) ≤ u := fun h3 =>
    greedy f hf (i+1) u h3 (fun k l e => l.lt_or_eq.elim (fun l => early k l (e ▸ hu))
      fun l => h1 (l ▸ e)) fun q hq dq => ⟨fun d => h2 q hq dq d ▸ pair.1, fun d => iii q hq dq d ▸ hu⟩
  have le : f (i+2) ≤ 2 * p := if one : f (i+1) = p then
      G _ (dvd_mul_left _ _) (by omega) (fun q hq dq _ => (Nat.prime_dvd_prime_iff_eq hq hp).1 (one ▸ dq))
        (by omega)
    else (G _ dvd_rfl one (fun q hq _ => (Nat.prime_dvd_prime_iff_eq hq hp).1) hp.pos).trans (by omega)
  refine (high (i+3) (by omega)).not_ge (greedy f hf (i+2) E hE (fun k _ e => miss ⟨k,e⟩) fun q hq dq => ?_)
  rcases eq_or_ne q p with rfl | ne
  · exact iff_of_false (Nat.not_dvd_of_pos_of_lt hE (by omega)) pair.2
  · have := Nat.le_of_dvd (pos _)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hq).2 ne.symm) pair.1 dq)
    exact iff_of_true ((show q = 2 by nlinarith [hq.two_le]) ▸ even)
      (hf.1.2.2 q hq (i+2) dq (.inr fun d => ne (iii q hq d dq))).1
