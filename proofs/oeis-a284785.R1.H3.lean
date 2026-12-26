import OMAReductions.R_oeis_a284785_R1

theorem stopRun {f : ℕ → ℕ} (hf : OMA.S_oeis_a284785.Valid f) {p : ℕ} (hp : p.Prime) :
    ∀ i, p ∣ f i → p ∣ f (i+1) → ¬ p ∣ f (i+2)
  | 0, h, _ => (hf.2.2 p hp 0 h (.inl rfl)).2
  | i+1, h, j => (hf.2.2 p hp _ h (.inr fun o => stopRun hf hp i o h j)).2

theorem late {f : ℕ → ℕ} (h : f.Injective) (M c : ℕ) (hc : 1 < c) :
    ∃ k ≠ 0, ∀ i, f i = c^k → M < f i ∧ M < f (i+1) := by
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.1 h.nat_tendsto_atTop (M+1)
  obtain ⟨B, hB⟩ := ((Set.finite_Iio N).image f).bddAbove
  refine ⟨B+1, by omega, fun i hi => ?_⟩
  have : N ≤ i := by
    by_contra! l
    have := hB ⟨i, l, rfl⟩
    have := Nat.lt_pow_self (n := B+1) hc
    omega
  exact ⟨hN _ this, hN _ (by omega)⟩

theorem OMA.solution : OMA.R_oeis_a284785_R1.H3 := by
  intro greedy even f hf
  have G := fun i u hu (m : u ∉ Set.range f) => greedy f hf i u hu fun j _ e => m ⟨j,e⟩
  have D (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
      (ma : a ∉ Set.range f) (mb : b ∉ Set.range f) :
      a.primeFactors ⊆ b.primeFactors := by
    intro q hq
    rw [Nat.mem_primeFactors] at hq ⊢
    obtain ⟨pq,qa,-⟩ := hq
    refine ⟨pq, ?_, hb.ne'⟩
    by_contra qb
    obtain ⟨k,k0,hk⟩ := late hf.1.2.1 (a+b) q pq.one_lt
    have pk (p : ℕ) (hp : p.Prime) (d : p ∣ q^k) : p = q :=
      (Nat.prime_dvd_prime_iff_eq hp pq).1 (hp.dvd_of_dvd_pow d)
    have miss : q^k ∉ Set.range f := by
      rintro ⟨i,hi⟩
      have := hk i hi
      by_cases d : q ∣ f (i+1)
      · have := G i a ha ma fun p pp dp => pk p pp (hi ▸ dp) ▸ iff_of_true qa d
        omega
      · have := G i b hb mb fun p pp dp => pk p pp (hi ▸ dp) ▸ iff_of_false qb d
        omega
    have := pq.two_le
    obtain ⟨t,t0,ht⟩ := late hf.1.2.1 (q^k+b+f 0) (2*q) (by omega)
    have tw : 2 ∣ (2*q)^t := dvd_pow (dvd_mul_right 2 q) t0
    obtain ⟨_|j,eq⟩ := even f hf _ (pow_pos (by omega) _) tw <;> have := ht _ eq
    · omega
    have only (p : ℕ) (hp : p.Prime) (d : p ∣ f (j+1)) : p = 2 ∨ p = q :=
      (hp.dvd_mul.1 (hp.dvd_of_dvd_pow (eq ▸ d))).imp (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
        (Nat.prime_dvd_prime_iff_eq hp pq).1
    have qk := pow_pos pq.pos k
    have out := stopRun hf.1 Nat.prime_two j (by
      by_contra new
      have := G j (q^k) qk miss fun p pp dp =>
        ⟨fun h => pk p pp h ▸ eq ▸ dvd_pow (dvd_mul_left q 2) t0,
         fun h => by rcases only _ pp h with rfl|rfl; exacts [(new dp).elim, dvd_pow_self _ k0]⟩
      omega) (eq ▸ tw)
    by_cases next : q ∣ f (j+2)
    · have := G (j+1) (q^k) qk miss fun p pp dp => by
        rcases only _ pp dp with rfl|rfl
        exacts [iff_of_false (fun h => ma (even f hf a ha (pk _ pp h ▸ qa))) out,
          iff_of_true (dvd_pow_self _ k0) next]
      omega
    · have := G (j+1) b hb mb fun p pp dp => by
        rcases only _ pp dp with rfl|rfl
        exacts [iff_of_false (mb ∘ even f hf b hb) out, iff_of_false qb next]
      omega
  intro a b ha hb ma mb
  exact (D a b ha hb ma mb).antisymm (D b a hb ha mb ma)
