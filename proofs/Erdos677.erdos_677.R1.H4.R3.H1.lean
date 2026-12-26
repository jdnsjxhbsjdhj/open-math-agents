import OMAReductions.R_Erdos677_erdos_677_R1_H4_R3

/-! A displacement-only divisibility test at every entry of two intervals. -/

open Finset

-- The prime-power extraction is the argument in the merged dyadic reduction,
-- which credits @MacChan1203 for the original endpoint proof.
private lemma power_member {p : ℕ} (hp : p.Prime) (e : ℕ) (s : Finset ℕ) (hd : p ^ e ∣ s.lcm id) :
    p ^ e ∣ 1 ∨ ∃ x ∈ s, p ^ e ∣ x := by
  induction s using Finset.induction_on with
  | empty => left; simpa using hd
  | insert x s hx ih =>
    rw [Finset.lcm_insert] at hd
    have splitPower {a b : ℕ} (h : p ^ e ∣ Nat.lcm a b) : p ^ e ∣ a ∨ p ^ e ∣ b := by
      by_cases ha : a = 0
      · simp [ha]
      by_cases hb : b = 0
      · simp [hb]
      rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha hb),
        Nat.factorization_lcm ha hb, Finsupp.sup_apply, le_sup_iff] at h
      exact h.imp (hp.pow_dvd_iff_le_factorization ha).mpr
        (hp.pow_dvd_iff_le_factorization hb).mpr
    rcases splitPower hd with h | h
    · exact Or.inr ⟨x, mem_insert_self .., h⟩
    · rcases ih h with h1 | ⟨y, hy, hdvd⟩
      · exact Or.inl h1
      · exact Or.inr ⟨y, mem_insert_of_mem hy, hdvd⟩

private lemma power_in_window {s k e p : ℕ} (hp : p.Prime) (hk : 0 < k)
    (h : p ^ e ∣ lcmInterval s k) :
    ∃ x, s < x ∧ x ≤ s + k ∧ p ^ e ∣ x := by
  rcases power_member hp e (Ioc s (s + k)) h with h1 | ⟨x, hx, hd⟩
  · exact ⟨s + 1, by omega, by omega, h1.trans (one_dvd _)⟩
  · exact ⟨x, (mem_Ioc.mp hx).1, (mem_Ioc.mp hx).2, hd⟩

private lemma member_dvd_window {s k x : ℕ} (hx : s < x) (hy : x ≤ s + k) :
    x ∣ lcmInterval s k :=
  Finset.dvd_lcm (f := id) (mem_Ioc.mpr ⟨hx, hy⟩)


private theorem shift_block (x s k : ℕ) (hk : 0 < k) :
    x ∣ lcmInterval (x+s) k ↔ x ∣ lcmInterval s k := by
  constructor
  · intro h
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
    intro p e hp hx
    obtain ⟨y,lo,hi,hy⟩ := power_in_window hp hk (hx.trans h)
    exact (Nat.dvd_sub hy hx).trans (member_dvd_window (x := y-x) (by omega) (by omega))
  · intro h
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
    intro p e hp hx
    obtain ⟨y,lo,hi,hy⟩ := power_in_window hp hk (hx.trans h)
    exact (dvd_add hx hy).trans (member_dvd_window (x := x+y) (by omega) (by omega))

private theorem reflect_block (x s k : ℕ) (hk : 0 < k) (hs : s+k < x) :
    x ∣ lcmInterval s k ↔ x ∣ lcmInterval (x-(s+k)-1) k := by
  constructor <;> intro h <;> apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 <;> intro p e hp hx
  · obtain ⟨y,lo,hi,hy⟩ := power_in_window hp hk (hx.trans h)
    exact (Nat.dvd_sub hx hy).trans (member_dvd_window (x := x-y) (by omega) (by omega))
  · obtain ⟨y,lo,hi,hy⟩ := power_in_window hp hk (hx.trans h)
    exact (Nat.dvd_sub hx hy).trans (member_dvd_window (x := x-y) (by omega) (by omega))

private theorem criterion {n k d : ℕ} (hk : 0 < k) (hd : k ≤ d) :
    lcmInterval (n+d) k = lcmInterval n k ↔
      n+k ∈ (lcmInterval (d-k) k).divisors ∧ ∀ i ∈ Icc 1 k,
        n+i ∣ lcmInterval (d-i) k ∧ n+d+i ∣ lcmInterval (d+i-k-1) k := by
  have low {i : ℕ} (hi : i ≤ k) : n+i ∣ lcmInterval (n+d) k ↔ n+i ∣ lcmInterval (d-i) k := by
    simpa only [show n+i+(d-i) = n+d by omega] using shift_block (n+i) (d-i) k hk
  have high {i : ℕ} (hi : 1 ≤ i) : n+d+i ∣ lcmInterval n k ↔ n+d+i ∣ lcmInterval (d+i-k-1) k := by
    simpa only [show n+d+i-(n+k)-1 = d+i-k-1 by omega] using reflect_block (n+d+i) n k hk (by omega)
  constructor
  · intro eq
    have rows : ∀ i ∈ Icc 1 k, n+i ∣ lcmInterval (d-i) k ∧ n+d+i ∣ lcmInterval (d+i-k-1) k := by
      intro i hi
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp hi
      constructor
      · apply (low hhi).mp
        rw [eq]
        exact member_dvd_window (by omega) (by omega)
      · apply (high hlo).mp
        rw [← eq]
        exact member_dvd_window (by omega) (by omega)
    refine ⟨Nat.mem_divisors.mpr ⟨(rows k (mem_Icc.mpr ⟨hk,le_rfl⟩)).1,?_⟩,rows⟩
    intro zero
    obtain ⟨v,hv,h0⟩ := Finset.lcm_eq_zero_iff.mp zero
    have := (Finset.mem_Ioc.mp hv).1
    change v=0 at h0
    omega
  · rintro ⟨_,rows⟩
    apply Nat.dvd_antisymm
    · apply Finset.lcm_dvd
      intro v hv
      obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp hv
      let i := v-(n+d)
      have h1 : 1 ≤ i := by dsimp [i]; omega
      have he : n+d+i=v := by dsimp [i]; omega
      have h2 : i ≤ k := by dsimp [i]; omega
      change v ∣ lcmInterval n k
      simpa only [he] using (high h1).mpr (rows i (mem_Icc.mpr ⟨h1,h2⟩)).2
    · apply Finset.lcm_dvd
      intro v hv
      obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp hv
      let i := v-n
      have h1 : 1 ≤ i := by dsimp [i]; omega
      have he : n+i=v := by dsimp [i]; omega
      have h2 : i ≤ k := by dsimp [i]; omega
      change v ∣ lcmInterval (n+d) k
      simpa only [he] using (low h2).mpr (rows i (mem_Icc.mpr ⟨h1,h2⟩)).1

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R3.H1 := by
  intro n k d hk hd
  exact criterion hk hd
