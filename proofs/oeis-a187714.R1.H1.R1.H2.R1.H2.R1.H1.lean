import OMAReductions.R_oeis_a187714_R1_H1_R1_H2_R1_H2_R1

-- Simultaneously test all candidates in a size class against small divisors.
private def clear (xs : List ℕ) (b : ℕ) : Bool :=
  (List.range' 2 b).all (fun d => xs.prod % d != 0)

private theorem prime_of_clear {xs : List ℕ} {b r : ℕ} (hc : clear xs b = true)
    (hr : r ∈ xs) (hl : 1 < r) (hu : r < b^2) : r.Prime := by
  by_contra h
  have hs := Nat.minFac_sq_le_self (by omega : 0 < r) h
  have hmin := (Nat.minFac_prime hl.ne').two_le
  have hmax : r.minFac < b := by nlinarith
  have hd := List.all_eq_true.mp hc r.minFac (by rw [List.mem_range'_1]; omega)
  exact (bne_iff_ne.mp hd) (Nat.mod_eq_zero_of_dvd
    ((Nat.minFac_dvd r).trans (List.dvd_prod hr)))

private def small : List ℕ :=
  [3167231, 49871, 25127, 6329, 1632767, 25703, 6473, 6521, 6569, 847103,
   13331, 6761, 13619, 6857, 14143487, 13907, 7001, 112799, 56783, 3658751,
   7193, 116639, 469631, 14771, 7433, 7481, 7529, 7577, 61007, 7673,
   15443, 31079, 7817, 15731, 63311, 15923, 8009, 1031423, 32423, 4174847,
   131231, 32999, 8297, 16691, 16787, 16883, 16979, 8537, 68687, 138143,
   8681, 34919, 35111, 70607, 17747, 36544511, 8969, 577151, 18131, 72911,
   9161, 9209, 9257, 37223, 74831, 18803, 18899, 9497, 38183, 2456063,
   38567, 9689, 9971711, 19571, 9833, 19763, 9929, 79823, 20051, 20147,
   40487, 10169, 163487, 328511, 10313, 663167, 1332479, 10457, 21011, 21107,
   10601, 85199, 171167, 21491, 21587, 21683, 10889, 10937, 43943, 22067,
   2836991, 22259, 11177, 359231, 11273, 11321, 11369, 182687, 45863, 23027,
   369983, 46439, 11657, 749183, 376127, 11801, 189599, 11897, 382271, 191903,
   12041, 24179, 97103, 24371, 97871, 12281, 12329, 12377, 24851, 12473,
   50087, 12569, 100943, 25939967, 12713, 25523, 12809, 51431, 825983, 12953,
   13001, 13049, 52391, 52583, 26387, 13241, 106319, 13337]

private def large : List ℕ :=
  [880017407, 118652927]

private theorem small_ok : clear small 6325 = true := by decide +kernel
private theorem large_ok : clear large 30000 = true := by decide +kernel

-- An exponent below four contradicts the last hypothesis directly.
private def exponents : List ℕ :=
  [10, 4, 3, 1, 9, 3, 1, 1, 1, 8, 2, 18, 1, 2, 1, 12, 2, 1, 5, 4, 10, 1, 15, 5, 7, 2, 1, 1, 1, 1,
   4, 1, 2, 3, 1, 2, 4, 2, 1, 8, 3, 10, 5, 3, 1, 2, 2, 2, 2, 1, 4, 5, 1, 3, 3, 4, 2, 13, 1, 7,
   2, 4, 1, 1, 1, 3, 4, 2, 2, 1, 3, 9, 3, 1, 11, 2, 1, 2, 1, 4, 2, 2, 3, 1, 5, 6, 1, 7, 8, 1,
   2, 2, 1, 4, 5, 2, 2, 2, 1, 1, 3, 2, 9, 2, 1, 6, 1, 1, 1, 5, 3, 2, 6, 3, 1, 7, 6, 1, 5, 1,
   6, 5, 1, 2, 4, 2, 4, 1, 1, 1, 2, 1, 3, 1, 4, 12, 1, 2, 1, 3, 7, 1, 1, 1, 3, 3, 2, 1, 4, 1]

private def valid (i : ℕ) : Bool :=
  let k := exponents.getD i 0
  let p := (12*(257+2*i)+9)*2^k-1
  decide (1 ≤ k ∧ 1 < p ∧ ((p ∈ small ∧ p < 6325^2) ∨ (p ∈ large ∧ p < 30000^2)))

private theorem checked : (List.range 150).all valid = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a187714_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro t hlo hhi _ ho _ h
  rw [Nat.odd_iff] at ho
  obtain ⟨i,hi,rfl⟩ : ∃ i : ℕ, i < 150 ∧ t = 257 + 2*i := ⟨(t-257)/2, by omega, by omega⟩
  have hv := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
  simp only [valid, decide_eq_true_eq] at hv
  obtain ⟨hk,hl,hs⟩ := hv
  let k := exponents.getD i 0
  have hp : Nat.Prime ((12*(257+2*i)+9)*2^k-1) := by
    rcases hs with ⟨hm,hu⟩ | ⟨hm,hu⟩
    · exact prime_of_clear small_ok hm hl hu
    · exact prime_of_clear large_ok hm hl hu
  by_cases hk4 : 4 ≤ k
  · exact ⟨k,hk4,hp⟩
  · exact (h k hk (by omega) hp).elim
