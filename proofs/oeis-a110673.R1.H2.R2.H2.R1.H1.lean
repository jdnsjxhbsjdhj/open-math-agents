import OMAReductions.R_oeis_a110673_R1_H2_R2_H2_R1

namespace OeisA110673Proof

private def isP (n : ℕ) : Bool :=
  decide (2 ≤ n) &&
    (List.range 106).all fun d =>
      decide (d < 2) || decide (n < d * d) || decide (n % d ≠ 0)

private lemma prime_of_isP {n : ℕ} (hn : n ≤ 11000) (h : isP n = true) : n.Prime := by
  unfold isP at h
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨h2, hall⟩
  by_contra hnp
  have hle_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hmf_ge : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hmf_lt : n.minFac < 106 := by nlinarith
  have hspec := hall n.minFac (List.mem_range.mpr hmf_lt)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hspec
  have hdvd : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
  omega

private def smallPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]

private def allEvenOk : Bool :=
  (List.range 500).all fun i =>
    let num := 10002 + 2 * i
    smallPrimes.any fun p => isP p && isP (num - p)

private theorem allEvenOk_true : allEvenOk = true := by decide +kernel

private lemma exists_goldbach_small {num : ℕ} (hlo : 10000 < num) (hhi : num ≤ 11000) (heven : Even num) :
    ∃ p, p.Prime ∧ p ≤ 109 ∧ (num - p).Prime := by
  rcases heven with ⟨m, rfl⟩
  have hi : m - 5001 < 500 := by omega
  have hnum : m + m = 10002 + 2 * (m - 5001) := by omega
  have hspec := (List.all_eq_true.mp allEvenOk_true) (m - 5001) (List.mem_range.mpr hi)
  rw [← hnum, List.any_eq_true] at hspec
  rcases hspec with ⟨p, hp_mem, hp_ok⟩
  rw [Bool.and_eq_true] at hp_ok
  have hp_le : p ≤ 109 := by
    have : smallPrimes.all (fun q => decide (q ≤ 109)) = true := by decide
    exact decide_eq_true_eq.mp (List.all_eq_true.mp this p hp_mem)
  exact ⟨p, prime_of_isP (by omega) hp_ok.1, hp_le, prime_of_isP (by omega) hp_ok.2⟩

end OeisA110673Proof

theorem OMA.solution : OMA.R_oeis_a110673_R1_H2_R2_H2_R1.H1 := by
  intro num hlo hhi heven
  rcases OeisA110673Proof.exists_goldbach_small hlo hhi heven with ⟨p, hp, hp_le, hq⟩
  refine ⟨p, ?_⟩
  dsimp only
  set survivors := (Finset.Icc 2 p).filter fun value =>
    (Nat.dist num value).Prime ∧ value < value.minFac ^ 3
  have hp_mem : p ∈ survivors := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hp.two_le, le_rfl⟩, ?_, ?_⟩
    · have hdist : Nat.dist num p = num - p := by
        rw [Nat.dist, Nat.sub_eq_zero_of_le (by omega : p ≤ num), add_zero]
      rw [hdist]
      exact hq
    · rw [hp.minFac_eq]
      have h2 := hp.two_le
      calc p < p * 2 := by omega
        _ ≤ p * (p * p) := Nat.mul_le_mul_left p (by nlinarith)
        _ = p ^ 3 := by ring
  have hp_not : p ∉ survivors.filter (fun value => (value / value.minFac).Prime) := by
    rw [Finset.mem_filter]
    rintro ⟨_, hdiv⟩
    rw [hp.minFac_eq, Nat.div_self hp.pos] at hdiv
    exact Nat.not_prime_one hdiv
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.filter_subset _ _, fun heq => by rw [heq] at hp_not; exact hp_not hp_mem⟩)
