import OMAReductions.R_mo_476702_R1_H2_R1

-- Credit: @longvvy

open Finset OMA.R_mo_476702_R1

private def modFactPair (m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1 % m, 0)
  | k + 1 =>
      let p := modFactPair m k
      let f' := (p.1 * (k + 1)) % m
      (f', (p.2 + f') % m)

private lemma modFactPair_spec (m : ℕ) : ∀ N : ℕ,
    (modFactPair m N).1 = N.factorial % m ∧
    (modFactPair m N).2 = (∑ k ∈ Finset.Icc 1 N, k.factorial) % m
  | 0 => by simp [modFactPair]
  | N + 1 => by
      obtain ⟨hf, hs⟩ := modFactPair_spec m N
      simp only [modFactPair]
      have hf' : ((modFactPair m N).1 * (N + 1)) % m = (N + 1).factorial % m := by
        rw [hf, Nat.mod_mul_mod, mul_comm, ← Nat.factorial_succ]
      refine ⟨hf', ?_⟩
      have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : N + 1 ∉ Finset.Icc 1 N := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert hnotmem, hf', hs, ← Nat.add_mod, add_comm]

private def okPrime (p : ℕ) : Bool :=
  !Nat.Prime p || p == 3 || p == 11 || (modFactPair p (p - 1)).2 != 0

private lemma okPrime_chunk0 : ∀ i : Fin 51, okPrime i.val = true := by decide +kernel
private lemma okPrime_chunk1 : ∀ i : Fin 50, okPrime (51 + i.val) = true := by decide +kernel
private lemma okPrime_chunk2 : ∀ i : Fin 50, okPrime (101 + i.val) = true := by decide +kernel
private lemma okPrime_chunk3 : ∀ i : Fin 50, okPrime (151 + i.val) = true := by decide +kernel
private lemma okPrime_chunk4 : ∀ i : Fin 50, okPrime (201 + i.val) = true := by decide +kernel
private lemma okPrime_chunk5 : ∀ i : Fin 50, okPrime (251 + i.val) = true := by decide +kernel

private lemma modFactPair_nonzero_le_300 (p : ℕ) (hple : p ≤ 300)
    (hp : p.Prime) (hp3 : p ≠ 3) (hp11 : p ≠ 11) :
    (modFactPair p (p - 1)).2 ≠ 0 := by
  have hok : okPrime p = true := by
    by_cases h0 : p ≤ 50
    · exact okPrime_chunk0 ⟨p, by omega⟩
    by_cases h1 : p ≤ 100
    · have := okPrime_chunk1 ⟨p - 51, by omega⟩
      rwa [show 51 + (p - 51) = p by omega] at this
    by_cases h2 : p ≤ 150
    · have := okPrime_chunk2 ⟨p - 101, by omega⟩
      rwa [show 101 + (p - 101) = p by omega] at this
    by_cases h3 : p ≤ 200
    · have := okPrime_chunk3 ⟨p - 151, by omega⟩
      rwa [show 151 + (p - 151) = p by omega] at this
    by_cases h4 : p ≤ 250
    · have := okPrime_chunk4 ⟨p - 201, by omega⟩
      rwa [show 201 + (p - 201) = p by omega] at this
    · have := okPrime_chunk5 ⟨p - 251, by omega⟩
      rwa [show 251 + (p - 251) = p by omega] at this
  simp only [okPrime, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    beq_iff_eq, bne_iff_ne] at hok
  rcases hok with ((hnp | h3) | h11) | hne
  · exact absurd hp hnp
  · exact absurd h3 hp3
  · exact absurd h11 hp11
  · exact hne

private lemma sum_21_mod_121 : (modFactPair 121 21).2 = 11 := by
  decide

private lemma sum_Icc_odd (n : ℕ) (hn : 2 ≤ n) :
    ¬ (2 ∣ ∑ k ∈ Finset.Icc 1 n, k.factorial) := by
  have hmod : (∑ k ∈ Finset.Icc 1 n, k.factorial) ≡
      (∑ k ∈ Finset.Icc 1 1, k.factorial) [MOD 2] :=
    A_mod_prime n 2 Nat.prime_two (by omega)
  have h1 : (∑ k ∈ Finset.Icc 1 1, k.factorial) = 1 := by decide
  rw [h1] at hmod
  intro hd
  have h0 : 2 ∣ 1 := (dvd_congr hmod).mp hd
  exact absurd (Nat.le_of_dvd (by decide) h0) (by decide)

private lemma nine_pow_three_dvd_factorial {k : ℕ} (hk : 9 ≤ k) : 27 ∣ k.factorial := by
  have h1 : 27 ∣ (9 : ℕ).factorial := by decide
  exact h1.trans (Nat.factorial_dvd_factorial hk)

private lemma sum_mod_27_of_ge_9 {n : ℕ} (hn : 9 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, k.factorial) ≡ (∑ k ∈ Finset.Icc 1 8, k.factorial) [MOD 27] := by
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 8 ∪ Finset.Icc 9 n := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 8) (Finset.Icc 9 n) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    simp only [Finset.mem_Icc] at hk hk'
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hzero : (∑ k ∈ Finset.Icc 9 n, k.factorial) ≡ 0 [MOD 27] := by
    rw [Nat.modEq_zero_iff_dvd]
    exact Finset.dvd_sum fun k hk => by
      simp only [Finset.mem_Icc] at hk
      exact nine_pow_three_dvd_factorial hk.1
  simpa using Nat.ModEq.add_left (∑ k ∈ Finset.Icc 1 8, k.factorial) hzero

private lemma p_eq_three_absurd (n : ℕ) (hn : 6 ≤ n)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ ∑ k ∈ Finset.Icc 1 n, k.factorial → q ≤ 3) : False := by
  by_cases hn6 : n = 6
  · subst hn6
    have h97 : 97 ∣ ∑ k ∈ Finset.Icc 1 6, k.factorial := by decide
    have hp97 : Nat.Prime 97 := by decide
    have := hmax 97 hp97 h97
    omega
  by_cases hn7 : n = 7
  · subst hn7
    have h73 : 73 ∣ ∑ k ∈ Finset.Icc 1 7, k.factorial := by decide
    have hp73 : Nat.Prime 73 := by decide
    have := hmax 73 hp73 h73
    omega
  by_cases hn8 : n = 8
  · subst hn8
    have h11 : 11 ∣ ∑ k ∈ Finset.Icc 1 8, k.factorial := by decide
    have hp11 : Nat.Prime 11 := by decide
    have := hmax 11 hp11 h11
    omega
  have hn9 : 9 ≤ n := by omega
  set S := ∑ k ∈ Finset.Icc 1 n, k.factorial
  have hmod27 : S ≡ ∑ k ∈ Finset.Icc 1 8, k.factorial [MOD 27] := sum_mod_27_of_ge_9 hn9
  have hS8 : ∑ k ∈ Finset.Icc 1 8, k.factorial = 46233 := by decide
  rw [hS8] at hmod27
  have h9dvd : 9 ∣ S := by
    have hmod9 : S ≡ 46233 [MOD 9] := hmod27.of_dvd (by decide)
    exact (dvd_congr hmod9).mpr (by decide)
  have h27ndvd : ¬ (27 ∣ S) := by
    intro h27
    have : 27 ∣ 46233 := (dvd_congr hmod27).mp h27
    omega
  have h2ndvd : ¬ (2 ∣ S) := sum_Icc_odd n (by omega)
  have hS_ge : 46233 ≤ S := by
    have hsub : Finset.Icc 1 8 ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right (by omega)
    have hle : (∑ k ∈ Finset.Icc 1 8, k.factorial) ≤ ∑ k ∈ Finset.Icc 1 n, k.factorial :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    omega
  obtain ⟨m, hm⟩ := h9dvd
  have hm_ne_one : m ≠ 1 := by omega
  have hq_prime : m.minFac.Prime := Nat.minFac_prime hm_ne_one
  have hq_dvd_m : m.minFac ∣ m := Nat.minFac_dvd m
  have hq_dvd_S : m.minFac ∣ S := by
    rw [hm]
    exact dvd_mul_of_dvd_right hq_dvd_m 9
  have hq_le : m.minFac ≤ 3 := hmax m.minFac hq_prime hq_dvd_S
  have hq_ge : 2 ≤ m.minFac := hq_prime.two_le
  have hq_ne_two : m.minFac ≠ 2 := by
    intro h2
    rw [h2] at hq_dvd_S
    exact h2ndvd hq_dvd_S
  have hq_eq_three : m.minFac = 3 := by omega
  rw [hq_eq_three] at hq_dvd_m
  have h27 : 27 ∣ S := by
    rw [hm]
    obtain ⟨r, hr⟩ := hq_dvd_m
    exact ⟨r, by omega⟩
  exact h27ndvd h27

theorem OMA.solution : OMA.R_mo_476702_R1_H2_R1.H1 := by
  intro p hple hp n hn h2p hdvd hmax
  by_cases hp3 : p = 3
  · subst hp3
    exact False.elim (p_eq_three_absurd n (by omega) hmax)
  by_cases hp11 : p = 11
  · subst hp11
    have hspec := (modFactPair_spec 121 21).2
    rw [sum_21_mod_121] at hspec
    have hne0 : (∑ k ∈ Finset.Icc 1 21, k.factorial) ≠ 0 := A_ne_zero (by omega)
    rw [factorization_eq_one_iff (by decide : Nat.Prime 11) hne0]
    constructor
    · rw [Nat.dvd_iff_mod_eq_zero]
      have h11 : (∑ k ∈ Finset.Icc 1 21, k.factorial) % 121 % 11 =
          (∑ k ∈ Finset.Icc 1 21, k.factorial) % 11 :=
        Nat.mod_mod_of_dvd _ (by decide)
      rw [← h11, ← hspec]
    · intro h121
      have h0 : (∑ k ∈ Finset.Icc 1 21, k.factorial) % 121 = 0 :=
        Nat.mod_eq_zero_of_dvd (by simpa using h121)
      omega
  · exfalso
    have hmod : (∑ k ∈ Finset.Icc 1 n, k.factorial) ≡
        (∑ k ∈ Finset.Icc 1 (p - 1), k.factorial) [MOD p] :=
      A_mod_prime n p hp (by omega)
    have hdvd' : p ∣ ∑ k ∈ Finset.Icc 1 (p - 1), k.factorial := (dvd_congr hmod).mp hdvd
    have hrem0 : (∑ k ∈ Finset.Icc 1 (p - 1), k.factorial) % p = 0 :=
      Nat.mod_eq_zero_of_dvd hdvd'
    have hspec := (modFactPair_spec p (p - 1)).2
    have hne := modFactPair_nonzero_le_300 p hple hp hp3 hp11
    omega
