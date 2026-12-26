import OMAReductions.R_OeisA238568_conjecture_3_R1_H2_R1_H1_R1

namespace OeisA238568H1Proof

private def primes67 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

private def isPrime4489 (m : ℕ) : Bool :=
  67 ≤ m && m < 4489 && primes67.all (fun p => m % p != 0)

private lemma prime_mem_primes67 (p : ℕ) (hp : p.Prime) (hlt : p < 67) : p ∈ primes67 := by
  have hge : 2 ≤ p := hp.two_le
  interval_cases p <;> first | (exfalso; exact absurd hp (by decide)) | decide

private lemma isPrime4489_prime (m : ℕ) (h : isPrime4489 m = true) : m.Prime := by
  unfold isPrime4489 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨hm67, hm4489⟩, hndiv⟩
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hp : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
  have hdvd : Nat.minFac m ∣ m := Nat.minFac_dvd m
  have hlt : Nat.minFac m < 67 := by nlinarith
  have hmem := prime_mem_primes67 (Nat.minFac m) hp hlt
  exact hndiv (Nat.minFac m) hmem (Nat.mod_eq_zero_of_dvd hdvd)

private def primeChain : List ℕ := [3299, 3323, 3347, 3371, 3391, 3413, 3433, 3457, 3469, 3491, 3511, 3533, 3557, 3581, 3593, 3617, 3637, 3659, 3677, 3701, 3719, 3739, 3761, 3779, 3803, 3823, 3847, 3863, 3881, 3889, 3911, 3931, 3947, 3967, 3989, 4013, 4027, 4051, 4073, 4093, 4111, 4133, 4157, 4177, 4201, 4219, 4243, 4261, 4283]

private def checkChain : ℕ → List ℕ → Bool
  | prev, [] => 4275 < prev
  | prev, q :: rest => prev < q && q ≤ prev + 24 && isPrime4489 q && checkChain q rest

private lemma checkChain_ok : checkChain 3299 primeChain.tail = true := by decide

private lemma head_prime : isPrime4489 3299 = true := by decide

private lemma exists_in_chain (prev : ℕ) (L : List ℕ) (x : ℕ)
    (hchk : checkChain prev L = true) (hlo : prev ≤ x) (hhi : x ≤ 4275) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 24 := by
  induction L generalizing prev with
  | nil =>
    simp only [checkChain, decide_eq_true_eq] at hchk
    omega
  | cons q rest ih =>
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hlt, hgap⟩, hpr⟩, hrest⟩
    by_cases hx : x < q
    · exact ⟨q, isPrime4489_prime q hpr, hx, by omega⟩
    · exact ih q hrest (by omega)

private lemma log_3570_lt : Real.log (3570 : ℝ) < 8.2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he2 : (1.2 : ℝ) ≤ Real.exp (0.2 : ℝ) := by
    have := Real.add_one_le_exp (0.2 : ℝ); linarith
  have hpow : (2.7182818283 : ℝ) ^ 8 < (Real.exp 1) ^ 8 := by gcongr
  have hsplit : Real.exp (8.2 : ℝ) = (Real.exp 1) ^ 8 * Real.exp (0.2 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [hsplit]
  have hnum : (3570 : ℝ) < (2.7182818283 : ℝ) ^ 8 * 1.2 := by norm_num
  have hpos : (0 : ℝ) < (Real.exp 1) ^ 8 := by positivity
  nlinarith

private lemma log_4275_lt : Real.log (4275 : ℝ) < 8.4 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he2 : (1.2 : ℝ) ≤ Real.exp (0.2 : ℝ) := by
    have := Real.add_one_le_exp (0.2 : ℝ); linarith
  have hpow : (2.7182818283 : ℝ) ^ 8 < (Real.exp 1) ^ 8 := by gcongr
  have hpow2 : (1.2 : ℝ) ^ 2 ≤ (Real.exp (0.2 : ℝ)) ^ 2 := by gcongr
  have hsplit : Real.exp (8.4 : ℝ) = (Real.exp 1) ^ 8 * (Real.exp (0.2 : ℝ)) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [hsplit]
  have hnum : (4275 : ℝ) < (2.7182818283 : ℝ) ^ 8 * (1.2 : ℝ) ^ 2 := by norm_num
  have hpos : (0 : ℝ) < (Real.exp 1) ^ 8 := by positivity
  nlinarith

end OeisA238568H1Proof

open OeisA238568H1Proof in
theorem OMA.solution :
    OMA.R_OeisA238568_conjecture_3_R1_H2_R1_H1_R1.H1 := by
  intro x hlo hhi
  have hq : ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 24 := by
    by_cases hxlt : x < 3299
    · exact ⟨3299, isPrime4489_prime 3299 head_prime, hxlt, by omega⟩
    · exact exists_in_chain 3299 primeChain.tail x checkChain_ok (by omega) hhi
  obtain ⟨q, hqp, hxq, hgap⟩ := hq
  refine ⟨q, hqp, hxq, ?_⟩
  have hq_le : (q : ℝ) ≤ (x : ℝ) + 24 := by exact_mod_cast hgap
  have hrhs : (x : ℝ) * (1 + 1 / (2 * Real.log (x : ℝ) ^ 2)) =
      (x : ℝ) + (x : ℝ) / (2 * Real.log (x : ℝ) ^ 2) := by ring
  rw [hrhs]
  have h24 : (24 : ℝ) < (x : ℝ) / (2 * Real.log (x : ℝ) ^ 2) := by
    by_cases hmid : x ≤ 3570
    · have hx_ge : (3275 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hlo
      have hx_le : (x : ℝ) ≤ (3570 : ℝ) := by exact_mod_cast hmid
      have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
      have hlog_lt : Real.log (x : ℝ) < 8.2 :=
        lt_of_le_of_lt (Real.log_le_log (by linarith) hx_le) log_3570_lt
      have hden_pos : 0 < 2 * Real.log (x : ℝ) ^ 2 := by positivity
      have hden_lt : 2 * Real.log (x : ℝ) ^ 2 < 2 * (8.2 : ℝ) ^ 2 := by nlinarith
      have hdiv : (x : ℝ) / (2 * (8.2 : ℝ) ^ 2) < (x : ℝ) / (2 * Real.log (x : ℝ) ^ 2) :=
        div_lt_div_of_pos_left (by linarith) hden_pos hden_lt
      have hnum : (24 : ℝ) < (3275 : ℝ) / (2 * (8.2 : ℝ) ^ 2) := by norm_num
      have hmono : (3275 : ℝ) / (2 * (8.2 : ℝ) ^ 2) ≤ (x : ℝ) / (2 * (8.2 : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right hx_ge (by positivity)
      linarith
    · have hx_ge : (3570 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 3570 ≤ x by omega)
      have hx_le : (x : ℝ) ≤ (4275 : ℝ) := by exact_mod_cast hhi
      have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
      have hlog_lt : Real.log (x : ℝ) < 8.4 :=
        lt_of_le_of_lt (Real.log_le_log (by linarith) hx_le) log_4275_lt
      have hden_pos : 0 < 2 * Real.log (x : ℝ) ^ 2 := by positivity
      have hden_lt : 2 * Real.log (x : ℝ) ^ 2 < 2 * (8.4 : ℝ) ^ 2 := by nlinarith
      have hdiv : (x : ℝ) / (2 * (8.4 : ℝ) ^ 2) < (x : ℝ) / (2 * Real.log (x : ℝ) ^ 2) :=
        div_lt_div_of_pos_left (by linarith) hden_pos hden_lt
      have hnum : (24 : ℝ) < (3570 : ℝ) / (2 * (8.4 : ℝ) ^ 2) := by norm_num
      have hmono : (3570 : ℝ) / (2 * (8.4 : ℝ) ^ 2) ≤ (x : ℝ) / (2 * (8.4 : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right hx_ge (by positivity)
      linarith
  linarith
