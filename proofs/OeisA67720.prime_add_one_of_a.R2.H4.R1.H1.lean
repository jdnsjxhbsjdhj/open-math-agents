import OMAReductions.R_OeisA67720_prime_add_one_of_a_R2_H4_R1

/-
For `3 ≤ k ≤ 303`, `k^2 + 1 ≤ 91810 < 307^2`. We compute `Nat.totient` on `[1, 91810]` by
stripping the 62 primes `≤ 307`, certify via `decide +kernel` that every `k ∈ [3, 303]` either has
`k + 1` prime (witnessed by `k + 1 ∈ primesLe307`), or `k = 8` (which fails `Even k → 64 ∣ k * φ(k+1)`),
or `φ(k^2 + 1) ≠ k * φ(k + 1)`.
-/

namespace OMA.Proof_OeisA67720_R2_H4_R1_H1

private def primesLe307 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
   197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307]

private lemma primesLe307_prime : ∀ p ∈ primesLe307, p.Prime := by decide +kernel
private lemma primesLe307_sorted : primesLe307.Pairwise (· < ·) := by decide +kernel

private lemma primesLe307_cover :
    (List.range 308).all (fun p =>
      decide (p ≤ 1) || primesLe307.contains p ||
      primesLe307.any (fun q => decide (q < p) && (p % q == 0))) = true := by
  decide +kernel

private lemma mem_primesLe307_of_prime {p : ℕ} (hp : p.Prime) (hle : p ≤ 307) :
    p ∈ primesLe307 := by
  have hall := List.all_eq_true.mp primesLe307_cover p (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq] at hall
  rcases hall with (h1 | hmem) | ⟨q, hq_mem, hq_lt, hmod⟩
  · have := hp.two_le; omega
  · exact hmem
  · have hqp : q.Prime := primesLe307_prime q hq_mem
    have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases (Nat.dvd_prime hp).mp hdvd with hq1 | hqeq
    · exact absurd hq1 hqp.ne_one
    · omega

private def stripPow (p m acc : ℕ) : ℕ → ℕ × ℕ
  | 0 => (m, acc)
  | fuel + 1 =>
    if m % p == 0 then stripPow p (m / p) (acc * p) fuel
    else (m, acc)

private lemma stripPow_spec {p m acc fuel : ℕ} (hp : 2 ≤ p) (hm : 0 < m)
    (hlt : m < 2 ^ fuel) :
    ∃ k : ℕ, m = p ^ k * (stripPow p m acc fuel).1 ∧
      (stripPow p m acc fuel).2 = acc * p ^ k ∧
      ¬ p ∣ (stripPow p m acc fuel).1 ∧
      0 < (stripPow p m acc fuel).1 ∧
      (stripPow p m acc fuel).1 ≤ m := by
  induction fuel generalizing m acc with
  | zero => simp at hlt; omega
  | succ fuel ih =>
    rw [stripPow]
    by_cases hd : m % p == 0
    · rw [if_pos hd]
      have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd)
      have hm' : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hdvd) (by omega)
      have hlt' : m / p < 2 ^ fuel := by
        rw [pow_succ'] at hlt
        have := Nat.mul_div_cancel' hdvd
        nlinarith
      obtain ⟨k, hk1, hk2, hnd, hpos, hle⟩ := ih hm' hlt'
      refine ⟨k + 1, ?_, ?_, hnd, hpos, le_trans hle (Nat.div_le_self m p)⟩
      · have := Nat.mul_div_cancel' hdvd
        calc m = p * (m / p) := this.symm
          _ = p * (p ^ k * (stripPow p (m / p) (acc * p) fuel).1) := by rw [← hk1]
          _ = p ^ (k + 1) * (stripPow p (m / p) (acc * p) fuel).1 := by ring
      · rw [hk2]; ring
    · rw [if_neg hd]
      have hnd : ¬ p ∣ m := fun h => hd (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
      exact ⟨0, by simp, by simp, hnd, hm, le_refl m⟩

private def phiByPrimes : List ℕ → ℕ → ℕ
  | [], m => if m ≤ 1 then 1 else m - 1
  | p :: ps, m =>
    if m % p == 0 then
      let r := stripPow p (m / p) 1 17
      (p - 1) * r.2 * phiByPrimes ps r.1
    else
      phiByPrimes ps m

private lemma phiByPrimes_eq (ps : List ℕ) (m : ℕ) (hm : 0 < m) (hm_lt : m < 94249)
    (hps : ∀ p ∈ ps, p.Prime) (hsort : ps.Pairwise (· < ·))
    (hcov : ∀ q : ℕ, q.Prime → q ∣ m → q ∈ ps ∨ 307 < q) :
    phiByPrimes ps m = m.totient := by
  induction ps generalizing m with
  | nil =>
    rw [phiByPrimes]
    by_cases h1 : m ≤ 1
    · have hm1 : m = 1 := by omega
      subst hm1; simp
    · rw [if_neg h1]
      have hm_prime : m.Prime := by
        rw [Nat.prime_def_lt']
        refine ⟨by omega, fun d hd2 hdlt hdvd => ?_⟩
        let q := m.minFac
        have hqp : q.Prime := Nat.minFac_prime (by omega)
        have hqd : q ∣ m := Nat.minFac_dvd m
        have hqgt : 307 < q := by
          rcases hcov q hqp hqd with hmem | hgt
          · simp at hmem
          · exact hgt
        have hqle : q * q ≤ m := by
          have h2 : q ≤ d := Nat.minFac_le_of_dvd hd2 hdvd
          have hpd : m / d ∣ m := Nat.div_dvd_of_dvd hdvd
          have hpd2 : 2 ≤ m / d := by
            have := Nat.div_mul_cancel hdvd; nlinarith
          have h3 : q ≤ m / d := Nat.minFac_le_of_dvd hpd2 hpd
          have := Nat.div_mul_cancel hdvd; nlinarith
        nlinarith
      exact (Nat.totient_prime hm_prime).symm
  | cons p ps ih =>
    have hp : p.Prime := hps p (List.mem_cons_self ..)
    have hps_rest : ∀ q ∈ ps, q.Prime := fun q hq => hps q (List.mem_cons_of_mem p hq)
    have hsort_rest : ps.Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
    rw [phiByPrimes]
    by_cases hd : m % p == 0
    · rw [if_pos hd]
      have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd)
      have hm_div_pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hdvd) hp.pos
      have hm_div_lt : m / p < 2 ^ 17 := by
        have := Nat.div_le_self m p; omega
      obtain ⟨k, hk1, hk2, hnd, hm'_pos, hm'_le⟩ := stripPow_spec hp.two_le hm_div_pos hm_div_lt
      set r := stripPow p (m / p) 1 17
      have hm_eq : m = p ^ (k + 1) * r.1 := by
        have := Nat.mul_div_cancel' hdvd
        calc m = p * (m / p) := this.symm
          _ = p * (p ^ k * r.1) := by rw [← hk1]
          _ = p ^ (k + 1) * r.1 := by ring
      have hm'_lt : r.1 < 94249 := lt_of_le_of_lt (le_trans hm'_le (Nat.div_le_self m p)) hm_lt
      have hcov' : ∀ q : ℕ, q.Prime → q ∣ r.1 → q ∈ ps ∨ 307 < q := by
        intro q hq hqd
        have hqm : q ∣ m := by rw [hm_eq]; exact dvd_mul_of_dvd_right hqd _
        rcases hcov q hq hqm with hmem | hgt
        · rcases List.mem_cons.mp hmem with rfl | hrest
          · exact absurd hqd hnd
          · exact Or.inl hrest
        · exact Or.inr hgt
      have hih := ih r.1 hm'_pos hm'_lt hps_rest hsort_rest hcov'
      dsimp only
      rw [hih, hk2, one_mul]
      have hcop : (p ^ (k + 1)).Coprime r.1 :=
        Nat.Coprime.pow_left (k + 1) (hp.coprime_iff_not_dvd.mpr hnd)
      rw [hm_eq, Nat.totient_mul hcop, Nat.totient_prime_pow_succ hp k]
      ring
    · rw [if_neg hd]
      have hnd : ¬ p ∣ m := fun h => hd (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
      refine ih m hm hm_lt hps_rest hsort_rest (fun q hq hqd => ?_)
      rcases hcov q hq hqd with hmem | hgt
      · rcases List.mem_cons.mp hmem with rfl | hrest
        · exact absurd hqd hnd
        · exact Or.inl hrest
      · exact Or.inr hgt

private def phiFast (m : ℕ) : ℕ := phiByPrimes primesLe307 m

private lemma phiFast_eq {m : ℕ} (hm : 0 < m) (hlt : m < 94249) : phiFast m = m.totient :=
  phiByPrimes_eq primesLe307 m hm hlt primesLe307_prime primesLe307_sorted
    (fun q hq _ => by
      by_cases h : q ≤ 307
      · exact Or.inl (mem_primesLe307_of_prime hq h)
      · exact Or.inr (by omega))

private def checkK (k : ℕ) : Bool :=
  decide (k < 3) || decide (k == 8) || primesLe307.contains (k + 1) ||
  (phiFast (k * k + 1) != k * phiFast (k + 1))

private lemma all_k_ok : (List.range 304).all checkK = true := by
  decide +kernel

end OMA.Proof_OeisA67720_R2_H4_R1_H1

open OMA.Proof_OeisA67720_R2_H4_R1_H1 in
theorem OMA.solution : OMA.R_OeisA67720_prime_add_one_of_a_R2_H4_R1.H1 := by
  intro k hlo hhi hphi hnp _ _ _ _ _ hev64 _
  have hok := List.all_eq_true.mp all_k_ok k (List.mem_range.mpr (by omega))
  unfold checkK at hok
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem, bne_iff_ne, ne_eq,
    beq_iff_eq] at hok
  rcases hok with ((hlt | hk8) | hmem) | hne
  · omega
  · subst hk8
    have h64 : 64 ∣ 8 * (8 + 1).totient := hev64 ⟨4, rfl⟩
    have h9 : (8 + 1).totient = 6 := by decide
    rw [h9] at h64
    omega
  · exact hnp (primesLe307_prime (k + 1) hmem)
  · have h1 : phiFast (k * k + 1) = (k ^ 2 + 1).totient := by
      rw [show k * k + 1 = k ^ 2 + 1 by ring]
      exact phiFast_eq (by positivity) (by nlinarith)
    have h2 : phiFast (k + 1) = (k + 1).totient := phiFast_eq (by omega) (by omega)
    rw [h1, h2] at hne
    exact hne hphi
