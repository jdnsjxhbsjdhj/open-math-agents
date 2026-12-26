import OMAReductions.R_OeisA17666_conjecture_R1_H2_R2_H2_R1

-- Step OeisA17666.conjecture.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction OeisA17666.conjecture.R1.H2.R2.H2.R1

open ArithmeticFunction in
open scoped ArithmeticFunction.sigma in
private lemma sigma_mul_coprime {a b : ℕ} (h : a.Coprime b) :
    σ 1 (a * b) = σ 1 a * σ 1 b :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

open ArithmeticFunction in
open scoped ArithmeticFunction.sigma in
private lemma sigma_prime_pow_val {p k : ℕ} (hp : p.Prime) :
    σ 1 (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  simp [ArithmeticFunction.sigma_one_apply_prime_pow hp]

open ArithmeticFunction in
open scoped ArithmeticFunction.sigma in
private lemma fact_div_eq {b p v q : ℕ} (hp : p.Prime) (hq_pos : 0 < q) (hnd : ¬ p ∣ q)
    (hb : b = p ^ v * q) : b / p ^ b.factorization p = q := by
  have hpf : b.factorization p = v := by
    rw [hb, Nat.factorization_mul (pow_ne_zero v hp.ne_zero) hq_pos.ne',
      Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  rw [hpf, hb, Nat.mul_div_cancel_left q (pow_pos hp.pos v)]

open ArithmeticFunction in
open scoped ArithmeticFunction.sigma in
private lemma kill_b {b p v q s : ℕ} (hp : p.Prime) (hv : 1 ≤ v) (hq_pos : 0 < q)
    (hnd : ¬ p ∣ q) (hb : b = p ^ v * q) (hs : σ 1 q = s) (hns : ¬ p ∣ s)
    (h : ∀ p : ℕ, p.Prime → p ∣ b → p ∣ σ 1 (b / p ^ b.factorization p)) : False := by
  have hdvd : p ∣ b := by
    rw [hb]
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) q
  have h1 := h p hp hdvd
  rw [fact_div_eq hp hq_pos hnd hb, hs] at h1
  exact hns h1

open ArithmeticFunction in
open scoped ArithmeticFunction.sigma in
private lemma kill_1 {b p v : ℕ} (hp : p.Prime) (hv : 1 ≤ v) (hb : b = p ^ v)
    (h : ∀ p : ℕ, p.Prime → p ∣ b → p ∣ σ 1 (b / p ^ b.factorization p)) : False := by
  refine kill_b (q := 1) (s := 1) hp hv (by norm_num) ?_ (by omega) (by simp) ?_ h
  · intro hd; have := Nat.le_of_dvd (by norm_num) hd; have := hp.two_le; omega
  · intro hd; have := Nat.le_of_dvd (by norm_num) hd; have := hp.two_le; omega

open ArithmeticFunction in
open scoped ArithmeticFunction.sigma in
private lemma kill_r {b p v r e s : ℕ} (hp : p.Prime) (hr : r.Prime) (hv : 1 ≤ v)
    (hnd : ¬ p ∣ r ^ e) (hb : b = p ^ v * r ^ e)
    (hs : ∑ i ∈ Finset.range (e + 1), r ^ i = s) (hns : ¬ p ∣ s)
    (h : ∀ p : ℕ, p.Prime → p ∣ b → p ∣ σ 1 (b / p ^ b.factorization p)) : False := by
  refine kill_b (q := r ^ e) (s := s) hp hv (pow_pos hr.pos e) hnd hb ?_ hns h
  rw [sigma_prime_pow_val hr, hs]

open ArithmeticFunction in
open scoped ArithmeticFunction.sigma in
private lemma kill_rr {b p v r1 e1 r2 e2 s1 s2 : ℕ} (hp : p.Prime) (hr1 : r1.Prime) (hr2 : r2.Prime)
    (hv : 1 ≤ v) (hcop : (r1 ^ e1).Coprime (r2 ^ e2))
    (hnd : ¬ p ∣ r1 ^ e1 * r2 ^ e2) (hb : b = p ^ v * (r1 ^ e1 * r2 ^ e2))
    (hs1 : ∑ i ∈ Finset.range (e1 + 1), r1 ^ i = s1)
    (hs2 : ∑ i ∈ Finset.range (e2 + 1), r2 ^ i = s2)
    (hns : ¬ p ∣ s1 * s2)
    (h : ∀ p : ℕ, p.Prime → p ∣ b → p ∣ σ 1 (b / p ^ b.factorization p)) : False := by
  refine kill_b (q := r1 ^ e1 * r2 ^ e2) (s := s1 * s2) hp hv (Nat.mul_pos (pow_pos hr1.pos e1) (pow_pos hr2.pos e2)) hnd hb ?_ hns h
  rw [sigma_mul_coprime hcop, sigma_prime_pow_val hr1, sigma_prime_pow_val hr2, hs1, hs2]

open ArithmeticFunction in
open scoped ArithmeticFunction.sigma in
private lemma not_b (b : ℕ) (hb : b ≤ 300) (h1 : 1 < b) (hodd : Odd b)
    (h : ∀ p : ℕ, p.Prime → p ∣ b → p ∣ σ 1 (b / p ^ b.factorization p)) : b = 135 := by
  have hcases : b ∈ (List.range 149).map (fun i => 2 * i + 3) := by
    rcases hodd with ⟨m, rfl⟩
    refine List.mem_map.mpr ⟨m - 1, List.mem_range.mpr (by omega), by omega⟩
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hcases
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; exact kill_1 (p := 3) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 5) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 7) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 3) (v := 2) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 11) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 13) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 5) (v := 1) (r := 3) (e := 1) (s := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 17) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 19) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 3) (v := 1) (r := 7) (e := 1) (s := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 23) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 5) (v := 2) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 3) (v := 3) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 29) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 31) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 11) (v := 1) (r := 3) (e := 1) (s := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 5) (v := 1) (r := 7) (e := 1) (s := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 37) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 3) (v := 1) (r := 13) (e := 1) (s := 14) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 41) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 43) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 5) (v := 1) (r := 3) (e := 2) (s := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 47) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 7) (v := 2) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 17) (v := 1) (r := 3) (e := 1) (s := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 53) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 5) (v := 1) (r := 11) (e := 1) (s := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 3) (v := 1) (r := 19) (e := 1) (s := 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 59) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 61) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 3) (v := 2) (r := 7) (e := 1) (s := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 5) (v := 1) (r := 13) (e := 1) (s := 14) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 67) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 23) (v := 1) (r := 3) (e := 1) (s := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 71) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 73) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 3) (v := 1) (r := 5) (e := 2) (s := 31) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 7) (v := 1) (r := 11) (e := 1) (s := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 79) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 3) (v := 4) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 83) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 5) (v := 1) (r := 17) (e := 1) (s := 18) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 29) (v := 1) (r := 3) (e := 1) (s := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 89) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 13) (v := 1) (r := 7) (e := 1) (s := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 3) (v := 1) (r := 31) (e := 1) (s := 32) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 19) (v := 1) (r := 5) (e := 1) (s := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 97) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 11) (v := 1) (r := 3) (e := 2) (s := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 101) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 103) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_rr (p := 5) (v := 1) (r1 := 3) (e1 := 1) (r2 := 7) (e2 := 1) (s1 := 4) (s2 := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 107) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 109) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 3) (v := 1) (r := 37) (e := 1) (s := 38) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 113) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 5) (v := 1) (r := 23) (e := 1) (s := 24) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 3) (v := 2) (r := 13) (e := 1) (s := 14) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 7) (v := 1) (r := 17) (e := 1) (s := 18) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 11) (v := 2) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 41) (v := 1) (r := 3) (e := 1) (s := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 5) (v := 3) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 127) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 3) (v := 1) (r := 43) (e := 1) (s := 44) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 131) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 7) (v := 1) (r := 19) (e := 1) (s := 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · rfl
  · exfalso; exact kill_1 (p := 137) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 139) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 47) (v := 1) (r := 3) (e := 1) (s := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 11) (v := 1) (r := 13) (e := 1) (s := 14) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 29) (v := 1) (r := 5) (e := 1) (s := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 7) (v := 2) (r := 3) (e := 1) (s := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 149) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 151) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 17) (v := 1) (r := 3) (e := 2) (s := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 5) (v := 1) (r := 31) (e := 1) (s := 32) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 157) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 53) (v := 1) (r := 3) (e := 1) (s := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 7) (v := 1) (r := 23) (e := 1) (s := 24) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 163) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_rr (p := 5) (v := 1) (r1 := 3) (e1 := 1) (r2 := 11) (e2 := 1) (s1 := 4) (s2 := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 167) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 13) (v := 2) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 3) (v := 2) (r := 19) (e := 1) (s := 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 173) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 5) (v := 2) (r := 7) (e := 1) (s := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 59) (v := 1) (r := 3) (e := 1) (s := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 179) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 181) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 3) (v := 1) (r := 61) (e := 1) (s := 62) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 5) (v := 1) (r := 37) (e := 1) (s := 38) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 11) (v := 1) (r := 17) (e := 1) (s := 18) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 3) (v := 3) (r := 7) (e := 1) (s := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 191) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 193) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_rr (p := 5) (v := 1) (r1 := 3) (e1 := 1) (r2 := 13) (e2 := 1) (s1 := 4) (s2 := 14) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 197) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 199) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 3) (v := 1) (r := 67) (e := 1) (s := 68) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 7) (v := 1) (r := 29) (e := 1) (s := 30) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 5) (v := 1) (r := 41) (e := 1) (s := 42) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 23) (v := 1) (r := 3) (e := 2) (s := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 11) (v := 1) (r := 19) (e := 1) (s := 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 211) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 71) (v := 1) (r := 3) (e := 1) (s := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 5) (v := 1) (r := 43) (e := 1) (s := 44) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 7) (v := 1) (r := 31) (e := 1) (s := 32) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 3) (v := 1) (r := 73) (e := 1) (s := 74) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 13) (v := 1) (r := 17) (e := 1) (s := 18) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 223) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 3) (v := 2) (r := 5) (e := 2) (s := 31) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 227) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 229) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_rr (p := 7) (v := 1) (r1 := 3) (e1 := 1) (r2 := 11) (e2 := 1) (s1 := 4) (s2 := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 233) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 5) (v := 1) (r := 47) (e := 1) (s := 48) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 3) (v := 1) (r := 79) (e := 1) (s := 80) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 239) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 241) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 3) (v := 5) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 5) (v := 1) (r := 7) (e := 2) (s := 57) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 13) (v := 1) (r := 19) (e := 1) (s := 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 83) (v := 1) (r := 3) (e := 1) (s := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 251) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 11) (v := 1) (r := 23) (e := 1) (s := 24) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_rr (p := 5) (v := 1) (r1 := 3) (e1 := 1) (r2 := 17) (e2 := 1) (s1 := 4) (s2 := 18) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 257) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 7) (v := 1) (r := 37) (e := 1) (s := 38) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 29) (v := 1) (r := 3) (e := 2) (s := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 263) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 5) (v := 1) (r := 53) (e := 1) (s := 54) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 89) (v := 1) (r := 3) (e := 1) (s := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 269) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 271) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_rr (p := 3) (v := 1) (r1 := 7) (e1 := 1) (r2 := 13) (e2 := 1) (s1 := 8) (s2 := 14) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 5) (v := 2) (r := 11) (e := 1) (s := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 277) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 3) (v := 2) (r := 31) (e := 1) (s := 32) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 281) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_1 (p := 283) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_rr (p := 19) (v := 1) (r1 := 3) (e1 := 1) (r2 := 5) (e2 := 1) (s1 := 4) (s2 := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 41) (v := 1) (r := 7) (e := 1) (s := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 17) (v := 2) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 3) (v := 1) (r := 97) (e := 1) (s := 98) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_1 (p := 293) (v := 1) (by norm_num) (by norm_num) (by norm_num) h
  · exfalso; exact kill_r (p := 59) (v := 1) (r := 5) (e := 1) (s := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 11) (v := 1) (r := 3) (e := 3) (s := 40) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h
  · exfalso; exact kill_r (p := 13) (v := 1) (r := 23) (e := 1) (s := 24) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) h

open ArithmeticFunction in
open scoped ArithmeticFunction.sigma in
theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H2_R2_H2_R1.H1 := by
  intro b k hb h1 hodd hk hcond
  have hb135 : b = 135 := not_b b hb h1 hodd hcond
  subst hb135
  have hsig : σ 1 135 = 240 := by
    have h135 : (135 : ℕ) = 3 ^ 3 * 5 ^ 1 := by norm_num
    rw [h135, sigma_mul_coprime (by decide), sigma_prime_pow_val (by norm_num),
      sigma_prime_pow_val (by norm_num)]
    decide
  rw [hsig]
  omega
