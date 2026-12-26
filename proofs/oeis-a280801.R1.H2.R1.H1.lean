import OMAReductions.R_oeis_a280801_R1_H2_R1

-- Credit: @vavo

private theorem factor_mem (ds : List ℕ) (q : ℕ) (hq : q.Prime)
    (hd : q ∣ ds.prod) (hp : ∀ d ∈ ds, Nat.Prime d) : q ∈ ds := by
  induction ds with
  | nil => exact (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | cons a l ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hp a (by simp))).mp h))
    · exact List.mem_cons.mpr (.inr (ih h fun d hm => hp d (by simp [hm])))

private def power {p : ℕ} (g : ZMod p) : ℕ → ℕ → ZMod p
  | 0, _ => 1
  | k+1, e => power g k (e/2) ^ 2 * g ^ (e%2)

private theorem power_eq {p : ℕ} (g : ZMod p) (k e : ℕ) (h : e < 2^k) :
    power g k e = g ^ e := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this,power]
  | succ k ih =>
    rw [pow_succ] at h
    rw [power, ih _ (by omega), ← pow_mul, ← pow_add]
    congr 1
    omega


private def test (p g k : ℕ) (ds : List ℕ) : Bool :=
  decide (ds.prod = p-1 ∧ p < 2^k ∧ power (g : ZMod p) k (p-1) = 1) &&
    ds.all (fun d => decide (power (g : ZMod p) k ((p-1)/d) ≠ 1))

private theorem certify {p : ℕ} (g k : ℕ) (ds : List ℕ) (h : test p g k ds = true)
    (hp : ∀ d ∈ ds, Nat.Prime d) : p.Prime := by
  simp only [test,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨he,hl,ha⟩,hd⟩ := h
  apply lucas_primality p g
  · rw [← power_eq _ k _ (by omega)]
    exact ha
  intro q hq hdiv
  rw [← power_eq _ k _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
  exact hd q (factor_mem ds q hq (he.symm ▸ hdiv) hp)

private theorem prime0 : Nat.Prime 7023617 := by
  apply certify 3 23 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 19, 19, 19] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime1 : Nat.Prime 32969633 := by
  apply certify 3 25 [2, 2, 2, 2, 2, 101, 101, 101] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime2 : Nat.Prime 2450087 := by
  apply certify 5 22 [2, 107, 107, 107] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime3 : Nat.Prime 82283297 := by
  apply certify 3 27 [2, 2, 2, 2, 2, 137, 137, 137] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime4 : Nat.Prime 6615899 := by
  apply certify 2 23 [2, 149, 149, 149] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime5 : Nat.Prime 216216653057 := by
  apply certify 3 38 [2, 2, 2, 2, 2, 2, 2, 2, 61, 61, 61, 61, 61] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

private theorem prime6 : Nat.Prime 652998988115148981617 := by
  apply certify 3 70 [2, 2, 2, 2, 151, 151, 151, 151, 151, 151, 151, 151, 151] (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a280801_R1_H2_R1.H1 := by
  intro n lo hi h
  obtain ⟨i,he⟩ : ∃ i : ℕ, n = 2*i := ⟨n/2,by omega⟩
  have l : 1 ≤ i := by omega
  have u : i ≤ 151 := by omega
  subst n
  clear lo hi h
  interval_cases i
  · refine ⟨1, (2 ^ (2+1)) * (1), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (2 ^ (2+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 2, Nat.totient_one]; decide +kernel
  · refine ⟨1, (2 ^ (3+1)) * (1), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (2 ^ (3+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 3, Nat.totient_one]; decide +kernel
  · refine ⟨1, (13 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (13 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 13) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (2 ^ (4+1)) * (1), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (2 ^ (4+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 4, Nat.totient_one]; decide +kernel
  · refine ⟨1, (11 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (11 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 11) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (13 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (13 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 13) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (29 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (29 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 29) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (2 ^ (5+1)) * (1), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (2 ^ (5+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 5, Nat.totient_one]; decide +kernel
  · refine ⟨1, (37 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (37 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 37) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (41 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (41 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 41) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (23 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (23 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 23) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (13 ^ (0+1)) * ((2 ^ (2+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (13 ^ (0+1)) ((2 ^ (2+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 13) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (2+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 2, Nat.totient_one]; decide +kernel
  · refine ⟨1, (53 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (53 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 53) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (29 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (29 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 29) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (61 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (61 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 61) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (2 ^ (6+1)) * (1), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (2 ^ (6+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 6, Nat.totient_one]; decide +kernel
  · refine ⟨2, (17 ^ (2+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (17 ^ (2+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 17) 2, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (73 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (73 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 73) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨3, (27437 ^ (0+1)) * ((2 ^ (4+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (27437 ^ (0+1)) ((2 ^ (4+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 27437) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (4+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 4, Nat.totient_one]; decide +kernel
  · refine ⟨1, (41 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (41 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 41) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (43 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (43 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 43) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (89 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (89 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 89) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (47 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (47 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 47) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (97 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (97 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 97) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (101 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (101 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 101) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (53 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (53 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 53) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (109 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (109 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 109) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (113 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (113 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 113) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (59 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (59 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 59) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (61 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (61 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 61) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨2, (15377 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (15377 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 15377) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (2 ^ (7+1)) * (1), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (2 ^ (7+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 7, Nat.totient_one]; decide +kernel
  · refine ⟨1, (67 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (67 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 67) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (137 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (137 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 137) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (71 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (71 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 71) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (73 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (73 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 73) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (149 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (149 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 149) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨3, (27437 ^ (0+1)) * ((2 ^ (7+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (27437 ^ (0+1)) ((2 ^ (7+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 27437) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (7+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 7, Nat.totient_one]; decide +kernel
  · refine ⟨1, (157 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (157 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 157) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (41 ^ (0+1)) * ((2 ^ (2+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (41 ^ (0+1)) ((2 ^ (2+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 41) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (2+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 2, Nat.totient_one]; decide +kernel
  · refine ⟨1, (83 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (83 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 83) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (43 ^ (0+1)) * ((2 ^ (2+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (43 ^ (0+1)) ((2 ^ (2+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 43) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (2+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 2, Nat.totient_one]; decide +kernel
  · refine ⟨1, (173 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (173 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 173) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (89 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (89 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 89) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (181 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (181 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 181) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (47 ^ (0+1)) * ((2 ^ (2+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (47 ^ (0+1)) ((2 ^ (2+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 47) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (2+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 2, Nat.totient_one]; decide +kernel
  · refine ⟨2, (8837 ^ (0+1)) * ((2 ^ (2+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (8837 ^ (0+1)) ((2 ^ (2+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 8837) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (2+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 2, Nat.totient_one]; decide +kernel
  · refine ⟨1, (193 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (193 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 193) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (197 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (197 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 197) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (101 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (101 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 101) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (103 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (103 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 103) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (53 ^ (0+1)) * ((2 ^ (2+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (53 ^ (0+1)) ((2 ^ (2+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 53) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (2+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 2, Nat.totient_one]; decide +kernel
  · refine ⟨1, (107 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (107 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 107) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (109 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (109 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 109) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (23 ^ (0+1)) * ((11 ^ (0+1)) * ((2 ^ (0+1)) * (1))), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (23 ^ (0+1)) ((11 ^ (0+1)) * ((2 ^ (0+1)) * (1)))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 23) 0, Nat.totient_mul (by decide : Nat.Coprime (11 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 11) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (113 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (113 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 113) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (229 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (229 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 229) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (233 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (233 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 233) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨2, (55697 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (55697 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 55697) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (241 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (241 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 241) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨5, (216216653057 ^ (0+1)) * ((2 ^ (2+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (216216653057 ^ (0+1)) ((2 ^ (2+1)) * (1))), Nat.totient_prime_pow_succ prime5 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (2+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 2, Nat.totient_one]; decide +kernel
  · refine ⟨2, (15377 ^ (0+1)) * ((2 ^ (2+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (15377 ^ (0+1)) ((2 ^ (2+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 15377) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (2+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 2, Nat.totient_one]; decide +kernel
  · refine ⟨1, (127 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (127 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 127) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (2 ^ (8+1)) * (1), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (2 ^ (8+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 8, Nat.totient_one]; decide +kernel
  · refine ⟨1, (131 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (131 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 131) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (67 ^ (0+1)) * ((2 ^ (2+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (67 ^ (0+1)) ((2 ^ (2+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 67) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (2+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 2, Nat.totient_one]; decide +kernel
  · refine ⟨1, (269 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (269 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 269) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (137 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (137 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 137) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (277 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (277 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 277) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (281 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (281 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 281) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨2, (80657 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (80657 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 80657) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (73 ^ (0+1)) * ((2 ^ (2+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (73 ^ (0+1)) ((2 ^ (2+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 73) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (2+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 2, Nat.totient_one]; decide +kernel
  · refine ⟨1, (293 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (293 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 293) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (149 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (149 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 149) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (151 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (151 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 151) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨3, (7023617 ^ (0+1)) * ((2 ^ (2+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (7023617 ^ (0+1)) ((2 ^ (2+1)) * (1))), Nat.totient_prime_pow_succ prime0 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (2+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 2, Nat.totient_one]; decide +kernel
  · refine ⟨2, (3389 ^ (0+1)) * ((29 ^ (0+1)) * ((2 ^ (0+1)) * (1))), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (3389 ^ (0+1)) ((29 ^ (0+1)) * ((2 ^ (0+1)) * (1)))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 3389) 0, Nat.totient_mul (by decide : Nat.Coprime (29 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 29) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (313 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (313 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 313) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (317 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (317 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 317) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (41 ^ (0+1)) * ((2 ^ (3+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (41 ^ (0+1)) ((2 ^ (3+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 41) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (3+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 3, Nat.totient_one]; decide +kernel
  · refine ⟨1, (163 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (163 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 163) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (83 ^ (0+1)) * ((2 ^ (2+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (83 ^ (0+1)) ((2 ^ (2+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 83) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (2+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 2, Nat.totient_one]; decide +kernel
  · refine ⟨1, (167 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (167 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 167) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (337 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (337 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 337) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨3, (8501 ^ (0+1)) * ((17 ^ (2+1)) * ((2 ^ (0+1)) * (1))), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (8501 ^ (0+1)) ((17 ^ (2+1)) * ((2 ^ (0+1)) * (1)))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 8501) 0, Nat.totient_mul (by decide : Nat.Coprime (17 ^ (2+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 17) 2, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (173 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (173 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 173) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (349 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (349 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 349) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (353 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (353 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 353) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (179 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (179 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 179) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (181 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (181 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 181) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨2, (4733 ^ (0+1)) * ((29 ^ (0+1)) * ((2 ^ (0+1)) * (1))), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (4733 ^ (0+1)) ((29 ^ (0+1)) * ((2 ^ (0+1)) * (1)))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 4733) 0, Nat.totient_mul (by decide : Nat.Coprime (29 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 29) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (47 ^ (0+1)) * ((2 ^ (3+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (47 ^ (0+1)) ((2 ^ (3+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 47) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (3+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 3, Nat.totient_one]; decide +kernel
  · refine ⟨1, (373 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (373 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 373) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨2, (8837 ^ (0+1)) * ((2 ^ (4+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (8837 ^ (0+1)) ((2 ^ (4+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 8837) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (4+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 4, Nat.totient_one]; decide +kernel
  · refine ⟨1, (191 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (191 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 191) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (193 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (193 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 193) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (389 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (389 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 389) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (197 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (197 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 197) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (397 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (397 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 397) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (401 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (401 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 401) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨3, (32969633 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (32969633 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ prime1 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (409 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (409 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 409) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨2, (42437 ^ (0+1)) * ((2 ^ (2+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (42437 ^ (0+1)) ((2 ^ (2+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 42437) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (2+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 2, Nat.totient_one]; decide +kernel
  · refine ⟨1, (53 ^ (0+1)) * ((2 ^ (3+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (53 ^ (0+1)) ((2 ^ (3+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 53) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (3+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 3, Nat.totient_one]; decide +kernel
  · refine ⟨1, (421 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (421 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 421) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (107 ^ (0+1)) * ((2 ^ (2+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (107 ^ (0+1)) ((2 ^ (2+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 107) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (2+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 2, Nat.totient_one]; decide +kernel
  · refine ⟨3, (2450087 ^ (0+1)) * ((2 ^ (5+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (2450087 ^ (0+1)) ((2 ^ (5+1)) * (1))), Nat.totient_prime_pow_succ prime2 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (5+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 5, Nat.totient_one]; decide +kernel
  · refine ⟨1, (433 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (433 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 433) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨2, (190097 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (190097 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 190097) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (23 ^ (0+1)) * ((11 ^ (0+1)) * ((2 ^ (1+1)) * (1))), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (23 ^ (0+1)) ((11 ^ (0+1)) * ((2 ^ (1+1)) * (1)))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 23) 0, Nat.totient_mul (by decide : Nat.Coprime (11 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 11) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (223 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (223 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 223) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (449 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (449 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 449) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (227 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (227 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 227) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (457 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (457 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 457) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (461 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (461 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 461) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (233 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (233 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 233) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (79 ^ (0+1)) * ((7 ^ (0+1)) * ((2 ^ (0+1)) * (1))), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (79 ^ (0+1)) ((7 ^ (0+1)) * ((2 ^ (0+1)) * (1)))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 79) 0, Nat.totient_mul (by decide : Nat.Coprime (7 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 7) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨2, (55697 ^ (0+1)) * ((2 ^ (2+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (55697 ^ (0+1)) ((2 ^ (2+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 55697) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (2+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 2, Nat.totient_one]; decide +kernel
  · refine ⟨1, (239 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (239 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 239) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (241 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (241 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 241) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨2, (2663 ^ (0+1)) * ((89 ^ (0+1)) * ((2 ^ (0+1)) * (1))), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (2663 ^ (0+1)) ((89 ^ (0+1)) * ((2 ^ (0+1)) * (1)))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2663) 0, Nat.totient_mul (by decide : Nat.Coprime (89 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 89) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨5, (216216653057 ^ (0+1)) * ((2 ^ (7+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (216216653057 ^ (0+1)) ((2 ^ (7+1)) * (1))), Nat.totient_prime_pow_succ prime5 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (7+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 7, Nat.totient_one]; decide +kernel
  · refine ⟨1, (83 ^ (0+1)) * ((7 ^ (0+1)) * ((2 ^ (0+1)) * (1))), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (83 ^ (0+1)) ((7 ^ (0+1)) * ((2 ^ (0+1)) * (1)))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 83) 0, Nat.totient_mul (by decide : Nat.Coprime (7 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 7) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨2, (246017 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (246017 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 246017) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (251 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (251 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 251) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (127 ^ (0+1)) * ((2 ^ (2+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (127 ^ (0+1)) ((2 ^ (2+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 127) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (2+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 2, Nat.totient_one]; decide +kernel
  · refine ⟨1, (509 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (509 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 509) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (2 ^ (9+1)) * (1), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (2 ^ (9+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 9, Nat.totient_one]; decide +kernel
  · refine ⟨2, (1549 ^ (0+1)) * ((173 ^ (0+1)) * ((2 ^ (0+1)) * (1))), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (1549 ^ (0+1)) ((173 ^ (0+1)) * ((2 ^ (0+1)) * (1)))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 1549) 0, Nat.totient_mul (by decide : Nat.Coprime (173 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 173) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (521 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (521 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 521) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (263 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (263 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 263) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (89 ^ (0+1)) * ((7 ^ (0+1)) * ((2 ^ (0+1)) * (1))), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (89 ^ (0+1)) ((7 ^ (0+1)) * ((2 ^ (0+1)) * (1)))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 89) 0, Nat.totient_mul (by decide : Nat.Coprime (7 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 7) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨3, (192053 ^ (0+1)) * ((197 ^ (0+1)) * ((2 ^ (2+1)) * (1))), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (192053 ^ (0+1)) ((197 ^ (0+1)) * ((2 ^ (2+1)) * (1)))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 192053) 0, Nat.totient_mul (by decide : Nat.Coprime (197 ^ (0+1)) ((2 ^ (2+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 197) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (2+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 2, Nat.totient_one]; decide +kernel
  · refine ⟨1, (269 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (269 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 269) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (541 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (541 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 541) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (137 ^ (0+1)) * ((2 ^ (2+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (137 ^ (0+1)) ((2 ^ (2+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 137) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (2+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 2, Nat.totient_one]; decide +kernel
  · refine ⟨3, (82283297 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (82283297 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ prime3 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (277 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (277 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 277) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (557 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (557 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 557) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (281 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (281 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 281) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (283 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (283 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 283) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (569 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (569 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 569) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨2, (3719 ^ (0+1)) * ((89 ^ (0+1)) * ((2 ^ (0+1)) * (1))), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (3719 ^ (0+1)) ((89 ^ (0+1)) * ((2 ^ (0+1)) * (1)))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 3719) 0, Nat.totient_mul (by decide : Nat.Coprime (89 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 89) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (577 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (577 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 577) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (59 ^ (0+1)) * ((11 ^ (0+1)) * ((2 ^ (0+1)) * (1))), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (59 ^ (0+1)) ((11 ^ (0+1)) * ((2 ^ (0+1)) * (1)))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 59) 0, Nat.totient_mul (by decide : Nat.Coprime (11 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 11) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨1, (293 ^ (0+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (293 ^ (0+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 293) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (7 ^ (2+1)) * ((2 ^ (1+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (7 ^ (2+1)) ((2 ^ (1+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 7) 2, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (1+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 1, Nat.totient_one]; decide +kernel
  · refine ⟨1, (593 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (593 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 593) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨3, (6615899 ^ (0+1)) * ((2 ^ (5+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (6615899 ^ (0+1)) ((2 ^ (5+1)) * (1))), Nat.totient_prime_pow_succ prime4 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (5+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 5, Nat.totient_one]; decide +kernel
  · refine ⟨1, (601 ^ (0+1)) * ((2 ^ (0+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (601 ^ (0+1)) ((2 ^ (0+1)) * (1))), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 601) 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (0+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 0, Nat.totient_one]; decide +kernel
  · refine ⟨9, (652998988115148981617 ^ (0+1)) * ((2 ^ (14+1)) * (1)), by decide, ?_⟩
    rw [Nat.totient_mul (by decide : Nat.Coprime (652998988115148981617 ^ (0+1)) ((2 ^ (14+1)) * (1))), Nat.totient_prime_pow_succ prime6 0, Nat.totient_mul (by decide : Nat.Coprime (2 ^ (14+1)) (1)), Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2) 14, Nat.totient_one]; decide +kernel
