import OMAReductions.R_oeis_a291615_R1_H1_R1

-- Step oeis-a291615.R1.H1.R1.H1
-- Credit: @TurtlesMaster1

private def powModAux (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m
    else
      let h := powModAux a m fuel (e / 2)
      if e % 2 = 0 then (h * h) % m
      else (((h * h) % m) * (a % m)) % m

private lemma powModAux_lt (a m : ℕ) (hm : 0 < m) :
    ∀ fuel e, powModAux a m fuel e < m
  | 0, _ => Nat.mod_lt _ hm
  | fuel + 1, e => by
    simp only [powModAux]
    split_ifs <;> exact Nat.mod_lt _ hm

private lemma powModAux_spec (a m : ℕ) :
    ∀ fuel e, e < 2 ^ fuel → ((powModAux a m fuel e : ℕ) : ZMod m) = (a : ZMod m) ^ e
  | 0, e, he => by
    have h0 : e = 0 := by omega
    subst h0
    simp [powModAux, ZMod.natCast_mod]
  | fuel + 1, e, he => by
    simp only [powModAux]
    split_ifs with h0 hev
    · subst h0
      simp [ZMod.natCast_mod]
    · have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        omega
      have hih := powModAux_spec a m fuel (e / 2) hlt
      simp only [ZMod.natCast_mod, Nat.cast_mul, hih]
      rw [← pow_add, show e / 2 + e / 2 = e by omega]
    · have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        omega
      have hih := powModAux_spec a m fuel (e / 2) hlt
      simp only [ZMod.natCast_mod, Nat.cast_mul, hih]
      rw [← pow_add, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega]

private lemma mem_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) :
    ∀ {l : List ℕ}, (∀ r ∈ l, r.Prime) → q ∣ l.prod → q ∈ l
  | [], _, hd => by
    simp at hd
    exact absurd hd hq.ne_one
  | r :: rs, hall, hd => by
    rw [List.prod_cons] at hd
    have hr : r.Prime := hall r (List.mem_cons.mpr (Or.inl rfl))
    rcases hq.dvd_mul.mp hd with hqr | hqrs
    · have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp hqr
      exact List.mem_cons.mpr (Or.inl heq)
    · exact List.mem_cons.mpr (Or.inr (mem_of_prime_dvd_prod hq
        (fun x hx => hall x (List.mem_cons.mpr (Or.inr hx))) hqrs))

private lemma orderOf_cert (p a : ℕ) (qs : List ℕ)
    (hp1 : 1 < p) (hp_lt : p < 2 ^ 16)
    (hprod : qs.prod = p - 1) (hqs : ∀ q ∈ qs, q.Prime)
    (ha : powModAux a p 16 (p - 1) = 1)
    (hd : ∀ q ∈ qs, powModAux a p 16 ((p - 1) / q) ≠ 1) :
    orderOf (a : ZMod p) = p - 1 := by
  have hpow : (a : ZMod p) ^ (p - 1) = 1 := by
    rw [← powModAux_spec a p 16 (p - 1) (by omega), ha, Nat.cast_one]
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega) hpow
  intro q hq hqdvd
  have hq_mem : q ∈ qs := mem_of_prime_dvd_prod hq hqs (hprod.symm ▸ hqdvd)
  have hne := hd q hq_mem
  have hdiv_lt : (p - 1) / q < 2 ^ 16 := lt_of_le_of_lt (Nat.div_le_self (p - 1) q) (by omega)
  have hlt : powModAux a p 16 ((p - 1) / q) < p := powModAux_lt a p (by omega) 16 ((p - 1) / q)
  intro heq
  rw [← powModAux_spec a p 16 ((p - 1) / q) hdiv_lt] at heq
  have hmod : powModAux a p 16 ((p - 1) / q) % p = 1 % p :=
    (ZMod.natCast_eq_natCast_iff' (powModAux a p 16 ((p - 1) / q)) 1 p).mp (by simpa using heq)
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp1] at hmod
  exact hne hmod


private def countP : ℕ → ℕ
  | 0 => 0
  | k + 1 => countP k + if k.Prime then 1 else 0

private lemma nat_count_eq_countP : ∀ k, Nat.count Nat.Prime k = countP k
  | 0 => by simp [Nat.count_zero, countP]
  | k + 1 => by rw [Nat.count_succ, countP, nat_count_eq_countP k]

private lemma nth_2 : OMA.S_oeis_a291615.nthPrime 2 = 3 := by
  unfold OMA.S_oeis_a291615.nthPrime
  have hc : Nat.count Nat.Prime 3 = 1 := by
    rw [nat_count_eq_countP]; decide +kernel
  have hnth := Nat.nth_count (by decide +kernel : Nat.Prime 3)
  rw [hc] at hnth
  exact hnth

private lemma prim_2_nth : OMA.S_oeis_a291615.IsPrimitiveRootMod 2 (OMA.S_oeis_a291615.nthPrime 2) := by
  rw [nth_2]
  exact orderOf_cert 3 2 [2] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma nth_3 : OMA.S_oeis_a291615.nthPrime 3 = 5 := by
  unfold OMA.S_oeis_a291615.nthPrime
  have hc : Nat.count Nat.Prime 5 = 2 := by
    rw [nat_count_eq_countP]; decide +kernel
  have hnth := Nat.nth_count (by decide +kernel : Nat.Prime 5)
  rw [hc] at hnth
  exact hnth

private lemma prim_3_nth : OMA.S_oeis_a291615.IsPrimitiveRootMod 3 (OMA.S_oeis_a291615.nthPrime 3) := by
  rw [nth_3]
  exact orderOf_cert 5 3 [2, 2] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma nth_7 : OMA.S_oeis_a291615.nthPrime 7 = 17 := by
  unfold OMA.S_oeis_a291615.nthPrime
  have hc : Nat.count Nat.Prime 17 = 6 := by
    rw [nat_count_eq_countP]; decide +kernel
  have hnth := Nat.nth_count (by decide +kernel : Nat.Prime 17)
  rw [hc] at hnth
  exact hnth

private lemma prim_7_nth : OMA.S_oeis_a291615.IsPrimitiveRootMod 7 (OMA.S_oeis_a291615.nthPrime 7) := by
  rw [nth_7]
  exact orderOf_cert 17 7 [2, 2, 2, 2] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma nth_11 : OMA.S_oeis_a291615.nthPrime 11 = 31 := by
  unfold OMA.S_oeis_a291615.nthPrime
  have hc : Nat.count Nat.Prime 31 = 10 := by
    rw [nat_count_eq_countP]; decide +kernel
  have hnth := Nat.nth_count (by decide +kernel : Nat.Prime 31)
  rw [hc] at hnth
  exact hnth

private lemma prim_11_nth : OMA.S_oeis_a291615.IsPrimitiveRootMod 11 (OMA.S_oeis_a291615.nthPrime 11) := by
  rw [nth_11]
  exact orderOf_cert 31 11 [2, 3, 5] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma nth_41 : OMA.S_oeis_a291615.nthPrime 41 = 179 := by
  unfold OMA.S_oeis_a291615.nthPrime
  have hc : Nat.count Nat.Prime 179 = 40 := by
    rw [nat_count_eq_countP]; decide +kernel
  have hnth := Nat.nth_count (by decide +kernel : Nat.Prime 179)
  rw [hc] at hnth
  exact hnth

private lemma prim_41_nth : OMA.S_oeis_a291615.IsPrimitiveRootMod 41 (OMA.S_oeis_a291615.nthPrime 41) := by
  rw [nth_41]
  exact orderOf_cert 179 41 [2, 89] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma nth_83 : OMA.S_oeis_a291615.nthPrime 83 = 431 := by
  unfold OMA.S_oeis_a291615.nthPrime
  have hc : Nat.count Nat.Prime 431 = 82 := by
    rw [nat_count_eq_countP]; decide +kernel
  have hnth := Nat.nth_count (by decide +kernel : Nat.Prime 431)
  rw [hc] at hnth
  exact hnth

private lemma prim_83_nth : OMA.S_oeis_a291615.IsPrimitiveRootMod 83 (OMA.S_oeis_a291615.nthPrime 83) := by
  rw [nth_83]
  exact orderOf_cert 431 83 [2, 5, 43] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private abbrev FiltP (p : ℕ) : Prop :=
  ¬ p.Prime ∨ p ≤ 100 ∨ p % 4 ≠ 1 ∨ p = 257 ∨ p = 101 ∨ p = 109 ∨ p = 113 ∨ p = 137 ∨ p = 149 ∨ p = 157 ∨ p = 173 ∨ p = 181 ∨ p = 193 ∨ p = 197 ∨ p = 229 ∨ p = 233 ∨ p = 241 ∨ p = 269 ∨ p = 277 ∨ p = 281 ∨ p = 293

private lemma fp_0 : ∀ k < 50, FiltP (0 + k) := by decide +kernel
private lemma fp_1 : ∀ k < 50, FiltP (50 + k) := by decide +kernel
private lemma fp_2 : ∀ k < 50, FiltP (100 + k) := by decide +kernel
private lemma fp_3 : ∀ k < 50, FiltP (150 + k) := by decide +kernel
private lemma fp_4 : ∀ k < 50, FiltP (200 + k) := by decide +kernel
private lemma fp_5 : ∀ k < 51, FiltP (250 + k) := by decide +kernel

private lemma filt_le_300 (p : ℕ) (hp : p ≤ 300) : FiltP p := by
  have castF : ∀ {a b : ℕ}, a = b → FiltP a → FiltP b := fun e h => e ▸ h
  by_cases h0 : p < 50
  · exact castF (show 0 + p = p by omega) (fp_0 p h0)
  · by_cases h1 : p < 100
    · exact castF (show 50 + (p - 50) = p by omega) (fp_1 (p - 50) (by omega))
    · by_cases h2 : p < 150
      · exact castF (show 100 + (p - 100) = p by omega) (fp_2 (p - 100) (by omega))
      · by_cases h3 : p < 200
        · exact castF (show 150 + (p - 150) = p by omega) (fp_3 (p - 150) (by omega))
        · by_cases h4 : p < 250
          · exact castF (show 200 + (p - 200) = p by omega) (fp_4 (p - 200) (by omega))
          · exact castF (show 250 + (p - 250) = p by omega) (fp_5 (p - 250) (by omega))

theorem OMA.solution : OMA.R_oeis_a291615_R1_H1_R1.H1 := by
  intro p hle hp h100 hm4 hnotf
  rcases filt_le_300 p hle with h | h | h | rfl | hmem
  · exact absurd hp h
  · omega
  · exact absurd hm4 h
  · exact absurd ⟨8, by decide⟩ hnotf
  · rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨2, by decide +kernel, by omega, ?_, prim_2_nth⟩
      exact orderOf_cert 101 2 [2, 2, 5, 5] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨11, by decide +kernel, by omega, ?_, prim_11_nth⟩
      exact orderOf_cert 109 11 [2, 2, 3, 3, 3] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨3, by decide +kernel, by omega, ?_, prim_3_nth⟩
      exact orderOf_cert 113 3 [2, 2, 2, 2, 7] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨3, by decide +kernel, by omega, ?_, prim_3_nth⟩
      exact orderOf_cert 137 3 [2, 2, 2, 17] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨2, by decide +kernel, by omega, ?_, prim_2_nth⟩
      exact orderOf_cert 149 2 [2, 2, 37] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨83, by decide +kernel, by omega, ?_, prim_83_nth⟩
      exact orderOf_cert 157 83 [2, 2, 3, 13] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨2, by decide +kernel, by omega, ?_, prim_2_nth⟩
      exact orderOf_cert 173 2 [2, 2, 43] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨2, by decide +kernel, by omega, ?_, prim_2_nth⟩
      exact orderOf_cert 181 2 [2, 2, 3, 3, 5] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨41, by decide +kernel, by omega, ?_, prim_41_nth⟩
      exact orderOf_cert 193 41 [2, 2, 2, 2, 2, 2, 3] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨2, by decide +kernel, by omega, ?_, prim_2_nth⟩
      exact orderOf_cert 197 2 [2, 2, 7, 7] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨7, by decide +kernel, by omega, ?_, prim_7_nth⟩
      exact orderOf_cert 229 7 [2, 2, 3, 19] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨3, by decide +kernel, by omega, ?_, prim_3_nth⟩
      exact orderOf_cert 233 3 [2, 2, 2, 29] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨7, by decide +kernel, by omega, ?_, prim_7_nth⟩
      exact orderOf_cert 241 7 [2, 2, 2, 2, 3, 5] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨2, by decide +kernel, by omega, ?_, prim_2_nth⟩
      exact orderOf_cert 269 2 [2, 2, 67] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨11, by decide +kernel, by omega, ?_, prim_11_nth⟩
      exact orderOf_cert 277 11 [2, 2, 3, 23] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨3, by decide +kernel, by omega, ?_, prim_3_nth⟩
      exact orderOf_cert 281 3 [2, 2, 2, 5, 7] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨2, by decide +kernel, by omega, ?_, prim_2_nth⟩
      exact orderOf_cert 293 2 [2, 2, 73] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
