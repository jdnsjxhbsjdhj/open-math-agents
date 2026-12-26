import OMAReductions.R_oeis_a260947_R1_H2_R1_H1_R1

-- Step oeis-a260947.R1.H2.R1.H1.R1.H1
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

private lemma isPrimRoot_cert (p a : ℕ) (qs : List ℕ)
    (hp1 : 1 < p) (hp_lt : p < 2 ^ 16)
    (hprod : qs.prod = p - 1) (hqs : ∀ q ∈ qs, q.Prime)
    (ha : powModAux a p 16 (p - 1) = 1)
    (hd : ∀ q ∈ qs, powModAux a p 16 ((p - 1) / q) ≠ 1) :
    IsPrimitiveRoot (a : ZMod p) (p - 1) := by
  have hpow : (a : ZMod p) ^ (p - 1) = 1 := by
    rw [← powModAux_spec a p 16 (p - 1) (by omega), ha, Nat.cast_one]
  have hord : orderOf (a : ZMod p) = p - 1 := by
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
  exact { pow_eq_one := hpow, dvd_of_pow_eq_one := fun l hl => hord ▸ orderOf_dvd_of_pow_eq_one hl }

private abbrev Filter1 (p : ℕ) : Prop :=
  ¬ p.Prime ∨ p < 37 ∨ p % 4 ≠ 3 ∨ (p - 1) % 3 = 0 ∨ ((p - 1) / 2).Prime ∨ (p - 1) % 5 ≠ 0 ∨
    p = 71 ∨ p = 131 ∨ p = 191 ∨ p = 251

private lemma filt_0 : ∀ k < 50, Filter1 (0 + k) := by decide +kernel
private lemma filt_1 : ∀ k < 50, Filter1 (50 + k) := by decide +kernel
private lemma filt_2 : ∀ k < 50, Filter1 (100 + k) := by decide +kernel
private lemma filt_3 : ∀ k < 50, Filter1 (150 + k) := by decide +kernel
private lemma filt_4 : ∀ k < 50, Filter1 (200 + k) := by decide +kernel
private lemma filt_5 : ∀ k < 51, Filter1 (250 + k) := by decide +kernel

private lemma filt_le_300 (p : ℕ) (hp : p ≤ 300) : Filter1 p := by
  by_cases h0 : p < 50
  · have := filt_0 p h0; simpa using this
  · by_cases h1 : p < 100
    · have := filt_1 (p - 50) (by omega); rwa [show 50 + (p - 50) = p by omega] at this
    · by_cases h2 : p < 150
      · have := filt_2 (p - 100) (by omega); rwa [show 100 + (p - 100) = p by omega] at this
      · by_cases h3 : p < 200
        · have := filt_3 (p - 150) (by omega); rwa [show 150 + (p - 150) = p by omega] at this
        · by_cases h4 : p < 250
          · have := filt_4 (p - 200) (by omega); rwa [show 200 + (p - 200) = p by omega] at this
          · have := filt_5 (p - 250) (by omega); rwa [show 250 + (p - 250) = p by omega] at this

theorem OMA.solution : OMA.R_oeis_a260947_R1_H2_R1_H1_R1.H1 := by
  intro p hle hp h37 hm4 hnd3 hnsafe h5
  have h3 : (p - 1) % 3 ≠ 0 := by rwa [Nat.dvd_iff_mod_eq_zero] at hnd3
  have h5' : (p - 1) % 5 = 0 := Nat.dvd_iff_mod_eq_zero.mp h5
  rcases filt_le_300 p hle with h | h | h | h | h | h | rfl | rfl | rfl | rfl
  · exact absurd hp h
  · omega
  · exact absurd hm4 h
  · exact absurd h h3
  · exact absurd h hnsafe
  · exact absurd h5' h
  · refine ⟨7, 21, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
    · exact isPrimRoot_cert 71 7 [2, 5, 7] (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    · exact isPrimRoot_cert 71 21 [2, 5, 7] (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    · exact isPrimRoot_cert 71 28 [2, 5, 7] (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    · exact isPrimRoot_cert 71 (7 * 21 * (7 + 21)) [2, 5, 7] (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · refine ⟨2, 6, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
    · exact isPrimRoot_cert 131 2 [2, 5, 13] (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    · exact isPrimRoot_cert 131 6 [2, 5, 13] (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    · exact isPrimRoot_cert 131 8 [2, 5, 13] (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    · exact isPrimRoot_cert 131 (2 * 6 * (2 + 6)) [2, 5, 13] (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · refine ⟨19, 28, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
    · exact isPrimRoot_cert 191 19 [2, 5, 19] (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    · exact isPrimRoot_cert 191 28 [2, 5, 19] (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    · exact isPrimRoot_cert 191 47 [2, 5, 19] (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    · exact isPrimRoot_cert 191 (19 * 28 * (19 + 28)) [2, 5, 19] (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · refine ⟨6, 18, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
    · exact isPrimRoot_cert 251 6 [2, 5, 5, 5] (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    · exact isPrimRoot_cert 251 18 [2, 5, 5, 5] (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    · exact isPrimRoot_cert 251 24 [2, 5, 5, 5] (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    · exact isPrimRoot_cert 251 (6 * 18 * (6 + 18)) [2, 5, 5, 5] (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
