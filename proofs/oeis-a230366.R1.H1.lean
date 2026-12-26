import OMAReductions.R_oeis_a230366_R1

-- Step oeis-a230366.R1.H1: hypothesis H1 of reduction oeis-a230366.R1
-- Credit: @markgoho

namespace OMA_oeis_a230366_R1_H1

open OMA.S_oeis_a230366

private lemma sq_sub_mod_eq {N k : ℕ} (hk : k ≤ N) :
    (N - k) ^ 2 % N = k ^ 2 % N := by
  have h1 : (N - k) ^ 2 + 2 * N * k = N * N + k ^ 2 := by
    zify [hk]
    ring
  have h2 : ((N - k) ^ 2 + 2 * N * k) % N = (N * N + k ^ 2) % N := congrArg (· % N) h1
  rw [show 2 * N * k = N * (2 * k) by ring, Nat.add_mul_mod_self_left,
      Nat.mul_add_mod] at h2
  exact h2

private lemma dvd_of_squarefree_dvd_sq {n : ℕ} (hsq : Squarefree n) :
    ∀ k : ℕ, n ∣ k ^ 2 → n ∣ k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k hdk
    by_cases hn0 : n = 0
    · subst hn0; simpa using hdk
    by_cases hn1 : n = 1
    · subst hn1; exact one_dvd k
    have hn2 : 2 ≤ n := by omega
    set p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpn : p ∣ n := Nat.minFac_dvd n
    obtain ⟨q, hnq⟩ := hpn
    have hq_lt : q < n := by
      have hp2 : 2 ≤ p := hp.two_le
      have hq_pos : 0 < q := by
        by_contra hq0
        have : q = 0 := by omega
        rw [this, mul_zero] at hnq
        exact hn0 hnq
      nlinarith
    have hsq_q : Squarefree q := by
      rw [hnq] at hsq
      exact hsq.of_mul_right
    have hnot_pq : ¬ p ∣ q := by
      intro hpq
      obtain ⟨r, rfl⟩ := hpq
      rw [hnq] at hsq
      have hpp : p * p ∣ p * (p * r) := ⟨r, by ring⟩
      have hu : IsUnit p := hsq p hpp
      exact hp.not_isUnit hu
    have hcop : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr hnot_pq
    have hpk : p ∣ k := hp.dvd_of_dvd_pow (dvd_trans ⟨q, hnq⟩ hdk)
    have hqk : q ∣ k := ih q hq_lt hsq_q k (dvd_trans ⟨p, by rw [hnq, mul_comm]⟩ hdk)
    rw [hnq]
    exact hcop.mul_dvd_of_dvd_of_dvd hpk hqk

private lemma exists_sq_add_one_dvd_prime {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∃ c : ℕ, p ∣ c ^ 2 + 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hne3 : p % 4 ≠ 3 := by omega
  obtain ⟨x, hx⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr hne3
  refine ⟨x.val, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, sq, ← hx]
  ring

private lemma exists_sq_add_one_dvd_two_mul :
    ∀ m : ℕ, Odd m → Squarefree m → (∀ p : ℕ, p.Prime → p ∣ m → p % 4 = 1) →
      ∃ c : ℕ, 2 * m ∣ c ^ 2 + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hodd hsq hmod4
    by_cases hm1 : m = 1
    · subst hm1
      exact ⟨1, by decide⟩
    have hm_pos : 0 < m := by
      obtain ⟨t, rfl⟩ := hodd; omega
    have hm2 : 2 ≤ m := by omega
    set p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpm : p ∣ m := Nat.minFac_dvd m
    obtain ⟨q, hmq⟩ := hpm
    have hq_pos : 0 < q := by
      by_contra hq0
      have : q = 0 := by omega
      rw [this, mul_zero] at hmq
      omega
    have hq_lt : q < m := by
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    have hq_odd : Odd q := by
      rw [hmq] at hodd
      exact (Nat.odd_mul.mp hodd).2
    have hq_sq : Squarefree q := by
      rw [hmq] at hsq
      exact hsq.of_mul_right
    have hq_mod4 : ∀ r : ℕ, r.Prime → r ∣ q → r % 4 = 1 := fun r hr hrq =>
      hmod4 r hr (dvd_trans hrq ⟨p, by rw [hmq, mul_comm]⟩)
    obtain ⟨c1, hc1⟩ := ih q hq_lt hq_odd hq_sq hq_mod4
    have hp4 : p % 4 = 1 := hmod4 p hp ⟨q, hmq⟩
    obtain ⟨c2, hc2⟩ := exists_sq_add_one_dvd_prime hp hp4
    have hnot_pq : ¬ p ∣ q := by
      intro hpq
      obtain ⟨r, rfl⟩ := hpq
      rw [hmq] at hsq
      exact hp.not_isUnit (hsq p ⟨r, by ring⟩)
    have hp_ne2 : p ≠ 2 := by omega
    have hnot_p2 : ¬ p ∣ 2 := by
      intro h
      have hle := Nat.le_of_dvd (by decide) h
      have hp2 := hp.two_le
      omega
    have hcop_pq : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr hnot_pq
    have hcop_p2 : Nat.Coprime p 2 := (hp.coprime_iff_not_dvd).mpr hnot_p2
    have hcop : Nat.Coprime (2 * q) p := (hcop_p2.mul_right hcop_pq).symm
    obtain ⟨c, hc_mod1, hc_mod2⟩ := Nat.chineseRemainder hcop c1 c2
    refine ⟨c, ?_⟩
    have h1 : 2 * q ∣ c ^ 2 + 1 := by
      have hsq_mod : c ^ 2 + 1 ≡ c1 ^ 2 + 1 [MOD 2 * q] := (hc_mod1.pow 2).add_right 1
      have h0 : (c ^ 2 + 1) % (2 * q) = (c1 ^ 2 + 1) % (2 * q) := hsq_mod
      rw [Nat.dvd_iff_mod_eq_zero, h0, ← Nat.dvd_iff_mod_eq_zero]
      exact hc1
    have h2 : p ∣ c ^ 2 + 1 := by
      have hsq_mod : c ^ 2 + 1 ≡ c2 ^ 2 + 1 [MOD p] := (hc_mod2.pow 2).add_right 1
      have h0 : (c ^ 2 + 1) % p = (c2 ^ 2 + 1) % p := hsq_mod
      rw [Nat.dvd_iff_mod_eq_zero, h0, ← Nat.dvd_iff_mod_eq_zero]
      exact hc2
    rw [hmq, show 2 * (p * q) = (2 * q) * p by ring]
    exact hcop.mul_dvd_of_dvd_of_dvd h1 h2

private lemma squarefree_two_mul {m : ℕ} (hodd : Odd m) (hsq : Squarefree m) :
    Squarefree (2 * m) := by
  have hcop : Nat.Coprime 2 m := by
    rw [Nat.prime_two.coprime_iff_not_dvd]
    intro h2
    obtain ⟨t, rfl⟩ := hodd
    omega
  exact (Nat.squarefree_mul hcop).mpr ⟨Nat.prime_two.squarefree, hsq⟩

private lemma sum_Ico_eq_of_involution {N c : ℕ} (hN : 0 < N) (hsqN : Squarefree N)
    (hc : N ∣ c ^ 2 + 1) :
    2 * ∑ k ∈ Finset.Ico 1 N, k ^ 2 % N = (N - 1) * N := by
  let f : ℕ → ℕ := fun k => c * k % N
  have hf_mem : ∀ k ∈ Finset.Ico 1 N, f k ∈ Finset.Ico 1 N := by
    intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    refine ⟨?_, Nat.mod_lt _ hN⟩
    by_contra h0
    have hdiv : N ∣ c * k := Nat.dvd_of_mod_eq_zero (by dsimp [f] at h0; omega)
    have hdiv_sq : N ∣ (c * k) ^ 2 := dvd_trans hdiv (dvd_pow_self _ (by decide))
    have h1 : N ∣ (c ^ 2 + 1) * k ^ 2 := dvd_mul_of_dvd_left hc (k ^ 2)
    have h2 : (c ^ 2 + 1) * k ^ 2 = (c * k) ^ 2 + k ^ 2 := by ring
    rw [h2] at h1
    have hdk2 : N ∣ k ^ 2 := (Nat.dvd_add_right hdiv_sq).mp h1
    have hdk : N ∣ k := dvd_of_squarefree_dvd_sq hsqN k hdk2
    have hle := Nat.le_of_dvd (by omega) hdk
    omega
  have hf_inj : ∀ k1 ∈ Finset.Ico 1 N, ∀ k2 ∈ Finset.Ico 1 N, f k1 = f k2 → k1 = k2 := by
    intro k1 hk1 k2 hk2 hfeq
    simp only [Finset.mem_Ico] at hk1 hk2
    have hmod : c * k1 ≡ c * k2 [MOD N] := hfeq
    have hmod2 : c ^ 2 * k1 ≡ c ^ 2 * k2 [MOD N] := by
      simpa [sq, mul_assoc] using hmod.mul_left c
    have hadd : (c ^ 2 + 1) * k1 + k2 ≡ (c ^ 2 + 1) * k2 + k1 [MOD N] := by
      have : (c ^ 2 + 1) * k1 + k2 = c ^ 2 * k1 + (k1 + k2) := by ring
      have : (c ^ 2 + 1) * k2 + k1 = c ^ 2 * k2 + (k1 + k2) := by ring
      simpa [add_mul, one_mul, add_assoc, add_comm, add_left_comm] using hmod2.add_right (k1 + k2)
    have h01 : (c ^ 2 + 1) * k1 ≡ 0 [MOD N] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hc k1)
    have h02 : (c ^ 2 + 1) * k2 ≡ 0 [MOD N] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hc k2)
    have hk_mod : k2 ≡ k1 [MOD N] := by
      have ha : k2 ≡ (c ^ 2 + 1) * k1 + k2 [MOD N] := by simpa using h01.symm.add_right k2
      have hb : (c ^ 2 + 1) * k2 + k1 ≡ k1 [MOD N] := by simpa using h02.add_right k1
      exact ha.trans (hadd.trans hb)
    have : k2 % N = k1 % N := hk_mod
    rw [Nat.mod_eq_of_lt hk1.2, Nat.mod_eq_of_lt hk2.2] at this
    exact this.symm
  have hf_surj : ∀ y ∈ Finset.Ico 1 N, ∃ x ∈ Finset.Ico 1 N, f x = y := by
    intro y hy
    have hfy : f y ∈ Finset.Ico 1 N := hf_mem y hy
    have hffy : f (f y) ∈ Finset.Ico 1 N := hf_mem (f y) hfy
    have hff : f (f y) = N - y := by
      simp only [Finset.mem_Ico] at hy
      have h1 : f (f y) ≡ c ^ 2 * y [MOD N] := by
        change c * (c * y % N) % N ≡ c ^ 2 * y [MOD N]
        have hm : c * (c * y % N) ≡ c * (c * y) [MOD N] :=
          (Nat.mod_modEq (c * y) N).mul_left c
        have hm2 : c * (c * y % N) % N ≡ c * (c * y % N) [MOD N] := Nat.mod_modEq _ N
        simpa [sq, mul_assoc] using hm2.trans hm
      have h2 : c ^ 2 * y + y = (c ^ 2 + 1) * y := by ring
      have h3 : f (f y) + y ≡ 0 [MOD N] := by
        have := h1.add_right y
        rw [h2] at this
        exact this.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hc y))
      have hdvd : N ∣ f (f y) + y := Nat.modEq_zero_iff_dvd.mp h3
      have hlt1 : f (f y) < N := (Finset.mem_Ico.mp hffy).2
      have hpos1 : 1 ≤ f (f y) := (Finset.mem_Ico.mp hffy).1
      obtain ⟨t, ht⟩ := hdvd
      have ht1 : t = 1 := by nlinarith
      subst ht1; simp at ht; omega
    have hny_mem : N - y ∈ Finset.Ico 1 N := by
      simp only [Finset.mem_Ico] at hy ⊢; omega
    have hfx : f (N - y) ∈ Finset.Ico 1 N := hf_mem (N - y) hny_mem
    refine ⟨f (N - y), hfx, ?_⟩
    have hffny : f (f (N - y)) = N - (N - y) := by
      have hy' : N - y ∈ Finset.Ico 1 N := hny_mem
      have h1 : f (f (N - y)) ≡ c ^ 2 * (N - y) [MOD N] := by
        have hm : c * (c * (N - y) % N) ≡ c * (c * (N - y)) [MOD N] :=
          (Nat.mod_modEq (c * (N - y)) N).mul_left c
        have hm2 : c * (c * (N - y) % N) % N ≡ c * (c * (N - y) % N) [MOD N] := Nat.mod_modEq _ N
        simpa [f, sq, mul_assoc] using hm2.trans hm
      have h2 : c ^ 2 * (N - y) + (N - y) = (c ^ 2 + 1) * (N - y) := by ring
      have h3 : f (f (N - y)) + (N - y) ≡ 0 [MOD N] := by
        have := h1.add_right (N - y)
        rw [h2] at this
        exact this.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hc (N - y)))
      have hdvd : N ∣ f (f (N - y)) + (N - y) := Nat.modEq_zero_iff_dvd.mp h3
      have hlt2 : f (f (N - y)) < N := (Finset.mem_Ico.mp (hf_mem _ hfx)).2
      have hpos2 : 1 ≤ f (f (N - y)) := (Finset.mem_Ico.mp (hf_mem _ hfx)).1
      have hlt_ny : N - y < N := (Finset.mem_Ico.mp hy').2
      have hpos_ny : 1 ≤ N - y := (Finset.mem_Ico.mp hy').1
      obtain ⟨t, ht⟩ := hdvd
      have ht1 : t = 1 := by nlinarith
      subst ht1; simp at ht; omega
    have hy_lt : y < N := (Finset.mem_Ico.mp hy).2
    rw [hffny]
    omega
  have hsum_eq : ∑ k ∈ Finset.Ico 1 N, (f k) ^ 2 % N = ∑ k ∈ Finset.Ico 1 N, k ^ 2 % N := by
    exact Finset.sum_bij (fun k _ => f k) hf_mem hf_inj
      (fun y hy => by obtain ⟨x, hx, hfx⟩ := hf_surj y hy; exact ⟨x, hx, hfx⟩) (fun _ _ => rfl)
  have hpair : ∀ k ∈ Finset.Ico 1 N, k ^ 2 % N + (f k) ^ 2 % N = N := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    have hfk_sq : (f k) ^ 2 ≡ c ^ 2 * k ^ 2 [MOD N] := by
      have hm : f k ≡ c * k [MOD N] := Nat.mod_modEq _ N
      simpa [mul_pow] using hm.pow 2
    have hsum_mod : k ^ 2 % N + (f k) ^ 2 % N ≡ 0 [MOD N] := by
      have h1 : k ^ 2 % N ≡ k ^ 2 [MOD N] := Nat.mod_modEq _ N
      have h2 : (f k) ^ 2 % N ≡ c ^ 2 * k ^ 2 [MOD N] := (Nat.mod_modEq _ N).trans hfk_sq
      have h3 := h1.add h2
      have h4 : k ^ 2 + c ^ 2 * k ^ 2 = (c ^ 2 + 1) * k ^ 2 := by ring
      rw [h4] at h3
      exact h3.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hc (k ^ 2)))
    have hdvd : N ∣ k ^ 2 % N + (f k) ^ 2 % N := Nat.modEq_zero_iff_dvd.mp hsum_mod
    have hnz : k ^ 2 % N ≠ 0 := by
      intro h0
      have hdk2 : N ∣ k ^ 2 := Nat.dvd_of_mod_eq_zero h0
      have hdk : N ∣ k := dvd_of_squarefree_dvd_sq hsqN k hdk2
      have hle := Nat.le_of_dvd (by omega) hdk
      omega
    have hpos : 0 < k ^ 2 % N := Nat.pos_of_ne_zero hnz
    have hlt1 : k ^ 2 % N < N := Nat.mod_lt _ hN
    have hlt2 : (f k) ^ 2 % N < N := Nat.mod_lt _ hN
    obtain ⟨t, ht⟩ := hdvd
    have ht1 : t = 1 := by
      rcases t with _ | _ | t
      · simp at ht; omega
      · rfl
      · nlinarith
    subst ht1; simp at ht; exact ht
  calc 2 * ∑ k ∈ Finset.Ico 1 N, k ^ 2 % N
    _ = (∑ k ∈ Finset.Ico 1 N, k ^ 2 % N) + ∑ k ∈ Finset.Ico 1 N, (f k) ^ 2 % N := by
        rw [hsum_eq, two_mul]
    _ = ∑ k ∈ Finset.Ico 1 N, (k ^ 2 % N + (f k) ^ 2 % N) := (Finset.sum_add_distrib).symm
    _ = ∑ _k ∈ Finset.Ico 1 N, N := Finset.sum_congr rfl hpair
    _ = (N - 1) * N := by simp [Nat.card_Ico]

private lemma sum_Ico_eq_two_mul_a_sub {m : ℕ} (hodd : Odd m) :
    (∑ k ∈ Finset.Ico 1 (2 * m), k ^ 2 % (2 * m)) + m = 2 * a (2 * m) := by
  obtain ⟨t, rfl⟩ := hodd
  set m := 2 * t + 1
  have hdiv : (2 * m) / 2 = m := by omega
  unfold a
  rw [hdiv]
  have hIcc : Finset.Icc 1 m = insert m (Finset.Ico 1 m) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hsplit : Finset.Ico 1 (2 * m) =
      insert m (Finset.Ico 1 m ∪ Finset.Icc (m + 1) (2 * m - 1)) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Ico 1 m) (Finset.Icc (m + 1) (2 * m - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hx1 hx2
    omega
  have hnotmem_u : m ∉ Finset.Ico 1 m ∪ Finset.Icc (m + 1) (2 * m - 1) := by
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]; omega
  have hnotmem_lo : m ∉ Finset.Ico 1 m := by
    simp only [Finset.mem_Ico]; omega
  have hhi : ∑ k ∈ Finset.Icc (m + 1) (2 * m - 1), k ^ 2 % (2 * m) =
      ∑ k ∈ Finset.Ico 1 m, k ^ 2 % (2 * m) := by
    refine Finset.sum_bij (fun k _ => 2 * m - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc, Finset.mem_Ico] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      exact ⟨2 * m - k, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      exact (sq_sub_mod_eq (by omega)).symm
  have hmid : m ^ 2 % (2 * m) = m := by
    have hsq : m ^ 2 = (2 * m) * t + m := by
      dsimp [m]; ring
    rw [hsq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hsplit, Finset.sum_insert hnotmem_u, Finset.sum_union hdisj, hhi, hmid,
      hIcc, Finset.sum_insert hnotmem_lo, hmid]
  ring

end OMA_oeis_a230366_R1_H1

theorem OMA.solution : OMA.R_oeis_a230366_R1.H1 := by
  intro m hodd hsq hmod4
  obtain ⟨c, hc⟩ := OMA_oeis_a230366_R1_H1.exists_sq_add_one_dvd_two_mul m hodd hsq hmod4
  have hsq2m := OMA_oeis_a230366_R1_H1.squarefree_two_mul hodd hsq
  have hm_pos : 0 < m := by obtain ⟨t, rfl⟩ := hodd; omega
  have h1 := OMA_oeis_a230366_R1_H1.sum_Ico_eq_of_involution (by omega) hsq2m hc
  have h2 := OMA_oeis_a230366_R1_H1.sum_Ico_eq_two_mul_a_sub hodd
  have h3 : 2 * (2 * OMA.S_oeis_a230366.a (2 * m)) = 2 * (2 * m ^ 2) := by
    have : (2 * m - 1) * (2 * m) + 2 * m = 4 * m ^ 2 := by
      zify [show 1 ≤ 2 * m by omega]
      ring
    linarith
  omega
