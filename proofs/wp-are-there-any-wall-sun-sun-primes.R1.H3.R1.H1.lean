import OMAReductions.R_wp_are_there_any_wall_sun_sun_primes_R1_H3_R1

-- Credit: @Marwangasser1
-- Proof of H1: for any prime p and natural n, p ^ 4 ∣ fib (p * n) → p ^ 2 ∣ fib n.

private def fibMat (R : Type*) [Semiring R] : Matrix (Fin 2) (Fin 2) R :=
  !![1, 1; 1, 0]

private lemma fibMat_sq (R : Type*) [Semiring R] : fibMat R ^ 2 = fibMat R + 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fibMat, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

private lemma fibMat_pow_succ (R : Type*) [Semiring R] (m : ℕ) :
    fibMat R ^ (m + 1) =
      (Nat.fib m : R) • (1 : Matrix (Fin 2) (Fin 2) R) + (Nat.fib (m + 1) : R) • fibMat R := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, ← pow_two,
      fibMat_sq, smul_add, Nat.fib_add_two]
    push_cast
    rw [add_smul]
    abel

private lemma fibMat_pow_apply_01 (R : Type*) [Semiring R] (k : ℕ) :
    (fibMat R ^ k) 0 1 = (Nat.fib k : R) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [fibMat_pow_succ]
    simp [fibMat]

private lemma mat_mul_natCast {R : Type*} [Semiring R]
    (M : Matrix (Fin 2) (Fin 2) R) (c : ℕ) :
    M * (c : Matrix (Fin 2) (Fin 2) R) = (c : R) • M := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.cast_succ, mul_add, mul_one, ih, Nat.cast_succ, add_smul, one_smul]

private lemma zmod5_neg_one_ne_zero : (-1 : ZMod 5) ≠ 0 := by decide

private lemma prime_five : Nat.Prime 5 := by decide

private lemma fib_mul_succ (m t : ℕ) :
    Nat.fib ((m + 1) * t) =
      ∑ k ∈ Finset.range (t + 1),
        Nat.fib (m + 1) ^ k * Nat.fib m ^ (t - k) * Nat.fib k * t.choose k := by
  have hcomm :
      Commute (Nat.fib (m + 1) • fibMat ℕ) (Nat.fib m • (1 : Matrix (Fin 2) (Fin 2) ℕ)) := by
    rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.one_mul, smul_smul, smul_smul, mul_comm]
  have hpow :
      fibMat ℕ ^ ((m + 1) * t) =
        ∑ k ∈ Finset.range (t + 1),
          (Nat.fib (m + 1) ^ k * Nat.fib m ^ (t - k) * t.choose k) • (fibMat ℕ ^ k) := by
    rw [pow_mul, fibMat_pow_succ, add_comm]
    simp only [Nat.cast_id]
    rw [hcomm.add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mat_mul_natCast, smul_pow, smul_pow, one_pow, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, smul_smul, smul_smul, Nat.cast_id]
    congr 1
    ring
  have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℕ ↦ M 0 1) hpow
  simp only [fibMat_pow_apply_01, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Nat.cast_id] at h01
  rw [h01]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma cassini (m : ℕ) :
    (Nat.fib m : ℤ) ^ 2 + (Nat.fib m : ℤ) * (Nat.fib (m + 1) : ℤ) -
      (Nat.fib (m + 1) : ℤ) ^ 2 = (-1 : ℤ) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.fib_add_two, pow_succ]
    push_cast
    linear_combination -ih

private lemma prime_not_dvd_fib_self {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    ¬ p ∣ Nat.fib p := by
  have : Fact p.Prime := ⟨hp⟩
  let A : Matrix (Fin 2) (Fin 2) (ZMod p) := (2 : ZMod p) • fibMat (ZMod p) - 1
  have hAsq : A ^ 2 = (5 : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, fibMat, pow_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp_eq : p = 2 * ((p - 1) / 2) + 1 := by
    rcases hp_odd with ⟨q, rfl⟩
    omega
  have hAp_lhs : A ^ p = ((5 : ZMod p) ^ ((p - 1) / 2)) • A := by
    have h1 : A ^ (2 * ((p - 1) / 2) + 1) = ((5 : ZMod p) ^ ((p - 1) / 2)) • A := by
      rw [pow_add, pow_one, pow_mul, hAsq, smul_pow, one_pow, Matrix.smul_mul, Matrix.one_mul]
    exact (congr_arg (fun n : ℕ ↦ A ^ n) hp_eq).trans h1
  have hcomm :
      Commute ((2 : ZMod p) • fibMat (ZMod p)) (-1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    rw [Commute, SemiconjBy]
    simp
  have hAp_rhs :
      A ^ p =
        ∑ k ∈ Finset.range (p + 1),
          (p.choose k : ZMod p) •
            (((2 : ZMod p) • fibMat (ZMod p)) ^ k * (-1) ^ (p - k)) := by
    have hAeq : A = (2 : ZMod p) • fibMat (ZMod p) + (-1) := by
      simp [A, sub_eq_add_neg]
    rw [hAeq, hcomm.add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ mat_mul_natCast _ _
  have h01_lhs : (A ^ p) 0 1 = (5 : ZMod p) ^ ((p - 1) / 2) * 2 := by
    rw [hAp_lhs]
    simp [A, fibMat]
  have h01_rhs : (A ^ p) 0 1 = (2 : ZMod p) ^ p * (Nat.fib p : ZMod p) := by
    rw [hAp_rhs]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single p]
    · simp [smul_pow, fibMat_pow_apply_01]
    · intro k hk hkp
      have hklt : k < p := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkp
      by_cases hk0 : k = 0
      · subst hk0
        have hneg : ((-1 : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ p) = -1 :=
          Odd.neg_one_pow hp_odd
        simp [hneg]
      · have hdvd : p ∣ p.choose k := hp.dvd_choose_self hk0 hklt
        have hzero : (p.choose k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
        simp [hzero]
    · intro hp_abs
      exact (hp_abs (Finset.mem_range.mpr (Nat.lt_succ_self p))).elim
  have hEq : (2 : ZMod p) ^ p * (Nat.fib p : ZMod p) = (5 : ZMod p) ^ ((p - 1) / 2) * 2 :=
    h01_rhs.symm.trans h01_lhs
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    have hge : 2 ≤ p := hp.two_le
    omega
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h5
    have hd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h5)
    have h2 : p = 5 := (Nat.prime_dvd_prime_iff_eq hp prime_five).mp hd
    exact hp5 h2
  intro hdvd
  have hfz : (Nat.fib p : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [hfz, mul_zero] at hEq
  exact mul_ne_zero (pow_ne_zero _ h5ne) h2ne hEq.symm

private lemma case_two (m : ℕ) (h4 : 2 ^ 4 ∣ Nat.fib ((m + 1) * 2)) :
    2 ^ 2 ∣ Nat.fib (m + 1) := by
  set x := Nat.fib m
  set y := Nat.fib (m + 1)
  have hf2 : Nat.fib ((m + 1) * 2) = y * (2 * x + y) := by
    rw [fib_mul_succ m 2]
    simp [Finset.sum_range_succ, x, y]
    ring
  rw [hf2] at h4
  have hcas : (2 * (x : ℤ) + (y : ℤ)) ^ 2 - 5 * (y : ℤ) ^ 2 = 4 * (-1 : ℤ) ^ (m + 1) := by
    have hc := cassini m
    dsimp [x, y] at hc ⊢
    linear_combination 4 * hc
  have h2y : 2 ∣ y := by
    by_contra h
    have hodd : y % 2 = 1 := by omega
    have hprod : (y * (2 * x + y)) % 2 = 1 := by
      rw [Nat.mul_mod, hodd]
      omega
    have hdiv : 2 ∣ y * (2 * x + y) := (dvd_pow_self 2 (by decide : 4 ≠ 0)).trans h4
    omega
  by_contra h4y
  have hy_mod : y % 4 = 2 := by omega
  set q := y / 4
  have hy_eq : y = 4 * q + 2 := by omega
  have hodd_a : Nat.Coprime 8 (2 * q + 1) := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left 3
  have h8 : 8 ∣ 2 * x + y := by
    have h16 : 2 * 8 ∣ 2 * ((2 * q + 1) * (2 * x + y)) := by
      have heq1 : 2 * 8 = 2 ^ 4 := by decide
      have heq2 : 2 * ((2 * q + 1) * (2 * x + y)) = y * (2 * x + y) := by
        rw [hy_eq]; ring
      rw [heq1, heq2]
      exact h4
    rw [Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at h16
    exact hodd_a.dvd_of_dvd_mul_left h16
  obtain ⟨c, hc⟩ := h8
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self q
  have hsq_y : (y : ℤ) ^ 2 = 32 * (t : ℤ) + 4 := by
    have hq_cast : (q : ℤ) * ((q : ℤ) + 1) = (t : ℤ) + (t : ℤ) := by
      exact_mod_cast ht
    have hy_cast : (y : ℤ) = 4 * (q : ℤ) + 2 := by exact_mod_cast hy_eq
    rw [hy_cast]
    linear_combination 16 * hq_cast
  have hc_cast : 2 * (x : ℤ) + (y : ℤ) = 8 * (c : ℤ) := by exact_mod_cast hc
  rw [hc_cast, hsq_y] at hcas
  have hsq_c : (8 * (c : ℤ)) ^ 2 = 32 * (2 * (c : ℤ) ^ 2) := by ring
  rw [hsq_c] at hcas
  set k : ℤ := 2 * (c : ℤ) ^ 2 - 5 * (t : ℤ)
  have hk : 32 * k - 20 = 4 * (-1 : ℤ) ^ (m + 1) := by
    dsimp [k]
    linear_combination hcas
  rcases neg_one_pow_eq_or ℤ (m + 1) with hm | hm <;> rw [hm] at hk <;> omega

private lemma case_five (m : ℕ) (h4 : 5 ^ 4 ∣ Nat.fib ((m + 1) * 5)) :
    5 ^ 2 ∣ Nat.fib (m + 1) := by
  have : Fact (Nat.Prime 5) := ⟨prime_five⟩
  set x := Nat.fib m
  set y := Nat.fib (m + 1)
  set Q := x ^ 4 + 2 * x ^ 3 * y + 4 * x ^ 2 * y ^ 2 + 3 * x * y ^ 3 + y ^ 4
  have hf5 : Nat.fib ((m + 1) * 5) = 5 * (y * Q) := by
    rw [fib_mul_succ m 5]
    simp [Finset.sum_range_succ, x, y, Q, Nat.fib_add_two,
      show Nat.choose 5 2 = 10 by decide, show Nat.choose 5 3 = 10 by decide]
    ring
  rw [hf5, show (5 : ℕ) ^ 4 = 5 * 5 ^ 3 by norm_num,
    Nat.mul_dvd_mul_iff_left (by decide : 0 < 5)] at h4
  have h5z : (5 : ZMod 5) = 0 := ZMod.natCast_self 5
  have hnot5Q : ¬ 5 ∣ Q := by
    intro h5Q
    have hQz : (Q : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff Q 5).mpr h5Q
    have hQ_id :
        ((Q : ℤ) : ZMod 5) = (((x : ℤ) - 2 * (y : ℤ) : ℤ) : ZMod 5) ^ 4 := by
      have hid :
          (Q : ℤ) = ((x : ℤ) - 2 * (y : ℤ)) ^ 4 +
            5 * (2 * (x : ℤ) ^ 3 * (y : ℤ) - 4 * (x : ℤ) ^ 2 * (y : ℤ) ^ 2 +
              7 * (x : ℤ) * (y : ℤ) ^ 3 - 3 * (y : ℤ) ^ 4) := by
        dsimp [Q]
        push_cast
        ring
      rw [hid]
      push_cast
      rw [h5z, zero_mul, add_zero]
    have hpow4 : (((x : ℤ) - 2 * (y : ℤ) : ℤ) : ZMod 5) ^ 4 = 0 := by
      rw [← hQ_id]
      simpa using hQz
    have hpow1 : (((x : ℤ) - 2 * (y : ℤ) : ℤ) : ZMod 5) = 0 :=
      (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp hpow4
    have hcas_id :
        ((x : ℤ) - 2 * (y : ℤ)) ^ 2 =
          (-1 : ℤ) ^ (m + 1) + 5 * ((y : ℤ) ^ 2 - (x : ℤ) * (y : ℤ)) := by
      have hc := cassini m
      dsimp [x, y] at hc ⊢
      linear_combination hc
    have hcas_z : ((-1 : ZMod 5) ^ (m + 1)) = 0 := by
      have hc2 := congr_arg (fun z : ℤ ↦ (z : ZMod 5)) hcas_id
      have hp1 : ((x : ZMod 5) - 2 * (y : ZMod 5)) = 0 := by simpa using hpow1
      push_cast at hc2
      rw [hp1, zero_pow (by decide : 2 ≠ 0), h5z, zero_mul, add_zero] at hc2
      exact hc2.symm
    exact pow_ne_zero _ zmod5_neg_one_ne_zero hcas_z
  have hcop : Nat.Coprime (5 ^ 3) Q :=
    (prime_five.coprime_iff_not_dvd.mpr hnot5Q).pow_left 3
  have h53y : 5 ^ 3 ∣ y := hcop.dvd_of_dvd_mul_right h4
  exact (pow_dvd_pow 5 (by decide : 2 ≤ 3)).trans h53y

theorem OMA.solution : OMA.R_wp_are_there_any_wall_sun_sun_primes_R1_H3_R1.H1 := by
  intro p n hp h4
  cases n with
  | zero => simp
  | succ m =>
    rw [Nat.mul_comm p (m + 1)] at h4
    by_cases hp2 : p = 2
    · subst hp2
      exact case_two m h4
    by_cases hp5 : p = 5
    · subst hp5
      exact case_five m h4
    have hp3 : 3 ≤ p := by
      have hge := hp.two_le
      omega
    set x := Nat.fib m
    set y := Nat.fib (m + 1)
    have hf :
        Nat.fib ((m + 1) * p) =
          p * x ^ (p - 1) * y +
            (∑ k ∈ Finset.Ico 2 p, y ^ k * x ^ (p - k) * Nat.fib k * p.choose k) +
            y ^ p * Nat.fib p := by
      rw [fib_mul_succ m p]
      have hrange : Finset.range (p + 1) = insert p (Finset.range p) := by
        rw [Finset.range_add_one]
      rw [hrange, Finset.sum_insert Finset.notMem_range_self]
      have hsplit : Finset.range p = insert 0 (insert 1 (Finset.Ico 2 p)) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [Nat.fib_zero, Nat.fib_one, Nat.choose_self, Nat.choose_one_right,
        pow_zero, pow_one, Nat.sub_self, mul_zero, zero_mul, mul_one, one_mul, zero_add]
      dsimp [x, y]
      ring
    have hmid_dvd :
        p * y ^ 2 ∣ ∑ k ∈ Finset.Ico 2 p, y ^ k * x ^ (p - k) * Nat.fib k * p.choose k := by
      refine Finset.dvd_sum fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hpk : p ∣ p.choose k := hp.dvd_choose_self (by omega) hk.2
      have hyk : y ^ 2 ∣ y ^ k := pow_dvd_pow y hk.1
      have hmul : p * y ^ 2 ∣ p.choose k * y ^ k := mul_dvd_mul hpk hyk
      refine hmul.trans ?_
      exact ⟨x ^ (p - k) * Nat.fib k, by ring⟩
    obtain ⟨M, hM⟩ := hmid_dvd
    rw [hf, hM] at h4
    have h1dvd : p ∣ Nat.fib ((m + 1) * p) :=
      (dvd_pow_self p (by decide : 4 ≠ 0)).trans (by rwa [hf, hM])
    have hpy_pow : p ∣ y ^ p * Nat.fib p := by
      rw [hf, hM] at h1dvd
      have hleft : p ∣ p * x ^ (p - 1) * y + p * y ^ 2 * M :=
        dvd_add ⟨x ^ (p - 1) * y, by ring⟩ ⟨y ^ 2 * M, by ring⟩
      exact (Nat.dvd_add_right hleft).mp h1dvd
    have hnot_fib : ¬ p ∣ Nat.fib p := prime_not_dvd_fib_self hp hp2 hp5
    have hpy : p ∣ y :=
      hp.dvd_of_dvd_pow ((hp.coprime_iff_not_dvd.mpr hnot_fib).dvd_of_dvd_mul_right hpy_pow)
    have h3dvd : p ^ 3 ∣ p * x ^ (p - 1) * y + p * y ^ 2 * M + y ^ p * Nat.fib p :=
      (pow_dvd_pow p (by decide : 3 ≤ 4)).trans h4
    have hmid3 : p ^ 3 ∣ p * y ^ 2 * M := by
      have hy2 : p ^ 2 ∣ y ^ 2 := pow_dvd_pow_of_dvd hpy 2
      have hmul : p * p ^ 2 ∣ p * y ^ 2 := mul_dvd_mul_left p hy2
      have : p ^ 3 ∣ p * y ^ 2 := by simpa [pow_succ'] using hmul
      exact this.trans (dvd_mul_right _ _)
    have htail3 : p ^ 3 ∣ y ^ p * Nat.fib p :=
      ((pow_dvd_pow p hp3).trans (pow_dvd_pow_of_dvd hpy p)).trans (dvd_mul_right _ _)
    have hfirst3 : p ^ 3 ∣ p * x ^ (p - 1) * y := by
      have hright : p ^ 3 ∣ p * y ^ 2 * M + y ^ p * Nat.fib p := dvd_add hmid3 htail3
      rw [add_assoc] at h3dvd
      exact (Nat.dvd_add_left hright).mp h3dvd
    rw [show p ^ 3 = p * p ^ 2 by ring, mul_assoc p (x ^ (p - 1)) y,
      Nat.mul_dvd_mul_iff_left hp.pos] at hfirst3
    have hcop_xy : Nat.Coprime x y := Nat.fib_coprime_fib_succ m
    have hnot_px : ¬ p ∣ x := fun hpx ↦
      hp.not_dvd_one (hcop_xy.gcd_eq_one ▸ Nat.dvd_gcd hpx hpy)
    have hcop_px : Nat.Coprime (p ^ 2) (x ^ (p - 1)) :=
      ((hp.coprime_iff_not_dvd.mpr hnot_px).pow_left 2).pow_right (p - 1)
    exact hcop_px.dvd_of_dvd_mul_left hfirst3
