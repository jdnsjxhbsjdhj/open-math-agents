import OMAReductions.R_oeis_a089026_R1_H2_R1

-- Credit: @Sebakery

open OMA.S_oeis_a089026

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, a, e, m, acc =>
    if e == 0 then acc
    else powModAux fuel (a * a % m) (e / 2) m (if e % 2 == 1 then acc * a % m else acc)

private def invSq (p k : ℕ) : ℕ :=
  let m := p * p
  let u := powModAux 18 (k % m) (p * (p - 1) - 1) m 1
  (u * u) % m

private def checkUpTo (p : ℕ) : ℕ → ℕ × Bool
  | 0 => (0, true)
  | k + 1 =>
    let res := checkUpTo p k
    let m := p * p
    let u := invSq p (k + 1)
    let s' := (res.1 + u) % m
    (s', res.2 && (((k + 1) * (k + 1) * u) % m == 1) && (s' != 0))

private def checkAllPrimes : ℕ → Bool
  | 0 => true
  | n + 1 =>
    checkAllPrimes n &&
      (if 3 < n + 1 && (n + 1) != 7 && (n + 1).minFac == n + 1
       then (checkUpTo (n + 1) n).2
       else true)

private theorem checkAllPrimes_300 : checkAllPrimes 300 = true := by decide +kernel

private theorem seven_first_fin :
    ∀ r : Fin 7, 0 < r.val → ¬ 7 ^ 3 ∣ wolstenholme r.val := by decide +kernel

private theorem seven_children_fin :
    ∀ r : Fin 7, 0 < r.val → 7 ^ 2 ∣ wolstenholme r.val →
      ∀ j : Fin 7, ¬ 7 ^ 2 ∣ wolstenholme (r.val * 7 + j.val) := by decide +kernel

private lemma checkAllPrimes_spec {n p : ℕ} (h : checkAllPrimes n = true)
    (hpn : p ≤ n) (hp3 : 3 < p) (hp7 : p ≠ 7) (hp : p.Prime) :
    (checkUpTo p (p - 1)).2 = true := by
  induction n with
  | zero => omega
  | succ n ih =>
      simp only [checkAllPrimes, Bool.and_eq_true] at h
      by_cases hle : p ≤ n
      · exact ih h.1 hle
      · have hp_eq : p = n + 1 := by omega
        subst p
        have hn7 : n ≠ 6 := by omega
        simp [hp3, hp.minFac_eq, hn7] at h
        simpa using h.2

private lemma checkUpTo_ok_of_le {p n r : ℕ} (h : (checkUpTo p n).2 = true) (hrn : r ≤ n) :
    (checkUpTo p r).2 = true := by
  induction n generalizing r with
  | zero =>
      have hr0 : r = 0 := Nat.le_zero.mp hrn
      subst hr0
      rfl
  | succ n ih =>
      by_cases hr : r ≤ n
      · have h' : (checkUpTo p n).2 = true := by
          have hh := h
          simp only [checkUpTo, Bool.and_eq_true] at hh
          exact hh.1.1
        exact ih h' hr
      · have hr_eq : r = n + 1 := by omega
        subst hr_eq
        exact h

private lemma checkUpTo_fst_zmod (p r : ℕ) :
    ((checkUpTo p r).1 : ZMod (p ^ 2)) =
      ∑ k ∈ Finset.range r, (invSq p (k + 1) : ZMod (p ^ 2)) := by
  induction r with
  | zero => simp [checkUpTo]
  | succ r ih =>
      rw [Finset.sum_range_succ]
      have h : ((checkUpTo p (r + 1)).1 : ZMod (p ^ 2)) =
          ((checkUpTo p r).1 : ZMod (p ^ 2)) +
            (invSq p (r + 1) : ZMod (p ^ 2)) := by
        simp only [checkUpTo]
        rw [pow_two]
        rw [ZMod.natCast_mod]
        push_cast
        ring
      rw [h, ih]

private lemma checkUpTo_inv_mod {p r k : ℕ} (h : (checkUpTo p r).2 = true) (hkr : k < r) :
    ((k + 1) * (k + 1) * invSq p (k + 1)) % (p ^ 2) = 1 := by
  have hk := checkUpTo_ok_of_le h (Nat.succ_le_of_lt hkr)
  simp only [checkUpTo, Bool.and_eq_true, beq_iff_eq] at hk
  rw [pow_two]
  exact hk.1.2

private lemma checkUpTo_inv_zmod {p r k : ℕ} (h : (checkUpTo p r).2 = true) (hkr : k < r) :
    ((k + 1 : ℕ) : ZMod (p ^ 2)) ^ 2 * (invSq p (k + 1) : ZMod (p ^ 2)) = 1 := by
  have h1 := congrArg (fun x : ℕ => (x : ZMod (p ^ 2))) (checkUpTo_inv_mod h hkr)
  rw [ZMod.natCast_mod] at h1
  push_cast at h1
  simpa [pow_two] using h1

private lemma checkUpTo_mul_fact_sq {p r : ℕ} (h : (checkUpTo p r).2 = true) :
    ((checkUpTo p r).1 : ZMod (p ^ 2)) * ((r.factorial : ℕ) : ZMod (p ^ 2)) ^ 2 =
      ((∑ k ∈ Finset.range r, (r.factorial / (k + 1)) ^ 2 : ℕ) : ZMod (p ^ 2)) := by
  rw [checkUpTo_fst_zmod, Finset.sum_mul, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hdvd : k + 1 ∣ r.factorial :=
    Nat.dvd_factorial (Nat.succ_pos k)
      (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
  have hc : ((k + 1 : ℕ) : ZMod (p ^ 2)) *
      ((r.factorial / (k + 1) : ℕ) : ZMod (p ^ 2)) =
      (r.factorial : ZMod (p ^ 2)) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  have hinv := checkUpTo_inv_zmod h (Finset.mem_range.mp hk)
  rw [← hc, mul_pow, Nat.cast_pow]
  linear_combination ((r.factorial / (k + 1) : ℕ) : ZMod (p ^ 2)) ^ 2 * hinv

private lemma sum_inv_sq_mul_fact_sq (r : ℕ) :
    (∑ k ∈ Finset.range r, (1 : ℚ) / ((k + 1 : ℕ) : ℚ) ^ 2) * (r.factorial : ℚ) ^ 2 =
      ((∑ k ∈ Finset.range r, (r.factorial / (k + 1)) ^ 2 : ℕ) : ℚ) := by
  rw [Finset.sum_mul]
  have hRHS : ((∑ k ∈ Finset.range r, (r.factorial / (k + 1)) ^ 2 : ℕ) : ℚ) =
      ∑ k ∈ Finset.range r, ((r.factorial / (k + 1) : ℕ) : ℚ) ^ 2 := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    ring
  rw [hRHS]
  apply Finset.sum_congr rfl
  intro k hk
  have hdvd : k + 1 ∣ r.factorial :=
    Nat.dvd_factorial (Nat.succ_pos k) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
  have hcast : ((k + 1 : ℕ) : ℚ) * ((r.factorial / (k + 1) : ℕ) : ℚ) =
      (r.factorial : ℚ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  have hkne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by
    have h : k + 1 ≠ 0 := Nat.succ_ne_zero k
    exact_mod_cast h
  rw [← hcast]
  field_simp

private lemma wolstenholme_eq_sum_range (r : ℕ) :
    wolstenholme r = (∑ k ∈ Finset.range r, (1 : ℚ) / ((k + 1 : ℕ) : ℚ) ^ 2).num.natAbs := by
  unfold wolstenholme
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

private lemma dvd_fact_sum_of_dvd_wolstenholme {p r : ℕ}
    (hd : p ^ 2 ∣ wolstenholme r) :
    p ^ 2 ∣ ∑ k ∈ Finset.range r, (r.factorial / (k + 1)) ^ 2 := by
  let A := ∑ k ∈ Finset.range r, (r.factorial / (k + 1)) ^ 2
  let H := ∑ k ∈ Finset.range r, (1 : ℚ) / ((k + 1 : ℕ) : ℚ) ^ 2
  have hq : H = (A : ℚ) / ((r.factorial ^ 2 : ℕ) : ℚ) := by
    apply (eq_div_iff (by positivity)).mpr
    simpa [H, A] using sum_inv_sq_mul_fact_sq r
  rw [wolstenholme_eq_sum_range r] at hd
  change p ^ 2 ∣ H.num.natAbs at hd
  rw [hq, Rat.natCast_div_eq_divInt] at hd
  exact hd.trans (by
    simpa using Int.natAbs_dvd_natAbs.mpr
      (Rat.num_dvd (A : ℤ) (by positivity : ((r.factorial ^ 2 : ℕ) : ℤ) ≠ 0)))

private lemma checkUpTo_fst_ne_zero {p r : ℕ} (h : (checkUpTo p r).2 = true)
    (hr : 0 < r) : (checkUpTo p r).1 ≠ 0 := by
  cases r with
  | zero => omega
  | succ r =>
      simp only [checkUpTo, Bool.and_eq_true] at h
      have hne : (((checkUpTo p r).1 + invSq p (r + 1)) % (p * p) != 0) = true := h.2
      show (((checkUpTo p r).1 + invSq p (r + 1)) % (p * p)) ≠ 0
      intro hzero
      rw [hzero] at hne
      simp at hne

private lemma checkUpTo_fst_lt {p r : ℕ} (hp : 0 < p) :
    (checkUpTo p r).1 < p * p := by
  induction r with
  | zero =>
      have h : (checkUpTo p 0).1 = 0 := rfl
      rw [h]
      exact Nat.mul_pos hp hp
  | succ r ih =>
      have hm : 0 < p * p := Nat.mul_pos hp hp
      have h : (checkUpTo p (r + 1)).1 =
          ((checkUpTo p r).1 + invSq p (r + 1)) % (p * p) := rfl
      rw [h]
      exact Nat.mod_lt _ hm

private lemma dvd_checkUpTo_fst_mul_fact_sq {p r : ℕ}
    (hok : (checkUpTo p r).2 = true) (hd : p ^ 2 ∣ wolstenholme r) :
    p ^ 2 ∣ (checkUpTo p r).1 * r.factorial ^ 2 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_mul, Nat.cast_pow, checkUpTo_mul_fact_sq hok]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_fact_sum_of_dvd_wolstenholme hd)

private lemma not_sq_dvd_of_checkUpTo {p r : ℕ} (hp : p.Prime)
    (h : (checkUpTo p (p - 1)).2 = true) (hr0 : 0 < r) (hrp : r < p) :
    ¬ p ^ 2 ∣ wolstenholme r := by
  intro hd
  have hok := checkUpTo_ok_of_le h (by omega : r ≤ p - 1)
  have h1 := dvd_checkUpTo_fst_mul_fact_sq hok hd
  have h2 : p ^ 2 ∣ (checkUpTo p r).1 :=
    (((hp.coprime_factorial_of_lt hrp).pow_left 2).pow_right 2).dvd_of_dvd_mul_right h1
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (checkUpTo_fst_ne_zero hok hr0)) h2
  have hlt := checkUpTo_fst_lt (r := r) hp.pos
  rw [pow_two] at hle
  omega

theorem OMA.solution : OMA.R_oeis_a089026_R1_H2_R1.H1 := by
  intro p hp300 hp hp3 r hr0 _ j _
  have hno_cube : ∀ m, 0 < m → ¬ p ^ 3 ∣ wolstenholme m := by
    by_cases hp7 : p = 7
    · subst hp7
      apply OMA.R_oeis_a089026_R1.no_cube_of_two_digit_check hp
      · intro r' hr'0 hr'7
        exact seven_first_fin ⟨r', hr'7⟩ hr'0
      · intro r' hr'0 hr'7 hr'2 j' hj'7
        exact seven_children_fin ⟨r', hr'7⟩ hr'0 hr'2 ⟨j', hj'7⟩
    · have hok : (checkUpTo p (p - 1)).2 = true :=
        checkAllPrimes_spec checkAllPrimes_300 hp300 hp3 hp7 hp
      apply OMA.R_oeis_a089026_R1.no_cube_of_two_digit_check hp
      · intro r' hr'0 hr'p hcube
        exact not_sq_dvd_of_checkUpTo hp hok hr'0 hr'p
          ((pow_dvd_pow p (by decide : 2 ≤ 3)).trans hcube)
      · intro r' hr'0 hr'p hr'2
        exact False.elim (not_sq_dvd_of_checkUpTo hp hok hr'0 hr'p hr'2)
  exact hno_cube (r * p + j) (by positivity)
