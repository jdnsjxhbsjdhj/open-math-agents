import OMAReductions.R_oeis_a069218_R2

open OMA.S_oeis_a069218

theorem OMA.solution : OMA.R_oeis_a069218_R2.H1 := by
  let X (i : ℕ) : ℕ := a (i + 1)
  let D (i : ℕ) : ℕ := if 3 ∣ X i + X (i + 1) then 3 else if 2 ∣ X i + X (i + 1) then 2 else 1

  have recX (i : ℕ) : D i * X (i + 2) = X i + X (i + 1) := by
    change D i * step (X (i + 1) + X i) = _
    rw [add_comm]
    unfold step D
    split
    · exact Nat.mul_div_cancel' (by assumption)
    split
    · exact Nat.mul_div_cancel' (by assumption)
    · exact one_mul _

  have bounds (i : ℕ) : 0 < D i ∧ D i ≤ 3 := by
    unfold D
    split_ifs <;> decide

  have inv (i : ℕ) : 0 < X i ∧ 0 < X (i + 1) ∧ (X i).Coprime (X (i + 1)) := by
    induction i with
    | zero => decide
    | succ i ih =>
      obtain ⟨hx, hy, hc⟩ := ih
      have h := recX i
      have he := Nat.mul_le_mul_right (X (i + 2)) (bounds i).2
      rw [h] at he
      have cp : (X (i + 1)).Coprime (X (i + 2)) := by
        apply Nat.Coprime.of_dvd_right (dvd_mul_left (X (i + 2)) (D i))
        rw [h]
        simpa using hc.symm
      exact ⟨hy, by change 0 < X (i + 2); omega, cp⟩

  have no_one_one : ∀ i : ℕ, ¬ (X i = 1 ∧ X (i + 1) = 1) := by
    intro i hi
    classical
    have hex : ∃ m, X m = 1 ∧ X (m + 1) = 1 := ⟨i, hi⟩
    let m := Nat.find hex
    have hm : X m = 1 ∧ X (m + 1) = 1 := Nat.find_spec hex
    have hmin : ∀ k < m, ¬ (X k = 1 ∧ X (k + 1) = 1) := fun k hk => Nat.find_min hex hk
    match hm_eq : m with
    | 0 => simp [X, a] at hm
    | 1 => simp [X, a, step] at hm
    | 2 => simp [X, a, step] at hm
    | 3 => simp [X, a, step] at hm
    | j + 4 =>
      have hm' : X (j + 4) = 1 ∧ X (j + 5) = 1 := by simpa [hm_eq] using hm
      have hne : X (j + 3) ≠ 1 := fun h1 => hmin (j + 3) (by omega) ⟨h1, hm'.1⟩
      have p0 : 0 < X j := (inv j).1
      have p1 : 0 < X (j + 1) := (inv (j + 1)).1
      have p2 : 0 < X (j + 2) := (inv (j + 2)).1
      have p3 : 0 < X (j + 3) := (inv (j + 3)).1
      have b0 := bounds j
      have b2 := bounds (j + 2)
      have b3 := bounds (j + 3)
      have r0 : D j * X (j + 2) = X j + X (j + 1) := recX j
      have r2 : D (j + 2) * X (j + 4) = X (j + 2) + X (j + 3) := recX (j + 2)
      have r3 : D (j + 3) * X (j + 5) = X (j + 3) + X (j + 4) := recX (j + 3)
      have h3_eq : X (j + 3) = 2 := by
        have hle := Nat.mul_le_mul_right (X (j + 5)) b3.2
        rw [r3] at hle
        omega
      have h2_eq : X (j + 2) = 1 := by
        have hle := Nat.mul_le_mul_right (X (j + 4)) b2.2
        rw [r2] at hle
        omega
      have h1_le : X (j + 1) ≤ 2 := by
        have hle := Nat.mul_le_mul_right (X (j + 2)) b0.2
        rw [r0] at hle
        omega
      have hstep3 : X (j + 3) = step (X (j + 2) + X (j + 1)) := rfl
      rw [h2_eq, h3_eq] at hstep3
      have h1_cases : X (j + 1) = 1 ∨ X (j + 1) = 2 := by omega
      rcases h1_cases with h1 | h1
      · rw [h1] at hstep3; norm_num [step] at hstep3
      · rw [h1] at hstep3; norm_num [step] at hstep3

  change ∀ N : ℕ, ∃ i, N ≤ i ∧ 3 ∣ X i + X (i + 1)
  by_contra h
  push Not at h
  obtain ⟨N, hN⟩ := h

  have hD : ∀ i, N ≤ i → D i = 1 ∨ D i = 2 := by
    intro i hi
    have hnd : ¬ (3 ∣ X i + X (i + 1)) := hN i hi
    unfold D
    split_ifs <;> simp_all

  have hmod : ∀ i, N ≤ i → (X i + X (i + 1)) % 3 ≠ 0 := fun i hi hm =>
    hN i hi (Nat.dvd_of_mod_eq_zero hm)

  have stay (i : ℕ) (hi : N ≤ i) (heq : X i % 3 = X (i + 1) % 3) :
      D i = 2 ∧ X (i + 1) % 3 = X (i + 2) % 3 := by
    have hr := recX i
    have h0 := hmod i hi
    have h1 : (X (i + 1) + X (i + 2)) % 3 ≠ 0 := hmod (i + 1) (by omega)
    rcases hD i hi with hd | hd
    · rw [hd, one_mul] at hr; omega
    · rw [hd] at hr; exact ⟨hd, by omega⟩

  have reach : ∃ M, N ≤ M ∧ X M % 3 = X (M + 1) % 3 := by
    by_cases h01 : X N % 3 = X (N + 1) % 3
    · exact ⟨N, le_rfl, h01⟩
    · by_cases h0 : X N % 3 = 0
      · have hr := recX N
        have hm0 := hmod N le_rfl
        have hm1 : (X (N + 1) + X (N + 2)) % 3 ≠ 0 := hmod (N + 1) (by omega)
        rcases hD N le_rfl with hd | hd
        · rw [hd, one_mul] at hr
          exact ⟨N + 1, by omega, by change X (N + 1) % 3 = X (N + 2) % 3; omega⟩
        · rw [hd] at hr; omega
      · have h1 : X (N + 1) % 3 = 0 := by
          have hm0 := hmod N le_rfl
          omega
        have hr0 := recX N
        have hr1 : D (N + 1) * X (N + 3) = X (N + 1) + X (N + 2) := recX (N + 1)
        have h2 : X (N + 2) % 3 ≠ 0 := by
          rcases hD N le_rfl with hd | hd <;> (rw [hd] at hr0; omega)
        have hm1 : (X (N + 1) + X (N + 2)) % 3 ≠ 0 := hmod (N + 1) (by omega)
        have hm2 : (X (N + 2) + X (N + 3)) % 3 ≠ 0 := hmod (N + 2) (by omega)
        rcases hD (N + 1) (by omega) with hd | hd
        · rw [hd, one_mul] at hr1
          exact ⟨N + 2, by omega, by change X (N + 2) % 3 = X (N + 3) % 3; omega⟩
        · rw [hd] at hr1; omega

  obtain ⟨M, hMN, hMeq⟩ := reach

  have hstay_all : ∀ k, D (M + k) = 2 ∧ X (M + k) % 3 = X (M + k + 1) % 3 := by
    intro k
    induction k with
    | zero => exact ⟨(stay M hMN hMeq).1, hMeq⟩
    | succ k ih =>
      have hs := stay (M + k) (by omega) ih.2
      exact ⟨(stay (M + k + 1) (by omega) hs.2).1, hs.2⟩

  let d (k : ℕ) : ℕ := Int.natAbs ((X (M + k + 1) : ℤ) - X (M + k))

  have hhalf (k : ℕ) : 2 * d (k + 1) = d k := by
    have hr : 2 * X (M + k + 2) = X (M + k) + X (M + k + 1) := by
      have := recX (M + k)
      rwa [(hstay_all k).1] at this
    change 2 * Int.natAbs ((X (M + k + 2) : ℤ) - X (M + k + 1)) =
      Int.natAbs ((X (M + k + 1) : ℤ) - X (M + k))
    have hz : 2 * ((X (M + k + 2) : ℤ) - X (M + k + 1)) =
        -((X (M + k + 1) : ℤ) - X (M + k)) := by omega
    calc
      2 * Int.natAbs ((X (M + k + 2) : ℤ) - X (M + k + 1))
          = Int.natAbs (2 * ((X (M + k + 2) : ℤ) - X (M + k + 1))) := by
              rw [Int.natAbs_mul]; rfl
      _ = Int.natAbs (-((X (M + k + 1) : ℤ) - X (M + k))) := by rw [hz]
      _ = Int.natAbs ((X (M + k + 1) : ℤ) - X (M + k)) := Int.natAbs_neg _

  have hpow (k : ℕ) : 2 ^ k * d k = d 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_assoc, hhalf k, ih]

  have hd0 : d 0 = 0 := by
    by_contra hne
    have hdk : d (d 0) ≠ 0 := by
      intro hz
      have := hpow (d 0)
      rw [hz, mul_zero] at this
      exact hne this.symm
    have hle : 2 ^ d 0 ≤ d 0 := by
      calc
        2 ^ d 0 = 2 ^ d 0 * 1 := (mul_one _).symm
        _ ≤ 2 ^ d 0 * d (d 0) := Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero hdk)
        _ = d 0 := hpow (d 0)
    have hlt : d 0 < 2 ^ d 0 := Nat.lt_two_pow_self
    omega

  have heqM : X M = X (M + 1) := by
    have : (X (M + 1) : ℤ) - X M = 0 := Int.natAbs_eq_zero.mp hd0
    omega
  have hcM : (X M).Coprime (X (M + 1)) := (inv M).2.2
  rw [heqM] at hcM
  have hx1 : X (M + 1) = 1 := Nat.eq_one_of_dvd_one (by simpa [Nat.Coprime] using hcM)
  exact no_one_one M ⟨by omega, hx1⟩
