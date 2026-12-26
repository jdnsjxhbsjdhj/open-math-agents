import OMAStatements.S_mo_46256

/-!
# Correctness, non-injectivity, and CRT reversibility of Montgomery modular reduction

Source: https://mathoverflow.net/questions/46256
Credit: @Kay0k1

Proof of exact divisibility, congruence, range bound, non-injectivity obstruction, and CRT
reversibility of Montgomery reduction with the quotient register q(T).
-/

theorem OMA.solution : type_of% @OMA.S_mo_46256.main := by
  intro R N N' hR hN hNN'
  have hR_pos : 0 < R := by linarith
  have hN_pos : 0 < N := by linarith
  have hcop : IsCoprime R N := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hd : (Int.gcd R N : ℤ) ∣ R := Int.gcd_dvd_left R N
    have hdN : (Int.gcd R N : ℤ) ∣ N := Int.gcd_dvd_right R N
    have hmod : R ∣ N * N' + 1 := by
      have := hNN'.symm.dvd
      simpa [sub_neg_eq_add] using this
    have hd1 : (Int.gcd R N : ℤ) ∣ N * N' + 1 := dvd_trans hd hmod
    have hd2 : (Int.gcd R N : ℤ) ∣ N * N' := dvd_mul_of_dvd_left hdN N'
    have hd_one : (Int.gcd R N : ℤ) ∣ 1 := by
      have := dvd_sub hd1 hd2
      simpa using this
    have hpos : 0 < (Int.gcd R N : ℤ) := by
      exact_mod_cast Int.gcd_pos_of_ne_zero_left N (by linarith)
    have hle : (Int.gcd R N : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hd_one
    omega
  have hdvd : ∀ T : ℤ, R ∣ (T + OMA.S_mo_46256.montQ R N' T * N) := by
    intro T
    unfold OMA.S_mo_46256.montQ
    have hmod : T + T * N' % R * N ≡ T + T * N' * N [ZMOD R] := by
      refine Int.ModEq.add_left T ?_
      exact Int.ModEq.mul_right N (Int.mod_modEq (T * N') R)
    have hzero : T + T * N' * N ≡ 0 [ZMOD R] := by
      have h1 : T * (N * N') ≡ T * (-1) [ZMOD R] := Int.ModEq.mul_left T hNN'
      have h2 : T + T * N' * N = T + T * (N * N') := by ring
      rw [h2]
      calc T + T * (N * N') ≡ T + T * (-1) [ZMOD R] := Int.ModEq.add_left T h1
        _ = 0 := by ring
    exact Int.dvd_of_emod_eq_zero (hmod.trans hzero)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T
    have hd := hdvd T
    refine ⟨hd, ?_⟩
    unfold OMA.S_mo_46256.montRedc
    rw [Int.mul_ediv_cancel' hd]
    change (T + OMA.S_mo_46256.montQ R N' T * N) % N = T % N
    simp [Int.add_mul_emod_self_right]
  · intro T hT0 hTlt
    have hd := hdvd T
    have hq0 : 0 ≤ OMA.S_mo_46256.montQ R N' T := Int.emod_nonneg (T * N') (by linarith)
    have hqlt : OMA.S_mo_46256.montQ R N' T < R := Int.emod_lt_of_pos (T * N') hR_pos
    have hmul : R * OMA.S_mo_46256.montRedc R N N' T = T + OMA.S_mo_46256.montQ R N' T * N :=
      Int.mul_ediv_cancel' hd
    constructor
    · nlinarith
    · nlinarith
  · refine ⟨0, N, le_refl 0, by nlinarith, le_of_lt hN_pos, by nlinarith, by linarith, ?_⟩
    have hcong : ∀ T : ℤ, R * OMA.S_mo_46256.montRedc R N N' T ≡ T [ZMOD N] := by
      intro T
      unfold OMA.S_mo_46256.montRedc
      rw [Int.mul_ediv_cancel' (hdvd T)]
      change (T + OMA.S_mo_46256.montQ R N' T * N) % N = T % N
      simp [Int.add_mul_emod_self_right]
    have h1 := hcong 0
    have h2 := hcong N
    have hN0 : (N : ℤ) ≡ 0 [ZMOD N] := by change N % N = 0 % N; simp
    have heq : R * OMA.S_mo_46256.montRedc R N N' 0 ≡ R * OMA.S_mo_46256.montRedc R N N' N [ZMOD N] :=
      h1.trans (hN0.symm.trans h2.symm)
    have hcancel : OMA.S_mo_46256.montRedc R N N' 0 ≡ OMA.S_mo_46256.montRedc R N N' N [ZMOD N] := by
      rcases hcop with ⟨a, b, hab⟩
      have h1' : a * R * OMA.S_mo_46256.montRedc R N N' 0 ≡
          a * R * OMA.S_mo_46256.montRedc R N N' N [ZMOD N] := by
        simpa [mul_assoc] using Int.ModEq.mul_left a heq
      have haR : a * R ≡ 1 [ZMOD N] := by
        have : a * R - 1 = (-b) * N := by linarith
        exact Int.modEq_iff_dvd.mpr ⟨b, by linarith⟩
      calc OMA.S_mo_46256.montRedc R N N' 0
          = 1 * OMA.S_mo_46256.montRedc R N N' 0 := (one_mul _).symm
        _ ≡ a * R * OMA.S_mo_46256.montRedc R N N' 0 [ZMOD N] := Int.ModEq.mul_right _ haR.symm
        _ ≡ a * R * OMA.S_mo_46256.montRedc R N N' N [ZMOD N] := h1'
        _ ≡ 1 * OMA.S_mo_46256.montRedc R N N' N [ZMOD N] := Int.ModEq.mul_right _ haR
        _ = OMA.S_mo_46256.montRedc R N N' N := one_mul _
    exact hcancel
  · intro T₁ T₂ h10 h1lt h20 h2lt hredc hq
    have hcong : ∀ T : ℤ, R * OMA.S_mo_46256.montRedc R N N' T ≡ T [ZMOD N] := by
      intro T
      unfold OMA.S_mo_46256.montRedc
      rw [Int.mul_ediv_cancel' (hdvd T)]
      change (T + OMA.S_mo_46256.montQ R N' T * N) % N = T % N
      simp [Int.add_mul_emod_self_right]
    have hmodN : T₁ ≡ T₂ [ZMOD N] :=
      (hcong T₁).symm.trans ((Int.ModEq.mul_left R hredc).trans (hcong T₂))
    have hmodR : T₁ ≡ T₂ [ZMOD R] := by
      have hd1 := hdvd T₁
      have hd2 := hdvd T₂
      have hm1 : T₁ + OMA.S_mo_46256.montQ R N' T₁ * N ≡ 0 [ZMOD R] :=
        Int.modEq_zero_iff_dvd.mpr hd1
      have hm2 : T₂ + OMA.S_mo_46256.montQ R N' T₂ * N ≡ 0 [ZMOD R] :=
        Int.modEq_zero_iff_dvd.mpr hd2
      rw [hq] at hm1
      have : T₁ + OMA.S_mo_46256.montQ R N' T₂ * N ≡ T₂ + OMA.S_mo_46256.montQ R N' T₂ * N [ZMOD R] :=
        hm1.trans hm2.symm
      exact Int.ModEq.add_right_cancel' _ this
    have hdvdN : N ∣ (T₁ - T₂) := hmodN.symm.dvd
    have hdvdR : R ∣ (T₁ - T₂) := hmodR.symm.dvd
    have hdvdRN : R * N ∣ (T₁ - T₂) := by
      rcases hcop with ⟨a, b, hab⟩
      rcases hdvdR with ⟨r, hr⟩
      rcases hdvdN with ⟨n, hn⟩
      refine ⟨a * n + b * r, ?_⟩
      calc T₁ - T₂ = (a * R + b * N) * (T₁ - T₂) := by rw [hab, one_mul]
        _ = a * R * (T₁ - T₂) + b * N * (T₁ - T₂) := by ring
        _ = a * R * (N * n) + b * N * (R * r) := by rw [← hn, ← hr]
        _ = R * N * (a * n + b * r) := by ring
    rcases hdvdRN with ⟨k, hk⟩
    have hbound1 : -(R * N) < T₁ - T₂ := by linarith
    have hbound2 : T₁ - T₂ < R * N := by linarith
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    linarith
