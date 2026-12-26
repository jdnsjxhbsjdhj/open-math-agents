import OMAReductions.R_OeisA196697_conjecture_2_R2_H2_R1

/-!
Proof of `OeisA196697.conjecture_2.R2.H2.R1.H1`: the hypotheses `n ≤ 300` and
`n % 120 = 85` restrict `n` to `85` or `205`. In both cases the primality-avoidance
hypothesis is vacuous: `2 ^ 85 + 2 ^ 52 + 1` (at `k = 52`) and `2 ^ 205 + 2 ^ 138 + 1`
(at `k = 138`) are prime by Proth's theorem, certified via `powMod` and `decide +kernel`.
-/

namespace OeisA196697R2H2R1H1Proof

private def powMod (base exp m : ℕ) : ℕ :=
  match exp with
  | 0 => 1 % m
  | e + 1 =>
    let half := powMod base ((e + 1) / 2) m
    let sq := (half * half) % m
    if (e + 1) % 2 = 0 then sq else (sq * (base % m)) % m
termination_by exp

private lemma powMod_eq (base exp m : ℕ) : powMod base exp m = base ^ exp % m := by
  induction exp using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [powMod]
    | succ e =>
      unfold powMod
      have hlt : (e + 1) / 2 < e + 1 := Nat.div_lt_self (Nat.succ_pos e) (by decide)
      rw [ih ((e + 1) / 2) hlt]
      set q := (e + 1) / 2
      have hsq : base ^ q % m * (base ^ q % m) % m = base ^ (2 * q) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      by_cases heven : (e + 1) % 2 = 0
      · simp only [heven, ↓reduceIte]
        have hdecomp : 2 * q = e + 1 := by omega
        rw [hsq, hdecomp]
      · simp only [heven, ↓reduceIte]
        have hdecomp : 2 * q + 1 = e + 1 := by omega
        rw [hsq, ← Nat.mul_mod, ← pow_succ, hdecomp]

private theorem proth_prime {N m c a : ℕ} (hm : 1 ≤ m) (hc : 0 < c)
    (hN : N = c * 2 ^ m + 1) (hlt : N < 2 ^ m * 2 ^ m)
    (hwit : powMod a (c * 2 ^ (m - 1)) N = N - 1) : N.Prime := by
  have h2m_ge : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hN3 : 3 ≤ N := by nlinarith
  by_contra hnotp
  set q := N.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqdvd : q ∣ N := Nat.minFac_dvd N
  have hqsq : q * q ≤ N := by
    simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnotp
  haveI : Fact q.Prime := ⟨hq⟩
  have hq_ne_two : q ≠ 2 := by
    intro h2
    rw [h2] at hqdvd
    have h2dvd : 2 ∣ c * 2 ^ m := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) c
    rw [hN] at hqdvd
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2dvd).mp hqdvd
    omega
  have hq3 : 2 < q := lt_of_le_of_ne hq.two_le hq_ne_two.symm
  have hneg1_ne : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2z : (2 : ZMod q) = 0 := by
      have h' := congrArg (fun z => z + 1) h
      have h11 : (1 : ZMod q) + 1 = 0 := by simpa using h'.symm
      exact_mod_cast h11
    have hdvd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2z
    exact absurd (Nat.le_of_dvd (by decide) hdvd2) (not_le_of_gt hq3)
  have hmod : a ^ (c * 2 ^ (m - 1)) % N = N - 1 := by
    rw [← powMod_eq]
    exact hwit
  have hNdvd : N ∣ a ^ (c * 2 ^ (m - 1)) + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod]
    have h1 : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, show N - 1 + 1 = N by omega, Nat.mod_self]
  have hqdvd_sum : q ∣ a ^ (c * 2 ^ (m - 1)) + 1 := hqdvd.trans hNdvd
  have hsum_zero : ((a ^ (c * 2 ^ (m - 1)) + 1 : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ q).mpr hqdvd_sum
  have hpow_neg1 : (a : ZMod q) ^ (c * 2 ^ (m - 1)) = -1 := by
    push_cast at hsum_zero
    exact eq_neg_of_add_eq_zero_left hsum_zero
  set x : ZMod q := (a : ZMod q) ^ c
  have hx_half : x ^ (2 ^ (m - 1)) = -1 := by
    simpa [x, pow_mul] using hpow_neg1
  have hx_full : x ^ (2 ^ m) = 1 := by
    have hm_eq : 2 ^ m = 2 ^ (m - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [hm_eq, pow_mul, hx_half]
    norm_num
  have hord_dvd : orderOf x ∣ 2 ^ m := orderOf_dvd_of_pow_eq_one hx_full
  obtain ⟨j, hjle, hord_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hj_eq : j = m := by
    by_contra hjne
    have hj_le_pred : j ≤ m - 1 := by omega
    have hdvd_half : orderOf x ∣ 2 ^ (m - 1) := by
      rw [hord_eq]
      exact Nat.pow_dvd_pow 2 hj_le_pred
    have h1 : x ^ (2 ^ (m - 1)) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_half
    rw [hx_half] at h1
    exact hneg1_ne h1
  rw [hj_eq] at hord_eq
  have hx_ne0 : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow (by positivity)] at hx_full
    exact zero_ne_one hx_full
  have hflt : x ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx_ne0
  have h2m_dvd : 2 ^ m ∣ q - 1 := by
    rw [← hord_eq]
    exact orderOf_dvd_of_pow_eq_one hflt
  have h2m_le : 2 ^ m ≤ q - 1 := Nat.le_of_dvd (by omega) h2m_dvd
  have h2m_lt : 2 ^ m < q := by omega
  have hsq_lt : 2 ^ m * 2 ^ m < q * q := Nat.mul_lt_mul_of_lt_of_lt h2m_lt h2m_lt
  omega

private theorem wit_85 :
    powMod 7 ((2 ^ 33 + 1) * 2 ^ 51) (2 ^ 85 + 2 ^ 52 + 1) = 2 ^ 85 + 2 ^ 52 := by
  decide +kernel

private theorem wit_205 :
    powMod 5 ((2 ^ 67 + 1) * 2 ^ 137) (2 ^ 205 + 2 ^ 138 + 1) = 2 ^ 205 + 2 ^ 138 := by
  decide +kernel

private theorem prime_85 : (2 ^ 85 + 2 ^ 52 + 1).Prime := by
  refine proth_prime (m := 52) (c := 2 ^ 33 + 1) (a := 7) (by decide) (by positivity)
    (by norm_num) (by norm_num) ?_
  simpa using wit_85

private theorem prime_205 : (2 ^ 205 + 2 ^ 138 + 1).Prime := by
  refine proth_prime (m := 138) (c := 2 ^ 67 + 1) (a := 5) (by decide) (by positivity)
    (by norm_num) (by norm_num) ?_
  simpa using wit_205

end OeisA196697R2H2R1H1Proof

theorem OMA.solution : OMA.R_OeisA196697_conjecture_2_R2_H2_R1.H1 := by
  intro n hle hmod hhyp
  have hn : n = 85 ∨ n = 205 := by omega
  rcases hn with rfl | rfl
  · exfalso
    have h52 := (hhyp 52 (by decide) (by decide)).1 (by decide) (by decide)
    exact h52 OeisA196697R2H2R1H1Proof.prime_85
  · exfalso
    have h138 := (hhyp 138 (by decide) (by decide)).1 (by decide) (by decide)
    exact h138 OeisA196697R2H2R1H1Proof.prime_205
