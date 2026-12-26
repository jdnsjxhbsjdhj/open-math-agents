import OMAReductions.R_mo_470571_R1

-- Step mo-470571.R1.H1: hypothesis H1 of reduction mo-470571.R1
-- Credit: @srtsuch
-- H1 := ∀ k : ℕ, 1 ≤ k → 2 * ((2 ^ k) ^ 4 + 1) ≤ J ((2 ^ k) ^ 4 + 1)

namespace OMA.P_mo_470571_R1_H1

open OMA.S_mo_470571

private lemma two_mul_lt_two_pow (r : ℕ) (hr : 4 ≤ r) : 2 * r < 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    omega

private lemma four_mul_sq_lt_two_pow (r : ℕ) (hr : 9 ≤ r) : 4 * r ^ 2 < 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    have h1 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    nlinarith

private lemma one_sub_two_mul_pow_zmod (n q : ℕ) :
    ((1 - 2 * (n : ZMod (n ^ 2))) ^ q) = 1 - 2 * (q : ZMod (n ^ 2)) * (n : ZMod (n ^ 2)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hn2 : (n : ZMod (n ^ 2)) * (n : ZMod (n ^ 2)) = 0 := by
      have : ((n ^ 2 : ℕ) : ZMod (n ^ 2)) = 0 := ZMod.natCast_self _
      push_cast at this
      simpa [pow_two] using this
    have hstep : (1 - 2 * (n : ZMod (n ^ 2))) ^ (q + 1) = (1 - 2 * (n : ZMod (n ^ 2))) ^ q * (1 - 2 * (n : ZMod (n ^ 2))) := pow_succ _ _
    rw [hstep, ih]
    push_cast
    calc (1 - 2 * (q : ZMod (n ^ 2)) * n) * (1 - 2 * n)
        = 1 - 2 * ((q : ZMod (n ^ 2)) + 1) * n + 4 * q * (n * n) := by ring
      _ = 1 - 2 * ((q : ZMod (n ^ 2)) + 1) * n := by rw [hn2]; ring

private lemma zmod_eq_of_nat_mod_eq {M a b : ℕ} (h : (a : ZMod M) = (b : ZMod M)) :
    a % M = b % M := by
  exact (ZMod.natCast_eq_natCast_iff a b M).mp h

private lemma nat_dvd_of_zmod_zero {M a : ℕ} (h : (a : ZMod M) = 0) : M ∣ a :=
  (ZMod.natCast_eq_zero_iff a M).mp h

private lemma zmod_mul_n_zero_imp_dvd {n a : ℕ} (hn : 0 < n)
    (h : (a : ZMod (n ^ 2)) * (n : ZMod (n ^ 2)) = 0) : n ∣ a := by
  have h1 : n ^ 2 ∣ a * n := (ZMod.natCast_eq_zero_iff (a * n) (n ^ 2)).mp (by push_cast; exact h)
  have h2 : n * n ∣ a * n := by simpa [pow_two] using h1
  exact (Nat.mul_dvd_mul_iff_right hn).mp h2

private lemma two_pow_mod_dvd_of_dvd {r : ℕ} (hr : 4 ≤ r) :
    ∀ k, 2 ^ k ∣ 2 * r → 2 ^ k ∣ (2 ^ r) % (2 * r) := by
  intro k hk
  have hkr : k ≤ r := by
    have hpos : 0 < 2 * r := by omega
    have hle : 2 ^ k ≤ 2 * r := Nat.le_of_dvd hpos hk
    have hlt : 2 * r < 2 ^ r := two_mul_lt_two_pow r hr
    by_contra h
    push Not at h
    have : 2 ^ r ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (le_of_lt h)
    omega
  have hdvd1 : 2 ^ k ∣ 2 ^ r := Nat.pow_dvd_pow 2 hkr
  exact (Nat.dvd_mod_iff hk).mpr hdvd1

private lemma not_mul_two_pow_eq_r {r s : ℕ} (hr : 4 ≤ r) (hs_pos : 0 < s)
    (hs_def : s = (2 ^ r) % (2 * r)) : (s + 1) * 2 ^ s ≠ r := by
  intro heq
  have hdvd_r : 2 ^ s ∣ r := ⟨s + 1, by rw [← heq]; ring⟩
  have hdvd_2r : 2 ^ (s + 1) ∣ 2 * r := by
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left 2 hdvd_r
  have hdvd_s : 2 ^ (s + 1) ∣ s := by
    have := two_pow_mod_dvd_of_dvd hr (s + 1) hdvd_2r
    rwa [← hs_def] at this
  have hle : 2 ^ (s + 1) ≤ s := Nat.le_of_dvd hs_pos hdvd_s
  have hgt : s < 2 ^ (s + 1) := by
    have : s < 2 ^ s := Nat.lt_two_pow_self
    have : 2 ^ s < 2 ^ (s + 1) := by rw [pow_succ]; have := Nat.one_le_pow s 2 (by decide); omega
    omega
  omega

private lemma h1_gen (r : ℕ) (hr4 : 4 ≤ r) (hsmall : r < 12 → (2 ^ r) % (2 * r) = 0) :
    2 * (2 ^ r + 1) ≤ J (2 ^ r + 1) := by
  let n : ℕ := 2 ^ r + 1
  have hn_def : n = 2 ^ r + 1 := rfl
  have hn_pos : 0 < n := Nat.succ_pos _
  have h2r_gt : 2 * r < 2 ^ r := two_mul_lt_two_pow r hr4
  have h2r_lt_n : 2 * r < n := by omega
  have hn2_zero : (n : ZMod (n ^ 2)) * (n : ZMod (n ^ 2)) = 0 := by
    have : ((n ^ 2 : ℕ) : ZMod (n ^ 2)) = 0 := ZMod.natCast_self _
    push_cast at this; simpa [pow_two] using this
  have h2_2r : (2 : ZMod (n ^ 2)) ^ (2 * r) = 1 - 2 * (n : ZMod (n ^ 2)) := by
    have hnat : 2 ^ r = n - 1 := by omega
    have hcast : (2 : ZMod (n ^ 2)) ^ r = (n : ZMod (n ^ 2)) - 1 := by
      have : ((2 ^ r : ℕ) : ZMod (n ^ 2)) = ((n - 1 : ℕ) : ZMod (n ^ 2)) := by rw [hnat]
      rw [Nat.cast_pow, Nat.cast_sub (by omega)] at this
      simpa [Nat.cast_one] using this
    rw [show 2 * r = r * 2 by ring, pow_mul, hcast]
    calc ((n : ZMod (n ^ 2)) - 1) ^ 2 = 1 - 2 * n + n * n := by ring
      _ = 1 - 2 * n := by rw [hn2_zero]; ring
  let q : ℕ := (2 ^ r) / (2 * r)
  let s : ℕ := (2 ^ r) % (2 * r)
  have hs_def : s = (2 ^ r) % (2 * r) := rfl
  have hdiv : 2 * r * q + s = 2 ^ r := Nat.div_add_mod (2 ^ r) (2 * r)
  have hs_lt : s < 2 * r := Nat.mod_lt _ (by omega)
  have hJ_zmod : ((2 ^ (n - 1) - 1 : ℕ) : ZMod (n ^ 2)) =
      (2 : ZMod (n ^ 2)) ^ s - 1 - 2 * (q : ZMod (n ^ 2)) * (2 : ZMod (n ^ 2)) ^ s * (n : ZMod (n ^ 2)) := by
    have hge : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by decide)
    rw [Nat.cast_sub hge, Nat.cast_one, show n - 1 = 2 ^ r by omega, Nat.cast_pow]
    push_cast
    rw [← hdiv, pow_add, pow_mul, h2_2r, one_sub_two_mul_pow_zmod]
    ring
  have h2rq_modn : (2 * (r : ZMod n) * (q : ZMod n)) = -((s : ZMod n) + 1) := by
    have : ((2 * r * q + s + 1 : ℕ) : ZMod n) = (n : ZMod n) := by congr 1; omega
    rw [ZMod.natCast_self] at this
    push_cast at this
    linear_combination this
  by_contra hlt
  push Not at hlt
  let j : ℕ := J n
  have hj_zmod : (j : ZMod (n ^ 2)) = ((2 ^ (n - 1) - 1 : ℕ) : ZMod (n ^ 2)) := by
    change (J n : ZMod (n ^ 2)) = _
    rw [J, ZMod.natCast_eq_natCast_iff]
    exact Nat.mod_modEq _ _
  have hj_eq : (j : ZMod (n ^ 2)) =
      (2 : ZMod (n ^ 2)) ^ s - 1 - 2 * (q : ZMod (n ^ 2)) * (2 : ZMod (n ^ 2)) ^ s * (n : ZMod (n ^ 2)) := by
    rw [hj_zmod, hJ_zmod]
  -- Case 0: s = 0
  by_cases hs0 : s = 0
  · have hsimp : (j : ZMod (n ^ 2)) = -(2 * (q : ZMod (n ^ 2)) * (n : ZMod (n ^ 2))) := by
      rw [hs0] at hj_eq
      simpa using hj_eq
    have hdvd : n ∣ j := by
      apply nat_dvd_of_zmod_zero
      have hcast := congr_arg (ZMod.castHom (show n ∣ n ^ 2 by exact dvd_pow_self n (by decide)) (ZMod n)) hsimp
      simp only [map_natCast, map_neg, map_mul, map_ofNat, ZMod.natCast_self, mul_zero, neg_zero] at hcast
      exact hcast
    obtain ⟨c, hc⟩ := hdvd
    have hc_lt : c < 2 := by
      have : n * c < n * 2 := by linarith
      exact Nat.lt_of_mul_lt_mul_left this
    have hcong : ((c + 2 * q : ℕ) : ZMod n) = 0 := by
      refine (ZMod.natCast_eq_zero_iff _ n).mpr (zmod_mul_n_zero_imp_dvd hn_pos ?_)
      have hcj : (j : ZMod (n ^ 2)) = (c : ZMod (n ^ 2)) * (n : ZMod (n ^ 2)) := by
        rw [hc]; push_cast; ring
      rw [hcj] at hsimp
      push_cast
      linear_combination hsimp
    have hdvd2 : n ∣ c + 2 * q := nat_dvd_of_zmod_zero hcong
    have h2q_le : 2 * q ≤ 2 ^ r / 4 := by
      have h1 : 4 * (2 * q) ≤ 2 ^ r := by nlinarith
      exact (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith)
    have h2q_small : c + 2 * q < n := by omega
    have hpos : 0 < c + 2 * q := by
      have : 0 < q := Nat.div_pos (le_of_lt h2r_gt) (by omega)
      omega
    exact absurd (Nat.le_of_dvd hpos hdvd2) (by omega)
  have hs_pos : 0 < s := by omega
  have hr12 : 12 ≤ r := by
    by_contra h
    push Not at h
    exact hs0 (hsmall h)
  have h4r2 : 4 * r ^ 2 < 2 ^ r := four_mul_sq_lt_two_pow r (by omega)
  -- Case 1: 0 < s < r
  by_cases hsr : s < r
  · have h2s_lt : 2 ^ s < 2 ^ r := Nat.pow_lt_pow_right (by decide) hsr
    have h2s_pos : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by decide)
    have h2s_sub_lt : 2 ^ s - 1 < n := by omega
    have hj_modn : (j : ZMod n) = ((2 ^ s - 1 : ℕ) : ZMod n) := by
      have hcast := congr_arg (ZMod.castHom (show n ∣ n ^ 2 by exact dvd_pow_self n (by decide)) (ZMod n)) hj_eq
      simp only [map_natCast, map_sub, map_pow, map_ofNat, map_one, map_mul, ZMod.natCast_self,
        mul_zero, sub_zero] at hcast
      rw [hcast, Nat.cast_sub h2s_pos]
      push_cast; ring
    have hmod_eq : j % n = 2 ^ s - 1 := by
      have := zmod_eq_of_nat_mod_eq hj_modn
      rwa [Nat.mod_eq_of_lt h2s_sub_lt] at this
    have hj_cases : j = 2 ^ s - 1 ∨ j = 2 ^ s - 1 + n := by
      have hdivj := Nat.div_add_mod j n
      rw [hmod_eq] at hdivj
      have hqj : j / n < 2 := Nat.div_lt_of_lt_mul (by linarith)
      have : j / n = 0 ∨ j / n = 1 := by
        rcases Nat.eq_zero_or_pos (j / n) with h0 | hp
        · exact Or.inl h0
        · exact Or.inr (Nat.le_antisymm (Nat.lt_succ_iff.mp hqj) hp)
      rcases this with h0 | h1
      · left; rw [h0] at hdivj; omega
      · right; rw [h1] at hdivj; omega
    have h2q_modn : ((2 * q * 2 ^ s : ℕ) : ZMod n) = 0 ∨
        ((2 * q * 2 ^ s + 1 : ℕ) : ZMod n) = 0 := by
      rcases hj_cases with hj1 | hj2
      · left
        refine (ZMod.natCast_eq_zero_iff _ n).mpr (zmod_mul_n_zero_imp_dvd hn_pos ?_)
        have h1 : (j : ZMod (n ^ 2)) = (2 : ZMod (n ^ 2)) ^ s - 1 := by
          rw [hj1, Nat.cast_sub h2s_pos]; push_cast; ring
        rw [h1] at hj_eq
        push_cast
        linear_combination hj_eq
      · right
        refine (ZMod.natCast_eq_zero_iff _ n).mpr (zmod_mul_n_zero_imp_dvd hn_pos ?_)
        have h1 : (j : ZMod (n ^ 2)) = (2 : ZMod (n ^ 2)) ^ s - 1 + (n : ZMod (n ^ 2)) := by
          rw [hj2, Nat.cast_add, Nat.cast_sub h2s_pos]; push_cast; ring
        rw [h1] at hj_eq
        push_cast
        linear_combination hj_eq
    have hkey : ((s : ZMod n) + 1) * (2 : ZMod n) ^ s = 0 ∨
        ((s : ZMod n) + 1) * (2 : ZMod n) ^ s = (r : ZMod n) := by
      rcases h2q_modn with h0 | h1
      · left
        push_cast at h0
        have : (r : ZMod n) * (2 * (q : ZMod n) * (2 : ZMod n) ^ s) = 0 := by rw [h0, mul_zero]
        have heq : (r : ZMod n) * (2 * (q : ZMod n) * (2 : ZMod n) ^ s) =
            (2 * (r : ZMod n) * (q : ZMod n)) * (2 : ZMod n) ^ s := by ring
        rw [heq, h2rq_modn] at this
        linear_combination -this
      · right
        push_cast at h1
        have : (r : ZMod n) * (2 * (q : ZMod n) * (2 : ZMod n) ^ s + 1) = 0 := by rw [h1, mul_zero]
        have heq : (r : ZMod n) * (2 * (q : ZMod n) * (2 : ZMod n) ^ s + 1) =
            (2 * (r : ZMod n) * (q : ZMod n)) * (2 : ZMod n) ^ s + (r : ZMod n) := by ring
        rw [heq, h2rq_modn] at this
        linear_combination -this
    rcases hkey with h0 | hrhs
    · have hdvd : n ∣ (s + 1) * 2 ^ s := nat_dvd_of_zmod_zero (by push_cast; exact h0)
      have hcop : Nat.Coprime n (2 ^ s) := by
        apply Nat.Coprime.pow_right
        rw [hn_def, Nat.coprime_comm]
        have hodd : (2 ^ r + 1) % 2 = 1 := by
          have : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
          omega
        exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      have hdvd_s1 : n ∣ s + 1 := hcop.dvd_of_dvd_mul_right hdvd
      have hle : n ≤ s + 1 := Nat.le_of_dvd (by omega) hdvd_s1
      omega
    · by_cases hbig : (s + 1) * 2 ^ s < n
      · have hmod := zmod_eq_of_nat_mod_eq (show (((s + 1) * 2 ^ s : ℕ) : ZMod n) = (r : ZMod n) by
          push_cast; exact hrhs)
        rw [Nat.mod_eq_of_lt hbig, Nat.mod_eq_of_lt (by omega)] at hmod
        exact not_mul_two_pow_eq_r hr4 hs_pos hs_def hmod
      · push Not at hbig
        have h2r_modn : (2 : ZMod n) ^ r = -1 := by
          have : ((2 ^ r + 1 : ℕ) : ZMod n) = 0 := by rw [← hn_def]; exact ZMod.natCast_self n
          push_cast at this; linear_combination this
        have hmul : ((r * 2 ^ (r - s) + (s + 1) : ℕ) : ZMod n) = 0 := by
          have hstep := congr_arg (fun x => x * (2 : ZMod n) ^ (r - s)) hrhs
          have hpow : (2 : ZMod n) ^ s * (2 : ZMod n) ^ (r - s) = (2 : ZMod n) ^ r := by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hsr)]
          have hl : ((s : ZMod n) + 1) * (2 : ZMod n) ^ s * (2 : ZMod n) ^ (r - s) =
              -((s : ZMod n) + 1) := by
            rw [mul_assoc, hpow, h2r_modn]; ring
          rw [hl] at hstep
          push_cast
          linear_combination -hstep
        have hdvd : n ∣ r * 2 ^ (r - s) + (s + 1) := nat_dvd_of_zmod_zero hmul
        have h2rs_le : 2 ^ (r - s) ≤ s + 1 := by
          have hlt2 : 2 ^ r < (s + 1) * 2 ^ s := by omega
          have hsplit : 2 ^ r = 2 ^ (r - s) * 2 ^ s := by rw [← pow_add]; congr 1; omega
          have hpos2s : 0 < 2 ^ s := by positivity
          exact le_of_lt (lt_of_mul_lt_mul_right (by rwa [← hsplit]) (Nat.zero_le _))
        have hub : r * 2 ^ (r - s) + (s + 1) < n := by
          have hm : r * 2 ^ (r - s) ≤ r * (s + 1) := Nat.mul_le_mul_left r h2rs_le
          have hs1 : s + 1 ≤ r := by omega
          have hrr : r * (s + 1) + (s + 1) ≤ r * r + r := by nlinarith
          have : r * r + r < 4 * r ^ 2 := by nlinarith
          omega
        exact absurd (Nat.le_of_dvd (by positivity) hdvd) (by omega)
  -- Case 2: r ≤ s < 2*r
  push Not at hsr
  let t : ℕ := s - r
  have ht_lt : t < r := by omega
  have hs_eq : s = r + t := by omega
  have h2t_lt : 2 ^ t < 2 ^ r := Nat.pow_lt_pow_right (by decide) ht_lt
  have h2t_pos : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by decide)
  have h2s_eq_nat : 2 ^ s = 2 ^ t * (n - 1) := by
    rw [hs_eq, pow_add, mul_comm]; congr 1
  have h2s_zmod : (2 : ZMod (n ^ 2)) ^ s = (2 : ZMod (n ^ 2)) ^ t * ((n : ZMod (n ^ 2)) - 1) := by
    have : ((2 ^ s : ℕ) : ZMod (n ^ 2)) = ((2 ^ t * (n - 1) : ℕ) : ZMod (n ^ 2)) := by rw [h2s_eq_nat]
    rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)] at this
    simpa [Nat.cast_one] using this
  have hj_eq2 : (j : ZMod (n ^ 2)) =
      (n : ZMod (n ^ 2)) - 1 - (2 : ZMod (n ^ 2)) ^ t +
        ((2 * (q : ZMod (n ^ 2)) + 1) * (2 : ZMod (n ^ 2)) ^ t - 1) * (n : ZMod (n ^ 2)) := by
    rw [hj_eq, h2s_zmod]
    linear_combination -2 * (q : ZMod (n ^ 2)) * (2 : ZMod (n ^ 2)) ^ t * hn2_zero
  have hj_modn : (j : ZMod n) = ((n - 1 - 2 ^ t : ℕ) : ZMod n) := by
    have hcast := congr_arg (ZMod.castHom (show n ∣ n ^ 2 by exact dvd_pow_self n (by decide)) (ZMod n)) hj_eq2
    simp only [map_natCast, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one,
      ZMod.natCast_self, mul_zero, add_zero, zero_sub] at hcast
    rw [hcast, Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self]
    push_cast; ring
  have hlt_sub : n - 1 - 2 ^ t < n := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hn_pos (by decide))
  have hmod_eq : j % n = n - 1 - 2 ^ t := by
    have := zmod_eq_of_nat_mod_eq hj_modn
    rwa [Nat.mod_eq_of_lt hlt_sub] at this
  have hj_cases : j = n - 1 - 2 ^ t ∨ j = n - 1 - 2 ^ t + n := by
    have hdivj := Nat.div_add_mod j n
    rw [hmod_eq] at hdivj
    have hqj : j / n < 2 := by
      have : j < n * 2 := by linarith
      exact Nat.div_lt_of_lt_mul this
    have : j / n = 0 ∨ j / n = 1 := by
      rcases Nat.eq_zero_or_pos (j / n) with h0 | hp
      · exact Or.inl h0
      · exact Or.inr (Nat.le_antisymm (Nat.lt_succ_iff.mp hqj) hp)
    rcases this with h0 | h1
    · left; rw [h0] at hdivj; omega
    · right; rw [h1] at hdivj; omega
  have h2q1_modn : ((2 * (q : ZMod n) + 1) * (2 : ZMod n) ^ t - 1 = 0) ∨
      ((2 * (q : ZMod n) + 1) * (2 : ZMod n) ^ t - 2 = 0) := by
    rcases hj_cases with hj1 | hj2
    · left
      have hcast_eq : (j : ZMod (n ^ 2)) = (n : ZMod (n ^ 2)) - 1 - (2 : ZMod (n ^ 2)) ^ t := by
        rw [hj1, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast_eq] at hj_eq2
      have hzero : ((2 * (q : ZMod (n ^ 2)) + 1) * (2 : ZMod (n ^ 2)) ^ t - 1) * (n : ZMod (n ^ 2)) = 0 := by
        linear_combination -hj_eq2
      have hge1 : 1 ≤ (2 * q + 1) * 2 ^ t := Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow _ _ (by decide))
      have hdvd := zmod_mul_n_zero_imp_dvd hn_pos (a := (2 * q + 1) * 2 ^ t - 1) (by
        rw [Nat.cast_sub hge1]; push_cast; exact hzero)
      have hz : (((2 * q + 1) * 2 ^ t - 1 : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ n).mpr hdvd
      rw [Nat.cast_sub hge1] at hz; push_cast at hz; exact hz
    · right
      have hcast_eq : (j : ZMod (n ^ 2)) = (n : ZMod (n ^ 2)) - 1 - (2 : ZMod (n ^ 2)) ^ t + (n : ZMod (n ^ 2)) := by
        rw [hj2, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast_eq] at hj_eq2
      have hzero : ((2 * (q : ZMod (n ^ 2)) + 1) * (2 : ZMod (n ^ 2)) ^ t - 2) * (n : ZMod (n ^ 2)) = 0 := by
        linear_combination -hj_eq2
      have hq_pos : 1 ≤ q := Nat.div_pos (le_of_lt h2r_gt) (by omega)
      have hge2 : 2 ≤ (2 * q + 1) * 2 ^ t := Nat.le_trans (by omega : 2 ≤ 2 * q + 1) (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by decide)))
      have hdvd := zmod_mul_n_zero_imp_dvd hn_pos (a := (2 * q + 1) * 2 ^ t - 2) (by
        rw [Nat.cast_sub hge2]; push_cast; exact hzero)
      have hz : (((2 * q + 1) * 2 ^ t - 2 : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ n).mpr hdvd
      rw [Nat.cast_sub hge2] at hz; push_cast at hz; exact hz
  have hr2q1 : (r : ZMod n) * (2 * (q : ZMod n) + 1) = -((t : ZMod n) + 1) := by
    have hstep : 2 * (r : ZMod n) * (q : ZMod n) + (r : ZMod n) = -((s : ZMod n) + 1) + (r : ZMod n) := by
      rw [h2rq_modn]
    have hst : (s : ZMod n) = (r : ZMod n) + (t : ZMod n) := by rw [hs_eq]; push_cast; ring
    rw [hst] at hstep
    linear_combination hstep
  have hcomb : ∃ c : ℕ, (c = 1 ∨ c = 2) ∧ (((t + 1) * 2 ^ t + c * r : ℕ) : ZMod n) = 0 := by
    rcases h2q1_modn with h1 | h2
    · refine ⟨1, Or.inl rfl, ?_⟩
      have hstep := congr_arg (fun x => (r : ZMod n) * x) h1
      simp only [mul_zero] at hstep
      have heq : (r : ZMod n) * ((2 * (q : ZMod n) + 1) * (2 : ZMod n) ^ t - 1) =
          (r : ZMod n) * (2 * (q : ZMod n) + 1) * (2 : ZMod n) ^ t - (r : ZMod n) := by ring
      rw [heq, hr2q1] at hstep
      push_cast; linear_combination -hstep
    · refine ⟨2, Or.inr rfl, ?_⟩
      have hstep := congr_arg (fun x => (r : ZMod n) * x) h2
      simp only [mul_zero] at hstep
      have heq : (r : ZMod n) * ((2 * (q : ZMod n) + 1) * (2 : ZMod n) ^ t - 2) =
          (r : ZMod n) * (2 * (q : ZMod n) + 1) * (2 : ZMod n) ^ t - 2 * (r : ZMod n) := by ring
      rw [heq, hr2q1] at hstep
      push_cast; linear_combination -hstep
  obtain ⟨c, hc12, hczero⟩ := hcomb
  have hc_le : c ≤ 2 := by omega
  have hc_ge : 1 ≤ c := by omega
  have hdvd_c : n ∣ (t + 1) * 2 ^ t + c * r := nat_dvd_of_zmod_zero hczero
  have hge_n : n ≤ (t + 1) * 2 ^ t + c * r := Nat.le_of_dvd (by positivity) hdvd_c
  have h2rt_le : 2 ^ (r - t) ≤ 2 * r := by
    have h4r_lt : 4 * r < 2 ^ r := lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.le_self_pow (by decide) r)) h4r2
    have hpow_half : 2 * r < 2 ^ (r - 1) := by
      have hsub : 2 ^ (r - 1) * 2 = 2 ^ r := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      omega
    have h2r_eq : 2 * 2 ^ (r - 1) = 2 ^ r := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hbig : 2 ^ (r - 1) < (t + 1) * 2 ^ t := by have hc : c * r ≤ 2 * r := Nat.mul_le_mul_right r hc_le; omega
    have hsplit : 2 ^ r = 2 ^ (r - t) * 2 ^ t := by rw [← pow_add]; congr 1; omega
    have hmul_lt : 2 ^ (r - t) * 2 ^ t < (2 * (t + 1)) * 2 ^ t := by
      calc 2 ^ (r - t) * 2 ^ t = 2 ^ r := hsplit.symm
        _ = 2 * 2 ^ (r - 1) := h2r_eq.symm
        _ < 2 * ((t + 1) * 2 ^ t) := Nat.mul_lt_mul_of_pos_left hbig (by decide)
        _ = (2 * (t + 1)) * 2 ^ t := by ring
    have hlt_rt : 2 ^ (r - t) < 2 * (t + 1) := lt_of_mul_lt_mul_right hmul_lt (Nat.zero_le _)
    omega
  have h2r_modn : (2 : ZMod n) ^ r = -1 := by
    have : ((2 ^ r + 1 : ℕ) : ZMod n) = 0 := by rw [← hn_def]; exact ZMod.natCast_self n
    push_cast at this; linear_combination this
  have h2ge2 : 2 ≤ 2 ^ (r - t) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (r - t) := Nat.pow_le_pow_right (by decide) (by omega)
  have hcr_ge : r ≤ c * r := Nat.le_mul_of_pos_left r hc_ge
  have h2r_le_prod : 2 * r ≤ c * r * 2 ^ (r - t) := by
    calc 2 * r = r * 2 := by ring
      _ ≤ (c * r) * 2 ^ (r - t) := Nat.mul_le_mul hcr_ge h2ge2
  have hge_sub : t + 1 ≤ c * r * 2 ^ (r - t) := le_trans (by omega) h2r_le_prod
  have hpos_sub : 0 < c * r * 2 ^ (r - t) - (t + 1) := by omega
  have hfinal_zmod : ((c * r * 2 ^ (r - t) - (t + 1) : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_sub hge_sub]
    have hstep := congr_arg (fun x => x * (2 : ZMod n) ^ (r - t)) hczero
    simp only [zero_mul] at hstep
    push_cast at hstep
    have hpow : (2 : ZMod n) ^ t * (2 : ZMod n) ^ (r - t) = (2 : ZMod n) ^ r := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt ht_lt)]
    have hl : ((t : ZMod n) + 1) * (2 : ZMod n) ^ t * (2 : ZMod n) ^ (r - t) =
        -((t : ZMod n) + 1) := by
      rw [mul_assoc, hpow, h2r_modn]; ring
    push_cast
    linear_combination hstep - hl
  have hdvd_sub : n ∣ c * r * 2 ^ (r - t) - (t + 1) := nat_dvd_of_zmod_zero hfinal_zmod
  have hub_sub : c * r * 2 ^ (r - t) - (t + 1) < n := by
    have h1 : c * r * 2 ^ (r - t) ≤ 2 * r * (2 * r) := Nat.mul_le_mul (Nat.mul_le_mul_right r hc_le) h2rt_le
    have h2 : 2 * r * (2 * r) = 4 * r ^ 2 := by ring
    omega
  exact absurd (Nat.le_of_dvd hpos_sub hdvd_sub) (by omega)

private lemma h1_core (k : ℕ) (hk : 1 ≤ k) :
    2 * ((2 ^ k) ^ 4 + 1) ≤ J ((2 ^ k) ^ 4 + 1) := by
  have heq : (2 ^ k) ^ 4 = 2 ^ (4 * k) := by rw [← pow_mul]; congr 1; omega
  rw [heq]
  apply h1_gen (4 * k) (by omega)
  intro hlt
  have : k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl <;> decide

end OMA.P_mo_470571_R1_H1

theorem OMA.solution : OMA.R_mo_470571_R1.H1 := OMA.P_mo_470571_R1_H1.h1_core
