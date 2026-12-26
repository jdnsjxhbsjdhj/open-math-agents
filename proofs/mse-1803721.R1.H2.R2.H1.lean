import OMAReductions.R_mse_1803721_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_1803721_R1_H2_R2_H1

private theorem smallmod {p : ℕ} (hp : p.Prime) (x m e : ℕ) :
    x ^ (m * p ^ e) ≡ x ^ m [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ p, ← Nat.mul_assoc, pow_mul, ZMod.pow_card]
    exact ih

private theorem collapse {p : ℕ} (hp : p.Prime) (x : ℕ) (hc : x.Coprime p) (m e : ℕ) :
    x ^ (m * p ^ (e + 1)) ≡ x ^ (p * m) [MOD p ^ 2] := by
  have ht := Nat.ModEq.pow_totient (hc.pow_right 2)
  have hphi : (p ^ 2).totient = p * (p - 1) := by
    simpa using Nat.totient_prime_pow_succ hp 1
  have he : p * p = p + (p ^ 2).totient := by
    rw [hphi, Nat.add_comm p, ← Nat.mul_succ]
    exact congrArg (p * ·) (Nat.sub_add_cancel hp.one_le).symm
  have step : (x ^ p) ^ p ≡ x ^ p [MOD p ^ 2] := by
    rw [← pow_mul, he, pow_add]
    simpa using ht.mul_left (x ^ p)
  have aux (k : ℕ) : x ^ (p ^ (k + 1)) ≡ x ^ p [MOD p ^ 2] := by
    induction k with
    | zero => simp only [zero_add, pow_one]; rfl
    | succ k ih =>
      rw [pow_succ p (k + 1), pow_mul]
      exact (ih.pow p).trans step
  simpa only [mul_comm m, pow_mul] using (aux e).pow m

private theorem prime_pow_collapse {n r k e : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r)
    (heq : n = k * r ^ (e + 1)) (hd : n ^ 2 ∣ 3 ^ n + 2 ^ n + 1) :
    r ∣ 3 ^ k + 2 ^ k + 1 ∧ r ^ 2 ∣ 3 ^ (r * k) + 2 ^ (r * k) + 1 := by
  subst heq
  have hrn : r ∣ k * r ^ (e + 1) :=
    dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : e + 1 ≠ 0)) _
  have h2 : r ^ 2 ∣ 3 ^ (k * r ^ (e + 1)) + 2 ^ (k * r ^ (e + 1)) + 1 :=
    dvd_trans (pow_dvd_pow_of_dvd hrn 2) hd
  have h1 : r ∣ 3 ^ (k * r ^ (e + 1)) + 2 ^ (k * r ^ (e + 1)) + 1 :=
    dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) h2
  constructor
  · have hh : 3 ^ (k * r ^ (e + 1)) + 2 ^ (k * r ^ (e + 1)) + 1 ≡
        3 ^ k + 2 ^ k + 1 [MOD r] :=
      ((smallmod hr 3 k (e + 1)).add (smallmod hr 2 k (e + 1))).add_right 1
    exact Nat.modEq_zero_iff_dvd.mp (hh.symm.trans (Nat.modEq_zero_iff_dvd.mpr h1))
  · have hc (x : ℕ) (hx : 0 < x) (hxr : x < r) : x.Coprime r :=
      (hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hx hxr)).symm
    have hh : 3 ^ (k * r ^ (e + 1)) + 2 ^ (k * r ^ (e + 1)) + 1 ≡
        3 ^ (r * k) + 2 ^ (r * k) + 1 [MOD r ^ 2] :=
      ((collapse hr 3 (hc 3 (by omega) (by omega)) k e).add
        (collapse hr 2 (hc 2 (by omega) (by omega)) k e)).add_right 1
    exact Nat.modEq_zero_iff_dvd.mp (hh.symm.trans (Nat.modEq_zero_iff_dvd.mpr h2))

private theorem odd_of_dvd_odd {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rw [Nat.odd_iff] at hb ⊢
  by_contra h
  have h2a : 2 ∣ a := by omega
  have h2b : 2 ∣ b := h2a.trans hab
  omega

private theorem teichmuller_excl {p m : ℕ} (hp : p.Prime) (hp128 : 128 ≤ p)
    (hgcd : Nat.gcd m (p - 1) ∣ 3) (hdiv1 : p ∣ 3 ^ m + 2 ^ m + 1) :
    ¬ (6 ^ m ≡ 1 [MOD p]) := by
  intro h6
  have : Fact p.Prime := ⟨hp⟩
  have hsum : (3 : ZMod p) ^ m + (2 : ZMod p) ^ m + 1 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (3 ^ m + 2 ^ m + 1) p).mpr hdiv1
    push_cast at h
    exact h
  have hprod : (3 : ZMod p) ^ m * (2 : ZMod p) ^ m = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff (6 ^ m) 1 p).mpr h6
    push_cast at h
    rw [← mul_pow]
    simpa [show (3 : ZMod p) * 2 = 6 by norm_num] using h
  have h3_cube : ((3 : ZMod p) ^ m) ^ 3 = 1 := by
    have hu2 : ((3 : ZMod p) ^ m) ^ 2 + (3 : ZMod p) ^ m + 1 = 0 := by
      linear_combination (3 : ZMod p) ^ m * hsum - hprod
    have hu3 : ((3 : ZMod p) ^ m) ^ 3 - 1 = 0 := by
      linear_combination ((3 : ZMod p) ^ m - 1) * hu2
    exact sub_eq_zero.mp hu3
  have h2_cube : ((2 : ZMod p) ^ m) ^ 3 = 1 := by
    have hv2 : ((2 : ZMod p) ^ m) ^ 2 + (2 : ZMod p) ^ m + 1 = 0 := by
      linear_combination (2 : ZMod p) ^ m * hsum - hprod
    have hv3 : ((2 : ZMod p) ^ m) ^ 3 - 1 = 0 := by
      linear_combination ((2 : ZMod p) ^ m - 1) * hv2
    exact sub_eq_zero.mp hv3
  have h3_3m : (3 : ZMod p) ^ (3 * m) = 1 := by
    rw [mul_comm, pow_mul]
    exact h3_cube
  have h2_3m : (2 : ZMod p) ^ (3 * m) = 1 := by
    rw [mul_comm, pow_mul]
    exact h2_cube
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hd3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd3
    omega
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd2
    omega
  have h3_flt : (3 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h3_ne
  have h2_flt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne
  have hgcd9 : Nat.gcd (3 * m) (p - 1) ∣ 9 := by
    have h1 : Nat.gcd (3 * m) (p - 1) ∣ Nat.gcd (3 * m) (3 * (p - 1)) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _))
    rw [Nat.gcd_mul_left] at h1
    exact h1.trans (Nat.mul_dvd_mul_left 3 hgcd)
  have h3_9 : (3 : ZMod p) ^ 9 = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp
      ((Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr h3_3m)
        (orderOf_dvd_iff_pow_eq_one.mpr h3_flt)).trans hgcd9)
  have h2_9 : (2 : ZMod p) ^ 9 = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp
      ((Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr h2_3m)
        (orderOf_dvd_iff_pow_eq_one.mpr h2_flt)).trans hgcd9)
  have hd3 : p ∣ 19682 := by
    apply (ZMod.natCast_eq_zero_iff 19682 p).mp
    have : ((19682 : ℕ) : ZMod p) = (3 : ZMod p) ^ 9 - 1 := by norm_num
    rw [this, h3_9, sub_self]
  have hd2 : p ∣ 511 := by
    apply (ZMod.natCast_eq_zero_iff 511 p).mp
    have : ((511 : ℕ) : ZMod p) = (2 : ZMod p) ^ 9 - 1 := by norm_num
    rw [this, h2_9, sub_self]
  have hd1 : p ∣ Nat.gcd 19682 511 := Nat.dvd_gcd hd3 hd2
  have h1 : Nat.gcd 19682 511 = 1 := by decide
  rw [h1] at hd1
  have := Nat.le_of_dvd (by decide) hd1
  omega

end OMA.P_mse_1803721_R1_H2_R2_H1

open OMA.P_mse_1803721_R1_H2_R2_H1 in
theorem OMA.solution : OMA.R_mse_1803721_R1_H2_R2.H1 := by
  intro n hn ho h9 hpow hsmall hd
  -- Strip a single factor of 3 if present
  let k := if 3 ∣ n then n / 3 else n
  have hk_dvd : k ∣ n := by
    dsimp [k]
    split_ifs with h3
    · exact Nat.div_dvd_of_dvd h3
    · exact dvd_refl n
  have hk_not3 : ¬ 3 ∣ k := by
    dsimp [k]
    split_ifs with h3
    · intro h3k
      apply h9
      have hmul : 3 * 3 ∣ 3 * (n / 3) := Nat.mul_dvd_mul_left 3 h3k
      rwa [Nat.mul_div_cancel' h3] at hmul
    · exact h3
  have hk_odd : Odd k := odd_of_dvd_odd ho hk_dvd
  have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk_dvd (by omega)
  have hk_ne1 : k ≠ 1 := by
    intro hk1
    dsimp [k] at hk1
    split_ifs at hk1 with h3
    · have hn3 : n = 3 := by
        have := Nat.mul_div_cancel' h3
        omega
      rw [hn3] at hpow
      exact hpow ((by decide : Nat.Prime 3).isPrimePow)
    · omega
  let p := k.minFac
  have hp : p.Prime := Nat.minFac_prime hk_ne1
  have hpk : p ∣ k := Nat.minFac_dvd k
  have hpn : p ∣ n := hpk.trans hk_dvd
  have hp5 : 5 ≤ p := by
    have hp2 : 2 ≤ p := hp.two_le
    have hne2 : p ≠ 2 := by
      intro h
      rw [h] at hpk
      have := Nat.odd_iff.mp hk_odd
      omega
    have hne3 : p ≠ 3 := by
      intro h
      rw [h] at hpk
      exact hk_not3 hpk
    have hne4 : p ≠ 4 := by
      intro h
      rw [h] at hp
      exact (by decide : ¬ Nat.Prime 4) hp
    omega
  have hp128 : 128 ≤ p := by
    by_contra hlt
    exact hsmall p hp hp5 (by omega) hpn
  have hp_min : ∀ q : ℕ, q.Prime → 5 ≤ q → q ∣ n → p ≤ q := by
    intro q hq hq5 hqn
    have hqk : q ∣ k := by
      dsimp [k]
      split_ifs with h3
      · have hmul : q ∣ 3 * (n / 3) := by rwa [Nat.mul_div_cancel' h3]
        rcases hq.dvd_mul.mp hmul with hq3 | hqdiv
        · have := Nat.le_of_dvd (by decide) hq3
          omega
        · exact hqdiv
      · exact hqn
    exact Nat.minFac_le_of_dvd hq.two_le hqk
  -- Extract full p-power from n
  let e := n.factorization p
  have he_pos : 0 < e := hp.factorization_pos_of_dvd (by omega) hpn
  have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
  let m := n / p ^ e
  have hnm : n = m * p ^ e := (Nat.div_mul_cancel hpe_dvd).symm
  have hpm : ¬ p ∣ m := by
    intro hdiv
    have hpe1 : p ^ (e + 1) ∣ n := by
      rw [hnm, pow_succ]
      rcases hdiv with ⟨t, ht⟩
      rw [ht]
      exact ⟨t, by ring⟩
    exact Nat.pow_succ_factorization_not_dvd (by omega) hp hpe1
  have hmn : m ∣ n := ⟨p ^ e, hnm⟩
  have hm_odd : Odd m := odd_of_dvd_odd ho hmn
  have hm_not9 : ¬ 9 ∣ m := fun h => h9 (h.trans hmn)
  -- Prime-power collapse for p
  have hcol : p ∣ 3 ^ m + 2 ^ m + 1 ∧ p ^ 2 ∣ 3 ^ (p * m) + 2 ^ (p * m) + 1 := by
    have he1 : e = (e - 1) + 1 := by omega
    have hnm' : n = m * p ^ ((e - 1) + 1) := by rw [← he1]; exact hnm
    exact prime_pow_collapse hp hp5 hnm' hd
  have hm4 : 4 < m := by
    by_contra hle
    have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hmn (by omega)
    have hlt128 : 3 ^ m + 2 ^ m + 1 < 128 := by
      interval_cases m <;> decide
    have := Nat.le_of_dvd (by positivity) hcol.1
    omega
  -- gcd m (p - 1) ∣ 3
  have hgcd : Nat.gcd m (p - 1) ∣ 3 := by
    let g := Nat.gcd m (p - 1)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right m (by omega)
    have hgm : g ∣ m := Nat.gcd_dvd_left m (p - 1)
    have hgp1 : g ∣ p - 1 := Nat.gcd_dvd_right m (p - 1)
    have hg_not9 : ¬ 9 ∣ g := fun h => hm_not9 (h.trans hgm)
    let g' := if 3 ∣ g then g / 3 else g
    have hg'_dvd : g' ∣ g := by
      dsimp [g']
      split_ifs with h3
      · exact Nat.div_dvd_of_dvd h3
      · exact dvd_refl g
    have hg'_pos : 0 < g' := Nat.pos_of_dvd_of_pos hg'_dvd hg_pos
    have hg'_not3 : ¬ 3 ∣ g' := by
      dsimp [g']
      split_ifs with h3
      · intro h3g
        apply hg_not9
        have hmul : 3 * 3 ∣ 3 * (g / 3) := Nat.mul_dvd_mul_left 3 h3g
        rwa [Nat.mul_div_cancel' h3] at hmul
      · exact h3
    have hg'_eq1 : g' = 1 := by
      by_contra hne1
      let q := g'.minFac
      have hq : q.Prime := Nat.minFac_prime hne1
      have hqg' : q ∣ g' := Nat.minFac_dvd g'
      have hqg : q ∣ g := hqg'.trans hg'_dvd
      have hqm : q ∣ m := hqg.trans hgm
      have hqn : q ∣ n := hqm.trans hmn
      have hqp1 : q ∣ p - 1 := hqg.trans hgp1
      have hq_lt : q < p := by
        have := Nat.le_of_dvd (by omega) hqp1
        omega
      have hq_ne2 : q ≠ 2 := by
        intro h
        rw [h] at hqm
        have := Nat.odd_iff.mp hm_odd
        omega
      have hq_ne3 : q ≠ 3 := by
        intro h
        rw [h] at hqg'
        exact hg'_not3 hqg'
      have hq_ne4 : q ≠ 4 := by
        intro h
        rw [h] at hq
        exact (by decide : ¬ Nat.Prime 4) hq
      have hq5 : 5 ≤ q := by
        have := hq.two_le
        omega
      have hpq : p ≤ q := hp_min q hq hq5 hqn
      omega
    change g ∣ 3
    dsimp [g'] at hg'_eq1
    split_ifs at hg'_eq1 with h3
    · have : g = 3 := by
        have := Nat.mul_div_cancel' h3
        omega
      rw [this]
    · rw [hg'_eq1]
      exact one_dvd 3
  -- Teichmuller exclusion
  have h6 : ¬ (6 ^ m ≡ 1 [MOD p]) := teichmuller_excl hp hp128 hgcd hcol.1
  -- Strictly larger prime factor q > p dividing m
  have hq_ex : ∃ q : ℕ, q.Prime ∧ p < q ∧ q ∣ m := by
    let m' := if 3 ∣ m then m / 3 else m
    have hm'_dvd : m' ∣ m := by
      dsimp [m']
      split_ifs with h3
      · exact Nat.div_dvd_of_dvd h3
      · exact dvd_refl m
    have hm'_not3 : ¬ 3 ∣ m' := by
      dsimp [m']
      split_ifs with h3
      · intro h3m
        apply hm_not9
        have hmul : 3 * 3 ∣ 3 * (m / 3) := Nat.mul_dvd_mul_left 3 h3m
        rwa [Nat.mul_div_cancel' h3] at hmul
      · exact h3
    have hm'_ne1 : m' ≠ 1 := by
      intro h1
      dsimp [m'] at h1
      split_ifs at h1 with h3
      · have := Nat.mul_div_cancel' h3
        omega
      · omega
    let q := m'.minFac
    have hq : q.Prime := Nat.minFac_prime hm'_ne1
    have hqm' : q ∣ m' := Nat.minFac_dvd m'
    have hqm : q ∣ m := hqm'.trans hm'_dvd
    have hqn : q ∣ n := hqm.trans hmn
    have hq5 : 5 ≤ q := by
      have := hq.two_le
      have hne2 : q ≠ 2 := by
        intro h
        rw [h] at hqm
        have := Nat.odd_iff.mp hm_odd
        omega
      have hne3 : q ≠ 3 := by
        intro h
        rw [h] at hqm'
        exact hm'_not3 hqm'
      have hne4 : q ≠ 4 := by
        intro h
        rw [h] at hq
        exact (by decide : ¬ Nat.Prime 4) hq
      omega
    have hpq : p ≤ q := hp_min q hq hq5 hqn
    have hne : q ≠ p := by
      intro h
      rw [h] at hqm
      exact hpm hqm
    exact ⟨q, hq, by omega, hqm⟩
  exact ⟨p, m, hp, hp128, hpn, hp_min, hm_odd, hm_not9, hm4, hpm, hmn,
    hgcd, hcol.1, hcol.2, h6, hq_ex,
    fun r k' e' hr hr5 heq => prime_pow_collapse hr hr5 heq hd⟩
