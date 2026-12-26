import OMAReductions.R_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reduction mo-239499.R1.H2.R2.H2.R1.H2.R1 of step mo-239499.R1.H2.R2.H2.R1.H2
-- Credit: @bigdegenenergy

namespace OMA.R_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

private theorem ab_ge_six {m a b : ℕ} (hm : 163 < m)
    (hm9 : m % 3 = 1 ∨ m % 9 = 3)
    (ha1 : 1 ≤ a) (hab : a < b) (hpar : a % 2 ≠ b % 2)
    (hmod1 : m % 3 = 1 → a % 3 ≠ 2 ∧ b % 3 ≠ 2)
    (hmod9 : m % 9 = 3 → (a + b) % 3 = 1)
    (hsq_lb : ∀ s : ℕ, a * b = s ^ 2 → (16 * m - 15) * a < b) :
    6 ≤ a * b := by
  by_contra hlt
  have ha_le : a ≤ 2 := by nlinarith
  have hb_le : b ≤ 5 := by nlinarith
  interval_cases a <;> interval_cases b <;> try omega
  have h4 := hsq_lb 2 (by decide)
  omega

private theorem pow_two_mod_five (k : ℕ) :
    2 ^ k % 5 = 2 ^ (k % 4) % 5 := by
  have hdiv : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, show 2 ^ 4 % 5 = 1 by decide, one_pow,
    Nat.mod_eq_of_lt (by decide : 1 < 5), one_mul, Nat.mod_mod]

private theorem pow_two_mod_thirteen (k : ℕ) :
    2 ^ k % 13 = 2 ^ (k % 12) % 13 := by
  have hdiv : k = 12 * (k / 12) + k % 12 := (Nat.div_add_mod k 12).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, show 2 ^ 12 % 13 = 1 by decide, one_pow,
    Nat.mod_eq_of_lt (by decide : 1 < 13), one_mul, Nat.mod_mod]

private theorem pow_two_mod_twentyfive (k : ℕ) :
    2 ^ k % 25 = 2 ^ (k % 20) % 25 := by
  have hdiv : k = 20 * (k / 20) + k % 20 := (Nat.div_add_mod k 20).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, show 2 ^ 20 % 25 = 1 by decide, one_pow,
    Nat.mod_eq_of_lt (by decide : 1 < 25), one_mul, Nat.mod_mod]

private theorem not_dvd_five_of_valid {m : ℕ}
    (hmr3 : ∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) : ¬ 5 ∣ m := by
  intro h5
  rcases hmr3 5 (by decide) h5 with h | h <;> omega

private theorem not_dvd_twentyfive_pow {m : ℕ} (hm_odd : m % 2 = 1) (h5 : ¬ 5 ∣ m) :
    ¬ 25 ∣ 2 ^ (2 * m) + 1 := by
  intro h25
  have hmod : (2 ^ (2 * m) + 1) % 25 = 0 := Nat.mod_eq_zero_of_dvd h25
  rw [Nat.add_mod, pow_two_mod_twentyfive] at hmod
  have hm10 : m % 10 = 1 ∨ m % 10 = 3 ∨ m % 10 = 7 ∨ m % 10 = 9 := by
    have : m % 5 ≠ 0 := fun h => h5 (Nat.dvd_of_mod_eq_zero h)
    omega
  have h2m20 : (2 * m) % 20 = 2 ∨ (2 * m) % 20 = 6 ∨ (2 * m) % 20 = 14 ∨ (2 * m) % 20 = 18 := by
    omega
  rcases h2m20 with h | h | h | h <;> rw [h] at hmod <;> norm_num at hmod

private theorem aurifeuillean_prod_and_mod8 {m : ℕ} (hm_odd : m % 2 = 1) (hm5 : 5 ≤ m) :
    (2 ^ m - 2 ^ ((m + 1) / 2) + 1) * (2 ^ m + 2 ^ ((m + 1) / 2) + 1) = 2 ^ (2 * m) + 1 ∧
    (2 ^ m - 2 ^ ((m + 1) / 2) + 1) % 8 = 1 ∧
    (2 ^ m + 2 ^ ((m + 1) / 2) + 1) % 8 = 1 := by
  set t := (m + 1) / 2
  have htm : t < m := by omega
  have hle : 2 ^ t ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_lt htm)
  have hprod : (2 ^ m - 2 ^ t + 1) * (2 ^ m + 2 ^ t + 1) = 2 ^ (2 * m) + 1 := by
    zify [hle]
    have h2m : ((2 : ℤ) ^ (2 * m)) = ((2 : ℤ) ^ m) ^ 2 := by rw [← pow_mul]; ring_nf
    have h2t : ((2 : ℤ) ^ t) ^ 2 = 2 * (2 : ℤ) ^ m := by
      rw [← pow_mul, show t * 2 = m + 1 by omega, pow_succ]; ring
    nlinarith
  have h8t : 8 ∣ 2 ^ t := by
    rw [show 2 ^ t = 8 * 2 ^ (t - 3) by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, show 3 + (t - 3) = t by omega]]
    exact dvd_mul_right 8 _
  have h8m : 8 ∣ 2 ^ m := by
    rw [show 2 ^ m = 8 * 2 ^ (m - 3) by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, show 3 + (m - 3) = m by omega]]
    exact dvd_mul_right 8 _
  obtain ⟨ut, hut⟩ := h8t
  obtain ⟨um, hum⟩ := h8m
  refine ⟨hprod, by omega, by omega⟩

private theorem branch_mod_five {m : ℕ} (hm_odd : m % 2 = 1) (hm5 : 5 ≤ m) :
    (5 ∣ 2 ^ m - 2 ^ ((m + 1) / 2) + 1 ↔ m % 8 = 3 ∨ m % 8 = 5) ∧
    (5 ∣ 2 ^ m + 2 ^ ((m + 1) / 2) + 1 ↔ m % 8 = 1 ∨ m % 8 = 7) := by
  set t := (m + 1) / 2
  have hle : 2 ^ t ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hLm : (2 ^ m - 2 ^ t + 1) % 5 = (5 + 2 ^ m % 5 - 2 ^ t % 5 + 1) % 5 := by
    have h1 := Nat.div_add_mod (2 ^ m) 5
    have h2 := Nat.div_add_mod (2 ^ t) 5
    omega
  have hMm : (2 ^ m + 2 ^ t + 1) % 5 = (2 ^ m % 5 + 2 ^ t % 5 + 1) % 5 := by omega
  rw [pow_two_mod_five m, pow_two_mod_five t] at hLm hMm
  have hcases : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
  constructor
  · rcases hcases with h | h | h | h
    · have hm4 : m % 4 = 1 := by omega
      have ht4 : t % 4 = 1 := by omega
      rw [hm4, ht4] at hLm; norm_num at hLm
      constructor <;> intro hx <;> [exact absurd (Nat.mod_eq_zero_of_dvd hx) (by omega); omega]
    · have hm4 : m % 4 = 3 := by omega
      have ht4 : t % 4 = 2 := by omega
      rw [hm4, ht4] at hLm; norm_num at hLm
      exact ⟨fun _ => Or.inl h, fun _ => Nat.dvd_of_mod_eq_zero hLm⟩
    · have hm4 : m % 4 = 1 := by omega
      have ht4 : t % 4 = 3 := by omega
      rw [hm4, ht4] at hLm; norm_num at hLm
      exact ⟨fun _ => Or.inr h, fun _ => Nat.dvd_of_mod_eq_zero hLm⟩
    · have hm4 : m % 4 = 3 := by omega
      have ht4 : t % 4 = 0 := by omega
      rw [hm4, ht4] at hLm; norm_num at hLm
      constructor <;> intro hx <;> [exact absurd (Nat.mod_eq_zero_of_dvd hx) (by omega); omega]
  · rcases hcases with h | h | h | h
    · have hm4 : m % 4 = 1 := by omega
      have ht4 : t % 4 = 1 := by omega
      rw [hm4, ht4] at hMm; norm_num at hMm
      exact ⟨fun _ => Or.inl h, fun _ => Nat.dvd_of_mod_eq_zero hMm⟩
    · have hm4 : m % 4 = 3 := by omega
      have ht4 : t % 4 = 2 := by omega
      rw [hm4, ht4] at hMm; norm_num at hMm
      constructor <;> intro hx <;> [exact absurd (Nat.mod_eq_zero_of_dvd hx) (by omega); omega]
    · have hm4 : m % 4 = 1 := by omega
      have ht4 : t % 4 = 3 := by omega
      rw [hm4, ht4] at hMm; norm_num at hMm
      constructor <;> intro hx <;> [exact absurd (Nat.mod_eq_zero_of_dvd hx) (by omega); omega]
    · have hm4 : m % 4 = 3 := by omega
      have ht4 : t % 4 = 0 := by omega
      rw [hm4, ht4] at hMm; norm_num at hMm
      exact ⟨fun _ => Or.inr h, fun _ => Nat.dvd_of_mod_eq_zero hMm⟩

private theorem branch_mod_thirteen {m : ℕ} (hm_odd : m % 2 = 1) (hm5 : 5 ≤ m) :
    ((m % 24 = 9 ∨ m % 24 = 15) → 13 ∣ 2 ^ m - 2 ^ ((m + 1) / 2) + 1) ∧
    ((m % 24 = 3 ∨ m % 24 = 21) → 13 ∣ 2 ^ m + 2 ^ ((m + 1) / 2) + 1) := by
  set t := (m + 1) / 2
  have hle : 2 ^ t ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hLm : (2 ^ m - 2 ^ t + 1) % 13 = (13 + 2 ^ m % 13 - 2 ^ t % 13 + 1) % 13 := by
    have h1 := Nat.div_add_mod (2 ^ m) 13
    have h2 := Nat.div_add_mod (2 ^ t) 13
    omega
  have hMm : (2 ^ m + 2 ^ t + 1) % 13 = (2 ^ m % 13 + 2 ^ t % 13 + 1) % 13 := by omega
  rw [pow_two_mod_thirteen m, pow_two_mod_thirteen t] at hLm hMm
  constructor
  · intro h
    rcases h with h | h
    · have hm12 : m % 12 = 9 := by omega
      have ht12 : t % 12 = 5 := by omega
      rw [hm12, ht12] at hLm; norm_num at hLm
      exact Nat.dvd_of_mod_eq_zero hLm
    · have hm12 : m % 12 = 3 := by omega
      have ht12 : t % 12 = 8 := by omega
      rw [hm12, ht12] at hLm; norm_num at hLm
      exact Nat.dvd_of_mod_eq_zero hLm
  · intro h
    rcases h with h | h
    · have hm12 : m % 12 = 3 := by omega
      have ht12 : t % 12 = 2 := by omega
      rw [hm12, ht12] at hMm; norm_num at hMm
      exact Nat.dvd_of_mod_eq_zero hMm
    · have hm12 : m % 12 = 9 := by omega
      have ht12 : t % 12 = 11 := by omega
      rw [hm12, ht12] at hMm; norm_num at hMm
      exact Nat.dvd_of_mod_eq_zero hMm

private theorem prime_factor_of_pow_add_one {m r : ℕ} (hm_odd : m % 2 = 1)
    (hr : r.Prime) (hdvd : r ∣ 2 ^ (2 * m) + 1) :
    r % 4 = 1 ∧ orderOf (2 : ZMod r) % 8 = 4 ∧ orderOf (2 : ZMod r) / 4 ∣ m := by
  let _ : Fact r.Prime := ⟨hr⟩
  have hr2 : r ≠ 2 := by
    rintro rfl
    have h0 := Nat.mod_eq_zero_of_dvd hdvd
    have h2m : 2 ∣ 2 ^ (2 * m) := dvd_pow_self 2 (by omega)
    obtain ⟨k, hk⟩ := h2m
    omega
  have htwo : (2 : ZMod r) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hr.two_le
    omega
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at hz
  have hneg : (2 : ZMod r) ^ (2 * m) = -1 := by linear_combination hz
  have hr4 : r % 4 = 1 := by
    have hsq : IsSquare (-1 : ZMod r) := ⟨(2 : ZMod r) ^ m, by
      rw [← pow_two, ← pow_mul, show m * 2 = 2 * m by omega]; exact hneg.symm⟩
    have hne3 := (ZMod.exists_sq_eq_neg_one_iff (p := r)).mp hsq
    have hodd := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
    omega
  have h4m : orderOf (2 : ZMod r) ∣ 4 * m := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 4 * m = 2 * m * 2 by ring, pow_mul, hneg, neg_one_sq]
  have hnot2m : ¬ orderOf (2 : ZMod r) ∣ 2 * m := by
    intro hd
    have h1 := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [hneg] at h1
    exact htwo (by linear_combination -h1)
  set d := orderOf (2 : ZMod r)
  have hnot8 : ¬ 8 ∣ d := by
    intro h8
    have := Nat.mod_eq_zero_of_dvd (h8.trans h4m)
    omega
  have h4 : 4 ∣ d := by
    by_contra hnot4
    have hcase : d % 2 = 1 ∨ d % 4 = 2 := by omega
    rcases hcase with hodd | h2
    · have hcop : Nat.Coprime d 2 := by
        rw [Nat.coprime_comm]
        exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      have hdvd' : d ∣ 2 * (2 * m) := by rwa [show 2 * (2 * m) = 4 * m by ring]
      exact hnot2m (hcop.dvd_of_dvd_mul_left hdvd')
    · obtain ⟨u, hu⟩ : ∃ u, d = 2 * u := ⟨d / 2, by omega⟩
      have hu_odd : u % 2 = 1 := by omega
      have hu_dvd : u ∣ 2 * m := by
        rw [hu, show 4 * m = 2 * (2 * m) by ring] at h4m
        exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h4m
      have hcop : Nat.Coprime u 2 := by
        rw [Nat.coprime_comm]
        exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      have hum : u ∣ m := hcop.dvd_of_dvd_mul_left hu_dvd
      exact hnot2m (hu ▸ Nat.mul_dvd_mul_left 2 hum)
  have hdiv4 : d / 4 ∣ m := by
    have : 4 * (d / 4) ∣ 4 * m := by rwa [show 4 * (d / 4) = d by omega]
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) this
  exact ⟨hr4, by omega, hdiv4⟩

private theorem aligned_sign_gaussian_bound {m n c B : ℕ} {ε σ : ℤ}
    (hm_odd : m % 2 = 1) (hm5 : 5 ≤ m) (hn_pos : 1 ≤ n)
    (heps : (ε = -1 ∧ B = 2 ^ m - 2 ^ ((m + 1) / 2) + 1) ∨
            (ε = 1 ∧ B = 2 ^ m + 2 ^ ((m + 1) / 2) + 1))
    (hB : (4 + n ^ 2) * c = B)
    (hsigma : σ = 1 ∨ σ = -1)
    (hsign : ((4 + n ^ 2 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (m + 1) - σ * (n : ℤ)) :
    (∃ u v : ℤ,
      u ^ 2 + v ^ 2 = (c : ℤ) ∧
      Int.gcd u v = 1 ∧
      σ * (n : ℤ) * (u - v) - 2 * (u + v) = ε) ∧
    (n - 1) ^ 2 + 4 ≤ 8 * c ∧
    ((n - 1) ^ 2 + 4) * (4 + n ^ 2) ≤ 8 * B := by
  set t := (m + 1) / 2
  have h2t : 2 * t = m + 1 := by omega
  have ht1 : 1 ≤ t := by omega
  set A : ℤ := (2 : ℤ) ^ (t - 1)
  have h2A : 2 * A = (2 : ℤ) ^ t := by
    dsimp [A]
    rw [mul_comm, ← pow_succ, show t - 1 + 1 = t by omega]
  have h2A2 : 2 * A ^ 2 = (2 : ℤ) ^ m := by
    dsimp [A]
    rw [← pow_mul, mul_comm, ← pow_succ, show (t - 1) * 2 + 1 = m by omega]
  have h4A2 : 4 * A ^ 2 = (2 : ℤ) ^ (m + 1) := by
    rw [pow_succ (2 : ℤ) m, ← h2A2]; ring
  have heps2 : ε ^ 2 = 1 := by rcases heps with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hsig2 : σ ^ 2 = 1 := by rcases hsigma with rfl | rfl <;> norm_num
  have hBz : (B : ℤ) = 2 * A ^ 2 + 2 * ε * A + 1 := by
    rcases heps with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hle : 2 ^ t ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hcast : ((2 ^ m - 2 ^ t + 1 : ℕ) : ℤ) = (2 : ℤ) ^ m - (2 : ℤ) ^ t + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hle]; push_cast; ring
      rw [hcast, ← h2A2, ← h2A]; ring
    · push_cast
      rw [← h2A2, ← h2A]
      try ring
  set Nz : ℤ := 4 + (n : ℤ) ^ 2
  have hNz_eq : ((4 + n ^ 2 : ℕ) : ℤ) = Nz := by simp [Nz]
  have hNz_pos : (0 : ℤ) < Nz := by dsimp [Nz]; positivity
  have hNB : Nz * (c : ℤ) = (B : ℤ) := by
    rw [← hNz_eq]
    exact_mod_cast hB
  obtain ⟨k, hk⟩ := hsign
  rw [hNz_eq, ← h4A2] at hk
  set X : ℤ := σ * (n : ℤ) * (A + ε) + 2 * A
  set Y : ℤ := σ * (n : ℤ) * A - 2 * (A + ε)
  have hX_eq : X = Nz * (2 * A * (c : ℤ) - (A + ε) * k) := by
    dsimp [X]
    linear_combination -2 * A * hNB - 2 * A * hBz - (A + ε) * hk
  have hY_eq : Y = Nz * ((2 * A - 2 * ε) * (c : ℤ) - A * k) := by
    dsimp [Y]
    linear_combination -(2 * A - 2 * ε) * hNB - (2 * A - 2 * ε) * hBz - A * hk + 4 * A * heps2
  set u : ℤ := 2 * A * (c : ℤ) - (A + ε) * k
  set v : ℤ := (2 * A - 2 * ε) * (c : ℤ) - A * k
  have hXu : X = Nz * u := hX_eq
  have hYv : Y = Nz * v := hY_eq
  have huv_sq : u ^ 2 + v ^ 2 = (c : ℤ) := by
    have hsum : Nz ^ 2 * (u ^ 2 + v ^ 2) = Nz ^ 2 * (c : ℤ) := by
      have h1 : X ^ 2 + Y ^ 2 = Nz * (2 * A ^ 2 + 2 * ε * A + 1) := by
        dsimp [X, Y, Nz]
        linear_combination ((A + ε) ^ 2 + A ^ 2) * (n : ℤ) ^ 2 * hsig2 + (4 + (n : ℤ) ^ 2) * heps2
      linear_combination -(X + Nz * u) * hXu - (Y + Nz * v) * hYv + h1 - Nz * hBz - Nz * hNB
    have hne : Nz ^ 2 ≠ 0 := by positivity
    exact mul_left_cancel₀ hne hsum
  have hlin1 : σ * (n : ℤ) * u - 2 * v = A + ε := by
    have h1 : Nz * (σ * (n : ℤ) * u - 2 * v) = Nz * (A + ε) := by
      have hXY : σ * (n : ℤ) * X - 2 * Y = Nz * (A + ε) := by
        dsimp [X, Y, Nz]
        linear_combination (A + ε) * (n : ℤ) ^ 2 * hsig2
      linear_combination -(σ * (n : ℤ)) * hXu + 2 * hYv + hXY
    exact mul_left_cancel₀ (ne_of_gt hNz_pos) h1
  have hlin2 : σ * (n : ℤ) * v + 2 * u = A := by
    have h1 : Nz * (σ * (n : ℤ) * v + 2 * u) = Nz * A := by
      have hXY : σ * (n : ℤ) * Y + 2 * X = Nz * A := by
        dsimp [X, Y, Nz]
        linear_combination A * (n : ℤ) ^ 2 * hsig2
      linear_combination -(σ * (n : ℤ)) * hYv - 2 * hXu + hXY
    exact mul_left_cancel₀ (ne_of_gt hNz_pos) h1
  have hbez : σ * (n : ℤ) * (u - v) - 2 * (u + v) = ε := by
    linear_combination hlin1 - hlin2
  have hgcd : Int.gcd u v = 1 := by
    set g := Int.gcd u v
    have hgu : (g : ℤ) ∣ u := Int.gcd_dvd_left u v
    have hgv : (g : ℤ) ∣ v := Int.gcd_dvd_right u v
    have hgeps : (g : ℤ) ∣ ε := by
      rw [← hbez]
      exact dvd_sub (dvd_mul_of_dvd_right (dvd_sub hgu hgv) _)
        (dvd_mul_of_dvd_right (dvd_add hgu hgv) _)
    have hg1 : g ∣ 1 := by
      rcases heps with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · have h1 : (g : ℤ) ∣ 1 := by simpa using hgeps
        exact_mod_cast h1
      · exact_mod_cast hgeps
    exact Nat.dvd_one.mp hg1
  have hdiff_ne : u - v ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_sub] at hbez
    rcases heps with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hdiff_sq : (1 : ℤ) ≤ (u - v) ^ 2 := by
    have hpos : 0 < (u - v) ^ 2 := sq_pos_of_ne_zero hdiff_ne
    omega
  have hnsq_le : ((n : ℤ) - 1) ^ 2 + 4 ≤ 8 * (c : ℤ) := by
    have h1 : (n : ℤ) * |u - v| = |2 * (u + v) + ε| := by
      have hmul : |σ * (n : ℤ) * (u - v)| = |2 * (u + v) + ε| := by
        congr 1; linarith
      rw [abs_mul, abs_mul] at hmul
      have habs_sig : |σ| = 1 := by rcases hsigma with rfl | rfl <;> norm_num
      have habs_n : |(n : ℤ)| = (n : ℤ) := abs_of_nonneg (Int.natCast_nonneg n)
      rw [habs_sig, one_mul, habs_n] at hmul
      exact hmul
    have habs_diff : (1 : ℤ) ≤ |u - v| := by
      have hpos : 0 < |u - v| := abs_pos.mpr hdiff_ne
      omega
    have habs_eps : |ε| = 1 := by rcases heps with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
    have htri : |2 * (u + v) + ε| ≤ 2 * |u + v| + 1 := by
      calc |2 * (u + v) + ε| ≤ |2 * (u + v)| + |ε| := abs_add_le _ _
        _ = 2 * |u + v| + 1 := by rw [abs_mul, habs_eps]; norm_num
    have hle1 : (n : ℤ) - 1 ≤ 2 * |u + v| := by
      have hmul_le : (n : ℤ) * 1 ≤ (n : ℤ) * |u - v| :=
        mul_le_mul_of_nonneg_left habs_diff (Int.natCast_nonneg n)
      linarith
    have hsq1 : ((n : ℤ) - 1) ^ 2 ≤ (2 * |u + v|) ^ 2 := by
      have h0 : (0 : ℤ) ≤ (n : ℤ) - 1 := by omega
      rw [sq, sq]
      exact mul_self_le_mul_self h0 hle1
    have hsq2 : (2 * |u + v|) ^ 2 = 4 * (u + v) ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    have hpar : (u + v) ^ 2 + (u - v) ^ 2 = 2 * (c : ℤ) := by
      linear_combination 2 * huv_sq
    linarith [hsq1, hsq2, hpar, hdiff_sq]
  have hbound_c : (n - 1) ^ 2 + 4 ≤ 8 * c := by
    have hz : (((n - 1) ^ 2 + 4 : ℕ) : ℤ) ≤ ((8 * c : ℕ) : ℤ) := by
      push_cast [hn_pos]
      exact hnsq_le
    exact_mod_cast hz
  have hbound_B : ((n - 1) ^ 2 + 4) * (4 + n ^ 2) ≤ 8 * B := by
    calc ((n - 1) ^ 2 + 4) * (4 + n ^ 2)
        ≤ (8 * c) * (4 + n ^ 2) := Nat.mul_le_mul_right (4 + n ^ 2) hbound_c
      _ = 8 * ((4 + n ^ 2) * c) := by ring
      _ = 8 * B := by rw [hB]
  exact ⟨⟨u, v, huv_sq, hgcd, hbez⟩, hbound_c, hbound_B⟩

/-- Same-branch semiprimes `p * q = 4 + n ^ 2` with `163 < m ≤ 247`. -/
def H1 : Prop := ∀ m p q n : ℕ, n % 2 = 1 →
  m % 2 = 1 → ¬ 9 ∣ m → (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) →
  163 < m → m ≤ 247 →
  p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
  4 * m ∣ p - 1 → 4 * m ∣ q - 1 →
  (p * q ∣ 2 ^ m - 2 ^ ((m + 1) / 2) + 1 ∨ p * q ∣ 2 ^ m + 2 ^ ((m + 1) / 2) + 1) →
  p * q ≠ 4 + n ^ 2

/-- Tail (`247 < m`) same-branch semiprimes with aligned sign (`p * q ∣ 2 ^ (m + 1) ± n`),
carrying the Gaussian quotient `(u, v)` and halved-exponent bound
`((n - 1) ^ 2 + 4) * (4 + n ^ 2) ≤ 8 * B`. -/
def H2 : Prop := ∀ m p q n a b c B : ℕ, ∀ ε σ : ℤ,
  n % 2 = 1 →
  m % 2 = 1 → ¬ 9 ∣ m → (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) →
  (m % 3 = 1 ∨ m % 9 = 3) → 247 < m →
  p.Prime → q.Prime → p % 4 = 1 → q % 4 = 1 →
  orderOf (2 : ZMod p) % 8 = 4 → orderOf (2 : ZMod q) % 8 = 4 →
  p < q → p % 8 ≠ q % 8 →
  1 ≤ a → a < b → a % 2 ≠ b % 2 → 6 ≤ a * b →
  p = 4 * m * a + 1 → q = 4 * m * b + 1 →
  (m % 3 = 1 → a % 3 ≠ 2 ∧ b % 3 ≠ 2) →
  (m % 9 = 3 → 3 ∣ n ∧ (a + b) % 3 = 1) →
  16 * m ^ 2 * a * b + 4 * m * (a + b) = n ^ 2 + 3 →
  (8 * a * b * m + a + b) ^ 2 = a * b * (2 * n) ^ 2 + (a + b) ^ 2 + 12 * a * b →
  (∀ s : ℕ, a * b = s ^ 2 → (16 * m - 15) * a < b) →
  ((ε = -1 ∧ B = 2 ^ m - 2 ^ ((m + 1) / 2) + 1) ∨
   (ε = 1 ∧ B = 2 ^ m + 2 ^ ((m + 1) / 2) + 1)) →
  p * q * c = B →
  c % 8 = 5 → ¬ 25 ∣ c →
  (((ε = -1 ∧ (m % 8 = 3 ∨ m % 8 = 5)) ∨ (ε = 1 ∧ (m % 8 = 1 ∨ m % 8 = 7))) →
    5 ∣ c ∧ c % 40 = 5) →
  (((ε = -1 ∧ (m % 8 = 1 ∨ m % 8 = 7)) ∨ (ε = 1 ∧ (m % 8 = 3 ∨ m % 8 = 5))) →
    ¬ 5 ∣ c) →
  (m % 9 = 3 →
    ((ε = -1 ∧ (m % 24 = 9 ∨ m % 24 = 15)) ∨ (ε = 1 ∧ (m % 24 = 3 ∨ m % 24 = 21))) →
    13 ∣ c) →
  (∀ r : ℕ, r.Prime → r ∣ c →
    r % 4 = 1 ∧ orderOf (2 : ZMod r) % 8 = 4 ∧ orderOf (2 : ZMod r) / 4 ∣ m) →
  (σ = 1 ∨ σ = -1) →
  ((p * q : ℤ) ∣ (2 : ℤ) ^ (m + 1) - σ * (n : ℤ)) →
  (∃ u v : ℤ,
    u ^ 2 + v ^ 2 = (c : ℤ) ∧
    Int.gcd u v = 1 ∧
    σ * (n : ℤ) * (u - v) - 2 * (u + v) = ε) →
  (n - 1) ^ 2 + 4 ≤ 8 * c →
  ((n - 1) ^ 2 + 4) * (4 + n ^ 2) ≤ 8 * B →
  p * q ≠ 4 + n ^ 2

/-- Tail (`247 < m`) same-branch semiprimes with opposite signs on `2 ^ (m + 1) ± n`,
carrying `6 ≤ a * b` and exact branch-cofactor divisibility and order invariants. -/
def H3 : Prop := ∀ m p q n a b c B : ℕ, ∀ ε : ℤ,
  n % 2 = 1 →
  m % 2 = 1 → ¬ 9 ∣ m → (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) →
  (m % 3 = 1 ∨ m % 9 = 3) → 247 < m →
  p.Prime → q.Prime → p % 4 = 1 → q % 4 = 1 →
  orderOf (2 : ZMod p) % 8 = 4 → orderOf (2 : ZMod q) % 8 = 4 →
  p < q → p % 8 ≠ q % 8 →
  1 ≤ a → a < b → a % 2 ≠ b % 2 → 6 ≤ a * b →
  p = 4 * m * a + 1 → q = 4 * m * b + 1 →
  (m % 3 = 1 → a % 3 ≠ 2 ∧ b % 3 ≠ 2) →
  (m % 9 = 3 → 3 ∣ n ∧ (a + b) % 3 = 1) →
  16 * m ^ 2 * a * b + 4 * m * (a + b) = n ^ 2 + 3 →
  (8 * a * b * m + a + b) ^ 2 = a * b * (2 * n) ^ 2 + (a + b) ^ 2 + 12 * a * b →
  (∀ s : ℕ, a * b = s ^ 2 → (16 * m - 15) * a < b) →
  ((ε = -1 ∧ B = 2 ^ m - 2 ^ ((m + 1) / 2) + 1) ∨
   (ε = 1 ∧ B = 2 ^ m + 2 ^ ((m + 1) / 2) + 1)) →
  p * q * c = B →
  c % 8 = 5 → ¬ 25 ∣ c →
  (((ε = -1 ∧ (m % 8 = 3 ∨ m % 8 = 5)) ∨ (ε = 1 ∧ (m % 8 = 1 ∨ m % 8 = 7))) →
    5 ∣ c ∧ c % 40 = 5) →
  (((ε = -1 ∧ (m % 8 = 1 ∨ m % 8 = 7)) ∨ (ε = 1 ∧ (m % 8 = 3 ∨ m % 8 = 5))) →
    ¬ 5 ∣ c) →
  (m % 9 = 3 →
    ((ε = -1 ∧ (m % 24 = 9 ∨ m % 24 = 15)) ∨ (ε = 1 ∧ (m % 24 = 3 ∨ m % 24 = 21))) →
    13 ∣ c) →
  (∀ r : ℕ, r.Prime → r ∣ c →
    r % 4 = 1 ∧ orderOf (2 : ZMod r) % 8 = 4 ∧ orderOf (2 : ZMod r) / 4 ∣ m) →
  ((p ∣ 2 ^ (m + 1) - n ∧ q ∣ 2 ^ (m + 1) + n) ∨
   (p ∣ 2 ^ (m + 1) + n ∧ q ∣ 2 ^ (m + 1) - n)) →
  p * q ≠ 4 + n ^ 2

theorem main : H1 → H2 → H3 → OMA.R_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro hfinite haligned hopp m p q n a b hn hm_odd hm9 hmr3 hm_mod9 hm163
    hp hq hp4 hq4 hdp8 hdq8 hpltq hmod8 ha1 hab hpar hpeq hqeq hmod3_1 hmod3_9
    hdioph hpell hsq_lb hbranch hcof5 hsp hsq hmul
  rcases le_or_gt m 247 with hmle | hmgt
  · exact hfinite m p q n hn hm_odd hm9 hmr3 hm163 hmle hp hq hpltq hmod8
      ⟨a, by omega⟩ ⟨b, by omega⟩ hbranch hmul
  · have hab6 : 6 ≤ a * b := ab_ge_six hm163 hm_mod9 ha1 hab hpar hmod3_1
      (fun h => (hmod3_9 h).2) hsq_lb
    have hm5 : 5 ≤ m := by omega
    obtain ⟨hprod_aur, hL8, hM8⟩ := aurifeuillean_prod_and_mod8 hm_odd hm5
    have hnot5m : ¬ 5 ∣ m := not_dvd_five_of_valid hmr3
    have hnot25_pow : ¬ 25 ∣ 2 ^ (2 * m) + 1 := not_dvd_twentyfive_pow hm_odd hnot5m
    obtain ⟨h5L, h5M⟩ := branch_mod_five hm_odd hm5
    obtain ⟨h13L, h13M⟩ := branch_mod_thirteen hm_odd hm5
    have hN8 : (4 + n ^ 2) % 8 = 5 := by
      have h : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
      rw [Nat.add_mod, Nat.pow_mod]
      rcases h with h | h | h | h <;> norm_num [h]
    have hp_gt13 : 13 < p := by
      have : 4 * m ≤ 4 * m * a := Nat.le_mul_of_pos_right _ ha1
      omega
    have hq_gt13 : 13 < q := by omega
    have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (ne_of_lt hpltq)
    have hcop5_pq : Nat.Coprime 5 (p * q) := by
      have hp5 : ¬ 5 ∣ p := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp h
        omega
      have hq5 : ¬ 5 ∣ q := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp h
        omega
      exact ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hp5).mul_right
        ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hq5)
    have hcop13_pq : Nat.Coprime 13 (p * q) := by
      have hp13 : ¬ 13 ∣ p := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 13) hp).mp h
        omega
      have hq13 : ¬ 13 ∣ q := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 13) hq).mp h
        omega
      exact ((by decide : Nat.Prime 13).coprime_iff_not_dvd.mpr hp13).mul_right
        ((by decide : Nat.Prime 13).coprime_iff_not_dvd.mpr hq13)
    have hn_le_pow : n ≤ 2 ^ (m + 1) := by
      have htm : 2 ^ ((m + 1) / 2) ≤ 2 ^ m :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hsq_le : n ^ 2 ≤ (2 ^ m) ^ 2 := by
        have h1 : 2 ^ m ≤ (2 ^ m) ^ 2 := Nat.le_self_pow (by decide) _
        omega
      have hn_le_m : n ≤ 2 ^ m := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq_le
      have hm_le : 2 ^ m ≤ 2 ^ (m + 1) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    have handle_branch : ∀ (B : ℕ) (ε : ℤ),
        ((ε = -1 ∧ B = 2 ^ m - 2 ^ ((m + 1) / 2) + 1) ∨
         (ε = 1 ∧ B = 2 ^ m + 2 ^ ((m + 1) / 2) + 1)) →
        p * q ∣ B → False := by
      intro B ε hBeps hpqB
      obtain ⟨c, hc⟩ := hpqB
      have hB_eq : p * q * c = B := hc.symm
      have hB_dvd : B ∣ 2 ^ (2 * m) + 1 := by
        rcases hBeps with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hprod_aur ▸ dvd_mul_right _ _
        · exact hprod_aur ▸ dvd_mul_left _ _
      have hB8 : B % 8 = 1 := by
        rcases hBeps with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hL8
        · exact hM8
      have hc8 : c % 8 = 5 := by
        have h1 := congrArg (fun x => x % 8) hB_eq
        rw [hB8, Nat.mul_mod, hmul, hN8] at h1
        omega
      have hnot25c : ¬ 25 ∣ c := fun h25 =>
        hnot25_pow (h25.trans ((hB_eq ▸ dvd_mul_left c (p * q)).trans hB_dvd))
      have h5_yes : ((ε = -1 ∧ (m % 8 = 3 ∨ m % 8 = 5)) ∨
          (ε = 1 ∧ (m % 8 = 1 ∨ m % 8 = 7))) → 5 ∣ c ∧ c % 40 = 5 := by
        intro hcond
        have h5B : 5 ∣ B := by
          rcases hBeps with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases hcond with ⟨_, h⟩ | ⟨h, _⟩
            · exact h5L.mpr h
            · norm_num at h
          · rcases hcond with ⟨h, _⟩ | ⟨_, h⟩
            · norm_num at h
            · exact h5M.mpr h
        have h5c : 5 ∣ c := hcop5_pq.dvd_of_dvd_mul_left (hB_eq.symm ▸ h5B)
        refine ⟨h5c, ?_⟩
        have := Nat.mod_eq_zero_of_dvd h5c
        omega
      have h5_no : ((ε = -1 ∧ (m % 8 = 1 ∨ m % 8 = 7)) ∨
          (ε = 1 ∧ (m % 8 = 3 ∨ m % 8 = 5))) → ¬ 5 ∣ c := by
        intro hcond h5c
        have h5B : 5 ∣ B := h5c.trans (hB_eq ▸ dvd_mul_left c (p * q))
        rcases hBeps with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hcond with ⟨_, h⟩ | ⟨h, _⟩
          · have := h5L.mp h5B; omega
          · norm_num at h
        · rcases hcond with ⟨h, _⟩ | ⟨_, h⟩
          · norm_num at h
          · have := h5M.mp h5B; omega
      have h13_yes : m % 9 = 3 →
          ((ε = -1 ∧ (m % 24 = 9 ∨ m % 24 = 15)) ∨ (ε = 1 ∧ (m % 24 = 3 ∨ m % 24 = 21))) →
          13 ∣ c := by
        intro _ hcond
        have h13B : 13 ∣ B := by
          rcases hBeps with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases hcond with ⟨_, h⟩ | ⟨h, _⟩
            · exact h13L h
            · norm_num at h
          · rcases hcond with ⟨h, _⟩ | ⟨_, h⟩
            · norm_num at h
            · exact h13M h
        exact hcop13_pq.dvd_of_dvd_mul_left (hB_eq.symm ▸ h13B)
      have hc_pr : ∀ r : ℕ, r.Prime → r ∣ c →
          r % 4 = 1 ∧ orderOf (2 : ZMod r) % 8 = 4 ∧ orderOf (2 : ZMod r) / 4 ∣ m := by
        intro r hr hrc
        exact prime_factor_of_pow_add_one hm_odd hr
          ((hrc.trans (hB_eq ▸ dvd_mul_left c (p * q))).trans hB_dvd)
      rcases hsp with hpm | hpp
      · rcases hsq with hqm | hqp
        · have hpqm : p * q ∣ 2 ^ (m + 1) - n := hcop_pq.mul_dvd_of_dvd_of_dvd hpm hqm
          have hsignz : ((p * q : ℕ) : ℤ) ∣ (2 : ℤ) ^ (m + 1) - 1 * (n : ℤ) := by
            have hz : ((p * q : ℕ) : ℤ) ∣ ((2 ^ (m + 1) - n : ℕ) : ℤ) :=
              Int.natCast_dvd_natCast.mpr hpqm
            rw [Nat.cast_sub hn_le_pow] at hz
            simpa using hz
          have hsignz' : ((4 + n ^ 2 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (m + 1) - 1 * (n : ℤ) := by
            rwa [hmul] at hsignz
          obtain ⟨hgauss, hbc, hbB⟩ := aligned_sign_gaussian_bound hm_odd hm5 (by omega)
            hBeps (hmul ▸ hB_eq) (Or.inl rfl) hsignz'
          exact haligned m p q n a b c B ε 1 hn hm_odd hm9 hmr3 hm_mod9 hmgt hp hq hp4 hq4
            hdp8 hdq8 hpltq hmod8 ha1 hab hpar hab6 hpeq hqeq hmod3_1 hmod3_9 hdioph hpell
            hsq_lb hBeps hB_eq hc8 hnot25c h5_yes h5_no h13_yes hc_pr (Or.inl rfl)
            (by simpa using hsignz) hgauss hbc hbB hmul
        · exact hopp m p q n a b c B ε hn hm_odd hm9 hmr3 hm_mod9 hmgt hp hq hp4 hq4
            hdp8 hdq8 hpltq hmod8 ha1 hab hpar hab6 hpeq hqeq hmod3_1 hmod3_9 hdioph hpell
            hsq_lb hBeps hB_eq hc8 hnot25c h5_yes h5_no h13_yes hc_pr (Or.inl ⟨hpm, hqp⟩) hmul
      · rcases hsq with hqm | hqp
        · exact hopp m p q n a b c B ε hn hm_odd hm9 hmr3 hm_mod9 hmgt hp hq hp4 hq4
            hdp8 hdq8 hpltq hmod8 ha1 hab hpar hab6 hpeq hqeq hmod3_1 hmod3_9 hdioph hpell
            hsq_lb hBeps hB_eq hc8 hnot25c h5_yes h5_no h13_yes hc_pr (Or.inr ⟨hpp, hqm⟩) hmul
        · have hpqp : p * q ∣ 2 ^ (m + 1) + n := hcop_pq.mul_dvd_of_dvd_of_dvd hpp hqp
          have hsignz : ((p * q : ℕ) : ℤ) ∣ (2 : ℤ) ^ (m + 1) - (-1) * (n : ℤ) := by
            have hz : ((p * q : ℕ) : ℤ) ∣ ((2 ^ (m + 1) + n : ℕ) : ℤ) :=
              Int.natCast_dvd_natCast.mpr hpqp
            push_cast at hz
            simpa [sub_neg_eq_add] using hz
          have hsignz' : ((4 + n ^ 2 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (m + 1) - (-1) * (n : ℤ) := by
            rwa [hmul] at hsignz
          obtain ⟨hgauss, hbc, hbB⟩ := aligned_sign_gaussian_bound hm_odd hm5 (by omega)
            hBeps (hmul ▸ hB_eq) (Or.inr rfl) hsignz'
          exact haligned m p q n a b c B ε (-1) hn hm_odd hm9 hmr3 hm_mod9 hmgt hp hq hp4 hq4
            hdp8 hdq8 hpltq hmod8 ha1 hab hpar hab6 hpeq hqeq hmod3_1 hmod3_9 hdioph hpell
            hsq_lb hBeps hB_eq hc8 hnot25c h5_yes h5_no h13_yes hc_pr (Or.inr rfl)
            (by simpa using hsignz) hgauss hbc hbB hmul
    rcases hbranch with hpqL | hpqM
    · exact handle_branch (2 ^ m - 2 ^ ((m + 1) / 2) + 1) (-1) (Or.inl ⟨rfl, rfl⟩) hpqL
    · exact handle_branch (2 ^ m + 2 ^ ((m + 1) / 2) + 1) 1 (Or.inr ⟨rfl, rfl⟩) hpqM

end OMA.R_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
