import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem candidate_large {m p q n a : ℕ} (hmgt : 495 < m)
    (ha : 1 ≤ a) (hpeq : p = 4 * m * a + 1) (hq : q.Prime)
    (heq : p * q = 4 + n ^ 2) : 9 ≤ n := by
  have hpb : 4 * m + 1 ≤ p := by
    rw [hpeq]
    have h := Nat.mul_le_mul_left (4*m) ha
    simpa using Nat.succ_le_succ h
  have hNge : p ≤ p * q := by
    simpa using Nat.mul_le_mul_left p (show 1 ≤ q from hq.pos)
  by_contra! hn8
  have hpow := Nat.pow_le_pow_left (show n ≤ 8 by omega) 2
  omega

private theorem half_exponent {m : ℕ} (hm : m % 2 = 1)
    (hclass : m % 3 = 1 ∨ m % 9 = 3) :
    ((m + 1) / 2) % 3 = 1 ∨ ((m + 1) / 2) % 9 = 2 := by
  omega

private theorem test_residue {m p q n a t : ℕ} {e σ d : ℤ}
    (hmgt : 495 < m) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (ha : 1 ≤ a) (hpeq : p = 4 * m * a + 1) (heq : p * q = 4 + n ^ 2)
    (hz2 : (e * σ) ^ 2 = 1)
    (hquot : (4 + (n : ℤ)^2) * d = 2 * (2 : ℤ)^t + e * σ * (n : ℤ) + 2 * e) :
    ∀ r j : ℕ, r.Prime → r ≤ 433 → (2 : ZMod r) ^ j = 1 →
      ∃ x : Fin r,
        (4 : ZMod r) + (x.val : ZMod r) ^ 2 ≠ 0 ∧
        (4 + (x.val : ZMod r) ^ 2) * (d : ZMod r) =
          2 * 2 ^ (t % j) + (x.val : ZMod r) + 2 * (e : ZMod r) := by
  intro r j hr hrle hj
  let _ : NeZero r := ⟨hr.ne_zero⟩
  let x : ZMod r := ((e * σ * (n : ℤ) : ℤ) : ZMod r)
  have hx2 : x ^ 2 = (n : ZMod r) ^ 2 := by
    have hzz := congrArg (fun v : ℤ => (v : ZMod r)) hz2
    push_cast at hzz
    dsimp [x]
    push_cast
    rw [mul_pow, hzz, one_mul]
  have hpbig : r < p := by
    have h := Nat.mul_le_mul_left (4 * m) ha
    rw [hpeq]
    omega
  have hne : (4 : ZMod r) + x ^ 2 ≠ 0 := by
    rw [hx2]
    intro h0
    have hn0 : ((4 + n ^ 2 : ℕ) : ZMod r) = 0 := by push_cast; exact h0
    have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hn0
    rw [← heq] at hdiv
    rcases hr.dvd_mul.mp hdiv with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hr hp).mp h
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hr hq).mp h
      omega
  have hpow : (2 : ZMod r) ^ t = 2 ^ (t % j) := by
    conv_lhs => rw [← Nat.div_add_mod t j, pow_add, pow_mul, hj, one_pow, one_mul]
  have hcast := congrArg (fun v : ℤ => (v : ZMod r)) hquot
  push_cast at hcast
  have hxc : (e : ZMod r) * (σ : ZMod r) * (n : ZMod r) = x := by
    simp [x]
  rw [hpow, ← hx2, hxc] at hcast
  refine ⟨⟨x.val, ZMod.val_lt x⟩, ?_⟩
  simpa only [ZMod.natCast_zmod_val] using And.intro hne hcast

private theorem four_mul_le_of_odd_square {r : ℕ} {x : ℤ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hx : x % 2 = 1)
    (hdiv : (r : ℤ) ∣ x ^ 2 + 3) : 4 * (r : ℤ) ≤ x ^ 2 + 3 := by
  have hrz : (r : ℤ) % 2 = 1 := by
    exact_mod_cast (Nat.odd_iff.mp (hr.odd_of_ne_two hr2))
  obtain ⟨k, hk⟩ := hdiv
  have h4 : (x ^ 2 + 3) % 4 = 0 := by
    have hh : x % 4 = 1 ∨ x % 4 = 3 := by omega
    rw [Int.add_emod, pow_two, Int.mul_emod x x 4]
    rcases hh with h | h <;> norm_num [h]
  have hk4 : k % 4 = 0 := by
    have hh : (r : ℤ) % 4 = 1 ∨ (r : ℤ) % 4 = 3 := by omega
    rw [hk, Int.mul_emod _ k 4] at h4
    rcases hh with h | h <;> rw [h] at h4 <;> omega
  have hmul : 4 * (r : ℤ) ∣ x ^ 2 + 3 := by
    refine ⟨k / 4, ?_⟩
    have ht : k = 4 * (k / 4) := by omega
    calc
      x ^ 2 + 3 = (r : ℤ) * k := hk
      _ = (4 * (r : ℤ)) * (k / 4) := by nth_rw 1 [ht]; ring
  exact Int.le_of_dvd (by positivity) hmul

private theorem strengthen_divisor_bound {m r : ℕ} {d e : ℤ}
    (hm : m % 2 = 1) (hr : r.Prime) (hrm : r ∣ m)
    (hd : 0 < d) (hd2 : d % 2 = 1) (he : e = -1 ∨ e = 1)
    (hdiv : let A := 2 * (2 : ℤ) ^ ((m / r + 1) / 2)
      ((r : ℤ) ∣ (d - 2 * e - A) ^ 2 + 3) ∨ ((r : ℤ) ∣ (d - 2 * e + A) ^ 2 + 3)) :
    let A := 2 * (2 : ℤ) ^ ((m / r + 1) / 2)
    4 * (r : ℤ) ≤ (d + (A + 2)) ^ 2 + 3 := by
  let A : ℤ := 2 * (2 : ℤ) ^ ((m / r + 1) / 2)
  change ((r : ℤ) ∣ (d - 2 * e - A) ^ 2 + 3) ∨
    ((r : ℤ) ∣ (d - 2 * e + A) ^ 2 + 3) at hdiv
  change 4 * (r : ℤ) ≤ (d + (A + 2)) ^ 2 + 3
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hA2 : A % 2 = 0 := by dsimp [A]; omega
  have hr2 : r ≠ 2 := by
    intro h
    rw [h] at hrm
    have hm0 := Nat.mod_eq_zero_of_dvd hrm
    omega
  obtain ⟨x, hx, hxd⟩ : ∃ x : ℤ, (x = d - 2 * e - A ∨ x = d - 2 * e + A) ∧
      (r : ℤ) ∣ x ^ 2 + 3 := by
    rcases hdiv with h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  have hx2 : x % 2 = 1 := by rcases hx with h | h <;> omega
  have hlo : -(d + (A + 2)) ≤ x := by
    rcases hx with h | h <;> rcases he with h' | h' <;> omega
  have hhi : x ≤ d + (A + 2) := by
    rcases hx with h | h <;> rcases he with h' | h' <;> omega
  have hprod := mul_nonneg (show 0 ≤ d + (A + 2) - x by omega)
    (show 0 ≤ d + (A + 2) + x by omega)
  nlinarith [four_mul_le_of_odd_square hr hr2 hx2 hxd]

private theorem prime_exponent_bound {m : ℕ} {d : ℤ}
    (hmgt : 495 < m) (hmp : m.Prime) (hd : 0 < d)
    (h : 4 * (m : ℤ) ≤ (d + (2 * (2 : ℤ) ^ ((m / m + 1) / 2) + 2)) ^ 2 + 3) :
    39 ≤ d := by
  rw [Nat.div_self hmp.pos] at h
  norm_num at h
  by_contra! h16
  have hmul := mul_nonneg (show 0 ≤ 44 - (d + 6) by omega) (show 0 ≤ 44 + (d + 6) by omega)
  have hmz : (495 : ℤ) < m := by exact_mod_cast hmgt
  nlinarith

private theorem apply_square_gap (hgap :∀ n s k e z : ℤ,
  9 ≤ n → 0 < s → 0 ≤ k → k ≠ s * n →
  (e = -1 ∨ e = 1) → (z = -1 ∨ z = 1) →
  (4 + n ^ 2) * s ^ 2 = k ^ 2 + z * n + 2 * e →
  n ≤ 2 * s + 1) {m n : ℕ} {e σ d : ℤ}
    (hm4 : m % 4 = 1) (hn : n % 2 = 1) (hn9 : 9 ≤ n)
    (he : e = -1 ∨ e = 1) (hz : e * σ = -1 ∨ e * σ = 1) (hd2 : d % 2 = 1)
    (hquot : (4 + (n : ℤ) ^ 2) * d =
      2 * (2 : ℤ) ^ ((m + 1) / 2) + e * σ * (n : ℤ) + 2 * e)
    (s : ℤ) (hs : 0 < s) (hds : d = s ^ 2) : (n : ℤ) ≤ 2 * s + 1 := by
  let t := (m + 1) / 2
  let u := (t + 1) / 2
  let y : ℤ := 2 ^ u
  have hu : u * 2 = t + 1 := by dsimp [u, t]; omega
  have hy2 : y ^ 2 = 2 * (2 : ℤ) ^ t := by
    dsimp [y]
    rw [← pow_mul, hu, pow_succ, mul_comm]
  have hyp : 0 ≤ y := by dsimp [y]; positivity
  have hyeven : y % 2 = 0 := by
    apply Int.emod_eq_zero_of_dvd
    exact dvd_pow_self _ (by omega : u ≠ 0)
  have hsodd : s % 2 = 1 := by
    rw [hds, pow_two, Int.mul_emod s s 2] at hd2
    have hsmod : s % 2 = 0 ∨ s % 2 = 1 := by omega
    rcases hsmod with hh | hh
    · simp [hh] at hd2
    · exact hh
  have hnodd : (n : ℤ) % 2 = 1 := by exact_mod_cast hn
  have hsnodd : (s * (n : ℤ)) % 2 = 1 := by
    rw [Int.mul_emod, hsodd, hnodd]
    decide
  have hyne : y ≠ s * (n : ℤ) := by
    intro hh
    rw [hh, hsnodd] at hyeven
    omega
  rw [hds, ← hy2] at hquot
  have hn9z : (9 : ℤ) ≤ n := by exact_mod_cast hn9
  exact hgap n s y e (e * σ) hn9z hs hyp hyne he hz hquot


def H1 : Prop := ∀ (t : ℕ) (d e : ℤ), (t % 3 = 1 ∨ t % 9 = 2) →
  (∀ r j : ℕ, r.Prime → r ≤ 433 → (2 : ZMod r) ^ j = 1 → (∃ x : Fin r,
    (4 : ZMod r) + (x.val : ZMod r) ^ 2 ≠ 0 ∧
    (4 + (x.val : ZMod r) ^ 2) * (d : ZMod r) =
      2 * 2 ^ (t % j) + (x.val : ZMod r) + 2 * (e : ZMod r))) →
  (d, e) ∉ ([(3, -1), (3, 1), (5, -1), (7, -1), (9, 1), (11, -1), (11, 1), (13, -1), (13, 1), (17, -1), (17, 1), (19, -1), (19, 1), (21, -1), (21, 1), (23, -1), (23, 1), (25, -1), (27, -1), (27, 1), (29, -1), (29, 1), (31, -1), (31, 1)] : List (ℤ × ℤ))

def H2 : Prop := ∀ n s k e z : ℤ,
  9 ≤ n → 0 < s → 0 ≤ k → k ≠ s * n →
  (e = -1 ∨ e = 1) → (z = -1 ∨ z = 1) →
  (4 + n ^ 2) * s ^ 2 = k ^ 2 + z * n + 2 * e →
  n ≤ 2 * s + 1

def H3 : Prop := ∀ n c t : ℕ, ∀ d e z : ℤ,
  9 ≤ n → n % 2 = 1 → 0 < d → d % 2 = 1 →
  (z = -1 ∨ z = 1) →
  (4 + (n : ℤ) ^ 2) * d = 2 * (2 : ℤ) ^ t + z * (n : ℤ) + 2 * e →
  8 * (c : ℤ) = (4 + (n : ℤ) ^ 2) * d ^ 2 - 2 * z * (n : ℤ) * d + 1 →
  ∃ k : ℤ, 0 < k ∧ k % 2 = 1 ∧
    d * (n : ℤ) - 2 * k = z ∧
    (n : ℤ) * k = (2 : ℤ) ^ t - 2 * d + e ∧
    k ^ 2 + d ^ 2 = 2 * (c : ℤ) ∧
    Int.gcd (n : ℤ) k = 1 ∧ Int.gcd d k = 1 ∧ Int.gcd d (c : ℤ) = 1

def H4 : Prop := ∀ m p q n a b c : ℕ, ∀ ε σ d : ℤ,
  n % 2 = 1 →
  m % 2 = 1 → ¬ 9 ∣ m → (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) →
  (m % 3 = 1 ∨ m % 9 = 3) → 495 < m →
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
  (ε = -1 ∨ ε = 1) → (σ = 1 ∨ σ = -1) →
  0 < d → d % 2 = 1 →
  (d, ε) ∉ ([(3, -1), (3, 1), (5, -1), (7, -1), (9, 1), (11, -1), (11, 1), (13, -1), (13, 1), (17, -1), (17, 1), (19, -1), (19, 1), (21, -1), (21, 1), (23, -1), (23, 1), (25, -1), (27, -1), (27, 1), (29, -1), (29, 1), (31, -1), (31, 1)] : List (ℤ × ℤ)) →
  (m.Prime → 39 ≤ d) →
  (m % 4 = 1 → ∀ s : ℤ, 0 < s → d = s ^ 2 → (n : ℤ) ≤ 2 * s + 1) →
  (∃ k : ℤ, 0 < k ∧ k % 2 = 1 ∧
    d * (n : ℤ) - 2 * k = ε * σ ∧
    (n : ℤ) * k = (2 : ℤ) ^ ((m + 1) / 2) - 2 * d + ε ∧
    k ^ 2 + d ^ 2 = 2 * (c : ℤ) ∧
    Int.gcd (n : ℤ) k = 1 ∧ Int.gcd d k = 1 ∧ Int.gcd d (c : ℤ) = 1) →
  (∀ r : ℕ, r.Prime → r ∣ m →
    let A := 2 * (2 : ℤ) ^ ((m / r + 1) / 2)
    (((r : ℤ) ∣ (d - 2 * ε - A) ^ 2 + 3) ∨ ((r : ℤ) ∣ (d - 2 * ε + A) ^ 2 + 3)) ∧
      4 * (r : ℤ) ≤ (d + (A + 2)) ^ 2 + 3) →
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
  p * q ≠ 4 + n ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hsieve hgap hstructure htail m p q n a b c e σ d hn hm hm9 hmr hmclass hmgt hp hq hp4 hq4
    hpord hqord hpq hmod8 ha hab hpar hab6 hpeq hqeq hm3 hmn9 hdioph hpell hsq
    he hσ hd hd2 hquot hcof _ hrbound hc8 hc25 hc5yes hc5no hc13 hcprime heq
  have hN : (p * q : ℤ) = 4 + (n : ℤ) ^ 2 := by exact_mod_cast heq
  rw [hN] at hquot hcof
  have hn9 := candidate_large hmgt ha hpeq hq heq
  have hz : e * σ = -1 ∨ e * σ = 1 := by
    rcases he with h | h <;> rcases hσ with g | g <;> simp [h, g]
  have hz2 : (e * σ) ^ 2 = 1 := by rcases hz with h | h <;> norm_num [h]
  let t := (m + 1) / 2
  have ht := half_exponent hm hmclass
  have hqNorm : (4 + (n : ℤ) ^ 2) * d = 2 * (2 : ℤ) ^ t + e * σ * (n : ℤ) + 2 * e := by
    dsimp [t]
    linear_combination hquot
  have hcNorm : 8 * (c : ℤ) = (4 + (n : ℤ) ^ 2) * d ^ 2 - 2 * (e * σ) * (n : ℤ) * d + 1 := by
    linear_combination hcof
  have hres := test_residue hmgt hp hq hpq ha hpeq heq hz2 hqNorm
  have hstrong (r : ℕ) (hr : r.Prime) (hrm : r ∣ m) :=
    And.intro (hrbound r hr hrm).1
      (strengthen_divisor_bound hm hr hrm hd hd2 he (hrbound r hr hrm).1)
  have hsmall : m.Prime → 39 ≤ d := fun hmp =>
    prime_exponent_bound hmgt hmp hd (hstrong m hmp (dvd_refl m)).2
  have hsqgap := fun hm4 => apply_square_gap hgap hm4 hn hn9 he hz hd2 hqNorm
  exact htail m p q n a b c e σ d hn hm hm9 hmr hmclass hmgt hp hq hp4 hq4 hpord hqord hpq
    hmod8 ha hab hpar hab6 hpeq hqeq hm3 hmn9 hdioph hpell hsq he hσ hd hd2 (hsieve t d e ht hres)
    hsmall hsqgap (hstructure n c t d e (e * σ) hn9 hn hd hd2 hz hqNorm hcNorm)
    hstrong hc8 hc25 hc5yes hc5no hc13 hcprime heq

end OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
