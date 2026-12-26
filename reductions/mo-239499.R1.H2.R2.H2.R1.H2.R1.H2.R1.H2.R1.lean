import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

private theorem quotient_from_aligned {m n c B : ℕ} {ε σ : ℤ}
    (hm : m % 2 = 1) (hn : n % 2 = 1)
    (hB : (ε = -1 ∧ B = 2 ^ m - 2 ^ ((m + 1) / 2) + 1) ∨
          (ε = 1 ∧ B = 2 ^ m + 2 ^ ((m + 1) / 2) + 1))
    (hprod : (4 + n ^ 2) * c = B)
    (hs : σ = 1 ∨ σ = -1)
    (halign : ((4 + n ^ 2 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (m + 1) - σ * (n : ℤ)) :
    ∃ d : ℤ, 0 < d ∧ d % 2 = 1 ∧
      (4 + (n : ℤ) ^ 2) * d = 2 * (2 : ℤ) ^ ((m + 1) / 2) + ε * (σ * (n : ℤ) + 2) ∧
      8 * (c : ℤ) = (4 + (n : ℤ) ^ 2) * d ^ 2 - 2 * ε * σ * (n : ℤ) * d + 1 := by
  let t := (m + 1) / 2
  let X : ℤ := 2 ^ t
  let N : ℤ := 4 + (n : ℤ) ^ 2
  have hXpos : 0 < X := by positivity
  have hNpos : 0 < N := by positivity
  have he : ε = -1 ∨ ε = 1 := hB.imp And.left And.left
  have he2 : ε ^ 2 = 1 := by rcases he with h | h <;> norm_num [h]
  have hs2 : σ ^ 2 = 1 := by rcases hs with h | h <;> norm_num [h]
  have hXX : X ^ 2 = (2 : ℤ) ^ (m + 1) := by
    dsimp [X]
    rw [← pow_mul, show t * 2 = m + 1 by dsimp [t]; omega]
  have hBz : 2 * (B : ℤ) = X ^ 2 + 2 * ε * X + 2 := by
    rw [hXX, pow_succ]
    rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hle : 2 ^ ((m + 1) / 2) ≤ (2 : ℕ) ^ m :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.cast_add, Nat.cast_sub hle]
      push_cast
      dsimp [X,t]
      ring
    · push_cast
      dsimp [X,t]
      ring
  have hNc : N * (c : ℤ) = (B : ℤ) := by
    dsimp [N]
    exact_mod_cast hprod
  obtain ⟨k, hk⟩ := halign
  push_cast at hk
  rw [← hXX] at hk
  change X ^ 2 - σ * (n : ℤ) = N * k at hk
  let d := ε * (2 * (c : ℤ) - k)
  have hd : N * d = 2 * X + ε * (σ * (n : ℤ) + 2) := by
    dsimp [d]
    linear_combination ε * hBz + ε * hk + 2 * ε * hNc + 2 * X * he2
  have hnz : (n : ℤ) % 2 = 1 := by exact_mod_cast hn
  have hNodd : N % 2 = 1 := by
    dsimp [N]
    rw [Int.add_emod, pow_two, Int.mul_emod (n : ℤ) (n : ℤ) 2, hnz]
    decide
  have hdodd : d % 2 = 1 := by
    have h := congrArg (fun z : ℤ => z % 2) hd
    change (N * d) % 2 = (2 * X + ε * (σ * (n : ℤ) + 2)) % 2 at h
    rw [Int.mul_emod N d 2, hNodd, one_mul, Int.emod_emod] at h
    rcases he with hε | hε <;> rcases hs with hσ | hσ <;> rw [hε, hσ] at h <;> omega
  have hdpos : 0 < d := by
    by_contra! h
    have hneg : d ≤ -1 := by omega
    have hle := mul_le_mul_of_nonneg_left hneg hNpos.le
    have hnlt : (n : ℤ) + 2 < N := by
      dsimp [N]
      nlinarith [sq_nonneg ((n : ℤ) - 1), Int.natCast_nonneg n]
    rcases he with hε | hε <;> rcases hs with hσ | hσ <;>
      rw [hε, hσ] at hd <;> linarith [Int.natCast_nonneg n]
  have hw : (2 * X + 2 * ε) ^ 2 + 4 = 8 * (B : ℤ) := by
    linear_combination -4 * hBz + 4 * he2
  have hw' : 2 * X + 2 * ε = N * d - ε * σ * (n : ℤ) := by
    linear_combination -hd
  rw [hw'] at hw
  have hNdef : N = 4 + (n : ℤ) ^ 2 := rfl
  have hcc : N * (8 * (c : ℤ)) = N * (N * d ^ 2 - 2 * ε * σ * (n : ℤ) * d + 1) := by
    linear_combination -hw + 8 * hNc + σ ^ 2 * (n : ℤ) ^ 2 * he2 + (n : ℤ) ^ 2 * hs2 - hNdef
  exact ⟨d, hdpos, hdodd, hd, mul_left_cancel₀ (ne_of_gt hNpos) hcc⟩

private theorem divisor_quotient_bound {m r n : ℕ} {ε σ d : ℤ}
    (hr : r.Prime) (hrm : r ∣ m) (hodd : m % 2 = 1) (hmod : m ∣ n ^ 2 + 3)
    (he : ε = -1 ∨ ε = 1) (hs : σ = 1 ∨ σ = -1) (hdpos : 0 < d)
    (hd : (4 + (n : ℤ) ^ 2) * d = 2 * (2 : ℤ) ^ ((m + 1) / 2) + ε * (σ * (n : ℤ) + 2)) :
    let A := 2 * (2 : ℤ) ^ ((m / r + 1) / 2)
    (((r : ℤ) ∣ (d - 2 * ε - A) ^ 2 + 3) ∨ ((r : ℤ) ∣ (d - 2 * ε + A) ^ 2 + 3)) ∧
      (r : ℤ) ≤ (d + (A + 2)) ^ 2 + 3 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have hz := (ZMod.natCast_eq_zero_iff (n ^ 2 + 3) r).mpr (hrm.trans hmod)
  push_cast at hz
  have hN : (4 : ZMod r) + (n : ZMod r) ^ 2 = 1 := by linear_combination hz
  have hr2 : r ≠ 2 := by
    intro h
    rw [h] at hrm
    have := Nat.mod_eq_zero_of_dvd hrm
    omega
  have hro := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
  obtain ⟨k,hk⟩ := hrm
  have hko : k % 2 = 1 := by
    have h := congrArg (fun j : ℕ => j % 2) hk
    change m % 2 = (r * k) % 2 at h
    rwa [hodd, Nat.mul_mod, hro, one_mul, Nat.mod_mod, eq_comm] at h
  have hkr : m / r = k := by rw [hk, Nat.mul_div_cancel_left _ hr.pos]
  let A : ℤ := 2 * (2 : ℤ) ^ ((m / r + 1) / 2)
  have hA : 0 ≤ A := by positivity
  have ht : (2 : ZMod r) ≠ 0 := by
    intro h
    have hv := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hv
    have := hr.two_le
    omega
  have hsplit : (m + 1) / 2 = (r / 2) * k + (k + 1) / 2 := by
    have h : m + 1 = 2 * ((r / 2) * k + (k + 1) / 2) := by
      calc
        m + 1 = r * k + 1 := by rw [hk]
        _ = (2 * (r / 2) + 1) * k + 1 :=
          congrArg (fun z => z * k + 1) (by omega)
        _ = 2 * ((r / 2) * k + (k + 1) / 2) := by
          nlinarith [show 2 * ((k + 1) / 2) = k + 1 by omega]
    omega
  have hpow : (2 : ZMod r) * 2 ^ ((m + 1) / 2) = (A : ZMod r) ∨
      (2 : ZMod r) * 2 ^ ((m + 1) / 2) = -(A : ZMod r) := by
    rw [hsplit, pow_add, pow_mul]
    dsimp [A]
    rw [hkr]
    push_cast
    rcases ZMod.pow_div_two_eq_neg_one_or_one r ht with h | h
    · left
      rw [h, one_pow, one_mul]
    · right
      rw [h, (Nat.odd_iff.mpr hko).neg_pow, one_pow]
      ring
  obtain ⟨x, hxcase, hxval⟩ : ∃ x : ℤ, (x = A ∨ x = -A) ∧
      (x : ZMod r) = 2 * 2 ^ ((m + 1) / 2) := by
    rcases hpow with h | h
    · exact ⟨A, Or.inl rfl, h.symm⟩
    · exact ⟨-A, Or.inr rfl, by simpa using h.symm⟩
  have hc := congrArg (fun s : ℤ => (s : ZMod r)) hd
  push_cast at hc
  rw [hN, one_mul, ← hxval] at hc
  have hxlow : -A ≤ x := by rcases hxcase with h | h <;> omega
  have hxhigh : x ≤ A := by rcases hxcase with h | h <;> omega
  let y := x + 2 * ε
  have hylow : -(A + 2) ≤ y := by
    dsimp [y]
    rcases he with h | h <;> omega
  have hyhigh : y ≤ A + 2 := by
    dsimp [y]
    rcases he with h | h <;> omega
  have hlin : ((d - y : ℤ) : ZMod r) = (ε : ZMod r) * (σ : ZMod r) * (n : ZMod r) := by
    dsimp [y]
    push_cast
    linear_combination hc
  have he2 : (ε : ZMod r) ^ 2 = 1 := by rcases he with h | h <;> simp [h]
  have hs2 : (σ : ZMod r) ^ 2 = 1 := by rcases hs with h | h <;> simp [h]
  have hsq : (((d - y) ^ 2 + 3 : ℤ) : ZMod r) = 0 := by
    push_cast
    rw [← Int.cast_sub, hlin, mul_pow, mul_pow, he2, hs2, one_mul, one_mul]
    exact hz
  have hdiv : (r : ℤ) ∣ (d - y) ^ 2 + 3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsq
  have hle := Int.le_of_dvd (by positivity : 0 < (d - y) ^ 2 + 3) hdiv
  have hprod := mul_nonneg (by omega : 0 ≤ (d + (A + 2)) - (d - y))
    (by omega : 0 ≤ (d + (A + 2)) + (d - y))
  refine ⟨?_, by nlinarith⟩
  rcases hxcase with h | h
  · left
    have hy : d - y = d - 2 * ε - A := by dsimp [y]; rw [h]; ring
    rwa [hy] at hdiv
  · right
    have hy : d - y = d - 2 * ε + A := by dsimp [y]; rw [h]; ring
    rwa [hy] at hdiv

/-- Complete factorization window for the two Aurifeuillean branches. -/
def H1 : Prop := ∀ m p q n : ℕ,
  m % 2 = 1 → ¬ 9 ∣ m → (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) →
  367 < m → m ≤ 495 → p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
  4 * m ∣ p - 1 → 4 * m ∣ q - 1 →
  (p * q ∣ 2 ^ m - 2 ^ ((m + 1) / 2) + 1 ∨ p * q ∣ 2 ^ m + 2 ^ ((m + 1) / 2) + 1) →
  p * q ≠ 4 + n ^ 2

/-- The remaining aligned case expressed using an odd integer quotient.
The branch and aligned power give one quotient equation and a square identity.
Each prime divisor of the exponent gives two possible congruences and a quotient bound. -/
def H2 : Prop := ∀ m p q n a b c : ℕ, ∀ ε σ d : ℤ,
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
  (p * q : ℤ) * d = 2 * (2 : ℤ) ^ ((m + 1) / 2) + ε * (σ * (n : ℤ) + 2) →
  8 * (c : ℤ) = (p * q : ℤ) * d ^ 2 - 2 * ε * σ * (n : ℤ) * d + 1 →
  (2 * d * (n : ℤ) - ε * σ) ^ 2 + 16 * d ^ 2 - 8 * ε * d - 1 =
    8 * d * (2 : ℤ) ^ ((m + 1) / 2) →
  (∀ r : ℕ, r.Prime → r ∣ m →
    let A := 2 * (2 : ℤ) ^ ((m / r + 1) / 2)
    (((r : ℤ) ∣ (d - 2 * ε - A) ^ 2 + 3) ∨ ((r : ℤ) ∣ (d - 2 * ε + A) ^ 2 + 3)) ∧
      (r : ℤ) ≤ (d + (A + 2)) ^ 2 + 3) →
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

theorem main : H1 → H2 → OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro hwin htail m p q n a b c B ε σ hn hm_odd hm9 hmr3 hm_mod9 hm367 hp hq hp4 hq4
    hdp8 hdq8 hpltq hmod8 ha1 hab hpar hab6 hpeq hqeq hmod3_1 hmod3_9 hdioph hpell hsq_lb
    hBeps hB_eq hc8 hnot25c h5yes h5no h13yes hc_pr hsig hsign _ _ _ heq
  by_cases hm : m ≤ 495
  · have h4p : 4 * m ∣ p - 1 := ⟨a, by omega⟩
    have h4q : 4 * m ∣ q - 1 := ⟨b, by omega⟩
    have hpqB : p * q ∣ B := ⟨c, hB_eq.symm⟩
    have hbranch : p * q ∣ 2 ^ m - 2 ^ ((m + 1) / 2) + 1 ∨
        p * q ∣ 2 ^ m + 2 ^ ((m + 1) / 2) + 1 := by
      rcases hBeps with ⟨_, hB⟩ | ⟨_, hB⟩
      · exact Or.inl (hB ▸ hpqB)
      · exact Or.inr (hB ▸ hpqB)
    exact hwin m p q n hm_odd hm9 hmr3 hm367 hm hp hq hpltq hmod8 h4p h4q hbranch heq
  · have hNBeq : (4 + n ^ 2) * c = B := heq ▸ hB_eq
    have hsign' : ((4 + n ^ 2 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (m + 1) - σ * (n : ℤ) := by
      rw [← heq]
      push_cast
      exact hsign
    obtain ⟨d, hdpos, hdodd, hd, hcd⟩ :=
      quotient_from_aligned hm_odd hn hBeps hNBeq hsig hsign'
    have hmdvd : m ∣ n ^ 2 + 3 := by
      refine ⟨16 * m * a * b + 4 * (a + b), ?_⟩
      rw [← hdioph]
      ring
    have heps : ε = -1 ∨ ε = 1 := hBeps.imp And.left And.left
    have he2 : ε ^ 2 = 1 := by rcases heps with h | h <;> norm_num [h]
    have hs2 : σ ^ 2 = 1 := by rcases hsig with h | h <;> norm_num [h]
    have hNagell : (2 * d * (n : ℤ) - ε * σ) ^ 2 + 16 * d ^ 2 - 8 * ε * d - 1 =
        8 * d * (2 : ℤ) ^ ((m + 1) / 2) := by
      linear_combination 4 * d * hd + σ ^ 2 * he2 + hs2
    have hrbound (r : ℕ) (hr : r.Prime) (hrm : r ∣ m) :=
      divisor_quotient_bound hr hrm hm_odd hmdvd heps hsig hdpos hd
    have hNz : (p * q : ℤ) = 4 + (n : ℤ) ^ 2 := by exact_mod_cast heq
    exact htail m p q n a b c ε σ d hn hm_odd hm9 hmr3 hm_mod9 (by omega) hp hq hp4 hq4
      hdp8 hdq8 hpltq hmod8 ha1 hab hpar hab6 hpeq hqeq hmod3_1 hmod3_9 hdioph hpell hsq_lb
      heps hsig hdpos hdodd (hNz.symm ▸ hd) (hNz.symm ▸ hcd) hNagell hrbound
      hc8 hnot25c h5yes h5no h13yes hc_pr heq

end OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
