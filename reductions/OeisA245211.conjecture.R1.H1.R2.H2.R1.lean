import OMAReductions.R_OeisA245211_conjecture_R1_H1_R2
import Mathlib.Tactic

/-! Step OeisA245211.conjecture.R1.H1.R2.H2: `n = m p` with `m` powerful and `p` a prime not dividing `m`.
With `F(m) = ∑_{d ∣ m} d τ(d)` and `K = 2 τ(m) + 1`, `a(m p) = m p` reads `F(m) (2p+1) = K m p`, so
`D = K m - 2 F(m)` is positive with `(2p+1) D = K m` and `p D = F(m)`. Two infinite families are removed:
* family A: if `gcd(2p+1, m) = 1` then `2p+1 ∣ K`, so `p ≤ τ(m)`, while `F(m) ≥ m τ(m) + 1` forces `p > τ(m)`;
* family B: `D` divides `F(m)` and `K m`, hence `K · gcd(m, F(m))`, so `D ≤ K · gcd(m, F(m))`.
(A search over all powerful `m ≤ 10^12` finds only `m = 25` with `0 < D ≤ K gcd(m, F(m))`, and there `p`
is not an integer.) The rest is split by `gcd(m, F(m))`: when it is `1`, `D ∣ K` and `m ∣ 2p+1` (`H1`);
otherwise `H2`. Neither family uses that `m` is powerful or the exponent sieve. -/

open Finset OeisA245211

namespace OMA.R_OeisA245211_conjecture_R1_H1_R2_H2_R1

theorem mom_eq' {x : ℕ} (hx : x ≠ 0) :
    (∑ d ∈ x.divisors, d * d.divisors.card) = a x + x * x.divisors.card := by
  conv_lhs => rw [← Nat.insert_self_properDivisors hx, sum_insert Nat.self_notMem_properDivisors]
  simp [a, add_comm]

theorem mom_mul' {x y : ℕ} (h : x.Coprime y) :
    (∑ d ∈ (x*y).divisors, d * d.divisors.card) =
      (∑ d ∈ x.divisors, d * d.divisors.card) * (∑ d ∈ y.divisors, d * d.divisors.card) := by
  rw [h.divisors_mul, sum_map]
  change (∑ z ∈ (x.divisors ×ˢ y.divisors).attach,
    z.val.1 * z.val.2 * (z.val.1 * z.val.2).divisors.card) = _
  rw [sum_attach (f := fun z : ℕ × ℕ => z.1*z.2*(z.1*z.2).divisors.card),
    sum_product, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [((h.coprime_dvd_left (Nat.dvd_of_mem_divisors hi)).coprime_dvd_right
    (Nat.dvd_of_mem_divisors hj)).card_divisors_mul]
  ring

theorem prime_card {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  rw [Nat.Prime.divisors hp, Finset.card_pair hp.one_lt.ne]

theorem prime_mom {p : ℕ} (hp : p.Prime) : (∑ d ∈ p.divisors, d * d.divisors.card) = 2 * p + 1 := by
  rw [Nat.Prime.divisors hp, Finset.sum_pair hp.one_lt.ne, prime_card hp]
  simp; ring

/-- The fixed-point equation for `m p`. -/
theorem fixed_eq {m p : ℕ} (hp : p.Prime) (hmp : m.Coprime p) (hm : 0 < m) (ha : a (m * p) = m * p) :
    (∑ d ∈ m.divisors, d * d.divisors.card) * (2 * p + 1) = (2 * m.divisors.card + 1) * m * p := by
  have h1 := mom_eq' (show m * p ≠ 0 from Nat.mul_ne_zero hm.ne' hp.ne_zero)
  rw [mom_mul' hmp, prime_mom hp, ha, Nat.Coprime.card_divisors_mul hmp, prime_card hp] at h1
  rw [h1]; ring

/-- `F(m) ≥ m τ(m) + 1` for `m > 1`. -/
theorem mom_ge {m : ℕ} (hm : 1 < m) :
    m * m.divisors.card + 1 ≤ ∑ d ∈ m.divisors, d * d.divisors.card := by
  have hsub : ({1, m} : Finset ℕ) ⊆ m.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors_self _ (by omega)
  have := Finset.sum_le_sum_of_subset (f := fun d => d * d.divisors.card) hsub
  rw [Finset.sum_pair (show (1 : ℕ) ≠ m by omega)] at this
  simp at this
  omega

/-- Steps with `gcd(m, F(m)) = 1`: then `D ∣ K` and `m ∣ 2p+1`. -/
def H1 : Prop := ∀ m p : ℕ, p.Prime → m.Coprime p → (∀ q : ℕ, q.Prime → q ∣ m → q^2 ∣ m) →
  0 < m → (∀ r ℓ : ℕ, r.Prime → r ∣ (m*p) → ℓ.Prime → 2 < ℓ →
      (¬ ℓ * (ℓ-1) ∣ (m*p).factorization r + 1) ∧
      (ℓ ∣ (m*p).factorization r + 1 → (r : ZMod ℓ)^((m*p).factorization r + 1) ≠ 1)) →
  m.Coprime (∑ d ∈ m.divisors, d * d.divisors.card) → m ∣ 2 * p + 1 →
  2 * (∑ d ∈ m.divisors, d * d.divisors.card) < (2 * m.divisors.card + 1) * m →
  (2 * m.divisors.card + 1) * m - 2 * (∑ d ∈ m.divisors, d * d.divisors.card) ∣ 2 * m.divisors.card + 1 →
  a (m*p) ≠ m*p

/-- Steps with `gcd(m, F(m)) > 1`, outside families A and B. -/
def H2 : Prop := ∀ m p : ℕ, p.Prime → m.Coprime p → (∀ q : ℕ, q.Prime → q ∣ m → q^2 ∣ m) →
  0 < m → (∀ r ℓ : ℕ, r.Prime → r ∣ (m*p) → ℓ.Prime → 2 < ℓ →
      (¬ ℓ * (ℓ-1) ∣ (m*p).factorization r + 1) ∧
      (ℓ ∣ (m*p).factorization r + 1 → (r : ZMod ℓ)^((m*p).factorization r + 1) ≠ 1)) →
  ¬ m.Coprime (∑ d ∈ m.divisors, d * d.divisors.card) → ¬ (2 * p + 1).Coprime m →
  2 * (∑ d ∈ m.divisors, d * d.divisors.card) < (2 * m.divisors.card + 1) * m →
  (2 * m.divisors.card + 1) * m - 2 * (∑ d ∈ m.divisors, d * d.divisors.card) ≤
    (2 * m.divisors.card + 1) * Nat.gcd m (∑ d ∈ m.divisors, d * d.divisors.card) →
  a (m*p) ≠ m*p

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R1_H1_R2.H2 := by
  intro h1 h2 m p hp hmp hpow hm hs ha
  set F := ∑ d ∈ m.divisors, d * d.divisors.card with hFdef
  set τ := m.divisors.card with hτ
  have E : F * (2 * p + 1) = (2 * τ + 1) * m * p := fixed_eq hp hmp hm ha
  have hp2 : 2 ≤ p := hp.two_le
  have hFpos : 0 < F := by
    have := Finset.single_le_sum (f := fun d => d * d.divisors.card) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_divisors.mpr hm.ne')
    simp at this; omega
  have hlt : 2 * F < (2 * τ + 1) * m := by
    have h3 : 2 * F * p < (2 * τ + 1) * m * p := by nlinarith
    exact lt_of_mul_lt_mul_right h3 (Nat.zero_le p)
  set D := (2 * τ + 1) * m - 2 * F with hDdef
  have hD0 : 0 < D := by omega
  have hD1 : (2 * p + 1) * D = (2 * τ + 1) * m := by
    have e : D + 2 * F = (2 * τ + 1) * m := by omega
    nlinarith
  have hD2 : p * D = F := by
    have e : D + 2 * F = (2 * τ + 1) * m := by omega
    nlinarith
  have hDF : D ∣ F := ⟨p, by rw [← hD2]; ring⟩
  have hDK : D ∣ (2 * τ + 1) * m := ⟨2 * p + 1, by rw [← hD1]; ring⟩
  by_cases hc : m.Coprime F
  · have hcD : D.Coprime m := (hc.symm.coprime_dvd_left hDF)
    have hDK' : D ∣ 2 * τ + 1 := hcD.dvd_of_dvd_mul_right hDK
    obtain ⟨c, hcK⟩ := hDK'
    have hmdvd : m ∣ 2 * p + 1 := by
      have e : (2 * p + 1) * D = D * (c * m) := by rw [hD1, hcK]; ring
      have e2 : 2 * p + 1 = c * m := by
        have := Nat.eq_of_mul_eq_mul_left hD0 (show D * (2 * p + 1) = D * (c * m) by rw [← e]; ring)
        exact this
      exact ⟨c, by rw [e2]; ring⟩
    exact h1 m p hp hmp hpow hm hs hc hmdvd hlt ⟨c, hcK⟩ ha
  · have hm1 : 1 < m := by
      rcases Nat.lt_or_ge 1 m with h | h
      · exact h
      · exfalso; apply hc; have : m = 1 := by omega
        rw [this]; exact Nat.coprime_one_left _
    have hA : ¬ (2 * p + 1).Coprime m := by
      intro hcop
      have hpc : (2 * p + 1).Coprime p := by
        apply Nat.Coprime.symm
        rw [Nat.Prime.coprime_iff_not_dvd hp]
        intro hd
        have : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_left p 2)).mp hd
        exact hp.one_lt.ne' (Nat.dvd_one.mp this)
      have hd1 : 2 * p + 1 ∣ (2 * τ + 1) * m * p := ⟨F, by rw [← E]; ring⟩
      have hd2 : 2 * p + 1 ∣ (2 * τ + 1) * m := hpc.dvd_of_dvd_mul_right hd1
      have hd3 : 2 * p + 1 ∣ 2 * τ + 1 := hcop.dvd_of_dvd_mul_right hd2
      have hle : 2 * p + 1 ≤ 2 * τ + 1 := Nat.le_of_dvd (by omega) hd3
      have hge := mom_ge hm1
      rw [← hFdef, ← hτ] at hge
      have h4 : (2 * p + 1) * (m * τ + 1) ≤ (2 * τ + 1) * m * p := by
        rw [← E]; exact Nat.mul_le_mul_left _ hge |>.trans (le_of_eq (by ring))
      have h5 : m * p ≤ m * τ := Nat.mul_le_mul_left _ (by omega)
      nlinarith
    have hB : D ≤ (2 * τ + 1) * Nat.gcd m F := by
      have h6 : D ∣ (2 * τ + 1) * F := Dvd.dvd.mul_left hDF _
      have h7 : D ∣ Nat.gcd ((2 * τ + 1) * m) ((2 * τ + 1) * F) := Nat.dvd_gcd hDK h6
      rw [Nat.gcd_mul_left] at h7
      exact Nat.le_of_dvd (Nat.mul_pos (by omega) (Nat.gcd_pos_of_pos_left _ hm)) h7
    exact h2 m p hp hmp hpow hm hs hc hA hlt hB ha

end OMA.R_OeisA245211_conjecture_R1_H1_R2_H2_R1
