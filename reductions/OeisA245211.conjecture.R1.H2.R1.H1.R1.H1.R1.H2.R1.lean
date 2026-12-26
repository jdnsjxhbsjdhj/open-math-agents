import OMAReductions.R_OeisA245211_conjecture_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Tactic

/-! Step OeisA245211.conjecture.R1.H2.R1.H1.R1.H1.R1.H2 (squarefree `m`, `ω(m) ≥ 63`).
With `F(s) = ∏_{r ∣ s} (2r+1)`, `K = 4·2^ω(m) + 1`, `D = K m - 4 F(m)`, this removes
`family0` (`K m ≤ 4 F(m)`: then `F (2p+1)(2q+1) > 4 F p q ≥ K m p q`) and `family8` (CRT): for `m = a b`
coprime, `w ≥ 1`, `w F(a) = a h + ρ` and `16 w K^3 gcd(m, F(m)) m^2 + 8 F(b) ρ K m D ≤ a D^2` there is no
solution with `p, q ≥ 1` (prime or not): `X = D P - K m` has `w X + 4 P F(b) ρ ≡ 0 (mod a)`, so
`a ≤ w X + 4 P F(b) ρ`, while `m / gcd(m, X) ∣ Q` gives `X ≤ 4 K gcd(m, F) P^2`, and `D P < 2 K m`.
The rest is split at `ω(m) = 97`, i.e. `ω(n) = 99` for `n = m p q`. -/

open Finset

namespace OMA.R_OeisA245211_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1


/-- Family 0: `K m ≤ 4 F(m)` leaves no solution, since `F (2p+1)(2q+1) > 4 F p q`. -/
theorem family0 (Fm K m p q : ℕ) (h0 : K * m ≤ 4 * Fm) (hF : 0 < Fm) (_hp : 1 ≤ p) (_hq : 1 ≤ q) :
    Fm * (2 * p + 1) * (2 * q + 1) ≠ K * m * p * q := by
  intro h
  have h1 : K * m * (p * q) ≤ 4 * Fm * (p * q) := Nat.mul_le_mul_right _ h0
  have h2 : 4 * Fm * (p * q) < Fm * (2 * p + 1) * (2 * q + 1) := by nlinarith
  have : K * m * p * q = K * m * (p * q) := by ring
  omega

/-- Family 8 core (CRT): `m = a b`, `w F(a) = a h + ρ`, `D + 4 F = K m`, `P ≤ Q` and the size condition
exclude `D P Q = K m (P + Q - 1)`. -/
theorem family8_core (m a b Fa Fb K D G w h ρ P Q : ℕ) (hm : m = a * b) (ha : 0 < a) (hb0 : 0 < b)
    (hK : 0 < K) (hw1 : 0 < w) (hw : w * Fa = a * h + ρ) (hG : G = Nat.gcd m (Fa * Fb)) (hD : D + 4 * (Fa * Fb) = K * m)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (Eq : D * P * Q = K * m * (P + Q - 1))
    (hb : 16 * w * K ^ 3 * G * m ^ 2 + 8 * Fb * ρ * K * m * D ≤ a * D ^ 2) : False := by
  have hm0 : 0 < m := by rw [hm]; positivity
  have hQ : 0 < Q := by omega
  -- `K m < D P`
  have hEqZ : (D : ℤ) * P * Q = K * m * (P + Q - 1) := by
    have h1 : ((D * P * Q : ℕ) : ℤ) = ((K * m * (P + Q - 1) : ℕ) : ℤ) := by rw [Eq]
    push_cast [Nat.cast_sub (show 1 ≤ P + Q by omega)] at h1
    exact h1
  have hlt : K * m < D * P := by
    have hKm : (0 : ℤ) < K * m := by positivity
    have hP2 : (2 : ℤ) ≤ P := by exact_mod_cast hP
    have hP1 : (1 : ℤ) ≤ (P : ℤ) - 1 := by linarith
    have e : (D : ℤ) * P * Q - K * m * Q = K * m * ((P : ℤ) - 1) := by linear_combination hEqZ
    have : (0 : ℤ) < K * m * ((P : ℤ) - 1) := by positivity
    have : ((K : ℤ) * m) * Q < (D * P) * Q := by linarith
    have := lt_of_mul_lt_mul_right this (by positivity)
    exact_mod_cast this
  obtain ⟨X, hX⟩ : ∃ X, D * P = K * m + X := ⟨D * P - K * m, by omega⟩
  have hX0 : 0 < X := by omega
  have hXQZ : (X : ℤ) * Q = K * m * (P - 1) := by
    have : ((D * P : ℕ) : ℤ) = ((K * m + X : ℕ) : ℤ) := by rw [hX]
    push_cast at this; linear_combination hEqZ - (Q : ℤ) * this
  have hXFZ : (X : ℤ) + 4 * (Fa * Fb) * P = K * m * (P - 1) := by
    have h1 : ((D * P : ℕ) : ℤ) = ((K * m + X : ℕ) : ℤ) := by rw [hX]
    have h2 : ((D + 4 * (Fa * Fb) : ℕ) : ℤ) = ((K * m : ℕ) : ℤ) := by rw [hD]
    push_cast at h1 h2; linear_combination (-1 : ℤ) * h1 + (P : ℤ) * h2
  -- natural-number forms
  obtain ⟨P1, rfl⟩ : ∃ P1, P = P1 + 1 := ⟨P - 1, by omega⟩
  have hXQ : X * Q = K * m * P1 := by
    have : ((X * Q : ℕ) : ℤ) = ((K * m * P1 : ℕ) : ℤ) := by
      push_cast at hXQZ ⊢; linear_combination hXQZ
    exact_mod_cast this
  have hXF : X + 4 * (Fa * Fb) * (P1 + 1) = K * m * P1 := by
    have : ((X + 4 * (Fa * Fb) * (P1 + 1) : ℕ) : ℤ) = ((K * m * P1 : ℕ) : ℤ) := by
      push_cast at hXFZ ⊢; linear_combination hXFZ
    exact_mod_cast this
  -- the gcd `d = gcd m X` bounds `X`
  set d := Nat.gcd m X with hd
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left _ hm0
  have hmd : m / d ∣ Q := by
    have hcop : Nat.Coprime (m / d) (X / d) := Nat.coprime_div_gcd_div_gcd hd0
    apply hcop.dvd_of_dvd_mul_left
    have h1 : m ∣ X * Q := ⟨K * P1, by rw [hXQ]; ring⟩
    have em : m = d * (m / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m X)).symm
    have eX : X = d * (X / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m X)).symm
    rw [em, eX, mul_assoc] at h1
    exact Nat.dvd_of_mul_dvd_mul_left hd0 h1
  have hmd0 : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm0 (Nat.gcd_dvd_left m X)) hd0
  have hXle : X ≤ K * d * P1 := by
    have hQge : m / d ≤ Q := Nat.le_of_dvd hQ hmd
    have em : m = d * (m / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m X)).symm
    have h1 : X * (m / d) ≤ X * Q := Nat.mul_le_mul_left _ hQge
    have h2 : X * (m / d) ≤ (K * d * P1) * (m / d) := by
      calc X * (m / d) ≤ X * Q := h1
        _ = K * m * P1 := hXQ
        _ = K * (d * (m / d)) * P1 := by rw [← em]
        _ = (K * d * P1) * (m / d) := by ring
    exact Nat.le_of_mul_le_mul_right h2 hmd0
  have hdle : d ≤ G * (4 * (P1 + 1)) := by
    have hd1 : d ∣ m * (K * P1) := Dvd.dvd.mul_right (Nat.gcd_dvd_left m X) _
    have hd2 : d ∣ (Fa * Fb) * (4 * (P1 + 1)) := by
      have h3 : d ∣ X + 4 * (Fa * Fb) * (P1 + 1) := by
        rw [hXF, show K * m * P1 = m * (K * P1) by ring]; exact hd1
      have h4 := (Nat.dvd_add_right (Nat.gcd_dvd_right m X)).mp h3
      rwa [show 4 * (Fa * Fb) * (P1 + 1) = (Fa * Fb) * (4 * (P1 + 1)) by ring] at h4
    have hd3 : d ∣ m * (4 * (P1 + 1)) := Dvd.dvd.mul_right (Nat.gcd_dvd_left m X) _
    have h5 : d ∣ Nat.gcd (m * (4 * (P1 + 1))) ((Fa * Fb) * (4 * (P1 + 1))) := Nat.dvd_gcd hd3 hd2
    rw [Nat.gcd_mul_right, ← hG] at h5
    exact Nat.le_of_dvd (by rw [hG]; exact Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hm0) (by omega)) h5
  -- the CRT step: `a ∣ w X + 4 P F(b) ρ`
  have hcrt : a ≤ w * X + 4 * (P1 + 1) * Fb * ρ := by
    have hZ : (a : ℤ) * (w * K * b * P1 - 4 * (P1 + 1) * Fb * h) = w * X + 4 * (P1 + 1) * Fb * ρ := by
      have h1 : ((X + 4 * (Fa * Fb) * (P1 + 1) : ℕ) : ℤ) = ((K * m * P1 : ℕ) : ℤ) := by rw [hXF]
      have h2 : ((w * Fa : ℕ) : ℤ) = ((a * h + ρ : ℕ) : ℤ) := by rw [hw]
      have h3 : ((m : ℕ) : ℤ) = ((a * b : ℕ) : ℤ) := by rw [hm]
      push_cast at h1 h2 h3
      rw [h3] at h1
      linear_combination (-(w : ℤ)) * h1 + (4 * (P1 + 1) * Fb : ℤ) * h2
    have hpos : (0 : ℤ) < w * X + 4 * (P1 + 1) * Fb * ρ := by
      have : (0 : ℤ) < w * X := by positivity
      have : (0 : ℤ) ≤ 4 * (P1 + 1) * Fb * ρ := by positivity
      linarith
    have hc : (1 : ℤ) ≤ w * K * b * P1 - 4 * (P1 + 1) * Fb * h := by
      by_contra hc; push Not at hc
      have : (a : ℤ) * (w * K * b * P1 - 4 * (P1 + 1) * Fb * h) ≤ 0 := by
        have : (w * K * b * P1 - 4 * (P1 + 1) * Fb * h : ℤ) ≤ 0 := by omega
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this
      linarith
    have : (a : ℤ) ≤ w * X + 4 * (P1 + 1) * Fb * ρ := by nlinarith
    exact_mod_cast this
  -- sizes
  have hDP : D * (P1 + 1) + 1 ≤ 2 * (K * m) := by
    have h1 : (D : ℤ) * (P1 + 1) * Q < 2 * (K * m) * Q := by
      push_cast at hEqZ
      have hKm : (0 : ℤ) < K * m := by positivity
      have hQP : (0 : ℤ) < (Q : ℤ) - P1 := by
        have : P1 + 1 ≤ Q := hPQ
        have : ((P1 + 1 : ℕ) : ℤ) ≤ Q := by exact_mod_cast this
        push_cast at this; linarith
      have : (0 : ℤ) < K * m * ((Q : ℤ) - P1) := mul_pos hKm hQP
      linarith
    have := lt_of_mul_lt_mul_right h1 (by positivity)
    have : D * (P1 + 1) < 2 * (K * m) := by exact_mod_cast this
    omega
  have hmain : a ≤ 4 * w * K * G * (P1 * (P1 + 1)) + 4 * (P1 + 1) * Fb * ρ := by
    have h1 : w * X ≤ w * (K * (G * (4 * (P1 + 1))) * P1) :=
      Nat.mul_le_mul_left _ (hXle.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdle)))
    have : w * (K * (G * (4 * (P1 + 1))) * P1) = 4 * w * K * G * (P1 * (P1 + 1)) := by ring
    omega
  -- `a D^2 ≤ 4wKG (PD)^2 + 4 F(b) ρ D (PD)` against `hb` with `PD + 1 ≤ 2Km`
  have hDpos : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · rw [h0] at hlt; omega
    · exact h0
  set T := D * (P1 + 1) with hT
  have hA : a * D ^ 2 ≤ 4 * w * K * G * T ^ 2 + 4 * Fb * ρ * D * T := by
    have h1 : a * D ^ 2 ≤ (4 * w * K * G * (P1 * (P1 + 1)) + 4 * (P1 + 1) * Fb * ρ) * D ^ 2 :=
      Nat.mul_le_mul_right _ hmain
    have h2 : (4 * w * K * G * (P1 * (P1 + 1)) + 4 * (P1 + 1) * Fb * ρ) * D ^ 2 ≤
        4 * w * K * G * T ^ 2 + 4 * Fb * ρ * D * T := by
      rw [hT]
      have : P1 * (P1 + 1) ≤ (P1 + 1) * (P1 + 1) := Nat.mul_le_mul_right _ (Nat.le_succ P1)
      have e1 : (4 * w * K * G * (P1 * (P1 + 1)) + 4 * (P1 + 1) * Fb * ρ) * D ^ 2 =
          4 * w * K * G * (P1 * (P1 + 1)) * D ^ 2 + 4 * Fb * ρ * D * (D * (P1 + 1)) := by ring
      have e2 : 4 * w * K * G * (D * (P1 + 1)) ^ 2 = 4 * w * K * G * ((P1 + 1) * (P1 + 1)) * D ^ 2 := by ring
      rw [e1, e2]
      have := Nat.mul_le_mul_right (D ^ 2) (Nat.mul_le_mul_left (4 * w * K * G) this)
      omega
    exact h1.trans h2
  have hB : 4 * w * K * G * (T + 1) ^ 2 + 4 * Fb * ρ * D * (T + 1) ≤ a * D ^ 2 := by
    have h1 : (T + 1) ^ 2 ≤ (2 * (K * m)) ^ 2 := Nat.pow_le_pow_left hDP 2
    have h2 : 4 * w * K * G * (T + 1) ^ 2 ≤ 4 * w * K * G * (2 * (K * m)) ^ 2 := Nat.mul_le_mul_left _ h1
    have h3 : 4 * Fb * ρ * D * (T + 1) ≤ 4 * Fb * ρ * D * (2 * (K * m)) := Nat.mul_le_mul_left _ hDP
    have e1 : 16 * w * K ^ 3 * G * m ^ 2 = 4 * w * K * G * (2 * (K * m)) ^ 2 := by ring
    have e2 : 8 * Fb * ρ * K * m * D = 4 * Fb * ρ * D * (2 * (K * m)) := by ring
    omega
  -- so `4wKG (2T+1) + 4 F(b) ρ D ≤ 0`
  have hC : 4 * w * K * G * (2 * T + 1) + 4 * Fb * ρ * D ≤ 0 := by
    have e : 4 * w * K * G * (T + 1) ^ 2 + 4 * Fb * ρ * D * (T + 1) =
        (4 * w * K * G * T ^ 2 + 4 * Fb * ρ * D * T) + (4 * w * K * G * (2 * T + 1) + 4 * Fb * ρ * D) := by ring
    omega
  have hwKG : 4 * w * K * G * (2 * T + 1) = 0 := by omega
  have hFr : 4 * Fb * ρ * D = 0 := by omega
  have hz : 4 * w * K * G * T ^ 2 + 4 * Fb * ρ * D * T = 0 := by
    have e1 : 4 * w * K * G * T ^ 2 = 0 := by
      rcases Nat.eq_zero_or_pos (4 * w * K * G) with h | h
      · rw [h]; ring
      · have : 0 < 4 * w * K * G * (2 * T + 1) := by positivity
        omega
    have e2 : 4 * Fb * ρ * D * T = 0 := by rw [hFr]; ring
    omega
  have : 0 < a * D ^ 2 := by positivity
  omega

/-- Family 0 for the squarefree equation. -/
theorem no_family0 (m p q : ℕ) (h0 : (4 * 2 ^ m.primeFactors.card + 1) * m ≤ 4 * ∏ r ∈ m.primeFactors, (2 * r + 1))
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (∏ r ∈ m.primeFactors, (2 * r + 1)) * (2 * p + 1) * (2 * q + 1) ≠
      (4 * 2 ^ m.primeFactors.card + 1) * m * p * q :=
  family0 _ _ _ _ _ h0 (Finset.prod_pos (fun r _ => by omega)) hp hq

lemma sol_eq (Fm K m p q : ℕ) (hD : 4 * Fm < K * m) (h : Fm * (2 * p + 1) * (2 * q + 1) = K * m * p * q) :
    (K * m - 4 * Fm) * (2 * p + 1) * (2 * q + 1) = K * m * ((2 * p + 1) + (2 * q + 1) - 1) := by
  have hZ : ((Fm * (2 * p + 1) * (2 * q + 1) : ℕ) : ℤ) = ((K * m * p * q : ℕ) : ℤ) := by rw [h]
  push_cast at hZ
  have : (((K * m - 4 * Fm) * (2 * p + 1) * (2 * q + 1) : ℕ) : ℤ) =
      ((K * m * ((2 * p + 1) + (2 * q + 1) - 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hD.le, Nat.cast_sub (show 1 ≤ (2 * p + 1) + (2 * q + 1) by omega)]
    linear_combination (-4 : ℤ) * hZ
  exact_mod_cast this

/-- Family 8 (CRT) for the squarefree equation. -/
theorem no_family8 (m a b w h ρ p q : ℕ) (hm0 : 0 < m) (hcop : a.Coprime b) (hm : m = a * b)
    (hw1 : 0 < w) (hw : w * (∏ r ∈ a.primeFactors, (2 * r + 1)) = a * h + ρ)
    (hD : 4 * (∏ r ∈ m.primeFactors, (2 * r + 1)) < (4 * 2 ^ m.primeFactors.card + 1) * m)
    (hb : 16 * w * (4 * 2 ^ m.primeFactors.card + 1) ^ 3 * Nat.gcd m (∏ r ∈ m.primeFactors, (2 * r + 1)) * m ^ 2 +
        8 * (∏ r ∈ b.primeFactors, (2 * r + 1)) * ρ * (4 * 2 ^ m.primeFactors.card + 1) * m *
          ((4 * 2 ^ m.primeFactors.card + 1) * m - 4 * (∏ r ∈ m.primeFactors, (2 * r + 1))) ≤
      a * ((4 * 2 ^ m.primeFactors.card + 1) * m - 4 * (∏ r ∈ m.primeFactors, (2 * r + 1))) ^ 2)
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (∏ r ∈ m.primeFactors, (2 * r + 1)) * (2 * p + 1) * (2 * q + 1) ≠
      (4 * 2 ^ m.primeFactors.card + 1) * m * p * q := by
  have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; omega)
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; omega)
  have hFm : (∏ r ∈ m.primeFactors, (2 * r + 1)) =
      (∏ r ∈ a.primeFactors, (2 * r + 1)) * (∏ r ∈ b.primeFactors, (2 * r + 1)) := by
    rw [hm, Nat.Coprime.primeFactors_mul hcop, Finset.prod_union hcop.disjoint_primeFactors]
  intro hsol
  have key : ∀ p q : ℕ, 1 ≤ p → p ≤ q →
      (∏ r ∈ m.primeFactors, (2 * r + 1)) * (2 * p + 1) * (2 * q + 1) =
        (4 * 2 ^ m.primeFactors.card + 1) * m * p * q → False := by
    intro p q hp hpq hs
    have E := sol_eq _ _ _ _ _ hD hs
    refine family8_core m a b _ _ (4 * 2 ^ m.primeFactors.card + 1) _
      (Nat.gcd m (∏ r ∈ m.primeFactors, (2 * r + 1))) w h ρ (2 * p + 1) (2 * q + 1) hm ha hb0
      (by positivity) hw1 hw (by rw [hFm]) ?_ (by omega) (by omega) E hb
    rw [← hFm]; omega
  rcases le_total p q with hpq | hqp
  · exact key p q hp hpq hsol
  · exact key q p hq hqp (by linear_combination hsol)

/-- Step OeisA245211.conjecture.R1.H2.R1.H1.R1.H1.R1.H2 outside `family0` and `family8`, with `ω(m) < 97` (`ω(n) < 99`). -/
def H1 : Prop := ∀ m p q : ℕ, let K := 4 * 2 ^ m.primeFactors.card + 1
  let F : ℕ → ℕ := fun s => ∏ r ∈ s.primeFactors, (2 * r + 1)
  4 * F m < K * m →
  (∀ a b w h ρ : ℕ, a.Coprime b → m = a * b → 0 < w → w * F a = a * h + ρ →
    a * (K * m - 4 * F m) ^ 2 < 16 * w * K ^ 3 * Nat.gcd m (F m) * m ^ 2 + 8 * F b * ρ * K * m * (K * m - 4 * F m)) →
  m.primeFactors.card < 97 → Squarefree m → 3 ≤ m.primeFactors.card →
  (∀ r ∈ m.primeFactors, 2 * 2 ^ m.primeFactors.card < r) →
  p.Prime → q.Prime → m.Coprime p → m.Coprime q → p ≠ q →
  2 * 2 ^ m.primeFactors.card < p → 2 * 2 ^ m.primeFactors.card < q →
  (Even m.primeFactors.card → p % 3 = 2 ∧ q % 3 = 2 ∧ ∀ r ∈ m.primeFactors, r % 3 = 2) →
  ¬ m.Coprime (F m) →
  Odd m.primeFactors.card → (∀ s k : ℕ, s.Prime → 0 < k → m.primeFactors.card + 2 ≠ s ^ k) →
  63 ≤ m.primeFactors.card →
  ¬ ((∀ r ∈ m.primeFactors, 4 * K < r) ∧
    4 * (K + 2) * (F m) + m ≤ (K * K + K) * m ∧
    2 * K * (K + 1) * Nat.gcd m (F m) < m) →
  (F m) * (2 * p + 1) * (2 * q + 1) ≠
    K * m * p * q

/-- Step OeisA245211.conjecture.R1.H2.R1.H1.R1.H1.R1.H2 outside `family0` and `family8`, with `ω(m) ≥ 97` (`ω(n) ≥ 99`). -/
def H2 : Prop := ∀ m p q : ℕ, let K := 4 * 2 ^ m.primeFactors.card + 1
  let F : ℕ → ℕ := fun s => ∏ r ∈ s.primeFactors, (2 * r + 1)
  4 * F m < K * m →
  (∀ a b w h ρ : ℕ, a.Coprime b → m = a * b → 0 < w → w * F a = a * h + ρ →
    a * (K * m - 4 * F m) ^ 2 < 16 * w * K ^ 3 * Nat.gcd m (F m) * m ^ 2 + 8 * F b * ρ * K * m * (K * m - 4 * F m)) →
  97 ≤ m.primeFactors.card → Squarefree m → 3 ≤ m.primeFactors.card →
  (∀ r ∈ m.primeFactors, 2 * 2 ^ m.primeFactors.card < r) →
  p.Prime → q.Prime → m.Coprime p → m.Coprime q → p ≠ q →
  2 * 2 ^ m.primeFactors.card < p → 2 * 2 ^ m.primeFactors.card < q →
  (Even m.primeFactors.card → p % 3 = 2 ∧ q % 3 = 2 ∧ ∀ r ∈ m.primeFactors, r % 3 = 2) →
  ¬ m.Coprime (F m) →
  Odd m.primeFactors.card → (∀ s k : ℕ, s.Prime → 0 < k → m.primeFactors.card + 2 ≠ s ^ k) →
  63 ≤ m.primeFactors.card →
  ¬ ((∀ r ∈ m.primeFactors, 4 * K < r) ∧
    4 * (K + 2) * (F m) + m ≤ (K * K + K) * m ∧
    2 * K * (K + 1) * Nat.gcd m (F m) < m) →
  (F m) * (2 * p + 1) * (2 * q + 1) ≠
    K * m * p * q

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 m p q
  by_cases h0 : 4 * (∏ r ∈ m.primeFactors, (2 * r + 1)) < (4 * 2 ^ m.primeFactors.card + 1) * m
  swap
  · push Not at h0
    intro hsq hcard hrm hp hq
    intros
    exact no_family0 m p q h0 hp.one_lt.le hq.one_lt.le
  by_cases h8 : (∀ a b w h ρ : ℕ, a.Coprime b → m = a * b → 0 < w → w * (∏ r ∈ a.primeFactors, (2 * r + 1)) = a * h + ρ →
      a * ((4 * 2 ^ m.primeFactors.card + 1) * m - 4 * (∏ r ∈ m.primeFactors, (2 * r + 1))) ^ 2 < 16 * w * (4 * 2 ^ m.primeFactors.card + 1) ^ 3 * Nat.gcd m ((∏ r ∈ m.primeFactors, (2 * r + 1))) * m ^ 2 + 8 * (∏ r ∈ b.primeFactors, (2 * r + 1)) * ρ * (4 * 2 ^ m.primeFactors.card + 1) * m * ((4 * 2 ^ m.primeFactors.card + 1) * m - 4 * (∏ r ∈ m.primeFactors, (2 * r + 1))))
  swap
  · push Not at h8
    obtain ⟨a, b, w, h, ρ, hab, hm, hw1, hw, hb⟩ := h8
    intro hsq hcard hrm hp hq
    intros
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact not_squarefree_zero hsq)
    exact no_family8 m a b w h ρ p q hm0 hab hm hw1 hw h0 hb hp.one_lt.le hq.one_lt.le
  rcases lt_or_ge m.primeFactors.card 97 with hω | hω
  · exact h1 m p q h0 h8 hω
  · exact h2 m p q h0 h8 hω

end OMA.R_OeisA245211_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1
