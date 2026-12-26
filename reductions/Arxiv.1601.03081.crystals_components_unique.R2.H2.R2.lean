import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Crystal collision reduction via successor non-divisibility and Vieta step split.

From any collision of two crystal factorizations of the same odd integer n,
Vieta descent yields two coordinate tuples (q, r, t, m) and (Q, R, T, k) with
N = n + 1 = q * m * (m + 1) = Q * k * (k + 1) and m < k. We prove inside this
reduction that:
- 4 <= Q < q <= r + 1 < m < k,
- 2 <= T < R (the larger-cofactor crystal is never in the cubic family t = 1),
- q * Q is not a square,
- m does not divide k and m does not divide k + 1,
- m is composite (not prime),
- if m and Q are coprime then gcd(m, k) > 1 and gcd(m, k + 1) > 1,
- if t = 1 then Q + 3 <= q.

The remaining collisions split into four cases:
- H1: larger cofactor k is a prime power,
- H2: smaller cofactor m is a prime power p^e with p | k + 1 or not p | Q,
- H3: cubic-vs-higher branch (t = 1) outside H1 and H2,
- H4: higher-vs-higher sparse branch (2 <= t) outside H1 and H2.
-/

open Arxiv.«1601.03081»

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R2_H2_R2

private theorem square_coordinates (q : ℕ) :
    ∀ x y : ℕ, 0 < x → x ≤ y → (x + y - 1)^2 = q * x * y →
      ∃ r t : ℕ, 0 < r ∧ 0 < t ∧
        ((x = r^2 ∧ y = q * t^2) ∨ (y = r^2 ∧ x = q * t^2)) := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y hx hxy h
    by_cases hx1 : x = 1
    · subst x
      have hy : 0 < y := by omega
      have e : y * y = q * y := by simpa [pow_two] using h
      have hyq := Nat.eq_of_mul_eq_mul_right hy e
      exact ⟨1, 1, by decide, by decide, Or.inl ⟨by simp, by simpa using hyq⟩⟩
    · let z : ℤ := ((q : ℤ) - 2) * x + 2 - y
      have hx2 : (2 : ℤ) ≤ x := by exact_mod_cast (show 2 ≤ x by omega)
      have hy : (0 : ℤ) < y := by exact_mod_cast (show 0 < y by omega)
      have hxy' : (x : ℤ) ≤ y := by exact_mod_cast hxy
      have hfix : ((x : ℤ) + y - 1)^2 = (q : ℤ) * x * y := by
        have hc := congrArg (fun n : ℕ => (n : ℤ)) h
        simpa only [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ x + y), Nat.cast_add,
          Nat.cast_one, Nat.cast_mul] using hc
      have hp : (y : ℤ) * z = ((x : ℤ) - 1)^2 := by dsimp [z]; nlinarith only [hfix]
      have hz : 0 < z := by
        by_contra! hz
        have hnon := mul_nonpos_of_nonneg_of_nonpos hy.le hz
        nlinarith only [hp, hnon, show (0 : ℤ) < ((x : ℤ) - 1)^2 by
          exact sq_pos_of_pos (by omega)]
      have hzx : z < x := by
        by_contra! hz'
        have hm := mul_le_mul_of_nonneg_right hxy' (show (0 : ℤ) ≤ (x : ℤ) by omega)
        have hn := mul_le_mul_of_nonneg_right hz' hy.le
        nlinarith only [hp, hm, hn, hx2]
      have hzcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz.le
      have hzN : 0 < z.toNat := by omega
      have hzxN : z.toNat < x := by omega
      have hnew : (z + (x : ℤ) - 1)^2 = (q : ℤ) * z * x := by dsimp [z]; nlinarith only [hfix]
      have hnewN : (z.toNat + x - 1)^2 = q * z.toNat * x := by
        rw [← Nat.cast_inj (R := ℤ)]
        simpa only [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ z.toNat + x),
          Nat.cast_add, Nat.cast_one, Nat.cast_mul, hzcast] using hnew
      obtain ⟨r, t, hr, ht, hcases⟩ := ih z.toNat hzxN x hzN hzxN.le hnewN
      have hpx : y * z.toNat = (x - 1)^2 := by
        rw [← Nat.cast_inj (R := ℤ)]
        simpa only [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ x),
          Nat.cast_one, Nat.cast_mul, hzcast] using hp
      rcases hcases with ⟨hzr, hxt⟩ | ⟨hxr, hzt⟩
      · have hrd : r^2 ∣ (x - 1)^2 := ⟨y, by simpa only [hzr, mul_comm] using hpx.symm⟩
        obtain ⟨w, hw⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hrd
        have hcancel : r^2 * y = r^2 * w^2 := by
          calc
            _ = (x - 1)^2 := by simpa only [hzr, mul_comm] using hpx
            _ = _ := by rw [hw]; ring
        have hyw : y = w^2 := Nat.eq_of_mul_eq_mul_left (pow_pos hr _) hcancel
        exact ⟨w, t, by by_contra! hh; simp [show w = 0 by omega] at hyw; omega,
          ht, Or.inr ⟨hyw, hxt⟩⟩
      · have hsumSq : (z.toNat + x - 1)^2 = (q * r * t)^2 := by
          rw [hnewN, hxr, hzt]
          ring
        have hsum : z.toNat + x - 1 = q * r * t :=
          Nat.pow_left_injective (by decide : 2 ≠ 0) hsumSq
        have hdiff : x - 1 = q * t * (r - t) := by
          have hexp : x - 1 + q * t * t = q * t * r := by
            have he : z.toNat + x - 1 = x - 1 + z.toNat := by omega
            rw [he, hzt] at hsum
            simpa only [pow_two, mul_assoc, mul_comm, mul_left_comm] using hsum
          have hle : q * t * t ≤ q * t * r := by omega
          rw [Nat.mul_sub_left_distrib]
          omega
        have hqc : 0 < q * t^2 := by rw [← hzt]; exact hzN
        have hcancel : (q * t^2) * y = (q * t^2) * (q * (r - t)^2) := by
          calc
            _ = (x - 1)^2 := by simpa only [hzt, mul_comm] using hpx
            _ = _ := by rw [hdiff]; ring
        have hyw : y = q * (r - t)^2 := Nat.eq_of_mul_eq_mul_left hqc hcancel
        exact ⟨r, r - t, hr, by by_contra! hh; simp [show r - t = 0 by omega] at hyw; omega,
          Or.inl ⟨hxr, hyw⟩⟩

private theorem crystal_coordinates {n a b : ℕ} (hc : IsCrystalWithComponents n a b) :
    ∃ q r t m : ℕ, 1 < r ∧ 0 < t ∧ 3 ≤ m ∧ Odd m ∧
      r^2 + q * t^2 = q * r * t + 1 ∧ m + 1 = 2 * r * t ∧
      n + 1 = q * m * (m + 1) ∧ n + 1 = (a + b) * m := by
  obtain ⟨ho, ha, hb, hn, q, hq⟩ := (isCrystalWithComponents_iff_sum_sq_dvd n a b).mp hc
  have habo : Odd (a * b) := hn ▸ ho
  obtain ⟨x, hx⟩ := Nat.Odd.of_mul_left habo
  obtain ⟨y, hy⟩ := Nat.Odd.of_mul_right habo
  have x0 : 0 < x := by omega
  have y0 : 0 < y := by omega
  have hnorm : (x + y + 1)^2 = q * (x + 1) * (y + 1) := by
    have he : 4 * (x + y + 1)^2 = 4 * (q * (x + 1) * (y + 1)) := by
      rw [hx, hy] at hq
      convert hq using 1 <;> ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) he
  have hshape : ∃ r t : ℕ, 0 < r ∧ 0 < t ∧
      ((x + 1 = r^2 ∧ y + 1 = q * t^2) ∨ (y + 1 = r^2 ∧ x + 1 = q * t^2)) := by
    rcases le_total x y with hxy | hyx
    · exact square_coordinates q (x + 1) (y + 1) (by omega) (by omega)
        (by convert hnorm using 2; omega)
    · obtain ⟨r, t, hr, ht, h⟩ := square_coordinates q (y + 1) (x + 1) (by omega) (by omega)
        (by
          have he : y + 1 + (x + 1) - 1 = x + y + 1 := by omega
          rw [he, hnorm]
          ring)
      exact ⟨r, t, hr, ht, h.symm⟩
  obtain ⟨r, t, hr, ht, hshape⟩ := hshape
  have hsumCoords : r^2 + q * t^2 = x + y + 1 + 1 := by
    rcases hshape with ⟨hh, hk⟩ | ⟨hh, hk⟩
    · rw [← hh, ← hk]; omega
    · rw [← hh, ← hk]; omega
  have hprodCoords : (x + 1) * (y + 1) = r^2 * (q * t^2) := by
    rcases hshape with ⟨hh, hk⟩ | ⟨hh, hk⟩
    · rw [hh, hk]
    · rw [hh, hk, mul_comm]
  have hr1 : 1 < r := by
    by_contra! h
    have he : r = 1 := by omega
    rcases hshape with ⟨hh, _⟩ | ⟨hh, _⟩ <;> simp [he] at hh <;> omega
  have hprodSum : x + y + 1 = q * r * t := by
    apply Nat.pow_left_injective (by decide : 2 ≠ 0)
    change (x + y + 1)^2 = (q * r * t)^2
    rw [hnorm, mul_assoc q, hprodCoords]
    ring
  have hrt : 2 ≤ r * t := by
    simpa using Nat.mul_le_mul (show 2 ≤ r by omega) (show 1 ≤ t by omega)
  let m := 2 * r * t - 1
  have hm : m + 1 = 2 * r * t := by
    rw [show 2 * r * t = 2 * (r * t) by ring]
    dsimp [m]
    rw [show 2 * r * t = 2 * (r * t) by ring]
    omega
  have hm3 : 3 ≤ m := by
    rw [show 2 * r * t = 2 * (r * t) by ring] at hm
    omega
  have hmo : Odd m := by
    refine ⟨r * t - 1, ?_⟩
    rw [show 2 * r * t = 2 * (r * t) by ring] at hm
    omega
  have hsum : a + b = q * (m + 1) := by
    rw [hx, hy, hm]
    calc
      _ = 2 * (x + y + 1) := by ring
      _ = _ := by rw [hprodSum]; ring
  have he : n + 1 + (a + b) = 4 * (r^2 * (q * t^2)) := by
    rw [hn, hx, hy, ← hprodCoords]
    ring
  have hN : n + 1 = q * m * (m + 1) := by
    have hsq : 4 * (r^2 * (q * t^2)) = q * (m + 1) * (m + 1) := by rw [hm]; ring
    rw [hsum, hsq] at he
    nlinarith only [he]
  exact ⟨q, r, t, m, hr1, ht, hm3, hmo, hsumCoords.trans (by rw [hprodSum]), hm, hN,
    by rw [hN, hsum]; ring⟩

private theorem pairs_eq_of_sum_prod {a b c d : ℕ} (hs : a + b = c + d) (hp : a * b = c * d) :
    ({a, b} : Finset ℕ) = {c, d} := by
  have hsZ : (a : ℤ) + b = (c : ℤ) + d := by exact_mod_cast hs
  have hpZ : (a : ℤ) * b = (c : ℤ) * d := by exact_mod_cast hp
  have hz : ((a : ℤ) - c) * ((a : ℤ) - d) = 0 := by
    calc
      _ = (a : ℤ)^2 - a * ((c : ℤ) + d) + (c : ℤ) * d := by ring
      _ = 0 := by rw [← hsZ, ← hpZ]; ring
  rcases mul_eq_zero.mp hz with hz | hz
  · have hac : a = c := by exact_mod_cast sub_eq_zero.mp hz
    subst c
    have hbd : b = d := by omega
    simp [hbd]
  · have had : a = d := by exact_mod_cast sub_eq_zero.mp hz
    subst d
    have hbc : b = c := by omega
    simp [hbc, Finset.pair_comm]

private theorem coordinate_bounds {q r t : ℕ} (hr : 1 < r) (ht : 0 < t)
    (h : r^2 + q * t^2 = q * r * t + 1) :
    t < r ∧ q ≤ r + 1 ∧ (4 ≤ q ∨ (q = 3 ∧ r = 2 ∧ t = 1)) := by
  have htr : t < r := by
    by_contra! hn
    have := Nat.mul_le_mul_left (q * t) hn
    nlinarith [Nat.mul_self_le_mul_self (show 2 ≤ r by omega)]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show t + 1 ≤ r by omega)
  have hu : q ≤ r + 1 := by
    by_contra! hn
    have ha : r ≤ t * (d + 1) + 1 := by
      nlinarith [Nat.mul_le_mul_right d (show 1 ≤ t by omega)]
    have hb := Nat.mul_le_mul (show r + 2 ≤ q by omega) (show r - 1 ≤ t * (d + 1) by omega)
    have hr' : r - 1 + 1 = r := by omega
    nlinarith [congrArg (fun x : ℕ => (r + 2) * x) hr', hd]
  refine ⟨htr, hu, ?_⟩
  by_cases hq : 4 ≤ q
  · exact Or.inl hq
  right
  have hb := Nat.mul_le_mul_right (t * (d + 1)) (show q ≤ 3 by omega)
  have hsq := sq_nonneg ((t : ℤ) - (d + 1 : ℕ))
  rw [hd] at h
  push_cast at hsq
  zify at hb h ht ⊢
  have he : (t : ℤ) * (d + 1) ≤ 1 := by nlinarith
  have hd0 : d = 0 := by nlinarith [Nat.mul_le_mul_right d (show 1 ≤ t by omega)]
  subst d
  norm_num at *
  obtain rfl : t = 1 := by omega
  norm_num at *
  subst r
  norm_num at *
  omega

private theorem nonsquare_product {q Q m k : ℕ} (hpos : 0 < Q) (hQ : Q < q) (hu : q ≤ m + 1)
    (h : q * m * (m + 1) = Q * k * (k + 1)) : ¬ IsSquare (q * Q) := by
  rintro ⟨s, hs⟩
  let A := q * (2 * m + 1)
  let B := s * (2 * k + 1)
  have he : A^2 + q * Q = B^2 + q * q := by
    dsimp [A, B]
    nlinarith only [congrArg (fun x : ℕ => 4 * q * x) h,
      congrArg (fun x : ℕ => x * (2 * k + 1)^2) hs]
  have hlt : B < A := by
    by_contra! hn
    have := Nat.pow_le_pow_left hn 2
    have := Nat.mul_lt_mul_of_pos_left hQ (by omega : 0 < q)
    nlinarith
  have hg : A ≤ A^2 - B^2 := by
    have := Nat.mul_le_mul_left A (show B + 1 ≤ A by omega)
    have := Nat.mul_le_mul_right B hlt.le
    nlinarith [Nat.sub_add_cancel (Nat.pow_le_pow_left hlt.le 2)]
  have hsmall : q * q ≤ A := Nat.mul_le_mul_left _ (by omega)
  have : 0 < q * Q := Nat.mul_pos (by omega) hpos
  omega

private theorem cofactor_not_dvd {m k q Q : ℕ} (hm : 3 ≤ m) (hmk : m < k)
    (hq : 0 < q) (hqb : 2 * q ≤ m + 3)
    (h : q * m * (m + 1) = Q * k * (k + 1)) : ¬ m ∣ k := by
  rintro ⟨j, hj⟩
  have hj2 : 2 ≤ j := by
    by_contra! hj2
    interval_cases j <;> simp_all
  have he : q * (m + 1) = (k + 1) * (Q * j) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < m)
    calc
      m * (q * (m + 1)) = q * m * (m + 1) := by ring
      _ = Q * k * (k + 1) := h
      _ = _ := by rw [hj]; ring
  have hd : k + 1 ∣ (j - 1) * q := by
    have hmul : k + 1 ∣ q * (m + 1) * j := by rw [he]; exact (dvd_mul_right (k + 1) (Q * j)).mul_right j
    have hid : q * (m + 1) * j = (j - 1) * q + (k + 1) * q := by
      have hsub : j - 1 + 1 = j := by omega
      nlinarith only [congrArg (fun v : ℕ => v * q) hsub,
        congrArg (fun v : ℕ => v * q) hj]
    rw [hid] at hmul
    exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr hmul
  have hsmall : (j - 1) * q < k + 1 := calc
    (j - 1) * q ≤ j * m := Nat.mul_le_mul (by omega) (by omega)
    _ < k + 1 := by rw [hj, Nat.mul_comm j m]; omega
  exact (Nat.not_dvd_of_pos_of_lt (mul_pos (by omega) hq) hsmall) hd

private theorem cofactor_not_dvd_succ {r t m k q Q : ℕ}
    (hr : 1 < r) (ht : 0 < t) (hQ : 4 ≤ Q) (hq : q ≤ r + 1)
    (hm : m + 1 = 2 * r * t) (hmo : Odd m) (hko : Odd k)
    (h : q * m * (m + 1) = Q * k * (k + 1)) : ¬ m ∣ k + 1 := by
  intro hdiv
  have h2k : 2 ∣ k + 1 := by
    obtain ⟨u, hu⟩ := hko
    exact ⟨u + 1, by omega⟩
  have hcop : Nat.Coprime 2 m :=
    Nat.prime_two.coprime_iff_not_dvd.mpr hmo.not_two_dvd_nat
  have h2m : 2 * m ∣ k + 1 := hcop.mul_dvd_of_dvd_of_dvd h2k hdiv
  obtain ⟨c, hc⟩ := h2m
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · simp at hc
    · exact hpos
  have hmpos : 0 < m := by
    have : 2 ≤ r * t := by nlinarith only [hr, ht]
    have hm' : m + 1 = 2 * (r * t) := by rw [hm]; ring
    omega
  have hcancel : q * (m + 1) = 2 * c * Q * k := by
    apply Nat.eq_of_mul_eq_mul_left hmpos
    calc
      m * (q * (m + 1)) = q * m * (m + 1) := by ring
      _ = Q * k * (k + 1) := h
      _ = m * (2 * c * Q * k) := by rw [hc]; ring
  have hZ : (q : ℤ) * ((m : ℤ) + 1) = 2 * (c : ℤ) * (Q : ℤ) * (2 * (c : ℤ) * (m : ℤ) - 1) := by
    have hkZ : (k : ℤ) = 2 * (c : ℤ) * (m : ℤ) - 1 := by
      have : (k : ℤ) + 1 = 2 * (m : ℤ) * (c : ℤ) := by exact_mod_cast hc
      linarith only [this]
    have hcZ : (q : ℤ) * ((m : ℤ) + 1) = 2 * (c : ℤ) * (Q : ℤ) * (k : ℤ) := by exact_mod_cast hcancel
    rw [hkZ] at hcZ
    exact hcZ
  set L : ℤ := 4 * (c : ℤ)^2 * (Q : ℤ) - (q : ℤ) with hL_def
  have hLid : L * ((m : ℤ) + 1) = 4 * (c : ℤ)^2 * (Q : ℤ) + 2 * (c : ℤ) * (Q : ℤ) := by
    dsimp [L]
    linear_combination -hZ
  have hcZ : (1 : ℤ) ≤ c := by exact_mod_cast hcpos
  have hQZ : (4 : ℤ) ≤ Q := by exact_mod_cast hQ
  have hrZ : (2 : ℤ) ≤ r := by exact_mod_cast hr
  have htZ : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have hqZ : (q : ℤ) ≤ (r : ℤ) + 1 := by exact_mod_cast hq
  have hmZ : (m : ℤ) + 1 = 2 * (r : ℤ) * (t : ℤ) := by exact_mod_cast hm
  have hLpos : 1 ≤ L := by
    have hrhs : (0 : ℤ) < 4 * (c : ℤ)^2 * (Q : ℤ) + 2 * (c : ℤ) * (Q : ℤ) := by positivity
    have hmp : (0 : ℤ) < (m : ℤ) + 1 := by positivity
    by_contra! hle
    have hnp := mul_nonpos_of_nonpos_of_nonneg (show L ≤ 0 by omega) hmp.le
    linarith only [hLid, hrhs, hnp]
  have h2c : 2 * (c : ℤ) * (Q : ℤ) ≤ 2 * (c : ℤ)^2 * (Q : ℤ) := by
    have : (c : ℤ) ≤ (c : ℤ)^2 := by nlinarith only [hcZ]
    nlinarith only [this, hQZ]
  have hineq : L * (2 * (m : ℤ) - 1) ≤ 3 * (q : ℤ) := by
    have h1 : 2 * L * ((m : ℤ) + 1) ≤ 3 * (4 * (c : ℤ)^2 * (Q : ℤ)) := by
      nlinarith only [hLid, h2c]
    have h2 : 4 * (c : ℤ)^2 * (Q : ℤ) = (q : ℤ) + L := by dsimp [L]; ring
    nlinarith only [h1, h2]
  by_cases ht2 : 2 ≤ t
  · have ht2Z : (2 : ℤ) ≤ t := by exact_mod_cast ht2
    have hmb : 4 * (r : ℤ) ≤ (m : ℤ) + 1 := by nlinarith only [hmZ, hrZ, ht2Z]
    have hlb : 8 * (r : ℤ) - 3 ≤ L * (2 * (m : ℤ) - 1) := by
      nlinarith only [hmb, hLpos, hrZ]
    linarith only [hlb, hineq, hqZ, hrZ]
  · have ht1 : t = 1 := by omega
    have hm2r : (m : ℤ) + 1 = 2 * (r : ℤ) := by rw [ht1] at hm; exact_mod_cast (by simpa using hm : m + 1 = 2 * r)
    by_cases hL2 : 2 ≤ L
    · have hlb : 2 * (4 * (r : ℤ) - 3) ≤ L * (2 * (m : ℤ) - 1) := by
        nlinarith only [hm2r, hL2, hrZ]
      linarith only [hlb, hineq, hqZ, hrZ]
    · have hL1 : L = 1 := by omega
      have hqeq : (q : ℤ) + 1 = 4 * (c : ℤ)^2 * (Q : ℤ) := by
        linarith only [hL1, hL_def]
      have hreq : 2 * (r : ℤ) = 4 * (c : ℤ)^2 * (Q : ℤ) + 2 * (c : ℤ) * (Q : ℤ) := by
        rw [hL1, one_mul, hm2r] at hLid
        exact hLid
      have hbig : 8 ≤ 4 * (c : ℤ)^2 * (Q : ℤ) - 2 * (c : ℤ) * (Q : ℤ) := by
        have hfact : 4 * (c : ℤ)^2 * (Q : ℤ) - 2 * (c : ℤ) * (Q : ℤ) =
            2 * ((c : ℤ) * (Q : ℤ)) * (2 * (c : ℤ) - 1) := by ring
        have hcQ : (4 : ℤ) ≤ (c : ℤ) * (Q : ℤ) := by nlinarith only [hcZ, hQZ]
        have h2c1 : (1 : ℤ) ≤ 2 * (c : ℤ) - 1 := by omega
        rw [hfact]
        nlinarith only [hcQ, h2c1]
      linarith only [hqeq, hreq, hqZ, hbig]

private theorem smaller_cofactor_not_prime {m k q Q : ℕ}
    (hQpos : 0 < Q) (hQm : Q < m) (hnd1 : ¬ m ∣ k) (hnd2 : ¬ m ∣ k + 1)
    (h : q * m * (m + 1) = Q * k * (k + 1)) : ¬ m.Prime := by
  intro hmp
  have hd : m ∣ Q * k * (k + 1) := ⟨q * (m + 1), by rw [← h]; ring⟩
  rcases hmp.dvd_mul.mp hd with hQk | hk1
  · rcases hmp.dvd_mul.mp hQk with hQ | hk
    · exact absurd (Nat.le_of_dvd hQpos hQ) (by omega)
    · exact hnd1 hk
  · exact hnd2 hk1

private theorem larger_t_ge_two {r t R T q Q m k : ℕ}
    (hR : 1 < R) (ht : 0 < t) (hQq : Q < q) (hq : q ≤ r + 1)
    (hC : R^2 + Q * T^2 = Q * R * T + 1) (hm : m + 1 = 2 * r * t)
    (hk : k + 1 = 2 * R * T) (hmk : m < k) : 2 ≤ T := by
  by_contra! hT
  have hT1 : T = 1 := by
    by_contra hne
    have hT0 : T = 0 := by omega
    rw [hT0] at hk
    omega
  rw [hT1] at hC hk
  have hQeq : Q = R + 1 := by
    have hZ : (R : ℤ)^2 + (Q : ℤ) = (Q : ℤ) * (R : ℤ) + 1 := by exact_mod_cast (by simpa using hC : R^2 + Q = Q * R + 1)
    have hfac : ((R : ℤ) - 1) * ((Q : ℤ) - (R : ℤ) - 1) = 0 := by nlinarith only [hZ]
    rcases mul_eq_zero.mp hfac with h1 | h2 <;> omega
  have hRr : R < r := by omega
  have hle : 2 * r ≤ 2 * r * t := by simpa using Nat.mul_le_mul_left (2 * r) ht
  simp only [mul_one] at hk
  omega

private theorem cubic_gap_ge_three {r m k q Q : ℕ}
    (hr : 1 < r) (hQ : 4 ≤ Q) (hQq : Q < q) (hq : q = r + 1)
    (hm : m = 2 * r - 1) (h : q * m * (m + 1) = Q * k * (k + 1)) : Q + 3 ≤ q := by
  have hm1 : m + 1 = 2 * r := by omega
  by_contra! hlt
  have hcases : Q = r ∨ Q = r - 1 := by omega
  rcases hcases with hQr | hQr
  · have heq : 2 * (r + 1) * (2 * r - 1) = k * (k + 1) := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < r)
      calc
        r * (2 * (r + 1) * (2 * r - 1)) = (r + 1) * (2 * r - 1) * (2 * r) := by ring
        _ = q * m * (m + 1) := by rw [hq, hm1, hm]
        _ = r * k * (k + 1) := by rw [← hQr]; exact h
        _ = r * (k * (k + 1)) := by ring
    have heqZ : 4 * (r : ℤ)^2 + 2 * (r : ℤ) - 2 = (k : ℤ) * ((k : ℤ) + 1) := by
      have : 2 * ((r : ℤ) + 1) * (2 * (r : ℤ) - 1) = (k : ℤ) * ((k : ℤ) + 1) := by
        zify [show 1 ≤ 2 * r by omega] at heq
        exact heq
      linear_combination this
    by_cases hk2r : k < 2 * r
    · have hkZ : (k : ℤ) ≤ 2 * (r : ℤ) - 1 := by omega
      have hk0 : (0 : ℤ) ≤ k := by positivity
      have h1 : (k : ℤ) * ((k : ℤ) + 1) ≤ (2 * (r : ℤ) - 1) * (2 * (r : ℤ)) := by nlinarith only [hkZ, hk0]
      have hrZ : (2 : ℤ) ≤ r := by exact_mod_cast hr
      nlinarith only [heqZ, h1, hrZ]
    · have hkZ : 2 * (r : ℤ) ≤ (k : ℤ) := by exact_mod_cast (show 2 * r ≤ k by omega)
      have hrZ : (2 : ℤ) ≤ r := by exact_mod_cast hr
      have h1 : (2 * (r : ℤ)) * (2 * (r : ℤ) + 1) ≤ (k : ℤ) * ((k : ℤ) + 1) := by nlinarith only [hkZ, hrZ]
      nlinarith only [heqZ, h1]
  · have hQ4 : 4 ≤ r - 1 := by omega
    have hdivZ : ((r : ℤ) - 1) ∣ 4 := by
      have hZ : ((r : ℤ) + 1) * (2 * (r : ℤ) - 1) * (2 * (r : ℤ)) =
          ((r : ℤ) - 1) * (k : ℤ) * ((k : ℤ) + 1) := by
        rw [hq, hm1, hm, hQr] at h
        zify [show 1 ≤ 2 * r by omega, show 1 ≤ r by omega] at h
        exact h
      refine ⟨(k : ℤ) * ((k : ℤ) + 1) - (4 * (r : ℤ)^2 + 6 * (r : ℤ) + 4), ?_⟩
      linear_combination hZ
    have hdivN : r - 1 ∣ 4 := by
      rw [← Int.ofNat_dvd, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      exact hdivZ
    have hle4 : r - 1 ≤ 4 := Nat.le_of_dvd (by decide) hdivN
    have hr5 : r = 5 := by omega
    rw [hq, hm1, hm, hQr, hr5] at h
    norm_num at h
    have hkk : k * (k + 1) = 135 := by nlinarith only [h]
    by_cases hk11 : k ≤ 11
    · nlinarith only [hk11, hkk]
    · have hk12 : 12 ≤ k := by omega
      nlinarith only [hk12, hkk]

private theorem coprime_Q_forces_both_gcds {m k q Q : ℕ}
    (hm : 3 ≤ m) (hnd1 : ¬ m ∣ k) (hnd2 : ¬ m ∣ k + 1)
    (h : q * m * (m + 1) = Q * k * (k + 1)) (hcop : Nat.Coprime m Q) :
    1 < Nat.gcd m k ∧ 1 < Nat.gcd m (k + 1) := by
  have hd : m ∣ k * (k + 1) := by
    have h1 : m ∣ Q * (k * (k + 1)) := ⟨q * (m + 1), by rw [← mul_assoc, ← h]; ring⟩
    exact hcop.dvd_of_dvd_mul_left h1
  constructor
  · by_contra! hle
    have hpos : 0 < Nat.gcd m k := Nat.gcd_pos_of_pos_left k (by omega)
    have hc : Nat.Coprime m k := by unfold Nat.Coprime; omega
    exact hnd2 (hc.dvd_of_dvd_mul_left hd)
  · by_contra! hle
    have hpos : 0 < Nat.gcd m (k + 1) := Nat.gcd_pos_of_pos_left (k + 1) (by omega)
    have hc : Nat.Coprime m (k + 1) := by unfold Nat.Coprime; omega
    exact hnd1 (hc.dvd_of_dvd_mul_right hd)

/-- Larger cofactor k is a prime power. -/
def H1 : Prop :=
  ∀ N q r t m Q R T k : ℕ,
    1 < r → 0 < t → t < r → 2 < R → 1 < T → T < R →
    r^2 + q * t^2 = q * r * t + 1 → R^2 + Q * T^2 = Q * R * T + 1 →
    m + 1 = 2 * r * t → k + 1 = 2 * R * T →
    4 ≤ Q → Q < q → q ≤ r + 1 → 3 ≤ m → m < k →
    N = q * m * (m + 1) → N = Q * k * (k + 1) →
    ¬ IsSquare (q * Q) → ¬ m ∣ k → ¬ m ∣ k + 1 → ¬ m.Prime →
    (∃ p e : ℕ, p.Prime ∧ k = p ^ e) → False

/-- Smaller cofactor m is a prime power p^e with p dividing k + 1 or not dividing Q. -/
def H2 : Prop :=
  ∀ N q r t m Q R T k : ℕ,
    1 < r → 0 < t → t < r → 2 < R → 1 < T → T < R →
    r^2 + q * t^2 = q * r * t + 1 → R^2 + Q * T^2 = Q * R * T + 1 →
    m + 1 = 2 * r * t → k + 1 = 2 * R * T →
    4 ≤ Q → Q < q → q ≤ r + 1 → 3 ≤ m → m < k →
    N = q * m * (m + 1) → N = Q * k * (k + 1) →
    ¬ IsSquare (q * Q) → ¬ m ∣ k → ¬ m ∣ k + 1 → ¬ m.Prime →
    (∃ p e : ℕ, p.Prime ∧ m = p ^ e ∧ (p ∣ k + 1 ∨ ¬ p ∣ Q)) → False

/-- Cubic-vs-higher branch (t = 1) with non-prime-power cofactors. -/
def H3 : Prop :=
  ∀ N q r m Q R T k : ℕ,
    2 < r → 2 < R → 1 < T → T < R →
    q = r + 1 → R^2 + Q * T^2 = Q * R * T + 1 →
    m = 2 * r - 1 → k + 1 = 2 * R * T →
    4 ≤ Q → Q + 3 ≤ q → m < k →
    N = q * m * (m + 1) → N = Q * k * (k + 1) →
    ¬ IsSquare (q * Q) → ¬ m ∣ k → ¬ m ∣ k + 1 → ¬ m.Prime →
    (Nat.Coprime m Q → 1 < Nat.gcd m k ∧ 1 < Nat.gcd m (k + 1)) →
    (¬ ∃ p e : ℕ, p.Prime ∧ k = p ^ e) →
    (¬ ∃ p e : ℕ, p.Prime ∧ m = p ^ e ∧ (p ∣ k + 1 ∨ ¬ p ∣ Q)) → False

/-- Higher-vs-higher sparse branch (2 <= t) with non-prime-power cofactors. -/
def H4 : Prop :=
  ∀ N q r t m Q R T k : ℕ,
    2 < r → 2 ≤ t → t < r → 2 < R → 1 < T → T < R →
    r^2 + q * t^2 = q * r * t + 1 → R^2 + Q * T^2 = Q * R * T + 1 →
    m + 1 = 2 * r * t → k + 1 = 2 * R * T →
    4 ≤ Q → Q < q → q ≤ r + 1 → 3 ≤ m → m < k →
    N = q * m * (m + 1) → N = Q * k * (k + 1) →
    ¬ IsSquare (q * Q) → ¬ m ∣ k → ¬ m ∣ k + 1 → ¬ m.Prime →
    (Nat.Coprime m Q → 1 < Nat.gcd m k ∧ 1 < Nat.gcd m (k + 1)) →
    (¬ ∃ p e : ℕ, p.Prime ∧ k = p ^ e) →
    (¬ ∃ p e : ℕ, p.Prime ∧ m = p ^ e ∧ (p ∣ k + 1 ∨ ¬ p ∣ Q)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_1601_03081_crystals_components_unique_R2.H2 := by
  intro h1 h2 h3 h4 n a b c d hab hcd _
  have ordered_collision :
      ∀ {N q r t m Q R T k : ℕ},
        1 < r → 0 < t → 1 < R → 0 < T → Odd m → Odd k →
        r^2 + q * t^2 = q * r * t + 1 → R^2 + Q * T^2 = Q * R * T + 1 →
        m + 1 = 2 * r * t → k + 1 = 2 * R * T →
        3 ≤ m → m < k → N = q * m * (m + 1) → N = Q * k * (k + 1) → False := by
    intro N q r t m Q R T k hr ht hR hT hmo hko hc hC hm hk hm3 hmk hN hN'
    obtain ⟨htr, hqle, _⟩ := coordinate_bounds hr ht hc
    obtain ⟨hTR, _, hQcases⟩ := coordinate_bounds hR hT hC
    have hQ4 : 4 ≤ Q := by
      rcases hQcases with hQ4 | ⟨rfl, rfl, rfl⟩
      · exact hQ4
      · omega
    have heqN : q * m * (m + 1) = Q * k * (k + 1) := hN.symm.trans hN'
    have hQq : Q < q := by
      by_contra! hle
      have h1' := Nat.mul_le_mul_right (m * (m + 1)) hle
      have h2' := Nat.mul_lt_mul_of_pos_left
        (show m * (m + 1) < k * (k + 1) by gcongr) (by omega : 0 < Q)
      nlinarith only [heqN, h1', h2']
    have hT2 : 2 ≤ T := larger_t_ge_two hR ht hQq hqle hC hm hk hmk
    have hR2 : 2 < R := by omega
    have hmr : 2 * r ≤ 2 * r * t := by simpa using Nat.mul_le_mul_left (2 * r) ht
    have hqm : q ≤ m + 1 := by omega
    have hnsq : ¬ IsSquare (q * Q) := nonsquare_product (by omega) hQq hqm heqN
    have hnd1 : ¬ m ∣ k := cofactor_not_dvd hm3 hmk (by omega) (by omega) heqN
    have hnd2 : ¬ m ∣ k + 1 := cofactor_not_dvd_succ hr ht hQ4 hqle hm hmo hko heqN
    have hQm : Q < m := by omega
    have hnp : ¬ m.Prime := smaller_cofactor_not_prime (by omega) hQm hnd1 hnd2 heqN
    have hcop : Nat.Coprime m Q → 1 < Nat.gcd m k ∧ 1 < Nat.gcd m (k + 1) :=
      coprime_Q_forces_both_gcds hm3 hnd1 hnd2 heqN
    by_cases hkpp : ∃ p e : ℕ, p.Prime ∧ k = p ^ e
    · exact h1 N q r t m Q R T k hr ht htr hR2 (by omega) hTR hc hC hm hk hQ4 hQq hqle hm3 hmk
        hN hN' hnsq hnd1 hnd2 hnp hkpp
    by_cases hmpp : ∃ p e : ℕ, p.Prime ∧ m = p ^ e ∧ (p ∣ k + 1 ∨ ¬ p ∣ Q)
    · exact h2 N q r t m Q R T k hr ht htr hR2 (by omega) hTR hc hC hm hk hQ4 hQq hqle hm3 hmk
        hN hN' hnsq hnd1 hnd2 hnp hmpp
    by_cases ht1 : t = 1
    · subst ht1
      have hqr : q = r + 1 := by
        have hZ : (r : ℤ)^2 + (q : ℤ) = (q : ℤ) * (r : ℤ) + 1 := by
          exact_mod_cast (by simpa using hc : r^2 + q = q * r + 1)
        have hfac : ((r : ℤ) - 1) * ((q : ℤ) - (r : ℤ) - 1) = 0 := by nlinarith only [hZ]
        rcases mul_eq_zero.mp hfac with ha | hb <;> omega
      have hm2r : m = 2 * r - 1 := by simp only [mul_one] at hm; omega
      have hgap : Q + 3 ≤ q := cubic_gap_ge_three hr hQ4 hQq hqr hm2r heqN
      have hr2 : 2 < r := by omega
      exact h3 N q r m Q R T k hr2 hR2 (by omega) hTR hqr hC hm2r hk hQ4 hgap hmk
        hN hN' hnsq hnd1 hnd2 hnp hcop hkpp hmpp
    · have ht2 : 2 ≤ t := by omega
      have hr2 : 2 < r := by omega
      exact h4 N q r t m Q R T k hr2 ht2 htr hR2 (by omega) hTR hc hC hm hk hQ4 hQq hqle hm3 hmk
        hN hN' hnsq hnd1 hnd2 hnp hcop hkpp hmpp
  by_contra hne
  obtain ⟨_, ha, hb, habn, _⟩ := (isCrystalWithComponents_iff_sum_sq_dvd n a b).mp hab
  obtain ⟨_, hc, hd, hcdn, _⟩ := (isCrystalWithComponents_iff_sum_sq_dvd n c d).mp hcd
  obtain ⟨q, r, t, m, hr, ht, hm3, hmo, hcrt, hm, hN, hs⟩ := crystal_coordinates hab
  obtain ⟨Q, R, T, k, hR, hT, hk3, hko, hCRT, hk, hN', hs'⟩ := crystal_coordinates hcd
  rcases lt_trichotomy m k with hlt | he | hgt
  · exact ordered_collision hr ht hR hT hmo hko hcrt hCRT hm hk hm3 hlt hN hN'
  · subst k
    exact hne (pairs_eq_of_sum_prod
      (Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) (hs.symm.trans hs'))
      (habn.symm.trans hcdn))
  · exact ordered_collision hR hT hr ht hko hmo hCRT hcrt hk hm hk3 hgt hN' hN

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R2_H2_R2
