import OMAReductions.R_mo_191889_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Cofactor tail (k >= 1097) and elimination of five-prime squarefree norms

We exclude the next six cofactors (1097, 1129, 1153, 1193, 1201, 1217) using
the bit-parallel Gaussian grid sieve from the parent reduction, reducing the
norm bound from 13690944693 to 12610238874. For b <= 12610238874, six or more
primes congruent to 1 mod 8 exceed the bound (17*41*73*89*97*113 > 12610238874),
and five distinct primes yield 123 four-prime divisors d = p1*p2*p3*p4, each
with d^3 > 2 * 1325648472^2. Lattice reduction in five kernel chunks eliminates
all omega(b) = 5 candidates, establishing b.primeFactors.card <= 4 for all
remaining cases.

The remaining tail splits into four disjoint hypotheses (all with omega(b) <= 4):
- H1: 1241 <= k <= 1433 (b <= 12610238874)
- H2: 1481 <= k <= 1697 (b <= 11208163615)
- H3: 1721 <= k <= 2129 (b <= 10140294951)
- H4: 2137 <= k (b <= 8777445730)
-/

namespace OMA.R_mo_191889_R1_H3_R1_H2_R1_H4_R1

/-- Cofactors 1241 through 1433 with at most four prime factors of b. -/
def H1 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 12610238874 → b.primeFactors.card ≤ 4 →
    Squarefree b → (∀ p ∈ b.primeFactors, p % 8 = 1) → 1241 ≤ k → k ≤ 1433 →
    (∀ p ∈ k.primeFactors, p % 8 = 1) →
    (b % 16 = 1 ∧ (b ^ 3 * k ^ 2) % 5 ∈ [1, 2] ∧ (b ^ 3 * k ^ 2) % 13 ∈ [1, 2, 3, 4, 5, 6, 9, 10, 12] ∧
      (b ^ 3 * k ^ 2) % 29 ∈ [1, 2, 3, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a ^ 2 + d ^ 2 = c ^ 2 ∧ a * d = 4 * (b : ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x ^ 4 + y ^ 4 = b ^ 3 * k ^ 2 → b ^ 3 * k ^ 2 < 3088257489493360278725196965477359217 → False

/-- Cofactors 1481 through 1697 with at most four prime factors of b. -/
def H2 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 11208163615 → b.primeFactors.card ≤ 4 →
    Squarefree b → (∀ p ∈ b.primeFactors, p % 8 = 1) → 1481 ≤ k → k ≤ 1697 →
    (∀ p ∈ k.primeFactors, p % 8 = 1) →
    (b % 16 = 1 ∧ (b ^ 3 * k ^ 2) % 5 ∈ [1, 2] ∧ (b ^ 3 * k ^ 2) % 13 ∈ [1, 2, 3, 4, 5, 6, 9, 10, 12] ∧
      (b ^ 3 * k ^ 2) % 29 ∈ [1, 2, 3, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a ^ 2 + d ^ 2 = c ^ 2 ∧ a * d = 4 * (b : ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x ^ 4 + y ^ 4 = b ^ 3 * k ^ 2 → b ^ 3 * k ^ 2 < 3088257489493360278725196965477359217 → False

/-- Cofactors 1721 through 2129 with at most four prime factors of b. -/
def H3 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 10140294951 → b.primeFactors.card ≤ 4 →
    Squarefree b → (∀ p ∈ b.primeFactors, p % 8 = 1) → 1721 ≤ k → k ≤ 2129 →
    (∀ p ∈ k.primeFactors, p % 8 = 1) →
    (b % 16 = 1 ∧ (b ^ 3 * k ^ 2) % 5 ∈ [1, 2] ∧ (b ^ 3 * k ^ 2) % 13 ∈ [1, 2, 3, 4, 5, 6, 9, 10, 12] ∧
      (b ^ 3 * k ^ 2) % 29 ∈ [1, 2, 3, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a ^ 2 + d ^ 2 = c ^ 2 ∧ a * d = 4 * (b : ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x ^ 4 + y ^ 4 = b ^ 3 * k ^ 2 → b ^ 3 * k ^ 2 < 3088257489493360278725196965477359217 → False

/-- Remaining cofactors at least 2137 with at most four prime factors of b. -/
def H4 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 8777445730 → b.primeFactors.card ≤ 4 →
    Squarefree b → (∀ p ∈ b.primeFactors, p % 8 = 1) → 2137 ≤ k →
    (∀ p ∈ k.primeFactors, p % 8 = 1) →
    (b % 16 = 1 ∧ (b ^ 3 * k ^ 2) % 5 ∈ [1, 2] ∧ (b ^ 3 * k ^ 2) % 13 ∈ [1, 2, 3, 4, 5, 6, 9, 10, 12] ∧
      (b ^ 3 * k ^ 2) % 29 ∈ [1, 2, 3, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a ^ 2 + d ^ 2 = c ^ 2 ∧ a * d = 4 * (b : ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x ^ 4 + y ^ 4 = b ^ 3 * k ^ 2 → b ^ 3 * k ^ 2 < 3088257489493360278725196965477359217 → False

section LatticeTools

/-- A divisor M of x^4 + y^4 for coprime x, y yields a slope t mod M with M | t^4 + 1. -/
theorem fourth_root_slope {M x y : ℕ} (pos : 0 < M) (cop : x.Coprime y) (div : M ∣ x ^ 4 + y ^ 4) :
    ∃ t : ℕ, t < M ∧ M ∣ t ^ 4 + 1 ∧ x ≡ t * y [MOD M] := by
  have : NeZero M := ⟨pos.ne'⟩
  have yc : y.Coprime M := by
    apply Nat.coprime_of_dvd
    intro p hp hy hM
    have hsum : p ∣ x ^ 4 + y ^ 4 := hM.trans div
    have hxp : p ∣ x ^ 4 := (Nat.dvd_add_iff_left (dvd_pow hy (by decide : 4 ≠ 0))).mpr hsum
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt (hp.dvd_of_dvd_pow hxp) hy) cop
  let v := (x : ZMod M) * (y : ZMod M)⁻¹
  have hi : (y : ZMod M) * (y : ZMod M)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one y yc
  have hv : v * (y : ZMod M) = x := by
    dsimp only [v]
    rw [mul_assoc, mul_comm _ (y : ZMod M), hi, mul_one]
  have hz : (x : ZMod M) ^ 4 + (y : ZMod M) ^ 4 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr div
  have hzero : v ^ 4 + 1 = 0 := by
    have e := congrArg (fun t : ZMod M => t * ((y : ZMod M)⁻¹) ^ 4) hz
    rw [add_mul, ← mul_pow, ← mul_pow, hi, one_pow, zero_mul] at e
    exact e
  refine ⟨v.val, ZMod.val_lt v, (ZMod.natCast_eq_zero_iff _ _).mp ?_,
    (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  · simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, ZMod.natCast_zmod_val] using hzero
  · simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using hv.symm

/-- In any field, all fourth roots of -1 are r, -r, r^3, -r^3. -/
theorem four_roots_field {F : Type*} [Field F] {u r : F} (ur : u ^ 4 = -1) (rr : r ^ 4 = -1) :
    u = r ∨ u = -r ∨ u = r ^ 3 ∨ u = -(r ^ 3) := by
  have hprod : (u - r) * (u + r) * (u - r ^ 3) * (u + r ^ 3) = 0 := by
    have hr8 : r ^ 8 = 1 := by rw [show 8 = 4 * 2 by decide, pow_mul, rr]; norm_num
    have hcalc : (u - r) * (u + r) * (u - r ^ 3) * (u + r ^ 3) = u ^ 4 - r ^ 2 * (r ^ 4 + 1) * u ^ 2 + r ^ 8 := by
      ring
    rw [hcalc, ur, rr, hr8]
    ring
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at hprod
  tauto

/-- Hensel uniqueness for x^4 = y^4 (mod p^e) when p is odd and p does not divide y. -/
theorem lift_unique_pow {p e x y : ℕ} (prime : p.Prime) (odd : p ≠ 2) (unit : ¬ p ∣ y)
    (agree : x ≡ y [MOD p]) (four : x ^ 4 ≡ y ^ 4 [MOD p ^ e]) : x ≡ y [MOD p ^ e] := by
  let c := (x + y) * (x ^ 2 + y ^ 2)
  have hcon : c ≡ (y + y) * (y ^ 2 + y ^ 2) [MOD p] :=
    (agree.add Nat.ModEq.rfl).mul ((agree.pow 2).add Nat.ModEq.rfl)
  have h4y : ¬ p ∣ (y + y) * (y ^ 2 + y ^ 2) := by
    intro hd
    have h4 : (y + y) * (y ^ 2 + y ^ 2) = 4 * y ^ 3 := by ring
    rw [h4] at hd
    rcases prime.dvd_mul.mp hd with h2 | hy3
    · have := prime.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h2)
      have := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp this
      exact odd this
    · exact unit (prime.dvd_of_dvd_pow hy3)
  have hcop : (p ^ e).Coprime c := by
    apply (prime.coprime_iff_not_dvd.mpr ?_).pow_left e
    intro hpc
    exact h4y (Nat.dvd_of_mod_eq_zero ((hcon.symm).trans (Nat.modEq_zero_iff_dvd.mpr hpc)))
  apply Nat.ModEq.cancel_left_of_coprime hcop
  convert four.add_right (x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3) using 1 <;> dsimp [c] <;> ring

/-- Signed unique-short-vector theorem for a reduced Euclid basis when 2*H^2 < M. -/
theorem only_candidate_signed {M H a b u v X Y : ℤ} {s : Bool}
    (hH : 0 ≤ H) (big : 2 * H ^ 2 < M)
    (ha0 : 0 ≤ a) (haH : a ≤ H) (hbH : H < b) (hu0 : 0 < u) (hv0 : 0 ≤ v)
    (det : a * v + b * u = M)
    (t : ℤ)
    (ha_cong : M ∣ (if s then a - t * u else a + t * u))
    (hb_cong : M ∣ (if s then b + t * v else b - t * v))
    (hXY_cong : M ∣ X - t * Y)
    (hX : -H ≤ X ∧ X ≤ H) (hXne : X ≠ 0) (hY : 0 < Y ∧ Y ≤ H)
    (hcop : X.natAbs.Coprime Y.natAbs) :
    X.natAbs = a.natAbs ∧ Y = u ∧ 0 < a ∧ u ≤ H := by
  have hMpos : 0 < M := by nlinarith [sq_nonneg H]
  let X' : ℤ := if s then X else -X
  let t' : ℤ := if s then t else -t
  have hX'_abs : X'.natAbs = X.natAbs := by cases s <;> simp [X']
  have hX'_bnd : -H ≤ X' ∧ X' ≤ H := by cases s <;> dsimp [X'] <;> omega
  have hX'_cong : M ∣ X' - t' * Y := by
    cases s
    · dsimp [X', t']
      have heq : -X - -t * Y = -(X - t * Y) := by ring
      rw [heq]; exact dvd_neg.mpr hXY_cong
    · simpa [X', t'] using hXY_cong
  have ha' : M ∣ a - t' * u := by
    cases s
    · dsimp [t']
      have heq : a - -t * u = a + t * u := by ring
      rw [heq]; simpa using ha_cong
    · simpa [t'] using ha_cong
  have hb' : M ∣ b + t' * v := by
    cases s
    · dsimp [t']
      have heq : b + -t * v = b - t * v := by ring
      rw [heq]; simpa using hb_cong
    · simpa [t'] using hb_cong
  have hm_dvd : M ∣ v * X' + b * Y := by
    have h1 := dvd_mul_of_dvd_right hX'_cong v
    have h2 := dvd_mul_of_dvd_right hb' Y
    have hsum := dvd_add h1 h2
    have heq : v * (X' - t' * Y) + Y * (b + t' * v) = v * X' + b * Y := by ring
    rwa [heq] at hsum
  have hn_dvd : M ∣ u * X' - a * Y := by
    have h1 := dvd_mul_of_dvd_right hX'_cong u
    have h2 := dvd_mul_of_dvd_right ha' Y
    have hsub := dvd_sub h1 h2
    have heq : u * (X' - t' * Y) - Y * (a - t' * u) = u * X' - a * Y := by ring
    rwa [heq] at hsub
  obtain ⟨m, hm⟩ := hm_dvd
  obtain ⟨n, hn⟩ := hn_dvd
  have hX'eq : X' = m * a + n * b := by
    apply mul_left_cancel₀ hMpos.ne'
    calc M * X' = (a * v + b * u) * X' := by rw [det]
      _ = a * (v * X' + b * Y) + b * (u * X' - a * Y) := by ring
      _ = a * (M * m) + b * (M * n) := by rw [hm, hn]
      _ = M * (m * a + n * b) := by ring
  have hYeq : Y = m * u - n * v := by
    apply mul_left_cancel₀ hMpos.ne'
    calc M * Y = (a * v + b * u) * Y := by rw [det]
      _ = u * (v * X' + b * Y) - v * (u * X' - a * Y) := by ring
      _ = u * (M * m) - v * (M * n) := by rw [hm, hn]
      _ = M * (m * u - n * v) := by ring
  have hn0 : n = 0 := by
    by_cases huH : u ≤ H
    · have h1 : -(2 * H ^ 2) ≤ u * X' - a * Y := by nlinarith
      have h2 : u * X' - a * Y ≤ 2 * H ^ 2 := by nlinarith
      rw [hn] at h1 h2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : M * n ≤ -M := by nlinarith
        linarith
      · have : M ≤ M * n := by nlinarith
        linarith
    · have huH' : H < u := by omega
      by_contra hne
      rcases lt_trichotomy m 0 with hmneg | rfl | hmpos
      · rcases lt_or_gt_of_ne hne with hnneg | hnpos
        · have : m * a + n * b ≤ -b := by nlinarith
          linarith
        · have : m * u - n * v ≤ -u := by nlinarith
          linarith
      · rw [zero_mul, zero_add] at hX'eq
        rcases lt_or_gt_of_ne hne with hnneg | hnpos
        · have : n * b ≤ -b := by nlinarith
          linarith
        · have : b ≤ n * b := by nlinarith
          linarith
      · rcases lt_or_gt_of_ne hne with hnneg | hnpos
        · have : u ≤ m * u - n * v := by nlinarith
          linarith
        · have : b ≤ m * a + n * b := by nlinarith
          linarith
  subst hn0
  simp only [zero_mul, add_zero, sub_zero] at hX'eq hYeq
  have hm_pos : 0 < m := by nlinarith
  have hm1 : m = 1 := by
    have hmn : m.natAbs ∣ X'.natAbs := by
      rw [hX'eq, Int.natAbs_mul]; exact dvd_mul_right _ _
    have hmy : m.natAbs ∣ Y.natAbs := by
      rw [hYeq, Int.natAbs_mul]; exact dvd_mul_right _ _
    have hg : m.natAbs ∣ X.natAbs.gcd Y.natAbs := by
      rw [← hX'_abs]; exact Nat.dvd_gcd hmn hmy
    rw [show X.natAbs.gcd Y.natAbs = 1 from hcop] at hg
    have := Nat.eq_one_of_dvd_one hg
    omega
  subst hm1
  simp only [one_mul] at hX'eq hYeq
  have ha_pos : 0 < a := by
    by_contra! ha0'
    have haz : a = 0 := by omega
    rw [haz] at hX'eq
    have hXz : X.natAbs = 0 := by rw [← hX'_abs, hX'eq]; rfl
    exact hXne (Int.natAbs_eq_zero.mp hXz)
  refine ⟨by rw [← hX'_abs, hX'eq], hYeq, ha_pos, by omega⟩

/-- If a prime q divides rem = c^3 * k^2, then q^2 divides rem. -/
theorem not_powerful_of_prime_exact {rem c k q : ℕ} (hq : q.Prime) (hd1 : q ∣ rem)
    (hd2 : ¬ q ^ 2 ∣ rem) (heq : rem = c ^ 3 * k ^ 2) : False := by
  rw [heq] at hd1 hd2
  rcases hq.dvd_mul.mp hd1 with hc | hk
  · have hqc : q ∣ c := hq.dvd_of_dvd_pow hc
    have hq2 : q ^ 2 ∣ c ^ 3 := (pow_dvd_pow_of_dvd hqc 2).trans (pow_dvd_pow c (by decide : 2 ≤ 3))
    exact hd2 (dvd_mul_of_dvd_left hq2 _)
  · have hqk : q ∣ k := hq.dvd_of_dvd_pow hk
    exact hd2 (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hqk 2) _)

/-- If rem = c^3 * k^2 with c >= 2 and k >= 2, then rem has a divisor in [2, B] whenever rem < (B+1)^5. -/
theorem not_powerful_of_no_small_dvd {rem c k B : ℕ} (hc : 2 ≤ c) (hk : 2 ≤ k)
    (hsmall : rem < (B + 1) ^ 5) (hnd : ∀ d, 2 ≤ d → d ≤ B → ¬ d ∣ rem)
    (heq : rem = c ^ 3 * k ^ 2) : False := by
  by_cases hcb : c ≤ B
  · exact hnd c hc hcb (heq ▸ dvd_mul_of_dvd_left (dvd_pow_self c (by decide : 3 ≠ 0)) _)
  · by_cases hkb : k ≤ B
    · exact hnd k hk hkb (heq ▸ dvd_mul_of_dvd_right (dvd_pow_self k (by decide : 2 ≠ 0)) _)
    · have h1 : (B + 1) ^ 3 ≤ c ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h2 : (B + 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h3 : (B + 1) ^ 5 = (B + 1) ^ 3 * (B + 1) ^ 2 := by ring
      have h4 := Nat.mul_le_mul h1 h2
      omega

end LatticeTools

section ExcludeOmegaGe5

private def Hcap : ℕ := 1325648472
private def Bcap : ℕ := 12610238874

private def extGcd : ℕ → ℕ → ℕ → ℤ × ℤ
  | 0, _, _ => (0, 0)
  | _ + 1, a, 0 => (if a == 1 then 1 else 0, 0)
  | fuel + 1, a, b =>
    let (x, y) := extGcd fuel b (a % b)
    (y, x - ((a / b : ℕ) : ℤ) * y)

private def modInv (a m : ℕ) : ℕ :=
  let (x, _) := extGcd 100 a m
  ((x % (m : ℤ) + (m : ℤ)) % (m : ℤ)).toNat

private def roots4 (m r : ℕ) : List ℕ :=
  let r3 := (r * r % m) * r % m
  [r, m - r, r3, m - r3]

private def noSmallDvd (rem : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    let d := n + 2
    if rem % d == 0 then false else noSmallDvd rem n

private def badCandidate (M a u : ℕ) : Bool :=
  let v := a ^ 4 + u ^ 4
  if v % M != 0 then true
  else
    let rem := v / M
    if rem % 2 == 0 then true
    else if rem % 41 == 0 && rem % (41 * 41) != 0 then true
    else if rem % 353 == 0 && rem % (353 * 353) != 0 then true
    else decide (rem < 817 ^ 5) && noSmallDvd rem 815

private def euclidCheck (M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, a0, a1, u0, u1 =>
    if a1 ≤ Hcap then
      if a1 == 0 then true
      else if Hcap < u1 then true
      else badCandidate M a1 u1
    else
      let q := a0 / a1
      euclidCheck M fuel a1 (a0 - q * a1) u1 (u0 + q * u1)

private def checkTuple (p1 r1 p2 r2 p3 r3 p4 r4 : ℕ) : Bool :=
  let m1 := p1 ^ 3
  let m2 := p2 ^ 3
  let m3 := p3 ^ 3
  let m4 := p4 ^ 3
  let M := m1 * m2 * m3 * m4
  let q1 := m2 * m3 * m4
  let q2 := m1 * m3 * m4
  let q3 := m1 * m2 * m4
  let q4 := m1 * m2 * m3
  let c1 := q1 * modInv q1 m1
  let c2 := q2 * modInv q2 m2
  let c3 := q3 * modInv q3 m3
  let c4 := q4 * modInv q4 m4
  decide (2 * Hcap ^ 2 < M) &&
  decide (r1 < m1 ∧ (r1 ^ 4 + 1) % m1 = 0) &&
  decide (r2 < m2 ∧ (r2 ^ 4 + 1) % m2 = 0) &&
  decide (r3 < m3 ∧ (r3 ^ 4 + 1) % m3 = 0) &&
  decide (r4 < m4 ∧ (r4 ^ 4 + 1) % m4 = 0) &&
  decide (c1 % m1 = 1 ∧ c1 % q1 = 0) &&
  decide (c2 % m2 = 1 ∧ c2 % q2 = 0) &&
  decide (c3 % m3 = 1 ∧ c3 % q3 = 0) &&
  decide (c4 % m4 = 1 ∧ c4 % q4 = 0) &&
  let b1 := (r1 * c1) % M
  (roots4 m2 r2).all fun s2 =>
    let b12 := (b1 + s2 * c2) % M
    (roots4 m3 r3).all fun s3 =>
      let b123 := (b12 + s3 * c3) % M
      (roots4 m4 r4).all fun s4 =>
        let T := (b123 + s4 * c4) % M
        euclidCheck M 100 M T 0 1

private def p18 : List (ℕ × ℕ × ℕ) := [
  (17, 4514, 41),
  (41, 22629, 73),
  (73, 91625, 89),
  (89, 270241, 97),
  (97, 391944, 113),
  (113, 823562, 137),
  (137, 1992655, 193),
  (193, 1048998, 233),
  (233, 1620736, 241),
  (241, 470221, 257),
  (257, 2786458, 281),
  (281, 1340430, 313),
  (313, 17624592, 337),
  (337, 35979553, 353),
  (353, 12280447, 401),
  (401, 37850836, 409),
  (409, 61375292, 433),
  (433, 37219735, 449),
  (449, 64726166, 457),
  (457, 30275086, 521)
]

private def checkE4 (e1 e2 e3 : ℕ × ℕ × ℕ) : Bool :=
  p18.all fun e4 =>
    if decide (e3.1 < e4.1 ∧ e1.1 * e2.1 * e3.1 * e4.1 * e4.2.2 ≤ Bcap) then
      checkTuple e1.1 e1.2.1 e2.1 e2.2.1 e3.1 e3.2.1 e4.1 e4.2.1
    else true

private def checkFilter (P : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → Bool) : Bool :=
  p18.all fun e1 =>
    p18.all fun e2 =>
      if decide (e1.1 < e2.1) then
        p18.all fun e3 =>
          if decide (e2.1 < e3.1) && P e1 e2 e3 then checkE4 e1 e2 e3 else true
      else true

private theorem noSmallDvd_sound (rem : ℕ) :
    ∀ n : ℕ, noSmallDvd rem n = true → ∀ d : ℕ, 2 ≤ d → d ≤ n + 1 → ¬ d ∣ rem := by
  intro n
  induction n with
  | zero => intro _ d hd1 hd2; omega
  | succ n ih =>
    intro h d hd1 hd2
    unfold noSmallDvd at h
    dsimp only at h
    by_cases hmod : (rem % (n + 2) == 0) = true
    · rw [if_pos hmod] at h; exact absurd h (by decide)
    · rw [if_neg hmod] at h
      by_cases hdeq : d = n + 2
      · subst hdeq
        intro hdvd
        exact hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))
      · exact ih h d hd1 (by omega)

private theorem euclidCheck_sound {M T : ℕ} {X Y : ℤ}
    (hbig : 2 * (Hcap : ℤ) ^ 2 < (M : ℤ))
    (hXY : (M : ℤ) ∣ X - (T : ℤ) * Y)
    (hX : -(Hcap : ℤ) ≤ X ∧ X ≤ (Hcap : ℤ)) (hXne : X ≠ 0)
    (hY : 0 < Y ∧ Y ≤ (Hcap : ℤ)) (hcop : X.natAbs.Coprime Y.natAbs) :
    ∀ fuel a0 a1 u0 u1 : ℕ, ∀ s : Bool,
      a0 * u1 + a1 * u0 = M → Hcap < a0 → a1 < a0 → 0 < u1 →
      (M : ℤ) ∣ (if s then (a1 : ℤ) - (T : ℤ) * (u1 : ℤ) else (a1 : ℤ) + (T : ℤ) * (u1 : ℤ)) →
      (M : ℤ) ∣ (if s then (a0 : ℤ) + (T : ℤ) * (u0 : ℤ) else (a0 : ℤ) - (T : ℤ) * (u0 : ℤ)) →
      euclidCheck M fuel a0 a1 u0 u1 = true →
      badCandidate M X.natAbs Y.natAbs = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ h; simp [euclidCheck] at h
  | succ fuel ih =>
    intro a0 a1 u0 u1 s hdet ha0 ha1lt hu1 hca1 hca0 hok
    unfold euclidCheck at hok
    have hdet'0 : (a1 : ℤ) * (u0 : ℤ) + (a0 : ℤ) * (u1 : ℤ) = (M : ℤ) := by
      exact_mod_cast (add_comm (a1 * u0) (a0 * u1)).trans hdet
    split_ifs at hok with hle ha1z hu1gt
    · have hcand := only_candidate_signed (M := (M : ℤ)) (H := (Hcap : ℤ))
        (a := (a1 : ℤ)) (b := (a0 : ℤ)) (u := (u1 : ℤ)) (v := (u0 : ℤ)) (s := s)
        (by decide) hbig (Nat.cast_nonneg _) (by exact_mod_cast hle) (by exact_mod_cast ha0)
        (by exact_mod_cast hu1) (Nat.cast_nonneg _) hdet'0 (T : ℤ)
        hca1 hca0 hXY hX hXne hY hcop
      have ha1_eq : a1 = 0 := beq_iff_eq.mp ha1z
      omega
    · have hcand := only_candidate_signed (M := (M : ℤ)) (H := (Hcap : ℤ))
        (a := (a1 : ℤ)) (b := (a0 : ℤ)) (u := (u1 : ℤ)) (v := (u0 : ℤ)) (s := s)
        (by decide) hbig (Nat.cast_nonneg _) (by exact_mod_cast hle) (by exact_mod_cast ha0)
        (by exact_mod_cast hu1) (Nat.cast_nonneg _) hdet'0 (T : ℤ)
        hca1 hca0 hXY hX hXne hY hcop
      omega
    · have hcand := only_candidate_signed (M := (M : ℤ)) (H := (Hcap : ℤ))
        (a := (a1 : ℤ)) (b := (a0 : ℤ)) (u := (u1 : ℤ)) (v := (u0 : ℤ)) (s := s)
        (by decide) hbig (Nat.cast_nonneg _) (by exact_mod_cast hle) (by exact_mod_cast ha0)
        (by exact_mod_cast hu1) (Nat.cast_nonneg _) hdet'0 (T : ℤ)
        hca1 hca0 hXY hX hXne hY hcop
      have hXeq : X.natAbs = a1 := by simpa using hcand.1
      have hYeq : Y.natAbs = u1 := by have := hcand.2.1; omega
      rwa [hXeq, hYeq]
    · set q := a0 / a1
      have hqle : q * a1 ≤ a0 := Nat.div_mul_le_self a0 a1
      have hdet' : a1 * (u0 + q * u1) + (a0 - q * a1) * u1 = M := by
        have h1 : (a0 - q * a1) * u1 + q * a1 * u1 = a0 * u1 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hqle]
        linarith
      have ha1pos : 0 < a1 := by
        have hHpos : 0 < Hcap := by decide
        omega
      have hqpos : 0 < q := Nat.div_pos (by omega) ha1pos
      have hu2pos : 0 < u0 + q * u1 := Nat.add_pos_right u0 (Nat.mul_pos hqpos hu1)
      have hrem_lt : a0 - q * a1 < a1 := by
        have hdm : a1 * q + a0 % a1 = a0 := Nat.div_add_mod a0 a1
        have hmlt : a0 % a1 < a1 := Nat.mod_lt a0 ha1pos
        have hmul : q * a1 = a1 * q := Nat.mul_comm q a1
        omega
      have hsub_cast : ((a0 - q * a1 : ℕ) : ℤ) = (a0 : ℤ) - (q : ℤ) * (a1 : ℤ) := by
        rw [Nat.cast_sub hqle]; push_cast; ring
      have hca0' : (M : ℤ) ∣ (if !s then (a1 : ℤ) + (T : ℤ) * (u1 : ℤ) else (a1 : ℤ) - (T : ℤ) * (u1 : ℤ)) := by
        cases s <;> simpa using hca1
      have hca1' : (M : ℤ) ∣ (if !s then ((a0 - q * a1 : ℕ) : ℤ) - (T : ℤ) * ((u0 + q * u1 : ℕ) : ℤ)
          else ((a0 - q * a1 : ℕ) : ℤ) + (T : ℤ) * ((u0 + q * u1 : ℕ) : ℤ)) := by
        rw [hsub_cast]; push_cast
        cases s
        · simp only [Bool.not_false, ↓reduceIte]
          simp only [Bool.false_eq_true, ↓reduceIte] at hca0 hca1
          have h := dvd_sub hca0 (dvd_mul_of_dvd_right hca1 (q : ℤ))
          have hr : (a0 : ℤ) - (T : ℤ) * (u0 : ℤ) - (q : ℤ) * ((a1 : ℤ) + (T : ℤ) * (u1 : ℤ)) =
              (a0 : ℤ) - (q : ℤ) * (a1 : ℤ) - (T : ℤ) * ((u0 : ℤ) + (q : ℤ) * (u1 : ℤ)) := by ring
          rwa [hr] at h
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          simp only [↓reduceIte] at hca0 hca1
          have h := dvd_sub hca0 (dvd_mul_of_dvd_right hca1 (q : ℤ))
          have hr : (a0 : ℤ) + (T : ℤ) * (u0 : ℤ) - (q : ℤ) * ((a1 : ℤ) - (T : ℤ) * (u1 : ℤ)) =
              (a0 : ℤ) - (q : ℤ) * (a1 : ℤ) + (T : ℤ) * ((u0 : ℤ) + (q : ℤ) * (u1 : ℤ)) := by ring
          rwa [hr] at h
      exact ih a1 (a0 - q * a1) u1 (u0 + q * u1) (!s) hdet' (by omega) hrem_lt hu2pos hca1' hca0' hok

private theorem badCandidate_false {M c k a u : ℕ} (hMpos : 0 < M) (hc2 : 2 ≤ c) (hk2 : 2 ≤ k)
    (hodd_c : Odd c) (hodd_k : Odd k)
    (heq : a ^ 4 + u ^ 4 = M * (c ^ 3 * k ^ 2)) (hbad : badCandidate M a u = true) : False := by
  unfold badCandidate at hbad
  have hmod0 : (a ^ 4 + u ^ 4) % M = 0 := by rw [heq, Nat.mul_mod_right]
  have hdiv : (a ^ 4 + u ^ 4) / M = c ^ 3 * k ^ 2 := by rw [heq, Nat.mul_div_right _ hMpos]
  simp only [hmod0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdiv] at hbad
  split_ifs at hbad with h2 h41 h353
  · have hev : Even (c ^ 3 * k ^ 2) := Nat.even_iff.mpr (beq_iff_eq.mp h2)
    have hodd : Odd (c ^ 3 * k ^ 2) := (hodd_c.pow).mul (hodd_k.pow)
    exact (Nat.not_even_iff_odd.mpr hodd) hev
  · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h41
    exact not_powerful_of_prime_exact (by norm_num : Nat.Prime 41)
      (Nat.dvd_of_mod_eq_zero h41.1)
      (fun h => h41.2 (Nat.mod_eq_zero_of_dvd (by simpa [pow_two] using h))) rfl
  · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h353
    exact not_powerful_of_prime_exact (by norm_num : Nat.Prime 353)
      (Nat.dvd_of_mod_eq_zero h353.1)
      (fun h => h353.2 (Nat.mod_eq_zero_of_dvd (by simpa [pow_two] using h))) rfl
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad
    exact not_powerful_of_no_small_dvd (B := 816) hc2 hk2 hbad.1
      (noSmallDvd_sound (c ^ 3 * k ^ 2) 815 hbad.2) rfl

private theorem root_lift_mem {p r T : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hr_lt : r < p ^ 3) (hr4 : (r ^ 4 + 1) % p ^ 3 = 0)
    (hT4 : p ^ 3 ∣ T ^ 4 + 1) :
    ∃ s ∈ roots4 (p ^ 3) r, T ≡ s [MOD p ^ 3] := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hm_pos : 0 < p ^ 3 := pow_pos hp.pos 3
  have hr4_dvd : p ^ 3 ∣ r ^ 4 + 1 := Nat.dvd_of_mod_eq_zero hr4
  have hr_p : p ∣ r ^ 4 + 1 := (dvd_pow_self p (by decide : 3 ≠ 0)).trans hr4_dvd
  have hT_p : p ∣ T ^ 4 + 1 := (dvd_pow_self p (by decide : 3 ≠ 0)).trans hT4
  have hr_z : (r : ZMod p) ^ 4 = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (r ^ 4 + 1) p).mpr hr_p
    push_cast at h; linear_combination h
  have hT_z : (T : ZMod p) ^ 4 = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (T ^ 4 + 1) p).mpr hT_p
    push_cast at h; linear_combination h
  have hr3_def : ((r * r % p ^ 3) * r % p ^ 3) ≡ r ^ 3 [MOD p ^ 3] := by
    change ((r * r % p ^ 3) * r % p ^ 3) % p ^ 3 = r ^ 3 % p ^ 3
    rw [Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show r * r * r = r ^ 3 by ring]
  have hlift (s : ℕ) (hs4 : p ^ 3 ∣ s ^ 4 + 1)
      (hagree : (T : ZMod p) = (s : ZMod p)) : T ≡ s [MOD p ^ 3] := by
    have hns : ¬ p ∣ s := by
      intro hps
      have hp1 : p ∣ s ^ 4 + 1 := (dvd_pow_self p (by decide : 3 ≠ 0)).trans hs4
      exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow hps (by decide : 4 ≠ 0))).mpr hp1)
    have hfour : T ^ 4 ≡ s ^ 4 [MOD p ^ 3] :=
      Nat.ModEq.add_right_cancel' 1 ((Nat.modEq_zero_iff_dvd.mpr hT4).trans (Nat.modEq_zero_iff_dvd.mpr hs4).symm)
    exact lift_unique_pow hp hodd hns ((ZMod.natCast_eq_natCast_iff T s p).mp hagree) hfour
  have hneg_dvd (s : ℕ) (hs_le : s ≤ p ^ 3) (hs4 : p ^ 3 ∣ s ^ 4 + 1) :
      p ^ 3 ∣ (p ^ 3 - s) ^ 4 + 1 := by
    have hcast : ((p ^ 3 - s : ℕ) : ZMod (p ^ 3)) = -(s : ZMod (p ^ 3)) := by
      rw [Nat.cast_sub hs_le, ZMod.natCast_self, zero_sub]
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast [hcast]
    have hs_z : (s : ZMod (p ^ 3)) ^ 4 + 1 = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff (s ^ 4 + 1) (p ^ 3)).mpr hs4
    linear_combination hs_z
  set r3 := (r * r % p ^ 3) * r % p ^ 3
  have hr3_lt : r3 < p ^ 3 := Nat.mod_lt _ hm_pos
  have hr3_dvd : p ^ 3 ∣ r3 ^ 4 + 1 := by
    have h1 : r3 ^ 4 + 1 ≡ (r ^ 3) ^ 4 + 1 [MOD p ^ 3] := (hr3_def.pow 4).add_right 1
    apply Nat.modEq_zero_iff_dvd.mp
    apply h1.trans
    apply Nat.modEq_zero_iff_dvd.mpr
    have hz : ((r ^ 3) ^ 4 + 1 : ZMod (p ^ 3)) = 0 := by
      have h : (r : ZMod (p ^ 3)) ^ 4 = -1 := by
        have h0 := (ZMod.natCast_eq_zero_iff (r ^ 4 + 1) (p ^ 3)).mpr hr4_dvd
        push_cast at h0; linear_combination h0
      rw [← pow_mul, show 3 * 4 = 4 * 3 by decide, pow_mul, h]; norm_num
    exact (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hz)
  have hneg_cast (s : ℕ) (hs_le : s ≤ p ^ 3) : ((p ^ 3 - s : ℕ) : ZMod p) = -(s : ZMod p) := by
    rw [Nat.cast_sub hs_le]
    have hp0 : ((p ^ 3 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_pow_self p (by decide : 3 ≠ 0))
    rw [hp0, zero_sub]
  have hr3_cast : (r3 : ZMod p) = (r : ZMod p) ^ 3 := by
    have hmodp : r3 ≡ r ^ 3 [MOD p] := hr3_def.of_dvd (dvd_pow_self p (by decide : 3 ≠ 0))
    have := (ZMod.natCast_eq_natCast_iff r3 (r ^ 3) p).mpr hmodp
    simpa using this
  rcases four_roots_field hT_z hr_z with h | h | h | h
  · exact ⟨r, by simp [roots4], hlift r hr4_dvd h⟩
  · refine ⟨p ^ 3 - r, by simp [roots4], hlift (p ^ 3 - r) (hneg_dvd r hr_lt.le hr4_dvd) ?_⟩
    rw [hneg_cast r hr_lt.le]; exact h
  · exact ⟨r3, by simp [roots4, r3], hlift r3 hr3_dvd (h.trans hr3_cast.symm)⟩
  · refine ⟨p ^ 3 - r3, by simp [roots4, r3], hlift (p ^ 3 - r3) (hneg_dvd r3 hr3_lt.le hr3_dvd) ?_⟩
    rw [hneg_cast r3 hr3_lt.le, hr3_cast]; exact h

set_option maxHeartbeats 800000 in
private theorem exclude_tuple {p1 r1 p2 r2 p3 r3 p4 r4 c b k x y : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (ho1 : p1 ≠ 2) (ho2 : p2 ≠ 2) (ho3 : p3 ≠ 2) (ho4 : p4 ≠ 2)
    (hbc : b = p1 * p2 * p3 * p4 * c) (hc2 : 2 ≤ c) (hk2 : 2 ≤ k)
    (hodd_b : Odd b) (hodd_k : Odd k)
    (hx : 0 < x) (hxy : x < y) (hy : y ≤ Hcap) (hcop : x.Coprime y)
    (heq : x ^ 4 + y ^ 4 = b ^ 3 * k ^ 2)
    (hcheck : checkTuple p1 r1 p2 r2 p3 r3 p4 r4 = true) : False := by
  unfold checkTuple at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hbig, hr1_lt, hr1_4⟩, hr2_lt, hr2_4⟩, hr3_lt, hr3_4⟩, hr4_lt, hr4_4⟩,
    hc1_1, hc1_0⟩, hc2_1, hc2_0⟩, hc3_1, hc3_0⟩, hc4_1, hc4_0⟩, hall⟩ := hcheck
  set m1 := p1 ^ 3
  set m2 := p2 ^ 3
  set m3 := p3 ^ 3
  set m4 := p4 ^ 3
  set d := p1 * p2 * p3 * p4
  set M := m1 * m2 * m3 * m4
  have hMd : M = d ^ 3 := by dsimp [M, d, m1, m2, m3, m4]; ring
  have hodd_c : Odd c := by
    rw [hbc] at hodd_b
    exact (Nat.odd_mul.mp hodd_b).2
  have hMpos : 0 < M := by
    have := pow_pos hp1.pos 3; have := pow_pos hp2.pos 3
    have := pow_pos hp3.pos 3; have := pow_pos hp4.pos 3
    positivity
  have hMeq : x ^ 4 + y ^ 4 = M * (c ^ 3 * k ^ 2) := by
    rw [heq, hbc, hMd]; ring
  obtain ⟨t, ht_lt, ht4, hxy_t⟩ := fourth_root_slope hMpos hcop ⟨c ^ 3 * k ^ 2, hMeq⟩
  let _ : Fact p1.Prime := ⟨hp1⟩
  have hm1_M : m1 ∣ M := by dsimp [M]; exact ⟨m2 * m3 * m4, by ring⟩
  have hp1_M : p1 ∣ M := (dvd_pow_self p1 (by decide : 3 ≠ 0)).trans hm1_M
  have hr1_p : p1 ∣ r1 ^ 4 + 1 := (dvd_pow_self p1 (by decide : 3 ≠ 0)).trans (Nat.dvd_of_mod_eq_zero hr1_4)
  have ht_p : p1 ∣ t ^ 4 + 1 := hp1_M.trans ht4
  have hr1_z : (r1 : ZMod p1) ^ 4 = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (r1 ^ 4 + 1) p1).mpr hr1_p
    push_cast at h; linear_combination h
  have ht_z : (t : ZMod p1) ^ 4 = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (t ^ 4 + 1) p1).mpr ht_p
    push_cast at h; linear_combination h
  have hnorm : ∃ (T : ℕ) (X Y : ℤ),
      T < M ∧ M ∣ T ^ 4 + 1 ∧ (T : ZMod p1) = (r1 : ZMod p1) ∧
      (M : ℤ) ∣ X - (T : ℤ) * Y ∧
      (-(Hcap : ℤ) ≤ X ∧ X ≤ (Hcap : ℤ)) ∧ X ≠ 0 ∧ (0 < Y ∧ Y ≤ (Hcap : ℤ)) ∧
      X.natAbs.Coprime Y.natAbs ∧ X.natAbs ^ 4 + Y.natAbs ^ 4 = x ^ 4 + y ^ 4 := by
    have ht_zM : (t : ZMod M) ^ 4 = -1 := by
      have h := (ZMod.natCast_eq_zero_iff (t ^ 4 + 1) M).mpr ht4
      push_cast at h; linear_combination h
    have hxy_zM : (M : ℤ) ∣ (x : ℤ) - (t : ℤ) * (y : ℤ) := by
      have := Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hxy_t.symm)
      simpa using this
    have ht_pos : 0 < t := by
      by_contra! h0
      have htz : t = 0 := by omega
      rw [htz] at ht4
      have : M ∣ 1 := by simpa using ht4
      have := Nat.le_of_dvd (by decide) this
      have : 1 < M := by nlinarith [show 0 < Hcap by decide]
      omega
    rcases four_roots_field ht_z hr1_z with h | h | h | h
    · refine ⟨t, x, y, ht_lt, ht4, h, hxy_zM, ⟨by omega, by omega⟩, by omega, ⟨by omega, by omega⟩,
        by simpa using hcop, by simp⟩
    · refine ⟨M - t, -(x : ℤ), y, by omega, ?_, ?_, ?_, ⟨by omega, by omega⟩, by omega, ⟨by omega, by omega⟩,
        by simpa using hcop, by simp⟩
      · apply (ZMod.natCast_eq_zero_iff _ _).mp
        rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_sub ht_lt.le, ZMod.natCast_self, zero_sub]
        have : (-(t : ZMod M)) ^ 4 + 1 = (t : ZMod M) ^ 4 + 1 := by ring
        rw [this, ht_zM]; norm_num
      · rw [Nat.cast_sub ht_lt.le, (ZMod.natCast_eq_zero_iff M p1).mpr hp1_M, zero_sub, h, neg_neg]
      · rw [Nat.cast_sub ht_lt.le]
        have h1 : -(x : ℤ) - ((M : ℤ) - (t : ℤ)) * (y : ℤ) = -((x : ℤ) - (t : ℤ) * (y : ℤ)) - (M : ℤ) * (y : ℤ) := by ring
        rw [h1]; exact dvd_sub (dvd_neg.mpr hxy_zM) (dvd_mul_right _ _)
    · set T := t ^ 3 % M
      have hT_zM : (T : ZMod M) = (t : ZMod M) ^ 3 := by simp [T]
      refine ⟨T, -(y : ℤ), x, Nat.mod_lt _ hMpos, ?_, ?_, ?_, ⟨by omega, by omega⟩, by omega, ⟨by omega, by omega⟩,
        by simpa using hcop.symm, by simp [add_comm]⟩
      · apply (ZMod.natCast_eq_zero_iff _ _).mp
        rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, hT_zM, ← pow_mul, show 3 * 4 = 4 * 3 by decide, pow_mul, ht_zM]
        norm_num
      · have hTp : T ≡ t ^ 3 [MOD p1] := (Nat.mod_modEq (t ^ 3) M).of_dvd hp1_M
        have hTz : (T : ZMod p1) = (t : ZMod p1) ^ 3 := by
          simpa using (ZMod.natCast_eq_natCast_iff T (t ^ 3) p1).mpr hTp
        rw [hTz, h, ← pow_mul, show 3 * 3 = 4 * 2 + 1 by decide, pow_add, pow_mul, hr1_z]
        norm_num
      · have hTM : (M : ℤ) ∣ (T : ℤ) - (t : ℤ) ^ 3 := by
          have hmeq : (t ^ 3 : ℕ) ≡ T [MOD M] := (Nat.mod_modEq (t ^ 3) M).symm
          have hzd := Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hmeq)
          push_cast at hzd
          exact hzd
        have h1 : -(y : ℤ) - (T : ℤ) * (x : ℤ) =
            -((t : ℤ) ^ 3 * ((x : ℤ) - (t : ℤ) * (y : ℤ))) - (y : ℤ) * ((t : ℤ) ^ 4 + 1) -
            ((T : ℤ) - (t : ℤ) ^ 3) * (x : ℤ) := by ring
        rw [h1]
        have ht4z : (M : ℤ) ∣ (t : ℤ) ^ 4 + 1 := by exact_mod_cast ht4
        exact dvd_sub (dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right hxy_zM _))
          (dvd_mul_of_dvd_right ht4z _)) (dvd_mul_of_dvd_left hTM _)
    · set T0 := t ^ 3 % M
      set T := (M - T0) % M
      have hT0_le : T0 ≤ M := (Nat.mod_lt _ hMpos).le
      have hT_zM : (T : ZMod M) = -((t : ZMod M) ^ 3) := by
        rw [show T = (M - T0) % M from rfl, ZMod.natCast_mod, Nat.cast_sub hT0_le,
          ZMod.natCast_self, zero_sub, show T0 = t ^ 3 % M from rfl, ZMod.natCast_mod]
        push_cast; rfl
      refine ⟨T, y, x, Nat.mod_lt _ hMpos, ?_, ?_, ?_, ⟨by omega, by omega⟩, by omega, ⟨by omega, by omega⟩,
        by simpa using hcop.symm, by simp [add_comm]⟩
      · apply (ZMod.natCast_eq_zero_iff _ _).mp
        rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, hT_zM]
        have : (-((t : ZMod M) ^ 3)) ^ 4 = ((t : ZMod M) ^ 4) ^ 3 := by ring
        rw [this, ht_zM]; norm_num
      · have hTp1 : T ≡ M - T0 [MOD p1] := (Nat.mod_modEq (M - T0) M).of_dvd hp1_M
        have hT0p1 : T0 ≡ t ^ 3 [MOD p1] := (Nat.mod_modEq (t ^ 3) M).of_dvd hp1_M
        have hTz : (T : ZMod p1) = -((t : ZMod p1) ^ 3) := by
          rw [(ZMod.natCast_eq_natCast_iff T (M - T0) p1).mpr hTp1, Nat.cast_sub hT0_le,
            (ZMod.natCast_eq_zero_iff M p1).mpr hp1_M, zero_sub,
            (ZMod.natCast_eq_natCast_iff T0 (t ^ 3) p1).mpr hT0p1]
          push_cast; rfl
        rw [hTz, h]
        have : -((-((r1 : ZMod p1) ^ 3)) ^ 3) = ((r1 : ZMod p1) ^ 4) ^ 2 * (r1 : ZMod p1) := by ring
        rw [this, hr1_z]; norm_num
      · have hTM : (M : ℤ) ∣ (T : ℤ) + (t : ℤ) ^ 3 := by
          have h1 : (M : ℤ) ∣ (T : ℤ) - ((M - T0 : ℕ) : ℤ) := by
            have hmeq : (M - T0 : ℕ) ≡ T [MOD M] := (Nat.mod_modEq (M - T0) M).symm
            exact Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hmeq)
          have h2 : (M : ℤ) ∣ (T0 : ℤ) - (t : ℤ) ^ 3 := by
            have hmeq : (t ^ 3 : ℕ) ≡ T0 [MOD M] := (Nat.mod_modEq (t ^ 3) M).symm
            have hzd := Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hmeq)
            push_cast at hzd
            exact hzd
          have h3 : (T : ℤ) + (t : ℤ) ^ 3 = ((T : ℤ) - ((M - T0 : ℕ) : ℤ)) + (M : ℤ) - ((T0 : ℤ) - (t : ℤ) ^ 3) := by
            rw [Nat.cast_sub hT0_le]; ring
          rw [h3]; exact dvd_sub (dvd_add h1 dvd_rfl) h2
        have h1 : (y : ℤ) - (T : ℤ) * (x : ℤ) =
            (t : ℤ) ^ 3 * ((x : ℤ) - (t : ℤ) * (y : ℤ)) + (y : ℤ) * ((t : ℤ) ^ 4 + 1) -
            ((T : ℤ) + (t : ℤ) ^ 3) * (x : ℤ) := by ring
        rw [h1]
        have ht4z : (M : ℤ) ∣ (t : ℤ) ^ 4 + 1 := by exact_mod_cast ht4
        exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hxy_zM _) (dvd_mul_of_dvd_right ht4z _))
          (dvd_mul_of_dvd_left hTM _)
  obtain ⟨T, X, Y, hT_lt, hT4, hT_r1, hXY_T, hX, hXne, hY, hcopXY, hpowXY⟩ := hnorm
  have hT_m1 : T ≡ r1 [MOD m1] := by
    have hnr1 : ¬ p1 ∣ r1 := by
      intro hpr
      exact hp1.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow hpr (by decide : 4 ≠ 0))).mpr hr1_p)
    have hfour : T ^ 4 ≡ r1 ^ 4 [MOD m1] :=
      Nat.ModEq.add_right_cancel' 1
        ((Nat.modEq_zero_iff_dvd.mpr (hm1_M.trans hT4)).trans
          (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hr1_4)).symm)
    exact lift_unique_pow hp1 ho1 hnr1 ((ZMod.natCast_eq_natCast_iff T r1 p1).mp hT_r1) hfour
  have hm2_M : m2 ∣ M := by dsimp [M]; exact ⟨m1 * m3 * m4, by ring⟩
  have hm3_M : m3 ∣ M := by dsimp [M]; exact ⟨m1 * m2 * m4, by ring⟩
  have hm4_M : m4 ∣ M := by dsimp [M]; exact ⟨m1 * m2 * m3, by ring⟩
  obtain ⟨s2, hs2_mem, hT_m2⟩ := root_lift_mem hp2 ho2 hr2_lt hr2_4 (hm2_M.trans hT4)
  obtain ⟨s3, hs3_mem, hT_m3⟩ := root_lift_mem hp3 ho3 hr3_lt hr3_4 (hm3_M.trans hT4)
  obtain ⟨s4, hs4_mem, hT_m4⟩ := root_lift_mem hp4 ho4 hr4_lt hr4_4 (hm4_M.trans hT4)
  set q1 := m2 * m3 * m4
  set q2 := m1 * m3 * m4
  set q3 := m1 * m2 * m4
  set q4 := m1 * m2 * m3
  set c1 := q1 * modInv q1 m1
  set c2 := q2 * modInv q2 m2
  set c3 := q3 * modInv q3 m3
  set c4 := q4 * modInv q4 m4
  set T' := (((r1 * c1 % M + s2 * c2) % M + s3 * c3) % M + s4 * c4) % M
  have hT'_mod : T' ≡ r1 * c1 + s2 * c2 + s3 * c3 + s4 * c4 [MOD M] := by
    change T' % M = (r1 * c1 + s2 * c2 + s3 * c3 + s4 * c4) % M
    dsimp [T']
    simp [Nat.add_mod]
  have hc_mod (c' m q : ℕ) (hm1' : 1 < m) (h1 : c' % m = 1) (h0 : c' % q = 0) :
      c' ≡ 1 [MOD m] ∧ c' ≡ 0 [MOD q] :=
    ⟨by change c' % m = 1 % m; rw [h1, Nat.mod_eq_of_lt hm1'], h0⟩
  have hm1_gt : 1 < m1 := one_lt_pow₀ hp1.one_lt (by decide)
  have hm2_gt : 1 < m2 := one_lt_pow₀ hp2.one_lt (by decide)
  have hm3_gt : 1 < m3 := one_lt_pow₀ hp3.one_lt (by decide)
  have hm4_gt : 1 < m4 := one_lt_pow₀ hp4.one_lt (by decide)
  obtain ⟨h11, h10⟩ := hc_mod c1 m1 q1 hm1_gt hc1_1 hc1_0
  obtain ⟨h21, h20⟩ := hc_mod c2 m2 q2 hm2_gt hc2_1 hc2_0
  obtain ⟨h31, h30⟩ := hc_mod c3 m3 q3 hm3_gt hc3_1 hc3_0
  obtain ⟨h41, h40⟩ := hc_mod c4 m4 q4 hm4_gt hc4_1 hc4_0
  have hT'_m1 : T' ≡ r1 [MOD m1] := by
    have h0 := hT'_mod.of_dvd hm1_M
    have h2 : c2 ≡ 0 [MOD m1] := h20.of_dvd (by dsimp [q2]; exact ⟨m3 * m4, by ring⟩)
    have h3 : c3 ≡ 0 [MOD m1] := h30.of_dvd (by dsimp [q3]; exact ⟨m2 * m4, by ring⟩)
    have h4 : c4 ≡ 0 [MOD m1] := h40.of_dvd (by dsimp [q4]; exact ⟨m2 * m3, by ring⟩)
    have hsum := (((h11.mul_left r1).add (h2.mul_left s2)).add (h3.mul_left s3)).add (h4.mul_left s4)
    simpa using h0.trans hsum
  have hT'_m2 : T' ≡ s2 [MOD m2] := by
    have h0 := hT'_mod.of_dvd hm2_M
    have h1 : c1 ≡ 0 [MOD m2] := h10.of_dvd (by dsimp [q1]; exact ⟨m3 * m4, by ring⟩)
    have h3 : c3 ≡ 0 [MOD m2] := h30.of_dvd (by dsimp [q3]; exact ⟨m1 * m4, by ring⟩)
    have h4 : c4 ≡ 0 [MOD m2] := h40.of_dvd (by dsimp [q4]; exact ⟨m1 * m3, by ring⟩)
    have hsum := (((h1.mul_left r1).add (h21.mul_left s2)).add (h3.mul_left s3)).add (h4.mul_left s4)
    simpa using h0.trans hsum
  have hT'_m3 : T' ≡ s3 [MOD m3] := by
    have h0 := hT'_mod.of_dvd hm3_M
    have h1 : c1 ≡ 0 [MOD m3] := h10.of_dvd (by dsimp [q1]; exact ⟨m2 * m4, by ring⟩)
    have h2 : c2 ≡ 0 [MOD m3] := h20.of_dvd (by dsimp [q2]; exact ⟨m1 * m4, by ring⟩)
    have h4 : c4 ≡ 0 [MOD m3] := h40.of_dvd (by dsimp [q4]; exact ⟨m1 * m2, by ring⟩)
    have hsum := (((h1.mul_left r1).add (h2.mul_left s2)).add (h31.mul_left s3)).add (h4.mul_left s4)
    simpa using h0.trans hsum
  have hT'_m4 : T' ≡ s4 [MOD m4] := by
    have h0 := hT'_mod.of_dvd hm4_M
    have h1 : c1 ≡ 0 [MOD m4] := h10.of_dvd (by dsimp [q1]; exact ⟨m2 * m3, by ring⟩)
    have h2 : c2 ≡ 0 [MOD m4] := h20.of_dvd (by dsimp [q2]; exact ⟨m1 * m3, by ring⟩)
    have h3 : c3 ≡ 0 [MOD m4] := h30.of_dvd (by dsimp [q3]; exact ⟨m1 * m2, by ring⟩)
    have hsum := (((h1.mul_left r1).add (h2.mul_left s2)).add (h3.mul_left s3)).add (h41.mul_left s4)
    simpa using h0.trans hsum
  have hcp (a b' : ℕ) (ha : a.Prime) (hb' : b'.Prime) (hlt : a < b') : (a ^ 3).Coprime (b' ^ 3) :=
    ((ha.coprime_iff_not_dvd.mpr (fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq ha hb').mp hd; omega)).pow_left 3).pow_right 3
  have h12c := hcp p1 p2 hp1 hp2 h12
  have h13c := hcp p1 p3 hp1 hp3 (h12.trans h23)
  have h14c := hcp p1 p4 hp1 hp4 ((h12.trans h23).trans h34)
  have h23c := hcp p2 p3 hp2 hp3 h23
  have h24c := hcp p2 p4 hp2 hp4 (h23.trans h34)
  have h34c := hcp p3 p4 hp3 hp4 h34
  have hT_eq_T' : T = T' := by
    have hm12 : T ≡ T' [MOD m1 * m2] := (Nat.modEq_and_modEq_iff_modEq_mul h12c).mp ⟨hT_m1.trans hT'_m1.symm, hT_m2.trans hT'_m2.symm⟩
    have hm123 : T ≡ T' [MOD m1 * m2 * m3] := (Nat.modEq_and_modEq_iff_modEq_mul (h13c.mul_left h23c)).mp ⟨hm12, hT_m3.trans hT'_m3.symm⟩
    have hmM : T ≡ T' [MOD M] := (Nat.modEq_and_modEq_iff_modEq_mul ((h14c.mul_left h24c).mul_left h34c)).mp ⟨hm123, hT_m4.trans hT'_m4.symm⟩
    have hT'_lt : T' < M := Nat.mod_lt _ hMpos
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hT_lt, Nat.mod_eq_of_lt hT'_lt] using hmM
  have heuc : euclidCheck M 100 M T 0 1 = true := by
    rw [hT_eq_T']
    have h2 := List.all_eq_true.mp hall s2 hs2_mem
    have h3 := List.all_eq_true.mp h2 s3 hs3_mem
    exact List.all_eq_true.mp h3 s4 hs4_mem
  have hbad := euclidCheck_sound (M := M) (T := T) (X := X) (Y := Y)
    (by exact_mod_cast hbig) hXY_T hX hXne hY hcopXY 100 M T 0 1 true
    (by ring) (by nlinarith [show 0 < Hcap by decide]) hT_lt (by decide)
    (by simp) (by simp) heuc
  exact badCandidate_false hMpos hc2 hk2 hodd_c hodd_k (hpowXY.trans hMeq) hbad

set_option maxHeartbeats 4000000 in
private theorem chunk_01 : checkFilter (fun e1 e2 e3 => decide (e1.1 = 17 ∧ e2.1 = 41 ∧ e3.1 = 73)) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk_02 : checkFilter (fun e1 e2 e3 => decide (e1.1 = 17 ∧ e2.1 = 41 ∧ (e3.1 = 89 ∨ e3.1 = 97))) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk_03 : checkFilter (fun e1 e2 e3 => decide (e1.1 = 17 ∧ e2.1 = 41 ∧ 113 ≤ e3.1)) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk_04 : checkFilter (fun e1 e2 _ => decide (e1.1 = 17 ∧ e2.1 = 73)) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk_05 : checkFilter (fun e1 e2 _ => decide ((e1.1 = 17 ∧ 89 ≤ e2.1) ∨ 41 ≤ e1.1)) = true := by
  decide +kernel

private theorem checkFilter_extract {P : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → Bool}
    (hc : checkFilter P = true)
    {e1 e2 e3 e4 : ℕ × ℕ × ℕ}
    (h1 : e1 ∈ p18) (h2 : e2 ∈ p18) (h3 : e3 ∈ p18) (h4 : e4 ∈ p18)
    (h12 : e1.1 < e2.1) (h23 : e2.1 < e3.1) (h34 : e3.1 < e4.1)
    (hbnd : e1.1 * e2.1 * e3.1 * e4.1 * e4.2.2 ≤ Bcap)
    (hP : P e1 e2 e3 = true) :
    checkTuple e1.1 e1.2.1 e2.1 e2.2.1 e3.1 e3.2.1 e4.1 e4.2.1 = true := by
  unfold checkFilter at hc
  have s1 := List.all_eq_true.mp hc e1 h1
  have s2 := List.all_eq_true.mp s1 e2 h2
  simp only [h12, decide_true, ↓reduceIte] at s2
  have s3 := List.all_eq_true.mp s2 e3 h3
  simp only [h23, decide_true, hP, Bool.and_self, ↓reduceIte] at s3
  unfold checkE4 at s3
  have s4 := List.all_eq_true.mp s3 e4 h4
  simpa only [h34, hbnd, and_self, decide_true, ↓reduceIte] using s4

private theorem all_w5_checked
    {e1 e2 e3 e4 : ℕ × ℕ × ℕ}
    (h1 : e1 ∈ p18) (h2 : e2 ∈ p18) (h3 : e3 ∈ p18) (h4 : e4 ∈ p18)
    (h12 : e1.1 < e2.1) (h23 : e2.1 < e3.1) (h34 : e3.1 < e4.1)
    (hbnd : e1.1 * e2.1 * e3.1 * e4.1 * e4.2.2 ≤ Bcap) :
    checkTuple e1.1 e1.2.1 e2.1 e2.2.1 e3.1 e3.2.1 e4.1 e4.2.1 = true := by
  have hmem_e1 : ∀ e ∈ p18, e.1 = 17 ∨ 41 ≤ e.1 := by decide +kernel
  have hmem_gt17 : ∀ e ∈ p18, 17 < e.1 → e.1 = 41 ∨ e.1 = 73 ∨ 89 ≤ e.1 := by decide +kernel
  have hmem_gt41 : ∀ e ∈ p18, 41 < e.1 → e.1 = 73 ∨ e.1 = 89 ∨ e.1 = 97 ∨ 113 ≤ e.1 := by decide +kernel
  rcases hmem_e1 e1 h1 with he1 | he1
  · rcases hmem_gt17 e2 h2 (by omega) with he2 | he2 | he2
    · rcases hmem_gt41 e3 h3 (by omega) with he3 | he3 | he3 | he3
      · exact checkFilter_extract chunk_01 h1 h2 h3 h4 h12 h23 h34 hbnd (by simp [he1, he2, he3])
      · exact checkFilter_extract chunk_02 h1 h2 h3 h4 h12 h23 h34 hbnd (by simp [he1, he2, he3])
      · exact checkFilter_extract chunk_02 h1 h2 h3 h4 h12 h23 h34 hbnd (by simp [he1, he2, he3])
      · exact checkFilter_extract chunk_03 h1 h2 h3 h4 h12 h23 h34 hbnd (by simp [he1, he2, he3])
    · exact checkFilter_extract chunk_04 h1 h2 h3 h4 h12 h23 h34 hbnd (by simp [he1, he2])
    · exact checkFilter_extract chunk_05 h1 h2 h3 h4 h12 h23 h34 hbnd (by simp [he1, he2])
  · exact checkFilter_extract chunk_05 h1 h2 h3 h4 h12 h23 h34 hbnd (by simp [he1])

private theorem p18_complete :
    ∀ p : Fin 498, p.val.Prime → p.val % 8 = 1 → ∃ e ∈ p18, e.1 = p.val := by decide +kernel

private theorem p18_next_sound :
    ∀ e ∈ p18, ∀ q : Fin 522, e.1 < q.val → q.val < e.2.2 → q.val.Prime → q.val % 8 = 1 → False := by
  decide +kernel

private theorem p18_next_le : ∀ e ∈ p18, e.2.2 ≤ 521 := by decide +kernel

private theorem prime_card_le_five {b : ℕ} (hb : b ≤ Bcap) (hsq : Squarefree b)
    (hres : ∀ p ∈ b.primeFactors, p % 8 = 1) : b.primeFactors.card ≤ 5 := by
  by_contra! hgt
  have hpos_b : 0 < b := by
    by_contra! hz
    have : b = 0 := by omega
    subst this; simp at hgt
  let l := b.primeFactors.sort (· ≤ ·)
  have hlen : 6 ≤ l.length := by rw [Finset.length_sort]; omega
  have hnd : l.Nodup := b.primeFactors.sort_nodup (· ≤ ·)
  have hlt : l.Pairwise (· < ·) := (Finset.pairwise_sort b.primeFactors (· ≤ ·)).and hnd |>.imp
    (fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne)
  have hmem : ∀ p ∈ l, p.Prime ∧ p % 8 = 1 := by
    intro p hp
    have hpf : p ∈ b.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    exact ⟨(Nat.mem_primeFactors.mp hpf).1, hres p hpf⟩
  have hprod : l.prod = b := by
    have hperm : l.Perm b.primeFactors.toList := b.primeFactors.sort_perm_toList (· ≤ ·)
    rw [hperm.prod_eq, Finset.prod_toList]
    exact Nat.prod_primeFactors_of_squarefree hsq
  have htake : (l.take 6).prod ∣ l.prod := by
    refine ⟨(l.drop 6).prod, ?_⟩
    rw [← List.prod_append, List.take_append_drop]
  have hle_prod : (l.take 6).prod ≤ b := hprod ▸ Nat.le_of_dvd (hprod ▸ hpos_b) htake
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, rest⟩⟩⟩⟩⟩⟩
  all_goals simp at hlen
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hlt
  have h01 : a0 < a1 := hlt.1.1
  have h12 : a1 < a2 := hlt.2.1.1
  have h23 : a2 < a3 := hlt.2.2.1.1
  have h34 : a3 < a4 := hlt.2.2.2.1.1
  have h45 : a4 < a5 := hlt.2.2.2.2.1.1
  have ha0 := hmem a0 (by simp)
  have ha1 := hmem a1 (by simp)
  have ha2 := hmem a2 (by simp)
  have ha3 := hmem a3 (by simp)
  have ha4 := hmem a4 (by simp)
  have ha5 := hmem a5 (by simp)
  have step : ∀ p : Fin 114, p.val.Prime → p.val % 8 = 1 →
      p.val ∈ [17, 41, 73, 89, 97, 113] := by decide +kernel
  have c0 : 17 ≤ a0 := by by_contra! h; have := step ⟨a0, by omega⟩ ha0.1 ha0.2; dsimp at this; simp at this; omega
  have c1 : 41 ≤ a1 := by by_contra! h; have := step ⟨a1, by omega⟩ ha1.1 ha1.2; dsimp at this; simp at this; omega
  have c2 : 73 ≤ a2 := by by_contra! h; have := step ⟨a2, by omega⟩ ha2.1 ha2.2; dsimp at this; simp at this; omega
  have c3 : 89 ≤ a3 := by by_contra! h; have := step ⟨a3, by omega⟩ ha3.1 ha3.2; dsimp at this; simp at this; omega
  have c4 : 97 ≤ a4 := by by_contra! h; have := step ⟨a4, by omega⟩ ha4.1 ha4.2; dsimp at this; simp at this; omega
  have c5 : 113 ≤ a5 := by by_contra! h; have := step ⟨a5, by omega⟩ ha5.1 ha5.2; dsimp at this; simp at this; omega
  simp only [List.take, List.prod_cons, List.prod_nil, mul_one] at hle_prod
  have hbig : 17 * (41 * (73 * (89 * (97 * 113)))) ≤ a0 * (a1 * (a2 * (a3 * (a4 * a5)))) := by gcongr
  dsimp [Bcap] at hb
  omega

private theorem no_omega_five {b k x y : ℕ} (hb : b ≤ Bcap) (hcard : b.primeFactors.card = 5)
    (hsq : Squarefree b) (hres : ∀ p ∈ b.primeFactors, p % 8 = 1)
    (hk2 : 2 ≤ k) (kres : ∀ p ∈ k.primeFactors, p % 8 = 1)
    (hb16 : b % 16 = 1) (hx : 0 < x) (hxy : x < y) (hy : y ≤ Hcap)
    (hcop : x.Coprime y) (heq : x ^ 4 + y ^ 4 = b ^ 3 * k ^ 2) : False := by
  let l := b.primeFactors.sort (· ≤ ·)
  have hlen : l.length = 5 := by rw [Finset.length_sort]; exact hcard
  have hnd : l.Nodup := b.primeFactors.sort_nodup (· ≤ ·)
  have hlt : l.Pairwise (· < ·) := (Finset.pairwise_sort b.primeFactors (· ≤ ·)).and hnd |>.imp
    (fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne)
  have hmem : ∀ p ∈ l, p.Prime ∧ p % 8 = 1 := by
    intro p hp
    have hpf : p ∈ b.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    exact ⟨(Nat.mem_primeFactors.mp hpf).1, hres p hpf⟩
  have hprod : l.prod = b := by
    have hperm : l.Perm b.primeFactors.toList := b.primeFactors.sort_perm_toList (· ≤ ·)
    rw [hperm.prod_eq, Finset.prod_toList]
    exact Nat.prod_primeFactors_of_squarefree hsq
  rcases l with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | _⟩⟩⟩⟩⟩
  all_goals simp at hlen
  simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hlt
  obtain ⟨⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩ := hlt
  have hp1 := hmem p1 (by simp)
  have hp2 := hmem p2 (by simp)
  have hp3 := hmem p3 (by simp)
  have hp4 := hmem p4 (by simp)
  have hp5 := hmem p5 (by simp)
  have hodd_b : Odd b := Nat.odd_iff.mpr (by omega)
  have hodd_k : Odd k := by
    rcases Nat.even_or_odd k with hev | hod
    · have h2k : 2 ∣ k := even_iff_two_dvd.mp hev
      have h2m : 2 ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2k, by omega⟩
      have := kres 2 h2m
      omega
    · exact hod
  have hsm3 : ∀ p : Fin 74, p.val.Prime → p.val % 8 = 1 → p.val = 17 ∨ p.val = 41 ∨ p.val = 73 := by
    decide +kernel
  have hlb1 : 17 ≤ p1 := by
    by_contra! h; have := hsm3 ⟨p1, by omega⟩ hp1.1 hp1.2; dsimp at this; omega
  have hlb2 : 41 ≤ p2 := by
    by_contra! h; have := hsm3 ⟨p2, by omega⟩ hp2.1 hp2.2; dsimp at this; omega
  have hlb3 : 73 ≤ p3 := by
    by_contra! h; have := hsm3 ⟨p3, by omega⟩ hp3.1 hp3.2; dsimp at this; omega
  have hp4_lt : p4 < 498 := by
    by_contra! hge
    have : 17 * (41 * (73 * (498 * 498))) ≤ p1 * (p2 * (p3 * (p4 * p5))) := by
      gcongr; omega
    dsimp [Bcap] at hb
    omega
  obtain ⟨e1, he1m, he1eq⟩ := p18_complete ⟨p1, by omega⟩ hp1.1 hp1.2
  obtain ⟨e2, he2m, he2eq⟩ := p18_complete ⟨p2, by omega⟩ hp2.1 hp2.2
  obtain ⟨e3, he3m, he3eq⟩ := p18_complete ⟨p3, by omega⟩ hp3.1 hp3.2
  obtain ⟨e4, he4m, he4eq⟩ := p18_complete ⟨p4, hp4_lt⟩ hp4.1 hp4.2
  dsimp at he1eq he2eq he3eq he4eq
  have hp5_ge : e4.2.2 ≤ p5 := by
    by_contra! hlt5
    have hle := p18_next_le e4 he4m
    exact p18_next_sound e4 he4m ⟨p5, by omega⟩ (by dsimp; omega) (by dsimp; omega) hp5.1 hp5.2
  have hbnd : e1.1 * e2.1 * e3.1 * e4.1 * e4.2.2 ≤ Bcap := by
    have hle : p1 * p2 * p3 * p4 * e4.2.2 ≤ p1 * (p2 * (p3 * (p4 * p5))) := by
      have : p1 * p2 * p3 * p4 * e4.2.2 = p1 * (p2 * (p3 * (p4 * e4.2.2))) := by ring
      rw [this]; gcongr
    rw [he1eq, he2eq, he3eq, he4eq]
    omega
  have hchk := all_w5_checked he1m he2m he3m he4m (by omega) (by omega) (by omega) hbnd
  rw [he1eq, he2eq, he3eq, he4eq] at hchk
  exact exclude_tuple (c := p5) hp1.1 hp2.1 hp3.1 hp4.1
    h12 h23 h34 (by omega) (by omega) (by omega) (by omega)
    (by rw [← hprod]; ring) (by omega) hk2 hodd_b hodd_k hx hxy hy hcop heq hchk

end ExcludeOmegaGe5

section Cofactors1097To1217

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem no_cofactor_1097 {b x y : ℕ} (bound : b ≤ 13690944693) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1097 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(0, 7), (0, 31), (1, 0), (1, 12), (1, 16), (1, 28), (4, 7), (4, 15), (4, 31), (4, 39), (9, 16), (9, 28), (16, 7), (16, 15), (16, 31), (16, 39), (25, 0), (25, 12), (25, 16), (25, 28), (33, 16), (33, 28), (36, 7), (36, 31)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1097 13690944693 34 4876 117024 (-585) 928 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-585) 928 [(0, 7), (0, 15), (1, 0), (1, 12), (4, 7), (4, 15), (9, 0), (9, 12)] [(0, 1), (1, 0), (1, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-585) 928 4876 4932 117024 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem no_cofactor_1129 {b x y : ℕ} (bound : b ≤ 13431005898) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1129 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(8, 7), (8, 15), (8, 31), (8, 39), (9, 4), (9, 40), (12, 7), (12, 31), (17, 4), (17, 24), (17, 36), (17, 40), (24, 7), (24, 31), (33, 4), (33, 40), (41, 4), (41, 24), (41, 36), (41, 40), (44, 7), (44, 15), (44, 31), (44, 39)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1129 13431005898 34 4830 115920 (-329) 1080 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-329) 1080 [(1, 4), (1, 8), (8, 7), (8, 15), (9, 4), (9, 8), (12, 7), (12, 15)] [(0, 1), (2, 0), (2, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-329) 1080 4830 4886 115920 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem no_cofactor_1153 {b x y : ℕ} (bound : b ≤ 13243973291) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1153 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(17, 16), (17, 28), (20, 7), (20, 31), (32, 7), (32, 31), (41, 16), (41, 28)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1153 13243973291 34 4796 115104 (-1025) 528 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-1025) 528 [(0, 7), (0, 15), (1, 0), (1, 12), (4, 7), (4, 15), (9, 0), (9, 12)] [(2, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-1025) 528 4796 4852 115104 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem no_cofactor_1193 {b x y : ℕ} (bound : b ≤ 12946256441) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1193 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(0, 1), (0, 25), (7, 0), (7, 4), (7, 16), (7, 36), (12, 1), (12, 25), (15, 4), (15, 16), (16, 1), (16, 9), (16, 25), (16, 33), (28, 1), (28, 9), (28, 25), (28, 33), (31, 0), (31, 4), (31, 16), (31, 36), (39, 4), (39, 16)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1193 12946256441 35 4742 113808 (-855) 832 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-855) 832 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(0, 1), (1, 0), (1, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-855) 832 4742 4798 113808 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem no_cofactor_1201 {b x y : ℕ} (bound : b ≤ 12888701417) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1201 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(1, 32), (1, 44), (4, 23), (4, 47), (16, 23), (16, 47), (25, 32), (25, 44)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1201 12888701417 35 4732 113568 (-49) 1200 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-49) 1200 [(0, 7), (0, 15), (1, 0), (1, 12), (4, 7), (4, 15), (9, 0), (9, 12)] [(1, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-49) 1200 4732 4788 113568 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem no_cofactor_1217 {b x y : ℕ} (bound : b ≤ 12775486546) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 1217 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(17, 32), (17, 44), (20, 23), (20, 47), (32, 23), (32, 47), (41, 32), (41, 44)]
  refine OMA.R_mo_191889_R1_H3_R1_H2_R1.exclude_fixed_cofactor_pub 1217 12775486546 35 4710 113040 (-705) 992 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply OMA.R_mo_191889_R1_H3_R1_H2_R1.cubic_classes_pub (-705) 992 [(0, 7), (0, 15), (1, 0), (1, 12), (4, 7), (4, 15), (9, 0), (9, 12)] [(2, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 10, 6), (7, 6, 10, 6), (11, 3, 9, 5), (13, 3, 9, 5), (17, 11, 9, 5), (19, 2, 8, 4), (23, 12, 8, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 7, 3), (43, 26, 7, 3), (47, 1, 7, 3), (53, 21, 7, 3)]
    apply OMA.R_mo_191889_R1_H3_R1_H2_R1.grid_sieve_fast (-705) 992 4710 4766 113040 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

end Cofactors1097To1217

set_option maxRecDepth 16000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_191889_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 b k x y blo _ sq bpr k1097 kpr filters tri hx hxy hy hc he cut
  by_cases hlt0 : k < 1241
  · have tab : ∀ i : Fin 144, (∀ p ∈ (1097 + i.val).primeFactors, p % 8 = 1) →
        1097 + i.val ∈ [1097, 1129, 1153, 1193, 1201, 1217] := by decide +kernel
    have mem := tab ⟨k - 1097, by omega⟩ (by simpa [show 1097 + (k - 1097) = k by omega] using kpr)
    rw [show 1097 + (k - 1097) = k by omega] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact no_cofactor_1097 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1097) (by decide)) hc he
    · exact no_cofactor_1129 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1129) (by decide)) hc he
    · exact no_cofactor_1153 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1153) (by decide)) hc he
    · exact no_cofactor_1193 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1193) (by decide)) hc he
    · exact no_cofactor_1201 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1201) (by decide)) hc he
    · exact no_cofactor_1217 (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (le_refl 1217) (by decide)) hc he
  have hb1241 : b ≤ 12610238874 := OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (show 1241 ≤ k by omega) (by decide)
  have hcard5 : b.primeFactors.card ≤ 5 := prime_card_le_five hb1241 sq bpr
  have hcard4 : b.primeFactors.card ≤ 4 := by
    by_contra! hgt
    have hc5 : b.primeFactors.card = 5 := by omega
    exact no_omega_five hb1241 hc5 sq bpr (by omega) kpr filters.1 hx hxy hy hc he
  by_cases hlt1 : k < 1481
  · have kle : k ≤ 1433 := by
      by_contra! hgt
      have gap : ∀ i : Fin 47, ¬ (∀ p ∈ (1434 + i.val).primeFactors, p % 8 = 1) := by decide +kernel
      exact gap ⟨k - 1434, by omega⟩ (by simpa [show 1434 + (k - 1434) = k by omega] using kpr)
    exact h1 b k x y blo hb1241 hcard4 sq bpr (by omega) kle kpr filters tri hx hxy hy hc he cut
  by_cases hlt2 : k < 1721
  · have kle : k ≤ 1697 := by
      by_contra! hgt
      have gap : ∀ i : Fin 23, ¬ (∀ p ∈ (1698 + i.val).primeFactors, p % 8 = 1) := by decide +kernel
      exact gap ⟨k - 1698, by omega⟩ (by simpa [show 1698 + (k - 1698) = k by omega] using kpr)
    exact h2 b k x y blo (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (show 1481 ≤ k by omega) (by decide))
      hcard4 sq bpr (by omega) kle kpr filters tri hx hxy hy hc he cut
  by_cases hlt3 : k < 2137
  · have kle : k ≤ 2129 := by
      by_contra! hgt
      have gap : ∀ i : Fin 7, ¬ (∀ p ∈ (2130 + i.val).primeFactors, p % 8 = 1) := by decide +kernel
      exact gap ⟨k - 2130, by omega⟩ (by simpa [show 2130 + (k - 2130) = k by omega] using kpr)
    exact h3 b k x y blo (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (show 1721 ≤ k by omega) (by decide))
      hcard4 sq bpr (by omega) kle kpr filters tri hx hxy hy hc he cut
  exact h4 b k x y blo (OMA.R_mo_191889_R1_H3_R1_H2_R1.census_cap cut (show 2137 ≤ k by omega) (by decide))
    hcard4 sq bpr (by omega) kpr filters tri hx hxy hy hc he cut

end OMA.R_mo_191889_R1_H3_R1_H2_R1_H4_R1
