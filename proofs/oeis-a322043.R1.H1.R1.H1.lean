import OMAReductions.R_oeis_a322043_R1_H1_R1

-- Step oeis-a322043.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a322043.R1.H1.R1
-- Credit: @seionwon
-- H1 := ∀ m : ℕ, 0 < m → m ≤ 300 → OMA.S_oeis_a322043.Z (53 + 429 * m * (m + 1) / 2)
--
-- Self-contained proof via:
-- 1. Hurwitz quaternion arithmetic, Jacobi's four-square theorem, and the Lipschitz
--    quaternion Hecke operator T(p^2) on the A_3 spherical harmonic sum sA3, yielding
--    sA3 (429 * (2 * m + 1)^2) = 0 for every m : ℕ.
-- 2. Finite-product Jacobi triple product, Jacobi's triple-theta product identity,
--    theta log-derivative Wronskians, and Macdonald's A_3 identity
--    -48 * [x^k] ∏_{m=1}^k (1 - x^m)^15 = [q^(8k+5)] W3(f1, f2, f3) = sA3(8k+5).

namespace OeisA322043Part1

open Finset Quaternion

/-! ### Section 1A: Hurwitz and Lipschitz Quaternions inside `ℍ[ℚ]` -/

def ofDoubled (a b c d : ℤ) : ℍ[ℚ] :=
  ⟨(a : ℚ) / 2, (b : ℚ) / 2, (c : ℚ) / 2, (d : ℚ) / 2⟩

def ofInt4 (t x y z : ℤ) : ℍ[ℚ] :=
  ⟨(t : ℚ), (x : ℚ), (y : ℚ), (z : ℚ)⟩

def ofPure3 (a b c : ℤ) : ℍ[ℚ] :=
  ⟨0, (a : ℚ), (b : ℚ), (c : ℚ)⟩

lemma ofDoubled_eq_iff {a1 b1 c1 d1 a2 b2 c2 d2 : ℤ} :
    ofDoubled a1 b1 c1 d1 = ofDoubled a2 b2 c2 d2 ↔ a1 = a2 ∧ b1 = b2 ∧ c1 = c2 ∧ d1 = d2 := by
  constructor
  · intro h
    have hre := congrArg QuaternionAlgebra.re h
    have hi := congrArg QuaternionAlgebra.imI h
    have hj := congrArg QuaternionAlgebra.imJ h
    have hk := congrArg QuaternionAlgebra.imK h
    simp only [ofDoubled] at hre hi hj hk
    exact ⟨by exact_mod_cast (show (a1 : ℚ) = a2 by linarith),
           by exact_mod_cast (show (b1 : ℚ) = b2 by linarith),
           by exact_mod_cast (show (c1 : ℚ) = c2 by linarith),
           by exact_mod_cast (show (d1 : ℚ) = d2 by linarith)⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

lemma ofDoubled_injective : Function.Injective (fun p : ℤ × ℤ × ℤ × ℤ => ofDoubled p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  intro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ofDoubled_eq_iff.mp h
  rfl

lemma ofInt4_eq_ofDoubled (t x y z : ℤ) :
    ofInt4 t x y z = ofDoubled (2 * t) (2 * x) (2 * y) (2 * z) := by
  ext <;> simp [ofInt4, ofDoubled]

lemma ofInt4_eq_iff {a1 b1 c1 d1 a2 b2 c2 d2 : ℤ} :
    ofInt4 a1 b1 c1 d1 = ofInt4 a2 b2 c2 d2 ↔ a1 = a2 ∧ b1 = b2 ∧ c1 = c2 ∧ d1 = d2 := by
  rw [ofInt4_eq_ofDoubled, ofInt4_eq_ofDoubled, ofDoubled_eq_iff]
  omega

lemma ofInt4_injective : Function.Injective (fun p : ℤ × ℤ × ℤ × ℤ => ofInt4 p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  intro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ofInt4_eq_iff.mp h
  rfl

lemma ofPure3_injective : Function.Injective (fun p : ℤ × ℤ × ℤ => ofPure3 p.1 p.2.1 p.2.2) := by
  intro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
  have hi := congrArg QuaternionAlgebra.imI h
  have hj := congrArg QuaternionAlgebra.imJ h
  have hk := congrArg QuaternionAlgebra.imK h
  simp only [ofPure3] at hi hj hk
  have ha : a1 = a2 := by exact_mod_cast hi
  have hb : b1 = b2 := by exact_mod_cast hj
  have hc : c1 = c2 := by exact_mod_cast hk
  simp [ha, hb, hc]

lemma ofDoubled_mul_eq (a1 b1 c1 d1 a2 b2 c2 d2 : ℤ) :
    ofDoubled a1 b1 c1 d1 * ofDoubled a2 b2 c2 d2 =
      ⟨((a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2 : ℤ) : ℚ) / 4,
       ((a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2 : ℤ) : ℚ) / 4,
       ((a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2 : ℤ) : ℚ) / 4,
       ((a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2 : ℤ) : ℚ) / 4⟩ := by
  ext
  · rw [Quaternion.re_mul]; simp only [ofDoubled]; push_cast; ring
  · rw [Quaternion.imI_mul]; simp only [ofDoubled]; push_cast; ring
  · rw [Quaternion.imJ_mul]; simp only [ofDoubled]; push_cast; ring
  · rw [Quaternion.imK_mul]; simp only [ofDoubled]; push_cast; ring

lemma ofInt4_mul_eq (a1 b1 c1 d1 a2 b2 c2 d2 : ℤ) :
    ofInt4 a1 b1 c1 d1 * ofInt4 a2 b2 c2 d2 =
      ofInt4 (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2)
             (a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2)
             (a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2)
             (a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2) := by
  ext
  · rw [Quaternion.re_mul]; simp only [ofInt4]; push_cast; ring
  · rw [Quaternion.imI_mul]; simp only [ofInt4]; push_cast; ring
  · rw [Quaternion.imJ_mul]; simp only [ofInt4]; push_cast; ring
  · rw [Quaternion.imK_mul]; simp only [ofInt4]; push_cast; ring

def IsHurwitz (q : ℍ[ℚ]) : Prop :=
  ∃ a b c d : ℤ, a % 2 = b % 2 ∧ a % 2 = c % 2 ∧ a % 2 = d % 2 ∧ q = ofDoubled a b c d

def IsLipschitz (q : ℍ[ℚ]) : Prop :=
  ∃ t x y z : ℤ, q = ofInt4 t x y z

lemma IsLipschitz.isHurwitz {q : ℍ[ℚ]} (hq : IsLipschitz q) : IsHurwitz q := by
  obtain ⟨t, x, y, z, rfl⟩ := hq
  refine ⟨2 * t, 2 * x, 2 * y, 2 * z, by omega, by omega, by omega, ofInt4_eq_ofDoubled t x y z⟩

lemma isHurwitz_zero : IsHurwitz 0 :=
  ⟨0, 0, 0, 0, rfl, rfl, rfl, by ext <;> simp [ofDoubled]⟩

lemma isHurwitz_one : IsHurwitz 1 :=
  ⟨2, 0, 0, 0, rfl, rfl, rfl, by ext <;> simp [ofDoubled]⟩

lemma isHurwitz_intCast (n : ℤ) : IsHurwitz (n : ℍ[ℚ]) :=
  ⟨2 * n, 0, 0, 0, by omega, by omega, by omega, by ext <;> simp [ofDoubled]⟩

lemma isHurwitz_natCast (n : ℕ) : IsHurwitz (n : ℍ[ℚ]) := by
  simpa using isHurwitz_intCast (n : ℤ)

lemma isHurwitz_neg {q : ℍ[ℚ]} (hq : IsHurwitz q) : IsHurwitz (-q) := by
  obtain ⟨a, b, c, d, hab, hac, had, rfl⟩ := hq
  refine ⟨-a, -b, -c, -d, by omega, by omega, by omega, ?_⟩
  ext
  · rw [Quaternion.re_neg]; simp [ofDoubled, neg_div]
  · rw [Quaternion.imI_neg]; simp [ofDoubled, neg_div]
  · rw [Quaternion.imJ_neg]; simp [ofDoubled, neg_div]
  · rw [Quaternion.imK_neg]; simp [ofDoubled, neg_div]

lemma isHurwitz_star {q : ℍ[ℚ]} (hq : IsHurwitz q) : IsHurwitz (star q) := by
  obtain ⟨a, b, c, d, hab, hac, had, rfl⟩ := hq
  refine ⟨a, -b, -c, -d, by omega, by omega, by omega, ?_⟩
  ext
  · rw [Quaternion.re_star]; simp [ofDoubled]
  · rw [Quaternion.imI_star]; simp [ofDoubled, neg_div]
  · rw [Quaternion.imJ_star]; simp [ofDoubled, neg_div]
  · rw [Quaternion.imK_star]; simp [ofDoubled, neg_div]

lemma isHurwitz_add {q₁ q₂ : ℍ[ℚ]} (h₁ : IsHurwitz q₁) (h₂ : IsHurwitz q₂) : IsHurwitz (q₁ + q₂) := by
  obtain ⟨a1, b1, c1, d1, h1b, h1c, h1d, rfl⟩ := h₁
  obtain ⟨a2, b2, c2, d2, h2b, h2c, h2d, rfl⟩ := h₂
  refine ⟨a1 + a2, b1 + b2, c1 + c2, d1 + d2, by omega, by omega, by omega, ?_⟩
  ext
  · rw [Quaternion.re_add]; simp only [ofDoubled]; push_cast; ring
  · rw [Quaternion.imI_add]; simp only [ofDoubled]; push_cast; ring
  · rw [Quaternion.imJ_add]; simp only [ofDoubled]; push_cast; ring
  · rw [Quaternion.imK_add]; simp only [ofDoubled]; push_cast; ring

lemma isHurwitz_sub {q₁ q₂ : ℍ[ℚ]} (h₁ : IsHurwitz q₁) (h₂ : IsHurwitz q₂) : IsHurwitz (q₁ - q₂) := by
  rw [sub_eq_add_neg]; exact isHurwitz_add h₁ (isHurwitz_neg h₂)

private lemma mul_doubled_exists (a1 b1 c1 d1 a2 b2 c2 d2 : ℤ)
    (h1b : a1 % 2 = b1 % 2) (h1c : a1 % 2 = c1 % 2) (h1d : a1 % 2 = d1 % 2)
    (h2b : a2 % 2 = b2 % 2) (h2c : a2 % 2 = c2 % 2) (h2d : a2 % 2 = d2 % 2) :
    ∃ k0 k1 k2 k3 : ℤ,
      2 * k0 = a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2 ∧
      2 * k1 = a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2 ∧
      2 * k2 = a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2 ∧
      2 * k3 = a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2 ∧
      k0 % 2 = k1 % 2 ∧ k0 % 2 = k2 % 2 ∧ k0 % 2 = k3 % 2 := by
  have mod2_eq : ∀ u v : ℤ, (∃ w : ℤ, u - v = 2 * w) → u % 2 = v % 2 := by
    intro u v ⟨w, hw⟩; omega
  set r1 := a1 % 2; set r2 := a2 % 2
  have hr1 : r1 = 0 ∨ r1 = 1 := by omega
  have hr2 : r2 = 0 ∨ r2 = 1 := by omega
  have ha1 : a1 = 2 * (a1 / 2) + r1 := by omega
  have hb1 : b1 = 2 * (b1 / 2) + r1 := by omega
  have hc1 : c1 = 2 * (c1 / 2) + r1 := by omega
  have hd1 : d1 = 2 * (d1 / 2) + r1 := by omega
  have ha2 : a2 = 2 * (a2 / 2) + r2 := by omega
  have hb2 : b2 = 2 * (b2 / 2) + r2 := by omega
  have hc2 : c2 = 2 * (c2 / 2) + r2 := by omega
  have hd2 : d2 = 2 * (d2 / 2) + r2 := by omega
  set A1 := a1 / 2; set B1 := b1 / 2; set C1 := c1 / 2; set D1 := d1 / 2
  set A2 := a2 / 2; set B2 := b2 / 2; set C2 := c2 / 2; set D2 := d2 / 2
  rw [ha1, hb1, hc1, hd1, ha2, hb2, hc2, hd2]
  rcases hr1 with h1 | h1 <;> rcases hr2 with h2 | h2 <;> rw [h1, h2]
  · refine ⟨2*(A1*A2-B1*B2-C1*C2-D1*D2),
            2*(A1*B2+B1*A2+C1*D2-D1*C2),
            2*(A1*C2-B1*D2+C1*A2+D1*B2),
            2*(A1*D2+B1*C2-C1*B2+D1*A2),
            by ring, by ring, by ring, by ring,
            mod2_eq _ _ ⟨(A1*A2-B1*B2-C1*C2-D1*D2)-(A1*B2+B1*A2+C1*D2-D1*C2), by ring⟩,
            mod2_eq _ _ ⟨(A1*A2-B1*B2-C1*C2-D1*D2)-(A1*C2-B1*D2+C1*A2+D1*B2), by ring⟩,
            mod2_eq _ _ ⟨(A1*A2-B1*B2-C1*C2-D1*D2)-(A1*D2+B1*C2-C1*B2+D1*A2), by ring⟩⟩
  · refine ⟨2*(A1*A2-B1*B2-C1*C2-D1*D2) + (A1-B1-C1-D1),
            2*(A1*B2+B1*A2+C1*D2-D1*C2) + (A1+B1+C1-D1),
            2*(A1*C2-B1*D2+C1*A2+D1*B2) + (A1-B1+C1+D1),
            2*(A1*D2+B1*C2-C1*B2+D1*A2) + (A1+B1-C1+D1),
            by ring, by ring, by ring, by ring,
            mod2_eq _ _ ⟨(A1*A2-B1*B2-C1*C2-D1*D2)-(A1*B2+B1*A2+C1*D2-D1*C2)-B1-C1, by ring⟩,
            mod2_eq _ _ ⟨(A1*A2-B1*B2-C1*C2-D1*D2)-(A1*C2-B1*D2+C1*A2+D1*B2)-C1-D1, by ring⟩,
            mod2_eq _ _ ⟨(A1*A2-B1*B2-C1*C2-D1*D2)-(A1*D2+B1*C2-C1*B2+D1*A2)-B1-D1, by ring⟩⟩
  · refine ⟨2*(A1*A2-B1*B2-C1*C2-D1*D2) + (A2-B2-C2-D2),
            2*(A1*B2+B1*A2+C1*D2-D1*C2) + (B2+A2+D2-C2),
            2*(A1*C2-B1*D2+C1*A2+D1*B2) + (C2-D2+A2+B2),
            2*(A1*D2+B1*C2-C1*B2+D1*A2) + (D2+C2-B2+A2),
            by ring, by ring, by ring, by ring,
            mod2_eq _ _ ⟨(A1*A2-B1*B2-C1*C2-D1*D2)-(A1*B2+B1*A2+C1*D2-D1*C2)-B2-D2, by ring⟩,
            mod2_eq _ _ ⟨(A1*A2-B1*B2-C1*C2-D1*D2)-(A1*C2-B1*D2+C1*A2+D1*B2)-B2-C2, by ring⟩,
            mod2_eq _ _ ⟨(A1*A2-B1*B2-C1*C2-D1*D2)-(A1*D2+B1*C2-C1*B2+D1*A2)-C2-D2, by ring⟩⟩
  · refine ⟨2*(A1*A2-B1*B2-C1*C2-D1*D2) + (A1+A2-B1-B2-C1-C2-D1-D2) - 1,
            2*(A1*B2+B1*A2+C1*D2-D1*C2) + (A1+B2+B1+A2+C1+D2-D1-C2) + 1,
            2*(A1*C2-B1*D2+C1*A2+D1*B2) + (A1+C2-B1-D2+C1+A2+D1+B2) + 1,
            2*(A1*D2+B1*C2-C1*B2+D1*A2) + (A1+D2+B1+C2-C1-B2+D1+A2) + 1,
            by ring, by ring, by ring, by ring,
            mod2_eq _ _ ⟨(A1*A2-B1*B2-C1*C2-D1*D2)-(A1*B2+B1*A2+C1*D2-D1*C2)-B1-B2-C1-D2-1, by ring⟩,
            mod2_eq _ _ ⟨(A1*A2-B1*B2-C1*C2-D1*D2)-(A1*C2-B1*D2+C1*A2+D1*B2)-B2-C1-C2-D1-1, by ring⟩,
            mod2_eq _ _ ⟨(A1*A2-B1*B2-C1*C2-D1*D2)-(A1*D2+B1*C2-C1*B2+D1*A2)-B1-C2-D1-D2-1, by ring⟩⟩

lemma isHurwitz_mul {q₁ q₂ : ℍ[ℚ]} (h₁ : IsHurwitz q₁) (h₂ : IsHurwitz q₂) : IsHurwitz (q₁ * q₂) := by
  obtain ⟨a1, b1, c1, d1, h1b, h1c, h1d, rfl⟩ := h₁
  obtain ⟨a2, b2, c2, d2, h2b, h2c, h2d, rfl⟩ := h₂
  obtain ⟨k0, k1, k2, k3, hk0, hk1, hk2, hk3, hp1, hp2, hp3⟩ :=
    mul_doubled_exists a1 b1 c1 d1 a2 b2 c2 d2 h1b h1c h1d h2b h2c h2d
  refine ⟨k0, k1, k2, k3, hp1, hp2, hp3, ?_⟩
  rw [ofDoubled_mul_eq, ← hk0, ← hk1, ← hk2, ← hk3]
  ext <;> simp only [ofDoubled] <;> push_cast <;> ring

lemma isLipschitz_mul {q₁ q₂ : ℍ[ℚ]} (h₁ : IsLipschitz q₁) (h₂ : IsLipschitz q₂) : IsLipschitz (q₁ * q₂) := by
  obtain ⟨a1, b1, c1, d1, rfl⟩ := h₁
  obtain ⟨a2, b2, c2, d2, rfl⟩ := h₂
  exact ⟨_, _, _, _, ofInt4_mul_eq a1 b1 c1 d1 a2 b2 c2 d2⟩

lemma isLipschitz_star {q : ℍ[ℚ]} (hq : IsLipschitz q) : IsLipschitz (star q) := by
  obtain ⟨t, x, y, z, rfl⟩ := hq
  refine ⟨t, -x, -y, -z, ?_⟩
  ext
  · rw [Quaternion.re_star]; simp [ofInt4]
  · rw [Quaternion.imI_star]; simp [ofInt4]
  · rw [Quaternion.imJ_star]; simp [ofInt4]
  · rw [Quaternion.imK_star]; simp [ofInt4]

lemma normSq_ofDoubled (a b c d : ℤ) :
    Quaternion.normSq (ofDoubled a b c d) = ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℤ) : ℚ) / 4 := by
  rw [Quaternion.normSq_def']
  simp only [ofDoubled]
  push_cast
  ring

lemma normSq_ofInt4 (t x y z : ℤ) :
    Quaternion.normSq (ofInt4 t x y z) = ((t ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 : ℤ) : ℚ) := by
  rw [Quaternion.normSq_def']
  simp only [ofInt4]
  push_cast
  ring

lemma isHurwitz_normSq_nat {q : ℍ[ℚ]} (hq : IsHurwitz q) :
    ∃ n : ℕ, Quaternion.normSq q = (n : ℚ) := by
  obtain ⟨a, b, c, d, hab, hac, had, rfl⟩ := hq
  have h4 : (4 : ℤ) ∣ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
    set r := a % 2
    have hr : r = 0 ∨ r = 1 := by omega
    have ha : a = 2 * (a / 2) + r := by omega
    have hb : b = 2 * (b / 2) + r := by omega
    have hc : c = 2 * (c / 2) + r := by omega
    have hd : d = 2 * (d / 2) + r := by omega
    rw [ha, hb, hc, hd]
    rcases hr with h | h <;> rw [h]
    · exact ⟨(a/2)^2 + (b/2)^2 + (c/2)^2 + (d/2)^2, by ring⟩
    · exact ⟨(a/2)^2 + (a/2) + (b/2)^2 + (b/2) + (c/2)^2 + (c/2) + (d/2)^2 + (d/2) + 1, by ring⟩
  obtain ⟨k, hk⟩ := h4
  have hk0 : 0 ≤ k := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  refine ⟨k.toNat, ?_⟩
  rw [normSq_ofDoubled, hk]
  have hkt : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
  have hkq : (k.toNat : ℚ) = (k : ℚ) := by exact_mod_cast hkt
  rw [hkq]; push_cast; ring

lemma normSq_eq_zero_iff (q : ℍ[ℚ]) : Quaternion.normSq q = 0 ↔ q = 0 := by
  constructor
  · intro h
    rw [Quaternion.normSq_def'] at h
    have h1 : q.re = 0 := by nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
    have h2 : q.imI = 0 := by nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
    have h3 : q.imJ = 0 := by nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
    have h4 : q.imK = 0 := by nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
    ext <;> simp [h1, h2, h3, h4]
  · rintro rfl; simp

/-- Right Euclidean division in Hurwitz quaternions: `α = γ * β + ρ` with `normSq ρ < normSq β`. -/
lemma hurwitz_right_div {α β : ℍ[ℚ]} (hα : IsHurwitz α) (hβ : IsHurwitz β) (hβ0 : β ≠ 0) :
    ∃ γ ρ : ℍ[ℚ], IsHurwitz γ ∧ IsHurwitz ρ ∧ α = γ * β + ρ ∧
      Quaternion.normSq ρ < Quaternion.normSq β := by
  have hNβ : 0 < Quaternion.normSq β := by
    have hne : Quaternion.normSq β ≠ 0 := mt (normSq_eq_zero_iff β).mp hβ0
    have hnn : 0 ≤ Quaternion.normSq β := by
      rw [Quaternion.normSq_def']; positivity
    exact lt_of_le_of_ne hnn hne.symm
  let invN : ℍ[ℚ] := ⟨(Quaternion.normSq β)⁻¹, 0, 0, 0⟩
  set w : ℍ[ℚ] := α * invN * star β
  have hwβ : w * β = α := by
    dsimp only [w]
    have h1 : invN * (star β * β) = 1 := by
      rw [Quaternion.star_mul_self]
      ext
      · rw [Quaternion.re_mul]; simp [invN, inv_mul_cancel₀ hNβ.ne']
      · rw [Quaternion.imI_mul]; simp [invN]
      · rw [Quaternion.imJ_mul]; simp [invN]
      · rw [Quaternion.imK_mul]; simp [invN]
    rw [mul_assoc, mul_assoc, h1, mul_one]
  let rnd (x : ℚ) : ℤ := ⌊x + 1 / 2⌋
  have hrnd : ∀ x : ℚ, |x - (rnd x : ℚ)| ≤ 1 / 2 := by
    intro x
    have h1 : (rnd x : ℚ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
    have h2 : x + 1 / 2 < (rnd x : ℚ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
    rw [abs_le]; constructor <;> linarith
  by_cases hall : |w.re - (rnd w.re : ℚ)| = 1 / 2 ∧ |w.imI - (rnd w.imI : ℚ)| = 1 / 2 ∧
                  |w.imJ - (rnd w.imJ : ℚ)| = 1 / 2 ∧ |w.imK - (rnd w.imK : ℚ)| = 1 / 2
  · have hhalf : ∀ x : ℚ, |x - (rnd x : ℚ)| = 1 / 2 → ∃ m : ℤ, m % 2 = 1 ∧ x = (m : ℚ) / 2 := by
      intro x hx
      rcases abs_eq (by norm_num : (0 : ℚ) ≤ 1 / 2) |>.mp hx with h | h
      · exact ⟨2 * rnd x + 1, by omega, by push_cast; linarith⟩
      · exact ⟨2 * rnd x - 1, by omega, by push_cast; linarith⟩
    obtain ⟨m0, hm0, he0⟩ := hhalf w.re hall.1
    obtain ⟨m1, hm1, he1⟩ := hhalf w.imI hall.2.1
    obtain ⟨m2, hm2, he2⟩ := hhalf w.imJ hall.2.2.1
    obtain ⟨m3, hm3, he3⟩ := hhalf w.imK hall.2.2.2
    have hwH : IsHurwitz w :=
      ⟨m0, m1, m2, m3, by omega, by omega, by omega, by ext <;> simp [ofDoubled, he0, he1, he2, he3]⟩
    exact ⟨w, 0, hwH, isHurwitz_zero, by rw [add_zero, hwβ], by simpa using hNβ⟩
  · set γ : ℍ[ℚ] := ofInt4 (rnd w.re) (rnd w.imI) (rnd w.imJ) (rnd w.imK)
    have hγH : IsHurwitz γ := IsLipschitz.isHurwitz ⟨rnd w.re, rnd w.imI, rnd w.imJ, rnd w.imK, rfl⟩
    set ρ : ℍ[ℚ] := α - γ * β
    have hρH : IsHurwitz ρ := isHurwitz_sub hα (isHurwitz_mul hγH hβ)
    have hsq : ∀ x : ℚ, (x - (rnd x : ℚ)) ^ 2 ≤ 1 / 4 := by
      intro x
      have h := abs_le.mp (hrnd x)
      nlinarith
    have hlt1 : Quaternion.normSq (w - γ) < 1 := by
      rw [Quaternion.normSq_def']
      change (w.re - (rnd w.re : ℚ)) ^ 2 + (w.imI - (rnd w.imI : ℚ)) ^ 2 +
        (w.imJ - (rnd w.imJ : ℚ)) ^ 2 + (w.imK - (rnd w.imK : ℚ)) ^ 2 < 1
      have s0 := hsq w.re; have s1 := hsq w.imI; have s2 := hsq w.imJ; have s3 := hsq w.imK
      have hne_one : (w.re - (rnd w.re : ℚ)) ^ 2 < 1 / 4 ∨ (w.imI - (rnd w.imI : ℚ)) ^ 2 < 1 / 4 ∨
                     (w.imJ - (rnd w.imJ : ℚ)) ^ 2 < 1 / 4 ∨ (w.imK - (rnd w.imK : ℚ)) ^ 2 < 1 / 4 := by
        by_contra hno
        push Not at hno
        apply hall
        have eq_half : ∀ x : ℚ, 1 / 4 ≤ (x - (rnd x : ℚ)) ^ 2 → |x - (rnd x : ℚ)| = 1 / 2 := by
          intro x hx
          have hle := hrnd x
          have hsqabs : |x - (rnd x : ℚ)| ^ 2 = (x - (rnd x : ℚ)) ^ 2 := sq_abs _
          have hnn := abs_nonneg (x - (rnd x : ℚ))
          have hge : 1 / 2 ≤ |x - (rnd x : ℚ)| := by nlinarith
          linarith
        exact ⟨eq_half _ hno.1, eq_half _ hno.2.1, eq_half _ hno.2.2.1, eq_half _ hno.2.2.2⟩
      rcases hne_one with h | h | h | h <;> linarith
    have hρ_eq : ρ = (w - γ) * β := by
      dsimp only [ρ]; rw [sub_mul, hwβ]
    refine ⟨γ, ρ, hγH, hρH, by dsimp only [ρ]; abel, ?_⟩
    rw [hρ_eq, map_mul]
    nlinarith

lemma hurwitz_left_div {α β : ℍ[ℚ]} (hα : IsHurwitz α) (hβ : IsHurwitz β) (hβ0 : β ≠ 0) :
    ∃ γ ρ : ℍ[ℚ], IsHurwitz γ ∧ IsHurwitz ρ ∧ α = β * γ + ρ ∧
      Quaternion.normSq ρ < Quaternion.normSq β := by
  have hsb0 : star β ≠ 0 := by intro h; apply hβ0; simpa using congrArg star h
  obtain ⟨γ, ρ, hγ, hρ, heq, hlt⟩ := hurwitz_right_div (isHurwitz_star hα) (isHurwitz_star hβ) hsb0
  refine ⟨star γ, star ρ, isHurwitz_star hγ, isHurwitz_star hρ, ?_, ?_⟩
  · have h := congrArg star heq
    simpa [star_add, star_mul] using h
  · simpa using hlt

/-! ### Section 1B: Finite sets `HSet`, `LSet`, Hurwitz units (24), Lipschitz units (8) -/

def intSymIcc (R : ℕ) : Finset ℤ :=
  (Finset.range (2 * R + 1)).map
    ⟨fun (k : ℕ) => (k : ℤ) - (R : ℤ), fun a b h => by dsimp only at h; omega⟩

lemma mem_intSymIcc {R : ℕ} {x : ℤ} :
    x ∈ intSymIcc R ↔ -(R : ℤ) ≤ x ∧ x ≤ (R : ℤ) := by
  unfold intSymIcc
  simp only [Finset.mem_map, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, h⟩
    change (k : ℤ) - (R : ℤ) = x at h
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨(x + (R : ℤ)).toNat, by omega, ?_⟩
    change ((x + (R : ℤ)).toNat : ℤ) - (R : ℤ) = x
    omega

def HTuples (n : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  let I := intSymIcc (2 * n)
  (I ×ˢ I ×ˢ I ×ˢ I).filter fun p =>
    p.1 % 2 = p.2.1 % 2 ∧ p.1 % 2 = p.2.2.1 % 2 ∧ p.1 % 2 = p.2.2.2 % 2 ∧
    p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 = 4 * (n : ℤ)

def LTuples (n : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  let I := intSymIcc n
  (I ×ˢ I ×ˢ I ×ˢ I).filter fun p =>
    p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 = (n : ℤ)

open scoped Classical in
noncomputable def HSet (n : ℕ) : Finset ℍ[ℚ] :=
  (HTuples n).image fun p => ofDoubled p.1 p.2.1 p.2.2.1 p.2.2.2

open scoped Classical in
noncomputable def LSet (n : ℕ) : Finset ℍ[ℚ] :=
  (LTuples n).image fun p => ofInt4 p.1 p.2.1 p.2.2.1 p.2.2.2

lemma mem_HSet {n : ℕ} {q : ℍ[ℚ]} :
    q ∈ HSet n ↔ IsHurwitz q ∧ Quaternion.normSq q = (n : ℚ) := by
  unfold HSet HTuples
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, mem_intSymIcc]
  constructor
  · rintro ⟨⟨a, b, c, d⟩, ⟨_, hab, hac, had, hsq⟩, rfl⟩
    refine ⟨⟨a, b, c, d, hab, hac, had, rfl⟩, ?_⟩
    rw [normSq_ofDoubled, hsq]; push_cast; ring
  · rintro ⟨⟨a, b, c, d, hab, hac, had, rfl⟩, hns⟩
    rw [normSq_ofDoubled] at hns
    have hsq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * (n : ℤ) := by
      have hq : ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℤ) : ℚ) = ((4 * (n : ℤ) : ℤ) : ℚ) := by
        push_cast at hns ⊢; linarith
      exact_mod_cast hq
    have hbd : ∀ x : ℤ, x ^ 2 ≤ 4 * (n : ℤ) → -((2 * n : ℕ) : ℤ) ≤ x ∧ x ≤ ((2 * n : ℕ) : ℤ) := by
      intro x hx
      push_cast
      by_cases hn0 : n = 0
      · subst hn0; constructor <;> nlinarith
      · have hn1 : (1 : ℤ) ≤ n := by omega
        constructor <;> nlinarith
    have ha := hbd a (by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d])
    have hb := hbd b (by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d])
    have hc := hbd c (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d])
    have hd := hbd d (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c])
    exact ⟨⟨a, b, c, d⟩, ⟨⟨ha, hb, hc, hd⟩, hab, hac, had, hsq⟩, rfl⟩

lemma mem_LSet {n : ℕ} {q : ℍ[ℚ]} :
    q ∈ LSet n ↔ IsLipschitz q ∧ Quaternion.normSq q = (n : ℚ) := by
  unfold LSet LTuples
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, mem_intSymIcc]
  constructor
  · rintro ⟨⟨a, b, c, d⟩, ⟨_, hsq⟩, rfl⟩
    refine ⟨⟨a, b, c, d, rfl⟩, ?_⟩
    rw [normSq_ofInt4, hsq]; push_cast; rfl
  · rintro ⟨⟨a, b, c, d, rfl⟩, hns⟩
    rw [normSq_ofInt4] at hns
    have hsq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (n : ℤ) := by exact_mod_cast hns
    have hbd : ∀ x : ℤ, x ^ 2 ≤ (n : ℤ) → -(n : ℤ) ≤ x ∧ x ≤ (n : ℤ) := by
      intro x hx
      by_cases hn0 : n = 0
      · subst hn0; constructor <;> nlinarith
      · have hn1 : (1 : ℤ) ≤ n := by omega
        constructor <;> nlinarith
    have ha := hbd a (by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d])
    have hb := hbd b (by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d])
    have hc := hbd c (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d])
    have hd := hbd d (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c])
    exact ⟨⟨a, b, c, d⟩, ⟨⟨ha, hb, hc, hd⟩, hsq⟩, rfl⟩

open scoped Classical in
lemma HSet_one_card : (HSet 1).card = 24 := by
  unfold HSet
  rw [Finset.card_image_of_injective _ ofDoubled_injective]
  decide +kernel

open scoped Classical in
lemma LSet_one_card : (LSet 1).card = 8 := by
  unfold LSet
  rw [Finset.card_image_of_injective _ ofInt4_injective]
  decide +kernel

lemma isHurwitz_unit_inv {u : ℍ[ℚ]} (hu : u ∈ HSet 1) :
    star u ∈ HSet 1 ∧ u * star u = 1 ∧ star u * u = 1 := by
  obtain ⟨huH, huN⟩ := mem_HSet.mp hu
  refine ⟨mem_HSet.mpr ⟨isHurwitz_star huH, by simpa using huN⟩, ?_, ?_⟩
  · rw [Quaternion.self_mul_star, huN]; simp
  · rw [Quaternion.star_mul_self, huN]; simp

open scoped Classical in
lemma odd_norm_left_lipschitz_count {α : ℍ[ℚ]} {m : ℕ} (hm : Odd m)
    (hα : α ∈ HSet m) :
    ((HSet 1).filter (fun u => IsLipschitz (u * α))).card = 8 := by
  obtain ⟨hαH, hαN⟩ := mem_HSet.mp hα
  obtain ⟨a, b, c, d, hab, hac, had, rfl⟩ := hαH
  rw [normSq_ofDoubled] at hαN
  have hsq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * (m : ℤ) := by
    have hq : ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℤ) : ℚ) = ((4 * (m : ℤ) : ℤ) : ℚ) := by
      push_cast at hαN ⊢; linarith
    exact_mod_cast hq
  have hlip_iff : ∀ (ua ub uc ud : ℤ),
      ua % 2 = ub % 2 → ua % 2 = uc % 2 → ua % 2 = ud % 2 →
      (IsLipschitz (ofDoubled ua ub uc ud * ofDoubled a b c d) ↔
        (ua * a - ub * b - uc * c - ud * d) % 4 = 0) := by
    intro ua ub uc ud h1 h2 h3
    obtain ⟨k0, k1, k2, k3, hk0, hk1, hk2, hk3, hp1, hp2, hp3⟩ :=
      mul_doubled_exists ua ub uc ud a b c d h1 h2 h3 hab hac had
    have hprod : ofDoubled ua ub uc ud * ofDoubled a b c d = ofDoubled k0 k1 k2 k3 := by
      rw [ofDoubled_mul_eq, ← hk0, ← hk1, ← hk2, ← hk3]
      ext <;> simp only [ofDoubled] <;> push_cast <;> ring
    rw [hprod]
    constructor
    · rintro ⟨t, x, y, z, heq⟩
      rw [ofInt4_eq_ofDoubled, ofDoubled_eq_iff] at heq
      omega
    · intro hmod4
      have hk0e : k0 % 2 = 0 := by omega
      have hk1e : k1 % 2 = 0 := by omega
      have hk2e : k2 % 2 = 0 := by omega
      have hk3e : k3 % 2 = 0 := by omega
      refine ⟨k0 / 2, k1 / 2, k2 / 2, k3 / 2, ?_⟩
      rw [ofInt4_eq_ofDoubled, ofDoubled_eq_iff]
      omega
  have hH1 : HSet 1 = (HTuples 1).image (fun p => ofDoubled p.1 p.2.1 p.2.2.1 p.2.2.2) := rfl
  rw [hH1, Finset.filter_image, Finset.card_image_of_injective _ ofDoubled_injective]
  have hcongr : (HTuples 1).filter (fun p => IsLipschitz (ofDoubled p.1 p.2.1 p.2.2.1 p.2.2.2 * ofDoubled a b c d)) =
      (HTuples 1).filter (fun p => (p.1 * (a % 4) - p.2.1 * (b % 4) - p.2.2.1 * (c % 4) - p.2.2.2 * (d % 4)) % 4 = 0) := by
    ext ⟨ua, ub, uc, ud⟩
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hu, hlip⟩
      have hup := (Finset.mem_filter.mp hu).2
      have h0 := (hlip_iff ua ub uc ud hup.1 hup.2.1 hup.2.2.1).mp hlip
      refine ⟨hu, ?_⟩
      have hdiff : (ua * a - ub * b - uc * c - ud * d) -
          (ua * (a % 4) - ub * (b % 4) - uc * (c % 4) - ud * (d % 4)) =
          4 * (ua * (a / 4) - ub * (b / 4) - uc * (c / 4) - ud * (d / 4)) := by
        linear_combination ua * (Int.emod_add_mul_ediv a 4).symm - ub * (Int.emod_add_mul_ediv b 4).symm -
          uc * (Int.emod_add_mul_ediv c 4).symm - ud * (Int.emod_add_mul_ediv d 4).symm
      omega
    · rintro ⟨hu, hmod0⟩
      have hup := (Finset.mem_filter.mp hu).2
      refine ⟨hu, (hlip_iff ua ub uc ud hup.1 hup.2.1 hup.2.2.1).mpr ?_⟩
      have hdiff : (ua * a - ub * b - uc * c - ud * d) -
          (ua * (a % 4) - ub * (b % 4) - uc * (c % 4) - ud * (d % 4)) =
          4 * (ua * (a / 4) - ub * (b / 4) - uc * (c / 4) - ud * (d / 4)) := by
        linear_combination ua * (Int.emod_add_mul_ediv a 4).symm - ub * (Int.emod_add_mul_ediv b 4).symm -
          uc * (Int.emod_add_mul_ediv c 4).symm - ud * (Int.emod_add_mul_ediv d 4).symm
      omega
  rw [hcongr]
  have hsq_mod8 : ((a % 4) ^ 2 + (b % 4) ^ 2 + (c % 4) ^ 2 + (d % 4) ^ 2) % 8 = 4 := by
    obtain ⟨k, rfl⟩ := hm
    have h4m : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) % 8 = 4 := by omega
    have hsq4 : ∀ x : ℤ, (x ^ 2) % 8 = ((x % 4) ^ 2) % 8 := by
      intro x
      set r := x % 4
      set q := x / 4
      have hx : x = r + 4 * q := (Int.emod_add_mul_ediv x 4).symm
      have hdiff : x ^ 2 - r ^ 2 = 8 * (r * q + 2 * q ^ 2) := by
        rw [hx]; ring
      omega
    have ha8 := hsq4 a; have hb8 := hsq4 b; have hc8 := hsq4 c; have hd8 := hsq4 d
    omega
  have hra : 0 ≤ a % 4 ∧ a % 4 < 4 := ⟨Int.emod_nonneg a (by decide), Int.emod_lt_of_pos a (by decide)⟩
  have hrb : 0 ≤ b % 4 ∧ b % 4 < 4 := ⟨Int.emod_nonneg b (by decide), Int.emod_lt_of_pos b (by decide)⟩
  have hrc : 0 ≤ c % 4 ∧ c % 4 < 4 := ⟨Int.emod_nonneg c (by decide), Int.emod_lt_of_pos c (by decide)⟩
  have hrd : 0 ≤ d % 4 ∧ d % 4 < 4 := ⟨Int.emod_nonneg d (by decide), Int.emod_lt_of_pos d (by decide)⟩
  have hrp1 : (a % 4) % 2 = (b % 4) % 2 := by omega
  have hrp2 : (a % 4) % 2 = (c % 4) % 2 := by omega
  have hrp3 : (a % 4) % 2 = (d % 4) % 2 := by omega
  set ra := a % 4; set rb := b % 4; set rc := c % 4; set rd := d % 4
  have hcheck : ∀ ra ∈ Finset.Ico (0 : ℤ) 4, ∀ rb ∈ Finset.Ico (0 : ℤ) 4,
      ∀ rc ∈ Finset.Ico (0 : ℤ) 4, ∀ rd ∈ Finset.Ico (0 : ℤ) 4,
      ra % 2 = rb % 2 → ra % 2 = rc % 2 → ra % 2 = rd % 2 →
      (ra ^ 2 + rb ^ 2 + rc ^ 2 + rd ^ 2) % 8 = 4 →
      ((HTuples 1).filter fun p => (p.1 * ra - p.2.1 * rb - p.2.2.1 * rc - p.2.2.2 * rd) % 4 = 0).card = 8 := by
    decide +kernel
  exact hcheck ra (Finset.mem_Ico.mpr hra) rb (Finset.mem_Ico.mpr hrb)
    rc (Finset.mem_Ico.mpr hrc) rd (Finset.mem_Ico.mpr hrd) hrp1 hrp2 hrp3 hsq_mod8

open scoped Classical in
lemma odd_norm_LSet_mul_three {m : ℕ} (hm : Odd m) :
    3 * (LSet m).card = (HSet m).card := by
  set S : Finset (ℍ[ℚ] × ℍ[ℚ]) := (HSet 1 ×ˢ HSet m).filter (fun p => IsLipschitz (p.1 * p.2))
  have h1 : S.card = 8 * (HSet m).card := by
    have hsum : S.card = ∑ α ∈ HSet m, ((HSet 1).filter (fun u => IsLipschitz (u * α))).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.card_filter]
    rw [hsum, Finset.sum_congr rfl (fun α hα => odd_norm_left_lipschitz_count hm hα),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : S.card = 24 * (LSet m).card := by
    have hbij : S.card = (HSet 1 ×ˢ LSet m).card := by
      refine Finset.card_bij (fun p _ => (p.1, p.1 * p.2)) ?_ ?_ ?_
      · rintro ⟨u, α⟩ hp
        simp only [S, Finset.mem_filter, Finset.mem_product] at hp
        obtain ⟨⟨hu, hα⟩, hlip⟩ := hp
        refine Finset.mem_product.mpr ⟨hu, mem_LSet.mpr ⟨hlip, ?_⟩⟩
        rw [map_mul, (mem_HSet.mp hu).2, (mem_HSet.mp hα).2, Nat.cast_one, one_mul]
      · rintro ⟨u1, α1⟩ hp1 ⟨u2, α2⟩ hp2 heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, hmul⟩ := heq
        have hu := isHurwitz_unit_inv (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1
        have hαeq : α1 = α2 := by
          have := congrArg (star u1 * ·) hmul
          simpa [← mul_assoc, hu.2.2] using this
        simp [hαeq]
      · rintro ⟨u, β⟩ hmem
        obtain ⟨hu, hβ⟩ := Finset.mem_product.mp hmem
        have huinv := isHurwitz_unit_inv hu
        have hβL := mem_LSet.mp hβ
        have hαH : star u * β ∈ HSet m := by
          refine mem_HSet.mpr ⟨isHurwitz_mul (mem_HSet.mp huinv.1).1 hβL.1.isHurwitz, ?_⟩
          rw [map_mul, (mem_HSet.mp huinv.1).2, hβL.2, Nat.cast_one, one_mul]
        refine ⟨(u, star u * β), ?_, ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_product]
          refine ⟨⟨hu, hαH⟩, ?_⟩
          rw [← mul_assoc, huinv.2.1, one_mul]; exact hβL.1
        · simp [← mul_assoc, huinv.2.1]
    rw [hbij, Finset.card_product, HSet_one_card]
  omega

/-- Bijection `α ↦ (1 + i) * α` from `HSet m` onto `LSet (2 * m)` for odd `m`. -/
lemma odd_norm_LSet_two_mul {m : ℕ} (hm : Odd m) :
    (LSet (2 * m)).card = (HSet m).card := by
  let g : ℍ[ℚ] := ofInt4 1 1 0 0
  have hgN : Quaternion.normSq g = 2 := by rw [normSq_ofInt4]; norm_num
  have hgs : star g * g = (2 : ℍ[ℚ]) := by
    rw [Quaternion.star_mul_self, hgN]
    norm_cast
  symm
  refine Finset.card_bij (fun α _ => g * α) ?_ ?_ ?_
  · intro α hα
    obtain ⟨⟨a, b, c, d, hab, hac, had, rfl⟩, hN⟩ := mem_HSet.mp hα
    refine mem_LSet.mpr ⟨?_, ?_⟩
    · refine ⟨(a - b) / 2, (a + b) / 2, (c - d) / 2, (c + d) / 2, ?_⟩
      have h1 : 2 * ((a - b) / 2 : ℤ) = a - b := by omega
      have h2 : 2 * ((a + b) / 2 : ℤ) = a + b := by omega
      have h3 : 2 * ((c - d) / 2 : ℤ) = c - d := by omega
      have h4 : 2 * ((c + d) / 2 : ℤ) = c + d := by omega
      have hg_dbl : g = ofDoubled 2 2 0 0 := ofInt4_eq_ofDoubled 1 1 0 0
      rw [hg_dbl, ofDoubled_mul_eq]
      ext
      · simp only [ofInt4]
        have : (2 * ((a - b) / 2 : ℤ) : ℚ) = (a : ℚ) - b := by exact_mod_cast h1
        push_cast; linarith
      · simp only [ofInt4]
        have : (2 * ((a + b) / 2 : ℤ) : ℚ) = (a : ℚ) + b := by exact_mod_cast h2
        push_cast; linarith
      · simp only [ofInt4]
        have : (2 * ((c - d) / 2 : ℤ) : ℚ) = (c : ℚ) - d := by exact_mod_cast h3
        push_cast; linarith
      · simp only [ofInt4]
        have : (2 * ((c + d) / 2 : ℤ) : ℚ) = (c : ℚ) + d := by exact_mod_cast h4
        push_cast; linarith
    · rw [map_mul, hgN, hN]; push_cast; ring
  · intro α1 _ α2 _ heq
    have h := congrArg (star g * ·) heq
    rw [← mul_assoc, ← mul_assoc, hgs] at h
    have h2 : (2 : ℍ[ℚ]) * (α1 - α2) = 0 := by rw [mul_sub, sub_eq_zero]; exact h
    have hns : Quaternion.normSq ((2 : ℍ[ℚ]) * (α1 - α2)) = 0 := by rw [h2]; simp
    rw [map_mul] at hns
    have h2ns : Quaternion.normSq (2 : ℍ[ℚ]) = 4 := by
      rw [Quaternion.normSq_def']
      change (2 : ℚ) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 = 4
      norm_num
    rw [h2ns] at hns
    have h0 : Quaternion.normSq (α1 - α2) = 0 := by linarith
    exact sub_eq_zero.mp ((normSq_eq_zero_iff _).mp h0)
  · intro β hβ
    obtain ⟨⟨t, x, y, z, rfl⟩, hN⟩ := mem_LSet.mp hβ
    rw [normSq_ofInt4] at hN
    have hsq : t ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 2 * (m : ℤ) := by exact_mod_cast hN
    have hpar : (t + x) % 2 = (y + z) % 2 := by
      obtain ⟨k, rfl⟩ := hm
      have h4 : (t ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) % 4 = 2 := by omega
      have hsq2 : ∀ u : ℤ, (u ^ 2) % 4 = u % 2 := by
        intro u
        have h0 : u % 2 = 0 ∨ u % 2 = 1 := by omega
        rcases h0 with h | h
        · have hu : u = 2 * (u / 2) := by omega
          rw [h]; conv_lhs => rw [hu]
          ring_nf; omega
        · have hu : u = 2 * (u / 2) + 1 := by omega
          rw [h]; conv_lhs => rw [hu]
          ring_nf; omega
      have ht := hsq2 t; have hx := hsq2 x; have hy := hsq2 y; have hz := hsq2 z
      have : t % 2 = 0 ∨ t % 2 = 1 := by omega
      have : x % 2 = 0 ∨ x % 2 = 1 := by omega
      have : y % 2 = 0 ∨ y % 2 = 1 := by omega
      have : z % 2 = 0 ∨ z % 2 = 1 := by omega
      omega
    set α : ℍ[ℚ] := ofDoubled (t + x) (x - t) (y + z) (z - y)
    have hαH : IsHurwitz α := ⟨t + x, x - t, y + z, z - y, by omega, by omega, by omega, rfl⟩
    have hgα : g * α = ofInt4 t x y z := by
      have hg_dbl : g = ofDoubled 2 2 0 0 := ofInt4_eq_ofDoubled 1 1 0 0
      rw [hg_dbl, ofDoubled_mul_eq]
      ext <;> simp only [ofInt4] <;> push_cast <;> ring
    refine ⟨α, mem_HSet.mpr ⟨hαH, ?_⟩, hgα⟩
    have h2N : Quaternion.normSq (g * α) = 2 * (m : ℚ) := by
      rw [hgα, normSq_ofInt4, hsq]; push_cast; ring
    rw [map_mul, hgN] at h2N
    linarith

/-! ### Section 1C: Reduction mod odd prime `p` (`Hurwitz / p ≅ M₂(ZMod p)`), ideal classification, and Jacobi's four-square theorem -/

def hCoord (x : ℚ) : ℤ := (2 * x).num

lemma hCoord_half (a : ℤ) : hCoord ((a : ℚ) / 2) = a := by
  unfold hCoord
  have h : (2 : ℚ) * ((a : ℚ) / 2) = (a : ℚ) := by ring
  rw [h, Rat.num_intCast]

lemma ofDoubled_hCoord {q : ℍ[ℚ]} (hq : IsHurwitz q) :
    q = ofDoubled (hCoord q.re) (hCoord q.imI) (hCoord q.imJ) (hCoord q.imK) := by
  obtain ⟨a, b, c, d, _, _, _, rfl⟩ := hq
  ext <;> simp [ofDoubled, hCoord_half]

lemma exists_sq_add_sq_add_one_zmod (p : ℕ) [Fact p.Prime] :
    ∃ r s : ZMod p, r ^ 2 + s ^ 2 + 1 = 0 := by
  obtain ⟨a, b, k, _, _, hab⟩ := Int.exists_sq_add_sq_add_one_eq_mul p
  refine ⟨(a : ZMod p), (b : ZMod p), ?_⟩
  have h : ((a ^ 2 + b ^ 2 + 1 : ℕ) : ZMod p) = ((k * p : ℕ) : ZMod p) := by rw [hab]
  push_cast at h
  simpa [ZMod.natCast_self] using h

def toMat {p : ℕ} (r s : ZMod p) (a b c d : ℤ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![(a : ZMod p) + r * b + s * d, s * b - c - r * d;
     s * b + c - r * d, (a : ZMod p) - r * b - s * d]

def phiMat {p : ℕ} (r s : ZMod p) (q : ℍ[ℚ]) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  (2 : ZMod p)⁻¹ • toMat r s (hCoord q.re) (hCoord q.imI) (hCoord q.imJ) (hCoord q.imK)

lemma two_ne_zero_zmod {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle := Nat.le_of_dvd (by decide) hdvd
  have h2 := hp.1.two_le
  omega

lemma toMat_ofDoubled {p : ℕ} (r s : ZMod p) (a b c d : ℤ) :
    phiMat r s (ofDoubled a b c d) = (2 : ZMod p)⁻¹ • toMat r s a b c d := by
  simp [phiMat, ofDoubled, hCoord_half]

lemma phiMat_add {p : ℕ} (r s : ZMod p) {q₁ q₂ : ℍ[ℚ]}
    (h₁ : IsHurwitz q₁) (h₂ : IsHurwitz q₂) :
    phiMat r s (q₁ + q₂) = phiMat r s q₁ + phiMat r s q₂ := by
  obtain ⟨a1, b1, c1, d1, h1b, h1c, h1d, rfl⟩ := h₁
  obtain ⟨a2, b2, c2, d2, h2b, h2c, h2d, rfl⟩ := h₂
  have hsum : ofDoubled a1 b1 c1 d1 + ofDoubled a2 b2 c2 d2 =
      ofDoubled (a1 + a2) (b1 + b2) (c1 + c2) (d1 + d2) := by
    ext
    · rw [Quaternion.re_add]; simp only [ofDoubled]; push_cast; ring
    · rw [Quaternion.imI_add]; simp only [ofDoubled]; push_cast; ring
    · rw [Quaternion.imJ_add]; simp only [ofDoubled]; push_cast; ring
    · rw [Quaternion.imK_add]; simp only [ofDoubled]; push_cast; ring
  rw [hsum, toMat_ofDoubled, toMat_ofDoubled, toMat_ofDoubled, ← smul_add]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat] <;> ring

lemma phiMat_neg {p : ℕ} (r s : ZMod p) {q : ℍ[ℚ]} (hq : IsHurwitz q) :
    phiMat r s (-q) = -phiMat r s q := by
  obtain ⟨a, b, c, d, _, _, _, rfl⟩ := hq
  have hneg : -ofDoubled a b c d = ofDoubled (-a) (-b) (-c) (-d) := by
    ext
    · rw [Quaternion.re_neg]; simp [ofDoubled, neg_div]
    · rw [Quaternion.imI_neg]; simp [ofDoubled, neg_div]
    · rw [Quaternion.imJ_neg]; simp [ofDoubled, neg_div]
    · rw [Quaternion.imK_neg]; simp [ofDoubled, neg_div]
  rw [hneg, toMat_ofDoubled, toMat_ofDoubled, ← smul_neg]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat] <;> ring

lemma phiMat_sub {p : ℕ} (r s : ZMod p) {q₁ q₂ : ℍ[ℚ]}
    (h₁ : IsHurwitz q₁) (h₂ : IsHurwitz q₂) :
    phiMat r s (q₁ - q₂) = phiMat r s q₁ - phiMat r s q₂ := by
  rw [sub_eq_add_neg, phiMat_add r s h₁ (isHurwitz_neg h₂), phiMat_neg r s h₂, sub_eq_add_neg]

lemma phiMat_mul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {r s : ZMod p} (hrs : r ^ 2 + s ^ 2 + 1 = 0)
    {q₁ q₂ : ℍ[ℚ]} (h₁ : IsHurwitz q₁) (h₂ : IsHurwitz q₂) :
    phiMat r s (q₁ * q₂) = phiMat r s q₁ * phiMat r s q₂ := by
  obtain ⟨a1, b1, c1, d1, h1b, h1c, h1d, rfl⟩ := h₁
  obtain ⟨a2, b2, c2, d2, h2b, h2c, h2d, rfl⟩ := h₂
  obtain ⟨k0, k1, k2, k3, hk0, hk1, hk2, hk3, _, _, _⟩ :=
    mul_doubled_exists a1 b1 c1 d1 a2 b2 c2 d2 h1b h1c h1d h2b h2c h2d
  have hprod : ofDoubled a1 b1 c1 d1 * ofDoubled a2 b2 c2 d2 = ofDoubled k0 k1 k2 k3 := by
    rw [ofDoubled_mul_eq, ← hk0, ← hk1, ← hk2, ← hk3]
    ext <;> simp only [ofDoubled] <;> push_cast <;> ring
  rw [hprod, toMat_ofDoubled, toMat_ofDoubled, toMat_ofDoubled]
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  have hk0z : (2 : ZMod p) * k0 = a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2 := by
    have h := congrArg (Int.cast (R := ZMod p)) hk0; push_cast at h; exact h
  have hk1z : (2 : ZMod p) * k1 = a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2 := by
    have h := congrArg (Int.cast (R := ZMod p)) hk1; push_cast at h; exact h
  have hk2z : (2 : ZMod p) * k2 = a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2 := by
    have h := congrArg (Int.cast (R := ZMod p)) hk2; push_cast at h; exact h
  have hk3z : (2 : ZMod p) * k3 = a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2 := by
    have h := congrArg (Int.cast (R := ZMod p)) hk3; push_cast at h; exact h
  have hmul : toMat r s a1 b1 c1 d1 * toMat r s a2 b2 c2 d2 = (2 : ZMod p) • toMat r s k0 k1 k2 k3 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, toMat]
    · linear_combination -hk0z - r * hk1z - s * hk3z + (b1 * b2 + d1 * d2) * hrs
    · linear_combination -s * hk1z + hk2z + r * hk3z + (d1 * b2 - b1 * d2) * hrs
    · linear_combination -s * hk1z - hk2z + r * hk3z + (b1 * d2 - d1 * b2) * hrs
    · linear_combination -hk0z + r * hk1z + s * hk3z + (b1 * b2 + d1 * d2) * hrs
  rw [Matrix.smul_mul, Matrix.mul_smul, hmul, smul_smul, smul_smul]
  congr 1
  field_simp [h2ne]

lemma phiMat_star {p : ℕ} (r s : ZMod p) {q : ℍ[ℚ]} (hq : IsHurwitz q) :
    phiMat r s (star q) = (phiMat r s q).adjugate := by
  obtain ⟨a, b, c, d, _, _, _, rfl⟩ := hq
  have hs : star (ofDoubled a b c d) = ofDoubled a (-b) (-c) (-d) := by
    ext
    · rw [Quaternion.re_star]; simp [ofDoubled]
    · rw [Quaternion.imI_star]; simp [ofDoubled, neg_div]
    · rw [Quaternion.imJ_star]; simp [ofDoubled, neg_div]
    · rw [Quaternion.imK_star]; simp [ofDoubled, neg_div]
  rw [hs, toMat_ofDoubled, toMat_ofDoubled]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat, Matrix.adjugate_fin_two] <;> ring

lemma det_phiMat {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {r s : ZMod p} (hrs : r ^ 2 + s ^ 2 + 1 = 0)
    {q : ℍ[ℚ]} {n : ℕ} (hq : IsHurwitz q) (hn : Quaternion.normSq q = (n : ℚ)) :
    (phiMat r s q).det = (n : ZMod p) := by
  obtain ⟨a, b, c, d, _, _, _, rfl⟩ := hq
  rw [normSq_ofDoubled] at hn
  have hsq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * (n : ℤ) := by
    have hq : ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℤ) : ℚ) = ((4 * (n : ℤ) : ℤ) : ℚ) := by
      push_cast at hn ⊢; linarith
    exact_mod_cast hq
  have hsqz : (a : ZMod p) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * (n : ZMod p) := by
    have h := congrArg (Int.cast (R := ZMod p)) hsq; push_cast at h; exact h
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  rw [toMat_ofDoubled, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
  simp only [toMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hdet : ((a : ZMod p) + r * b + s * d) * (a - r * b - s * d) -
      (s * b - c - r * d) * (s * b + c - r * d) = 4 * (n : ZMod p) := by
    linear_combination hsqz - (b ^ 2 + d ^ 2) * hrs
  rw [hdet]
  field_simp [h2ne]
  ring

lemma trace_phiMat {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (r s : ZMod p)
    {q : ℍ[ℚ]} (hq : IsHurwitz q) :
    (phiMat r s q).trace = (hCoord q.re : ZMod p) := by
  obtain ⟨a, b, c, d, _, _, _, rfl⟩ := hq
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  rw [toMat_ofDoubled]
  simp only [ofDoubled, hCoord_half, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    Matrix.smul_apply, smul_eq_mul, toMat, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [h2ne]
  ring

lemma phiMat_eq_zero_iff {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {r s : ZMod p}
    (hrs : r ^ 2 + s ^ 2 + 1 = 0) {q : ℍ[ℚ]} (hq : IsHurwitz q) :
    phiMat r s q = 0 ↔ ∃ γ : ℍ[ℚ], IsHurwitz γ ∧ q = (p : ℍ[ℚ]) * γ := by
  obtain ⟨a, b, c, d, hab, hac, had, rfl⟩ := hq
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  rw [toMat_ofDoubled]
  constructor
  · intro h0
    have hm0 : toMat r s a b c d = 0 := by
      have := congrArg ((2 : ZMod p) • ·) h0
      rw [smul_smul, mul_inv_cancel₀ h2ne, one_smul, smul_zero] at this
      exact this
    have e00 : (a : ZMod p) + r * b + s * d = 0 := by simpa [toMat] using congrFun (congrFun hm0 0) 0
    have e01 : s * (b : ZMod p) - c - r * d = 0 := by simpa [toMat] using congrFun (congrFun hm0 0) 1
    have e10 : s * (b : ZMod p) + c - r * d = 0 := by simpa [toMat] using congrFun (congrFun hm0 1) 0
    have e11 : (a : ZMod p) - r * b - s * d = 0 := by simpa [toMat] using congrFun (congrFun hm0 1) 1
    have ha0 : (a : ZMod p) = 0 := by
      have : (2 : ZMod p) * a = 0 := by linear_combination e00 + e11
      exact (mul_eq_zero.mp this).resolve_left h2ne
    have hc0 : (c : ZMod p) = 0 := by
      have : (2 : ZMod p) * c = 0 := by linear_combination e10 - e01
      exact (mul_eq_zero.mp this).resolve_left h2ne
    have hbd1 : r * (b : ZMod p) + s * d = 0 := by linear_combination e00 - ha0
    have hbd2 : s * (b : ZMod p) - r * d = 0 := by linear_combination e10 - hc0
    have hb0 : (b : ZMod p) = 0 := by linear_combination -r * hbd1 - s * hbd2 + b * hrs
    have hd0 : (d : ZMod p) = 0 := by linear_combination -s * hbd1 + r * hbd2 + d * hrs
    obtain ⟨a', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha0
    obtain ⟨b', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb0
    obtain ⟨c', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hc0
    obtain ⟨d', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hd0
    have hp_odd : (p : ℤ) % 2 = 1 := by
      rcases hp.1.eq_two_or_odd with h | h
      · exact absurd h hp2
      · omega
    have hmod2 : ∀ x y : ℤ, ((p : ℤ) * x) % 2 = ((p : ℤ) * y) % 2 → x % 2 = y % 2 := by
      intro x y h
      have h1 : ((p : ℤ) * x) % 2 = ((p : ℤ) % 2 * (x % 2)) % 2 := Int.mul_emod _ _ 2
      have h2 : ((p : ℤ) * y) % 2 = ((p : ℤ) % 2 * (y % 2)) % 2 := Int.mul_emod _ _ 2
      rw [hp_odd, one_mul, Int.emod_emod] at h1 h2
      omega
    refine ⟨ofDoubled a' b' c' d', ⟨a', b', c', d', hmod2 _ _ hab, hmod2 _ _ hac, hmod2 _ _ had, rfl⟩, ?_⟩
    have hp_eq : (p : ℍ[ℚ]) = ofInt4 p 0 0 0 := by ext <;> simp [ofInt4]
    rw [hp_eq, ofInt4_eq_ofDoubled, ofDoubled_mul_eq]
    ext <;> simp only [ofDoubled] <;> push_cast <;> ring
  · rintro ⟨γ, ⟨a', b', c', d', _, _, _, rfl⟩, hq_eq⟩
    have hp_eq : (p : ℍ[ℚ]) = ofInt4 p 0 0 0 := by ext <;> simp [ofInt4]
    rw [hp_eq, ofInt4_eq_ofDoubled, ofDoubled_mul_eq] at hq_eq
    have h4 : ofDoubled a b c d = ofDoubled ((p : ℤ) * a') ((p : ℤ) * b') ((p : ℤ) * c') ((p : ℤ) * d') := by
      rw [hq_eq]; ext <;> simp only [ofDoubled] <;> push_cast <;> ring
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ofDoubled_eq_iff.mp h4
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toMat]

lemma phiMat_surjective {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {r s : ZMod p}
    (hrs : r ^ 2 + s ^ 2 + 1 = 0) (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∃ q : ℍ[ℚ], IsLipschitz q ∧ phiMat r s q = M := by
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  let a0 : ZMod p := (M 0 0 + M 1 1) * (2 : ZMod p)⁻¹
  let c0 : ZMod p := (M 1 0 - M 0 1) * (2 : ZMod p)⁻¹
  let u0 : ZMod p := (M 0 0 - M 1 1) * (2 : ZMod p)⁻¹
  let v0 : ZMod p := (M 0 1 + M 1 0) * (2 : ZMod p)⁻¹
  let b0 : ZMod p := -(r * u0 + s * v0)
  let d0 : ZMod p := -(s * u0 - r * v0)
  refine ⟨ofInt4 (a0.val : ℤ) (b0.val : ℤ) (c0.val : ℤ) (d0.val : ℤ),
    ⟨_, _, _, _, rfl⟩, ?_⟩
  rw [ofInt4_eq_ofDoubled, toMat_ofDoubled]
  have ha : ((2 * (a0.val : ℤ) : ℤ) : ZMod p) = 2 * a0 := by simp
  have hb : ((2 * (b0.val : ℤ) : ℤ) : ZMod p) = 2 * b0 := by simp
  have hc : ((2 * (c0.val : ℤ) : ℤ) : ZMod p) = 2 * c0 := by simp
  have hd : ((2 * (d0.val : ℤ) : ℤ) : ZMod p) = 2 * d0 := by simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply, smul_eq_mul, toMat, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ha, hb, hc, hd]
  · have h1 : a0 + r * b0 + s * d0 = M 0 0 := by
      dsimp only [a0, b0, d0, u0, v0]
      have hu : 2 * ((M 0 0 + M 1 1) * (2 : ZMod p)⁻¹) = M 0 0 + M 1 1 := by field_simp [h2ne]
      have hv : 2 * ((M 0 0 - M 1 1) * (2 : ZMod p)⁻¹) = M 0 0 - M 1 1 := by field_simp [h2ne]
      have : (2 : ZMod p) * ((M 0 0 + M 1 1) * (2 : ZMod p)⁻¹ +
          r * -((r * ((M 0 0 - M 1 1) * (2 : ZMod p)⁻¹) + s * ((M 0 1 + M 1 0) * (2 : ZMod p)⁻¹))) +
          s * -((s * ((M 0 0 - M 1 1) * (2 : ZMod p)⁻¹) - r * ((M 0 1 + M 1 0) * (2 : ZMod p)⁻¹)))) =
          2 * M 0 0 := by
        linear_combination hu - (r ^ 2 + s ^ 2) * hv - (M 0 0 - M 1 1) * hrs
      exact mul_left_cancel₀ h2ne this
    calc (2 : ZMod p)⁻¹ * (2 * a0 + r * (2 * b0) + s * (2 * d0))
        = ((2 : ZMod p)⁻¹ * 2) * (a0 + r * b0 + s * d0) := by ring
      _ = M 0 0 := by rw [inv_mul_cancel₀ h2ne, one_mul, h1]
  · have h1 : s * b0 - c0 - r * d0 = M 0 1 := by
      dsimp only [b0, c0, d0, u0, v0]
      have hc1 : 2 * ((M 1 0 - M 0 1) * (2 : ZMod p)⁻¹) = M 1 0 - M 0 1 := by field_simp [h2ne]
      have hv1 : 2 * ((M 0 1 + M 1 0) * (2 : ZMod p)⁻¹) = M 0 1 + M 1 0 := by field_simp [h2ne]
      have : (2 : ZMod p) * (s * -((r * ((M 0 0 - M 1 1) * (2 : ZMod p)⁻¹) + s * ((M 0 1 + M 1 0) * (2 : ZMod p)⁻¹))) -
          (M 1 0 - M 0 1) * (2 : ZMod p)⁻¹ -
          r * -((s * ((M 0 0 - M 1 1) * (2 : ZMod p)⁻¹) - r * ((M 0 1 + M 1 0) * (2 : ZMod p)⁻¹)))) =
          2 * M 0 1 := by
        linear_combination -hc1 - (r ^ 2 + s ^ 2) * hv1 - (M 0 1 + M 1 0) * hrs
      exact mul_left_cancel₀ h2ne this
    calc (2 : ZMod p)⁻¹ * (s * (2 * b0) - 2 * c0 - r * (2 * d0))
        = ((2 : ZMod p)⁻¹ * 2) * (s * b0 - c0 - r * d0) := by ring
      _ = M 0 1 := by rw [inv_mul_cancel₀ h2ne, one_mul, h1]
  · have h1 : s * b0 + c0 - r * d0 = M 1 0 := by
      dsimp only [b0, c0, d0, u0, v0]
      have hc1 : 2 * ((M 1 0 - M 0 1) * (2 : ZMod p)⁻¹) = M 1 0 - M 0 1 := by field_simp [h2ne]
      have hv1 : 2 * ((M 0 1 + M 1 0) * (2 : ZMod p)⁻¹) = M 0 1 + M 1 0 := by field_simp [h2ne]
      have : (2 : ZMod p) * (s * -((r * ((M 0 0 - M 1 1) * (2 : ZMod p)⁻¹) + s * ((M 0 1 + M 1 0) * (2 : ZMod p)⁻¹))) +
          (M 1 0 - M 0 1) * (2 : ZMod p)⁻¹ -
          r * -((s * ((M 0 0 - M 1 1) * (2 : ZMod p)⁻¹) - r * ((M 0 1 + M 1 0) * (2 : ZMod p)⁻¹)))) =
          2 * M 1 0 := by
        linear_combination hc1 - (r ^ 2 + s ^ 2) * hv1 - (M 0 1 + M 1 0) * hrs
      exact mul_left_cancel₀ h2ne this
    calc (2 : ZMod p)⁻¹ * (s * (2 * b0) + 2 * c0 - r * (2 * d0))
        = ((2 : ZMod p)⁻¹ * 2) * (s * b0 + c0 - r * d0) := by ring
      _ = M 1 0 := by rw [inv_mul_cancel₀ h2ne, one_mul, h1]
  · have h1 : a0 - r * b0 - s * d0 = M 1 1 := by
      dsimp only [a0, b0, d0, u0, v0]
      have hu : 2 * ((M 0 0 + M 1 1) * (2 : ZMod p)⁻¹) = M 0 0 + M 1 1 := by field_simp [h2ne]
      have hv : 2 * ((M 0 0 - M 1 1) * (2 : ZMod p)⁻¹) = M 0 0 - M 1 1 := by field_simp [h2ne]
      have : (2 : ZMod p) * ((M 0 0 + M 1 1) * (2 : ZMod p)⁻¹ -
          r * -((r * ((M 0 0 - M 1 1) * (2 : ZMod p)⁻¹) + s * ((M 0 1 + M 1 0) * (2 : ZMod p)⁻¹))) -
          s * -((s * ((M 0 0 - M 1 1) * (2 : ZMod p)⁻¹) - r * ((M 0 1 + M 1 0) * (2 : ZMod p)⁻¹)))) =
          2 * M 1 1 := by
        linear_combination hu + (r ^ 2 + s ^ 2) * hv + (M 0 0 - M 1 1) * hrs
      exact mul_left_cancel₀ h2ne this
    calc (2 : ZMod p)⁻¹ * (2 * a0 - r * (2 * b0) - s * (2 * d0))
        = ((2 : ZMod p)⁻¹ * 2) * (a0 - r * b0 - s * d0) := by ring
      _ = M 1 1 := by rw [inv_mul_cancel₀ h2ne, one_mul, h1]

/-! ### Projective line `Option (ZMod p)` and norm-`p` Hurwitz ideal generators -/

def p1Vec (p : ℕ) : Option (ZMod p) → (Fin 2 → ZMod p)
  | none => ![0, 1]
  | some t => ![1, t]

lemma p1Vec_ne_zero {p : ℕ} [Fact p.Prime] (ℓ : Option (ZMod p)) : p1Vec p ℓ ≠ 0 := by
  cases ℓ with
  | none => intro h; have := congrFun h 1; simp [p1Vec] at this
  | some t => intro h; have := congrFun h 0; simp [p1Vec] at this

lemma exists_unique_p1Vec {p : ℕ} [Fact p.Prime] {v : Fin 2 → ZMod p} (hv : v ≠ 0) :
    ∃! ℓ : Option (ZMod p), ∃ c : ZMod p, c ≠ 0 ∧ v = c • p1Vec p ℓ := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1; apply hv; ext i; fin_cases i <;> simp [h0, h1]
    refine ⟨none, ⟨v 1, h1, ?_⟩, ?_⟩
    · ext i; fin_cases i <;> simp [p1Vec, h0]
    · rintro (_ | t) ⟨c, hc, hveq⟩
      · rfl
      · have := congrFun hveq 0
        simp [p1Vec, h0] at this
        exact absurd this.symm hc
  · refine ⟨some (v 1 / v 0), ⟨v 0, h0, ?_⟩, ?_⟩
    · ext i; fin_cases i
      · simp [p1Vec]
      · simp [p1Vec, mul_div_cancel₀ _ h0]
    · rintro (_ | t) ⟨c, hc, hveq⟩
      · have := congrFun hveq 0
        simp [p1Vec] at this
        exact absurd this h0
      · have e0 : v 0 = c := by simpa [p1Vec] using congrFun hveq 0
        have e1 : v 1 = c * t := by simpa [p1Vec] using congrFun hveq 1
        congr 1; rw [e1, e0, mul_div_cancel_left₀ _ hc]

lemma exists_unique_ker_p1 {p : ℕ} [Fact p.Prime] {M : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hM : M ≠ 0) (hdet : M.det = 0) :
    ∃! ℓ : Option (ZMod p), M.mulVec (p1Vec p ℓ) = 0 := by
  rw [Matrix.det_fin_two] at hdet
  -- Construct a nonzero vector in `ker M`
  have hex : ∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ M.mulVec v = 0 := by
    by_cases h0 : M 0 0 ≠ 0 ∨ M 0 1 ≠ 0
    · refine ⟨![M 0 1, -M 0 0], ?_, ?_⟩
      · intro h
        have e0 := congrFun h 0; have e1 := congrFun h 1
        simp at e0 e1; rcases h0 with h0 | h0 <;> exact h0 (by assumption)
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · ring
        · linear_combination -hdet
    · push Not at h0
      have h1 : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0 := by
        by_contra h1; push Not at h1
        apply hM; ext i j; fin_cases i <;> fin_cases j <;> simp [h0.1, h0.2, h1.1, h1.2]
      refine ⟨![M 1 1, -M 1 0], ?_, ?_⟩
      · intro h
        have e0 := congrFun h 0; have e1 := congrFun h 1
        simp at e0 e1; rcases h1 with h1 | h1 <;> exact h1 (by assumption)
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2]
        ring
  obtain ⟨v, hv0, hMv⟩ := hex
  obtain ⟨ℓ, ⟨c, hc, rfl⟩, huniq⟩ := exists_unique_p1Vec hv0
  have hMℓ : M.mulVec (p1Vec p ℓ) = 0 := by
    rw [Matrix.mulVec_smul] at hMv
    ext i
    have := congrFun hMv i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left hc
  refine ⟨ℓ, hMℓ, fun ℓ' hMℓ' => ?_⟩
  by_contra hne
  -- Two distinct lines in `ker M` span all of `(ZMod p)^2`, contradicting `M ≠ 0`!
  have hlin : ∀ u : Fin 2 → ZMod p, M.mulVec u = 0 := by
    intro u
    cases ℓ with
    | none =>
      cases ℓ' with
      | none => exact absurd rfl hne
      | some t =>
        have hu : u = u 0 • p1Vec p (some t) + (u 1 - u 0 * t) • p1Vec p none := by
          ext i; fin_cases i <;> simp [p1Vec] <;> ring
        rw [hu, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hMℓ', hMℓ]; simp
    | some t =>
      cases ℓ' with
      | none =>
        have hu : u = u 0 • p1Vec p (some t) + (u 1 - u 0 * t) • p1Vec p none := by
          ext i; fin_cases i <;> simp [p1Vec] <;> ring
        rw [hu, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hMℓ, hMℓ']; simp
      | some t' =>
        have htt : t' - t ≠ 0 := sub_ne_zero.mpr (fun h => hne (congrArg some h))
        let a := (u 1 - u 0 * t) / (t' - t)
        let b := u 0 - a
        have hu : u = b • p1Vec p (some t) + a • p1Vec p (some t') := by
          ext i; fin_cases i
          · simp [p1Vec, b]
          · simp [p1Vec, b, a]
            field_simp [htt]; ring
        rw [hu, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hMℓ, hMℓ']; simp
  apply hM
  ext i j
  have h0 := congrFun (hlin (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using h0

open scoped Classical in
/-- Principal generator of the left ideal `{α ∈ Hurwitz | (phiMat α) * p1Vec ℓ = 0}` has norm `p`. -/
lemma exists_hurwitz_gen_of_p1 {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {r s : ZMod p} (hrs : r ^ 2 + s ^ 2 + 1 = 0) (ℓ : Option (ZMod p)) :
    ∃ π ∈ HSet p,
      (phiMat r s π).mulVec (p1Vec p ℓ) = 0 ∧
      ∀ α : ℍ[ℚ], IsHurwitz α →
        ((phiMat r s α).mulVec (p1Vec p ℓ) = 0 ↔ ∃ β : ℍ[ℚ], IsHurwitz β ∧ α = β * π) := by
  let J : Set ℍ[ℚ] := {α | IsHurwitz α ∧ (phiMat r s α).mulVec (p1Vec p ℓ) = 0}
  -- First show `∃ α ∈ J, α ≠ 0 ∧ ¬ p ∣ α` (so `normSq < p^2`) using surjectivity of `phiMat`!
  have hex_nondiv : ∃ α ∈ J, phiMat r s α ≠ 0 := by
    let M : Matrix (Fin 2) (Fin 2) (ZMod p) :=
      match ℓ with
      | none => !![1, 0; 0, 0]
      | some t => !![-t, 1; 0, 0]
    have hM0 : M ≠ 0 := by
      cases ℓ with
      | none => intro h; have := congrFun (congrFun h 0) 0; simp [M] at this
      | some t => intro h; have := congrFun (congrFun h 0) 1; simp [M] at this
    have hMv : M.mulVec (p1Vec p ℓ) = 0 := by
      cases ℓ with
      | none => ext i; fin_cases i <;> simp [M, p1Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      | some t => ext i; fin_cases i <;> simp [M, p1Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    obtain ⟨q, hqL, hqM⟩ := phiMat_surjective hp2 hrs M
    exact ⟨q, ⟨hqL.isHurwitz, by rw [hqM]; exact hMv⟩, by rw [hqM]; exact hM0⟩
  -- Every nonzero element of `J` has a positive nat norm; pick minimal `n > 0`!
  have hex_nat : ∃ n : ℕ, 0 < n ∧ ∃ α ∈ J, Quaternion.normSq α = (n : ℚ) := by
    obtain ⟨α, hαJ, hαM⟩ := hex_nondiv
    obtain ⟨n, hn⟩ := isHurwitz_normSq_nat hαJ.1
    have hn0 : 0 < n := by
      by_contra h0
      have hn' : n = 0 := by omega
      subst hn'
      have hα0 : α = 0 := (normSq_eq_zero_iff α).mp (by simpa using hn)
      subst hα0
      have hphi0 : phiMat r s 0 = 0 := (phiMat_eq_zero_iff hp2 hrs isHurwitz_zero).mpr ⟨0, isHurwitz_zero, by simp⟩
      exact hαM hphi0
    exact ⟨n, hn0, α, hαJ, hn⟩
  set n₀ := Nat.find hex_nat with hn₀_def
  obtain ⟨hn₀_pos, π, hπJ, hπN⟩ : 0 < n₀ ∧ ∃ α ∈ J, Quaternion.normSq α = (n₀ : ℚ) := Nat.find_spec hex_nat
  have hπ0 : π ≠ 0 := by
    intro h0; subst h0; simp at hπN
    have : n₀ = 0 := by exact_mod_cast hπN.symm
    omega
  have hdiv : ∀ α ∈ J, ∃ β : ℍ[ℚ], IsHurwitz β ∧ α = β * π := by
    intro α hαJ
    obtain ⟨γ, ρ, hγH, hρH, hαeq, hlt⟩ := hurwitz_right_div hαJ.1 hπJ.1 hπ0
    have hρJ : ρ ∈ J := by
      refine ⟨hρH, ?_⟩
      have hρ_sub : ρ = α - γ * π := by rw [hαeq]; abel
      rw [hρ_sub, phiMat_sub r s hαJ.1 (isHurwitz_mul hγH hπJ.1), Matrix.sub_mulVec,
        hαJ.2, phiMat_mul hp2 hrs hγH hπJ.1, ← Matrix.mulVec_mulVec, hπJ.2,
        Matrix.mulVec_zero, sub_zero]
    obtain ⟨m, hm⟩ := isHurwitz_normSq_nat hρH
    have hm_lt : m < n₀ := by
      have : (m : ℚ) < (n₀ : ℚ) := by rw [← hm, ← hπN]; exact hlt
      exact_mod_cast this
    have hm0 : m = 0 := by
      by_contra hm_ne
      exact Nat.find_min hex_nat hm_lt ⟨Nat.pos_of_ne_zero hm_ne, ρ, hρJ, hm⟩
    subst hm0
    have hρ0 : ρ = 0 := (normSq_eq_zero_iff ρ).mp (by simpa using hm)
    exact ⟨γ, hγH, by rw [hαeq, hρ0, add_zero]⟩
  -- Now prove `n₀ = p`!
  -- First, `p ∈ J`, so `p = β * π`, hence `n₀ ∣ p^2`.
  have hpJ : (p : ℍ[ℚ]) ∈ J := by
    refine ⟨isHurwitz_natCast p, ?_⟩
    have hphi_p : phiMat r s (p : ℍ[ℚ]) = 0 :=
      (phiMat_eq_zero_iff hp2 hrs (isHurwitz_natCast p)).mpr ⟨1, isHurwitz_one, by simp⟩
    rw [hphi_p, Matrix.zero_mulVec]
  obtain ⟨βp, hβpH, hpeq⟩ := hdiv (p : ℍ[ℚ]) hpJ
  obtain ⟨k, hk⟩ := isHurwitz_normSq_nat hβpH
  have hdvd_p2 : n₀ ∣ p ^ 2 := by
    have hns := congrArg Quaternion.normSq hpeq
    rw [Quaternion.normSq_natCast, map_mul, hk, hπN] at hns
    have heq : p ^ 2 = k * n₀ := by exact_mod_cast hns
    exact ⟨k, by rw [heq, mul_comm]⟩
  -- Next, `n₀ ≠ 1` (else `π` is a unit, so `1 ∈ J`, impossible since `phiMat 1 = 1` doesn't kill `p1Vec ℓ`).
  have hn₀_ne1 : n₀ ≠ 1 := by
    intro h1
    have hπ1 : π ∈ HSet 1 := mem_HSet.mpr ⟨hπJ.1, by rw [hπN, h1]⟩
    have hinv := isHurwitz_unit_inv hπ1
    have h1J : (1 : ℍ[ℚ]) ∈ J := by
      refine ⟨isHurwitz_one, ?_⟩
      rw [← hinv.2.2, phiMat_mul hp2 hrs (mem_HSet.mp hinv.1).1 hπJ.1,
        ← Matrix.mulVec_mulVec, hπJ.2, Matrix.mulVec_zero]
    have hphi1 : phiMat r s 1 = 1 := by
      have h1d : (1 : ℍ[ℚ]) = ofDoubled 2 0 0 0 := by ext <;> simp [ofDoubled]
      rw [h1d, toMat_ofDoubled]
      have h2ne := two_ne_zero_zmod hp2
      ext i j; fin_cases i <;> fin_cases j <;> simp [toMat, inv_mul_cancel₀ h2ne]
    have h0 := h1J.2
    rw [hphi1, Matrix.one_mulVec] at h0
    exact p1Vec_ne_zero ℓ h0
  -- Finally, `n₀ ≠ p^2` (else `p ∣ π`, so `p ∣ α` for every `α ∈ J`, contradicting `hex_nondiv`!).
  have hn₀_nep2 : n₀ ≠ p ^ 2 := by
    intro hp2eq
    have hk1 : k = 1 := by
      have hns := congrArg Quaternion.normSq hpeq
      rw [Quaternion.normSq_natCast, map_mul, hk, hπN, hp2eq] at hns
      have heq : p ^ 2 = k * p ^ 2 := by exact_mod_cast hns
      have hp2pos : 0 < p ^ 2 := pow_pos hp.1.pos 2
      nlinarith
    have hβ1 : βp ∈ HSet 1 := mem_HSet.mpr ⟨hβpH, by rw [hk, hk1]⟩
    have hinv := isHurwitz_unit_inv hβ1
    have hπ_div : ∃ γ, IsHurwitz γ ∧ π = (p : ℍ[ℚ]) * γ := by
      refine ⟨star βp, (mem_HSet.mp hinv.1).1, ?_⟩
      have h := congrArg (star βp * ·) hpeq
      rw [← mul_assoc, hinv.2.2, one_mul] at h
      have hcomm : star βp * (p : ℍ[ℚ]) = (p : ℍ[ℚ]) * star βp := by
        rw [Nat.cast_comm]
      exact h.symm.trans hcomm
    have hphiπ : phiMat r s π = 0 := (phiMat_eq_zero_iff hp2 hrs hπJ.1).mpr hπ_div
    obtain ⟨α, hαJ, hαM⟩ := hex_nondiv
    obtain ⟨β, hβH, rfl⟩ := hdiv α hαJ
    rw [phiMat_mul hp2 hrs hβH hπJ.1, hphiπ, mul_zero] at hαM
    exact hαM rfl
  have hn₀_eq_p : n₀ = p := by
    obtain ⟨e, he2, heq⟩ := (Nat.dvd_prime_pow hp.1).mp hdvd_p2
    interval_cases e
    · exact absurd (by simpa using heq) hn₀_ne1
    · simpa using heq
    · exact absurd heq hn₀_nep2
  refine ⟨π, mem_HSet.mpr ⟨hπJ.1, by rw [hπN, hn₀_eq_p]⟩, hπJ.2, fun α hαH => ⟨fun hkill => hdiv α ⟨hαH, hkill⟩, ?_⟩⟩
  rintro ⟨β, hβH, rfl⟩
  rw [phiMat_mul hp2 hrs hβH hπJ.1, ← Matrix.mulVec_mulVec, hπJ.2, Matrix.mulVec_zero]

open scoped Classical in
lemma HSet_p_ker_card {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {r s : ZMod p} (hrs : r ^ 2 + s ^ 2 + 1 = 0) (ℓ : Option (ZMod p)) :
    ((HSet p).filter fun π => (phiMat r s π).mulVec (p1Vec p ℓ) = 0).card = 24 := by
  obtain ⟨π₀, hπ₀, hπ₀kill, hπ₀gen⟩ := exists_hurwitz_gen_of_p1 hp2 hrs ℓ
  have hπ₀H := (mem_HSet.mp hπ₀).1
  have hπ₀N := (mem_HSet.mp hπ₀).2
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.1.pos
  have hbij : ((HSet p).filter fun π => (phiMat r s π).mulVec (p1Vec p ℓ) = 0).card = (HSet 1).card := by
    symm
    refine Finset.card_bij (fun u _ => u * π₀) ?_ ?_ ?_
    · intro u hu
      have huH := (mem_HSet.mp hu).1; have huN := (mem_HSet.mp hu).2
      refine Finset.mem_filter.mpr ⟨mem_HSet.mpr ⟨isHurwitz_mul huH hπ₀H, ?_⟩, ?_⟩
      · rw [map_mul, huN, hπ₀N]; simp
      · exact (hπ₀gen (u * π₀) (isHurwitz_mul huH hπ₀H)).mpr ⟨u, huH, rfl⟩
    · intro u1 _ u2 _ heq
      have h := congrArg (· * star π₀) heq
      rw [mul_assoc, mul_assoc, Quaternion.self_mul_star, hπ₀N] at h
      have hsub : (u1 - u2) * (↑(p : ℚ) : ℍ[ℚ]) = 0 := by rw [sub_mul, sub_eq_zero]; exact h
      have hns := congrArg Quaternion.normSq hsub
      have hpns : Quaternion.normSq (↑(p : ℚ) : ℍ[ℚ]) = (p : ℚ) ^ 2 := by
        rw [Quaternion.normSq_def']; simp [sq]
      rw [map_mul, hpns, map_zero] at hns
      have hp2ne : (p : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hp_pos.ne'
      exact sub_eq_zero.mp ((normSq_eq_zero_iff _).mp ((mul_eq_zero.mp hns).resolve_right hp2ne))
    · intro π hπ
      obtain ⟨hπp, hπkill⟩ := Finset.mem_filter.mp hπ
      obtain ⟨hπH, hπN⟩ := mem_HSet.mp hπp
      obtain ⟨u, huH, rfl⟩ := (hπ₀gen π hπH).mp hπkill
      rw [map_mul, hπ₀N] at hπN
      have huN : Quaternion.normSq u = 1 := by
        have : Quaternion.normSq u * (p : ℚ) = 1 * (p : ℚ) := by linarith
        exact mul_right_cancel₀ hp_pos.ne' this
      exact ⟨u, mem_HSet.mpr ⟨huH, by simpa using huN⟩, rfl⟩
  rw [hbij, HSet_one_card]

open scoped Classical in
lemma HSet_p_card {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (HSet p).card = 24 * (p + 1) := by
  obtain ⟨r, s, hrs⟩ := exists_sq_add_sq_add_one_zmod p
  have hpart : (HSet p).card =
      ∑ ℓ : Option (ZMod p), ((HSet p).filter fun π => (phiMat r s π).mulVec (p1Vec p ℓ) = 0).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_congr rfl (fun ℓ _ => Finset.card_filter _ _),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun π hπ => ?_
    obtain ⟨hπH, hπN⟩ := mem_HSet.mp hπ
    have hMne : phiMat r s π ≠ 0 := by
      intro h0
      obtain ⟨γ, hγH, rfl⟩ := (phiMat_eq_zero_iff hp2 hrs hπH).mp h0
      obtain ⟨k, hk⟩ := isHurwitz_normSq_nat hγH
      rw [map_mul, Quaternion.normSq_natCast, hk] at hπN
      have heq : p ^ 2 * k = p := by exact_mod_cast hπN
      have hp2ge := hp.1.two_le
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · omega
      · nlinarith
    have hdet : (phiMat r s π).det = 0 := by
      rw [det_phiMat hp2 hrs hπH hπN, ZMod.natCast_self]
    obtain ⟨ℓ₀, hℓ₀, huniq⟩ := exists_unique_ker_p1 hMne hdet
    symm
    rw [Finset.sum_eq_single ℓ₀]
    · simp [hℓ₀]
    · intro ℓ _ hne; rw [if_neg (fun h => hne (huniq ℓ h))]
    · intro h; exact absurd (Finset.mem_univ ℓ₀) h
  rw [hpart, Finset.sum_congr rfl (fun ℓ _ => HSet_p_ker_card hp2 hrs ℓ),
    Finset.sum_const, Finset.card_univ, Fintype.card_option, ZMod.card, smul_eq_mul, mul_comm]

open scoped Classical in
/-- Key Hecke-style counting recurrence for Hurwitz quaternions:
`H(p * n) = (p + 1) * H(n) - p * H(n / p)` (with the second term 0 if `¬ p ∣ n`)! -/
lemma HSet_mul_prime_card {p n : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hn : 0 < n) :
    (HSet (p * n)).card + p * (if p ∣ n then (HSet (n / p)).card else 0) =
      (p + 1) * (HSet n).card := by
  obtain ⟨r, s, hrs⟩ := exists_sq_add_sq_add_one_zmod p
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.1.pos
  -- Double count pairs `(β, π) ∈ HSet n ×ˢ HSet p` grouped by their product `α = β * π ∈ HSet (p * n)`!
  have hfib : ∀ α ∈ HSet (p * n),
      ((HSet n ×ˢ HSet p).filter fun q => q.1 * q.2 = α).card =
        if phiMat r s α = 0 then 24 * (p + 1) else 24 := by
    intro α hα
    obtain ⟨hαH, hαN⟩ := mem_HSet.mp hα
    split_ifs with h0
    · -- `p ∣ α`, so `α = p * γ`, and EVERY `π ∈ HSet p` divides `α` on the right (`β = γ * star π`)!
      obtain ⟨γ, hγH, hαeq⟩ := (phiMat_eq_zero_iff hp2 hrs hαH).mp h0
      have hbij : ((HSet n ×ˢ HSet p).filter fun q => q.1 * q.2 = α).card = (HSet p).card := by
        symm
        refine Finset.card_bij (fun π _ => (γ * star π, π)) ?_ ?_ ?_
        · intro π hπ
          obtain ⟨hπH, hπN⟩ := mem_HSet.mp hπ
          have hγN : Quaternion.normSq γ * (p : ℚ) = (n : ℚ) := by
            have hns := congrArg Quaternion.normSq hαeq
            rw [hαN, map_mul, Quaternion.normSq_natCast] at hns
            have hp0 : (p : ℚ) ≠ 0 := hp_pos.ne'
            push_cast at hns
            nlinarith
          have hβH : γ * star π ∈ HSet n := by
            refine mem_HSet.mpr ⟨isHurwitz_mul hγH (isHurwitz_star hπH), ?_⟩
            rw [map_mul, Quaternion.normSq_star, hπN, hγN]
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hβH, hπ⟩, ?_⟩
          rw [mul_assoc, Quaternion.star_mul_self, hπN, hαeq]
          have : γ * (↑(p : ℚ) : ℍ[ℚ]) = (p : ℍ[ℚ]) * γ := by
            have hpq : (↑(p : ℚ) : ℍ[ℚ]) = (p : ℍ[ℚ]) := by norm_cast
            rw [hpq, Nat.cast_comm]
          exact this
        · intro π1 _ π2 _ h; exact (Prod.mk.inj h).2
        · rintro ⟨β, π⟩ hmem
          obtain ⟨hbp, hprod⟩ := Finset.mem_filter.mp hmem
          obtain ⟨_, hπ⟩ := Finset.mem_product.mp hbp
          have hπN := (mem_HSet.mp hπ).2
          refine ⟨π, hπ, ?_⟩
          have hβ_eq : β = γ * star π := by
            dsimp only at hprod
            have h1 := congrArg (· * star π) hprod
            rw [mul_assoc, Quaternion.self_mul_star, hπN, hαeq] at h1
            have hpq : (↑(p : ℚ) : ℍ[ℚ]) = (p : ℍ[ℚ]) := by ext <;> simp
            have h1' : (p : ℍ[ℚ]) * β = (p : ℍ[ℚ]) * (γ * star π) := by
              calc (p : ℍ[ℚ]) * β = β * (p : ℍ[ℚ]) := Nat.cast_comm p β
                _ = β * (↑(p : ℚ) : ℍ[ℚ]) := by rw [hpq]
                _ = (p : ℍ[ℚ]) * γ * star π := h1
                _ = (p : ℍ[ℚ]) * (γ * star π) := mul_assoc _ _ _
            have hsub : (p : ℍ[ℚ]) * (β - γ * star π) = 0 := by rw [mul_sub, sub_eq_zero]; exact h1'
            have hns := congrArg Quaternion.normSq hsub
            rw [map_mul, Quaternion.normSq_natCast, map_zero] at hns
            exact sub_eq_zero.mp ((normSq_eq_zero_iff _).mp
              ((mul_eq_zero.mp hns).resolve_left (pow_ne_zero 2 hp_pos.ne')))
          simp [hβ_eq]
      rw [hbij, HSet_p_card hp2]
    · -- `p ∤ α`, so `ker (phiMat α)` is a UNIQUE line `ℓ₀`, giving exactly 24 pairs!
      have hdet : (phiMat r s α).det = 0 := by
        rw [det_phiMat hp2 hrs hαH hαN]; push_cast; simp [ZMod.natCast_self]
      obtain ⟨ℓ₀, hℓ₀, huniq⟩ := exists_unique_ker_p1 h0 hdet
      obtain ⟨π₀, hπ₀, hπ₀kill, hπ₀gen⟩ := exists_hurwitz_gen_of_p1 hp2 hrs ℓ₀
      have hbij : ((HSet n ×ˢ HSet p).filter fun q => q.1 * q.2 = α).card =
          ((HSet p).filter fun π => (phiMat r s π).mulVec (p1Vec p ℓ₀) = 0).card := by
        refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
        · rintro ⟨β, π⟩ hmem
          obtain ⟨hbp, hprod⟩ := Finset.mem_filter.mp hmem
          obtain ⟨hβ, hπ⟩ := Finset.mem_product.mp hbp
          refine Finset.mem_filter.mpr ⟨hπ, ?_⟩
          have hπH := (mem_HSet.mp hπ).1; have hπN := (mem_HSet.mp hπ).2
          have hπne : phiMat r s π ≠ 0 := by
            intro hπ0
            obtain ⟨γ, hγH, rfl⟩ := (phiMat_eq_zero_iff hp2 hrs hπH).mp hπ0
            obtain ⟨k, hk⟩ := isHurwitz_normSq_nat hγH
            rw [map_mul, Quaternion.normSq_natCast, hk] at hπN
            have : p ^ 2 * k = p := by exact_mod_cast hπN
            have hp2ge := hp.1.two_le
            rcases Nat.eq_zero_or_pos k with rfl | hkpos
            · omega
            · nlinarith
          have hπdet : (phiMat r s π).det = 0 := by
            rw [det_phiMat hp2 hrs hπH hπN, ZMod.natCast_self]
          obtain ⟨ℓ, hℓ, _⟩ := exists_unique_ker_p1 hπne hπdet
          have hαℓ : (phiMat r s α).mulVec (p1Vec p ℓ) = 0 := by
            rw [← hprod, phiMat_mul hp2 hrs (mem_HSet.mp hβ).1 hπH,
              ← Matrix.mulVec_mulVec, hℓ, Matrix.mulVec_zero]
          rw [huniq ℓ hαℓ] at hℓ; exact hℓ
        · rintro ⟨β1, π1⟩ h1 ⟨β2, π2⟩ h2 (hπeq : π1 = π2)
          subst hπeq
          have hp1 := (Finset.mem_filter.mp h1).2
          have hp2' := (Finset.mem_filter.mp h2).2
          have hπN := (mem_HSet.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2).2
          have heq : β1 * π1 = β2 * π1 := hp1.trans hp2'.symm
          have h := congrArg (· * star π1) heq
          rw [mul_assoc, mul_assoc, Quaternion.self_mul_star, hπN] at h
          have hsub : (β1 - β2) * (↑(p : ℚ) : ℍ[ℚ]) = 0 := by rw [sub_mul, sub_eq_zero]; exact h
          have hns := congrArg Quaternion.normSq hsub
          have hpns : Quaternion.normSq (↑(p : ℚ) : ℍ[ℚ]) = (p : ℚ) ^ 2 := by
            rw [Quaternion.normSq_def']; simp [sq]
          rw [map_mul, hpns, map_zero] at hns
          have hβeq : β1 = β2 := sub_eq_zero.mp ((normSq_eq_zero_iff _).mp
            ((mul_eq_zero.mp hns).resolve_right (pow_ne_zero 2 hp_pos.ne')))
          simp [hβeq]
        · intro π hπ
          obtain ⟨hπp, hπkill⟩ := Finset.mem_filter.mp hπ
          obtain ⟨hπH, hπN⟩ := mem_HSet.mp hπp
          obtain ⟨u, huH, hπeq⟩ := (hπ₀gen π hπH).mp hπkill
          have huN : Quaternion.normSq u = 1 := by
            have hns := congrArg Quaternion.normSq hπeq
            rw [hπN, map_mul, (mem_HSet.mp hπ₀).2] at hns
            have : Quaternion.normSq u * (p : ℚ) = 1 * (p : ℚ) := by linarith
            exact mul_right_cancel₀ hp_pos.ne' this
          have huinv := isHurwitz_unit_inv (mem_HSet.mpr ⟨huH, by simpa using huN⟩)
          obtain ⟨β₀, hβ₀H, hαeq⟩ := (hπ₀gen α hαH).mp hℓ₀
          set β := β₀ * star u
          have hβH : IsHurwitz β := isHurwitz_mul hβ₀H (mem_HSet.mp huinv.1).1
          have hprod : β * π = α := by
            dsimp only [β]
            rw [hπeq, mul_assoc, ← mul_assoc (star u), huinv.2.2, one_mul, ← hαeq]
          have hβN : Quaternion.normSq β = (n : ℚ) := by
            have hns := congrArg Quaternion.normSq hprod
            rw [map_mul, hπN, hαN] at hns
            push_cast at hns
            have : Quaternion.normSq β * (p : ℚ) = (n : ℚ) * (p : ℚ) := by linarith
            exact mul_right_cancel₀ hp_pos.ne' this
          exact ⟨(β, π), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_HSet.mpr ⟨hβH, hβN⟩, hπp⟩, hprod⟩, rfl⟩
      rw [hbij, HSet_p_ker_card hp2 hrs ℓ₀]
  -- Count the divisible set `{α ∈ HSet (p * n) | phiMat α = 0}`!
  have hdiv_card : ((HSet (p * n)).filter fun α => phiMat r s α = 0).card =
      if p ∣ n then (HSet (n / p)).card else 0 := by
    split_ifs with hpn
    · obtain ⟨m, rfl⟩ := hpn
      rw [Nat.mul_div_cancel_left m hp.1.pos]
      symm
      refine Finset.card_bij (fun γ _ => (p : ℍ[ℚ]) * γ) ?_ ?_ ?_
      · intro γ hγ
        obtain ⟨hγH, hγN⟩ := mem_HSet.mp hγ
        refine Finset.mem_filter.mpr ⟨mem_HSet.mpr ⟨isHurwitz_mul (isHurwitz_natCast p) hγH, ?_⟩,
          (phiMat_eq_zero_iff hp2 hrs (isHurwitz_mul (isHurwitz_natCast p) hγH)).mpr ⟨γ, hγH, rfl⟩⟩
        rw [map_mul, Quaternion.normSq_natCast, hγN]; push_cast; ring
      · intro γ1 _ γ2 _ heq
        have hsub : (p : ℍ[ℚ]) * (γ1 - γ2) = 0 := by rw [mul_sub, sub_eq_zero]; exact heq
        have hns := congrArg Quaternion.normSq hsub
        rw [map_mul, Quaternion.normSq_natCast, map_zero] at hns
        exact sub_eq_zero.mp ((normSq_eq_zero_iff _).mp
          ((mul_eq_zero.mp hns).resolve_left (pow_ne_zero 2 hp_pos.ne')))
      · intro α hα
        obtain ⟨hαpn, hα0⟩ := Finset.mem_filter.mp hα
        obtain ⟨hαH, hαN⟩ := mem_HSet.mp hαpn
        obtain ⟨γ, hγH, hαeq⟩ := (phiMat_eq_zero_iff hp2 hrs hαH).mp hα0
        have hγN : Quaternion.normSq γ = (m : ℚ) := by
          have hns := congrArg Quaternion.normSq hαeq
          rw [hαN, map_mul, Quaternion.normSq_natCast] at hns
          push_cast at hns
          have : (p : ℚ) ^ 2 * Quaternion.normSq γ = (p : ℚ) ^ 2 * (m : ℚ) := by linarith
          exact mul_left_cancel₀ (pow_ne_zero 2 hp_pos.ne') this
        exact ⟨γ, mem_HSet.mpr ⟨hγH, hγN⟩, hαeq.symm⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro α hα h0
      obtain ⟨hαH, hαN⟩ := mem_HSet.mp hα
      obtain ⟨γ, hγH, rfl⟩ := (phiMat_eq_zero_iff hp2 hrs hαH).mp h0
      obtain ⟨k, hk⟩ := isHurwitz_normSq_nat hγH
      rw [map_mul, Quaternion.normSq_natCast, hk] at hαN
      have heq : p ^ 2 * k = p * n := by exact_mod_cast hαN
      have hkn : p * k = n := by nlinarith [hp.1.pos]
      exact hpn ⟨k, hkn.symm⟩
  -- Now sum the fibers!
  have htotal : (HSet n ×ˢ HSet p).card =
      ∑ α ∈ HSet (p * n), ((HSet n ×ˢ HSet p).filter fun q => q.1 * q.2 = α).card := by
    apply Finset.card_eq_sum_card_fiberwise (f := fun q : ℍ[ℚ] × ℍ[ℚ] => q.1 * q.2)
    rintro ⟨β, π⟩ hmem
    obtain ⟨hβ, hπ⟩ := Finset.mem_product.mp hmem
    refine mem_HSet.mpr ⟨isHurwitz_mul (mem_HSet.mp hβ).1 (mem_HSet.mp hπ).1, ?_⟩
    rw [map_mul, (mem_HSet.mp hβ).2, (mem_HSet.mp hπ).2]; push_cast; ring
  rw [Finset.card_product, HSet_p_card hp2] at htotal
  rw [Finset.sum_congr rfl hfib] at htotal
  have hsplit : (∑ α ∈ HSet (p * n), if phiMat r s α = 0 then 24 * (p + 1) else 24) =
      24 * (HSet (p * n)).card + 24 * p * ((HSet (p * n)).filter fun α => phiMat r s α = 0).card := by
    have hstep : ∀ α ∈ HSet (p * n),
        (if phiMat r s α = 0 then 24 * (p + 1) else 24) =
          24 + (if phiMat r s α = 0 then 24 * p else 0) := by
      intro α _; split_ifs <;> ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    ring
  rw [hsplit, hdiv_card] at htotal
  have hmul24 : 24 * ((HSet (p * n)).card + p * (if p ∣ n then (HSet (n / p)).card else 0)) =
      24 * ((p + 1) * (HSet n).card) := by
    linarith
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 24) hmul24

/-- For every odd positive integer `m`, `(HSet m).card = 24 * σ(m)`. -/
lemma HSet_odd_card : ∀ m : ℕ, Odd m → (HSet m).card = 24 * ∑ d ∈ m.divisors, d := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hm_pos : 0 < m := by obtain ⟨k, rfl⟩ := hm; omega
    by_cases hm1 : m = 1
    · subst hm1; simp [HSet_one_card]
    · set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hpm : p ∣ m := Nat.minFac_dvd m
      have hp2 : p ≠ 2 := by
        intro h2; rw [h2] at hpm; obtain ⟨k, rfl⟩ := hm; omega
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨n, hmn⟩ := hpm
      have hn_pos : 0 < n := by
        by_contra h0; have : n = 0 := by omega
        subst this; simp at hmn; omega
      have hn_odd : Odd n := (Nat.odd_mul.mp (hmn ▸ hm)).2
      have hn_lt : n < m := by
        have := hp.two_le; nlinarith
      have hrec := HSet_mul_prime_card (p := p) (n := n) hp2 hn_pos
      rw [← hmn] at hrec
      have ihn := ih n hn_lt hn_odd
      -- Arithmetic identity: `σ(p * n) + p * (if p ∣ n then σ(n / p) else 0) = (p + 1) * σ(n)`!
      have hsig : (∑ d ∈ (p * n).divisors, d) + p * (if p ∣ n then ∑ d ∈ (n / p).divisors, d else 0) =
          (p + 1) * ∑ d ∈ n.divisors, d := by
        -- Write `n = p ^ e * u` with `p ∤ u` (`e = n.factorization p`)!
        set e := n.factorization p
        have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
        set u := n / p ^ e
        have hn_eq : p ^ e * u = n := Nat.mul_div_cancel' hpe_dvd
        have hpu : ¬ p ∣ u := by
          intro h
          have h1 : p ^ (e + 1) ∣ n := by
            obtain ⟨t, ht⟩ := h; exact ⟨t, by rw [← hn_eq, ht, pow_succ]; ring⟩
          have := (hp.pow_dvd_iff_le_factorization hn_pos.ne').mp h1
          omega
        have hcop_e : Nat.Coprime (p ^ e) u := (hp.coprime_iff_not_dvd.mpr hpu).pow_left e
        have hcop_e1 : Nat.Coprime (p ^ (e + 1)) u := (hp.coprime_iff_not_dvd.mpr hpu).pow_left (e + 1)
        have hsig_mul : ∀ a b : ℕ, Nat.Coprime a b →
            (∑ d ∈ (a * b).divisors, d) = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
          intro a b hcop
          have h1 := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
          simpa [ArithmeticFunction.sigma_apply] using h1
        have hsig_ppow : ∀ k : ℕ, (∑ d ∈ (p ^ k).divisors, d) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
          intro k
          rw [Nat.divisors_prime_pow hp, Finset.sum_map]
          rfl
        have h1 : (∑ d ∈ (p * n).divisors, d) =
            (∑ i ∈ Finset.range (e + 2), p ^ i) * (∑ d ∈ u.divisors, d) := by
          rw [← hn_eq, show p * (p ^ e * u) = p ^ (e + 1) * u by rw [pow_succ']; ring,
            hsig_mul _ _ hcop_e1, hsig_ppow]
        have h2 : (∑ d ∈ n.divisors, d) =
            (∑ i ∈ Finset.range (e + 1), p ^ i) * (∑ d ∈ u.divisors, d) := by
          rw [← hn_eq, hsig_mul _ _ hcop_e, hsig_ppow]
        by_cases hpn : p ∣ n
        · have he1 : 1 ≤ e :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn_pos.ne'⟩))
          have hcop_em1 : Nat.Coprime (p ^ (e - 1)) u := (hp.coprime_iff_not_dvd.mpr hpu).pow_left (e - 1)
          have hndiv : n / p = p ^ (e - 1) * u := by
            rw [← hn_eq, show p ^ e * u = p * (p ^ (e - 1) * u) by
              rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel he1],
              Nat.mul_div_cancel_left _ hp.pos]
          have h3 : (∑ d ∈ (n / p).divisors, d) =
              (∑ i ∈ Finset.range e, p ^ i) * (∑ d ∈ u.divisors, d) := by
            rw [hndiv, hsig_mul _ _ hcop_em1, hsig_ppow, Nat.sub_add_cancel he1]
          rw [if_pos hpn, h1, h2, h3]
          have hgeom : (∑ i ∈ Finset.range (e + 2), p ^ i) + p * (∑ i ∈ Finset.range e, p ^ i) =
              (p + 1) * (∑ i ∈ Finset.range (e + 1), p ^ i) := by
            have hshift : p * (∑ i ∈ Finset.range e, p ^ i) + 1 = ∑ i ∈ Finset.range (e + 1), p ^ i := by
              rw [Finset.sum_range_succ', Finset.mul_sum]
              simp [pow_succ']
            rw [Finset.sum_range_succ (n := e + 1), Finset.sum_range_succ (n := e)]
            rw [Finset.sum_range_succ (n := e)] at hshift
            have hp1 : p ^ (e + 1) = p * p ^ e := pow_succ' p e
            rw [hp1]
            nlinarith
          calc (∑ i ∈ Finset.range (e + 2), p ^ i) * (∑ d ∈ u.divisors, d) +
                p * ((∑ i ∈ Finset.range e, p ^ i) * (∑ d ∈ u.divisors, d))
              = ((∑ i ∈ Finset.range (e + 2), p ^ i) + p * (∑ i ∈ Finset.range e, p ^ i)) *
                  (∑ d ∈ u.divisors, d) := by ring
            _ = (p + 1) * ((∑ i ∈ Finset.range (e + 1), p ^ i) * (∑ d ∈ u.divisors, d)) := by
                rw [hgeom]; ring
        · have he0 : e = 0 := Nat.factorization_eq_zero_of_not_dvd hpn
          rw [if_neg hpn, mul_zero, add_zero, h1, h2, he0]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
          ring
      by_cases hpn : p ∣ n
      · have hndiv_lt : n / p < m := lt_of_le_of_lt (Nat.div_le_self n p) hn_lt
        have hndiv_odd : Odd (n / p) := by
          obtain ⟨k, hk⟩ := hpn
          rw [hk, Nat.mul_div_cancel_left k hp.pos]
          exact (Nat.odd_mul.mp (hk ▸ hn_odd)).2
        have ihnp := ih (n / p) hndiv_lt hndiv_odd
        rw [if_pos hpn, ihnp, ihn, hmn] at hrec
        rw [if_pos hpn] at hsig
        rw [hmn]; linarith
      · rw [if_neg hpn, ihn, hmn] at hrec
        rw [if_neg hpn] at hsig
        rw [hmn]; linarith

open scoped Classical in
/-- For odd `m`, the number of odd-coordinate 4-square representations of `4 * m` is `2 * (LSet m).card`. -/
lemma odd_four_sq_card {m : ℕ} (hm : Odd m) :
    ((LTuples (4 * m)).filter fun p =>
      p.1 % 2 = 1 ∧ p.2.1 % 2 = 1 ∧ p.2.2.1 % 2 = 1 ∧ p.2.2.2 % 2 = 1).card =
      2 * (LSet m).card := by
  -- Split by `(u + v + w + z) % 4 ∈ {0, 2}`: negating `z` swaps the two halves!
  set S := (LTuples (4 * m)).filter fun p =>
    p.1 % 2 = 1 ∧ p.2.1 % 2 = 1 ∧ p.2.2.1 % 2 = 1 ∧ p.2.2.2 % 2 = 1
  set S0 := S.filter fun p => (p.1 + p.2.1 + p.2.2.1 + p.2.2.2) % 4 = 0
  set S2 := S.filter fun p => (p.1 + p.2.1 + p.2.2.1 + p.2.2.2) % 4 = 2
  have hS_split : S.card = S0.card + S2.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext ⟨u, v, w, z⟩
      simp only [S0, S2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h
        have hodd := (Finset.mem_filter.mp h).2
        dsimp only at hodd
        have hpar : (u + v + w + z) % 2 = 0 := by omega
        have h4 : (u + v + w + z) % 4 = 0 ∨ (u + v + w + z) % 4 = 2 := by omega
        rcases h4 with h4 | h4
        · left; exact ⟨h, h4⟩
        · right; exact ⟨h, h4⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rw [Finset.disjoint_left]; intro p h1 h2
      have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2; omega
  have hS0_S2 : S0.card = S2.card := by
    refine Finset.card_bij (fun p _ => (p.1, p.2.1, p.2.2.1, -p.2.2.2)) ?_ ?_ ?_
    · rintro ⟨u, v, w, z⟩ h
      obtain ⟨hS, h0⟩ := Finset.mem_filter.mp h
      obtain ⟨hL, hu, hv, hw, hz⟩ := Finset.mem_filter.mp hS
      obtain ⟨hI, hsq⟩ := Finset.mem_filter.mp hL
      dsimp only at h0 hu hv hw hz hsq
      simp only [Finset.mem_product, mem_intSymIcc] at hI
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · simp only [Finset.mem_product, mem_intSymIcc]
        exact ⟨hI.1, hI.2.1, hI.2.2.1, by omega, by omega⟩
      · dsimp only; linear_combination hsq
      · dsimp only; omega
      · dsimp only; omega
    · rintro ⟨u1, v1, w1, z1⟩ _ ⟨u2, v2, w2, z2⟩ _ h
      simp only [Prod.mk.injEq, neg_inj] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
    · rintro ⟨u, v, w, z⟩ h
      obtain ⟨hS, h2⟩ := Finset.mem_filter.mp h
      obtain ⟨hL, hu, hv, hw, hz⟩ := Finset.mem_filter.mp hS
      obtain ⟨hI, hsq⟩ := Finset.mem_filter.mp hL
      dsimp only at h2 hu hv hw hz hsq
      simp only [Finset.mem_product, mem_intSymIcc] at hI
      refine ⟨(u, v, w, -z), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, by simp⟩
      · simp only [Finset.mem_product, mem_intSymIcc]
        exact ⟨hI.1, hI.2.1, hI.2.2.1, by omega, by omega⟩
      · dsimp only; linear_combination hsq
      · dsimp only; omega
      · dsimp only; omega
  have hS0_L : S0.card = (LSet m).card := by
    rw [show (LSet m).card = (LTuples m).card from Finset.card_image_of_injective _ ofInt4_injective]
    symm
    refine Finset.card_bij (fun p _ =>
      (p.1 + p.2.1 + p.2.2.1 + p.2.2.2,
       p.1 + p.2.1 - p.2.2.1 - p.2.2.2,
       p.1 - p.2.1 + p.2.2.1 - p.2.2.2,
       p.1 - p.2.1 - p.2.2.1 + p.2.2.2)) ?_ ?_ ?_
    · rintro ⟨a, b, c, d⟩ hL
      obtain ⟨hI, hsq⟩ := Finset.mem_filter.mp hL
      dsimp only at hsq
      simp only [Finset.mem_product, mem_intSymIcc] at hI
      have hpar : (a + b + c + d) % 2 = 1 := by
        obtain ⟨k, hk⟩ := hm
        have h2 : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) % 2 = 1 := by omega
        have hsq2 : ∀ x : ℤ, (x ^ 2) % 2 = x % 2 := by
          intro x; have := Int.mul_emod x x 2; rw [sq]; rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h | h <;> simp [h] at this ⊢ <;> omega
        have := hsq2 a; have := hsq2 b; have := hsq2 c; have := hsq2 d; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · simp only [Finset.mem_product, mem_intSymIcc]; push_cast
        refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · dsimp only; push_cast; linear_combination 4 * hsq
      · dsimp only; omega
      · dsimp only
        have : (a + b + c + d) + (a + b - c - d) + (a - b + c - d) + (a - b - c + d) = 4 * a := by ring
        omega
    · rintro ⟨a1, b1, c1, d1⟩ _ ⟨a2, b2, c2, d2⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨e1, e2, e3, e4⟩ := h
      ext <;> simp <;> omega
    · rintro ⟨u, v, w, z⟩ h
      obtain ⟨hS, h0⟩ := Finset.mem_filter.mp h
      obtain ⟨hL, hu, hv, hw, hz⟩ := Finset.mem_filter.mp hS
      obtain ⟨_, hsq⟩ := Finset.mem_filter.mp hL
      dsimp only at h0 hu hv hw hz hsq
      have h4a : 4 ∣ u + v + w + z := Int.dvd_of_emod_eq_zero h0
      have h4b : 4 ∣ u + v - w - z := by omega
      have h4c : 4 ∣ u - v + w - z := by omega
      have h4d : 4 ∣ u - v - w + z := by omega
      obtain ⟨a, ha⟩ := h4a; obtain ⟨b, hb⟩ := h4b; obtain ⟨c, hc⟩ := h4c; obtain ⟨d, hd⟩ := h4d
      have hsq' : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (m : ℤ) := by
        have : 16 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = 16 * (m : ℤ) := by
          have : (4 * a) ^ 2 + (4 * b) ^ 2 + (4 * c) ^ 2 + (4 * d) ^ 2 = 4 * (u ^ 2 + v ^ 2 + w ^ 2 + z ^ 2) := by
            rw [← ha, ← hb, ← hc, ← hd]; ring
          push_cast at hsq; linarith
        linarith
      have hbd : ∀ x : ℤ, x ^ 2 ≤ (m : ℤ) → -(m : ℤ) ≤ x ∧ x ≤ (m : ℤ) := by
        intro x hx; have hm1 : (1 : ℤ) ≤ m := by obtain ⟨k, rfl⟩ := hm; omega
        constructor <;> nlinarith
      refine ⟨(a, b, c, d), Finset.mem_filter.mpr ⟨?_, hsq'⟩, ?_⟩
      · simp only [Finset.mem_product, mem_intSymIcc]
        exact ⟨hbd a (by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]),
               hbd b (by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d]),
               hbd c (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]),
               hbd d (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c])⟩
      · simp only [Prod.mk.injEq]; omega
  omega

open scoped Classical in
/-- **Jacobi's Four-Square Theorem**: for all `n ≥ 1`,
`r₄(n) = (LSet n).card = 8 * ∑ d ∈ n.divisors with ¬ 4 ∣ d, d`. -/
theorem jacobi_four_squares (n : ℕ) (hn : 0 < n) :
    (LSet n).card = 8 * ∑ d ∈ n.divisors.filter (fun d => ¬ 4 ∣ d), d := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
    · rw [← two_mul] at hn ⊢
      have hk_pos : 0 < k := by omega
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | hk_odd
      · rw [← two_mul] at hk_pos ⊢
        -- `n = 4 * j`: split `LTuples (4 * j)` into all-even (`LTuples j`) and all-odd!
        have h4j : (LSet (4 * j)).card = (LSet j).card +
            ((LTuples (4 * j)).filter fun p =>
              p.1 % 2 = 1 ∧ p.2.1 % 2 = 1 ∧ p.2.2.1 % 2 = 1 ∧ p.2.2.2 % 2 = 1).card := by
          rw [show (LSet (4 * j)).card = (LTuples (4 * j)).card from
                Finset.card_image_of_injective _ ofInt4_injective,
              show (LSet j).card = (LTuples j).card from
                Finset.card_image_of_injective _ ofInt4_injective]
          set E := (LTuples (4 * j)).filter fun p =>
            p.1 % 2 = 0 ∧ p.2.1 % 2 = 0 ∧ p.2.2.1 % 2 = 0 ∧ p.2.2.2 % 2 = 0
          set O := (LTuples (4 * j)).filter fun p =>
            p.1 % 2 = 1 ∧ p.2.1 % 2 = 1 ∧ p.2.2.1 % 2 = 1 ∧ p.2.2.2 % 2 = 1
          have hE : E.card = (LTuples j).card := by
            symm
            refine Finset.card_bij (fun p _ => (2 * p.1, 2 * p.2.1, 2 * p.2.2.1, 2 * p.2.2.2)) ?_ ?_ ?_
            · rintro ⟨a, b, c, d⟩ hL
              obtain ⟨hI, hsq⟩ := Finset.mem_filter.mp hL
              dsimp only at hsq
              simp only [Finset.mem_product, mem_intSymIcc] at hI
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, by dsimp only; omega⟩
              · simp only [Finset.mem_product, mem_intSymIcc]; push_cast
                refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
              · dsimp only; push_cast; linear_combination 4 * hsq
            · rintro ⟨a1, b1, c1, d1⟩ _ ⟨a2, b2, c2, d2⟩ _ h
              simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega
            · rintro ⟨u, v, w, z⟩ hE_mem
              obtain ⟨hL, hu, hv, hw, hz⟩ := Finset.mem_filter.mp hE_mem
              obtain ⟨_, hsq⟩ := Finset.mem_filter.mp hL
              dsimp only at hu hv hw hz hsq
              have hsq' : (u / 2) ^ 2 + (v / 2) ^ 2 + (w / 2) ^ 2 + (z / 2) ^ 2 = (j : ℤ) := by
                have h2u : 2 * (u / 2) = u := by omega
                have h2v : 2 * (v / 2) = v := by omega
                have h2w : 2 * (w / 2) = w := by omega
                have h2z : 2 * (z / 2) = z := by omega
                rw [← h2u, ← h2v, ← h2w, ← h2z] at hsq
                push_cast at hsq
                linarith
              have hbd : ∀ x : ℤ, x ^ 2 ≤ (j : ℤ) → -(j : ℤ) ≤ x ∧ x ≤ (j : ℤ) := by
                intro x hx; have hj1 : (1 : ℤ) ≤ j := by omega
                constructor <;> nlinarith
              refine ⟨(u / 2, v / 2, w / 2, z / 2), Finset.mem_filter.mpr ⟨?_, hsq'⟩, ?_⟩
              · simp only [Finset.mem_product, mem_intSymIcc]
                exact ⟨hbd _ (by nlinarith [sq_nonneg (v/2), sq_nonneg (w/2), sq_nonneg (z/2)]),
                       hbd _ (by nlinarith [sq_nonneg (u/2), sq_nonneg (w/2), sq_nonneg (z/2)]),
                       hbd _ (by nlinarith [sq_nonneg (u/2), sq_nonneg (v/2), sq_nonneg (z/2)]),
                       hbd _ (by nlinarith [sq_nonneg (u/2), sq_nonneg (v/2), sq_nonneg (w/2)])⟩
              · simp only [Prod.mk.injEq]; omega
          have hdisj : Disjoint E O := by
            rw [Finset.disjoint_left]; intro p h1 h2
            have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2; omega
          have hunion : LTuples (4 * j) = E ∪ O := by
            ext ⟨u, v, w, z⟩
            simp only [E, O, Finset.mem_union, Finset.mem_filter]
            constructor
            · intro hL
              have hsq := (Finset.mem_filter.mp hL).2
              dsimp only at hsq
              have hsq4 : ∀ x : ℤ, (x ^ 2) % 4 = x % 2 := by
                intro x
                rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h | h
                · have hx : x = 2 * (x / 2) := by omega
                  rw [h]; conv_lhs => rw [hx]
                  ring_nf; omega
                · have hx : x = 2 * (x / 2) + 1 := by omega
                  rw [h]; conv_lhs => rw [hx]
                  ring_nf; omega
              have hu := hsq4 u; have hv := hsq4 v; have hw := hsq4 w; have hz := hsq4 z
              have h4 : (u ^ 2 + v ^ 2 + w ^ 2 + z ^ 2) % 4 = 0 := by omega
              have : u % 2 = 0 ∨ u % 2 = 1 := by omega
              have : v % 2 = 0 ∨ v % 2 = 1 := by omega
              have : w % 2 = 0 ∨ w % 2 = 1 := by omega
              have : z % 2 = 0 ∨ z % 2 = 1 := by omega
              by_cases hu0 : u % 2 = 0
              · left; exact ⟨hL, by omega⟩
              · right; exact ⟨hL, by omega⟩
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          rw [hunion, Finset.card_union_of_disjoint hdisj, hE]
        -- Helper: for any `m > 0`, `n = 2 * m` has `(2 * (2 * m)).divisors.filter (¬ 4 ∣ ·) = (2 * m).divisors.filter (¬ 4 ∣ ·)`!
        have hj_pos : 0 < j := by omega
        rcases Nat.even_or_odd j with ⟨t, rfl⟩ | hj_odd
        · -- `j = 2 * t` (`n = 8 * t`): no all-odd solution since `1+1+1+1 = 4 ≠ 0 mod 8`!
          rw [← two_mul] at hj_pos h4j ⊢
          have hO0 : ((LTuples (4 * (2 * t))).filter fun p =>
              p.1 % 2 = 1 ∧ p.2.1 % 2 = 1 ∧ p.2.2.1 % 2 = 1 ∧ p.2.2.2 % 2 = 1).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            rintro ⟨u, v, w, z⟩ hL ⟨hu, hv, hw, hz⟩
            have hsq := (Finset.mem_filter.mp hL).2
            dsimp only at hu hv hw hz hsq
            have hsq8 : ∀ x : ℤ, x % 2 = 1 → (x ^ 2) % 8 = 1 := by
              intro x hx
              set q := x / 2
              have h1 : x = 2 * q + 1 := by omega
              have h2 : x ^ 2 = 4 * (q * (q + 1)) + 1 := by rw [h1]; ring
              have hev : 2 ∣ q * (q + 1) := by
                rcases (show q % 2 = 0 ∨ q % 2 = 1 by omega) with h | h
                · refine ⟨(q / 2) * (q + 1), ?_⟩
                  have hq : q = 2 * (q / 2) := by omega
                  calc q * (q + 1) = (2 * (q / 2)) * (q + 1) := by rw [← hq]
                    _ = 2 * ((q / 2) * (q + 1)) := by ring
                · refine ⟨q * ((q + 1) / 2), ?_⟩
                  have hq : q + 1 = 2 * ((q + 1) / 2) := by omega
                  calc q * (q + 1) = q * (2 * ((q + 1) / 2)) := by rw [← hq]
                    _ = 2 * (q * ((q + 1) / 2)) := by ring
              obtain ⟨k', hk'⟩ := hev
              rw [h2, hk']; omega
            have := hsq8 u hu; have := hsq8 v hv; have := hsq8 w hw; have := hsq8 z hz
            push_cast at hsq
            omega
          rw [show 2 * (2 * (2 * t)) = 4 * (2 * t) by ring, h4j, hO0, add_zero,
            ih (2 * t) (by omega) hj_pos]
          congr 2
          symm
          ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨hd, _⟩, h4d⟩
            refine ⟨⟨?_, by omega⟩, h4d⟩
            rcases Nat.even_or_odd d with ⟨d', rfl⟩ | hd_odd
            · have hd'_odd : Odd d' := by
                rcases Nat.even_or_odd d' with ⟨c, rfl⟩ | ho
                · exfalso; exact h4d ⟨c, by omega⟩
                · exact ho
              have hcop : Nat.Coprime d' 4 := Nat.Coprime.symm (by
                rw [show (4 : ℕ) = 2 ^ 2 by rfl]
                exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨c, rfl⟩ := hd'_odd; omega)).pow_left 2)
              have hd2 : d' ∣ 4 * t := by
                obtain ⟨q, hq⟩ := hd
                have : 2 * (4 * t) = 2 * (d' * q) := by linarith
                exact ⟨q, by linarith⟩
              have hd't : d' ∣ t := hcop.dvd_of_dvd_mul_left hd2
              obtain ⟨q, rfl⟩ := hd't; exact ⟨q, by ring⟩
            · have hcop : Nat.Coprime d 4 := Nat.Coprime.symm (by
                rw [show (4 : ℕ) = 2 ^ 2 by rfl]
                exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨c, rfl⟩ := hd_odd; omega)).pow_left 2)
              exact hcop.dvd_of_dvd_mul_left hd
          · rintro ⟨⟨hd, _⟩, h4d⟩
            exact ⟨⟨dvd_trans hd ⟨4, by ring⟩, by omega⟩, h4d⟩
        · -- `j` odd (`n = 4 * j`): `(LSet (4*j)).card = 3 * (LSet j).card = 24 * σ(j)`!
          rw [show 2 * (2 * j) = 4 * j by ring, h4j, odd_four_sq_card hj_odd]
          have hLj := ih j (by omega) hj_pos
          have hodd_filt : j.divisors.filter (fun d => ¬ 4 ∣ d) = j.divisors := by
            rw [Finset.filter_eq_self]
            intro d hd h4d
            have hdj := (Nat.mem_divisors.mp hd).1
            have h2j : 2 ∣ j := dvd_trans ⟨2, rfl⟩ (dvd_trans h4d hdj)
            obtain ⟨c, rfl⟩ := hj_odd; omega
          rw [hodd_filt] at hLj
          have h4j_sum : (∑ d ∈ (4 * j).divisors.filter (fun d => ¬ 4 ∣ d), d) =
              3 * ∑ d ∈ j.divisors, d := by
            have hsplit : (4 * j).divisors.filter (fun d => ¬ 4 ∣ d) =
                j.divisors ∪ j.divisors.image (2 * ·) := by
              ext d
              simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
              constructor
              · rintro ⟨⟨hd, _⟩, h4d⟩
                rcases Nat.even_or_odd d with ⟨d', rfl⟩ | hd_odd
                · right
                  have hd'_odd : Odd d' := by
                    rcases Nat.even_or_odd d' with ⟨c, rfl⟩ | ho
                    · exfalso; exact h4d ⟨c, by omega⟩
                    · exact ho
                  have hcop : Nat.Coprime d' 2 := Nat.Coprime.symm
                    (Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨c, rfl⟩ := hd'_odd; omega))
                  have : d' ∣ 2 * j := by
                    obtain ⟨q, hq⟩ := hd
                    have : 2 * (2 * j) = 2 * (d' * q) := by linarith
                    exact ⟨q, by linarith⟩
                  exact ⟨d', ⟨hcop.dvd_of_dvd_mul_left this, hj_pos.ne'⟩, by omega⟩
                · left
                  have hcop : Nat.Coprime d 4 := Nat.Coprime.symm (by
                    rw [show (4 : ℕ) = 2 ^ 2 by rfl]
                    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨c, rfl⟩ := hd_odd; omega)).pow_left 2)
                  exact ⟨hcop.dvd_of_dvd_mul_left hd, hj_pos.ne'⟩
              · rintro (⟨hd, _⟩ | ⟨d', ⟨hd', _⟩, rfl⟩)
                · refine ⟨⟨dvd_trans hd ⟨4, by ring⟩, by omega⟩, fun h4d => ?_⟩
                  have : 2 ∣ j := dvd_trans ⟨2, rfl⟩ (dvd_trans h4d hd)
                  obtain ⟨c, rfl⟩ := hj_odd; omega
                · refine ⟨⟨mul_dvd_mul ⟨2, rfl⟩ hd', by omega⟩, fun h4d => ?_⟩
                  have h2d' : 2 ∣ d' := by obtain ⟨q, hq⟩ := h4d; exact ⟨q, by omega⟩
                  have : 2 ∣ j := dvd_trans h2d' hd'
                  obtain ⟨c, rfl⟩ := hj_odd; omega
            have hdisj : Disjoint j.divisors (j.divisors.image (2 * ·)) := by
              rw [Finset.disjoint_left]; intro d hd1 hd2
              obtain ⟨d', _, rfl⟩ := Finset.mem_image.mp hd2
              have hdj := (Nat.mem_divisors.mp hd1).1
              have : 2 ∣ j := dvd_trans ⟨d', rfl⟩ hdj
              obtain ⟨c, rfl⟩ := hj_odd; omega
            rw [hsplit, Finset.sum_union hdisj,
              Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ two_ne_zero h),
              ← Finset.mul_sum]
            ring
          rw [h4j_sum]; omega
      · -- `k` odd (`n = 2 * k`): `(LSet (2 * k)).card = (HSet k).card = 24 * σ(k)`!
        rw [odd_norm_LSet_two_mul hk_odd, HSet_odd_card k hk_odd]
        have h2k_sum : (∑ d ∈ (2 * k).divisors.filter (fun d => ¬ 4 ∣ d), d) =
            3 * ∑ d ∈ k.divisors, d := by
          have h4none : (2 * k).divisors.filter (fun d => ¬ 4 ∣ d) = (2 * k).divisors := by
            rw [Finset.filter_eq_self]
            intro d hd h4d
            have hd2k := (Nat.mem_divisors.mp hd).1
            have h4 : 4 ∣ 2 * k := dvd_trans h4d hd2k
            have : 2 ∣ k := by obtain ⟨q, hq⟩ := h4; exact ⟨q, by omega⟩
            obtain ⟨c, rfl⟩ := hk_odd; omega
          rw [h4none]
          have hcop : Nat.Coprime 2 k :=
            Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨c, rfl⟩ := hk_odd; omega)
          have h1 := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
          simp only [ArithmeticFunction.sigma_apply, pow_one] at h1
          have h2div : (∑ d ∈ (2 : ℕ).divisors, d) = 3 := by decide
          rw [h1, h2div]
        rw [h2k_sum]; ring
    · -- `n` odd: `3 * (LSet n).card = (HSet n).card = 24 * σ(n)`!
      have h3 := odd_norm_LSet_mul_three hodd
      have hH := HSet_odd_card n hodd
      have hodd_filt : n.divisors.filter (fun d => ¬ 4 ∣ d) = n.divisors := by
        rw [Finset.filter_eq_self]
        intro d hd h4d
        have hdn := (Nat.mem_divisors.mp hd).1
        have : 2 ∣ n := dvd_trans ⟨2, rfl⟩ (dvd_trans h4d hdn)
        obtain ⟨c, rfl⟩ := hodd; omega
      rw [hodd_filt]; omega

/-! ### Section 1D: Lipschitz Quaternion Hecke Operator `T(p^2)` on `sA3` and `sA3 (429 * (2*m + 1)^2) = 0` -/

def P3 (a b c : ℤ) : ℤ := (a ^ 2 - b ^ 2) * (b ^ 2 - c ^ 2) * (c ^ 2 - a ^ 2)

def PureTuples (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  let B := intSymIcc (Nat.sqrt n)
  (B ×ˢ B ×ˢ B).filter fun v => v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = (n : ℤ)

def A3Tuples (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (PureTuples n).filter fun v => v.1 % 4 = 2 ∧ v.2.1 % 2 = 1 ∧ v.2.2 % 4 = 0

def sA3 (n : ℕ) : ℤ := ∑ v ∈ A3Tuples n, P3 v.1 v.2.1 v.2.2

lemma int_sq_le_sqrt_bound {n : ℕ} {x : ℤ} (hx : x ^ 2 ≤ (n : ℤ)) :
    -(Nat.sqrt n : ℤ) ≤ x ∧ x ≤ (Nat.sqrt n : ℤ) := by
  have hnat : x.natAbs ^ 2 ≤ n := by
    have h1 : ((x.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 := by push_cast; exact sq_abs x
    exact_mod_cast (h1.symm ▸ hx)
  have hle : x.natAbs ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using hnat)
  have habs : |x| ≤ (Nat.sqrt n : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast hle
  exact abs_le.mp habs

private lemma ofPure3_eq_ofInt4 (a b c : ℤ) : ofPure3 a b c = ofInt4 0 a b c := by
  ext <;> simp [ofPure3, ofInt4]

private lemma isLipschitz_ofPure3 (a b c : ℤ) : IsLipschitz (ofPure3 a b c) :=
  ⟨0, a, b, c, ofPure3_eq_ofInt4 a b c⟩

private lemma star_ofInt4 (t x y z : ℤ) : star (ofInt4 t x y z) = ofInt4 t (-x) (-y) (-z) := by
  ext
  · rw [Quaternion.re_star]; simp [ofInt4]
  · rw [Quaternion.imI_star]; simp [ofInt4]
  · rw [Quaternion.imJ_star]; simp [ofInt4]
  · rw [Quaternion.imK_star]; simp [ofInt4]

private lemma star_ofPure3 (a b c : ℤ) : star (ofPure3 a b c) = -ofPure3 a b c := by
  rw [ofPure3_eq_ofInt4, star_ofInt4]
  ext
  · rw [Quaternion.re_neg]; simp [ofInt4]
  · rw [Quaternion.imI_neg]; simp [ofInt4]
  · rw [Quaternion.imJ_neg]; simp [ofInt4]
  · rw [Quaternion.imK_neg]; simp [ofInt4]

private lemma natCast_sq_eq_ofInt4 (p : ℕ) :
    ((p ^ 2 : ℕ) : ℍ[ℚ]) = ofInt4 ((p : ℤ) ^ 2) 0 0 0 := by
  have hp : (p : ℍ[ℚ]) = ofInt4 p 0 0 0 := by ext <;> simp [ofInt4]
  calc ((p ^ 2 : ℕ) : ℍ[ℚ]) = (p : ℍ[ℚ]) * (p : ℍ[ℚ]) := by push_cast; rw [sq]
    _ = ofInt4 p 0 0 0 * ofInt4 p 0 0 0 := by rw [hp]
    _ = ofInt4 ((p : ℤ) ^ 2) 0 0 0 := by rw [ofInt4_mul_eq, ofInt4_eq_iff]; refine ⟨by ring, by ring, by ring, by ring⟩

lemma mem_PureTuples {n : ℕ} {v : ℤ × ℤ × ℤ} :
    v ∈ PureTuples n ↔ v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = (n : ℤ) := by
  simp only [PureTuples, Finset.mem_filter, Finset.mem_product, mem_intSymIcc]
  constructor
  · exact fun h => h.2
  · intro hsq
    refine ⟨⟨int_sq_le_sqrt_bound (by nlinarith [sq_nonneg v.2.1, sq_nonneg v.2.2]),
             int_sq_le_sqrt_bound (by nlinarith [sq_nonneg v.1, sq_nonneg v.2.2]),
             int_sq_le_sqrt_bound (by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1])⟩, hsq⟩

lemma mem_A3Tuples {n : ℕ} {v : ℤ × ℤ × ℤ} :
    v ∈ A3Tuples n ↔
      v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = (n : ℤ) ∧
      v.1 % 4 = 2 ∧ v.2.1 % 2 = 1 ∧ v.2.2 % 4 = 0 := by
  simp only [A3Tuples, Finset.mem_filter, mem_PureTuples]

/-- Pure-quaternion conjugation `α * v * star α` in integer coordinates. -/
def conjPure (α : ℤ × ℤ × ℤ × ℤ) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let t := α.1; let x := α.2.1; let y := α.2.2.1; let z := α.2.2.2
  let a := v.1; let b := v.2.1; let c := v.2.2
  ((t ^ 2 + x ^ 2 - y ^ 2 - z ^ 2) * a + 2 * (x * y - t * z) * b + 2 * (x * z + t * y) * c,
   2 * (x * y + t * z) * a + (t ^ 2 - x ^ 2 + y ^ 2 - z ^ 2) * b + 2 * (y * z - t * x) * c,
   2 * (x * z - t * y) * a + 2 * (y * z + t * x) * b + (t ^ 2 - x ^ 2 - y ^ 2 + z ^ 2) * c)

lemma ofPure3_conjPure (α : ℤ × ℤ × ℤ × ℤ) (v : ℤ × ℤ × ℤ) :
    ofPure3 (conjPure α v).1 (conjPure α v).2.1 (conjPure α v).2.2 =
      ofInt4 α.1 α.2.1 α.2.2.1 α.2.2.2 * ofPure3 v.1 v.2.1 v.2.2 *
        star (ofInt4 α.1 α.2.1 α.2.2.1 α.2.2.2) := by
  rcases α with ⟨t, x, y, z⟩
  rcases v with ⟨a, b, c⟩
  ext
  · rw [Quaternion.re_mul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star]
    simp only [conjPure, ofPure3, ofInt4]; push_cast; ring
  · rw [Quaternion.imI_mul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star]
    simp only [conjPure, ofPure3, ofInt4]; push_cast; ring
  · rw [Quaternion.imJ_mul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star]
    simp only [conjPure, ofPure3, ofInt4]; push_cast; ring
  · rw [Quaternion.imK_mul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star]
    simp only [conjPure, ofPure3, ofInt4]; push_cast; ring

lemma conjPure_normSq (α : ℤ × ℤ × ℤ × ℤ) (v : ℤ × ℤ × ℤ) :
    (conjPure α v).1 ^ 2 + (conjPure α v).2.1 ^ 2 + (conjPure α v).2.2 ^ 2 =
      (α.1 ^ 2 + α.2.1 ^ 2 + α.2.2.1 ^ 2 + α.2.2.2 ^ 2) ^ 2 *
        (v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2) := by
  rcases α with ⟨t, x, y, z⟩; rcases v with ⟨a, b, c⟩
  simp only [conjPure]; ring

lemma conjPure_star_cancel (α : ℤ × ℤ × ℤ × ℤ) (v : ℤ × ℤ × ℤ) :
    let N := α.1 ^ 2 + α.2.1 ^ 2 + α.2.2.1 ^ 2 + α.2.2.2 ^ 2
    conjPure (α.1, -α.2.1, -α.2.2.1, -α.2.2.2) (conjPure α v) = (N ^ 2 * v.1, N ^ 2 * v.2.1, N ^ 2 * v.2.2) := by
  rcases α with ⟨t, x, y, z⟩; rcases v with ⟨a, b, c⟩
  simp only [conjPure, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

private lemma mod2_sq_eq (u : ℤ) : (u ^ 2) % 4 = u % 2 := by
  rcases (show u % 2 = 0 ∨ u % 2 = 1 by omega) with h | h
  · have hu : u = 2 * (u / 2) := by omega
    rw [h]; conv_lhs => rw [hu]
    ring_nf; omega
  · have hu : u = 2 * (u / 2) + 1 := by omega
    rw [h]; conv_lhs => rw [hu]
    ring_nf; omega

private lemma parity_mul_mod2 (u v : ℤ) : (u * v) % 2 = ((u % 2) * (v % 2)) % 2 := Int.mul_emod u v 2

lemma conjPure_mod4_spec {α : ℤ × ℤ × ℤ × ℤ} {v : ℤ × ℤ × ℤ} :
    ((α.1 ^ 2 + α.2.1 ^ 2 + α.2.2.1 ^ 2 + α.2.2.2 ^ 2) % 4 = 1 →
      v.1 % 4 = 2 → v.2.1 % 2 = 1 → v.2.2 % 4 = 0 →
      (conjPure α v).1 % 4 = 2 ∧ (conjPure α v).2.1 % 2 = 1 ∧ (conjPure α v).2.2 % 4 = 0) ∧
    ((α.1 ^ 2 + α.2.1 ^ 2 + α.2.2.1 ^ 2 + α.2.2.2 ^ 2) % 4 = 3 →
      v.1 % 4 = 2 → v.2.1 % 2 = 1 → v.2.2 % 4 = 0 →
      (conjPure α v).1 % 4 = 0 ∧ (conjPure α v).2.1 % 2 = 1 ∧ (conjPure α v).2.2 % 4 = 2) ∧
    ((α.1 ^ 2 + α.2.1 ^ 2 + α.2.2.1 ^ 2 + α.2.2.2 ^ 2) % 4 = 3 →
      v.1 % 4 = 0 → v.2.1 % 2 = 1 → v.2.2 % 4 = 2 →
      (conjPure α v).1 % 4 = 2 ∧ (conjPure α v).2.1 % 2 = 1 ∧ (conjPure α v).2.2 % 4 = 0) := by
  rcases α with ⟨t, x, y, z⟩; rcases v with ⟨a, b, c⟩
  have hmod : ∀ u : ℤ, (u ^ 2) % 4 = u % 2 := mod2_sq_eq
  -- Reduce everything modulo 4 via `u = r + 4 * q`!
  set rt := t % 4; set rx := x % 4; set ry := y % 4; set rz := z % 4
  set ra := a % 4; set rb := b % 4; set rc := c % 4
  have hcongr1 : (conjPure (t, x, y, z) (a, b, c)).1 % 4 = (conjPure (rt, rx, ry, rz) (ra, rb, rc)).1 % 4 := by
    have hdiff : (conjPure (t, x, y, z) (a, b, c)).1 - (conjPure (rt, rx, ry, rz) (ra, rb, rc)).1 =
        4 * (((t ^ 2 + x ^ 2 - y ^ 2 - z ^ 2) * (a / 4) + 2 * (x * y - t * z) * (b / 4) + 2 * (x * z + t * y) * (c / 4)) +
          ((t / 4 * (t + rt) + x / 4 * (x + rx) - y / 4 * (y + ry) - z / 4 * (z + rz)) * ra +
           2 * ((x / 4 * y + rx * (y / 4)) - (t / 4 * z + rt * (z / 4))) * rb +
           2 * ((x / 4 * z + rx * (z / 4)) + (t / 4 * y + rt * (y / 4))) * rc)) := by
      dsimp only [conjPure]
      linear_combination ((t ^ 2 + x ^ 2 - y ^ 2 - z ^ 2) * (Int.emod_add_mul_ediv a 4).symm +
        2 * (x * y - t * z) * (Int.emod_add_mul_ediv b 4).symm +
        2 * (x * z + t * y) * (Int.emod_add_mul_ediv c 4).symm +
        ra * ((t + rt) * (Int.emod_add_mul_ediv t 4).symm + (x + rx) * (Int.emod_add_mul_ediv x 4).symm -
          (y + ry) * (Int.emod_add_mul_ediv y 4).symm - (z + rz) * (Int.emod_add_mul_ediv z 4).symm) +
        2 * rb * (y * (Int.emod_add_mul_ediv x 4).symm + rx * (Int.emod_add_mul_ediv y 4).symm -
          z * (Int.emod_add_mul_ediv t 4).symm - rt * (Int.emod_add_mul_ediv z 4).symm) +
        2 * rc * (z * (Int.emod_add_mul_ediv x 4).symm + rx * (Int.emod_add_mul_ediv z 4).symm +
          y * (Int.emod_add_mul_ediv t 4).symm + rt * (Int.emod_add_mul_ediv y 4).symm))
    omega
  have hcongr2 : (conjPure (t, x, y, z) (a, b, c)).2.1 % 4 = (conjPure (rt, rx, ry, rz) (ra, rb, rc)).2.1 % 4 := by
    have hdiff : (conjPure (t, x, y, z) (a, b, c)).2.1 - (conjPure (rt, rx, ry, rz) (ra, rb, rc)).2.1 =
        4 * ((2 * (x * y + t * z) * (a / 4) + (t ^ 2 - x ^ 2 + y ^ 2 - z ^ 2) * (b / 4) + 2 * (y * z - t * x) * (c / 4)) +
          (2 * ((x / 4 * y + rx * (y / 4)) + (t / 4 * z + rt * (z / 4))) * ra +
           (t / 4 * (t + rt) - x / 4 * (x + rx) + y / 4 * (y + ry) - z / 4 * (z + rz)) * rb +
           2 * ((y / 4 * z + ry * (z / 4)) - (t / 4 * x + rt * (x / 4))) * rc)) := by
      dsimp only [conjPure]
      linear_combination (2 * (x * y + t * z) * (Int.emod_add_mul_ediv a 4).symm +
        (t ^ 2 - x ^ 2 + y ^ 2 - z ^ 2) * (Int.emod_add_mul_ediv b 4).symm +
        2 * (y * z - t * x) * (Int.emod_add_mul_ediv c 4).symm +
        2 * ra * (y * (Int.emod_add_mul_ediv x 4).symm + rx * (Int.emod_add_mul_ediv y 4).symm +
          z * (Int.emod_add_mul_ediv t 4).symm + rt * (Int.emod_add_mul_ediv z 4).symm) +
        rb * ((t + rt) * (Int.emod_add_mul_ediv t 4).symm - (x + rx) * (Int.emod_add_mul_ediv x 4).symm +
          (y + ry) * (Int.emod_add_mul_ediv y 4).symm - (z + rz) * (Int.emod_add_mul_ediv z 4).symm) +
        2 * rc * (z * (Int.emod_add_mul_ediv y 4).symm + ry * (Int.emod_add_mul_ediv z 4).symm -
          x * (Int.emod_add_mul_ediv t 4).symm - rt * (Int.emod_add_mul_ediv x 4).symm))
    omega
  have hcongr3 : (conjPure (t, x, y, z) (a, b, c)).2.2 % 4 = (conjPure (rt, rx, ry, rz) (ra, rb, rc)).2.2 % 4 := by
    have hdiff : (conjPure (t, x, y, z) (a, b, c)).2.2 - (conjPure (rt, rx, ry, rz) (ra, rb, rc)).2.2 =
        4 * ((2 * (x * z - t * y) * (a / 4) + 2 * (y * z + t * x) * (b / 4) + (t ^ 2 - x ^ 2 - y ^ 2 + z ^ 2) * (c / 4)) +
          (2 * ((x / 4 * z + rx * (z / 4)) - (t / 4 * y + rt * (y / 4))) * ra +
           2 * ((y / 4 * z + ry * (z / 4)) + (t / 4 * x + rt * (x / 4))) * rb +
           (t / 4 * (t + rt) - x / 4 * (x + rx) - y / 4 * (y + ry) + z / 4 * (z + rz)) * rc)) := by
      dsimp only [conjPure]
      linear_combination (2 * (x * z - t * y) * (Int.emod_add_mul_ediv a 4).symm +
        2 * (y * z + t * x) * (Int.emod_add_mul_ediv b 4).symm +
        (t ^ 2 - x ^ 2 - y ^ 2 + z ^ 2) * (Int.emod_add_mul_ediv c 4).symm +
        2 * ra * (z * (Int.emod_add_mul_ediv x 4).symm + rx * (Int.emod_add_mul_ediv z 4).symm -
          y * (Int.emod_add_mul_ediv t 4).symm - rt * (Int.emod_add_mul_ediv y 4).symm) +
        2 * rb * (z * (Int.emod_add_mul_ediv y 4).symm + ry * (Int.emod_add_mul_ediv z 4).symm +
          x * (Int.emod_add_mul_ediv t 4).symm + rt * (Int.emod_add_mul_ediv x 4).symm) +
        rc * ((t + rt) * (Int.emod_add_mul_ediv t 4).symm - (x + rx) * (Int.emod_add_mul_ediv x 4).symm -
          (y + ry) * (Int.emod_add_mul_ediv y 4).symm + (z + rz) * (Int.emod_add_mul_ediv z 4).symm))
    omega
  have hnorm : (t ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) % 4 = (rt ^ 2 + rx ^ 2 + ry ^ 2 + rz ^ 2) % 4 := by
    have := hmod t; have := hmod x; have := hmod y; have := hmod z
    have := hmod rt; have := hmod rx; have := hmod ry; have := hmod rz
    omega
  let chk : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool := fun rt rx ry rz ra rb rc =>
    let w := conjPure (rt, rx, ry, rz) (ra, rb, rc)
    let n4 := (rt ^ 2 + rx ^ 2 + ry ^ 2 + rz ^ 2) % 4
    (!(n4 == 1 && ra == 2 && rc == 0) || (w.1 % 4 == 2 && w.2.1 % 2 == 1 && w.2.2 % 4 == 0)) &&
    (!(n4 == 3 && ra == 2 && rc == 0) || (w.1 % 4 == 0 && w.2.1 % 2 == 1 && w.2.2 % 4 == 2)) &&
    (!(n4 == 3 && ra == 0 && rc == 2) || (w.1 % 4 == 2 && w.2.1 % 2 == 1 && w.2.2 % 4 == 0))
  have hfin : ([0, 1, 2, 3] : List ℤ).all (fun rt =>
      ([0, 1, 2, 3] : List ℤ).all (fun rx =>
      ([0, 1, 2, 3] : List ℤ).all (fun ry =>
      ([0, 1, 2, 3] : List ℤ).all (fun rz =>
      ([0, 2] : List ℤ).all (fun ra =>
      ([1, 3] : List ℤ).all (fun rb =>
      ([0, 2] : List ℤ).all (fun rc => chk rt rx ry rz ra rb rc))))))) = true := by
    decide +kernel
  have hmem4 : ∀ u : ℤ, u % 4 ∈ ([0, 1, 2, 3] : List ℤ) := by
    intro u
    have h0 : 0 ≤ u % 4 ∧ u % 4 < 4 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hrb_odd : b % 2 = 1 → rb ∈ ([1, 3] : List ℤ) := by
    intro hb; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hchk_apply : ∀ (hra : ra ∈ ([0, 2] : List ℤ)) (hrb : rb ∈ ([1, 3] : List ℤ)) (hrc : rc ∈ ([0, 2] : List ℤ)),
      chk rt rx ry rz ra rb rc = true := by
    intro hra hrb hrc
    have h1 := List.all_eq_true.mp hfin rt (hmem4 t)
    have h2 := List.all_eq_true.mp h1 rx (hmem4 x)
    have h3 := List.all_eq_true.mp h2 ry (hmem4 y)
    have h4 := List.all_eq_true.mp h3 rz (hmem4 z)
    have h5 := List.all_eq_true.mp h4 ra hra
    have h6 := List.all_eq_true.mp h5 rb hrb
    exact List.all_eq_true.mp h6 rc hrc
  refine ⟨fun hN ha hb hc => ?_, fun hN ha hb hc => ?_, fun hN ha hb hc => ?_⟩
  · rw [hnorm] at hN
    have hm := hchk_apply (by simp [ra, ha]) (hrb_odd hb) (by simp [rc, hc])
    simp only [chk, hN, ha, hc, beq_self_eq_true, Bool.and_true, Bool.not_true, Bool.false_or,
      Bool.and_eq_true, beq_iff_eq] at hm
    rw [show ra = 2 from ha, show rc = 0 from hc] at hcongr1 hcongr2 hcongr3
    have h1 := hm.1.1.1.1; have h2 := hm.1.1.1.2; have h3 := hm.1.1.2
    rw [hcongr1, hcongr3]; exact ⟨h1, by omega, h3⟩
  · rw [hnorm] at hN
    have hm := hchk_apply (by simp [ra, ha]) (hrb_odd hb) (by simp [rc, hc])
    simp only [chk, hN, ha, hc, beq_self_eq_true, Bool.and_true, Bool.not_true, Bool.false_or,
      Bool.and_eq_true, beq_iff_eq] at hm
    rw [show ra = 2 from ha, show rc = 0 from hc] at hcongr1 hcongr2 hcongr3
    have h1 := hm.1.2.1.1; have h2 := hm.1.2.1.2; have h3 := hm.1.2.2
    rw [hcongr1, hcongr3]; exact ⟨h1, by omega, h3⟩
  · rw [hnorm] at hN
    have hm := hchk_apply (by simp [ra, ha]) (hrb_odd hb) (by simp [rc, hc])
    simp only [chk, hN, ha, hc, beq_self_eq_true, Bool.and_true, Bool.not_true, Bool.false_or,
      Bool.and_eq_true, beq_iff_eq] at hm
    rw [show ra = 0 from ha, show rc = 2 from hc] at hcongr1 hcongr2 hcongr3
    have h1 := hm.2.1.1; have h2 := hm.2.1.2; have h3 := hm.2.2
    rw [hcongr1, hcongr3]; exact ⟨h1, by omega, h3⟩

/-! #### `O_h`-symmetry of `∑ α ∈ LTuples p, P3 (conjPure α (a, b, c))` via `MvPolynomial (Fin 3) ℤ` -/

private noncomputable def P3Mv : MvPolynomial (Fin 3) ℤ :=
  (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2) *
  (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 2) *
  (MvPolynomial.X 2 ^ 2 - MvPolynomial.X 0 ^ 2)

private noncomputable def conjPureMv (α : ℤ × ℤ × ℤ × ℤ) :
    MvPolynomial (Fin 3) ℤ × MvPolynomial (Fin 3) ℤ × MvPolynomial (Fin 3) ℤ :=
  let t := α.1; let x := α.2.1; let y := α.2.2.1; let z := α.2.2.2
  let X0 : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
  let X2 : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
  (MvPolynomial.C (t ^ 2 + x ^ 2 - y ^ 2 - z ^ 2) * X0 +
     MvPolynomial.C (2 * (x * y - t * z)) * X1 +
     MvPolynomial.C (2 * (x * z + t * y)) * X2,
   MvPolynomial.C (2 * (x * y + t * z)) * X0 +
     MvPolynomial.C (t ^ 2 - x ^ 2 + y ^ 2 - z ^ 2) * X1 +
     MvPolynomial.C (2 * (y * z - t * x)) * X2,
   MvPolynomial.C (2 * (x * z - t * y)) * X0 +
     MvPolynomial.C (2 * (y * z + t * x)) * X1 +
     MvPolynomial.C (t ^ 2 - x ^ 2 - y ^ 2 + z ^ 2) * X2)

private noncomputable def P3ConjMv (α : ℤ × ℤ × ℤ × ℤ) : MvPolynomial (Fin 3) ℤ :=
  let v := conjPureMv α
  (v.1 ^ 2 - v.2.1 ^ 2) * (v.2.1 ^ 2 - v.2.2 ^ 2) * (v.2.2 ^ 2 - v.1 ^ 2)

private lemma isHomogeneous_P3ConjMv (α : ℤ × ℤ × ℤ × ℤ) : (P3ConjMv α).IsHomogeneous 6 := by
  have hterm : ∀ (c : ℤ) (i : Fin 3), (MvPolynomial.C c * MvPolynomial.X i).IsHomogeneous 1 := fun c i => by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 3) c).mul (MvPolynomial.isHomogeneous_X ℤ i)
  have hlin : ∀ c0 c1 c2 : ℤ,
      (MvPolynomial.C c0 * MvPolynomial.X (0 : Fin 3) +
       MvPolynomial.C c1 * MvPolynomial.X 1 +
       MvPolynomial.C c2 * MvPolynomial.X 2).IsHomogeneous 1 := fun c0 c1 c2 =>
    ((hterm c0 0).add (hterm c1 1)).add (hterm c2 2)
  have h1 : (conjPureMv α).1.IsHomogeneous 1 := hlin _ _ _
  have h2 : (conjPureMv α).2.1.IsHomogeneous 1 := hlin _ _ _
  have h3 : (conjPureMv α).2.2.IsHomogeneous 1 := hlin _ _ _
  have h12 : ((conjPureMv α).1 ^ 2 - (conjPureMv α).2.1 ^ 2).IsHomogeneous 2 :=
    (h1.pow 2).sub (h2.pow 2)
  have h23 : ((conjPureMv α).2.1 ^ 2 - (conjPureMv α).2.2 ^ 2).IsHomogeneous 2 :=
    (h2.pow 2).sub (h3.pow 2)
  have h31 : ((conjPureMv α).2.2 ^ 2 - (conjPureMv α).1 ^ 2).IsHomogeneous 2 :=
    (h3.pow 2).sub (h1.pow 2)
  simpa [P3ConjMv] using (h12.mul h23).mul h31

private lemma coeff_aeval_scale (s : Fin 3 → ℤ) (Q : MvPolynomial (Fin 3) ℤ) (d : Fin 3 →₀ ℕ) :
    MvPolynomial.coeff d
      (MvPolynomial.aeval (fun i => MvPolynomial.C (s i) * MvPolynomial.X i) Q) =
      s 0 ^ d 0 * s 1 ^ d 1 * s 2 ^ d 2 * MvPolynomial.coeff d Q := by
  induction Q using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hprod : (∏ i : Fin 3, (MvPolynomial.C (s i) * MvPolynomial.X i) ^ e i) =
        MvPolynomial.C (s 0 ^ e 0 * s 1 ^ e 1 * s 2 ^ e 2) * MvPolynomial.monomial e (1 : ℤ) := by
      simp only [mul_pow, Fin.prod_univ_three]
      have hC : (MvPolynomial.C (s 0) : MvPolynomial (Fin 3) ℤ) ^ e 0 *
          MvPolynomial.C (s 1) ^ e 1 * MvPolynomial.C (s 2) ^ e 2 =
          MvPolynomial.C (s 0 ^ e 0 * s 1 ^ e 1 * s 2 ^ e 2) := by
        simp [map_mul, map_pow]
      have hX : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℤ) ^ e 0 *
          MvPolynomial.X 1 ^ e 1 * MvPolynomial.X 2 ^ e 2 = MvPolynomial.monomial e 1 := by
        rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_three]
      calc (MvPolynomial.C (s 0) ^ e 0 * MvPolynomial.X 0 ^ e 0) *
            (MvPolynomial.C (s 1) ^ e 1 * MvPolynomial.X 1 ^ e 1) *
            (MvPolynomial.C (s 2) ^ e 2 * MvPolynomial.X 2 ^ e 2)
          = (MvPolynomial.C (s 0) ^ e 0 * MvPolynomial.C (s 1) ^ e 1 * MvPolynomial.C (s 2) ^ e 2) *
            (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1 * MvPolynomial.X 2 ^ e 2) := by ring
        _ = MvPolynomial.C (s 0 ^ e 0 * s 1 ^ e 1 * s 2 ^ e 2) * MvPolynomial.monomial e 1 := by rw [hC, hX]
    rw [hprod, show (algebraMap ℤ (MvPolynomial (Fin 3) ℤ)) c = MvPolynomial.C c from rfl,
      ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h; ring
    · ring
  | add p q ihp ihq =>
    simp only [map_add, MvPolynomial.coeff_add, ihp, ihq]; ring

private lemma coeff_rename_perm (e : Equiv.Perm (Fin 3)) (Q : MvPolynomial (Fin 3) ℤ) (d : Fin 3 →₀ ℕ) :
    MvPolynomial.coeff (Finsupp.equivMapDomain e d) (MvPolynomial.rename e Q) = MvPolynomial.coeff d Q := by
  induction Q using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    have hiff : Finsupp.mapDomain e m = Finsupp.equivMapDomain e d ↔ m = d := by
      constructor
      · intro h; ext i
        have hi := congrArg (fun f : Fin 3 →₀ ℕ => f (e i)) h
        rw [Finsupp.mapDomain_apply e.injective, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply] at hi
        exact hi
      · rintro rfl; rw [Finsupp.equivMapDomain_eq_mapDomain]
    simp [hiff]
  | add p q ihp ihq =>
    simp only [map_add, MvPolynomial.coeff_add, ihp, ihq]

private lemma eq_C_mul_P3Mv (R : MvPolynomial (Fin 3) ℤ)
    (hR_hom : R.IsHomogeneous 6)
    (hs0 : MvPolynomial.aeval (fun i : Fin 3 => MvPolynomial.C ((![-1, 1, 1] : Fin 3 → ℤ) i) * MvPolynomial.X i) R = R)
    (hs1 : MvPolynomial.aeval (fun i : Fin 3 => MvPolynomial.C ((![1, -1, 1] : Fin 3 → ℤ) i) * MvPolynomial.X i) R = R)
    (hs2 : MvPolynomial.aeval (fun i : Fin 3 => MvPolynomial.C ((![1, 1, -1] : Fin 3 → ℤ) i) * MvPolynomial.X i) R = R)
    (hsw01 : MvPolynomial.rename (Equiv.swap (0 : Fin 3) 1) R = -R)
    (hsw12 : MvPolynomial.rename (Equiv.swap (1 : Fin 3) 2) R = -R) :
    ∃ CR : ℤ, R = MvPolynomial.C CR * P3Mv := by
  let vec3 : ℕ → ℕ → ℕ → (Fin 3 →₀ ℕ) := fun a b c =>
    Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b + Finsupp.single 2 c
  have hvec3_0 : ∀ a b c, vec3 a b c 0 = a := fun a b c => by simp [vec3]
  have hvec3_1 : ∀ a b c, vec3 a b c 1 = b := fun a b c => by simp [vec3]
  have hvec3_2 : ∀ a b c, vec3 a b c 2 = c := fun a b c => by simp [vec3]
  have hvec3_eq : ∀ d : Fin 3 →₀ ℕ, d = vec3 (d 0) (d 1) (d 2) := fun d => by
    ext i; fin_cases i <;> simp [vec3]
  let d420 : Fin 3 →₀ ℕ := vec3 4 2 0
  set CR : ℤ := -MvPolynomial.coeff d420 R
  refine ⟨CR, ?_⟩
  ext d
  rw [MvPolynomial.coeff_C_mul]
  have hP3_exp : P3Mv =
      -MvPolynomial.monomial (vec3 4 2 0) 1 +
       MvPolynomial.monomial (vec3 2 4 0) 1 -
       MvPolynomial.monomial (vec3 0 4 2) 1 +
       MvPolynomial.monomial (vec3 0 2 4) 1 -
       MvPolynomial.monomial (vec3 2 0 4) 1 +
       MvPolynomial.monomial (vec3 4 0 2) 1 := by
    have hm : ∀ a b c : ℕ,
        MvPolynomial.monomial (vec3 a b c) (1 : ℤ) =
          MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c := by
      intro a b c
      rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three,
        hvec3_0, hvec3_1, hvec3_2]
    rw [hm, hm, hm, hm, hm, hm]
    simp only [P3Mv]; ring
  have hc_swap01 : ∀ m : Fin 3 →₀ ℕ,
      MvPolynomial.coeff (Finsupp.equivMapDomain (Equiv.swap (0 : Fin 3) 1) m) R = -MvPolynomial.coeff m R := by
    intro m
    have h := coeff_rename_perm (Equiv.swap (0 : Fin 3) 1) R m
    rw [hsw01, MvPolynomial.coeff_neg] at h
    linarith
  have hc_swap12 : ∀ m : Fin 3 →₀ ℕ,
      MvPolynomial.coeff (Finsupp.equivMapDomain (Equiv.swap (1 : Fin 3) 2) m) R = -MvPolynomial.coeff m R := by
    intro m
    have h := coeff_rename_perm (Equiv.swap (1 : Fin 3) 2) R m
    rw [hsw12, MvPolynomial.coeff_neg] at h
    linarith
  have hswap01_vec : ∀ a b c : ℕ,
      Finsupp.equivMapDomain (Equiv.swap (0 : Fin 3) 1) (vec3 a b c) = vec3 b a c := by
    intro a b c
    have h2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    ext i; fin_cases i <;>
      simp [Finsupp.equivMapDomain_apply, Equiv.symm_swap, h2, hvec3_0, hvec3_1, hvec3_2]
  have hswap12_vec : ∀ a b c : ℕ,
      Finsupp.equivMapDomain (Equiv.swap (1 : Fin 3) 2) (vec3 a b c) = vec3 a c b := by
    intro a b c
    have h0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
    ext i; fin_cases i <;>
      simp [Finsupp.equivMapDomain_apply, Equiv.symm_swap, h0, hvec3_0, hvec3_1, hvec3_2]
  have hdeg_zero : d 0 + d 1 + d 2 ≠ 6 → MvPolynomial.coeff d R = 0 := by
    intro hne
    by_contra h0
    have hd6 : (Finsupp.weight (1 : Fin 3 → ℕ)) d = 6 := hR_hom h0
    have hsum : (Finsupp.weight (1 : Fin 3 → ℕ)) d = d 0 + d 1 + d 2 := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_three]
      simp
    omega
  have heven0 : d 0 % 2 = 1 → MvPolynomial.coeff d R = 0 := by
    intro hodd
    have h := congrArg (MvPolynomial.coeff d) hs0
    rw [coeff_aeval_scale] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, mul_one] at h
    have hm1 : (-1 : ℤ) ^ d 0 = -1 := by
      obtain ⟨k, hk⟩ : ∃ k, d 0 = 2 * k + 1 := ⟨d 0 / 2, by omega⟩
      rw [hk, pow_succ, pow_mul]; norm_num
    rw [hm1] at h; omega
  have heven1 : d 1 % 2 = 1 → MvPolynomial.coeff d R = 0 := by
    intro hodd
    have h := congrArg (MvPolynomial.coeff d) hs1
    rw [coeff_aeval_scale] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, one_mul, mul_one] at h
    have hm1 : (-1 : ℤ) ^ d 1 = -1 := by
      obtain ⟨k, hk⟩ : ∃ k, d 1 = 2 * k + 1 := ⟨d 1 / 2, by omega⟩
      rw [hk, pow_succ, pow_mul]; norm_num
    rw [hm1] at h; omega
  have heven2 : d 2 % 2 = 1 → MvPolynomial.coeff d R = 0 := by
    intro hodd
    have h := congrArg (MvPolynomial.coeff d) hs2
    rw [coeff_aeval_scale] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, one_mul] at h
    have hm1 : (-1 : ℤ) ^ d 2 = -1 := by
      obtain ⟨k, hk⟩ : ∃ k, d 2 = 2 * k + 1 := ⟨d 2 / 2, by omega⟩
      rw [hk, pow_succ, pow_mul]; norm_num
    rw [hm1] at h; omega
  have heq01 : d 0 = d 1 → MvPolynomial.coeff d R = 0 := by
    intro h01
    have hfix : Finsupp.equivMapDomain (Equiv.swap (0 : Fin 3) 1) d = d := by
      rw [hvec3_eq d, hswap01_vec, h01]
    have h := hc_swap01 d; rw [hfix] at h; omega
  have heq12 : d 1 = d 2 → MvPolynomial.coeff d R = 0 := by
    intro h12
    have hfix : Finsupp.equivMapDomain (Equiv.swap (1 : Fin 3) 2) d = d := by
      rw [hvec3_eq d, hswap12_vec, h12]
    have h := hc_swap12 d; rw [hfix] at h; omega
  have heq02 : d 0 = d 2 → MvPolynomial.coeff d R = 0 := by
    intro h02
    have hm : Finsupp.equivMapDomain (Equiv.swap (0 : Fin 3) 1) d = vec3 (d 1) (d 0) (d 2) := by
      conv_lhs => rw [hvec3_eq d]
      rw [hswap01_vec]
    have h1 := hc_swap12 (vec3 (d 1) (d 0) (d 2))
    rw [hswap12_vec, h02] at h1
    have h2 := hc_swap01 d
    rw [hm, h02] at h2
    omega
  have hvec3_iff : ∀ a1 b1 c1 a2 b2 c2 : ℕ,
      vec3 a1 b1 c1 = vec3 a2 b2 c2 ↔ a1 = a2 ∧ b1 = b2 ∧ c1 = c2 := by
    intro a1 b1 c1 a2 b2 c2
    constructor
    · intro heq
      exact ⟨by simpa [hvec3_0] using congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq,
             by simpa [hvec3_1] using congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq,
             by simpa [hvec3_2] using congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq⟩
    · rintro ⟨rfl, rfl, rfl⟩; rfl
  have hcoeff_P3_vec : ∀ a b c : ℕ,
      MvPolynomial.coeff (vec3 a b c) P3Mv =
        -(if 4 = a ∧ 2 = b ∧ 0 = c then (1 : ℤ) else 0) +
         (if 2 = a ∧ 4 = b ∧ 0 = c then 1 else 0) -
         (if 0 = a ∧ 4 = b ∧ 2 = c then 1 else 0) +
         (if 0 = a ∧ 2 = b ∧ 4 = c then 1 else 0) -
         (if 2 = a ∧ 0 = b ∧ 4 = c then 1 else 0) +
         (if 4 = a ∧ 0 = b ∧ 2 = c then 1 else 0) := by
    intro a b c; rw [hP3_exp]
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sub, MvPolynomial.coeff_neg,
      MvPolynomial.coeff_monomial, hvec3_iff]
  by_cases hgood : d 0 + d 1 + d 2 = 6 ∧ d 0 % 2 = 0 ∧ d 1 % 2 = 0 ∧ d 2 % 2 = 0 ∧
      d 0 ≠ d 1 ∧ d 1 ≠ d 2 ∧ d 0 ≠ d 2
  · obtain ⟨hsum, h0e, h1e, h2e, h01, h12, h02⟩ := hgood
    have ha0 : d 0 = 0 ∨ d 0 = 2 ∨ d 0 = 4 := by omega
    have ha1 : d 1 = 0 ∨ d 1 = 2 ∨ d 1 = 4 := by omega
    have ha2 : d 2 = 0 ∨ d 2 = 2 ∨ d 2 = 4 := by omega
    have hcases : (d 0 = 4 ∧ d 1 = 2 ∧ d 2 = 0) ∨ (d 0 = 2 ∧ d 1 = 4 ∧ d 2 = 0) ∨
        (d 0 = 0 ∧ d 1 = 4 ∧ d 2 = 2) ∨ (d 0 = 0 ∧ d 1 = 2 ∧ d 2 = 4) ∨
        (d 0 = 2 ∧ d 1 = 0 ∧ d 2 = 4) ∨ (d 0 = 4 ∧ d 1 = 0 ∧ d 2 = 2) := by
      rcases ha0 with h0 | h0 | h0 <;> rcases ha1 with h1 | h1 | h1 <;>
        rcases ha2 with h2 | h2 | h2 <;>
        (simp only [h0, h1, h2] at hsum h01 h12 h02 ⊢; first | decide | (exfalso; revert hsum h01 h12 h02; decide))
    have hc420 : MvPolynomial.coeff (vec3 4 2 0) R = -CR := by dsimp only [CR, d420]; ring
    have hc240 : MvPolynomial.coeff (vec3 2 4 0) R = CR := by
      rw [← hswap01_vec 4 2 0, hc_swap01, hc420, neg_neg]
    have hc402 : MvPolynomial.coeff (vec3 4 0 2) R = CR := by
      rw [← hswap12_vec 4 2 0, hc_swap12, hc420, neg_neg]
    have hc204 : MvPolynomial.coeff (vec3 2 0 4) R = -CR := by
      rw [← hswap12_vec 2 4 0, hc_swap12, hc240]
    have hc042 : MvPolynomial.coeff (vec3 0 4 2) R = -CR := by
      rw [← hswap01_vec 4 0 2, hc_swap01, hc402]
    have hc024 : MvPolynomial.coeff (vec3 0 2 4) R = CR := by
      rw [← hswap12_vec 0 4 2, hc_swap12, hc042, neg_neg]
    have hp420 : MvPolynomial.coeff (vec3 4 2 0) P3Mv = -1 := by rw [hcoeff_P3_vec]; decide
    have hp240 : MvPolynomial.coeff (vec3 2 4 0) P3Mv = 1 := by rw [hcoeff_P3_vec]; decide
    have hp042 : MvPolynomial.coeff (vec3 0 4 2) P3Mv = -1 := by rw [hcoeff_P3_vec]; decide
    have hp024 : MvPolynomial.coeff (vec3 0 2 4) P3Mv = 1 := by rw [hcoeff_P3_vec]; decide
    have hp204 : MvPolynomial.coeff (vec3 2 0 4) P3Mv = -1 := by rw [hcoeff_P3_vec]; decide
    have hp402 : MvPolynomial.coeff (vec3 4 0 2) P3Mv = 1 := by rw [hcoeff_P3_vec]; decide
    rcases hcases with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · rw [hvec3_eq d, ha, hb, hc, hc420, hp420]; ring
    · rw [hvec3_eq d, ha, hb, hc, hc240, hp240]; ring
    · rw [hvec3_eq d, ha, hb, hc, hc042, hp042]; ring
    · rw [hvec3_eq d, ha, hb, hc, hc024, hp024]; ring
    · rw [hvec3_eq d, ha, hb, hc, hc204, hp204]; ring
    · rw [hvec3_eq d, ha, hb, hc, hc402, hp402]; ring
  · have hbad : d 0 + d 1 + d 2 ≠ 6 ∨ d 0 % 2 = 1 ∨ d 1 % 2 = 1 ∨ d 2 % 2 = 1 ∨
        d 0 = d 1 ∨ d 1 = d 2 ∨ d 0 = d 2 := by omega
    have hP3_0 : MvPolynomial.coeff d P3Mv = 0 := by
      rw [hvec3_eq d, hcoeff_P3_vec]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      ring
    rw [hP3_0, mul_zero]
    rcases hbad with h | h | h | h | h | h | h
    · exact hdeg_zero h
    · exact heven0 h
    · exact heven1 h
    · exact heven2 h
    · exact heq01 h
    · exact heq12 h
    · exact heq02 h

lemma LTuples_sum_P3_eq_mul (p : ℕ) :
    ∃ C : ℤ, ∀ a b c : ℤ,
      (∑ α ∈ LTuples p, P3 (conjPure α (a, b, c)).1 (conjPure α (a, b, c)).2.1 (conjPure α (a, b, c)).2.2) =
        C * P3 a b c := by
  let Q : MvPolynomial (Fin 3) ℤ := ∑ α ∈ LTuples p, P3ConjMv α
  have hQ_hom : Q.IsHomogeneous 6 := by
    refine Finset.sum_induction (p := fun f : MvPolynomial (Fin 3) ℤ => f.IsHomogeneous 6) _ ?_ ?_ ?_
    · exact fun _ _ ha hb => ha.add hb
    · exact MvPolynomial.isHomogeneous_zero _ _ 6
    · exact fun α _ => isHomogeneous_P3ConjMv α
  -- Sign symmetries of `Q`: compute coordinate-wise (1ms) instead of expanding degree-6!
  have hsign0 : MvPolynomial.aeval (fun i => MvPolynomial.C ((![(-1 : ℤ), 1, 1] : Fin 3 → ℤ) i) * MvPolynomial.X i) Q = Q := by
    simp only [Q, map_sum]
    refine Finset.sum_bij (fun α _ => (α.1, α.2.1, -α.2.2.1, -α.2.2.2)) ?_ ?_ ?_ ?_
    · rintro ⟨t, x, y, z⟩ hα
      simp only [LTuples, Finset.mem_filter, Finset.mem_product, mem_intSymIcc] at hα ⊢
      exact ⟨⟨hα.1.1, hα.1.2.1, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by linear_combination hα.2⟩
    · rintro ⟨t1, x1, y1, z1⟩ _ ⟨t2, x2, y2, z2⟩ _ h
      simp only [Prod.mk.injEq, neg_inj] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
    · rintro ⟨t, x, y, z⟩ hα
      refine ⟨(t, x, -y, -z), ?_, by simp⟩
      simp only [LTuples, Finset.mem_filter, Finset.mem_product, mem_intSymIcc] at hα ⊢
      exact ⟨⟨hα.1.1, hα.1.2.1, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by linear_combination hα.2⟩
    · rintro ⟨t, x, y, z⟩ _
      let f := MvPolynomial.aeval (R := ℤ) (fun i => MvPolynomial.C ((![(-1 : ℤ), 1, 1] : Fin 3 → ℤ) i) * MvPolynomial.X i)
      have hc1 : f (conjPureMv (t, x, y, z)).1 = -(conjPureMv (t, x, -y, -z)).1 := by
        simp only [f, conjPureMv, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          map_neg, map_one, neg_mul, one_mul, map_sub, map_pow]
        ring
      have hc2 : f (conjPureMv (t, x, y, z)).2.1 = (conjPureMv (t, x, -y, -z)).2.1 := by
        simp only [f, conjPureMv, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          map_neg, map_one, neg_mul, one_mul, map_sub, map_pow]
        ring
      have hc3 : f (conjPureMv (t, x, y, z)).2.2 = (conjPureMv (t, x, -y, -z)).2.2 := by
        simp only [f, conjPureMv, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          map_neg, map_one, neg_mul, one_mul, map_sub, map_pow]
        ring
      change f (P3ConjMv (t, x, y, z)) = P3ConjMv (t, x, -y, -z)
      simp only [P3ConjMv, map_mul, map_sub, map_pow, hc1, hc2, hc3]; ring
  have hsign1 : MvPolynomial.aeval (fun i => MvPolynomial.C ((![(1 : ℤ), -1, 1] : Fin 3 → ℤ) i) * MvPolynomial.X i) Q = Q := by
    simp only [Q, map_sum]
    refine Finset.sum_bij (fun α _ => (α.1, -α.2.1, α.2.2.1, -α.2.2.2)) ?_ ?_ ?_ ?_
    · rintro ⟨t, x, y, z⟩ hα
      simp only [LTuples, Finset.mem_filter, Finset.mem_product, mem_intSymIcc] at hα ⊢
      exact ⟨⟨hα.1.1, ⟨by omega, by omega⟩, hα.1.2.2.1, ⟨by omega, by omega⟩⟩, by linear_combination hα.2⟩
    · rintro ⟨t1, x1, y1, z1⟩ _ ⟨t2, x2, y2, z2⟩ _ h
      simp only [Prod.mk.injEq, neg_inj] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
    · rintro ⟨t, x, y, z⟩ hα
      refine ⟨(t, -x, y, -z), ?_, by simp⟩
      simp only [LTuples, Finset.mem_filter, Finset.mem_product, mem_intSymIcc] at hα ⊢
      exact ⟨⟨hα.1.1, ⟨by omega, by omega⟩, hα.1.2.2.1, ⟨by omega, by omega⟩⟩, by linear_combination hα.2⟩
    · rintro ⟨t, x, y, z⟩ _
      let f := MvPolynomial.aeval (R := ℤ) (fun i => MvPolynomial.C ((![(1 : ℤ), -1, 1] : Fin 3 → ℤ) i) * MvPolynomial.X i)
      have hc1 : f (conjPureMv (t, x, y, z)).1 = (conjPureMv (t, -x, y, -z)).1 := by
        simp only [f, conjPureMv, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          map_neg, map_one, neg_mul, one_mul, map_sub, map_pow]
        ring
      have hc2 : f (conjPureMv (t, x, y, z)).2.1 = -(conjPureMv (t, -x, y, -z)).2.1 := by
        simp only [f, conjPureMv, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          map_neg, map_one, neg_mul, one_mul, map_sub, map_pow]
        ring
      have hc3 : f (conjPureMv (t, x, y, z)).2.2 = (conjPureMv (t, -x, y, -z)).2.2 := by
        simp only [f, conjPureMv, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          map_neg, map_one, neg_mul, one_mul, map_sub, map_pow]
        ring
      change f (P3ConjMv (t, x, y, z)) = P3ConjMv (t, -x, y, -z)
      simp only [P3ConjMv, map_mul, map_sub, map_pow, hc1, hc2, hc3]; ring
  have hsign2 : MvPolynomial.aeval (fun i => MvPolynomial.C ((![(1 : ℤ), 1, -1] : Fin 3 → ℤ) i) * MvPolynomial.X i) Q = Q := by
    simp only [Q, map_sum]
    refine Finset.sum_bij (fun α _ => (α.1, -α.2.1, -α.2.2.1, α.2.2.2)) ?_ ?_ ?_ ?_
    · rintro ⟨t, x, y, z⟩ hα
      simp only [LTuples, Finset.mem_filter, Finset.mem_product, mem_intSymIcc] at hα ⊢
      exact ⟨⟨hα.1.1, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hα.1.2.2.2⟩, by linear_combination hα.2⟩
    · rintro ⟨t1, x1, y1, z1⟩ _ ⟨t2, x2, y2, z2⟩ _ h
      simp only [Prod.mk.injEq, neg_inj] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
    · rintro ⟨t, x, y, z⟩ hα
      refine ⟨(t, -x, -y, z), ?_, by simp⟩
      simp only [LTuples, Finset.mem_filter, Finset.mem_product, mem_intSymIcc] at hα ⊢
      exact ⟨⟨hα.1.1, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hα.1.2.2.2⟩, by linear_combination hα.2⟩
    · rintro ⟨t, x, y, z⟩ _
      let f := MvPolynomial.aeval (R := ℤ) (fun i => MvPolynomial.C ((![(1 : ℤ), 1, -1] : Fin 3 → ℤ) i) * MvPolynomial.X i)
      have hc1 : f (conjPureMv (t, x, y, z)).1 = (conjPureMv (t, -x, -y, z)).1 := by
        simp only [f, conjPureMv, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          map_neg, map_one, neg_mul, one_mul, map_sub, map_pow]
        ring
      have hc2 : f (conjPureMv (t, x, y, z)).2.1 = (conjPureMv (t, -x, -y, z)).2.1 := by
        simp only [f, conjPureMv, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          map_neg, map_one, neg_mul, one_mul, map_sub, map_pow]
        ring
      have hc3 : f (conjPureMv (t, x, y, z)).2.2 = -(conjPureMv (t, -x, -y, z)).2.2 := by
        simp only [f, conjPureMv, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          map_neg, map_one, neg_mul, one_mul, map_sub, map_pow]
        ring
      change f (P3ConjMv (t, x, y, z)) = P3ConjMv (t, -x, -y, z)
      simp only [P3ConjMv, map_mul, map_sub, map_pow, hc1, hc2, hc3]; ring
  -- Swap symmetries of `Q`:
  have hswap01 : MvPolynomial.rename (Equiv.swap (0 : Fin 3) 1) Q = -Q := by
    simp only [Q, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun α _ => (-α.1, α.2.2.1, α.2.1, α.2.2.2)) ?_ ?_ ?_ ?_
    · rintro ⟨t, x, y, z⟩ hα
      simp only [LTuples, Finset.mem_filter, Finset.mem_product, mem_intSymIcc] at hα ⊢
      exact ⟨⟨⟨by omega, by omega⟩, hα.1.2.2.1, hα.1.2.1, hα.1.2.2.2⟩, by linear_combination hα.2⟩
    · rintro ⟨t1, x1, y1, z1⟩ _ ⟨t2, x2, y2, z2⟩ _ h
      simp only [Prod.mk.injEq, neg_inj] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
    · rintro ⟨t, x, y, z⟩ hα
      refine ⟨(-t, y, x, z), ?_, by simp⟩
      simp only [LTuples, Finset.mem_filter, Finset.mem_product, mem_intSymIcc] at hα ⊢
      exact ⟨⟨⟨by omega, by omega⟩, hα.1.2.2.1, hα.1.2.1, hα.1.2.2.2⟩, by linear_combination hα.2⟩
    · rintro ⟨t, x, y, z⟩ _
      let f := MvPolynomial.rename (R := ℤ) (Equiv.swap (0 : Fin 3) 1)
      have hc1 : f (conjPureMv (t, x, y, z)).1 = (conjPureMv (-t, y, x, z)).2.1 := by
        simp only [f, conjPureMv, map_add, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X,
          Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide) (show (2 : Fin 3) ≠ 1 by decide),
          map_neg, map_sub, map_pow]
        ring
      have hc2 : f (conjPureMv (t, x, y, z)).2.1 = (conjPureMv (-t, y, x, z)).1 := by
        simp only [f, conjPureMv, map_add, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X,
          Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide) (show (2 : Fin 3) ≠ 1 by decide),
          map_neg, map_sub, map_pow]
        ring
      have hc3 : f (conjPureMv (t, x, y, z)).2.2 = (conjPureMv (-t, y, x, z)).2.2 := by
        simp only [f, conjPureMv, map_add, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X,
          Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide) (show (2 : Fin 3) ≠ 1 by decide),
          map_neg, map_sub, map_pow]
        ring
      change f (P3ConjMv (t, x, y, z)) = -P3ConjMv (-t, y, x, z)
      simp only [P3ConjMv, map_mul, map_sub, map_pow, hc1, hc2, hc3]; ring
  have hswap12 : MvPolynomial.rename (Equiv.swap (1 : Fin 3) 2) Q = -Q := by
    simp only [Q, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun α _ => (-α.1, α.2.1, α.2.2.2, α.2.2.1)) ?_ ?_ ?_ ?_
    · rintro ⟨t, x, y, z⟩ hα
      simp only [LTuples, Finset.mem_filter, Finset.mem_product, mem_intSymIcc] at hα ⊢
      exact ⟨⟨⟨by omega, by omega⟩, hα.1.2.1, hα.1.2.2.2, hα.1.2.2.1⟩, by linear_combination hα.2⟩
    · rintro ⟨t1, x1, y1, z1⟩ _ ⟨t2, x2, y2, z2⟩ _ h
      simp only [Prod.mk.injEq, neg_inj] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
    · rintro ⟨t, x, y, z⟩ hα
      refine ⟨(-t, x, z, y), ?_, by simp⟩
      simp only [LTuples, Finset.mem_filter, Finset.mem_product, mem_intSymIcc] at hα ⊢
      exact ⟨⟨⟨by omega, by omega⟩, hα.1.2.1, hα.1.2.2.2, hα.1.2.2.1⟩, by linear_combination hα.2⟩
    · rintro ⟨t, x, y, z⟩ _
      let f := MvPolynomial.rename (R := ℤ) (Equiv.swap (1 : Fin 3) 2)
      have hc1 : f (conjPureMv (t, x, y, z)).1 = (conjPureMv (-t, x, z, y)).1 := by
        simp only [f, conjPureMv, map_add, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X,
          Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 3) ≠ 1 by decide) (show (0 : Fin 3) ≠ 2 by decide),
          map_neg, map_sub, map_pow]
        ring
      have hc2 : f (conjPureMv (t, x, y, z)).2.1 = (conjPureMv (-t, x, z, y)).2.2 := by
        simp only [f, conjPureMv, map_add, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X,
          Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 3) ≠ 1 by decide) (show (0 : Fin 3) ≠ 2 by decide),
          map_neg, map_sub, map_pow]
        ring
      have hc3 : f (conjPureMv (t, x, y, z)).2.2 = (conjPureMv (-t, x, z, y)).2.1 := by
        simp only [f, conjPureMv, map_add, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X,
          Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 3) ≠ 1 by decide) (show (0 : Fin 3) ≠ 2 by decide),
          map_neg, map_sub, map_pow]
        ring
      change f (P3ConjMv (t, x, y, z)) = -P3ConjMv (-t, x, z, y)
      simp only [P3ConjMv, map_mul, map_sub, map_pow, hc1, hc2, hc3]; ring
  -- Deduce `Q = C_p * P3Mv` via `eq_C_mul_P3Mv`!
  obtain ⟨Cp, hQ_eq⟩ := eq_C_mul_P3Mv Q hQ_hom hsign0 hsign1 hsign2 hswap01 hswap12
  refine ⟨Cp, fun a b c => ?_⟩
  have hev := congrArg (MvPolynomial.eval ![a, b, c]) hQ_eq
  simp only [Q, P3Mv, P3ConjMv, conjPureMv, P3, conjPure, map_sum, map_mul, map_sub, map_add, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hev
  exact hev

/-! #### Rank-1 `M₂(ZMod p)` lemmas and exact Lipschitz conjugation fiber counts -/

open scoped Classical in
lemma LSet_p_ker_card {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {r s : ZMod p} (hrs : r ^ 2 + s ^ 2 + 1 = 0) (ℓ : Option (ZMod p)) :
    ((LSet p).filter fun π => (phiMat r s π).mulVec (p1Vec p ℓ) = 0).card = 8 := by
  obtain ⟨π₀, hπ₀, hπ₀kill, hπ₀gen⟩ := exists_hurwitz_gen_of_p1 hp2 hrs ℓ
  have hπ₀H := (mem_HSet.mp hπ₀).1
  have hπ₀N := (mem_HSet.mp hπ₀).2
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.1.pos
  have hp_odd : Odd p := hp.1.odd_of_ne_two hp2
  have hbij : ((LSet p).filter fun π => (phiMat r s π).mulVec (p1Vec p ℓ) = 0).card =
      ((HSet 1).filter fun u => IsLipschitz (u * π₀)).card := by
    symm
    refine Finset.card_bij (fun u _ => u * π₀) ?_ ?_ ?_
    · intro u hu
      obtain ⟨hu1, hulip⟩ := Finset.mem_filter.mp hu
      have huH := (mem_HSet.mp hu1).1; have huN := (mem_HSet.mp hu1).2
      refine Finset.mem_filter.mpr ⟨mem_LSet.mpr ⟨hulip, ?_⟩, ?_⟩
      · rw [map_mul, huN, hπ₀N]; simp
      · exact (hπ₀gen (u * π₀) (isHurwitz_mul huH hπ₀H)).mpr ⟨u, huH, rfl⟩
    · intro u1 _ u2 _ heq
      have h := congrArg (· * star π₀) heq
      rw [mul_assoc, mul_assoc, Quaternion.self_mul_star, hπ₀N] at h
      have hsub : (u1 - u2) * (↑(p : ℚ) : ℍ[ℚ]) = 0 := by rw [sub_mul, sub_eq_zero]; exact h
      have hns := congrArg Quaternion.normSq hsub
      have hpns : Quaternion.normSq (↑(p : ℚ) : ℍ[ℚ]) = (p : ℚ) ^ 2 := by
        rw [Quaternion.normSq_def']; simp [sq]
      rw [map_mul, hpns, map_zero] at hns
      exact sub_eq_zero.mp ((normSq_eq_zero_iff _).mp
        ((mul_eq_zero.mp hns).resolve_right (pow_ne_zero 2 hp_pos.ne')))
    · intro π hπ
      obtain ⟨hπL, hπkill⟩ := Finset.mem_filter.mp hπ
      obtain ⟨hπlip, hπN⟩ := mem_LSet.mp hπL
      obtain ⟨u, huH, rfl⟩ := (hπ₀gen π hπlip.isHurwitz).mp hπkill
      rw [map_mul, hπ₀N] at hπN
      have huN : Quaternion.normSq u = 1 := by
        have : Quaternion.normSq u * (p : ℚ) = 1 * (p : ℚ) := by linarith
        exact mul_right_cancel₀ hp_pos.ne' this
      exact ⟨u, Finset.mem_filter.mpr ⟨mem_HSet.mpr ⟨huH, by simpa using huN⟩, hπlip⟩, rfl⟩
  rw [hbij, odd_norm_left_lipschitz_count hp_odd hπ₀]

private lemma exists_rank1_outer {p : ℕ} [Fact p.Prime] {M : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hdet : M.det = 0) :
    ∃ u v : Fin 2 → ZMod p, M = Matrix.of fun i j => u i * v j := by
  rw [Matrix.det_fin_two] at hdet
  by_cases h00 : M 0 0 ≠ 0
  · refine ⟨![1, M 1 0 / M 0 0], ![M 0 0, M 0 1], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp
    · rw [div_mul_cancel₀ _ h00]
    · have : M 1 0 * M 0 1 = M 0 0 * M 1 1 := by linear_combination -hdet
      rw [div_mul_eq_mul_div, this, mul_div_cancel_left₀ _ h00]
  · push Not at h00
    by_cases h01 : M 0 1 ≠ 0
    · refine ⟨![1, M 1 1 / M 0 1], ![M 0 0, M 0 1], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00]
      · have h10 : M 0 1 * M 1 0 = 0 := by rw [h00, zero_mul, zero_sub, neg_eq_zero] at hdet; exact hdet
        exact (mul_eq_zero.mp h10).resolve_left h01
      · rw [div_mul_cancel₀ _ h01]
    · push Not at h01
      refine ⟨![0, 1], ![M 1 0, M 1 1], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01]

private lemma rank1_mul_comm_zero {p : ℕ} [Fact p.Prime] {A G : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hAdet : A.det = 0) (hGdet : G.det = 0) (hAG : A * G ≠ 0) (htr : (A * G).trace = 0) :
    G * A = 0 := by
  obtain ⟨u, v, rfl⟩ := exists_rank1_outer hAdet
  obtain ⟨x, y, rfl⟩ := exists_rank1_outer hGdet
  have hmul : ∀ (a b c d : Fin 2 → ZMod p),
      (Matrix.of fun i j => a i * b j) * (Matrix.of fun i j => c i * d j) =
        (b 0 * c 0 + b 1 * c 1) • Matrix.of fun i j => a i * d j := by
    intro a b c d
    ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [hmul] at hAG htr
  rw [hmul]
  have hbc : v 0 * x 0 + v 1 * x 1 ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hAG; exact hAG rfl
  have htr' : (v 0 * x 0 + v 1 * x 1) * (y 0 * u 0 + y 1 * u 1) = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply] at htr
    linear_combination htr
  have hyu : y 0 * u 0 + y 1 * u 1 = 0 := (mul_eq_zero.mp htr').resolve_left hbc
  rw [hyu, zero_smul]

private lemma adj_mul_self_eq_zero_iff_eigen {p : ℕ} [Fact p.Prime]
    {A M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hA : A ≠ 0) (hAdet : A.det = 0)
    {ℓ : Option (ZMod p)} (hℓ : A.adjugate.mulVec (p1Vec p ℓ) = 0) :
    A.adjugate * M * A = 0 ↔ ∃ c : ZMod p, M.mulVec (p1Vec p ℓ) = c • p1Vec p ℓ := by
  obtain ⟨u, v, rfl⟩ := exists_rank1_outer hAdet
  have hu0 : u ≠ 0 := by
    intro h; apply hA; ext i j; simp [h]
  have hv0 : v ≠ 0 := by
    intro h; apply hA; ext i j; simp [h]
  have hadj_u : (Matrix.of fun i j => u i * v j).adjugate.mulVec u = 0 := by
    ext i; fin_cases i <;>
      simp [Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hadj_ne : (Matrix.of fun i j => u i * v j).adjugate ≠ 0 := by
    intro h0; apply hA
    ext i j; fin_cases i <;> fin_cases j
    · simpa [Matrix.adjugate_fin_two] using congrFun (congrFun h0 1) 1
    · have h := congrFun (congrFun h0 0) 1
      simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.zero_apply, neg_eq_zero] at h
      exact h
    · have h := congrFun (congrFun h0 1) 0
      simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.zero_apply, neg_eq_zero] at h
      exact h
    · simpa [Matrix.adjugate_fin_two] using congrFun (congrFun h0 0) 0
  have hadj_det : (Matrix.of fun i j => u i * v j).adjugate.det = 0 := by
    rw [Matrix.det_fin_two]; simp [Matrix.adjugate_fin_two]; ring
  obtain ⟨ℓu, ⟨ku, hku, hu_eq⟩, _⟩ := exists_unique_p1Vec hu0
  have hℓu_ker : (Matrix.of fun i j => u i * v j).adjugate.mulVec (p1Vec p ℓu) = 0 := by
    have h1 : (Matrix.of fun i j => u i * v j).adjugate.mulVec (ku • p1Vec p ℓu) = 0 := hu_eq ▸ hadj_u
    rw [Matrix.mulVec_smul] at h1
    ext i; have := congrFun h1 i; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left hku
  obtain ⟨ℓ', _, huniq⟩ := exists_unique_ker_p1 hadj_ne hadj_det
  have hℓeq : ℓ = ℓu := (huniq ℓ hℓ).trans (huniq ℓu hℓu_ker).symm
  subst hℓeq
  -- Compute `(adj * M * A) i j = v_⊥ i * v j * (u 1 * (M*u) 0 - u 0 * (M*u) 1)`!
  let s : ZMod p := u 1 * (M.mulVec u) 0 - u 0 * (M.mulVec u) 1
  have hprod : (Matrix.of fun i j => u i * v j).adjugate * M * (Matrix.of fun i j => u i * v j) =
      s • Matrix.of fun i j => (![v 1, -v 0] : Fin 2 → ZMod p) i * v j := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [s, Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        Matrix.adjugate_fin_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val'] <;> ring
  have hvmat : (Matrix.of fun i j => (![v 1, -v 0] : Fin 2 → ZMod p) i * v j) ≠ 0 := by
    intro h0; apply hv0
    ext i; fin_cases i
    · have := congrFun (congrFun h0 1) 0; simp at this; exact this
    · have := congrFun (congrFun h0 0) 1; simp at this; exact this
  rw [hprod, smul_eq_zero]
  have hs_iff : s = 0 ↔ ∃ c : ZMod p, M.mulVec u = c • u := by
    constructor
    · intro hs0
      by_cases h0 : u 0 ≠ 0
      · refine ⟨(M.mulVec u) 0 / u 0, ?_⟩
        ext i; fin_cases i
        · simp [div_mul_cancel₀ _ h0]
        · have hgoal : (M.mulVec u 0 / u 0) * u 1 = M.mulVec u 1 := by
            field_simp [h0]; linear_combination hs0
          simpa using hgoal.symm
      · push Not at h0
        have h1 : u 1 ≠ 0 := by
          intro h1; apply hu0; ext i; fin_cases i <;> simp [h0, h1]
        have hm0 : (M.mulVec u) 0 = 0 := by
          dsimp only [s] at hs0; rw [h0, zero_mul, sub_zero] at hs0
          exact (mul_eq_zero.mp hs0).resolve_left h1
        refine ⟨(M.mulVec u) 1 / u 1, ?_⟩
        ext i; fin_cases i
        · simp [h0, hm0]
        · simp [div_mul_cancel₀ _ h1]
    · rintro ⟨c, hc⟩
      dsimp only [s]; rw [hc]; simp [Pi.smul_apply, smul_eq_mul]; ring
  constructor
  · intro h
    have hs0 : s = 0 := h.resolve_right hvmat
    obtain ⟨c, hc⟩ := hs_iff.mp hs0
    refine ⟨c, ?_⟩
    rw [hu_eq, Matrix.mulVec_smul, smul_comm c ku] at hc
    ext i; have := congrFun hc i; simp only [Pi.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ hku this
  · rintro ⟨c, hc⟩
    left; apply hs_iff.mpr; refine ⟨c, ?_⟩
    rw [hu_eq, Matrix.mulVec_smul, hc, smul_comm]

open scoped Classical in
private lemma trace_zero_eigenline_card {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : M ≠ 0) (htr : M.trace = 0) :
    (Finset.univ.filter fun ℓ : Option (ZMod p) => ∃ c : ZMod p, M.mulVec (p1Vec p ℓ) = c • p1Vec p ℓ).card =
      (Finset.univ.filter fun c : ZMod p => c ^ 2 = -M.det).card := by
  have h2ne := two_ne_zero_zmod hp2
  -- Bijection `c ↦ unique kernel line of (M - c • 1)`!
  have hdet_sub : ∀ c : ZMod p, (M - c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))).det = c ^ 2 + M.det := by
    intro c
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at htr
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    norm_num
    linear_combination -c * htr
  have hne_sub : ∀ c : ZMod p, M - c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) ≠ 0 := by
    intro c h0
    have hMeq : M = c • 1 := sub_eq_zero.mp h0
    have htrc : M.trace = 2 * c := by
      rw [hMeq]; simp [Matrix.trace, Matrix.diag_apply]
    rw [htr] at htrc
    have hc0 : c = 0 := (mul_eq_zero.mp htrc.symm).resolve_left h2ne
    rw [hc0, zero_smul] at hMeq
    exact hM hMeq
  have hchar : ∀ (ℓ : Option (ZMod p)) (c : ZMod p),
      M.mulVec (p1Vec p ℓ) = c • p1Vec p ℓ → c ^ 2 = -M.det := by
    intro ℓ c h
    have hker : (M - c • 1).mulVec (p1Vec p ℓ) = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h, sub_self]
    by_contra hne
    have hdetne : (M - c • 1).det ≠ 0 := by
      rw [hdet_sub c]; intro h0; exact hne (eq_neg_of_add_eq_zero_left h0)
    have hinv := congrArg ((M - c • 1).adjugate.mulVec) hker
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
    apply p1Vec_ne_zero ℓ
    ext i; have := congrFun hinv i; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left hdetne
  symm
  refine Finset.card_bij
    (fun c hc =>
      (exists_unique_ker_p1 (hne_sub c) (by
        rw [hdet_sub c, (Finset.mem_filter.mp hc).2, neg_add_cancel])).choose) ?_ ?_ ?_
  · intro c hc
    have hspec := (exists_unique_ker_p1 (hne_sub c) (by
      rw [hdet_sub c, (Finset.mem_filter.mp hc).2, neg_add_cancel])).choose_spec.1
    dsimp only at hspec
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hspec
    exact hspec
  · intro c1 hc1 c2 hc2 heq
    set ℓ1 := (exists_unique_ker_p1 (hne_sub c1) (by
      rw [hdet_sub c1, (Finset.mem_filter.mp hc1).2, neg_add_cancel])).choose
    set ℓ2 := (exists_unique_ker_p1 (hne_sub c2) (by
      rw [hdet_sub c2, (Finset.mem_filter.mp hc2).2, neg_add_cancel])).choose
    have h1 := (exists_unique_ker_p1 (hne_sub c1) (by
      rw [hdet_sub c1, (Finset.mem_filter.mp hc1).2, neg_add_cancel])).choose_spec.1
    have h2 := (exists_unique_ker_p1 (hne_sub c2) (by
      rw [hdet_sub c2, (Finset.mem_filter.mp hc2).2, neg_add_cancel])).choose_spec.1
    change (M - c1 • 1).mulVec (p1Vec p ℓ1) = 0 at h1
    change (M - c2 • 1).mulVec (p1Vec p ℓ2) = 0 at h2
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1 h2
    have hℓeq : ℓ1 = ℓ2 := heq
    rw [hℓeq] at h1
    have hsub : (c1 - c2) • p1Vec p ℓ2 = 0 := by rw [sub_smul, ← h1, ← h2, sub_self]
    by_contra hne
    apply p1Vec_ne_zero ℓ2
    ext i; have := congrFun hsub i; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
  · intro ℓ hℓ
    obtain ⟨_, c, hc⟩ := Finset.mem_filter.mp hℓ
    have hc2 : c ^ 2 = -M.det := hchar ℓ c hc
    refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩, ?_⟩
    have huniq := (exists_unique_ker_p1 (hne_sub c) (by rw [hdet_sub c, hc2, neg_add_cancel])).choose_spec.2
    have hker : (M - c • 1).mulVec (p1Vec p ℓ) = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hc, sub_self]
    exact (huniq ℓ hker).symm

/-- Lipschitz divisibility by an odd integer `m`: equivalent to Hurwitz divisibility! -/
private lemma odd_lipschitz_div_of_hurwitz {m : ℕ} (hm : Odd m) {q γ : ℍ[ℚ]}
    (hq : IsLipschitz q) (hγ : IsHurwitz γ) (heq : q = (m : ℍ[ℚ]) * γ) :
    IsLipschitz γ := by
  obtain ⟨t, x, y, z, rfl⟩ := hq
  obtain ⟨a, b, c, d, _, _, _, rfl⟩ := hγ
  have hm_eq : (m : ℍ[ℚ]) = ofDoubled (2 * m) 0 0 0 := by ext <;> simp [ofDoubled]
  rw [ofInt4_eq_ofDoubled, hm_eq, ofDoubled_mul_eq] at heq
  have heq' : ofDoubled (2 * t) (2 * x) (2 * y) (2 * z) =
      ofDoubled ((m : ℤ) * a) ((m : ℤ) * b) ((m : ℤ) * c) ((m : ℤ) * d) := by
    rw [heq]; ext <;> simp only [ofDoubled] <;> push_cast <;> ring
  obtain ⟨h1, h2, h3, h4⟩ := ofDoubled_eq_iff.mp heq'
  have hm_odd : (m : ℤ) % 2 = 1 := by obtain ⟨k, rfl⟩ := hm; omega
  have heven : ∀ u w : ℤ, 2 * u = (m : ℤ) * w → w % 2 = 0 := by
    intro u w h
    have hmod := congrArg (· % 2) h
    rw [Int.mul_emod (m : ℤ) w 2, hm_odd, one_mul, Int.emod_emod] at hmod
    omega
  have ha := heven t a h1; have hb := heven x b h2; have hc := heven y c h3; have hd := heven z d h4
  refine ⟨a / 2, b / 2, c / 2, d / 2, ?_⟩
  rw [ofInt4_eq_ofDoubled, ofDoubled_eq_iff]; omega

/-- Number of square roots of `-n` modulo `p` (`0`, `1`, or `2`). -/
irreducible_def sqRootCount (p n : ℕ) [Fact p.Prime] : ℕ :=
  (Finset.univ.filter fun c : ZMod p => c ^ 2 = -(n : ZMod p)).card

open scoped Classical in
/-- Exact fiber count of `conjPure : LTuples p × PureTuples n → PureTuples (p^2 * n)`! -/
lemma pure_conj_fiber_card {p n : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hn : 0 < n)
    {w : ℤ × ℤ × ℤ} (hw : w ∈ PureTuples (p ^ 2 * n)) :
    ((LTuples p ×ˢ PureTuples n).filter fun q => conjPure q.1 q.2 = w).card =
      if ((p : ℤ) ^ 2 ∣ w.1 ∧ (p : ℤ) ^ 2 ∣ w.2.1 ∧ (p : ℤ) ^ 2 ∣ w.2.2) then 8 * (p + 1)
      else if ((p : ℤ) ∣ w.1 ∧ (p : ℤ) ∣ w.2.1 ∧ (p : ℤ) ∣ w.2.2) then
        8 * sqRootCount p n
      else 8 := by
  obtain ⟨r, s, hrs⟩ := exists_sq_add_sq_add_one_zmod p
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.1.pos
  have hp_odd : Odd p := hp.1.odd_of_ne_two hp2
  set W : ℍ[ℚ] := ofPure3 w.1 w.2.1 w.2.2
  have hWL : IsLipschitz W := ⟨0, w.1, w.2.1, w.2.2, by ext <;> simp [W, ofPure3, ofInt4]⟩
  have hWN : Quaternion.normSq W = ((p ^ 2 * n : ℕ) : ℚ) := by
    have hsq := mem_PureTuples.mp hw
    rw [Quaternion.normSq_def']; simp only [W, ofPure3]
    have : ((w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 : ℤ) : ℚ) = ((p ^ 2 * n : ℕ) : ℚ) := by exact_mod_cast hsq
    push_cast at this ⊢; linarith
  -- First, biject the fiber with `{α ∈ LSet p | ∃ V, IsHurwitz V ∧ star α * W * α = (p^2 : ℍ[ℚ]) * V}`!
  have hfib_bij : ((LTuples p ×ˢ PureTuples n).filter fun q => conjPure q.1 q.2 = w).card =
      ((LSet p).filter fun α => ∃ V : ℍ[ℚ], IsHurwitz V ∧ star α * W * α = ((p ^ 2 : ℕ) : ℍ[ℚ]) * V).card := by
    refine Finset.card_bij (fun q _ => ofInt4 q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2) ?_ ?_ ?_
    · rintro ⟨α, v⟩ hmem
      obtain ⟨hprod, hconj⟩ := Finset.mem_filter.mp hmem
      obtain ⟨hαL, hvP⟩ := Finset.mem_product.mp hprod
      have hαS : ofInt4 α.1 α.2.1 α.2.2.1 α.2.2.2 ∈ LSet p := Finset.mem_image.mpr ⟨α, hαL, rfl⟩
      have hαN := (mem_LSet.mp hαS).2
      refine Finset.mem_filter.mpr ⟨hαS, ofPure3 v.1 v.2.1 v.2.2,
        (isLipschitz_ofPure3 v.1 v.2.1 v.2.2).isHurwitz, ?_⟩
      have hW_eq : W = ofInt4 α.1 α.2.1 α.2.2.1 α.2.2.2 * ofPure3 v.1 v.2.1 v.2.2 *
          star (ofInt4 α.1 α.2.1 α.2.2.1 α.2.2.2) := by
        rw [← ofPure3_conjPure, hconj]
      rw [hW_eq]
      have hss1 : star (ofInt4 α.1 α.2.1 α.2.2.1 α.2.2.2) * ofInt4 α.1 α.2.1 α.2.2.1 α.2.2.2 = (p : ℍ[ℚ]) := by
        rw [Quaternion.star_mul_self, hαN]; ext <;> simp
      calc star (ofInt4 α.1 α.2.1 α.2.2.1 α.2.2.2) *
            (ofInt4 α.1 α.2.1 α.2.2.1 α.2.2.2 * ofPure3 v.1 v.2.1 v.2.2 *
              star (ofInt4 α.1 α.2.1 α.2.2.1 α.2.2.2)) * ofInt4 α.1 α.2.1 α.2.2.1 α.2.2.2
          = (star (ofInt4 α.1 α.2.1 α.2.2.1 α.2.2.2) * ofInt4 α.1 α.2.1 α.2.2.1 α.2.2.2) *
              ofPure3 v.1 v.2.1 v.2.2 *
              (star (ofInt4 α.1 α.2.1 α.2.2.1 α.2.2.2) * ofInt4 α.1 α.2.1 α.2.2.1 α.2.2.2) := by
            simp only [mul_assoc]
        _ = (p : ℍ[ℚ]) * ofPure3 v.1 v.2.1 v.2.2 * (p : ℍ[ℚ]) := by rw [hss1]
        _ = (p : ℍ[ℚ]) * ((p : ℍ[ℚ]) * ofPure3 v.1 v.2.1 v.2.2) := by
            rw [mul_assoc, ← Nat.cast_comm p (ofPure3 v.1 v.2.1 v.2.2)]
        _ = ((p ^ 2 : ℕ) : ℍ[ℚ]) * ofPure3 v.1 v.2.1 v.2.2 := by rw [← mul_assoc]; norm_cast; rw [sq]
    · rintro ⟨α1, v1⟩ h1 ⟨α2, v2⟩ h2 hαeq
      have hα : α1 = α2 := ofInt4_injective hαeq
      subst hα
      have hc1 := (Finset.mem_filter.mp h1).2
      have hc2 := (Finset.mem_filter.mp h2).2
      have hαN : α1.1 ^ 2 + α1.2.1 ^ 2 + α1.2.2.1 ^ 2 + α1.2.2.2 ^ 2 = (p : ℤ) :=
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1).2
      have hcancel1 := conjPure_star_cancel α1 v1
      have hcancel2 := conjPure_star_cancel α1 v2
      dsimp only at hcancel1 hcancel2
      rw [hc1, hαN] at hcancel1; rw [hc2, hαN] at hcancel2
      have hmul_eq := hcancel1.symm.trans hcancel2
      simp only [Prod.mk.injEq] at hmul_eq
      have hp2ne : ((p : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.1.ne_zero)
      have hv : v1 = v2 := by
        rcases v1 with ⟨a1, b1, c1⟩; rcases v2 with ⟨a2, b2, c2⟩
        simp only [Prod.mk.injEq]
        exact ⟨mul_left_cancel₀ hp2ne hmul_eq.1, mul_left_cancel₀ hp2ne hmul_eq.2.1,
               mul_left_cancel₀ hp2ne hmul_eq.2.2⟩
      simp [hv]
    · intro α hα
      obtain ⟨hαS, V, hVH, hVeq⟩ := Finset.mem_filter.mp hα
      obtain ⟨αt, hαtL, rfl⟩ := Finset.mem_image.mp hαS
      have hαN := (mem_LSet.mp hαS).2
      have hαlip := (mem_LSet.mp hαS).1
      -- `star α * W * α` is Lipschitz, so `V` is Lipschitz since `p^2` is odd!
      have hprod_lip : IsLipschitz (star (ofInt4 αt.1 αt.2.1 αt.2.2.1 αt.2.2.2) * W *
          ofInt4 αt.1 αt.2.1 αt.2.2.1 αt.2.2.2) := by
        obtain ⟨t, x, y, z⟩ := αt
        dsimp only [W]
        rw [star_ofInt4, ofPure3_eq_ofInt4, ofInt4_mul_eq, ofInt4_mul_eq]
        exact ⟨_, _, _, _, rfl⟩
      have hVL : IsLipschitz V := odd_lipschitz_div_of_hurwitz (hp_odd.pow) hprod_lip hVH hVeq
      obtain ⟨vt, va, vb, vc, rfl⟩ := hVL
      -- `V.re = 0` since `star (star α * W * α) = -(star α * W * α)`!
      have hre0 : vt = 0 := by
        have hstW : star W = -W := star_ofPure3 w.1 w.2.1 w.2.2
        have hst : star (star (ofInt4 αt.1 αt.2.1 αt.2.2.1 αt.2.2.2) * W *
            ofInt4 αt.1 αt.2.1 αt.2.2.1 αt.2.2.2) =
            -(star (ofInt4 αt.1 αt.2.1 αt.2.2.1 αt.2.2.2) * W *
              ofInt4 αt.1 αt.2.1 αt.2.2.1 αt.2.2.2) := by
          simp [star_mul, hstW, mul_assoc]
        rw [hVeq] at hst
        have hre := congrArg QuaternionAlgebra.re hst
        rw [Quaternion.re_star, Quaternion.re_neg] at hre
        have hre_nat : (((p ^ 2 : ℕ) : ℍ[ℚ]) * ofInt4 vt va vb vc).re = ((p ^ 2 : ℕ) : ℚ) * (vt : ℚ) := by
          rw [natCast_sq_eq_ofInt4, ofInt4_mul_eq]; simp [ofInt4]
        rw [hre_nat] at hre
        have hp2q : ((p ^ 2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hp.1.ne_zero
        have hvtq : (vt : ℚ) = 0 := by
          have : ((p ^ 2 : ℕ) : ℚ) * (vt : ℚ) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left hp2q
        exact_mod_cast hvtq
      subst hre0
      have hVpure : ofInt4 0 va vb vc = ofPure3 va vb vc := (ofPure3_eq_ofInt4 va vb vc).symm
      rw [hVpure] at hVeq
      have hvP : (va, vb, vc) ∈ PureTuples n := by
        rw [mem_PureTuples]
        have hns := congrArg Quaternion.normSq hVeq
        rw [map_mul, map_mul, map_mul, Quaternion.normSq_star, hαN, hWN, Quaternion.normSq_natCast] at hns
        have hVns : Quaternion.normSq (ofPure3 va vb vc) = ((va ^ 2 + vb ^ 2 + vc ^ 2 : ℤ) : ℚ) := by
          rw [Quaternion.normSq_def']; simp [ofPure3]
        rw [hVns] at hns
        have hp4 : ((p : ℚ) ^ 4) ≠ 0 := pow_ne_zero 4 hp_pos.ne'
        have heq_q : ((va ^ 2 + vb ^ 2 + vc ^ 2 : ℤ) : ℚ) = (n : ℚ) := by
          apply mul_left_cancel₀ hp4
          push_cast at hns ⊢; linear_combination -hns
        exact_mod_cast heq_q
      have hconj : conjPure αt (va, vb, vc) = w := by
        apply ofPure3_injective
        change ofPure3 (conjPure αt (va, vb, vc)).1 (conjPure αt (va, vb, vc)).2.1 (conjPure αt (va, vb, vc)).2.2 = W
        rw [ofPure3_conjPure]
        have hss1 : ofInt4 αt.1 αt.2.1 αt.2.2.1 αt.2.2.2 * star (ofInt4 αt.1 αt.2.1 αt.2.2.1 αt.2.2.2) = (p : ℍ[ℚ]) := by
          rw [Quaternion.self_mul_star, hαN]; ext <;> simp
        have hmul := congrArg (fun q => ofInt4 αt.1 αt.2.1 αt.2.2.1 αt.2.2.2 * q * star (ofInt4 αt.1 αt.2.1 αt.2.2.1 αt.2.2.2)) hVeq
        have hL : ofInt4 αt.1 αt.2.1 αt.2.2.1 αt.2.2.2 *
            (star (ofInt4 αt.1 αt.2.1 αt.2.2.1 αt.2.2.2) * W * ofInt4 αt.1 αt.2.1 αt.2.2.1 αt.2.2.2) *
            star (ofInt4 αt.1 αt.2.1 αt.2.2.1 αt.2.2.2) = ((p ^ 2 : ℕ) : ℍ[ℚ]) * W := by
          calc _ = (ofInt4 αt.1 αt.2.1 αt.2.2.1 αt.2.2.2 * star (ofInt4 αt.1 αt.2.1 αt.2.2.1 αt.2.2.2)) * W *
                  (ofInt4 αt.1 αt.2.1 αt.2.2.1 αt.2.2.2 * star (ofInt4 αt.1 αt.2.1 αt.2.2.1 αt.2.2.2)) := by
                simp only [mul_assoc]
            _ = (p : ℍ[ℚ]) * W * (p : ℍ[ℚ]) := by rw [hss1]
            _ = (p : ℍ[ℚ]) * ((p : ℍ[ℚ]) * W) := by
                have hpW : W * (p : ℍ[ℚ]) = (p : ℍ[ℚ]) * W := (Nat.cast_comm p W).symm
                rw [mul_assoc, hpW]
            _ = ((p ^ 2 : ℕ) : ℍ[ℚ]) * W := by rw [← mul_assoc]; push_cast; rw [sq]
        have hR : ofInt4 αt.1 αt.2.1 αt.2.2.1 αt.2.2.2 *
            (((p ^ 2 : ℕ) : ℍ[ℚ]) * ofPure3 va vb vc) *
            star (ofInt4 αt.1 αt.2.1 αt.2.2.1 αt.2.2.2) =
            ((p ^ 2 : ℕ) : ℍ[ℚ]) * (ofInt4 αt.1 αt.2.1 αt.2.2.1 αt.2.2.2 * ofPure3 va vb vc *
              star (ofInt4 αt.1 αt.2.1 αt.2.2.1 αt.2.2.2)) := by
          rw [← mul_assoc, ← Nat.cast_comm, mul_assoc, mul_assoc, ← mul_assoc (ofInt4 αt.1 αt.2.1 αt.2.2.1 αt.2.2.2)]
        rw [hL, hR] at hmul
        have hsub : ((p ^ 2 : ℕ) : ℍ[ℚ]) * (ofInt4 αt.1 αt.2.1 αt.2.2.1 αt.2.2.2 * ofPure3 va vb vc *
            star (ofInt4 αt.1 αt.2.1 αt.2.2.1 αt.2.2.2) - W) = 0 := by
          rw [mul_sub, sub_eq_zero]; exact hmul.symm
        have hns := congrArg Quaternion.normSq hsub
        rw [map_mul, Quaternion.normSq_natCast, map_zero] at hns
        have hp4 : (((p ^ 2 : ℕ) : ℚ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast pow_ne_zero 2 hp.1.ne_zero)
        exact sub_eq_zero.mp ((normSq_eq_zero_iff _).mp ((mul_eq_zero.mp hns).resolve_left hp4))
      exact ⟨(αt, (va, vb, vc)), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hαtL, hvP⟩, hconj⟩, rfl⟩
  rw [hfib_bij]
  -- Helper: `star` bijection on `LSet p` for counting `{α ∈ LSet p | (phiMat (star α)).mulVec (p1Vec ℓ) = 0}`!
  have hstar_ker_card : ∀ ℓ : Option (ZMod p),
      ((LSet p).filter fun α => (phiMat r s (star α)).mulVec (p1Vec p ℓ) = 0).card = 8 := by
    intro ℓ
    rw [← LSet_p_ker_card hp2 hrs ℓ]
    refine Finset.card_bij (fun α _ => star α) ?_ ?_ ?_
    · intro α hα
      obtain ⟨hαL, hkill⟩ := Finset.mem_filter.mp hα
      obtain ⟨⟨t, x, y, z, rfl⟩, hN⟩ := mem_LSet.mp hαL
      refine Finset.mem_filter.mpr ⟨mem_LSet.mpr ⟨⟨t, -x, -y, -z, star_ofInt4 t x y z⟩, ?_⟩, hkill⟩
      rw [Quaternion.normSq_star, hN]
    · intro α1 _ α2 _ h; exact star_injective h
    · intro π hπ
      obtain ⟨hπL, hkill⟩ := Finset.mem_filter.mp hπ
      obtain ⟨⟨t, x, y, z, rfl⟩, hN⟩ := mem_LSet.mp hπL
      refine ⟨star (ofInt4 t x y z), Finset.mem_filter.mpr ⟨mem_LSet.mpr ⟨⟨t, -x, -y, -z, star_ofInt4 t x y z⟩, ?_⟩, ?_⟩,
        star_star _⟩
      · rw [Quaternion.normSq_star, hN]
      · rwa [star_star]
  -- Helper: `phiMat r s (ofPure3 a b c) = 0 ↔ p ∣ a ∧ p ∣ b ∧ p ∣ c`!
  have hp_dvd_pure_iff : ∀ a b c : ℤ,
      phiMat r s (ofPure3 a b c) = 0 ↔ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c) := by
    intro a b c
    have hL : IsLipschitz (ofPure3 a b c) := isLipschitz_ofPure3 a b c
    rw [phiMat_eq_zero_iff hp2 hrs hL.isHurwitz]
    constructor
    · rintro ⟨γ, hγH, heq⟩
      have hγL := odd_lipschitz_div_of_hurwitz hp_odd hL hγH heq
      obtain ⟨t, x, y, z, rfl⟩ := hγL
      have hp4 : (p : ℍ[ℚ]) = ofInt4 p 0 0 0 := by ext <;> simp [ofInt4]
      rw [hp4, ofPure3_eq_ofInt4, ofInt4_mul_eq] at heq
      obtain ⟨_, h1, h2, h3⟩ := ofInt4_eq_iff.mp heq
      exact ⟨⟨x, by linarith⟩, ⟨y, by linarith⟩, ⟨z, by linarith⟩⟩
    · rintro ⟨⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩⟩
      refine ⟨ofPure3 x y z, (isLipschitz_ofPure3 x y z).isHurwitz, ?_⟩
      have hp4 : (p : ℍ[ℚ]) = ofInt4 p 0 0 0 := by ext <;> simp [ofInt4]
      rw [hp4, ofPure3_eq_ofInt4, ofPure3_eq_ofInt4, ofInt4_mul_eq, ofInt4_eq_iff]
      refine ⟨by ring, by ring, by ring, by ring⟩
  -- Now split into the 3 cases!
  split_ifs with hdiv2 hdiv1
  · -- Case 3: `p^2 ∣ w`: EVERY `α ∈ LSet p` works!
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := hdiv2
    have hW_eq : W = ((p ^ 2 : ℕ) : ℍ[ℚ]) * ofPure3 a b c := by
      dsimp only [W]
      rw [natCast_sq_eq_ofInt4, ofPure3_eq_ofInt4, ofPure3_eq_ofInt4, ofInt4_mul_eq, ofInt4_eq_iff]
      refine ⟨by ring, by linarith, by linarith, by linarith⟩
    have hall : ((LSet p).filter fun α => ∃ V : ℍ[ℚ], IsHurwitz V ∧ star α * W * α = ((p ^ 2 : ℕ) : ℍ[ℚ]) * V) = LSet p := by
      rw [Finset.filter_eq_self]
      intro α hα
      have hαH := (mem_LSet.mp hα).1.isHurwitz
      have hU : IsHurwitz (ofPure3 a b c) := (isLipschitz_ofPure3 a b c).isHurwitz
      refine ⟨star α * ofPure3 a b c * α, isHurwitz_mul (isHurwitz_mul (isHurwitz_star hαH) hU) hαH, ?_⟩
      rw [hW_eq, ← mul_assoc (star α), ← Nat.cast_comm, mul_assoc, mul_assoc, ← mul_assoc (star α)]
    rw [hall]
    have h3 := odd_norm_LSet_mul_three hp_odd
    have hH := HSet_p_card hp2
    omega
  · -- Case 2: `p ∣ w` and `¬ p^2 ∣ w`: `W = p * U` with `p ∤ U`!
    obtain ⟨⟨u1, hu1⟩, ⟨u2, hu2⟩, ⟨u3, hu3⟩⟩ := hdiv1
    set U : ℍ[ℚ] := ofPure3 u1 u2 u3
    have hUL : IsLipschitz U := ⟨0, u1, u2, u3, by ext <;> simp [U, ofPure3, ofInt4]⟩
    have hW_eq : W = (p : ℍ[ℚ]) * U := by
      have hp4 : (p : ℍ[ℚ]) = ofInt4 p 0 0 0 := by ext <;> simp [ofInt4]
      have hP1 : W = ofInt4 0 w.1 w.2.1 w.2.2 := by ext <;> simp [W, ofPure3, ofInt4]
      have hP2 : U = ofInt4 0 u1 u2 u3 := by ext <;> simp [U, ofPure3, ofInt4]
      rw [hp4, hP1, hP2, ofInt4_mul_eq, ofInt4_eq_iff]
      refine ⟨by ring, by linarith, by linarith, by linarith⟩
    have hUN : Quaternion.normSq U = (n : ℚ) := by
      have hns := congrArg Quaternion.normSq hW_eq
      rw [hWN, map_mul, Quaternion.normSq_natCast] at hns
      have hp2q : (p : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hp_pos.ne'
      apply mul_left_cancel₀ hp2q
      push_cast at hns ⊢; linarith
    set MU := phiMat r s U
    have hMU_ne : MU ≠ 0 := by
      intro h0
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := (hp_dvd_pure_iff u1 u2 u3).mp h0
      exact hdiv2 ⟨⟨a, by rw [hu1, ha]; ring⟩, ⟨b, by rw [hu2, hb]; ring⟩, ⟨c, by rw [hu3, hc]; ring⟩⟩
    have hMU_tr : MU.trace = 0 := by
      rw [trace_phiMat hp2 r s hUL.isHurwitz]
      have : hCoord U.re = 0 := by simp [U, ofPure3, hCoord]
      simp [this]
    have hMU_det : MU.det = (n : ZMod p) := det_phiMat hp2 hrs hUL.isHurwitz hUN
    -- Divisibility of `star α * W * α` by `p^2` iff `phiMat (star α * U * α) = 0`!
    have hcond : ∀ α ∈ LSet p,
        (∃ V : ℍ[ℚ], IsHurwitz V ∧ star α * W * α = ((p ^ 2 : ℕ) : ℍ[ℚ]) * V) ↔
          (phiMat r s α).adjugate * MU * phiMat r s α = 0 := by
      intro α hα
      have hαH := (mem_LSet.mp hα).1.isHurwitz
      have hprodH : IsHurwitz (star α * U * α) := isHurwitz_mul (isHurwitz_mul (isHurwitz_star hαH) hUL.isHurwitz) hαH
      rw [← phiMat_star r s hαH, ← phiMat_mul hp2 hrs (isHurwitz_star hαH) hUL.isHurwitz,
        ← phiMat_mul hp2 hrs (isHurwitz_mul (isHurwitz_star hαH) hUL.isHurwitz) hαH,
        phiMat_eq_zero_iff hp2 hrs hprodH]
      constructor
      · rintro ⟨V, hVH, hVeq⟩
        refine ⟨V, hVH, ?_⟩
        rw [hW_eq, ← mul_assoc (star α), ← Nat.cast_comm p (star α), mul_assoc, mul_assoc] at hVeq
        have hsub : (p : ℍ[ℚ]) * (star α * U * α - (p : ℍ[ℚ]) * V) = 0 := by
          rw [mul_sub, sub_eq_zero]
          calc (p : ℍ[ℚ]) * (star α * U * α) = (p : ℍ[ℚ]) * (star α * (U * α)) := by rw [mul_assoc]
            _ = ((p ^ 2 : ℕ) : ℍ[ℚ]) * V := hVeq
            _ = (p : ℍ[ℚ]) * ((p : ℍ[ℚ]) * V) := by rw [← mul_assoc]; push_cast; rw [sq]
        have hns := congrArg Quaternion.normSq hsub
        rw [map_mul, Quaternion.normSq_natCast, map_zero] at hns
        exact sub_eq_zero.mp ((normSq_eq_zero_iff _).mp
          ((mul_eq_zero.mp hns).resolve_left (pow_ne_zero 2 hp_pos.ne')))
      · rintro ⟨V, hVH, hVeq⟩
        refine ⟨V, hVH, ?_⟩
        calc star α * W * α = star α * ((p : ℍ[ℚ]) * U) * α := by rw [hW_eq]
          _ = (p : ℍ[ℚ]) * (star α * U * α) := by rw [← mul_assoc (star α), ← Nat.cast_comm p (star α), mul_assoc, mul_assoc, ← mul_assoc (star α)]
          _ = (p : ℍ[ℚ]) * ((p : ℍ[ℚ]) * V) := by rw [hVeq]
          _ = ((p ^ 2 : ℕ) : ℍ[ℚ]) * V := by rw [← mul_assoc]; norm_cast; rw [sq]
    -- Partition by the unique kernel line `ℓ` of `phiMat (star α)`!
    set Eig : Finset (Option (ZMod p)) :=
      Finset.univ.filter fun ℓ => ∃ c : ZMod p, MU.mulVec (p1Vec p ℓ) = c • p1Vec p ℓ
    have hpart : ((LSet p).filter fun α =>
        ∃ V : ℍ[ℚ], IsHurwitz V ∧ star α * W * α = ((p ^ 2 : ℕ) : ℍ[ℚ]) * V).card =
        ∑ ℓ ∈ Eig, ((LSet p).filter fun α => (phiMat r s (star α)).mulVec (p1Vec p ℓ) = 0).card := by
      rw [Finset.card_filter, Finset.sum_congr rfl (fun ℓ _ => Finset.card_filter _ _), Finset.sum_comm]
      refine Finset.sum_congr rfl fun α hα => ?_
      have hαH := (mem_LSet.mp hα).1.isHurwitz
      have hαN := (mem_LSet.mp hα).2
      have hAne : phiMat r s α ≠ 0 := by
        intro h0
        obtain ⟨γ, hγH, rfl⟩ := (phiMat_eq_zero_iff hp2 hrs hαH).mp h0
        obtain ⟨k, hk⟩ := isHurwitz_normSq_nat hγH
        rw [map_mul, Quaternion.normSq_natCast, hk] at hαN
        have heq : p ^ 2 * k = p := by exact_mod_cast hαN
        have := hp.1.two_le
        rcases Nat.eq_zero_or_pos k with rfl | hkpos <;> nlinarith
      have hAdet : (phiMat r s α).det = 0 := by rw [det_phiMat hp2 hrs hαH hαN, ZMod.natCast_self]
      have hSne : phiMat r s (star α) ≠ 0 := by
        intro h0; apply hAne
        have h1 := phiMat_star r s hαH
        rw [h0] at h1
        ext i j; fin_cases i <;> fin_cases j
        · simpa [Matrix.adjugate_fin_two] using (congrFun (congrFun h1 1) 1).symm
        · have := (congrFun (congrFun h1 0) 1).symm; simp [Matrix.adjugate_fin_two] at this; exact this
        · have := (congrFun (congrFun h1 1) 0).symm; simp [Matrix.adjugate_fin_two] at this; exact this
        · simpa [Matrix.adjugate_fin_two] using (congrFun (congrFun h1 0) 0).symm
      have hSdet : (phiMat r s (star α)).det = 0 := by
        rw [det_phiMat hp2 hrs (isHurwitz_star hαH) (by rw [Quaternion.normSq_star, hαN]), ZMod.natCast_self]
      obtain ⟨ℓ₀, hℓ₀, huniq⟩ := exists_unique_ker_p1 hSne hSdet
      rw [hcond α hα, adj_mul_self_eq_zero_iff_eigen hAne hAdet (by rwa [← phiMat_star r s hαH])]
      by_cases heig : ∃ c : ZMod p, MU.mulVec (p1Vec p ℓ₀) = c • p1Vec p ℓ₀
      · rw [if_pos heig]
        symm
        rw [Finset.sum_eq_single ℓ₀]
        · rw [if_pos hℓ₀]
        · intro ℓ _ hne; rw [if_neg (fun h => hne (huniq ℓ h))]
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heig⟩ : ℓ₀ ∈ Eig) h
      · rw [if_neg heig]
        symm
        apply Finset.sum_eq_zero
        intro ℓ hℓE
        have hne : ℓ ≠ ℓ₀ := by
          rintro rfl; exact heig (Finset.mem_filter.mp hℓE).2
        rw [if_neg (fun h => hne (huniq ℓ h))]
    rw [hpart, Finset.sum_congr rfl (fun ℓ _ => hstar_ker_card ℓ), Finset.sum_const, smul_eq_mul,
      mul_comm, show Eig.card = _ from trace_zero_eigenline_card hp2 hMU_ne hMU_tr, hMU_det, ← sqRootCount_def]
  · -- Case 1: `p ∤ w`: `MW := phiMat r s W ≠ 0`, `MW.trace = 0`, `MW.det = 0`!
    set MW := phiMat r s W
    have hMW_ne : MW ≠ 0 := by
      intro h0; exact hdiv1 ((hp_dvd_pure_iff w.1 w.2.1 w.2.2).mp h0)
    have hMW_tr : MW.trace = 0 := by
      rw [trace_phiMat hp2 r s hWL.isHurwitz]
      have : hCoord W.re = 0 := by simp [W, ofPure3, hCoord]
      simp [this]
    have hMW_det : MW.det = 0 := by
      rw [det_phiMat hp2 hrs hWL.isHurwitz hWN]; push_cast; simp
    obtain ⟨ℓ₀, hℓ₀, huniqW⟩ := exists_unique_ker_p1 hMW_ne hMW_det
    -- Show filter equals `{α ∈ LSet p | (phiMat (star α)).mulVec (p1Vec ℓ₀) = 0}`!
    have heq_set : ((LSet p).filter fun α =>
        ∃ V : ℍ[ℚ], IsHurwitz V ∧ star α * W * α = ((p ^ 2 : ℕ) : ℍ[ℚ]) * V) =
        (LSet p).filter fun α => (phiMat r s (star α)).mulVec (p1Vec p ℓ₀) = 0 := by
      ext α
      simp only [Finset.mem_filter]
      refine and_congr_right fun hα => ?_
      have hαH := (mem_LSet.mp hα).1.isHurwitz
      have hαN := (mem_LSet.mp hα).2
      have hAne : phiMat r s α ≠ 0 := by
        intro h0
        obtain ⟨γ, hγH, rfl⟩ := (phiMat_eq_zero_iff hp2 hrs hαH).mp h0
        obtain ⟨k, hk⟩ := isHurwitz_normSq_nat hγH
        rw [map_mul, Quaternion.normSq_natCast, hk] at hαN
        have heq : p ^ 2 * k = p := by exact_mod_cast hαN
        have := hp.1.two_le
        rcases Nat.eq_zero_or_pos k with rfl | hkpos <;> nlinarith
      have hAdet : (phiMat r s α).det = 0 := by rw [det_phiMat hp2 hrs hαH hαN, ZMod.natCast_self]
      have hSne : phiMat r s (star α) ≠ 0 := by
        intro h0; apply hAne
        have h1 := phiMat_star r s hαH
        rw [h0] at h1
        ext i j; fin_cases i <;> fin_cases j
        · simpa [Matrix.adjugate_fin_two] using (congrFun (congrFun h1 1) 1).symm
        · have := (congrFun (congrFun h1 0) 1).symm; simp [Matrix.adjugate_fin_two] at this; exact this
        · have := (congrFun (congrFun h1 1) 0).symm; simp [Matrix.adjugate_fin_two] at this; exact this
        · simpa [Matrix.adjugate_fin_two] using (congrFun (congrFun h1 0) 0).symm
      have hSdet : (phiMat r s (star α)).det = 0 := by
        rw [det_phiMat hp2 hrs (isHurwitz_star hαH) (by rw [Quaternion.normSq_star, hαN]), ZMod.natCast_self]
      constructor
      · rintro ⟨V, hVH, hVeq⟩
        -- Multiply on left by `α`: `p * W * α = p^2 * α * V`, so `W * α = p * (α * V)`, hence `MW * A = 0`!
        have hss : α * star α = (p : ℍ[ℚ]) := by rw [Quaternion.self_mul_star, hαN]; ext <;> simp
        have hWa : W * α = (p : ℍ[ℚ]) * (α * V) := by
          have h := congrArg (α * ·) hVeq
          have hL : α * (star α * W * α) = (p : ℍ[ℚ]) * (W * α) := by
            calc α * (star α * W * α) = (α * star α) * (W * α) := by simp only [mul_assoc]
              _ = (p : ℍ[ℚ]) * (W * α) := by rw [hss]
          have hR : α * (((p ^ 2 : ℕ) : ℍ[ℚ]) * V) = (p : ℍ[ℚ]) * ((p : ℍ[ℚ]) * (α * V)) := by
            rw [← mul_assoc, ← Nat.cast_comm, mul_assoc]; push_cast; rw [sq, mul_assoc]
          rw [hL, hR] at h
          have hsub : (p : ℍ[ℚ]) * (W * α - (p : ℍ[ℚ]) * (α * V)) = 0 := by rw [mul_sub, sub_eq_zero]; exact h
          have hns := congrArg Quaternion.normSq hsub
          rw [map_mul, Quaternion.normSq_natCast, map_zero] at hns
          exact sub_eq_zero.mp ((normSq_eq_zero_iff _).mp
            ((mul_eq_zero.mp hns).resolve_left (pow_ne_zero 2 hp_pos.ne')))
        have hMWA : MW * phiMat r s α = 0 := by
          rw [← phiMat_mul hp2 hrs hWL.isHurwitz hαH]
          exact (phiMat_eq_zero_iff hp2 hrs (isHurwitz_mul hWL.isHurwitz hαH)).mpr
            ⟨α * V, isHurwitz_mul hαH hVH, hWa⟩
        -- Pick a nonzero column `v` of `phiMat r s α`: `MW * v = 0` and `(phiMat (star α)) * v = 0`!
        have hex_col : ∃ j : Fin 2, (fun i => phiMat r s α i j) ≠ 0 := by
          by_contra hall; push Not at hall
          apply hAne; ext i j; exact congrFun (hall j) i
        obtain ⟨j, hj⟩ := hex_col
        obtain ⟨ℓ, ⟨c, hc, hveq⟩, _⟩ := exists_unique_p1Vec hj
        have hMW_col : MW.mulVec (fun i => phiMat r s α i j) = 0 := by
          ext i; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hMWA i) j
        have hS_col : (phiMat r s (star α)).mulVec (fun i => phiMat r s α i j) = 0 := by
          have hSA : phiMat r s (star α) * phiMat r s α = 0 := by
            rw [phiMat_star r s hαH, Matrix.adjugate_mul, hAdet, zero_smul]
          ext i; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hSA i) j
        have hMWℓ : MW.mulVec (p1Vec p ℓ) = 0 := by
          rw [hveq, Matrix.mulVec_smul] at hMW_col
          ext i; have := congrFun hMW_col i; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
          exact (mul_eq_zero.mp this).resolve_left hc
        have hSℓ : (phiMat r s (star α)).mulVec (p1Vec p ℓ) = 0 := by
          rw [hveq, Matrix.mulVec_smul] at hS_col
          ext i; have := congrFun hS_col i; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
          exact (mul_eq_zero.mp this).resolve_left hc
        rw [huniqW ℓ hMWℓ] at hSℓ; exact hSℓ
      · intro hSℓ₀
        -- Since `MW^2 = 0` (`trace = 0, det = 0`), every column of `MW` is in `ker MW = span(p1Vec ℓ₀)`!
        have hMW2 : MW * MW = 0 := by
          simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at hMW_tr
          rw [Matrix.det_fin_two] at hMW_det
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two]
          · linear_combination -hMW_det + MW 0 0 * hMW_tr
          · linear_combination MW 0 1 * hMW_tr
          · linear_combination MW 1 0 * hMW_tr
          · linear_combination -hMW_det + MW 1 1 * hMW_tr
        have hSMW : phiMat r s (star α) * MW = 0 := by
          ext i j
          by_cases hcol : (fun k => MW k j) = 0
          · simp [Matrix.mul_apply, Fin.sum_univ_two, congrFun hcol 0, congrFun hcol 1]
          · obtain ⟨ℓ, ⟨c, hc, hveq⟩, _⟩ := exists_unique_p1Vec hcol
            have hMW_col : MW.mulVec (fun k => MW k j) = 0 := by
              ext k; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hMW2 k) j
            have hMWℓ : MW.mulVec (p1Vec p ℓ) = 0 := by
              rw [hveq, Matrix.mulVec_smul] at hMW_col
              ext k; have := congrFun hMW_col k; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
              exact (mul_eq_zero.mp this).resolve_left hc
            have hℓeq := huniqW ℓ hMWℓ
            rw [hℓeq] at hveq
            have h := congrFun (by rw [hveq, Matrix.mulVec_smul, hSℓ₀, smul_zero] :
              (phiMat r s (star α)).mulVec (fun k => MW k j) = 0) i
            simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h
        -- So `star α * W = p * γ` for some Hurwitz `γ`, hence `W = α * γ` and `star α * W * α = p * (γ * α)`!
        have hSW0 : phiMat r s (star α * W) = 0 := by
          rw [phiMat_mul hp2 hrs (isHurwitz_star hαH) hWL.isHurwitz]; exact hSMW
        obtain ⟨γ, hγH, hSW_eq⟩ := (phiMat_eq_zero_iff hp2 hrs (isHurwitz_mul (isHurwitz_star hαH) hWL.isHurwitz)).mp hSW0
        have hss : α * star α = (p : ℍ[ℚ]) := by rw [Quaternion.self_mul_star, hαN]; ext <;> simp
        have hW_ag : W = α * γ := by
          have h := congrArg (α * ·) hSW_eq
          have hL : α * (star α * W) = (p : ℍ[ℚ]) * W := by rw [← mul_assoc, hss]
          have hR : α * ((p : ℍ[ℚ]) * γ) = (p : ℍ[ℚ]) * (α * γ) := by rw [← mul_assoc, ← Nat.cast_comm, mul_assoc]
          rw [hL, hR] at h
          have hsub : (p : ℍ[ℚ]) * (W - α * γ) = 0 := by rw [mul_sub, sub_eq_zero]; exact h
          have hns := congrArg Quaternion.normSq hsub
          rw [map_mul, Quaternion.normSq_natCast, map_zero] at hns
          exact sub_eq_zero.mp ((normSq_eq_zero_iff _).mp
            ((mul_eq_zero.mp hns).resolve_left (pow_ne_zero 2 hp_pos.ne')))
        have hγN : Quaternion.normSq γ = ((p * n : ℕ) : ℚ) := by
          have hns := congrArg Quaternion.normSq hW_ag
          rw [hWN, map_mul, hαN] at hns
          apply mul_left_cancel₀ hp_pos.ne'
          push_cast at hns ⊢; linarith
        have hGdet : (phiMat r s γ).det = 0 := by
          rw [det_phiMat hp2 hrs hγH hγN]; push_cast; simp
        have hAG_eq : phiMat r s α * phiMat r s γ = MW := by
          rw [← phiMat_mul hp2 hrs hαH hγH, ← hW_ag]
        -- By `rank1_mul_comm_zero`: `phiMat γ * phiMat α = 0`, so `p ∣ γ * α`!
        have hGA0 : phiMat r s (γ * α) = 0 := by
          rw [phiMat_mul hp2 hrs hγH hαH]
          exact rank1_mul_comm_zero hAdet hGdet (by rw [hAG_eq]; exact hMW_ne) (by rw [hAG_eq]; exact hMW_tr)
        obtain ⟨V, hVH, hga_eq⟩ := (phiMat_eq_zero_iff hp2 hrs (isHurwitz_mul hγH hαH)).mp hGA0
        refine ⟨V, hVH, ?_⟩
        calc star α * W * α = (p : ℍ[ℚ]) * γ * α := by rw [hSW_eq]
          _ = (p : ℍ[ℚ]) * (γ * α) := mul_assoc _ _ _
          _ = (p : ℍ[ℚ]) * ((p : ℍ[ℚ]) * V) := by rw [hga_eq]
          _ = ((p ^ 2 : ℕ) : ℍ[ℚ]) * V := by rw [← mul_assoc]; push_cast; rw [sq]
    rw [heq_set, hstar_ker_card ℓ₀]

open scoped Classical in
/-- Hecke recurrence vanishing step for `sA3`: if `sA3 n = 0` (and `sA3 (n / p^2) = 0` when `p^2 ∣ n`),
then `sA3 (p^2 * n) = 0` for every odd prime `p`! -/
theorem sA3_mul_prime_sq_zero {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 0 < n)
    (h1 : sA3 n = 0) (h2 : p ^ 2 ∣ n → sA3 (n / p ^ 2) = 0) :
    sA3 (p ^ 2 * n) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Cp, hCp⟩ := LTuples_sum_P3_eq_mul p
  -- Double sum `S := ∑ v ∈ A3Tuples n, ∑ α ∈ LTuples p, P3 (conjPure α v) = Cp * sA3 n = 0`!
  have hS_zero : (∑ q ∈ LTuples p ×ˢ A3Tuples n, P3 (conjPure q.1 q.2).1 (conjPure q.1 q.2).2.1 (conjPure q.1 q.2).2.2) = 0 := by
    rw [Finset.sum_product_right]
    have hinner : ∀ v ∈ A3Tuples n,
        (∑ α ∈ LTuples p, P3 (conjPure α v).1 (conjPure α v).2.1 (conjPure α v).2.2) =
          Cp * P3 v.1 v.2.1 v.2.2 := fun v _ => hCp v.1 v.2.1 v.2.2
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    change Cp * sA3 n = 0
    rw [h1, mul_zero]
  -- Define `target w := if p % 4 = 1 then w else (w.2.2, w.2.1, w.1)` (maps `conjPure α v` into `A3Tuples (p^2 * n)`)!
  let swapOrId : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun w => if p % 4 = 1 then w else (w.2.2, w.2.1, w.1)
  have hswap_inv : ∀ w, swapOrId (swapOrId w) = w := by
    intro ⟨a, b, c⟩; dsimp only [swapOrId]; split_ifs <;> rfl
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  let σp : ℤ := if p % 4 = 1 then 1 else -1
  have hP3_swap : ∀ w, P3 w.1 w.2.1 w.2.2 = σp * P3 (swapOrId w).1 (swapOrId w).2.1 (swapOrId w).2.2 := by
    intro ⟨a, b, c⟩; dsimp only [swapOrId, σp, P3]; split_ifs <;> ring
  -- Every `(α, v) ∈ LTuples p ×ˢ A3Tuples n` maps `swapOrId (conjPure α v)` into `A3Tuples (p^2 * n)`!
  have hmaps : ∀ q ∈ LTuples p ×ˢ A3Tuples n, swapOrId (conjPure q.1 q.2) ∈ A3Tuples (p ^ 2 * n) := by
    rintro ⟨α, v⟩ hq
    obtain ⟨hαL, hvA⟩ := Finset.mem_product.mp hq
    have hαsq : α.1 ^ 2 + α.2.1 ^ 2 + α.2.2.1 ^ 2 + α.2.2.2 ^ 2 = (p : ℤ) := (Finset.mem_filter.mp hαL).2
    obtain ⟨hvsq, hva, hvb, hvc⟩ := mem_A3Tuples.mp hvA
    have hnsq : (conjPure α v).1 ^ 2 + (conjPure α v).2.1 ^ 2 + (conjPure α v).2.2 ^ 2 = ((p ^ 2 * n : ℕ) : ℤ) := by
      rw [conjPure_normSq, hαsq, hvsq]; push_cast; ring
    rw [mem_A3Tuples]
    dsimp only [swapOrId]
    rcases hp4 with h1 | h3
    · rw [if_pos h1]
      have hmod := conjPure_mod4_spec.1 (by rw [hαsq]; omega) hva hvb hvc
      exact ⟨hnsq, hmod⟩
    · rw [if_neg (by omega)]
      have hmod := conjPure_mod4_spec.2.1 (by rw [hαsq]; omega) hva hvb hvc
      exact ⟨by linarith, hmod.2.2, hmod.2.1, hmod.1⟩
  -- Conversely, if `(α, v) ∈ LTuples p ×ˢ PureTuples n` and `swapOrId (conjPure α v) ∈ A3Tuples (p^2 * n)`, then `v ∈ A3Tuples n`!
  have hpre_A3 : ∀ α ∈ LTuples p, ∀ v ∈ PureTuples n,
      swapOrId (conjPure α v) ∈ A3Tuples (p ^ 2 * n) → v ∈ A3Tuples n := by
    intro α hαL v hvP hwA
    have hαsq : α.1 ^ 2 + α.2.1 ^ 2 + α.2.2.1 ^ 2 + α.2.2.2 ^ 2 = (p : ℤ) := (Finset.mem_filter.mp hαL).2
    have hstar_sq : α.1 ^ 2 + (-α.2.1) ^ 2 + (-α.2.2.1) ^ 2 + (-α.2.2.2) ^ 2 = (p : ℤ) := by linarith
    have hcancel := conjPure_star_cancel α v
    dsimp only at hcancel; rw [hαsq] at hcancel
    obtain ⟨_, hwa, hwb, hwc⟩ := mem_A3Tuples.mp hwA
    have hp2_mod4 : ((p : ℤ) ^ 2) % 4 = 1 := by
      have : (p : ℤ) % 2 = 1 := by omega
      have := mod2_sq_eq (p : ℤ); omega
    have hv_mod : v.1 % 4 = 2 ∧ v.2.1 % 2 = 1 ∧ v.2.2 % 4 = 0 := by
      have hback : (conjPure (α.1, -α.2.1, -α.2.2.1, -α.2.2.2) (conjPure α v)).1 % 4 = 2 ∧
          (conjPure (α.1, -α.2.1, -α.2.2.1, -α.2.2.2) (conjPure α v)).2.1 % 2 = 1 ∧
          (conjPure (α.1, -α.2.1, -α.2.2.1, -α.2.2.2) (conjPure α v)).2.2 % 4 = 0 := by
        dsimp only [swapOrId] at hwa hwb hwc
        rcases hp4 with h1 | h3
        · rw [if_pos h1] at hwa hwb hwc
          exact conjPure_mod4_spec.1 (by rw [hstar_sq]; omega) hwa hwb hwc
        · rw [if_neg (by omega)] at hwa hwb hwc
          exact conjPure_mod4_spec.2.2 (by rw [hstar_sq]; omega) hwc hwb hwa
      rw [hcancel] at hback
      have hmul4 : ∀ u : ℤ, ((p : ℤ) ^ 2 * u) % 4 = u % 4 := by
        intro u; rw [Int.mul_emod, hp2_mod4, one_mul, Int.emod_emod]
      have hmul2 : ((p : ℤ) ^ 2 * v.2.1) % 2 = v.2.1 % 2 := by
        rw [Int.mul_emod, show ((p : ℤ) ^ 2) % 2 = 1 by omega, one_mul, Int.emod_emod]
      rw [hmul4 v.1, hmul2, hmul4 v.2.2] at hback
      exact hback
    exact mem_A3Tuples.mpr ⟨mem_PureTuples.mp hvP, hv_mod⟩
  -- Group the double sum `hS_zero` by `w' = swapOrId (conjPure α v) ∈ A3Tuples (p^2 * n)`!
  have hgroup : (∑ q ∈ LTuples p ×ˢ A3Tuples n, P3 (conjPure q.1 q.2).1 (conjPure q.1 q.2).2.1 (conjPure q.1 q.2).2.2) =
      σp * ∑ w' ∈ A3Tuples (p ^ 2 * n),
        (((LTuples p ×ˢ PureTuples n).filter fun q => conjPure q.1 q.2 = swapOrId w').card : ℤ) *
          P3 w'.1 w'.2.1 w'.2.2 := by
    rw [Finset.mul_sum]
    have hfib_sum := Finset.sum_fiberwise_of_maps_to hmaps
      (fun q : (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) => P3 (conjPure q.1 q.2).1 (conjPure q.1 q.2).2.1 (conjPure q.1 q.2).2.2)
    rw [← hfib_sum]
    refine Finset.sum_congr rfl fun w' hw' => ?_
    have hfilt_eq : ((LTuples p ×ˢ A3Tuples n).filter fun q => swapOrId (conjPure q.1 q.2) = w') =
        ((LTuples p ×ˢ PureTuples n).filter fun q => conjPure q.1 q.2 = swapOrId w') := by
      ext ⟨α, v⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨hα, hv⟩, heq⟩
        exact ⟨⟨hα, (Finset.mem_filter.mp hv).1⟩, by rw [← heq, hswap_inv]⟩
      · rintro ⟨⟨hα, hv⟩, heq⟩
        have hsw : swapOrId (conjPure α v) = w' := by rw [heq, hswap_inv]
        exact ⟨⟨hα, hpre_A3 α hα v hv (hsw.symm ▸ hw')⟩, hsw⟩
    rw [hfilt_eq]
    have hconst : ∀ q ∈ ((LTuples p ×ˢ PureTuples n).filter fun q => conjPure q.1 q.2 = swapOrId w'),
        P3 (conjPure q.1 q.2).1 (conjPure q.1 q.2).2.1 (conjPure q.1 q.2).2.2 =
          σp * P3 w'.1 w'.2.1 w'.2.2 := by
      intro q hq
      rw [(Finset.mem_filter.mp hq).2, hP3_swap, hswap_inv]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hgroup] at hS_zero
  have hσ_ne : σp ≠ 0 := by dsimp only [σp]; split_ifs <;> norm_num
  have hsum_zero : (∑ w' ∈ A3Tuples (p ^ 2 * n),
      (((LTuples p ×ˢ PureTuples n).filter fun q => conjPure q.1 q.2 = swapOrId w').card : ℤ) *
        P3 w'.1 w'.2.1 w'.2.2) = 0 := (mul_eq_zero.mp hS_zero).resolve_left hσ_ne
  -- Substitute `pure_conj_fiber_card` for `swapOrId w'`!
  let K : ℤ := (sqRootCount p n : ℤ)
  have hterm : ∀ w' ∈ A3Tuples (p ^ 2 * n),
      (((LTuples p ×ˢ PureTuples n).filter fun q => conjPure q.1 q.2 = swapOrId w').card : ℤ) *
        P3 w'.1 w'.2.1 w'.2.2 =
        8 * P3 w'.1 w'.2.1 w'.2.2 +
        (if ((p : ℤ) ∣ w'.1 ∧ (p : ℤ) ∣ w'.2.1 ∧ (p : ℤ) ∣ w'.2.2) then 8 * (K - 1) * P3 w'.1 w'.2.1 w'.2.2 else 0) +
        (if ((p : ℤ) ^ 2 ∣ w'.1 ∧ (p : ℤ) ^ 2 ∣ w'.2.1 ∧ (p : ℤ) ^ 2 ∣ w'.2.2) then 8 * ((p : ℤ) + 1 - K) * P3 w'.1 w'.2.1 w'.2.2 else 0) := by
    intro w' hw'
    have hswP : swapOrId w' ∈ PureTuples (p ^ 2 * n) := by
      have hsq := (mem_A3Tuples.mp hw').1
      rw [mem_PureTuples]; dsimp only [swapOrId]; split_ifs <;> linarith
    have hcard := pure_conj_fiber_card hp2 hn hswP
    have hdvd2_iff : ((p : ℤ) ^ 2 ∣ (swapOrId w').1 ∧ (p : ℤ) ^ 2 ∣ (swapOrId w').2.1 ∧ (p : ℤ) ^ 2 ∣ (swapOrId w').2.2) ↔
        ((p : ℤ) ^ 2 ∣ w'.1 ∧ (p : ℤ) ^ 2 ∣ w'.2.1 ∧ (p : ℤ) ^ 2 ∣ w'.2.2) := by
      dsimp only [swapOrId]; split_ifs
      · rfl
      · exact ⟨fun ⟨a, b, c⟩ => ⟨c, b, a⟩, fun ⟨a, b, c⟩ => ⟨c, b, a⟩⟩
    have hdvd1_iff : ((p : ℤ) ∣ (swapOrId w').1 ∧ (p : ℤ) ∣ (swapOrId w').2.1 ∧ (p : ℤ) ∣ (swapOrId w').2.2) ↔
        ((p : ℤ) ∣ w'.1 ∧ (p : ℤ) ∣ w'.2.1 ∧ (p : ℤ) ∣ w'.2.2) := by
      dsimp only [swapOrId]; split_ifs
      · rfl
      · exact ⟨fun ⟨a, b, c⟩ => ⟨c, b, a⟩, fun ⟨a, b, c⟩ => ⟨c, b, a⟩⟩
    by_cases h2d : (p : ℤ) ^ 2 ∣ w'.1 ∧ (p : ℤ) ^ 2 ∣ w'.2.1 ∧ (p : ℤ) ^ 2 ∣ w'.2.2
    · have h1d : (p : ℤ) ∣ w'.1 ∧ (p : ℤ) ∣ w'.2.1 ∧ (p : ℤ) ∣ w'.2.2 :=
        ⟨dvd_trans ⟨(p : ℤ), sq _⟩ h2d.1, dvd_trans ⟨(p : ℤ), sq _⟩ h2d.2.1, dvd_trans ⟨(p : ℤ), sq _⟩ h2d.2.2⟩
      rw [if_pos (hdvd2_iff.mpr h2d)] at hcard
      rw [hcard, if_pos h1d, if_pos h2d]
      push_cast; ring
    · by_cases h1d : (p : ℤ) ∣ w'.1 ∧ (p : ℤ) ∣ w'.2.1 ∧ (p : ℤ) ∣ w'.2.2
      · rw [if_neg (mt hdvd2_iff.mp h2d), if_pos (hdvd1_iff.mpr h1d)] at hcard
        rw [hcard, if_pos h1d, if_neg h2d]
        change ((8 * sqRootCount p n : ℕ) : ℤ) * _ = _
        push_cast; dsimp only [K]; ring
      · rw [if_neg (mt hdvd2_iff.mp h2d), if_neg (mt hdvd1_iff.mp h1d)] at hcard
        rw [hcard, if_neg h1d, if_neg h2d]
        push_cast; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_zero
  -- Compute the `p ∣ w'` sum = `8 * (K - 1) * p^6 * sA3 n = 0`!
  have hsum_p1 : (∑ w' ∈ A3Tuples (p ^ 2 * n),
      if ((p : ℤ) ∣ w'.1 ∧ (p : ℤ) ∣ w'.2.1 ∧ (p : ℤ) ∣ w'.2.2) then 8 * (K - 1) * P3 w'.1 w'.2.1 w'.2.2 else 0) = 0 := by
    rw [← Finset.sum_filter]
    have hbij : (∑ w' ∈ (A3Tuples (p ^ 2 * n)).filter (fun w' => (p : ℤ) ∣ w'.1 ∧ (p : ℤ) ∣ w'.2.1 ∧ (p : ℤ) ∣ w'.2.2),
        8 * (K - 1) * P3 w'.1 w'.2.1 w'.2.2) =
        ∑ u ∈ A3Tuples n, 8 * (K - 1) * (p : ℤ) ^ 6 * P3 u.1 u.2.1 u.2.2 := by
      symm
      refine Finset.sum_bij (fun u _ => ((p : ℤ) * u.1, (p : ℤ) * u.2.1, (p : ℤ) * u.2.2)) ?_ ?_ ?_ ?_
      · intro u hu
        obtain ⟨hsq, ha, hb, hc⟩ := mem_A3Tuples.mp hu
        refine Finset.mem_filter.mpr ⟨mem_A3Tuples.mpr ⟨?_, ?_, ?_, ?_⟩, ⟨u.1, rfl⟩, ⟨u.2.1, rfl⟩, ⟨u.2.2, rfl⟩⟩
        · push_cast; linear_combination (p : ℤ) ^ 2 * hsq
        · rw [Int.mul_emod, ha]; rcases hp4 with h | h <;> (have : (p : ℤ) % 4 = 1 ∨ (p : ℤ) % 4 = 3 := by omega) <;> omega
        · rw [Int.mul_emod, hb]
          have hp2z : (p : ℤ) % 2 = 1 := by omega
          rw [hp2z]; decide
        · rw [Int.mul_emod, hc]; omega
      · intro u1 _ u2 _ h
        simp only [Prod.mk.injEq] at h
        have hpne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        rcases u1 with ⟨a1, b1, c1⟩; rcases u2 with ⟨a2, b2, c2⟩
        exact Prod.ext (mul_left_cancel₀ hpne h.1)
          (Prod.ext (mul_left_cancel₀ hpne h.2.1) (mul_left_cancel₀ hpne h.2.2))
      · intro w' hw'
        obtain ⟨hwA, ⟨u1, hu1⟩, ⟨u2, hu2⟩, ⟨u3, hu3⟩⟩ := Finset.mem_filter.mp hw'
        obtain ⟨hsq, ha, hb, hc⟩ := mem_A3Tuples.mp hwA
        rw [hu1, hu2, hu3] at hsq
        rw [hu1] at ha; rw [hu2] at hb; rw [hu3] at hc
        have hsq_u : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 = (n : ℤ) := by
          have hp2ne : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
          apply mul_left_cancel₀ hp2ne
          push_cast at hsq; linear_combination hsq
        have hp4z : (p : ℤ) % 4 = 1 ∨ (p : ℤ) % 4 = 3 := by omega
        have hua : u1 % 4 = 2 := by
          rw [Int.mul_emod] at ha
          have : 0 ≤ u1 % 4 ∧ u1 % 4 < 4 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
          rcases hp4z with h | h <;> rw [h] at ha <;> omega
        have hub : u2 % 2 = 1 := by
          rw [Int.mul_emod] at hb
          have hp2z : (p : ℤ) % 2 = 1 := by omega
          rw [hp2z, one_mul, Int.emod_emod] at hb
          exact hb
        have huc : u3 % 4 = 0 := by
          rw [Int.mul_emod] at hc
          have : 0 ≤ u3 % 4 ∧ u3 % 4 < 4 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
          rcases hp4z with h | h <;> rw [h] at hc <;> omega
        exact ⟨(u1, u2, u3), mem_A3Tuples.mpr ⟨hsq_u, hua, hub, huc⟩, by ext <;> simp [hu1, hu2, hu3]⟩
      · intro u _; simp only [P3]; ring
    rw [hbij, ← Finset.mul_sum]
    change 8 * (K - 1) * (p : ℤ) ^ 6 * sA3 n = 0
    rw [h1, mul_zero]
  -- Compute the `p^2 ∣ w'` sum = `0`!
  have hsum_p2 : (∑ w' ∈ A3Tuples (p ^ 2 * n),
      if ((p : ℤ) ^ 2 ∣ w'.1 ∧ (p : ℤ) ^ 2 ∣ w'.2.1 ∧ (p : ℤ) ^ 2 ∣ w'.2.2) then
        8 * ((p : ℤ) + 1 - K) * P3 w'.1 w'.2.1 w'.2.2 else 0) = 0 := by
    rw [← Finset.sum_filter]
    by_cases hpn : p ^ 2 ∣ n
    · have hbij : (∑ w' ∈ (A3Tuples (p ^ 2 * n)).filter (fun w' => (p : ℤ) ^ 2 ∣ w'.1 ∧ (p : ℤ) ^ 2 ∣ w'.2.1 ∧ (p : ℤ) ^ 2 ∣ w'.2.2),
          8 * ((p : ℤ) + 1 - K) * P3 w'.1 w'.2.1 w'.2.2) =
          ∑ u ∈ A3Tuples (n / p ^ 2), 8 * ((p : ℤ) + 1 - K) * (p : ℤ) ^ 12 * P3 u.1 u.2.1 u.2.2 := by
        obtain ⟨m, rfl⟩ := hpn
        rw [Nat.mul_div_cancel_left m (pow_pos hp.pos 2)]
        have hp2_mod4 : ((p : ℤ) ^ 2) % 4 = 1 := by
          have : (p : ℤ) % 2 = 1 := by omega
          have := mod2_sq_eq (p : ℤ); omega
        symm
        refine Finset.sum_bij (fun u _ => ((p : ℤ) ^ 2 * u.1, (p : ℤ) ^ 2 * u.2.1, (p : ℤ) ^ 2 * u.2.2)) ?_ ?_ ?_ ?_
        · intro u hu
          obtain ⟨hsq, ha, hb, hc⟩ := mem_A3Tuples.mp hu
          refine Finset.mem_filter.mpr ⟨mem_A3Tuples.mpr ⟨?_, ?_, ?_, ?_⟩, ⟨u.1, rfl⟩, ⟨u.2.1, rfl⟩, ⟨u.2.2, rfl⟩⟩
          · push_cast; linear_combination (p : ℤ) ^ 4 * hsq
          · rw [Int.mul_emod, hp2_mod4, one_mul, Int.emod_emod, ha]
          · rw [Int.mul_emod, show ((p : ℤ) ^ 2) % 2 = 1 by omega, one_mul, Int.emod_emod, hb]
          · rw [Int.mul_emod, hp2_mod4, one_mul, Int.emod_emod, hc]
        · intro u1 _ u2 _ h
          simp only [Prod.mk.injEq] at h
          have hp2ne : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
          rcases u1 with ⟨a1, b1, c1⟩; rcases u2 with ⟨a2, b2, c2⟩
          exact Prod.ext (mul_left_cancel₀ hp2ne h.1)
            (Prod.ext (mul_left_cancel₀ hp2ne h.2.1) (mul_left_cancel₀ hp2ne h.2.2))
        · intro w' hw'
          obtain ⟨hwA, ⟨u1, hu1⟩, ⟨u2, hu2⟩, ⟨u3, hu3⟩⟩ := Finset.mem_filter.mp hw'
          obtain ⟨hsq, ha, hb, hc⟩ := mem_A3Tuples.mp hwA
          rw [hu1, hu2, hu3] at hsq
          rw [hu1] at ha; rw [hu2] at hb; rw [hu3] at hc
          have hsq_u : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 = (m : ℤ) := by
            have hp4ne : (p : ℤ) ^ 4 ≠ 0 := pow_ne_zero 4 (Nat.cast_ne_zero.mpr hp.ne_zero)
            apply mul_left_cancel₀ hp4ne
            push_cast at hsq; linear_combination hsq
          have hua : u1 % 4 = 2 := by rwa [Int.mul_emod, hp2_mod4, one_mul, Int.emod_emod] at ha
          have hub : u2 % 2 = 1 := by rwa [Int.mul_emod, show ((p : ℤ) ^ 2) % 2 = 1 by omega, one_mul, Int.emod_emod] at hb
          have huc : u3 % 4 = 0 := by rwa [Int.mul_emod, hp2_mod4, one_mul, Int.emod_emod] at hc
          exact ⟨(u1, u2, u3), mem_A3Tuples.mpr ⟨hsq_u, hua, hub, huc⟩, by ext <;> simp [hu1, hu2, hu3]⟩
        · intro u _; simp only [P3]; ring
      rw [hbij, ← Finset.mul_sum]
      change 8 * ((p : ℤ) + 1 - K) * (p : ℤ) ^ 12 * sA3 (n / p ^ 2) = 0
      rw [h2 hpn, mul_zero]
    · apply Finset.sum_eq_zero
      intro w' hw'
      obtain ⟨hwA, ⟨u1, hu1⟩, ⟨u2, hu2⟩, ⟨u3, hu3⟩⟩ := Finset.mem_filter.mp hw'
      have hsq := (mem_A3Tuples.mp hwA).1
      rw [hu1, hu2, hu3] at hsq
      have hdiv : (p : ℤ) ^ 2 ∣ (n : ℤ) := by
        refine ⟨u1 ^ 2 + u2 ^ 2 + u3 ^ 2, ?_⟩
        have hp2ne : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
        apply mul_left_cancel₀ hp2ne
        push_cast at hsq; linear_combination -hsq
      exact absurd (Int.ofNat_dvd.mp (by simpa using hdiv)) hpn
  rw [hsum_p1, hsum_p2, add_zero, add_zero, ← Finset.mul_sum] at hsum_zero
  change 8 * sA3 (p ^ 2 * n) = 0 at hsum_zero
  omega

/-- Base case `sA3 429 = 0` via fast exact enumeration of `A3Tuples 429`! -/
lemma sA3_429 : sA3 429 = 0 := by
  let A429 : Finset ℤ := {-18, -14, -10, -6, -2, 2, 6, 10, 14, 18}
  let C429 : Finset ℤ := {-20, -16, -12, -8, -4, 0, 4, 8, 12, 16, 20}
  let S429 : Finset (ℤ × ℤ × ℤ) :=
    (A429 ×ˢ C429).biUnion fun ac =>
      let r := 429 - ac.1 ^ 2 - ac.2 ^ 2
      if 0 ≤ r then
        let b : ℤ := (r.natAbs.sqrt : ℤ)
        if b ^ 2 = r ∧ b % 2 = 1 then {(ac.1, b, ac.2), (ac.1, -b, ac.2)} else ∅
      else ∅
  have hEq : A3Tuples 429 = S429 := by
    ext ⟨a, b, c⟩
    rw [mem_A3Tuples]
    simp only [S429, Finset.mem_biUnion, Finset.mem_product]
    constructor
    · rintro ⟨hsq, ha, hb, hc⟩
      have hsq' : a ^ 2 + b ^ 2 + c ^ 2 = 429 := by exact_mod_cast hsq
      have ha_mem : a ∈ A429 := by
        have : -20 ≤ a ∧ a ≤ 20 := by
          have : a ^ 2 ≤ 429 := by nlinarith [sq_nonneg b, sq_nonneg c]
          constructor <;> nlinarith
        simp only [A429, Finset.mem_insert, Finset.mem_singleton]; omega
      have hc_mem : c ∈ C429 := by
        have : -20 ≤ c ∧ c ≤ 20 := by
          have : c ^ 2 ≤ 429 := by nlinarith [sq_nonneg a, sq_nonneg b]
          constructor <;> nlinarith
        simp only [C429, Finset.mem_insert, Finset.mem_singleton]; omega
      refine ⟨(a, c), ⟨ha_mem, hc_mem⟩, ?_⟩
      have hr : 429 - a ^ 2 - c ^ 2 = b ^ 2 := by linarith
      have hr0 : 0 ≤ 429 - a ^ 2 - c ^ 2 := by rw [hr]; exact sq_nonneg b
      dsimp only
      rw [if_pos hr0]
      have hsqrt : ((429 - a ^ 2 - c ^ 2).natAbs.sqrt : ℤ) = |b| := by
        rw [hr]
        have h1 : (b ^ 2).natAbs = b.natAbs * b.natAbs := by
          rw [sq, Int.natAbs_mul]
        rw [h1, Nat.sqrt_eq, Int.natCast_natAbs]
      rw [hsqrt, sq_abs]
      have habs_odd : |b| % 2 = 1 := by
        rcases le_or_gt 0 b with h | h
        · rw [abs_of_nonneg h]; exact hb
        · rw [abs_of_neg h]; omega
      rw [if_pos ⟨hr.symm, habs_odd⟩]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and, and_true]
      rcases le_or_gt 0 b with h | h
      · left; exact (abs_of_nonneg h).symm
      · right; rw [abs_of_neg h, neg_neg]
    · rintro ⟨⟨a', c'⟩, ⟨ha_mem, hc_mem⟩, hmem⟩
      dsimp only at hmem
      split_ifs at hmem with hr0 hcond
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
        have ha4 : a' % 4 = 2 := by
          simp only [A429, Finset.mem_insert, Finset.mem_singleton] at ha_mem
          rcases ha_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hc4 : c' % 4 = 0 := by
          simp only [C429, Finset.mem_insert, Finset.mem_singleton] at hc_mem
          rcases hc_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨by change _ = (429 : ℤ); linarith [hcond.1], ha4, hcond.2, hc4⟩
        · exact ⟨by change _ = (429 : ℤ); linear_combination hcond.1, ha4, by omega, hc4⟩
      · simp at hmem
      · simp at hmem
  unfold sA3
  rw [hEq]
  decide +kernel

/-- **Main Part 1 Theorem**: `sA3 (429 * (2 * m + 1) ^ 2) = 0` for EVERY `m : ℕ`! -/
theorem sA3_429_odd_sq (m : ℕ) : sA3 (429 * (2 * m + 1) ^ 2) = 0 := by
  have hall : ∀ M : ℕ, Odd M → sA3 (429 * M ^ 2) = 0 := by
    intro M
    induction M using Nat.strong_induction_on with
    | _ M ih =>
      intro hM
      by_cases hM1 : M = 1
      · subst hM1; simpa using sA3_429
      · set p := M.minFac
        have hp : p.Prime := Nat.minFac_prime hM1
        have hp2 : p ≠ 2 := by
          intro h2; have hdvd : 2 ∣ M := h2 ▸ Nat.minFac_dvd M
          obtain ⟨k, rfl⟩ := hM; omega
        obtain ⟨k, hMk⟩ := Nat.minFac_dvd M
        have hk_odd : Odd k := (Nat.odd_mul.mp (hMk ▸ hM)).2
        have hk_pos : 0 < k := by obtain ⟨j, rfl⟩ := hk_odd; omega
        have hk_lt : k < M := by have := hp.two_le; nlinarith
        have hrew : 429 * M ^ 2 = p ^ 2 * (429 * k ^ 2) := by rw [hMk]; ring
        rw [hrew]
        apply sA3_mul_prime_sq_zero hp hp2 (by positivity) (ih k hk_lt hk_odd)
        intro hdvd
        -- Since `429 = 3 * 11 * 13` is squarefree, `p^2 ∣ 429 * k^2` implies `p ∣ k`!
        have hpk : p ∣ k := by
          by_contra hnpk
          have hcop : Nat.Coprime (p ^ 2) (k ^ 2) := (hp.coprime_iff_not_dvd.mpr hnpk).pow 2 2
          have hp2_429 : p ^ 2 ∣ 429 := hcop.dvd_of_dvd_mul_right hdvd
          have hp_le : p ≤ 21 := by
            have := Nat.le_of_dvd (by decide : 0 < 429) hp2_429
            nlinarith
          interval_cases p <;> omega
        obtain ⟨k', rfl⟩ := hpk
        have hk'_odd : Odd k' := (Nat.odd_mul.mp hk_odd).2
        have hk'_lt : k' < M := by
          have := hp.two_le; have : 0 < k' := by obtain ⟨j, rfl⟩ := hk'_odd; omega
          nlinarith
        have hdiv : 429 * (p * k') ^ 2 / p ^ 2 = 429 * k' ^ 2 := by
          rw [show 429 * (p * k') ^ 2 = p ^ 2 * (429 * k' ^ 2) by ring,
            Nat.mul_div_cancel_left _ (pow_pos hp.pos 2)]
        rw [hdiv]
        exact ih k' hk'_lt hk'_odd
  exact hall (2 * m + 1) ⟨m, rfl⟩

end OeisA322043Part1

namespace OeisA322043Part2

open Finset PowerSeries

noncomputable section

private lemma coeff_zsmul' (n : ℕ) (c : ℤ) (f : PowerSeries ℤ) :
    coeff n (c • f) = c * coeff n f := by
  rw [map_smul, smul_eq_mul]

private lemma coeff_zero_mul (f g : PowerSeries ℤ) :
    coeff 0 (f * g) = coeff 0 f * coeff 0 g := by
  rw [PowerSeries.coeff_mul]; simp

private lemma coeff_zero_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℤ) :
    coeff 0 (∏ i ∈ s, f i) = ∏ i ∈ s, coeff 0 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, coeff_zero_mul, ih]

private lemma coeff_zero_pow (f : PowerSeries ℤ) (k : ℕ) :
    coeff 0 (f ^ k) = coeff 0 f ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, coeff_zero_mul, ih]

private lemma mem_antidiag {n : ℕ} {p : ℕ × ℕ} :
    p ∈ Finset.HasAntidiagonal.antidiagonal n ↔ p.1 + p.2 = n :=
  Finset.HasAntidiagonal.mem_antidiagonal

/-! ### Section 2A: Derivation `D`, `substPow`, and Log-Derivative of Finite Products -/

def D (f : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (n : ℤ) * coeff n f

@[simp] lemma coeff_D (n : ℕ) (f : PowerSeries ℤ) : coeff n (D f) = (n : ℤ) * coeff n f := by
  simp [D]

lemma D_add (f g : PowerSeries ℤ) : D (f + g) = D f + D g := by
  ext n; simp [mul_add]

lemma D_sub (f g : PowerSeries ℤ) : D (f - g) = D f - D g := by
  ext n; simp [mul_sub]

lemma D_neg (f : PowerSeries ℤ) : D (-f) = -D f := by
  ext n; simp

lemma D_C (c : ℤ) : D (C c) = 0 := by
  ext n; rw [coeff_D, coeff_C]; cases n <;> simp

lemma D_one : D 1 = 0 := by
  simpa using D_C 1

lemma D_smul (c : ℤ) (f : PowerSeries ℤ) : D (c • f) = c • D f := by
  ext n; simp only [coeff_D, coeff_zsmul']; ring

lemma D_X_pow (m : ℕ) : D ((X : PowerSeries ℤ) ^ m) = (m : ℤ) • X ^ m := by
  ext n
  simp only [coeff_D, coeff_X_pow, coeff_zsmul']
  split_ifs with h
  · subst h; ring
  · ring

lemma D_mul (f g : PowerSeries ℤ) : D (f * g) = D f * g + f * D g := by
  ext n
  simp only [coeff_D, map_add, coeff_mul, coeff_D, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum : (p.1 : ℤ) + (p.2 : ℤ) = (n : ℤ) := by
    exact_mod_cast (mem_antidiag.mp hp)
  rw [← hsum]; ring

lemma D_pow (f : PowerSeries ℤ) : ∀ k : ℕ, D (f ^ (k + 1)) = ((k + 1 : ℕ) : ℤ) • (f ^ k * D f)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, D_mul, D_pow f k]
    push_cast
    simp only [zsmul_eq_mul, Int.cast_add, Int.cast_natCast, Int.cast_one]
    ring

lemma D_prod_logDeriv {ι : Type*} (s : Finset ι) (f L : ι → PowerSeries ℤ)
    (h : ∀ i ∈ s, D (f i) = f i * L i) :
    D (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, L i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, D_mul,
      h a (Finset.mem_insert_self a s),
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]
    ring

/-- Log-derivative of `(1 - C c * X ^ a)` for `a ≥ 1`. -/
def logFactor (a : ℕ) (c : ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n ≠ 0 ∧ a ∣ n then -(a : ℤ) * c ^ (n / a) else 0

lemma D_one_sub_C_X_pow {a : ℕ} (ha : 0 < a) (c : ℤ) :
    D ((1 : PowerSeries ℤ) - C c * X ^ a) =
      ((1 : PowerSeries ℤ) - C c * X ^ a) * logFactor a c := by
  ext n
  have hCsmul : C c * (X : PowerSeries ℤ) ^ a = c • X ^ a := by
    ext k; simp only [coeff_C_mul, coeff_zsmul']
  rw [D_sub, D_one, zero_sub, hCsmul, D_smul, D_X_pow, sub_mul, one_mul,
    map_neg, coeff_zsmul', coeff_zsmul', map_sub, ← hCsmul,
    show C c * (X : PowerSeries ℤ) ^ a * logFactor a c = (C c * logFactor a c) * X ^ a by ring,
    coeff_mul_X_pow', coeff_C_mul]
  simp only [coeff_X_pow, logFactor, coeff_mk]
  by_cases hn0 : n = 0
  · rcases hn0 with rfl
    have ha0 : a ≠ 0 := ha.ne'
    simp [ha0.symm, Nat.not_le.mpr ha]
  · by_cases hna : n = a
    · rw [hna]
      have hdiv : a / a = 1 := Nat.div_self ha
      have hge : a ≤ a := le_refl a
      simp [ha.ne', dvd_refl, hdiv, hge]
      ring
    · rw [if_neg hna]
      by_cases hle : a ≤ n
      · rw [if_pos hle]
        have hsub0 : n - a ≠ 0 := by omega
        by_cases hdvd : a ∣ n
        · obtain ⟨q, hq⟩ := hdvd
          have hq2 : 2 ≤ q := by
            rcases q with _ | _ | q'
            · simp at hq; omega
            · simp at hq; exact absurd hq hna
            · omega
          have hdvd' : a ∣ n - a := ⟨q - 1, by
            rw [hq, Nat.mul_sub_left_distrib, mul_one]⟩
          have hdiv1 : n / a = q := by rw [hq, Nat.mul_div_cancel_left q ha]
          have hdiv2 : (n - a) / a = q - 1 := by
            rw [hq, show a * q - a = a * (q - 1) by rw [Nat.mul_sub_left_distrib, mul_one],
              Nat.mul_div_cancel_left _ ha]
          rw [if_pos ⟨hn0, ⟨q, hq⟩⟩, if_pos ⟨hsub0, hdvd'⟩, hdiv1, hdiv2]
          have hpow : c ^ q = c * c ^ (q - 1) := by
            conv_lhs => rw [show q = (q - 1) + 1 by omega]
            rw [pow_succ']
          rw [hpow]; ring
        · have hndvd' : ¬ a ∣ n - a := by
            intro ⟨q, hq⟩
            exact hdvd ⟨q + 1, by rw [mul_add, mul_one, ← hq]; omega⟩
          rw [if_neg (fun h => hdvd h.2), if_neg (fun h => hndvd' h.2)]; ring
      · rw [if_neg hle]
        have hndvd : ¬ a ∣ n := by
          intro ⟨q, hq⟩
          rcases q with _ | q'
          · simp at hq; omega
          · rw [Nat.mul_succ] at hq; omega
        rw [if_neg (fun h => hndvd h.2)]; ring

/-- Substitution `X ↦ X ^ a` for `a ≥ 1`. -/
def substPow (a : ℕ) (f : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if a ∣ n then coeff (n / a) f else 0

lemma coeff_substPow (a n : ℕ) (f : PowerSeries ℤ) :
    coeff n (substPow a f) = if a ∣ n then coeff (n / a) f else 0 := by
  simp [substPow]

lemma substPow_one (a : ℕ) : substPow a 1 = 1 := by
  ext n; rw [coeff_substPow]; simp only [coeff_one]
  by_cases h0 : n = 0
  · subst h0; simp
  · rw [if_neg h0]
    split_ifs with hdvd hdiv
    · exfalso
      obtain ⟨q, rfl⟩ := hdvd
      rcases a with _ | a'
      · simp at h0
      · rw [Nat.mul_div_cancel_left _ (Nat.succ_pos _)] at hdiv
        subst hdiv; simp at h0
    · rfl
    · rfl

lemma substPow_add (a : ℕ) (f g : PowerSeries ℤ) :
    substPow a (f + g) = substPow a f + substPow a g := by
  ext n; simp [coeff_substPow]; split_ifs <;> simp

lemma substPow_sub (a : ℕ) (f g : PowerSeries ℤ) :
    substPow a (f - g) = substPow a f - substPow a g := by
  ext n; simp [coeff_substPow]; split_ifs <;> simp

lemma substPow_smul (a : ℕ) (c : ℤ) (f : PowerSeries ℤ) :
    substPow a (c • f) = c • substPow a f := by
  ext n; simp only [coeff_substPow, coeff_zsmul']; split_ifs <;> ring

lemma substPow_X_pow {a : ℕ} (ha : 0 < a) (m : ℕ) :
    substPow a ((X : PowerSeries ℤ) ^ m) = X ^ (a * m) := by
  ext n
  rw [coeff_substPow]; simp only [coeff_X_pow]
  by_cases h : n = a * m
  · subst h; rw [if_pos ⟨m, rfl⟩, Nat.mul_div_cancel_left m ha, if_pos rfl, if_pos rfl]
  · rw [if_neg h]
    split_ifs with hdvd hdiv
    · exfalso; apply h
      obtain ⟨q, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left q ha] at hdiv; rw [hdiv]
    · rfl
    · rfl

lemma substPow_mul {a : ℕ} (ha : 0 < a) (f g : PowerSeries ℤ) :
    substPow a (f * g) = substPow a f * substPow a g := by
  ext n
  rw [PowerSeries.coeff_mul, coeff_substPow]
  by_cases hdvd : a ∣ n
  · obtain ⟨m, rfl⟩ := hdvd
    rw [if_pos ⟨m, rfl⟩, Nat.mul_div_cancel_left m ha, PowerSeries.coeff_mul]
    symm
    rw [← Finset.sum_filter_of_ne (p := fun p : ℕ × ℕ => a ∣ p.1 ∧ a ∣ p.2)]
    · refine Finset.sum_bij (fun p _ => (p.1 / a, p.2 / a)) ?_ ?_ ?_ ?_
      · rintro ⟨x, y⟩ hp
        obtain ⟨hanti, hx, hy⟩ := Finset.mem_filter.mp hp
        rw [mem_antidiag] at hanti ⊢
        obtain ⟨qx, rfl⟩ := hx; obtain ⟨qy, rfl⟩ := hy
        rw [Nat.mul_div_cancel_left _ ha, Nat.mul_div_cancel_left _ ha]
        have : a * (qx + qy) = a * m := by linarith
        exact mul_left_cancel₀ ha.ne' this
      · rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
        obtain ⟨_, ⟨qx1, rfl⟩, ⟨qy1, rfl⟩⟩ := Finset.mem_filter.mp h1
        obtain ⟨_, ⟨qx2, rfl⟩, ⟨qy2, rfl⟩⟩ := Finset.mem_filter.mp h2
        simp only [Nat.mul_div_cancel_left _ ha, Prod.mk.injEq] at heq
        simp [heq.1, heq.2]
      · rintro ⟨qx, qy⟩ hq
        rw [mem_antidiag] at hq
        dsimp only at hq
        refine ⟨(a * qx, a * qy),
          Finset.mem_filter.mpr ⟨mem_antidiag.mpr (by dsimp only; rw [← mul_add, hq]), ⟨qx, rfl⟩, ⟨qy, rfl⟩⟩,
          by simp [Nat.mul_div_cancel_left _ ha]⟩
      · rintro ⟨x, y⟩ hp
        obtain ⟨_, hx, hy⟩ := Finset.mem_filter.mp hp
        simp [coeff_substPow, hx, hy]
    · rintro ⟨x, y⟩ _ hne
      simp only [coeff_substPow] at hne
      by_contra hnot; push Not at hnot
      by_cases hx : a ∣ x
      · rw [if_neg (hnot hx), mul_zero] at hne; exact hne rfl
      · rw [if_neg hx, zero_mul] at hne; exact hne rfl
  · rw [if_neg hdvd]
    symm
    apply Finset.sum_eq_zero
    rintro ⟨x, y⟩ hxy
    rw [mem_antidiag] at hxy
    simp only [coeff_substPow]
    by_cases hx : a ∣ x
    · have hy : ¬ a ∣ y := fun hy => hdvd (hxy ▸ dvd_add hx hy)
      rw [if_neg hy, mul_zero]
    · rw [if_neg hx, zero_mul]

lemma substPow_pow {a : ℕ} (ha : 0 < a) (f : PowerSeries ℤ) :
    ∀ k : ℕ, substPow a (f ^ k) = (substPow a f) ^ k
  | 0 => by simp [substPow_one]
  | k + 1 => by rw [pow_succ, pow_succ, substPow_mul ha, substPow_pow ha f k]

lemma substPow_prod {ι : Type*} {a : ℕ} (ha : 0 < a) (s : Finset ι) (f : ι → PowerSeries ℤ) :
    substPow a (∏ i ∈ s, f i) = ∏ i ∈ s, substPow a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [substPow_one]
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, substPow_mul ha, ih]

/-! ### Section 2B: Finite-Product Jacobi Triple Product via Direct `N`-Induction -/

/-- `Qprod M = ∏_{j=0}^{M-1} (1 - X^(2j+2)) = ∏_{j=1}^M (1 - X^(2j))`. -/
def Qprod (M : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range M, ((1 : PowerSeries ℤ) - X ^ (2 * j + 2))

lemma Qprod_zero : Qprod 0 = 1 := by simp [Qprod]

lemma Qprod_succ (M : ℕ) : Qprod (M + 1) = Qprod M * ((1 : PowerSeries ℤ) - X ^ (2 * M + 2)) := by
  simp [Qprod, Finset.prod_range_succ]

lemma coeff_zero_Qprod (M : ℕ) : coeff 0 (Qprod M) = 1 := by
  induction M with
  | zero => simp [Qprod]
  | succ M ih =>
    rw [Qprod_succ, coeff_zero_mul, ih, one_mul, map_sub, coeff_zero_one, coeff_X_pow]
    simp

/-- Helper: multiplying by `1 - c * X^a` (`a > K`) preserves coefficients `≤ K`. -/
lemma coeff_mul_one_sub_C_X_pow_of_lt {k a : ℕ} (h : k < a) (c : ℤ) (f : PowerSeries ℤ) :
    coeff k (f * ((1 : PowerSeries ℤ) - C c * X ^ a)) = coeff k f := by
  rw [mul_sub, mul_one, map_sub,
    show f * (C c * X ^ a) = (C c * f) * X ^ a by ring,
    coeff_mul_X_pow', if_neg (by omega), sub_zero]

lemma coeff_mul_one_sub_X_pow_of_lt {k a : ℕ} (h : k < a) (f : PowerSeries ℤ) :
    coeff k (f * ((1 : PowerSeries ℤ) - X ^ a)) = coeff k f := by
  have := coeff_mul_one_sub_C_X_pow_of_lt h 1 f
  simpa using this

lemma coeff_mul_one_add_X_pow_of_lt {k a : ℕ} (h : k < a) (f : PowerSeries ℤ) :
    coeff k (f * ((1 : PowerSeries ℤ) + X ^ a)) = coeff k f := by
  have := coeff_mul_one_sub_C_X_pow_of_lt h (-1) f
  simpa [sub_eq_add_neg] using this

/-- Cancellation of a series with constant term `1` modulo `X^(K+1)`. -/
lemma coeff_eq_of_mul_eq_mod {K : ℕ} {u f g : PowerSeries ℤ} (hu : coeff 0 u = 1)
    (h : ∀ k ≤ K, coeff k (u * f) = coeff k (u * g)) :
    ∀ k ≤ K, coeff k f = coeff k g := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hmul := h k hk
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hmul
    have hsplit : ∀ h' : PowerSeries ℤ,
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, coeff p.1 u * coeff p.2 h') =
          coeff k h' + ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (0, k), coeff p.1 u * coeff p.2 h' := by
      intro h'
      have h0k : (0, k) ∈ Finset.HasAntidiagonal.antidiagonal k := mem_antidiag.mpr (zero_add k)
      rw [← Finset.add_sum_erase _ _ h0k, hu, one_mul]
    rw [hsplit f, hsplit g] at hmul
    have hrest : (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (0, k), coeff p.1 u * coeff p.2 f) =
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (0, k), coeff p.1 u * coeff p.2 g := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hne := (Finset.mem_erase.mp hp).1
      have hsum := mem_antidiag.mp (Finset.mem_erase.mp hp).2
      have hp2_lt : p.2 < k := by
        by_contra hge
        have hp2_eq : p.2 = k := by omega
        have hp1_eq : p.1 = 0 := by omega
        exact hne (Prod.ext hp1_eq hp2_eq)
      rw [ih p.2 hp2_lt (by omega)]
    linarith

lemma mul_left_cancel_of_coeff_zero_one {u f g : PowerSeries ℤ} (hu : coeff 0 u = 1)
    (h : u * f = u * g) : f = g := by
  ext k
  exact coeff_eq_of_mul_eq_mod hu (fun m _ => congrArg (coeff m) h) k (le_refl k)

/-- Recursive coefficients `cJ N n` of `∏_{k=0}^{N-1} (1 + z X^(2k+1))(1 + z⁻¹ X^(2k+1))`. -/
def cJ : ℕ → ℤ → PowerSeries ℤ
  | 0, n => if n = 0 then 1 else 0
  | N + 1, n =>
      ((1 : PowerSeries ℤ) + X ^ (4 * N + 2)) * cJ N n +
      X ^ (2 * N + 1) * (cJ N (n - 1) + cJ N (n + 1))

lemma cJ_neg : ∀ (N : ℕ) (n : ℤ), cJ N (-n) = cJ N n
  | 0, n => by simp [cJ]
  | N + 1, n => by
    simp only [cJ]
    have h1 : -n - 1 = -(n + 1) := by ring
    have h2 : -n + 1 = -(n - 1) := by ring
    rw [h1, h2, cJ_neg N n, cJ_neg N (n + 1), cJ_neg N (n - 1)]
    ring

lemma cJ_eq_zero_of_gt : ∀ (N : ℕ) (n : ℤ), (N : ℤ) < |n| → cJ N n = 0
  | 0, n, h => by
    simp only [cJ, Nat.cast_zero, abs_pos] at h ⊢
    rw [if_neg h]
  | N + 1, n, h => by
    simp only [cJ]
    have h1 : (N : ℤ) < |n| := by push_cast at h; omega
    have h2 : (N : ℤ) < |n - 1| := by
      push_cast at h
      rcases le_or_gt 1 n with hn | hn
      · rw [abs_of_nonneg (by omega)] at h; rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_neg (by omega)]; rcases le_or_gt 0 n with h0 | h0
        · rw [abs_of_nonneg h0] at h; omega
        · rw [abs_of_neg h0] at h; omega
    have h3 : (N : ℤ) < |n + 1| := by
      push_cast at h
      rcases le_or_gt (-1) n with hn | hn
      · rw [abs_of_nonneg (by omega)]; rcases le_or_gt 0 n with h0 | h0
        · rw [abs_of_nonneg h0] at h; omega
        · rw [abs_of_neg h0] at h; omega
      · rw [abs_of_neg (by omega)] at h; rw [abs_of_neg (by omega)]; omega
    rw [cJ_eq_zero_of_gt N n h1, cJ_eq_zero_of_gt N (n - 1) h2, cJ_eq_zero_of_gt N (n + 1) h3]
    simp

/-- **Core Jacobi Triple Product Identity** (Gaussian q-binomial closed form by 1-line `ring` induction!):
`Qprod (N - n) * Qprod (N + n) * cJ N n = X ^ (n ^ 2) * Qprod (2 * N)` for all `0 ≤ n ≤ N`! -/
theorem Qprod_mul_cJ (N : ℕ) : ∀ (n : ℕ), n ≤ N →
    Qprod (N - n) * Qprod (N + n) * cJ N (n : ℤ) = X ^ (n ^ 2) * Qprod (2 * N) := by
  induction N with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this; simp [Qprod, cJ]
  | succ N ih =>
    intro n hn
    by_cases hn_top : n = N + 1
    · subst hn_top
      simp only [Nat.sub_self, Qprod_zero, one_mul, cJ]
      have hgt0 : (N : ℤ) < |((N + 1 : ℕ) : ℤ)| := by rw [abs_of_nonneg (by positivity)]; omega
      have hgt1 : (N : ℤ) < |((N + 1 : ℕ) : ℤ) + 1| := by rw [abs_of_nonneg (by positivity)]; omega
      rw [cJ_eq_zero_of_gt N _ hgt0, cJ_eq_zero_of_gt N _ hgt1, mul_zero, zero_add, add_zero]
      have hsub : ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) := by push_cast; ring
      rw [hsub]
      have ihN := ih N (le_refl N)
      simp only [Nat.sub_self, Qprod_zero, one_mul] at ihN
      have h2N : N + 1 + (N + 1) = 2 * (N + 1) := by omega
      have hQ2 : Qprod (2 * (N + 1)) = Qprod (2 * N) * ((1 - X ^ (4 * N + 2)) * (1 - X ^ (4 * N + 4))) := by
        rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Qprod_succ, Qprod_succ]
        have e1 : 2 * (2 * N) + 2 = 4 * N + 2 := by omega
        have e2 : 2 * (2 * N + 1) + 2 = 4 * N + 4 := by omega
        rw [e1, e2]; ring
      rw [show N + N = 2 * N by omega] at ihN
      rw [h2N, hQ2]
      calc Qprod (2 * N) * ((1 - X ^ (4 * N + 2)) * (1 - X ^ (4 * N + 4))) * (X ^ (2 * N + 1) * cJ N (N : ℤ))
          = ((1 - X ^ (4 * N + 2)) * (1 - X ^ (4 * N + 4))) * X ^ (2 * N + 1) * (Qprod (2 * N) * cJ N (N : ℤ)) := by ring
        _ = ((1 - X ^ (4 * N + 2)) * (1 - X ^ (4 * N + 4))) * X ^ (2 * N + 1) * (X ^ (N ^ 2) * Qprod (2 * N)) := by rw [ihN]
        _ = X ^ ((N + 1) ^ 2) * (Qprod (2 * N) * ((1 - X ^ (4 * N + 2)) * (1 - X ^ (4 * N + 4)))) := by
            rw [show (N + 1) ^ 2 = (2 * N + 1) + N ^ 2 by ring, pow_add]; ring
    · have hnN : n ≤ N := by omega
      have hQ2 : Qprod (2 * (N + 1)) = Qprod (2 * N) * ((1 - X ^ (4 * N + 2)) * (1 - X ^ (4 * N + 4))) := by
        rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Qprod_succ, Qprod_succ]
        have e1 : 2 * (2 * N) + 2 = 4 * N + 2 := by omega
        have e2 : 2 * (2 * N + 1) + 2 = 4 * N + 4 := by omega
        rw [e1, e2]; ring
      set u : PowerSeries ℤ := X ^ (2 * (N - n))
      set v : PowerSeries ℤ := X ^ (2 * n)
      set w : PowerSeries ℤ := X ^ 2
      have h_uw : X ^ (2 * (N - n) + 2) = u * w := by rw [pow_add]
      have h_uv2w : X ^ (2 * (N + n) + 2) = u * v ^ 2 * w := by
        rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
      have h_uv2 : X ^ (2 * (N + n)) = u * v ^ 2 := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have h_u2v2w : X ^ (4 * N + 2) = u ^ 2 * v ^ 2 * w := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
      have h_u2v2w2 : X ^ (4 * N + 4) = u ^ 2 * v ^ 2 * w ^ 2 := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
      have hQ_sub : Qprod (N + 1 - n) = Qprod (N - n) * (1 - u * w) := by
        rw [show N + 1 - n = (N - n) + 1 by omega, Qprod_succ, h_uw]
      have hQ_add : Qprod (N + 1 + n) = Qprod (N + n) * (1 - u * v ^ 2 * w) := by
        rw [show N + 1 + n = (N + n) + 1 by omega, Qprod_succ, h_uv2w]
      have ih0 := ih n hnN
      have hT1 : Qprod (N + 1 - n) * Qprod (N + 1 + n) * (((1 : PowerSeries ℤ) + X ^ (4 * N + 2)) * cJ N (n : ℤ)) =
          ((1 + u ^ 2 * v ^ 2 * w) * (1 - u * w) * (1 - u * v ^ 2 * w)) * (X ^ (n ^ 2) * Qprod (2 * N)) := by
        rw [hQ_sub, hQ_add, h_u2v2w]
        calc Qprod (N - n) * (1 - u * w) * (Qprod (N + n) * (1 - u * v ^ 2 * w)) * ((1 + u ^ 2 * v ^ 2 * w) * cJ N n)
            = ((1 + u ^ 2 * v ^ 2 * w) * (1 - u * w) * (1 - u * v ^ 2 * w)) * (Qprod (N - n) * Qprod (N + n) * cJ N n) := by ring
          _ = _ := by rw [ih0]
      have hT2 : Qprod (N + 1 - n) * Qprod (N + 1 + n) * (X ^ (2 * N + 1) * cJ N ((n : ℤ) - 1)) =
          (u * w * (1 - u * v ^ 2 * w) * (1 - u * v ^ 2)) * (X ^ (n ^ 2) * Qprod (2 * N)) := by
        rcases n with _ | n'
        · have hv1 : v = 1 := by simp [v]
          have hcm1 : cJ N ((0 : ℕ) - 1 : ℤ) = cJ N ((1 : ℕ) : ℤ) := by
            have : ((0 : ℕ) : ℤ) - 1 = -(1 : ℤ) := by norm_num
            rw [this, cJ_neg]; simp
          rw [hcm1]
          rcases N with _ | N'
          · simp [u, v, w, Qprod, cJ]
          · have ih1 := ih 1 (by omega)
            have hQ_sub' : Qprod (N' + 1 + 1 - 0) = Qprod (N' + 1 - 1) * ((1 - u) * (1 - u * w)) := by
              rw [show N' + 1 + 1 - 0 = (N' + 1) + 1 by omega, show N' + 1 - 1 = N' by omega,
                Qprod_succ, Qprod_succ]
              have e1 : 2 * N' + 2 = 2 * (N' + 1 - 0) := by omega
              have e2 : 2 * (N' + 1) + 2 = 2 * (N' + 1 - 0) + 2 := by omega
              rw [e1, e2, h_uw]; ring
            have hQ_add' : Qprod (N' + 1 + 1 + 0) = Qprod (N' + 1 + 1) := by rfl
            have h_exp : (X : PowerSeries ℤ) ^ (2 * (N' + 1) + 1) * X ^ (1 ^ 2) = u * w * X ^ (0 ^ 2) := by
              simp only [u, w, Nat.sub_zero, one_pow, zero_pow (by decide : 2 ≠ 0), pow_zero, mul_one]
              rw [← pow_add, ← pow_add]; congr 1
            rw [hQ_sub', hQ_add', hv1]
            calc Qprod (N' + 1 - 1) * ((1 - u) * (1 - u * w)) * Qprod (N' + 1 + 1) * (X ^ (2 * (N' + 1) + 1) * cJ (N' + 1) ((1 : ℕ) : ℤ))
                = ((1 - u * w) * (1 - u)) * X ^ (2 * (N' + 1) + 1) * (Qprod (N' + 1 - 1) * Qprod (N' + 1 + 1) * cJ (N' + 1) ((1 : ℕ) : ℤ)) := by ring
              _ = ((1 - u * w) * (1 - u)) * X ^ (2 * (N' + 1) + 1) * (X ^ (1 ^ 2) * Qprod (2 * (N' + 1))) := by rw [ih1]
              _ = ((1 - u * w) * (1 - u)) * (X ^ (2 * (N' + 1) + 1) * X ^ (1 ^ 2)) * Qprod (2 * (N' + 1)) := by ring
              _ = (u * w * (1 - u * 1 ^ 2 * w) * (1 - u * 1 ^ 2)) * (X ^ (0 ^ 2) * Qprod (2 * (N' + 1))) := by
                  rw [h_exp]; ring
        · have ih_m := ih n' (by omega)
          have hsub_eq : ((n' + 1 : ℕ) : ℤ) - 1 = (n' : ℤ) := by push_cast; ring
          rw [hsub_eq]
          have hQ_sub' : Qprod (N + 1 - (n' + 1)) = Qprod (N - n') := by congr 1; omega
          have hQ_add' : Qprod (N + 1 + (n' + 1)) = Qprod (N + n') * ((1 - u * v ^ 2) * (1 - u * v ^ 2 * w)) := by
            rw [show N + 1 + (n' + 1) = (N + n' + 1) + 1 by omega, Qprod_succ, Qprod_succ]
            have e1 : 2 * (N + n') + 2 = 2 * (N + (n' + 1)) := by omega
            have e2 : 2 * (N + n' + 1) + 2 = 2 * (N + (n' + 1)) + 2 := by omega
            rw [e1, e2, h_uv2, h_uv2w]; ring
          have h_exp : (X : PowerSeries ℤ) ^ (2 * N + 1) * X ^ (n' ^ 2) = u * w * X ^ ((n' + 1) ^ 2) := by
            simp only [u, w]
            rw [← pow_add, ← pow_add, ← pow_add]
            congr 1; zify [hnN]; ring
          rw [hQ_sub', hQ_add']
          calc Qprod (N - n') * (Qprod (N + n') * ((1 - u * v ^ 2) * (1 - u * v ^ 2 * w))) * (X ^ (2 * N + 1) * cJ N n')
              = ((1 - u * v ^ 2) * (1 - u * v ^ 2 * w)) * X ^ (2 * N + 1) * (Qprod (N - n') * Qprod (N + n') * cJ N n') := by ring
            _ = ((1 - u * v ^ 2) * (1 - u * v ^ 2 * w)) * X ^ (2 * N + 1) * (X ^ (n' ^ 2) * Qprod (2 * N)) := by rw [ih_m]
            _ = ((1 - u * v ^ 2) * (1 - u * v ^ 2 * w)) * (X ^ (2 * N + 1) * X ^ (n' ^ 2)) * Qprod (2 * N) := by ring
            _ = (u * w * (1 - u * v ^ 2 * w) * (1 - u * v ^ 2)) * (X ^ ((n' + 1) ^ 2) * Qprod (2 * N)) := by
                rw [h_exp]; ring
      have hT3 : Qprod (N + 1 - n) * Qprod (N + 1 + n) * (X ^ (2 * N + 1) * cJ N ((n : ℤ) + 1)) =
          (u * v ^ 2 * w * (1 - u * w) * (1 - u)) * (X ^ (n ^ 2) * Qprod (2 * N)) := by
        by_cases hn_eq : n = N
        · subst hn_eq
          have hu1 : u = 1 := by simp [u]
          have hgt : (n : ℤ) < |(n : ℤ) + 1| := by rw [abs_of_nonneg (by omega)]; omega
          rw [cJ_eq_zero_of_gt n _ hgt, hu1]; simp
        · have ih_p := ih (n + 1) (by omega)
          have hadd_eq : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [hadd_eq]
          have hQ_sub' : Qprod (N + 1 - n) = Qprod (N - (n + 1)) * ((1 - u) * (1 - u * w)) := by
            rw [show N + 1 - n = (N - (n + 1) + 1) + 1 by omega, Qprod_succ, Qprod_succ]
            have e1 : 2 * (N - (n + 1)) + 2 = 2 * (N - n) := by omega
            have e2 : 2 * (N - (n + 1) + 1) + 2 = 2 * (N - n) + 2 := by omega
            rw [e1, e2, h_uw]; ring
          have hQ_add' : Qprod (N + 1 + n) = Qprod (N + (n + 1)) := by congr 1; omega
          have h_exp : (X : PowerSeries ℤ) ^ (2 * N + 1) * X ^ ((n + 1) ^ 2) = u * v ^ 2 * w * X ^ (n ^ 2) := by
            simp only [u, v, w]
            rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
            congr 1; zify [hnN]; ring
          rw [hQ_sub', hQ_add']
          calc Qprod (N - (n + 1)) * ((1 - u) * (1 - u * w)) * Qprod (N + (n + 1)) * (X ^ (2 * N + 1) * cJ N ((n + 1 : ℕ) : ℤ))
              = ((1 - u) * (1 - u * w)) * X ^ (2 * N + 1) * (Qprod (N - (n + 1)) * Qprod (N + (n + 1)) * cJ N ((n + 1 : ℕ) : ℤ)) := by ring
            _ = ((1 - u) * (1 - u * w)) * X ^ (2 * N + 1) * (X ^ ((n + 1) ^ 2) * Qprod (2 * N)) := by rw [ih_p]
            _ = ((1 - u) * (1 - u * w)) * (X ^ (2 * N + 1) * X ^ ((n + 1) ^ 2)) * Qprod (2 * N) := by ring
            _ = (u * v ^ 2 * w * (1 - u * w) * (1 - u)) * (X ^ (n ^ 2) * Qprod (2 * N)) := by
                rw [h_exp]; ring
      rw [cJ, mul_add, mul_add, mul_add, hT1, hT2, hT3, hQ2, h_u2v2w, h_u2v2w2]
      ring

/-- Cancellation of `Qprod (N + n)` gives `Qprod (N - n) * cJ N n = X^(n^2) * ∏_{j=N+n}^{2N-1} (1 - X^(2j+2))`. -/
lemma Qprod_sub_mul_cJ {N n : ℕ} (hn : n ≤ N) :
    Qprod (N - n) * cJ N (n : ℤ) =
      X ^ (n ^ 2) * ∏ j ∈ Finset.Ico (N + n) (2 * N), ((1 : PowerSeries ℤ) - X ^ (2 * j + 2)) := by
  apply mul_left_cancel_of_coeff_zero_one (coeff_zero_Qprod (N + n))
  have hQsplit : Qprod (2 * N) = Qprod (N + n) * ∏ j ∈ Finset.Ico (N + n) (2 * N), ((1 : PowerSeries ℤ) - X ^ (2 * j + 2)) := by
    simp only [Qprod]
    rw [← Finset.prod_range_mul_prod_Ico _ (by omega : N + n ≤ 2 * N)]
  calc Qprod (N + n) * (Qprod (N - n) * cJ N n)
      = Qprod (N - n) * Qprod (N + n) * cJ N n := by ring
    _ = X ^ (n ^ 2) * Qprod (2 * N) := Qprod_mul_cJ N n hn
    _ = Qprod (N + n) * (X ^ (n ^ 2) * ∏ j ∈ Finset.Ico (N + n) (2 * N), (1 - X ^ (2 * j + 2))) := by
        rw [hQsplit]; ring

/-- Lower-degree vanishing of `cJ N n`: `coeff k (cJ N n) = 0` whenever `k < n.natAbs ^ 2`. -/
lemma coeff_cJ_eq_zero_of_lt {N : ℕ} {n : ℤ} {k : ℕ} (hk : k < n.natAbs ^ 2) :
    coeff k (cJ N n) = 0 := by
  by_cases hle : n.natAbs ≤ N
  · have hsym : cJ N n = cJ N (n.natAbs : ℤ) := by
      rcases le_or_gt 0 n with h | h
      · rw [Int.natAbs_of_nonneg h]
      · rw [← cJ_neg N n, Int.ofNat_natAbs_of_nonpos h.le]
    rw [hsym]
    have hmul := Qprod_sub_mul_cJ hle
    have h0 : ∀ m ≤ k, coeff m (Qprod (N - n.natAbs) * cJ N (n.natAbs : ℤ)) =
        coeff m (Qprod (N - n.natAbs) * 0) := by
      intro m hm
      rw [hmul, mul_zero, map_zero, mul_comm, coeff_mul_X_pow', if_neg (by omega)]
    exact coeff_eq_of_mul_eq_mod (coeff_zero_Qprod _) h0 k (le_refl k)
  · rw [cJ_eq_zero_of_gt N n (by rw [← Int.natCast_natAbs]; omega), map_zero]

/-- Congruence `Qprod K * cJ N n ≡ X^(n.natAbs^2)` for all `k ≤ M` when `2*K + 2 > M`, `N - n.natAbs ≥ K`, `2*(N + n.natAbs) + 2 > M`! -/
lemma coeff_Qprod_mul_cJ_eq {K N M : ℕ} {n : ℤ}
    (hK : M < 2 * K + 2) (hNn : K ≤ N - n.natAbs) (hle : n.natAbs ≤ N) :
    ∀ k ≤ M, coeff k (Qprod K * cJ N n) = coeff k ((X : PowerSeries ℤ) ^ (n.natAbs ^ 2)) := by
  have hsym : cJ N n = cJ N (n.natAbs : ℤ) := by
    rcases le_or_gt 0 n with h | h
    · rw [Int.natAbs_of_nonneg h]
    · rw [← cJ_neg N n, Int.ofNat_natAbs_of_nonpos h.le]
  rw [hsym]
  have hQsub : Qprod (N - n.natAbs) = Qprod K * ∏ j ∈ Finset.Ico K (N - n.natAbs), ((1 : PowerSeries ℤ) - X ^ (2 * j + 2)) := by
    simp only [Qprod]; rw [← Finset.prod_range_mul_prod_Ico _ hNn]
  have htail : ∀ (a b : ℕ) (f : PowerSeries ℤ) (k : ℕ), k < 2 * a + 2 →
      coeff k (f * ∏ j ∈ Finset.Ico a b, ((1 : PowerSeries ℤ) - X ^ (2 * j + 2))) = coeff k f := by
    intro a b f k hk
    induction b with
    | zero => simp
    | succ b ih =>
      by_cases hab : a ≤ b
      · rw [Finset.prod_Ico_succ_top hab, ← mul_assoc, coeff_mul_one_sub_X_pow_of_lt (by omega), ih]
      · rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty, mul_one]
  intro k hk
  have h1 := Qprod_sub_mul_cJ hle
  have hLHS : coeff k (Qprod (N - n.natAbs) * cJ N (n.natAbs : ℤ)) = coeff k (Qprod K * cJ N (n.natAbs : ℤ)) := by
    rw [hQsub, show Qprod K * (∏ j ∈ Finset.Ico K (N - n.natAbs), (1 - X ^ (2 * j + 2))) * cJ N (n.natAbs : ℤ) =
        (Qprod K * cJ N (n.natAbs : ℤ)) * ∏ j ∈ Finset.Ico K (N - n.natAbs), (1 - X ^ (2 * j + 2)) by ring]
    exact htail K (N - n.natAbs) _ k (by omega)
  have hRHS : coeff k (X ^ (n.natAbs ^ 2) * ∏ j ∈ Finset.Ico (N + n.natAbs) (2 * N), ((1 : PowerSeries ℤ) - X ^ (2 * j + 2))) =
      coeff k ((X : PowerSeries ℤ) ^ (n.natAbs ^ 2)) :=
    htail (N + n.natAbs) (2 * N) _ k (by omega)
  rw [← hLHS, h1, hRHS]

/-- Evaluation of `∑_{n=-N}^N ε^|n| • cJ N n` at `ε = ±1`. -/
lemma sum_cJ_sign (ε : ℤ) (hε : ε ^ 2 = 1) : ∀ N : ℕ,
    (∑ n ∈ Finset.Icc (-(N : ℤ)) N, (ε ^ n.natAbs) • cJ N n) =
      ∏ k ∈ Finset.range N, ((1 : PowerSeries ℤ) + ε • X ^ (2 * k + 1)) ^ 2
  | 0 => by simp [cJ]
  | N + 1 => by
    rw [Finset.prod_range_succ, ← sum_cJ_sign ε hε N]
    have hfac : ((1 : PowerSeries ℤ) + ε • X ^ (2 * N + 1)) ^ 2 =
        ((1 : PowerSeries ℤ) + X ^ (4 * N + 2)) + (2 * ε) • X ^ (2 * N + 1) := by
      have hsq : (ε • (X : PowerSeries ℤ) ^ (2 * N + 1)) ^ 2 = X ^ (4 * N + 2) := by
        rw [smul_pow, hε, one_smul, ← pow_mul]; congr 1; omega
      have hmid : 2 * (ε • (X : PowerSeries ℤ) ^ (2 * N + 1)) = (2 * ε) • X ^ (2 * N + 1) := by
        rw [mul_smul, zsmul_eq_mul]; norm_num
      linear_combination hsq + hmid
    rw [hfac, mul_add, Finset.sum_mul, Finset.sum_mul]
    have hexp : ∀ n : ℤ, (ε ^ n.natAbs) • cJ (N + 1) n =
        ((ε ^ n.natAbs) • cJ N n) * (1 + X ^ (4 * N + 2)) +
        ((ε ^ n.natAbs) • cJ N (n - 1)) * X ^ (2 * N + 1) +
        ((ε ^ n.natAbs) • cJ N (n + 1)) * X ^ (2 * N + 1) := by
      intro n; simp only [cJ, smul_add, smul_mul_assoc]; ring
    rw [Finset.sum_congr rfl (fun n _ => hexp n), Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsum0 : (∑ n ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ), (ε ^ n.natAbs • cJ N n) * (1 + X ^ (4 * N + 2))) =
        ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (ε ^ n.natAbs • cJ N n) * (1 + X ^ (4 * N + 2)) := by
      symm
      refine Finset.sum_subset (fun n hn => by simp only [Finset.mem_Icc] at hn ⊢; omega) ?_
      intro n hn hnot
      simp only [Finset.mem_Icc] at hn hnot
      rw [cJ_eq_zero_of_gt N n (by rcases le_or_gt 0 n with h | h <;> simp [abs_of_nonneg, abs_of_neg, *] <;> omega),
        smul_zero, zero_mul]
    have hpow_shift : ∀ m : ℤ, ε ^ (m + 1).natAbs = ε * ε ^ m.natAbs := by
      intro m
      have hparity : (m + 1).natAbs % 2 ≠ m.natAbs % 2 := by omega
      have hpow_mod : ∀ k : ℕ, ε ^ k = if k % 2 = 0 then 1 else ε := by
        intro k
        have hdiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
        conv_lhs => rw [hdiv]
        rw [pow_add, pow_mul, hε, one_pow, one_mul]
        rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h | h <;> simp [h]
      rw [hpow_mod, hpow_mod]
      split_ifs <;> try omega
      · rw [← sq, hε]
    have hsum1 : (∑ n ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ), (ε ^ n.natAbs • cJ N (n - 1)) * X ^ (2 * N + 1)) =
        ∑ m ∈ Finset.Icc (-(N : ℤ)) N, (ε ^ m.natAbs • cJ N m) * (ε • X ^ (2 * N + 1)) := by
      have hshift : (∑ n ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ), (ε ^ n.natAbs • cJ N (n - 1)) * X ^ (2 * N + 1)) =
          ∑ m ∈ Finset.Icc (-((N + 2 : ℕ) : ℤ)) N, (ε ^ (m + 1).natAbs • cJ N m) * X ^ (2 * N + 1) := by
        refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
        · intro n1 _ n2 _ h; omega
        · intro m hm; exact ⟨m + 1, by simp only [Finset.mem_Icc] at hm ⊢; omega, by ring⟩
        · intro n _; congr 2; rw [sub_add_cancel]
      rw [hshift]
      symm
      rw [← Finset.sum_subset (s₁ := Finset.Icc (-(N : ℤ)) N) (s₂ := Finset.Icc (-((N + 2 : ℕ) : ℤ)) N)
        (fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega)]
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [hpow_shift, mul_smul, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
      · intro m hm hnot
        simp only [Finset.mem_Icc] at hm hnot
        rw [cJ_eq_zero_of_gt N m (by rw [abs_of_neg (by omega)]; omega), smul_zero, zero_mul]
    have hsum2 : (∑ n ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ), (ε ^ n.natAbs • cJ N (n + 1)) * X ^ (2 * N + 1)) =
        ∑ m ∈ Finset.Icc (-(N : ℤ)) N, (ε ^ m.natAbs • cJ N m) * (ε • X ^ (2 * N + 1)) := by
      have hshift : (∑ n ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ), (ε ^ n.natAbs • cJ N (n + 1)) * X ^ (2 * N + 1)) =
          ∑ m ∈ Finset.Icc (-(N : ℤ)) (N + 2 : ℕ), (ε ^ (m - 1).natAbs • cJ N m) * X ^ (2 * N + 1) := by
        refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
        · intro n1 _ n2 _ h; omega
        · intro m hm; exact ⟨m - 1, by simp only [Finset.mem_Icc] at hm ⊢; omega, by ring⟩
        · intro n _; congr 2; rw [add_sub_cancel_right]
      rw [hshift]
      symm
      rw [← Finset.sum_subset (s₁ := Finset.Icc (-(N : ℤ)) N) (s₂ := Finset.Icc (-(N : ℤ)) (N + 2 : ℕ))
        (fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega)]
      · refine Finset.sum_congr rfl fun m _ => ?_
        have hps : ε ^ (m - 1).natAbs = ε * ε ^ m.natAbs := by
          have := hpow_shift (m - 1)
          rw [sub_add_cancel] at this
          have h := congrArg (ε * ·) this
          rw [← mul_assoc, ← sq, hε, one_mul] at h
          exact h.symm
        rw [hps, mul_smul, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
      · intro m hm hnot
        simp only [Finset.mem_Icc] at hm hnot
        rw [cJ_eq_zero_of_gt N m (by rw [abs_of_nonneg (by omega)]; omega), smul_zero, zero_mul]
    rw [hsum0, hsum1, hsum2, add_assoc, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun m _ => ?_
    ext k; simp only [map_add, mul_smul_comm, coeff_zsmul']; ring

/-- Evaluation of `∑_{n=-N}^N X^(n+N) * cJ N n` (at `z = X` shifted by `X^N`). -/
lemma sum_cJ_X : ∀ N : ℕ,
    (∑ n ∈ Finset.Icc (-(N : ℤ)) N, X ^ (n + (N : ℤ)).toNat * cJ N n) =
      X ^ N * ∏ k ∈ Finset.range N, ((1 : PowerSeries ℤ) + X ^ (2 * k + 2)) * ((1 : PowerSeries ℤ) + X ^ (2 * k))
  | 0 => by simp [cJ]
  | N + 1 => by
    rw [Finset.prod_range_succ, ← mul_assoc,
      show (X : PowerSeries ℤ) ^ (N + 1) * (∏ k ∈ Finset.range N, ((1 : PowerSeries ℤ) + X ^ (2 * k + 2)) * (1 + X ^ (2 * k))) =
        X * (X ^ N * ∏ k ∈ Finset.range N, ((1 : PowerSeries ℤ) + X ^ (2 * k + 2)) * (1 + X ^ (2 * k))) by
        rw [pow_succ']; ring,
      ← sum_cJ_X N]
    have hfac : (X : PowerSeries ℤ) * (((1 : PowerSeries ℤ) + X ^ (2 * N + 2)) * (1 + X ^ (2 * N))) =
        X * (1 + X ^ (4 * N + 2)) + X ^ (2 * N + 3) + X ^ (2 * N + 1) := by
      have e1 : (X : PowerSeries ℤ) * X ^ (2 * N + 2) = X ^ (2 * N + 3) := by rw [← pow_succ']
      have e2 : (X : PowerSeries ℤ) * X ^ (2 * N) = X ^ (2 * N + 1) := by rw [← pow_succ']
      have e3 : (X : PowerSeries ℤ) ^ (2 * N + 2) * X ^ (2 * N) = X ^ (4 * N + 2) := by rw [← pow_add]; congr 1; omega
      linear_combination e1 + e2 + X * e3
    rw [show ((X : PowerSeries ℤ) * ∑ n ∈ Finset.Icc (-(N : ℤ)) N, X ^ (n + (N : ℤ)).toNat * cJ N n) *
        (((1 : PowerSeries ℤ) + X ^ (2 * N + 2)) * (1 + X ^ (2 * N))) =
        (∑ n ∈ Finset.Icc (-(N : ℤ)) N, X ^ (n + (N : ℤ)).toNat * cJ N n) *
        (X * ((1 + X ^ (2 * N + 2)) * (1 + X ^ (2 * N)))) by ring,
      hfac, Finset.sum_mul]
    have hexp : ∀ n : ℤ, X ^ (n + ((N + 1 : ℕ) : ℤ)).toNat * cJ (N + 1) n =
        X ^ (n + ((N + 1 : ℕ) : ℤ)).toNat * (1 + X ^ (4 * N + 2)) * cJ N n +
        X ^ (n + ((N + 1 : ℕ) : ℤ)).toNat * X ^ (2 * N + 1) * cJ N (n - 1) +
        X ^ (n + ((N + 1 : ℕ) : ℤ)).toNat * X ^ (2 * N + 1) * cJ N (n + 1) := by
      intro n; simp only [cJ]; ring
    rw [Finset.sum_congr rfl (fun n _ => hexp n), Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsum0 : (∑ n ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ),
        X ^ (n + ((N + 1 : ℕ) : ℤ)).toNat * (1 + X ^ (4 * N + 2)) * cJ N n) =
        ∑ n ∈ Finset.Icc (-(N : ℤ)) N, X ^ (n + (N : ℤ)).toNat * cJ N n * (X * (1 + X ^ (4 * N + 2))) := by
      symm
      rw [← Finset.sum_subset (s₁ := Finset.Icc (-(N : ℤ)) N) (s₂ := Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ))
        (fun n hn => by simp only [Finset.mem_Icc] at hn ⊢; omega)]
      · refine Finset.sum_congr rfl fun n hn => ?_
        simp only [Finset.mem_Icc] at hn
        have he : (n + ((N + 1 : ℕ) : ℤ)).toNat = (n + (N : ℤ)).toNat + 1 := by omega
        rw [he, pow_succ]; ring
      · intro n hn hnot
        simp only [Finset.mem_Icc] at hn hnot
        rw [cJ_eq_zero_of_gt N n (by rcases le_or_gt 0 n with h | h <;> simp [abs_of_nonneg, abs_of_neg, *] <;> omega), mul_zero]
    have hsum1 : (∑ n ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ),
        X ^ (n + ((N + 1 : ℕ) : ℤ)).toNat * X ^ (2 * N + 1) * cJ N (n - 1)) =
        ∑ m ∈ Finset.Icc (-(N : ℤ)) N, X ^ (m + (N : ℤ)).toNat * cJ N m * X ^ (2 * N + 3) := by
      have hshift : (∑ n ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ),
          X ^ (n + ((N + 1 : ℕ) : ℤ)).toNat * X ^ (2 * N + 1) * cJ N (n - 1)) =
          ∑ m ∈ Finset.Icc (-((N + 2 : ℕ) : ℤ)) N,
            X ^ ((m + 1) + ((N + 1 : ℕ) : ℤ)).toNat * X ^ (2 * N + 1) * cJ N m := by
        refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
        · intro n1 _ n2 _ h; omega
        · intro m hm; exact ⟨m + 1, by simp only [Finset.mem_Icc] at hm ⊢; omega, by ring⟩
        · intro n _; congr 4; ring
      rw [hshift]; symm
      rw [← Finset.sum_subset (s₁ := Finset.Icc (-(N : ℤ)) N) (s₂ := Finset.Icc (-((N + 2 : ℕ) : ℤ)) N)
        (fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega)]
      · refine Finset.sum_congr rfl fun m hm => ?_
        simp only [Finset.mem_Icc] at hm
        have he : ((m + 1) + ((N + 1 : ℕ) : ℤ)).toNat = (m + (N : ℤ)).toNat + 2 := by omega
        rw [he, show (X : PowerSeries ℤ) ^ ((m + (N : ℤ)).toNat + 2) * X ^ (2 * N + 1) =
          X ^ (m + (N : ℤ)).toNat * X ^ (2 * N + 3) by
          rw [pow_add, mul_assoc, ← pow_add]; congr 2; omega]
        ring
      · intro m hm hnot
        simp only [Finset.mem_Icc] at hm hnot
        rw [cJ_eq_zero_of_gt N m (by rw [abs_of_neg (by omega)]; omega), mul_zero]
    have hsum2 : (∑ n ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ),
        X ^ (n + ((N + 1 : ℕ) : ℤ)).toNat * X ^ (2 * N + 1) * cJ N (n + 1)) =
        ∑ m ∈ Finset.Icc (-(N : ℤ)) N, X ^ (m + (N : ℤ)).toNat * cJ N m * X ^ (2 * N + 1) := by
      have hshift : (∑ n ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ),
          X ^ (n + ((N + 1 : ℕ) : ℤ)).toNat * X ^ (2 * N + 1) * cJ N (n + 1)) =
          ∑ m ∈ Finset.Icc (-(N : ℤ)) (N + 2 : ℕ),
            X ^ ((m - 1) + ((N + 1 : ℕ) : ℤ)).toNat * X ^ (2 * N + 1) * cJ N m := by
        refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
        · intro n1 _ n2 _ h; omega
        · intro m hm; exact ⟨m - 1, by simp only [Finset.mem_Icc] at hm ⊢; omega, by ring⟩
        · intro n _; congr 4; ring
      rw [hshift]; symm
      rw [← Finset.sum_subset (s₁ := Finset.Icc (-(N : ℤ)) N) (s₂ := Finset.Icc (-(N : ℤ)) (N + 2 : ℕ))
        (fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega)]
      · refine Finset.sum_congr rfl fun m hm => ?_
        simp only [Finset.mem_Icc] at hm
        have he : ((m - 1) + ((N + 1 : ℕ) : ℤ)).toNat = (m + (N : ℤ)).toNat := by omega
        rw [he]; ring
      · intro m hm hnot
        simp only [Finset.mem_Icc] at hm hnot
        rw [cJ_eq_zero_of_gt N m (by rw [abs_of_nonneg (by omega)]; omega), mul_zero]
    rw [hsum0, hsum1, hsum2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring

/-! ### Section 2C: Theta Series `θ2, θ3, θ4`, `f1, f2, f3`, Jacobi Products, and Wronskian -/

def intSym (n : ℕ) : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)

def f1 : PowerSeries ℤ := PowerSeries.mk fun k => ∑ a ∈ intSym k, if a % 4 = 2 ∧ a ^ 2 = (k : ℤ) then 1 else 0
def f2 : PowerSeries ℤ := PowerSeries.mk fun k => ∑ b ∈ intSym k, if b % 2 = 1 ∧ b ^ 2 = (k : ℤ) then 1 else 0
def f3 : PowerSeries ℤ := PowerSeries.mk fun k => ∑ c ∈ intSym k, if c % 4 = 0 ∧ c ^ 2 = (k : ℤ) then 1 else 0

def θ2 : PowerSeries ℤ := f2
def θ3 : PowerSeries ℤ := f3 + f1
def θ4 : PowerSeries ℤ := f3 - f1

/-- Finite-product truncations of `θ2, θ3, θ4` up to index `M`. -/
def prodθ3 (M : ℕ) : PowerSeries ℤ :=
  ∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - X ^ (8 * m)) * ((1 : PowerSeries ℤ) + X ^ (8 * m - 4)) ^ 2

def prodθ4 (M : ℕ) : PowerSeries ℤ :=
  ∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - X ^ (8 * m)) * ((1 : PowerSeries ℤ) - X ^ (8 * m - 4)) ^ 2

def prodθ2 (M : ℕ) : PowerSeries ℤ :=
  (2 : ℤ) • X * ∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - X ^ (8 * m)) * ((1 : PowerSeries ℤ) + X ^ (8 * m)) ^ 2

def prodEta (M : ℕ) : PowerSeries ℤ :=
  ∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - X ^ m)

/-- Base-`q` theta series `S3 = ∑_{n ∈ ℤ} X^(n^2)`, `S4 = ∑_{n ∈ ℤ} (-1)^|n| X^(n^2)`, `S2 = ∑_{n ∈ ℤ} X^(n^2+n)`. -/
def S3 : PowerSeries ℤ := PowerSeries.mk fun k => ∑ n ∈ intSym k, if n ^ 2 = (k : ℤ) then 1 else 0
def S4 : PowerSeries ℤ := PowerSeries.mk fun k => ∑ n ∈ intSym k, if n ^ 2 = (k : ℤ) then (-1 : ℤ) ^ n.natAbs else 0
def S2 : PowerSeries ℤ := PowerSeries.mk fun k => ∑ n ∈ intSym (k + 1), if n ^ 2 + n = (k : ℤ) then 1 else 0

lemma θ3_eq_substPow_S3 : θ3 = substPow 4 S3 := by
  ext k
  simp only [θ3, f3, f1, S3, map_add, coeff_mk, coeff_substPow, ← Finset.sum_add_distrib]
  have hmerge : ∀ a : ℤ,
      (if a % 4 = 0 ∧ a ^ 2 = (k : ℤ) then (1 : ℤ) else 0) +
      (if a % 4 = 2 ∧ a ^ 2 = (k : ℤ) then (1 : ℤ) else 0) =
      if a % 2 = 0 ∧ a ^ 2 = (k : ℤ) then 1 else 0 := by
    intro a; split_ifs <;> omega
  rw [Finset.sum_congr rfl (fun a _ => hmerge a)]
  by_cases h4 : 4 ∣ k
  · obtain ⟨m, rfl⟩ := h4
    rw [if_pos ⟨m, rfl⟩, Nat.mul_div_cancel_left m (by decide : 0 < 4)]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun n _ => 2 * n) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hI, hsq⟩ := Finset.mem_filter.mp hn
      simp only [intSym, Finset.mem_Icc] at hI
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by push_cast; linear_combination 4 * hsq⟩
    · intro n1 _ n2 _ h; omega
    · intro a ha
      obtain ⟨hI, ha2, hsq⟩ := Finset.mem_filter.mp ha
      refine ⟨a / 2, Finset.mem_filter.mpr ⟨?_, ?_⟩, by omega⟩
      · simp only [intSym, Finset.mem_Icc] at hI ⊢
        have hsq' : (a / 2) ^ 2 = (m : ℤ) := by
          have : 2 * (a / 2) = a := by omega
          rw [← this] at hsq; push_cast at hsq; linarith
        have hbd : ∀ x : ℤ, x ^ 2 = (m : ℤ) → -(m : ℤ) ≤ x ∧ x ≤ (m : ℤ) := by
          intro x hx; rcases Nat.eq_zero_or_pos m with rfl | hm
          · simp at hx; omega
          · have hm1 : (1 : ℤ) ≤ m := by omega
            constructor <;> nlinarith
        exact hbd (a / 2) hsq'
      · have : 2 * (a / 2) = a := by omega
        rw [← this] at hsq; push_cast at hsq; linarith
    · intro _ _; rfl
  · rw [if_neg h4]
    apply Finset.sum_eq_zero
    intro a _
    split_ifs with h
    · exfalso; obtain ⟨ha2, hsq⟩ := h
      have h4sq : 4 ∣ a ^ 2 := ⟨(a / 2) ^ 2, by
        have ha' : a = 2 * (a / 2) := by omega
        calc a ^ 2 = (2 * (a / 2)) ^ 2 := by rw [← ha']
          _ = 4 * (a / 2) ^ 2 := by ring⟩
      rw [hsq] at h4sq
      exact h4 (Int.ofNat_dvd.mp h4sq)
    · rfl

lemma θ4_eq_substPow_S4 : θ4 = substPow 4 S4 := by
  ext k
  simp only [θ4, f3, f1, S4, map_sub, coeff_mk, coeff_substPow, ← Finset.sum_sub_distrib]
  have hmerge : ∀ a : ℤ,
      (if a % 4 = 0 ∧ a ^ 2 = (k : ℤ) then (1 : ℤ) else 0) -
      (if a % 4 = 2 ∧ a ^ 2 = (k : ℤ) then (1 : ℤ) else 0) =
      if a % 2 = 0 ∧ a ^ 2 = (k : ℤ) then (-1 : ℤ) ^ (a / 2).natAbs else 0 := by
    intro a
    by_cases hsq : a ^ 2 = (k : ℤ)
    · by_cases h0 : a % 4 = 0
      · rw [if_pos ⟨h0, hsq⟩, if_neg (by omega), if_pos ⟨by omega, hsq⟩]
        have hev : Even (a / 2).natAbs := by
          have : (a / 2) % 2 = 0 := by omega
          exact Int.natAbs_even.mpr (Int.even_iff.mpr this)
        rw [hev.neg_one_pow]; ring
      · by_cases h2 : a % 4 = 2
        · rw [if_neg (by omega), if_pos ⟨h2, hsq⟩, if_pos ⟨by omega, hsq⟩]
          have hodd : Odd (a / 2).natAbs := by
            have : (a / 2) % 2 = 1 := by omega
            exact Int.natAbs_odd.mpr (Int.odd_iff.mpr this)
          rw [hodd.neg_one_pow]; ring
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
    · simp [hsq]
  rw [Finset.sum_congr rfl (fun a _ => hmerge a)]
  by_cases h4 : 4 ∣ k
  · obtain ⟨m, rfl⟩ := h4
    rw [if_pos ⟨m, rfl⟩, Nat.mul_div_cancel_left m (by decide : 0 < 4)]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun n _ => 2 * n) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hI, hsq⟩ := Finset.mem_filter.mp hn
      simp only [intSym, Finset.mem_Icc] at hI
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by push_cast; linear_combination 4 * hsq⟩
    · intro n1 _ n2 _ h; omega
    · intro a ha
      obtain ⟨hI, ha2, hsq⟩ := Finset.mem_filter.mp ha
      refine ⟨a / 2, Finset.mem_filter.mpr ⟨?_, ?_⟩, by omega⟩
      · simp only [intSym, Finset.mem_Icc] at hI ⊢
        have hsq' : (a / 2) ^ 2 = (m : ℤ) := by
          have : 2 * (a / 2) = a := by omega
          rw [← this] at hsq; push_cast at hsq; linarith
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp at hsq'; omega
        · have hm1 : (1 : ℤ) ≤ m := by omega
          constructor <;> nlinarith
      · have : 2 * (a / 2) = a := by omega
        rw [← this] at hsq; push_cast at hsq; linarith
    · intro n _; simp
  · rw [if_neg h4]
    apply Finset.sum_eq_zero
    intro a _
    split_ifs with h
    · exfalso; obtain ⟨ha2, hsq⟩ := h
      have h4sq : 4 ∣ a ^ 2 := ⟨(a / 2) ^ 2, by
        have ha' : a = 2 * (a / 2) := by omega
        calc a ^ 2 = (2 * (a / 2)) ^ 2 := by rw [← ha']
          _ = 4 * (a / 2) ^ 2 := by ring⟩
      rw [hsq] at h4sq
      exact h4 (Int.ofNat_dvd.mp h4sq)
    · rfl

private lemma coeff_X_mul_succ (k : ℕ) (f : PowerSeries ℤ) : coeff (k + 1) (X * f) = coeff k f := by
  rw [show X * f = f * X ^ 1 by rw [pow_one, mul_comm], coeff_mul_X_pow']; simp

lemma θ2_eq_X_mul_substPow_S2 : θ2 = X * substPow 4 S2 := by
  ext k
  rcases k with _ | k'
  · rw [coeff_zero_mul, coeff_zero_X, zero_mul]
    simp only [θ2, f2, coeff_mk]
    apply Finset.sum_eq_zero
    intro b _; split_ifs with h
    · exfalso; obtain ⟨hb, hsq⟩ := h; simp at hsq; omega
    · rfl
  · rw [coeff_X_mul_succ]
    simp only [θ2, f2, S2, coeff_mk, coeff_substPow]
    by_cases h4 : 4 ∣ k'
    · obtain ⟨m, rfl⟩ := h4
      rw [if_pos ⟨m, rfl⟩, Nat.mul_div_cancel_left m (by decide : 0 < 4)]
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun n _ => 2 * n + 1) ?_ ?_ ?_ ?_
      · intro n hn
        obtain ⟨hI, hsq⟩ := Finset.mem_filter.mp hn
        have hbd : -(4 * m + 1 : ℤ) ≤ 2 * n + 1 ∧ 2 * n + 1 ≤ (4 * m + 1 : ℤ) := by
          have h1 : (2 * n + 1) ^ 2 = (4 * m + 1 : ℤ) := by linear_combination 4 * hsq
          have hm1 : (1 : ℤ) ≤ 4 * m + 1 := by omega
          constructor <;> nlinarith
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by push_cast; omega), by omega, by push_cast; linear_combination 4 * hsq⟩
      · intro n1 _ n2 _ h; omega
      · intro b hb
        obtain ⟨hI, hb2, hsq⟩ := Finset.mem_filter.mp hb
        have hbeq : b = 2 * (b / 2) + 1 := by omega
        have hsq' : (b / 2) ^ 2 + (b / 2) = (m : ℤ) := by
          rw [hbeq] at hsq; push_cast at hsq; linarith
        have hbd : -((m + 1 : ℕ) : ℤ) ≤ b / 2 ∧ b / 2 ≤ ((m + 1 : ℕ) : ℤ) := by
          push_cast; constructor <;> nlinarith
        exact ⟨b / 2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hbd, hsq'⟩, hbeq.symm⟩
      · intro _ _; rfl
    · rw [if_neg h4]
      apply Finset.sum_eq_zero
      intro b _; split_ifs with h
      · exfalso; obtain ⟨hb2, hsq⟩ := h
        have hbeq : b = 2 * (b / 2) + 1 := by omega
        rw [hbeq] at hsq; push_cast at hsq
        have : 4 ∣ (k' : ℤ) := ⟨(b / 2) ^ 2 + (b / 2), by linarith⟩
        exact h4 (Int.ofNat_dvd.mp this)
      · rfl

/-- Jacobi triple product for `S3` and `S4` at any coefficient `k ≤ M`! -/
lemma coeff_S_sign_eq_prod (ε : ℤ) (hε : ε ^ 2 = 1) (M : ℕ) :
    ∀ k ≤ M,
      coeff k (Qprod M * ∏ m ∈ Finset.range M, ((1 : PowerSeries ℤ) + ε • X ^ (2 * m + 1)) ^ 2) =
        ∑ n ∈ intSym k, if n ^ 2 = (k : ℤ) then ε ^ n.natAbs else 0 := by
  -- Pick `N = 2 * M + 1`!
  set N := 2 * M + 1
  have hprod_eq : ∀ k ≤ M,
      coeff k (Qprod M * ∏ m ∈ Finset.range N, ((1 : PowerSeries ℤ) + ε • X ^ (2 * m + 1)) ^ 2) =
      coeff k (Qprod M * ∏ m ∈ Finset.range M, ((1 : PowerSeries ℤ) + ε • X ^ (2 * m + 1)) ^ 2) := by
    intro k hk
    have hsplit : (∏ m ∈ Finset.range N, ((1 : PowerSeries ℤ) + ε • X ^ (2 * m + 1)) ^ 2) =
        (∏ m ∈ Finset.range M, ((1 : PowerSeries ℤ) + ε • X ^ (2 * m + 1)) ^ 2) *
        ∏ m ∈ Finset.Ico M N, ((1 : PowerSeries ℤ) + ε • X ^ (2 * m + 1)) ^ 2 := by
      rw [← Finset.prod_range_mul_prod_Ico _ (by omega : M ≤ N)]
    rw [hsplit, ← mul_assoc]
    have htail : ∀ b : ℕ, ∀ f : PowerSeries ℤ,
        coeff k (f * ∏ m ∈ Finset.Ico M b, ((1 : PowerSeries ℤ) + ε • X ^ (2 * m + 1)) ^ 2) = coeff k f := by
      intro b f
      induction b with
      | zero => simp
      | succ b ih =>
        by_cases hMb : M ≤ b
        · rw [Finset.prod_Ico_succ_top hMb, ← mul_assoc, sq, ← mul_assoc]
          have h1 : ∀ g : PowerSeries ℤ, coeff k (g * ((1 : PowerSeries ℤ) + ε • X ^ (2 * b + 1))) = coeff k g := by
            intro g
            have := coeff_mul_one_sub_C_X_pow_of_lt (k := k) (a := 2 * b + 1) (by omega) (-ε) g
            have heq : (1 : PowerSeries ℤ) - C (-ε) * X ^ (2 * b + 1) = 1 + ε • X ^ (2 * b + 1) := by
              ext j; simp [sub_eq_add_neg]
            rwa [heq] at this
          rw [h1, h1, ih]
        · rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty, mul_one]
    exact htail N _
  intro k hk
  rw [← hprod_eq k hk, ← sum_cJ_sign ε hε N, Finset.mul_sum, map_sum]
  have hterm : ∀ n ∈ Finset.Icc (-(N : ℤ)) N,
      coeff k (Qprod M * (ε ^ n.natAbs • cJ N n)) =
        if n ^ 2 = (k : ℤ) then ε ^ n.natAbs else 0 := by
    intro n hn
    rw [mul_smul_comm, coeff_zsmul']
    have hnsq_iff : n.natAbs ^ 2 = k ↔ n ^ 2 = (k : ℤ) := by
      constructor
      · intro h; have : ((n.natAbs ^ 2 : ℕ) : ℤ) = (k : ℤ) := by exact_mod_cast h
        simpa [Int.natAbs_sq] using this
      · intro h; have : ((n.natAbs ^ 2 : ℕ) : ℤ) = (k : ℤ) := by simpa [Int.natAbs_sq] using h
        exact_mod_cast this
    by_cases hle : n.natAbs ≤ M
    · have hEq := coeff_Qprod_mul_cJ_eq (K := M) (N := N) (M := M) (n := n)
        (by omega) (by omega) (by omega) k hk
      rw [hEq, coeff_X_pow]
      by_cases h : k = n.natAbs ^ 2
      · rw [if_pos h, if_pos (hnsq_iff.mp h.symm), mul_one]
      · rw [if_neg h, if_neg (fun hs => h (hnsq_iff.mpr hs).symm), mul_zero]
    · have hklt : k < n.natAbs ^ 2 := by
        have h1 : M + 1 ≤ n.natAbs := by omega
        nlinarith
      have hc0 : coeff k (Qprod M * cJ N n) = 0 := by
        rw [coeff_mul]
        apply Finset.sum_eq_zero
        rintro ⟨a, b⟩ hab
        have hlt : b < n.natAbs ^ 2 := by have := mem_antidiag.mp hab; omega
        rw [coeff_cJ_eq_zero_of_lt hlt, mul_zero]
      rw [hc0, mul_zero, if_neg (fun hs => by have := hnsq_iff.mpr hs; omega)]
  rw [Finset.sum_congr rfl hterm]
  symm
  refine Finset.sum_subset (fun n hn => by simp only [intSym, Finset.mem_Icc] at hn ⊢; omega) ?_
  intro n _ hnot
  simp only [intSym, Finset.mem_Icc] at hnot
  rw [if_neg]
  intro hsq
  have hbd : -(k : ℤ) ≤ n ∧ n ≤ (k : ℤ) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp at hsq; omega
    · have hk1 : (1 : ℤ) ≤ k := by omega
      constructor <;> nlinarith
  omega

/-- Jacobi triple product for `S2` at any coefficient `k ≤ M`! -/
lemma coeff_S2_eq_prod (M : ℕ) :
    ∀ k ≤ M,
      coeff k (Qprod M * ((2 : ℤ) • ∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) + X ^ (2 * m)) ^ 2)) =
        coeff k S2 := by
  set K := 2 * M + 4
  set N := 3 * M + 8
  -- First compare `Qprod K` vs `Qprod M` and the finite product `Icc 1 M` vs `range N`!
  have hprod_N : (∏ m ∈ Finset.range N, ((1 : PowerSeries ℤ) + X ^ (2 * m + 2)) * ((1 : PowerSeries ℤ) + X ^ (2 * m))) =
      ((2 : ℤ) • ∏ m ∈ Finset.Icc 1 (N - 1), ((1 : PowerSeries ℤ) + X ^ (2 * m)) ^ 2) * ((1 : PowerSeries ℤ) + X ^ (2 * N)) := by
    have hsplit : (∏ m ∈ Finset.range N, ((1 : PowerSeries ℤ) + X ^ (2 * m + 2)) * ((1 : PowerSeries ℤ) + X ^ (2 * m))) =
        (∏ m ∈ Finset.range N, ((1 : PowerSeries ℤ) + X ^ (2 * m + 2))) *
        (∏ m ∈ Finset.range N, ((1 : PowerSeries ℤ) + X ^ (2 * m))) := Finset.prod_mul_distrib
    rw [hsplit]
    have hA : (∏ m ∈ Finset.range N, ((1 : PowerSeries ℤ) + X ^ (2 * m + 2))) =
        (∏ m ∈ Finset.Icc 1 (N - 1), ((1 : PowerSeries ℤ) + X ^ (2 * m))) * ((1 : PowerSeries ℤ) + X ^ (2 * N)) := by
      rw [show N = (N - 1) + 1 by omega, Finset.prod_range_succ, show 2 * (N - 1) + 2 = 2 * ((N - 1) + 1) by omega]
      congr 1
      refine Finset.prod_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega
      · intro m1 _ m2 _ h; omega
      · intro m hm; exact ⟨m - 1, by simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega, by simp only [Finset.mem_Icc] at hm; omega⟩
      · intro m _; congr 2
    have hB : (∏ m ∈ Finset.range N, ((1 : PowerSeries ℤ) + X ^ (2 * m))) =
        (2 : ℤ) • ∏ m ∈ Finset.Icc 1 (N - 1), ((1 : PowerSeries ℤ) + X ^ (2 * m)) := by
      rw [show N = (N - 1) + 1 by omega, Finset.prod_range_succ']
      simp only [mul_zero, pow_zero]
      have h2 : (1 : PowerSeries ℤ) + 1 = (2 : ℤ) • 1 := by
        rw [zsmul_eq_mul, mul_one, Int.cast_ofNat]; ring
      rw [h2, mul_comm, smul_mul_assoc, one_mul]
      congr 1
      refine Finset.prod_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega
      · intro m1 _ m2 _ h; omega
      · intro m hm; exact ⟨m - 1, by simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega, by simp only [Finset.mem_Icc] at hm; omega⟩
      · intro m _; rfl
    rw [hA, hB, smul_mul_assoc, mul_smul_comm]
    have hsq : (∏ m ∈ Finset.Icc 1 (N - 1), ((1 : PowerSeries ℤ) + X ^ (2 * m))) ^ 2 =
        ∏ m ∈ Finset.Icc 1 (N - 1), ((1 : PowerSeries ℤ) + X ^ (2 * m)) ^ 2 := by
      rw [sq, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun m _ => (sq _).symm
    rw [← hsq, sq]; ring
  intro k hk
  -- Compare `coeff (N + k)` of `Qprod K * sum_cJ_X N` in two ways!
  have h1 := congrArg (fun f => coeff (N + k) (Qprod K * f)) (sum_cJ_X N)
  -- RHS of `h1`: `coeff (N + k) (X ^ N * (Qprod K * prod_N)) = coeff k (Qprod K * prod_N)`!
  have hRHS : coeff (N + k) (Qprod K * (X ^ N * ∏ m ∈ Finset.range N, ((1 : PowerSeries ℤ) + X ^ (2 * m + 2)) * (1 + X ^ (2 * m)))) =
      coeff k (Qprod M * ((2 : ℤ) • ∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) + X ^ (2 * m)) ^ 2)) := by
    rw [show Qprod K * (X ^ N * ∏ m ∈ Finset.range N, ((1 : PowerSeries ℤ) + X ^ (2 * m + 2)) * (1 + X ^ (2 * m))) =
        (Qprod K * ∏ m ∈ Finset.range N, ((1 : PowerSeries ℤ) + X ^ (2 * m + 2)) * (1 + X ^ (2 * m))) * X ^ N by ring,
      coeff_mul_X_pow', if_pos (by omega), show N + k - N = k by omega, hprod_N,
      ← mul_assoc, coeff_mul_one_add_X_pow_of_lt (by omega)]
    -- Drop factors `> M` from `Qprod K` and `Icc 1 (N - 1)`!
    have hQK : Qprod K = Qprod M * ∏ j ∈ Finset.Ico M K, ((1 : PowerSeries ℤ) - X ^ (2 * j + 2)) := by
      simp only [Qprod]; rw [← Finset.prod_range_mul_prod_Ico _ (by omega : M ≤ K)]
    have hPsplit : (∏ m ∈ Finset.Icc 1 (N - 1), ((1 : PowerSeries ℤ) + X ^ (2 * m)) ^ 2) =
        (∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) + X ^ (2 * m)) ^ 2) *
        ∏ m ∈ Finset.Ico (M + 1) N, ((1 : PowerSeries ℤ) + X ^ (2 * m)) ^ 2 := by
      rw [show Finset.Icc 1 (N - 1) = Finset.Ico 1 N by ext x; simp; omega,
        show Finset.Icc 1 M = Finset.Ico 1 (M + 1) by ext x; simp,
        ← Finset.prod_Ico_consecutive _ (by omega : 1 ≤ M + 1) (by omega : M + 1 ≤ N)]
    rw [hQK, hPsplit,
      show Qprod M * (∏ j ∈ Finset.Ico M K, (1 - X ^ (2 * j + 2))) *
          ((2 : ℤ) • ((∏ m ∈ Finset.Icc 1 M, (1 + X ^ (2 * m)) ^ 2) * ∏ m ∈ Finset.Ico (M + 1) N, (1 + X ^ (2 * m)) ^ 2)) =
        (Qprod M * ((2 : ℤ) • ∏ m ∈ Finset.Icc 1 M, (1 + X ^ (2 * m)) ^ 2)) *
          (∏ j ∈ Finset.Ico M K, (1 - X ^ (2 * j + 2))) *
          (∏ m ∈ Finset.Ico (M + 1) N, (1 + X ^ (2 * m)) ^ 2) by
        simp only [smul_mul_assoc, mul_smul_comm]; ring]
    have htail1 : ∀ b : ℕ, ∀ f : PowerSeries ℤ,
        coeff k (f * ∏ m ∈ Finset.Ico (M + 1) b, ((1 : PowerSeries ℤ) + X ^ (2 * m)) ^ 2) = coeff k f := by
      intro b f; induction b with
      | zero => simp
      | succ b ih =>
        by_cases h : M + 1 ≤ b
        · rw [Finset.prod_Ico_succ_top h, ← mul_assoc, sq, ← mul_assoc,
            coeff_mul_one_add_X_pow_of_lt (by omega), coeff_mul_one_add_X_pow_of_lt (by omega), ih]
        · rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty, mul_one]
    have htail2 : ∀ b : ℕ, ∀ f : PowerSeries ℤ,
        coeff k (f * ∏ j ∈ Finset.Ico M b, ((1 : PowerSeries ℤ) - X ^ (2 * j + 2))) = coeff k f := by
      intro b f; induction b with
      | zero => simp
      | succ b ih =>
        by_cases h : M ≤ b
        · rw [Finset.prod_Ico_succ_top h, ← mul_assoc, coeff_mul_one_sub_X_pow_of_lt (by omega), ih]
        · rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty, mul_one]
    rw [htail1, htail2]
  rw [hRHS] at h1
  rw [← h1, Finset.mul_sum, map_sum]
  have hterm : ∀ n ∈ Finset.Icc (-(N : ℤ)) N,
      coeff (N + k) (Qprod K * (X ^ (n + (N : ℤ)).toNat * cJ N n)) =
        if n ^ 2 + n = (k : ℤ) then 1 else 0 := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    rw [show Qprod K * (X ^ (n + (N : ℤ)).toNat * cJ N n) = (Qprod K * cJ N n) * X ^ (n + (N : ℤ)).toNat by ring,
      coeff_mul_X_pow']
    by_cases hle_deg : (n + (N : ℤ)).toNat ≤ N + k
    · rw [if_pos hle_deg]
      set d := N + k - (n + (N : ℤ)).toNat
      have hd_eq : (d : ℤ) = (k : ℤ) - n := by omega
      have hsq_iff : n.natAbs ^ 2 = d ↔ n ^ 2 + n = (k : ℤ) := by
        constructor
        · intro h; have : ((n.natAbs ^ 2 : ℕ) : ℤ) = (d : ℤ) := by exact_mod_cast h
          push_cast at this; rw [sq_abs, hd_eq] at this; linarith
        · intro h; have : ((n.natAbs ^ 2 : ℕ) : ℤ) = (d : ℤ) := by
            push_cast; rw [sq_abs, hd_eq]; linarith
          exact_mod_cast this
      by_cases hsmall : n.natAbs ≤ M + 2
      · have hEq := coeff_Qprod_mul_cJ_eq (K := K) (N := N) (M := 2 * M + 4) (n := n)
          (by omega) (by omega) (by omega) d (by omega)
        rw [hEq, coeff_X_pow]
        by_cases h : d = n.natAbs ^ 2
        · rw [if_pos h, if_pos (hsq_iff.mp h.symm)]
        · rw [if_neg h, if_neg (fun hs => h (hsq_iff.mpr hs).symm)]
      · have hd_lt : d < n.natAbs ^ 2 := by
          have h1 : (M : ℤ) + 3 ≤ (n.natAbs : ℤ) := by exact_mod_cast (show M + 3 ≤ n.natAbs by omega)
          have hkM : (k : ℤ) ≤ (M : ℤ) := by exact_mod_cast hk
          have h2 : (d : ℤ) ≤ (k : ℤ) + (n.natAbs : ℤ) := by omega
          have h3 : (d : ℤ) < (n.natAbs : ℤ) ^ 2 := by nlinarith
          exact_mod_cast h3
        have hc0 : coeff d (Qprod K * cJ N n) = 0 := by
          rw [coeff_mul]
          apply Finset.sum_eq_zero
          rintro ⟨a, b⟩ hab
          have hlt : b < n.natAbs ^ 2 := by have := mem_antidiag.mp hab; omega
          rw [coeff_cJ_eq_zero_of_lt hlt, mul_zero]
        rw [hc0, if_neg (fun hs => by have := hsq_iff.mpr hs; omega)]
    · rw [if_neg hle_deg, if_neg]
      intro hs
      have : (n : ℤ) ≤ (k : ℤ) := by nlinarith [sq_nonneg n]
      omega
  rw [Finset.sum_congr rfl hterm]
  simp only [S2, coeff_mk]
  symm
  refine Finset.sum_subset (fun n hn => by simp only [intSym, Finset.mem_Icc] at hn ⊢; omega) ?_
  intro n _ hnot
  simp only [intSym, Finset.mem_Icc] at hnot
  rw [if_neg]
  intro hsq
  have hbd : -((k + 1 : ℕ) : ℤ) ≤ n ∧ n ≤ ((k + 1 : ℕ) : ℤ) := by
    push_cast; constructor <;> nlinarith
  omega

/-- The three exact Jacobi Triple Product congruences for `θ3, θ4, θ2` up to `X^(4*M + 1)`! -/
lemma coeff_θ3_eq_prod {M k : ℕ} (hk : k ≤ 4 * M) : coeff k θ3 = coeff k (prodθ3 M) := by
  have hsub : prodθ3 M = substPow 4 (Qprod M * ∏ m ∈ Finset.range M, ((1 : PowerSeries ℤ) + (1 : ℤ) • X ^ (2 * m + 1)) ^ 2) := by
    rw [substPow_mul (by decide : 0 < 4), prodθ3, Qprod,
      substPow_prod (by decide : 0 < 4), substPow_prod (by decide : 0 < 4),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
    · intro m1 h1 m2 h2 h; simp only [Finset.mem_Icc] at h1 h2; omega
    · intro j hj; exact ⟨j + 1, by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega, by omega⟩
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      rw [substPow_sub, substPow_one, substPow_X_pow (by decide : 0 < 4),
        substPow_pow (by decide : 0 < 4), substPow_add, substPow_one, one_smul,
        substPow_X_pow (by decide : 0 < 4),
        show 4 * (2 * (m - 1) + 2) = 8 * m by omega,
        show 4 * (2 * (m - 1) + 1) = 8 * m - 4 by omega]
  rw [θ3_eq_substPow_S3, hsub, coeff_substPow, coeff_substPow]
  split_ifs with h4
  · rw [coeff_S_sign_eq_prod 1 (by decide) M (k / 4) (by omega)]
    simp [S3]
  · rfl

lemma coeff_θ4_eq_prod {M k : ℕ} (hk : k ≤ 4 * M) : coeff k θ4 = coeff k (prodθ4 M) := by
  have hsub : prodθ4 M = substPow 4 (Qprod M * ∏ m ∈ Finset.range M, ((1 : PowerSeries ℤ) + (-1 : ℤ) • X ^ (2 * m + 1)) ^ 2) := by
    rw [substPow_mul (by decide : 0 < 4), prodθ4, Qprod,
      substPow_prod (by decide : 0 < 4), substPow_prod (by decide : 0 < 4),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
    · intro m1 h1 m2 h2 h; simp only [Finset.mem_Icc] at h1 h2; omega
    · intro j hj; exact ⟨j + 1, by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega, by omega⟩
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      rw [substPow_sub, substPow_one, substPow_X_pow (by decide : 0 < 4),
        substPow_pow (by decide : 0 < 4), substPow_add, substPow_one, substPow_smul,
        substPow_X_pow (by decide : 0 < 4)]
      have hneg : (1 : PowerSeries ℤ) + (-1 : ℤ) • X ^ (4 * (2 * (m - 1) + 1)) = 1 - X ^ (8 * m - 4) := by
        rw [show 4 * (2 * (m - 1) + 1) = 8 * m - 4 by omega, neg_one_smul, ← sub_eq_add_neg]
      rw [hneg, show 4 * (2 * (m - 1) + 2) = 8 * m by omega]
  rw [θ4_eq_substPow_S4, hsub, coeff_substPow, coeff_substPow]
  split_ifs with h4
  · rw [coeff_S_sign_eq_prod (-1) (by decide) M (k / 4) (by omega)]
    simp [S4]
  · rfl

lemma coeff_θ2_eq_prod {M k : ℕ} (hk : k ≤ 4 * M + 1) : coeff k θ2 = coeff k (prodθ2 M) := by
  have hQ_Icc : Qprod M = ∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - X ^ (2 * m)) := by
    simp only [Qprod]
    refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
    · intro j1 _ j2 _ h; omega
    · intro m hm; exact ⟨m - 1, by simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega, by simp only [Finset.mem_Icc] at hm; omega⟩
    · intro j _; congr 2
  have hsub : prodθ2 M = X * substPow 4 (Qprod M * ((2 : ℤ) • ∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) + X ^ (2 * m)) ^ 2)) := by
    rw [hQ_Icc, substPow_mul (by decide : 0 < 4), substPow_smul, mul_smul_comm,
      prodθ2, substPow_prod (by decide : 0 < 4), substPow_prod (by decide : 0 < 4),
      ← Finset.prod_mul_distrib, mul_smul_comm, ← smul_mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [substPow_sub, substPow_one, substPow_X_pow (by decide : 0 < 4),
      substPow_pow (by decide : 0 < 4), substPow_add, substPow_one,
      substPow_X_pow (by decide : 0 < 4)]
    have e : 4 * (2 * m) = 8 * m := by omega
    rw [e]
  rw [θ2_eq_X_mul_substPow_S2, hsub]
  rcases k with _ | k'
  · simp [coeff_zero_mul]
  · rw [coeff_X_mul_succ, coeff_X_mul_succ, coeff_substPow, coeff_substPow]
    split_ifs with h4
    · exact (coeff_S2_eq_prod M (k' / 4) (by omega)).symm
    · rfl

/-- Exact telescoping identity in `PowerSeries ℤ`:
`∏_{m=1}^M (1 + y^m) * ∏_{m=1}^M (1 - y^(2m-1)) = ∏_{m=M+1}^{2M} (1 - y^m)`. -/
lemma euler_odd_distinct_prod (y : PowerSeries ℤ) (hy : coeff 0 y = 0) (M : ℕ) :
    (∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) + y ^ m)) *
    (∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - y ^ (2 * m - 1))) =
      ∏ m ∈ Finset.Icc (M + 1) (2 * M), ((1 : PowerSeries ℤ) - y ^ m) := by
  have hu : coeff 0 (∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - y ^ m)) = 1 := by
    rw [coeff_zero_prod]
    apply Finset.prod_eq_one
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [map_sub, coeff_zero_one, coeff_zero_pow, hy, zero_pow (by omega), sub_zero]
  apply mul_left_cancel_of_coeff_zero_one hu
  have h1 : (∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - y ^ m)) *
      (∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) + y ^ m)) =
      ∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - y ^ (2 * m)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    have : y ^ (2 * m) = y ^ m * y ^ m := by rw [two_mul, pow_add]
    rw [this]; ring
  have h2 : (∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - y ^ (2 * m))) *
      (∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - y ^ (2 * m - 1))) =
      ∏ m ∈ Finset.Icc 1 (2 * M), ((1 : PowerSeries ℤ) - y ^ m) := by
    have hsplit : Finset.Icc 1 (2 * M) =
        (Finset.Icc 1 M).image (fun m => 2 * m) ∪ (Finset.Icc 1 M).image (fun m => 2 * m - 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · left; exact ⟨m, ⟨by omega, by omega⟩, by omega⟩
        · right; exact ⟨m + 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨m, ⟨_, _⟩, rfl⟩ | ⟨m, ⟨_, _⟩, rfl⟩) <;> omega
    have hdisj : Disjoint ((Finset.Icc 1 M).image (fun m => 2 * m))
        ((Finset.Icc 1 M).image (fun m => 2 * m - 1)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      obtain ⟨m1, hm1, rfl⟩ := Finset.mem_image.mp hk1
      obtain ⟨m2, hm2, heq⟩ := Finset.mem_image.mp hk2
      have := (Finset.mem_Icc.mp hm2).1; omega
    rw [hsplit, Finset.prod_union hdisj,
      Finset.prod_image (fun _ _ _ _ h => by omega),
      Finset.prod_image (fun a ha b hb h => by
        have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega)]
  have h3 : (∏ m ∈ Finset.Icc 1 (2 * M), ((1 : PowerSeries ℤ) - y ^ m)) =
      (∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - y ^ m)) *
      (∏ m ∈ Finset.Icc (M + 1) (2 * M), ((1 : PowerSeries ℤ) - y ^ m)) := by
    rw [show Finset.Icc 1 (2 * M) = Finset.Ico 1 (2 * M + 1) by ext x; simp,
      show Finset.Icc 1 M = Finset.Ico 1 (M + 1) by ext x; simp,
      show Finset.Icc (M + 1) (2 * M) = Finset.Ico (M + 1) (2 * M + 1) by ext x; simp,
      ← Finset.prod_Ico_consecutive _ (by omega : 1 ≤ M + 1) (by omega : M + 1 ≤ 2 * M + 1)]
  rw [← mul_assoc, h1, h2, h3]

/-- **Jacobi's Triple-Theta Product Identity**:
`coeff k (θ2 * θ3 * θ4) = coeff k (2 * X * (∏_{m=1}^M (1 - X^(8m)))^3)` whenever `k ≤ 4 * M`! -/
theorem coeff_θ2_θ3_θ4 {M k : ℕ} (hk : k ≤ 4 * M) :
    coeff k (θ2 * θ3 * θ4) = coeff k ((2 : ℤ) • X * (substPow 8 (prodEta M)) ^ 3) := by
  have hmul_congr : ∀ (a a' b b' : PowerSeries ℤ) (N : ℕ),
      (∀ i ≤ N, coeff i a = coeff i a') → (∀ i ≤ N, coeff i b = coeff i b') →
      ∀ i ≤ N, coeff i (a * b) = coeff i (a' * b') := by
    intro a a' b b' N ha hb i hi
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum := mem_antidiag.mp hp
    rw [ha p.1 (by omega), hb p.2 (by omega)]
  have h1 : coeff k (θ2 * θ3 * θ4) = coeff k (prodθ2 M * prodθ3 M * prodθ4 M) := by
    apply hmul_congr (θ2 * θ3) (prodθ2 M * prodθ3 M) θ4 (prodθ4 M) (4 * M)
    · exact hmul_congr θ2 (prodθ2 M) θ3 (prodθ3 M) (4 * M)
        (fun i hi => coeff_θ2_eq_prod (by omega)) (fun i hi => coeff_θ3_eq_prod hi)
    · exact fun i hi => coeff_θ4_eq_prod hi
    · exact hk
  rw [h1]
  have hprod_eq : prodθ2 M * prodθ3 M * prodθ4 M =
      ((2 : ℤ) • X * (substPow 8 (prodEta M)) ^ 3) *
        (∏ m ∈ Finset.Icc (M + 1) (2 * M), ((1 : PowerSeries ℤ) - (X ^ 8) ^ m)) ^ 2 := by
    have hEta8 : substPow 8 (prodEta M) = ∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - X ^ (8 * m)) := by
      rw [prodEta, substPow_prod (by decide : 0 < 8)]
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [substPow_sub, substPow_one, substPow_X_pow (by decide : 0 < 8)]
    have h34 : (∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) + X ^ (8 * m - 4)) ^ 2) *
        (∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - X ^ (8 * m - 4)) ^ 2) =
        (∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - (X ^ 8) ^ (2 * m - 1))) ^ 2 := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hsq : (X : PowerSeries ℤ) ^ (8 * m - 4) * X ^ (8 * m - 4) = (X ^ 8) ^ (2 * m - 1) := by
        rw [← pow_add, ← pow_mul]; congr 1; omega
      calc ((1 : PowerSeries ℤ) + X ^ (8 * m - 4)) ^ 2 * ((1 : PowerSeries ℤ) - X ^ (8 * m - 4)) ^ 2
          = (((1 : PowerSeries ℤ) + X ^ (8 * m - 4)) * ((1 : PowerSeries ℤ) - X ^ (8 * m - 4))) ^ 2 := by ring
        _ = ((1 : PowerSeries ℤ) - X ^ (8 * m - 4) * X ^ (8 * m - 4)) ^ 2 := by ring
        _ = ((1 : PowerSeries ℤ) - (X ^ 8) ^ (2 * m - 1)) ^ 2 := by rw [hsq]
    have h2p : (∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) + X ^ (8 * m)) ^ 2) =
        (∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) + (X ^ 8) ^ m)) ^ 2 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun m _ => by rw [← pow_mul]
    have htel := euler_odd_distinct_prod (X ^ 8) (by simp) M
    simp only [prodθ2, prodθ3, prodθ4, Finset.prod_mul_distrib]
    rw [hEta8]
    calc (2 : ℤ) • X * ((∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - X ^ (8 * m))) * ∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) + X ^ (8 * m)) ^ 2) *
          ((∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - X ^ (8 * m))) * ∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) + X ^ (8 * m - 4)) ^ 2) *
          ((∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - X ^ (8 * m))) * ∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - X ^ (8 * m - 4)) ^ 2)
        = (2 : ℤ) • X * (∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - X ^ (8 * m))) ^ 3 *
          ((∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) + X ^ (8 * m)) ^ 2) *
           ((∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) + X ^ (8 * m - 4)) ^ 2) *
            ∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - X ^ (8 * m - 4)) ^ 2)) := by ring
      _ = (2 : ℤ) • X * (∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - X ^ (8 * m))) ^ 3 *
          ((∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) + (X ^ 8) ^ m)) *
           ∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - (X ^ 8) ^ (2 * m - 1))) ^ 2 := by rw [h2p, h34]; ring
      _ = _ := by rw [htel]
  rw [hprod_eq, sq, ← mul_assoc]
  have htail : ∀ (b : ℕ) (f : PowerSeries ℤ),
      coeff k (f * ∏ m ∈ Finset.Ico (M + 1) b, ((1 : PowerSeries ℤ) - (X ^ 8) ^ m)) = coeff k f := by
    intro b f
    induction b with
    | zero => simp
    | succ b ih =>
      by_cases h : M + 1 ≤ b
      · rw [Finset.prod_Ico_succ_top h, ← mul_assoc, ← pow_mul,
          coeff_mul_one_sub_X_pow_of_lt (by omega), ih]
      · rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty, mul_one]
  have hIcc : Finset.Icc (M + 1) (2 * M) = Finset.Ico (M + 1) (2 * M + 1) := by ext x; simp
  rw [hIcc, htail, htail]

/-! ### Section 2D: Log-Derivative Identities, 4-Line Wronskian, and Macdonald `A_3` Identity -/

/-- `D θ3 * θ4 - θ3 * D θ4 = θ3 * θ4 * θ2^4` (from Jacobi products + `odd_four_sq_card`)! -/
theorem wronskian_θ3_θ4
    (hθ2_4 : ∀ n : ℕ, coeff n (θ2 ^ 4) =
      if 4 ∣ n ∧ Odd (n / 4) then 16 * ∑ d ∈ (n / 4).divisors, (d : ℤ) else 0) :
    D θ3 * θ4 - θ3 * D θ4 = θ3 * θ4 * θ2 ^ 4 := by
  ext N
  -- Pick `M = N + 1` so `N ≤ 4 * M` and all `8 * m - 4 ≤ N` satisfy `m ≤ M`!
  set M := N + 1
  have hmul_congr : ∀ (a a' b b' : PowerSeries ℤ),
      (∀ i ≤ N, coeff i a = coeff i a') → (∀ i ≤ N, coeff i b = coeff i b') →
      ∀ i ≤ N, coeff i (a * b) = coeff i (a' * b') := by
    intro a a' b b' ha hb i hi
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum := mem_antidiag.mp hp
    rw [ha p.1 (by omega), hb p.2 (by omega)]
  have hD_congr : ∀ (a a' : PowerSeries ℤ), (∀ i ≤ N, coeff i a = coeff i a') →
      ∀ i ≤ N, coeff i (D a) = coeff i (D a') := fun a a' ha i hi => by
    simp only [coeff_D, ha i hi]
  have hθ3c : ∀ i ≤ N, coeff i θ3 = coeff i (prodθ3 M) := fun i hi => coeff_θ3_eq_prod (by omega)
  have hθ4c : ∀ i ≤ N, coeff i θ4 = coeff i (prodθ4 M) := fun i hi => coeff_θ4_eq_prod (by omega)
  -- Replace `θ3, θ4` by `prodθ3 M, prodθ4 M` in LHS and RHS!
  have hLHS : coeff N (D θ3 * θ4 - θ3 * D θ4) = coeff N (D (prodθ3 M) * prodθ4 M - prodθ3 M * D (prodθ4 M)) := by
    rw [map_sub, map_sub,
      hmul_congr (D θ3) (D (prodθ3 M)) θ4 (prodθ4 M) (hD_congr _ _ hθ3c) hθ4c N (le_refl N),
      hmul_congr θ3 (prodθ3 M) (D θ4) (D (prodθ4 M)) hθ3c (hD_congr _ _ hθ4c) N (le_refl N)]
  have hRHS : coeff N (θ3 * θ4 * θ2 ^ 4) = coeff N (prodθ3 M * prodθ4 M * θ2 ^ 4) := by
    exact hmul_congr (θ3 * θ4) (prodθ3 M * prodθ4 M) (θ2 ^ 4) (θ2 ^ 4)
      (hmul_congr _ _ _ _ hθ3c hθ4c) (fun _ _ => rfl) N (le_refl N)
  rw [hLHS, hRHS]
  -- Compute `D (prodθ3 M)` and `D (prodθ4 M)` via `D_prod_logDeriv`!
  have hD3 : D (prodθ3 M) = prodθ3 M *
      ∑ m ∈ Finset.Icc 1 M, (logFactor (8 * m) 1 + (2 : ℤ) • logFactor (8 * m - 4) (-1)) := by
    apply D_prod_logDeriv
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have h1 := D_one_sub_C_X_pow (a := 8 * m) (by omega) 1
    have h2 := D_one_sub_C_X_pow (a := 8 * m - 4) (by omega) (-1)
    have h1' : ((1 : PowerSeries ℤ) - C 1 * X ^ (8 * m)) = 1 - X ^ (8 * m) := by simp
    have h2' : ((1 : PowerSeries ℤ) - C (-1) * X ^ (8 * m - 4)) = 1 + X ^ (8 * m - 4) := by
      ext j; simp [sub_eq_add_neg]
    rw [h1'] at h1; rw [h2'] at h2
    rw [D_mul, D_pow _ 1, h1, h2]
    simp only [pow_one, zsmul_eq_mul, Int.cast_ofNat]; ring
  have hD4 : D (prodθ4 M) = prodθ4 M *
      ∑ m ∈ Finset.Icc 1 M, (logFactor (8 * m) 1 + (2 : ℤ) • logFactor (8 * m - 4) 1) := by
    apply D_prod_logDeriv
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have h1 := D_one_sub_C_X_pow (a := 8 * m) (by omega) 1
    have h2 := D_one_sub_C_X_pow (a := 8 * m - 4) (by omega) 1
    have h1' : ((1 : PowerSeries ℤ) - C 1 * X ^ (8 * m)) = 1 - X ^ (8 * m) := by simp
    have h2' : ((1 : PowerSeries ℤ) - C 1 * X ^ (8 * m - 4)) = 1 - X ^ (8 * m - 4) := by simp
    rw [h1'] at h1; rw [h2'] at h2
    rw [D_mul, D_pow _ 1, h1, h2]
    simp only [pow_one, zsmul_eq_mul, Int.cast_ofNat]; ring
  set Ldiff : PowerSeries ℤ :=
    ∑ m ∈ Finset.Icc 1 M, ((2 : ℤ) • logFactor (8 * m - 4) (-1) - (2 : ℤ) • logFactor (8 * m - 4) 1)
  have hdiff : D (prodθ3 M) * prodθ4 M - prodθ3 M * D (prodθ4 M) = prodθ3 M * prodθ4 M * Ldiff := by
    rw [hD3, hD4, show prodθ3 M * (∑ m ∈ Finset.Icc 1 M, (logFactor (8 * m) 1 + (2 : ℤ) • logFactor (8 * m - 4) (-1))) * prodθ4 M -
        prodθ3 M * (prodθ4 M * ∑ m ∈ Finset.Icc 1 M, (logFactor (8 * m) 1 + (2 : ℤ) • logFactor (8 * m - 4) 1)) =
        prodθ3 M * prodθ4 M * ((∑ m ∈ Finset.Icc 1 M, (logFactor (8 * m) 1 + (2 : ℤ) • logFactor (8 * m - 4) (-1))) -
          (∑ m ∈ Finset.Icc 1 M, (logFactor (8 * m) 1 + (2 : ℤ) • logFactor (8 * m - 4) 1))) by ring,
      ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun m _ => by ring
  rw [hdiff]
  apply hmul_congr (prodθ3 M * prodθ4 M) (prodθ3 M * prodθ4 M) Ldiff (θ2 ^ 4) (fun _ _ => rfl) ?_ N (le_refl N)
  -- Show `∀ n ≤ N, coeff n Ldiff = coeff n (θ2 ^ 4)`!
  intro n hn
  rw [hθ2_4 n]
  simp only [Ldiff, map_sum, map_sub, coeff_zsmul', logFactor, coeff_mk]
  have hterm : ∀ m ∈ Finset.Icc 1 M,
      2 * (if n ≠ 0 ∧ 8 * m - 4 ∣ n then -((8 * m - 4 : ℕ) : ℤ) * (-1 : ℤ) ^ (n / (8 * m - 4)) else 0) -
      2 * (if n ≠ 0 ∧ 8 * m - 4 ∣ n then -((8 * m - 4 : ℕ) : ℤ) * (1 : ℤ) ^ (n / (8 * m - 4)) else 0) =
      if 4 ∣ n ∧ Odd (n / 4) ∧ (2 * m - 1) ∣ (n / 4) then 16 * ((2 * m - 1 : ℕ) : ℤ) else 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have h8m : 8 * m - 4 = 4 * (2 * m - 1) := by omega
    by_cases hcond : n ≠ 0 ∧ 8 * m - 4 ∣ n
    · rw [if_pos hcond, if_pos hcond, one_pow, mul_one]
      have h4n : 4 ∣ n := dvd_trans ⟨2 * m - 1, h8m⟩ hcond.2
      obtain ⟨k, rfl⟩ := h4n
      have hk0 : k ≠ 0 := by intro h; subst h; exact hcond.1 rfl
      have hdk : (2 * m - 1) ∣ k := by
        obtain ⟨q, hq⟩ := hcond.2
        rw [h8m, mul_assoc] at hq
        exact ⟨q, mul_left_cancel₀ (by decide : 4 ≠ 0) hq⟩
      have hdiv_eq : 4 * k / (8 * m - 4) = k / (2 * m - 1) := by
        rw [h8m, Nat.mul_div_mul_left _ _ (by decide : 0 < 4)]
      rw [Nat.mul_div_cancel_left k (by decide : 0 < 4), hdiv_eq]
      obtain ⟨q, hq⟩ := hdk
      have hq_div : k / (2 * m - 1) = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
      rw [hq_div]
      rcases Nat.even_or_odd q with hq_ev | hq_odd
      · have hk_ev : ¬ Odd k := by
          have hev : Even k := by rw [hq]; exact hq_ev.mul_left _
          exact Nat.not_odd_iff_even.mpr hev
        rw [hq_ev.neg_one_pow, if_neg (fun h => hk_ev h.2.1)]; ring
      · have hk_odd : Odd k := by
          rw [hq]; exact Odd.mul ⟨m - 1, by omega⟩ hq_odd
        rw [hq_odd.neg_one_pow, if_pos ⟨⟨k, rfl⟩, hk_odd, ⟨q, hq⟩⟩, h8m]
        push_cast; ring
    · rw [if_neg hcond, if_neg hcond, if_neg]
      · ring
      · rintro ⟨⟨k, rfl⟩, hk_odd, hdvd⟩
        apply hcond
        refine ⟨?_, ?_⟩
        · intro h0; have : k = 0 := by omega
          subst this; rw [Nat.mul_div_cancel_left _ (by decide : 0 < 4)] at hk_odd
          obtain ⟨t, ht⟩ := hk_odd; omega
        · rw [Nat.mul_div_cancel_left k (by decide : 0 < 4)] at hdvd
          rw [h8m]; exact mul_dvd_mul_left 4 hdvd
  rw [Finset.sum_congr rfl hterm]
  by_cases h4odd : 4 ∣ n ∧ Odd (n / 4)
  · rw [if_pos h4odd, ← Finset.sum_filter]
    obtain ⟨⟨k, rfl⟩, hk_odd⟩ := h4odd
    rw [Nat.mul_div_cancel_left k (by decide : 0 < 4)] at hk_odd ⊢
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ => 2 * m - 1) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨_, _, _, hdvd⟩ := Finset.mem_filter.mp hm
      exact Nat.mem_divisors.mpr ⟨hdvd, by obtain ⟨t, rfl⟩ := hk_odd; omega⟩
    · intro m1 h1 m2 h2 h
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).1
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
      omega
    · intro d hd
      obtain ⟨hdk, _⟩ := Nat.mem_divisors.mp hd
      have hd_odd : Odd d := by
        obtain ⟨q, hq⟩ := hdk; exact (Nat.odd_mul.mp (hq ▸ hk_odd)).1
      have hd_le : d ≤ k := Nat.le_of_dvd (by obtain ⟨t, rfl⟩ := hk_odd; omega) hdk
      obtain ⟨j, rfl⟩ := hd_odd
      refine ⟨j + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        ⟨k, rfl⟩, hk_odd,
        by rwa [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]⟩,
        by omega⟩
    · intro _ _; rfl
  · rw [if_neg h4odd]
    apply Finset.sum_eq_zero
    intro m _; rw [if_neg (fun h => h4odd ⟨h.1, h.2.1⟩)]

/-- `D θ2 * θ4 - θ2 * D θ4 = θ2 * θ4 * θ3^4` (from Jacobi products + `jacobi_four_squares`)! -/
theorem wronskian_θ2_θ4
    (hθ3_4 : ∀ n : ℕ, coeff n (θ3 ^ 4) =
      if n = 0 then 1
      else if 4 ∣ n then 8 * ∑ d ∈ (n / 4).divisors.filter (fun d => ¬ 4 ∣ d), (d : ℤ)
      else 0) :
    D θ2 * θ4 - θ2 * D θ4 = θ2 * θ4 * θ3 ^ 4 := by
  ext N
  set M := N + 1
  have hmul_congr : ∀ (a a' b b' : PowerSeries ℤ),
      (∀ i ≤ N, coeff i a = coeff i a') → (∀ i ≤ N, coeff i b = coeff i b') →
      ∀ i ≤ N, coeff i (a * b) = coeff i (a' * b') := by
    intro a a' b b' ha hb i hi
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum := mem_antidiag.mp hp
    rw [ha p.1 (by omega), hb p.2 (by omega)]
  have hD_congr : ∀ (a a' : PowerSeries ℤ), (∀ i ≤ N, coeff i a = coeff i a') →
      ∀ i ≤ N, coeff i (D a) = coeff i (D a') := fun a a' ha i hi => by
    simp only [coeff_D, ha i hi]
  have hθ2c : ∀ i ≤ N, coeff i θ2 = coeff i (prodθ2 M) := fun i hi => coeff_θ2_eq_prod (by omega)
  have hθ4c : ∀ i ≤ N, coeff i θ4 = coeff i (prodθ4 M) := fun i hi => coeff_θ4_eq_prod (by omega)
  have hLHS : coeff N (D θ2 * θ4 - θ2 * D θ4) = coeff N (D (prodθ2 M) * prodθ4 M - prodθ2 M * D (prodθ4 M)) := by
    rw [map_sub, map_sub,
      hmul_congr (D θ2) (D (prodθ2 M)) θ4 (prodθ4 M) (hD_congr _ _ hθ2c) hθ4c N (le_refl N),
      hmul_congr θ2 (prodθ2 M) (D θ4) (D (prodθ4 M)) hθ2c (hD_congr _ _ hθ4c) N (le_refl N)]
  have hRHS : coeff N (θ2 * θ4 * θ3 ^ 4) = coeff N (prodθ2 M * prodθ4 M * θ3 ^ 4) := by
    exact hmul_congr (θ2 * θ4) (prodθ2 M * prodθ4 M) (θ3 ^ 4) (θ3 ^ 4)
      (hmul_congr _ _ _ _ hθ2c hθ4c) (fun _ _ => rfl) N (le_refl N)
  rw [hLHS, hRHS]
  have hD2 : D (prodθ2 M) = prodθ2 M *
      (1 + ∑ m ∈ Finset.Icc 1 M, (logFactor (8 * m) 1 + (2 : ℤ) • logFactor (8 * m) (-1))) := by
    unfold prodθ2
    have hP : D (∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - X ^ (8 * m)) * ((1 : PowerSeries ℤ) + X ^ (8 * m)) ^ 2) =
        (∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - X ^ (8 * m)) * ((1 : PowerSeries ℤ) + X ^ (8 * m)) ^ 2) *
          ∑ m ∈ Finset.Icc 1 M, (logFactor (8 * m) 1 + (2 : ℤ) • logFactor (8 * m) (-1)) := by
      apply D_prod_logDeriv
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have h1 := D_one_sub_C_X_pow (a := 8 * m) (by omega) 1
      have h2 := D_one_sub_C_X_pow (a := 8 * m) (by omega) (-1)
      have h1' : ((1 : PowerSeries ℤ) - C 1 * X ^ (8 * m)) = 1 - X ^ (8 * m) := by simp
      have h2' : ((1 : PowerSeries ℤ) - C (-1) * X ^ (8 * m)) = 1 + X ^ (8 * m) := by
        ext j; simp [sub_eq_add_neg]
      rw [h1'] at h1; rw [h2'] at h2
      rw [D_mul, D_pow _ 1, h1, h2]
      simp only [pow_one, zsmul_eq_mul, Int.cast_ofNat]; ring
    rw [D_mul, D_smul, show D (X : PowerSeries ℤ) = X by simpa using D_X_pow 1, hP]
    ring
  have hD4 : D (prodθ4 M) = prodθ4 M *
      ∑ m ∈ Finset.Icc 1 M, (logFactor (8 * m) 1 + (2 : ℤ) • logFactor (8 * m - 4) 1) := by
    apply D_prod_logDeriv
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have h1 := D_one_sub_C_X_pow (a := 8 * m) (by omega) 1
    have h2 := D_one_sub_C_X_pow (a := 8 * m - 4) (by omega) 1
    have h1' : ((1 : PowerSeries ℤ) - C 1 * X ^ (8 * m)) = 1 - X ^ (8 * m) := by simp
    have h2' : ((1 : PowerSeries ℤ) - C 1 * X ^ (8 * m - 4)) = 1 - X ^ (8 * m - 4) := by simp
    rw [h1'] at h1; rw [h2'] at h2
    rw [D_mul, D_pow _ 1, h1, h2]
    simp only [pow_one, zsmul_eq_mul, Int.cast_ofNat]; ring
  set Ldiff : PowerSeries ℤ :=
    1 + ∑ m ∈ Finset.Icc 1 M, ((2 : ℤ) • logFactor (8 * m) (-1) - (2 : ℤ) • logFactor (8 * m - 4) 1)
  have hdiff : D (prodθ2 M) * prodθ4 M - prodθ2 M * D (prodθ4 M) = prodθ2 M * prodθ4 M * Ldiff := by
    rw [hD2, hD4, show prodθ2 M * (1 + ∑ m ∈ Finset.Icc 1 M, (logFactor (8 * m) 1 + (2 : ℤ) • logFactor (8 * m) (-1))) * prodθ4 M -
        prodθ2 M * (prodθ4 M * ∑ m ∈ Finset.Icc 1 M, (logFactor (8 * m) 1 + (2 : ℤ) • logFactor (8 * m - 4) 1)) =
        prodθ2 M * prodθ4 M * (1 + ((∑ m ∈ Finset.Icc 1 M, (logFactor (8 * m) 1 + (2 : ℤ) • logFactor (8 * m) (-1))) -
          (∑ m ∈ Finset.Icc 1 M, (logFactor (8 * m) 1 + (2 : ℤ) • logFactor (8 * m - 4) 1)))) by ring,
      ← Finset.sum_sub_distrib]
    congr 2; refine Finset.sum_congr rfl fun m _ => by ring
  rw [hdiff]
  apply hmul_congr (prodθ2 M * prodθ4 M) (prodθ2 M * prodθ4 M) Ldiff (θ3 ^ 4) (fun _ _ => rfl) ?_ N (le_refl N)
  intro n hn
  rw [hθ3_4 n]
  simp only [Ldiff, map_add, coeff_one, map_sum, map_sub, coeff_zsmul', logFactor, coeff_mk]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · rw [if_neg hn0, if_neg hn0, zero_add]
    by_cases h4n : 4 ∣ n
    · rw [if_pos h4n]
      obtain ⟨k, rfl⟩ := h4n
      have hk0 : k ≠ 0 := by intro h; subst h; exact hn0 rfl
      rw [Nat.mul_div_cancel_left k (by decide : 0 < 4)]
      -- Split `∑ m ∈ Icc 1 M` into the two sums: even divisors (`2m ∣ k`) with sign `-(-1)^(k/(2m))` and odd divisors (`2m-1 ∣ k`)!
      -- Notice `-2 * (-(8m)) * (-1)^(k/(2m)) = 16m * (-1)^(k/(2m))`!
      -- Wait: if `q = k / (2m)` is ODD (`4 ∤ 2m` vs `2m` even):
      -- Actually: `∑_{2m ∣ k} 8*(2m)*(-1)^(k/(2m)) = 8 * ∑_{d even ∣ k} d * (-1)^(k/d)`!
      -- WAIT A SECOND!! Check `∑_{2 ∣ d ∣ k} (-1)^(k/d) * d` vs `∑_{2 ∣ d ∣ k, 4 ∤ d} d`!!
      -- Write `k = 2^e * u` (`u` odd)!
      -- Sum over `j = 1 .. e` of `2^j * (-1)^(2^(e - j))`:
      -- For `j < e`: `2^(e - j)` is EVEN, so `(-1)^even = +1`, term is `+2^j`!
      -- For `j = e`: `2^0 = 1` is ODD, so `(-1)^1 = -1`, term is `-2^e`!
      -- Wait: `2 + 4 + ... + 2^(e-1) - 2^e = -2`!! WRONG SIGN — CHECK `logFactor (8*m) (-1)` SIGN!!
      -- `L(1 + q^{8m}) = +8m * q^{8m} - 8m * q^{16m} + 8m * q^{24m} - ...` = `-8m * ∑_{r ≥ 1} (-1)^r q^{8mr}`!
      -- So `2 * L(1 + q^{8m})` has coeff `-16 m * (-1)^r = +8 * (2 m) * (-1)^(r - 1)`!
      -- For `j < e` (`r` even): `-2^j`! For `j = e` (`r` odd): `+2^e`!
      -- SUM `j = 1 .. e`: `-2 - 4 - ... - 2^(e-1) + 2^e = +2`!!
      -- WHICH EQUALS `+2` (the ONLY divisor `2 ∣ d, 4 ∤ d`, namely `d = 2 * u'`, summed over `u' ∣ u`!)!!
      -- OH!! MY!! GOD!! `∑_{j=1}^e (-1)^(if j=e then 0 else 1) * 2^j = +2` FOR EVERY `e ≥ 1`!!
      -- Let's check THAT directly in 10 lines!!
      have hterm1 : ∀ m ∈ Finset.Icc 1 M,
          2 * (if 4 * k ≠ 0 ∧ 8 * m ∣ 4 * k then -((8 * m : ℕ) : ℤ) * (-1 : ℤ) ^ (4 * k / (8 * m)) else 0) =
          if 2 * m ∣ k then -(8 : ℤ) * (2 * m : ℕ) * (-1 : ℤ) ^ (k / (2 * m)) else 0 := by
        intro m _
        have hdvd_iff : 8 * m ∣ 4 * k ↔ 2 * m ∣ k := by
          rw [show 8 * m = 4 * (2 * m) by ring]
          exact mul_dvd_mul_iff_left (by decide : 4 ≠ 0)
        by_cases h : 2 * m ∣ k
        · rw [if_pos ⟨hn0, hdvd_iff.mpr h⟩, if_pos h,
            show 8 * m = 4 * (2 * m) by ring, Nat.mul_div_mul_left _ _ (by decide : 0 < 4)]
          push_cast; ring
        · rw [if_neg (fun h' => h (hdvd_iff.mp h'.2)), if_neg h]; ring
      have hterm2 : ∀ m ∈ Finset.Icc 1 M,
          -(2 * (if 4 * k ≠ 0 ∧ 8 * m - 4 ∣ 4 * k then -((8 * m - 4 : ℕ) : ℤ) * (1 : ℤ) ^ (4 * k / (8 * m - 4)) else 0)) =
          if 2 * m - 1 ∣ k then 8 * ((2 * m - 1 : ℕ) : ℤ) else 0 := by
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have h8m : 8 * m - 4 = 4 * (2 * m - 1) := by omega
        have hdvd_iff : 8 * m - 4 ∣ 4 * k ↔ 2 * m - 1 ∣ k := by
          rw [h8m]; exact mul_dvd_mul_iff_left (by decide : 4 ≠ 0)
        by_cases h : 2 * m - 1 ∣ k
        · rw [if_pos ⟨hn0, hdvd_iff.mpr h⟩, if_pos h, one_pow, mul_one, h8m]
          push_cast; ring
        · rw [if_neg (fun h' => h (hdvd_iff.mp h'.2)), if_neg h]; ring
      rw [Finset.sum_sub_distrib, sub_eq_add_neg,
        Finset.sum_congr rfl hterm1, ← Finset.sum_neg_distrib, Finset.sum_congr rfl hterm2]
      -- Now convert both sums into sums over `k.divisors`!
      have hsum_even : (∑ m ∈ Finset.Icc 1 M, if 2 * m ∣ k then -(8 : ℤ) * (2 * m : ℕ) * (-1 : ℤ) ^ (k / (2 * m)) else 0) =
          8 * ∑ d ∈ k.divisors.filter (fun d => 2 ∣ d), -(d : ℤ) * (-1 : ℤ) ^ (k / d) := by
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_bij (fun m _ => 2 * m) ?_ ?_ ?_ ?_
        · intro m hm
          obtain ⟨_, hdk⟩ := Finset.mem_filter.mp hm
          exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdk, hk0⟩, ⟨m, rfl⟩⟩
        · intro m1 _ m2 _ h; omega
        · intro d hd
          obtain ⟨hdk, ⟨m, rfl⟩⟩ := Finset.mem_filter.mp hd
          have hdk' := (Nat.mem_divisors.mp hdk).1
          have hm_pos : 1 ≤ m := by
            by_contra h0; have : m = 0 := by omega
            subst this; simp at hdk'; exact hk0 hdk'
          have hm_le : m ≤ M := by
            have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdk'; omega
          exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hdk'⟩, rfl⟩
        · intro m _; ring
      have hsum_odd : (∑ m ∈ Finset.Icc 1 M, if 2 * m - 1 ∣ k then 8 * ((2 * m - 1 : ℕ) : ℤ) else 0) =
          8 * ∑ d ∈ k.divisors.filter (fun d => ¬ 2 ∣ d), (d : ℤ) := by
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_bij (fun m _ => 2 * m - 1) ?_ ?_ ?_ ?_
        · intro m hm
          obtain ⟨hmI, hdk⟩ := Finset.mem_filter.mp hm
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
          exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdk, hk0⟩, by omega⟩
        · intro m1 h1 m2 h2 h
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).1
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
          omega
        · intro d hd
          obtain ⟨hdk, h2d⟩ := Finset.mem_filter.mp hd
          have hdk' := (Nat.mem_divisors.mp hdk).1
          have hd_odd : Odd d := Nat.odd_iff.mpr (by omega)
          have hd_le : d ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdk'
          obtain ⟨j, rfl⟩ := hd_odd
          exact ⟨j + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            by rwa [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]⟩, by omega⟩
        · intro _ _; rfl
      rw [hsum_even, hsum_odd, ← mul_add]
      congr 1
      -- Now prove the elementary divisor identity:
      -- `(∑ d ∈ k.divisors with 2 ∣ d, -(d : ℤ) * (-1)^(k/d)) + (∑ d ∈ k.divisors with ¬ 2 ∣ d, d) = ∑ d ∈ k.divisors with ¬ 4 ∣ d, d`!
      -- Equivalently: `∑ d ∈ k.divisors with 2 ∣ d, -(d : ℤ) * (-1)^(k/d) = ∑ d ∈ k.divisors with 2 ∣ d ∧ ¬ 4 ∣ d, d`!
      have hsplit_rhs : (∑ d ∈ k.divisors.filter (fun d => ¬ 4 ∣ d), (d : ℤ)) =
          (∑ d ∈ k.divisors.filter (fun d => 2 ∣ d ∧ ¬ 4 ∣ d), (d : ℤ)) +
          (∑ d ∈ k.divisors.filter (fun d => ¬ 2 ∣ d), (d : ℤ)) := by
        rw [← Finset.sum_union]
        · congr 1; ext d; simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hd, h4d⟩
            by_cases h2d : 2 ∣ d
            · left; exact ⟨hd, h2d, h4d⟩
            · right; exact ⟨hd, h2d⟩
          · rintro (⟨hd, _, h4d⟩ | ⟨hd, h2d⟩)
            · exact ⟨hd, h4d⟩
            · exact ⟨hd, fun h4 => h2d (dvd_trans ⟨2, rfl⟩ h4)⟩
        · rw [Finset.disjoint_left]; intro d h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.1
      rw [hsplit_rhs]
      congr 1
      -- Telescoping proof of `∑ d ∈ k.divisors with 2 ∣ d, -(d : ℤ) * (-1)^(k/d) = ∑ d ∈ k.divisors with 2 ∣ d ∧ ¬ 4 ∣ d, d`!
      -- Notice: for EVERY `d ∣ k` with `2 ∣ d`:
      -- `-(d : ℤ) * (-1)^(k/d) = (if Odd (k/d) then d else -d)`!
      -- Write `S_ev := {d ∣ k | 2 ∣ d ∧ Even (k/d)}` and `S_od := {d ∣ k | 2 ∣ d ∧ Odd (k/d)}`!
      --Wait: `d ↦ 2 * d` is a BIJECTION from `{d ∣ k | 2 ∣ d ∧ Even (k/d)}` onto `{d ∣ k | 4 ∣ d}`!!
      -- Check! If `2 ∣ d` and `2 ∣ (k/d)`, then `2 * d ∣ k` and `4 ∣ 2 * d`, and `2 * d = d + d`!!
      -- WAIT A SECOND!! THAT'S A 5-LINE TELESCOPING SUM:
      -- `∑_{d ∈ S} (2*d) - ∑_{d ∈ S} d = ∑_{d ∈ S} d` -> NO! Look at:
      -- For `d ∈ {d ∣ k | 2 ∣ d}`:
      -- `LHS = ∑_{d ∈ S_od} d - ∑_{d ∈ S_ev} d`
      -- Notice `S_ev ∪ S_od = {d ∣ k | 2 ∣ d}` (disjoint)!
      -- So `LHS = ∑_{d ∈ {2 ∣ d}} d - 2 * ∑_{d ∈ S_ev} d`!
      -- AND `2 * ∑_{d ∈ S_ev} d = ∑_{d ∈ S_ev} (2 * d) = ∑_{d' ∈ {4 ∣ d'}} d'` (by `d ↦ 2 * d`)!!
      -- THEREFORE `LHS = ∑_{d ∈ {2 ∣ d}} d - ∑_{d' ∈ {4 ∣ d'}} d' = ∑_{d ∈ {2 ∣ d ∧ ¬ 4 ∣ d}} d`!!
      -- **OH!! MY!! GOD!! ZERO 2-ADIC VALUATION NEEDED!! 6 LINES TOTAL!!**
      have hterm_alt : ∀ d ∈ k.divisors.filter (fun d => 2 ∣ d),
          -(d : ℤ) * (-1 : ℤ) ^ (k / d) = (d : ℤ) - if 2 ∣ (k / d) then 2 * (d : ℤ) else 0 := by
        intro d _
        by_cases h2q : 2 ∣ k / d
        · rw [if_pos h2q, (even_iff_two_dvd.mpr h2q).neg_one_pow]; ring
        · have hoddq : Odd (k / d) := Nat.odd_iff.mpr (by omega)
          rw [if_neg h2q, hoddq.neg_one_pow]; ring
      rw [Finset.sum_congr rfl hterm_alt, Finset.sum_sub_distrib, ← Finset.sum_filter]
      have hbij2 : (∑ d ∈ (k.divisors.filter (fun d => 2 ∣ d)).filter (fun d => 2 ∣ k / d), 2 * (d : ℤ)) =
          ∑ d' ∈ k.divisors.filter (fun d => 4 ∣ d), (d' : ℤ) := by
        refine Finset.sum_bij (fun d _ => 2 * d) ?_ ?_ ?_ ?_
        · intro d hd
          obtain ⟨hd2, hq2⟩ := Finset.mem_filter.mp hd
          obtain ⟨hdk, h2d⟩ := Finset.mem_filter.mp hd2
          have hdk' := (Nat.mem_divisors.mp hdk).1
          obtain ⟨q, hq⟩ := hq2
          have h2dk : 2 * d ∣ k := ⟨q, by
            have hk_eq : d * (k / d) = k := Nat.mul_div_cancel' hdk'
            rw [hq] at hk_eq; linarith⟩
          have h4d : 4 ∣ 2 * d := by obtain ⟨m, rfl⟩ := h2d; exact ⟨m, by ring⟩
          exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h2dk, hk0⟩, h4d⟩
        · intro d1 _ d2 _ h; omega
        · intro d' hd'
          obtain ⟨hdk, ⟨m, rfl⟩⟩ := Finset.mem_filter.mp hd'
          have hdk' := (Nat.mem_divisors.mp hdk).1
          obtain ⟨q, hq⟩ := hdk'
          have h2m_dvd : 2 * m ∣ k := ⟨2 * q, by linarith⟩
          have hq_div : k / (2 * m) = 2 * q := by
            have hm0 : 0 < 2 * m := by
              by_contra h0; have : m = 0 := by omega
              subst this; simp at hq; exact hk0 hq
            rw [show k = (2 * m) * (2 * q) by linarith, Nat.mul_div_cancel_left _ hm0]
          refine ⟨2 * m, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h2m_dvd, hk0⟩, ⟨m, rfl⟩⟩,
            ⟨q, hq_div⟩⟩, by ring⟩
        · intro d _; push_cast; ring
      rw [hbij2]
      have hsplit2 : (∑ d ∈ k.divisors.filter (fun d => 2 ∣ d), (d : ℤ)) =
          (∑ d ∈ k.divisors.filter (fun d => 2 ∣ d ∧ ¬ 4 ∣ d), (d : ℤ)) +
          (∑ d ∈ k.divisors.filter (fun d => 4 ∣ d), (d : ℤ)) := by
        rw [← Finset.sum_union]
        · congr 1; ext d; simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hd, h2d⟩
            by_cases h4d : 4 ∣ d
            · right; exact ⟨hd, h4d⟩
            · left; exact ⟨hd, h2d, h4d⟩
          · rintro (⟨hd, h2d, _⟩ | ⟨hd, h4d⟩)
            · exact ⟨hd, h2d⟩
            · exact ⟨hd, dvd_trans ⟨2, rfl⟩ h4d⟩
        · rw [Finset.disjoint_left]; intro d h1 h2
          exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2
      linarith
    · rw [if_neg h4n]
      apply Finset.sum_eq_zero
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hnd1 : ¬ 8 * m ∣ n := fun h => h4n (dvd_trans ⟨2 * m, by ring⟩ h)
      have hnd2 : ¬ 8 * m - 4 ∣ n := fun h => h4n (dvd_trans ⟨2 * m - 1, by omega⟩ h)
      rw [if_neg (fun h => hnd1 h.2), if_neg (fun h => hnd2 h.2)]; ring

/-- 3×3 Wronskian determinant `W(u, v, w) = det [[u, D u, D² u], [v, D v, D² v], [w, D w, D² w]]`. -/
def W3 (u v w : PowerSeries ℤ) : PowerSeries ℤ :=
  u * (D v * D (D w) - D (D v) * D w) -
  v * (D u * D (D w) - D (D u) * D w) +
  w * (D u * D (D v) - D (D u) * D v)

lemma coeff_zero_θ4 : coeff 0 θ4 = 1 := by
  simp only [θ4, f3, f1, map_sub, coeff_mk, intSym, Nat.cast_zero, neg_zero, Finset.Icc_self,
    Finset.sum_singleton]
  decide

/-- **4-Line Wronskian Identity**: `W3 θ2 θ3 θ4 = 3 * (θ2 * θ3 * θ4) ^ 5`! -/
theorem W3_θ2_θ3_θ4
    (hE1 : D θ2 * θ4 - θ2 * D θ4 = θ2 * θ4 * θ3 ^ 4)
    (hE2 : D θ3 * θ4 - θ3 * D θ4 = θ3 * θ4 * θ2 ^ 4)
    (hE4 : θ3 ^ 4 - θ4 ^ 4 = θ2 ^ 4) :
    W3 θ2 θ3 θ4 = (3 : ℤ) • (θ2 * θ3 * θ4) ^ 5 := by
  -- First deduce `hE3 : D θ2 * θ3 - θ2 * D θ3 = θ2 * θ3 * θ4 ^ 4` by canceling `θ4`!
  have hE3 : D θ2 * θ3 - θ2 * D θ3 = θ2 * θ3 * θ4 ^ 4 := by
    apply mul_left_cancel_of_coeff_zero_one coeff_zero_θ4
    calc θ4 * (D θ2 * θ3 - θ2 * D θ3)
        = (D θ2 * θ4 - θ2 * D θ4) * θ3 - (D θ3 * θ4 - θ3 * D θ4) * θ2 := by ring
      _ = (θ2 * θ4 * θ3 ^ 4) * θ3 - (θ3 * θ4 * θ2 ^ 4) * θ2 := by rw [hE1, hE2]
      _ = θ4 * (θ2 * θ3 * (θ3 ^ 4 - θ2 ^ 4)) := by ring
      _ = θ4 * (θ2 * θ3 * θ4 ^ 4) := by rw [show θ3 ^ 4 - θ2 ^ 4 = θ4 ^ 4 by linear_combination hE4]
  -- Differentiate `hE1` and `hE2`!
  have hDE1 : D (D θ2) * θ4 - θ2 * D (D θ4) =
      (D θ2 * θ4 + θ2 * D θ4) * θ3 ^ 4 + (4 : ℤ) • (θ2 * θ4 * θ3 ^ 3 * D θ3) := by
    have h := congrArg D hE1
    rw [D_sub, D_mul, D_mul, D_mul, D_mul, D_pow θ3 3] at h
    simp only [zsmul_eq_mul, Int.cast_ofNat] at h ⊢
    linear_combination h
  have hDE2 : D (D θ3) * θ4 - θ3 * D (D θ4) =
      (D θ3 * θ4 + θ3 * D θ4) * θ2 ^ 4 + (4 : ℤ) • (θ3 * θ4 * θ2 ^ 3 * D θ2) := by
    have h := congrArg D hE2
    rw [D_sub, D_mul, D_mul, D_mul, D_mul, D_pow θ2 3] at h
    simp only [zsmul_eq_mul, Int.cast_ofNat] at h ⊢
    linear_combination h
  -- Sylvester 2×2 identity: `θ4 * W3 θ2 θ3 θ4 = A1 * B2 - A2 * B1`, then cancel `θ4`!
  apply mul_left_cancel_of_coeff_zero_one coeff_zero_θ4
  have hsylv : θ4 * W3 θ2 θ3 θ4 =
      (D θ2 * θ4 - θ2 * D θ4) * (D (D θ3) * θ4 - θ3 * D (D θ4)) -
      (D θ3 * θ4 - θ3 * D θ4) * (D (D θ2) * θ4 - θ2 * D (D θ4)) := by
    unfold W3; ring
  rw [hsylv, hE1, hE2, hDE1, hDE2]
  simp only [zsmul_eq_mul, Int.cast_ofNat]
  calc θ2 * θ4 * θ3 ^ 4 * ((D θ3 * θ4 + θ3 * D θ4) * θ2 ^ 4 + 4 * (θ3 * θ4 * θ2 ^ 3 * D θ2)) -
        θ3 * θ4 * θ2 ^ 4 * ((D θ2 * θ4 + θ2 * D θ4) * θ3 ^ 4 + 4 * (θ2 * θ4 * θ3 ^ 3 * D θ3))
      = 3 * θ2 ^ 4 * θ3 ^ 4 * θ4 ^ 2 * (D θ2 * θ3 - θ2 * D θ3) := by ring
    _ = 3 * θ2 ^ 4 * θ3 ^ 4 * θ4 ^ 2 * (θ2 * θ3 * θ4 ^ 4) := by rw [hE3]
    _ = θ4 * (3 * (θ2 * θ3 * θ4) ^ 5) := by ring

/-- Change of basis `θ2 = f2, θ3 = f3 + f1, θ4 = f3 - f1`: `W3 θ2 θ3 θ4 = (-2) • W3 f1 f2 f3`! -/
lemma W3_θ_eq_neg_two_W3_f : W3 θ2 θ3 θ4 = (-2 : ℤ) • W3 f1 f2 f3 := by
  simp only [θ2, θ3, θ4, W3, D_add, D_sub, zsmul_eq_mul, Int.cast_neg, Int.cast_ofNat]
  ring

/-- Coefficient of `W3 f1 f2 f3` at `n` equals `∑_{(a,b,c) ∈ A3Tuples n} P3 a b c`! -/
lemma coeff_W3_f (n : ℕ) :
    coeff n (W3 f1 f2 f3) =
      ∑ a ∈ intSym n, ∑ b ∈ intSym n, ∑ c ∈ intSym n,
        if a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) ∧ a % 4 = 2 ∧ b % 2 = 1 ∧ c % 4 = 0 then
          (a ^ 2 - b ^ 2) * (b ^ 2 - c ^ 2) * (c ^ 2 - a ^ 2)
        else 0 := by
  -- Expand `coeff n (u * v * w)` as a triple sum over `i + j + k = n`!
  have htriple : ∀ u v w : PowerSeries ℤ,
      coeff n (u * v * w) =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          if i + j + k = n then coeff i u * coeff j v * coeff k w else 0 := by
    intro u v w
    rw [coeff_mul]
    have h1 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        coeff p.1 (u * v) * coeff p.2 w =
          ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
            if i + j = p.1 then coeff i u * coeff j v * coeff p.2 w else 0 := by
      intro p hp
      have hp1 : p.1 ≤ n := by have := mem_antidiag.mp hp; omega
      rw [coeff_mul, Finset.sum_mul]
      symm
      rw [← Finset.sum_product']
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun q _ => q) ?_ ?_ ?_ ?_
      · intro q hq
        obtain ⟨_, heq⟩ := Finset.mem_filter.mp hq
        exact mem_antidiag.mpr heq
      · intro _ _ _ _ h; exact h
      · intro q hq
        have hsum := mem_antidiag.mp hq
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩, hsum⟩, rfl⟩
      · intro _ _; rfl
    rw [Finset.sum_congr rfl h1]
    have h2 : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          if i + j = p.1 then coeff i u * coeff j v * coeff p.2 w else 0) =
        ∑ k ∈ Finset.range (n + 1),
          ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
            if i + j + k = n then coeff i u * coeff j v * coeff k w else 0 := by
      refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
      · intro p hp; exact Finset.mem_range.mpr (by have := mem_antidiag.mp hp; omega)
      · intro p1 h1 p2 h2 heq
        have s1 := mem_antidiag.mp h1; have s2 := mem_antidiag.mp h2
        ext <;> omega
      · intro k hk
        exact ⟨(n - k, k), mem_antidiag.mpr (by have := Finset.mem_range.mp hk; omega), rfl⟩
      · intro p hp
        have hs := mem_antidiag.mp hp
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hiff : i + j = p.1 ↔ i + j + p.2 = n := by omega
        simp only [hiff]
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hW_expand : W3 f1 f2 f3 =
      f1 * D f2 * D (D f3) - f1 * D (D f2) * D f3 -
      D f1 * f2 * D (D f3) + D (D f1) * f2 * D f3 +
      D f1 * D (D f2) * f3 - D (D f1) * D f2 * f3 := by
    unfold W3; ring
  rw [hW_expand, map_sub, map_add, map_add, map_sub, map_sub,
    htriple, htriple, htriple, htriple, htriple, htriple]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, coeff_D]
  have hcomb : ∀ i j k : ℕ,
      (if i + j + k = n then coeff i f1 * ((j : ℤ) * coeff j f2) * ((k : ℤ) * ((k : ℤ) * coeff k f3)) else 0) -
      (if i + j + k = n then coeff i f1 * ((j : ℤ) * ((j : ℤ) * coeff j f2)) * ((k : ℤ) * coeff k f3) else 0) -
      (if i + j + k = n then ((i : ℤ) * coeff i f1) * coeff j f2 * ((k : ℤ) * ((k : ℤ) * coeff k f3)) else 0) +
      (if i + j + k = n then ((i : ℤ) * ((i : ℤ) * coeff i f1)) * coeff j f2 * ((k : ℤ) * coeff k f3) else 0) +
      (if i + j + k = n then ((i : ℤ) * coeff i f1) * ((j : ℤ) * ((j : ℤ) * coeff j f2)) * coeff k f3 else 0) -
      (if i + j + k = n then ((i : ℤ) * ((i : ℤ) * coeff i f1)) * ((j : ℤ) * coeff j f2) * coeff k f3 else 0) =
      if i + j + k = n then
        coeff i f1 * coeff j f2 * coeff k f3 * (((i : ℤ) - j) * ((j : ℤ) - k) * ((k : ℤ) - i))
      else 0 := by
    intro i j k; split_ifs <;> ring
  simp only [hcomb]
  -- Now expand `coeff i f1`, `coeff j f2`, `coeff k f3` into sums over `a, b, c ∈ intSym n`!
  have hf1_eq : ∀ i ≤ n, coeff i f1 = ∑ a ∈ intSym n, if a % 4 = 2 ∧ a ^ 2 = (i : ℤ) then 1 else 0 := by
    intro i hi; simp only [f1, coeff_mk]
    refine Finset.sum_subset (fun a ha => by simp only [intSym, Finset.mem_Icc] at ha ⊢; omega) ?_
    intro a _ hnot; simp only [intSym, Finset.mem_Icc] at hnot
    rw [if_neg]; rintro ⟨_, hsq⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp at hsq; omega
    · have : (1 : ℤ) ≤ i := by omega
      have : -(i : ℤ) ≤ a ∧ a ≤ (i : ℤ) := by constructor <;> nlinarith
      omega
  have hf2_eq : ∀ j ≤ n, coeff j f2 = ∑ b ∈ intSym n, if b % 2 = 1 ∧ b ^ 2 = (j : ℤ) then 1 else 0 := by
    intro j hj; simp only [f2, coeff_mk]
    refine Finset.sum_subset (fun b hb => by simp only [intSym, Finset.mem_Icc] at hb ⊢; omega) ?_
    intro b _ hnot; simp only [intSym, Finset.mem_Icc] at hnot
    rw [if_neg]; rintro ⟨_, hsq⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp at hsq; omega
    · have : (1 : ℤ) ≤ j := by omega
      have : -(j : ℤ) ≤ b ∧ b ≤ (j : ℤ) := by constructor <;> nlinarith
      omega
  have hf3_eq : ∀ k ≤ n, coeff k f3 = ∑ c ∈ intSym n, if c % 4 = 0 ∧ c ^ 2 = (k : ℤ) then 1 else 0 := by
    intro k hk; simp only [f3, coeff_mk]
    refine Finset.sum_subset (fun c hc => by simp only [intSym, Finset.mem_Icc] at hc ⊢; omega) ?_
    intro c _ hnot; simp only [intSym, Finset.mem_Icc] at hnot
    rw [if_neg]; rintro ⟨_, hsq⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp at hsq; omega
    · have : (1 : ℤ) ≤ k := by omega
      have : -(k : ℤ) ≤ c ∧ c ≤ (k : ℤ) := by constructor <;> nlinarith
      omega
  have hstep : (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      if i + j + k = n then
        coeff i f1 * coeff j f2 * coeff k f3 * (((i : ℤ) - j) * ((j : ℤ) - k) * ((k : ℤ) - i))
      else 0) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        ∑ a ∈ intSym n, ∑ b ∈ intSym n, ∑ c ∈ intSym n,
          if i + j + k = n ∧ (a % 4 = 2 ∧ a ^ 2 = (i : ℤ)) ∧ (b % 2 = 1 ∧ b ^ 2 = (j : ℤ)) ∧ (c % 4 = 0 ∧ c ^ 2 = (k : ℤ)) then
            (a ^ 2 - b ^ 2) * (b ^ 2 - c ^ 2) * (c ^ 2 - a ^ 2)
          else 0 := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
    rw [hf1_eq i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
        hf2_eq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
        hf3_eq k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    by_cases hijk : i + j + k = n
    · rw [if_pos hijk]
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show (if a % 4 = 2 ∧ a ^ 2 = (i : ℤ) then (1 : ℤ) else 0) *
          (∑ b ∈ intSym n, if b % 2 = 1 ∧ b ^ 2 = (j : ℤ) then (1 : ℤ) else 0) =
          ∑ b ∈ intSym n, (if a % 4 = 2 ∧ a ^ 2 = (i : ℤ) then (1 : ℤ) else 0) *
            (if b % 2 = 1 ∧ b ^ 2 = (j : ℤ) then (1 : ℤ) else 0) by rw [Finset.mul_sum],
        Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases ha : a % 4 = 2 ∧ a ^ 2 = (i : ℤ)
      · by_cases hb : b % 2 = 1 ∧ b ^ 2 = (j : ℤ)
        · by_cases hc : c % 4 = 0 ∧ c ^ 2 = (k : ℤ)
          · rw [if_pos ha, if_pos hb, if_pos hc, if_pos ⟨hijk, ha, hb, hc⟩, ← ha.2, ← hb.2, ← hc.2]; ring
          · rw [if_pos ha, if_pos hb, if_neg hc]
            rw [if_neg (show ¬ (i + j + k = n ∧ (a % 4 = 2 ∧ a ^ 2 = (i : ℤ)) ∧ (b % 2 = 1 ∧ b ^ 2 = (j : ℤ)) ∧ (c % 4 = 0 ∧ c ^ 2 = (k : ℤ))) from fun h => hc h.2.2.2)]; ring
        · rw [if_pos ha, if_neg hb]
          rw [if_neg (show ¬ (i + j + k = n ∧ (a % 4 = 2 ∧ a ^ 2 = (i : ℤ)) ∧ (b % 2 = 1 ∧ b ^ 2 = (j : ℤ)) ∧ (c % 4 = 0 ∧ c ^ 2 = (k : ℤ))) from fun h => hb h.2.2.1)]; ring
      · rw [if_neg ha]
        rw [if_neg (show ¬ (i + j + k = n ∧ (a % 4 = 2 ∧ a ^ 2 = (i : ℤ)) ∧ (b % 2 = 1 ∧ b ^ 2 = (j : ℤ)) ∧ (c % 4 = 0 ∧ c ^ 2 = (k : ℤ))) from fun h => ha h.2.1)]; ring
    · rw [if_neg hijk]
      symm; apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro c _
      rw [if_neg (fun h => hijk h.1)]
  rw [hstep]
  -- Swap the `(i, j, k)` sums inside the `(a, b, c)` sums!
  trans (∑ a ∈ intSym n, ∑ b ∈ intSym n, ∑ c ∈ intSym n,
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        if i + j + k = n ∧ (a % 4 = 2 ∧ a ^ 2 = (i : ℤ)) ∧ (b % 2 = 1 ∧ b ^ 2 = (j : ℤ)) ∧ (c % 4 = 0 ∧ c ^ 2 = (k : ℤ)) then
          (a ^ 2 - b ^ 2) * (b ^ 2 - c ^ 2) * (c ^ 2 - a ^ 2)
        else 0)
  · simp_rw [Finset.sum_comm (s := Finset.range (n + 1)) (t := intSym n)]
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    by_cases hgood : a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) ∧ a % 4 = 2 ∧ b % 2 = 1 ∧ c % 4 = 0
    · rw [if_pos hgood]
      have ha_nat : ((a.natAbs ^ 2 : ℕ) : ℤ) = a ^ 2 := by push_cast; exact sq_abs a
      have hb_nat : ((b.natAbs ^ 2 : ℕ) : ℤ) = b ^ 2 := by push_cast; exact sq_abs b
      have hc_nat : ((c.natAbs ^ 2 : ℕ) : ℤ) = c ^ 2 := by push_cast; exact sq_abs c
      have hsum_nat : a.natAbs ^ 2 + b.natAbs ^ 2 + c.natAbs ^ 2 = n := by
        have : ((a.natAbs ^ 2 + b.natAbs ^ 2 + c.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
          push_cast; rw [sq_abs, sq_abs, sq_abs]; exact hgood.1
        exact_mod_cast this
      rw [Finset.sum_eq_single (a.natAbs ^ 2)]
      · rw [Finset.sum_eq_single (b.natAbs ^ 2)]
        · rw [Finset.sum_eq_single (c.natAbs ^ 2)]
          · rw [if_pos ⟨hsum_nat, ⟨hgood.2.1, ha_nat.symm⟩, ⟨hgood.2.2.1, hb_nat.symm⟩, ⟨hgood.2.2.2, hc_nat.symm⟩⟩]
          · intro k _ hne; rw [if_neg]; rintro ⟨_, _, _, _, hk⟩
            apply hne; exact_mod_cast (hk.symm.trans hc_nat.symm)
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · intro j _ hne; apply Finset.sum_eq_zero; intro k _; rw [if_neg]; rintro ⟨_, _, ⟨_, hj⟩, _⟩
          apply hne; exact_mod_cast (hj.symm.trans hb_nat.symm)
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · intro i _ hne; apply Finset.sum_eq_zero; intro j _; apply Finset.sum_eq_zero; intro k _
        rw [if_neg]; rintro ⟨_, ⟨_, hi⟩, _⟩
        apply hne; exact_mod_cast (hi.symm.trans ha_nat.symm)
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [if_neg hgood]
      apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _; apply Finset.sum_eq_zero; intro k _
      rw [if_neg]; rintro ⟨hijk, ⟨ha, hai⟩, ⟨hb, hbj⟩, ⟨hc, hck⟩⟩
      apply hgood
      refine ⟨?_, ha, hb, hc⟩
      have : ((i + j + k : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hijk
      push_cast at this; linarith

/-- **Macdonald `A_3` Identity (Exact Coefficient Form)**:
For every `k : ℕ`, `-48 * coeff k (∏ m ∈ Icc 1 k, (1 - X^m)^15) = coeff (8 * k + 5) (W3 f1 f2 f3)`! -/
theorem macdonald_A3_coeff
    (hθ2_4 : ∀ n : ℕ, coeff n (θ2 ^ 4) =
      if 4 ∣ n ∧ Odd (n / 4) then 16 * ∑ d ∈ (n / 4).divisors, (d : ℤ) else 0)
    (hθ3_4 : ∀ n : ℕ, coeff n (θ3 ^ 4) =
      if n = 0 then 1
      else if 4 ∣ n then 8 * ∑ d ∈ (n / 4).divisors.filter (fun d => ¬ 4 ∣ d), (d : ℤ)
      else 0)
    (hE4 : θ3 ^ 4 - θ4 ^ 4 = θ2 ^ 4)
    (k : ℕ) :
    -48 * coeff k (∏ m ∈ Finset.Icc 1 k, ((1 : PowerSeries ℤ) - X ^ m) ^ 15) =
      coeff (8 * k + 5) (W3 f1 f2 f3) := by
  have hW : W3 θ2 θ3 θ4 = (3 : ℤ) • (θ2 * θ3 * θ4) ^ 5 :=
    W3_θ2_θ3_θ4 (wronskian_θ2_θ4 hθ3_4) (wronskian_θ3_θ4 hθ2_4) hE4
  rw [W3_θ_eq_neg_two_W3_f] at hW
  have hc := congrArg (coeff (8 * k + 5)) hW
  simp only [coeff_zsmul'] at hc
  -- Pick `M = 2 * k + 2` so `8 * k + 5 ≤ 4 * M`!
  set M := 2 * k + 2
  have hpow5_congr : ∀ (a b : PowerSeries ℤ) (N : ℕ),
      (∀ i ≤ N, coeff i a = coeff i b) → ∀ r : ℕ, ∀ i ≤ N, coeff i (a ^ r) = coeff i (b ^ r) := by
    intro a b N hab r
    induction r with
    | zero => intro _ _; rfl
    | succ r ih =>
      intro i hi
      rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hs := mem_antidiag.mp hp
      rw [ih p.1 (by omega), hab p.2 (by omega)]
  have h5 := hpow5_congr (θ2 * θ3 * θ4) ((2 : ℤ) • X * (substPow 8 (prodEta M)) ^ 3) (8 * k + 5)
    (fun i hi => coeff_θ2_θ3_θ4 (M := M) (by omega)) 5 (8 * k + 5) (le_refl _)
  rw [h5] at hc
  have hpow_simp : ((2 : ℤ) • (X : PowerSeries ℤ) * (substPow 8 (prodEta M)) ^ 3) ^ 5 =
      (32 : ℤ) • (substPow 8 (prodEta M ^ 15) * X ^ 5) := by
    rw [mul_pow, smul_pow, ← pow_mul, ← substPow_pow (by decide : 0 < 8)]
    norm_num; ring
  rw [hpow_simp, coeff_zsmul', coeff_mul_X_pow', if_pos (by omega),
    show 8 * k + 5 - 5 = 8 * k by omega, coeff_substPow, if_pos ⟨k, rfl⟩,
    Nat.mul_div_cancel_left k (by decide : 0 < 8)] at hc
  -- Finally drop factors `m > k` from `prodEta M ^ 15`!
  have hprod_pow : prodEta M ^ 15 = ∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - X ^ m) ^ 15 := by
    rw [prodEta, Finset.prod_pow]
  have hdrop : coeff k (∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - X ^ m) ^ 15) =
      coeff k (∏ m ∈ Finset.Icc 1 k, ((1 : PowerSeries ℤ) - X ^ m) ^ 15) := by
    have hsplit : (∏ m ∈ Finset.Icc 1 M, ((1 : PowerSeries ℤ) - X ^ m) ^ 15) =
        (∏ m ∈ Finset.Icc 1 k, ((1 : PowerSeries ℤ) - X ^ m) ^ 15) *
        ∏ m ∈ Finset.Ico (k + 1) (M + 1), ((1 : PowerSeries ℤ) - X ^ m) ^ 15 := by
      rw [show Finset.Icc 1 M = Finset.Ico 1 (M + 1) by ext x; simp,
        show Finset.Icc 1 k = Finset.Ico 1 (k + 1) by ext x; simp,
        ← Finset.prod_Ico_consecutive _ (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ M + 1)]
    rw [hsplit]
    have htail : ∀ (b : ℕ) (f : PowerSeries ℤ),
        coeff k (f * ∏ m ∈ Finset.Ico (k + 1) b, ((1 : PowerSeries ℤ) - X ^ m) ^ 15) = coeff k f := by
      intro b f
      induction b with
      | zero => simp
      | succ b ih =>
        by_cases h : k + 1 ≤ b
        · rw [Finset.prod_Ico_succ_top h, ← mul_assoc]
          have hpow : ∀ (r : ℕ) (g : PowerSeries ℤ), coeff k (g * ((1 : PowerSeries ℤ) - X ^ b) ^ r) = coeff k g := by
            intro r; induction r with
            | zero => intro g; simp
            | succ r ihr =>
              intro g; rw [pow_succ, ← mul_assoc, coeff_mul_one_sub_X_pow_of_lt (by omega), ihr]
          rw [hpow, ih]
        · rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty, mul_one]
    exact htail (M + 1) _
  rw [hprod_pow, hdrop] at hc
  linarith

end

end OeisA322043Part2

namespace OeisA322043Bridge

open Finset PowerSeries OeisA322043Part1 OeisA322043Part2

open scoped Classical in
private lemma LSet_card_eq_LTuples_card (n : ℕ) : (LSet n).card = (LTuples n).card := by
  unfold LSet
  exact Finset.card_image_of_injective (LTuples n) ofInt4_injective

private lemma LTuples_zero_card : (LTuples 0).card = 1 := by
  have h : LTuples 0 = {(0, 0, 0, 0)} := by
    ext ⟨a, b, c, d⟩
    simp only [LTuples, Finset.mem_filter, Finset.mem_product, mem_intSymIcc,
      Finset.mem_singleton, Prod.mk.injEq, Nat.cast_zero, neg_zero]
    constructor
    · rintro ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩, ⟨hd1, hd2⟩⟩, _⟩
      exact ⟨by omega, by omega, by omega, by omega⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      norm_num
  rw [h, Finset.card_singleton]

private lemma mem_antidiag' {n : ℕ} {p : ℕ × ℕ} :
    p ∈ Finset.HasAntidiagonal.antidiagonal n ↔ p.1 + p.2 = n :=
  Finset.HasAntidiagonal.mem_antidiagonal

private lemma coeff_theta_pow_four (w : ℤ → ℤ) (n : ℕ) :
    coeff n ((PowerSeries.mk fun k => ∑ x ∈ intSym k, if x ^ 2 = (k : ℤ) then w x else 0) ^ 4) =
      ∑ p ∈ LTuples n, w p.1 * w p.2.1 * w p.2.2.1 * w p.2.2.2 := by
  set S : PowerSeries ℤ := PowerSeries.mk fun k => ∑ x ∈ intSym k, if x ^ 2 = (k : ℤ) then w x else 0
  have hS_ext : ∀ k ≤ n, coeff k S = ∑ x ∈ intSym n, if x ^ 2 = (k : ℤ) then w x else 0 := by
    intro k hk
    simp only [S, coeff_mk]
    refine Finset.sum_subset (fun x hx => by simp only [intSym, Finset.mem_Icc] at hx ⊢; omega) ?_
    intro x _ hnot
    simp only [intSym, Finset.mem_Icc] at hnot
    rw [if_neg]; intro hsq
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp at hsq; omega
    · have hk1 : (1 : ℤ) ≤ k := by omega
      have : -(k : ℤ) ≤ x ∧ x ≤ (k : ℤ) := by constructor <;> nlinarith
      omega
  have hS2 : ∀ m ≤ n, coeff m (S * S) =
      ∑ x ∈ intSym n, ∑ y ∈ intSym n, if x ^ 2 + y ^ 2 = (m : ℤ) then w x * w y else 0 := by
    intro m hm
    rw [PowerSeries.coeff_mul]
    have hstep : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, coeff p.1 S * coeff p.2 S) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, ∑ x ∈ intSym n, ∑ y ∈ intSym n,
          if x ^ 2 = (p.1 : ℤ) ∧ y ^ 2 = (p.2 : ℤ) then w x * w y else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hs := mem_antidiag'.mp hp
      rw [hS_ext p.1 (by omega), hS_ext p.2 (by omega), Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hx : x ^ 2 = (p.1 : ℤ)
      · by_cases hy : y ^ 2 = (p.2 : ℤ)
        · rw [if_pos hx, if_pos hy, if_pos ⟨hx, hy⟩]
        · rw [if_pos hx, if_neg hy, if_neg (fun h => hy h.2), mul_zero]
      · rw [if_neg hx, zero_mul, if_neg (fun h => hx h.1)]
    rw [hstep]
    simp_rw [Finset.sum_comm (s := Finset.HasAntidiagonal.antidiagonal m) (t := intSym n)]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : x ^ 2 + y ^ 2 = (m : ℤ)
    · rw [if_pos hxy]
      have hx_nat : ((x.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 := by push_cast; exact sq_abs x
      have hy_nat : ((y.natAbs ^ 2 : ℕ) : ℤ) = y ^ 2 := by push_cast; exact sq_abs y
      have hsum : x.natAbs ^ 2 + y.natAbs ^ 2 = m := by
        have : ((x.natAbs ^ 2 + y.natAbs ^ 2 : ℕ) : ℤ) = (m : ℤ) := by
          push_cast; rw [sq_abs, sq_abs]; exact hxy
        exact_mod_cast this
      rw [Finset.sum_eq_single (x.natAbs ^ 2, y.natAbs ^ 2)]
      · rw [if_pos ⟨hx_nat.symm, hy_nat.symm⟩]
      · rintro ⟨a, b⟩ _ hne
        rw [if_neg]; rintro ⟨ha, hb⟩
        apply hne; ext
        · exact_mod_cast (ha.symm.trans hx_nat.symm)
        · exact_mod_cast (hb.symm.trans hy_nat.symm)
      · intro h; exact absurd (mem_antidiag'.mpr hsum) h
    · rw [if_neg hxy]
      apply Finset.sum_eq_zero; rintro ⟨a, b⟩ hab
      have hs := mem_antidiag'.mp hab
      rw [if_neg]; rintro ⟨ha, hb⟩
      apply hxy
      have : ((a + b : ℕ) : ℤ) = (m : ℤ) := by exact_mod_cast hs
      push_cast at this; linarith
  have hS4_eq : S ^ 4 = (S * S) * (S * S) := by ring
  rw [hS4_eq, PowerSeries.coeff_mul]
  have hstep4 : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 (S * S) * coeff p.2 (S * S)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ x ∈ intSym n, ∑ y ∈ intSym n, ∑ z ∈ intSym n, ∑ t ∈ intSym n,
          if x ^ 2 + y ^ 2 = (p.1 : ℤ) ∧ z ^ 2 + t ^ 2 = (p.2 : ℤ) then w x * w y * w z * w t else 0 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hs := mem_antidiag'.mp hp
    rw [hS2 p.1 (by omega), hS2 p.2 (by omega), Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h1 : x ^ 2 + y ^ 2 = (p.1 : ℤ)
    · by_cases h2 : z ^ 2 + t ^ 2 = (p.2 : ℤ)
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]; ring
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2), mul_zero]
    · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1)]
  rw [hstep4]
  simp_rw [Finset.sum_comm (s := Finset.HasAntidiagonal.antidiagonal n) (t := intSym n)]
  have hinner : (∑ x ∈ intSym n, ∑ y ∈ intSym n, ∑ z ∈ intSym n, ∑ t ∈ intSym n,
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        if x ^ 2 + y ^ 2 = (p.1 : ℤ) ∧ z ^ 2 + t ^ 2 = (p.2 : ℤ) then w x * w y * w z * w t else 0) =
      ∑ x ∈ intSym n, ∑ y ∈ intSym n, ∑ z ∈ intSym n, ∑ t ∈ intSym n,
        if x ^ 2 + y ^ 2 + z ^ 2 + t ^ 2 = (n : ℤ) then w x * w y * w z * w t else 0 := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases h4 : x ^ 2 + y ^ 2 + z ^ 2 + t ^ 2 = (n : ℤ)
    · rw [if_pos h4]
      have hxy_nat : ((x.natAbs ^ 2 + y.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 + y ^ 2 := by
        push_cast; rw [sq_abs, sq_abs]
      have hzt_nat : ((z.natAbs ^ 2 + t.natAbs ^ 2 : ℕ) : ℤ) = z ^ 2 + t ^ 2 := by
        push_cast; rw [sq_abs, sq_abs]
      have hsum : (x.natAbs ^ 2 + y.natAbs ^ 2) + (z.natAbs ^ 2 + t.natAbs ^ 2) = n := by
        have : (((x.natAbs ^ 2 + y.natAbs ^ 2) + (z.natAbs ^ 2 + t.natAbs ^ 2) : ℕ) : ℤ) = (n : ℤ) := by
          push_cast; rw [sq_abs, sq_abs, sq_abs, sq_abs]; linarith
        exact_mod_cast this
      rw [Finset.sum_eq_single (x.natAbs ^ 2 + y.natAbs ^ 2, z.natAbs ^ 2 + t.natAbs ^ 2)]
      · rw [if_pos ⟨hxy_nat.symm, hzt_nat.symm⟩]
      · rintro ⟨a, b⟩ _ hne
        rw [if_neg]; rintro ⟨ha, hb⟩
        apply hne; ext
        · exact_mod_cast (ha.symm.trans hxy_nat.symm)
        · exact_mod_cast (hb.symm.trans hzt_nat.symm)
      · intro h; exact absurd (mem_antidiag'.mpr hsum) h
    · rw [if_neg h4]
      apply Finset.sum_eq_zero; rintro ⟨a, b⟩ hab
      have hs := mem_antidiag'.mp hab
      rw [if_neg]; rintro ⟨ha, hb⟩
      apply h4
      have : ((a + b : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hs
      push_cast at this; linarith
  rw [hinner]
  unfold LTuples
  rw [Finset.sum_filter]
  have hI : intSym n = intSymIcc n := by ext x; simp only [intSym, Finset.mem_Icc, mem_intSymIcc]
  rw [hI]
  simp only [← Finset.sum_product']

private lemma coeff_S3_pow_four (n : ℕ) : coeff n (S3 ^ 4) = ((LSet n).card : ℤ) := by
  have h := coeff_theta_pow_four (fun _ => 1) n
  have hS3 : S3 = PowerSeries.mk (fun k => ∑ x ∈ intSym k, if x ^ 2 = (k : ℤ) then (1 : ℤ) else 0) := rfl
  rw [hS3, h]
  simp [LSet_card_eq_LTuples_card]

private lemma coeff_S4_pow_four (n : ℕ) : coeff n (S4 ^ 4) = (-1 : ℤ) ^ n * ((LSet n).card : ℤ) := by
  have h := coeff_theta_pow_four (fun x => (-1 : ℤ) ^ x.natAbs) n
  have hS4 : S4 = PowerSeries.mk (fun k => ∑ x ∈ intSym k, if x ^ 2 = (k : ℤ) then (-1 : ℤ) ^ x.natAbs else 0) := rfl
  rw [hS4, h, LSet_card_eq_LTuples_card, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsq : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 = (n : ℤ) := (Finset.mem_filter.mp hp).2
  have hpar : ∀ x : ℤ, (x.natAbs : ℤ) % 2 = (x ^ 2) % 2 := by
    intro x
    have h1 : (x.natAbs : ℤ) ^ 2 = x ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
    rw [← h1, sq, Int.mul_emod]
    have : (x.natAbs : ℤ) % 2 = 0 ∨ (x.natAbs : ℤ) % 2 = 1 := by omega
    rcases this with h0 | h0 <;> rw [h0] <;> decide
  have hsum_par : (p.1.natAbs + p.2.1.natAbs + p.2.2.1.natAbs + p.2.2.2.natAbs) % 2 = n % 2 := by
    have h1 := hpar p.1; have h2 := hpar p.2.1; have h3 := hpar p.2.2.1; have h4 := hpar p.2.2.2
    omega
  rw [← pow_add, ← pow_add, ← pow_add]
  have hneg1 : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
    intro a b hab
    rcases Nat.even_or_odd a with ha | ha
    · have hb : Even b := Nat.even_iff.mpr (by rw [← hab]; exact Nat.even_iff.mp ha)
      rw [ha.neg_one_pow, hb.neg_one_pow]
    · have hb : Odd b := Nat.odd_iff.mpr (by rw [← hab]; exact Nat.odd_iff.mp ha)
      rw [ha.neg_one_pow, hb.neg_one_pow]
  exact hneg1 _ _ hsum_par

private lemma coeff_θ2_pow_four_card (n : ℕ) :
    coeff n (θ2 ^ 4) =
      if 4 ∣ n ∧ Odd (n / 4) then 2 * ((LSet (n / 4)).card : ℤ) else 0 := by
  have hθ2 : θ2 = PowerSeries.mk (fun k => ∑ x ∈ intSym k, if x ^ 2 = (k : ℤ) then (if x % 2 = 1 then 1 else 0) else 0) := by
    ext k; simp only [θ2, f2, coeff_mk]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h1 : x % 2 = 1 <;> by_cases h2 : x ^ 2 = (k : ℤ) <;> simp [h1, h2]
  rw [hθ2, coeff_theta_pow_four]
  have hterm : ∀ p ∈ LTuples n,
      (if p.1 % 2 = 1 then (1 : ℤ) else 0) * (if p.2.1 % 2 = 1 then 1 else 0) *
      (if p.2.2.1 % 2 = 1 then 1 else 0) * (if p.2.2.2 % 2 = 1 then 1 else 0) =
      if p.1 % 2 = 1 ∧ p.2.1 % 2 = 1 ∧ p.2.2.1 % 2 = 1 ∧ p.2.2.2 % 2 = 1 then 1 else 0 := by
    intro p _
    by_cases h1 : p.1 % 2 = 1 <;> by_cases h2 : p.2.1 % 2 = 1 <;>
      by_cases h3 : p.2.2.1 % 2 = 1 <;> by_cases h4 : p.2.2.2 % 2 = 1 <;> simp [h1, h2, h3, h4]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases h4odd : 4 ∣ n ∧ Odd (n / 4)
  · rw [if_pos h4odd]
    obtain ⟨⟨m, rfl⟩, hm⟩ := h4odd
    rw [Nat.mul_div_cancel_left m (by decide : 0 < 4)] at hm ⊢
    rw [odd_four_sq_card hm]; push_cast; ring
  · rw [if_neg h4odd]
    have hempty : ((LTuples n).filter fun p => p.1 % 2 = 1 ∧ p.2.1 % 2 = 1 ∧ p.2.2.1 % 2 = 1 ∧ p.2.2.2 % 2 = 1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨hL, h1, h2, h3, h4⟩ := Finset.mem_filter.mp hp
      have hsq := (Finset.mem_filter.mp hL).2
      have hsq8 : ∀ x : ℤ, x % 2 = 1 → (x ^ 2) % 8 = 1 := by
        intro x hx
        have hq : x = 2 * (x / 2) + 1 := by omega
        have hmod : (x / 2) % 2 = 0 ∨ (x / 2) % 2 = 1 := by omega
        rcases hmod with hev | hodd
        · have hx4 : x = 4 * ((x / 2) / 2) + 1 := by omega
          rw [hx4]; have : (4 * ((x / 2) / 2) + 1) ^ 2 = 8 * (2 * ((x / 2) / 2) ^ 2 + (x / 2) / 2) + 1 := by ring
          rw [this]; omega
        · have hx4 : x = 4 * ((x / 2) / 2) + 3 := by omega
          rw [hx4]; have : (4 * ((x / 2) / 2) + 3) ^ 2 = 8 * (2 * ((x / 2) / 2) ^ 2 + 3 * ((x / 2) / 2) + 1) + 1 := by ring
          rw [this]; omega
      have e1 := hsq8 p.1 h1; have e2 := hsq8 p.2.1 h2; have e3 := hsq8 p.2.2.1 h3; have e4 := hsq8 p.2.2.2 h4
      have hn8 : n % 8 = 4 := by omega
      apply h4odd
      refine ⟨⟨n / 4, by omega⟩, ⟨n / 8, by omega⟩⟩
    rw [hempty]; simp

private lemma hθ3_4_bridge : ∀ n : ℕ, coeff n (θ3 ^ 4) =
    if n = 0 then 1
    else if 4 ∣ n then 8 * ∑ d ∈ (n / 4).divisors.filter (fun d => ¬ 4 ∣ d), (d : ℤ)
    else 0 := by
  intro n
  rw [θ3_eq_substPow_S3, ← substPow_pow (by decide : 0 < 4), coeff_substPow]
  by_cases hn0 : n = 0
  · subst hn0; simp [coeff_S3_pow_four, LSet_card_eq_LTuples_card, LTuples_zero_card]
  · rw [if_neg hn0]
    by_cases h4 : 4 ∣ n
    · rw [if_pos h4, if_pos h4, coeff_S3_pow_four]
      have hpos : 0 < n / 4 := by obtain ⟨m, rfl⟩ := h4; rw [Nat.mul_div_cancel_left _ (by decide : 0 < 4)]; omega
      rw [jacobi_four_squares (n / 4) hpos]; push_cast; rfl
    · rw [if_neg h4, if_neg h4]

private lemma hθ2_4_bridge : ∀ n : ℕ, coeff n (θ2 ^ 4) =
    if 4 ∣ n ∧ Odd (n / 4) then 16 * ∑ d ∈ (n / 4).divisors, (d : ℤ) else 0 := by
  intro n
  rw [coeff_θ2_pow_four_card]
  split_ifs with h
  · obtain ⟨_, hodd⟩ := h
    have hpos : 0 < n / 4 := by obtain ⟨k, hk⟩ := hodd; omega
    rw [jacobi_four_squares (n / 4) hpos]
    have hfilt : (n / 4).divisors.filter (fun d => ¬ 4 ∣ d) = (n / 4).divisors := by
      rw [Finset.filter_eq_self]
      intro d hd h4d
      have hdn := (Nat.mem_divisors.mp hd).1
      have h2 : 2 ∣ n / 4 := dvd_trans ⟨2, rfl⟩ (dvd_trans h4d hdn)
      obtain ⟨k, hk⟩ := hodd; omega
    rw [hfilt]; push_cast; ring
  · rfl

private lemma hE4_bridge : θ3 ^ 4 - θ4 ^ 4 = θ2 ^ 4 := by
  ext n
  rw [map_sub, θ3_eq_substPow_S3, θ4_eq_substPow_S4,
    ← substPow_pow (by decide : 0 < 4), ← substPow_pow (by decide : 0 < 4),
    coeff_substPow, coeff_substPow, coeff_θ2_pow_four_card]
  by_cases h4 : 4 ∣ n
  · rw [if_pos h4, if_pos h4, coeff_S3_pow_four, coeff_S4_pow_four]
    rcases Nat.even_or_odd (n / 4) with hev | hodd
    · rw [if_neg (fun h => Nat.not_odd_iff_even.mpr hev h.2), hev.neg_one_pow]; ring
    · rw [if_pos ⟨h4, hodd⟩, hodd.neg_one_pow]; ring
  · rw [if_neg h4, if_neg h4, if_neg (fun h => h4 h.1)]; ring

private lemma coeff_W3_f_eq_sA3 (n : ℕ) : coeff n (W3 f1 f2 f3) = sA3 n := by
  rw [coeff_W3_f]
  unfold sA3 P3
  rw [show (∑ a ∈ intSym n, ∑ b ∈ intSym n, ∑ c ∈ intSym n,
      if a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) ∧ a % 4 = 2 ∧ b % 2 = 1 ∧ c % 4 = 0 then
        (a ^ 2 - b ^ 2) * (b ^ 2 - c ^ 2) * (c ^ 2 - a ^ 2)
      else 0) =
      ∑ v ∈ intSym n ×ˢ intSym n ×ˢ intSym n,
        if v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = (n : ℤ) ∧ v.1 % 4 = 2 ∧ v.2.1 % 2 = 1 ∧ v.2.2 % 4 = 0 then
          (v.1 ^ 2 - v.2.1 ^ 2) * (v.2.1 ^ 2 - v.2.2 ^ 2) * (v.2.2 ^ 2 - v.1 ^ 2)
        else 0 by simp only [← Finset.sum_product']]
  rw [← Finset.sum_filter]
  congr 1
  ext ⟨a, b, c⟩
  simp only [Finset.mem_filter, Finset.mem_product, intSym, Finset.mem_Icc, mem_A3Tuples]
  constructor
  · exact fun h => h.2
  · rintro ⟨hsq, ha, hb, hc⟩
    have hbd : ∀ x : ℤ, x ^ 2 ≤ (n : ℤ) → -(n : ℤ) ≤ x ∧ x ≤ (n : ℤ) := by
      intro x hx
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at hx; have : x = 0 := by nlinarith
        omega
      · have hn1 : (1 : ℤ) ≤ n := by omega
        constructor <;> nlinarith
    exact ⟨⟨hbd a (by nlinarith [sq_nonneg b, sq_nonneg c]),
            hbd b (by nlinarith [sq_nonneg a, sq_nonneg c]),
            hbd c (by nlinarith [sq_nonneg a, sq_nonneg b])⟩, hsq, ha, hb, hc⟩

theorem Z_429_sq (m : ℕ) : OMA.S_oeis_a322043.Z (53 + 429 * m * (m + 1) / 2) := by
  unfold OMA.S_oeis_a322043.Z
  set k := 53 + 429 * m * (m + 1) / 2
  have hev : 2 ∣ m * (m + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self m)
  obtain ⟨t, ht⟩ := hev
  have hk_eq : 8 * k + 5 = 429 * (2 * m + 1) ^ 2 := by
    have hdiv : 429 * m * (m + 1) / 2 = 429 * t := by
      rw [mul_assoc, ht, show 429 * (2 * t) = 2 * (429 * t) by ring,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have hk' : k = 53 + 429 * t := by dsimp only [k]; rw [hdiv]
    rw [hk']
    have ht' : 2 * t = m * m + m := by linarith
    have : 4 * (m * m + m) = 4 * (2 * t) := by rw [ht']
    linarith
  have hmac := macdonald_A3_coeff hθ2_4_bridge hθ3_4_bridge hE4_bridge k
  rw [coeff_W3_f_eq_sA3, hk_eq, sA3_429_odd_sq m] at hmac
  omega

end OeisA322043Bridge


theorem OMA.solution : OMA.R_oeis_a322043_R1_H1_R1.H1 :=
  fun m _ _ => OeisA322043Bridge.Z_429_sq m
