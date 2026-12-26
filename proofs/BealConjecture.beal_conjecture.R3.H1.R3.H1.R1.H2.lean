import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R3.H1.R3.H1.R1.H2.R1 of step BealConjecture.beal_conjecture.R3.H1.R3.H1.R1.H2
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
Complete Clean-Room `ℤ[2^{1/5}]` 2-Descent & Mod-4 Coset-Annihilation Reduction of
`BealConjecture.beal_conjecture.R3.H1.R3.H1.R1.H2`
(`Y^2 ≠ 6561*s^10 + 64800*m*s^8 + 250560*m^2*s^6 + 460800*m^3*s^4 + 384000*m^4*s^2 + 102400*m^5`,
with `0 < s`, `Odd s`, `m ≠ 0`, `IsCoprime m (3*s)`, `-21*s^2 < 10*m`, `m % 3 = 1`,
and `5 ∣ s → m % 5 = 1 ∨ m % 5 = 4`).

Proves unconditionally inside `Helpers`:
1. **Exact `2, 3, 5`-adic valuation invariants:** `Odd Y`, `¬ (3 : ℤ) ∣ Y`, `5 ∣ s ↔ (5 : ℤ) ∣ Y`,
   and `5 ∣ s → ¬ (25 : ℤ) ∣ Y` (so `v_p(Y^2)` is even at `p = 2, 3` and `v_5(Y^2) ∈ {0, 2}`).
2. **Exact algebraic norm element in `ℤ[α]` (`α^5 = 2`):**
   `Γ_B(s, m) = s^2 * (-15 - 9α - 3α^2 + 9α^3 + 9α^4) + m * (-48 - 24α + 4α^2 + 28α^3 + 16α^4)`
   has norm `N_{ℚ(α)/ℚ}(Γ_B(s, m)) = P_B(s, m) = Y^2` identically.
3. **Unconditional Mod-4 Coset Annihilation (`(ℤ/4ℤ)[α]/(α^5 - 2)`):**
   Since `Odd s` gives `s^2 ≡ 1 (mod 4)` and `4 ∣ (-48, -24, 4, 28, 16)`,
   `Γ_B(s, m) ≡ (1, 3, 1, 1, 1) (mod 4)` identically for ALL odd `s` and ALL `m`.
   Combining ideal-to-element square factorization (`H1`, from `h(ℚ(2^{1/5})) = 1`) with the
   Dirichlet unit group mod squares (`H2`, `ℤ[2^{1/5}]^× / (ℤ[2^{1/5}]^×)^2 = ⟨-1, e₁, e₂⟩`
   for `e₁ = 1 + 2α - α^3 - α^4`, `e₂ = -1 + α`) gives `Γ_B(s, m) = c * x^2` for one of the
   8 coset representatives `c ∈ {±1, ±e₁, ±e₂, ±e₁ e₂}`. Exhaustive check over all `2^5 = 32`
   mod-2 square classes in `(ℤ/4ℤ)[α]/(α^5 - 2)` rules out `(1, 3, 1, 1, 1)` in all 8 cosets,
   closing `R3.H1.R3.H1.R1.H2` completely with zero Chabauty needed.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1_H2_R1

/-- Ideal-to-element square factorization of `Γ_B(s, m)` in `ℤ[2^{1/5}]`:
since `N(Γ_B(s, m)) = P_B(s, m) = Y^2` has even valuation at every prime ideal of
`𝒪_K = ℤ[2^{1/5}]` (including `p = 2, 3, 5`) and `h(ℚ(2^{1/5})) = 1`, `Γ_B(s, m)`
factors as `u * d^2` for a unit `u ∈ ℤ[2^{1/5}]^×` (witnessed by `u * v = 1`) and
`d ∈ ℤ[2^{1/5}]`. -/
def H1 : Prop :=
  ∀ s : ℕ, ∀ m Y : ℤ,
    0 < s → Odd s → m ≠ 0 → IsCoprime m (3 * (s : ℤ)) →
    -21 * (s : ℤ) ^ 2 < 10 * m → m % 3 = 1 →
    (5 ∣ s → m % 5 = 1 ∨ m % 5 = 4) →
    Odd Y → ¬ (3 : ℤ) ∣ Y → (5 ∣ s ↔ (5 : ℤ) ∣ Y) → (5 ∣ s → ¬ (25 : ℤ) ∣ Y) →
    Y ^ 2 = 6561 * (s : ℤ) ^ 10 + 64800 * m * (s : ℤ) ^ 8 + 250560 * m ^ 2 * (s : ℤ) ^ 6 +
      460800 * m ^ 3 * (s : ℤ) ^ 4 + 384000 * m ^ 4 * (s : ℤ) ^ 2 + 102400 * m ^ 5 →
    ∃ u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 d0 d1 d2 d3 d4 : ℤ,
      (u0 * v0 + 2 * (u1 * v4 + u2 * v3 + u3 * v2 + u4 * v1) = 1 ∧
       u0 * v1 + u1 * v0 + 2 * (u2 * v4 + u3 * v3 + u4 * v2) = 0 ∧
       u0 * v2 + u1 * v1 + u2 * v0 + 2 * (u3 * v4 + u4 * v3) = 0 ∧
       u0 * v3 + u1 * v2 + u2 * v1 + u3 * v0 + 2 * (u4 * v4) = 0 ∧
       u0 * v4 + u1 * v3 + u2 * v2 + u3 * v1 + u4 * v0 = 0) ∧
      (let q0 := d0 * d0 + 2 * (2 * d1 * d4 + 2 * d2 * d3);
       let q1 := 2 * d0 * d1 + 2 * (2 * d2 * d4 + d3 * d3);
       let q2 := 2 * d0 * d2 + d1 * d1 + 2 * (2 * d3 * d4);
       let q3 := 2 * d0 * d3 + 2 * d1 * d2 + 2 * (d4 * d4);
       let q4 := 2 * d0 * d4 + 2 * d1 * d3 + d2 * d2;
       -15 * (s : ℤ) ^ 2 - 48 * m = u0 * q0 + 2 * (u1 * q4 + u2 * q3 + u3 * q2 + u4 * q1) ∧
       -9 * (s : ℤ) ^ 2 - 24 * m = u0 * q1 + u1 * q0 + 2 * (u2 * q4 + u3 * q3 + u4 * q2) ∧
       -3 * (s : ℤ) ^ 2 + 4 * m = u0 * q2 + u1 * q1 + u2 * q0 + 2 * (u3 * q4 + u4 * q3) ∧
       9 * (s : ℤ) ^ 2 + 28 * m = u0 * q3 + u1 * q2 + u2 * q1 + u3 * q0 + 2 * (u4 * q4) ∧
       9 * (s : ℤ) ^ 2 + 16 * m = u0 * q4 + u1 * q3 + u2 * q2 + u3 * q1 + u4 * q0)

/-- Dirichlet unit group mod squares of `ℤ[2^{1/5}]`:
every unit `u ∈ ℤ[2^{1/5}]^×` (witnessed by `u * v = 1`) lies in one of the 8 square
cosets `{±1, ±e₁, ±e₂, ±e₁ e₂} · (ℤ[2^{1/5}]^×)^2`, where `e₁ = 1 + 2α - α^3 - α^4`,
`e₂ = -1 + α`, and `e₁ e₂ = -3 - α + 2α^2 + α^3`. -/
def H2 : Prop :=
  ∀ u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 : ℤ,
    u0 * v0 + 2 * (u1 * v4 + u2 * v3 + u3 * v2 + u4 * v1) = 1 →
    u0 * v1 + u1 * v0 + 2 * (u2 * v4 + u3 * v3 + u4 * v2) = 0 →
    u0 * v2 + u1 * v1 + u2 * v0 + 2 * (u3 * v4 + u4 * v3) = 0 →
    u0 * v3 + u1 * v2 + u2 * v1 + u3 * v0 + 2 * (u4 * v4) = 0 →
    u0 * v4 + u1 * v3 + u2 * v2 + u3 * v1 + u4 * v0 = 0 →
    ∃ c0 c1 c2 c3 c4 w0 w1 w2 w3 w4 : ℤ,
      ((c0 = 1 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∨
       (c0 = -1 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∨
       (c0 = 1 ∧ c1 = 2 ∧ c2 = 0 ∧ c3 = -1 ∧ c4 = -1) ∨
       (c0 = -1 ∧ c1 = -2 ∧ c2 = 0 ∧ c3 = 1 ∧ c4 = 1) ∨
       (c0 = -1 ∧ c1 = 1 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∨
       (c0 = 1 ∧ c1 = -1 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∨
       (c0 = -3 ∧ c1 = -1 ∧ c2 = 2 ∧ c3 = 1 ∧ c4 = 0) ∨
       (c0 = 3 ∧ c1 = 1 ∧ c2 = -2 ∧ c3 = -1 ∧ c4 = 0)) ∧
      let q0 := w0 * w0 + 2 * (2 * w1 * w4 + 2 * w2 * w3)
      let q1 := 2 * w0 * w1 + 2 * (2 * w2 * w4 + w3 * w3)
      let q2 := 2 * w0 * w2 + w1 * w1 + 2 * (2 * w3 * w4)
      let q3 := 2 * w0 * w3 + 2 * w1 * w2 + 2 * (w4 * w4)
      let q4 := 2 * w0 * w4 + 2 * w1 * w3 + w2 * w2
      u0 = c0 * q0 + 2 * (c1 * q4 + c2 * q3 + c3 * q2 + c4 * q1) ∧
      u1 = c0 * q1 + c1 * q0 + 2 * (c2 * q4 + c3 * q3 + c4 * q2) ∧
      u2 = c0 * q2 + c1 * q1 + c2 * q0 + 2 * (c3 * q4 + c4 * q3) ∧
      u3 = c0 * q3 + c1 * q2 + c2 * q1 + c3 * q0 + 2 * (c4 * q4) ∧
      u4 = c0 * q4 + c1 * q3 + c2 * q2 + c3 * q1 + c4 * q0

section Helpers

private theorem pb_valuations {s : ℕ} {m Y : ℤ}
    (hsO : Odd s) (hcop : IsCoprime m (3 * (s : ℤ))) (hm3 : m % 3 = 1)
    (heq : Y ^ 2 = 6561 * (s : ℤ) ^ 10 + 64800 * m * (s : ℤ) ^ 8 + 250560 * m ^ 2 * (s : ℤ) ^ 6 +
      460800 * m ^ 3 * (s : ℤ) ^ 4 + 384000 * m ^ 4 * (s : ℤ) ^ 2 + 102400 * m ^ 5) :
    Odd Y ∧ ¬ (3 : ℤ) ∣ Y ∧ (5 ∣ s ↔ (5 : ℤ) ∣ Y) ∧ (5 ∣ s → ¬ (25 : ℤ) ∣ Y) := by
  have hY_odd : Odd Y := by
    have hs2 : (s : ZMod 2) = 1 := by
      obtain ⟨k, hk⟩ := hsO
      rw [← ZMod.natCast_mod s 2, show s % 2 = 1 by omega]; decide
    have hY2 : (Y : ZMod 2) ^ 2 = 1 := by
      have h := congrArg (Int.cast (R := ZMod 2)) heq
      push_cast at h
      rw [hs2] at h
      have hchk : ∀ x : ZMod 2, (6561 : ZMod 2) * 1 ^ 10 + 64800 * x * 1 ^ 8 +
          250560 * x ^ 2 * 1 ^ 6 + 460800 * x ^ 3 * 1 ^ 4 + 384000 * x ^ 4 * 1 ^ 2 +
          102400 * x ^ 5 = 1 := by decide
      rw [hchk (m : ZMod 2)] at h
      exact h
    have hY1 : (Y : ZMod 2) = 1 := by
      have hchk : ∀ z : ZMod 2, z ^ 2 = 1 → z = 1 := by decide
      exact hchk (Y : ZMod 2) hY2
    have hdv : (2 : ℤ) ∣ Y - 1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (Y - 1) 2).mp
      push_cast; rw [hY1, sub_self]
    obtain ⟨k, hk⟩ := hdv
    exact ⟨k, by omega⟩
  have hn3Y : ¬ (3 : ℤ) ∣ Y := by
    intro h3Y
    have hY3 : (Y : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Y 3).mpr h3Y
    have hm3z : (m : ZMod 3) = 1 := by
      have hdv : (3 : ℤ) ∣ m - 1 := ⟨(m - 1) / 3, by omega⟩
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (m - 1) 3).mpr hdv
      push_cast at hz; linear_combination hz
    have h := congrArg (Int.cast (R := ZMod 3)) heq
    push_cast at h
    rw [hY3, hm3z] at h
    have hchk : ∀ x : ZMod 3, (0 : ZMod 3) ^ 2 ≠ 6561 * x ^ 10 + 64800 * 1 * x ^ 8 +
        250560 * 1 ^ 2 * x ^ 6 + 460800 * 1 ^ 3 * x ^ 4 + 384000 * 1 ^ 4 * x ^ 2 +
        102400 * 1 ^ 5 := by decide
    exact hchk (s : ZMod 3) h
  have h5_iff : 5 ∣ s ↔ (5 : ℤ) ∣ Y := by
    constructor
    · intro h5s
      have h5sz : (5 : ℤ) ∣ (s : ℤ) := Int.natCast_dvd_natCast.mpr h5s
      have h5Y2 : (5 : ℤ) ∣ Y ^ 2 := by
        rw [heq]
        refine dvd_add (dvd_add (dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_) ?_) ?_
        · exact dvd_mul_of_dvd_right (dvd_pow h5sz (by omega)) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : (5 : ℤ) ∣ 64800) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : (5 : ℤ) ∣ 250560) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : (5 : ℤ) ∣ 460800) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : (5 : ℤ) ∣ 384000) _) _
        · exact dvd_mul_of_dvd_left (by decide : (5 : ℤ) ∣ 102400) _
      have h5Y_nat : 5 ∣ Y.natAbs ^ 2 := by simpa [Int.natAbs_pow] using Int.natCast_dvd.mp h5Y2
      exact Int.natCast_dvd.mpr ((by decide : Nat.Prime 5).dvd_of_dvd_pow h5Y_nat)
    · intro h5Y
      by_contra hn5s
      have hY5 : (Y : ZMod 5) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Y 5).mpr h5Y
      have hs5 : (s : ZMod 5) ≠ 0 := fun h => hn5s ((ZMod.natCast_eq_zero_iff s 5).mp h)
      have h := congrArg (Int.cast (R := ZMod 5)) heq
      push_cast at h
      rw [hY5] at h
      have h5r : (6561 : ZMod 5) * (s : ZMod 5) ^ 10 + 64800 * (m : ZMod 5) * (s : ZMod 5) ^ 8 +
          250560 * (m : ZMod 5) ^ 2 * (s : ZMod 5) ^ 6 +
          460800 * (m : ZMod 5) ^ 3 * (s : ZMod 5) ^ 4 +
          384000 * (m : ZMod 5) ^ 4 * (s : ZMod 5) ^ 2 +
          102400 * (m : ZMod 5) ^ 5 = (s : ZMod 5) ^ 10 := by
        have h6561 : (6561 : ZMod 5) = 1 := by decide
        have h1 : (64800 : ZMod 5) = 0 := by decide
        have h2 : (250560 : ZMod 5) = 0 := by decide
        have h3 : (460800 : ZMod 5) = 0 := by decide
        have h4 : (384000 : ZMod 5) = 0 := by decide
        have h5 : (102400 : ZMod 5) = 0 := by decide
        rw [h6561, h1, h2, h3, h4, h5]; ring
      rw [h5r] at h
      have hchk : ∀ x : ZMod 5, x ≠ 0 → (0 : ZMod 5) ^ 2 ≠ x ^ 10 := by decide
      exact hchk (s : ZMod 5) hs5 h
  have hn25Y : 5 ∣ s → ¬ (25 : ℤ) ∣ Y := by
    intro h5s h25Y
    obtain ⟨s1, hs1⟩ := h5s
    obtain ⟨y1, hy1⟩ := h25Y
    have hn5m : ¬ (5 : ℤ) ∣ m := by
      intro h5m
      have hcop_nat : m.natAbs.Coprime (3 * (s : ℤ)).natAbs :=
        Int.isCoprime_iff_gcd_eq_one.mp hcop
      have h5m_nat : 5 ∣ m.natAbs := Int.natCast_dvd.mp h5m
      have h5_3s : 5 ∣ (3 * (s : ℤ)).natAbs := by
        rw [hs1]; push_cast
        have : (3 * (5 * (s1 : ℤ))).natAbs = 5 * (3 * s1) := by
          have : (3 * (5 * (s1 : ℤ))) = ((5 * (3 * s1) : ℕ) : ℤ) := by push_cast; ring
          rw [this, Int.natAbs_natCast]
        rw [this]; exact dvd_mul_right 5 _
      have hg := Nat.dvd_gcd h5m_nat h5_3s
      rw [hcop_nat.gcd_eq_one] at hg
      exact absurd hg (by decide)
    have hdiv125 : (125 : ℤ) ∣ 102400 * m ^ 5 := by
      have h1 : 102400 * m ^ 5 = 125 * (5 * y1 ^ 2 - 512578125 * (s1 : ℤ) ^ 10 -
          202500000 * m * (s1 : ℤ) ^ 8 - 31320000 * m ^ 2 * (s1 : ℤ) ^ 6 -
          2304000 * m ^ 3 * (s1 : ℤ) ^ 4 - 76800 * m ^ 4 * (s1 : ℤ) ^ 2) := by
        have hsub : Y ^ 2 = (25 * y1) ^ 2 := by rw [hy1]
        have hs_eq : (s : ℤ) = 5 * (s1 : ℤ) := by exact_mod_cast hs1
        rw [hs_eq] at heq
        linear_combination -heq + hsub
      exact ⟨_, h1⟩
    have hdiv5 : (5 : ℤ) ∣ 4096 * m ^ 5 := by
      obtain ⟨k, hk⟩ := hdiv125
      exact ⟨k, by omega⟩
    have h5m_pow : 5 ∣ m.natAbs ^ 5 := by
      have h1 : 5 ∣ 4096 * m.natAbs ^ 5 := by
        simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natCast_dvd.mp hdiv5
      exact ((by decide : Nat.Coprime 5 4096)).dvd_of_dvd_mul_left h1
    exact hn5m (Int.natCast_dvd.mpr ((by decide : Nat.Prime 5).dvd_of_dvd_pow h5m_pow))
  exact ⟨hY_odd, hn3Y, h5_iff, hn25Y⟩

private theorem mul5_assoc
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 c0 c1 c2 c3 c4 : ℤ) :
    let ab0 := a0 * b0 + 2 * (a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1)
    let ab1 := a0 * b1 + a1 * b0 + 2 * (a2 * b4 + a3 * b3 + a4 * b2)
    let ab2 := a0 * b2 + a1 * b1 + a2 * b0 + 2 * (a3 * b4 + a4 * b3)
    let ab3 := a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + 2 * (a4 * b4)
    let ab4 := a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0
    let bc0 := b0 * c0 + 2 * (b1 * c4 + b2 * c3 + b3 * c2 + b4 * c1)
    let bc1 := b0 * c1 + b1 * c0 + 2 * (b2 * c4 + b3 * c3 + b4 * c2)
    let bc2 := b0 * c2 + b1 * c1 + b2 * c0 + 2 * (b3 * c4 + b4 * c3)
    let bc3 := b0 * c3 + b1 * c2 + b2 * c1 + b3 * c0 + 2 * (b4 * c4)
    let bc4 := b0 * c4 + b1 * c3 + b2 * c2 + b3 * c1 + b4 * c0
    ab0 * c0 + 2 * (ab1 * c4 + ab2 * c3 + ab3 * c2 + ab4 * c1) =
      a0 * bc0 + 2 * (a1 * bc4 + a2 * bc3 + a3 * bc2 + a4 * bc1) ∧
    ab0 * c1 + ab1 * c0 + 2 * (ab2 * c4 + ab3 * c3 + ab4 * c2) =
      a0 * bc1 + a1 * bc0 + 2 * (a2 * bc4 + a3 * bc3 + a4 * bc2) ∧
    ab0 * c2 + ab1 * c1 + ab2 * c0 + 2 * (ab3 * c4 + ab4 * c3) =
      a0 * bc2 + a1 * bc1 + a2 * bc0 + 2 * (a3 * bc4 + a4 * bc3) ∧
    ab0 * c3 + ab1 * c2 + ab2 * c1 + ab3 * c0 + 2 * (ab4 * c4) =
      a0 * bc3 + a1 * bc2 + a2 * bc1 + a3 * bc0 + 2 * (a4 * bc4) ∧
    ab0 * c4 + ab1 * c3 + ab2 * c2 + ab3 * c1 + ab4 * c0 =
      a0 * bc4 + a1 * bc3 + a2 * bc2 + a3 * bc1 + a4 * bc0 := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

private theorem mul5_sq_mul (w0 w1 w2 w3 w4 d0 d1 d2 d3 d4 : ℤ) :
    let p0 := w0 * w0 + 2 * (2 * w1 * w4 + 2 * w2 * w3)
    let p1 := 2 * w0 * w1 + 2 * (2 * w2 * w4 + w3 * w3)
    let p2 := 2 * w0 * w2 + w1 * w1 + 2 * (2 * w3 * w4)
    let p3 := 2 * w0 * w3 + 2 * w1 * w2 + 2 * (w4 * w4)
    let p4 := 2 * w0 * w4 + 2 * w1 * w3 + w2 * w2
    let r0 := d0 * d0 + 2 * (2 * d1 * d4 + 2 * d2 * d3)
    let r1 := 2 * d0 * d1 + 2 * (2 * d2 * d4 + d3 * d3)
    let r2 := 2 * d0 * d2 + d1 * d1 + 2 * (2 * d3 * d4)
    let r3 := 2 * d0 * d3 + 2 * d1 * d2 + 2 * (d4 * d4)
    let r4 := 2 * d0 * d4 + 2 * d1 * d3 + d2 * d2
    let x0 := w0 * d0 + 2 * (w1 * d4 + w2 * d3 + w3 * d2 + w4 * d1)
    let x1 := w0 * d1 + w1 * d0 + 2 * (w2 * d4 + w3 * d3 + w4 * d2)
    let x2 := w0 * d2 + w1 * d1 + w2 * d0 + 2 * (w3 * d4 + w4 * d3)
    let x3 := w0 * d3 + w1 * d2 + w2 * d1 + w3 * d0 + 2 * (w4 * d4)
    let x4 := w0 * d4 + w1 * d3 + w2 * d2 + w3 * d1 + w4 * d0
    p0 * r0 + 2 * (p1 * r4 + p2 * r3 + p3 * r2 + p4 * r1) =
      x0 * x0 + 2 * (2 * x1 * x4 + 2 * x2 * x3) ∧
    p0 * r1 + p1 * r0 + 2 * (p2 * r4 + p3 * r3 + p4 * r2) =
      2 * x0 * x1 + 2 * (2 * x2 * x4 + x3 * x3) ∧
    p0 * r2 + p1 * r1 + p2 * r0 + 2 * (p3 * r4 + p4 * r3) =
      2 * x0 * x2 + x1 * x1 + 2 * (2 * x3 * x4) ∧
    p0 * r3 + p1 * r2 + p2 * r1 + p3 * r0 + 2 * (p4 * r4) =
      2 * x0 * x3 + 2 * x1 * x2 + 2 * (x4 * x4) ∧
    p0 * r4 + p1 * r3 + p2 * r2 + p3 * r1 + p4 * r0 =
      2 * x0 * x4 + 2 * x1 * x3 + x2 * x2 := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

private theorem mul5_sq_combine
    {g0 g1 g2 g3 g4 u0 u1 u2 u3 u4 c0 c1 c2 c3 c4 w0 w1 w2 w3 w4 d0 d1 d2 d3 d4 : ℤ}
    (hu0 : u0 = c0 * (w0 * w0 + 2 * (2 * w1 * w4 + 2 * w2 * w3)) +
        2 * (c1 * (2 * w0 * w4 + 2 * w1 * w3 + w2 * w2) +
             c2 * (2 * w0 * w3 + 2 * w1 * w2 + 2 * (w4 * w4)) +
             c3 * (2 * w0 * w2 + w1 * w1 + 2 * (2 * w3 * w4)) +
             c4 * (2 * w0 * w1 + 2 * (2 * w2 * w4 + w3 * w3))))
    (hu1 : u1 = c0 * (2 * w0 * w1 + 2 * (2 * w2 * w4 + w3 * w3)) +
        c1 * (w0 * w0 + 2 * (2 * w1 * w4 + 2 * w2 * w3)) +
        2 * (c2 * (2 * w0 * w4 + 2 * w1 * w3 + w2 * w2) +
             c3 * (2 * w0 * w3 + 2 * w1 * w2 + 2 * (w4 * w4)) +
             c4 * (2 * w0 * w2 + w1 * w1 + 2 * (2 * w3 * w4))))
    (hu2 : u2 = c0 * (2 * w0 * w2 + w1 * w1 + 2 * (2 * w3 * w4)) +
        c1 * (2 * w0 * w1 + 2 * (2 * w2 * w4 + w3 * w3)) +
        c2 * (w0 * w0 + 2 * (2 * w1 * w4 + 2 * w2 * w3)) +
        2 * (c3 * (2 * w0 * w4 + 2 * w1 * w3 + w2 * w2) +
             c4 * (2 * w0 * w3 + 2 * w1 * w2 + 2 * (w4 * w4))))
    (hu3 : u3 = c0 * (2 * w0 * w3 + 2 * w1 * w2 + 2 * (w4 * w4)) +
        c1 * (2 * w0 * w2 + w1 * w1 + 2 * (2 * w3 * w4)) +
        c2 * (2 * w0 * w1 + 2 * (2 * w2 * w4 + w3 * w3)) +
        c3 * (w0 * w0 + 2 * (2 * w1 * w4 + 2 * w2 * w3)) +
        2 * (c4 * (2 * w0 * w4 + 2 * w1 * w3 + w2 * w2)))
    (hu4 : u4 = c0 * (2 * w0 * w4 + 2 * w1 * w3 + w2 * w2) +
        c1 * (2 * w0 * w3 + 2 * w1 * w2 + 2 * (w4 * w4)) +
        c2 * (2 * w0 * w2 + w1 * w1 + 2 * (2 * w3 * w4)) +
        c3 * (2 * w0 * w1 + 2 * (2 * w2 * w4 + w3 * w3)) +
        c4 * (w0 * w0 + 2 * (2 * w1 * w4 + 2 * w2 * w3)))
    (hg0 : g0 = u0 * (d0 * d0 + 2 * (2 * d1 * d4 + 2 * d2 * d3)) +
        2 * (u1 * (2 * d0 * d4 + 2 * d1 * d3 + d2 * d2) +
             u2 * (2 * d0 * d3 + 2 * d1 * d2 + 2 * (d4 * d4)) +
             u3 * (2 * d0 * d2 + d1 * d1 + 2 * (2 * d3 * d4)) +
             u4 * (2 * d0 * d1 + 2 * (2 * d2 * d4 + d3 * d3))))
    (hg1 : g1 = u0 * (2 * d0 * d1 + 2 * (2 * d2 * d4 + d3 * d3)) +
        u1 * (d0 * d0 + 2 * (2 * d1 * d4 + 2 * d2 * d3)) +
        2 * (u2 * (2 * d0 * d4 + 2 * d1 * d3 + d2 * d2) +
             u3 * (2 * d0 * d3 + 2 * d1 * d2 + 2 * (d4 * d4)) +
             u4 * (2 * d0 * d2 + d1 * d1 + 2 * (2 * d3 * d4))))
    (hg2 : g2 = u0 * (2 * d0 * d2 + d1 * d1 + 2 * (2 * d3 * d4)) +
        u1 * (2 * d0 * d1 + 2 * (2 * d2 * d4 + d3 * d3)) +
        u2 * (d0 * d0 + 2 * (2 * d1 * d4 + 2 * d2 * d3)) +
        2 * (u3 * (2 * d0 * d4 + 2 * d1 * d3 + d2 * d2) +
             u4 * (2 * d0 * d3 + 2 * d1 * d2 + 2 * (d4 * d4))))
    (hg3 : g3 = u0 * (2 * d0 * d3 + 2 * d1 * d2 + 2 * (d4 * d4)) +
        u1 * (2 * d0 * d2 + d1 * d1 + 2 * (2 * d3 * d4)) +
        u2 * (2 * d0 * d1 + 2 * (2 * d2 * d4 + d3 * d3)) +
        u3 * (d0 * d0 + 2 * (2 * d1 * d4 + 2 * d2 * d3)) +
        2 * (u4 * (2 * d0 * d4 + 2 * d1 * d3 + d2 * d2)))
    (hg4 : g4 = u0 * (2 * d0 * d4 + 2 * d1 * d3 + d2 * d2) +
        u1 * (2 * d0 * d3 + 2 * d1 * d2 + 2 * (d4 * d4)) +
        u2 * (2 * d0 * d2 + d1 * d1 + 2 * (2 * d3 * d4)) +
        u3 * (2 * d0 * d1 + 2 * (2 * d2 * d4 + d3 * d3)) +
        u4 * (d0 * d0 + 2 * (2 * d1 * d4 + 2 * d2 * d3))) :
    ∃ x0 x1 x2 x3 x4 : ℤ,
      let q0 := x0 * x0 + 2 * (2 * x1 * x4 + 2 * x2 * x3)
      let q1 := 2 * x0 * x1 + 2 * (2 * x2 * x4 + x3 * x3)
      let q2 := 2 * x0 * x2 + x1 * x1 + 2 * (2 * x3 * x4)
      let q3 := 2 * x0 * x3 + 2 * x1 * x2 + 2 * (x4 * x4)
      let q4 := 2 * x0 * x4 + 2 * x1 * x3 + x2 * x2
      g0 = c0 * q0 + 2 * (c1 * q4 + c2 * q3 + c3 * q2 + c4 * q1) ∧
      g1 = c0 * q1 + c1 * q0 + 2 * (c2 * q4 + c3 * q3 + c4 * q2) ∧
      g2 = c0 * q2 + c1 * q1 + c2 * q0 + 2 * (c3 * q4 + c4 * q3) ∧
      g3 = c0 * q3 + c1 * q2 + c2 * q1 + c3 * q0 + 2 * (c4 * q4) ∧
      g4 = c0 * q4 + c1 * q3 + c2 * q2 + c3 * q1 + c4 * q0 := by
  set p0 := w0 * w0 + 2 * (2 * w1 * w4 + 2 * w2 * w3)
  set p1 := 2 * w0 * w1 + 2 * (2 * w2 * w4 + w3 * w3)
  set p2 := 2 * w0 * w2 + w1 * w1 + 2 * (2 * w3 * w4)
  set p3 := 2 * w0 * w3 + 2 * w1 * w2 + 2 * (w4 * w4)
  set p4 := 2 * w0 * w4 + 2 * w1 * w3 + w2 * w2
  set r0 := d0 * d0 + 2 * (2 * d1 * d4 + 2 * d2 * d3)
  set r1 := 2 * d0 * d1 + 2 * (2 * d2 * d4 + d3 * d3)
  set r2 := 2 * d0 * d2 + d1 * d1 + 2 * (2 * d3 * d4)
  set r3 := 2 * d0 * d3 + 2 * d1 * d2 + 2 * (d4 * d4)
  set r4 := 2 * d0 * d4 + 2 * d1 * d3 + d2 * d2
  set x0 := w0 * d0 + 2 * (w1 * d4 + w2 * d3 + w3 * d2 + w4 * d1)
  set x1 := w0 * d1 + w1 * d0 + 2 * (w2 * d4 + w3 * d3 + w4 * d2)
  set x2 := w0 * d2 + w1 * d1 + w2 * d0 + 2 * (w3 * d4 + w4 * d3)
  set x3 := w0 * d3 + w1 * d2 + w2 * d1 + w3 * d0 + 2 * (w4 * d4)
  set x4 := w0 * d4 + w1 * d3 + w2 * d2 + w3 * d1 + w4 * d0
  have hsq := mul5_sq_mul w0 w1 w2 w3 w4 d0 d1 d2 d3 d4
  have ha := mul5_assoc c0 c1 c2 c3 c4 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4
  refine ⟨x0, x1, x2, x3, x4, ?_⟩
  subst hu0 hu1 hu2 hu3 hu4 hg0 hg1 hg2 hg3 hg4
  dsimp only at hsq ha ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ha.1, hsq.1, hsq.2.1, hsq.2.2.1, hsq.2.2.2.1, hsq.2.2.2.2]
  · rw [ha.2.1, hsq.1, hsq.2.1, hsq.2.2.1, hsq.2.2.2.1, hsq.2.2.2.2]
  · rw [ha.2.2.1, hsq.1, hsq.2.1, hsq.2.2.1, hsq.2.2.2.1, hsq.2.2.2.2]
  · rw [ha.2.2.2.1, hsq.1, hsq.2.1, hsq.2.2.1, hsq.2.2.2.1, hsq.2.2.2.2]
  · rw [ha.2.2.2.2, hsq.1, hsq.2.1, hsq.2.2.1, hsq.2.2.2.1, hsq.2.2.2.2]

private theorem zmod4_sq5_reduce (b0 b1 b2 b3 b4 k0 k1 k2 k3 k4 : ZMod 4) :
    let x0 := b0 + 2 * k0
    let x1 := b1 + 2 * k1
    let x2 := b2 + 2 * k2
    let x3 := b3 + 2 * k3
    let x4 := b4 + 2 * k4
    x0 * x0 + 2 * (2 * x1 * x4 + 2 * x2 * x3) = b0 * b0 ∧
    2 * x0 * x1 + 2 * (2 * x2 * x4 + x3 * x3) = 2 * b0 * b1 + 2 * b3 * b3 ∧
    2 * x0 * x2 + x1 * x1 + 2 * (2 * x3 * x4) = 2 * b0 * b2 + b1 * b1 ∧
    2 * x0 * x3 + 2 * x1 * x2 + 2 * (x4 * x4) = 2 * b0 * b3 + 2 * b1 * b2 + 2 * b4 * b4 ∧
    2 * x0 * x4 + 2 * x1 * x3 + x2 * x2 = 2 * b0 * b4 + 2 * b1 * b3 + b2 * b2 := by
  dsimp only
  have h4 : (4 : ZMod 4) = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc (b0 + 2 * k0) * (b0 + 2 * k0) +
        2 * (2 * (b1 + 2 * k1) * (b4 + 2 * k4) + 2 * (b2 + 2 * k2) * (b3 + 2 * k3))
      = b0 * b0 + 4 * (b0 * k0 + k0 ^ 2 + (b1 + 2 * k1) * (b4 + 2 * k4) +
          (b2 + 2 * k2) * (b3 + 2 * k3)) := by ring
      _ = b0 * b0 := by rw [h4, zero_mul, add_zero]
  · calc 2 * (b0 + 2 * k0) * (b1 + 2 * k1) +
        2 * (2 * (b2 + 2 * k2) * (b4 + 2 * k4) + (b3 + 2 * k3) * (b3 + 2 * k3))
      = 2 * b0 * b1 + 2 * b3 * b3 +
        4 * (b0 * k1 + k0 * b1 + 2 * k0 * k1 + (b2 + 2 * k2) * (b4 + 2 * k4) +
          2 * b3 * k3 + 2 * k3 ^ 2) := by ring
      _ = 2 * b0 * b1 + 2 * b3 * b3 := by rw [h4, zero_mul, add_zero]
  · calc 2 * (b0 + 2 * k0) * (b2 + 2 * k2) + (b1 + 2 * k1) * (b1 + 2 * k1) +
        2 * (2 * (b3 + 2 * k3) * (b4 + 2 * k4))
      = 2 * b0 * b2 + b1 * b1 +
        4 * (b0 * k2 + k0 * b2 + 2 * k0 * k2 + b1 * k1 + k1 ^ 2 +
          (b3 + 2 * k3) * (b4 + 2 * k4)) := by ring
      _ = 2 * b0 * b2 + b1 * b1 := by rw [h4, zero_mul, add_zero]
  · calc 2 * (b0 + 2 * k0) * (b3 + 2 * k3) + 2 * (b1 + 2 * k1) * (b2 + 2 * k2) +
        2 * ((b4 + 2 * k4) * (b4 + 2 * k4))
      = 2 * b0 * b3 + 2 * b1 * b2 + 2 * b4 * b4 +
        4 * (b0 * k3 + k0 * b3 + 2 * k0 * k3 + b1 * k2 + k1 * b2 + 2 * k1 * k2 +
          2 * b4 * k4 + 2 * k4 ^ 2) := by ring
      _ = 2 * b0 * b3 + 2 * b1 * b2 + 2 * b4 * b4 := by rw [h4, zero_mul, add_zero]
  · calc 2 * (b0 + 2 * k0) * (b4 + 2 * k4) + 2 * (b1 + 2 * k1) * (b3 + 2 * k3) +
        (b2 + 2 * k2) * (b2 + 2 * k2)
      = 2 * b0 * b4 + 2 * b1 * b3 + b2 * b2 +
        4 * (b0 * k4 + k0 * b4 + 2 * k0 * k4 + b1 * k3 + k1 * b3 + 2 * k1 * k3 +
          b2 * k2 + k2 ^ 2) := by ring
      _ = 2 * b0 * b4 + 2 * b1 * b3 + b2 * b2 := by rw [h4, zero_mul, add_zero]

private theorem zmod4_coset_check (c0 c1 c2 c3 c4 : ZMod 4)
    (hc : (c0 = 1 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∨
          (c0 = 3 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∨
          (c0 = 1 ∧ c1 = 2 ∧ c2 = 0 ∧ c3 = 3 ∧ c4 = 3) ∨
          (c0 = 3 ∧ c1 = 2 ∧ c2 = 0 ∧ c3 = 1 ∧ c4 = 1) ∨
          (c0 = 3 ∧ c1 = 1 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∨
          (c0 = 1 ∧ c1 = 3 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∨
          (c0 = 1 ∧ c1 = 3 ∧ c2 = 2 ∧ c3 = 1 ∧ c4 = 0) ∨
          (c0 = 3 ∧ c1 = 1 ∧ c2 = 2 ∧ c3 = 3 ∧ c4 = 0)) :
    ∀ b0 b1 b2 b3 b4 : Bool,
      let d0 : ZMod 4 := if b0 then 1 else 0
      let d1 : ZMod 4 := if b1 then 1 else 0
      let d2 : ZMod 4 := if b2 then 1 else 0
      let d3 : ZMod 4 := if b3 then 1 else 0
      let d4 : ZMod 4 := if b4 then 1 else 0
      let q0 := d0 * d0
      let q1 := 2 * d0 * d1 + 2 * d3 * d3
      let q2 := 2 * d0 * d2 + d1 * d1
      let q3 := 2 * d0 * d3 + 2 * d1 * d2 + 2 * d4 * d4
      let q4 := 2 * d0 * d4 + 2 * d1 * d3 + d2 * d2
      ¬ (c0 * q0 + 2 * (c1 * q4 + c2 * q3 + c3 * q2 + c4 * q1) = 1 ∧
         c0 * q1 + c1 * q0 + 2 * (c2 * q4 + c3 * q3 + c4 * q2) = 3 ∧
         c0 * q2 + c1 * q1 + c2 * q0 + 2 * (c3 * q4 + c4 * q3) = 1 ∧
         c0 * q3 + c1 * q2 + c2 * q1 + c3 * q0 + 2 * (c4 * q4) = 1 ∧
         c0 * q4 + c1 * q3 + c2 * q2 + c3 * q1 + c4 * q0 = 1) := by
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> decide

private theorem int_split_bool (x : ℤ) :
    ∃ (b : Bool) (k : ℤ), (x : ZMod 4) = (if b then 1 else 0) + 2 * (k : ZMod 4) := by
  by_cases h : x % 2 = 1
  · refine ⟨true, x / 2, ?_⟩
    have hx : x = 1 + 2 * (x / 2) := by omega
    have := congrArg (Int.cast (R := ZMod 4)) hx
    simpa using this
  · refine ⟨false, x / 2, ?_⟩
    have hx : x = 0 + 2 * (x / 2) := by omega
    have := congrArg (Int.cast (R := ZMod 4)) hx
    simpa using this

private theorem gammaB_mod4_values {s : ℕ} (hsO : Odd s) (m : ℤ) :
    ((-15 * (s : ℤ) ^ 2 - 48 * m : ℤ) : ZMod 4) = 1 ∧
    ((-9 * (s : ℤ) ^ 2 - 24 * m : ℤ) : ZMod 4) = 3 ∧
    ((-3 * (s : ℤ) ^ 2 + 4 * m : ℤ) : ZMod 4) = 1 ∧
    ((9 * (s : ℤ) ^ 2 + 28 * m : ℤ) : ZMod 4) = 1 ∧
    ((9 * (s : ℤ) ^ 2 + 16 * m : ℤ) : ZMod 4) = 1 := by
  have hs2 : ((s : ℤ) ^ 2 : ZMod 4) = 1 := by
    obtain ⟨k, hk⟩ := hsO
    have hs4 : s % 4 = 1 ∨ s % 4 = 3 := by omega
    have hcast : (s : ZMod 4) = 1 ∨ (s : ZMod 4) = 3 := by
      rw [← ZMod.natCast_mod s 4]
      rcases hs4 with h | h <;> rw [h] <;> simp
    push_cast
    rcases hcast with h | h <;> rw [h] <;> decide
  have h4 : (4 : ZMod 4) = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · push_cast; rw [show (s : ZMod 4) ^ 2 = 1 from by simpa using hs2]
    have h48 : (48 : ZMod 4) = 0 := by decide
    rw [h48, zero_mul, sub_zero]; decide
  · push_cast; rw [show (s : ZMod 4) ^ 2 = 1 from by simpa using hs2]
    have h24 : (24 : ZMod 4) = 0 := by decide
    rw [h24, zero_mul, sub_zero]; decide
  · push_cast; rw [show (s : ZMod 4) ^ 2 = 1 from by simpa using hs2]
    rw [h4, zero_mul, add_zero]; decide
  · push_cast; rw [show (s : ZMod 4) ^ 2 = 1 from by simpa using hs2]
    have h28 : (28 : ZMod 4) = 0 := by decide
    rw [h28, zero_mul, add_zero]; decide
  · push_cast; rw [show (s : ZMod 4) ^ 2 = 1 from by simpa using hs2]
    have h16 : (16 : ZMod 4) = 0 := by decide
    rw [h16, zero_mul, add_zero]; decide

private theorem mod4_contradiction {s : ℕ} {m c0 c1 c2 c3 c4 x0 x1 x2 x3 x4 : ℤ}
    (hsO : Odd s)
    (hc : (c0 = 1 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∨
          (c0 = -1 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∨
          (c0 = 1 ∧ c1 = 2 ∧ c2 = 0 ∧ c3 = -1 ∧ c4 = -1) ∨
          (c0 = -1 ∧ c1 = -2 ∧ c2 = 0 ∧ c3 = 1 ∧ c4 = 1) ∨
          (c0 = -1 ∧ c1 = 1 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∨
          (c0 = 1 ∧ c1 = -1 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∨
          (c0 = -3 ∧ c1 = -1 ∧ c2 = 2 ∧ c3 = 1 ∧ c4 = 0) ∨
          (c0 = 3 ∧ c1 = 1 ∧ c2 = -2 ∧ c3 = -1 ∧ c4 = 0))
    (h0 : -15 * (s : ℤ) ^ 2 - 48 * m =
        c0 * (x0 * x0 + 2 * (2 * x1 * x4 + 2 * x2 * x3)) +
        2 * (c1 * (2 * x0 * x4 + 2 * x1 * x3 + x2 * x2) +
             c2 * (2 * x0 * x3 + 2 * x1 * x2 + 2 * (x4 * x4)) +
             c3 * (2 * x0 * x2 + x1 * x1 + 2 * (2 * x3 * x4)) +
             c4 * (2 * x0 * x1 + 2 * (2 * x2 * x4 + x3 * x3))))
    (h1 : -9 * (s : ℤ) ^ 2 - 24 * m =
        c0 * (2 * x0 * x1 + 2 * (2 * x2 * x4 + x3 * x3)) +
        c1 * (x0 * x0 + 2 * (2 * x1 * x4 + 2 * x2 * x3)) +
        2 * (c2 * (2 * x0 * x4 + 2 * x1 * x3 + x2 * x2) +
             c3 * (2 * x0 * x3 + 2 * x1 * x2 + 2 * (x4 * x4)) +
             c4 * (2 * x0 * x2 + x1 * x1 + 2 * (2 * x3 * x4))))
    (h2 : -3 * (s : ℤ) ^ 2 + 4 * m =
        c0 * (2 * x0 * x2 + x1 * x1 + 2 * (2 * x3 * x4)) +
        c1 * (2 * x0 * x1 + 2 * (2 * x2 * x4 + x3 * x3)) +
        c2 * (x0 * x0 + 2 * (2 * x1 * x4 + 2 * x2 * x3)) +
        2 * (c3 * (2 * x0 * x4 + 2 * x1 * x3 + x2 * x2) +
             c4 * (2 * x0 * x3 + 2 * x1 * x2 + 2 * (x4 * x4))))
    (h3 : 9 * (s : ℤ) ^ 2 + 28 * m =
        c0 * (2 * x0 * x3 + 2 * x1 * x2 + 2 * (x4 * x4)) +
        c1 * (2 * x0 * x2 + x1 * x1 + 2 * (2 * x3 * x4)) +
        c2 * (2 * x0 * x1 + 2 * (2 * x2 * x4 + x3 * x3)) +
        c3 * (x0 * x0 + 2 * (2 * x1 * x4 + 2 * x2 * x3)) +
        2 * (c4 * (2 * x0 * x4 + 2 * x1 * x3 + x2 * x2)))
    (h4 : 9 * (s : ℤ) ^ 2 + 16 * m =
        c0 * (2 * x0 * x4 + 2 * x1 * x3 + x2 * x2) +
        c1 * (2 * x0 * x3 + 2 * x1 * x2 + 2 * (x4 * x4)) +
        c2 * (2 * x0 * x2 + x1 * x1 + 2 * (2 * x3 * x4)) +
        c3 * (2 * x0 * x1 + 2 * (2 * x2 * x4 + x3 * x3)) +
        c4 * (x0 * x0 + 2 * (2 * x1 * x4 + 2 * x2 * x3))) : False := by
  obtain ⟨g0, g1, g2, g3, g4⟩ := gammaB_mod4_values hsO m
  obtain ⟨b0, k0, hx0⟩ := int_split_bool x0
  obtain ⟨b1, k1, hx1⟩ := int_split_bool x1
  obtain ⟨b2, k2, hx2⟩ := int_split_bool x2
  obtain ⟨b3, k3, hx3⟩ := int_split_bool x3
  obtain ⟨b4, k4, hx4⟩ := int_split_bool x4
  have hred := zmod4_sq5_reduce
    (if b0 then (1 : ZMod 4) else 0) (if b1 then (1 : ZMod 4) else 0)
    (if b2 then (1 : ZMod 4) else 0) (if b3 then (1 : ZMod 4) else 0)
    (if b4 then (1 : ZMod 4) else 0)
    (k0 : ZMod 4) (k1 : ZMod 4) (k2 : ZMod 4) (k3 : ZMod 4) (k4 : ZMod 4)
  dsimp only at hred
  have hc4 :
      ((c0 : ZMod 4) = 1 ∧ (c1 : ZMod 4) = 0 ∧ (c2 : ZMod 4) = 0 ∧ (c3 : ZMod 4) = 0 ∧ (c4 : ZMod 4) = 0) ∨
      ((c0 : ZMod 4) = 3 ∧ (c1 : ZMod 4) = 0 ∧ (c2 : ZMod 4) = 0 ∧ (c3 : ZMod 4) = 0 ∧ (c4 : ZMod 4) = 0) ∨
      ((c0 : ZMod 4) = 1 ∧ (c1 : ZMod 4) = 2 ∧ (c2 : ZMod 4) = 0 ∧ (c3 : ZMod 4) = 3 ∧ (c4 : ZMod 4) = 3) ∨
      ((c0 : ZMod 4) = 3 ∧ (c1 : ZMod 4) = 2 ∧ (c2 : ZMod 4) = 0 ∧ (c3 : ZMod 4) = 1 ∧ (c4 : ZMod 4) = 1) ∨
      ((c0 : ZMod 4) = 3 ∧ (c1 : ZMod 4) = 1 ∧ (c2 : ZMod 4) = 0 ∧ (c3 : ZMod 4) = 0 ∧ (c4 : ZMod 4) = 0) ∨
      ((c0 : ZMod 4) = 1 ∧ (c1 : ZMod 4) = 3 ∧ (c2 : ZMod 4) = 0 ∧ (c3 : ZMod 4) = 0 ∧ (c4 : ZMod 4) = 0) ∨
      ((c0 : ZMod 4) = 1 ∧ (c1 : ZMod 4) = 3 ∧ (c2 : ZMod 4) = 2 ∧ (c3 : ZMod 4) = 1 ∧ (c4 : ZMod 4) = 0) ∨
      ((c0 : ZMod 4) = 3 ∧ (c1 : ZMod 4) = 1 ∧ (c2 : ZMod 4) = 2 ∧ (c3 : ZMod 4) = 3 ∧ (c4 : ZMod 4) = 0) := by
    rcases hc with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> decide
  have he0 := congrArg (Int.cast (R := ZMod 4)) h0
  have he1 := congrArg (Int.cast (R := ZMod 4)) h1
  have he2 := congrArg (Int.cast (R := ZMod 4)) h2
  have he3 := congrArg (Int.cast (R := ZMod 4)) h3
  have he4 := congrArg (Int.cast (R := ZMod 4)) h4
  rw [g0] at he0; rw [g1] at he1; rw [g2] at he2; rw [g3] at he3; rw [g4] at he4
  push_cast at he0 he1 he2 he3 he4
  rw [hx0, hx1, hx2, hx3, hx4, hred.1, hred.2.1, hred.2.2.1, hred.2.2.2.1, hred.2.2.2.2]
    at he0 he1 he2 he3 he4
  exact zmod4_coset_check (c0 : ZMod 4) (c1 : ZMod 4) (c2 : ZMod 4) (c3 : ZMod 4) (c4 : ZMod 4)
    hc4 b0 b1 b2 b3 b4 ⟨he0.symm, he1.symm, he2.symm, he3.symm, he4.symm⟩

end Helpers

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1.H2 := by
  intro hH1 hH2 s m Y hs hsO hm0 hcop hbound hm3 h5s heq
  obtain ⟨hYO, hn3Y, h5iff, hn25Y⟩ := pb_valuations hsO hcop hm3 heq
  obtain ⟨u0, u1, u2, u3, u4, v0, v1, v2, v3, v4, d0, d1, d2, d3, d4,
      ⟨huv0, huv1, huv2, huv3, huv4⟩, hg⟩ :=
    hH1 s m Y hs hsO hm0 hcop hbound hm3 h5s hYO hn3Y h5iff hn25Y heq
  obtain ⟨hg0, hg1, hg2, hg3, hg4⟩ := hg
  obtain ⟨c0, c1, c2, c3, c4, w0, w1, w2, w3, w4, hc, hu⟩ :=
    hH2 u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 huv0 huv1 huv2 huv3 huv4
  obtain ⟨hu0, hu1, hu2, hu3, hu4⟩ := hu
  obtain ⟨x0, x1, x2, x3, x4, hx⟩ :=
    mul5_sq_combine hu0 hu1 hu2 hu3 hu4 hg0 hg1 hg2 hg3 hg4
  obtain ⟨hx0, hx1, hx2, hx3, hx4⟩ := hx
  exact mod4_contradiction hsO hc hx0 hx1 hx2 hx3 hx4

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1_H2_R1

namespace CH1
-- Proof of step BealConjecture.beal_conjecture.R3.H1.R3.H1.R1.H2.R1.H1
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Unconditional Proof of `Γ_B(s, m) = u * d^2` in `ℤ[2^{1/5}]` via 15-Interval Dedekind-Hasse Bézout Descent
Proof of `BealConjecture.beal_conjecture.R3.H1.R3.H1.R1.H2.R1.H1`

Proves unconditionally that `Γ_B(s, m) = u * d^2` in `ℤ[α]` (`α^5 = 2`) whenever `N(Γ_B(s, m)) = Y^2`:
1. **Pure-tuple ring `Z5 := ℤ × ℤ × ℤ × ℤ × ℤ`** with exact 26-term norm `z5Norm`, adjugate `z5Adj`
   (`x * z5Adj x = z5Norm x`), and pure-`ℝ` Brahmagupta-Fibonacci embeddings `(S0, T1, T2)` proving
   norm multiplicativity `z5Norm (x * y) = z5Norm x * z5Norm y`, 2-adic domain descent
   (`z5Norm x = 0 ↔ x = 0`), Parseval `S0^2 + 2*T1 + 2*T2 = 5*Q(y)`, and 5-term AM-GM
   (`Q(y) < 1 → |norm5R y| < 1`).
2. **15-interval 1D separable Dedekind-Hasse theorem:**
   With `S = {1, 2, 3, 4, 6, 8, 12}` and weights `(4, 4, 4, 3, 2, 1, 1)` (sum `19`), proves
   `∀ a b : Z5, b ≠ 0 → ∃ k ∈ S, ∃ q : Z5, |N(k*a - q*b)| < |N(b)|`.
3. **Three explicit prime Bézout lemmas (`π₂ = α`, `π₃ = 1 + α`, `π₃' = 1 - α + α^2 - α^3 + α^4` via
   80-element `f3Inv = v^79` `by decide`)** yielding the full Bézout GCD property
   `z5_bezout_gcd`: every 2-generated ideal `span(a, b)` in `ℤ[2^{1/5}]` is principal!
4. **Direct strong induction on `Y' : ℕ`:**
   Peels `π₅^2` (`π₅ = 1 + α^2`) when `5 ∣ s`, lifts `Γ₂ ∣ W := 81*s^2 + 4*m*θ` via
   `27 * Γ_B = A * W` (`N(A) = 27`), and for every prime `p ≥ 7` dividing `Y'` uses
   `196830 * α = P(θ)` + 1-step Hensel lift `r` (`p ∣ 2 - r^5`, `p^2 ∤ 2 - r^5`) to force the
   unique generator `g` of `span(p, α - r)` (`|N(g)| = p`) to divide BOTH `Γ'` and `Γ'/g`,
   peeling `g^2` until `Y' = 1` (`IsUnit Γ'`).
-/

section Helpers

private abbrev Z5 := ℤ × ℤ × ℤ × ℤ × ℤ
private abbrev R5 := ℝ × ℝ × ℝ × ℝ × ℝ

private def z5Zero : Z5 := (0, 0, 0, 0, 0)
private def z5One : Z5 := (1, 0, 0, 0, 0)
private def z5Alpha : Z5 := (0, 1, 0, 0, 0)
private def z5Int (c : ℤ) : Z5 := (c, 0, 0, 0, 0)

private def z5Add (x y : Z5) : Z5 :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2.1 + y.2.2.2.1, x.2.2.2.2 + y.2.2.2.2)

private def z5Neg (x : Z5) : Z5 :=
  (-x.1, -x.2.1, -x.2.2.1, -x.2.2.2.1, -x.2.2.2.2)

private def z5Sub (x y : Z5) : Z5 :=
  (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1, x.2.2.2.1 - y.2.2.2.1, x.2.2.2.2 - y.2.2.2.2)

private def z5Mul (x y : Z5) : Z5 :=
  let u0 := x.1; let u1 := x.2.1; let u2 := x.2.2.1; let u3 := x.2.2.2.1; let u4 := x.2.2.2.2
  let v0 := y.1; let v1 := y.2.1; let v2 := y.2.2.1; let v3 := y.2.2.2.1; let v4 := y.2.2.2.2
  (u0 * v0 + 2 * (u1 * v4 + u2 * v3 + u3 * v2 + u4 * v1),
   u0 * v1 + u1 * v0 + 2 * (u2 * v4 + u3 * v3 + u4 * v2),
   u0 * v2 + u1 * v1 + u2 * v0 + 2 * (u3 * v4 + u4 * v3),
   u0 * v3 + u1 * v2 + u2 * v1 + u3 * v0 + 2 * (u4 * v4),
   u0 * v4 + u1 * v3 + u2 * v2 + u3 * v1 + u4 * v0)

private def z5Dvd (x y : Z5) : Prop := ∃ q : Z5, y = z5Mul x q

private def z5Norm (x : Z5) : ℤ :=
  let a0 := x.1; let a1 := x.2.1; let a2 := x.2.2.1; let a3 := x.2.2.2.1; let a4 := x.2.2.2.2
  a0 ^ 5 + 2 * a1 ^ 5 + 4 * a2 ^ 5 + 8 * a3 ^ 5 + 16 * a4 ^ 5
    - 10 * a0 ^ 3 * a1 * a4 - 10 * a0 ^ 3 * a2 * a3 + 10 * a0 ^ 2 * a1 ^ 2 * a3
    + 10 * a0 ^ 2 * a1 * a2 ^ 2 + 20 * a0 ^ 2 * a2 * a4 ^ 2 + 20 * a0 ^ 2 * a3 ^ 2 * a4
    - 10 * a0 * a1 ^ 3 * a2 + 20 * a0 * a1 ^ 2 * a4 ^ 2 - 20 * a0 * a1 * a2 * a3 * a4
    - 20 * a0 * a1 * a3 ^ 3 - 20 * a0 * a2 ^ 3 * a4 + 20 * a0 * a2 ^ 2 * a3 ^ 2
    - 40 * a0 * a3 * a4 ^ 3 - 20 * a1 ^ 3 * a3 * a4 + 20 * a1 ^ 2 * a2 ^ 2 * a4
    + 20 * a1 ^ 2 * a2 * a3 ^ 2 - 20 * a1 * a2 ^ 3 * a3 - 40 * a1 * a2 * a4 ^ 3
    + 40 * a1 * a3 ^ 2 * a4 ^ 2 + 40 * a2 ^ 2 * a3 * a4 ^ 2 - 40 * a2 * a3 ^ 3 * a4

private def z5Adj (x : Z5) : Z5 :=
  let a0 := x.1; let a1 := x.2.1; let a2 := x.2.2.1; let a3 := x.2.2.2.1; let a4 := x.2.2.2.2
  (a0 ^ 4 - 6 * a0 ^ 2 * a1 * a4 - 6 * a0 ^ 2 * a2 * a3 + 4 * a0 * a1 ^ 2 * a3
    + 4 * a0 * a1 * a2 ^ 2 + 8 * a0 * a2 * a4 ^ 2 + 8 * a0 * a3 ^ 2 * a4 - 2 * a1 ^ 3 * a2
    + 4 * a1 ^ 2 * a4 ^ 2 - 4 * a1 * a2 * a3 * a4 - 4 * a1 * a3 ^ 3 - 4 * a2 ^ 3 * a4
    + 4 * a2 ^ 2 * a3 ^ 2 - 8 * a3 * a4 ^ 3,
   -a0 ^ 3 * a1 + 4 * a0 ^ 2 * a2 * a4 + 2 * a0 ^ 2 * a3 ^ 2 + 4 * a0 * a1 ^ 2 * a4
    - 2 * a0 * a1 * a2 * a3 - 2 * a0 * a2 ^ 3 - 12 * a0 * a3 * a4 ^ 2 - 2 * a1 ^ 3 * a3
    + 2 * a1 ^ 2 * a2 ^ 2 - 12 * a1 * a2 * a4 ^ 2 + 8 * a1 * a3 ^ 2 * a4 + 8 * a2 ^ 2 * a3 * a4
    - 4 * a2 * a3 ^ 3 + 8 * a4 ^ 4,
   -a0 ^ 3 * a2 + a0 ^ 2 * a1 ^ 2 + 4 * a0 ^ 2 * a3 * a4 - 2 * a0 * a1 * a2 * a4
    - 6 * a0 * a1 * a3 ^ 2 + 4 * a0 * a2 ^ 2 * a3 - 4 * a0 * a4 ^ 3 - 2 * a1 ^ 3 * a4
    + 4 * a1 ^ 2 * a2 * a3 - 2 * a1 * a2 ^ 3 + 8 * a1 * a3 * a4 ^ 2 + 4 * a2 ^ 2 * a4 ^ 2
    - 12 * a2 * a3 ^ 2 * a4 + 4 * a3 ^ 4,
   -a0 ^ 3 * a3 + 2 * a0 ^ 2 * a1 * a2 + 2 * a0 ^ 2 * a4 ^ 2 - a0 * a1 ^ 3
    - 2 * a0 * a1 * a3 * a4 - 6 * a0 * a2 ^ 2 * a4 + 4 * a0 * a2 * a3 ^ 2 + 4 * a1 ^ 2 * a2 * a4
    + 2 * a1 ^ 2 * a3 ^ 2 - 6 * a1 * a2 ^ 2 * a3 - 4 * a1 * a4 ^ 3 + 2 * a2 ^ 4
    + 8 * a2 * a3 * a4 ^ 2 - 4 * a3 ^ 3 * a4,
   -a0 ^ 3 * a4 + 2 * a0 ^ 2 * a1 * a3 + a0 ^ 2 * a2 ^ 2 - 3 * a0 * a1 ^ 2 * a2
    + 4 * a0 * a1 * a4 ^ 2 - 2 * a0 * a2 * a3 * a4 - 2 * a0 * a3 ^ 3 + a1 ^ 4
    - 6 * a1 ^ 2 * a3 * a4 + 4 * a1 * a2 ^ 2 * a4 + 4 * a1 * a2 * a3 ^ 2 - 2 * a2 ^ 3 * a3
    - 4 * a2 * a4 ^ 3 + 4 * a3 ^ 2 * a4 ^ 2)

private theorem z5_ext {x y : Z5} (h0 : x.1 = y.1) (h1 : x.2.1 = y.2.1)
    (h2 : x.2.2.1 = y.2.2.1) (h3 : x.2.2.2.1 = y.2.2.2.1) (h4 : x.2.2.2.2 = y.2.2.2.2) :
    x = y := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  rcases y with ⟨y0, y1, y2, y3, y4⟩
  dsimp only at h0 h1 h2 h3 h4
  rw [h0, h1, h2, h3, h4]

private theorem z5Add_comm (x y : Z5) : z5Add x y = z5Add y x := by
  apply z5_ext <;> dsimp only [z5Add] <;> ring

private theorem z5Add_assoc (x y z : Z5) : z5Add (z5Add x y) z = z5Add x (z5Add y z) := by
  apply z5_ext <;> dsimp only [z5Add] <;> ring

private theorem z5Add_zero (x : Z5) : z5Add x z5Zero = x := by
  apply z5_ext <;> dsimp only [z5Add, z5Zero] <;> ring

private theorem z5Zero_add (x : Z5) : z5Add z5Zero x = x := by
  apply z5_ext <;> dsimp only [z5Add, z5Zero] <;> ring

private theorem z5Sub_eq_add_neg (x y : Z5) : z5Sub x y = z5Add x (z5Neg y) := by
  apply z5_ext <;> dsimp only [z5Sub, z5Add, z5Neg] <;> ring

private theorem z5Sub_add_cancel (x y : Z5) : z5Add (z5Sub x y) y = x := by
  apply z5_ext <;> dsimp only [z5Sub, z5Add] <;> ring

private theorem z5Mul_comm (x y : Z5) : z5Mul x y = z5Mul y x := by
  apply z5_ext <;> dsimp only [z5Mul] <;> ring

private theorem z5Mul_assoc (x y z : Z5) : z5Mul (z5Mul x y) z = z5Mul x (z5Mul y z) := by
  apply z5_ext <;> dsimp only [z5Mul] <;> ring

private theorem z5One_mul (x : Z5) : z5Mul z5One x = x := by
  apply z5_ext <;> dsimp only [z5Mul, z5One] <;> ring

private theorem z5Mul_one (x : Z5) : z5Mul x z5One = x := by
  apply z5_ext <;> dsimp only [z5Mul, z5One] <;> ring

private theorem z5Zero_mul (x : Z5) : z5Mul z5Zero x = z5Zero := by
  apply z5_ext <;> dsimp only [z5Mul, z5Zero] <;> ring

private theorem z5Mul_zero (x : Z5) : z5Mul x z5Zero = z5Zero := by
  apply z5_ext <;> dsimp only [z5Mul, z5Zero] <;> ring

private theorem z5Mul_add (x y z : Z5) : z5Mul x (z5Add y z) = z5Add (z5Mul x y) (z5Mul x z) := by
  apply z5_ext <;> dsimp only [z5Mul, z5Add] <;> ring

private theorem z5Add_mul (x y z : Z5) : z5Mul (z5Add x y) z = z5Add (z5Mul x z) (z5Mul y z) := by
  apply z5_ext <;> dsimp only [z5Mul, z5Add] <;> ring

private theorem z5Mul_sub (x y z : Z5) : z5Mul x (z5Sub y z) = z5Sub (z5Mul x y) (z5Mul x z) := by
  apply z5_ext <;> dsimp only [z5Mul, z5Sub] <;> ring

private theorem z5Sub_mul (x y z : Z5) : z5Mul (z5Sub x y) z = z5Sub (z5Mul x z) (z5Mul y z) := by
  apply z5_ext <;> dsimp only [z5Mul, z5Sub] <;> ring

private theorem z5Mul_neg (x y : Z5) : z5Mul x (z5Neg y) = z5Neg (z5Mul x y) := by
  apply z5_ext <;> dsimp only [z5Mul, z5Neg] <;> ring

private theorem z5Neg_mul (x y : Z5) : z5Mul (z5Neg x) y = z5Neg (z5Mul x y) := by
  apply z5_ext <;> dsimp only [z5Mul, z5Neg] <;> ring

private theorem z5Int_add (a b : ℤ) : z5Int (a + b) = z5Add (z5Int a) (z5Int b) := by
  apply z5_ext <;> dsimp only [z5Int, z5Add] <;> ring

private theorem z5Int_mul (a b : ℤ) : z5Int (a * b) = z5Mul (z5Int a) (z5Int b) := by
  apply z5_ext <;> dsimp only [z5Int, z5Mul] <;> ring

private theorem z5Norm_int (c : ℤ) : z5Norm (z5Int c) = c ^ 5 := by
  dsimp only [z5Norm, z5Int]; ring

private theorem z5Norm_alpha_sub (r : ℤ) : z5Norm (-r, 1, 0, 0, 0) = 2 - r ^ 5 := by
  dsimp only [z5Norm]; ring

private theorem z5Mul_adj_0 (x : Z5) : (z5Mul x (z5Adj x)).1 = z5Norm x := by
  dsimp only [z5Mul, z5Adj, z5Norm]; ring

private theorem z5Mul_adj_1 (x : Z5) : (z5Mul x (z5Adj x)).2.1 = 0 := by
  dsimp only [z5Mul, z5Adj]; ring

private theorem z5Mul_adj_2 (x : Z5) : (z5Mul x (z5Adj x)).2.2.1 = 0 := by
  dsimp only [z5Mul, z5Adj]; ring

private theorem z5Mul_adj_3 (x : Z5) : (z5Mul x (z5Adj x)).2.2.2.1 = 0 := by
  dsimp only [z5Mul, z5Adj]; ring

private theorem z5Mul_adj_4 (x : Z5) : (z5Mul x (z5Adj x)).2.2.2.2 = 0 := by
  dsimp only [z5Mul, z5Adj]; ring

private theorem z5Mul_adj (x : Z5) : z5Mul x (z5Adj x) = z5Int (z5Norm x) :=
  z5_ext (z5Mul_adj_0 x) (z5Mul_adj_1 x) (z5Mul_adj_2 x) (z5Mul_adj_3 x) (z5Mul_adj_4 x)

private theorem z5Dvd_refl (x : Z5) : z5Dvd x x := ⟨z5One, (z5Mul_one x).symm⟩

private theorem z5Dvd_trans {x y z : Z5} (h1 : z5Dvd x y) (h2 : z5Dvd y z) : z5Dvd x z := by
  obtain ⟨q1, rfl⟩ := h1; obtain ⟨q2, rfl⟩ := h2
  exact ⟨z5Mul q1 q2, z5Mul_assoc x q1 q2⟩

private theorem z5Dvd_mul_right {x y : Z5} (h : z5Dvd x y) (z : Z5) : z5Dvd x (z5Mul y z) := by
  obtain ⟨q, rfl⟩ := h; exact ⟨z5Mul q z, z5Mul_assoc x q z⟩

private theorem z5Dvd_mul_left {x y : Z5} (h : z5Dvd x y) (z : Z5) : z5Dvd x (z5Mul z y) := by
  rw [z5Mul_comm]; exact z5Dvd_mul_right h z

private theorem z5Dvd_add {x y z : Z5} (h1 : z5Dvd x y) (h2 : z5Dvd x z) : z5Dvd x (z5Add y z) := by
  obtain ⟨q1, rfl⟩ := h1; obtain ⟨q2, rfl⟩ := h2
  exact ⟨z5Add q1 q2, (z5Mul_add x q1 q2).symm⟩

private theorem z5Dvd_sub {x y z : Z5} (h1 : z5Dvd x y) (h2 : z5Dvd x z) : z5Dvd x (z5Sub y z) := by
  obtain ⟨q1, rfl⟩ := h1; obtain ⟨q2, rfl⟩ := h2
  exact ⟨z5Sub q1 q2, (z5Mul_sub x q1 q2).symm⟩

-- Real embeddings, circulant norm, multiplicativity, Parseval, and 5-term AM-GM

private noncomputable def r5Mul (x y : R5) : R5 :=
  let u0 := x.1; let u1 := x.2.1; let u2 := x.2.2.1; let u3 := x.2.2.2.1; let u4 := x.2.2.2.2
  let v0 := y.1; let v1 := y.2.1; let v2 := y.2.2.1; let v3 := y.2.2.2.1; let v4 := y.2.2.2.2
  (u0 * v0 + 2 * (u1 * v4 + u2 * v3 + u3 * v2 + u4 * v1),
   u0 * v1 + u1 * v0 + 2 * (u2 * v4 + u3 * v3 + u4 * v2),
   u0 * v2 + u1 * v1 + u2 * v0 + 2 * (u3 * v4 + u4 * v3),
   u0 * v3 + u1 * v2 + u2 * v1 + u3 * v0 + 2 * (u4 * v4),
   u0 * v4 + u1 * v3 + u2 * v2 + u3 * v1 + u4 * v0)

private noncomputable def z5ToR (x : Z5) : R5 :=
  ((x.1 : ℝ), (x.2.1 : ℝ), (x.2.2.1 : ℝ), (x.2.2.2.1 : ℝ), (x.2.2.2.2 : ℝ))

private noncomputable def norm5R (x : R5) : ℝ :=
  let a0 := x.1; let a1 := x.2.1; let a2 := x.2.2.1; let a3 := x.2.2.2.1; let a4 := x.2.2.2.2
  a0 ^ 5 + 2 * a1 ^ 5 + 4 * a2 ^ 5 + 8 * a3 ^ 5 + 16 * a4 ^ 5
    - 10 * a0 ^ 3 * a1 * a4 - 10 * a0 ^ 3 * a2 * a3 + 10 * a0 ^ 2 * a1 ^ 2 * a3
    + 10 * a0 ^ 2 * a1 * a2 ^ 2 + 20 * a0 ^ 2 * a2 * a4 ^ 2 + 20 * a0 ^ 2 * a3 ^ 2 * a4
    - 10 * a0 * a1 ^ 3 * a2 + 20 * a0 * a1 ^ 2 * a4 ^ 2 - 20 * a0 * a1 * a2 * a3 * a4
    - 20 * a0 * a1 * a3 ^ 3 - 20 * a0 * a2 ^ 3 * a4 + 20 * a0 * a2 ^ 2 * a3 ^ 2
    - 40 * a0 * a3 * a4 ^ 3 - 20 * a1 ^ 3 * a3 * a4 + 20 * a1 ^ 2 * a2 ^ 2 * a4
    + 20 * a1 ^ 2 * a2 * a3 ^ 2 - 20 * a1 * a2 ^ 3 * a3 - 40 * a1 * a2 * a4 ^ 3
    + 40 * a1 * a3 ^ 2 * a4 ^ 2 + 40 * a2 ^ 2 * a3 * a4 ^ 2 - 40 * a2 * a3 ^ 3 * a4

private noncomputable def circ5 (u : R5) : ℝ :=
  let u0 := u.1; let u1 := u.2.1; let u2 := u.2.2.1; let u3 := u.2.2.2.1; let u4 := u.2.2.2.2
  u0 ^ 5 + u1 ^ 5 + u2 ^ 5 + u3 ^ 5 + u4 ^ 5
    - 5 * u0 ^ 3 * u1 * u4 - 5 * u0 ^ 3 * u2 * u3 + 5 * u0 ^ 2 * u1 ^ 2 * u3
    + 5 * u0 ^ 2 * u1 * u2 ^ 2 + 5 * u0 ^ 2 * u2 * u4 ^ 2 + 5 * u0 ^ 2 * u3 ^ 2 * u4
    - 5 * u0 * u1 ^ 3 * u2 + 5 * u0 * u1 ^ 2 * u4 ^ 2 - 5 * u0 * u1 * u2 * u3 * u4
    - 5 * u0 * u1 * u3 ^ 3 - 5 * u0 * u2 ^ 3 * u4 + 5 * u0 * u2 ^ 2 * u3 ^ 2
    - 5 * u0 * u3 * u4 ^ 3 - 5 * u1 ^ 3 * u3 * u4 + 5 * u1 ^ 2 * u2 ^ 2 * u4
    + 5 * u1 ^ 2 * u2 * u3 ^ 2 - 5 * u1 * u2 ^ 3 * u3 - 5 * u1 * u2 * u4 ^ 3
    + 5 * u1 * u3 ^ 2 * u4 ^ 2 + 5 * u2 ^ 2 * u3 * u4 ^ 2 - 5 * u2 * u3 ^ 3 * u4

private noncomputable def r5Scale (a : ℝ) (x : R5) : R5 :=
  (x.1, x.2.1 * a, x.2.2.1 * a ^ 2, x.2.2.2.1 * a ^ 3, x.2.2.2.2 * a ^ 4)

private noncomputable def r5Conv (u v : R5) : R5 :=
  let u0 := u.1; let u1 := u.2.1; let u2 := u.2.2.1; let u3 := u.2.2.2.1; let u4 := u.2.2.2.2
  let v0 := v.1; let v1 := v.2.1; let v2 := v.2.2.1; let v3 := v.2.2.2.1; let v4 := v.2.2.2.2
  (u0 * v0 + u1 * v4 + u2 * v3 + u3 * v2 + u4 * v1,
   u0 * v1 + u1 * v0 + u2 * v4 + u3 * v3 + u4 * v2,
   u0 * v2 + u1 * v1 + u2 * v0 + u3 * v4 + u4 * v3,
   u0 * v3 + u1 * v2 + u2 * v1 + u3 * v0 + u4 * v4,
   u0 * v4 + u1 * v3 + u2 * v2 + u3 * v1 + u4 * v0)

private noncomputable def S0U (u : R5) : ℝ := u.1 + u.2.1 + u.2.2.1 + u.2.2.2.1 + u.2.2.2.2

private noncomputable def AU (s : ℝ) (u : R5) : ℝ :=
  u.1 + ((s - 1) / 4) * (u.2.1 + u.2.2.2.2) + ((-s - 1) / 4) * (u.2.2.1 + u.2.2.2.1)

private noncomputable def BU (s : ℝ) (u : R5) : ℝ :=
  (u.2.1 - u.2.2.2.2) + ((s - 1) / 2) * (u.2.2.1 - u.2.2.2.1)

private noncomputable def TU (s : ℝ) (u : R5) : ℝ := (AU s u) ^ 2 + ((5 + s) / 8) * (BU s u) ^ 2

private noncomputable def QForm (a : ℝ) (y : R5) : ℝ :=
  y.1 ^ 2 + a ^ 2 * y.2.1 ^ 2 + a ^ 4 * y.2.2.1 ^ 2 +
    2 * a * y.2.2.2.1 ^ 2 + 2 * a ^ 3 * y.2.2.2.2 ^ 2

private theorem r5Scale_mul {a : ℝ} (ha : a ^ 5 = 2) (x y : R5) :
    r5Scale a (r5Mul x y) = r5Conv (r5Scale a x) (r5Scale a y) := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  rcases y with ⟨y0, y1, y2, y3, y4⟩
  dsimp only [r5Scale, r5Mul, r5Conv]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · linear_combination -(x1 * y4 + x2 * y3 + x3 * y2 + x4 * y1) * ha
  · linear_combination -(x2 * y4 + x3 * y3 + x4 * y2) * a * ha
  · linear_combination -(x3 * y4 + x4 * y3) * a ^ 2 * ha
  · linear_combination -(x4 * y4) * a ^ 3 * ha
  · ring

private theorem S0U_conv (u v : R5) : S0U (r5Conv u v) = S0U u * S0U v := by
  dsimp only [S0U, r5Conv]; ring

private theorem AU_conv {s : ℝ} (hs : s ^ 2 = 5) (u v : R5) :
    AU s (r5Conv u v) = AU s u * AU s v - ((5 + s) / 8) * BU s u * BU s v := by
  let a1u := (u.2.1 + u.2.2.2.2 - u.2.2.1 - u.2.2.2.1) / 4
  let a1v := (v.2.1 + v.2.2.2.2 - v.2.2.1 - v.2.2.2.1) / 4
  let b0u := (u.2.1 - u.2.2.2.2) - (u.2.2.1 - u.2.2.2.1) / 2
  let b0v := (v.2.1 - v.2.2.2.2) - (v.2.2.1 - v.2.2.2.1) / 2
  let b1u := (u.2.2.1 - u.2.2.2.1) / 2
  let b1v := (v.2.2.1 - v.2.2.2.1) / 2
  let c2 := a1u * a1v - (5 / 8) * b1u * b1v - (1 / 8) * (b0u * b1v + b1u * b0v)
  let c3 := -(1 / 8) * b1u * b1v
  have hid : AU s (r5Conv u v) - (AU s u * AU s v - ((5 + s) / 8) * BU s u * BU s v) =
      -(c2 + c3 * s) * (s ^ 2 - 5) := by
    dsimp only [AU, BU, r5Conv, c2, c3, a1u, a1v, b0u, b0v, b1u, b1v]; ring
  rw [hs] at hid; linarith

private theorem BU_conv {s : ℝ} (hs : s ^ 2 = 5) (u v : R5) :
    BU s (r5Conv u v) = AU s u * BU s v + BU s u * AU s v := by
  let a1u := (u.2.1 + u.2.2.2.2 - u.2.2.1 - u.2.2.2.1) / 4
  let a1v := (v.2.1 + v.2.2.2.2 - v.2.2.1 - v.2.2.2.1) / 4
  let b1u := (u.2.2.1 - u.2.2.2.1) / 2
  let b1v := (v.2.2.1 - v.2.2.2.1) / 2
  have hid : BU s (r5Conv u v) - (AU s u * BU s v + BU s u * AU s v) =
      -(a1u * b1v + b1u * a1v) * (s ^ 2 - 5) := by
    dsimp only [AU, BU, r5Conv, a1u, a1v, b1u, b1v]; ring
  rw [hs] at hid; linarith

private theorem TU_conv {s : ℝ} (hs : s ^ 2 = 5) (u v : R5) :
    TU s (r5Conv u v) = TU s u * TU s v := by
  dsimp only [TU]
  rw [AU_conv hs u v, BU_conv hs u v]
  ring

private theorem TU_eq_quad {s : ℝ} (hs : s ^ 2 = 5) (u : R5) :
    TU s u = (2 * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2.1 ^ 2 + u.2.2.2.1 ^ 2 + u.2.2.2.2 ^ 2) -
      (u.1 * u.2.1 + u.2.1 * u.2.2.1 + u.2.2.1 * u.2.2.2.1 + u.2.2.2.1 * u.2.2.2.2 + u.2.2.2.2 * u.1) -
      (u.1 * u.2.2.1 + u.2.1 * u.2.2.2.1 + u.2.2.1 * u.2.2.2.2 + u.2.2.2.1 * u.1 + u.2.2.2.2 * u.2.1) +
      s * ((u.1 * u.2.1 + u.2.1 * u.2.2.1 + u.2.2.1 * u.2.2.2.1 + u.2.2.2.1 * u.2.2.2.2 + u.2.2.2.2 * u.1) -
        (u.1 * u.2.2.1 + u.2.1 * u.2.2.2.1 + u.2.2.1 * u.2.2.2.2 + u.2.2.2.1 * u.1 + u.2.2.2.2 * u.2.1))) / 2 := by
  let a1u := (u.2.1 + u.2.2.2.2 - u.2.2.1 - u.2.2.2.1) / 4
  let b0u := (u.2.1 - u.2.2.2.2) - (u.2.2.1 - u.2.2.2.1) / 2
  let b1u := (u.2.2.1 - u.2.2.2.1) / 2
  let c2 := a1u ^ 2 + (5 / 8) * b1u ^ 2 + (1 / 4) * b0u * b1u
  let c3 := (1 / 8) * b1u ^ 2
  have hid : TU s u - (2 * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2.1 ^ 2 + u.2.2.2.1 ^ 2 + u.2.2.2.2 ^ 2) -
      (u.1 * u.2.1 + u.2.1 * u.2.2.1 + u.2.2.1 * u.2.2.2.1 + u.2.2.2.1 * u.2.2.2.2 + u.2.2.2.2 * u.1) -
      (u.1 * u.2.2.1 + u.2.1 * u.2.2.2.1 + u.2.2.1 * u.2.2.2.2 + u.2.2.2.1 * u.1 + u.2.2.2.2 * u.2.1) +
      s * ((u.1 * u.2.1 + u.2.1 * u.2.2.1 + u.2.2.1 * u.2.2.2.1 + u.2.2.2.1 * u.2.2.2.2 + u.2.2.2.2 * u.1) -
        (u.1 * u.2.2.1 + u.2.1 * u.2.2.2.1 + u.2.2.1 * u.2.2.2.2 + u.2.2.2.1 * u.1 + u.2.2.2.2 * u.2.1))) / 2 =
      (c2 + c3 * s) * (s ^ 2 - 5) := by
    dsimp only [TU, AU, BU, c2, c3, a1u, b0u, b1u]; ring
  rw [hs] at hid; linarith

private theorem circ5_factor (u : R5) :
    4 * circ5 u = S0U u *
      ((2 * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2.1 ^ 2 + u.2.2.2.1 ^ 2 + u.2.2.2.2 ^ 2) -
        (u.1 * u.2.1 + u.2.1 * u.2.2.1 + u.2.2.1 * u.2.2.2.1 + u.2.2.2.1 * u.2.2.2.2 + u.2.2.2.2 * u.1) -
        (u.1 * u.2.2.1 + u.2.1 * u.2.2.2.1 + u.2.2.1 * u.2.2.2.2 + u.2.2.2.1 * u.1 + u.2.2.2.2 * u.2.1)) ^ 2 -
       5 * ((u.1 * u.2.1 + u.2.1 * u.2.2.1 + u.2.2.1 * u.2.2.2.1 + u.2.2.2.1 * u.2.2.2.2 + u.2.2.2.2 * u.1) -
        (u.1 * u.2.2.1 + u.2.1 * u.2.2.2.1 + u.2.2.1 * u.2.2.2.2 + u.2.2.2.1 * u.1 + u.2.2.2.2 * u.2.1)) ^ 2) := by
  dsimp only [circ5, S0U]; ring

private theorem norm5R_eq_circ5 {a : ℝ} (ha : a ^ 5 = 2) (y : R5) :
    circ5 (r5Scale a y) = norm5R y := by
  rcases y with ⟨y0, y1, y2, y3, y4⟩
  have hgroup : circ5 (r5Scale a (y0, y1, y2, y3, y4)) =
      y0 ^ 5 +
      (y1 ^ 5 - 5 * y0 ^ 3 * y1 * y4 - 5 * y0 ^ 3 * y2 * y3 + 5 * y0 ^ 2 * y1 ^ 2 * y3 +
        5 * y0 ^ 2 * y1 * y2 ^ 2 - 5 * y0 * y1 ^ 3 * y2) * a ^ 5 +
      (y2 ^ 5 + 5 * y0 ^ 2 * y2 * y4 ^ 2 + 5 * y0 ^ 2 * y3 ^ 2 * y4 + 5 * y0 * y1 ^ 2 * y4 ^ 2 -
        5 * y0 * y1 * y2 * y3 * y4 - 5 * y0 * y1 * y3 ^ 3 - 5 * y0 * y2 ^ 3 * y4 +
        5 * y0 * y2 ^ 2 * y3 ^ 2 - 5 * y1 ^ 3 * y3 * y4 + 5 * y1 ^ 2 * y2 ^ 2 * y4 +
        5 * y1 ^ 2 * y2 * y3 ^ 2 - 5 * y1 * y2 ^ 3 * y3) * (a ^ 5) ^ 2 +
      (y3 ^ 5 - 5 * y0 * y3 * y4 ^ 3 - 5 * y1 * y2 * y4 ^ 3 + 5 * y1 * y3 ^ 2 * y4 ^ 2 +
        5 * y2 ^ 2 * y3 * y4 ^ 2 - 5 * y2 * y3 ^ 3 * y4) * (a ^ 5) ^ 3 +
      y4 ^ 5 * (a ^ 5) ^ 4 := by
    dsimp only [circ5, r5Scale]; ring
  rw [hgroup, ha]
  dsimp only [norm5R]; ring

private theorem norm5R_eq_S0_T1_T2 {a s : ℝ} (ha : a ^ 5 = 2) (hs : s ^ 2 = 5) (y : R5) :
    S0U (r5Scale a y) * TU s (r5Scale a y) * TU (-s) (r5Scale a y) = norm5R y := by
  set u := r5Scale a y
  have hT1 := TU_eq_quad hs u
  have hT2 := TU_eq_quad (by linear_combination hs : (-s) ^ 2 = 5) u
  have hcirc := circ5_factor u
  have hprod : 4 * (S0U u * TU s u * TU (-s) u) = 4 * circ5 u := by
    rw [hcirc, hT1, hT2]
    set B0 := u.1 ^ 2 + u.2.1 ^ 2 + u.2.2.1 ^ 2 + u.2.2.2.1 ^ 2 + u.2.2.2.2 ^ 2
    set A1 := u.1 * u.2.1 + u.2.1 * u.2.2.1 + u.2.2.1 * u.2.2.2.1 + u.2.2.2.1 * u.2.2.2.2 + u.2.2.2.2 * u.1
    set A2 := u.1 * u.2.2.1 + u.2.1 * u.2.2.2.1 + u.2.2.1 * u.2.2.2.2 + u.2.2.2.1 * u.1 + u.2.2.2.2 * u.2.1
    linear_combination -S0U u * (A1 - A2) ^ 2 * hs
  have h1 : S0U u * TU s u * TU (-s) u = circ5 u := by linarith
  exact h1.trans (norm5R_eq_circ5 ha y)

private theorem exists_alpha_and_sqrt5 :
    ∃ a s : ℝ, 0 < a ∧ a < 23 / 20 ∧ a ^ 5 = 2 ∧ 0 < s ∧ s < 5 ∧ s ^ 2 = 5 := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 5) (Set.Icc (1 : ℝ) (23 / 20)) :=
    (continuous_pow 5).continuousOn
  have hmem : (2 : ℝ) ∈ Set.Icc ((1 : ℝ) ^ 5) ((23 / 20 : ℝ) ^ 5) := by
    constructor <;> norm_num
  obtain ⟨a, ha_icc, ha5⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 23 / 20) hcont hmem
  have ha_pos : 0 < a := by linarith [ha_icc.1]
  have ha_lt : a < 23 / 20 := by
    rcases lt_or_eq_of_le ha_icc.2 with h | h
    · exact h
    · exfalso; rw [h] at ha5; norm_num at ha5
  have hs_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs_lt : Real.sqrt 5 < 5 := by nlinarith
  exact ⟨a, Real.sqrt 5, ha_pos, ha_lt, ha5, hs_pos, hs_lt, hs2⟩

private theorem norm5R_mul (x y : R5) : norm5R (r5Mul x y) = norm5R x * norm5R y := by
  obtain ⟨a, s, _, _, ha5, _, _, hs2⟩ := exists_alpha_and_sqrt5
  rw [← norm5R_eq_S0_T1_T2 ha5 hs2 (r5Mul x y), ← norm5R_eq_S0_T1_T2 ha5 hs2 x,
    ← norm5R_eq_S0_T1_T2 ha5 hs2 y, r5Scale_mul ha5 x y, S0U_conv,
    TU_conv hs2, TU_conv (by linear_combination hs2 : (-s) ^ 2 = 5)]
  ring

private theorem z5ToR_mul (x y : Z5) : z5ToR (z5Mul x y) = r5Mul (z5ToR x) (z5ToR y) := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  rcases y with ⟨y0, y1, y2, y3, y4⟩
  dsimp only [z5ToR, z5Mul, r5Mul]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> push_cast <;> ring

private theorem norm5R_z5ToR (x : Z5) : norm5R (z5ToR x) = (z5Norm x : ℝ) := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  dsimp only [norm5R, z5ToR, z5Norm]; push_cast; ring

private theorem z5Norm_mul (x y : Z5) : z5Norm (z5Mul x y) = z5Norm x * z5Norm y := by
  have hR : (z5Norm (z5Mul x y) : ℝ) = ((z5Norm x * z5Norm y : ℤ) : ℝ) := by
    rw [← norm5R_z5ToR, z5ToR_mul, norm5R_mul, norm5R_z5ToR, norm5R_z5ToR, Int.cast_mul]
  exact_mod_cast hR

private theorem z5Norm_zero_dvd2 {x : Z5} (h : z5Norm x = 0) : 2 ∣ x.1 := by
  let K : ℤ := x.2.1 ^ 5 + 2 * x.2.2.1 ^ 5 + 4 * x.2.2.2.1 ^ 5 + 8 * x.2.2.2.2 ^ 5
    - 5 * x.1 ^ 3 * x.2.1 * x.2.2.2.2 - 5 * x.1 ^ 3 * x.2.2.1 * x.2.2.2.1
    + 5 * x.1 ^ 2 * x.2.1 ^ 2 * x.2.2.2.1 + 5 * x.1 ^ 2 * x.2.1 * x.2.2.1 ^ 2
    + 10 * x.1 ^ 2 * x.2.2.1 * x.2.2.2.2 ^ 2 + 10 * x.1 ^ 2 * x.2.2.2.1 ^ 2 * x.2.2.2.2
    - 5 * x.1 * x.2.1 ^ 3 * x.2.2.1 + 10 * x.1 * x.2.1 ^ 2 * x.2.2.2.2 ^ 2
    - 10 * x.1 * x.2.1 * x.2.2.1 * x.2.2.2.1 * x.2.2.2.2 - 10 * x.1 * x.2.1 * x.2.2.2.1 ^ 3
    - 10 * x.1 * x.2.2.1 ^ 3 * x.2.2.2.2 + 10 * x.1 * x.2.2.1 ^ 2 * x.2.2.2.1 ^ 2
    - 20 * x.1 * x.2.2.2.1 * x.2.2.2.2 ^ 3 - 10 * x.2.1 ^ 3 * x.2.2.2.1 * x.2.2.2.2
    + 10 * x.2.1 ^ 2 * x.2.2.1 ^ 2 * x.2.2.2.2 + 10 * x.2.1 ^ 2 * x.2.2.1 * x.2.2.2.1 ^ 2
    - 10 * x.2.1 * x.2.2.1 ^ 3 * x.2.2.2.1 - 20 * x.2.1 * x.2.2.1 * x.2.2.2.2 ^ 3
    + 20 * x.2.1 * x.2.2.2.1 ^ 2 * x.2.2.2.2 ^ 2 + 20 * x.2.2.1 ^ 2 * x.2.2.2.1 * x.2.2.2.2 ^ 2
    - 20 * x.2.2.1 * x.2.2.2.1 ^ 3 * x.2.2.2.2
  have hmod : x.1 ^ 5 = 2 * (-K) := by
    have : z5Norm x - x.1 ^ 5 = 2 * K := by dsimp only [z5Norm, K]; ring
    linarith
  have h2p : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  exact h2p.dvd_of_dvd_pow ⟨-K, hmod⟩

private theorem z5Norm_shift_zero {x : Z5} (h : z5Norm x = 0) :
    ∃ q : ℤ, x.1 = 2 * q ∧ z5Norm (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, q) = 0 := by
  obtain ⟨q, hq⟩ := z5Norm_zero_dvd2 h
  refine ⟨q, hq, ?_⟩
  have hmul : x = z5Mul z5Alpha (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, q) := by
    apply z5_ext <;> dsimp only [z5Mul, z5Alpha] <;> omega
  have hnm : z5Norm x = 2 * z5Norm (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, q) := by
    calc z5Norm x = z5Norm (z5Mul z5Alpha (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, q)) := congrArg z5Norm hmul
      _ = 2 * z5Norm (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, q) := by
        rw [z5Norm_mul, show z5Norm z5Alpha = 2 by dsimp only [z5Norm, z5Alpha]; ring]
  omega

private theorem z5Norm_eq_zero_imp :
    ∀ n : ℕ, ∀ x : Z5,
      x.1.natAbs + x.2.1.natAbs + x.2.2.1.natAbs + x.2.2.2.1.natAbs + x.2.2.2.2.natAbs = n →
      z5Norm x = 0 → x = z5Zero := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hn hnorm
    by_cases hn0 : n = 0
    · apply z5_ext <;> dsimp only [z5Zero] <;> omega
    · obtain ⟨q0, hq0, h1⟩ := z5Norm_shift_zero hnorm
      obtain ⟨q1, hq1, h2⟩ := z5Norm_shift_zero h1
      dsimp only at hq1 h2
      obtain ⟨q2, hq2, h3⟩ := z5Norm_shift_zero h2
      dsimp only at hq2 h3
      obtain ⟨q3, hq3, h4⟩ := z5Norm_shift_zero h3
      dsimp only at hq3 h4
      obtain ⟨q4, hq4, h5⟩ := z5Norm_shift_zero h4
      dsimp only at hq4 h5
      let y : Z5 := (q0, q1, q2, q3, q4)
      have hsum : y.1.natAbs + y.2.1.natAbs + y.2.2.1.natAbs + y.2.2.2.1.natAbs + y.2.2.2.2.natAbs < n := by
        dsimp only [y]
        have ha0 : x.1.natAbs = 2 * q0.natAbs := by rw [hq0, Int.natAbs_mul]; rfl
        have ha1 : x.2.1.natAbs = 2 * q1.natAbs := by rw [hq1, Int.natAbs_mul]; rfl
        have ha2 : x.2.2.1.natAbs = 2 * q2.natAbs := by rw [hq2, Int.natAbs_mul]; rfl
        have ha3 : x.2.2.2.1.natAbs = 2 * q3.natAbs := by rw [hq3, Int.natAbs_mul]; rfl
        have ha4 : x.2.2.2.2.natAbs = 2 * q4.natAbs := by rw [hq4, Int.natAbs_mul]; rfl
        omega
      have hy0 : y = z5Zero := ih _ hsum y rfl h5
      apply z5_ext
      · rw [hq0, show q0 = 0 from congrArg Prod.fst hy0]; dsimp only [z5Zero]; ring
      · rw [hq1, show q1 = 0 from congrArg (fun p : Z5 => p.2.1) hy0]; dsimp only [z5Zero]; ring
      · rw [hq2, show q2 = 0 from congrArg (fun p : Z5 => p.2.2.1) hy0]; dsimp only [z5Zero]; ring
      · rw [hq3, show q3 = 0 from congrArg (fun p : Z5 => p.2.2.2.1) hy0]; dsimp only [z5Zero]; ring
      · rw [hq4, show q4 = 0 from congrArg (fun p : Z5 => p.2.2.2.2) hy0]; dsimp only [z5Zero]; ring

private theorem z5Norm_eq_zero_iff (x : Z5) : z5Norm x = 0 ↔ x = z5Zero := by
  constructor
  · exact z5Norm_eq_zero_imp _ x rfl
  · rintro rfl; dsimp only [z5Norm, z5Zero]; ring

private theorem z5Mul_left_cancel {x y z : Z5} (hx : x ≠ z5Zero) (h : z5Mul x y = z5Mul x z) :
    y = z := by
  have hsub : z5Mul x (z5Sub y z) = z5Zero := by
    rw [z5Mul_sub, h]
    apply z5_ext <;> dsimp only [z5Sub, z5Zero] <;> ring
  have hn : z5Norm x * z5Norm (z5Sub y z) = 0 := by
    rw [← z5Norm_mul, hsub, (z5Norm_eq_zero_iff z5Zero).mpr rfl]
  have hnx : z5Norm x ≠ 0 := fun h0 => hx ((z5Norm_eq_zero_iff x).mp h0)
  have hnyz : z5Norm (z5Sub y z) = 0 := (mul_eq_zero.mp hn).resolve_left hnx
  have hyz : z5Sub y z = z5Zero := (z5Norm_eq_zero_iff _).mp hnyz
  apply z5_ext
  · have := congrArg Prod.fst hyz; dsimp only [z5Sub, z5Zero] at this; omega
  · have := congrArg (fun p : Z5 => p.2.1) hyz; dsimp only [z5Sub, z5Zero] at this; omega
  · have := congrArg (fun p : Z5 => p.2.2.1) hyz; dsimp only [z5Sub, z5Zero] at this; omega
  · have := congrArg (fun p : Z5 => p.2.2.2.1) hyz; dsimp only [z5Sub, z5Zero] at this; omega
  · have := congrArg (fun p : Z5 => p.2.2.2.2) hyz; dsimp only [z5Sub, z5Zero] at this; omega

private theorem z5_unit_of_norm_natAbs_one {x : Z5} (h : (z5Norm x).natAbs = 1) :
    ∃ v : Z5, z5Mul x v = z5One := by
  have h1 : z5Norm x = 1 ∨ z5Norm x = -1 := by omega
  rcases h1 with hp | hm
  · refine ⟨z5Adj x, ?_⟩
    rw [z5Mul_adj, hp]; rfl
  · refine ⟨z5Neg (z5Adj x), ?_⟩
    rw [z5Mul_neg, z5Mul_adj, hm]
    apply z5_ext <;> dsimp only [z5Neg, z5Int, z5One] <;> ring

-- 5-term AM-GM, Parseval, and 15-interval 1D Dedekind-Hasse

private theorem amgm5 {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    3125 * x * y ^ 2 * z ^ 2 ≤ (x + 2 * y + 2 * z) ^ 5 := by
  set w := (y + z) / 2
  have hw : 0 ≤ w := by dsimp only [w]; linarith
  have hyz : y * z ≤ w ^ 2 := by
    have hdiff : w ^ 2 - y * z = (y - z) ^ 2 / 4 := by dsimp only [w]; ring
    have hnn : 0 ≤ (y - z) ^ 2 / 4 := div_nonneg (sq_nonneg _) (by norm_num)
    linarith
  have hyz2 : y ^ 2 * z ^ 2 ≤ w ^ 4 := by
    have h1 : 0 ≤ y * z := mul_nonneg hy hz
    have h2 : 0 ≤ w ^ 2 + y * z := by linarith [sq_nonneg w]
    have h3 : w ^ 4 - y ^ 2 * z ^ 2 = (w ^ 2 - y * z) * (w ^ 2 + y * z) := by ring
    have h4 : 0 ≤ (w ^ 2 - y * z) * (w ^ 2 + y * z) := mul_nonneg (by linarith) h2
    linarith
  have hpoly : (x + 4 * w) ^ 5 - 3125 * x * w ^ 4 =
      (x - w) ^ 2 * (x ^ 3 + 22 * x ^ 2 * w + 203 * x * w ^ 2 + 1024 * w ^ 3) := by ring
  have hnonneg : 0 ≤ (x + 4 * w) ^ 5 - 3125 * x * w ^ 4 := by
    rw [hpoly]
    exact mul_nonneg (sq_nonneg (x - w)) (by positivity)
  have hsum : x + 2 * y + 2 * z = x + 4 * w := by dsimp only [w]; ring
  have hstep : 3125 * x * y ^ 2 * z ^ 2 ≤ 3125 * x * w ^ 4 := by
    have h1 : 0 ≤ 3125 * x := by linarith
    have h2 : 0 ≤ 3125 * x * (w ^ 4 - y ^ 2 * z ^ 2) := mul_nonneg h1 (by linarith)
    linarith
  rw [hsum]
  linarith

private theorem norm5R_lt_one_of_Q_lt_one {a s : ℝ} (ha_pos : 0 < a) (ha : a ^ 5 = 2)
    (hs : s ^ 2 = 5) (hs_lt : s < 5) (hs_pos : 0 < s) {y : R5} (hQ : QForm a y < 1) :
    |norm5R y| < 1 := by
  set u := r5Scale a y
  have hT1_nn : 0 ≤ TU s u := by
    dsimp only [TU]; exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
  have hT2_nn : 0 ≤ TU (-s) u := by
    dsimp only [TU]; exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
  have hparseval : (S0U u) ^ 2 + 2 * TU s u + 2 * TU (-s) u = 5 * QForm a y := by
    rw [TU_eq_quad hs u, TU_eq_quad (by linear_combination hs : (-s) ^ 2 = 5) u]
    rcases y with ⟨y0, y1, y2, y3, y4⟩
    dsimp only [u, r5Scale, S0U, QForm]
    linear_combination 5 * (y3 ^ 2 * a + y4 ^ 2 * a ^ 3) * ha
  have hnorm_eq : S0U u * TU s u * TU (-s) u = norm5R y := norm5R_eq_S0_T1_T2 ha hs y
  have hamgm := amgm5 (sq_nonneg (S0U u)) hT1_nn hT2_nn
  rw [hparseval] at hamgm
  have hsq : (norm5R y) ^ 2 ≤ (QForm a y) ^ 5 := by
    have h1 : 3125 * (norm5R y) ^ 2 = 3125 * (S0U u) ^ 2 * (TU s u) ^ 2 * (TU (-s) u) ^ 2 := by
      rw [← hnorm_eq]; ring
    have h2 : (5 * QForm a y) ^ 5 = 3125 * (QForm a y) ^ 5 := by ring
    linarith
  have hQ_nn : 0 ≤ QForm a y := by
    rcases y with ⟨y0, y1, y2, y3, y4⟩
    dsimp only [QForm]; positivity
  have hQ5 : (QForm a y) ^ 5 < 1 := by
    have h1 : (QForm a y) ^ 2 ≤ QForm a y := by
      have : 0 ≤ QForm a y * (1 - QForm a y) := mul_nonneg hQ_nn (by linarith)
      linarith
    have h2 : (QForm a y) ^ 4 ≤ (QForm a y) ^ 2 := by
      have : 0 ≤ (QForm a y) ^ 2 * (1 - (QForm a y) ^ 2) := mul_nonneg (sq_nonneg _) (by linarith)
      linarith
    have h3 : (QForm a y) ^ 5 ≤ (QForm a y) ^ 4 := by
      have : 0 ≤ (QForm a y) ^ 4 * (1 - QForm a y) := mul_nonneg (by positivity) (by linarith)
      linarith
    linarith
  have hsq_lt : (norm5R y) ^ 2 < 1 := lt_of_le_of_lt hsq hQ5
  rw [abs_lt]
  constructor <;> nlinarith only [hsq_lt]

private theorem dh_interval {t a b m1 m2 m3 m4 m6 m8 m12 : ℝ}
    (hab : a < b) (ha : a ≤ t) (hb : t ≤ b)
    (hfa : 4 * (a - m1) ^ 2 + 4 * (2 * a - m2) ^ 2 + 4 * (3 * a - m3) ^ 2 +
      3 * (4 * a - m4) ^ 2 + 2 * (6 * a - m6) ^ 2 + (8 * a - m8) ^ 2 + (12 * a - m12) ^ 2 ≤ 2)
    (hfb : 4 * (b - m1) ^ 2 + 4 * (2 * b - m2) ^ 2 + 4 * (3 * b - m3) ^ 2 +
      3 * (4 * b - m4) ^ 2 + 2 * (6 * b - m6) ^ 2 + (8 * b - m8) ^ 2 + (12 * b - m12) ^ 2 ≤ 2) :
    4 * (t - m1) ^ 2 + 4 * (2 * t - m2) ^ 2 + 4 * (3 * t - m3) ^ 2 +
      3 * (4 * t - m4) ^ 2 + 2 * (6 * t - m6) ^ 2 + (8 * t - m8) ^ 2 + (12 * t - m12) ^ 2 ≤ 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 : 0 ≤ (b - t) * (2 - (4 * (a - m1) ^ 2 + 4 * (2 * a - m2) ^ 2 + 4 * (3 * a - m3) ^ 2 +
      3 * (4 * a - m4) ^ 2 + 2 * (6 * a - m6) ^ 2 + (8 * a - m8) ^ 2 + (12 * a - m12) ^ 2)) :=
    mul_nonneg (sub_nonneg.mpr hb) (by linarith)
  have h2 : 0 ≤ (t - a) * (2 - (4 * (b - m1) ^ 2 + 4 * (2 * b - m2) ^ 2 + 4 * (3 * b - m3) ^ 2 +
      3 * (4 * b - m4) ^ 2 + 2 * (6 * b - m6) ^ 2 + (8 * b - m8) ^ 2 + (12 * b - m12) ^ 2)) :=
    mul_nonneg (sub_nonneg.mpr ha) (by linarith)
  have h3 : 0 ≤ 384 * (b - a) * (t - a) * (b - t) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hba)) (sub_nonneg.mpr ha)) (sub_nonneg.mpr hb)
  have hid : (b - a) * (2 - (4 * (t - m1) ^ 2 + 4 * (2 * t - m2) ^ 2 + 4 * (3 * t - m3) ^ 2 +
      3 * (4 * t - m4) ^ 2 + 2 * (6 * t - m6) ^ 2 + (8 * t - m8) ^ 2 + (12 * t - m12) ^ 2)) =
      (b - t) * (2 - (4 * (a - m1) ^ 2 + 4 * (2 * a - m2) ^ 2 + 4 * (3 * a - m3) ^ 2 +
        3 * (4 * a - m4) ^ 2 + 2 * (6 * a - m6) ^ 2 + (8 * a - m8) ^ 2 + (12 * a - m12) ^ 2)) +
      (t - a) * (2 - (4 * (b - m1) ^ 2 + 4 * (2 * b - m2) ^ 2 + 4 * (3 * b - m3) ^ 2 +
        3 * (4 * b - m4) ^ 2 + 2 * (6 * b - m6) ^ 2 + (8 * b - m8) ^ 2 + (12 * b - m12) ^ 2)) +
      384 * (b - a) * (t - a) * (b - t) := by ring
  nlinarith only [hba, h1, h2, h3, hid]

private theorem dh_1d_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ∃ m1 m2 m3 m4 m6 m8 m12 : ℤ,
      4 * (t - m1) ^ 2 + 4 * (2 * t - m2) ^ 2 + 4 * (3 * t - m3) ^ 2 +
      3 * (4 * t - m4) ^ 2 + 2 * (6 * t - m6) ^ 2 + (8 * t - m8) ^ 2 +
      (12 * t - m12) ^ 2 ≤ 2 := by
  by_cases h1 : t ≤ 1 / 24
  · exact ⟨0, 0, 0, 0, 0, 0, 0, by push_cast; exact dh_interval (by norm_num) ht0 h1 (by norm_num) (by norm_num)⟩
  · by_cases h2 : t ≤ 1 / 16
    · exact ⟨0, 0, 0, 0, 0, 0, 1, by push_cast; exact dh_interval (by norm_num) (le_of_not_ge h1) h2 (by norm_num) (by norm_num)⟩
    · by_cases h3 : t ≤ 1 / 12
      · exact ⟨0, 0, 0, 0, 0, 1, 1, by push_cast; exact dh_interval (by norm_num) (le_of_not_ge h2) h3 (by norm_num) (by norm_num)⟩
      · by_cases h4 : t ≤ 1 / 8
        · exact ⟨0, 0, 0, 0, 1, 1, 1, by push_cast; exact dh_interval (by norm_num) (le_of_not_ge h3) h4 (by norm_num) (by norm_num)⟩
        · by_cases h5 : t ≤ 1 / 6
          · exact ⟨0, 0, 0, 1, 1, 1, 2, by push_cast; exact dh_interval (by norm_num) (le_of_not_ge h4) h5 (by norm_num) (by norm_num)⟩
          · by_cases h6 : t ≤ 3 / 16
            · exact ⟨0, 0, 1, 1, 1, 1, 2, by push_cast; exact dh_interval (by norm_num) (le_of_not_ge h5) h6 (by norm_num) (by norm_num)⟩
            · by_cases h7 : t ≤ 5 / 24
              · exact ⟨0, 0, 1, 1, 1, 2, 2, by push_cast; exact dh_interval (by norm_num) (le_of_not_ge h6) h7 (by norm_num) (by norm_num)⟩
              · by_cases h8 : t ≤ 1 / 4
                · exact ⟨0, 0, 1, 1, 1, 2, 3, by push_cast; exact dh_interval (by norm_num) (le_of_not_ge h7) h8 (by norm_num) (by norm_num)⟩
                · by_cases h9 : t ≤ 7 / 24
                  · exact ⟨0, 1, 1, 1, 2, 2, 3, by push_cast; exact dh_interval (by norm_num) (le_of_not_ge h8) h9 (by norm_num) (by norm_num)⟩
                  · by_cases h10 : t ≤ 5 / 16
                    · exact ⟨0, 1, 1, 1, 2, 2, 4, by push_cast; exact dh_interval (by norm_num) (le_of_not_ge h9) h10 (by norm_num) (by norm_num)⟩
                    · by_cases h11 : t ≤ 3 / 8
                      · exact ⟨0, 1, 1, 1, 2, 3, 4, by push_cast; exact dh_interval (by norm_num) (le_of_not_ge h10) h11 (by norm_num) (by norm_num)⟩
                      · by_cases h12 : t ≤ 5 / 12
                        · exact ⟨0, 1, 1, 2, 2, 3, 5, by push_cast; exact dh_interval (by norm_num) (le_of_not_ge h11) h12 (by norm_num) (by norm_num)⟩
                        · by_cases h13 : t ≤ 7 / 16
                          · exact ⟨0, 1, 1, 2, 3, 3, 5, by push_cast; exact dh_interval (by norm_num) (le_of_not_ge h12) h13 (by norm_num) (by norm_num)⟩
                          · by_cases h14 : t ≤ 11 / 24
                            · exact ⟨0, 1, 1, 2, 3, 4, 5, by push_cast; exact dh_interval (by norm_num) (le_of_not_ge h13) h14 (by norm_num) (by norm_num)⟩
                            · exact ⟨0, 1, 1, 2, 3, 4, 6, by push_cast; exact dh_interval (by norm_num) (le_of_not_ge h14) ht1 (by norm_num) (by norm_num)⟩

private theorem dh_1d (x : ℝ) :
    ∃ m1 m2 m3 m4 m6 m8 m12 : ℤ,
      4 * (x - m1) ^ 2 + 4 * (2 * x - m2) ^ 2 + 4 * (3 * x - m3) ^ 2 +
      3 * (4 * x - m4) ^ 2 + 2 * (6 * x - m6) ^ 2 + (8 * x - m8) ^ 2 +
      (12 * x - m12) ^ 2 ≤ 2 := by
  let f : ℤ := Int.floor x
  let t0 : ℝ := x - (f : ℝ)
  have ht0_lo : 0 ≤ t0 := sub_nonneg.mpr (Int.floor_le x)
  have ht0_hi : t0 < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)
  by_cases hhalf : t0 ≤ 1 / 2
  · obtain ⟨m1, m2, m3, m4, m6, m8, m12, hb⟩ := dh_1d_half ht0_lo hhalf
    refine ⟨f + m1, 2 * f + m2, 3 * f + m3, 4 * f + m4, 6 * f + m6, 8 * f + m8, 12 * f + m12, ?_⟩
    push_cast
    have heq : 4 * (x - ((f : ℝ) + m1)) ^ 2 + 4 * (2 * x - (2 * f + m2)) ^ 2 +
        4 * (3 * x - (3 * f + m3)) ^ 2 + 3 * (4 * x - (4 * f + m4)) ^ 2 +
        2 * (6 * x - (6 * f + m6)) ^ 2 + (8 * x - (8 * f + m8)) ^ 2 +
        (12 * x - (12 * f + m12)) ^ 2 =
        4 * (t0 - m1) ^ 2 + 4 * (2 * t0 - m2) ^ 2 + 4 * (3 * t0 - m3) ^ 2 +
        3 * (4 * t0 - m4) ^ 2 + 2 * (6 * t0 - m6) ^ 2 + (8 * t0 - m8) ^ 2 +
        (12 * t0 - m12) ^ 2 := by dsimp only [t0]; ring
    linarith
  · obtain ⟨m1, m2, m3, m4, m6, m8, m12, hb⟩ := dh_1d_half (by linarith : 0 ≤ 1 - t0) (by linarith)
    refine ⟨f + 1 - m1, 2 * (f + 1) - m2, 3 * (f + 1) - m3, 4 * (f + 1) - m4,
      6 * (f + 1) - m6, 8 * (f + 1) - m8, 12 * (f + 1) - m12, ?_⟩
    push_cast
    have heq : 4 * (x - ((f : ℝ) + 1 - m1)) ^ 2 + 4 * (2 * x - (2 * (f + 1) - m2)) ^ 2 +
        4 * (3 * x - (3 * (f + 1) - m3)) ^ 2 + 3 * (4 * x - (4 * (f + 1) - m4)) ^ 2 +
        2 * (6 * x - (6 * (f + 1) - m6)) ^ 2 + (8 * x - (8 * (f + 1) - m8)) ^ 2 +
        (12 * x - (12 * (f + 1) - m12)) ^ 2 =
        4 * (1 - t0 - m1) ^ 2 + 4 * (2 * (1 - t0) - m2) ^ 2 + 4 * (3 * (1 - t0) - m3) ^ 2 +
        3 * (4 * (1 - t0) - m4) ^ 2 + 2 * (6 * (1 - t0) - m6) ^ 2 + (8 * (1 - t0) - m8) ^ 2 +
        (12 * (1 - t0) - m12) ^ 2 := by dsimp only [t0]; ring
    linarith

private theorem dh_5d_exists {a : ℝ} (ha_pos : 0 < a) (ha_lt : a < 23 / 20) (y : R5) :
    ∃ k : ℤ, (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 12) ∧
      ∃ q : Z5, QForm a ((k : ℝ) * y.1 - q.1, (k : ℝ) * y.2.1 - q.2.1,
        (k : ℝ) * y.2.2.1 - q.2.2.1, (k : ℝ) * y.2.2.2.1 - q.2.2.2.1,
        (k : ℝ) * y.2.2.2.2 - q.2.2.2.2) < 1 := by
  obtain ⟨m1_0, m2_0, m3_0, m4_0, m6_0, m8_0, m12_0, h0⟩ := dh_1d y.1
  obtain ⟨m1_1, m2_1, m3_1, m4_1, m6_1, m8_1, m12_1, h1⟩ := dh_1d y.2.1
  obtain ⟨m1_2, m2_2, m3_2, m4_2, m6_2, m8_2, m12_2, h2⟩ := dh_1d y.2.2.1
  obtain ⟨m1_3, m2_3, m3_3, m4_3, m6_3, m8_3, m12_3, h3⟩ := dh_1d y.2.2.2.1
  obtain ⟨m1_4, m2_4, m3_4, m4_4, m6_4, m8_4, m12_4, h4⟩ := dh_1d y.2.2.2.2
  let q1 : Z5 := (m1_0, m1_1, m1_2, m1_3, m1_4)
  let q2 : Z5 := (m2_0, m2_1, m2_2, m2_3, m2_4)
  let q3 : Z5 := (m3_0, m3_1, m3_2, m3_3, m3_4)
  let q4 : Z5 := (m4_0, m4_1, m4_2, m4_3, m4_4)
  let q6 : Z5 := (m6_0, m6_1, m6_2, m6_3, m6_4)
  let q8 : Z5 := (m8_0, m8_1, m8_2, m8_3, m8_4)
  let q12 : Z5 := (m12_0, m12_1, m12_2, m12_3, m12_4)
  let Qk : ℤ → Z5 → ℝ := fun k q =>
    QForm a ((k : ℝ) * y.1 - q.1, (k : ℝ) * y.2.1 - q.2.1,
      (k : ℝ) * y.2.2.1 - q.2.2.1, (k : ℝ) * y.2.2.2.1 - q.2.2.2.1,
      (k : ℝ) * y.2.2.2.2 - q.2.2.2.2)
  have hsum_le : 4 * Qk 1 q1 + 4 * Qk 2 q2 + 4 * Qk 3 q3 + 3 * Qk 4 q4 +
      2 * Qk 6 q6 + Qk 8 q8 + Qk 12 q12 ≤
      2 * (1 + a ^ 2 + a ^ 4 + 2 * a + 2 * a ^ 3) := by
    have hrearr : 4 * Qk 1 q1 + 4 * Qk 2 q2 + 4 * Qk 3 q3 + 3 * Qk 4 q4 +
        2 * Qk 6 q6 + Qk 8 q8 + Qk 12 q12 =
        1 * (4 * (y.1 - m1_0) ^ 2 + 4 * (2 * y.1 - m2_0) ^ 2 + 4 * (3 * y.1 - m3_0) ^ 2 +
          3 * (4 * y.1 - m4_0) ^ 2 + 2 * (6 * y.1 - m6_0) ^ 2 + (8 * y.1 - m8_0) ^ 2 + (12 * y.1 - m12_0) ^ 2) +
        a ^ 2 * (4 * (y.2.1 - m1_1) ^ 2 + 4 * (2 * y.2.1 - m2_1) ^ 2 + 4 * (3 * y.2.1 - m3_1) ^ 2 +
          3 * (4 * y.2.1 - m4_1) ^ 2 + 2 * (6 * y.2.1 - m6_1) ^ 2 + (8 * y.2.1 - m8_1) ^ 2 + (12 * y.2.1 - m12_1) ^ 2) +
        a ^ 4 * (4 * (y.2.2.1 - m1_2) ^ 2 + 4 * (2 * y.2.2.1 - m2_2) ^ 2 + 4 * (3 * y.2.2.1 - m3_2) ^ 2 +
          3 * (4 * y.2.2.1 - m4_2) ^ 2 + 2 * (6 * y.2.2.1 - m6_2) ^ 2 + (8 * y.2.2.1 - m8_2) ^ 2 + (12 * y.2.2.1 - m12_2) ^ 2) +
        (2 * a) * (4 * (y.2.2.2.1 - m1_3) ^ 2 + 4 * (2 * y.2.2.2.1 - m2_3) ^ 2 + 4 * (3 * y.2.2.2.1 - m3_3) ^ 2 +
          3 * (4 * y.2.2.2.1 - m4_3) ^ 2 + 2 * (6 * y.2.2.2.1 - m6_3) ^ 2 + (8 * y.2.2.2.1 - m8_3) ^ 2 + (12 * y.2.2.2.1 - m12_3) ^ 2) +
        (2 * a ^ 3) * (4 * (y.2.2.2.2 - m1_4) ^ 2 + 4 * (2 * y.2.2.2.2 - m2_4) ^ 2 + 4 * (3 * y.2.2.2.2 - m3_4) ^ 2 +
          3 * (4 * y.2.2.2.2 - m4_4) ^ 2 + 2 * (6 * y.2.2.2.2 - m6_4) ^ 2 + (8 * y.2.2.2.2 - m8_4) ^ 2 + (12 * y.2.2.2.2 - m12_4) ^ 2) := by
      dsimp only [Qk, QForm, q1, q2, q3, q4, q6, q8, q12]; push_cast; ring
    rw [hrearr]
    have h1' := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
    have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ a ^ 4)
    have h3' := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * a)
    have h4' := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * a ^ 3)
    linarith only [h0, h1', h2', h3', h4']
  have hwt : 2 * (1 + a ^ 2 + a ^ 4 + 2 * a + 2 * a ^ 3) < 19 := by
    have ha2_lt : a ^ 2 < (23 / 20 : ℝ) ^ 2 := by nlinarith only [ha_pos, ha_lt]
    have ha3_lt : a ^ 3 < (23 / 20 : ℝ) ^ 3 := by nlinarith only [ha_pos, ha_lt, ha2_lt]
    have ha4_lt : a ^ 4 < (23 / 20 : ℝ) ^ 4 := by nlinarith only [ha_pos, ha_lt, ha2_lt, ha3_lt]
    linarith only [ha_lt, ha2_lt, ha3_lt, ha4_lt]
  by_contra hno
  push Not at hno
  have c1 : 1 ≤ Qk 1 q1 := hno 1 (Or.inl rfl) q1
  have c2 : 1 ≤ Qk 2 q2 := hno 2 (Or.inr (Or.inl rfl)) q2
  have c3 : 1 ≤ Qk 3 q3 := hno 3 (Or.inr (Or.inr (Or.inl rfl))) q3
  have c4 : 1 ≤ Qk 4 q4 := hno 4 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) q4
  have c6 : 1 ≤ Qk 6 q6 := hno 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) q6
  have c8 : 1 ≤ Qk 8 q8 := hno 8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) q8
  have c12 : 1 ≤ Qk 12 q12 := hno 12 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) q12
  linarith

private theorem z5_dedekind_hasse (x b : Z5) (hb : b ≠ z5Zero) :
    ∃ k : ℤ, (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 12) ∧
      ∃ q : Z5, (z5Norm (z5Sub (z5Mul (z5Int k) x) (z5Mul q b))).natAbs < (z5Norm b).natAbs := by
  obtain ⟨a, s, ha_pos, ha_lt, ha5, hs_pos, hs_lt, hs2⟩ := exists_alpha_and_sqrt5
  have hnb_ne : z5Norm b ≠ 0 := fun h0 => hb ((z5Norm_eq_zero_iff b).mp h0)
  have hnbR : (z5Norm b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hnb_ne
  let invd : ℝ := (z5Norm b : ℝ)⁻¹
  have hinvd : invd * (z5Norm b : ℝ) = 1 := inv_mul_cancel₀ hnbR
  let c : Z5 := z5Mul x (z5Adj b)
  let y : R5 := ((c.1 : ℝ) * invd, (c.2.1 : ℝ) * invd,
    (c.2.2.1 : ℝ) * invd, (c.2.2.2.1 : ℝ) * invd, (c.2.2.2.2 : ℝ) * invd)
  obtain ⟨k, hk_mem, q, hQ⟩ := dh_5d_exists ha_pos ha_lt y
  refine ⟨k, hk_mem, q, ?_⟩
  let rR : R5 := ((k : ℝ) * y.1 - q.1, (k : ℝ) * y.2.1 - q.2.1,
    (k : ℝ) * y.2.2.1 - q.2.2.1, (k : ℝ) * y.2.2.2.1 - q.2.2.2.1,
    (k : ℝ) * y.2.2.2.2 - q.2.2.2.2)
  have hr_lt : |norm5R rR| < 1 := norm5R_lt_one_of_Q_lt_one ha_pos ha5 hs2 hs_lt hs_pos hQ
  have hmulR : r5Mul rR (z5ToR b) = z5ToR (z5Sub (z5Mul (z5Int k) x) (z5Mul q b)) := by
    have hcb : z5Mul c b = z5Mul (z5Int (z5Norm b)) x := by
      dsimp only [c]
      rw [z5Mul_assoc, z5Mul_comm (z5Adj b) b, z5Mul_adj, z5Mul_comm]
    have hcbR : r5Mul (z5ToR c) (z5ToR b) = r5Mul (z5ToR (z5Int (z5Norm b))) (z5ToR x) := by
      rw [← z5ToR_mul, ← z5ToR_mul, hcb]
    have h0 := congrArg Prod.fst hcbR
    have h1 := congrArg (fun p : R5 => p.2.1) hcbR
    have h2 := congrArg (fun p : R5 => p.2.2.1) hcbR
    have h3 := congrArg (fun p : R5 => p.2.2.2.1) hcbR
    have h4 := congrArg (fun p : R5 => p.2.2.2.2) hcbR
    dsimp only [r5Mul, z5ToR, z5Int] at h0 h1 h2 h3 h4
    push_cast at h0 h1 h2 h3 h4
    dsimp only [r5Mul, rR, y, z5ToR, z5Sub, z5Mul, z5Int]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · push_cast; linear_combination (k : ℝ) * invd * h0 + (k : ℝ) * (x.1 : ℝ) * hinvd
    · push_cast; linear_combination (k : ℝ) * invd * h1 + (k : ℝ) * (x.2.1 : ℝ) * hinvd
    · push_cast; linear_combination (k : ℝ) * invd * h2 + (k : ℝ) * (x.2.2.1 : ℝ) * hinvd
    · push_cast; linear_combination (k : ℝ) * invd * h3 + (k : ℝ) * (x.2.2.2.1 : ℝ) * hinvd
    · push_cast; linear_combination (k : ℝ) * invd * h4 + (k : ℝ) * (x.2.2.2.2 : ℝ) * hinvd
  have hnorm_prod : (z5Norm (z5Sub (z5Mul (z5Int k) x) (z5Mul q b)) : ℝ) =
      norm5R rR * (z5Norm b : ℝ) := by
    rw [← norm5R_z5ToR, ← hmulR, norm5R_mul, norm5R_z5ToR]
  have habs_lt : |(z5Norm (z5Sub (z5Mul (z5Int k) x) (z5Mul q b)) : ℝ)| < |(z5Norm b : ℝ)| := by
    rw [hnorm_prod, abs_mul]
    have hpos : 0 < |(z5Norm b : ℝ)| := abs_pos.mpr hnbR
    nlinarith
  have hcast_abs : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := fun z => by
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg (by exact_mod_cast hz : (0 : ℝ) ≤ (z : ℝ))]
      have h1 : ((z.natAbs : ℕ) : ℤ) = z := by omega
      calc ((z.natAbs : ℕ) : ℝ) = (((z.natAbs : ℕ) : ℤ) : ℝ) := (Int.cast_natCast z.natAbs).symm
        _ = (z : ℝ) := congrArg Int.cast h1
    · rw [abs_of_nonpos (by exact_mod_cast hz : (z : ℝ) ≤ 0)]
      have h1 : ((z.natAbs : ℕ) : ℤ) = -z := by omega
      calc ((z.natAbs : ℕ) : ℝ) = (((z.natAbs : ℕ) : ℤ) : ℝ) := (Int.cast_natCast z.natAbs).symm
        _ = ((-z : ℤ) : ℝ) := congrArg Int.cast h1
        _ = -(z : ℝ) := Int.cast_neg z
  have hnat_R : ((z5Norm (z5Sub (z5Mul (z5Int k) x) (z5Mul q b))).natAbs : ℝ) <
      ((z5Norm b).natAbs : ℝ) := by
    rw [hcast_abs, hcast_abs]; exact habs_lt
  exact_mod_cast hnat_R

-- Prime Bézout lemmas for π₂, π₃, π₃' and π₅

private def z5BezoutPrime (π : Z5) : Prop :=
  1 < (z5Norm π).natAbs ∧
  ∀ c : Z5, z5Dvd π c ∨ ∃ u v : Z5, z5Add (z5Mul u c) (z5Mul v π) = z5One

private def pi2 : Z5 := (0, 1, 0, 0, 0)
private def pi3 : Z5 := (1, 1, 0, 0, 0)
private def pi3p : Z5 := (1, -1, 1, -1, 1)
private def pi5 : Z5 := (1, 0, 1, 0, 0)

private theorem pi2_bezout : z5BezoutPrime pi2 := by
  refine ⟨by dsimp only [z5Norm, pi2]; decide, fun c => ?_⟩
  by_cases h2 : 2 ∣ c.1
  · left
    obtain ⟨q, hq⟩ := h2
    refine ⟨(c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2, q), ?_⟩
    apply z5_ext <;> dsimp only [z5Mul, pi2] <;> omega
  · right
    have hodd : c.1 = 2 * ((c.1 - 1) / 2) + 1 := by omega
    refine ⟨z5One, (-c.2.1, -c.2.2.1, -c.2.2.2.1, -c.2.2.2.2, -((c.1 - 1) / 2)), ?_⟩
    apply z5_ext <;> dsimp only [z5Add, z5Mul, z5One, pi2] <;> omega

private theorem pi3_mul_pi3p : z5Mul pi3 pi3p = z5Int 3 := by
  apply z5_ext <;> dsimp only [z5Mul, pi3, pi3p, z5Int] <;> ring

private theorem pi3_bezout : z5BezoutPrime pi3 := by
  refine ⟨by dsimp only [z5Norm, pi3]; decide, fun c => ?_⟩
  let r3 : ℤ := c.1 - c.2.1 + c.2.2.1 - c.2.2.2.1 + c.2.2.2.2
  let q3 : Z5 := (c.2.1 - c.2.2.1 + c.2.2.2.1 - c.2.2.2.2,
    c.2.2.1 - c.2.2.2.1 + c.2.2.2.2, c.2.2.2.1 - c.2.2.2.2, c.2.2.2.2, 0)
  have hrem : c = z5Add (z5Int r3) (z5Mul pi3 q3) := by
    apply z5_ext <;> dsimp only [z5Add, z5Int, z5Mul, pi3, r3, q3] <;> ring
  by_cases h3 : (3 : ℤ) ∣ r3
  · left
    obtain ⟨k, hk⟩ := h3
    refine ⟨z5Add (z5Mul (z5Int k) pi3p) q3, ?_⟩
    rw [z5Mul_add, ← z5Mul_assoc, z5Mul_comm pi3 (z5Int k), z5Mul_assoc, pi3_mul_pi3p,
      ← z5Int_mul, show k * 3 = r3 by omega, ← hrem]
  · right
    have hcop : IsCoprime r3 3 := by
      have h3p : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
      exact (h3p.coprime_iff_not_dvd.mpr h3).symm
    obtain ⟨a, b, hab⟩ := hcop
    refine ⟨z5Int a, z5Sub (z5Mul (z5Int b) pi3p) (z5Mul (z5Int a) q3), ?_⟩
    have h1 : z5Add (z5Mul (z5Int a) c)
        (z5Mul (z5Sub (z5Mul (z5Int b) pi3p) (z5Mul (z5Int a) q3)) pi3) =
        z5Int (a * r3 + b * 3) := by
      rw [hrem, z5Mul_add, z5Sub_mul, z5Mul_assoc, z5Mul_comm pi3p pi3, pi3_mul_pi3p,
        z5Mul_assoc, z5Mul_comm q3 pi3, ← z5Int_mul, ← z5Int_mul, z5Int_add]
      apply z5_ext <;> dsimp only [z5Add, z5Sub, z5Int] <;> ring
    rw [h1, hab]; rfl

private abbrev F81 := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3

private def f3Mul (v w : F81) : F81 :=
  let a0 := v.1; let a1 := v.2.1; let a2 := v.2.2.1; let a3 := v.2.2.2
  let b0 := w.1; let b1 := w.2.1; let b2 := w.2.2.1; let b3 := w.2.2.2
  let p0 := a0 * b0 + 2 * (a2 * b3 + a3 * b2)
  let p1 := a0 * b1 + a1 * b0 + 2 * (a3 * b3)
  let p2 := a0 * b2 + a1 * b1 + a2 * b0
  let p3 := a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0
  let p4 := a1 * b3 + a2 * b2 + a3 * b1
  (p0 - p4, p1 + p4, p2 - p4, p3 + p4)

private def f3Frob (v : F81) : F81 :=
  (v.1 + v.2.2.2, -v.2.2.1 - v.2.2.2, v.2.2.2, v.2.1 - v.2.2.2)

private def f3Inv (v : F81) : F81 :=
  let v3 := f3Frob v
  let v9 := f3Frob v3
  let v27 := f3Frob v9
  let c := f3Mul (f3Mul v3 v9) v27
  let n := (f3Mul v c).1
  (n * c.1, n * c.2.1, n * c.2.2.1, n * c.2.2.2)

private theorem f3_mul_inv_aux (a0 a1 a2 : ZMod 3) :
    ∀ a3 : ZMod 3, (a0, a1, a2, a3) ≠ (0, 0, 0, 0) →
      f3Mul (a0, a1, a2, a3) (f3Inv (a0, a1, a2, a3)) = (1, 0, 0, 0) := by
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> decide

private theorem f3_mul_inv (v : F81) (hv : v ≠ (0, 0, 0, 0)) :
    f3Mul v (f3Inv v) = (1, 0, 0, 0) := by
  rcases v with ⟨a0, a1, a2, a3⟩
  exact f3_mul_inv_aux a0 a1 a2 a3 hv

private theorem pi3p_bezout : z5BezoutPrime pi3p := by
  refine ⟨by dsimp only [z5Norm, pi3p]; decide, fun c => ?_⟩
  let r0 : ℤ := c.1 - c.2.2.2.2
  let r1 : ℤ := c.2.1 + c.2.2.2.2
  let r2 : ℤ := c.2.2.1 - c.2.2.2.2
  let r3 : ℤ := c.2.2.2.1 + c.2.2.2.2
  let cr : Z5 := (r0, r1, r2, r3, 0)
  have hcr : c = z5Add cr (z5Mul (z5Int c.2.2.2.2) pi3p) := by
    apply z5_ext <;> dsimp only [z5Add, z5Mul, z5Int, pi3p, cr, r0, r1, r2, r3] <;> ring
  let v : F81 := ((r0 : ZMod 3), (r1 : ZMod 3), (r2 : ZMod 3), (r3 : ZMod 3))
  by_cases hv : v = (0, 0, 0, 0)
  · left
    have h0 : (3 : ℤ) ∣ r0 := (ZMod.intCast_zmod_eq_zero_iff_dvd r0 3).mp (congrArg Prod.fst hv)
    have h1 : (3 : ℤ) ∣ r1 := (ZMod.intCast_zmod_eq_zero_iff_dvd r1 3).mp (congrArg (fun p : F81 => p.2.1) hv)
    have h2 : (3 : ℤ) ∣ r2 := (ZMod.intCast_zmod_eq_zero_iff_dvd r2 3).mp (congrArg (fun p : F81 => p.2.2.1) hv)
    have h3 : (3 : ℤ) ∣ r3 := (ZMod.intCast_zmod_eq_zero_iff_dvd r3 3).mp (congrArg (fun p : F81 => p.2.2.2) hv)
    obtain ⟨k0, hk0⟩ := h0; obtain ⟨k1, hk1⟩ := h1; obtain ⟨k2, hk2⟩ := h2; obtain ⟨k3, hk3⟩ := h3
    have hcr3 : cr = z5Mul (z5Int 3) (k0, k1, k2, k3, 0) := by
      apply z5_ext <;> dsimp only [z5Mul, z5Int, cr] <;> omega
    rw [hcr, hcr3, ← pi3_mul_pi3p]
    exact z5Dvd_add (z5Dvd_mul_right (z5Dvd_mul_left (z5Dvd_refl pi3p) pi3) _)
      (z5Dvd_mul_left (z5Dvd_refl pi3p) _)
  · right
    let w := f3Inv v
    have hw := f3_mul_inv v hv
    let u0 : ℤ := (w.1.val : ℤ); let u1 : ℤ := (w.2.1.val : ℤ)
    let u2 : ℤ := (w.2.2.1.val : ℤ); let u3 : ℤ := (w.2.2.2.val : ℤ)
    have hu0 : (u0 : ZMod 3) = w.1 := by dsimp only [u0]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hu1 : (u1 : ZMod 3) = w.2.1 := by dsimp only [u1]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hu2 : (u2 : ZMod 3) = w.2.2.1 := by dsimp only [u2]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hu3 : (u3 : ZMod 3) = w.2.2.2 := by dsimp only [u3]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    let u : Z5 := (u0, u1, u2, u3, 0)
    let prod := z5Mul cr u
    let red : Z5 := (prod.1 - prod.2.2.2.2 - 1, prod.2.1 + prod.2.2.2.2,
      prod.2.2.1 - prod.2.2.2.2, prod.2.2.2.1 + prod.2.2.2.2, 0)
    have hred_eq : z5Sub prod z5One = z5Add red (z5Mul (z5Int prod.2.2.2.2) pi3p) := by
      apply z5_ext <;> dsimp only [z5Sub, z5Add, z5Mul, z5Int, z5One, pi3p, red] <;> ring
    have hmod : (((prod.1 - prod.2.2.2.2 : ℤ) : ZMod 3), ((prod.2.1 + prod.2.2.2.2 : ℤ) : ZMod 3),
        ((prod.2.2.1 - prod.2.2.2.2 : ℤ) : ZMod 3), ((prod.2.2.2.1 + prod.2.2.2.2 : ℤ) : ZMod 3)) =
        f3Mul v w := by
      dsimp only [prod, z5Mul, cr, u, f3Mul, v]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        · push_cast; rw [hu0, hu1, hu2, hu3]; ring
    rw [hw] at hmod
    have hd0 : (3 : ℤ) ∣ red.1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by
      have hfst := congrArg Prod.fst hmod
      dsimp only at hfst
      dsimp only [red]
      rw [Int.cast_sub, Int.cast_one, hfst, sub_self])
    have hd1 : (3 : ℤ) ∣ red.2.1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      (congrArg (fun p : F81 => p.2.1) hmod)
    have hd2 : (3 : ℤ) ∣ red.2.2.1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      (congrArg (fun p : F81 => p.2.2.1) hmod)
    have hd3 : (3 : ℤ) ∣ red.2.2.2.1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      (congrArg (fun p : F81 => p.2.2.2) hmod)
    obtain ⟨k0, hk0⟩ := hd0; obtain ⟨k1, hk1⟩ := hd1; obtain ⟨k2, hk2⟩ := hd2; obtain ⟨k3, hk3⟩ := hd3
    have hred3 : red = z5Mul (z5Int 3) (k0, k1, k2, k3, 0) := by
      dsimp only [red] at hk0 hk1 hk2 hk3
      apply z5_ext <;> dsimp only [z5Mul, z5Int, red] <;> omega
    have hpi3p_dvd : z5Dvd pi3p (z5Sub (z5Mul u c) z5One) := by
      have huc : z5Sub (z5Mul u c) z5One =
          z5Add (z5Sub prod z5One) (z5Mul (z5Mul u (z5Int c.2.2.2.2)) pi3p) := by
        conv_lhs => rw [hcr]
        rw [z5Mul_add, z5Mul_comm u cr, z5Mul_assoc]
        apply z5_ext <;> dsimp only [z5Sub, z5Add, prod] <;> ring
      rw [huc, hred_eq, hred3, ← pi3_mul_pi3p]
      exact z5Dvd_add
        (z5Dvd_add (z5Dvd_mul_right (z5Dvd_mul_left (z5Dvd_refl pi3p) pi3) _)
          (z5Dvd_mul_left (z5Dvd_refl pi3p) _))
        (z5Dvd_mul_left (z5Dvd_refl pi3p) _)
    obtain ⟨q, hq⟩ := hpi3p_dvd
    refine ⟨u, z5Neg q, ?_⟩
    rw [z5Neg_mul, z5Mul_comm q pi3p, ← hq]
    apply z5_ext <;> dsimp only [z5Add, z5Neg, z5Sub] <;> ring

private def u5 : Z5 := (1, 4, 1, 2, 2)
private def u5inv : Z5 := (-3, -6, -1, 4, 3)

private theorem pi5_norm : z5Norm pi5 = 5 := by dsimp only [z5Norm, pi5]; ring

private theorem pi5_pow5 : z5Mul (z5Mul (z5Mul (z5Mul pi5 pi5) pi5) pi5) pi5 = z5Mul (z5Int 5) u5 := by
  apply z5_ext <;> dsimp only [z5Mul, z5Int, pi5, u5] <;> ring

private theorem u5_mul_u5inv : z5Mul u5 u5inv = z5One := by
  apply z5_ext <;> dsimp only [z5Mul, z5One, u5, u5inv] <;> ring

private theorem pi5_dvd_of_five_dvd_norm {c : Z5} (h5 : (5 : ℤ) ∣ z5Norm c) : z5Dvd pi5 c := by
  let r5 : ℤ := c.1 + 2 * c.2.1 - c.2.2.1 - 2 * c.2.2.2.1 + c.2.2.2.2
  let q5 : Z5 := (c.2.2.1 - c.2.2.2.2, c.2.1, c.2.2.2.2, c.2.2.2.1 - c.2.1, 0)
  have hrem : c = z5Add (z5Int r5) (z5Mul pi5 q5) := by
    apply z5_ext <;> dsimp only [z5Add, z5Int, z5Mul, pi5, r5, q5] <;> ring
  have hmod5 : ((z5Norm c : ℤ) : ZMod 5) = ((r5 : ℤ) : ZMod 5) := by
    have hpow5 : ∀ x : ZMod 5, x ^ 5 = x := by decide
    have h10 : (10 : ZMod 5) = 0 := by decide
    have h20 : (20 : ZMod 5) = 0 := by decide
    have h40 : (40 : ZMod 5) = 0 := by decide
    have h4 : (4 : ZMod 5) = -1 := by decide
    have h8 : (8 : ZMod 5) = -2 := by decide
    have h16 : (16 : ZMod 5) = 1 := by decide
    dsimp only [z5Norm, r5]
    push_cast
    simp only [hpow5, h10, h20, h40, h4, h8, h16]
    ring
  have hr5_dvd : (5 : ℤ) ∣ r5 := (ZMod.intCast_zmod_eq_zero_iff_dvd r5 5).mp (by
    rw [← hmod5]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd (z5Norm c) 5).mpr h5)
  obtain ⟨k, hk⟩ := hr5_dvd
  have h5_eq : z5Int 5 = z5Mul pi5 (z5Mul pi5 (z5Mul pi5 (z5Mul pi5 (z5Mul pi5 u5inv)))) := by
    have h1 : z5Mul (z5Int 5) z5One = z5Mul (z5Mul (z5Int 5) u5) u5inv := by
      rw [z5Mul_assoc, u5_mul_u5inv]
    rw [z5Mul_one, ← pi5_pow5] at h1
    rw [h1, z5Mul_assoc, z5Mul_assoc, z5Mul_assoc, z5Mul_assoc]
  rw [hrem, hk, z5Int_mul, h5_eq]
  exact z5Dvd_add (z5Dvd_mul_right (z5Dvd_mul_right (z5Dvd_refl pi5) _) _) (z5Dvd_mul_right (z5Dvd_refl pi5) _)

-- Pure-tuple Bézout GCD theorem (every 2-generated ideal is principal)

private def InSpan (a b x : Z5) : Prop :=
  ∃ u v : Z5, z5Add (z5Mul u a) (z5Mul v b) = x

private theorem inSpan_add {a b x y : Z5} (hx : InSpan a b x) (hy : InSpan a b y) :
    InSpan a b (z5Add x y) := by
  obtain ⟨u1, v1, rfl⟩ := hx; obtain ⟨u2, v2, rfl⟩ := hy
  refine ⟨z5Add u1 u2, z5Add v1 v2, ?_⟩
  rw [z5Add_mul, z5Add_mul]
  apply z5_ext <;> dsimp only [z5Add] <;> ring

private theorem inSpan_sub {a b x y : Z5} (hx : InSpan a b x) (hy : InSpan a b y) :
    InSpan a b (z5Sub x y) := by
  obtain ⟨u1, v1, rfl⟩ := hx; obtain ⟨u2, v2, rfl⟩ := hy
  refine ⟨z5Sub u1 u2, z5Sub v1 v2, ?_⟩
  rw [z5Sub_mul, z5Sub_mul]
  apply z5_ext <;> dsimp only [z5Add, z5Sub] <;> ring

private theorem inSpan_mul_left {a b x : Z5} (c : Z5) (hx : InSpan a b x) :
    InSpan a b (z5Mul c x) := by
  obtain ⟨u, v, rfl⟩ := hx
  exact ⟨z5Mul c u, z5Mul c v, by rw [z5Mul_add, z5Mul_assoc, z5Mul_assoc]⟩

private theorem dvd_of_dvd_bezout_mul {a b g x π : Z5}
    (hg_span : InSpan a b g) (hg_ne : g ≠ z5Zero)
    (hg_min : ∀ y : Z5, InSpan a b y → y ≠ z5Zero → (z5Norm g).natAbs ≤ (z5Norm y).natAbs)
    (hx_span : InSpan a b x) (hπ : z5BezoutPrime π) (hdvd : z5Dvd g (z5Mul π x)) :
    z5Dvd g x := by
  obtain ⟨hπ_gt, hπ_bez⟩ := hπ
  have hπ_ne : π ≠ z5Zero := fun h0 => by
    rw [h0, (z5Norm_eq_zero_iff z5Zero).mpr rfl] at hπ_gt; omega
  obtain ⟨c, hc⟩ := hdvd
  rcases hπ_bez c with ⟨c', hc'⟩ | ⟨u, v, huv⟩
  · refine ⟨c', ?_⟩
    apply z5Mul_left_cancel hπ_ne
    rw [hc, hc', ← z5Mul_assoc, z5Mul_comm g π, z5Mul_assoc]
  · exfalso
    let g' : Z5 := z5Add (z5Mul u x) (z5Mul v g)
    have hg'_span : InSpan a b g' := inSpan_add (inSpan_mul_left u hx_span) (inSpan_mul_left v hg_span)
    have hg_eq : g = z5Mul π g' := by
      have h1 : z5Mul g (z5Add (z5Mul u c) (z5Mul v π)) = g := by rw [huv, z5Mul_one]
      rw [z5Mul_add] at h1
      have h2 : z5Mul g (z5Mul u c) = z5Mul π (z5Mul u x) := by
        rw [z5Mul_comm u c, ← z5Mul_assoc, ← hc]; rw [z5Mul_assoc, z5Mul_comm x u]
      have h3 : z5Mul g (z5Mul v π) = z5Mul π (z5Mul v g) := by
        rw [z5Mul_comm v π, ← z5Mul_assoc, z5Mul_comm g π, z5Mul_assoc, z5Mul_comm g v]
      rw [h2, h3, ← z5Mul_add] at h1
      exact h1.symm
    have hg'_ne : g' ≠ z5Zero := fun h0 => hg_ne (by rw [hg_eq, h0, z5Mul_zero])
    have hng'_pos : 0 < (z5Norm g').natAbs :=
      Int.natAbs_pos.mpr (fun h0 => hg'_ne ((z5Norm_eq_zero_iff g').mp h0))
    have hnorm_mul : (z5Norm g).natAbs = (z5Norm π).natAbs * (z5Norm g').natAbs := by
      rw [hg_eq, z5Norm_mul, Int.natAbs_mul]
    have hmin := hg_min g' hg'_span hg'_ne
    nlinarith

private theorem z5_bezout_gcd (a b : Z5) (h : a ≠ z5Zero ∨ b ≠ z5Zero) :
    ∃ g : Z5, z5Dvd g a ∧ z5Dvd g b ∧ InSpan a b g := by
  classical
  have ha_span : InSpan a b a := ⟨z5One, z5Zero, by rw [z5One_mul, z5Zero_mul, z5Add_zero]⟩
  have hb_span : InSpan a b b := ⟨z5Zero, z5One, by rw [z5Zero_mul, z5One_mul, z5Zero_add]⟩
  let P : ℕ → Prop := fun n => ∃ x : Z5, InSpan a b x ∧ x ≠ z5Zero ∧ (z5Norm x).natAbs = n
  have hex : ∃ n : ℕ, P n := by
    rcases h with ha | hb
    · exact ⟨(z5Norm a).natAbs, a, ha_span, ha, rfl⟩
    · exact ⟨(z5Norm b).natAbs, b, hb_span, hb, rfl⟩
  obtain ⟨g, hg_span, hg_ne, hg_norm⟩ := Nat.find_spec hex
  have hg_min : ∀ y : Z5, InSpan a b y → y ≠ z5Zero → (z5Norm g).natAbs ≤ (z5Norm y).natAbs :=
    fun y hy hne => by rw [hg_norm]; exact Nat.find_min' hex ⟨y, hy, hne, rfl⟩
  have hdvd_two : ∀ x : Z5, InSpan a b x → z5Dvd g (z5Mul (z5Int 2) x) → z5Dvd g x := fun x hx h2x => by
    have h2eq : z5Int 2 = z5Mul pi2 (z5Mul pi2 (z5Mul pi2 (z5Mul pi2 pi2))) := by
      apply z5_ext <;> dsimp only [z5Int, z5Mul, pi2] <;> ring
    rw [h2eq, z5Mul_assoc, z5Mul_assoc, z5Mul_assoc, z5Mul_assoc] at h2x
    have hx1 : InSpan a b (z5Mul pi2 x) := inSpan_mul_left pi2 hx
    have hx2 : InSpan a b (z5Mul pi2 (z5Mul pi2 x)) := inSpan_mul_left pi2 hx1
    have hx3 : InSpan a b (z5Mul pi2 (z5Mul pi2 (z5Mul pi2 x))) := inSpan_mul_left pi2 hx2
    have hx4 : InSpan a b (z5Mul pi2 (z5Mul pi2 (z5Mul pi2 (z5Mul pi2 x)))) := inSpan_mul_left pi2 hx3
    have h1 := dvd_of_dvd_bezout_mul hg_span hg_ne hg_min hx4 pi2_bezout h2x
    have h2 := dvd_of_dvd_bezout_mul hg_span hg_ne hg_min hx3 pi2_bezout h1
    have h3 := dvd_of_dvd_bezout_mul hg_span hg_ne hg_min hx2 pi2_bezout h2
    have h4 := dvd_of_dvd_bezout_mul hg_span hg_ne hg_min hx1 pi2_bezout h3
    exact dvd_of_dvd_bezout_mul hg_span hg_ne hg_min hx pi2_bezout h4
  have hdvd_three : ∀ x : Z5, InSpan a b x → z5Dvd g (z5Mul (z5Int 3) x) → z5Dvd g x := fun x hx h3x => by
    rw [← pi3_mul_pi3p, z5Mul_assoc] at h3x
    have h1 := dvd_of_dvd_bezout_mul hg_span hg_ne hg_min (inSpan_mul_left _ hx) pi3_bezout h3x
    exact dvd_of_dvd_bezout_mul hg_span hg_ne hg_min hx pi3p_bezout h1
  have hdvd_all : ∀ x : Z5, InSpan a b x → z5Dvd g x := fun x hx => by
    obtain ⟨k, hk_mem, q, hlt⟩ := z5_dedekind_hasse x g hg_ne
    have hrem_span : InSpan a b (z5Sub (z5Mul (z5Int k) x) (z5Mul q g)) :=
      inSpan_sub (inSpan_mul_left (z5Int k) hx) (inSpan_mul_left q hg_span)
    have hrem0 : z5Sub (z5Mul (z5Int k) x) (z5Mul q g) = z5Zero := by
      by_contra hne
      have hmin := hg_min _ hrem_span hne
      omega
    have hkx : z5Dvd g (z5Mul (z5Int k) x) := by
      refine ⟨q, ?_⟩
      have h1 := z5Sub_add_cancel (z5Mul (z5Int k) x) (z5Mul q g)
      rw [hrem0, z5Zero_add, z5Mul_comm] at h1
      exact h1.symm
    rcases hk_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rwa [show z5Int 1 = z5One from rfl, z5One_mul] at hkx
    · exact hdvd_two x hx hkx
    · exact hdvd_three x hx hkx
    · rw [show z5Int 4 = z5Mul (z5Int 2) (z5Int 2) by rw [← z5Int_mul]; rfl, z5Mul_assoc] at hkx
      exact hdvd_two x hx (hdvd_two _ (inSpan_mul_left _ hx) hkx)
    · rw [show z5Int 6 = z5Mul (z5Int 2) (z5Int 3) by rw [← z5Int_mul]; rfl, z5Mul_assoc] at hkx
      exact hdvd_three x hx (hdvd_two _ (inSpan_mul_left _ hx) hkx)
    · rw [show z5Int 8 = z5Mul (z5Int 2) (z5Mul (z5Int 2) (z5Int 2)) by
        rw [← z5Int_mul, ← z5Int_mul]; rfl, z5Mul_assoc, z5Mul_assoc] at hkx
      exact hdvd_two x hx (hdvd_two _ (inSpan_mul_left _ hx)
        (hdvd_two _ (inSpan_mul_left _ (inSpan_mul_left _ hx)) hkx))
    · rw [show z5Int 12 = z5Mul (z5Int 2) (z5Mul (z5Int 2) (z5Int 3)) by
        rw [← z5Int_mul, ← z5Int_mul]; rfl, z5Mul_assoc, z5Mul_assoc] at hkx
      exact hdvd_three x hx (hdvd_two _ (inSpan_mul_left _ hx)
        (hdvd_two _ (inSpan_mul_left _ (inSpan_mul_left _ hx)) hkx))
  exact ⟨g, hdvd_all a ha_span, hdvd_all b hb_span, hg_span⟩

-- Mod-p norm invariance & exact Cert K polynomial identities

private theorem z5Norm_add_mul_int_dvd (x y : Z5) (p : ℕ) :
    (p : ℤ) ∣ z5Norm (z5Add x (z5Mul (z5Int (p : ℤ)) y)) - z5Norm x := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  have hp0 : (p : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff p p).mpr (dvd_refl p)
  have hmul : z5Add x (z5Mul (z5Int (p : ℤ)) y) =
      (x.1 + (p : ℤ) * y.1, x.2.1 + (p : ℤ) * y.2.1, x.2.2.1 + (p : ℤ) * y.2.2.1,
       x.2.2.2.1 + (p : ℤ) * y.2.2.2.1, x.2.2.2.2 + (p : ℤ) * y.2.2.2.2) := by
    apply z5_ext <;> dsimp only [z5Add, z5Mul, z5Int] <;> ring
  rw [hmul, Int.cast_sub]
  dsimp only [z5Norm]
  push_cast
  simp only [hp0, zero_mul, add_zero, sub_self]

private def certA : Z5 := (-5, -3, -1, 3, 3)
private def certTheta : Z5 := (40, -10, -11, -4, 1)
private def gammaB (s : ℕ) (m : ℤ) : Z5 :=
  (-15 * (s : ℤ) ^ 2 - 48 * m, -9 * (s : ℤ) ^ 2 - 24 * m, -3 * (s : ℤ) ^ 2 + 4 * m,
   9 * (s : ℤ) ^ 2 + 28 * m, 9 * (s : ℤ) ^ 2 + 16 * m)
private def certW (s : ℕ) (m : ℤ) : Z5 :=
  z5Add (z5Int (81 * (s : ℤ) ^ 2)) (z5Mul (z5Int (4 * m)) certTheta)

private theorem norm_certA : z5Norm certA = 27 := by dsimp only [z5Norm, certA]; ring

private theorem twentyseven_gammaB (s : ℕ) (m : ℤ) :
    z5Mul (z5Int 27) (gammaB s m) = z5Mul certA (certW s m) := by
  apply z5_ext <;> dsimp only [z5Mul, z5Int, z5Add, gammaB, certA, certW, certTheta] <;> ring

private theorem norm_gammaB_aux (S m : ℤ) :
    z5Norm (-15 * S - 48 * m, -9 * S - 24 * m, -3 * S + 4 * m, 9 * S + 28 * m, 9 * S + 16 * m) =
      6561 * S ^ 5 + 64800 * m * S ^ 4 + 250560 * m ^ 2 * S ^ 3 +
      460800 * m ^ 3 * S ^ 2 + 384000 * m ^ 4 * S + 102400 * m ^ 5 := by
  dsimp only [z5Norm]; ring

private theorem norm_gammaB (s : ℕ) (m : ℤ) :
    z5Norm (gammaB s m) =
      6561 * (s : ℤ) ^ 10 + 64800 * m * (s : ℤ) ^ 8 + 250560 * m ^ 2 * (s : ℤ) ^ 6 +
      460800 * m ^ 3 * (s : ℤ) ^ 4 + 384000 * m ^ 4 * (s : ℤ) ^ 2 + 102400 * m ^ 5 := by
  dsimp only [gammaB]
  rw [norm_gammaB_aux ((s : ℤ) ^ 2) m]
  ring

private def polyP_int (t : ℤ) : ℤ :=
  45664560 - 7304580 * t + 320220 * t ^ 2 - 5569 * t ^ 3 + 35 * t ^ 4

private theorem express_alpha_in_theta :
    z5Mul (z5Int 196830) z5Alpha =
      z5Add (z5Add (z5Add (z5Add (z5Int 45664560) (z5Mul (z5Int (-7304580)) certTheta))
        (z5Mul (z5Int 320220) (z5Mul certTheta certTheta)))
        (z5Mul (z5Int (-5569)) (z5Mul (z5Mul certTheta certTheta) certTheta)))
        (z5Mul (z5Int 35) (z5Mul (z5Mul (z5Mul certTheta certTheta) certTheta) certTheta)) := by
  apply z5_ext <;> dsimp only [z5Mul, z5Add, z5Int, z5Alpha, certTheta] <;> ring

private theorem polyP_sub_dvd (x y : Z5) (t : ℤ) (h : x = z5Sub y (z5Int t)) :
    z5Dvd x (z5Sub
      (z5Add (z5Add (z5Add (z5Add (z5Int 45664560) (z5Mul (z5Int (-7304580)) y))
        (z5Mul (z5Int 320220) (z5Mul y y)))
        (z5Mul (z5Int (-5569)) (z5Mul (z5Mul y y) y)))
        (z5Mul (z5Int 35) (z5Mul (z5Mul (z5Mul y y) y) y)))
      (z5Int (polyP_int t))) := by
  let ty := z5Int t
  have hd1 : z5Dvd x (z5Sub y ty) := by rw [h]; exact z5Dvd_refl _
  have hd2 : z5Dvd x (z5Sub (z5Mul y y) (z5Mul ty ty)) := by
    refine ⟨z5Add y ty, ?_⟩
    rw [h, z5Mul_add, z5Sub_mul, z5Sub_mul, z5Mul_comm ty y]
    apply z5_ext <;> dsimp only [z5Sub, z5Add] <;> ring
  have hd3 : z5Dvd x (z5Sub (z5Mul (z5Mul y y) y) (z5Mul (z5Mul ty ty) ty)) := by
    refine ⟨z5Add (z5Add (z5Mul y y) (z5Mul y ty)) (z5Mul ty ty), ?_⟩
    have hc1 : z5Mul ty (z5Mul y y) = z5Mul y (z5Mul y ty) := by
      rw [z5Mul_comm ty, z5Mul_assoc]
    have hc2 : z5Mul ty (z5Mul y ty) = z5Mul y (z5Mul ty ty) := by
      rw [← z5Mul_assoc, z5Mul_comm ty y, z5Mul_assoc]
    rw [h, show z5Int t = ty from rfl, z5Mul_add, z5Mul_add, z5Sub_mul, z5Sub_mul, z5Sub_mul,
      z5Mul_assoc y y y, z5Mul_assoc ty ty ty, hc1, hc2]
    apply z5_ext <;> dsimp only [z5Sub, z5Add] <;> ring
  have hd4 : z5Dvd x (z5Sub (z5Mul (z5Mul (z5Mul y y) y) y) (z5Mul (z5Mul (z5Mul ty ty) ty) ty)) := by
    have h4 : z5Sub (z5Mul (z5Mul (z5Mul y y) y) y) (z5Mul (z5Mul (z5Mul ty ty) ty) ty) =
        z5Mul (z5Sub (z5Mul y y) (z5Mul ty ty)) (z5Add (z5Mul y y) (z5Mul ty ty)) := by
      rw [z5Mul_add, z5Sub_mul, z5Sub_mul, z5Mul_assoc, z5Mul_assoc, z5Mul_assoc, z5Mul_assoc,
        z5Mul_comm (z5Mul ty ty) (z5Mul y y)]
      apply z5_ext <;> dsimp only [z5Sub, z5Add] <;> ring
    rw [h4]; exact z5Dvd_mul_right hd2 _
  have hsplit : z5Sub
      (z5Add (z5Add (z5Add (z5Add (z5Int 45664560) (z5Mul (z5Int (-7304580)) y))
        (z5Mul (z5Int 320220) (z5Mul y y)))
        (z5Mul (z5Int (-5569)) (z5Mul (z5Mul y y) y)))
        (z5Mul (z5Int 35) (z5Mul (z5Mul (z5Mul y y) y) y)))
      (z5Int (polyP_int t)) =
      z5Add (z5Add (z5Add (z5Mul (z5Int (-7304580)) (z5Sub y ty))
        (z5Mul (z5Int 320220) (z5Sub (z5Mul y y) (z5Mul ty ty))))
        (z5Mul (z5Int (-5569)) (z5Sub (z5Mul (z5Mul y y) y) (z5Mul (z5Mul ty ty) ty))))
        (z5Mul (z5Int 35) (z5Sub (z5Mul (z5Mul (z5Mul y y) y) y) (z5Mul (z5Mul (z5Mul ty ty) ty) ty))) := by
    have hP : z5Int (polyP_int t) =
        z5Add (z5Add (z5Add (z5Add (z5Int 45664560) (z5Mul (z5Int (-7304580)) ty))
          (z5Mul (z5Int 320220) (z5Mul ty ty)))
          (z5Mul (z5Int (-5569)) (z5Mul (z5Mul ty ty) ty)))
          (z5Mul (z5Int 35) (z5Mul (z5Mul (z5Mul ty ty) ty) ty)) := by
      apply z5_ext <;> dsimp only [z5Int, z5Add, z5Mul, polyP_int, ty] <;> ring
    rw [hP, z5Mul_sub, z5Mul_sub, z5Mul_sub, z5Mul_sub]
    apply z5_ext <;> dsimp only [z5Add, z5Sub] <;> ring
  rw [hsplit]
  exact z5Dvd_add (z5Dvd_add (z5Dvd_add (z5Dvd_mul_left hd1 _) (z5Dvd_mul_left hd2 _))
    (z5Dvd_mul_left hd3 _)) (z5Dvd_mul_left hd4 _)

private theorem exists_alpha_sub_in_span {s p : ℕ} {m : ℤ}
    (hp : p.Prime) (hp7 : 7 ≤ p) (hpm : ¬ (p : ℤ) ∣ m) :
    ∃ r : ℤ, InSpan (certW s m) (z5Int (p : ℤ)) (-r, 1, 0, 0, 0) := by
  have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by rw [Int.natAbs_natCast]; exact hp)
  have hnot4m : ¬ (p : ℤ) ∣ 4 * m := fun h => by
    rcases hpZ.dvd_mul.mp h with h4 | hm
    · have h4n : p ∣ 4 := by exact_mod_cast h4
      have := Nat.le_of_dvd (by decide) h4n; omega
    · exact hpm hm
  have hnotK : ¬ (p : ℤ) ∣ 196830 := fun h => by
    have hK : p ∣ 196830 := by exact_mod_cast h
    have hfac : (196830 : ℕ) = 2 * 3 ^ 9 * 5 := by decide
    rw [hfac] at hK
    rcases hp.dvd_mul.mp hK with h23 | h5
    · rcases hp.dvd_mul.mp h23 with h2 | h3
      · have := Nat.le_of_dvd (by decide) h2; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h3); omega
    · have := Nat.le_of_dvd (by decide) h5; omega
  obtain ⟨u1, v1, huv1⟩ := (hpZ.coprime_iff_not_dvd.mpr hnot4m).symm
  obtain ⟨u2, v2, huv2⟩ := (hpZ.coprime_iff_not_dvd.mpr hnotK).symm
  let tp : ℤ := -(81 * (s : ℤ) ^ 2 * u1)
  have hth_span : InSpan (certW s m) (z5Int (p : ℤ)) (z5Sub certTheta (z5Int tp)) := by
    refine ⟨z5Int u1, z5Mul (z5Int v1) certTheta, ?_⟩
    have h1 : z5Add (z5Mul (z5Int u1) (certW s m)) (z5Mul (z5Mul (z5Int v1) certTheta) (z5Int (p : ℤ))) =
        z5Add (z5Int (u1 * (81 * (s : ℤ) ^ 2)))
          (z5Mul (z5Int (u1 * (4 * m) + v1 * (p : ℤ))) certTheta) := by
      apply z5_ext <;> dsimp only [certW, z5Add, z5Int, z5Mul] <;> ring
    rw [h1, huv1, show z5Int 1 = z5One from rfl, z5One_mul]
    apply z5_ext <;> dsimp only [z5Add, z5Sub, z5Int, tp] <;> ring
  have hP_dvd := polyP_sub_dvd (z5Sub certTheta (z5Int tp)) certTheta tp rfl
  rw [← express_alpha_in_theta] at hP_dvd
  obtain ⟨qP, hqP⟩ := hP_dvd
  have hKα_span : InSpan (certW s m) (z5Int (p : ℤ))
      (z5Sub (z5Mul (z5Int 196830) z5Alpha) (z5Int (polyP_int tp))) := by
    rw [hqP, z5Mul_comm]; exact inSpan_mul_left qP hth_span
  let rp : ℤ := u2 * polyP_int tp
  refine ⟨rp, ?_⟩
  have hα_eq : (-rp, 1, 0, 0, 0) =
      z5Add (z5Mul (z5Int u2) (z5Sub (z5Mul (z5Int 196830) z5Alpha) (z5Int (polyP_int tp))))
        (z5Mul (z5Mul (z5Int v2) z5Alpha) (z5Int (p : ℤ))) := by
    have h1 : z5Add (z5Mul (z5Int u2) (z5Sub (z5Mul (z5Int 196830) z5Alpha) (z5Int (polyP_int tp))))
        (z5Mul (z5Mul (z5Int v2) z5Alpha) (z5Int (p : ℤ))) =
        z5Sub (z5Mul (z5Int (u2 * 196830 + v2 * (p : ℤ))) z5Alpha) (z5Int rp) := by
      apply z5_ext <;> dsimp only [z5Add, z5Sub, z5Int, z5Mul, rp] <;> ring
    rw [h1, huv2, show z5Int 1 = z5One from rfl, z5One_mul]
    apply z5_ext <;> dsimp only [z5Sub, z5Alpha, z5Int] <;> ring
  rw [hα_eq]
  exact inSpan_add (inSpan_mul_left (z5Int u2) hKα_span)
    ⟨z5Zero, z5Mul (z5Int v2) z5Alpha, by rw [z5Zero_mul, z5Zero_add]⟩

private theorem gcd_nonunit_of_p_dvd_norm {G g : Z5} {p : ℕ} (hp : p.Prime)
    (hg_ne : g ≠ z5Zero) (hpG : (p : ℤ) ∣ z5Norm G) (hg_span : InSpan G (z5Int (p : ℤ)) g) :
    1 < (z5Norm g).natAbs := by
  by_contra hle
  have h01 : (z5Norm g).natAbs = 0 ∨ (z5Norm g).natAbs = 1 := by omega
  rcases h01 with h0 | h1
  · exact absurd ((z5Norm_eq_zero_iff g).mp (Int.natAbs_eq_zero.mp h0)) hg_ne
  · obtain ⟨w, hw⟩ := z5_unit_of_norm_natAbs_one h1
    obtain ⟨u, v, huv⟩ := hg_span
    have h1eq : z5Add (z5Mul (z5Mul w u) G) (z5Mul (z5Mul w v) (z5Int (p : ℤ))) = z5One := by
      rw [z5Mul_assoc, z5Mul_assoc, ← z5Mul_add, huv, z5Mul_comm, hw]
    have hdiff : z5Mul (z5Mul w u) G =
        z5Add z5One (z5Mul (z5Int (p : ℤ)) (z5Neg (z5Mul w v))) := by
      rw [z5Mul_neg, z5Mul_comm (z5Int (p : ℤ))]
      have h0 := congrArg (fun z => z5Sub z (z5Mul (z5Mul w v) (z5Int (p : ℤ)))) h1eq
      rw [show z5Sub (z5Add (z5Mul (z5Mul w u) G) (z5Mul (z5Mul w v) (z5Int (p : ℤ))))
          (z5Mul (z5Mul w v) (z5Int (p : ℤ))) = z5Mul (z5Mul w u) G by
        apply z5_ext <;> dsimp only [z5Sub, z5Add] <;> ring] at h0
      rw [h0, z5Sub_eq_add_neg]
    have hmodp := z5Norm_add_mul_int_dvd z5One (z5Neg (z5Mul w v)) p
    rw [← hdiff, show z5Norm z5One = 1 by dsimp only [z5Norm, z5One]; ring] at hmodp
    have hp_wuG : (p : ℤ) ∣ z5Norm (z5Mul (z5Mul w u) G) := by
      rw [z5Norm_mul]; exact dvd_mul_of_dvd_right hpG _
    have hp1 : (p : ℤ) ∣ 1 := by
      have : (1 : ℤ) = z5Norm (z5Mul (z5Mul w u) G) - (z5Norm (z5Mul (z5Mul w u) G) - 1) := by ring
      rw [this]; exact dvd_sub hp_wuG hmodp
    have h1n : p ∣ 1 := by exact_mod_cast hp1
    exact hp.ne_one (Nat.eq_one_of_dvd_one h1n)

private theorem hensel_lift_alpha {p : ℕ} {r0 : ℤ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hpr : (p : ℤ) ∣ 2 - r0 ^ 5) :
    ∃ r : ℤ, ((p : ℤ) ∣ 2 - r ^ 5 ∧ ¬ (p : ℤ) ^ 2 ∣ 2 - r ^ 5) ∧ (p : ℤ) ∣ r - r0 := by
  by_cases h2 : (p : ℤ) ^ 2 ∣ 2 - r0 ^ 5
  · refine ⟨r0 + (p : ℤ), ⟨?_, ?_⟩, ⟨1, by ring⟩⟩
    · have hid : 2 - (r0 + (p : ℤ)) ^ 5 =
          (2 - r0 ^ 5) - (p : ℤ) * (5 * r0 ^ 4 + 10 * r0 ^ 3 * p + 10 * r0 ^ 2 * p ^ 2 +
            5 * r0 * p ^ 3 + p ^ 4) := by ring
      rw [hid]; exact dvd_sub hpr (dvd_mul_right _ _)
    · intro h2'
      have hid : 5 * (p : ℤ) * r0 ^ 4 =
          (2 - r0 ^ 5) - (2 - (r0 + (p : ℤ)) ^ 5) -
          (p : ℤ) ^ 2 * (10 * r0 ^ 3 + 10 * r0 ^ 2 * p + 5 * r0 * p ^ 2 + p ^ 3) := by ring
      have hp2_5 : (p : ℤ) ^ 2 ∣ 5 * (p : ℤ) * r0 ^ 4 := by
        rw [hid]; exact dvd_sub (dvd_sub h2 h2') (dvd_mul_right _ _)
      obtain ⟨k, hk⟩ := hp2_5
      have hp_5r : (p : ℤ) ∣ 5 * r0 ^ 4 := ⟨k, by
        have h1 : (p : ℤ) * (5 * r0 ^ 4) = (p : ℤ) * ((p : ℤ) * k) := by linear_combination hk
        exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero) h1⟩
      have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by rw [Int.natAbs_natCast]; exact hp)
      rcases hpZ.dvd_mul.mp hp_5r with h5 | hr4
      · have h5n : p ∣ 5 := by exact_mod_cast h5
        have := Nat.le_of_dvd (by decide) h5n; omega
      · have hpr0 : (p : ℤ) ∣ r0 := hpZ.dvd_of_dvd_pow hr4
        have hp2 : (p : ℤ) ∣ 2 := by
          have : (2 : ℤ) = (2 - r0 ^ 5) + r0 ^ 5 := by ring
          rw [this]; exact dvd_add hpr (dvd_pow hpr0 (by decide : 5 ≠ 0))
        have h2n : p ∣ 2 := by exact_mod_cast hp2
        have := Nat.le_of_dvd (by decide) h2n; omega
  · exact ⟨r0, ⟨hpr, h2⟩, ⟨0, by ring⟩⟩

private theorem z5Mul_sq_arrange (u g d : Z5) :
    z5Mul (z5Mul g g) (z5Mul u (z5Mul d d)) = z5Mul u (z5Mul (z5Mul g d) (z5Mul g d)) := by
  rw [z5Mul_comm (z5Mul g g) (z5Mul u (z5Mul d d)), z5Mul_assoc u (z5Mul d d) (z5Mul g g)]
  congr 1
  rw [z5Mul_assoc d d (z5Mul g g), ← z5Mul_assoc d g g, z5Mul_comm d g,
    z5Mul_comm (z5Mul g d) g, ← z5Mul_assoc d g (z5Mul g d), z5Mul_comm d g]

private theorem dvd_certW_of_not3 {s : ℕ} {m : ℤ} {G : Z5} {Y2 : ℕ}
    (h3 : ¬ 3 ∣ Y2) (hN : z5Norm G = (Y2 : ℤ) ^ 2) (hG : z5Dvd G (gammaB s m)) :
    z5Dvd G (certW s m) := by
  have h27W : z5Dvd G (z5Mul (z5Int 27) (certW s m)) := by
    have h1 : z5Dvd G (z5Mul (z5Int 27) (gammaB s m)) := z5Dvd_mul_left hG _
    rw [twentyseven_gammaB] at h1
    have h2 : z5Dvd G (z5Mul (z5Adj certA) (z5Mul certA (certW s m))) := z5Dvd_mul_left h1 _
    rw [← z5Mul_assoc, z5Mul_comm (z5Adj certA) certA, z5Mul_adj, norm_certA] at h2
    exact h2
  have hY2W : z5Dvd G (z5Mul (z5Int ((Y2 : ℤ) ^ 2)) (certW s m)) := by
    refine ⟨z5Mul (z5Adj G) (certW s m), ?_⟩
    rw [← z5Mul_assoc, z5Mul_adj, hN]
  have h3p : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have h3Y2Z : ¬ (3 : ℤ) ∣ (Y2 : ℤ) := fun h => h3 (by exact_mod_cast h)
  have hcop3 : IsCoprime (3 : ℤ) (Y2 : ℤ) := h3p.coprime_iff_not_dvd.mpr h3Y2Z
  have hcop9 : IsCoprime (9 : ℤ) (Y2 : ℤ) := by
    simpa only [show (3 : ℤ) * 3 = 9 by decide] using hcop3.mul_left hcop3
  have hcop27 : IsCoprime (27 : ℤ) (Y2 : ℤ) := by
    simpa only [show (9 : ℤ) * 3 = 27 by decide] using hcop9.mul_left hcop3
  have hcop : IsCoprime (27 : ℤ) ((Y2 : ℤ) ^ 2) := by
    simpa only [sq] using hcop27.mul_right hcop27
  obtain ⟨a, b, hab⟩ := hcop
  have hcomb : certW s m = z5Add (z5Mul (z5Int a) (z5Mul (z5Int 27) (certW s m)))
      (z5Mul (z5Int b) (z5Mul (z5Int ((Y2 : ℤ) ^ 2)) (certW s m))) := by
    rw [← z5Mul_assoc, ← z5Int_mul, ← z5Mul_assoc, ← z5Int_mul, ← z5Add_mul, ← z5Int_add, hab]
    exact (z5One_mul _).symm
  rw [hcomb]
  exact z5Dvd_add (z5Dvd_mul_left h27W _) (z5Dvd_mul_left hY2W _)

private theorem factor_square_ind {s : ℕ} {m : ℤ} :
    ∀ Y : ℕ, ∀ G : Z5, 0 < Y → ¬ 2 ∣ Y → ¬ 3 ∣ Y → ¬ 5 ∣ Y →
      z5Norm G = (Y : ℤ) ^ 2 → z5Dvd G (certW s m) →
      (∀ p : ℕ, p.Prime → p ∣ Y → ¬ (p : ℤ) ∣ m) →
      ∃ u v d : Z5, z5Mul u v = z5One ∧ G = z5Mul u (z5Mul d d) := by
  intro Y
  induction Y using Nat.strong_induction_on with
  | h Y ih =>
    intro G hY_pos h2Y h3Y h5Y hG_norm hGW hm_cop
    by_cases hY1 : Y = 1
    · subst hY1
      have h1 : (z5Norm G).natAbs = 1 := by rw [hG_norm]; decide
      obtain ⟨v, hv⟩ := z5_unit_of_norm_natAbs_one h1
      exact ⟨G, v, z5One, hv, by rw [z5Mul_one, z5Mul_one]⟩
    · set p := Y.minFac
      have hp : p.Prime := Nat.minFac_prime hY1
      have hpY : p ∣ Y := Nat.minFac_dvd Y
      have hp7 : 7 ≤ p := by
        have hp2 : 2 ≤ p := hp.two_le
        by_contra hlt
        rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6) with h | h | h | h | h
        · rw [h] at hpY; exact h2Y hpY
        · rw [h] at hpY; exact h3Y hpY
        · rw [h] at hp; exact absurd hp (by decide)
        · rw [h] at hpY; exact h5Y hpY
        · rw [h] at hp; exact absurd hp (by decide)
      have hpm : ¬ (p : ℤ) ∣ m := hm_cop p hp hpY
      obtain ⟨r0, hr0_span⟩ := exists_alpha_sub_in_span (s := s) hp hp7 hpm
      have hp_ne0 : z5Int (p : ℤ) ≠ z5Zero := fun h0 => by
        have := congrArg Prod.fst h0; dsimp only [z5Int, z5Zero] at this; omega
      have hpG_norm : (p : ℤ) ∣ z5Norm G := by
        rw [hG_norm]; exact dvd_pow (Int.ofNat_dvd.mpr hpY) (by decide : 2 ≠ 0)
      obtain ⟨π0, hπ0_G, hπ0_p, hπ0_span⟩ := z5_bezout_gcd G (z5Int (p : ℤ)) (Or.inr hp_ne0)
      have hπ0_ne : π0 ≠ z5Zero := fun h0 => hp_ne0 (by
        obtain ⟨q, hq⟩ := hπ0_p; rw [hq, h0, z5Zero_mul])
      have hπ0_gt1 : 1 < (z5Norm π0).natAbs :=
        gcd_nonunit_of_p_dvd_norm hp hπ0_ne hpG_norm hπ0_span
      have hπ0_r0 : z5Dvd π0 (-r0, 1, 0, 0, 0) := by
        obtain ⟨u, v, huv⟩ := hr0_span
        rw [← huv]
        exact z5Dvd_add (z5Dvd_mul_left (z5Dvd_trans hπ0_G hGW) u) (z5Dvd_mul_left hπ0_p v)
      have hp_dvd_2r0 : (p : ℤ) ∣ 2 - r0 ^ 5 := by
        obtain ⟨q1, hq1⟩ := hπ0_p
        obtain ⟨q2, hq2⟩ := hπ0_r0
        have hd1 : (z5Norm π0).natAbs ∣ p ^ 5 := by
          refine ⟨(z5Norm q1).natAbs, ?_⟩
          have h1 := congrArg (fun z => (z5Norm z).natAbs) hq1
          rw [z5Norm_int, z5Norm_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1
          exact h1
        have hd2 : (z5Norm π0).natAbs ∣ (2 - r0 ^ 5).natAbs := by
          refine ⟨(z5Norm q2).natAbs, ?_⟩
          have h1 := congrArg (fun z => (z5Norm z).natAbs) hq2
          rw [z5Norm_alpha_sub, z5Norm_mul, Int.natAbs_mul] at h1
          exact h1
        have hp_dvd_n : p ∣ (z5Norm π0).natAbs := by
          have hmin_p : (z5Norm π0).natAbs.minFac.Prime := Nat.minFac_prime (by omega)
          have hmin_dvd : (z5Norm π0).natAbs.minFac ∣ p ^ 5 := dvd_trans (Nat.minFac_dvd _) hd1
          have hmin_eq : (z5Norm π0).natAbs.minFac = p :=
            (Nat.prime_dvd_prime_iff_eq hmin_p hp).mp (hmin_p.dvd_of_dvd_pow hmin_dvd)
          rw [← hmin_eq]; exact Nat.minFac_dvd _
        exact Int.natCast_dvd.mpr (dvd_trans hp_dvd_n hd2)
      obtain ⟨r, ⟨hpr, hnp2r⟩, ⟨kr, hkr⟩⟩ := hensel_lift_alpha hp hp7 hp_dvd_2r0
      have hr_span : InSpan (certW s m) (z5Int (p : ℤ)) (-r, 1, 0, 0, 0) := by
        have heq_r : (-r, 1, 0, 0, 0) = z5Sub (-r0, 1, 0, 0, 0) (z5Mul (z5Int kr) (z5Int (p : ℤ))) := by
          apply z5_ext
          · dsimp only [z5Sub, z5Mul, z5Int]; linear_combination -hkr
          · dsimp only [z5Sub, z5Mul, z5Int]; ring
          · dsimp only [z5Sub, z5Mul, z5Int]; ring
          · dsimp only [z5Sub, z5Mul, z5Int]; ring
          · dsimp only [z5Sub, z5Mul, z5Int]; ring
        rw [heq_r]
        exact inSpan_sub hr0_span ⟨z5Zero, z5Int kr, by rw [z5Zero_mul, z5Zero_add]⟩
      obtain ⟨g, hg_p, hg_r, hg_span⟩ := z5_bezout_gcd (z5Int (p : ℤ)) (-r, 1, 0, 0, 0) (Or.inl hp_ne0)
      have hg_norm_dvd_p : (z5Norm g).natAbs ∣ p := by
        obtain ⟨q1, hq1⟩ := hg_p
        obtain ⟨q2, hq2⟩ := hg_r
        have hd1 : (z5Norm g).natAbs ∣ p ^ 5 := by
          refine ⟨(z5Norm q1).natAbs, ?_⟩
          have h1 := congrArg (fun z => (z5Norm z).natAbs) hq1
          rw [z5Norm_int, z5Norm_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1
          exact h1
        have hd2 : (z5Norm g).natAbs ∣ (2 - r ^ 5).natAbs := by
          refine ⟨(z5Norm q2).natAbs, ?_⟩
          have h1 := congrArg (fun z => (z5Norm z).natAbs) hq2
          rw [z5Norm_alpha_sub, z5Norm_mul, Int.natAbs_mul] at h1
          exact h1
        obtain ⟨k, _, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hd1
        by_cases hk2 : 2 ≤ k
        · exfalso
          have hp2_dvd : p ^ 2 ∣ (2 - r ^ 5).natAbs :=
            dvd_trans (pow_dvd_pow p hk2) (hk_eq ▸ hd2)
          have hp2Z : (p : ℤ) ^ 2 ∣ 2 - r ^ 5 := by
            simpa only [Nat.cast_pow] using Int.natCast_dvd.mpr hp2_dvd
          exact hnp2r hp2Z
        · have hk01 : k = 0 ∨ k = 1 := by omega
          rcases hk01 with rfl | rfl
          · rw [hk_eq, pow_zero]; exact one_dvd p
          · rw [hk_eq, pow_one]
      have hone_shot : ∀ G' : Z5, (p : ℤ) ∣ z5Norm G' → z5Dvd G' (certW s m) →
          z5Dvd g G' ∧ (z5Norm g).natAbs = p := fun G' hpG' hG'W => by
        obtain ⟨π', hπ'_G', hπ'_p, hπ'_span⟩ := z5_bezout_gcd G' (z5Int (p : ℤ)) (Or.inr hp_ne0)
        have hπ'_ne : π' ≠ z5Zero := fun h0 => hp_ne0 (by
          obtain ⟨q, hq⟩ := hπ'_p; rw [hq, h0, z5Zero_mul])
        have hπ'_gt1 : 1 < (z5Norm π').natAbs :=
          gcd_nonunit_of_p_dvd_norm hp hπ'_ne hpG' hπ'_span
        have hπ'_r : z5Dvd π' (-r, 1, 0, 0, 0) := by
          obtain ⟨u, v, huv⟩ := hr_span
          rw [← huv]
          exact z5Dvd_add (z5Dvd_mul_left (z5Dvd_trans hπ'_G' hG'W) u) (z5Dvd_mul_left hπ'_p v)
        have hπ'_g : z5Dvd π' g := by
          obtain ⟨u, v, huv⟩ := hg_span
          rw [← huv]
          exact z5Dvd_add (z5Dvd_mul_left hπ'_p u) (z5Dvd_mul_left hπ'_r v)
        obtain ⟨e, he⟩ := hπ'_g
        have hmul_abs : (z5Norm g).natAbs = (z5Norm π').natAbs * (z5Norm e).natAbs := by
          rw [he, z5Norm_mul, Int.natAbs_mul]
        have hπ'_dvd_p : (z5Norm π').natAbs ∣ p := dvd_trans ⟨_, hmul_abs⟩ hg_norm_dvd_p
        have hπ'_eq_p : (z5Norm π').natAbs = p :=
          ((Nat.dvd_prime hp).mp hπ'_dvd_p).resolve_left (by omega)
        have hg_eq_p : (z5Norm g).natAbs = p :=
          ((Nat.dvd_prime hp).mp hg_norm_dvd_p).resolve_left (fun h1 => by
            rw [h1, hπ'_eq_p] at hmul_abs
            exact hp.ne_one (Nat.eq_one_of_mul_eq_one_right hmul_abs.symm))
        have he_abs : (z5Norm e).natAbs = 1 := by
          rw [hg_eq_p, hπ'_eq_p] at hmul_abs
          exact Nat.eq_of_mul_eq_mul_left hp.pos (by rw [mul_one]; exact hmul_abs.symm)
        obtain ⟨einv, heinv⟩ := z5_unit_of_norm_natAbs_one he_abs
        have hg_π' : z5Dvd g π' := ⟨einv, by rw [he, z5Mul_assoc, heinv, z5Mul_one]⟩
        exact ⟨z5Dvd_trans hg_π' hπ'_G', hg_eq_p⟩
      obtain ⟨⟨G1, hG1⟩, hg_abs_p⟩ := hone_shot G hpG_norm hGW
      have hG1_W : z5Dvd G1 (certW s m) :=
        z5Dvd_trans ⟨g, by rw [z5Mul_comm]; exact hG1⟩ hGW
      obtain ⟨Y1, hY1⟩ := hpY
      have hpG1_norm : (p : ℤ) ∣ z5Norm G1 := by
        have h1 : (z5Norm G).natAbs = (z5Norm g).natAbs * (z5Norm G1).natAbs := by
          rw [hG1, z5Norm_mul, Int.natAbs_mul]
        rw [hG_norm, Int.natAbs_pow, Int.natAbs_natCast, hg_abs_p, hY1] at h1
        have h2 : (z5Norm G1).natAbs = p * Y1 ^ 2 :=
          Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← h1]; ring)
        exact Int.natCast_dvd.mpr ⟨Y1 ^ 2, h2⟩
      obtain ⟨⟨G2, hG2⟩, _⟩ := hone_shot G1 hpG1_norm hG1_W
      have hG_eq : G = z5Mul (z5Mul g g) G2 := by rw [hG1, hG2, z5Mul_assoc]
      have hG2_W : z5Dvd G2 (certW s m) :=
        z5Dvd_trans ⟨z5Mul g g, by rw [z5Mul_comm]; exact hG_eq⟩ hGW
      have hG2_norm : z5Norm G2 = (Y1 : ℤ) ^ 2 := by
        have h1 : z5Norm G = (z5Norm g) ^ 2 * z5Norm G2 := by
          rw [hG_eq, z5Norm_mul, z5Norm_mul]; ring
        have hg2 : (z5Norm g) ^ 2 = (p : ℤ) ^ 2 := by
          have : z5Norm g = (p : ℤ) ∨ z5Norm g = -(p : ℤ) := by omega
          rcases this with h | h
          · rw [h]
          · rw [h]; ring
        rw [hG_norm, hg2, hY1] at h1
        have h2 : (p : ℤ) ^ 2 * (Y1 : ℤ) ^ 2 = (p : ℤ) ^ 2 * z5Norm G2 := by
          push_cast at h1; linear_combination h1
        exact (mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)) h2).symm
      have hY1_pos : 0 < Y1 := by
        by_contra h0; have : Y1 = 0 := by omega
        rw [this, mul_zero] at hY1; omega
      have hY1_lt : Y1 < Y := by have := hp.two_le; nlinarith only [hY1, hY1_pos, this]
      have h2Y1 : ¬ 2 ∣ Y1 := fun h => h2Y (dvd_trans h ⟨p, by rw [hY1, mul_comm]⟩)
      have h3Y1 : ¬ 3 ∣ Y1 := fun h => h3Y (dvd_trans h ⟨p, by rw [hY1, mul_comm]⟩)
      have h5Y1 : ¬ 5 ∣ Y1 := fun h => h5Y (dvd_trans h ⟨p, by rw [hY1, mul_comm]⟩)
      have hm1 : ∀ q : ℕ, q.Prime → q ∣ Y1 → ¬ (q : ℤ) ∣ m := fun q hq hqY1 =>
        hm_cop q hq (dvd_trans hqY1 ⟨p, by rw [hY1, mul_comm]⟩)
      obtain ⟨u, v, d, huv, hG2_fac⟩ := ih Y1 hY1_lt G2 hY1_pos h2Y1 h3Y1 h5Y1 hG2_norm hG2_W hm1
      exact ⟨u, v, z5Mul g d, huv, by rw [hG_eq, hG2_fac, z5Mul_sq_arrange]⟩

end Helpers

theorem solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1_H2_R1.H1 := by
  intro s m Y _hs_pos _hs_odd _hm_ne hcop_m _hbound _hm3 _hm5 hY_odd h3Y h5Y_iff h25Y hY2
  have hnorm_eq : z5Norm (gammaB s m) = (Y.natAbs : ℤ) ^ 2 := by
    rw [norm_gammaB, ← hY2, Int.natAbs_sq]
  have hY_pos : 0 < Y.natAbs := by
    obtain ⟨k, hk⟩ := hY_odd
    omega
  have h2Y : ¬ 2 ∣ Y.natAbs := by
    obtain ⟨k, hk⟩ := hY_odd
    intro h2
    obtain ⟨q, hq⟩ := Int.natCast_dvd.mpr h2
    omega
  have h3Y_nat : ¬ 3 ∣ Y.natAbs := fun h3 => h3Y (Int.natCast_dvd.mpr h3)
  have hm_cop : ∀ p : ℕ, p.Prime → p ∣ Y.natAbs → ¬ (p : ℤ) ∣ m := fun p hp hpY hpm => by
    have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by rw [Int.natAbs_natCast]; exact hp)
    have hpY2 : (p : ℤ) ∣ Y ^ 2 := dvd_pow (Int.natCast_dvd.mpr hpY) (by decide : 2 ≠ 0)
    have hp_6561 : (p : ℤ) ∣ 6561 * (s : ℤ) ^ 10 := by
      have hid : 6561 * (s : ℤ) ^ 10 = Y ^ 2 - m * (64800 * (s : ℤ) ^ 8 +
          250560 * m * (s : ℤ) ^ 6 + 460800 * m ^ 2 * (s : ℤ) ^ 4 +
          384000 * m ^ 3 * (s : ℤ) ^ 2 + 102400 * m ^ 4) := by linear_combination -hY2
      rw [hid]; exact dvd_sub hpY2 (dvd_mul_of_dvd_left hpm _)
    have hp_3s10 : (p : ℤ) ∣ (3 * (s : ℤ)) ^ 10 := by
      have h9 : (3 * (s : ℤ)) ^ 10 = 9 * (6561 * (s : ℤ) ^ 10) := by ring
      rw [h9]; exact dvd_mul_of_dvd_right hp_6561 9
    have hp_3s : (p : ℤ) ∣ 3 * (s : ℤ) := hpZ.dvd_of_dvd_pow hp_3s10
    obtain ⟨a, b, hab⟩ := hcop_m
    have hp1 : (p : ℤ) ∣ 1 := by
      rw [← hab]; exact dvd_add (dvd_mul_of_dvd_right hpm a) (dvd_mul_of_dvd_right hp_3s b)
    have h1n : p ∣ 1 := by exact_mod_cast hp1
    exact hp.ne_one (Nat.eq_one_of_dvd_one h1n)
  have hmain : ∃ u v d : Z5, z5Mul u v = z5One ∧ gammaB s m = z5Mul u (z5Mul d d) := by
    by_cases h5s : 5 ∣ s
    · have h5Y_Z : (5 : ℤ) ∣ Y := h5Y_iff.mp h5s
      have h5Y_nat : 5 ∣ Y.natAbs := Int.natCast_dvd.mp h5Y_Z
      obtain ⟨Y1, hY1⟩ := h5Y_nat
      have h5_norm : (5 : ℤ) ∣ z5Norm (gammaB s m) :=
        ⟨5 * (Y1 : ℤ) ^ 2, by rw [hnorm_eq, hY1]; push_cast; ring⟩
      obtain ⟨G1, hG1⟩ := pi5_dvd_of_five_dvd_norm h5_norm
      have hG1_norm : z5Norm G1 = 5 * (Y1 : ℤ) ^ 2 := by
        have h1 : z5Norm (gammaB s m) = 5 * z5Norm G1 := by rw [hG1, z5Norm_mul, pi5_norm]
        rw [hnorm_eq, hY1] at h1
        push_cast at h1
        linarith
      obtain ⟨G2, hG2⟩ := pi5_dvd_of_five_dvd_norm ⟨(Y1 : ℤ) ^ 2, hG1_norm⟩
      have hG_eq : gammaB s m = z5Mul (z5Mul pi5 pi5) G2 := by rw [hG1, hG2, z5Mul_assoc]
      have hG2_norm : z5Norm G2 = (Y1 : ℤ) ^ 2 := by
        have h2 : z5Norm G1 = 5 * z5Norm G2 := by rw [hG2, z5Norm_mul, pi5_norm]
        linarith
      have hY1_pos : 0 < Y1 := by omega
      have h2Y1 : ¬ 2 ∣ Y1 := fun h => h2Y (dvd_trans h ⟨5, by rw [hY1, mul_comm]⟩)
      have h3Y1 : ¬ 3 ∣ Y1 := fun h => h3Y_nat (dvd_trans h ⟨5, by rw [hY1, mul_comm]⟩)
      have h5Y1 : ¬ 5 ∣ Y1 := fun ⟨k, hk⟩ => h25Y h5s (Int.natCast_dvd.mpr ⟨k, by omega⟩)
      have hm1 : ∀ q : ℕ, q.Prime → q ∣ Y1 → ¬ (q : ℤ) ∣ m := fun q hq hqY1 =>
        hm_cop q hq (dvd_trans hqY1 ⟨5, by rw [hY1, mul_comm]⟩)
      have hG2_W : z5Dvd G2 (certW s m) :=
        dvd_certW_of_not3 h3Y1 hG2_norm ⟨z5Mul pi5 pi5, by rw [z5Mul_comm]; exact hG_eq⟩
      obtain ⟨u, v, d, huv, hG2_fac⟩ :=
        factor_square_ind Y1 G2 hY1_pos h2Y1 h3Y1 h5Y1 hG2_norm hG2_W hm1
      exact ⟨u, v, z5Mul pi5 d, huv, by rw [hG_eq, hG2_fac, z5Mul_sq_arrange]⟩
    · have h5Y_nat : ¬ 5 ∣ Y.natAbs := fun h => h5s (h5Y_iff.mpr (Int.natCast_dvd.mpr h))
      have hGW : z5Dvd (gammaB s m) (certW s m) :=
        dvd_certW_of_not3 h3Y_nat hnorm_eq (z5Dvd_refl _)
      exact factor_square_ind Y.natAbs (gammaB s m) hY_pos h2Y h3Y_nat h5Y_nat hnorm_eq hGW hm_cop
  obtain ⟨⟨u0, u1, u2, u3, u4⟩, ⟨v0, v1, v2, v3, v4⟩, ⟨d0, d1, d2, d3, d4⟩, huv, hfac⟩ := hmain
  refine ⟨u0, u1, u2, u3, u4, v0, v1, v2, v3, v4, d0, d1, d2, d3, d4, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := congrArg Prod.fst huv; dsimp only [z5Mul, z5One] at this; linear_combination this
    · have := congrArg (fun p : Z5 => p.2.1) huv; dsimp only [z5Mul, z5One] at this; linear_combination this
    · have := congrArg (fun p : Z5 => p.2.2.1) huv; dsimp only [z5Mul, z5One] at this; linear_combination this
    · have := congrArg (fun p : Z5 => p.2.2.2.1) huv; dsimp only [z5Mul, z5One] at this; linear_combination this
    · have := congrArg (fun p : Z5 => p.2.2.2.2) huv; dsimp only [z5Mul, z5One] at this; linear_combination this
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := congrArg Prod.fst hfac; dsimp only [gammaB, z5Mul] at this; linear_combination this
    · have := congrArg (fun p : Z5 => p.2.1) hfac; dsimp only [gammaB, z5Mul] at this; linear_combination this
    · have := congrArg (fun p : Z5 => p.2.2.1) hfac; dsimp only [gammaB, z5Mul] at this; linear_combination this
    · have := congrArg (fun p : Z5 => p.2.2.2.1) hfac; dsimp only [gammaB, z5Mul] at this; linear_combination this
    · have := congrArg (fun p : Z5 => p.2.2.2.2) hfac; dsimp only [gammaB, z5Mul] at this; linear_combination this
end CH1

namespace CH2
-- Proof BealConjecture.beal_conjecture.R3.H1.R3.H1.R1.H2.R1.H2
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
Complete Clean-Room Unconditional Proof of
`BealConjecture.beal_conjecture.R3.H1.R3.H1.R1.H2.R1.H2`:
Every unit `u` in `ℤ[2^{1/5}]` (witnessed by `u * v = 1`) lies in one of the 8 square cosets
`{±1, ±e₁, ±e₂, ±e₁ e₂} · (ℤ[2^{1/5}]^×)^2`, where `e₁ = 1 + 2α - α^3 - α^4`, `e₂ = -1 + α`,
and `e₁ e₂ = -3 - α + 2α^2 + α^3`.

Proof Architecture (Zero `Complex`, Zero `Real.rpow`, Zero `Real.sqrt`, Zero `log`/`exp` Approximations):
1. Pure-`ℤ` ring arithmetic on 5-tuples `Z5 := ℤ × ℤ × ℤ × ℤ × ℤ` (`α^5 = 2`), integer powers
   `z5ZPow`, unimodular LLL-reduced unit basis `u₁ = e₁⁻¹ e₂² = (-1, 0, 1, -1, 1)` and
   `u₂ = e₂⁻¹ = (1, 1, 1, 1, 1)`, and exact 26-monomial norm `z5Norm`.
2. Existence of `α, r : ℝ` with `α^5 = 2`, `r^2 = 5`, `287/250 < α < 1149/1000`, and
   `559/250 < r < 2237/1000` via `intermediate_value_Icc`.
3. Pure-`ℝ` Brahmagupta-Fibonacci embeddings `S₀, T₁, T₂` with exact multiplicative laws,
   quadratic integer splitting `2 * T(x, s) = S₀(cVec x) + s * S₀(dVec x)`, diagonal Parseval
   identity `S₀(x)^2 + 2 * T₁(x) + 2 * T₂(x) = 5 * (x₀^2 + α^2 x₁^2 + α^4 x₂^2 + 2α x₃^2 + 2α^3 x₄^2)`,
   and exact norm product `S₀(x) * T₁(x) * T₂(x) = z5Norm x`.
4. Pure-`nlinarith` rational enclosures for `u₁, u₂`, sign-only regulator positivity `det > 0`,
   integer lattice shift `(k₁, k₂)` into `[-1/2, 1/2]^2`, and 4-corner bilinear `convexOn_exp`
   bound giving `S₀(u')^2 + 2 * T₁(u') + 2 * T₂(u') < 20`.
5. Parseval forces `x₀^2 + x₁^2 + x₂^2 + x₃^2 + x₄^2 ≤ 3`; exhaustive `by decide` over `(Fin 3)^5`
   classifies all `z5Norm = 1` solutions to 4 explicit words in `⟨e₁, e₂⟩`, immediately yielding
   all 8 square cosets of `H2`.
-/

section CertJHelpers

private abbrev Z5 := ℤ × ℤ × ℤ × ℤ × ℤ

private def z5One : Z5 := (1, 0, 0, 0, 0)

private def z5Neg (x : Z5) : Z5 := (-x.1, -x.2.1, -x.2.2.1, -x.2.2.2.1, -x.2.2.2.2)

private def z5Mul (x y : Z5) : Z5 :=
  (x.1 * y.1 + 2 * (x.2.1 * y.2.2.2.2 + x.2.2.1 * y.2.2.2.1 + x.2.2.2.1 * y.2.2.1 + x.2.2.2.2 * y.2.1),
   x.1 * y.2.1 + x.2.1 * y.1 + 2 * (x.2.2.1 * y.2.2.2.2 + x.2.2.2.1 * y.2.2.2.1 + x.2.2.2.2 * y.2.2.1),
   x.1 * y.2.2.1 + x.2.1 * y.2.1 + x.2.2.1 * y.1 + 2 * (x.2.2.2.1 * y.2.2.2.2 + x.2.2.2.2 * y.2.2.2.1),
   x.1 * y.2.2.2.1 + x.2.1 * y.2.2.1 + x.2.2.1 * y.2.1 + x.2.2.2.1 * y.1 + 2 * (x.2.2.2.2 * y.2.2.2.2),
   x.1 * y.2.2.2.2 + x.2.1 * y.2.2.2.1 + x.2.2.1 * y.2.2.1 + x.2.2.2.1 * y.2.1 + x.2.2.2.2 * y.1)

private def z5Sub (x y : Z5) : Z5 :=
  (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1, x.2.2.2.1 - y.2.2.2.1, x.2.2.2.2 - y.2.2.2.2)

private def z5Scale (c : ℤ) (x : Z5) : Z5 :=
  (c * x.1, c * x.2.1, c * x.2.2.1, c * x.2.2.2.1, c * x.2.2.2.2)

private def z5Pow (x : Z5) : ℕ → Z5
  | 0 => z5One
  | n + 1 => z5Mul (z5Pow x n) x

private def z5ZPow (x xi : Z5) : ℤ → Z5
  | Int.ofNat n => z5Pow x n
  | Int.negSucc n => z5Pow xi (n + 1)

private def e1 : Z5 := (1, 2, 0, -1, -1)
private def e1i : Z5 := (5, 4, 4, 3, 3)
private def e2 : Z5 := (-1, 1, 0, 0, 0)
private def e2i : Z5 := (1, 1, 1, 1, 1)
private def u1 : Z5 := (-1, 0, 1, -1, 1)
private def u1i : Z5 := (-1, 0, 1, 1, 0)
private def u2 : Z5 := (1, 1, 1, 1, 1)
private def u2i : Z5 := (-1, 1, 0, 0, 0)

private def z5Norm (x : Z5) : ℤ :=
  let x0 := x.1; let x1 := x.2.1; let x2 := x.2.2.1; let x3 := x.2.2.2.1; let x4 := x.2.2.2.2
  x0 ^ 5 - 10 * x0 ^ 3 * x1 * x4 - 10 * x0 ^ 3 * x2 * x3 + 10 * x0 ^ 2 * x1 ^ 2 * x3 +
    10 * x0 ^ 2 * x1 * x2 ^ 2 + 20 * x0 ^ 2 * x2 * x4 ^ 2 + 20 * x0 ^ 2 * x3 ^ 2 * x4 -
    10 * x0 * x1 ^ 3 * x2 + 20 * x0 * x1 ^ 2 * x4 ^ 2 - 20 * x0 * x1 * x2 * x3 * x4 -
    20 * x0 * x1 * x3 ^ 3 - 20 * x0 * x2 ^ 3 * x4 + 20 * x0 * x2 ^ 2 * x3 ^ 2 -
    40 * x0 * x3 * x4 ^ 3 + 2 * x1 ^ 5 - 20 * x1 ^ 3 * x3 * x4 + 20 * x1 ^ 2 * x2 ^ 2 * x4 +
    20 * x1 ^ 2 * x2 * x3 ^ 2 - 20 * x1 * x2 ^ 3 * x3 - 40 * x1 * x2 * x4 ^ 3 +
    40 * x1 * x3 ^ 2 * x4 ^ 2 + 4 * x2 ^ 5 + 40 * x2 ^ 2 * x3 * x4 ^ 2 -
    40 * x2 * x3 ^ 3 * x4 + 8 * x3 ^ 5 + 16 * x4 ^ 5

private def cVec (x : Z5) : Z5 :=
  let x0 := x.1; let x1 := x.2.1; let x2 := x.2.2.1; let x3 := x.2.2.2.1; let x4 := x.2.2.2.2
  (2 * x0 ^ 2 - 2 * x1 * x4 - 2 * x2 * x3,
   -x0 * x1 - 2 * x2 * x4 + 4 * x3 ^ 2,
   -x0 * x2 + 2 * x1 ^ 2 - 2 * x3 * x4,
   -x0 * x3 - x1 * x2 + 4 * x4 ^ 2,
   -x0 * x4 - x1 * x3 + 2 * x2 ^ 2)

private def dVec (x : Z5) : Z5 :=
  let x0 := x.1; let x1 := x.2.1; let x2 := x.2.2.1; let x3 := x.2.2.2.1; let x4 := x.2.2.2.2
  (-2 * x1 * x4 + 2 * x2 * x3,
   x0 * x1 - 2 * x2 * x4,
   -x0 * x2 + 2 * x3 * x4,
   -x0 * x3 + x1 * x2,
   x0 * x4 - x1 * x3)

private def z5Adj4 (x : Z5) : Z5 :=
  z5Sub (z5Mul (cVec x) (cVec x)) (z5Scale 5 (z5Mul (dVec x) (dVec x)))

private theorem z5Mul_comm (x y : Z5) : z5Mul x y = z5Mul y x := by
  rcases x with ⟨a0, a1, a2, a3, a4⟩
  rcases y with ⟨b0, b1, b2, b3, b4⟩
  simp only [z5Mul, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

private theorem z5Mul_assoc (x y z : Z5) : z5Mul (z5Mul x y) z = z5Mul x (z5Mul y z) := by
  rcases x with ⟨a0, a1, a2, a3, a4⟩
  rcases y with ⟨b0, b1, b2, b3, b4⟩
  rcases z with ⟨c0, c1, c2, c3, c4⟩
  simp only [z5Mul, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

private theorem z5One_mul (x : Z5) : z5Mul z5One x = x := by
  rcases x with ⟨a0, a1, a2, a3, a4⟩
  simp only [z5Mul, z5One, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

private theorem z5Mul_one (x : Z5) : z5Mul x z5One = x := by
  rw [z5Mul_comm, z5One_mul]

private theorem z5Neg_mul (x y : Z5) : z5Mul (z5Neg x) y = z5Neg (z5Mul x y) := by
  rcases x with ⟨a0, a1, a2, a3, a4⟩
  rcases y with ⟨b0, b1, b2, b3, b4⟩
  simp only [z5Mul, z5Neg, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

private theorem z5Neg_neg (x : Z5) : z5Neg (z5Neg x) = x := by
  rcases x with ⟨a0, a1, a2, a3, a4⟩
  simp only [z5Neg, neg_neg]

private theorem z5Neg_mul_neg (x y : Z5) : z5Mul (z5Neg x) (z5Neg y) = z5Mul x y := by
  rw [z5Neg_mul, z5Mul_comm, z5Neg_mul, z5Neg_neg, z5Mul_comm]

private theorem z5Mul_four (a b c d : Z5) :
    z5Mul (z5Mul a b) (z5Mul c d) = z5Mul (z5Mul a c) (z5Mul b d) := by
  calc z5Mul (z5Mul a b) (z5Mul c d)
      = z5Mul a (z5Mul b (z5Mul c d)) := z5Mul_assoc a b (z5Mul c d)
    _ = z5Mul a (z5Mul (z5Mul b c) d) := by rw [← z5Mul_assoc b c d]
    _ = z5Mul a (z5Mul (z5Mul c b) d) := by rw [z5Mul_comm b c]
    _ = z5Mul a (z5Mul c (z5Mul b d)) := by rw [z5Mul_assoc c b d]
    _ = z5Mul (z5Mul a c) (z5Mul b d) := (z5Mul_assoc a c (z5Mul b d)).symm

private theorem e1_mul_inv : z5Mul e1 e1i = z5One := by decide
private theorem e2_mul_inv : z5Mul e2 e2i = z5One := by decide
private theorem u1_mul_inv : z5Mul u1 u1i = z5One := by decide
private theorem u2_mul_inv : z5Mul u2 u2i = z5One := by decide
private theorem u1_eq_e : u1 = z5Mul e1i (z5Mul e2 e2) := by decide
private theorem u1i_eq_e : u1i = z5Mul e1 (z5Mul e2i e2i) := by decide

private theorem z5ZPow_succ {x xi : Z5} (h : z5Mul x xi = z5One) (n : ℤ) :
    z5ZPow x xi (n + 1) = z5Mul (z5ZPow x xi n) x := by
  cases n with
  | ofNat k => rfl
  | negSucc k =>
    cases k with
    | zero =>
      change z5Pow x 0 = z5Mul (z5Mul z5One xi) x
      rw [z5One_mul, z5Mul_comm, h]; rfl
    | succ m =>
      change z5Pow xi (m + 1) = z5Mul (z5Mul (z5Pow xi (m + 1)) xi) x
      rw [z5Mul_assoc, z5Mul_comm xi x, h, z5Mul_one]

private theorem z5ZPow_sub_one {x xi : Z5} (h : z5Mul x xi = z5One) (n : ℤ) :
    z5ZPow x xi (n - 1) = z5Mul (z5ZPow x xi n) xi := by
  cases n with
  | ofNat k =>
    cases k with
    | zero =>
      change z5Pow xi 1 = z5Mul z5One xi
      rfl
    | succ m =>
      rw [show (Int.ofNat (m + 1) - 1 : ℤ) = Int.ofNat m by
        simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]]
      simp only [z5ZPow, z5Pow]
      rw [z5Mul_assoc, h, z5Mul_one]
  | negSucc k =>
    change z5Pow xi (k + 2) = z5Mul (z5Pow xi (k + 1)) xi
    rfl

private theorem z5ZPow_add_nat {x xi : Z5} (h : z5Mul x xi = z5One) (m : ℤ) (k : ℕ) :
    z5ZPow x xi (m + (k : ℤ)) = z5Mul (z5ZPow x xi m) (z5Pow x k) := by
  induction k with
  | zero => simp only [Nat.cast_zero, add_zero, z5Pow, z5Mul_one]
  | succ j ih =>
    rw [show m + ((j + 1 : ℕ) : ℤ) = (m + (j : ℤ)) + 1 by push_cast; ring,
      z5ZPow_succ h, ih, z5Pow, z5Mul_assoc]

private theorem z5ZPow_sub_nat {x xi : Z5} (h : z5Mul x xi = z5One) (m : ℤ) (k : ℕ) :
    z5ZPow x xi (m - (k : ℤ)) = z5Mul (z5ZPow x xi m) (z5Pow xi k) := by
  induction k with
  | zero => simp only [Nat.cast_zero, sub_zero, z5Pow, z5Mul_one]
  | succ j ih =>
    rw [show m - ((j + 1 : ℕ) : ℤ) = (m - (j : ℤ)) - 1 by push_cast; ring,
      z5ZPow_sub_one h, ih, z5Pow, z5Mul_assoc]

private theorem z5ZPow_add {x xi : Z5} (h : z5Mul x xi = z5One) (m n : ℤ) :
    z5ZPow x xi (m + n) = z5Mul (z5ZPow x xi m) (z5ZPow x xi n) := by
  cases n with
  | ofNat k => exact z5ZPow_add_nat h m k
  | negSucc k =>
    rw [show m + Int.negSucc k = m - ((k + 1 : ℕ) : ℤ) by rw [Int.negSucc_eq]; push_cast; ring]
    exact z5ZPow_sub_nat h m (k + 1)

private theorem z5ZPow_u1 (k : ℤ) :
    z5ZPow u1 u1i k = z5Mul (z5ZPow e1 e1i (-k)) (z5ZPow e2 e2i (2 * k)) := by
  have hpos : ∀ n : ℕ,
      z5Pow u1 n = z5Mul (z5ZPow e1 e1i (-(n : ℤ))) (z5ZPow e2 e2i (2 * (n : ℤ))) := by
    intro n
    induction n with
    | zero => decide
    | succ j ih =>
      rw [z5Pow, ih, u1_eq_e, Nat.cast_succ,
        show -((j : ℤ) + 1) = -(j : ℤ) - 1 by ring,
        show 2 * ((j : ℤ) + 1) = (2 * (j : ℤ) + 1) + 1 by ring,
        z5ZPow_sub_one e1_mul_inv, z5ZPow_succ e2_mul_inv, z5ZPow_succ e2_mul_inv]
      rw [z5Mul_four, ← z5Mul_assoc (z5ZPow e2 e2i (2 * (j : ℤ)))]
  have hneg : ∀ n : ℕ,
      z5Pow u1i n = z5Mul (z5ZPow e1 e1i (n : ℤ)) (z5ZPow e2 e2i (-(2 * (n : ℤ)))) := by
    intro n
    induction n with
    | zero => decide
    | succ j ih =>
      rw [z5Pow, ih, u1i_eq_e, Nat.cast_succ,
        show -(2 * ((j : ℤ) + 1)) = (-(2 * (j : ℤ)) - 1) - 1 by ring,
        z5ZPow_succ e1_mul_inv, z5ZPow_sub_one e2_mul_inv, z5ZPow_sub_one e2_mul_inv]
      rw [z5Mul_four, ← z5Mul_assoc (z5ZPow e2 e2i (-(2 * (j : ℤ))))]
  cases k with
  | ofNat n => exact hpos n
  | negSucc n =>
    change z5Pow u1i (n + 1) = _
    rw [show -(Int.negSucc n) = ((n + 1 : ℕ) : ℤ) by rw [Int.negSucc_eq]; push_cast; ring,
      show 2 * Int.negSucc n = -(2 * ((n + 1 : ℕ) : ℤ)) by rw [Int.negSucc_eq]; push_cast; ring]
    exact hneg (n + 1)

private theorem z5ZPow_u2 (k : ℤ) : z5ZPow u2 u2i k = z5ZPow e2 e2i (-k) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ m =>
      change z5Pow e2i (m + 1) = z5ZPow e2 e2i (Int.negSucc m)
      rfl
  | negSucc n =>
    change z5Pow e2 (n + 1) = z5ZPow e2 e2i (Int.ofNat (n + 1))
    rfl

private theorem z5Mul_adj4_0 (x : Z5) : (z5Mul x (z5Adj4 x)).1 = 4 * z5Norm x := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  simp only [z5Mul, z5Adj4, z5Sub, z5Scale, cVec, dVec, z5Norm]; ring

private theorem z5Mul_adj4_1 (x : Z5) : (z5Mul x (z5Adj4 x)).2.1 = 0 := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  simp only [z5Mul, z5Adj4, z5Sub, z5Scale, cVec, dVec]; ring

private theorem z5Mul_adj4_2 (x : Z5) : (z5Mul x (z5Adj4 x)).2.2.1 = 0 := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  simp only [z5Mul, z5Adj4, z5Sub, z5Scale, cVec, dVec]; ring

private theorem z5Mul_adj4_3 (x : Z5) : (z5Mul x (z5Adj4 x)).2.2.2.1 = 0 := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  simp only [z5Mul, z5Adj4, z5Sub, z5Scale, cVec, dVec]; ring

private theorem z5Mul_adj4_4 (x : Z5) : (z5Mul x (z5Adj4 x)).2.2.2.2 = 0 := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  simp only [z5Mul, z5Adj4, z5Sub, z5Scale, cVec, dVec]; ring

private theorem z5Mul_adj4 (x : Z5) : z5Mul x (z5Adj4 x) = (4 * z5Norm x, 0, 0, 0, 0) := by
  refine Prod.ext (z5Mul_adj4_0 x) (Prod.ext (z5Mul_adj4_1 x)
    (Prod.ext (z5Mul_adj4_2 x) (Prod.ext (z5Mul_adj4_3 x) (z5Mul_adj4_4 x))))

-- Real roots α = 2^(1/5) and r = √5 via intermediate_value_Icc (zero Real.rpow / Real.sqrt)
private theorem exists_alpha :
    ∃ a : ℝ, (287 / 250 : ℝ) < a ∧ a < (1149 / 1000 : ℝ) ∧ a ^ 5 = 2 := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 5) (Set.Icc (287 / 250) (1149 / 1000)) :=
    (continuous_pow 5).continuousOn
  have hmem : (2 : ℝ) ∈ Set.Icc ((287 / 250 : ℝ) ^ 5) ((1149 / 1000 : ℝ) ^ 5) := by
    constructor <;> norm_num
  obtain ⟨a, ⟨hlo, hhi⟩, ha5⟩ := intermediate_value_Icc (by norm_num) hcont hmem
  refine ⟨a, lt_of_le_of_ne hlo ?_, lt_of_le_of_ne hhi ?_, ha5⟩
  · intro h; rw [← h] at ha5; norm_num at ha5
  · intro h; rw [h] at ha5; norm_num at ha5

private theorem exists_sqrt5 :
    ∃ r : ℝ, (559 / 250 : ℝ) < r ∧ r < (2237 / 1000 : ℝ) ∧ r ^ 2 = 5 := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 2) (Set.Icc (559 / 250) (2237 / 1000)) :=
    (continuous_pow 2).continuousOn
  have hmem : (5 : ℝ) ∈ Set.Icc ((559 / 250 : ℝ) ^ 2) ((2237 / 1000 : ℝ) ^ 2) := by
    constructor <;> norm_num
  obtain ⟨r, ⟨hlo, hhi⟩, hr2⟩ := intermediate_value_Icc (by norm_num) hcont hmem
  refine ⟨r, lt_of_le_of_ne hlo ?_, lt_of_le_of_ne hhi ?_, hr2⟩
  · intro h; rw [← h] at hr2; norm_num at hr2
  · intro h; rw [h] at hr2; norm_num at hr2

-- Pure-ℝ Brahmagupta-Fibonacci embeddings
private noncomputable def S0 (a : ℝ) (x : Z5) : ℝ :=
  (x.1 : ℝ) + (x.2.1 : ℝ) * a + (x.2.2.1 : ℝ) * a ^ 2 +
    (x.2.2.2.1 : ℝ) * a ^ 3 + (x.2.2.2.2 : ℝ) * a ^ 4

private noncomputable def Aemb (a s : ℝ) (x : Z5) : ℝ :=
  (x.1 : ℝ) + ((s - 1) / 4) * ((x.2.1 : ℝ) * a + (x.2.2.2.2 : ℝ) * a ^ 4) +
    ((-s - 1) / 4) * ((x.2.2.1 : ℝ) * a ^ 2 + (x.2.2.2.1 : ℝ) * a ^ 3)

private noncomputable def Bemb (a s : ℝ) (x : Z5) : ℝ :=
  ((x.2.1 : ℝ) * a - (x.2.2.2.2 : ℝ) * a ^ 4) +
    ((s - 1) / 2) * ((x.2.2.1 : ℝ) * a ^ 2 - (x.2.2.2.1 : ℝ) * a ^ 3)

private noncomputable def Temb (a s : ℝ) (x : Z5) : ℝ :=
  (Aemb a s x) ^ 2 + ((5 + s) / 8) * (Bemb a s x) ^ 2

private theorem S0_one (a : ℝ) : S0 a z5One = 1 := by
  simp only [S0, z5One, Int.cast_one, Int.cast_zero]; ring

private theorem S0_neg (a : ℝ) (x : Z5) : S0 a (z5Neg x) = -S0 a x := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  simp only [S0, z5Neg, Int.cast_neg]; ring

private theorem S0_sub (a : ℝ) (x y : Z5) : S0 a (z5Sub x y) = S0 a x - S0 a y := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  rcases y with ⟨y0, y1, y2, y3, y4⟩
  simp only [S0, z5Sub, Int.cast_sub]; ring

private theorem S0_scale (a : ℝ) (c : ℤ) (x : Z5) : S0 a (z5Scale c x) = (c : ℝ) * S0 a x := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  simp only [S0, z5Scale, Int.cast_mul]; ring

private theorem S0_mul {a : ℝ} (ha5 : a ^ 5 = 2) (x y : Z5) :
    S0 a (z5Mul x y) = S0 a x * S0 a y := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  rcases y with ⟨y0, y1, y2, y3, y4⟩
  simp only [S0, z5Mul]; push_cast
  linear_combination
    -(((x1 : ℝ) * y4 + x2 * y3 + x3 * y2 + x4 * y1) +
      (x2 * y4 + x3 * y3 + x4 * y2) * a +
      (x3 * y4 + x4 * y3) * a ^ 2 + x4 * y4 * a ^ 3) * ha5

private theorem Temb_one (a s : ℝ) : Temb a s z5One = 1 := by
  simp only [Temb, Aemb, Bemb, z5One, Int.cast_one, Int.cast_zero]; ring

private theorem Temb_nonneg {a s : ℝ} (hs : -5 ≤ s) (x : Z5) : 0 ≤ Temb a s x := by
  dsimp only [Temb]
  have h1 : 0 ≤ (Aemb a s x) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (5 + s) / 8 := by linarith
  have h3 : 0 ≤ (Bemb a s x) ^ 2 := sq_nonneg _
  nlinarith

private theorem Aemb_mul {a s : ℝ} (ha5 : a ^ 5 = 2) (hs2 : s ^ 2 = 5) (x y : Z5) :
    Aemb a s (z5Mul x y) = Aemb a s x * Aemb a s y - ((5 + s) / 8) * Bemb a s x * Bemb a s y := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  rcases y with ⟨y0, y1, y2, y3, y4⟩
  simp only [Aemb, Bemb, z5Mul]; push_cast
  linear_combination
    (-(x1 : ℝ) * y4 - x2 * y3 - (1 / 4) * x2 * y4 * a * s + (1 / 4) * x2 * y4 * a - x3 * y2 -
      (1 / 4) * x3 * y3 * a * s + (1 / 4) * x3 * y3 * a + (1 / 4) * x3 * y4 * a ^ 2 * s +
      (1 / 4) * x3 * y4 * a ^ 2 - x4 * y1 - (1 / 4) * x4 * y2 * a * s + (1 / 4) * x4 * y2 * a +
      (1 / 4) * x4 * y3 * a ^ 2 * s + (1 / 4) * x4 * y3 * a ^ 2 + (1 / 4) * x4 * y4 * a ^ 3 * s +
      (1 / 4) * x4 * y4 * a ^ 3) * ha5 +
    (-(1 / 16) * (x1 : ℝ) * y1 * a ^ 2 + (1 / 8) * x1 * y2 * a ^ 3 - (1 / 16) * x1 * y4 * a ^ 5 +
      (1 / 8) * x2 * y1 * a ^ 3 + (1 / 32) * x2 * y2 * a ^ 4 * s + (1 / 32) * x2 * y2 * a ^ 4 -
      (1 / 32) * x2 * y3 * a ^ 5 * s - (5 / 32) * x2 * y3 * a ^ 5 -
      (1 / 32) * x3 * y2 * a ^ 5 * s - (5 / 32) * x3 * y2 * a ^ 5 +
      (1 / 32) * x3 * y3 * a ^ 6 * s + (1 / 32) * x3 * y3 * a ^ 6 +
      (1 / 8) * x3 * y4 * a ^ 7 - (1 / 16) * x4 * y1 * a ^ 5 + (1 / 8) * x4 * y3 * a ^ 7 -
      (1 / 16) * x4 * y4 * a ^ 8) * hs2

private theorem Bemb_mul {a s : ℝ} (ha5 : a ^ 5 = 2) (hs2 : s ^ 2 = 5) (x y : Z5) :
    Bemb a s (z5Mul x y) = Aemb a s x * Bemb a s y + Bemb a s x * Aemb a s y := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  rcases y with ⟨y0, y1, y2, y3, y4⟩
  simp only [Aemb, Bemb, z5Mul]; push_cast
  linear_combination
    (-(x2 : ℝ) * y4 * a - x3 * y3 * a - (1 / 2) * x3 * y4 * a ^ 2 * s +
      (1 / 2) * x3 * y4 * a ^ 2 - x4 * y2 * a - (1 / 2) * x4 * y3 * a ^ 2 * s +
      (1 / 2) * x4 * y3 * a ^ 2 + (1 / 2) * x4 * y4 * a ^ 3 * s -
      (1 / 2) * x4 * y4 * a ^ 3) * ha5 +
    (-(1 / 8) * (x1 : ℝ) * y2 * a ^ 3 + (1 / 8) * x1 * y3 * a ^ 4 - (1 / 8) * x2 * y1 * a ^ 3 +
      (1 / 4) * x2 * y2 * a ^ 4 - (1 / 8) * x2 * y4 * a ^ 6 + (1 / 8) * x3 * y1 * a ^ 4 -
      (1 / 4) * x3 * y3 * a ^ 6 + (1 / 8) * x3 * y4 * a ^ 7 - (1 / 8) * x4 * y2 * a ^ 6 +
      (1 / 8) * x4 * y3 * a ^ 7) * hs2

private theorem Temb_mul {a s : ℝ} (ha5 : a ^ 5 = 2) (hs2 : s ^ 2 = 5) (x y : Z5) :
    Temb a s (z5Mul x y) = Temb a s x * Temb a s y := by
  dsimp only [Temb]
  rw [Aemb_mul ha5 hs2, Bemb_mul ha5 hs2]
  ring

private theorem two_mul_Temb {a s : ℝ} (ha5 : a ^ 5 = 2) (hs2 : s ^ 2 = 5) (x : Z5) :
    2 * Temb a s x = S0 a (cVec x) + s * S0 a (dVec x) := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  simp only [Temb, Aemb, Bemb, S0, cVec, dVec]; push_cast
  linear_combination
    (-(x1 : ℝ) * x4 * s - x1 * x4 + x2 * x3 * s - x2 * x3 - x2 * x4 * a * s - x2 * x4 * a +
      2 * x3 ^ 2 * a + x3 * x4 * a ^ 2 * s - x3 * x4 * a ^ 2 + 2 * x4 ^ 2 * a ^ 3) * ha5 +
    ((1 / 8) * (x1 : ℝ) ^ 2 * a ^ 2 - (1 / 2) * x1 * x3 * a ^ 4 + (1 / 4) * x1 * x4 * a ^ 5 +
      (1 / 16) * x2 ^ 2 * a ^ 4 * s + (5 / 16) * x2 ^ 2 * a ^ 4 -
      (1 / 8) * x2 * x3 * a ^ 5 * s - (1 / 8) * x2 * x3 * a ^ 5 - (1 / 2) * x2 * x4 * a ^ 6 +
      (1 / 16) * x3 ^ 2 * a ^ 6 * s + (5 / 16) * x3 ^ 2 * a ^ 6 + (1 / 8) * x4 ^ 2 * a ^ 8) * hs2

private theorem parseval_id {a r : ℝ} (ha5 : a ^ 5 = 2) (hr2 : r ^ 2 = 5) (x : Z5) :
    (S0 a x) ^ 2 + 2 * Temb a r x + 2 * Temb a (-r) x =
      5 * ((x.1 : ℝ) ^ 2 + (x.2.1 : ℝ) ^ 2 * a ^ 2 + (x.2.2.1 : ℝ) ^ 2 * a ^ 4 +
        2 * (x.2.2.2.1 : ℝ) ^ 2 * a + 2 * (x.2.2.2.2 : ℝ) ^ 2 * a ^ 3) := by
  have h1 := two_mul_Temb ha5 hr2 x
  have h2 := two_mul_Temb ha5 (show (-r) ^ 2 = 5 by linear_combination hr2) x
  have hsq : (S0 a x) ^ 2 = S0 a (z5Mul x x) := by rw [sq, ← S0_mul ha5]
  rw [hsq, h1, h2]
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  simp only [S0, z5Mul, cVec, dVec]; push_cast; ring

private theorem norm_product {a r : ℝ} (ha5 : a ^ 5 = 2) (hr2 : r ^ 2 = 5) (x : Z5) :
    S0 a x * Temb a r x * Temb a (-r) x = (z5Norm x : ℝ) := by
  have h1 := two_mul_Temb ha5 hr2 x
  have h2 := two_mul_Temb ha5 (show (-r) ^ 2 = 5 by linear_combination hr2) x
  have h4t : 4 * (Temb a r x * Temb a (-r) x) = S0 a (z5Adj4 x) := by
    have hprod : (2 * Temb a r x) * (2 * Temb a (-r) x) =
        (S0 a (cVec x)) ^ 2 - r ^ 2 * (S0 a (dVec x)) ^ 2 := by rw [h1, h2]; ring
    rw [hr2] at hprod
    have hc : (S0 a (cVec x)) ^ 2 = S0 a (z5Mul (cVec x) (cVec x)) := by rw [sq, ← S0_mul ha5]
    have hd : (S0 a (dVec x)) ^ 2 = S0 a (z5Mul (dVec x) (dVec x)) := by rw [sq, ← S0_mul ha5]
    have hadj : S0 a (z5Adj4 x) =
        S0 a (z5Mul (cVec x) (cVec x)) - 5 * S0 a (z5Mul (dVec x) (dVec x)) := by
      dsimp only [z5Adj4]; rw [S0_sub, S0_scale]; norm_num
    linarith only [hprod, hc, hd, hadj]
  have h4all : 4 * (S0 a x * Temb a r x * Temb a (-r) x) = S0 a (z5Mul x (z5Adj4 x)) := by
    rw [S0_mul ha5, ← h4t]; ring
  rw [z5Mul_adj4] at h4all
  have hS_rhs : S0 a (4 * z5Norm x, 0, 0, 0, 0) = 4 * (z5Norm x : ℝ) := by
    simp only [S0, Int.cast_mul, Int.cast_ofNat, Int.cast_zero]; ring
  rw [hS_rhs] at h4all
  linarith only [h4all]

private theorem S0_pow {a : ℝ} (ha5 : a ^ 5 = 2) (x : Z5) (n : ℕ) :
    S0 a (z5Pow x n) = (S0 a x) ^ n := by
  induction n with
  | zero => simp only [z5Pow, pow_zero, S0_one]
  | succ k ih => rw [z5Pow, S0_mul ha5, ih, pow_succ]

private theorem S0_zpow {a : ℝ} (ha5 : a ^ 5 = 2) {x xi : Z5} (h : z5Mul x xi = z5One) (n : ℤ) :
    S0 a (z5ZPow x xi n) = (S0 a x) ^ n := by
  have hinv : S0 a xi = (S0 a x)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← S0_mul ha5, h, S0_one])
  cases n with
  | ofNat k => simp only [z5ZPow]; exact S0_pow ha5 x k
  | negSucc k => simp only [z5ZPow, zpow_negSucc]; rw [S0_pow ha5 xi (k + 1), hinv, inv_pow]

private theorem Temb_pow {a s : ℝ} (ha5 : a ^ 5 = 2) (hs2 : s ^ 2 = 5) (x : Z5) (n : ℕ) :
    Temb a s (z5Pow x n) = (Temb a s x) ^ n := by
  induction n with
  | zero => simp only [z5Pow, pow_zero, Temb_one]
  | succ k ih => rw [z5Pow, Temb_mul ha5 hs2, ih, pow_succ]

private theorem Temb_zpow {a s : ℝ} (ha5 : a ^ 5 = 2) (hs2 : s ^ 2 = 5)
    {x xi : Z5} (h : z5Mul x xi = z5One) (n : ℤ) :
    Temb a s (z5ZPow x xi n) = (Temb a s x) ^ n := by
  have hinv : Temb a s xi = (Temb a s x)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← Temb_mul ha5 hs2, h, Temb_one])
  cases n with
  | ofNat k => simp only [z5ZPow]; exact Temb_pow ha5 hs2 x k
  | negSucc k =>
    simp only [z5ZPow, zpow_negSucc]
    rw [Temb_pow ha5 hs2 xi (k + 1), hinv, inv_pow]

-- Rational enclosures for u1 and u2
private theorem alpha_pow_bounds {a : ℝ} (ha_lo : (287 / 250 : ℝ) < a) (ha_hi : a < 1149 / 1000) :
    (1317904 / 1000000 : ℝ) < a ^ 2 ∧ a ^ 2 < 1320201 / 1000000 ∧
    (1512953 / 1000000 : ℝ) < a ^ 3 ∧ a ^ 3 < 1516911 / 1000000 ∧
    (1736870 / 1000000 : ℝ) < a ^ 4 ∧ a ^ 4 < 1742931 / 1000000 := by
  have h2l : (1317904 / 1000000 : ℝ) < a ^ 2 := by nlinarith
  have h2h : a ^ 2 < 1320201 / 1000000 := by nlinarith
  have h3l : (1512953 / 1000000 : ℝ) < a ^ 3 := by
    rw [show a ^ 3 = a * a ^ 2 by ring]; nlinarith
  have h3h : a ^ 3 < 1516911 / 1000000 := by
    rw [show a ^ 3 = a * a ^ 2 by ring]; nlinarith
  have h4l : (1736870 / 1000000 : ℝ) < a ^ 4 := by
    rw [show a ^ 4 = (a ^ 2) ^ 2 by ring]; nlinarith
  have h4h : a ^ 4 < 1742931 / 1000000 := by
    rw [show a ^ 4 = (a ^ 2) ^ 2 by ring]; nlinarith
  exact ⟨h2l, h2h, h3l, h3h, h4l, h4h⟩

private theorem u1_S0_bounds {a : ℝ} (ha_lo : (287 / 250 : ℝ) < a) (ha_hi : a < 1149 / 1000) :
    (537 / 1000 : ℝ) < S0 a u1 ∧ S0 a u1 < 551 / 1000 := by
  obtain ⟨h2l, h2h, h3l, h3h, h4l, h4h⟩ := alpha_pow_bounds ha_lo ha_hi
  simp only [S0, u1, Int.cast_neg, Int.cast_one, Int.cast_zero]
  constructor <;> linarith only [h2l, h2h, h3l, h3h, h4l, h4h]

private theorem u1_T1_bounds {a r : ℝ}
    (ha_lo : (287 / 250 : ℝ) < a) (ha_hi : a < 1149 / 1000)
    (hr_lo : (559 / 250 : ℝ) < r) (hr_hi : r < 2237 / 1000) :
    (899 / 10000 : ℝ) < Temb a r u1 ∧ Temb a r u1 < 952 / 10000 := by
  obtain ⟨h2l, h2h, h3l, h3h, h4l, h4h⟩ := alpha_pow_bounds ha_lo ha_hi
  have hd_l : (1317904 / 1000000 - 1516911 / 1000000 : ℝ) < a ^ 2 - a ^ 3 := by linarith only [h2l, h3h]
  have hd_h : a ^ 2 - a ^ 3 < 1320201 / 1000000 - 1512953 / 1000000 := by linarith only [h2h, h3l]
  have hs_l : (1317904 / 1000000 + 1512953 / 1000000 : ℝ) < a ^ 2 + a ^ 3 := by linarith only [h2l, h3l]
  have hs_h : a ^ 2 + a ^ 3 < 1320201 / 1000000 + 1516911 / 1000000 := by linarith only [h2h, h3h]
  have hA1 : (-308 / 1000 : ℝ) < Aemb a r u1 ∧ Aemb a r u1 < -2999 / 10000 := by
    have hEq : Aemb a r u1 = -1 + ((r - 1) / 4) * a ^ 4 + ((-r - 1) / 4) * (a ^ 2 - a ^ 3) := by
      simp only [Aemb, u1, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
    rw [hEq]; constructor <;> nlinarith only [hr_lo, hr_hi, h4l, h4h, hd_l, hd_h]
  have hB1 : (6 / 1000 : ℝ) < Bemb a r u1 ∧ Bemb a r u1 < 18 / 1000 := by
    have hEq : Bemb a r u1 = -a ^ 4 + ((r - 1) / 2) * (a ^ 2 + a ^ 3) := by
      simp only [Bemb, u1, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
    rw [hEq]; constructor <;> nlinarith only [hr_lo, hr_hi, h4l, h4h, hs_l, hs_h]
  dsimp only [Temb]
  have hAsq_l : (-2999 / 10000 : ℝ) ^ 2 < (Aemb a r u1) ^ 2 := by nlinarith only [hA1.1, hA1.2]
  have hAsq_h : (Aemb a r u1) ^ 2 < (-308 / 1000 : ℝ) ^ 2 := by nlinarith only [hA1.1, hA1.2]
  have hBsq_l : (6 / 1000 : ℝ) ^ 2 < (Bemb a r u1) ^ 2 := by nlinarith only [hB1.1, hB1.2]
  have hBsq_h : (Bemb a r u1) ^ 2 < (18 / 1000 : ℝ) ^ 2 := by nlinarith only [hB1.1, hB1.2]
  constructor
  · nlinarith only [hr_lo, hAsq_l, hBsq_l]
  · nlinarith only [hr_hi, hAsq_h, hBsq_h]

private theorem u1_T2_bounds {a r : ℝ}
    (ha_lo : (287 / 250 : ℝ) < a) (ha_hi : a < 1149 / 1000)
    (hr_lo : (559 / 250 : ℝ) < r) (hr_hi : r < 2237 / 1000) :
    (1985 / 100 : ℝ) < Temb a (-r) u1 ∧ Temb a (-r) u1 < 1999 / 100 := by
  obtain ⟨h2l, h2h, h3l, h3h, h4l, h4h⟩ := alpha_pow_bounds ha_lo ha_hi
  have hd_l : (1317904 / 1000000 - 1516911 / 1000000 : ℝ) < a ^ 2 - a ^ 3 := by linarith only [h2l, h3h]
  have hd_h : a ^ 2 - a ^ 3 < 1320201 / 1000000 - 1512953 / 1000000 := by linarith only [h2h, h3l]
  have hs_l : (1317904 / 1000000 + 1512953 / 1000000 : ℝ) < a ^ 2 + a ^ 3 := by linarith only [h2l, h3l]
  have hs_h : a ^ 2 + a ^ 3 < 1320201 / 1000000 + 1516911 / 1000000 := by linarith only [h2h, h3h]
  have hA2 : (-2473 / 1000 : ℝ) < Aemb a (-r) u1 ∧ Aemb a (-r) u1 < -2464 / 1000 := by
    have hEq : Aemb a (-r) u1 = -1 + ((-r - 1) / 4) * a ^ 4 + ((r - 1) / 4) * (a ^ 2 - a ^ 3) := by
      simp only [Aemb, u1, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
    rw [hEq]; constructor <;> nlinarith only [hr_lo, hr_hi, h4l, h4h, hd_l, hd_h]
  have hB2 : (-6336 / 1000 : ℝ) < Bemb a (-r) u1 ∧ Bemb a (-r) u1 < -6317 / 1000 := by
    have hEq : Bemb a (-r) u1 = -a ^ 4 + ((-r - 1) / 2) * (a ^ 2 + a ^ 3) := by
      simp only [Bemb, u1, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
    rw [hEq]; constructor <;> nlinarith only [hr_lo, hr_hi, h4l, h4h, hs_l, hs_h]
  dsimp only [Temb]
  have hAsq_l : (-2464 / 1000 : ℝ) ^ 2 < (Aemb a (-r) u1) ^ 2 := by nlinarith only [hA2.1, hA2.2]
  have hAsq_h : (Aemb a (-r) u1) ^ 2 < (-2473 / 1000 : ℝ) ^ 2 := by nlinarith only [hA2.1, hA2.2]
  have hBsq_l : (-6317 / 1000 : ℝ) ^ 2 < (Bemb a (-r) u1) ^ 2 := by nlinarith only [hB2.1, hB2.2]
  have hBsq_h : (Bemb a (-r) u1) ^ 2 < (-6336 / 1000 : ℝ) ^ 2 := by nlinarith only [hB2.1, hB2.2]
  constructor
  · nlinarith only [hr_hi, hAsq_l, hBsq_l]
  · nlinarith only [hr_lo, hAsq_h, hBsq_h]

private theorem u2_S0_bounds {a : ℝ} (ha_lo : (287 / 250 : ℝ) < a) (ha_hi : a < 1149 / 1000) :
    (6715 / 1000 : ℝ) < S0 a u2 ∧ S0 a u2 < 6730 / 1000 := by
  obtain ⟨h2l, h2h, h3l, h3h, h4l, h4h⟩ := alpha_pow_bounds ha_lo ha_hi
  simp only [S0, u2, Int.cast_one]
  constructor <;> linarith only [ha_lo, ha_hi, h2l, h2h, h3l, h3h, h4l, h4h]

private theorem u2_T1_bounds {a r : ℝ}
    (ha_lo : (287 / 250 : ℝ) < a) (ha_hi : a < 1149 / 1000)
    (hr_lo : (559 / 250 : ℝ) < r) (hr_hi : r < 2237 / 1000) :
    (606 / 1000 : ℝ) < Temb a r u2 ∧ Temb a r u2 < 632 / 1000 := by
  obtain ⟨h2l, h2h, h3l, h3h, h4l, h4h⟩ := alpha_pow_bounds ha_lo ha_hi
  have h14_l : (287 / 250 + 1736870 / 1000000 : ℝ) < a + a ^ 4 := by linarith only [ha_lo, h4l]
  have h14_h : a + a ^ 4 < 1149 / 1000 + 1742931 / 1000000 := by linarith only [ha_hi, h4h]
  have h23_l : (1317904 / 1000000 + 1512953 / 1000000 : ℝ) < a ^ 2 + a ^ 3 := by linarith only [h2l, h3l]
  have h23_h : a ^ 2 + a ^ 3 < 1320201 / 1000000 + 1516911 / 1000000 := by linarith only [h2h, h3h]
  have hd_l : (1317904 / 1000000 - 1516911 / 1000000 : ℝ) < a ^ 2 - a ^ 3 := by linarith only [h2l, h3h]
  have hd_h : a ^ 2 - a ^ 3 < 1320201 / 1000000 - 1512953 / 1000000 := by linarith only [h2h, h3l]
  have hA1 : (-405 / 1000 : ℝ) < Aemb a r u2 ∧ Aemb a r u2 < -395 / 1000 := by
    have hEq : Aemb a r u2 = 1 + ((r - 1) / 4) * (a + a ^ 4) + ((-r - 1) / 4) * (a ^ 2 + a ^ 3) := by
      simp only [Aemb, u2, Int.cast_one]; ring
    rw [hEq]; constructor <;> nlinarith only [hr_lo, hr_hi, h14_l, h14_h, h23_l, h23_h]
  have hB1 : (-719 / 1000 : ℝ) < Bemb a r u2 ∧ Bemb a r u2 < -706 / 1000 := by
    have hEq : Bemb a r u2 = (a - a ^ 4) + ((r - 1) / 2) * (a ^ 2 - a ^ 3) := by
      simp only [Bemb, u2, Int.cast_one]; ring
    rw [hEq]; constructor <;> nlinarith only [ha_lo, ha_hi, h4l, h4h, hr_lo, hr_hi, hd_l, hd_h]
  dsimp only [Temb]
  have hAsq_l : (-395 / 1000 : ℝ) ^ 2 < (Aemb a r u2) ^ 2 := by nlinarith only [hA1.1, hA1.2]
  have hAsq_h : (Aemb a r u2) ^ 2 < (-405 / 1000 : ℝ) ^ 2 := by nlinarith only [hA1.1, hA1.2]
  have hBsq_l : (-706 / 1000 : ℝ) ^ 2 < (Bemb a r u2) ^ 2 := by nlinarith only [hB1.1, hB1.2]
  have hBsq_h : (Bemb a r u2) ^ 2 < (-719 / 1000 : ℝ) ^ 2 := by nlinarith only [hB1.1, hB1.2]
  constructor
  · nlinarith only [hr_lo, hAsq_l, hBsq_l]
  · nlinarith only [hr_hi, hAsq_h, hBsq_h]

private theorem u2_T2_bounds {a r : ℝ}
    (ha_lo : (287 / 250 : ℝ) < a) (ha_hi : a < 1149 / 1000)
    (hr_lo : (559 / 250 : ℝ) < r) (hr_hi : r < 2237 / 1000) :
    (232 / 1000 : ℝ) < Temb a (-r) u2 ∧ Temb a (-r) u2 < 246 / 1000 := by
  obtain ⟨h2l, h2h, h3l, h3h, h4l, h4h⟩ := alpha_pow_bounds ha_lo ha_hi
  have h14_l : (287 / 250 + 1736870 / 1000000 : ℝ) < a + a ^ 4 := by linarith only [ha_lo, h4l]
  have h14_h : a + a ^ 4 < 1149 / 1000 + 1742931 / 1000000 := by linarith only [ha_hi, h4h]
  have h23_l : (1317904 / 1000000 + 1512953 / 1000000 : ℝ) < a ^ 2 + a ^ 3 := by linarith only [h2l, h3l]
  have h23_h : a ^ 2 + a ^ 3 < 1320201 / 1000000 + 1516911 / 1000000 := by linarith only [h2h, h3h]
  have hd_l : (1317904 / 1000000 - 1516911 / 1000000 : ℝ) < a ^ 2 - a ^ 3 := by linarith only [h2l, h3h]
  have hd_h : a ^ 2 - a ^ 3 < 1320201 / 1000000 - 1512953 / 1000000 := by linarith only [h2h, h3l]
  have hA2 : (-466 / 1000 : ℝ) < Aemb a (-r) u2 ∧ Aemb a (-r) u2 < -456 / 1000 := by
    have hEq : Aemb a (-r) u2 = 1 + ((-r - 1) / 4) * (a + a ^ 4) + ((r - 1) / 4) * (a ^ 2 + a ^ 3) := by
      simp only [Aemb, u2, Int.cast_one]; ring
    rw [hEq]; constructor <;> nlinarith only [hr_lo, hr_hi, h14_l, h14_h, h23_l, h23_h]
  have hB2 : (-284 / 1000 : ℝ) < Bemb a (-r) u2 ∧ Bemb a (-r) u2 < -265 / 1000 := by
    have hEq : Bemb a (-r) u2 = (a - a ^ 4) + ((-r - 1) / 2) * (a ^ 2 - a ^ 3) := by
      simp only [Bemb, u2, Int.cast_one]; ring
    rw [hEq]; constructor <;> nlinarith only [ha_lo, ha_hi, h4l, h4h, hr_lo, hr_hi, hd_l, hd_h]
  dsimp only [Temb]
  have hAsq_l : (-456 / 1000 : ℝ) ^ 2 < (Aemb a (-r) u2) ^ 2 := by nlinarith only [hA2.1, hA2.2]
  have hAsq_h : (Aemb a (-r) u2) ^ 2 < (-466 / 1000 : ℝ) ^ 2 := by nlinarith only [hA2.1, hA2.2]
  have hBsq_l : (-265 / 1000 : ℝ) ^ 2 < (Bemb a (-r) u2) ^ 2 := by nlinarith only [hB2.1, hB2.2]
  have hBsq_h : (Bemb a (-r) u2) ^ 2 < (-284 / 1000 : ℝ) ^ 2 := by nlinarith only [hB2.1, hB2.2]
  constructor
  · nlinarith only [hr_hi, hAsq_l, hBsq_l]
  · nlinarith only [hr_lo, hAsq_h, hBsq_h]

-- Bilinear 2-point convexOn_exp helpers (zero Real.rpow / zero Real.exp approximations)
private theorem exp_combo_le {x y p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    Real.exp (p * x + q * y) ≤ p * Real.exp x + q * Real.exp y := by
  have h := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y) hp hq hpq
  simpa only [smul_eq_mul] using h

private theorem exp_bilinear_le {L1 L2 t1 t2 : ℝ}
    (ht1 : -1 / 2 ≤ t1 ∧ t1 ≤ 1 / 2) (ht2 : -1 / 2 ≤ t2 ∧ t2 ≤ 1 / 2) :
    Real.exp (t1 * L1 + t2 * L2) ≤
      (1 / 2 - t1) * (1 / 2 - t2) * Real.exp ((-1 / 2) * L1 + (-1 / 2) * L2) +
      (1 / 2 - t1) * (1 / 2 + t2) * Real.exp ((-1 / 2) * L1 + (1 / 2) * L2) +
      (1 / 2 + t1) * (1 / 2 - t2) * Real.exp ((1 / 2) * L1 + (-1 / 2) * L2) +
      (1 / 2 + t1) * (1 / 2 + t2) * Real.exp ((1 / 2) * L1 + (1 / 2) * L2) := by
  have hp1 : 0 ≤ 1 / 2 - t1 := by linarith
  have hq1 : 0 ≤ 1 / 2 + t1 := by linarith
  have hpq1 : (1 / 2 - t1) + (1 / 2 + t1) = 1 := by ring
  have hp2 : 0 ≤ 1 / 2 - t2 := by linarith
  have hq2 : 0 ≤ 1 / 2 + t2 := by linarith
  have hpq2 : (1 / 2 - t2) + (1 / 2 + t2) = 1 := by ring
  have hstep1 : Real.exp (t1 * L1 + t2 * L2) ≤
      (1 / 2 - t1) * Real.exp ((-1 / 2) * L1 + t2 * L2) +
      (1 / 2 + t1) * Real.exp ((1 / 2) * L1 + t2 * L2) := by
    have heq : t1 * L1 + t2 * L2 =
        (1 / 2 - t1) * ((-1 / 2) * L1 + t2 * L2) + (1 / 2 + t1) * ((1 / 2) * L1 + t2 * L2) := by ring
    rw [heq]; exact exp_combo_le hp1 hq1 hpq1
  have hstep2a : Real.exp ((-1 / 2) * L1 + t2 * L2) ≤
      (1 / 2 - t2) * Real.exp ((-1 / 2) * L1 + (-1 / 2) * L2) +
      (1 / 2 + t2) * Real.exp ((-1 / 2) * L1 + (1 / 2) * L2) := by
    have heq : (-1 / 2) * L1 + t2 * L2 =
        (1 / 2 - t2) * ((-1 / 2) * L1 + (-1 / 2) * L2) +
        (1 / 2 + t2) * ((-1 / 2) * L1 + (1 / 2) * L2) := by ring
    rw [heq]; exact exp_combo_le hp2 hq2 hpq2
  have hstep2b : Real.exp ((1 / 2) * L1 + t2 * L2) ≤
      (1 / 2 - t2) * Real.exp ((1 / 2) * L1 + (-1 / 2) * L2) +
      (1 / 2 + t2) * Real.exp ((1 / 2) * L1 + (1 / 2) * L2) := by
    have heq : (1 / 2) * L1 + t2 * L2 =
        (1 / 2 - t2) * ((1 / 2) * L1 + (-1 / 2) * L2) +
        (1 / 2 + t2) * ((1 / 2) * L1 + (1 / 2) * L2) := by ring
    rw [heq]; exact exp_combo_le hp2 hq2 hpq2
  nlinarith

private theorem exp_half_mm_lt {X Y q : ℝ} (hX : 0 < X) (hY : 0 < Y) (hq : 0 < q)
    (h : 1 < q ^ 2 * (X * Y)) :
    Real.exp ((-1 / 2) * Real.log X + (-1 / 2) * Real.log Y) < q := by
  have he : 0 < Real.exp ((-1 / 2) * Real.log X + (-1 / 2) * Real.log Y) := Real.exp_pos _
  have hsq : (Real.exp ((-1 / 2) * Real.log X + (-1 / 2) * Real.log Y)) ^ 2 * (X * Y) = 1 := by
    rw [sq, ← Real.exp_add,
      show ((-1 / 2) * Real.log X + (-1 / 2) * Real.log Y) +
        ((-1 / 2) * Real.log X + (-1 / 2) * Real.log Y) = -Real.log X + -Real.log Y by ring,
      Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hX, Real.exp_log hY]
    field_simp [hX.ne', hY.ne']
  have hsq_lt : (Real.exp ((-1 / 2) * Real.log X + (-1 / 2) * Real.log Y)) ^ 2 < q ^ 2 :=
    lt_of_mul_lt_mul_right (by linarith only [hsq, h]) (mul_pos hX hY).le
  nlinarith only [he, hq, hsq_lt]

private theorem exp_half_mp_lt {X Y q : ℝ} (hX : 0 < X) (hY : 0 < Y) (hq : 0 < q)
    (h : Y < q ^ 2 * X) :
    Real.exp ((-1 / 2) * Real.log X + (1 / 2) * Real.log Y) < q := by
  have he : 0 < Real.exp ((-1 / 2) * Real.log X + (1 / 2) * Real.log Y) := Real.exp_pos _
  have hsq : (Real.exp ((-1 / 2) * Real.log X + (1 / 2) * Real.log Y)) ^ 2 * X = Y := by
    rw [sq, ← Real.exp_add,
      show ((-1 / 2) * Real.log X + (1 / 2) * Real.log Y) +
        ((-1 / 2) * Real.log X + (1 / 2) * Real.log Y) = -Real.log X + Real.log Y by ring,
      Real.exp_add, Real.exp_neg, Real.exp_log hX, Real.exp_log hY]
    field_simp [hX.ne']
  have hsq_lt : (Real.exp ((-1 / 2) * Real.log X + (1 / 2) * Real.log Y)) ^ 2 < q ^ 2 :=
    lt_of_mul_lt_mul_right (by linarith only [hsq, h]) hX.le
  nlinarith only [he, hq, hsq_lt]

private theorem exp_half_pm_lt {X Y q : ℝ} (hX : 0 < X) (hY : 0 < Y) (hq : 0 < q)
    (h : X < q ^ 2 * Y) :
    Real.exp ((1 / 2) * Real.log X + (-1 / 2) * Real.log Y) < q := by
  have he : 0 < Real.exp ((1 / 2) * Real.log X + (-1 / 2) * Real.log Y) := Real.exp_pos _
  have hsq : (Real.exp ((1 / 2) * Real.log X + (-1 / 2) * Real.log Y)) ^ 2 * Y = X := by
    rw [sq, ← Real.exp_add,
      show ((1 / 2) * Real.log X + (-1 / 2) * Real.log Y) +
        ((1 / 2) * Real.log X + (-1 / 2) * Real.log Y) = Real.log X + -Real.log Y by ring,
      Real.exp_add, Real.exp_neg, Real.exp_log hX, Real.exp_log hY]
    field_simp [hY.ne']
  have hsq_lt : (Real.exp ((1 / 2) * Real.log X + (-1 / 2) * Real.log Y)) ^ 2 < q ^ 2 :=
    lt_of_mul_lt_mul_right (by linarith only [hsq, h]) hY.le
  nlinarith only [he, hq, hsq_lt]

private theorem exp_half_pp_lt {X Y q : ℝ} (hX : 0 < X) (hY : 0 < Y) (hq : 0 < q)
    (h : X * Y < q ^ 2) :
    Real.exp ((1 / 2) * Real.log X + (1 / 2) * Real.log Y) < q := by
  have he : 0 < Real.exp ((1 / 2) * Real.log X + (1 / 2) * Real.log Y) := Real.exp_pos _
  have hsq : (Real.exp ((1 / 2) * Real.log X + (1 / 2) * Real.log Y)) ^ 2 = X * Y := by
    rw [sq, ← Real.exp_add,
      show ((1 / 2) * Real.log X + (1 / 2) * Real.log Y) +
        ((1 / 2) * Real.log X + (1 / 2) * Real.log Y) = Real.log X + Real.log Y by ring,
      Real.exp_add, Real.exp_log hX, Real.exp_log hY]
  nlinarith only [he, hq, hsq, h]

private theorem four_corners_le_198 {S1 T11 T21 S2 T12 T22 : ℝ}
    (hS1 : (537 / 1000 : ℝ) < S1 ∧ S1 < 551 / 1000)
    (hT11 : (899 / 10000 : ℝ) < T11 ∧ T11 < 952 / 10000)
    (hT21 : (1985 / 100 : ℝ) < T21 ∧ T21 < 1999 / 100)
    (hS2 : (6715 / 1000 : ℝ) < S2 ∧ S2 < 6730 / 1000)
    (hT12 : (606 / 1000 : ℝ) < T12 ∧ T12 < 632 / 1000)
    (hT22 : (232 / 1000 : ℝ) < T22 ∧ T22 < 246 / 1000) :
    (Real.exp ((-1 / 2) * (2 * Real.log S1) + (-1 / 2) * (2 * Real.log S2)) +
      2 * Real.exp ((-1 / 2) * Real.log T11 + (-1 / 2) * Real.log T12) +
      2 * Real.exp ((-1 / 2) * Real.log T21 + (-1 / 2) * Real.log T22) ≤ 198 / 10) ∧
    (Real.exp ((-1 / 2) * (2 * Real.log S1) + (1 / 2) * (2 * Real.log S2)) +
      2 * Real.exp ((-1 / 2) * Real.log T11 + (1 / 2) * Real.log T12) +
      2 * Real.exp ((-1 / 2) * Real.log T21 + (1 / 2) * Real.log T22) ≤ 198 / 10) ∧
    (Real.exp ((1 / 2) * (2 * Real.log S1) + (-1 / 2) * (2 * Real.log S2)) +
      2 * Real.exp ((1 / 2) * Real.log T11 + (-1 / 2) * Real.log T12) +
      2 * Real.exp ((1 / 2) * Real.log T21 + (-1 / 2) * Real.log T22) ≤ 198 / 10) ∧
    (Real.exp ((1 / 2) * (2 * Real.log S1) + (1 / 2) * (2 * Real.log S2)) +
      2 * Real.exp ((1 / 2) * Real.log T11 + (1 / 2) * Real.log T12) +
      2 * Real.exp ((1 / 2) * Real.log T21 + (1 / 2) * Real.log T22) ≤ 198 / 10) := by
  have hS1p : 0 < S1 := by linarith [hS1.1]
  have hT11p : 0 < T11 := by linarith [hT11.1]
  have hT21p : 0 < T21 := by linarith [hT21.1]
  have hS2p : 0 < S2 := by linarith [hS2.1]
  have hT12p : 0 < T12 := by linarith [hT12.1]
  have hT22p : 0 < T22 := by linarith [hT22.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hS : Real.exp ((-1 / 2) * (2 * Real.log S1) + (-1 / 2) * (2 * Real.log S2)) < 3 / 10 := by
      have heq : Real.exp ((-1 / 2) * (2 * Real.log S1) + (-1 / 2) * (2 * Real.log S2)) * (S1 * S2) = 1 := by
        rw [show (-1 / 2) * (2 * Real.log S1) + (-1 / 2) * (2 * Real.log S2) =
          -Real.log S1 + -Real.log S2 by ring,
          Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hS1p, Real.exp_log hS2p]
        field_simp [hS1p.ne', hS2p.ne']
      have hprod : (537 / 1000 : ℝ) * (6715 / 1000) < S1 * S2 := by nlinarith only [hS1.1, hS2.1]
      exact lt_of_mul_lt_mul_right (by linarith only [heq, hprod]) (mul_pos hS1p hS2p).le
    have h1 := exp_half_mm_lt hT11p hT12p (by norm_num : (0 : ℝ) < 45 / 10)
      (by have : (899 / 10000 : ℝ) * (606 / 1000) < T11 * T12 := by nlinarith only [hT11.1, hT12.1]
          linarith only [this])
    have h2 := exp_half_mm_lt hT21p hT22p (by norm_num : (0 : ℝ) < 5 / 10)
      (by have : (1985 / 100 : ℝ) * (232 / 1000) < T21 * T22 := by nlinarith only [hT21.1, hT22.1]
          linarith only [this])
    linarith only [hS, h1, h2]
  · have hS : Real.exp ((-1 / 2) * (2 * Real.log S1) + (1 / 2) * (2 * Real.log S2)) < 126 / 10 := by
      have heq : Real.exp ((-1 / 2) * (2 * Real.log S1) + (1 / 2) * (2 * Real.log S2)) * S1 = S2 := by
        rw [show (-1 / 2) * (2 * Real.log S1) + (1 / 2) * (2 * Real.log S2) =
          -Real.log S1 + Real.log S2 by ring,
          Real.exp_add, Real.exp_neg, Real.exp_log hS1p, Real.exp_log hS2p]
        field_simp [hS1p.ne']
      exact lt_of_mul_lt_mul_right (by linarith only [heq, hS1.1, hS2.2]) hS1p.le
    have h1 := exp_half_mp_lt hT11p hT12p (by norm_num : (0 : ℝ) < 27 / 10)
      (by linarith only [hT11.1, hT12.2])
    have h2 := exp_half_mp_lt hT21p hT22p (by norm_num : (0 : ℝ) < 2 / 10)
      (by linarith only [hT21.1, hT22.2])
    linarith only [hS, h1, h2]
  · have hS : Real.exp ((1 / 2) * (2 * Real.log S1) + (-1 / 2) * (2 * Real.log S2)) < 1 / 10 := by
      have heq : Real.exp ((1 / 2) * (2 * Real.log S1) + (-1 / 2) * (2 * Real.log S2)) * S2 = S1 := by
        rw [show (1 / 2) * (2 * Real.log S1) + (-1 / 2) * (2 * Real.log S2) =
          Real.log S1 + -Real.log S2 by ring,
          Real.exp_add, Real.exp_neg, Real.exp_log hS1p, Real.exp_log hS2p]
        field_simp [hS2p.ne']
      exact lt_of_mul_lt_mul_right (by linarith only [heq, hS1.2, hS2.1]) hS2p.le
    have h1 := exp_half_pm_lt hT11p hT12p (by norm_num : (0 : ℝ) < 4 / 10)
      (by linarith only [hT11.2, hT12.1])
    have h2 := exp_half_pm_lt hT21p hT22p (by norm_num : (0 : ℝ) < 93 / 10)
      (by linarith only [hT21.2, hT22.1])
    linarith only [hS, h1, h2]
  · have hS : Real.exp ((1 / 2) * (2 * Real.log S1) + (1 / 2) * (2 * Real.log S2)) < 38 / 10 := by
      have heq : Real.exp ((1 / 2) * (2 * Real.log S1) + (1 / 2) * (2 * Real.log S2)) = S1 * S2 := by
        rw [show (1 / 2) * (2 * Real.log S1) + (1 / 2) * (2 * Real.log S2) =
          Real.log S1 + Real.log S2 by ring,
          Real.exp_add, Real.exp_log hS1p, Real.exp_log hS2p]
      rw [heq]; nlinarith only [hS1.1, hS1.2, hS2.1, hS2.2]
    have h1 := exp_half_pp_lt hT11p hT12p (by norm_num : (0 : ℝ) < 3 / 10)
      (by nlinarith only [hT11.1, hT11.2, hT12.1, hT12.2])
    have h2 := exp_half_pp_lt hT21p hT22p (by norm_num : (0 : ℝ) < 23 / 10)
      (by nlinarith only [hT21.1, hT21.2, hT22.1, hT22.2])
    linarith only [hS, h1, h2]

private theorem bilinear_sum_lt_20 {S1 T11 T21 S2 T12 T22 t1 t2 : ℝ}
    (hS1 : (537 / 1000 : ℝ) < S1 ∧ S1 < 551 / 1000)
    (hT11 : (899 / 10000 : ℝ) < T11 ∧ T11 < 952 / 10000)
    (hT21 : (1985 / 100 : ℝ) < T21 ∧ T21 < 1999 / 100)
    (hS2 : (6715 / 1000 : ℝ) < S2 ∧ S2 < 6730 / 1000)
    (hT12 : (606 / 1000 : ℝ) < T12 ∧ T12 < 632 / 1000)
    (hT22 : (232 / 1000 : ℝ) < T22 ∧ T22 < 246 / 1000)
    (ht1 : -1 / 2 ≤ t1 ∧ t1 ≤ 1 / 2) (ht2 : -1 / 2 ≤ t2 ∧ t2 ≤ 1 / 2) :
    Real.exp (t1 * (2 * Real.log S1) + t2 * (2 * Real.log S2)) +
      2 * Real.exp (t1 * Real.log T11 + t2 * Real.log T12) +
      2 * Real.exp (t1 * Real.log T21 + t2 * Real.log T22) < 20 := by
  have hbS := exp_bilinear_le (L1 := 2 * Real.log S1) (L2 := 2 * Real.log S2) ht1 ht2
  have hb1 := exp_bilinear_le (L1 := Real.log T11) (L2 := Real.log T12) ht1 ht2
  have hb2 := exp_bilinear_le (L1 := Real.log T21) (L2 := Real.log T22) ht1 ht2
  obtain ⟨hc_mm, hc_mp, hc_pm, hc_pp⟩ := four_corners_le_198 hS1 hT11 hT21 hS2 hT12 hT22
  have hw_mm : 0 ≤ (1 / 2 - t1) * (1 / 2 - t2) := by nlinarith only [ht1.2, ht2.2]
  have hw_mp : 0 ≤ (1 / 2 - t1) * (1 / 2 + t2) := by nlinarith only [ht1.2, ht2.1]
  have hw_pm : 0 ≤ (1 / 2 + t1) * (1 / 2 - t2) := by nlinarith only [ht1.1, ht2.2]
  have hw_pp : 0 ≤ (1 / 2 + t1) * (1 / 2 + t2) := by nlinarith only [ht1.1, ht2.1]
  have hm1 := mul_le_mul_of_nonneg_left hc_mm hw_mm
  have hm2 := mul_le_mul_of_nonneg_left hc_mp hw_mp
  have hm3 := mul_le_mul_of_nonneg_left hc_pm hw_pm
  have hm4 := mul_le_mul_of_nonneg_left hc_pp hw_pp
  have hw_sum : (1 / 2 - t1) * (1 / 2 - t2) + (1 / 2 - t1) * (1 / 2 + t2) +
      (1 / 2 + t1) * (1 / 2 - t2) + (1 / 2 + t1) * (1 / 2 + t2) = 1 := by ring
  linarith only [hbS, hb1, hb2, hm1, hm2, hm3, hm4, hw_sum]

-- Exhaustive 243-point classification of norm-1 elements with ∑ x_i^2 ≤ 3
private theorem small_units_decide :
    ∀ f0 f1 f2 f3 f4 : Fin 3,
      let x0 : ℤ := (f0 : ℤ) - 1
      let x1 : ℤ := (f1 : ℤ) - 1
      let x2 : ℤ := (f2 : ℤ) - 1
      let x3 : ℤ := (f3 : ℤ) - 1
      let x4 : ℤ := (f4 : ℤ) - 1
      x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 ≤ 3 →
      z5Norm (x0, x1, x2, x3, x4) = 1 →
      (x0, x1, x2, x3, x4) = z5One ∨
      (x0, x1, x2, x3, x4) = e2 ∨
      (x0, x1, x2, x3, x4) = (1, 1, 0, 1, 0) ∨
      (x0, x1, x2, x3, x4) = (-1, 0, 1, 1, 0) := by decide

private theorem small_unit_word {x : Z5}
    (hsq : x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2.1 ^ 2 + x.2.2.2.2 ^ 2 ≤ 3)
    (hnorm : z5Norm x = 1) :
    ∃ m0 n0 : ℤ, x = z5Mul (z5ZPow e1 e1i m0) (z5ZPow e2 e2i n0) := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  dsimp only at hsq
  have hx0 : -1 ≤ x0 ∧ x0 ≤ 1 := by constructor <;> nlinarith
  have hx1 : -1 ≤ x1 ∧ x1 ≤ 1 := by constructor <;> nlinarith
  have hx2 : -1 ≤ x2 ∧ x2 ≤ 1 := by constructor <;> nlinarith
  have hx3 : -1 ≤ x3 ∧ x3 ≤ 1 := by constructor <;> nlinarith
  have hx4 : -1 ≤ x4 ∧ x4 ≤ 1 := by constructor <;> nlinarith
  let f0 : Fin 3 := ⟨(x0 + 1).toNat, by omega⟩
  let f1 : Fin 3 := ⟨(x1 + 1).toNat, by omega⟩
  let f2 : Fin 3 := ⟨(x2 + 1).toNat, by omega⟩
  let f3 : Fin 3 := ⟨(x3 + 1).toNat, by omega⟩
  let f4 : Fin 3 := ⟨(x4 + 1).toNat, by omega⟩
  have hf0 : (f0 : ℤ) - 1 = x0 := by simp only [f0]; omega
  have hf1 : (f1 : ℤ) - 1 = x1 := by simp only [f1]; omega
  have hf2 : (f2 : ℤ) - 1 = x2 := by simp only [f2]; omega
  have hf3 : (f3 : ℤ) - 1 = x3 := by simp only [f3]; omega
  have hf4 : (f4 : ℤ) - 1 = x4 := by simp only [f4]; omega
  have hchk := small_units_decide f0 f1 f2 f3 f4
  dsimp only at hchk
  rw [hf0, hf1, hf2, hf3, hf4] at hchk
  rcases hchk hsq hnorm with h | h | h | h
  · exact ⟨0, 0, by rw [h]; decide⟩
  · exact ⟨0, 1, by rw [h]; decide⟩
  · exact ⟨-1, 1, by rw [h]; decide⟩
  · exact ⟨1, -2, by rw [h]; decide⟩

private theorem parseval_bound_le_3 {a r : ℝ} (ha_lo : (287 / 250 : ℝ) < a)
    (ha5 : a ^ 5 = 2) (hr2 : r ^ 2 = 5) {x : Z5}
    (hP : (S0 a x) ^ 2 + 2 * Temb a r x + 2 * Temb a (-r) x < 20) :
    x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2.1 ^ 2 + x.2.2.2.2 ^ 2 ≤ 3 := by
  rw [parseval_id ha5 hr2] at hP
  have ha1 : (1 : ℝ) ≤ a := by linarith only [ha_lo]
  have ha2 : (1 : ℝ) ≤ a ^ 2 := by nlinarith only [ha1]
  have ha3 : (1 : ℝ) ≤ a ^ 3 := by rw [show a ^ 3 = a * a ^ 2 by ring]; nlinarith only [ha1, ha2]
  have ha4 : (1 : ℝ) ≤ a ^ 4 := by rw [show a ^ 4 = (a ^ 2) ^ 2 by ring]; nlinarith only [ha2]
  have h1 : (x.2.1 : ℝ) ^ 2 ≤ (x.2.1 : ℝ) ^ 2 * a ^ 2 := by nlinarith only [ha2, sq_nonneg (x.2.1 : ℝ)]
  have h2 : (x.2.2.1 : ℝ) ^ 2 ≤ (x.2.2.1 : ℝ) ^ 2 * a ^ 4 := by nlinarith only [ha4, sq_nonneg (x.2.2.1 : ℝ)]
  have h3 : (x.2.2.2.1 : ℝ) ^ 2 ≤ 2 * (x.2.2.2.1 : ℝ) ^ 2 * a := by nlinarith only [ha1, sq_nonneg (x.2.2.2.1 : ℝ)]
  have h4 : (x.2.2.2.2 : ℝ) ^ 2 ≤ 2 * (x.2.2.2.2 : ℝ) ^ 2 * a ^ 3 := by nlinarith only [ha3, sq_nonneg (x.2.2.2.2 : ℝ)]
  have hlt4_r : ((x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2.1 ^ 2 + x.2.2.2.2 ^ 2 : ℤ) : ℝ) < 4 := by
    push_cast; linarith only [hP, h1, h2, h3, h4]
  have hlt4_z : x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2.1 ^ 2 + x.2.2.2.2 ^ 2 < 4 := by
    exact_mod_cast hlt4_r
  omega

-- Main Dirichlet unit classification for positive-S0 units
private theorem pos_unit_in_e1_e2 {a r : ℝ}
    (ha_lo : (287 / 250 : ℝ) < a) (ha_hi : a < 1149 / 1000) (ha5 : a ^ 5 = 2)
    (hr_lo : (559 / 250 : ℝ) < r) (hr_hi : r < 2237 / 1000) (hr2 : r ^ 2 = 5)
    {u v : Z5} (huv : z5Mul u v = z5One) (hS0_pos : 0 < S0 a u) :
    ∃ m n : ℤ, u = z5Mul (z5ZPow e1 e1i m) (z5ZPow e2 e2i n) := by
  have hr2' : (-r) ^ 2 = 5 := by linear_combination hr2
  have hT1_pos : ∀ {x y : Z5}, z5Mul x y = z5One → 0 < Temb a r x := by
    intro x y hxy
    have hnn := Temb_nonneg (a := a) (by linarith only [hr_lo] : -5 ≤ r) x
    have hmul : Temb a r x * Temb a r y = 1 := by rw [← Temb_mul ha5 hr2, hxy, Temb_one]
    have hne : Temb a r x ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul; norm_num at hmul
    exact lt_of_le_of_ne hnn hne.symm
  have hT2_pos : ∀ {x y : Z5}, z5Mul x y = z5One → 0 < Temb a (-r) x := by
    intro x y hxy
    have hnn := Temb_nonneg (a := a) (by linarith only [hr_hi] : -5 ≤ -r) x
    have hmul : Temb a (-r) x * Temb a (-r) y = 1 := by rw [← Temb_mul ha5 hr2', hxy, Temb_one]
    have hne : Temb a (-r) x ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul; norm_num at hmul
    exact lt_of_le_of_ne hnn hne.symm
  have hunit_norm1 : ∀ {x y : Z5}, z5Mul x y = z5One → 0 < S0 a x → z5Norm x = 1 := by
    intro x y hxy hx_pos
    have h1 := norm_product ha5 hr2 x
    have h2 := norm_product ha5 hr2 y
    have hprod_r : (z5Norm x : ℝ) * (z5Norm y : ℝ) = 1 := by
      rw [← h1, ← h2]
      calc (S0 a x * Temb a r x * Temb a (-r) x) * (S0 a y * Temb a r y * Temb a (-r) y)
          = (S0 a x * S0 a y) * (Temb a r x * Temb a r y) * (Temb a (-r) x * Temb a (-r) y) := by ring
        _ = S0 a (z5Mul x y) * Temb a r (z5Mul x y) * Temb a (-r) (z5Mul x y) := by
            rw [S0_mul ha5, Temb_mul ha5 hr2, Temb_mul ha5 hr2']
        _ = 1 := by rw [hxy, S0_one, Temb_one, Temb_one]; ring
    have hprod_z : z5Norm x * z5Norm y = 1 := by exact_mod_cast hprod_r
    have hpos_r : (0 : ℝ) < (z5Norm x : ℝ) := by
      rw [← h1]; exact mul_pos (mul_pos hx_pos (hT1_pos hxy)) (hT2_pos hxy)
    have hpos_z : 0 < z5Norm x := by exact_mod_cast hpos_r
    exact Int.eq_one_of_mul_eq_one_right (by omega) hprod_z
  obtain ⟨hS1l, hS1h⟩ := u1_S0_bounds ha_lo ha_hi
  obtain ⟨hT11l, hT11h⟩ := u1_T1_bounds ha_lo ha_hi hr_lo hr_hi
  obtain ⟨hT21l, hT21h⟩ := u1_T2_bounds ha_lo ha_hi hr_lo hr_hi
  obtain ⟨hS2l, hS2h⟩ := u2_S0_bounds ha_lo ha_hi
  obtain ⟨hT12l, hT12h⟩ := u2_T1_bounds ha_lo ha_hi hr_lo hr_hi
  obtain ⟨hT22l, hT22h⟩ := u2_T2_bounds ha_lo ha_hi hr_lo hr_hi
  set S1 := S0 a u1
  set T11 := Temb a r u1
  set T21 := Temb a (-r) u1
  set S2 := S0 a u2
  set T12 := Temb a r u2
  set T22 := Temb a (-r) u2
  have hS1p : 0 < S1 := by linarith only [hS1l]
  have hT11p : 0 < T11 := by linarith only [hT11l]
  have hT21p : 0 < T21 := by linarith only [hT21l]
  have hS2p : 0 < S2 := by linarith only [hS2l]
  have hT12p : 0 < T12 := by linarith only [hT12l]
  have hT22p : 0 < T22 := by linarith only [hT22l]
  have hlogS1 : Real.log S1 < 0 := Real.log_neg hS1p (by linarith only [hS1h])
  have hlogS2 : 0 < Real.log S2 := Real.log_pos (by linarith only [hS2l])
  have hlogT11 : Real.log T11 < 0 := Real.log_neg hT11p (by linarith only [hT11h])
  have hlogT12 : Real.log T12 < 0 := Real.log_neg hT12p (by linarith only [hT12h])
  set det : ℝ := Real.log S1 * Real.log T12 - Real.log S2 * Real.log T11
  have hdet : 0 < det := by dsimp only [det]; nlinarith only [hlogS1, hlogS2, hlogT11, hlogT12]
  have hdet_ne : det ≠ 0 := hdet.ne'
  set lam1 : ℝ := (Real.log (S0 a u) * Real.log T12 - Real.log (Temb a r u) * Real.log S2) / det
  set lam2 : ℝ := (Real.log S1 * Real.log (Temb a r u) - Real.log T11 * Real.log (S0 a u)) / det
  have hlamS : lam1 * Real.log S1 + lam2 * Real.log S2 = Real.log (S0 a u) := by
    dsimp only [lam1, lam2]; field_simp [hdet_ne]; dsimp only [det]; ring
  have hlamT1 : lam1 * Real.log T11 + lam2 * Real.log T12 = Real.log (Temb a r u) := by
    dsimp only [lam1, lam2]; field_simp [hdet_ne]; dsimp only [det]; ring
  let k1 : ℤ := -⌊lam1 + 1 / 2⌋
  let k2 : ℤ := -⌊lam2 + 1 / 2⌋
  set t1 : ℝ := lam1 + (k1 : ℝ)
  set t2 : ℝ := lam2 + (k2 : ℝ)
  have ht1 : -1 / 2 ≤ t1 ∧ t1 ≤ 1 / 2 := by
    have hfl := Int.floor_le (lam1 + 1 / 2)
    have hfu := Int.lt_floor_add_one (lam1 + 1 / 2)
    have hk1 : (k1 : ℝ) = -(⌊lam1 + 1 / 2⌋ : ℝ) := by dsimp only [k1]; push_cast; ring
    constructor <;> linarith only [hfl, hfu, hk1]
  have ht2 : -1 / 2 ≤ t2 ∧ t2 ≤ 1 / 2 := by
    have hfl := Int.floor_le (lam2 + 1 / 2)
    have hfu := Int.lt_floor_add_one (lam2 + 1 / 2)
    have hk2 : (k2 : ℝ) = -(⌊lam2 + 1 / 2⌋ : ℝ) := by dsimp only [k2]; push_cast; ring
    constructor <;> linarith only [hfl, hfu, hk2]
  set u' : Z5 := z5Mul u (z5Mul (z5ZPow u1 u1i k1) (z5ZPow u2 u2i k2))
  set v' : Z5 := z5Mul v (z5Mul (z5ZPow u1 u1i (-k1)) (z5ZPow u2 u2i (-k2)))
  have hu'v' : z5Mul u' v' = z5One := by
    dsimp only [u', v']
    have h1 : z5Mul (z5ZPow u1 u1i k1) (z5ZPow u1 u1i (-k1)) = z5One := by
      rw [← z5ZPow_add u1_mul_inv, add_neg_cancel]; rfl
    have h2 : z5Mul (z5ZPow u2 u2i k2) (z5ZPow u2 u2i (-k2)) = z5One := by
      rw [← z5ZPow_add u2_mul_inv, add_neg_cancel]; rfl
    rw [z5Mul_four u, z5Mul_four (z5ZPow u1 u1i k1), huv, h1, h2, z5One_mul, z5One_mul]
  have hS0'_eq : S0 a u' = S0 a u * S1 ^ k1 * S2 ^ k2 := by
    dsimp only [u', S1, S2]
    rw [S0_mul ha5, S0_mul ha5, S0_zpow ha5 u1_mul_inv, S0_zpow ha5 u2_mul_inv, mul_assoc]
  have hS0'_pos : 0 < S0 a u' := by
    rw [hS0'_eq]; exact mul_pos (mul_pos hS0_pos (zpow_pos hS1p k1)) (zpow_pos hS2p k2)
  have hT1'_eq : Temb a r u' = Temb a r u * T11 ^ k1 * T12 ^ k2 := by
    dsimp only [u', T11, T12]
    rw [Temb_mul ha5 hr2, Temb_mul ha5 hr2, Temb_zpow ha5 hr2 u1_mul_inv,
      Temb_zpow ha5 hr2 u2_mul_inv, mul_assoc]
  have hT1'_pos : 0 < Temb a r u' := hT1_pos hu'v'
  have hT2'_pos : 0 < Temb a (-r) u' := hT2_pos hu'v'
  have hnorm_u' : z5Norm u' = 1 := hunit_norm1 hu'v' hS0'_pos
  have hlog_sum0 : ∀ {x : Z5}, 0 < S0 a x → 0 < Temb a r x → 0 < Temb a (-r) x → z5Norm x = 1 →
      Real.log (S0 a x) + Real.log (Temb a r x) + Real.log (Temb a (-r) x) = 0 := by
    intro x hxs hxt1 hxt2 hxn
    have hprod : S0 a x * Temb a r x * Temb a (-r) x = 1 := by
      rw [norm_product ha5 hr2, hxn]; norm_num
    have h := congrArg Real.log hprod
    rw [Real.log_mul (mul_pos hxs hxt1).ne' hxt2.ne', Real.log_mul hxs.ne' hxt1.ne',
      Real.log_one] at h
    exact h
  have hsum_u' := hlog_sum0 hS0'_pos hT1'_pos hT2'_pos hnorm_u'
  have hsum_u1 := hlog_sum0 hS1p hT11p hT21p (by decide : z5Norm u1 = 1)
  have hsum_u2 := hlog_sum0 hS2p hT12p hT22p (by decide : z5Norm u2 = 1)
  have hlogS' : Real.log (S0 a u') = t1 * Real.log S1 + t2 * Real.log S2 := by
    rw [hS0'_eq, Real.log_mul (mul_pos hS0_pos (zpow_pos hS1p k1)).ne' (zpow_pos hS2p k2).ne',
      Real.log_mul hS0_pos.ne' (zpow_pos hS1p k1).ne', Real.log_zpow, Real.log_zpow]
    dsimp only [t1, t2]; linarith only [hlamS]
  have hlogT1' : Real.log (Temb a r u') = t1 * Real.log T11 + t2 * Real.log T12 := by
    have hTu_pos : 0 < Temb a r u := hT1_pos huv
    rw [hT1'_eq, Real.log_mul (mul_pos hTu_pos (zpow_pos hT11p k1)).ne' (zpow_pos hT12p k2).ne',
      Real.log_mul hTu_pos.ne' (zpow_pos hT11p k1).ne', Real.log_zpow, Real.log_zpow]
    dsimp only [t1, t2]; linarith only [hlamT1]
  have hlogT2' : Real.log (Temb a (-r) u') = t1 * Real.log T21 + t2 * Real.log T22 := by
    have h1 : Real.log T21 = -Real.log S1 - Real.log T11 := by linarith only [hsum_u1]
    have h2 : Real.log T22 = -Real.log S2 - Real.log T12 := by linarith only [hsum_u2]
    rw [h1, h2]; linarith only [hsum_u', hlogS', hlogT1']
  have hP_lt20 : (S0 a u') ^ 2 + 2 * Temb a r u' + 2 * Temb a (-r) u' < 20 := by
    have hSsq : (S0 a u') ^ 2 = Real.exp (t1 * (2 * Real.log S1) + t2 * (2 * Real.log S2)) := by
      rw [show t1 * (2 * Real.log S1) + t2 * (2 * Real.log S2) =
        Real.log (S0 a u') + Real.log (S0 a u') by linarith only [hlogS'],
        Real.exp_add, Real.exp_log hS0'_pos, sq]
    have hT1e : Temb a r u' = Real.exp (t1 * Real.log T11 + t2 * Real.log T12) := by
      rw [← hlogT1', Real.exp_log hT1'_pos]
    have hT2e : Temb a (-r) u' = Real.exp (t1 * Real.log T21 + t2 * Real.log T22) := by
      rw [← hlogT2', Real.exp_log hT2'_pos]
    rw [hSsq, hT1e, hT2e]
    exact bilinear_sum_lt_20 ⟨hS1l, hS1h⟩ ⟨hT11l, hT11h⟩ ⟨hT21l, hT21h⟩
      ⟨hS2l, hS2h⟩ ⟨hT12l, hT12h⟩ ⟨hT22l, hT22h⟩ ht1 ht2
  have hsum_sq_le3 := parseval_bound_le_3 ha_lo ha5 hr2 hP_lt20
  obtain ⟨m0, n0, hu'_word⟩ := small_unit_word hsum_sq_le3 hnorm_u'
  refine ⟨m0 + k1, n0 - 2 * k1 + k2, ?_⟩
  have hu_recover : u = z5Mul u' (z5Mul (z5ZPow u1 u1i (-k1)) (z5ZPow u2 u2i (-k2))) := by
    dsimp only [u']
    have h1 : z5Mul (z5ZPow u1 u1i k1) (z5ZPow u1 u1i (-k1)) = z5One := by
      rw [← z5ZPow_add u1_mul_inv, add_neg_cancel]; rfl
    have h2 : z5Mul (z5ZPow u2 u2i k2) (z5ZPow u2 u2i (-k2)) = z5One := by
      rw [← z5ZPow_add u2_mul_inv, add_neg_cancel]; rfl
    rw [z5Mul_assoc, z5Mul_four, h1, h2, z5One_mul, z5Mul_one]
  rw [hu_recover, hu'_word, z5ZPow_u1 (-k1), z5ZPow_u2 (-k2), neg_neg k1, neg_neg k2]
  have hm_eq : z5ZPow e1 e1i (m0 + k1) = z5Mul (z5ZPow e1 e1i m0) (z5ZPow e1 e1i k1) :=
    z5ZPow_add e1_mul_inv m0 k1
  have hn_eq : z5ZPow e2 e2i (n0 - 2 * k1 + k2) =
      z5Mul (z5ZPow e2 e2i n0) (z5Mul (z5ZPow e2 e2i (2 * -k1)) (z5ZPow e2 e2i k2)) := by
    rw [show n0 - 2 * k1 + k2 = n0 + (2 * -k1 + k2) by ring,
      z5ZPow_add e2_mul_inv, z5ZPow_add e2_mul_inv]
  rw [hm_eq, hn_eq, z5Mul_assoc (z5ZPow e1 e1i k1), z5Mul_four]

private theorem word_to_coset (m n : ℤ) (neg : Bool) :
    ∃ c w : Z5,
      (c = (1, 0, 0, 0, 0) ∨ c = (-1, 0, 0, 0, 0) ∨
       c = (1, 2, 0, -1, -1) ∨ c = (-1, -2, 0, 1, 1) ∨
       c = (-1, 1, 0, 0, 0) ∨ c = (1, -1, 0, 0, 0) ∨
       c = (-3, -1, 2, 1, 0) ∨ c = (3, 1, -2, -1, 0)) ∧
      (if neg then z5Neg (z5Mul (z5ZPow e1 e1i m) (z5ZPow e2 e2i n))
       else z5Mul (z5ZPow e1 e1i m) (z5ZPow e2 e2i n)) = z5Mul c (z5Mul w w) := by
  let q1 : ℤ := m / 2
  let r1 : ℤ := m % 2
  let q2 : ℤ := n / 2
  let r2 : ℤ := n % 2
  have hm : m = r1 + (q1 + q1) := by dsimp only [q1, r1]; omega
  have hn : n = r2 + (q2 + q2) := by dsimp only [q2, r2]; omega
  have hr1 : r1 = 0 ∨ r1 = 1 := by dsimp only [r1]; omega
  have hr2 : r2 = 0 ∨ r2 = 1 := by dsimp only [r2]; omega
  let c0 : Z5 := z5Mul (z5ZPow e1 e1i r1) (z5ZPow e2 e2i r2)
  let w : Z5 := z5Mul (z5ZPow e1 e1i q1) (z5ZPow e2 e2i q2)
  have hpos_eq : z5Mul (z5ZPow e1 e1i m) (z5ZPow e2 e2i n) = z5Mul c0 (z5Mul w w) := by
    rw [hm, hn, z5ZPow_add e1_mul_inv, z5ZPow_add e1_mul_inv,
      z5ZPow_add e2_mul_inv, z5ZPow_add e2_mul_inv]
    dsimp only [c0, w]
    rw [z5Mul_four (z5ZPow e1 e1i r1), z5Mul_four (z5ZPow e1 e1i q1)]
  have hc0_mem : c0 = (1, 0, 0, 0, 0) ∨ c0 = (1, 2, 0, -1, -1) ∨
      c0 = (-1, 1, 0, 0, 0) ∨ c0 = (-3, -1, 2, 1, 0) := by
    dsimp only [c0]
    rcases hr1 with h1 | h1 <;> rcases hr2 with h2 | h2 <;> rw [h1, h2]
    · left; decide
    · right; right; left; decide
    · right; left; decide
    · right; right; right; decide
  cases neg with
  | false =>
    refine ⟨c0, w, ?_, by simp only [Bool.false_eq_true, ↓reduceIte]; exact hpos_eq⟩
    rcases hc0_mem with h | h | h | h
    · left; exact h
    · right; right; left; exact h
    · right; right; right; right; left; exact h
    · right; right; right; right; right; right; left; exact h
  | true =>
    refine ⟨z5Neg c0, w, ?_, by simp only [↓reduceIte, z5Neg_mul, hpos_eq]⟩
    rcases hc0_mem with h | h | h | h
    · right; left; rw [h]; decide
    · right; right; right; left; rw [h]; decide
    · right; right; right; right; right; left; rw [h]; decide
    · right; right; right; right; right; right; right; rw [h]; decide

end CertJHelpers

theorem solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1_H2_R1.H2 := by
  intro u0 u1_ u2_ u3_ u4_ v0 v1 v2 v3 v4 h0 h1 h2 h3 h4
  obtain ⟨a, ha_lo, ha_hi, ha5⟩ := exists_alpha
  obtain ⟨r, hr_lo, hr_hi, hr2⟩ := exists_sqrt5
  let u : Z5 := (u0, u1_, u2_, u3_, u4_)
  let v : Z5 := (v0, v1, v2, v3, v4)
  have huv : z5Mul u v = z5One := by
    simp only [z5Mul, z5One, u, v, Prod.mk.injEq]
    exact ⟨h0, h1, h2, h3, h4⟩
  have hS0_ne : S0 a u ≠ 0 := by
    intro hzero
    have hm : S0 a u * S0 a v = 1 := by rw [← S0_mul ha5, huv, S0_one]
    rw [hzero, zero_mul] at hm
    norm_num at hm
  have hcoset : ∃ c w : Z5,
      (c = (1, 0, 0, 0, 0) ∨ c = (-1, 0, 0, 0, 0) ∨
       c = (1, 2, 0, -1, -1) ∨ c = (-1, -2, 0, 1, 1) ∨
       c = (-1, 1, 0, 0, 0) ∨ c = (1, -1, 0, 0, 0) ∨
       c = (-3, -1, 2, 1, 0) ∨ c = (3, 1, -2, -1, 0)) ∧
      u = z5Mul c (z5Mul w w) := by
    rcases lt_or_gt_of_ne hS0_ne with hneg | hpos
    · have huv_neg : z5Mul (z5Neg u) (z5Neg v) = z5One := by rw [z5Neg_mul_neg, huv]
      have hS0_neg_pos : 0 < S0 a (z5Neg u) := by rw [S0_neg]; linarith
      obtain ⟨m, n, hword⟩ := pos_unit_in_e1_e2 ha_lo ha_hi ha5 hr_lo hr_hi hr2 huv_neg hS0_neg_pos
      obtain ⟨c, w, hc, hcw⟩ := word_to_coset m n true
      refine ⟨c, w, hc, ?_⟩
      simp only [↓reduceIte] at hcw
      rw [← hword, z5Neg_neg] at hcw
      exact hcw
    · obtain ⟨m, n, hword⟩ := pos_unit_in_e1_e2 ha_lo ha_hi ha5 hr_lo hr_hi hr2 huv hpos
      obtain ⟨c, w, hc, hcw⟩ := word_to_coset m n false
      refine ⟨c, w, hc, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hcw
      rw [← hword] at hcw
      exact hcw
  obtain ⟨⟨c0, c1, c2, c3, c4⟩, ⟨w0, w1, w2, w3, w4⟩, hc, hu_eq⟩ := hcoset
  refine ⟨c0, c1, c2, c3, c4, w0, w1, w2, w3, w4, ?_, ?_⟩
  · simp only [Prod.mk.injEq] at hc
    exact hc
  · simp only [u, z5Mul, Prod.mk.injEq] at hu_eq
    rcases hu_eq with ⟨hu0, hu1, hu2, hu3, hu4⟩
    dsimp only
    exact ⟨by linear_combination hu0, by linear_combination hu1, by linear_combination hu2,
      by linear_combination hu3, by linear_combination hu4⟩
end CH2

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1.H2 := by
  exact OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1_H2_R1.main CH1.solution CH2.solution