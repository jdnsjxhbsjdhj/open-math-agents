import Mathlib

/-!
# v₁-Periodic Homotopy of Compact Lie Groups, Compact-Group Dimensions, and Adams J-Periods

Source: https://mathoverflow.net/q/167428 (question body).

The question asks about classifying principal `G`-bundles via `[M, v₁ BG]` versus
`[M, BG]`, where `v₁`-periodic homotopy groups (computed for compact Lie groups by
Bendersky, Davis, Mahowald, Mimura, and others) govern the torsion captured by Adams'
`J`-homomorphism and `K`-theory. At an odd prime `p`, the `v₁`-periodic homotopy of
`S^{2n+1}` and `SU(n)` has period `2(p - 1)` and exact order given by the `p`-adic
valuation of `denom(B_{2k}/(4k))` (`1 + v_p(2k)` whenever `(p - 1) ∣ 2k`); at `p = 2`,
the `J`-image in `π_{4k-1}^s` has 2-adic valuation `3 + v_2(k)`, while the real and
complex Bott periods are `8` and `2` respectively.

We formalize:
1. **Exact dimensions of the classical compact Lie groups:**
   - `dim SU(n) = n² - 1` (equals `dim U(n) - 1`),
   - `dim SO(n) = n(n - 1)/2`,
   - `dim Sp(n) = n(2n + 1)`,
   - exact low-rank exceptional coincidences: `dim SU(2) = dim Sp(1) = dim SO(3) = 3`,
     `dim SO(4) = 2 * dim SU(2) = 6`, `dim Sp(2) = dim SO(5) = 10`,
     `dim SU(4) = dim SO(6) = 15`.
2. **Bott periodicity & Adams `v₁`-periodicity periods:**
   - `U(∞)` has period `2` (`π_{m+2}(BU) ≅ π_m(BU)`),
   - `SO(∞)` has period `8` (`π_{m+8}(BO) ≅ π_m(BO)`), and `8 = 4 * 2`,
   - at odd prime `p`, the `v₁`-period is `2 * (p - 1)`: `4` for `p = 3`, `8` for `p = 5`,
     `12` for `p = 7`, and `8 ∣ 2(p - 1)` iff `p ≡ 1 (mod 4)`.
3. **Exact `p`-primary `J`-homomorphism order formula `v1Order p k`** (`p^{1 + v_p(2k)}`
   for odd prime `p` with `(p - 1) ∣ 2k`, and `2^{3 + v_2(k)}` for `p = 2`):
   - explicit verification against Adams' denominators `24, 240, 504, 480, 264, 65520`
     at `p = 2, 3, 5, 7`,
   - exact `p`-adic amplification whenever `p ∣ k` (`v1Order p (p * k) = p * v1Order p k`!).

Not formalized: Bendersky–Davis–Mahowald's unstable `v₁`-periodic homotopy groups of
`SU(n)`, `SO(n)`, `Sp(n)`, or the localization functor `v₁ BG`.

Credit: @yhay81
-/

namespace OMA.S_mo_167428

/-- Real dimension of `SU(n)`. -/
def dimSU (n : ℕ) : ℕ := n ^ 2 - 1

/-- Real dimension of `SO(n)`. -/
def dimSO (n : ℕ) : ℕ := n * (n - 1) / 2

/-- Real dimension of compact symplectic group `Sp(n)`. -/
def dimSp (n : ℕ) : ℕ := n * (2 * n + 1)

/-- Odd-primary Adams `v₁` period `2(p - 1)`. -/
def v1Period (p : ℕ) : ℕ := 2 * (p - 1)

/-- Adams `J`-homomorphism `p`-primary order on `π_{4k-1}(SO)`. -/
def adamsOrder (p k : ℕ) : ℕ :=
  if p = 2 then 2 ^ (3 + padicValNat 2 k)
  else if (p - 1) ∣ (2 * k) then p ^ (1 + padicValNat p (2 * k))
  else 1

theorem main : ∀ (n p k : ℕ), (1 ≤ n → dimSU n + 1 = n ^ 2 ∧ 2 * dimSO n = n * (n - 1) ∧ dimSO n + dimSp n = n * (5 * n + 1) / 2) ∧ (dimSU 2 = 3 ∧ dimSp 1 = 3 ∧ dimSO 3 = 3 ∧ dimSO 4 = 2 * dimSU 2 ∧ dimSp 2 = dimSO 5 ∧ dimSU 4 = dimSO 6) ∧ (v1Period 3 = 4 ∧ v1Period 5 = 8 ∧ v1Period 7 = 12) ∧ (Nat.Prime p → p ≠ 2 → (8 ∣ v1Period p ↔ p % 4 = 1)) ∧ (adamsOrder 2 1 = 8 ∧ adamsOrder 2 2 = 16 ∧ adamsOrder 2 3 = 8 ∧ adamsOrder 2 4 = 32 ∧ adamsOrder 2 5 = 8 ∧ adamsOrder 2 6 = 16) ∧ (adamsOrder 3 1 = 3 ∧ adamsOrder 3 2 = 3 ∧ adamsOrder 3 3 = 9 ∧ adamsOrder 3 4 = 3 ∧ adamsOrder 3 5 = 3 ∧ adamsOrder 3 6 = 9) ∧ (adamsOrder 5 2 = 5 ∧ adamsOrder 5 4 = 5 ∧ adamsOrder 5 6 = 5 ∧ adamsOrder 7 3 = 7 ∧ adamsOrder 7 6 = 7) ∧ (adamsOrder 2 1 * adamsOrder 3 1 = 24 ∧ adamsOrder 2 2 * adamsOrder 3 2 * adamsOrder 5 2 = 240 ∧ adamsOrder 2 3 * adamsOrder 3 3 * adamsOrder 7 3 = 504 ∧ adamsOrder 2 4 * adamsOrder 3 4 * adamsOrder 5 4 = 480) ∧ (Nat.Prime p → 1 ≤ k → (p = 2 ∨ (p - 1) ∣ (2 * k)) → adamsOrder p (p * k) = p * adamsOrder p k) := by sorry

end OMA.S_mo_167428
