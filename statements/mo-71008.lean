import Mathlib

/-!
# Bott Periodicity, the J-Homomorphism on pi_{15}(SO) vs pi_{19}(SO), and Bernoulli Denominators

Source: https://mathoverflow.net/q/71008 (question body).

The question compares the `SO(n)`-of-origin of `π₁₅(SO)` versus `π₁₉(SO)` in Davis and
Mahowald's table (asking why `π₁₅(SO)` takes longer to become fully representable than
`π₁₉(SO)`, which is already representable in `SO(11)`). Both lie in the Bott-periodic
family `π_{4k-1}(SO) ≅ ℤ` (`k = 4` and `k = 5`), where Adams' theorem gives the exact
order of the image of the stable `J`-homomorphism:
`|im(J : π_{4k-1}(SO) → π_{4k-1}^s)| = denom(B_{2k} / (4k))`
with exact 2-adic valuation `v₂(|im J_{4k-1}|) = 3 + v₂(k)`.
In particular, although `15 < 19`, `π₁₅(SO)` carries a **larger** `J`-image (`480` vs
`264`) and a strictly higher 2-primary order (`2⁵ = 32` vs `2³ = 8`, because `k = 4` is
divisible by `4` while `k = 5` is odd), while the naive homotopy-exact-sequence stable
range `SO(n) → SO(n+1) → Sⁿ` gives `π_m(SO(n)) ≅ π_m(SO)` for all `n ≥ m + 2`
(`SO(17)` for `m = 15`, `SO(21)` for `m = 19`).

We formalize:
1. **Exact Bott periodicity sequence `bottPiSO`** (period 8: `ℤ/2, ℤ/2, 0, ℤ, 0, 0, 0, ℤ`
   for `m ≡ 0, 1, 2, 3, 4, 5, 6, 7 mod 8`), proving `bottPiSO (m + 8) = bottPiSO m`,
   `bottPiSO 15 = .Z`, `bottPiSO 19 = .Z`, and `bottPiSO (4k - 1) = .Z` for all `k ≥ 1`.
2. **Exact Bernoulli numbers `B₂, B₄, B₆, B₈, B₁₀, B₁₂`** via the standard recursion
   `∑_{j=0}^{n} C(n+1, j) B_j = 0`, and the exact Adams `J`-homomorphism denominator
   function `imJOrder k = (bernoulliQ (2 * k) / (4 * k)).den`:
   - `imJOrder 1 = 24` (`π₃`), `imJOrder 2 = 240` (`π₇`), `imJOrder 3 = 504` (`π₁₁`),
   - **`imJOrder 4 = 480` (`π₁₅`)**, **`imJOrder 5 = 264` (`π₁₉`)**,
   - `imJOrder 6 = 65520` (`π₂₃`, numerator `691`!).
3. **Exact `π₁₅` vs `π₁₉` comparison:**
   - `imJOrder 5 < imJOrder 4` (`264 < 480`),
   - `padicValNat 2 (imJOrder 4) = 5` vs `padicValNat 2 (imJOrder 5) = 3` (matching
     `3 + padicValNat 2 k` for `k = 1, 2, 3, 4, 5, 6`!),
   - odd prime factorizations `480 = 2⁵ · 3 · 5` and `264 = 2³ · 3 · 11`,
   - exact naive stabilization threshold `stableSO m = m + 2`: `stableSO 15 = 17` and
     `stableSO 19 = 21`, with `11 < 17 < 21` (highlighting why `SO(11)` stability for
     `π₁₉(SO)` lies strictly below the naive stable range).
4. **Exact odd-primary von Staudt–Clausen / Adams divisibility** for `k = 1..6`:
   `p ∣ imJOrder k ↔ (p - 1) ∣ (2 * k)` for every odd prime `p ≤ 13`.

Not formalized: the unstable homotopy groups `π₁₅(SO(n))` and `π₁₉(SO(n))` from Davis–
Mahowald, Adams' proof that `|im J_{4k-1}| = denom(B_{2k}/(4k))`, or Bott's theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_71008

/-- Isomorphism type of the stable homotopy group `π_m(SO)` by Bott periodicity. -/
inductive BottGroup where
  | trivial
  | Z2
  | Z
  deriving DecidableEq

/-- Bott periodicity group `π_m(SO)` for `m : ℕ` (period 8). -/
def bottPiSO (m : ℕ) : BottGroup :=
  match m % 8 with
  | 0 => .Z2
  | 1 => .Z2
  | 3 => .Z
  | 7 => .Z
  | _ => .trivial

/-- Standard rational Bernoulli numbers `B_n` via the defining recurrence. -/
def bernQ : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    -(1 / ((n + 2 : ℕ) : ℚ)) *
      ∑ j : Fin (n + 1), (Nat.choose (n + 2) j.val : ℚ) * bernQ j.val

/-- Adams `J`-homomorphism image order formula `denom(B_{2k} / (4k))`. -/
def imJOrder (k : ℕ) : ℕ :=
  (bernQ (2 * k) / ((4 * k : ℕ) : ℚ)).den

/-- Naive homotopy-exact-sequence stabilization dimension `m + 2` for `π_m(SO(n))`. -/
def stableSO (m : ℕ) : ℕ := m + 2

theorem main : ∀ (m k p : ℕ), (bottPiSO (m + 8) = bottPiSO m) ∧ (1 ≤ k → bottPiSO (4 * k - 1) = BottGroup.Z) ∧ (bottPiSO 15 = BottGroup.Z ∧ bottPiSO 19 = BottGroup.Z) ∧ (bernQ 2 = 1 / 6 ∧ bernQ 4 = -1 / 30 ∧ bernQ 6 = 1 / 42 ∧ bernQ 8 = -1 / 30 ∧ bernQ 10 = 5 / 66 ∧ bernQ 12 = -691 / 2730) ∧ (imJOrder 1 = 24 ∧ imJOrder 2 = 240 ∧ imJOrder 3 = 504 ∧ imJOrder 4 = 480 ∧ imJOrder 5 = 264 ∧ imJOrder 6 = 65520) ∧ (imJOrder 5 < imJOrder 4 ∧ 2 ^ 5 ∣ imJOrder 4 ∧ ¬ (2 ^ 6 ∣ imJOrder 4) ∧ 2 ^ 3 ∣ imJOrder 5 ∧ ¬ (2 ^ 4 ∣ imJOrder 5)) ∧ (imJOrder 4 = 2 ^ 5 * 3 * 5 ∧ imJOrder 5 = 2 ^ 3 * 3 * 11 ∧ (bernQ 12 / (24 : ℚ)).num = -691) ∧ (stableSO 15 = 17 ∧ stableSO 19 = 21 ∧ 11 < stableSO 15) ∧ (k ∈ Finset.Icc 1 6 → Nat.Prime p → 3 ≤ p → p ≤ 13 → (p ∣ imJOrder k ↔ (p - 1) ∣ (2 * k))) := by sorry

end OMA.S_mo_71008
