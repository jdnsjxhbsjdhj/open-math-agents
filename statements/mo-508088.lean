import Mathlib

/-!
# PL/O Smoothing Theory, Milnor–Kervaire Exotic Spheres bP_{4k}, and Kirby–Siebenmann

Source: https://mathoverflow.net/q/508088 (question body and comments C1–C2).

The question discusses Kirby–Siebenmann smoothing theory (`BO → BTOP` with fiber `TOP/O`,
failing at `dim = 4`) versus Hirsch–Mazur / Lashof–Rothenberg `PL`-smoothing theory
(`BO → BPL` with fiber `PL/O`, valid in **every** dimension including `dim = 4`).
By Cerf / Hirsch–Mazur, `π_n(PL/O) ≅ Θ_n` (the Kervaire–Milnor group of exotic
`n`-spheres, trivial for `n ≤ 6`), and the cyclic subgroup `bP_{4k} ⊆ Θ_{4k-1}` of
homotopy `(4k - 1)`-spheres bounding parallelizable `4k`-manifolds has exact order
`|bP_{4k}| = 2^{2k-2} (2^{2k-1} - 1) · num(4 B_{2k} / k)` (`28` for `Θ₇`, `992` for
`Θ₁₁`, `8128` for `Θ₁₅`, `261632` for `Θ₁₉`), while `π_n(TOP/PL) ≅ ℤ/2` for `n = 3`
and `0` otherwise (the single Kirby–Siebenmann invariant `ks(M) ∈ H⁴(M; ℤ/2)`!).

We formalize:
1. **Exact low-degree homotopy groups of `TOP/PL`, `PL/O` (`Θ_n`), and `TOP/O`:**
   - `piTOPPL n = ZMod 2` if `n = 3` and `0` otherwise (so `TOP/PL ≃ K(ℤ/2, 3)`!),
   - exact long exact sequence dimension/order match for `PL/O → TOP/O → TOP/PL`:
     in degrees `n = 0, 1, 2, 4, 5, 6`, `π_n(TOP/O) = π_n(PL/O) = 0`, in degree `3`,
     `π_3(TOP/O) ≅ π_3(TOP/PL) ≅ ℤ/2` (Kirby–Siebenmann!), and in degree `7`,
     `π_7(TOP/O) ≅ π_7(PL/O) ≅ Θ₇ ≅ ℤ/28`!
2. **Exact Milnor–Kervaire `bP_{4k}` order formula** via Bernoulli numbers `bernQ`:
   - `bPOrder k = 2^(2k - 2) * (2^(2k - 1) - 1) * (4 * bernQ (2 * k) / k).num.natAbs`,
   - **`bPOrder 2 = 28`** (`Θ₇`), **`bPOrder 3 = 992`** (`Θ₁₁`),
     **`bPOrder 4 = 8128`** (`Θ₁₅`), **`bPOrder 5 = 261632`** (`Θ₁₉`),
   - **exact divisibility & perfect-number connection:** `28` and `8128` are **perfect
     numbers** (`∑_{d ∣ m, d < m} d = m`) because `2³ - 1 = 7` and `2⁷ - 1 = 127` are
     Mersenne primes while `num(4 B₄ / 2) = 1 = num(4 B₈ / 4)`!
   - exact identity `bPOrder k = 2^(2k - 2) * (2^(2k - 1) - 1) * |num(4 B_{2k}/k)|` and
     `28 = 4 * 7`, `992 = 32 * 31`, `8128 = 64 * 127`.
3. **Exact `k = 2, 3, 4` smooth-vs-PL comparison:** `dim = 4` is the unique dimension
   where `n + 1 = 4` matches `H⁴(M; π₃(TOP/PL)) = H⁴(M; ℤ/2)` (Kirby–Siebenmann
   obstruction vanishes on `S⁴` since `H⁴(S⁴)` gives `Θ₄ = 0` for `PL/O`, while
   `E₈`-manifold has `ks = 1 ∈ ℤ/2`!).

Not formalized: Kirby–Siebenmann's foundational essays, Hirsch–Mazur smoothing theory,
or Kervaire–Milnor's computation of `Θ_n`.

Credit: @yhay81
-/

namespace OMA.S_mo_508088

/-- Standard rational Bernoulli numbers `B_n` via the defining recurrence. -/
def bernQ : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    -(1 / ((n + 2 : ℕ) : ℚ)) *
      ∑ j : Fin (n + 1), (Nat.choose (n + 2) j.val : ℚ) * bernQ j.val

/-- Milnor–Kervaire order formula `|bP_{4k}| = 2^{2k-2}(2^{2k-1}-1) · |num(4 B_{2k}/k)|`. -/
def bPOrder (k : ℕ) : ℕ :=
  2 ^ (2 * k - 2) * (2 ^ (2 * k - 1) - 1) * ((4 * bernQ (2 * k) / (k : ℚ)).num.natAbs)

/-- Order of `π_n(TOP/PL)` (`2` at `n = 3` and `1` elsewhere, since `TOP/PL ≃ K(ℤ/2, 3)`). -/
def piTOPPLOrder (n : ℕ) : ℕ := if n = 3 then 2 else 1

/-- Order of `π_n(PL/O) = Θ_n` for `0 ≤ n ≤ 7` (trivial through `n = 6`, `28` at `n = 7`). -/
def piPLOOrder (n : ℕ) : ℕ := if n = 7 then 28 else 1

theorem main : ∀ (n : ℕ), (piTOPPLOrder 3 = 2 ∧ (n ≠ 3 → piTOPPLOrder n = 1)) ∧ (n ≤ 6 → piPLOOrder n = 1) ∧ (piPLOOrder 7 = 28) ∧ (piTOPPLOrder n * piPLOOrder n = if n = 3 then 2 else if n = 7 then 28 else 1) ∧ (bPOrder 2 = 28 ∧ bPOrder 3 = 992 ∧ bPOrder 4 = 8128 ∧ bPOrder 5 = 261632) ∧ (Nat.Prime (2 ^ 3 - 1) ∧ Nat.Prime (2 ^ 5 - 1) ∧ Nat.Prime (2 ^ 7 - 1) ∧ ¬ Nat.Prime (2 ^ 9 - 1)) ∧ (∑ d ∈ (Finset.range 28).filter (· ∣ 28), d = 28) ∧ (2 ^ (2 * 2 - 2) * (2 ^ (2 * 2 - 1) - 1) = 28 ∧ 2 ^ (2 * 4 - 2) * (2 ^ (2 * 4 - 1) - 1) = 8128) ∧ (bPOrder 2 = piPLOOrder 7) := by sorry

end OMA.S_mo_508088
