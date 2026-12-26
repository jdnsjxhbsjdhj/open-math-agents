import Mathlib

/-!
# Valuation Scaling under Ramified Extensions for Semistable Reduction

Source: https://mathoverflow.net/questions/94999 (question body on why passing
to a field extension `L / K` yields a semistable model of a curve over a
Dedekind domain).

Given a valuation `v : Kˣ →+ ℤ` extended to `w : Lˣ →+ ℤ` with ramification
index `e ≥ 1` (`∀ x, w (ι x) = (e : ℤ) * v x`), and a divisibility modulus
`m ≥ 1` (e.g., `m = 12` for minimal Weierstrass discriminants of elliptic
curves, or the lcm of component multiplicities of a curve's special fiber):
1. For every `x : Kˣ`, `m ∣ e → (m : ℤ) ∣ w (ι x)`.
2. For any finite set of integer valuations `S : Finset ℤ` and any modulus
   `m ≥ 1`, choosing `e = m` guarantees `(m : ℤ) ∣ (e : ℤ) * d` for all `d ∈ S`,
   so every `(e * d)` is divisible by `m` (clearing `m`-th roots of uniformizers).
3. Fundamental identity `∑ i ∈ s, e i * f i = n` with `e i ≥ 1`, `f i ≥ 1`
   implies `s.card ≤ n` and `∀ i ∈ s, e i ≤ n ∧ f i ≤ n`.

What is not formalized: the Deligne–Mumford semistable reduction theorem or
monodromy criteria for semistable reduction of curves of genus `g > 1`.

Credit: @yhay81
-/

namespace OMA.S_mo_94999

theorem main : (∀ (K L : Type) [CommGroup K] [CommGroup L] (ι : K →* L) (v : K →* Multiplicative ℤ) (w : L →* Multiplicative ℤ) (e m : ℕ), (∀ x : K, Multiplicative.toAdd (w (ι x)) = (e : ℤ) * Multiplicative.toAdd (v x)) → m ∣ e → ∀ x : K, (m : ℤ) ∣ Multiplicative.toAdd (w (ι x))) ∧ (∀ (m : ℕ) (S : Finset ℤ), ∃ e : ℕ, (m = 0 ∨ 0 < e) ∧ m ∣ e ∧ ∀ d ∈ S, (m : ℤ) ∣ (e : ℤ) * d) ∧ (∀ (α : Type) (s : Finset α) (e f : α → ℕ) (n : ℕ), (∀ i ∈ s, 1 ≤ e i ∧ 1 ≤ f i) → (∑ i ∈ s, e i * f i) = n → s.card ≤ n ∧ ∀ i ∈ s, e i ≤ n ∧ f i ≤ n) := by sorry

end OMA.S_mo_94999
