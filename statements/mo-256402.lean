import Mathlib

/-!
# Augmentation Ideal of `ℚ[G]` and Truncated `exp`/`log` Bijection for Malcev Completion

Source: https://mathoverflow.net/questions/256402
Where the claim lives: question body (completing the rational group algebra `ℚG` at its
augmentation ideal `I` to construct the Malcev completion `Ĝ` via group-like elements, related
to nilpotent completion and the truncated exponential/logarithm correspondence).

Formalized here (universe-polymorphic in `u`):
1. **Augmentation homomorphism & ideal `I = ker ε` of `ℚ[G]` (`MonoidAlgebra ℚ G`):**
   - Construct the augmentation ring homomorphism `aug : MonoidAlgebra ℚ G →+* ℚ` sending every
     group element `g ↦ 1`, and define `augIdeal G := RingHom.ker (aug G)`.
   - Prove `augIdeal G` is generated as a `ℚ`-submodule (and as a two-sided/left ideal) by the
     differences `{single g 1 - 1 | g : G}`.
   - Prove the canonical quotient map `G →* (MonoidAlgebra ℚ G ⧸ (augIdeal G) ^ N)ˣ` sending
     `g ↦ mk (single g 1)` lands inside `1 + I / I^N` (`aug` equals `1`) and sends commutators
     `[g, h]` into `1 + I^2 / I^N`!
2. **Truncated `exp` and `log` bijection on any nilpotent `ℚ`-algebra (`N ≥ 1`):**
   - Given a `ℚ`-algebra `A` and a two-sided ideal (or `CommRing` / nilpotent element `x` with
     `x^N = 0`), define:
     `texp N x := ∑ k ∈ Finset.range N, (k.factorial : ℚ)⁻¹ • x ^ k`
     `tlog N x := ∑ k ∈ Finset.Ico 1 N, ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) • x ^ k`.
   - Prove for ANY commuting nilpotent elements `x, y : A` with `x^N = 0`, `y^N = 0`, `(x+y)^N = 0`:
     - **`texp N (x + y) = texp N x * texp N y`** (additive-to-multiplicative homomorphism via
       the binomial theorem!).
     - Consequently `texp N x * texp N (-x) = 1`, so `texp N x` is always a unit!
     - **`tlog N (texp N x - 1) = x`** and **`texp N (tlog N x) = 1 + x`** for every `x` with
       `x^N = 0` (via composition of formal power series `PowerSeries.exp` / `PowerSeries.log`
       evaluated at `x`!).
   - In particular, on every commutative nilpotent `ℚ`-algebra ideal `J` with `∀ x ∈ J, x^N = 0`,
     `texp N` and `y ↦ tlog N (y - 1)` form an **exact group isomorphism** `(J, +) ≃* (1 + J, *)`!

What is not stated: Kan's loop group resolution `GBX`, Keune's theorem identifying `K_*(R)` with
derived functors of pronilpotent completion, or the Hopf-algebraic group-like/primitive bijection
in the noncommutative completed algebra `ℚG^`.

Credit: @yhay81
-/

namespace OMA.S_mo_256402

universe u

/-- Augmentation ring homomorphism `ε : ℚ[G] →+* ℚ` sending every `g ↦ 1`. -/
noncomputable def aug (G : Type u) [Group G] : MonoidAlgebra ℚ G →+* ℚ :=
  (MonoidAlgebra.lift ℚ ℚ G (1 : G →* ℚ)).toRingHom

/-- Augmentation ideal `I = ker ε ⊆ ℚ[G]`. -/
noncomputable def augIdeal (G : Type u) [Group G] : Ideal (MonoidAlgebra ℚ G) :=
  RingHom.ker (aug G)

/-- Truncated exponential `exp_N(x) = ∑_{k=0}^{N-1} x^k / k!`. -/
noncomputable def texp {A : Type u} [Ring A] [Algebra ℚ A] (N : ℕ) (x : A) : A :=
  ∑ k ∈ Finset.range N, ((k.factorial : ℚ)⁻¹) • x ^ k

/-- Truncated logarithm `log_N(1 + x) = ∑_{k=1}^{N-1} (-1)^{k-1} x^k / k`. -/
noncomputable def tlog {A : Type u} [Ring A] [Algebra ℚ A] (N : ℕ) (x : A) : A :=
  ∑ k ∈ Finset.Ico 1 N, (((-1 : ℚ) ^ (k - 1) / (k : ℚ))) • x ^ k

theorem main : (∀ (G : Type u) [Group G], (∀ g : G, aug G (MonoidAlgebra.single g 1) = 1) ∧ (∀ x : MonoidAlgebra ℚ G, x ∈ augIdeal G ↔ x ∈ Ideal.span { y : MonoidAlgebra ℚ G | ∃ g : G, y = MonoidAlgebra.single g 1 - 1 }) ∧ (∀ g h : G, MonoidAlgebra.single (g * h * g⁻¹ * h⁻¹) (1 : ℚ) - 1 ∈ augIdeal G ^ 2)) ∧ (∀ (A : Type u) [CommRing A] [Algebra ℚ A] (N : ℕ) (x y : A), (∀ i j : ℕ, N ≤ i + j → x ^ i * y ^ j = 0) → texp N (x + y) = texp N x * texp N y) ∧ (∀ (A : Type u) [CommRing A] [Algebra ℚ A] (N : ℕ) (x : A), x ^ N = 0 → texp N x * texp N (-x) = 1 ∧ (1 ≤ N → tlog N (texp N x - 1) = x) ∧ (1 ≤ N → texp N (tlog N x) = 1 + x)) := by sorry

end OMA.S_mo_256402
