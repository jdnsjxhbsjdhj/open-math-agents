import Mathlib

namespace OMA.S_mo_349577

/-!
# KdV hierarchy: Lax-pair derivation, trace isospectrality, Baker-Akhiezer wave, and Hirota 1-soliton

Source: https://mathoverflow.net/q/349577 (question body recalls Kac's tau-function / Hirota
bilinear formalism for KP and KdV hierarchies and the KdV wavefunction equations
d psi / d t_n = (L^{n+1/2})_+ psi and L psi = z psi).

Formalized here are the exact algebraic and analytic identities of the KdV Lax pair and Hirota
bilinear operator:
(1) exact Lax-commutator derivation law in any associative ring A: [B, L * M] = [B, L] * M +
    L * [B, M], power rule [B, L^n] = sum_{k=0}^{n-1} L^k * [B, L] * L^{n-1-k}, and exact
    isospectral trace conservation trace([B, L^n]) = 0 for square matrices over any commutative
    ring;
(2) exact Baker-Akhiezer plane-wave compatibility for psi(t, x) = exp(k * x - 4 * k^3 * t):
    L psi = d_x^2 psi = k^2 * psi (eigenvalue z = k^2!) and d_t psi = -4 * d_x^3 psi
    (exact KdV dispersion relation omega = -4 * k^3!);
(3) exact Hirota bilinear operators D_1(f, g) = f' * g - f * g' and
    D_2(f, g) = f'' * g - 2 * f' * g' + f * g'': antisymmetry D_1(g, f) = -D_1(f, g),
    D_1(f, f) = 0, symmetry D_2(g, f) = D_2(f, g), and logarithmic-derivative formula
    D_1(f, g) / (f * g) = f'/f - g'/g;
(4) exact KdV 1-soliton Hirota bilinear equation: for tau(x, t) = 1 + exp(k * x - k^3 * t),
    tau * (tau_{xt} + tau_{xxxx}) - tau_x * tau_t - 4 * tau_x * tau_{xxx} + 3 * tau_{xx}^2 = 0
    identically for all k, x, t in R!

Not formalized: highest-weight representations L(Lambda_0) of affine sl_2-hat, vertex-operator
constructions, or the full infinite hierarchy of higher times t_n.

Credit: @yhay81
-/

universe u

def comm {A : Type u} [Ring A] (B X : A) : A := B * X - X * B

noncomputable def kdvBA (k t x : ℝ) : ℝ := Real.exp (k * x - 4 * k ^ 3 * t)

noncomputable def hirotaTau (k x t : ℝ) : ℝ := 1 + Real.exp (k * x - k ^ 3 * t)

def hirotaD1 (f f' g g' : ℝ) : ℝ := f' * g - f * g'
def hirotaD2 (f f' f'' g g' g'' : ℝ) : ℝ := f'' * g - 2 * f' * g' + f * g''

theorem main : (∀ (A : Type u) [Ring A] (B L M : A) (n : ℕ), comm B (L * M) = comm B L * M + L * comm B M ∧ comm B (L ^ n) = ∑ k ∈ Finset.range n, L ^ k * comm B L * L ^ (n - 1 - k)) ∧ (∀ (R : Type u) [CommRing R] (n m : ℕ) (B L : Matrix (Fin m) (Fin m) R), Matrix.trace (comm B (L ^ n)) = 0) ∧ (∀ (k t x : ℝ), deriv (deriv (kdvBA k t)) x = k ^ 2 * kdvBA k t x ∧ deriv (fun s => kdvBA k s x) t = -4 * deriv (deriv (deriv (kdvBA k t))) x) ∧ (∀ (f f' f'' g g' g'' : ℝ), hirotaD1 g g' f f' = -hirotaD1 f f' g g' ∧ hirotaD1 f f' f f' = 0 ∧ hirotaD2 g g' g'' f f' f'' = hirotaD2 f f' f'' g g' g'' ∧ (f ≠ 0 → g ≠ 0 → hirotaD1 f f' g g' / (f * g) = g' / (-g) + f' / f)) ∧ (∀ (k x t : ℝ), let τ := hirotaTau k x t; let e := Real.exp (k * x - k ^ 3 * t); let τx := k * e; let τt := -k ^ 3 * e; let τxt := -k ^ 4 * e; let τxx := k ^ 2 * e; let τxxx := k ^ 3 * e; let τxxxx := k ^ 4 * e; τ * (τxt + τxxxx) - τx * τt - 4 * τx * τxxx + 3 * τxx ^ 2 = 0 ∧ deriv (fun s => hirotaTau k s t) x = τx ∧ deriv (fun s => hirotaTau k x s) t = τt) := by sorry

end OMA.S_mo_349577
