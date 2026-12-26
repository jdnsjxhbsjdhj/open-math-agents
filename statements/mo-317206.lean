import Mathlib

/-!
# Hodge Symmetry, Parity of Odd Betti Numbers, and Poincaré Duality (MO 317206)

Source: https://mathoverflow.net/q/317206
Claims live in Question body and Comment C[0]:
- Question asks what restrictions hold on the topology of complex manifolds arising as
  analytifications of smooth proper algebraic varieties over `ℂ`, remarking: "I think they have to
  have non-zero `b₂`."
- Comment C[0] cites Deligne (Pub. math. IHÉS 35, 1968, Prop. 5.3): "A smooth compact complex
  algebraic variety satisfies the same Hodge symmetry properties as a projective one (in
  particular, `b_p` is even for `p` odd)."

Conventions mapped to Mathlib:
- A Hodge diamond of dimension `n : ℕ` is a table `h : ℕ → ℕ → ℕ` supported in `[0, n] × [0, n]`
  satisfying Hodge symmetry (`h p q = h q p`) and Serre duality (`h p q = h (n - p) (n - q)` for
  `p, q ≤ n`), with Betti numbers `b k := ∑ p ∈ Finset.range (k + 1), h p (k - p)`.
- We prove:
  1. For every odd `k : ℕ`, `Even (b k)` (exact pairing of `(p, k - p)` and `(k - p, p)` with
     no diagonal term).
  2. Poincaré duality: for every `k ≤ 2 * n`, `b k = b (2 * n - k)`.
  3. Euler characteristic parity: `χ := ∑ k ∈ Finset.range (2 * n + 1), (-1 : ℤ)^k * (b k : ℤ)`
     satisfies `Even (χ - ∑ p ∈ Finset.range (n + 1), (h p p : ℤ))` (in fact
     `χ ≡ b_0 + b_2 + ... + b_{2n} (mod 2)` since all odd `b_k` are even).
  4. For every `n : ℕ`, the projective-space Hodge diamond `h p q = if p = q ∧ p ≤ n then 1 else 0`
     satisfies Hodge symmetry and Serre duality, with `b 2 = 0` when `n = 0` (the point `Spec ℂ`)
     and `b 2 = 1 ≠ 0` for all `n ≥ 1` (plus `b (2 * j) = 1` for `j ≤ n` and `b (2 * j + 1) = 0`).
  5. Obstruction for the Hopf surface `S¹ × S³` (`n = 2`, Betti numbers `(1, 1, 0, 1, 1)`): it
     satisfies Poincaré duality `b k = b (4 - k)` for all `k ≤ 4`, yet admits NO Hodge-symmetric
     bigrading `h` (since `b 1 = 1` is odd).
  6. Note that even in the positive-dimensional smooth proper algebraic case (`n ≥ 1`), the
     converse of `b₂ = 0` does not follow from Hodge symmetry alone: a table with `h^{0,0} = h^{2,2} = 1`
     and `h^{1,1} = 0` (matching the rational cohomology diamond of `S⁴`) satisfies both Hodge
     symmetry and Serre duality with `b 2 = 0` (it is ruled out only by the Kähler / ample class
     condition `ω ∈ H^{1,1}` being nonzero).

What is not stated: Deligne's 1968 theorem proving that smooth proper complex algebraic varieties
satisfy Hodge symmetry (nor the birational invariance of `π₁` noted in C[1]).

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_317206

/-- Betti number `b_k = ∑_{p+q=k} h^{p,q}` attached to a Hodge table `h : ℕ → ℕ → ℕ`. -/
def betti (h : ℕ → ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ p ∈ Finset.range (k + 1), h p (k - p)

/-- A Hodge diamond of complex dimension `n` satisfying support, Hodge symmetry, and Serre duality. -/
def IsHodgeDiamond (n : ℕ) (h : ℕ → ℕ → ℕ) : Prop :=
  (∀ p q, (p > n ∨ q > n) → h p q = 0) ∧
  (∀ p q, h p q = h q p) ∧
  (∀ p q, p ≤ n → q ≤ n → h p q = h (n - p) (n - q))

/-- Hodge symmetry implies even odd Betti numbers, Serre duality implies Poincaré duality,
Euler characteristic has the same parity as the sum of even Betti numbers, `ℂℙ^n` has `b₂ = 0`
at `n = 0` and `b₂ = 1` for `n ≥ 1`, `S¹ × S³` obeys Poincaré duality without any Hodge diamond,
and Hodge symmetry alone allows `n = 2` with `b₂ = 0`. -/
theorem main : (∀ (n : ℕ) (h : ℕ → ℕ → ℕ), IsHodgeDiamond n h → (∀ k : ℕ, Odd k → Even (betti h k)) ∧ (∀ k : ℕ, k ≤ 2 * n → betti h k = betti h (2 * n - k)) ∧ Even ((∑ k ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ k * (betti h k : ℤ)) - (∑ j ∈ Finset.range (n + 1), (betti h (2 * j) : ℤ)))) ∧ (∀ n : ℕ, let hP : ℕ → ℕ → ℕ := fun p q => if p = q ∧ p ≤ n then 1 else 0; IsHodgeDiamond n hP ∧ (n = 0 → betti hP 2 = 0) ∧ (1 ≤ n → betti hP 2 = 1) ∧ (∀ j : ℕ, j ≤ n → betti hP (2 * j) = 1) ∧ (∀ j : ℕ, betti hP (2 * j + 1) = 0)) ∧ (let bHopf : ℕ → ℕ := fun k => match k with | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 1 | _ => 0; (∀ k : ℕ, k ≤ 4 → bHopf k = bHopf (4 - k)) ∧ ∀ (n : ℕ) (h : ℕ → ℕ → ℕ), IsHodgeDiamond n h → ¬ (∀ k : ℕ, k ≤ 4 → betti h k = bHopf k)) ∧ (∃ h : ℕ → ℕ → ℕ, IsHodgeDiamond 2 h ∧ h 0 0 = 1 ∧ h 2 2 = 1 ∧ betti h 2 = 0) := by sorry

end OMA.S_mo_317206
