import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Finsupp.Interval
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt

/-!
# Normally ordered products with a cubic deformation

Source: https://mathoverflow.net/questions/155720
Question by Del Don, proof by @siddsg7.

Use the oscillator expansion, coefficientwise, with a formal radial
variable q. Thus a product means V₁ q^H V₂. On an external state of
energy h this differs from V₁(q^H V₂ q^(-H)) by q^h. No convergence
at coincident points, or existence as bounded operators, is assumed.

Occupation p at index i refers to the positive mode i+1. In the
unnormalized polynomial basis, creation is multiplication by a variable
and annihilation is differentiation in it. A normal symbol S r s is the
coefficient of creators^r annihilators^s. Outer normal ordering means
ordinary commutative multiplication before quantizing. For the question
take c(k) = α exp(-ikx)/√k and d(k) = -α exp(ikx)/√k for positive k.
The cubic coefficient is doubled precisely for two distinct modes in the
pair. The mode difference implements the Kronecker delta.

The matrix entry from s to r sums over leftover occupation l after
differentiation: annihilate s-l, then create r-l, gaining s! / l!.
The inverse recursion below subtracts all terms except l = 0. This
gives the unique normally ordered oscillator expansion of every radial
coefficient. To remove the spectator q^h use normal (slice P Q m)
at Laurent degree m. There are no terms below -h even in its normal
symbol for fixed annihilator index s of energy h. More insertions use
a separate energy index per gap.

In the vacuum two-point function *every* mixed cubic correction drops
out. The resulting finite sum at degree n is the coefficient of q^n
in ∏_{k≥1} exp(d₁(k)c₂(k) q^k). For charges α,-α at x,y this is the
ordinary free answer (1-q exp(i(x-y)))^(-α²).
-/

namespace OMA.S_mo_155720

abbrev Occ := ℕ →₀ ℕ
abbrev Symbol := Occ → Occ → ℂ
abbrev Amplitude := ℕ → ℂ

noncomputable def energy : Occ →+ ℕ := Finsupp.weight (fun i : ℕ => i+1)
noncomputable def fact (r : Occ) : ℂ := ∏ i ∈ r.support, (Nat.factorial (r i) : ℂ)

noncomputable def modes (n : ℕ) : Finset Occ :=
  (Finset.Iic (∑ i ∈ Finset.range n, Finsupp.single i n : Occ)).filter
    (fun p => energy p = n)

noncomputable def bare (c d : Amplitude) (r s : Occ) : ℂ :=
  if r.degree = 1 ∧ s = 0 then c (energy r)
  else if s.degree = 1 ∧ r = 0 then d (energy s) else 0

noncomputable def cubic (c d : Amplitude) (r s : Occ) : ℂ :=
  bare c d r s +
    if r.degree = 2 ∧ s.degree = 1 ∧ energy s < energy r then
      (if r.support.card = 1 then 1 else 2) * c (energy r - energy s)
    else if s.degree = 2 ∧ r.degree = 1 ∧ energy r < energy s then
      (if s.support.card = 1 then 1 else 2) * d (energy s - energy r)
    else 0

noncomputable def power (P : Symbol) : ℕ → Symbol
  | 0 => fun r s => if r = 0 ∧ s = 0 then 1 else 0
  | n+1 => fun r s => ∑ u ∈ Finset.Iic r, ∑ v ∈ Finset.Iic s,
      P u v * power P n (r-u) (s-v)

noncomputable def expSymbol (P : Symbol) (r s : Occ) : ℂ :=
  ∑ n ∈ Finset.range (r.degree + s.degree + 1), power P n r s / Nat.factorial n

noncomputable def matrixOf (S : Symbol) (r s : Occ) : ℂ :=
  fact s * ∑ l ∈ Finset.Iic (r ⊓ s), S (r-l) (s-l) / fact l

noncomputable def vertex (P : Symbol) : Symbol := matrixOf (expSymbol P)

noncomputable def radial (P Q : Symbol) (n : ℕ) (r s : Occ) : ℂ :=
  ∑ t ∈ modes n, vertex P r t * vertex Q t s

noncomputable def solve (M : Symbol) : ℕ → Symbol
  | 0 => fun _ _ => 0
  | k+1 => fun r s => M r s / fact s -
      ∑ l ∈ (Finset.Iic (r ⊓ s)).erase 0, solve M k (r-l) (s-l) / fact l

noncomputable def normal (M : Symbol) (r s : Occ) : ℂ :=
  solve M (r.degree + 1) r s

noncomputable def coherent (a : Amplitude) (r : Occ) : ℂ :=
  ∏ i ∈ r.support, a (i+1) ^ r i / (Nat.factorial (r i) : ℂ)

noncomputable def plus (a x : ℝ) (k : ℕ) : ℂ :=
  a * Complex.exp (-Complex.I * k * x) / (Real.sqrt k : ℂ)

noncomputable def minus (a x : ℝ) (k : ℕ) : ℂ :=
  -a * Complex.exp (Complex.I * k * x) / (Real.sqrt k : ℂ)

noncomputable def insertion (a x : ℝ) : Symbol := cubic (plus a x) (minus a x)

noncomputable def twoPoint (a x y : ℝ) (n : ℕ) : ℂ :=
  ∑ t ∈ modes n, ∏ i ∈ t.support,
    ((a : ℂ)^2 * Complex.exp (Complex.I * ((i+1 : ℕ) : ℂ) * ((x : ℂ)-y)) /
      ((i+1 : ℕ) : ℂ)) ^ t i / (Nat.factorial (t i) : ℂ)

noncomputable def slice (P Q : Symbol) (m : ℤ) (r s : Occ) : ℂ :=
  if m + (energy s : ℤ) < 0 then 0 else radial P Q (m + (energy s : ℤ)).toNat r s

def ProductExpansion : Prop :=
  ∀ (P Q : Symbol) (m : ℤ) (r s : Occ),
    let R := normal (slice P Q m)
    (m + (energy s : ℤ) < 0 → matrixOf R r s = 0 ∧ R r s = 0) ∧
    (∀ n : ℕ, m + (energy s : ℤ) = n → matrixOf R r s = radial P Q n r s)

def RadialShift : Prop :=
  ∀ z : ℂ, z ≠ 0 → ∀ (P : Symbol) (c d : Amplitude) (n : ℕ) (r s : Occ),
    radial P (cubic (fun k => z^k * c k) (fun k => d k / z^k)) n r s =
      z^n / z^(energy s) * radial P (cubic c d) n r s

def Claim : Prop :=
  ProductExpansion ∧ RadialShift ∧
  (∀ (a x y : ℝ) (n : ℕ), radial (insertion a x) (insertion (-a) y) n 0 0 = twoPoint a x y n) ∧
  (∀ c d : Amplitude, cubic c d 0 0 = 0) ∧
  (∀ (n : ℕ) (r : Occ), r ∈ modes n ↔ energy r = n) ∧
  (∀ (P : Symbol), P 0 0 = 0 → ∀ (n : ℕ) (r s : Occ),
    r.degree + s.degree < n → power P n r s = 0) ∧
  (∀ M S : Symbol, matrixOf S = M ↔ S = normal M) ∧
  (∀ (c d e f : Amplitude) (n : ℕ),
    let M := radial (cubic c d) (cubic e f) n
    matrixOf (normal M) = M ∧
    M 0 0 = radial (bare c d) (bare e f) n 0 0 ∧
    M 0 0 = ∑ t ∈ modes n, fact t * coherent d t * coherent e t)

theorem main : Claim := by
  sorry
end OMA.S_mo_155720
