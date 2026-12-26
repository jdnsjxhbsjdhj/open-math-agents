import Mathlib

/-!
# Function-Field abc (Mason–Stothers), $\mathbb{F}_1$ Multiplicative-Additive Decoupling,
and Arithmetic abc/Szpiro Obstructions

Source: https://mathoverflow.net/questions/281757
- Question: "Inter-Universal Teichmuller Theory and the Field with One Element"
  Asks how Inter-Universal Teichmuller Theory (IUT) relates to the $\mathbb{F}_1$ philosophy
  in bridging the solved function-field abc/Szpiro theorems (proved via differentiation) to the
  number-field abc/Szpiro conjectures.

Conventions & Scope:
- Part 1 (Function-Field abc / Mason–Stothers Theorem & Polynomial Fermat's Last Theorem):
  Over any field $K$ of characteristic $0$, we define the squarefree polynomial radical
  `polyRad f = f / EuclideanDomain.gcd f (Polynomial.derivative f)` and its degree
  `radDeg f = (polyRad f).natDegree`. We prove:
  1. For every nonzero $f \in K[X]$, `polyRad f` is squarefree and
     `radDeg f = f.natDegree - (EuclideanDomain.gcd f (Polynomial.derivative f)).natDegree`.
  2. For coprime nonzero $A, B \in K[X]$, `radDeg (A * B) = radDeg A + radDeg B`.
  3. Mason–Stothers Theorem (Function-Field abc Theorem via Wronskian differentiation):
     for nonzero $A, B, C \in K[X]$ with `IsCoprime A B`, $A + B = C$, and not all constant,
     `max A.natDegree (max B.natDegree C.natDegree) < radDeg (A * B * C)`.
  4. Function-Field Fermat's Last Theorem: if $x^n + y^n = z^n$ for nonzero coprime
     $x, y, z \in K[X]$ not all constant, then $n \le 2$.
- Part 2 (Differential Obstruction & $\mathbb{F}_1$ Multiplicative-vs-Additive Decoupling):
  1. Every ring derivation on $\mathbb{Z}$ or $\mathbb{Q}$ is identically $0$, whereas
     `Polynomial.derivative` is a nonzero derivation on $\mathbb{Q}[X]$.
  2. Ring rigidity vs. $\mathbb{F}_1$-monoid flexibility: $\mathbb{Z}$ has a unique ring
     endomorphism (`RingHom.id ℤ`), whereas its underlying multiplicative monoid $(\mathbb{Z}, \cdot)$
     admits infinitely many distinct power endomorphisms $x \mapsto x^k$ ($k \in \mathbb{N}$),
     every one of which with $k \ge 2$ fails to preserve addition.
- Part 3 (Number-Field Radical, Failure of Exponent-1 abc over $\mathbb{Z}$, and Frey–Szpiro Bridge):
  Defining `natRad n = ∏ p ∈ n.primeFactors, p`, we prove:
  1. `Nat.Coprime a b → natRad (a * b) = natRad a * natRad b`.
  2. Explicit counterexample family $1 + (3^{2^{k+1}} - 1) = 3^{2^{k+1}}$ satisfying
     $2^{k+3} \mid 3^{2^{k+1}} - 1$ and $2^{k+2} \cdot \operatorname{rad}(abc) < 3 c$,
     showing that for every constant $K \in \mathbb{N}$ there exist coprime positive integers
     $a + b = c$ with $K \cdot \operatorname{rad}(abc) < c$ (contrasting with Mason–Stothers).
  3. Frey-curve abc-to-Szpiro bridge: for coprime positive $a + b = c$ and reals $K, \varepsilon \ge 0$,
     $c \le K \cdot \operatorname{rad}(abc)^{1+\varepsilon}$ implies the Frey discriminant bound
     $16 (abc)^2 \le 16 K^6 \operatorname{rad}(abc)^{6 + 6\varepsilon}$.
-/

namespace OMA.S_mo_281757

open Polynomial

/-- The squarefree radical `f / gcd(f, f')` of a polynomial over a field. -/
noncomputable def polyRad {K : Type*} [Field K] [DecidableEq K] (f : K[X]) : K[X] :=
  f / EuclideanDomain.gcd f (Polynomial.derivative f)

/-- The degree of the polynomial radical `polyRad f`. -/
noncomputable def radDeg {K : Type*} [Field K] [DecidableEq K] (f : K[X]) : ℕ :=
  (polyRad f).natDegree

/-- A ring derivation `D : R → R` (additive and satisfying the Leibniz rule). -/
def IsRingDerivation {R : Type*} [CommRing R] (D : R → R) : Prop :=
  (∀ x y, D (x + y) = D x + D y) ∧ (∀ x y, D (x * y) = x * D y + D x * y)

/-- The `k`-th power multiplicative monoid endomorphism `x ↦ x^k` on `ℤ`. -/
def intPowMonoidHom (k : ℕ) : ℤ →* ℤ where
  toFun x := x ^ k
  map_one' := one_pow k
  map_mul' x y := mul_pow x y k

/-- The arithmetic radical `rad(n) = ∏_{p ∣ n} p` of a natural number. -/
def natRad (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

/-- Main theorem combining the function-field Mason–Stothers abc theorem and polynomial FLT,
    the derivation obstruction and $\mathbb{F}_1$ multiplicative-additive decoupling on `ℤ`,
    the failure of exponent-1 abc over `ℤ`, and the Frey-curve abc-to-Szpiro bridge. -/
theorem main :
    -- Part 1: Function-field abc (Mason–Stothers) and polynomial Fermat's Last Theorem
    ((∀ (K : Type) [Field K] [DecidableEq K] [CharZero K] (f : K[X]), f ≠ 0 →
        Squarefree (polyRad f) ∧
        radDeg f = f.natDegree - (EuclideanDomain.gcd f (Polynomial.derivative f)).natDegree) ∧
     (∀ (K : Type) [Field K] [DecidableEq K] [CharZero K] (A B : K[X]),
        A ≠ 0 → B ≠ 0 → IsCoprime A B → radDeg (A * B) = radDeg A + radDeg B) ∧
     (∀ (K : Type) [Field K] [DecidableEq K] [CharZero K] (A B C : K[X]),
        A ≠ 0 → B ≠ 0 → C ≠ 0 → IsCoprime A B → A + B = C →
        (0 < A.natDegree ∨ 0 < B.natDegree ∨ 0 < C.natDegree) →
        max A.natDegree (max B.natDegree C.natDegree) < radDeg (A * B * C)) ∧
     (∀ (K : Type) [Field K] [DecidableEq K] [CharZero K] (x y z : K[X]) (n : ℕ),
        x ≠ 0 → y ≠ 0 → z ≠ 0 → IsCoprime x y →
        (0 < x.natDegree ∨ 0 < y.natDegree ∨ 0 < z.natDegree) →
        x ^ n + y ^ n = z ^ n → n ≤ 2)) ∧
    -- Part 2: Differential obstruction on ℤ/ℚ & F₁ multiplicative-vs-additive decoupling
    ((∀ D : ℤ → ℤ, IsRingDerivation D → ∀ n : ℤ, D n = 0) ∧
     (∀ D : ℚ → ℚ, IsRingDerivation D → ∀ q : ℚ, D q = 0) ∧
     (IsRingDerivation (Polynomial.derivative : ℚ[X] → ℚ[X]) ∧
        ∃ f : ℚ[X], Polynomial.derivative f ≠ 0) ∧
     (∀ φ : ℤ →+* ℤ, φ = RingHom.id ℤ) ∧
     (Function.Injective intPowMonoidHom ∧
        ∀ k : ℕ, 2 ≤ k → intPowMonoidHom k (1 + 1) ≠ intPowMonoidHom k 1 + intPowMonoidHom k 1)) ∧
    -- Part 3: Arithmetic radical, failure of exponent-1 abc over ℤ, and Frey–Szpiro bridge
    ((∀ a b : ℕ, Nat.Coprime a b → natRad (a * b) = natRad a * natRad b) ∧
     (∀ k : ℕ,
        let a : ℕ := 1
        let b : ℕ := 3 ^ (2 ^ (k + 1)) - 1
        let c : ℕ := 3 ^ (2 ^ (k + 1))
        0 < a ∧ 0 < b ∧ 0 < c ∧ a + b = c ∧
        Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime a c ∧
        2 ^ (k + 3) ∣ b ∧ 2 ^ (k + 2) * natRad (a * b * c) < 3 * c) ∧
     (∀ K : ℕ, ∃ a b c : ℕ,
        0 < a ∧ 0 < b ∧ 0 < c ∧ a + b = c ∧
        Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime a c ∧
        K * natRad (a * b * c) < c) ∧
     (∀ (a b c : ℕ) (K ε : ℝ),
        0 < a → 0 < b → 0 < c → a + b = c →
        0 ≤ K → 0 ≤ ε →
        (c : ℝ) ≤ K * (natRad (a * b * c) : ℝ) ^ ((1 : ℝ) + ε) →
        ((16 * (a * b * c) ^ 2 : ℕ) : ℝ) ≤
          16 * K ^ 6 * (natRad (a * b * c) : ℝ) ^ ((6 : ℝ) + 6 * ε))) := by
  sorry

end OMA.S_mo_281757
