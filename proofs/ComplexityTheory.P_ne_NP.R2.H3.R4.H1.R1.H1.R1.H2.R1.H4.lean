import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1_H2_R1
import Mathlib

/-
Single-file Left to Solve port generated from atlas-lean commit
`7d281000a1f0f372adbb3271796ff9166787cb02` and the adapted raw Host and Compile
files in this work directory.

All contributing source files retain their original copyright and license notices.
The source is Apache-2.0; see the repository LICENSE and NOTICE. Every module was
modified mechanically to remove module-system imports and visibility syntax for
the local single-file toolchain. adapted/Host.lean and adapted/Compile.lean also
contain prominent functional adaptation notices. No source file is represented as
verified merely because it was concatenated.
-/

/- BEGIN PORT SOURCE library/CSLibExt/Algorithms/Lean/NumberTheory/AKS/Spec.lean SHA256 131cdc9958e4491d33849aa550b81846963e453d68e45ccd34d7a512a4484e9d
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# The AKS primality test

The deterministic primality test of Agrawal, Kayal and Saxena as a Boolean function of `n`.
Write $L = \operatorname{size}(n)$ for the number of binary digits of $n$, so that
$2^{L-1} \le n < 2^L$ for $n \ge 1$. On input $n$ the test

1. rejects $n < 2$;
2. rejects $n$ if it is a perfect power $a^b$ with $b \ge 2$;
3. finds the least $r \ge 2$ such that $n^k \not\equiv 1 \pmod r$ for $1 \le k \le L^2$
   (`aksR`, searching at most up to $L^5 + 3$);
4. rejects $n$ if some $a$ with $2 \le a \le \min(r, n - 1)$ has $\gcd(a, n) > 1$;
5. accepts $n$ if $n \le r$;
6. accepts $n$ exactly when $(X + a)^n \equiv X^n + a$ in $(\mathbb{Z}/n\mathbb{Z})[X]/(X^r - 1)$
   for every $a$ with $1 \le a \le \lfloor \sqrt{r L^2} \rfloor + 1$.

This form of the test is derived here from the algorithm of the paper (p. 784). It uses
$L \ge \log_2 n$ in place of $\log_2 n$, and the least $r$ for which every power $n^k$ with
$k \le L^2$ avoids $1$ modulo $r$: such an $r$ either shares a factor with $n$, which step 4
detects, or has $\operatorname{ord}_r(n) > L^2$. It checks
$\lfloor \sqrt{r L^2} \rfloor + 1$ congruences in place of the paper's
$\lfloor \sqrt{\varphi(r)} \log_2 n \rfloor$.

## References

* [M. Agrawal, N. Kayal and N. Saxena, *PRIMES is in P* (the algorithm, p. 784)][agrawal2004primes]
-/

section

namespace Cslib.Algorithms.Lean.AKS

open Polynomial

/-- **Perfect powers.** A natural number $n$ is a perfect power when $n = a^b$ for some natural
numbers $a$ and $b \ge 2$. In particular $0 = 0^2$ and $1 = 1^2$ are perfect powers.

Source: [M. Agrawal, N. Kayal and N. Saxena, *PRIMES is in P* (step 1 of the algorithm,
p. 784)][agrawal2004primes]. -/
def IsPerfectPower (n : ℕ) : Prop := ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = n

/-- **AKS moduli.** Let $n$ be a natural number with $s$ binary digits. A natural number $r$ is an
AKS modulus for $n$ when $n^k \bmod r \ne 1$ for every $k$ with $1 \le k \le s^2$. For $r \ge 2$
coprime to $n$ this says that the multiplicative order of $n$ modulo $r$ exceeds $s^2$, and every
divisor $r \ge 2$ of $n$ is an AKS modulus for $n$.

Source: derived here, adapting step 2 of the algorithm of [M. Agrawal, N. Kayal and N. Saxena,
*PRIMES is in P* (p. 784)][agrawal2004primes], which asks for the order of $n$ modulo $r$ to exceed
$\log_2^2 n$, with $s$ in place of $\log_2 n$. -/
def IsGoodModulus (n r : ℕ) : Prop := ∀ k ∈ Finset.Icc 1 (Nat.size n ^ 2), n ^ k % r ≠ 1

instance (n r : ℕ) : Decidable (IsGoodModulus n r) := by
  unfold IsGoodModulus; infer_instance

/- **Bounded search for an AKS modulus.** Starting from `r`, return the first AKS modulus for
`n` among `r, r + 1, …, r + fuel - 1`, or `r + fuel` if there is none. -/
def aksRAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | fuel + 1, r => if IsGoodModulus n r then r else aksRAux n fuel (r + 1)

/-- **The AKS modulus.** Let $n$ be a natural number with $s$ binary digits. The AKS modulus of $n$
is the least $r$ with $2 \le r \le s^5 + 3$ such that $n^k \bmod r \ne 1$ for every $k$ with
$1 \le k \le s^2$, and $s^5 + 4$ if there is no such $r$ (which does not happen for $n \ge 2$).

Source: derived here, adapting step 2 of the algorithm of [M. Agrawal, N. Kayal and N. Saxena,
*PRIMES is in P* (p. 784)][agrawal2004primes], with $s$ in place of $\log_2 n$ and a search bounded
by $s^5 + 3$. -/
def aksR (n : ℕ) : ℕ := aksRAux n (Nat.size n ^ 5 + 2) 2

/-- **The number of AKS congruences.** For natural numbers $n$ and $r$, where $n$ has $s$ binary
digits, the AKS congruence bound is $\lfloor \sqrt{r s^2} \rfloor + 1$.

Source: derived here, in place of the bound $\lfloor \sqrt{\varphi(r)} \log_2 n \rfloor$ of step 5
of the algorithm of [M. Agrawal, N. Kayal and N. Saxena, *PRIMES is in P*
(p. 784)][agrawal2004primes]. -/
def congBound (n r : ℕ) : ℕ := Nat.sqrt (r * Nat.size n ^ 2) + 1

/-- **The AKS congruence.** For natural numbers $n$, $r$ and $a$, the AKS congruence holds when
$(X + a)^n$ and $X^n + a$ have the same remainder modulo $X^r - 1$ in $(\mathbb{Z}/n\mathbb{Z})[X]$.
For $r \ge 1$ the polynomial $X^r - 1$ is monic and this is the congruence
$(X + a)^n \equiv X^n + a \pmod{X^r - 1, n}$. For $r = 0$ and $n \ge 2$ the divisor $X^0 - 1 = 0$ is
not monic, the remainder leaves both sides unchanged, and the condition is $(X + a)^n = X^n + a$ in
$(\mathbb{Z}/n\mathbb{Z})[X]$.

Source: [M. Agrawal, N. Kayal and N. Saxena, *PRIMES is in P* (step 5 of the algorithm,
p. 784)][agrawal2004primes]. -/
def CongHolds (n r a : ℕ) : Prop :=
  ((X + C (a : ZMod n)) ^ n) %ₘ (X ^ r - 1) = (X ^ n + C (a : ZMod n)) %ₘ (X ^ r - 1)

/-- **Small common factors.** For natural numbers $n$ and $r$, $n$ has a small common factor up to
$r$ when some $a$ with $2 \le a \le \min(r, n - 1)$ has $\gcd(a, n) > 1$.

Source: derived here, adapting step 3 of the algorithm of [M. Agrawal, N. Kayal and N. Saxena,
*PRIMES is in P* (p. 784)][agrawal2004primes], which asks for $1 < \gcd(a, n) < n$ for some
$a \le r$. -/
def HasSmallFactor (n r : ℕ) : Prop := ∃ a ∈ Finset.Icc 2 (min r (n - 1)), 1 < Nat.gcd a n

open Classical in
/-- **The AKS primality test.** Let $n$ be a natural number with $s$ binary digits, and let $r$ be
the least $r$ with $2 \le r \le s^5 + 3$ such that $n^k \bmod r \ne 1$ for every $k$ with
$1 \le k \le s^2$ (or $s^5 + 4$ if there is none). The AKS test accepts $n$ exactly when $n \ge 2$;
$n$ is not of the form $a^b$ with $b \ge 2$; no $a$ with $2 \le a \le \min(r, n - 1)$ has
$\gcd(a, n) > 1$; and either $n \le r$, or $(X + a)^n$ and $X^n + a$ have the same remainder modulo
$X^r - 1$ in $(\mathbb{Z}/n\mathbb{Z})[X]$ for every $a$ with
$1 \le a \le \lfloor \sqrt{r s^2} \rfloor + 1$.

Source: derived here, adapting the algorithm of [M. Agrawal, N. Kayal and N. Saxena, *PRIMES is in
P* (p. 784)][agrawal2004primes]: $s$ replaces $\log_2 n$, $\lfloor \sqrt{r s^2} \rfloor + 1$
congruences replace $\lfloor \sqrt{\varphi(r)} \log_2 n \rfloor$, the gcd step stops at
$\min(r, n - 1)$, and the search for $r$ stops at $s^5 + 3$. -/
noncomputable def aksTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && !decide (IsPerfectPower n) && !decide (HasSmallFactor n (aksR n)) &&
    (decide (n ≤ aksR n) ||
      decide (∀ a ∈ Finset.Icc 1 (congBound n (aksR n)), CongHolds n (aksR n) a))

end Cslib.Algorithms.Lean.AKS

/- END PORT SOURCE library/CSLibExt/Algorithms/Lean/NumberTheory/AKS/Spec.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Algorithms/Lean/NumberTheory/AKS/Main/Introspective.lean SHA256 10ed7dd688e761f4fc48e39f465b77b0cdf26f4869490301447acb81bbbeea8f
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# Introspective exponents

Let $p$ be a prime, $F$ a field containing $\mathbb{Z}/p\mathbb{Z}$, and $r \ge 1$. An exponent
$m$ is *introspective* for a polynomial $f \in (\mathbb{Z}/p\mathbb{Z})[X]$ when
$f(y)^m = f(y^m)$ for every $r$-th root of unity $y \in F$. This is the form, evaluated at the
roots of unity of $F$, of the notion of Agrawal, Kayal and Saxena (Definition 4.4), who ask for
$f(X)^m \equiv f(X^m) \pmod{X^r - 1, p}$; the congruence implies the property here, and the
property here is all the counting argument uses.

Introspective exponents are closed under products (Lemma 4.5), the polynomials for which an
exponent is introspective are closed under products (Lemma 4.6), $p$ is introspective for every
polynomial, and $m / p$ is introspective whenever $m$ is and $p \mid m$ (injectivity of the
Frobenius map of $F$). Every AKS congruence `CongHolds n r a` with $p \mid n$ makes $n$
introspective for $X + a$.

## References

* Manindra Agrawal, Neeraj Kayal, and Nitin Saxena, "PRIMES is in P", *Annals of Mathematics*
  **160** (2004), 781–793, Definition 4.4 and Lemmas 4.5 and 4.6.
-/

section

namespace Cslib.Algorithms.Lean.AKS

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]

/- **Introspective exponents.** The exponent $m$ is introspective for
$f \in (\mathbb{Z}/p\mathbb{Z})[X]$ with respect to $r$ in the field $F$ when $f(y)^m = f(y^m)$
for every $y \in F$ with $y^r = 1$ (Agrawal, Kayal and Saxena, Definition 4.4, evaluated at the
$r$-th roots of unity of $F$). -/
def Introspective (r m : ℕ) (f : (ZMod p)[X]) : Prop :=
  ∀ y : F, y ^ r = 1 → aeval y f ^ m = aeval (y ^ m) f

variable {F}

/- **Products of introspective exponents.** If $m$ and $m'$ are introspective for $f$, so is
$m m'$ (Agrawal, Kayal and Saxena, Lemma 4.5). -/
theorem Introspective.mul_exp {r m m' : ℕ} {f : (ZMod p)[X]} (h : Introspective F r m f)
    (h' : Introspective F r m' f) : Introspective F r (m * m') f := by
  intro y hy
  have hym : (y ^ m) ^ r = 1 := by rw [← pow_mul, mul_comm, pow_mul, hy, one_pow]
  rw [pow_mul, h y hy, h' (y ^ m) hym, pow_mul]

/- **The exponent one is introspective.** The exponent $1$ is introspective for every
polynomial. -/
theorem introspective_one_exp (r : ℕ) (f : (ZMod p)[X]) : Introspective F r 1 f := by
  intro y _
  simp

/- **Powers of an introspective exponent.** If $m$ is introspective for $f$, so is every power
$m^i$. -/
theorem Introspective.pow {r m : ℕ} {f : (ZMod p)[X]} (h : Introspective F r m f) (i : ℕ) :
    Introspective F r (m ^ i) f := by
  induction i with
  | zero => simpa using introspective_one_exp (F := F) r f
  | succ i ih =>
    rw [pow_succ]
    exact ih.mul_exp h

/- **Products of polynomials.** If $m$ is introspective for $f$ and for $g$, it is
introspective for $f g$ (Agrawal, Kayal and Saxena, Lemma 4.6). -/
theorem Introspective.mul_poly {r m : ℕ} {f g : (ZMod p)[X]} (hf : Introspective F r m f)
    (hg : Introspective F r m g) : Introspective F r m (f * g) := by
  intro y hy
  rw [map_mul, map_mul, mul_pow, hf y hy, hg y hy]

/- **The constant polynomial one.** Every exponent is introspective for the polynomial $1$. -/
theorem introspective_one_poly (r m : ℕ) : Introspective F r m (1 : (ZMod p)[X]) := by
  intro y _
  simp

/- **Finite products of polynomials.** If $m$ is introspective for every $f_i$ with $i \in s$,
it is introspective for $\prod_{i \in s} f_i$ (Agrawal, Kayal and Saxena, Lemma 4.6). -/
theorem introspective_prod {ι : Type*} (s : Finset ι) (f : ι → (ZMod p)[X]) {r m : ℕ}
    (h : ∀ i ∈ s, Introspective F r m (f i)) : Introspective F r m (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using introspective_one_poly (F := F) r m
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul_poly
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/- **Frobenius on evaluations.** For $f \in (\mathbb{Z}/p\mathbb{Z})[X]$ and $y \in F$,
$f(y)^p = f(y^p)$. -/
theorem aeval_pow_prime_zmod (y : F) (f : (ZMod p)[X]) : aeval y f ^ p = aeval (y ^ p) f := by
  rw [← map_pow, ← ZMod.expand_card, expand_aeval]

/- **The characteristic is introspective.** The prime $p$ is introspective for every
polynomial over $\mathbb{Z}/p\mathbb{Z}$. -/
theorem introspective_prime (r : ℕ) (f : (ZMod p)[X]) : Introspective F r p f :=
  fun y _ => aeval_pow_prime_zmod y f

/- **Dividing an introspective exponent by the characteristic.** If $p \mid m$ and $m$ is
introspective for $f$, then so is $m / p$, because the Frobenius map of $F$ is injective. -/
theorem Introspective.div_prime {r m : ℕ} {f : (ZMod p)[X]} (hpm : p ∣ m)
    (h : Introspective F r m f) : Introspective F r (m / p) f := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  intro y hy
  obtain ⟨k, rfl⟩ := hpm
  rw [Nat.mul_div_cancel_left k hp.out.pos]
  apply frobenius_inj F p
  simp only [frobenius_def]
  rw [aeval_pow_prime_zmod, ← pow_mul, ← pow_mul, mul_comm k p, h y hy]

/- **AKS congruences give introspective exponents.** If $p \mid n$ and
$(X + a)^n \equiv X^n + a \pmod{X^r - 1}$ in $(\mathbb{Z}/n\mathbb{Z})[X]$, then $n$ is
introspective for $X + a$ over $\mathbb{Z}/p\mathbb{Z}$ (Agrawal, Kayal and Saxena, §4, the
congruences of step 5 of the algorithm read modulo $p$). -/
theorem introspective_of_congHolds {n r a : ℕ} (hpn : p ∣ n) (h : CongHolds n r a) :
    Introspective F r n (X + C (a : ZMod p)) := by
  intro y hy
  let φ : ZMod n →+* F := (algebraMap (ZMod p) F).comp (ZMod.castHom hpn (ZMod p))
  have key : ∀ g : (ZMod n)[X], eval₂ φ y (g %ₘ (X ^ r - 1)) = eval₂ φ y g := by
    intro g
    rw [modByMonic_eq_sub_mul_div, eval₂_sub, eval₂_mul]
    simp [hy]
  have h2 := congrArg (eval₂ φ y) h
  rw [key, key, eval₂_pow, eval₂_add, eval₂_add, eval₂_X, eval₂_C, eval₂_X_pow] at h2
  simpa [φ] using h2

end Cslib.Algorithms.Lean.AKS

/- END PORT SOURCE library/CSLibExt/Algorithms/Lean/NumberTheory/AKS/Main/Introspective.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Algorithms/Lean/NumberTheory/AKS/Main/Counting.lean SHA256 4b342d389636d13c71c0547da83a5e65d3d58b70c0573bd9e109c2c2fe9358e8
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# The two counting bounds of the AKS proof

Let $\zeta$ be a primitive $r$-th root of unity in a field $F$ containing
$\mathbb{Z}/p\mathbb{Z}$, and consider the values at $\zeta$ of the products of distinct linear
polynomials $X - b$, $b \in B$, for a set $B$ of introspective linear factors.

* Lower bound (Agrawal, Kayal and Saxena, Lemma 4.7): if the introspective exponents take at
  least $t$ residues modulo $r$, two polynomials of degree less than $t$ with the same value at
  $\zeta$ are equal, so when $|B| < t$ the $2^{|B|}$ products over the subsets of $B$ take
  $2^{|B|}$ distinct values.
* Upper bound (Lemma 4.8): if two distinct introspective exponents $m_1 \ne m_2$ are congruent
  modulo $r$, every such value is a root of $Y^{m_1} - Y^{m_2}$, so there are at most
  $\max(m_1, m_2)$ of them.

## References

* Manindra Agrawal, Neeraj Kayal, and Nitin Saxena, "PRIMES is in P", *Annals of Mathematics*
  **160** (2004), 781–793, Lemmas 4.7 and 4.8.
-/

section

namespace Cslib.Algorithms.Lean.AKS

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]

/- **Polynomials of small degree are determined by their value at `ζ`.** Let $\zeta$ be a
primitive $r$-th root of unity and let every $u$ in a finite set $T$ of residues $u < r$ be the
residue modulo $r$ of an exponent $m$ with property `good`. If every `good` exponent is
introspective for $f$ and for $g$, both of degree less than $|T|$, and $f(\zeta) = g(\zeta)$, then
$f = g$: the difference vanishes at the $|T|$ distinct powers $\zeta^u$ (Agrawal, Kayal and Saxena,
Lemma 4.7). -/
theorem introspective_eq_of_aeval_eq {ζ : F} {r : ℕ} (hζ : IsPrimitiveRoot ζ r)
    (good : ℕ → Prop) (T : Finset ℕ) (hT : ∀ u ∈ T, u < r ∧ ∃ m, good m ∧ m % r = u)
    {f g : (ZMod p)[X]} (hf : ∀ m, good m → Introspective F r m f)
    (hg : ∀ m, good m → Introspective F r m g) (hdf : f.natDegree < T.card)
    (hdg : g.natDegree < T.card) (heq : aeval ζ f = aeval ζ g) : f = g := by
  classical
  set Q : F[X] := (f - g).map (algebraMap (ZMod p) F) with hQ
  by_cases hQ0 : Q = 0
  · have : f - g = 0 := by
      apply map_injective (algebraMap (ZMod p) F) (algebraMap (ZMod p) F).injective
      rw [← hQ, hQ0, Polynomial.map_zero]
    exact sub_eq_zero.mp this
  exfalso
  have hsub : (T.image (fun u => ζ ^ u)).val ⊆ Q.roots := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨-, m, hm, hmu⟩ := hT u hu
    rw [mem_roots hQ0, IsRoot, hQ, eval_map_algebraMap, map_sub, ← hmu,
      ← pow_eq_pow_mod m hζ.pow_eq_one, ← hf m hm ζ hζ.pow_eq_one, ← hg m hm ζ hζ.pow_eq_one,
      heq, sub_self]
  have hcard := card_le_degree_of_subset_roots hsub
  rw [Finset.card_image_of_injOn] at hcard
  · have h1 : Q.natDegree ≤ (f - g).natDegree := natDegree_map_le
    have h2 := natDegree_sub_le f g
    omega
  · intro u hu v hv huv
    exact hζ.pow_inj (hT u hu).1 (hT v hv).1 huv

/- **Few values when two introspective exponents collide modulo `r`.** If $\zeta^r = 1$ and
$m_1 \ne m_2$ are congruent modulo $r$ and introspective for every $f_i$, $i \in I$, then the
values $f_i(\zeta)$ are roots of $Y^{m_1} - Y^{m_2}$, so there are at most $\max(m_1, m_2)$ of
them (Agrawal, Kayal and Saxena, Lemma 4.8). -/
theorem card_image_aeval_le_of_modEq [DecidableEq F] {ζ : F} {r m₁ m₂ : ℕ} (hζ : ζ ^ r = 1)
    (hne : m₁ ≠ m₂) (hmod : m₁ % r = m₂ % r) {ι : Type*} (I : Finset ι)
    (f : ι → (ZMod p)[X]) (h₁ : ∀ i ∈ I, Introspective F r m₁ (f i))
    (h₂ : ∀ i ∈ I, Introspective F r m₂ (f i)) :
    (I.image fun i => aeval ζ (f i)).card ≤ max m₁ m₂ := by
  set Q : F[X] := X ^ m₁ - X ^ m₂ with hQ
  have hQ0 : Q ≠ 0 := by
    rw [hQ, sub_ne_zero]
    intro h
    have := congrArg natDegree h
    simp only [natDegree_X_pow] at this
    exact hne this
  have hsub : (I.image fun i => aeval ζ (f i)).val ⊆ Q.roots := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    rw [mem_roots hQ0, IsRoot, hQ, eval_sub, eval_pow, eval_X, eval_pow, eval_X,
      h₁ i hi ζ hζ, h₂ i hi ζ hζ, pow_eq_pow_mod m₁ hζ, hmod, ← pow_eq_pow_mod m₂ hζ, sub_self]
  refine (card_le_degree_of_subset_roots hsub).trans ?_
  refine (natDegree_sub_le _ _).trans ?_
  exact max_le_max (natDegree_X_pow_le _) (natDegree_X_pow_le _)

/- **Many values of products of linear factors.** Under the hypotheses of
`introspective_eq_of_aeval_eq`, if every `good` exponent is introspective for each $X - b$ with
$b \in B$ and $|B| < |T|$, then the products $\prod_{b \in S} (X - b)$ over the subsets
$S \subseteq B$ take $2^{|B|}$ distinct values at $\zeta$ (Agrawal, Kayal and Saxena,
Lemma 4.7). -/
theorem card_image_aeval_prod_X_sub_C [DecidableEq F] {ζ : F} {r : ℕ} (hζ : IsPrimitiveRoot ζ r)
    (good : ℕ → Prop) (T : Finset ℕ) (hT : ∀ u ∈ T, u < r ∧ ∃ m, good m ∧ m % r = u)
    (B : Finset (ZMod p)) (hB : ∀ b ∈ B, ∀ m, good m → Introspective F r m (X - C b))
    (hBT : B.card < T.card) :
    (B.powerset.image fun S => aeval ζ (∏ b ∈ S, (X - C b))).card = 2 ^ B.card := by
  classical
  rw [Finset.card_image_of_injOn, Finset.card_powerset]
  intro S hS S' hS' h
  simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
    Finset.coe_subset] at hS hS'
  have hdeg : ∀ U ⊆ B, (∏ b ∈ U, (X - C b)).natDegree < T.card := by
    intro U hU
    rw [natDegree_finsetProd_X_sub_C_eq_card U fun a => a]
    exact (Finset.card_le_card hU).trans_lt hBT
  have hint : ∀ U ⊆ B, ∀ m, good m → Introspective F r m (∏ b ∈ U, (X - C b)) :=
    fun U hU m hm => introspective_prod U _ fun b hb => hB b (hU hb) m hm
  have hpoly := introspective_eq_of_aeval_eq hζ good T hT (hint S hS) (hint S' hS')
    (hdeg S hS) (hdeg S' hS') h
  have := congrArg roots hpoly
  rw [roots_prod_X_sub_C, roots_prod_X_sub_C] at this
  exact Finset.val_inj.mp this

/- **Distinct exponents of the form `q ^ i * p ^ j`.** If $q \ge 1$ and $q p$ is not a power of
the prime $p$, then $q^i p^j = q^{i'} p^{j'}$ forces $i = i'$ and $j = j'$ (Agrawal, Kayal and
Saxena, Lemma 4.8, with $q = n / p$). -/
theorem eq_of_pow_mul_pow_eq {q p i j i' j' : ℕ} (hp : p.Prime) (hq : 0 < q)
    (hnot : ¬ ∃ k, q * p = p ^ k) (h : q ^ i * p ^ j = q ^ i' * p ^ j') : i = i' ∧ j = j' := by
  wlog hii : i ≤ i' generalizing i j i' j'
  · obtain ⟨h1, h2⟩ := this h.symm (by omega)
    exact ⟨h1.symm, h2.symm⟩
  rcases hii.eq_or_lt with rfl | hlt
  · refine ⟨rfl, Nat.pow_right_injective hp.two_le ?_⟩
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := i) hq) h
  · exfalso
    obtain ⟨e, he⟩ : ∃ e, i' = i + (e + 1) := ⟨i' - i - 1, by omega⟩
    rw [he, pow_add, mul_assoc] at h
    have h' := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := i) hq) h
    have hdvd : q ∣ p ^ j := by
      rw [h', pow_succ]
      exact Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _
    obtain ⟨k, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    exact hnot ⟨k + 1, by rw [pow_succ]⟩

end Cslib.Algorithms.Lean.AKS

/- END PORT SOURCE library/CSLibExt/Algorithms/Lean/NumberTheory/AKS/Main/Counting.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Algorithms/Lean/NumberTheory/AKS/Main.lean SHA256 d7750f2b9e1b898924024369e28589da8241e59a986b658b762043270eb1b7d1
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/




/-!
# The main AKS theorem

If `n ≥ 2` has a prime factor `p > r`, the order of `n` modulo `r`
exceeds `size n ^ 2`, and every AKS congruence with `1 ≤ a ≤ congBound n r` holds, then `n` is
a power of `p` (Agrawal, Kayal and Saxena, Lemmas 4.4 to 4.9).

## Proof

Write $L = \operatorname{size}(n)$, so $n < 2^L$, and $q = n / p$. Suppose $n$ is not a power
of $p$. Work in the cyclotomic field $F$ of order $r$ over $\mathbb{Z}/p\mathbb{Z}$ with a
primitive $r$-th root of unity $\zeta$. The exponents $q^i p^j$ are introspective for every
$X + a$ with $1 \le a \le$ `congBound n r` (`Main/Introspective.lean`). Let $T$ be the set of
their residues modulo $r$ and $t = |T|$, so $L^2 < \operatorname{ord}_r(n) \le t \le r$.

* With $d = \lfloor \sqrt{t L^2} \rfloor < t$, the products of distinct factors $X + a$,
  $1 \le a \le d$, take $2^d$ distinct values at $\zeta$ (Lemma 4.7).
* With $s = \lfloor \sqrt t \rfloor$, two of the $(s + 1)^2 > t$ exponents $q^i p^j$ with
  $i, j \le s$ are distinct and congruent modulo $r$, so there are at most $n^s$ such values
  (Lemma 4.8).

Since $n^s < 2^{L s} \le 2^d$, this is a contradiction. The bound $d \le \lfloor \sqrt{r L^2}
\rfloor <$ `congBound n r` is where the number of congruences enters.

## References

* Manindra Agrawal, Neeraj Kayal, and Nitin Saxena, "PRIMES is in P", *Annals of Mathematics*
  **160** (2004), 781–793, §4.
-/

section

namespace Cslib.Algorithms.Lean.AKS

open Polynomial

/-- **The AKS congruences force a prime power.** Let $n \ge 2$ and $r$ be natural numbers, where $n$
has $s$ binary digits, and let $p$ be a prime factor of $n$ with $r < p$. Suppose that the
multiplicative order of $n$ in $\mathbb{Z}/r\mathbb{Z}$ exceeds $s^2$, and that $(X + a)^n$ and
$X^n + a$ have the same remainder modulo $X^r - 1$ in $(\mathbb{Z}/n\mathbb{Z})[X]$ for every $a$
with $1 \le a \le \lfloor \sqrt{r s^2} \rfloor + 1$. Then $n$ is a power of $p$.

Source: derived here, adapting Lemmas 4.4 to 4.9 of [M. Agrawal, N. Kayal and N. Saxena, *PRIMES is
in P* (pp. 786–789)][agrawal2004primes]: without their hypothesis that the order of $p$ modulo $r$
exceeds $1$, with $s$ in place of $\log_2 n$, with $\lfloor \sqrt{r s^2} \rfloor + 1$ congruences in
place of $\lfloor \sqrt{\varphi(r)} \log_2 n \rfloor$, and working in a cyclotomic field over
$\mathbb{Z}/p\mathbb{Z}$ in place of $\mathbb{F}_p[X]/(h(X))$. -/
theorem eq_prime_pow_of_congruences {n r p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hpn : p ∣ n)
    (hrp : r < p) (hord : Nat.size n ^ 2 < orderOf (n : ZMod r))
    (hcong : ∀ a ∈ Finset.Icc 1 (congBound n r), CongHolds n r a) :
    ∃ k : ℕ, n = p ^ k := by
  classical
  have hpf : Fact p.Prime := ⟨hp⟩
  by_contra hnot
  have hr0 : r ≠ 0 := by
    rintro rfl
    have h0 : orderOf (n : ZMod 0) = 0 := by
      rw [orderOf_eq_zero_iff']
      intro k hk hk1
      have h1 : ((n ^ k : ℕ) : ZMod 0) = ((1 : ℕ) : ZMod 0) := by simpa using hk1
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_zero, Nat.mod_zero] at h1
      have h2 := Nat.pow_eq_one.mp h1
      omega
    omega
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
  set L := Nat.size n with hL
  set q := n / p with hq
  have hqp : q * p = n := Nat.div_mul_cancel hpn
  have hqpos : 0 < q := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
  have hnot' : ¬ ∃ k, q * p = p ^ k := by
    rintro ⟨k, hk⟩
    exact hnot ⟨k, by rw [← hk, hqp]⟩
  -- The residues modulo `r` of the introspective exponents `q ^ i * p ^ j`.
  let good : ℕ → Prop := fun m => ∃ i j, m = q ^ i * p ^ j
  let T : Finset ℕ := (Finset.range r).filter fun u => ∃ i j, (q ^ i * p ^ j) % r = u
  have hT : ∀ u ∈ T, u < r ∧ ∃ m, good m ∧ m % r = u := by
    intro u hu
    simp only [T, Finset.mem_filter, Finset.mem_range] at hu
    obtain ⟨hur, i, j, hij⟩ := hu
    exact ⟨hur, q ^ i * p ^ j, ⟨i, j, rfl⟩, hij⟩
  have hmemT : ∀ i j, (q ^ i * p ^ j) % r ∈ T := by
    intro i j
    simp only [T, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt _ hrpos, i, j, rfl⟩
  set t := T.card with ht
  have htr : t ≤ r := (Finset.card_filter_le _ _).trans (Finset.card_range r).le
  have hordt : orderOf (n : ZMod r) ≤ t := by
    have := Finset.card_le_card_of_injOn (s := Finset.range (orderOf (n : ZMod r))) (t := T)
      (fun i => n ^ i % r) (fun i _ => by
        simpa [← hqp, mul_pow] using hmemT i i) (by
        intro i hi j hj hij
        simp only [Finset.coe_range] at hi hj
        apply pow_injOn_Iio_orderOf hi hj
        have := (ZMod.natCast_eq_natCast_iff' (n ^ i) (n ^ j) r).mpr hij
        simpa using this)
    simpa using this
  have hLt : L ^ 2 < t := lt_of_lt_of_le hord hordt
  have htpos : 0 < t := by omega
  -- A field of characteristic `p` with a primitive `r`-th root of unity.
  have hrne : NeZero r := ⟨hr0⟩
  have hrp' : NeZero ((r : ZMod p)) := ⟨by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    exact absurd (Nat.le_of_dvd hrpos hdvd) (by omega)⟩
  let K := CyclotomicField r (ZMod p)
  let ζ : K := IsCyclotomicExtension.zeta r (ZMod p) K
  have hζ : IsPrimitiveRoot ζ r := IsCyclotomicExtension.zeta_spec r (ZMod p) K
  -- Every exponent `q ^ i * p ^ j` is introspective for the linear factors `X + a`.
  have hlin : ∀ a ∈ Finset.Icc 1 (congBound n r), ∀ m, good m →
      Introspective K r m (X + C (a : ZMod p)) := by
    rintro a ha m ⟨i, j, rfl⟩
    have hn' : Introspective K r n (X + C (a : ZMod p)) :=
      introspective_of_congHolds hpn (hcong a ha)
    have hq' : Introspective K r q (X + C (a : ZMod p)) := hn'.div_prime hpn
    exact (hq'.pow i).mul_exp ((introspective_prime r _).pow j)
  -- Lower bound: `2 ^ d` values, with `d = ⌊√(t L²)⌋`.
  set d := Nat.sqrt (t * L ^ 2) with hd
  have hdt : d < t := by
    rw [hd, Nat.sqrt_lt']
    nlinarith
  have hdp : d < p := by omega
  have hdl : d < congBound n r := by
    change d < Nat.sqrt (r * L ^ 2) + 1
    have : d ≤ Nat.sqrt (r * L ^ 2) := Nat.sqrt_le_sqrt (Nat.mul_le_mul_right _ htr)
    omega
  let B : Finset (ZMod p) := (Finset.Icc 1 d).image fun a : ℕ => -(a : ZMod p)
  have hBcard : B.card = d := by
    rw [Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro a ha a' ha' h
      simp only [Finset.coe_Icc, Set.mem_Icc] at ha ha'
      have h' : (a : ZMod p) = a' := neg_injective h
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at h'
      exact h'
  have hB : ∀ b ∈ B, ∀ m, good m → Introspective K r m (X - C b) := by
    intro b hb m hm
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    rw [map_neg, sub_neg_eq_add]
    refine hlin a ?_ m hm
    simp only [Finset.mem_Icc] at ha ⊢
    omega
  have hlower := card_image_aeval_prod_X_sub_C hζ good T hT B hB (by omega)
  -- Upper bound: at most `n ^ s` values, with `s = ⌊√t⌋`.
  set s := Nat.sqrt t with hs
  have hs1 : 1 ≤ s := Nat.le_sqrt'.mpr (by omega)
  have hts : t < (s + 1) ^ 2 := Nat.lt_succ_sqrt' t
  have hLs : L * s ≤ d := by
    rw [hd, Nat.le_sqrt']
    have := Nat.sqrt_le' t
    rw [mul_pow, mul_comm]
    exact Nat.mul_le_mul_right _ this
  obtain ⟨⟨i, j⟩, hij, ⟨i', j'⟩, hij', hne, hmod⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (s + 1) ×ˢ Finset.range (s + 1)) (t := T)
      (f := fun x => (q ^ x.1 * p ^ x.2) % r)
      (by rw [Finset.card_product, Finset.card_range, ← pow_two]; exact hts)
      (fun x _ => hmemT x.1 x.2)
  simp only [Finset.mem_product, Finset.mem_range] at hij hij'
  have hne' : q ^ i * p ^ j ≠ q ^ i' * p ^ j' := by
    intro h
    obtain ⟨h1, h2⟩ := eq_of_pow_mul_pow_eq hp hqpos hnot' h
    exact hne (by rw [h1, h2])
  have hint : ∀ m, good m → ∀ S ∈ B.powerset, Introspective K r m (∏ b ∈ S, (X - C b)) := by
    intro m hm S hS
    exact introspective_prod S _ fun b hb => hB b (Finset.mem_powerset.mp hS hb) m hm
  have hupper := card_image_aeval_le_of_modEq hζ.pow_eq_one hne' hmod B.powerset
    (fun S => ∏ b ∈ S, (X - C b)) (hint _ ⟨i, j, rfl⟩) (hint _ ⟨i', j', rfl⟩)
  have hbound : ∀ a b, a ≤ s → b ≤ s → q ^ a * p ^ b ≤ n ^ s := by
    intro a b ha hb
    rw [← hqp, mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hqpos ha) (Nat.pow_le_pow_right hp.pos hb)
  have hmax : max (q ^ i * p ^ j) (q ^ i' * p ^ j') ≤ n ^ s :=
    max_le (hbound i j (by omega) (by omega)) (hbound i' j' (by omega) (by omega))
  have hns : n ^ s < 2 ^ d := by
    calc n ^ s < (2 ^ L) ^ s := Nat.pow_lt_pow_left (Nat.lt_size_self n) (by omega)
      _ = 2 ^ (L * s) := (pow_mul 2 L s).symm
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hLs
  rw [hBcard] at hlower
  omega

end Cslib.Algorithms.Lean.AKS

/- END PORT SOURCE library/CSLibExt/Algorithms/Lean/NumberTheory/AKS/Main.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Algorithms/Lean/NumberTheory/AKS/Modulus/Existence.lean SHA256 13f9f040301eae938c873a2e13fc35b14e16e88ddb2f3c71612284ccdd25ead4
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/




/-!
# Existence of a small AKS modulus

For $n \ge 2$, write $L = \operatorname{size}(n)$ for the number of binary digits of $n$, so
that $n < 2^L$ and $L \ge 2$. Some $r$ with $2 \le r \le L^5$ is an AKS modulus for $n$: that is,
$n^k \bmod r \ne 1$ for $1 \le k \le L^2$.

Suppose not, and put $B = L^5$. Every maximal prime power $p^e \le B$ is then not an AKS
modulus, so it divides $n^k - 1$ for some $k \le L^2$, and hence divides
$Q = \prod_{k=1}^{L^2} (n^k - 1)$. So $\operatorname{lcm}(1, \dots, B)$ divides $Q$, while
$Q < n^{L^2 (L^2 + 1) / 2} \le 2^{L^3 (L^2 + 1) / 2} < 2^B \le \operatorname{lcm}(1, \dots, B)$,
a contradiction.

The argument follows the proof of `exists_small_modulus_large_order` in
`CSLibExt/Algorithms/Lean/NumberTheory/AKSOrder.lean`, which states the bound with the real
logarithm; here every quantity is a natural number.

## References

* Manindra Agrawal, Neeraj Kayal, and Nitin Saxena, "PRIMES is in P", *Annals of Mathematics*
  **160** (2004), 781–793, Lemma 4.3 (p. 785), with Lemma 3.1 (p. 784) for the lcm bound.
-/

/- BEGIN COMPATIBILITY SOURCE mathlib4 revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Copyright (c) 2025 Alastair Irving. All rights reserved.
Copyright (c) 2022 Bolton Bailey. All rights reserved.
Copyright (c) 2021 Patrick Stevens. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Irving, Terry Tao, Ruben Van de Velde, Bolton Bailey, Patrick Stevens, Thomas Browning.
Source files: Mathlib/NumberTheory/Chebyshev.lean, Mathlib/Data/Nat/Choose/Factorization.lean,
and Mathlib/Data/Nat/Choose/Central.lean.
Changes: scoped single-file compatibility block, explicit factorization binders, and use of the
older local central-binomial theorem for `four_pow_le_add_one_mul_choose`.
-/
section ChebyshevCompatibility
open Nat hiding log
open Finset Real
open ArithmeticFunction hiding log id
open scoped Nat.Prime

namespace Nat

lemma lcmUpto_dvd_lcmUpto {m n : ℕ} (h : m ≤ n) : lcmUpto m ∣ lcmUpto n :=
  Finset.lcm_dvd fun _ _ ↦ dvd_lcm (by grind)

lemma factorization_add_factorization_choose_le_log {p n k : ℕ} (lk : k ≤ n) :
    k.factorization p + (n.choose k).factorization p ≤ log p n := by
  by_cases! pp : ¬p.Prime
  · simp [factorization_eq_zero_of_not_prime _ pp]
  by_cases! nk : k = 0
  · simp [nk]
  have dj : Disjoint {i ∈ Ico 1 (log p n + 1) | p ^ i ∣ k}
      {i ∈ Ico 1 (log p n + 1) | p ^ i ≤ k % p ^ i + (n - k) % p ^ i} := by
    simp only [Finset.disjoint_right, Finset.mem_filter, dvd_iff_mod_eq_zero]
    intro i
    have := mod_lt (n - k) (pow_pos pp.pos i)
    lia
  rw [factorization_choose pp lk (lt_add_one _), factorization_eq_card_pow_dvd_of_lt pp nk.pos
    (lk.trans_lt (lt_pow_succ_log_self pp.one_lt n)), ← card_union_of_disjoint dj]
  conv_rhs => rw [← (log p n).add_one_sub_one, ← card_Ico]
  exact card_le_card (by grind)

lemma four_pow_le_add_one_mul_choose (n : ℕ) : 4 ^ n ≤ (n + 1) * (2 * n + 1).choose n :=
  (four_pow_le_two_mul_add_one_mul_central_binom n).trans_eq (by
    rw [add_one_mul_choose_eq, choose_symm_half, mul_comm])

end Nat

namespace Chebyshev

lemma mul_choose_dvd_lcmUpto {n k : ℕ} (nk : k ≠ 0) (lk : k ≤ n) : k * n.choose k ∣ lcmUpto n := by
  rw [← factorization_prime_le_iff_dvd (mul_ne_zero nk (choose_ne_zero lk)) (lcmUpto_ne_zero n)]
  intro p pp
  rw [factorization_lcmUpto n pp, Nat.factorization_mul nk (choose_ne_zero lk), Finsupp.add_apply]
  exact factorization_add_factorization_choose_le_log lk

lemma mul_mul_choose_dvd_lcmUpto {n : ℕ} (hn : n ≠ 0) :
    n * (n + 1) * (2 * n + 1).choose n ∣ lcmUpto (2 * n + 1) := by
  have co : n.Coprime (n + 1) := by simp [Nat.Coprime]
  rw [← co.lcm_eq_mul, ← Nat.lcm_mul_right]
  apply Nat.lcm_dvd (mul_choose_dvd_lcmUpto hn (by lia))
  rw [← choose_symm_half]
  apply mul_choose_dvd_lcmUpto <;> lia

lemma mul_four_pow_le_lcmUpto {n : ℕ} (hn : n ≠ 0) : n * 4 ^ n ≤ lcmUpto (2 * n + 1) := by
  grw [four_pow_le_add_one_mul_choose, ← mul_assoc]
  exact le_of_dvd (lcmUpto_pos _) (mul_mul_choose_dvd_lcmUpto hn)

theorem two_pow_le_lcmUpto {n : ℕ} (hn : 7 ≤ n) : 2 ^ n ≤ lcmUpto n := by
  have p2 (k) : 2 ^ (2 * k) = 4 ^ k := by simp [pow_mul]
  obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
  · obtain rfl | gk : k = 4 ∨ 4 ≤ k - 1 := by lia
    · decide
    · nth_grw 1 [p2, ← k.sub_one_add_one (by lia), pow_succ', gk, mul_four_pow_le_lcmUpto (by lia)]
      exact le_of_dvd (lcmUpto_pos _) (lcmUpto_dvd_lcmUpto (by lia))
  · grw [pow_succ', p2, ← mul_four_pow_le_lcmUpto (by lia)]
    exact Nat.mul_le_mul_right _ (by lia)

end Chebyshev
end ChebyshevCompatibility
/- END COMPATIBILITY SOURCE -/

section

namespace Cslib.Algorithms.Lean.AKS.Modulus

open Cslib.Algorithms.Lean.AKS Finset

/- **Twice a sum of consecutive numbers.** For every natural number `k`,
$2 \sum_{i < k} (i + 1) = k (k + 1)$. -/
theorem sum_range_succ_mul_two (k : ℕ) :
    (∑ i ∈ range k, (i + 1)) * 2 = k * (k + 1) := by
  rw [← Nat.add_zero (∑ i ∈ range k, (i + 1)), ← sum_range_succ' (fun i : ℕ => i),
    sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

/-- **Existence of a small AKS modulus.** Let $n \ge 2$ be a natural number with $s$ binary digits.
Then there is a natural number $r$ with $2 \le r \le s^5$ such that $n^k \bmod r \ne 1$ for every
$k$ with $1 \le k \le s^2$.

Source: derived here, adapting the proof of Lemma 4.3 of [M. Agrawal, N. Kayal and N. Saxena,
*PRIMES is in P* (p. 785)][agrawal2004primes], which bounds an $r$ with multiplicative order of $n$
above $\log_2^2 n$ by $\max\{3, \lceil \log_2^5 n \rceil\}$, using its Lemma 3.1 (p. 784). -/
theorem exists_isGoodModulus {n : ℕ} (hn : 2 ≤ n) :
    ∃ r ∈ Icc 2 (Nat.size n ^ 5), IsGoodModulus n r := by
  set L := Nat.size n
  set K := L ^ 2
  set B := L ^ 5
  set Q := ∏ i ∈ range K, (n ^ (i + 1) - 1)
  have hL2 : 2 ≤ L := Nat.lt_size.2 (by simpa using hn)
  have hB7 : 7 ≤ B := by
    have : 2 ^ 5 ≤ L ^ 5 := Nat.pow_le_pow_left hL2 5
    omega
  have hQ : 0 < Q := Finset.prod_pos fun i _ =>
    Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by omega))
  by_contra! h
  -- Every maximal prime power `p ^ e ≤ B` divides one of the factors `n ^ k - 1` of `Q`.
  have hlcm : Nat.lcmUpto B ∣ Q := by
    apply (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero B) hQ.ne').mp
    intro p hp
    rw [Nat.factorization_lcmUpto _ hp, ← hp.pow_dvd_iff_le_factorization hQ.ne']
    rcases Nat.eq_zero_or_pos (p.log B) with h0 | hpos
    · rw [h0, pow_zero]
      exact one_dvd _
    set r := p ^ p.log B
    have hr2 : 2 ≤ r := le_trans hp.two_le (Nat.le_self_pow hpos.ne' p)
    have hrB : r ≤ B := Nat.pow_log_le_self p (by omega)
    have hng := h r (mem_Icc.mpr ⟨hr2, hrB⟩)
    simp only [IsGoodModulus, not_forall, not_not, mem_Icc] at hng
    obtain ⟨k, ⟨hk1, hkK⟩, hk⟩ := hng
    have hcong : 1 ≡ n ^ k [MOD r] := by
      rw [Nat.ModEq, hk, Nat.mod_eq_of_lt (by omega)]
    have hdvd := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp hcong
    have hkK' : k ≤ K := hkK
    have hi : k - 1 ∈ range K := mem_range.mpr (by omega)
    exact (by simpa only [Nat.sub_add_cancel hk1] using hdvd :
      r ∣ n ^ (k - 1 + 1) - 1).trans (dvd_prod_of_mem _ hi)
  -- On the other hand `Q < 2 ^ B`.
  set E := ∑ i ∈ range K, (i + 1)
  have hQE : Q ≤ n ^ E := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun _ _ => Nat.sub_le ..
  have hE2 : E * 2 = K * (K + 1) := sum_range_succ_mul_two K
  have hLE : L * E < B := by
    have h3 : L ^ 3 < L ^ 5 := Nat.pow_lt_pow_right (by omega) (by norm_num)
    have : L * E * 2 = L ^ 5 + L ^ 3 := by
      rw [mul_assoc, hE2]
      ring
    omega
  have hnE : n ^ E ≤ 2 ^ (L * E) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_size_self n).le E
  have h2 : 2 ^ (L * E) < 2 ^ B := Nat.pow_lt_pow_right (by norm_num) hLE
  have := (Chebyshev.two_pow_le_lcmUpto hB7).trans (Nat.le_of_dvd hQ hlcm)
  omega

end Cslib.Algorithms.Lean.AKS.Modulus

/- END PORT SOURCE library/CSLibExt/Algorithms/Lean/NumberTheory/AKS/Modulus/Existence.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Algorithms/Lean/NumberTheory/AKS/Modulus/Search.lean SHA256 41a64a363e1d08d1518c8292559156a51db8238ffe1209d8ef617846e65da520
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# The bounded search for an AKS modulus

The search `aksRAux n fuel r` never returns a value below its start `r`, and it returns an AKS
modulus no larger than `s` as soon as some AKS modulus `s` lies in its range
`r, r + 1, …, r + fuel - 1`.
-/

section

namespace Cslib.Algorithms.Lean.AKS.Modulus

open Cslib.Algorithms.Lean.AKS

/- **The search never goes below its start.** For all `fuel` and `r`, the bounded search
`aksRAux n fuel r` returns a number at least `r`. -/
theorem le_aksRAux (n : ℕ) : ∀ fuel r : ℕ, r ≤ aksRAux n fuel r
  | 0, _ => le_rfl
  | fuel + 1, r => by
    rw [aksRAux]
    split_ifs
    · exact le_rfl
    · exact (Nat.le_succ r).trans (le_aksRAux n fuel (r + 1))

/- **The search finds an AKS modulus in its range.** If `s` is an AKS modulus for `n` with
`r ≤ s < r + fuel`, then the bounded search `aksRAux n fuel r` returns an AKS modulus for `n`
that is at most `s`. -/
theorem aksRAux_spec (n : ℕ) : ∀ fuel r s : ℕ, r ≤ s → s < r + fuel →
    IsGoodModulus n s → IsGoodModulus n (aksRAux n fuel r) ∧ aksRAux n fuel r ≤ s
  | 0, _, _, hrs, hs, _ => by omega
  | fuel + 1, r, s, hrs, hs, hg => by
    rw [aksRAux]
    split_ifs with h
    · exact ⟨h, hrs⟩
    · have hne : r ≠ s := by
        rintro rfl
        exact h hg
      exact aksRAux_spec n fuel (r + 1) s (by omega) (by omega) hg

end Cslib.Algorithms.Lean.AKS.Modulus

/- END PORT SOURCE library/CSLibExt/Algorithms/Lean/NumberTheory/AKS/Modulus/Search.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Algorithms/Lean/NumberTheory/AKS/Modulus.lean SHA256 7c8a8097ae27494e50b91ae26d9759bf0afd084f8b8e48a6929e9938078f3d1e
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/




/-!
# The AKS modulus

The search of `aksR` succeeds: for `n ≥ 2` it returns an AKS modulus `r` with
`2 ≤ r ≤ size n ^ 5 + 3`, and a coprime AKS modulus has multiplicative order of `n` above
`size n ^ 2`.

The existence of a small AKS modulus is `Modulus.exists_isGoodModulus` (Lemma 4.3 of the paper,
in `AKS/Modulus/Existence.lean`); the search is analysed in `AKS/Modulus/Search.lean`.

## References

* Manindra Agrawal, Neeraj Kayal, and Nitin Saxena, "PRIMES is in P", *Annals of Mathematics*
  **160** (2004), 781–793, Lemma 4.3 (p. 785).
-/

section

namespace Cslib.Algorithms.Lean.AKS

open Finset

/- **The AKS modulus is at least two.** For every natural number `n`, `2 ≤ aksR n`. -/
theorem two_le_aksR (n : ℕ) : 2 ≤ aksR n :=
  Modulus.le_aksRAux n _ 2

private theorem aksR_spec {n : ℕ} (hn : 2 ≤ n) :
    IsGoodModulus n (aksR n) ∧ aksR n ≤ Nat.size n ^ 5 := by
  obtain ⟨s, hs, hg⟩ := Modulus.exists_isGoodModulus hn
  rw [mem_Icc] at hs
  have h := Modulus.aksRAux_spec n (Nat.size n ^ 5 + 2) 2 s hs.1 (by omega) hg
  exact ⟨h.1, h.2.trans hs.2⟩

/-- **The AKS modulus is small.** Let $n \ge 2$ be a natural number with $s$ binary digits. Then the
least $r \ge 2$ such that $n^k \bmod r \ne 1$ for every $k$ with $1 \le k \le s^2$ is at most
$s^5 + 3$, so the search of the AKS test finds it.

Source: derived here, adapting Lemma 4.3 of [M. Agrawal, N. Kayal and N. Saxena, *PRIMES is in P*
(p. 785)][agrawal2004primes], whose bound is $\max\{3, \lceil \log_2^5 n \rceil\}$. -/
theorem aksR_le {n : ℕ} (hn : 2 ≤ n) : aksR n ≤ Nat.size n ^ 5 + 3 :=
  (aksR_spec hn).2.trans (Nat.le_add_right _ _)

/-- **The AKS modulus search succeeds.** Let $n \ge 2$ be a natural number with $s$ binary digits,
and let $r$ be the AKS modulus of $n$, found by searching $2, 3, \dots, s^5 + 3$. Then
$n^k \bmod r \ne 1$ for every $k$ with $1 \le k \le s^2$.

Source: derived here, adapting Lemma 4.3 of [M. Agrawal, N. Kayal and N. Saxena, *PRIMES is in P*
(p. 785)][agrawal2004primes]. -/
theorem isGoodModulus_aksR {n : ℕ} (hn : 2 ≤ n) : IsGoodModulus n (aksR n) :=
  (aksR_spec hn).1

/-- **Large order from a coprime AKS modulus.** Let $n$ be a natural number with $s$ binary digits,
and let $r \ge 2$ be coprime to $n$ with $n^k \bmod r \ne 1$ for every $k$ with $1 \le k \le s^2$.
Then the multiplicative order of $n$ modulo $r$ exceeds $s^2$.

Source: derived here, for step 2 of the algorithm of [M. Agrawal, N. Kayal and N. Saxena, *PRIMES is
in P* (p. 784)][agrawal2004primes]. -/
theorem size_sq_lt_orderOf {n r : ℕ} (hr : 2 ≤ r) (hcop : n.Coprime r)
    (hg : IsGoodModulus n r) : Nat.size n ^ 2 < orderOf (n : ZMod r) := by
  have : NeZero r := ⟨by omega⟩
  have hpos : 0 < orderOf (n : ZMod r) := by
    rw [← ZMod.coe_unitOfCoprime n hcop, orderOf_units]
    exact orderOf_pos _
  by_contra! hle
  have h1 : ((n ^ orderOf (n : ZMod r) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by
    rw [Nat.cast_pow, Nat.cast_one, pow_orderOf_eq_one]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : 1 < r)] at h1
  exact hg _ (mem_Icc.mpr ⟨hpos, hle⟩) h1

end Cslib.Algorithms.Lean.AKS

/- END PORT SOURCE library/CSLibExt/Algorithms/Lean/NumberTheory/AKS/Modulus.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Algorithms/Lean/NumberTheory/AKS/Correct.lean SHA256 1d656c5cb8dea5a8ccc46eb651fb7a45108bbef5dcc9b30f41c9e9270d4c2eab
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# Correctness of the AKS test

The AKS test accepts exactly the primes (Agrawal, Kayal and Saxena, Theorem 4.1).

A prime `p` passes every step: it is not a perfect power, no `a` with `2 ≤ a ≤ p - 1` shares a
factor with it, and each congruence holds because `(X + a) ^ p = X ^ p + a` in `(ZMod p)[X]`
(Lemma 2.1 of the paper); this is Lemma 4.2. Conversely, if `n` passes, every prime factor of
`n` other than `n` exceeds `r = aksR n` by the small-factor step, so either `n` is prime or `n`
is coprime to `r` and its least prime factor exceeds `r`; the order bound on `r`
(`size_sq_lt_orderOf`, from the choice of `r` in Lemma 4.3) and the main theorem
(`eq_prime_pow_of_congruences`, Lemmas 4.4 to 4.9) then make `n` a prime power, hence prime
since it is not a perfect power.

## References

* Manindra Agrawal, Neeraj Kayal, and Nitin Saxena, "PRIMES is in P", *Annals of Mathematics*
  **160** (2004), 781–793, Theorem 4.1 and its proof.
-/

section

namespace Cslib.Algorithms.Lean.AKS

open Polynomial

/- A prime is not a perfect power. -/
private theorem not_isPerfectPower_of_prime {p : ℕ} (hp : p.Prime) : ¬IsPerfectPower p := by
  rintro ⟨a, b, hb, h⟩
  have := hp.pow_eq_iff.1 h
  omega

/- A prime `p` shares no factor with any `a` in `[2, p - 1]`. -/
private theorem not_hasSmallFactor_of_prime {p : ℕ} (hp : p.Prime) (r : ℕ) :
    ¬HasSmallFactor p r := by
  rintro ⟨a, ha, hgcd⟩
  rw [Finset.mem_Icc] at ha
  have hcop : Nat.Coprime p a :=
    (Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  rw [Nat.gcd_comm, hcop.gcd_eq_one] at hgcd
  exact lt_irrefl _ hgcd

/- For a prime `p`, `(X + a) ^ p = X ^ p + a` in `(ZMod p)[X]` (Frobenius), so every AKS
congruence holds (AKS, Lemma 2.1). -/
private theorem congHolds_of_prime {p : ℕ} (hp : p.Prime) (r a : ℕ) : CongHolds p r a := by
  have := Fact.mk hp
  unfold CongHolds
  rw [add_pow_char, ← C_pow, ZMod.pow_card]

/- If the small-factor step passes, every prime factor `q < n` of `n` exceeds `r`. -/
private theorem lt_of_not_hasSmallFactor {n r q : ℕ} (h : ¬HasSmallFactor n r) (hq : q.Prime)
    (hqn : q ∣ n) (hlt : q < n) : r < q := by
  refine lt_of_not_ge fun hle => h ⟨q, Finset.mem_Icc.2 ⟨hq.two_le, by omega⟩, ?_⟩
  rw [Nat.gcd_eq_left hqn]
  exact hq.one_lt

/-- **Correctness of the AKS primality test.** Let $n$ be a natural number with $s$ binary digits,
and let $r$ be the least $r$ with $2 \le r \le s^5 + 3$ such that $n^k \bmod r \ne 1$ for every $k$
with $1 \le k \le s^2$ (or $s^5 + 4$ if there is none). Then $n$ is prime if and only if $n \ge 2$;
$n$ is not of the form $a^b$ with $b \ge 2$; no $a$ with $2 \le a \le \min(r, n - 1)$ has
$\gcd(a, n) > 1$; and either $n \le r$, or $(X + a)^n$ and $X^n + a$ have the same remainder modulo
$X^r - 1$ in $(\mathbb{Z}/n\mathbb{Z})[X]$ for every $a$ with
$1 \le a \le \lfloor \sqrt{r s^2} \rfloor + 1$.

Source: derived here, adapting the proof of Theorem 4.1 of [M. Agrawal, N. Kayal and N. Saxena,
*PRIMES is in P* (pp. 785–789)][agrawal2004primes] to this form of the algorithm (p. 784). -/
theorem aksTest_iff_prime (n : ℕ) : aksTest n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [aksTest, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not] at h
    obtain ⟨⟨⟨hn, hpp⟩, hsf⟩, hcase⟩ := h
    set r := aksR n
    set p := n.minFac
    have hpprime : p.Prime := Nat.minFac_prime (by omega)
    by_cases hpn : p = n
    · exact hpn ▸ hpprime
    have hplt : p < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) hpn
    have hrp : r < p := lt_of_not_hasSmallFactor hsf hpprime (Nat.minFac_dvd n) hplt
    rcases hcase with hnr | hcong
    · omega
    have hcop : n.Coprime r := by
      refine Nat.coprime_of_dvd fun k hk hkn hkr => ?_
      have h1 : p ≤ k := Nat.minFac_le_of_dvd hk.two_le hkn
      have h2 : k ≤ r := Nat.le_of_dvd (by have := two_le_aksR n; omega) hkr
      omega
    have hord := size_sq_lt_orderOf (two_le_aksR n) hcop (isGoodModulus_aksR hn)
    obtain ⟨k, hk⟩ :=
      eq_prime_pow_of_congruences hn hpprime (Nat.minFac_dvd n) hrp hord hcong
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · interval_cases k
      · simp at hk; omega
      · simp at hk; omega
    · exact absurd ⟨p, k, hk2, hk.symm⟩ hpp
  · intro hp
    simp [aksTest, hp.two_le, not_isPerfectPower_of_prime hp, not_hasSmallFactor_of_prime hp,
      congHolds_of_prime hp]

end Cslib.Algorithms.Lean.AKS

/- END PORT SOURCE library/CSLibExt/Algorithms/Lean/NumberTheory/AKS/Correct.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Algorithms/Lean/NumberTheory/AKS/Ref.lean SHA256 29e833a69877c0bb5642880d08ec7a08c4b29fb06c21a5a754bdae3ae8a18453
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# An arithmetic reference implementation of the AKS test

`aksRef` computes the AKS test (`Cslib.Algorithms.Lean.AKS.aksTest`) using only arithmetic on
natural numbers, in the form a machine with natural-number registers runs it:

* perfect powers are detected with integer roots found by binary search (`rootFloor`);
* the modulus search checks $n^k \bmod r \ne 1$ by repeated multiplication (`goodRef`);
* a polynomial of degree less than $r$ with coefficients in $[0, n)$ is packed into one natural
  number, its coefficient $c_i$ in the bits $[iw, (i+1)w)$ for the width
  $w = 2 \operatorname{size}(n) + \operatorname{size}(r) + 1$ (Kronecker substitution). Products
  of packed polynomials are products of natural numbers; `polyMulMod` folds the product modulo
  $X^r - 1$ and reduces each coefficient modulo $n$, and `polyPowLoop` raises to the power $n$
  by repeated squaring.
-/

section

namespace Cslib.Algorithms.Lean.AKS.Ref

/- **Binary search for an integer root.** With `lo ^ b ≤ n < hi ^ b`, halve the interval
`[lo, hi)` at most `fuel` times, keeping that invariant, and return the lower end. -/
def rootSearch (n b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo + 1 < hi then
      if ((lo + hi) / 2) ^ b ≤ n then rootSearch n b fuel ((lo + hi) / 2) hi
      else rootSearch n b fuel lo ((lo + hi) / 2)
    else lo

/- **Integer roots.** The floor of the `b`-th root of `n`, for `b ≥ 1`, by binary search on
`[0, n + 1)`. -/
def rootFloor (n b : ℕ) : ℕ := rootSearch n b (Nat.size n + 1) 0 (n + 1)

/- **Perfect-power test.** Some exponent `b` with `2 ≤ b ≤ size n` has `rootFloor n b ^ b = n`. -/
def perfectPowerRef (n : ℕ) : Bool :=
  (List.range' 2 (Nat.size n - 1)).any fun b => rootFloor n b ^ b == n

/- **Powers modulo `r`.** Starting from `x`, multiply by `n` modulo `r` up to `k` times, and
return false as soon as a product is `1`, true otherwise. -/
def orderLoop (n r : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, x => if x * n % r = 1 then false else orderLoop n r k (x * n % r)

/- **AKS-modulus test.** `n ^ k % r ≠ 1` for `1 ≤ k ≤ size n ^ 2`. -/
def goodRef (n r : ℕ) : Bool := orderLoop n r (Nat.size n ^ 2) 1

/- **Bounded search for an AKS modulus.** Return the first `r'` among `r, …, r + fuel - 1` with
`goodRef n r'`, or `r + fuel`. -/
def findR (n : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | fuel + 1, r => if goodRef n r then r else findR n fuel (r + 1)

/- **The AKS modulus.** The search of `aksR` with `goodRef` for the modulus test. -/
def aksRRef (n : ℕ) : ℕ := findR n (Nat.size n ^ 5 + 2) 2

/- **Small-factor test.** Some `a` with `2 ≤ a ≤ min r (n - 1)` has `gcd a n > 1`. -/
def smallFactorRef (n r : ℕ) : Bool :=
  (List.range' 2 (min r (n - 1) - 1)).any fun a => 1 < Nat.gcd a n

/- **Coefficient width.** The number of bits per packed coefficient. -/
def width (n r : ℕ) : ℕ := 2 * Nat.size n + Nat.size r + 1

/- **Coefficient reduction.** Read `k` coefficients of width `pw = 2 ^ w` from `s`, lowest first,
reduce each modulo `n`, and add them, packed, to `acc`, the next one at place value `sh`. -/
def reduceCoeffs (n pw : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, acc, _ => acc
  | k + 1, s, acc, sh => reduceCoeffs n pw k (s / pw) (acc + s % pw % n * sh) (sh * pw)

/- **Normal form.** The `r` lowest packed coefficients of `s`, each reduced modulo `n`. -/
def normalize (n r pw s : ℕ) : ℕ := reduceCoeffs n pw r s 0 1

/- **Product modulo `X ^ r - 1` and `n`.** Multiply two packed polynomials, fold the product
modulo $X^r - 1$ by adding its high half (the coefficients of $X^r, X^{r+1}, \dots$) to its low
half, and reduce each coefficient modulo `n`. -/
def polyMulMod (n r pw a b : ℕ) : ℕ :=
  normalize n r pw (a * b % pw ^ r + a * b / pw ^ r)

/- **Repeated squaring.** For `fuel` rounds: multiply the accumulator `acc` by `base` when `e`
is odd, square `base` and halve `e`. -/
def polyPowLoop (n r pw : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, e, base, acc =>
    polyPowLoop n r pw fuel (e / 2) (polyMulMod n r pw base base)
      (if e % 2 = 1 then polyMulMod n r pw acc base else acc)

/- **The packed AKS congruence test.** Compare the packed normal forms of $(X + a)^n$ and of
$X^n + a$ modulo $X^r - 1$ and $n$. -/
def polyCheckRef (n r a : ℕ) : Bool :=
  polyPowLoop n r (2 ^ width n r) (Nat.size n) n
      (normalize n r (2 ^ width n r) ((2 ^ width n r) ^ (1 % r) + a))
      (normalize n r (2 ^ width n r) 1) ==
    normalize n r (2 ^ width n r) ((2 ^ width n r) ^ (n % r) + a)

/-- **The AKS primality test in natural-number arithmetic.** The arithmetic AKS test runs the AKS
test on a natural number $n$ with $s$ binary digits using operations on natural numbers only. It
detects perfect powers through integer $b$-th roots found by binary search for $2 \le b \le s$,
finds the modulus $r$ by repeated multiplication modulo $r$, and checks each congruence on
polynomials of degree less than $r$ with coefficients in $[0, n)$ packed into one natural number,
$w = 2s + \operatorname{size}(r) + 1$ bits per coefficient: it raises $X + a$ to the power $n$ by
repeated squaring, multiplying packed polynomials as natural numbers, folding each product modulo
$X^r - 1$ and reducing its coefficients modulo $n$.

Source: derived here, implementing the algorithm of [M. Agrawal, N. Kayal and N. Saxena, *PRIMES is
in P* (p. 784)][agrawal2004primes] with Kronecker substitution. -/
def aksRef (n : ℕ) : Bool :=
  if n < 2 then false
  else if perfectPowerRef n then false
  else if smallFactorRef n (aksRRef n) then false
  else if n ≤ aksRRef n then true
  else (List.range' 1 (congBound n (aksRRef n))).all fun a => polyCheckRef n (aksRRef n) a

end Cslib.Algorithms.Lean.AKS.Ref

/- END PORT SOURCE library/CSLibExt/Algorithms/Lean/NumberTheory/AKS/Ref.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Algorithms/Lean/NumberTheory/AKS/RefCorrect/Basic.lean SHA256 8d2271aae321212ad0d791bcdee174190f569f69f419a810cff456d5a8c15dc8
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# The arithmetic modulus search and small-factor test

The modulus search `aksRRef` and the small-factor test `smallFactorRef` of the arithmetic AKS
test `aksRef` compute the modulus `aksR` and the small-factor condition `HasSmallFactor` of the
AKS test `aksTest`.
-/

section

namespace Cslib.Algorithms.Lean.AKS.Ref

/- **The power loop.** `orderLoop n r k x` is true exactly when $x n^j \bmod r \ne 1$ for
every $j$ with $1 \le j \le k$. -/
theorem orderLoop_eq_true_iff (n r k x : ℕ) :
    orderLoop n r k x = true ↔ ∀ j, 1 ≤ j → j ≤ k → x * n ^ j % r ≠ 1 := by
  induction k generalizing x with
  | zero =>
    simp only [orderLoop, true_iff]
    intro j h1 h2
    omega
  | succ k ih =>
    rw [orderLoop]
    split_ifs with h
    · simp only [false_iff, not_forall]
      exact ⟨1, le_rfl, by omega, by simpa using h⟩
    · rw [ih]
      constructor
      · intro H j h1 h2
        rcases Nat.lt_or_ge j 2 with hj | hj
        · obtain rfl : j = 1 := by omega
          simpa using h
        · have := H (j - 1) (by omega) (by omega)
          rwa [Nat.mod_mul_mod, mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)] at this
      · intro H j h1 h2
        have := H (j + 1) (by omega) (by omega)
        rwa [Nat.mod_mul_mod, mul_assoc, ← pow_succ']

/- **The arithmetic modulus test.** `goodRef n r` decides `IsGoodModulus n r`. -/
theorem goodRef_eq_decide (n r : ℕ) : goodRef n r = decide (IsGoodModulus n r) := by
  rw [Bool.eq_iff_iff, goodRef, orderLoop_eq_true_iff, decide_eq_true_iff, IsGoodModulus]
  simp only [one_mul, Finset.mem_Icc, and_imp]

/- **The arithmetic modulus search.** `findR` computes `aksRAux`. -/
theorem findR_eq_aksRAux (n fuel r : ℕ) : findR n fuel r = aksRAux n fuel r := by
  induction fuel generalizing r with
  | zero => rfl
  | succ k ih => simp [findR, aksRAux, goodRef_eq_decide, ih]

/- **The arithmetic AKS modulus.** `aksRRef n` is the AKS modulus `aksR n`. -/
theorem aksRRef_eq_aksR (n : ℕ) : aksRRef n = aksR n := findR_eq_aksRAux _ _ _

/- **The arithmetic small-factor test.** `smallFactorRef n r` is true exactly when some $a$ with
$2 \le a \le \min(r, n - 1)$ has $\gcd(a, n) > 1$. -/
theorem smallFactorRef_eq_true_iff (n r : ℕ) :
    smallFactorRef n r = true ↔ HasSmallFactor n r := by
  rw [smallFactorRef, HasSmallFactor, List.any_eq_true]
  simp only [List.mem_range'_1, decide_eq_true_eq, Finset.mem_Icc]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, h3⟩; exact ⟨a, ⟨h1, by omega⟩, h3⟩
  · rintro ⟨a, ⟨h1, h2⟩, h3⟩; exact ⟨a, ⟨h1, by omega⟩, h3⟩

end Cslib.Algorithms.Lean.AKS.Ref

/- END PORT SOURCE library/CSLibExt/Algorithms/Lean/NumberTheory/AKS/RefCorrect/Basic.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Algorithms/Lean/NumberTheory/AKS/RefCorrect/Pack.lean SHA256 1d7238c001aa807c0da78f8bb65f73a899f8a07bf951a0c089f912d395f00f64
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# Packed digit sequences

`pack x c k` is $\sum_{i < k} c_i x^i$ in any commutative semiring. At a natural-number base $pw$
with digits below $pw$ it is the base-$pw$ number with digits $c_i$ (Kronecker substitution);
at $x = X$ it is the polynomial with coefficients $c_i$. Products of packings are packings of
convolutions, and `normalize` reads base-$pw$ digits.
-/

section

namespace Cslib.Algorithms.Lean.AKS.Ref

open Finset

/- **Packing.** The number (or polynomial) $\sum_{i < k} c_i x^i$ with digits (coefficients)
$c_0, \dots, c_{k-1}$ at base $x$. -/
def pack {S : Type*} [CommSemiring S] (x : S) (c : ℕ → ℕ) (k : ℕ) : S :=
  ∑ i ∈ range k, (c i : S) * x ^ i

variable {S : Type*} [CommSemiring S]

/- **Packing no digits.** The empty packing is zero. -/
theorem pack_zero (x : S) (c : ℕ → ℕ) : pack x c 0 = 0 := by simp [pack]

/- **Packing, lowest digit first.**
$\sum_{i < k + 1} c_i x^i = c_0 + x \sum_{i < k} c_{i+1} x^i$. -/
theorem pack_succ (x : S) (c : ℕ → ℕ) (k : ℕ) :
    pack x c (k + 1) = c 0 + x * pack x (fun i => c (i + 1)) k := by
  simp only [pack, sum_range_succ', pow_zero, mul_one, mul_sum]
  rw [add_comm]; congr 1
  refine sum_congr rfl fun i _ => by ring

/- **Packings add digitwise.** -/
theorem pack_add (x : S) (c d : ℕ → ℕ) (k : ℕ) :
    pack x c k + pack x d k = pack x (fun i => c i + d i) k := by
  simp only [pack, ← sum_add_distrib, Nat.cast_add, add_mul]

/- **Splitting a packing.** The first $k + m$ digits split into the lowest $k$ digits and $x^k$
times the next $m$. -/
theorem pack_split (x : S) (c : ℕ → ℕ) (k m : ℕ) :
    pack x c (k + m) = pack x c k + x ^ k * pack x (fun i => c (k + i)) m := by
  simp only [pack, sum_range_add, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => by ring

/- **Convolution.** Coefficient $k$ of the product of $\sum_{i < r} c_i X^i$ and
$\sum_{j < r} d_j X^j$: the sum of $c_i d_j$ over $i, j < r$ with $i + j = k$. -/
def convCoeff (c d : ℕ → ℕ) (r k : ℕ) : ℕ :=
  ∑ i ∈ range r, ∑ j ∈ range r, if i + j = k then c i * d j else 0

/- **Kronecker substitution.** The product of two packings of $r$ digits is the packing of the
$2r$ digits of their convolution. -/
theorem pack_mul (x : S) (c d : ℕ → ℕ) (r : ℕ) :
    pack x c r * pack x d r = pack x (convCoeff c d r) (r + r) := by
  simp only [pack, convCoeff, Nat.cast_sum]
  symm
  calc ∑ k ∈ range (r + r), (∑ i ∈ range r, ∑ j ∈ range r,
        ((if i + j = k then c i * d j else 0 : ℕ) : S)) * x ^ k
      = ∑ i ∈ range r, ∑ j ∈ range r, ∑ k ∈ range (r + r),
          if k = i + j then (c i : S) * x ^ i * ((d j : S) * x ^ j) else 0 := by
        simp only [sum_mul]
        rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
        refine sum_congr rfl fun k _ => ?_
        split_ifs with h1 h2 h2
        · subst h1; push_cast; ring
        · omega
        · omega
        · simp
    _ = _ := by
        rw [sum_mul]
        refine sum_congr rfl fun i hi => ?_
        rw [mul_sum]
        refine sum_congr rfl fun j hj => ?_
        rw [sum_ite_eq']
        simp only [mem_range] at hi hj
        rw [ite_eq_left_iff.2 (fun h => absurd (by simp; omega) h)]

/- **Folded convolution digits are small.** If all digits are at most $B$, then for $k < r$ the
convolution digits of $X^k$ and $X^{k+r}$ add up to at most $r B^2$: every $i < r$ meets exactly
one $j < r$ with $i + j \in \{k, k + r\}$. -/
theorem convCoeff_add_convCoeff_le {c d : ℕ → ℕ} {B r k : ℕ} (hc : ∀ i, c i ≤ B) (hd : ∀ i, d i ≤ B)
    (hk : k < r) : convCoeff c d r k + convCoeff c d r (k + r) ≤ r * (B * B) := by
  rw [convCoeff, convCoeff, ← sum_add_distrib]
  calc _ ≤ ∑ _i ∈ range r, B * B := sum_le_sum fun i hi => ?_
    _ = r * (B * B) := by simp
  simp only [mem_range] at hi
  rw [← sum_add_distrib]
  calc _ = ∑ j ∈ range r, if j = (if i ≤ k then k - i else k + r - i) then c i * d j else 0 := by
        refine sum_congr rfl fun j hj => ?_
        simp only [mem_range] at hj
        split_ifs <;> omega
    _ ≤ B * B := by
        rw [sum_ite_eq']
        split_ifs
        all_goals first | exact Nat.mul_le_mul (hc i) (hd _) | exact Nat.zero_le _

/- **Packings are bounded.** If the $k$ digits are less than $pw$, the packing is less than
$pw^k$. -/
theorem pack_lt {pw : ℕ} {c : ℕ → ℕ} {k : ℕ} (hc : ∀ i < k, c i < pw) : pack pw c k < pw ^ k := by
  induction k generalizing c with
  | zero => simp [pack_zero]
  | succ k ih =>
    rw [pack_succ, pow_succ']
    have h0 := hc 0 (by omega)
    have h1 := ih (c := fun i => c (i + 1)) (fun i hi => hc _ (by omega))
    nlinarith

/- **Reading a digit.** If the $k$ digits are less than $pw$, digit $j < k$ of the packing plus
$pw^k t$ is $c_j$. -/
theorem pack_add_mul_div_mod {pw : ℕ} {c : ℕ → ℕ} {k : ℕ} (hc : ∀ i < k, c i < pw) (t : ℕ)
    {j : ℕ} (hj : j < k) : (pack pw c k + pw ^ k * t) / pw ^ j % pw = c j := by
  induction k generalizing c j with
  | zero => omega
  | succ k ih =>
    have h0 := hc 0 (by omega)
    have hpw : 0 < pw := by omega
    rw [pack_succ, pow_succ', mul_assoc, add_assoc, ← mul_add, Nat.cast_id]
    rcases j with _ | j
    · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    · rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hpw, Nat.div_eq_of_lt h0,
        zero_add]
      exact ih (c := fun i => c (i + 1)) (fun i hi => hc _ (by omega)) (by omega)

/- **The low part.** If the $k$ digits are less than $pw$, the packing plus $pw^k t$ is the
packing modulo $pw^k$. -/
theorem pack_add_mul_mod {pw : ℕ} {c : ℕ → ℕ} {k : ℕ} (hc : ∀ i < k, c i < pw) (t : ℕ) :
    (pack pw c k + pw ^ k * t) % pw ^ k = pack pw c k := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pack_lt hc)]

/- **The high part.** If the $k$ digits are less than $pw$, the packing plus $pw^k t$ divided by
$pw^k$ is $t$. -/
theorem pack_add_mul_div {pw : ℕ} {c : ℕ → ℕ} {k : ℕ} (hc : ∀ i < k, c i < pw) (t : ℕ) :
    (pack pw c k + pw ^ k * t) / pw ^ k = t := by
  have := pack_lt hc
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt this, zero_add]

/- **Coefficient reduction.** `reduceCoeffs n pw k s acc sh` adds to `acc` the packing, at place
value `sh`, of the $k$ lowest base-$pw$ digits of $s$, each reduced modulo $n$. -/
theorem reduceCoeffs_eq (n pw : ℕ) (k s acc sh : ℕ) :
    reduceCoeffs n pw k s acc sh = acc + sh * pack pw (fun i => s / pw ^ i % pw % n) k := by
  induction k generalizing s acc sh with
  | zero => simp [reduceCoeffs, pack_zero]
  | succ k ih =>
    rw [reduceCoeffs, ih, pack_succ]
    simp only [pow_zero, Nat.div_one, Nat.cast_id, pow_succ', Nat.div_div_eq_div_mul]
    ring

/- **Normal form.** `normalize n r pw s` packs the $r$ lowest base-$pw$ digits of $s$, each
reduced modulo $n$. -/
theorem normalize_eq (n r pw s : ℕ) :
    normalize n r pw s = pack pw (fun i => s / pw ^ i % pw % n) r := by
  simp [normalize, reduceCoeffs_eq]

/- **Packing one digit.** The packing whose only nonzero digit is $v$ at place $m < k$ is
$v x^m$. -/
theorem pack_single {S : Type*} [CommSemiring S] (x : S) (m v k : ℕ) (hm : m < k) :
    pack x (fun i => if i = m then v else 0) k = v * x ^ m := by
  simp only [pack, Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul]
  rw [sum_ite_eq']
  simp [hm]

end Cslib.Algorithms.Lean.AKS.Ref

/- END PORT SOURCE library/CSLibExt/Algorithms/Lean/NumberTheory/AKS/RefCorrect/Pack.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Algorithms/Lean/NumberTheory/AKS/RefCorrect/Poly.lean SHA256 e1cb90fb432151803fb29fd3bb1af3cc75762774260a0f2ab2e4c1eeae75f1dc
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# The packed congruence test

A polynomial over $\mathbb{Z}/n\mathbb{Z}$ reduced modulo $X^r - 1$ is packed into one natural
number at base $pw = 2^w$, one coefficient in $[0, n)$ per digit (`Packs`). `polyMulMod` multiplies
packed forms, `polyPowLoop` raises them to a power by repeated squaring, and equal packed forms
are packed forms of polynomials with equal remainders, so `polyCheckRef n r a` decides the AKS
congruence `CongHolds n r a` once $w$ = `width n r` is wide enough.
-/

section

namespace Cslib.Algorithms.Lean.AKS.Ref

open Finset Polynomial

variable {R : Type*} [CommRing R]

/- **Coefficients of a packed polynomial.** Coefficient $j$ of $\sum_{i < k} c_i X^i$ is $c_j$
for $j < k$ and $0$ otherwise. -/
theorem coeff_pack_X (c : ℕ → ℕ) (k j : ℕ) :
    (pack (X : R[X]) c k).coeff j = if j < k then (c j : R) else 0 := by
  simp only [pack, ← map_natCast (C : R →+* R[X])]
  rw [finsetSum_coeff]
  simp

private theorem degree_X_pow_sub_one' [Nontrivial R] {r : ℕ} (hr : 0 < r) :
    (X ^ r - 1 : R[X]).degree = r := by
  rw [← C_1, degree_X_pow_sub_C hr]

/- **Short polynomials are remainders.** A polynomial $\sum_{i < r} c_i X^i$ is its own remainder
modulo $X^r - 1$. -/
theorem pack_X_modByMonic [Nontrivial R] (c : ℕ → ℕ) {r : ℕ} (hr : 0 < r) :
    pack (X : R[X]) c r %ₘ (X ^ r - 1) = pack X c r := by
  rw [(modByMonic_eq_self_iff ((by simpa only [C_1] using (monic_X_pow_sub_C (1 : R) hr.ne')))).2]
  rw [degree_X_pow_sub_one' hr, degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_pack_X, if_neg (by omega)]

/- **Packed forms.** The number $s$ is a packed form of $f \in (\mathbb{Z}/n\mathbb{Z})[X]$
modulo $X^r - 1$ at base $pw$: $s = \sum_{i < r} c_i \, pw^i$ with digits $c_i < n$, and the
remainder of $f$ modulo $X^r - 1$ is $\sum_{i < r} c_i X^i$. -/
def Packs (n r pw s : ℕ) (f : (ZMod n)[X]) : Prop :=
  ∃ c : ℕ → ℕ, (∀ i, c i < n) ∧ s = pack pw c r ∧ f %ₘ (X ^ r - 1) = pack X c r

variable {n r pw : ℕ}

/- **Packed forms see only remainders.** A packed form of $f$ is one of every $g$ congruent to
$f$ modulo $X^r - 1$. -/
theorem Packs.congr {s : ℕ} {f g : (ZMod n)[X]} (hr : 0 < r) (h : Packs n r pw s f)
    (hfg : (X ^ r - 1 : (ZMod n)[X]) ∣ f - g) : Packs n r pw s g := by
  obtain ⟨c, hc, hs, hf⟩ := h
  exact ⟨c, hc, hs, (modByMonic_eq_of_dvd_sub ((by simpa only [C_1] using (monic_X_pow_sub_C (1 : ZMod n) hr.ne'))) hfg).symm.trans hf⟩

/- **Coefficients reduce modulo `n`.** In $(\mathbb{Z}/n\mathbb{Z})[X]$, reducing each
coefficient modulo $n$ does not change a packed polynomial. -/
theorem pack_X_natCast_mod (c : ℕ → ℕ) (k : ℕ) :
    pack (X : (ZMod n)[X]) (fun i => c i % n) k = pack X c k := by
  refine sum_congr rfl fun i _ => ?_
  rw [← map_natCast (C : ZMod n →+* (ZMod n)[X]), ZMod.natCast_mod, map_natCast]

/- **Normal forms are packed forms.** `normalize n r pw s` is the packed form of the polynomial
whose coefficients are the $r$ lowest base-$pw$ digits of $s$. -/
theorem packs_normalize [hn : Fact (1 < n)] (hr : 0 < r) (s : ℕ) :
    Packs n r pw (normalize n r pw s) (pack X (fun i => s / pw ^ i % pw) r) := by
  have hn0 : 0 < n := by have := hn.out; omega
  refine ⟨fun i => s / pw ^ i % pw % n, fun i => Nat.mod_lt _ hn0, normalize_eq _ _ _ _, ?_⟩
  rw [pack_X_modByMonic _ hr, pack_X_natCast_mod]

/- **Normal forms of packings.** If $s$ packs $r$ digits $d_i < pw$, then `normalize n r pw s` is
the packed form of $\sum_{i < r} d_i X^i$. -/
theorem packs_normalize_of_eq [Fact (1 < n)] (hr : 0 < r) {s : ℕ} {d : ℕ → ℕ}
    (hd : ∀ i < r, d i < pw)
    (hs : s = pack pw d r) : Packs n r pw (normalize n r pw s) (pack X d r) := by
  have := packs_normalize (n := n) (pw := pw) hr s
  convert this using 1
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have := pack_add_mul_div_mod hd 0 hi
  rw [mul_zero, add_zero, ← hs] at this
  dsimp only
  rw [this]

/- **Packed products.** If $r (n - 1)^2 < pw$, `polyMulMod` takes packed forms of $f$ and $g$ to
a packed form of $f g$: the convolution digits of the product need no carry, and adding the
high half to the low half folds the product modulo $X^r - 1$ with digits still below $pw$. -/
theorem packs_polyMulMod [Fact (1 < n)] (hr : 0 < r) (hpw : r * ((n - 1) * (n - 1)) < pw)
    {a b : ℕ} {f g : (ZMod n)[X]} (ha : Packs n r pw a f) (hb : Packs n r pw b g) :
    Packs n r pw (polyMulMod n r pw a b) (f * g) := by
  obtain ⟨c, hc, rfl, hf⟩ := ha
  obtain ⟨d, hd, rfl, hg⟩ := hb
  set e := convCoeff c d r with he
  have hbound : ∀ k < r, e k + e (r + k) < pw := fun k hk => by
    rw [Nat.add_comm r k]
    exact (convCoeff_add_convCoeff_le (B := n - 1) (fun i => by have := hc i; omega)
      (fun i => by have := hd i; omega) hk).trans_lt hpw
  have hmulN :
      pack pw c r * pack pw d r = pack pw e r + pw ^ r * pack pw (fun i => e (r + i)) r := by
    rw [pack_mul, pack_split]
  have he1 : ∀ k < r, e k < pw := fun k hk => by have := hbound k hk; omega
  have hsum : pack pw c r * pack pw d r % pw ^ r + pack pw c r * pack pw d r / pw ^ r =
      pack pw (fun i => e i + e (r + i)) r := by
    rw [hmulN, pack_add_mul_mod he1, pack_add_mul_div he1, pack_add]
  have key := packs_normalize_of_eq (n := n) hr hbound hsum
  rw [polyMulMod]
  refine key.congr hr ?_
  -- polynomial side
  have hfx := modByMonic_add_div f (X ^ r - 1)
  have hgx := modByMonic_add_div g (X ^ r - 1)
  rw [hf] at hfx
  rw [hg] at hgx
  have hmulX : pack (X : (ZMod n)[X]) c r * pack X d r =
      pack X e r + X ^ r * pack X (fun i => e (r + i)) r := by
    rw [pack_mul, pack_split]
  have haddX := pack_add (X : (ZMod n)[X]) e (fun i => e (r + i)) r
  refine ⟨-pack X (fun i => e (r + i)) r - pack X c r * (g /ₘ (X ^ r - 1)) -
    (f /ₘ (X ^ r - 1)) * pack X d r - (X ^ r - 1) * (f /ₘ (X ^ r - 1)) * (g /ₘ (X ^ r - 1)), ?_⟩
  linear_combination g * hfx + (pack X c r + (X ^ r - 1) * (f /ₘ (X ^ r - 1))) * hgx - hmulX -
    haddX

/- **Packed powers.** If $e < 2^{fuel}$, repeated squaring over `fuel` bits takes packed forms of
$F$ and $B$ to a packed form of $F B^e$. -/
theorem packs_polyPowLoop [Fact (1 < n)] (hr : 0 < r) (hpw : r * ((n - 1) * (n - 1)) < pw)
    (fuel : ℕ) {e base acc : ℕ} {F B : (ZMod n)[X]} (hacc : Packs n r pw acc F)
    (hbase : Packs n r pw base B) (he : e < 2 ^ fuel) :
    Packs n r pw (polyPowLoop n r pw fuel e base acc) (F * B ^ e) := by
  induction fuel generalizing e base acc F B with
  | zero =>
    obtain rfl : e = 0 := by simpa using he
    simpa [polyPowLoop] using hacc
  | succ k ih =>
    rw [polyPowLoop]
    have hb2 := packs_polyMulMod hr hpw hbase hbase
    have he2 : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
    split_ifs with h
    · have := ih (packs_polyMulMod hr hpw hacc hbase) hb2 he2
      convert this using 1
      conv_lhs => rw [← Nat.div_add_mod e 2, h]
      ring
    · have := ih hacc hb2 he2
      convert this using 1
      have h0 : e % 2 = 0 := by omega
      conv_lhs => rw [← Nat.div_add_mod e 2, h0]
      ring

/- **Equal packed forms.** If $n \le pw$, two packed forms are equal exactly when their
polynomials have equal remainders modulo $X^r - 1$. -/
theorem packs_eq_iff (hpw : n ≤ pw) {s t : ℕ} {f g : (ZMod n)[X]}
    (hs : Packs n r pw s f) (ht : Packs n r pw t g) :
    s = t ↔ f %ₘ (X ^ r - 1) = g %ₘ (X ^ r - 1) := by
  obtain ⟨c, hc, rfl, hf⟩ := hs
  obtain ⟨d, hd, rfl, hg⟩ := ht
  rw [hf, hg]
  have hc' : ∀ i < r, c i < pw := fun i _ => (hc i).trans_le hpw
  have hd' : ∀ i < r, d i < pw := fun i _ => (hd i).trans_le hpw
  constructor
  · intro h
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have e1 := pack_add_mul_div_mod hc' 0 hi
    have e2 := pack_add_mul_div_mod hd' 0 hi
    rw [h] at e1
    rw [← e1.symm.trans e2]
  · intro h
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have := congrArg (fun p => p.coeff i) h
    simp only [coeff_pack_X, hi, ite_true] at this
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hc i), Nat.mod_eq_of_lt (hd i)] at this
    rw [this]

/- **Packed binomials.** If $m < r$ and $a + 1 < pw$, the normal form of $pw^m + a$ is a packed
form of $X^m + a$. -/
theorem packs_pow_add [Fact (1 < n)] (hr : 0 < r) {m a : ℕ} (hm : m < r) (ha : a + 1 < pw) :
    Packs n r pw (normalize n r pw (pw ^ m + a)) (X ^ m + C (a : ZMod n)) := by
  have hd : ∀ i < r, (fun i => (if i = m then 1 else 0) + (if i = 0 then a else 0)) i
      < pw := fun i _ => by dsimp only; split_ifs <;> omega
  have hs : pw ^ m + a = pack pw (fun i => (if i = m then 1 else 0) +
      (if i = 0 then a else 0)) r := by
    rw [← pack_add, pack_single _ _ _ _ hm, pack_single _ _ _ _ hr]
    simp
  convert packs_normalize_of_eq (n := n) hr hd hs using 1
  rw [← pack_add, pack_single _ _ _ _ hm, pack_single _ _ _ _ hr]
  simp

/- **Powers of `X` modulo `X ^ r - 1`.** $X^r - 1$ divides $X^n - X^{n \bmod r}$. -/
theorem X_pow_sub_X_pow_mod_dvd {R : Type*} [CommRing R] (n r : ℕ) :
    (X ^ r - 1 : R[X]) ∣ X ^ n - X ^ (n % r) := by
  have h := sub_dvd_pow_sub_pow (X ^ r : R[X]) 1 (n / r)
  rw [one_pow, ← pow_mul] at h
  have : (X : R[X]) ^ n - X ^ (n % r) = X ^ (n % r) * (X ^ (r * (n / r)) - 1) := by
    rw [mul_sub, mul_one, ← pow_add, Nat.mod_add_div]
  rw [this]
  exact h.mul_left _

/- **The packed congruence test.** For $n \ge 2$ and $r \ge 2$, if the coefficient width is wide
enough ($r (n - 1)^2 < 2^w$, $n \le 2^w$ and $a + 1 < 2^w$), `polyCheckRef n r a` decides the AKS
congruence $(X + a)^n \equiv X^n + a$ modulo $X^r - 1$ in $(\mathbb{Z}/n\mathbb{Z})[X]$. -/
theorem polyCheckRef_eq_true_iff [Fact (1 < n)] (hr : 2 ≤ r) {a : ℕ}
    (hw : r * ((n - 1) * (n - 1)) < 2 ^ width n r) (hn : n ≤ 2 ^ width n r)
    (ha : a + 1 < 2 ^ width n r) :
    polyCheckRef n r a = true ↔ CongHolds n r a := by
  have hr0 : 0 < r := by omega
  rw [polyCheckRef, beq_iff_eq, CongHolds]
  have hbase := packs_pow_add (n := n) hr0 (Nat.mod_lt 1 hr0) ha
  rw [Nat.mod_eq_of_lt (show 1 < r by omega), pow_one, pow_one] at hbase
  rw [Nat.mod_eq_of_lt (show 1 < r by omega), pow_one]
  have hone := packs_pow_add (n := n) (pw := 2 ^ width n r) hr0 hr0 (a := 0) (by omega)
  simp only [pow_zero, add_zero, Nat.cast_zero, map_zero] at hone
  have hpow := packs_polyPowLoop hr0 hw (Nat.size n) (e := n) hone hbase (Nat.lt_size_self n)
  rw [one_mul] at hpow
  have hrhs := (packs_pow_add (n := n) hr0 (Nat.mod_lt n hr0) ha).congr hr0
    (g := X ^ n + C (a : ZMod n)) (by
      rw [show (X ^ (n % r) + C (a : ZMod n)) - (X ^ n + C (a : ZMod n)) =
        -(X ^ n - X ^ (n % r)) by ring]
      exact (X_pow_sub_X_pow_mod_dvd n r).neg_right)
  exact packs_eq_iff hn hpow hrhs

end Cslib.Algorithms.Lean.AKS.Ref

/- END PORT SOURCE library/CSLibExt/Algorithms/Lean/NumberTheory/AKS/RefCorrect/Poly.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Algorithms/Lean/NumberTheory/AKS/RefCorrect/Root.lean SHA256 ef54739919de5985437f6e26abc078e62b6b22b8e22d8faa38c59db872fbde7e
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# The arithmetic perfect-power test

Binary search keeps $lo^b \le n < hi^b$ and halves $hi - lo$, so `rootFloor n b` is the floor of
the $b$-th root of $n$, and `perfectPowerRef n` decides whether $n \ge 2$ is a perfect power.
-/

section

namespace Cslib.Algorithms.Lean.AKS.Ref

/- **Binary search for an integer root.** If $lo^b \le n < hi^b$ with $b \ne 0$ and
$hi - lo \le 2^{fuel}$, then the search returns $x$ with $x^b \le n < (x + 1)^b$. -/
theorem rootSearch_spec (n b : ℕ) (hb : b ≠ 0) (fuel lo hi : ℕ) (hlo : lo ^ b ≤ n)
    (hhi : n < hi ^ b) (hgap : hi - lo ≤ 2 ^ fuel) :
    rootSearch n b fuel lo hi ^ b ≤ n ∧ n < (rootSearch n b fuel lo hi + 1) ^ b := by
  induction fuel generalizing lo hi with
  | zero =>
    have hlt : lo < hi := (Nat.pow_lt_pow_iff_left hb).1 (hlo.trans_lt hhi)
    have : hi = lo + 1 := by simp at hgap; omega
    subst this
    exact ⟨hlo, hhi⟩
  | succ k ih =>
    have hlt : lo < hi := (Nat.pow_lt_pow_iff_left hb).1 (hlo.trans_lt hhi)
    rw [rootSearch]
    split_ifs with h1 h2
    · exact ih _ _ h2 hhi (by rw [pow_succ] at hgap; omega)
    · exact ih _ _ hlo (by omega) (by rw [pow_succ] at hgap; omega)
    · have : hi = lo + 1 := by omega
      subst this
      exact ⟨hlo, hhi⟩

/- **Integer roots.** For $b \ne 0$, `rootFloor n b` is the floor $x$ of the $b$-th root of $n$:
$x^b \le n < (x + 1)^b$. -/
theorem rootFloor_spec (n b : ℕ) (hb : b ≠ 0) :
    rootFloor n b ^ b ≤ n ∧ n < (rootFloor n b + 1) ^ b := by
  refine rootSearch_spec n b hb _ _ _ (by simp [hb]) ?_ ?_
  · exact (Nat.lt_succ_self n).trans_le (Nat.le_self_pow hb _)
  · have := Nat.lt_size_self n
    rw [pow_succ]; omega

/- **Exact roots.** For $b \ne 0$, $n$ is a $b$-th power exactly when the floor of its $b$-th
root, raised to the power $b$, is $n$. -/
theorem rootFloor_pow_eq_iff (n b : ℕ) (hb : b ≠ 0) :
    rootFloor n b ^ b = n ↔ ∃ a, a ^ b = n := by
  refine ⟨fun h => ⟨_, h⟩, ?_⟩
  rintro ⟨a, rfl⟩
  obtain ⟨h1, h2⟩ := rootFloor_spec (a ^ b) b hb
  have e1 := (Nat.pow_le_pow_iff_left hb).1 h1
  have e2 := (Nat.pow_lt_pow_iff_left hb).1 h2
  rw [show rootFloor (a ^ b) b = a by omega]

/- **The arithmetic perfect-power test.** For $n \ge 2$, `perfectPowerRef n` is true exactly
when $n$ is a perfect power: a power $a^b = n$ with $b \ge 2$ has $a \ge 2$, so
$2^b \le n < 2^{\operatorname{size}(n)}$, and the exponents $2, \dots, \operatorname{size}(n)$
suffice. -/
theorem perfectPowerRef_eq_true_iff (n : ℕ) (hn : 2 ≤ n) :
    perfectPowerRef n = true ↔ IsPerfectPower n := by
  rw [perfectPowerRef, List.any_eq_true, IsPerfectPower]
  simp only [List.mem_range'_1, beq_iff_eq]
  constructor
  · rintro ⟨b, ⟨h1, -⟩, h⟩
    obtain ⟨a, ha⟩ := (rootFloor_pow_eq_iff n b (by omega)).1 h
    exact ⟨a, b, h1, ha⟩
  · rintro ⟨a, b, hb, rfl⟩
    have ha : 2 ≤ a := by
      rcases Nat.lt_or_ge a 2 with h | h
      · interval_cases a <;> simp [Nat.zero_pow (by omega : 0 < b)] at hn
      · exact h
    have hlt : b < Nat.size (a ^ b) :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1
        ((Nat.pow_le_pow_left ha b).trans_lt (Nat.lt_size_self _))
    exact ⟨b, ⟨hb, by omega⟩, (rootFloor_pow_eq_iff _ b (by omega)).2 ⟨a, rfl⟩⟩

end Cslib.Algorithms.Lean.AKS.Ref

/- END PORT SOURCE library/CSLibExt/Algorithms/Lean/NumberTheory/AKS/RefCorrect/Root.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Algorithms/Lean/NumberTheory/AKS/RefCorrect.lean SHA256 9d87ef1db27d0c706c0d676ba6158077e072060be99ea64d918ee210ce4174c4
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# The arithmetic AKS test computes the AKS test

`aksRef`, which works with natural numbers only, agrees with `aksTest`: the perfect-power test,
the modulus search and the small-factor test agree branch by branch
(`RefCorrect/Root.lean`, `RefCorrect/Basic.lean`), and in the last branch each packed congruence
test decides the corresponding AKS congruence (`RefCorrect/Poly.lean`), since every
$a \le$ `congBound n r` satisfies $a + 1 < 2^w$ for the coefficient width $w$ = `width n r`.
-/

section

namespace Cslib.Algorithms.Lean.AKS.Ref

private theorem width_bounds {n r a : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r) (ha : a ≤ congBound n r) :
    r * ((n - 1) * (n - 1)) < 2 ^ width n r ∧ n ≤ 2 ^ width n r ∧ a + 1 < 2 ^ width n r := by
  have hA := Nat.lt_size_self n
  have hB := Nat.lt_size_self r
  have hL := Nat.lt_two_pow_self (n := Nat.size n)
  have hsq := Nat.sqrt_le_self (r * Nat.size n ^ 2)
  have hw : 2 ^ width n r = 2 ^ Nat.size n * 2 ^ Nat.size n * 2 ^ Nat.size r * 2 := by
    rw [width, pow_succ, pow_add, two_mul, pow_add]
  rw [congBound] at ha
  rw [hw]
  set A := 2 ^ Nat.size n
  set B := 2 ^ Nat.size r
  set L := Nat.size n
  have h1 : r * ((n - 1) * (n - 1)) < A * A * B := by
    have : (n - 1) * (n - 1) < A * A := Nat.mul_self_lt_mul_self (by omega)
    calc r * ((n - 1) * (n - 1)) ≤ r * (A * A) := Nat.mul_le_mul_left _ this.le
      _ < B * (A * A) := Nat.mul_lt_mul_of_pos_right hB (by positivity)
      _ = A * A * B := by ring
  have h2 : r * L ^ 2 < A * A * B := by
    have : L ^ 2 < A * A := by rw [sq]; exact Nat.mul_self_lt_mul_self hL
    calc r * L ^ 2 ≤ r * (A * A) := Nat.mul_le_mul_left _ this.le
      _ < B * (A * A) := Nat.mul_lt_mul_of_pos_right hB (by positivity)
      _ = A * A * B := by ring
  have hA1 : 1 ≤ A := Nat.one_le_two_pow
  have hAAB : 2 ≤ A * A * B := by nlinarith
  refine ⟨by omega, ?_, by omega⟩
  nlinarith

/-- **The arithmetic AKS test agrees with the AKS test.** For every natural number $n$, the AKS
primality test run in natural-number arithmetic, with packed polynomials, returns the same answer as
the AKS test stated with polynomials over $\mathbb{Z}/n\mathbb{Z}$.

Source: derived here, for the algorithm of [M. Agrawal, N. Kayal and N. Saxena, *PRIMES is in P*
(p. 784)][agrawal2004primes]. -/
theorem aksRef_eq_aksTest (n : ℕ) : aksRef n = aksTest n := by
  rw [Bool.eq_iff_iff, aksRef, aksTest, aksRRef_eq_aksR]
  by_cases h2 : n < 2
  · simp [h2]
  have hn : 2 ≤ n := by omega
  have : Fact (1 < n) := ⟨by omega⟩
  have hr : 2 ≤ aksR n := two_le_aksR n
  simp only [h2, ite_false, decide_eq_true hn, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq]
  split_ifs with h3 h4 h5
  · simp only [false_iff]
    exact fun h => h.1.1 ((perfectPowerRef_eq_true_iff n hn).1 h3)
  · simp only [false_iff]
    exact fun h => h.1.2 ((smallFactorRef_eq_true_iff _ _).1 h4)
  · simp only [true_iff]
    exact ⟨⟨fun h => h3 ((perfectPowerRef_eq_true_iff n hn).2 h),
      fun h => h4 ((smallFactorRef_eq_true_iff _ _).2 h)⟩, Or.inl h5⟩
  · simp only [List.all_eq_true, List.mem_range'_1, Finset.mem_Icc]
    have hpp : ¬IsPerfectPower n := fun h => h3 ((perfectPowerRef_eq_true_iff n hn).2 h)
    have hsf : ¬HasSmallFactor n (aksR n) := fun h => h4 ((smallFactorRef_eq_true_iff _ _).2 h)
    simp only [hpp, hsf, not_false_eq_true, and_self, h5, false_or, true_and]
    refine forall_congr' fun a => ⟨fun h ha => ?_, fun h ha => ?_⟩
    · obtain ⟨b1, b2, b3⟩ := width_bounds hn hr ha.2
      exact (polyCheckRef_eq_true_iff hr b1 b2 b3).1 (h ⟨ha.1, by omega⟩)
    · obtain ⟨b1, b2, b3⟩ := width_bounds hn hr (show a ≤ congBound n (aksR n) by omega)
      exact (polyCheckRef_eq_true_iff hr b1 b2 b3).2 (h ⟨ha.1, by omega⟩)

end Cslib.Algorithms.Lean.AKS.Ref

/- END PORT SOURCE library/CSLibExt/Algorithms/Lean/NumberTheory/AKS/RefCorrect.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Defs.lean SHA256 15c807ceecb3e4a0e72975bb819c368e14eabcad50a5cab2aeb11236d46ac8b8
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# Binary register programs

A small structured programming language over finitely many registers holding natural numbers,
with a step-counting big-step semantics. Its primitive statements are the ones a multi-stack
Turing machine performs in time linear in the bit length of its operands: clearing, incrementing,
copying, adding, truncated subtraction, doubling and halving. Each primitive statement, each
evaluated branch condition and each loop test costs one step.

No primitive statement lengthens the binary representation of any register by more than one bit,
so after `t` steps every register has at most `s + t` bits, where `s` bounds the bit length of
the initial registers. A run of `t` steps is therefore simulated by a multi-stack Turing machine
in time polynomial in `s + t`, which makes the language a sound costed program model for the
class `P`.

## Main definitions

* `Cslib.Complexity.BinReg.Stmt`: programs over `R` registers.
* `Cslib.Complexity.BinReg.Exec`: `Exec p σ σ' t` says that `p`, started with registers `σ`,
  terminates with registers `σ'` after exactly `t` steps.
-/

section

namespace Cslib.Complexity.BinReg

/- **Register files.** The contents of `R` registers, each a natural number. -/
abbrev Regs (R : ℕ) := Fin R → ℕ

/- **Branch conditions.** `lt i j` tests $r_i < r_j$ and `odd i` tests whether $r_i$ is odd. -/
inductive Cond (R : ℕ) where
  | lt (i j : Fin R)
  | odd (i : Fin R)
  deriving DecidableEq

/- **Evaluation of a branch condition** on a register file. -/
def Cond.eval {R : ℕ} : Cond R → Regs R → Bool
  | .lt i j, σ => decide (σ i < σ j)
  | .odd i, σ => σ i % 2 == 1

/-- **Binary register programs.** A binary register program over registers $r_0, \dots, r_{R-1}$,
each holding a natural number, is built from the primitive statements $r_i := 0$, $r_i := r_i + 1$,
$r_i := r_j$, $r_i := r_j + r_k$, $r_i := r_j \mathbin{\dot-} r_k$ (subtraction truncated at $0$),
$r_i := 2 r_i$ and $r_i := \lfloor r_i / 2 \rfloor$, whose operands are read before the target is
written, by sequencing, by branching on a condition $r_j < r_k$ or "$r_j$ is odd", and by while
loops on such a condition.

Source: derived here. -/
inductive Stmt (R : ℕ) where
  | zero (i : Fin R)
  | inc (i : Fin R)
  | copy (i j : Fin R)
  | add (i j k : Fin R)
  | sub (i j k : Fin R)
  | dbl (i : Fin R)
  | half (i : Fin R)
  | seq (s u : Stmt R)
  | ite (c : Cond R) (s u : Stmt R)
  | loop (c : Cond R) (body : Stmt R)
  deriving DecidableEq

/-- **Running a binary register program.** A binary register program, started with given register
contents, terminates with final register contents after exactly $t$ steps, where a primitive
statement takes one step, a branch takes one step to evaluate its condition plus the steps of the
branch taken, and a while loop takes one step for each evaluation of its condition plus the steps
of its iterations.

Source: derived here. -/
inductive Exec {R : ℕ} : Stmt R → Regs R → Regs R → ℕ → Prop
  | zero (i : Fin R) (σ : Regs R) : Exec (.zero i) σ (Function.update σ i 0) 1
  | inc (i : Fin R) (σ : Regs R) : Exec (.inc i) σ (Function.update σ i (σ i + 1)) 1
  | copy (i j : Fin R) (σ : Regs R) : Exec (.copy i j) σ (Function.update σ i (σ j)) 1
  | add (i j k : Fin R) (σ : Regs R) : Exec (.add i j k) σ (Function.update σ i (σ j + σ k)) 1
  | sub (i j k : Fin R) (σ : Regs R) : Exec (.sub i j k) σ (Function.update σ i (σ j - σ k)) 1
  | dbl (i : Fin R) (σ : Regs R) : Exec (.dbl i) σ (Function.update σ i (2 * σ i)) 1
  | half (i : Fin R) (σ : Regs R) : Exec (.half i) σ (Function.update σ i (σ i / 2)) 1
  | seq {s u : Stmt R} {σ σ₁ σ₂ : Regs R} {t₁ t₂ : ℕ} :
      Exec s σ σ₁ t₁ → Exec u σ₁ σ₂ t₂ → Exec (.seq s u) σ σ₂ (t₁ + t₂)
  | iteTrue {c : Cond R} {s u : Stmt R} {σ σ' : Regs R} {t : ℕ} :
      c.eval σ = true → Exec s σ σ' t → Exec (.ite c s u) σ σ' (t + 1)
  | iteFalse {c : Cond R} {s u : Stmt R} {σ σ' : Regs R} {t : ℕ} :
      c.eval σ = false → Exec u σ σ' t → Exec (.ite c s u) σ σ' (t + 1)
  | loopFalse {c : Cond R} {body : Stmt R} {σ : Regs R} :
      c.eval σ = false → Exec (.loop c body) σ σ 1
  | loopTrue {c : Cond R} {body : Stmt R} {σ σ₁ σ₂ : Regs R} {t₁ t₂ : ℕ} :
      c.eval σ = true → Exec body σ σ₁ t₁ → Exec (.loop c body) σ₁ σ₂ t₂ →
        Exec (.loop c body) σ σ₂ (t₁ + t₂ + 1)

/- **Initial register file.** Register `i` holds `n` and every other register holds `0`. -/
def initRegs {R : ℕ} (i : Fin R) (n : ℕ) : Regs R := Function.update (fun _ => 0) i n

end Cslib.Complexity.BinReg

/- END PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Defs.lean -/

/- Custom elab tactic removed; every apply use is expanded to apply. -/

/- BEGIN PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Lib/WP.lean SHA256 b93c8c8ae32fc806fb952d83a9d0b3d50622685926c8db9c7f245a1929264e09
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# Budgeted total-correctness specifications for binary register programs

`WP p σ T Q` says that the program `p`, started with registers `σ`, terminates within at most
`T` steps in a register file satisfying `Q`. This file proves the rules that build such
specifications compositionally: one rule per primitive statement, sequencing, branching, a
while-loop rule with an invariant and a decreasing measure, and a counting-loop rule that runs
a body a given number of times while a register counts down.
-/

section

namespace Cslib.Complexity.BinReg

open Function

/- **Budgeted weakest precondition.** `WP p σ T Q`: the program `p`, started with registers `σ`,
terminates within at most `T` steps with registers satisfying `Q`. -/
def WP {R : ℕ} (p : Stmt R) (σ : Regs R) (T : ℕ) (Q : Regs R → Prop) : Prop :=
  ∃ σ' t, Exec p σ σ' t ∧ t ≤ T ∧ Q σ'

namespace WP

variable {R : ℕ} {p s u body : Stmt R} {σ : Regs R} {T T' : ℕ} {Q Q' : Regs R → Prop}

/- **Consequence rule.** A specification survives a larger budget and a weaker
postcondition. -/
theorem mono (h : WP p σ T Q) (hT : T ≤ T') (hQ : ∀ σ', Q σ' → Q' σ') : WP p σ T' Q' := by
  obtain ⟨σ', t, he, ht, hq⟩ := h
  exact ⟨σ', t, he, ht.trans hT, hQ σ' hq⟩

/- **Budget weakening.** -/
theorem le (h : WP p σ T Q) (hT : T ≤ T') : WP p σ T' Q := h.mono hT fun _ h => h

/- **Postcondition weakening.** -/
theorem post (h : WP p σ T Q) (hQ : ∀ σ', Q σ' → Q' σ') : WP p σ T Q' := h.mono le_rfl hQ

theorem zero (i : Fin R) (h : Q (update σ i 0)) : WP (.zero i) σ 1 Q :=
  ⟨_, 1, .zero i σ, le_rfl, h⟩

theorem inc (i : Fin R) (h : Q (update σ i (σ i + 1))) : WP (.inc i) σ 1 Q :=
  ⟨_, 1, .inc i σ, le_rfl, h⟩

theorem copy (i j : Fin R) (h : Q (update σ i (σ j))) : WP (.copy i j) σ 1 Q :=
  ⟨_, 1, .copy i j σ, le_rfl, h⟩

theorem add (i j k : Fin R) (h : Q (update σ i (σ j + σ k))) : WP (.add i j k) σ 1 Q :=
  ⟨_, 1, .add i j k σ, le_rfl, h⟩

theorem sub (i j k : Fin R) (h : Q (update σ i (σ j - σ k))) : WP (.sub i j k) σ 1 Q :=
  ⟨_, 1, .sub i j k σ, le_rfl, h⟩

theorem dbl (i : Fin R) (h : Q (update σ i (2 * σ i))) : WP (.dbl i) σ 1 Q :=
  ⟨_, 1, .dbl i σ, le_rfl, h⟩

theorem half (i : Fin R) (h : Q (update σ i (σ i / 2))) : WP (.half i) σ 1 Q :=
  ⟨_, 1, .half i σ, le_rfl, h⟩

theorem zero' (i : Fin R) : WP (.zero i) σ 1 (· = update σ i 0) := zero i rfl

theorem inc' (i : Fin R) : WP (.inc i) σ 1 (· = update σ i (σ i + 1)) := inc i rfl

theorem copy' (i j : Fin R) : WP (.copy i j) σ 1 (· = update σ i (σ j)) := copy i j rfl

theorem add' (i j k : Fin R) : WP (.add i j k) σ 1 (· = update σ i (σ j + σ k)) := add i j k rfl

theorem sub' (i j k : Fin R) : WP (.sub i j k) σ 1 (· = update σ i (σ j - σ k)) := sub i j k rfl

theorem dbl' (i : Fin R) : WP (.dbl i) σ 1 (· = update σ i (2 * σ i)) := dbl i rfl

theorem half' (i : Fin R) : WP (.half i) σ 1 (· = update σ i (σ i / 2)) := half i rfl

/- **Sequencing.** The budgets add up. -/
theorem seq {T₁ T₂ : ℕ} {P : Regs R → Prop} (h₁ : WP s σ T₁ P)
    (h₂ : ∀ σ₁, P σ₁ → WP u σ₁ T₂ Q) : WP (.seq s u) σ (T₁ + T₂) Q := by
  obtain ⟨σ₁, t₁, he₁, ht₁, hp⟩ := h₁
  obtain ⟨σ₂, t₂, he₂, ht₂, hq⟩ := h₂ σ₁ hp
  exact ⟨σ₂, t₁ + t₂, .seq he₁ he₂, by omega, hq⟩

/- **Branching.** The budget is the sum of both branches' budgets plus one. -/
theorem ite {c : Cond R} {T₁ T₂ : ℕ} (h₁ : c.eval σ = true → WP s σ T₁ Q)
    (h₂ : c.eval σ = false → WP u σ T₂ Q) : WP (.ite c s u) σ (T₁ + T₂ + 1) Q := by
  cases hc : c.eval σ
  · obtain ⟨σ', t, he, ht, hq⟩ := h₂ hc
    exact ⟨σ', t + 1, .iteFalse hc he, by omega, hq⟩
  · obtain ⟨σ', t, he, ht, hq⟩ := h₁ hc
    exact ⟨σ', t + 1, .iteTrue hc he, by omega, hq⟩

/- **Branching on a true condition.** -/
theorem iteT {c : Cond R} (hc : c.eval σ = true) (h : WP s σ T Q) :
    WP (.ite c s u) σ (T + 1) Q := by
  obtain ⟨σ', t, he, ht, hq⟩ := h
  exact ⟨σ', t + 1, .iteTrue hc he, by omega, hq⟩

/- **Branching on a false condition.** -/
theorem iteF {c : Cond R} (hc : c.eval σ = false) (h : WP u σ T Q) :
    WP (.ite c s u) σ (T + 1) Q := by
  obtain ⟨σ', t, he, ht, hq⟩ := h
  exact ⟨σ', t + 1, .iteFalse hc he, by omega, hq⟩

/- **While loops.** If from every state satisfying the invariant `I` and the loop condition the
body runs within `Tb` steps, keeps `I` and decreases the measure `μ`, then the loop, started in a
state satisfying `I` with measure at most `K`, ends within `(K + 1) * (Tb + 1)` steps in a state
satisfying `I` and falsifying the condition. -/
theorem loop {c : Cond R} (I : Regs R → Prop) (μ : Regs R → ℕ) (K Tb : ℕ)
    (hbody : ∀ σ, I σ → c.eval σ = true → WP body σ Tb fun σ' => I σ' ∧ μ σ' < μ σ)
    (hI : I σ) (hμ : μ σ ≤ K) :
    WP (.loop c body) σ ((K + 1) * (Tb + 1)) fun σ' => I σ' ∧ c.eval σ' = false := by
  induction K generalizing σ with
  | zero =>
    cases hc : c.eval σ
    · exact ⟨σ, 1, .loopFalse hc, by omega, hI, hc⟩
    · obtain ⟨σ₁, t₁, he₁, ht₁, hI₁, hμ₁⟩ := hbody σ hI hc
      omega
  | succ K ih =>
    cases hc : c.eval σ
    · exact ⟨σ, 1, .loopFalse hc, by nlinarith, hI, hc⟩
    · obtain ⟨σ₁, t₁, he₁, ht₁, hI₁, hμ₁⟩ := hbody σ hI hc
      obtain ⟨σ₂, t₂, he₂, ht₂, hq⟩ := ih hI₁ (by omega)
      exact ⟨σ₂, t₁ + t₂ + 1, .loopTrue hc he₁ he₂, by nlinarith, hq⟩

/- **While loops, with a consequence.** `loop` followed by a weakening of its
postcondition. -/
theorem loop' {c : Cond R} (I : Regs R → Prop) (μ : Regs R → ℕ) (K Tb : ℕ)
    (hbody : ∀ σ, I σ → c.eval σ = true → WP body σ Tb fun σ' => I σ' ∧ μ σ' < μ σ)
    (hI : I σ) (hμ : μ σ ≤ K) (hQ : ∀ σ', I σ' → c.eval σ' = false → Q σ') :
    WP (.loop c body) σ ((K + 1) * (Tb + 1)) Q :=
  (loop I μ K Tb hbody hI hμ).post fun σ' h => hQ σ' h.1 h.2

/- **Extracting a run.** -/
theorem exists_exec (h : WP p σ T Q) : ∃ σ' t, Exec p σ σ' t ∧ t ≤ T ∧ Q σ' := h

end WP

/- **Counting loops.** `forLoop z o k body` runs `body` and then decrements register `k` (by the
contents of register `o`) while register `z` is less than register `k`. With `z` holding `0` and
`o` holding `1`, it runs `body` once for each unit in `k`. -/
def forLoop {R : ℕ} (z o k : Fin R) (body : Stmt R) : Stmt R :=
  .loop (.lt z k) (.seq body (.sub k k o))

namespace WP

variable {R : ℕ} {body : Stmt R} {σ : Regs R}

/- **Counting-loop rule.** Let `rep a σ` say that the register file `σ` represents the abstract
state `a`, insensitive to the counter `k`, and let `body` implement the step `F` without
touching `k`, `z` or `o` in the `i`-th round for every `i < n`. Then the loop started with `n`
in `k` represents `F^[n] a` at the end, within `(n + 1) * (Tb + 2)` steps. -/
theorem forLoopI {α : Type*} {z o k : Fin R} (hzk : z ≠ k) (hok : o ≠ k)
    (rep : α → Regs R → Prop) (F : α → α) (Tb n : ℕ) {a : α}
    (hrep : ∀ a σ v, rep a σ → rep a (update σ k v))
    (hbody : ∀ i < n, ∀ σ, rep (F^[i] a) σ → σ z = 0 → σ o = 1 → 0 < σ k →
      WP body σ Tb fun σ' => rep (F (F^[i] a)) σ' ∧ σ' k = σ k ∧ σ' z = 0 ∧ σ' o = 1)
    (h0 : rep a σ) (hk : σ k = n) (hz : σ z = 0) (ho : σ o = 1) :
    WP (BinReg.forLoop z o k body) σ ((n + 1) * (Tb + 2))
      fun σ' => rep (F^[n] a) σ' ∧ σ' k = 0 ∧ σ' z = 0 ∧ σ' o = 1 := by
  have key := WP.loop (body := .seq body (.sub k k o)) (c := .lt z k)
    (fun σ => σ k ≤ n ∧ rep (F^[n - σ k] a) σ ∧ σ z = 0 ∧ σ o = 1) (fun σ => σ k) n (Tb + 1)
    (fun σ ⟨hle, hr, hz, ho⟩ hc => by
      have hpos : 0 < σ k := by simpa [Cond.eval, hz] using hc
      refine WP.seq (hbody _ (by omega) σ hr hz ho hpos) fun σ₁ ⟨hr₁, hk₁, hz₁, ho₁⟩ => ?_
      refine WP.sub k k o ?_
      have : n - (σ k - 1) = (n - σ k) + 1 := by omega
      refine ⟨⟨by simp; omega, ?_, by simp [update_of_ne hzk, hz₁],
        by simp [update_of_ne hok, ho₁]⟩, by simp; omega⟩
      simp only [update_self, hk₁, ho₁, this, iterate_succ_apply']
      exact hrep _ _ _ hr₁)
    ⟨hk.le, by simpa [hk] using h0, hz, ho⟩ hk.le
  refine key.mono (by nlinarith) fun σ' ⟨⟨hle, hr, hz', ho'⟩, hc⟩ => ?_
  have h0' : σ' k = 0 := by simpa [Cond.eval, hz'] using hc
  exact ⟨by simpa [h0'] using hr, h0', hz', ho'⟩

/- **Counting-loop rule, uniform body.** `forLoopI` for a body that implements `F` on every
abstract state. -/
theorem forLoop {α : Type*} {z o k : Fin R} (hzk : z ≠ k) (hok : o ≠ k)
    (rep : α → Regs R → Prop) (F : α → α) (Tb n : ℕ) {a : α}
    (hrep : ∀ a σ v, rep a σ → rep a (update σ k v))
    (hbody : ∀ a σ, rep a σ → σ z = 0 → σ o = 1 → 0 < σ k →
      WP body σ Tb fun σ' => rep (F a) σ' ∧ σ' k = σ k ∧ σ' z = 0 ∧ σ' o = 1)
    (h0 : rep a σ) (hk : σ k = n) (hz : σ z = 0) (ho : σ o = 1) :
    WP (BinReg.forLoop z o k body) σ ((n + 1) * (Tb + 2))
      fun σ' => rep (F^[n] a) σ' ∧ σ' k = 0 ∧ σ' z = 0 ∧ σ' o = 1 :=
  forLoopI hzk hok rep F Tb n hrep (fun _ _ σ => hbody _ σ) h0 hk hz ho

/- **Counting-loop rule, with a bound and a consequence.** `forLoop` with the iteration count
bounded by `N` in the budget and a weakening of the postcondition. -/
theorem forLoop' {α : Type*} {z o k : Fin R} (hzk : z ≠ k) (hok : o ≠ k)
    (rep : α → Regs R → Prop) (F : α → α) (Tb N : ℕ) {a : α} {Q : Regs R → Prop}
    (hrep : ∀ a σ v, rep a σ → rep a (update σ k v))
    (hbody : ∀ i < σ k, ∀ τ, rep (F^[i] a) τ → τ z = 0 → τ o = 1 → 0 < τ k →
      WP body τ Tb fun σ' => rep (F (F^[i] a)) σ' ∧ σ' k = τ k ∧ σ' z = 0 ∧ σ' o = 1)
    (h0 : rep a σ) (hz : σ z = 0) (ho : σ o = 1) (hN : σ k ≤ N)
    (hQ : ∀ σ', rep (F^[σ k] a) σ' → σ' z = 0 → σ' o = 1 → Q σ') :
    WP (BinReg.forLoop z o k body) σ ((N + 1) * (Tb + 2)) Q :=
  (forLoopI hzk hok rep F Tb (σ k) hrep hbody h0 rfl hz ho).mono
    (Nat.mul_le_mul_right _ (by omega)) fun σ' h => hQ σ' h.1 h.2.2.1 h.2.2.2

end WP

end Cslib.Complexity.BinReg

/- END PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Lib/WP.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Lib/Basic.lean SHA256 1b8f8c7ce8cb190d1ab2c684fc249e7785426a8dd2f967f085301a841b7e3557
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# Conventions of the macro library

The macro library and the AKS program run on `128` registers. Register `0` always holds `0` and
register `1` always holds `1`; no macro writes them. Each macro owns a band of registers: it
reads its inputs from and writes its outputs to its band, and it changes no register below the
lowest register of its band (`Frame`). A macro that calls lower-level macros sits in a lower
band than theirs, so the registers of a caller survive the macros it calls.

This file also collects the facts about `Nat.size` that bound the iterations of the loops.
-/

section

namespace Cslib.Complexity.BinReg

open Function

/- **The register file of the macro library.** -/
abbrev Rg := Regs 128

/- **No operation.** Copying register `0` onto itself. -/
def skip : Stmt 128 := .copy 0 0

/- **Frames.** `Frame L σ σ'`: the registers below `L` agree in `σ` and `σ'`. -/
def Frame (L : ℕ) (σ σ' : Rg) : Prop := ∀ j : Fin 128, j.val < L → σ' j = σ j

/- **Constant registers.** Register `0` holds `0` and register `1` holds `1`. -/
def Consts (σ : Rg) : Prop := σ 0 = 0 ∧ σ 1 = 1

/- **Updates above the constants keep them.** -/
theorem Consts.upd {σ : Rg} (h : Consts σ) (i : Fin 128) (v : ℕ) (hi : 2 ≤ i.val := by decide) :
    Consts (Function.update σ i v) := by
  refine ⟨?_, ?_⟩ <;> rw [Function.update_of_ne] <;> first | exact h.1 | exact h.2 |
    (intro hh; subst hh; simp at hi)

namespace WP

theorem skip {σ : Rg} {Q : Rg → Prop} (h : Q σ) : WP BinReg.skip σ 1 Q :=
  WP.copy 0 0 (by simpa using h)

end WP

namespace Frame

theorem refl (L : ℕ) (σ : Rg) : Frame L σ σ := fun _ _ => rfl

theorem trans {L : ℕ} {σ₁ σ₂ σ₃ : Rg} (h₁ : Frame L σ₁ σ₂) (h₂ : Frame L σ₂ σ₃) :
    Frame L σ₁ σ₃ := fun j hj => (h₂ j hj).trans (h₁ j hj)

theorem mono {L L' : ℕ} {σ σ' : Rg} (h : Frame L σ σ') (hL : L' ≤ L) : Frame L' σ σ' :=
  fun j hj => h j (lt_of_lt_of_le hj hL)

theorem update {L : ℕ} {σ : Rg} (i : Fin 128) (hi : L ≤ i.val) (v : ℕ) :
    Frame L σ (Function.update σ i v) := fun j hj => by
  rw [Function.update_of_ne]
  intro h
  subst h
  omega

/- **Extending a frame by an update above it.** -/
theorem upd {L : ℕ} {σ τ : Rg} (h : Frame L σ τ) (i : Fin 128) (v : ℕ)
    (hi : L ≤ i.val := by decide) : Frame L σ (Function.update τ i v) :=
  h.trans (Frame.update i hi v)

/- **Composing a frame with a wider one.** -/
theorem trans_mono {L L' : ℕ} {σ τ τ' : Rg} (h : Frame L σ τ) (h' : Frame L' τ τ')
    (hL : L ≤ L') : Frame L σ τ' :=
  h.trans (h'.mono hL)

theorem consts {L : ℕ} {σ σ' : Rg} (h : Frame L σ σ') (hL : 2 ≤ L) (hc : Consts σ) :
    Consts σ' := ⟨(h 0 (by simp; omega)).trans hc.1, (h 1 (by simp; omega)).trans hc.2⟩

end Frame

/- **Updates above a frame.** -/
@[simp] theorem frame_update_right_iff {L : ℕ} {σ τ : Rg} {i : Fin 128} {v : ℕ}
    (hi : L ≤ i.val) : Frame L σ (Function.update τ i v) ↔ Frame L σ τ := by
  constructor
  · intro h j hj
    rw [← h j hj, Function.update_of_ne]
    intro hh
    subst hh
    omega
  · intro h
    exact h.trans (Frame.update i hi v)

@[simp] theorem frame_self {L : ℕ} {σ : Rg} : Frame L σ σ := Frame.refl L σ

/- **Updates above the constants.** -/
@[simp] theorem consts_update_iff {σ : Rg} {i : Fin 128} {v : ℕ} (hi : 2 ≤ i.val) :
    Consts (Function.update σ i v) ↔ Consts σ := by
  unfold Consts
  rw [Function.update_of_ne, Function.update_of_ne] <;>
  · intro hh
    subst hh
    simp at hi

/- **Register-file normalization.** Read registers through updates at literal indices and
merge repeated updates of one register. -/
-- try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] expanded at each use during sanitization.

/- **Register-file normalization in a hypothesis.** -/
-- try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at expanded at each use during sanitization.

/- **Halving shortens.** -/
theorem size_div_two_lt {b : ℕ} (hb : 0 < b) : Nat.size (b / 2) < Nat.size b := by
  have h1 : 0 < Nat.size b := Nat.size_pos.mpr hb
  have h2 : b < 2 ^ Nat.size b := Nat.lt_size_self b
  have h3 : b / 2 < 2 ^ (Nat.size b - 1) := by
    have : 2 ^ Nat.size b = 2 * 2 ^ (Nat.size b - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega
  have := Nat.size_le.mpr h3
  omega


end Cslib.Complexity.BinReg

/- END PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Lib/Basic.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Lib/Mul.lean SHA256 96a5eb6d20d1c9a3be286038f9230bf196e4e2fcf5cb6c3ef293da967ab2938a
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# Multiplication by shift and add

`mulProg` multiplies register `120` by register `121` into register `122`, in a number of steps
linear in the bit length of register `121`.
-/

section

namespace Cslib.Complexity.BinReg

open Function

/- **Multiplication.** Register `122` becomes the product of registers `120` and `121`, by
shift and add over the bits of register `121`; registers `120` and `121` are clobbered. -/
def mulProg : Stmt 128 :=
  .seq (.zero 122) (.loop (.lt 0 121)
    (.seq (.ite (.odd 121) (.add 122 122 120) skip) (.seq (.dbl 120) (.half 121))))


/- **Specification of `mulProg`.** With register `121` below `2 ^ Bn`, register `122` ends
holding the product of registers `120` and `121` within `6 * Bn + 7` steps; registers below `120`
are unchanged. -/
theorem mul_spec {Bn : ℕ} {σ : Rg} (hc : Consts σ) (hb : σ 121 < 2 ^ Bn) :
    WP mulProg σ (6 * Bn + 7) fun σ' => σ' 122 = σ 120 * σ 121 ∧ Frame 120 σ σ' := by
  apply WP.le
  · apply WP.seq (WP.zero' 122)
    rintro σ₁ rfl
    apply WP.loop' (fun τ => Consts τ ∧ Frame 120 σ τ ∧
        τ 122 + τ 120 * τ 121 = σ 120 * σ 121) (fun τ => Nat.size (τ 121)) Bn
    · rintro τ ⟨hcτ, hfτ, hinv⟩ hcond
      have hpos : 0 < τ 121 := by simpa [Cond.eval, hcτ.1] using hcond
      apply WP.seq (P := fun τ' => Consts τ' ∧ Frame 120 σ τ' ∧ τ' 121 = τ 121 ∧
          τ' 120 = τ 120 ∧ τ' 122 + 2 * τ' 120 * (τ' 121 / 2) = σ 120 * σ 121)
      · apply WP.ite
        · intro h
          apply WP.add
          have hodd : τ 121 % 2 = 1 := by simpa [Cond.eval] using h
          refine ⟨hcτ.upd 122 _, hfτ.upd 122 _, by simp, by simp, ?_⟩
          simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]
          rw [← hinv]
          have := Nat.div_add_mod (τ 121) 2
          rw [hodd] at this
          nlinarith
        · intro h
          apply WP.skip
          have hev : τ 121 % 2 = 0 := by
            have : ¬ τ 121 % 2 = 1 := by simpa [Cond.eval] using h
            omega
          refine ⟨hcτ, hfτ, rfl, rfl, ?_⟩
          rw [← hinv]
          have := Nat.div_add_mod (τ 121) 2
          rw [hev] at this
          nlinarith
      · rintro τ₁ ⟨hc₁, hf₁, h1, h2, h3⟩
        apply WP.seq (WP.dbl' 120)
        rintro τ₂ rfl
        apply WP.half
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · exact (hc₁.upd 120 _).upd 121 _
        · exact (hf₁.upd 120 _).upd 121 _
        · simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]
          rw [← h3]
        · simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne, h1]
          exact size_div_two_lt hpos
    · exact ⟨hc.upd 122 _, (Frame.refl _ _).upd 122 _, by simp⟩
    · simpa using Nat.size_le.mpr hb
    · rintro σ' ⟨_, hf, hinv⟩ hcond
      refine ⟨?_, hf⟩
      have : σ' 121 = 0 := by simpa [Cond.eval, hf 0 (by simp), hc.1] using hcond
      simpa [this] using hinv
  · omega
end Cslib.Complexity.BinReg

/- END PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Lib/Mul.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Lib/Test.lean SHA256 72490950e26114cca82826162672c060f62cacdbaab31d4510e4f35077560cc2
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# Comparison tests

`eqT t x y` and `leT t x y` set register `t` to `1` when register `x` equals (respectively is at
most) register `y`, and to `0` otherwise.
-/

section

namespace Cslib.Complexity.BinReg

open Function

/- **Equality test.** Register `t` becomes `1` if registers `x` and `y` are equal, else `0`. -/
def eqT {R : ℕ} (t x y : Fin R) : Stmt R :=
  .ite (.lt x y) (.zero t) (.ite (.lt y x) (.zero t) (.seq (.zero t) (.inc t)))

/- **Order test.** Register `t` becomes `1` if register `x` is at most register `y`, else
`0`. -/
def leT {R : ℕ} (t x y : Fin R) : Stmt R :=
  .ite (.lt y x) (.zero t) (.seq (.zero t) (.inc t))

/- **Specification of `eqT`.** -/
theorem eqT_spec {R : ℕ} (t x y : Fin R) (σ : Regs R) :
    WP (eqT t x y) σ 6 (· = update σ t (if σ x = σ y then 1 else 0)) := by
  unfold eqT
  apply WP.le
  · apply WP.ite
    · intro h
      apply WP.zero
      have : σ x < σ y := by simpa [Cond.eval] using h
      simp [this.ne]
    · intro h
      have h1 : ¬ σ x < σ y := by simpa [Cond.eval] using h
      apply WP.ite
      · intro h'
        apply WP.zero
        have : σ y < σ x := by simpa [Cond.eval] using h'
        simp [this.ne']
      · intro h'
        have h2 : ¬ σ y < σ x := by simpa [Cond.eval] using h'
        apply WP.seq (WP.zero' t)
        rintro σ₁ rfl
        apply WP.inc
        have : σ x = σ y := by omega
        simp [this]
  · omega

/- **Specification of `leT`.** -/
theorem leT_spec {R : ℕ} (t x y : Fin R) (σ : Regs R) :
    WP (leT t x y) σ 4 (· = update σ t (if σ x ≤ σ y then 1 else 0)) := by
  unfold leT
  apply WP.le
  · apply WP.ite
    · intro h
      apply WP.zero
      have : σ y < σ x := by simpa [Cond.eval] using h
      simp [not_le.mpr this]
    · intro h
      have h1 : ¬ σ y < σ x := by simpa [Cond.eval] using h
      apply WP.seq (WP.zero' t)
      rintro σ₁ rfl
      apply WP.inc
      simp [not_lt.mp h1]
  · omega

end Cslib.Complexity.BinReg

/- END PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Lib/Test.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Lib/Size.lean SHA256 bf527c6237507573d5d5909ddf09a58bc4ea811908ce31937b82015597317944
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# Bit length

`sizeProg` computes `Nat.size` of register `120` by repeated halving.
-/

section

namespace Cslib.Complexity.BinReg

open Function

/- **Bit length.** Register `121` becomes `Nat.size` of register `120`, by halving register `120`
until it is `0` and counting the halvings; registers `120` to `127` may be clobbered. -/
def sizeProg : Stmt 128 :=
  .seq (.zero 121) (.loop (.lt 0 120) (.seq (.inc 121) (.half 120)))

private theorem size_eq_size_half_succ {x : ℕ} (h : 0 < x) : Nat.size x = Nat.size (x / 2) + 1 := by
  have h1 := size_div_two_lt h
  have h2 : x < 2 ^ (Nat.size (x / 2) + 1) := by
    have := Nat.lt_size_self (x / 2)
    rw [pow_succ]
    omega
  have := Nat.size_le.mpr h2
  omega

/- **Specification of `sizeProg`.** With register `120` below `2 ^ K`, register `121` ends holding
`Nat.size` of register `120` within `4 * K + 8` steps; registers below `120` are unchanged. -/
theorem size_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hx : σ 120 < 2 ^ K) :
    WP sizeProg σ (4 * K + 8) fun σ' => σ' 121 = Nat.size (σ 120) ∧ Frame 120 σ σ' := by
  apply WP.le
  · apply WP.seq (WP.zero' 121)
    rintro σ₁ rfl
    apply WP.loop' (fun τ => Consts τ ∧ Frame 120 σ τ ∧
        τ 121 + Nat.size (τ 120) = Nat.size (σ 120)) (fun τ => Nat.size (τ 120)) K
    · rintro τ ⟨hcτ, hfτ, hinv⟩ hcond
      have hpos : 0 < τ 120 := by simpa [Cond.eval, hcτ.1] using hcond
      apply WP.seq (WP.inc' 121)
      rintro τ₁ rfl
      apply WP.half
      refine ⟨⟨(hcτ.upd 121 _).upd 120 _, (hfτ.upd 121 _).upd 120 _, ?_⟩, ?_⟩
      · simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]
        rw [size_eq_size_half_succ hpos] at hinv
        omega
      · simp only [update_self]
        exact size_div_two_lt hpos
    · exact ⟨hc.upd 121 _, (Frame.refl _ _).upd 121 _, by simp⟩
    · simpa using Nat.size_le.mpr hx
    · rintro σ' ⟨_, hf, hinv⟩ hcond
      refine ⟨?_, hf⟩
      have : σ' 120 = 0 := by simpa [Cond.eval, hf 0 (by simp), hc.1] using hcond
      simpa [this] using hinv
  · omega

end Cslib.Complexity.BinReg

/- END PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Lib/Size.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Lib/Sqrt.lean SHA256 b9edcb120fa42d061e88ea273ece247728c55a7463ccf7b82bd05dc6f153b9ea
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# Integer square roots

`sqrtProg` computes `Nat.sqrt` of register `112` by counting up.
-/

section

namespace Cslib.Complexity.BinReg

open Function

/- **Integer square root.** Register `113` becomes `Nat.sqrt` of register `112`, by counting
register `113` up from `0` while the square of its successor is at most register `112`, for one
more round than register `112`; registers `112` to `127` may be clobbered. -/
def sqrtProg : Stmt 128 :=
  .seq (.zero 113) (.seq (.copy 114 112) (.seq (.inc 114) (forLoop 0 1 114
    (.seq (.copy 120 113) (.seq (.inc 120) (.seq (.copy 121 120)
      (.seq mulProg (.seq (leT 123 122 112) (.add 113 113 123)))))))))

private theorem iterate_sqrt_step (v n : ℕ) :
    (fun s => s + if (s + 1) * (s + 1) ≤ v then 1 else 0)^[n] 0 = min n (Nat.sqrt v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    simp only [← Nat.le_sqrt]
    split_ifs <;> omega

/- **Specification of `sqrtProg`.** With register `112` below `K`, register `113` ends holding
`Nat.sqrt` of register `112` within `(K + 2) * (6 * K + 24)` steps; registers below `112` are
unchanged. -/
theorem sqrt_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hv : σ 112 + 1 ≤ K) :
    WP sqrtProg σ ((K + 2) * (6 * K + 24)) fun σ' =>
      σ' 113 = Nat.sqrt (σ 112) ∧ Frame 112 σ σ' := by
  apply WP.le
  · apply WP.seq (WP.zero' 113)
    rintro σ₁ rfl
    apply WP.seq (WP.copy' 114 112)
    rintro σ₂ rfl
    apply WP.seq (WP.inc' 114)
    rintro σ₃ rfl
    refine (WP.forLoop (k := 114) (by decide) (by decide)
      (fun s τ => Consts τ ∧ Frame 112 σ τ ∧ τ 112 = σ 112 ∧ τ 113 = s ∧ s ≤ Nat.sqrt (σ 112))
      (fun s => s + if (s + 1) * (s + 1) ≤ σ 112 then 1 else 0)
      (1 + (1 + (1 + (6 * K + 7 + (4 + 1))))) (σ 112 + 1) (a := 0) ?_ ?_ ?_ (by simp)
      (by simp [hc.1]) (by simp [hc.2])).post ?_
    · rintro a τ v ⟨hcτ, hfτ, h2, h3, ha⟩
      exact ⟨hcτ.upd 114 _, hfτ.upd 114 _, by simp [h2], by simp [h3], ha⟩
    · rintro s τ ⟨hcτ, hfτ, h2, h3, hs⟩ hz ho hpos
      apply WP.seq (WP.copy' 120 113)
      rintro τ₁ rfl
      apply WP.seq (WP.inc' 120)
      rintro τ₂ rfl
      apply WP.seq (WP.copy' 121 120)
      rintro τ₃ hτ₃
      have hc₃ : Consts τ₃ := hτ₃ ▸ ((hcτ.upd 120 _).upd 120 _).upd 121 _
      have hb : τ₃ 121 < 2 ^ K := by
        have := Nat.sqrt_le_self (σ 112)
        have := Nat.lt_two_pow_self (n := K)
        simp [hτ₃, h3]
        omega
      apply WP.seq (mul_spec hc₃ hb)
      rintro τ₄ ⟨hm, hf₄⟩
      have hf : Frame 112 σ τ₄ :=
        (hτ₃ ▸ ((hfτ.upd 120 _).upd 120 _).upd 121 _).trans (hf₄.mono (by omega))
      have hc₄ : Consts τ₄ := hf₄.consts (by omega) hc₃
      apply WP.seq (leT_spec 123 122 112 τ₄)
      rintro τ₅ rfl
      apply WP.add
      have h112 : τ₄ 112 = σ 112 := by simp [hf₄ 112 (by decide), hτ₃, h2]
      have h113 : τ₄ 113 = s := by simp [hf₄ 113 (by decide), hτ₃, h3]
      have h122 : τ₄ 122 = (s + 1) * (s + 1) := by simp [hm, hτ₃, h3]
      refine ⟨⟨(hc₄.upd 123 _).upd 113 _, (hf.upd 123 _).upd 113 _, by simp [h112], ?_, ?_⟩,
        ?_, ?_, ?_⟩
      · simp [h112, h113, h122]
      · have := (Nat.le_sqrt (m := s + 1) (n := σ 112))
        split_ifs <;> omega
      · simp [hf₄ 114 (by decide), hτ₃]
      · simp [hf₄ 0 (by decide), hτ₃, hz]
      · simp [hf₄ 1 (by decide), hτ₃, ho]
    · exact ⟨((hc.upd 113 _).upd 114 _).upd 114 _,
        (((Frame.refl _ _).upd 113 _).upd 114 _).upd 114 _, by simp, by simp, by simp⟩
    · rintro σ' ⟨⟨_, hf, -, h, -⟩, -⟩
      refine ⟨?_, hf⟩
      rw [h, iterate_sqrt_step]
      have := Nat.sqrt_le_self (σ 112)
      omega
  · nlinarith

end Cslib.Complexity.BinReg

/- END PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Lib/Sqrt.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Lib/Pow.lean SHA256 5c4d384fd78b41cb1b323a4178a806b8db8003c32e1f0b6e061add3bd5951cac
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# Powers

`pow2Prog` computes powers of two by repeated doubling, and `powProg` computes powers by
repeated multiplication.
-/

section

namespace Cslib.Complexity.BinReg

open Function

/- **Powers of two.** Register `121` becomes `2` to the power of register `120`, by doubling
register `121` once per unit of register `120`; registers `120` to `127` may be clobbered. -/
def pow2Prog : Stmt 128 :=
  .seq (.zero 121) (.seq (.inc 121) (forLoop 0 1 120 (.dbl 121)))

private theorem iterate_mul_right (x b n : ℕ) : (fun a => a * x)^[n] b = b * x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', ih, pow_succ, mul_assoc]

/- **Specification of `pow2Prog`.** With register `120` at most `K`, register `121` ends holding
`2` to the power of register `120` within `4 * K + 8` steps; registers below `120` are
unchanged. -/
theorem pow2_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hk : σ 120 ≤ K) :
    WP pow2Prog σ (4 * K + 8) fun σ' => σ' 121 = 2 ^ σ 120 ∧ Frame 120 σ σ' := by
  apply WP.le
  · apply WP.seq (WP.zero' 121)
    rintro σ₁ rfl
    apply WP.seq (WP.inc' 121)
    rintro σ₂ rfl
    refine (WP.forLoop (k := 120) (by decide) (by decide)
      (fun a τ => Consts τ ∧ Frame 120 σ τ ∧ τ 121 = a) (fun a => a * 2) 1 (σ 120) (a := 1)
      ?_ ?_ ?_ (by simp) (by simp [hc.1]) (by simp [hc.2])).post ?_
    · rintro a τ v ⟨hcτ, hfτ, h⟩
      exact ⟨hcτ.upd 120 _, hfτ.upd 120 _, by simp [h]⟩
    · rintro a τ ⟨hcτ, hfτ, h⟩ hz ho hpos
      apply WP.dbl
      refine ⟨⟨hcτ.upd 121 _, hfτ.upd 121 _, by simp [h, mul_comm]⟩, by simp, by simp [hz],
        by simp [ho]⟩
    · exact ⟨(hc.upd 121 _).upd 121 _, ((Frame.refl _ _).upd 121 _).upd 121 _, by simp⟩
    · rintro σ' ⟨⟨_, hf, h⟩, -⟩
      exact ⟨by simpa [iterate_mul_right] using h, hf⟩
  · nlinarith

/- **Powers.** Register `114` becomes register `112` to the power of register `113`, by
multiplying register `114` by register `112` once per unit of register `113`; registers `112` to
`127` may be clobbered. -/
def powProg : Stmt 128 :=
  .seq (.zero 114) (.seq (.inc 114) (forLoop 0 1 113
    (.seq (.copy 120 114) (.seq (.copy 121 112) (.seq mulProg (.copy 114 122))))))

/- **Specification of `powProg`.** With register `112` below `2 ^ K` and register `113` at most
`E`, register `114` ends holding register `112` to the power of register `113` within
`(E + 1) * (6 * K + 16)` steps; registers below `112` are unchanged. -/
theorem pow_spec {K E : ℕ} {σ : Rg} (hc : Consts σ) (hx : σ 112 < 2 ^ K) (he : σ 113 ≤ E) :
    WP powProg σ ((E + 1) * (6 * K + 16)) fun σ' =>
      σ' 114 = σ 112 ^ σ 113 ∧ Frame 112 σ σ' := by
  apply WP.le
  · apply WP.seq (WP.zero' 114)
    rintro σ₁ rfl
    apply WP.seq (WP.inc' 114)
    rintro σ₂ rfl
    refine (WP.forLoop (k := 113) (by decide) (by decide)
      (fun a τ => Consts τ ∧ Frame 112 σ τ ∧ τ 112 = σ 112 ∧ τ 114 = a) (fun a => a * σ 112)
      (1 + (1 + (6 * K + 7 + 1))) (σ 113) (a := 1) ?_ ?_ ?_ (by simp) (by simp [hc.1])
      (by simp [hc.2])).post ?_
    · rintro a τ v ⟨hcτ, hfτ, h2, h4⟩
      exact ⟨hcτ.upd 113 _, hfτ.upd 113 _, by simp [h2], by simp [h4]⟩
    · rintro a τ ⟨hcτ, hfτ, h2, h4⟩ hz ho hpos
      apply WP.seq (WP.copy' 120 114)
      rintro τ₁ rfl
      apply WP.seq (WP.copy' 121 112)
      rintro τ₂ rfl
      apply WP.seq (mul_spec (Bn := K) ((hcτ.upd 120 _).upd 121 _) (by simpa [h2] using hx))
      rintro τ₃ ⟨hm, hf₃⟩
      have hf : Frame 112 σ τ₃ := ((hfτ.upd 120 _).upd 121 _).trans (hf₃.mono (by omega))
      apply WP.copy
      refine ⟨⟨(hf₃.consts (by omega) ((hcτ.upd 120 _).upd 121 _)).upd 114 _, hf.upd 114 _,
        ?_, ?_⟩, ?_, ?_, ?_⟩
      · simp [hf₃ 112 (by decide), h2]
      · simp [hm, h2, h4]
      · simp [hf₃ 113 (by decide)]
      · simp [hf₃ 0 (by decide), hz]
      · simp [hf₃ 1 (by decide), ho]
    · exact ⟨(hc.upd 114 _).upd 114 _, ((Frame.refl _ _).upd 114 _).upd 114 _, by simp, by simp⟩
    · rintro σ' ⟨⟨_, hf, -, h⟩, -⟩
      exact ⟨by simpa [iterate_mul_right] using h, hf⟩
  · nlinarith

end Cslib.Complexity.BinReg

/- END PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Lib/Pow.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/AKSProgram/Model.lean SHA256 db88ff6f527f886412611e49294bc702c9c7d3dbc38d40efecd9b976d1c3a675
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# The recursions of the arithmetic AKS test as iterations

Each bounded recursion in `Cslib.Algorithms.Lean.AKS.Ref` is the iteration of a step function on
a tuple of natural numbers and booleans, for a number of rounds equal to its fuel. A counting
loop of a binary register program runs such a step once per round, so these identities connect
the loops of the AKS program to the reference functions. The file also collects the value bounds
the step counts of those loops depend on.
-/

section

namespace Cslib.Complexity.BinReg.AKSModel

open Cslib.Algorithms.Lean.AKS.Ref Function

/-! ### Searches over a range -/

/- **One round of an `any` loop.** Test the current value and move to the next one. -/
def anyStep (f : ℕ → Bool) (p : ℕ × Bool) : ℕ × Bool := (p.1 + 1, p.2 || f p.1)

/- **`any` over a range as an iteration.** -/
theorem anyStep_iterate (f : ℕ → Bool) (k s : ℕ) (acc : Bool) :
    (anyStep f)^[k] (s, acc) = (s + k, acc || (List.range' s k).any f) := by
  induction k generalizing s acc with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply, anyStep, ih, List.range'_succ]
    simp only [List.any_cons, Bool.or_assoc]
    exact Prod.ext (by simp; omega) rfl

/- **One round of an `all` loop.** Test the current value and move to the next one. -/
def allStep (f : ℕ → Bool) (p : ℕ × Bool) : ℕ × Bool := (p.1 + 1, p.2 && f p.1)

/- **`all` over a range as an iteration.** -/
theorem allStep_iterate (f : ℕ → Bool) (k s : ℕ) (acc : Bool) :
    (allStep f)^[k] (s, acc) = (s + k, acc && (List.range' s k).all f) := by
  induction k generalizing s acc with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply, allStep, ih, List.range'_succ]
    simp only [List.all_cons, Bool.and_assoc]
    exact Prod.ext (by simp; omega) rfl

/-! ### Integer roots -/

/- **One round of the root search.** -/
def rootStep (n b : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 + 1 < p.2 then
    if ((p.1 + p.2) / 2) ^ b ≤ n then ((p.1 + p.2) / 2, p.2) else (p.1, (p.1 + p.2) / 2)
  else p

/- **The root search as an iteration.** -/
theorem rootSearch_eq_iterate (n b fuel lo hi : ℕ) :
    rootSearch n b fuel lo hi = ((rootStep n b)^[fuel] (lo, hi)).1 := by
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply]
    by_cases h : lo + 1 < hi
    · by_cases h2 : ((lo + hi) / 2) ^ b ≤ n
      · simp only [rootSearch, h, h2, ↓reduceIte, rootStep]
        exact ih _ _
      · simp only [rootSearch, h, h2, ↓reduceIte, ↓reduceIte, rootStep]
        exact ih _ _
    · have hfix : rootStep n b (lo, hi) = (lo, hi) := by simp only [rootStep, h, ↓reduceIte]
      simp only [rootSearch, h, ↓reduceIte, hfix, iterate_fixed hfix]

/- **The root search keeps its interval.** -/
theorem rootStep_bounds {n b : ℕ} {p : ℕ × ℕ} (h1 : p.1 < p.2) (h2 : p.2 ≤ n + 1) :
    (rootStep n b p).1 < (rootStep n b p).2 ∧ (rootStep n b p).2 ≤ n + 1 := by
  unfold rootStep
  split_ifs <;> (try simp) <;> omega

/- **Iterated root search keeps its interval.** -/
theorem rootStep_iterate_bounds {n b : ℕ} (k : ℕ) {p : ℕ × ℕ} (h1 : p.1 < p.2)
    (h2 : p.2 ≤ n + 1) :
    ((rootStep n b)^[k] p).1 < ((rootStep n b)^[k] p).2 ∧ ((rootStep n b)^[k] p).2 ≤ n + 1 := by
  induction k with
  | zero => exact ⟨h1, h2⟩
  | succ k ih =>
    rw [iterate_succ_apply']
    exact rootStep_bounds ih.1 ih.2

/- **Integer roots are at most the radicand.** -/
theorem rootFloor_le (n b : ℕ) : rootFloor n b ≤ n := by
  have := (rootStep_iterate_bounds (n := n) (b := b) (Nat.size n + 1)
    (p := (0, n + 1)) (by simp) le_rfl)
  rw [rootFloor, rootSearch_eq_iterate]
  omega

/-! ### The modulus search -/

/- **One round of the order loop.** The flag is still true while no power was `1`. -/
def orderStep (n r : ℕ) (p : Bool × ℕ) : Bool × ℕ :=
  if p.1 then (if p.2 * n % r = 1 then (false, p.2 * n % r) else (true, p.2 * n % r)) else p

/- **The order loop as an iteration.** -/
theorem orderLoop_eq_iterate (n r k x : ℕ) :
    orderLoop n r k x = ((orderStep n r)^[k] (true, x)).1 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply]
    by_cases h : x * n % r = 1
    · have hfix : orderStep n r (false, 1) = (false, 1) := by simp [orderStep]
      simp [orderLoop, orderStep, h, iterate_fixed hfix]
    · simp only [orderLoop, h, ↓reduceIte, orderStep, ↓reduceIte]
      exact ih _

/- **The order loop stays below the modulus.** -/
theorem orderStep_lt {n r : ℕ} (hr : 0 < r) {p : Bool × ℕ} (h : p.2 < r) :
    (orderStep n r p).2 < r := by
  unfold orderStep
  split_ifs <;> simp [Nat.mod_lt _ hr, h]

/- **One round of the modulus search.** The flag becomes true once a good modulus is found. -/
def findStep (n : ℕ) (p : Bool × ℕ) : Bool × ℕ :=
  if p.1 then p else if goodRef n p.2 then (true, p.2) else (false, p.2 + 1)

/- **The modulus search as an iteration.** -/
theorem findR_eq_iterate (n fuel r : ℕ) : findR n fuel r = ((findStep n)^[fuel] (false, r)).2 := by
  induction fuel generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply]
    by_cases h : goodRef n r
    · have hfix : findStep n (true, r) = (true, r) := by simp [findStep]
      simp [findR, findStep, h, iterate_fixed hfix]
    · simp only [findR, h, findStep, Bool.false_eq_true, ↓reduceIte]
      exact ih _

/- **Bounds of the modulus search.** -/
theorem findR_bounds (n fuel r : ℕ) : r ≤ findR n fuel r ∧ findR n fuel r ≤ r + fuel := by
  induction fuel generalizing r with
  | zero => simp [findR]
  | succ k ih =>
    by_cases h : goodRef n r
    · simp [findR, h]
    · simp only [findR, h, Bool.false_eq_true, ↓reduceIte]
      have := ih (r + 1)
      omega

/- **The modulus search keeps its candidate bounded.** -/
theorem findStep_iterate_le (n : ℕ) (k : ℕ) (p : Bool × ℕ) :
    ((findStep n)^[k] p).2 ≤ p.2 + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply']
    have h1 : ∀ q : Bool × ℕ, (findStep n q).2 ≤ q.2 + 1 := fun q => by
      unfold findStep
      split_ifs <;> simp
    have := h1 ((findStep n)^[k] p)
    omega

/- **The AKS modulus is small.** -/
theorem aksRRef_le (n : ℕ) : aksRRef n ≤ Nat.size n ^ 5 + 4 := by
  have := (findR_bounds n (Nat.size n ^ 5 + 2) 2).2
  rw [aksRRef]
  omega

/-! ### Small factors -/

/- **Small factors by divisibility.** The small-factor test asks for a common factor with some
`a ≤ min r (n - 1)`; equivalently some `a ≥ 2` in that range divides `n`. -/
theorem smallFactorRef_eq (n r : ℕ) :
    smallFactorRef n r = (List.range' 2 (min r (n - 1) - 1)).any fun a => n % a == 0 := by
  rw [smallFactorRef, Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_range'_1, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨a, ⟨ha1, ha2⟩, hg⟩
    refine ⟨Nat.gcd a n, ⟨by omega, ?_⟩, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a n)⟩
    have := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left a n)
    omega
  · rintro ⟨a, ⟨ha1, ha2⟩, hd⟩
    refine ⟨a, ⟨ha1, ha2⟩, ?_⟩
    rw [Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero hd)]
    omega

end Cslib.Complexity.BinReg.AKSModel

/- END PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/AKSProgram/Model.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/AKSProgram/Root.lean SHA256 0c3bd46ee2579dd0620059ac3c71b34ae410783fea8f90e041c05eb6f681f61b
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# Integer roots and the perfect-power test

`rootProg` computes integer roots by binary search (`rootSearch`), and `ppProg` runs the
perfect-power test `perfectPowerRef`.
-/

section

namespace Cslib.Complexity.BinReg

open Function Cslib.Algorithms.Lean.AKS.Ref Cslib.Complexity.BinReg.AKSModel

/- **Integer roots by binary search.** Register `107` becomes
`rootSearch n b fuel 0 (n + 1)` for `n, b, fuel` in registers `104, 105, 106`; registers `104` to
`127` may be clobbered. -/
def rootProg : Stmt 128 :=
  .seq (.zero 107) (.seq (.copy 108 104) (.seq (.inc 108) (forLoop 0 1 106
    (.seq (.copy 109 107) (.seq (.inc 109) (.ite (.lt 109 108)
      (.seq (.add 110 107 108) (.seq (.half 110) (.seq (.copy 112 110) (.seq (.copy 113 105)
        (.seq powProg (.ite (.lt 104 114) (.copy 108 110) (.copy 107 110)))))))
      skip))))))

/- **Specification of `rootProg`.** -/
theorem root_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hn : σ 104 < 2 ^ K) (hb : σ 105 ≤ K)
    (hf : σ 106 ≤ K) :
    WP rootProg σ (40 * (K + 1) ^ 3) fun σ' =>
      σ' 107 = rootSearch (σ 104) (σ 105) (σ 106) 0 (σ 104 + 1) ∧ Frame 104 σ σ' := by
  apply WP.le
  · apply WP.seq (WP.zero' 107)
    rintro σ₁ rfl
    apply WP.seq (WP.copy' 108 104)
    rintro σ₂ rfl
    apply WP.seq (WP.inc' 108)
    rintro σ₃ rfl
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
    apply WP.forLoop' (by decide) (by decide)
      (fun (p : ℕ × ℕ) τ => Consts τ ∧ Frame 104 σ τ ∧ τ 104 = σ 104 ∧ τ 105 = σ 105 ∧
        τ 107 = p.1 ∧ τ 108 = p.2 ∧ p.1 < p.2 ∧ p.2 ≤ σ 104 + 1)
      (rootStep (σ 104) (σ 105)) _ K (a := (0, σ 104 + 1))
    · rintro p τ v ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      simp_all
    · intro i _ τ
      generalize (rootStep (σ 104) (σ 105))^[i] (0, σ 104 + 1) = p
      obtain ⟨lo, hi⟩ := p
      rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ hz ho hpos
      dsimp only at h5 h6 h7 h8
      apply WP.seq (WP.copy' 109 107)
      rintro τ₁ rfl
      apply WP.seq (WP.inc' 109)
      rintro τ₂ rfl
      try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
      apply WP.ite
      · intro hlt
        have hlt' : lo + 1 < hi := by simpa [Cond.eval, h5, h6] using hlt
        apply WP.seq (WP.add' 110 107 108)
        rintro τ₃ rfl
        apply WP.seq (WP.half' 110)
        rintro τ₄ rfl
        apply WP.seq (WP.copy' 112 110)
        rintro τ₅ rfl
        apply WP.seq (WP.copy' 113 105)
        rintro τ₆ rfl
        try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
        apply WP.seq (pow_spec (K := K) (E := K) (by simpa using h1) ?_ ?_)
        · rintro τ₇ ⟨hp, hf7⟩
          try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at hp
          have hc7 : Consts τ₇ := hf7.consts (by norm_num) (by simpa using h1)
          have hF7 : Frame 104 σ τ₇ := Frame.trans_mono (by simpa using h2) hf7 (by norm_num)
          unfold Frame at hf7
          apply WP.ite
          · intro hcnd
            apply WP.copy
            have : σ 104 < ((lo + hi) / 2) ^ σ 105 := by
              simpa [Cond.eval, hf7, hp, h3, h4, h5, h6] using hcnd
            have hs : rootStep (σ 104) (σ 105) (lo, hi) = (lo, (lo + hi) / 2) := by
              simp [rootStep, hlt', not_le.mpr this]
            rw [hs]
            refine ⟨⟨by simpa using hc7, by simpa using hF7, ?_⟩, ?_⟩ <;>
              simp [hf7, h3, h4, h5, h6, hz, ho]
            omega
          · intro hcnd
            apply WP.copy
            have : ((lo + hi) / 2) ^ σ 105 ≤ σ 104 := by
              simpa [Cond.eval, hf7, hp, h3, h4, h5, h6] using hcnd
            have hs : rootStep (σ 104) (σ 105) (lo, hi) = ((lo + hi) / 2, hi) := by
              simp [rootStep, hlt', this]
            rw [hs]
            refine ⟨⟨by simpa using hc7, by simpa using hF7, ?_⟩, ?_⟩ <;>
              simp [hf7, h3, h4, h5, h6, hz, ho]
            omega
        · have : (lo + hi) / 2 < 2 ^ K := lt_of_le_of_lt (by omega) hn
          simpa [h5, h6] using this
        · simpa [h4] using hb
      · intro hcnd
        apply WP.skip
        have : ¬ lo + 1 < hi := by simpa [Cond.eval, h5, h6] using hcnd
        have hs : rootStep (σ 104) (σ 105) (lo, hi) = (lo, hi) := by
          simp only [rootStep, this, ↓reduceIte]
        rw [hs]
        refine ⟨⟨by simpa using h1, by simpa using h2, ?_⟩, ?_⟩ <;>
          simp [h3, h4, h5, h6, hz, ho, h7, h8]
    · refine ⟨by simpa using hc, by simp, ?_⟩
      simp
    · simp [hc.1]
    · simp [hc.2]
    · exact hf
    · rintro σ' ⟨_, hF, -, -, h5, -⟩ - -
      refine ⟨?_, hF⟩
      rw [h5, rootSearch_eq_iterate]
      simp
  · ring_nf
    omega

/- **The perfect-power test.** Register `100` becomes nonzero exactly when
`perfectPowerRef n` holds, for `n` in register `96` and `Nat.size n` in register `97`; registers
`96` to `127` may be clobbered. -/
def ppProg : Stmt 128 :=
  .seq (.copy 98 97) (.seq (.sub 98 98 1) (.seq (.zero 99) (.seq (.inc 99) (.seq (.inc 99)
  (.seq (.zero 100) (.seq (.copy 101 97) (.seq (.inc 101) (forLoop 0 1 98
    (.seq (.copy 104 96) (.seq (.copy 105 99) (.seq (.copy 106 101) (.seq rootProg
    (.seq (.copy 112 107) (.seq (.copy 113 99) (.seq powProg (.seq (eqT 102 114 96)
    (.seq (.add 100 100 102) (.inc 99))))))))))))))))))

/- **Specification of `ppProg`.** -/
theorem pp_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hn : σ 96 < 2 ^ K)
    (hS : σ 97 = Nat.size (σ 96)) :
    WP ppProg σ (400 * (K + 1) ^ 4) fun σ' =>
      decide (σ' 100 ≠ 0) = perfectPowerRef (σ 96) ∧ Frame 96 σ σ' := by
  have hSK : σ 97 ≤ K := hS ▸ Nat.size_le.mpr hn
  set f : ℕ → Bool := fun b => rootFloor (σ 96) b ^ b == σ 96 with hfdef
  apply WP.le
  · apply WP.seq (WP.copy' 98 97)
    rintro σ₁ rfl
    apply WP.seq (WP.sub' 98 98 1)
    rintro σ₂ rfl
    apply WP.seq (WP.zero' 99)
    rintro σ₃ rfl
    apply WP.seq (WP.inc' 99)
    rintro σ₄ rfl
    apply WP.seq (WP.inc' 99)
    rintro σ₅ rfl
    apply WP.seq (WP.zero' 100)
    rintro σ₆ rfl
    apply WP.seq (WP.copy' 101 97)
    rintro σ₇ rfl
    apply WP.seq (WP.inc' 101)
    rintro σ₈ rfl
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
    apply WP.forLoop' (by decide) (by decide)
      (fun (p : ℕ × Bool) τ => Consts τ ∧ Frame 96 σ τ ∧ τ 96 = σ 96 ∧ τ 101 = σ 97 + 1 ∧
        τ 99 = p.1 ∧ decide (τ 100 ≠ 0) = p.2)
      (anyStep f) _ K (a := (2, false))
    · rintro p τ v ⟨h1, h2, h3, h4, h5, h6⟩
      simp_all
    · intro i hi τ
      rw [anyStep_iterate]
      rintro ⟨h1, h2, h3, h4, h5, h6⟩ hz ho hpos
      try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at hi
      rw [hc.2] at hi
      dsimp only at h5 h6
      apply WP.seq (WP.copy' 104 96)
      rintro τ₁ rfl
      apply WP.seq (WP.copy' 105 99)
      rintro τ₂ rfl
      apply WP.seq (WP.copy' 106 101)
      rintro τ₃ rfl
      try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
      apply WP.seq (root_spec (K := K + 1) (by simpa using h1) ?_ ?_ ?_)
      · rintro τ₄ ⟨hr4, hf4⟩
        try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at hr4
        have hc4 : Consts τ₄ := hf4.consts (by norm_num) (by simpa using h1)
        have hF4 : Frame 96 σ τ₄ := Frame.trans_mono (by simpa using h2) hf4 (by norm_num)
        unfold Frame at hf4
        apply WP.seq (WP.copy' 112 107)
        rintro τ₅ rfl
        apply WP.seq (WP.copy' 113 99)
        rintro τ₆ rfl
        try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
        apply WP.seq (pow_spec (K := K) (E := K) (by simpa using hc4) ?_ ?_)
        · rintro τ₇ ⟨hp7, hf7⟩
          try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at hp7
          have hc7 : Consts τ₇ := hf7.consts (by norm_num) (by simpa using hc4)
          have hF7 : Frame 96 σ τ₇ := Frame.trans_mono (by simpa using hF4) hf7 (by norm_num)
          unfold Frame at hf7
          apply WP.seq (eqT_spec 102 114 96 _)
          rintro τ₈ rfl
          apply WP.seq (WP.add' 100 100 102)
          rintro τ₉ rfl
          apply WP.inc
          try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
          have e100 : τ₇ 100 = τ 100 := by simp [hf7, hf4]
          have e96 : τ₇ 96 = σ 96 := by simp [hf7, hf4, h3]
          have e114 : τ₇ 114 = rootFloor (σ 96) (2 + i) ^ (2 + i) := by
            rw [hp7]
            simp [hf4, hr4, h3, h4, h5, rootFloor, hS]
          refine ⟨⟨by simpa using hc7, by simpa using hF7, by simpa using e96, ?_, ?_, ?_⟩,
            ?_, ?_, ?_⟩
          · simp [hf7, hf4, h4]
          · simp [hf7, hf4, h5, anyStep]
          · simp only [anyStep, e100, e96, e114]
            rw [← h6, hfdef]
            by_cases h0 : τ 100 = 0 <;>
              by_cases hb : rootFloor (σ 96) (2 + i) ^ (2 + i) = σ 96 <;> simp [h0, hb]
          · simp [hf7, hf4]
          · exact hc7.1
          · exact hc7.2
        · simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne, hr4, h3,
            h4, hS]
          exact lt_of_le_of_lt (rootFloor_le _ _) hn
        · simp [hf4, h5]
          omega
      · simpa [h3] using lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (by omega))
      · simp [h5]
        omega
      · simp [h4]
        omega
    · refine ⟨by simpa using hc, by simp, by simp, by simp, by simp, by simp⟩
    · simp [hc.1]
    · simp [hc.2]
    · simp [hc.2]
      omega
    · rintro σ' ⟨_, hF, -, -, -, h6⟩ - -
      refine ⟨?_, hF⟩
      try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at h6
      rw [h6, anyStep_iterate, perfectPowerRef, hc.2, hS]
      simp [hfdef]
  · ring_nf
    omega
end Cslib.Complexity.BinReg

/- END PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/AKSProgram/Root.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Lib/DivMod.lean SHA256 33bc2d252adf41eb62ce5b099096c32cd5afd98532b743f2b3ce9933340d472d
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# Division with remainder

`divModProg` divides register `120` by register `121` by binary long division, in a number of
steps linear in the bit length of register `120`.
-/

section

namespace Cslib.Complexity.BinReg

open Function

/- **Division with remainder.** Registers `122` and `123` become the quotient and the remainder
of register `120` divided by register `121`, by binary long division: the divisor is doubled in
register `124` until it exceeds the dividend, counting the doublings in register `125`, and then
halved back once per doubling, subtracting it from the remainder whenever it fits; registers
`120` to `127` may be clobbered. -/
def divModProg : Stmt 128 :=
  .seq (.copy 123 120) (.seq (.zero 122) (.seq (.copy 124 121) (.seq (.zero 125)
    (.seq (.copy 126 120) (.seq (.inc 126) (.seq
      (.loop (.lt 124 126) (.seq (.dbl 124) (.inc 125)))
      (.loop (.lt 0 125) (.seq (.half 124) (.seq (.dbl 122)
        (.seq (.ite (.lt 123 124) skip (.seq (.sub 123 123 124) (.inc 122)))
          (.sub 125 125 1)))))))))))

/- **Specification of `divModProg`.** With register `121` positive and register `120` below
`2 ^ K`, registers `122` and `123` end holding the quotient and the remainder of register `120`
divided by register `121` within `20 * K + 20` steps; registers below `120` are unchanged. -/
theorem divMod_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hd : 0 < σ 121) (ha : σ 120 < 2 ^ K) :
    WP divModProg σ (20 * K + 20) fun σ' =>
      σ' 122 = σ 120 / σ 121 ∧ σ' 123 = σ 120 % σ 121 ∧ Frame 120 σ σ' := by
  apply WP.le
  · apply WP.seq (WP.copy' 123 120)
    rintro σ₁ rfl
    apply WP.seq (WP.zero' 122)
    rintro σ₂ rfl
    apply WP.seq (WP.copy' 124 121)
    rintro σ₃ rfl
    apply WP.seq (WP.zero' 125)
    rintro σ₄ rfl
    apply WP.seq (WP.copy' 126 120)
    rintro σ₅ rfl
    apply WP.seq (WP.inc' 126)
    rintro σ₆ rfl
    apply WP.seq (P := fun τ => Consts τ ∧ Frame 120 σ τ ∧ τ 124 = σ 121 * 2 ^ τ 125 ∧
      τ 125 ≤ K ∧ τ 122 = 0 ∧ τ 123 = σ 120 ∧ σ 120 < τ 124)
    · apply WP.loop' (fun τ => Consts τ ∧ Frame 120 σ τ ∧ τ 122 = 0 ∧ τ 123 = σ 120 ∧
          τ 126 = σ 120 + 1 ∧ τ 124 = σ 121 * 2 ^ τ 125 ∧ τ 125 ≤ K) (fun τ => K - τ 125) K
      · rintro τ ⟨hcτ, hfτ, h2, h3, h6, h4, h5⟩ hcond
        have hlt : τ 124 < τ 126 := by simpa [Cond.eval] using hcond
        have hck : τ 125 < K := by
          have h1 : 2 ^ τ 125 ≤ σ 121 * 2 ^ τ 125 := Nat.le_mul_of_pos_left _ hd
          have h2 : 2 ^ τ 125 < 2 ^ K := by omega
          exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2
        apply WP.seq (WP.dbl' 124)
        rintro τ₁ rfl
        apply WP.inc
        refine ⟨⟨(hcτ.upd 124 _).upd 125 _, (hfτ.upd 124 _).upd 125 _, by simp [h2],
          by simp [h3], by simp [h6], ?_, by simp; omega⟩, by simp; omega⟩
        simp [h4, pow_succ]
        ring
      · exact ⟨((((((hc.upd 123 _).upd 122 _).upd 124 _).upd 125 _).upd 126 _).upd 126 _),
          ((((((Frame.refl _ _).upd 123 _).upd 122 _).upd 124 _).upd 125 _).upd 126 _).upd 126 _,
          by simp, by simp, by simp, by simp, by simp⟩
      · omega
      · rintro τ ⟨hcτ, hfτ, h2, h3, h6, h4, h5⟩ hcond
        have : ¬ τ 124 < τ 126 := by simpa [Cond.eval] using hcond
        exact ⟨hcτ, hfτ, h4, h5, h2, h3, by omega⟩
    · rintro τ₀ ⟨hc₀, hf₀, h4₀, h5₀, h2₀, h3₀, hlt₀⟩
      apply WP.loop' (fun τ => Consts τ ∧ Frame 120 σ τ ∧ τ 124 = σ 121 * 2 ^ τ 125 ∧
          τ 122 * τ 124 + τ 123 = σ 120 ∧ τ 123 < τ 124) (fun τ => τ 125) K
      · rintro τ ⟨hcτ, hfτ, h4, hinv, hr⟩ hcond
        have hpos : 0 < τ 125 := by simpa [Cond.eval, hcτ.1] using hcond
        obtain ⟨j, hj⟩ : ∃ j, τ 125 = j + 1 := ⟨τ 125 - 1, by omega⟩
        have hD : τ 124 = 2 * (σ 121 * 2 ^ j) := by rw [h4, hj, pow_succ]; ring
        apply WP.seq (WP.half' 124)
        rintro τ₁ rfl
        apply WP.seq (WP.dbl' 122)
        rintro τ₂ rfl
        apply WP.seq (P := fun τ' => Consts τ' ∧ Frame 120 σ τ' ∧ τ' 125 = j + 1 ∧
          τ' 124 = σ 121 * 2 ^ j ∧ τ' 122 * τ' 124 + τ' 123 = σ 120 ∧ τ' 123 < τ' 124)
        · apply WP.ite
          · intro h
            apply WP.skip
            have h' : τ 123 < σ 121 * 2 ^ j := by simpa [Cond.eval, hD] using h
            refine ⟨(hcτ.upd 124 _).upd 122 _, (hfτ.upd 124 _).upd 122 _, by simp [hj], ?_, ?_,
              ?_⟩
            · simp [hD]
            · simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]
              rw [hD] at hinv
              rw [hD, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
              linarith
            · simpa [hD] using h'
          · intro h
            have h' : σ 121 * 2 ^ j ≤ τ 123 := by simpa [Cond.eval, hD] using h
            apply WP.seq (WP.sub' 123 123 124)
            rintro τ₃ rfl
            apply WP.inc
            refine ⟨((hcτ.upd 124 _).upd 122 _).upd 123 _ |>.upd 122 _,
              ((hfτ.upd 124 _).upd 122 _).upd 123 _ |>.upd 122 _, by simp [hj], ?_, ?_, ?_⟩
            · simp [hD]
            · simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]
              rw [hD] at hinv hr
              rw [hD, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
              have : τ 123 - σ 121 * 2 ^ j + σ 121 * 2 ^ j = τ 123 := by omega
              nlinarith
            · simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]
              rw [hD] at hr
              rw [hD, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
              omega
        · rintro τ₃ ⟨hc₃, hf₃, h5, h4', hinv', hr'⟩
          apply WP.sub
          refine ⟨⟨hc₃.upd 125 _, hf₃.upd 125 _, ?_, by simpa using hinv', by simpa using hr'⟩,
            by simp [hc₃.2, h5, hj]⟩
          simp [h4', h5, hc₃.2]
      · exact ⟨hc₀, hf₀, h4₀, by simp [h2₀, h3₀], by omega⟩
      · exact h5₀
      · rintro σ' ⟨hc', hf, h4, hinv, hr⟩ hcond
        have h0 : σ' 125 = 0 := by simpa [Cond.eval, hc'.1] using hcond
        rw [h0, pow_zero, mul_one] at h4
        rw [h4] at hinv hr
        have := (Nat.div_mod_unique (a := σ 120) (d := σ' 122) (c := σ' 123) hd).mpr
          ⟨by linarith, hr⟩
        exact ⟨this.1.symm, this.2.symm, hf⟩
  · omega

end Cslib.Complexity.BinReg

/- END PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Lib/DivMod.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/AKSProgram/Modulus.lean SHA256 e95a0f61b7360eea59d850d74f2877cbfac00d8c9541b91f6fc714fae63dee2c
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# The search for the AKS modulus

`goodProg` runs the order loop `orderLoop` of the AKS-modulus test `goodRef`, and `findRProg`
runs the modulus search `findR`.
-/

section

namespace Cslib.Complexity.BinReg

open Function Cslib.Algorithms.Lean.AKS.Ref Cslib.Complexity.BinReg.AKSModel

/- **The AKS-modulus test.** Register `108` becomes `1` if `orderLoop n r k 1` holds and `0`
otherwise, for `n, r, k` in registers `104, 105, 106`; registers `104` to `127` may be
clobbered. -/
def goodProg : Stmt 128 :=
  .seq (.zero 107) (.seq (.inc 107) (.seq (.zero 108) (.seq (.inc 108) (forLoop 0 1 106
    (.ite (.lt 0 108)
      (.seq (.copy 120 107) (.seq (.copy 121 104) (.seq mulProg (.seq (.copy 120 122)
        (.seq (.copy 121 105) (.seq divModProg (.seq (.copy 107 123) (.seq (eqT 109 107 1)
          (.ite (.lt 0 109) (.zero 108) skip)))))))))
      skip)))))

/- **Specification of `goodProg`.** -/
theorem good_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hr : 2 ≤ σ 105)
    (hrn : σ 105 * σ 104 < 2 ^ K) (hk : σ 106 ≤ K) :
    WP goodProg σ (100 * (K + 1) ^ 2) fun σ' =>
      σ' 108 = (orderLoop (σ 104) (σ 105) (σ 106) 1).toNat ∧ Frame 104 σ σ' := by
  have hnK : σ 104 < 2 ^ K := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hrn
  apply WP.le
  · apply WP.seq (WP.zero' 107)
    rintro σ₁ rfl
    apply WP.seq (WP.inc' 107)
    rintro σ₂ rfl
    apply WP.seq (WP.zero' 108)
    rintro σ₃ rfl
    apply WP.seq (WP.inc' 108)
    rintro σ₄ rfl
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
    apply WP.forLoop' (by decide) (by decide)
      (fun (p : Bool × ℕ) τ => Consts τ ∧ Frame 104 σ τ ∧ τ 104 = σ 104 ∧ τ 105 = σ 105 ∧
        τ 107 = p.2 ∧ τ 108 = p.1.toNat ∧ p.2 < σ 105)
      (orderStep (σ 104) (σ 105)) _ K (a := (true, 1))
    · rintro p τ v ⟨h1, h2, h3, h4, h5, h6, h7⟩
      simp_all
    · intro i _ τ
      generalize (orderStep (σ 104) (σ 105))^[i] (true, 1) = p
      obtain ⟨fl, x⟩ := p
      rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩ hz ho hpos
      dsimp only at h5 h6 h7
      apply WP.ite
      · intro hfl
        have hfl' : fl = true := by
          cases fl
          · simp [Cond.eval, h6, hz] at hfl
          · rfl
        subst hfl'
        apply WP.seq (WP.copy' 120 107)
        rintro τ₁ rfl
        apply WP.seq (WP.copy' 121 104)
        rintro τ₂ rfl
        try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
        apply WP.seq (mul_spec (Bn := K) (by simpa using h1) (by simpa [h3] using hnK))
        rintro τ₃ ⟨hm3, hf3⟩
        try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at hm3
        have hc3 : Consts τ₃ := hf3.consts (by norm_num) (by simpa using h1)
        have hF3 : Frame 104 σ τ₃ := Frame.trans_mono (by simpa using h2) hf3 (by norm_num)
        unfold Frame at hf3
        apply WP.seq (WP.copy' 120 122)
        rintro τ₄ rfl
        apply WP.seq (WP.copy' 121 105)
        rintro τ₅ rfl
        try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
        apply WP.seq (divMod_spec (K := K) (by simpa using hc3) ?_ ?_)
        · rintro τ₆ ⟨-, hd6, hf6⟩
          try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at hd6
          have hc6 : Consts τ₆ := hf6.consts (by norm_num) (by simpa using hc3)
          have hF6 : Frame 104 σ τ₆ :=
            Frame.trans_mono ((hF3.upd 120 _).upd 121 _) hf6 (by norm_num)
          unfold Frame at hf6
          have e : τ₆ 123 = x * σ 104 % σ 105 := by
            rw [hd6]
            simp [hm3, hf3, h3, h4, h5]
          apply WP.seq (WP.copy' 107 123)
          rintro τ₇ rfl
          apply WP.seq (eqT_spec 109 107 1 _)
          rintro τ₈ rfl
          try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
          have hmod : x * σ 104 % σ 105 < σ 105 := Nat.mod_lt _ (by omega)
          apply WP.ite
          · intro hq
            apply WP.zero
            have hx1 : x * σ 104 % σ 105 = 1 := by
              by_contra hne
              simp [Cond.eval, e, hc6.1, hc6.2, hne] at hq
            simp only [orderStep, ↓reduceIte, hx1]
            refine ⟨⟨by simpa using hc6, by simpa using hF6, ?_⟩, ?_⟩ <;>
              simp [hf6, hf3, h3, h4, e, hx1, hz, ho]
            omega
          · intro hq
            apply WP.skip
            have hx1 : x * σ 104 % σ 105 ≠ 1 := by
              intro hne
              simp [Cond.eval, e, hc6.1, hc6.2, hne] at hq
            simp only [orderStep, ↓reduceIte, hx1]
            refine ⟨⟨by simpa using hc6, by simpa using hF6, ?_⟩, ?_⟩ <;>
              simp [hf6, hf3, h3, h4, h5, h6, e, hz, ho, hmod]
        · simp [hf3, h4]
          omega
        · have : x * σ 104 < 2 ^ K := lt_of_le_of_lt (Nat.mul_le_mul_right _ h7.le) hrn
          simpa [hm3, hf3, h3, h5] using this
      · intro hfl
        apply WP.skip
        have hfl' : fl = false := by
          cases fl
          · rfl
          · simp [Cond.eval, h6, hz] at hfl
        subst hfl'
        simp only [orderStep, Bool.false_eq_true, ↓reduceIte]
        exact ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, trivial, hz, ho⟩
    · refine ⟨by simpa using hc, by simp, by simp, by simp, by simp, by simp, by simp; omega⟩
    · simp [hc.1]
    · simp [hc.2]
    · simpa using hk
    · rintro σ' ⟨_, hF, -, -, -, h6, -⟩ - -
      refine ⟨?_, hF⟩
      rw [h6, orderLoop_eq_iterate]
      simp
  · ring_nf
    omega

/- **The modulus search.** Register `99` becomes `findR n fuel 2` for `n` and `fuel` in
registers `96` and `98`, where register `97` holds `Nat.size n ^ 2`; registers `96` to `127` may
be clobbered. -/
def findRProg : Stmt 128 :=
  .seq (.zero 99) (.seq (.inc 99) (.seq (.inc 99) (.seq (.zero 100) (forLoop 0 1 98
    (.ite (.lt 0 100) skip
      (.seq (.copy 104 96) (.seq (.copy 105 99) (.seq (.copy 106 97) (.seq goodProg
        (.ite (.lt 0 108) (.inc 100) (.inc 99)))))))))))

/- **Specification of `findRProg`.** -/
theorem findR_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hS : σ 97 = Nat.size (σ 96) ^ 2)
    (hSK : σ 97 ≤ K) (hf : σ 98 ≤ K) (hrn : (σ 98 + 2) * σ 96 < 2 ^ K) :
    WP findRProg σ (200 * (K + 1) ^ 3) fun σ' =>
      σ' 99 = findR (σ 96) (σ 98) 2 ∧ Frame 96 σ σ' := by
  apply WP.le
  · apply WP.seq (WP.zero' 99)
    rintro σ₁ rfl
    apply WP.seq (WP.inc' 99)
    rintro σ₂ rfl
    apply WP.seq (WP.inc' 99)
    rintro σ₃ rfl
    apply WP.seq (WP.zero' 100)
    rintro σ₄ rfl
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
    apply WP.forLoop' (by decide) (by decide)
      (fun (p : Bool × ℕ) τ => Consts τ ∧ Frame 96 σ τ ∧ τ 96 = σ 96 ∧ τ 97 = σ 97 ∧
        τ 99 = p.2 ∧ τ 100 = p.1.toNat ∧ 2 ≤ p.2)
      (findStep (σ 96)) _ K (a := (false, 2))
    · rintro p τ v ⟨h1, h2, h3, h4, h5, h6, h7⟩
      simp_all
    · intro i hi τ
      have hle := findStep_iterate_le (σ 96) i (false, 2)
      generalize (findStep (σ 96))^[i] (false, 2) = p at hle
      obtain ⟨dn, r⟩ := p
      rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩ hz ho hpos
      try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at hi
      dsimp only at h5 h6 h7 hle
      apply WP.ite
      · intro hd
        apply WP.skip
        have hd' : dn = true := by
          cases dn
          · simp [Cond.eval, h6, hz] at hd
          · rfl
        subst hd'
        simp only [findStep, ↓reduceIte]
        exact ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, trivial, hz, ho⟩
      · intro hd
        have hd' : dn = false := by
          cases dn
          · rfl
          · simp [Cond.eval, h6, hz] at hd
        subst hd'
        apply WP.seq (WP.copy' 104 96)
        rintro τ₁ rfl
        apply WP.seq (WP.copy' 105 99)
        rintro τ₂ rfl
        apply WP.seq (WP.copy' 106 97)
        rintro τ₃ rfl
        try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
        apply WP.seq (good_spec (K := K) (by simpa using h1) ?_ ?_ ?_)
        · rintro τ₄ ⟨hg4, hf4⟩
          try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at hg4
          have hc4 : Consts τ₄ := hf4.consts (by norm_num) (by simpa using h1)
          have hF4 : Frame 96 σ τ₄ := Frame.trans_mono (by simpa using h2) hf4 (by norm_num)
          unfold Frame at hf4
          have hgood : τ₄ 108 = (goodRef (σ 96) r).toNat := by
            rw [hg4, h3, h4, h5, goodRef, hS]
          apply WP.ite
          · intro hq
            apply WP.inc
            have hg : goodRef (σ 96) r = true := by
              cases hgv : goodRef (σ 96) r
              · simp [Cond.eval, hgood, hc4.1, hgv] at hq
              · rfl
            simp only [findStep, Bool.false_eq_true, ↓reduceIte, hg]
            refine ⟨⟨by simpa using hc4, by simpa using hF4, ?_⟩, ?_⟩ <;>
              simp [hf4, h3, h4, h5, h6, h7, hz, ho]
          · intro hq
            apply WP.inc
            have hg : goodRef (σ 96) r = false := by
              cases hgv : goodRef (σ 96) r
              · rfl
              · simp [Cond.eval, hgood, hc4.1, hgv] at hq
            simp only [findStep, Bool.false_eq_true, ↓reduceIte, hg]
            refine ⟨⟨by simpa using hc4, by simpa using hF4, ?_⟩, ?_⟩ <;>
              simp [hf4, h3, h4, h5, h6, hz, ho]
            omega
        · simpa [h5] using h7
        · simp only [h5, h3]
          calc r * σ 96 ≤ (σ 98 + 2) * σ 96 := Nat.mul_le_mul_right _ (by omega)
            _ < 2 ^ K := hrn
        · simpa [h4] using hSK
    · refine ⟨by simpa using hc, by simp, by simp, by simp, by simp, by simp, by simp⟩
    · simp [hc.1]
    · simp [hc.2]
    · simpa using hf
    · rintro σ' ⟨_, hF, -, -, h5, -⟩ - -
      refine ⟨?_, hF⟩
      rw [h5, findR_eq_iterate]
      simp
  · ring_nf
    omega
end Cslib.Complexity.BinReg

/- END PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/AKSProgram/Modulus.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/AKSProgram/SmallFactor.lean SHA256 1029534992913be40b1be87f2f78593f5f9f6b681537a9bd80c91777a54e1cdd
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# The small-factor test

`sfProg` runs the small-factor test `smallFactorRef`, in its divisibility form
`smallFactorRef_eq`.
-/

section

namespace Cslib.Complexity.BinReg

open Function Cslib.Algorithms.Lean.AKS.Ref Cslib.Complexity.BinReg.AKSModel

/- **The small-factor test.** Register `101` becomes nonzero exactly when
`smallFactorRef n r` holds, for `n` and `r` in registers `96` and `97`; registers `96` to `127`
may be clobbered. -/
def sfProg : Stmt 128 :=
  .seq (.sub 98 96 1) (.seq (.ite (.lt 97 98) (.copy 98 97) skip) (.seq (.sub 99 98 1)
  (.seq (.zero 100) (.seq (.inc 100) (.seq (.inc 100) (.seq (.zero 101) (forLoop 0 1 99
    (.seq (.copy 120 96) (.seq (.copy 121 100) (.seq divModProg (.seq (eqT 102 123 0)
      (.seq (.add 101 101 102) (.inc 100)))))))))))))

/- **Specification of `sfProg`.** -/
theorem sf_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hn : σ 96 < 2 ^ K) (hr : σ 97 ≤ K) :
    WP sfProg σ (60 * (K + 1) ^ 2) fun σ' =>
      decide (σ' 101 ≠ 0) = smallFactorRef (σ 96) (σ 97) ∧ Frame 96 σ σ' := by
  set f : ℕ → Bool := fun a => σ 96 % a == 0 with hfdef
  apply WP.le
  · apply WP.seq (WP.sub' 98 96 1)
    rintro σ₁ rfl
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
    apply WP.seq (P := fun τ => Consts τ ∧ Frame 96 σ τ ∧ τ 96 = σ 96 ∧ τ 97 = σ 97 ∧
      τ 98 = min (σ 97) (σ 96 - 1))
    · apply WP.ite
      · intro h
        apply WP.copy
        have : σ 97 < σ 96 - 1 := by simpa [Cond.eval, hc.2] using h
        refine ⟨by simpa using hc, by simp, by simp, by simp, ?_⟩
        simp
        omega
      · intro h
        apply WP.skip
        have : ¬ σ 97 < σ 96 - 1 := by simpa [Cond.eval, hc.2] using h
        refine ⟨by simpa using hc, by simp, by simp, by simp, ?_⟩
        simp [hc.2]
        omega
    · rintro τ₀ ⟨h1, h2, h3, h4, h5⟩
      apply WP.seq (WP.sub' 99 98 1)
      rintro σ₂ rfl
      apply WP.seq (WP.zero' 100)
      rintro σ₃ rfl
      apply WP.seq (WP.inc' 100)
      rintro σ₄ rfl
      apply WP.seq (WP.inc' 100)
      rintro σ₅ rfl
      apply WP.seq (WP.zero' 101)
      rintro σ₆ rfl
      try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
      apply WP.forLoop' (by decide) (by decide)
        (fun (p : ℕ × Bool) τ => Consts τ ∧ Frame 96 σ τ ∧ τ 96 = σ 96 ∧
          τ 100 = p.1 ∧ decide (τ 101 ≠ 0) = p.2)
        (anyStep f) _ K (a := (2, false))
      · rintro p τ v ⟨g1, g2, g3, g4, g5⟩
        simp_all
      · intro i hi τ
        rw [anyStep_iterate]
        rintro ⟨g1, g2, g3, g4, g5⟩ hz ho hpos
        dsimp only at g4 g5
        apply WP.seq (WP.copy' 120 96)
        rintro τ₁ rfl
        apply WP.seq (WP.copy' 121 100)
        rintro τ₂ rfl
        try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
        apply WP.seq (divMod_spec (K := K) (by simpa using g1) (by simp [g4]) (by simpa [g3]))
        rintro τ₃ ⟨-, hd3, hf3⟩
        try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at hd3
        have hc3 : Consts τ₃ := hf3.consts (by norm_num) (by simpa using g1)
        have hF3 : Frame 96 σ τ₃ := Frame.trans_mono (by simpa using g2) hf3 (by norm_num)
        unfold Frame at hf3
        apply WP.seq (eqT_spec 102 123 0 _)
        rintro τ₄ rfl
        apply WP.seq (WP.add' 101 101 102)
        rintro τ₅ rfl
        apply WP.inc
        try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
        have e101 : τ₃ 101 = τ 101 := by simp [hf3]
        have e123 : τ₃ 123 = σ 96 % (2 + i) := by rw [hd3, g3, g4]
        refine ⟨⟨by simpa using hc3, by simpa using hF3, by simp [hf3, g3], ?_, ?_⟩,
          ?_, ?_, ?_⟩
        · simp [hf3, g4, anyStep]
        · simp only [anyStep, e101, e123, hc3.1]
          rw [← g5, hfdef]
          by_cases h0 : τ 101 = 0 <;> by_cases hb : σ 96 % (2 + i) = 0 <;> simp [h0, hb]
        · simp [hf3]
        · exact hc3.1
        · exact hc3.2
      · refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simp, by simp⟩
      · simp [h1.1]
      · simp [h1.2]
      · simp [h1.2, h5]
        omega
      · rintro σ' ⟨_, hF, -, -, g5⟩ - -
        refine ⟨?_, hF⟩
        try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at g5
        rw [g5, anyStep_iterate, smallFactorRef_eq, h5, h1.2]
        simp [hfdef]
  · ring_nf
    omega
end Cslib.Complexity.BinReg

/- END PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/AKSProgram/SmallFactor.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/AKSProgram/ModelPoly.lean SHA256 2d3590a8b6697291b38b62a6b64c69e567b0c2949154c64c09977226cd444511
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# The packed polynomial arithmetic of the AKS test as iterations

The coefficient reduction `reduceCoeffs` and the repeated squaring `polyPowLoop` of
`Cslib.Algorithms.Lean.AKS.Ref` as iterations of step functions, with the bounds on packed
normal forms that the step counts of the corresponding loops depend on.
-/

section

namespace Cslib.Complexity.BinReg.AKSModel

open Cslib.Algorithms.Lean.AKS.Ref Function

/- **One round of the coefficient reduction.** Split off the lowest coefficient, reduce it and
add it to the accumulator at the current place value. -/
def redStep (n pw : ℕ) (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (p.1 / pw, p.2.1 + p.1 % pw % n * p.2.2, p.2.2 * pw)

/- **The coefficient reduction as an iteration.** -/
theorem reduceCoeffs_eq_iterate (n pw k s acc sh : ℕ) :
    reduceCoeffs n pw k s acc sh = ((redStep n pw)^[k] (s, acc, sh)).2.1 := by
  induction k generalizing s acc sh with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply]
    exact ih _ _ _

/- **The coefficient reduction only shrinks the source.** -/
theorem redStep_iterate_fst_le (n pw k : ℕ) (p : ℕ × ℕ × ℕ) :
    ((redStep n pw)^[k] p).1 ≤ p.1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply']
    exact (Nat.div_le_self _ _).trans ih

/- **Packed coefficients stay below the place value.** -/
theorem reduceCoeffs_lt {n pw : ℕ} (hpw : 0 < pw) (k : ℕ) {s acc sh : ℕ} (h : acc < sh) :
    reduceCoeffs n pw k s acc sh < sh * pw ^ k := by
  induction k generalizing s acc sh with
  | zero => simpa [reduceCoeffs] using h
  | succ k ih =>
    have hc : s % pw % n < pw := lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ hpw)
    have h' : acc + s % pw % n * sh < sh * pw := by
      have : s % pw % n * sh ≤ (pw - 1) * sh := Nat.mul_le_mul_right _ (by omega)
      have : (pw - 1) * sh + sh = sh * pw := by
        rw [mul_comm sh pw]
        have : pw = (pw - 1) + 1 := by omega
        conv_rhs => rw [this]
        ring
      omega
    have := ih (s := s / pw) h'
    rw [reduceCoeffs]
    calc _ < sh * pw * pw ^ k := this
      _ = sh * pw ^ (k + 1) := by ring

/- **Normal forms are below `pw ^ r`.** -/
theorem normalize_lt {n r pw : ℕ} (hpw : 0 < pw) (s : ℕ) : normalize n r pw s < pw ^ r := by
  unfold Cslib.Algorithms.Lean.AKS.Ref.normalize
  simpa using reduceCoeffs_lt (n := n) (s := s) hpw r (acc := 0) (sh := 1) one_pos

/- **Products are below `pw ^ r`.** -/
theorem polyMulMod_lt {n r pw : ℕ} (hpw : 0 < pw) (a b : ℕ) : polyMulMod n r pw a b < pw ^ r :=
  normalize_lt hpw _

/- **One round of repeated squaring.** -/
def powStep (n r pw : ℕ) (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (p.1 / 2, polyMulMod n r pw p.2.1 p.2.1,
    if p.1 % 2 = 1 then polyMulMod n r pw p.2.2 p.2.1 else p.2.2)

/- **Repeated squaring as an iteration.** -/
theorem polyPowLoop_eq_iterate (n r pw fuel e base acc : ℕ) :
    polyPowLoop n r pw fuel e base acc = ((powStep n r pw)^[fuel] (e, base, acc)).2.2 := by
  induction fuel generalizing e base acc with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply]
    exact ih _ _ _

end Cslib.Complexity.BinReg.AKSModel

/- END PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/AKSProgram/ModelPoly.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/AKSProgram/Normalize.lean SHA256 18de59e7b1c0dd47945806ffe361c545f0ef26f21adb45563df06931a7d593b5
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# Packed polynomial normal forms and products

`normProg` computes the normal form `normalize` of a packed polynomial coefficient by
coefficient, and `pmmProg` multiplies two packed polynomials modulo `X ^ r - 1` and `n`
(`polyMulMod`).
-/

section

namespace Cslib.Complexity.BinReg

open Function Cslib.Algorithms.Lean.AKS.Ref Cslib.Complexity.BinReg.AKSModel

/- **Division with remainder on staged arguments.** Copy registers `a` and `b` to registers
`120` and `121` and run `divModProg`. -/
def divModCall (a b : Fin 128) : Stmt 128 := .seq (.copy 120 a) (.seq (.copy 121 b) divModProg)

/- **Specification of `divModCall`.** With register `b` positive and register `a` below
`2 ^ K`, registers `122` and `123` end holding the quotient and the remainder of register `a`
divided by register `b` within `20 * K + 22` steps; registers below `120` are unchanged. -/
theorem divModCall_spec {K : ℕ} {τ : Rg} {a b : Fin 128} (hb : b ≠ 120) (hc : Consts τ)
    (hd : 0 < τ b) (hx : τ a < 2 ^ K) :
    WP (divModCall a b) τ (20 * K + 22) fun τ' =>
      τ' 122 = τ a / τ b ∧ τ' 123 = τ a % τ b ∧ Frame 120 τ τ' := by
  unfold divModCall
  apply WP.le
  · apply WP.seq (WP.copy' 120 a)
    rintro τ₁ rfl
    apply WP.seq (WP.copy' 121 b)
    rintro τ₂ rfl
    have e120 : update (update τ 120 (τ a)) 121 (update τ 120 (τ a) b) 120 = τ a := by simp
    have e121 : update (update τ 120 (τ a)) 121 (update τ 120 (τ a) b) 121 = τ b := by
      simp [hb]
    refine (divMod_spec (K := K) (by simpa using hc) (by rw [e121]; exact hd)
      (by rw [e120]; exact hx)).post ?_
    rintro τ' ⟨h1, h2, hf⟩
    rw [e120, e121] at h1 h2
    exact ⟨h1, h2, Frame.trans_mono (by simp) hf le_rfl⟩
  · omega

/- **Multiplication on staged arguments.** Copy registers `a` and `b` to registers `120` and
`121` and run `mulProg`. -/
def mulCall (a b : Fin 128) : Stmt 128 := .seq (.copy 120 a) (.seq (.copy 121 b) mulProg)

/- **Specification of `mulCall`.** With register `b` below `2 ^ Bn`, register `122` ends
holding the product of registers `a` and `b` within `6 * Bn + 9` steps; registers below `120`
are unchanged. -/
theorem mulCall_spec {Bn : ℕ} {τ : Rg} {a b : Fin 128} (hb : b ≠ 120) (hc : Consts τ)
    (hx : τ b < 2 ^ Bn) :
    WP (mulCall a b) τ (6 * Bn + 9) fun τ' => τ' 122 = τ a * τ b ∧ Frame 120 τ τ' := by
  unfold mulCall
  apply WP.le
  · apply WP.seq (WP.copy' 120 a)
    rintro τ₁ rfl
    apply WP.seq (WP.copy' 121 b)
    rintro τ₂ rfl
    have e120 : update (update τ 120 (τ a)) 121 (update τ 120 (τ a) b) 120 = τ a := by simp
    have e121 : update (update τ 120 (τ a)) 121 (update τ 120 (τ a) b) 121 = τ b := by
      simp [hb]
    refine (mul_spec (Bn := Bn) (by simpa using hc) (by rw [e121]; exact hx)).post ?_
    rintro τ' ⟨h1, hf⟩
    rw [e120, e121] at h1
    exact ⟨h1, Frame.trans_mono (by simp) hf le_rfl⟩
  · omega

/- **Normal forms of packed polynomials.** Register `116` becomes `normalize n r pw s` for
`n, pw, r, s` in registers `112, 113, 114, 115`; registers `112` to `127` may be clobbered. -/
def normProg : Stmt 128 :=
  .seq (.zero 116) (.seq (.zero 117) (.seq (.inc 117) (forLoop 0 1 114
    (.seq (divModCall 115 113) (.seq (.copy 115 122) (.seq (divModCall 123 112)
      (.seq (mulCall 117 123) (.seq (.add 116 116 122) (.seq (mulCall 117 113)
        (.copy 117 122))))))))))

/- **Specification of `normProg`.** -/
theorem norm_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hn : 0 < σ 112) (hn' : σ 112 < 2 ^ K)
    (hpw : 0 < σ 113) (hpw' : σ 113 < 2 ^ K) (hr : σ 114 ≤ K) (hs : σ 115 < 2 ^ K) :
    WP normProg σ (100 * (K + 1) ^ 2) fun σ' =>
      σ' 116 = normalize (σ 112) (σ 114) (σ 113) (σ 115) ∧ Frame 112 σ σ' := by
  apply WP.le
  · apply WP.seq (WP.zero' 116)
    rintro σ₁ rfl
    apply WP.seq (WP.zero' 117)
    rintro σ₂ rfl
    apply WP.seq (WP.inc' 117)
    rintro σ₃ rfl
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
    apply WP.forLoop' (by decide) (by decide)
      (fun (p : ℕ × ℕ × ℕ) τ => Consts τ ∧ Frame 112 σ τ ∧ τ 112 = σ 112 ∧ τ 113 = σ 113 ∧
        τ 115 = p.1 ∧ τ 116 = p.2.1 ∧ τ 117 = p.2.2 ∧ p.1 ≤ σ 115)
      (redStep (σ 112) (σ 113)) _ K (a := (σ 115, 0, 1))
    · rintro p τ v ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      simp_all
    · intro i _ τ
      generalize (redStep (σ 112) (σ 113))^[i] (σ 115, 0, 1) = p
      obtain ⟨s, acc, sh⟩ := p
      rintro ⟨h1, h2, h12, h13, h15, h16, h17, hsle⟩ hz ho hpos
      dsimp only at h15 h16 h17 hsle
      apply WP.seq (divModCall_spec (K := K) (by decide) h1 (by rw [h13]; exact hpw)
        (by rw [h15]; omega))
      rintro τ₁ ⟨hq1, hr1, hf1⟩
      have hc1 := hf1.consts (by norm_num) h1
      have hF1 := Frame.trans_mono h2 hf1 (by norm_num)
      unfold Frame at hf1
      apply WP.seq (WP.copy' 115 122)
      rintro τ₂ rfl
      apply WP.seq (divModCall_spec (K := K) (by decide) (by simpa using hc1)
        (by simpa [hf1, h12] using hn)
        (by simpa [hr1, h13] using lt_of_lt_of_le (Nat.mod_lt _ hpw) hpw'.le))
      rintro τ₃ ⟨hq3, hr3, hf3⟩
      have hc3 := hf3.consts (by norm_num) (by simpa using hc1)
      have hF3 := Frame.trans_mono (hF1.upd 115 _) hf3 (by norm_num)
      unfold Frame at hf3
      try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at hr3
      have hcoef : τ₃ 123 < σ 112 := by
        rw [hr3, hf1 112 (by decide), h12]
        exact Nat.mod_lt _ hn
      apply WP.seq (mulCall_spec (Bn := K) (by decide) hc3 (by omega))
      rintro τ₄ ⟨hm4, hf4⟩
      have hc4 := hf4.consts (by norm_num) hc3
      have hF4 := Frame.trans_mono hF3 hf4 (by norm_num)
      unfold Frame at hf4
      apply WP.seq (WP.add' 116 116 122)
      rintro τ₅ rfl
      apply WP.seq (mulCall_spec (Bn := K) (by decide) (by simpa using hc4)
        (by simpa [hf4, hf3, hf1, h13] using hpw'))
      rintro τ₆ ⟨hm6, hf6⟩
      have hc6 := hf6.consts (by norm_num) (by simpa using hc4)
      have hF6 := Frame.trans_mono (hF4.upd 116 _) hf6 (by norm_num)
      unfold Frame at hf6
      apply WP.copy
      refine ⟨⟨by simpa using hc6, by simpa using hF6, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · simp [hf6, hf4, hf3, hf1, h12]
      · simp [hf6, hf4, hf3, hf1, h13]
      · simp [hf6, hf4, hf3, hq1, h15, h13, redStep]
      · simp [hf6, hf4, hm4, hf3, hr3, hr1, hf1, h16, h15, h17, h13, h12, redStep, mul_comm]
      · simp [hm6, hf4, hf3, hf1, h17, h13, redStep]
      · simp only [redStep]
        exact (Nat.div_le_self _ _).trans hsle
      · simp [hf6, hf4, hf3, hf1]
      · simp [hf6, hf4, hf3, hf1, hz]
      · simp [hf6, hf4, hf3, hf1, ho]
    · simpa using hc
    · simp [hc.1]
    · simp [hc.2]
    · simpa using hr
    · rintro σ' ⟨_, hF, -, -, -, h6, -⟩ - -
      refine ⟨?_, hF⟩
      rw [h6, Cslib.Algorithms.Lean.AKS.Ref.normalize, reduceCoeffs_eq_iterate]
      simp
  · nlinarith

/- **Products of packed polynomials.** Register `110` becomes `polyMulMod n r pw a b` for
`n, r, pw, a, b` in registers `104, 105, 106, 108, 109`, where register `107` holds `pw ^ r`;
registers `104` to `127` may be clobbered. -/
def pmmProg : Stmt 128 :=
  .seq (mulCall 108 109) (.seq (.copy 111 122) (.seq (divModCall 111 107)
    (.seq (.add 111 122 123) (.seq (.copy 112 104) (.seq (.copy 113 106) (.seq (.copy 114 105)
      (.seq (.copy 115 111) (.seq normProg (.copy 110 116)))))))))

/- **Specification of `pmmProg`.** -/
theorem pmm_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hn : 0 < σ 104) (hn' : σ 104 < 2 ^ K)
    (hr : σ 105 ≤ K) (hpw : 0 < σ 106) (hpw' : σ 106 < 2 ^ K) (hPR : σ 107 = σ 106 ^ σ 105)
    (hK : σ 107 * σ 107 < 2 ^ K) (ha : σ 108 < σ 107) (hb : σ 109 < σ 107) :
    WP pmmProg σ (200 * (K + 1) ^ 2) fun σ' =>
      σ' 110 = polyMulMod (σ 104) (σ 105) (σ 106) (σ 108) (σ 109) ∧ Frame 104 σ σ' := by
  have hP : 0 < σ 107 := hPR ▸ pow_pos hpw _
  have hab : σ 108 * σ 109 < σ 107 * σ 107 := Nat.mul_lt_mul'' ha hb
  apply WP.le
  · apply WP.seq (mulCall_spec (Bn := K) (by decide) hc (by nlinarith))
    rintro τ₁ ⟨hm1, hf1⟩
    have hc1 := hf1.consts (by norm_num) hc
    have hF1 : Frame 104 σ τ₁ := hf1.mono (by norm_num)
    unfold Frame at hf1
    apply WP.seq (WP.copy' 111 122)
    rintro τ₂ rfl
    apply WP.seq (divModCall_spec (K := K) (by decide) (by simpa using hc1)
      (by simpa [hf1] using hP) (by simp [hm1]; omega))
    rintro τ₃ ⟨hq3, hr3, hf3⟩
    have hc3 := hf3.consts (by norm_num) (by simpa using hc1)
    have hF3 := Frame.trans_mono (hF1.upd 111 _) hf3 (by norm_num)
    unfold Frame at hf3
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at hq3
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at hr3
    apply WP.seq (WP.add' 111 122 123)
    rintro τ₄ rfl
    apply WP.seq (WP.copy' 112 104)
    rintro τ₅ rfl
    apply WP.seq (WP.copy' 113 106)
    rintro τ₆ rfl
    apply WP.seq (WP.copy' 114 105)
    rintro τ₇ rfl
    apply WP.seq (WP.copy' 115 111)
    rintro τ₈ rfl
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
    have hs : σ 108 * σ 109 % σ 107 + σ 108 * σ 109 / σ 107 ≤ σ 108 * σ 109 := by
      have h1 := Nat.div_add_mod (σ 108 * σ 109) (σ 107)
      have h2 : σ 108 * σ 109 / σ 107 ≤ σ 107 * (σ 108 * σ 109 / σ 107) :=
        Nat.le_mul_of_pos_left _ hP
      omega
    have e104 : τ₃ 104 = σ 104 := by simp [hf3, hf1]
    have e105 : τ₃ 105 = σ 105 := by simp [hf3, hf1]
    have e106 : τ₃ 106 = σ 106 := by simp [hf3, hf1]
    have e107 : τ₃ 107 = σ 107 := by simp [hf3, hf1]
    have es : τ₃ 122 + τ₃ 123 = σ 108 * σ 109 % σ 107 + σ 108 * σ 109 / σ 107 := by
      rw [hq3, hr3, hf1 107 (by decide), hm1]
      omega
    apply WP.seq (norm_spec (K := K) (by simpa using hc3) (by simpa [e104] using hn)
      (by simpa [e104] using hn') (by simpa [e106] using hpw) (by simpa [e106] using hpw')
      (by simpa [e105] using hr) (by simp [es]; omega))
    rintro τ₉ ⟨hn9, hf9⟩
    have hF9 := Frame.trans_mono (L := 104) (by simpa using hF3) hf9 (by norm_num)
    apply WP.copy
    refine ⟨?_, by simpa using hF9⟩
    simp only [update_self]
    rw [hn9]
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
    rw [e104, e105, e106, es, polyMulMod, hPR]
  · nlinarith

end Cslib.Complexity.BinReg

/- END PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/AKSProgram/Normalize.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/AKSProgram/PolyPow.lean SHA256 737ead9420b1ef197dfc4f910910b1435e8fc756f79b4e19fc629aa560c4cf3b
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# The packed AKS congruences

`ppowProg` raises a packed polynomial to a power by repeated squaring (`polyPowLoop`),
`pcProg` runs the packed congruence test `polyCheckRef`, and `congProg` runs it for every `a`
in a range.
-/

section

namespace Cslib.Complexity.BinReg

open Function Cslib.Algorithms.Lean.AKS.Ref Cslib.Complexity.BinReg.AKSModel

/- **Products of packed polynomials on staged arguments.** Copy registers `96` to `99` (`n`,
`r`, `pw` and `pw ^ r`) and registers `a` and `b` to registers `104` to `109` and run
`pmmProg`. -/
def pmmCall (a b : Fin 128) : Stmt 128 :=
  .seq (.copy 104 96) (.seq (.copy 105 97) (.seq (.copy 106 98) (.seq (.copy 107 99)
    (.seq (.copy 108 a) (.seq (.copy 109 b) pmmProg)))))

/- **Specification of `pmmCall`.** Register `110` ends holding
`polyMulMod n r pw x y` for `n, r, pw` in registers `96, 97, 98` and `x, y` in registers `a, b`,
within `200 * (K + 1) ^ 2 + 6` steps; registers below `104` are unchanged. -/
theorem pmmCall_spec {K : ℕ} {τ : Rg} {a b : Fin 128} (ha : a.val < 104) (hb : b.val < 104)
    (hc : Consts τ) (hn : 0 < τ 96) (hn' : τ 96 < 2 ^ K) (hr : τ 97 ≤ K) (hpw : 0 < τ 98)
    (hpw' : τ 98 < 2 ^ K) (hPR : τ 99 = τ 98 ^ τ 97) (hK : τ 99 * τ 99 < 2 ^ K)
    (hx : τ a < τ 99) (hy : τ b < τ 99) :
    WP (pmmCall a b) τ (200 * (K + 1) ^ 2 + 6) fun τ' =>
      τ' 110 = polyMulMod (τ 96) (τ 97) (τ 98) (τ a) (τ b) ∧ Frame 104 τ τ' := by
  have na : ∀ j : Fin 128, 104 ≤ j.val → a ≠ j := fun j hj h => by subst h; omega
  have nb : ∀ j : Fin 128, 104 ≤ j.val → b ≠ j := fun j hj h => by subst h; omega
  have a4 := na 104 (by decide)
  have a5 := na 105 (by decide)
  have a6 := na 106 (by decide)
  have a7 := na 107 (by decide)
  have b4 := nb 104 (by decide)
  have b5 := nb 105 (by decide)
  have b6 := nb 106 (by decide)
  have b7 := nb 107 (by decide)
  have b8 := nb 108 (by decide)
  unfold pmmCall
  apply WP.le
  · apply WP.seq (WP.copy' 104 96)
    rintro τ₁ rfl
    apply WP.seq (WP.copy' 105 97)
    rintro τ₂ rfl
    apply WP.seq (WP.copy' 106 98)
    rintro τ₃ rfl
    apply WP.seq (WP.copy' 107 99)
    rintro τ₄ rfl
    apply WP.seq (WP.copy' 108 a)
    rintro τ₅ rfl
    apply WP.seq (WP.copy' 109 b)
    rintro τ₆ rfl
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
    refine (pmm_spec (K := K) (by simpa using hc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).post ?_ <;>
      simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne, a4, a5, a6,
        a7, b4, b5, b6, b7, b8]
    all_goals try assumption
    · rintro τ' ⟨h, hf⟩
      exact ⟨h, Frame.trans_mono (L := 104) (by simp) hf le_rfl⟩
  · omega

/- **Repeated squaring of packed polynomials.** Register `103` becomes
`polyPowLoop n r pw fuel e base acc` for `n, r, pw, fuel, e, base, acc` in registers
`96, 97, 98, 100, 101, 102, 103`, where register `99` holds `pw ^ r`; registers `96` to `127`
may be clobbered. -/
def ppowProg : Stmt 128 :=
  forLoop 0 1 100 (.seq (.ite (.odd 101) (.seq (pmmCall 103 102) (.copy 103 110)) skip)
    (.seq (pmmCall 102 102) (.seq (.copy 102 110) (.half 101))))

/- **Specification of `ppowProg`.** -/
theorem ppow_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hn : 0 < σ 96) (hn' : σ 96 < 2 ^ K)
    (hr : σ 97 ≤ K) (hpw : 0 < σ 98) (hpw' : σ 98 < 2 ^ K) (hPR : σ 99 = σ 98 ^ σ 97)
    (hK : σ 99 * σ 99 < 2 ^ K) (hf : σ 100 ≤ K) (hb : σ 102 < σ 99) (ha : σ 103 < σ 99) :
    WP ppowProg σ (500 * (K + 1) ^ 3) fun σ' =>
      σ' 103 = polyPowLoop (σ 96) (σ 97) (σ 98) (σ 100) (σ 101) (σ 102) (σ 103) ∧
        Frame 96 σ σ' := by
  have hlt : ∀ x y, polyMulMod (σ 96) (σ 97) (σ 98) x y < σ 99 := fun x y =>
    hPR ▸ polyMulMod_lt hpw x y
  apply WP.le
  · apply WP.forLoop' (by decide) (by decide)
      (fun (p : ℕ × ℕ × ℕ) τ => Consts τ ∧ Frame 96 σ τ ∧ τ 96 = σ 96 ∧ τ 97 = σ 97 ∧
        τ 98 = σ 98 ∧ τ 99 = σ 99 ∧ τ 101 = p.1 ∧ τ 102 = p.2.1 ∧ τ 103 = p.2.2 ∧
        p.2.1 < σ 99 ∧ p.2.2 < σ 99)
      (powStep (σ 96) (σ 97) (σ 98)) _ K (a := (σ 101, σ 102, σ 103))
    · rintro p τ v ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      simp_all
    · intro i _ τ
      generalize (powStep (σ 96) (σ 97) (σ 98))^[i] (σ 101, σ 102, σ 103) = p
      obtain ⟨e, base, acc⟩ := p
      rintro ⟨h1, h2, h96, h97, h98, h99, he, hbs, hac, hbl, hal⟩ hz ho hpos
      dsimp only at he hbs hac hbl hal
      apply WP.seq (P := fun τ' => Consts τ' ∧ Frame 96 σ τ' ∧ τ' 96 = σ 96 ∧ τ' 97 = σ 97 ∧
        τ' 98 = σ 98 ∧ τ' 99 = σ 99 ∧ τ' 100 = τ 100 ∧ τ' 101 = e ∧ τ' 102 = base ∧
        τ' 103 = (if e % 2 = 1 then polyMulMod (σ 96) (σ 97) (σ 98) acc base else acc) ∧
        τ' 0 = 0 ∧ τ' 1 = 1)
      · apply WP.ite
        · intro hodd
          have hodd' : e % 2 = 1 := by simpa [Cond.eval, he] using hodd
          apply WP.seq (pmmCall_spec (K := K) (by decide) (by decide) h1 (by rwa [h96])
            (by rwa [h96]) (by rwa [h97]) (by rwa [h98]) (by rwa [h98]) (by rw [h99, h98, h97, hPR])
            (by rwa [h99]) (by rw [hac, h99]; exact hal) (by rw [hbs, h99]; exact hbl))
          rintro τ₁ ⟨hm, hf1⟩
          have hc1 := hf1.consts (by norm_num) h1
          have hF1 := Frame.trans_mono h2 hf1 (by norm_num)
          unfold Frame at hf1
          apply WP.copy
          refine ⟨by simpa using hc1, by simpa using hF1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_⟩ <;>
            simp [hf1, h96, h97, h98, h99, he, hbs, hac, hm, hodd', hz, ho]
        · intro hev
          have hev' : ¬ e % 2 = 1 := by simpa [Cond.eval, he] using hev
          apply WP.skip
          exact ⟨h1, h2, h96, h97, h98, h99, rfl, he, hbs, by simp [hev', hac], hz, ho⟩
      · rintro τ₁ ⟨h1', h2', h96', h97', h98', h99', h100', he', hbs', hac', hz', ho'⟩
        apply WP.seq (pmmCall_spec (K := K) (by decide) (by decide) h1' (by rwa [h96'])
          (by rwa [h96']) (by rwa [h97']) (by rwa [h98']) (by rwa [h98'])
          (by rw [h99', h98', h97', hPR]) (by rwa [h99']) (by rw [hbs', h99']; exact hbl)
          (by rw [hbs', h99']; exact hbl))
        rintro τ₂ ⟨hm, hf2⟩
        have hc2 := hf2.consts (by norm_num) h1'
        have hF2 := Frame.trans_mono h2' hf2 (by norm_num)
        unfold Frame at hf2
        apply WP.seq (WP.copy' 102 110)
        rintro τ₃ rfl
        apply WP.half
        have hacc : (if e % 2 = 1 then polyMulMod (σ 96) (σ 97) (σ 98) acc base else acc) <
            σ 99 := by
          split_ifs
          · exact hlt _ _
          · exact hal
        refine ⟨⟨by simpa using hc2, by simpa using hF2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          ?_, ?_, ?_⟩ <;>
          simp [hf2, h96', h97', h98', h99', h100', he', hbs', hac', hm, hz', ho', powStep, hlt,
            hacc]
    · simpa using ⟨hc, hb, ha⟩
    · simp [hc.1]
    · simp [hc.2]
    · exact hf
    · rintro σ' ⟨_, hF, -, -, -, -, -, -, h, -⟩ - -
      exact ⟨by rw [h, polyPowLoop_eq_iterate], hF⟩
  · nlinarith

/- **One side of the packed congruence.** Compute `x % r` for `r` in register `89`, raise
`pw` in register `90` to that power, add register `93` and take the normal form for `n, r, pw`
in registers `88, 89, 90`. -/
def pcTerm (x : Fin 128) : Stmt 128 :=
  .seq (divModCall x 89) (.seq (.copy 112 90) (.seq (.copy 113 123) (.seq powProg
    (.seq (.add 115 114 93) (.seq (.copy 112 88) (.seq (.copy 113 90) (.seq (.copy 114 89)
      normProg)))))))

/- **Specification of `pcTerm`.** Register `116` ends holding
`normalize n r pw (pw ^ (y % r) + a)` for `n, r, pw, a` in registers `88, 89, 90, 93` and `y` in
register `x`; registers below `112` are unchanged. -/
theorem pcTerm_spec {K : ℕ} {τ : Rg} {x : Fin 128} (hc : Consts τ)
    (hn : 0 < τ 88) (hn' : τ 88 < 2 ^ K) (hr : 0 < τ 89) (hr' : τ 89 ≤ K) (hpw : 0 < τ 90)
    (hpw' : τ 90 < 2 ^ K) (hy : τ x < 2 ^ K) (hs : τ 90 ^ (τ x % τ 89) + τ 93 < 2 ^ K) :
    WP (pcTerm x) τ (20 * K + 28 + (K + 1) * (6 * K + 16) + 100 * (K + 1) ^ 2) fun τ' =>
      τ' 116 = normalize (τ 88) (τ 89) (τ 90) (τ 90 ^ (τ x % τ 89) + τ 93) ∧
        Frame 112 τ τ' := by
  unfold pcTerm
  apply WP.le
  · apply WP.seq (divModCall_spec (K := K) (by decide) hc hr hy)
    rintro τ₁ ⟨-, hr1, hf1⟩
    have hc1 := hf1.consts (by norm_num) hc
    have hF1 : Frame 112 τ τ₁ := hf1.mono (by norm_num)
    unfold Frame at hf1
    apply WP.seq (WP.copy' 112 90)
    rintro τ₂ rfl
    apply WP.seq (WP.copy' 113 123)
    rintro τ₃ rfl
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
    apply WP.seq (pow_spec (K := K) (E := K) (by simpa using hc1) (by simpa [hf1] using hpw')
      (by simpa [hr1] using (Nat.mod_lt _ hr).le.trans hr'))
    rintro τ₄ ⟨hp4, hf4⟩
    have hc4 := hf4.consts (by norm_num) (by simpa using hc1)
    have hF4 := Frame.trans_mono (L := 112) (by simpa using hF1) hf4 (by norm_num)
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at hp4
    unfold Frame at hf4
    have e88 : τ₄ 88 = τ 88 := by simp [hf4, hf1]
    have e89 : τ₄ 89 = τ 89 := by simp [hf4, hf1]
    have e90 : τ₄ 90 = τ 90 := by simp [hf4, hf1]
    have e93 : τ₄ 93 = τ 93 := by simp [hf4, hf1]
    have e114 : τ₄ 114 = τ 90 ^ (τ x % τ 89) := by rw [hp4, hr1, hf1 90 (by decide)]
    apply WP.seq (WP.add' 115 114 93)
    rintro τ₅ rfl
    apply WP.seq (WP.copy' 112 88)
    rintro τ₆ rfl
    apply WP.seq (WP.copy' 113 90)
    rintro τ₇ rfl
    apply WP.seq (WP.copy' 114 89)
    rintro τ₈ rfl
    refine (norm_spec (K := K) (by simpa using hc4) ?_ ?_ ?_ ?_ ?_ ?_).post ?_ <;> try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
    · rwa [e88]
    · rwa [e88]
    · rwa [e90]
    · rwa [e90]
    · rwa [e89]
    · rwa [e114, e93]
    · rintro τ' ⟨h, hf⟩
      refine ⟨by rw [h, e88, e89, e90, e93, e114], ?_⟩
      exact Frame.trans_mono (L := 112) (by simpa using hF4) hf le_rfl
  · omega

/- **The packed congruence test.** Register `94` becomes `1` if `polyCheckRef n r a` holds and
`0` otherwise, for `n, r, a` in registers `88, 89, 93`, where registers `90, 91, 92` hold
`2 ^ width n r`, its `r`-th power and `Nat.size n`; registers `88` to `127` may be
clobbered. -/
def pcProg : Stmt 128 :=
  .seq (pcTerm 88) (.seq (.copy 95 116) (.seq (pcTerm 1) (.seq (.copy 102 116)
    (.seq (.copy 112 88) (.seq (.copy 113 90) (.seq (.copy 114 89) (.seq (.copy 115 1)
      (.seq normProg (.seq (.copy 103 116) (.seq (.copy 96 88) (.seq (.copy 97 89)
        (.seq (.copy 98 90) (.seq (.copy 99 91) (.seq (.copy 100 92) (.seq (.copy 101 88)
          (.seq ppowProg (eqT 94 103 95)))))))))))))))))

private theorem toNat_beq (x y : ℕ) : (x == y).toNat = if x = y then 1 else 0 := by
  by_cases h : x = y <;> simp [h]

/- **Specification of `pcProg`.** -/
theorem pc_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hn : 0 < σ 88) (hn' : σ 88 < 2 ^ K)
    (hr : 0 < σ 89) (hr' : σ 89 ≤ K) (hpw : σ 90 = 2 ^ width (σ 88) (σ 89))
    (hPR : σ 91 = σ 90 ^ σ 89) (hK : σ 91 * σ 91 + K < 2 ^ K) (hS : σ 92 = Nat.size (σ 88))
    (hSK : σ 92 ≤ K) (ha : σ 93 ≤ K) :
    WP pcProg σ (1000 * (K + 1) ^ 3) fun σ' =>
      σ' 94 = (polyCheckRef (σ 88) (σ 89) (σ 93)).toNat ∧ Frame 88 σ σ' := by
  have hpw0 : 0 < σ 90 := hpw ▸ Nat.two_pow_pos _
  have hP0 : 0 < σ 91 := hPR ▸ pow_pos hpw0 _
  have hPP : σ 91 ≤ σ 91 * σ 91 := Nat.le_mul_of_pos_left _ hP0
  have hpowle : ∀ y, y ≤ σ 89 → σ 90 ^ y ≤ σ 91 := fun y hy =>
    hPR ▸ Nat.pow_le_pow_right hpw0 hy
  have hpwK : σ 90 < 2 ^ K := by
    have := hpowle 1 hr
    rw [pow_one] at this
    omega
  have hK1 : 1 < 2 ^ K := Nat.one_lt_two_pow (by omega)
  apply WP.le
  · apply WP.seq (pcTerm_spec (K := K) hc hn hn' hr hr' hpw0 hpwK hn' (by
      have := hpowle _ (Nat.mod_lt (σ 88) hr).le
      omega))
    rintro τ₁ ⟨h1, hf1⟩
    have hc1 := hf1.consts (by norm_num) hc
    have hF1 : Frame 88 σ τ₁ := hf1.mono (by norm_num)
    unfold Frame at hf1
    apply WP.seq (WP.copy' 95 116)
    rintro τ₂ rfl
    have hc2 : Consts (update τ₁ 95 (τ₁ 116)) := by simpa using hc1
    apply WP.seq (pcTerm_spec (K := K) hc2 (by simpa [hf1] using hn) (by simpa [hf1] using hn')
      (by simpa [hf1] using hr) (by simpa [hf1] using hr') (by simpa [hf1] using hpw0)
      (by simpa [hf1] using hpwK) (by rw [hc2.2]; exact hK1) (by
        have := hpowle _ (Nat.mod_lt 1 hr).le
        simp [hf1, hc.2]
        omega))
    rintro τ₃ ⟨h3, hf3⟩
    have hc3 := hf3.consts (by norm_num) hc2
    have hF3 := Frame.trans_mono (L := 88) (by simpa using hF1) hf3 (by norm_num)
    unfold Frame at hf3
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at h3
    rw [hf1 88 (by decide), hf1 89 (by decide), hf1 90 (by decide), hf1 93 (by decide), hc1.2]
      at h3
    have e : ∀ j : Fin 128, j.val < 112 → j ≠ 95 → τ₃ j = σ j := fun j hj hj' => by
      rw [hf3 j hj, update_of_ne hj']
      exact hf1 j hj
    apply WP.seq (WP.copy' 102 116)
    rintro τ₄ rfl
    apply WP.seq (WP.copy' 112 88)
    rintro τ₅ rfl
    apply WP.seq (WP.copy' 113 90)
    rintro τ₆ rfl
    apply WP.seq (WP.copy' 114 89)
    rintro τ₇ rfl
    apply WP.seq (WP.copy' 115 1)
    rintro τ₈ rfl
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
    have e88 := e 88 (by decide) (by decide)
    have e89 := e 89 (by decide) (by decide)
    have e90 := e 90 (by decide) (by decide)
    have e91 := e 91 (by decide) (by decide)
    have e92 := e 92 (by decide) (by decide)
    have e93 := e 93 (by decide) (by decide)
    have e95 : τ₃ 95 = τ₁ 116 := by simp [hf3]
    apply WP.seq (norm_spec (K := K) (by simpa using hc3) (by rwa [e88]) (by rwa [e88])
      (by rwa [e90]) (by rwa [e90]) (by rwa [e89]) (by rw [hc3.2]; exact hK1))
    rintro τ₉ ⟨h9, hf9⟩
    have hc9 := hf9.consts (by norm_num) (by simpa using hc3)
    have hF9 := Frame.trans_mono (L := 88) (by simpa using hF3) hf9 (by norm_num)
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at h9
    unfold Frame at hf9
    apply WP.seq (WP.copy' 103 116)
    rintro τ₁₀ rfl
    apply WP.seq (WP.copy' 96 88)
    rintro τ₁₁ rfl
    apply WP.seq (WP.copy' 97 89)
    rintro τ₁₂ rfl
    apply WP.seq (WP.copy' 98 90)
    rintro τ₁₃ rfl
    apply WP.seq (WP.copy' 99 91)
    rintro τ₁₄ rfl
    apply WP.seq (WP.copy' 100 92)
    rintro τ₁₅ rfl
    apply WP.seq (WP.copy' 101 88)
    rintro τ₁₆ rfl
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
    have f88 : τ₉ 88 = σ 88 := by simp [hf9, e88]
    have f89 : τ₉ 89 = σ 89 := by simp [hf9, e89]
    have f90 : τ₉ 90 = σ 90 := by simp [hf9, e90]
    have f91 : τ₉ 91 = σ 91 := by simp [hf9, e91]
    have f92 : τ₉ 92 = σ 92 := by simp [hf9, e92]
    have f93 : τ₉ 93 = σ 93 := by simp [hf9, e93]
    have f95 : τ₉ 95 = τ₁ 116 := by simp [hf9, e95]
    have f102 : τ₉ 102 = τ₃ 116 := by simp [hf9]
    apply WP.seq (ppow_spec (K := K) (by simpa using hc9) (by try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]; rwa [f88])
      (by try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]; rwa [f88]) (by try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]; rwa [f89]) (by try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]; rwa [f90])
      (by try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]; rwa [f90]) (by try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]; rw [f91, f90, f89, hPR])
      (by try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]; rw [f91]; omega) (by try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]; rwa [f92])
      (by try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]; rw [f102, f91, h3, hPR]; exact normalize_lt hpw0 _)
      (by try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]; rw [h9, f91, e88, e89, e90, hPR]; exact normalize_lt hpw0 _))
    rintro τ₁₇ ⟨h17, hf17⟩
    have hF17 := Frame.trans_mono (L := 88) (by simpa using hF9) hf17 (by norm_num)
    unfold Frame at hf17
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at h17
    refine (eqT_spec 94 103 95 _).post ?_
    rintro σ' rfl
    refine ⟨?_, by simpa using hF17⟩
    simp only [update_self]
    rw [h17, hf17 95 (by decide)]
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
    rw [f95, f88, f89, f90, f92, f102, h3, h9, e88, e89, e90, hc3.2, h1, polyCheckRef, toNat_beq,
      ← hpw, ← hS]
  · nlinarith

/- **The congruence loop.** Register `87` becomes `0` exactly when `polyCheckRef n r a` holds
for every `a` in `List.range' 1 cb`, for `n, r, cb` in registers `80, 81, 85`, where registers
`82, 83, 84` hold `2 ^ width n r`, its `r`-th power and `Nat.size n`; registers `80` to `127`
may be clobbered. -/
def congProg : Stmt 128 :=
  .seq (.zero 87) (.seq (.zero 86) (.seq (.inc 86) (forLoop 0 1 85
    (.seq (.copy 88 80) (.seq (.copy 89 81) (.seq (.copy 90 82) (.seq (.copy 91 83)
      (.seq (.copy 92 84) (.seq (.copy 93 86) (.seq pcProg (.seq (.sub 94 1 94)
        (.seq (.add 87 87 94) (.inc 86)))))))))))))

/- **Specification of `congProg`.** -/
theorem cong_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hn : 0 < σ 80) (hn' : σ 80 < 2 ^ K)
    (hr : 0 < σ 81) (hr' : σ 81 ≤ K) (hpw : σ 82 = 2 ^ width (σ 80) (σ 81))
    (hPR : σ 83 = σ 82 ^ σ 81) (hK : σ 83 * σ 83 + K < 2 ^ K) (hS : σ 84 = Nat.size (σ 80))
    (hSK : σ 84 ≤ K) (hcb : σ 85 ≤ K) :
    WP congProg σ (2000 * (K + 1) ^ 4) fun σ' =>
      decide (σ' 87 = 0) = (List.range' 1 (σ 85)).all (polyCheckRef (σ 80) (σ 81)) ∧
        Frame 80 σ σ' := by
  apply WP.le
  · apply WP.seq (WP.zero' 87)
    rintro σ₁ rfl
    apply WP.seq (WP.zero' 86)
    rintro σ₂ rfl
    apply WP.seq (WP.inc' 86)
    rintro σ₃ rfl
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
    apply WP.forLoop' (by decide) (by decide)
      (fun (p : ℕ × Bool) τ => Consts τ ∧ Frame 80 σ τ ∧ τ 80 = σ 80 ∧ τ 81 = σ 81 ∧
        τ 82 = σ 82 ∧ τ 83 = σ 83 ∧ τ 84 = σ 84 ∧ τ 86 = p.1 ∧ decide (τ 87 = 0) = p.2)
      (allStep (polyCheckRef (σ 80) (σ 81))) _ K (a := (1, true))
    · rintro p τ v ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      simp_all
    · intro i hi τ
      try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at hi
      rw [allStep_iterate]
      rintro ⟨h1, h2, h80, h81, h82, h83, h84, h86, h87⟩ hz ho hpos
      dsimp only at h86 h87
      apply WP.seq (WP.copy' 88 80)
      rintro τ₁ rfl
      apply WP.seq (WP.copy' 89 81)
      rintro τ₂ rfl
      apply WP.seq (WP.copy' 90 82)
      rintro τ₃ rfl
      apply WP.seq (WP.copy' 91 83)
      rintro τ₄ rfl
      apply WP.seq (WP.copy' 92 84)
      rintro τ₅ rfl
      apply WP.seq (WP.copy' 93 86)
      rintro τ₆ rfl
      try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
      apply WP.seq (pc_spec (K := K) (by simpa using h1) (by try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]; rwa [h80])
        (by try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]; rwa [h80]) (by try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]; rwa [h81]) (by try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]; rwa [h81])
        (by try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]; rw [h82, h80, h81, hpw]) (by try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]; rw [h83, h82, h81, hPR])
        (by try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]; rwa [h83]) (by try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]; rw [h84, h80, hS]) (by try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]; rwa [h84])
        (by try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]; rw [h86]; omega))
      rintro τ₇ ⟨h94, hf7⟩
      have hc7 := hf7.consts (by norm_num) (by simpa using h1)
      have hF7 := Frame.trans_mono (L := 80) (by simpa using h2) hf7 (by norm_num)
      unfold Frame at hf7
      try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at h94
      rw [h80, h81, h86] at h94
      apply WP.seq (WP.sub' 94 1 94)
      rintro τ₈ rfl
      apply WP.seq (WP.add' 87 87 94)
      rintro τ₉ rfl
      apply WP.inc
      have key : (decide (τ 87 = 0) && decide (1 - τ₇ 94 = 0)) =
          ((List.range' 1 i).all (polyCheckRef (σ 80) (σ 81)) &&
            polyCheckRef (σ 80) (σ 81) (1 + i)) := by
        simp only [Bool.true_and] at h87
        rw [h94, h87]
        generalize (List.range' 1 i).all (polyCheckRef (σ 80) (σ 81)) = c
        cases polyCheckRef (σ 80) (σ 81) (1 + i) <;> cases c <;> simp
      refine ⟨⟨by simpa using hc7, by simpa using hF7, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
        simp [hf7, h80, h81, h82, h83, h84, h86, hz, ho, allStep, key]
    · simpa using hc
    · simp [hc.1]
    · simp [hc.2]
    · simpa using hcb
    · rintro σ' ⟨_, hF, -, -, -, -, -, -, h⟩ - -
      refine ⟨?_, hF⟩
      rw [h, allStep_iterate]
      simp
  · have h1 : 1 ≤ (K + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have h2 : (K + 1) ^ 4 = (K + 1) * (K + 1) ^ 3 := by ring
    nlinarith

end Cslib.Complexity.BinReg

/- END PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/AKSProgram/PolyPow.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/AKSProgram/Bounds.lean SHA256 b0520d581eef2ed896ffbd0b156b4bea73cd9270e8bb020947ebced2bcaac8e4
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# Size bounds for the AKS program

The AKS program runs every macro with one bit-length budget `bitBudget n`, polynomial in
`Nat.size n`. This file proves that every operand and loop count of the program fits that
budget.
-/

section

namespace Cslib.Complexity.BinReg.AKSModel

open Cslib.Algorithms.Lean.AKS.Ref

/- **The bit-length budget of the AKS program.** -/
def bitBudget (n : ℕ) : ℕ := 64 * (Nat.size n + 1) ^ 10

section

variable {n r : ℕ}

theorem size_le_bitBudget (n : ℕ) : Nat.size n ^ 5 + 4 ≤ bitBudget n := by
  unfold bitBudget
  have h1 : Nat.size n ^ 5 ≤ (Nat.size n + 1) ^ 10 :=
    (Nat.pow_le_pow_left (by omega) 5).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : 1 ≤ (Nat.size n + 1) ^ 10 := Nat.one_le_pow _ _ (by omega)
  omega

theorem size_le_bitBudget' (n : ℕ) : Nat.size n ≤ bitBudget n := by
  have := size_le_bitBudget n
  have : Nat.size n ≤ Nat.size n ^ 5 := by
    rcases Nat.eq_zero_or_pos (Nat.size n) with h | h
    · simp [h]
    · exact Nat.le_self_pow (by omega) _
  omega

theorem sq_size_le_bitBudget (n : ℕ) : Nat.size n ^ 2 ≤ bitBudget n := by
  have := size_le_bitBudget n
  have : Nat.size n ^ 2 ≤ Nat.size n ^ 5 := by
    rcases Nat.eq_zero_or_pos (Nat.size n) with h | h
    · simp [h]
    · exact Nat.pow_le_pow_right h (by omega)
  omega

theorem lt_two_pow_bitBudget (n : ℕ) : n < 2 ^ bitBudget n :=
  lt_of_lt_of_le (Nat.lt_size_self n) (Nat.pow_le_pow_right (by omega) (size_le_bitBudget' n))

theorem lt_two_pow_of_le_bitBudget {x : ℕ} (h : x ≤ bitBudget n) : x < 2 ^ bitBudget n :=
  lt_of_le_of_lt h Nat.lt_two_pow_self

theorem fuel_mul_lt (n : ℕ) : (Nat.size n ^ 5 + 2 + 2) * n < 2 ^ bitBudget n := by
  have h1 : Nat.size n ^ 5 + 2 + 2 < 2 ^ (Nat.size n ^ 5 + 4) := Nat.lt_two_pow_self
  have h2 : n < 2 ^ Nat.size n := Nat.lt_size_self n
  calc (Nat.size n ^ 5 + 2 + 2) * n < 2 ^ (Nat.size n ^ 5 + 4) * 2 ^ Nat.size n :=
        Nat.mul_lt_mul'' h1 h2
    _ = 2 ^ (Nat.size n ^ 5 + 4 + Nat.size n) := (pow_add _ _ _).symm
    _ ≤ 2 ^ bitBudget n := Nat.pow_le_pow_right (by omega) (by
        unfold bitBudget
        have h1 : Nat.size n ^ 5 ≤ (Nat.size n + 1) ^ 10 :=
          (Nat.pow_le_pow_left (by omega) 5).trans (Nat.pow_le_pow_right (by omega) (by omega))
        have h3 : Nat.size n + 1 ≤ (Nat.size n + 1) ^ 10 := Nat.le_self_pow (by omega) _
        omega)

/- **The packed width times the modulus fits the budget.** -/
theorem width_mul_le (hr : r ≤ Nat.size n ^ 5 + 4) :
    2 * (width n r * r) + 2 ≤ bitBudget n := by
  unfold bitBudget width
  set N := Nat.size n
  have hsr : Nat.size r ≤ r := Nat.size_le.mpr Nat.lt_two_pow_self
  have hX : N ^ 5 ≤ (N + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have hX1 : N + 1 ≤ (N + 1) ^ 5 := Nat.le_self_pow (by omega) _
  have h10 : (N + 1) ^ 10 = (N + 1) ^ 5 * (N + 1) ^ 5 := by ring
  have hw : 2 * N + Nat.size r + 1 ≤ 6 * (N + 1) ^ 5 := by omega
  have hr' : r ≤ 5 * (N + 1) ^ 5 := by omega
  have := Nat.mul_le_mul hw hr'
  rw [h10]
  nlinarith

/- **The packed square fits the budget.** With `pw = 2 ^ width n r`, `pw ^ r * pw ^ r` plus the
budget is below `2 ^ bitBudget n`. -/
theorem pr_sq_add_lt (hr : r ≤ Nat.size n ^ 5 + 4) :
    (2 ^ width n r) ^ r * (2 ^ width n r) ^ r + bitBudget n < 2 ^ bitBudget n := by
  have h := width_mul_le hr
  set M := bitBudget n
  have hM : 3 ≤ M := by
    unfold M bitBudget
    have := Nat.one_le_pow 10 (Nat.size n + 1) (by omega)
    omega
  have e : (2 ^ width n r) ^ r * (2 ^ width n r) ^ r = 2 ^ (2 * (width n r * r)) := by
    rw [← pow_mul, ← pow_add]
    ring_nf
  rw [e]
  have h1 : 2 ^ (2 * (width n r * r)) < 2 ^ (M - 1) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  have h2 : M ≤ 2 ^ (M - 1) := by
    have h3 : M - 1 < 2 ^ (M - 1) := Nat.lt_two_pow_self
    omega
  have h3 : 2 ^ M = 2 ^ (M - 1) + 2 ^ (M - 1) := by
    conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ]
    ring
  calc 2 ^ (2 * (width n r * r)) + M < 2 ^ (M - 1) + 2 ^ (M - 1) := by
        exact Nat.add_lt_add_of_lt_of_le h1 h2
    _ = 2 ^ M := h3.symm

/- **The width fits the budget.** -/
theorem width_le (hr2 : 1 ≤ r) (hr : r ≤ Nat.size n ^ 5 + 4) : width n r ≤ bitBudget n := by
  have := width_mul_le hr
  have : width n r ≤ width n r * r := Nat.le_mul_of_pos_right _ hr2
  omega

/- **The congruence bound fits the budget.** -/
theorem sq_bound_le (hr : r ≤ Nat.size n ^ 5 + 4) : r * Nat.size n ^ 2 + 1 ≤ bitBudget n := by
  unfold bitBudget
  set N := Nat.size n
  have hX : N ^ 5 ≤ (N + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have hX1 : 1 ≤ (N + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  have h2 : N ^ 2 ≤ (N + 1) ^ 5 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h10 : (N + 1) ^ 10 = (N + 1) ^ 5 * (N + 1) ^ 5 := by ring
  have hr' : r ≤ 5 * (N + 1) ^ 5 := by omega
  have := Nat.mul_le_mul hr' h2
  rw [h10]
  nlinarith

end

end Cslib.Complexity.BinReg.AKSModel

/- END PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/AKSProgram/Bounds.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/AKSProgram/Main.lean SHA256 81170f797d4298815b31a53dbfeed5a8a4a05b0ae8021cdfc5dee8f2c80075fa
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# The AKS program

`aksProg` runs the arithmetic AKS test `aksRef` phase by phase: the bound `n < 2`, the
perfect-power test, the modulus search, the small-factor test, the comparison `n ≤ r` and the
packed congruences. Its specification `aksProg_spec` bounds its number of steps by a polynomial
in `Nat.size n`.
-/

section

namespace Cslib.Complexity.BinReg

open Function Cslib.Algorithms.Lean.AKS Cslib.Algorithms.Lean.AKS.Ref
  Cslib.Complexity.BinReg.AKSModel

/- **The congruence phase.** With `n`, `Nat.size n`, `Nat.size n ^ 2` and `r` in registers
`64, 67, 68, 70`, compute the packed width, `2 ^ width n r`, its `r`-th power and
`congBound n r`, run the congruence loop, and set register `65` to `1` if every congruence
holds and to `0` otherwise. -/
def congPart : Stmt 128 :=
  .seq (.copy 120 70) (.seq sizeProg (.seq (.copy 71 121) (.seq (.add 71 71 67)
  (.seq (.add 71 71 67) (.seq (.inc 71)
  (.seq (.copy 120 71) (.seq pow2Prog (.seq (.copy 72 121)
  (.seq (.copy 112 72) (.seq (.copy 113 70) (.seq powProg (.seq (.copy 73 114)
  (.seq (.copy 120 70) (.seq (.copy 121 68) (.seq mulProg (.seq (.copy 112 122)
  (.seq sqrtProg (.seq (.copy 74 113) (.seq (.inc 74)
  (.seq (.copy 80 64) (.seq (.copy 81 70) (.seq (.copy 82 72) (.seq (.copy 83 73)
  (.seq (.copy 84 67) (.seq (.copy 85 74) (.seq congProg (eqT 65 87 0)))))))))))))))))))))))))))

/- **Specification of `congPart`.** -/
theorem congPart_spec {n r : ℕ} {σ : Rg} (hc : Consts σ) (h64 : σ 64 = n)
    (h67 : σ 67 = Nat.size n) (h68 : σ 68 = Nat.size n ^ 2) (h70 : σ 70 = r) (hn : 2 ≤ n)
    (hr : 2 ≤ r) (hr' : r ≤ Nat.size n ^ 5 + 4) :
    WP congPart σ (2100 * (bitBudget n + 1) ^ 4) fun σ' =>
      decide (σ' 65 ≠ 0) = (List.range' 1 (congBound n r)).all (polyCheckRef n r) := by
  set M := bitBudget n with hM
  have hwr := width_mul_le hr'
  have hw : width n r < M := by
    have : width n r ≤ width n r * r := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hrM : r ≤ M := by have := size_le_bitBudget n; omega
  have hSM : Nat.size n ≤ M := size_le_bitBudget' n
  have hvM := sq_bound_le hr'
  apply WP.le
  · apply WP.seq (WP.copy' 120 70)
    rintro σ₁ rfl
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
    have hr2 : r < 2 ^ M := lt_two_pow_of_le_bitBudget hrM
    apply WP.seq (size_spec (K := M) (by simpa using hc) (by simpa [h70] using hr2))
    rintro σ₂ ⟨hs2, hf2⟩
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at hs2
    have hc2 : Consts σ₂ := hf2.consts (by norm_num) (by simpa using hc)
    unfold Frame at hf2
    apply WP.seq (WP.copy' 71 121)
    rintro σ₃ rfl
    apply WP.seq (WP.add' 71 71 67)
    rintro σ₄ rfl
    apply WP.seq (WP.add' 71 71 67)
    rintro σ₅ rfl
    apply WP.seq (WP.inc' 71)
    rintro σ₆ rfl
    apply WP.seq (WP.copy' 120 71)
    rintro σ₇ rfl
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
    have ew : σ₂ 121 + σ₂ 67 + σ₂ 67 + 1 = width n r := by
      rw [hs2, hf2 67 (by simp)]
      simp [h70, h67, width]
      ring
    rw [ew]
    apply WP.seq (pow2_spec (K := M) (by simpa using hc2) (by simpa using hw.le))
    rintro σ₈ ⟨hp8, hf8⟩
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at hp8
    have hc8 : Consts σ₈ := hf8.consts (by norm_num) (by simpa using hc2)
    unfold Frame at hf8
    apply WP.seq (WP.copy' 72 121)
    rintro σ₉ rfl
    apply WP.seq (WP.copy' 112 72)
    rintro σ₁₀ rfl
    apply WP.seq (WP.copy' 113 70)
    rintro σ₁₁ rfl
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
    have e70 : σ₈ 70 = r := by simp [hf8, hf2, h70]
    have hpwM : 2 ^ width n r < 2 ^ M := Nat.pow_lt_pow_right (by norm_num) hw
    apply WP.seq (pow_spec (K := M) (E := M) (by simpa using hc8) (by simpa [hp8] using hpwM)
      (by simpa [e70] using hrM))
    rintro σ₁₂ ⟨hp12, hf12⟩
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at hp12
    have hc12 : Consts σ₁₂ := hf12.consts (by norm_num) (by simpa using hc8)
    unfold Frame at hf12
    apply WP.seq (WP.copy' 73 114)
    rintro σ₁₃ rfl
    apply WP.seq (WP.copy' 120 70)
    rintro σ₁₄ rfl
    apply WP.seq (WP.copy' 121 68)
    rintro σ₁₅ rfl
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
    have e68 : σ₁₂ 68 = Nat.size n ^ 2 := by simp [hf12, hf8, hf2, h68]
    have hS2 : Nat.size n ^ 2 < 2 ^ M := lt_two_pow_of_le_bitBudget (sq_size_le_bitBudget n)
    apply WP.seq (mul_spec (Bn := M) (by simpa using hc12) (by simpa [e68] using hS2))
    rintro σ₁₆ ⟨hm16, hf16⟩
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at hm16
    have hc16 : Consts σ₁₆ := hf16.consts (by norm_num) (by simpa using hc12)
    unfold Frame at hf16
    apply WP.seq (WP.copy' 112 122)
    rintro σ₁₇ rfl
    have e122 : σ₁₆ 122 = r * Nat.size n ^ 2 := by
      rw [hm16]
      simp [hf12, hf8, hf2, h70, h68]
    apply WP.seq (sqrt_spec (K := M) (by simpa using hc16) (by simpa [e122] using hvM))
    rintro σ₁₈ ⟨hq18, hf18⟩
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at hq18
    have hc18 : Consts σ₁₈ := hf18.consts (by norm_num) (by simpa using hc16)
    unfold Frame at hf18
    apply WP.seq (WP.copy' 74 113)
    rintro σ₁₉ rfl
    apply WP.seq (WP.inc' 74)
    rintro σ₂₀ rfl
    apply WP.seq (WP.copy' 80 64)
    rintro σ₂₁ rfl
    apply WP.seq (WP.copy' 81 70)
    rintro σ₂₂ rfl
    apply WP.seq (WP.copy' 82 72)
    rintro σ₂₃ rfl
    apply WP.seq (WP.copy' 83 73)
    rintro σ₂₄ rfl
    apply WP.seq (WP.copy' 84 67)
    rintro σ₂₅ rfl
    apply WP.seq (WP.copy' 85 74)
    rintro σ₂₆ rfl
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
    have r64 : σ₁₈ 64 = n := by simp [hf18, hf16, hf12, hf8, hf2, h64]
    have r70 : σ₁₈ 70 = r := by simp [hf18, hf16, hf12, hf8, hf2, h70]
    have r72 : σ₁₈ 72 = 2 ^ width n r := by simp [hf18, hf16, hf12, hp8]
    have r73 : σ₁₈ 73 = (2 ^ width n r) ^ r := by
      simp [hf18, hf16, hp12, hp8, e70]
    have r67 : σ₁₈ 67 = Nat.size n := by simp [hf18, hf16, hf12, hf8, hf2, h67]
    have hcb : σ₁₈ 113 = Nat.sqrt (r * Nat.size n ^ 2) := by rw [hq18, e122]
    rw [r64, r70, r72, r73, r67, hcb]
    apply WP.seq (cong_spec (K := M) (by simpa using hc18) (by simp; omega)
      (by simpa using lt_two_pow_bitBudget n) (by simp; omega) (by simpa using hrM) (by simp)
      (by simp) (by simpa using pr_sq_add_lt hr') (by simp) (by simpa using hSM) ?_)
    · rintro σ₂₇ ⟨hcg, hf27⟩
      apply WP.le (eqT_spec 65 87 0 _) le_rfl |>.post
      rintro σ' rfl
      have hc27 : Consts σ₂₇ := hf27.consts (by norm_num) (by simpa using hc18)
      try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
      try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at hcg
      rw [hc27.1, congBound, ← hcg]
      by_cases h : σ₂₇ 87 = 0 <;> simp [h]
    · have : Nat.sqrt (r * Nat.size n ^ 2) ≤ r * Nat.size n ^ 2 := Nat.sqrt_le_self _
      simp only [update_self]
      omega
  · ring_nf
    omega

/- **The modulus phase.** With `n` and `Nat.size n` in registers `64` and `67`, compute the AKS
modulus `r = aksRRef n`, run the small-factor test, and set register `65` as `aksRef` decides
from there on. -/
def modulusPart : Stmt 128 :=
  .seq (.copy 120 67) (.seq (.copy 121 67) (.seq mulProg (.seq (.copy 68 122)
  (.seq (.copy 112 67) (.seq (.zero 113) (.seq (.inc 113) (.seq (.inc 113) (.seq (.inc 113)
  (.seq (.inc 113) (.seq (.inc 113) (.seq powProg (.seq (.copy 69 114) (.seq (.inc 69)
  (.seq (.inc 69)
  (.seq (.copy 96 64) (.seq (.copy 97 68) (.seq (.copy 98 69) (.seq findRProg
  (.seq (.copy 70 99)
  (.seq (.copy 96 64) (.seq (.copy 97 70) (.seq sfProg
  (.ite (.lt 0 101) (.zero 65)
    (.ite (.lt 70 64) congPart (.seq (.zero 65) (.inc 65))))))))))))))))))))))))))

/- **Specification of `modulusPart`.** -/
theorem modulusPart_spec {n : ℕ} {σ : Rg} (hc : Consts σ) (h64 : σ 64 = n)
    (h67 : σ 67 = Nat.size n) (hn : 2 ≤ n) :
    WP modulusPart σ (2500 * (bitBudget n + 1) ^ 4) fun σ' =>
      decide (σ' 65 ≠ 0) = (if smallFactorRef n (aksRRef n) then false
        else if n ≤ aksRRef n then true
        else (List.range' 1 (congBound n (aksRRef n))).all fun a =>
          polyCheckRef n (aksRRef n) a) := by
  set M := bitBudget n with hM
  have hSM : Nat.size n ≤ M := size_le_bitBudget' n
  have hS5 := size_le_bitBudget n
  have hS2 := sq_size_le_bitBudget n
  have hr2 : 2 ≤ aksRRef n := (findR_bounds n _ 2).1
  have hr5 := aksRRef_le n
  have hM64 : 64 ≤ M := by
    have := Nat.one_le_pow 10 (Nat.size n + 1) (by omega)
    simp only [hM, bitBudget]
    omega
  apply WP.le
  · apply WP.seq (WP.copy' 120 67)
    rintro σ₁ rfl
    apply WP.seq (WP.copy' 121 67)
    rintro σ₂ rfl
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
    apply WP.seq (mul_spec (Bn := M) (by simpa using hc)
      (by simpa [h67] using lt_two_pow_of_le_bitBudget hSM))
    rintro σ₃ ⟨hm3, hf3⟩
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at hm3
    have hc3 : Consts σ₃ := hf3.consts (by norm_num) (by simpa using hc)
    unfold Frame at hf3
    apply WP.seq (WP.copy' 68 122)
    rintro σ₄ rfl
    apply WP.seq (WP.copy' 112 67)
    rintro σ₅ rfl
    apply WP.seq (WP.zero' 113)
    rintro σ₆ rfl
    apply WP.seq (WP.inc' 113)
    rintro σ₇ rfl
    apply WP.seq (WP.inc' 113)
    rintro σ₈ rfl
    apply WP.seq (WP.inc' 113)
    rintro σ₉ rfl
    apply WP.seq (WP.inc' 113)
    rintro σ₁₀ rfl
    apply WP.seq (WP.inc' 113)
    rintro σ₁₁ rfl
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
    have e67 : σ₃ 67 = Nat.size n := by simp [hf3, h67]
    apply WP.seq (pow_spec (K := M) (E := M) (by simpa using hc3)
      (by simpa [e67] using lt_two_pow_of_le_bitBudget hSM) (by simp; omega))
    rintro σ₁₂ ⟨hp12, hf12⟩
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at hp12
    have hc12 : Consts σ₁₂ := hf12.consts (by norm_num) (by simpa using hc3)
    unfold Frame at hf12
    apply WP.seq (WP.copy' 69 114)
    rintro σ₁₃ rfl
    apply WP.seq (WP.inc' 69)
    rintro σ₁₄ rfl
    apply WP.seq (WP.inc' 69)
    rintro σ₁₅ rfl
    apply WP.seq (WP.copy' 96 64)
    rintro σ₁₆ rfl
    apply WP.seq (WP.copy' 97 68)
    rintro σ₁₇ rfl
    apply WP.seq (WP.copy' 98 69)
    rintro σ₁₈ rfl
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
    have e68 : σ₁₂ 68 = Nat.size n ^ 2 := by
      simp [hf12, hm3, hf3, h67]
      ring
    have e64 : σ₁₂ 64 = n := by simp [hf12, hf3, h64]
    have e114 : σ₁₂ 114 = Nat.size n ^ 5 := by rw [hp12, e67]
    rw [e68, e64, e114]
    apply WP.seq (findR_spec (K := M) (by simpa using hc12) (by simp) (by simpa using hS2)
      (by simp; omega) (by simpa using fuel_mul_lt n))
    rintro σ₁₉ ⟨hr19, hf19⟩
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at hr19
    have hc19 : Consts σ₁₉ := hf19.consts (by norm_num) (by simpa using hc12)
    unfold Frame at hf19
    have hr : σ₁₉ 99 = aksRRef n := hr19
    apply WP.seq (WP.copy' 70 99)
    rintro σ₂₀ rfl
    apply WP.seq (WP.copy' 96 64)
    rintro σ₂₁ rfl
    apply WP.seq (WP.copy' 97 70)
    rintro σ₂₂ rfl
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
    have f64 : σ₁₉ 64 = n := by simp [hf19, e64]
    rw [f64, hr]
    apply WP.seq (sf_spec (K := M) (by simpa using hc19)
      (by simpa using lt_two_pow_bitBudget n) (by simp; omega))
    rintro σ₂₃ ⟨hs23, hf23⟩
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at hs23
    have hc23 : Consts σ₂₃ := hf23.consts (by norm_num) (by simpa using hc19)
    unfold Frame at hf23
    apply WP.ite
    · intro hq
      apply WP.zero
      have : smallFactorRef n (aksRRef n) = true := by
        rw [← hs23]
        simpa [Cond.eval, hc23.1, Nat.pos_iff_ne_zero] using hq
      simp [this]
    · intro hq
      have hsf : smallFactorRef n (aksRRef n) = false := by
        rw [← hs23]
        simpa [Cond.eval, hc23.1] using hq
      simp only [hsf, Bool.false_eq_true, ↓reduceIte]
      have g64 : σ₂₃ 64 = n := by simp [hf23, f64]
      have g70 : σ₂₃ 70 = aksRRef n := by simp [hf23]
      apply WP.ite
      · intro hlt
        have : aksRRef n < n := by simpa [Cond.eval, g64, g70] using hlt
        simp only [not_le.mpr this, ↓reduceIte]
        exact congPart_spec hc23 g64 (by simp [hf23, hf19, hf12, hf3, h67])
          (by simp [hf23, hf19, e68]) g70 hn hr2 hr5
      · intro hlt
        have : n ≤ aksRRef n := by simpa [Cond.eval, g64, g70] using hlt
        simp only [this, ↓reduceIte]
        apply WP.seq (WP.zero' 65)
        rintro σ' rfl
        apply WP.inc
        simp
  · simp only [← hM]
    ring_nf
    omega

/- **The AKS program.** Started with `n` in register `64` and `0` everywhere else, it sets
register `65` to a nonzero value exactly when `aksRef n` holds. -/
def aksProg : Stmt 128 :=
  .seq (.inc 1) (.seq (.copy 66 1) (.seq (.inc 66) (.ite (.lt 64 66) (.zero 65)
    (.seq (.copy 120 64) (.seq sizeProg (.seq (.copy 67 121) (.seq (.copy 96 64)
    (.seq (.copy 97 67) (.seq ppProg (.ite (.lt 0 100) (.zero 65) modulusPart))))))))))

/- **Specification of `aksProg`.** The AKS program computes `aksRef` within
`3000 * (bitBudget n + 1) ^ 4` steps. -/
theorem aksProg_spec (n : ℕ) :
    WP aksProg (initRegs 64 n) (3000 * (bitBudget n + 1) ^ 4) fun σ' =>
      decide (σ' 65 ≠ 0) = aksRef n := by
  have hSM : Nat.size n ≤ bitBudget n := size_le_bitBudget' n
  apply WP.le
  · unfold initRegs
    apply WP.seq (WP.inc' 1)
    rintro σ₁ rfl
    apply WP.seq (WP.copy' 66 1)
    rintro σ₂ rfl
    apply WP.seq (WP.inc' 66)
    rintro σ₃ rfl
    try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
    have hc : Consts (update (update (update (fun _ => 0) 64 n) 1 1) 66 2) := by
      simp [Consts]
    apply WP.ite
    · intro h
      apply WP.zero
      have : n < 2 := by simpa [Cond.eval] using h
      simp [aksRef, this]
    · intro h
      have hn : 2 ≤ n := by
        have : 1 < n := by simpa [Cond.eval] using h
        omega
      apply WP.seq (WP.copy' 120 64)
      rintro σ₄ rfl
      try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
      apply WP.seq (size_spec (K := bitBudget n) (by simpa using hc)
        (by simpa using lt_two_pow_bitBudget n))
      rintro σ₅ ⟨hs5, hf5⟩
      try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at hs5
      have hc5 : Consts σ₅ := hf5.consts (by norm_num) (by simpa using hc)
      unfold Frame at hf5
      apply WP.seq (WP.copy' 67 121)
      rintro σ₆ rfl
      apply WP.seq (WP.copy' 96 64)
      rintro σ₇ rfl
      apply WP.seq (WP.copy' 97 67)
      rintro σ₈ rfl
      try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem]
      have e64 : σ₅ 64 = n := by simp [hf5]
      rw [e64, hs5]
      apply WP.seq (pp_spec (K := bitBudget n) (by simpa using hc5)
        (by simpa using lt_two_pow_bitBudget n) (by simp))
      rintro σ₉ ⟨hp9, hf9⟩
      try simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_idem] at hp9
      have hc9 : Consts σ₉ := hf9.consts (by norm_num) (by simpa using hc5)
      unfold Frame at hf9
      apply WP.ite
      · intro hq
        apply WP.zero
        have hpp : perfectPowerRef n = true := by
          rw [← hp9]
          simpa [Cond.eval, hc9.1, Nat.pos_iff_ne_zero] using hq
        simp [aksRef, hpp, not_lt.mpr hn]
      · intro hq
        have hpp : perfectPowerRef n = false := by
          rw [← hp9]
          simpa [Cond.eval, hc9.1] using hq
        refine (modulusPart_spec hc9 (by simp [hf9, e64]) (by simp [hf9]) hn).post ?_
        intro σ' h
        rw [h]
        simp only [aksRef, not_lt.mpr hn, hpp, Bool.false_eq_true, ↓reduceIte]
  · ring_nf
    omega
end Cslib.Complexity.BinReg

/- END PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/AKSProgram/Main.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/AKSProgram.lean SHA256 b88681c9ee7526c00fec62cfe8621921234652e2a5f031f6b059d1852b82ccdb
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# The AKS test as a binary register program

A binary register program computes `Cslib.Algorithms.Lean.AKS.Ref.aksRef` within a number of
steps polynomial in the bit length of its input.
-/

section

namespace Cslib.Complexity.BinReg

open Cslib.Algorithms.Lean.AKS.Ref Cslib.Complexity.BinReg.AKSModel

/-- **The AKS test as a register program.** Some binary register program over finitely many
registers, started on each natural number $n$ held in one register with $0$ in the others,
terminates within a number of steps bounded by a fixed polynomial in the number of binary digits
of $n$, with a fixed output register nonzero exactly when the AKS primality test, run in
natural-number arithmetic, accepts $n$.

Source: derived here. -/
theorem exists_prog_aksRef : ∃ (R : ℕ) (prog : Stmt R) (iIn iOut : Fin R) (q : Polynomial ℕ),
    ∀ n, ∃ σ' steps, Exec prog (initRegs iIn n) σ' steps ∧ steps ≤ q.eval (Nat.size n) ∧
      aksRef n = decide (σ' iOut ≠ 0) := by
  refine ⟨128, aksProg, 64, 65, Polynomial.C (3000 * 65 ^ 4) * (Polynomial.X + 1) ^ 40,
    fun n => ?_⟩
  obtain ⟨σ', t, he, ht, hq⟩ := (aksProg_spec n).exists_exec
  refine ⟨σ', t, he, ht.trans ?_, hq.symm⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  have h1 : 1 ≤ (Nat.size n + 1) ^ 10 := Nat.one_le_pow _ _ (by omega)
  have h2 : bitBudget n + 1 ≤ 65 * (Nat.size n + 1) ^ 10 := by
    unfold bitBudget
    omega
  calc 3000 * (bitBudget n + 1) ^ 4 ≤ 3000 * (65 * (Nat.size n + 1) ^ 10) ^ 4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 4)
    _ = 3000 * 65 ^ 4 * (Nat.size n + 1) ^ 40 := by ring

end Cslib.Complexity.BinReg

/- END PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/AKSProgram.lean -/

/- BEGIN PORT SOURCE library/MathlibExt/Computability/Complexity.lean SHA256 0f5b7c0ad5bd6e51f001352ddda5ed9bc3f5570e6d5e06ca5e01ed8c7dfadb65
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/-
# Basic computational-complexity definitions
-/


section

namespace MetaMathlibExt

/-! A bitstring-specialized encoding API and basic definitions of `P`, `NP`,
and `coNP`.

This file adapts selected definitions from the following Apache-2.0 sources at
commit `62f56e8e4dab933a720f649721875c478b0ecf1c`:

* [`FormalConjecturesForMathlib/Computability/BitstringEncoding.lean`](https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjecturesForMathlib/Computability/BitstringEncoding.lean)
* [`FormalConjecturesForMathlib/Computability/Complexity.lean`](https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjecturesForMathlib/Computability/Complexity.lean)

Local changes combine the selected APIs into one module, place them under
`MetaMathlibExt`, provide self-delimiting `Bool`, product, and list encodings,
and omit unrelated source instances and lemmas.
-/

open Computability

/-- **Bitstring encodings.** A canonical bitstring encoding of a type $\alpha$ consists of an
encoding map from $\alpha$ to finite lists of booleans and a partial decoding map from finite
lists of booleans to $\alpha$, such that decoding the encoding of any $a \in \alpha$ succeeds
and returns $a$.

Source: a class version of Mathlib's `Computability.Encoding` specialized to the alphabet
`Bool`, inlined from FormalConjectures (absent from Mathlib). -/
class BitstringEncoding α extends Computability.Encoding α Bool

namespace BitstringEncoding

variable {α β : Type*}

/-- **Encoding function of a bitstring encoding.** For a type $\alpha$ with a canonical bitstring
encoding, the bitstring encoding of $a \in \alpha$ is the finite list of booleans that this
encoding assigns to $a$. -/
def bitEncode [BitstringEncoding α] (a : α) : List Bool := toEncoding.encode a

/-- **Decoding function of a bitstring encoding.** For a type $\alpha$ with a canonical bitstring
encoding, bitstring decoding is the decoding function of that encoding: it sends each finite list
of booleans either to an element of $\alpha$ or to failure. -/
def bitDecode [BitstringEncoding α] (l : List Bool) : Option α := toEncoding.decode l

/-- **Decoding inverts bitstring encoding.** Let $\alpha$ be a type with a canonical bitstring
encoding. For every $a \in \alpha$, decoding the bitstring encoding of $a$ succeeds and returns
$a$. -/
@[simp]
theorem bitDecode_bitEncode [BitstringEncoding α] (a : α) :
    bitDecode (bitEncode a) = some a :=
  toEncoding.decode_encode a

/-- **Self-delimiting form of a bitstring.** The self-delimiting form of a bitstring
$(b_1, \dots, b_n)$ is $(\mathrm{true}, b_1, \dots, \mathrm{true}, b_n, \mathrm{false})$: each
bit is preceded by $\mathrm{true}$ and the block is terminated by $\mathrm{false}$. In
particular the empty bitstring becomes $(\mathrm{false})$. -/
def delimit : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: delimit l

/-- **Parsing one self-delimiting block.** Write booleans as bits, with true as $1$ and false as
$0$. Reading a list of bits from the front, a $0$ ends the block, and a $1$ followed by a bit $b$
contributes $b$ to the payload. The result is the payload together with the rest of the list
after the terminating $0$. Parsing fails if the list runs out before a terminating $0$ is read. -/
def undelimit : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: input => (undelimit input).map fun p => (b :: p.1, p.2)
  | _ => none

@[simp]
theorem undelimit_delimit (l rest : List Bool) :
    undelimit (delimit l ++ rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, undelimit, ih]

@[simp]
theorem length_delimit (l : List Bool) :
    (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, ih]; omega

/-- **Bounded parsing of self-delimiting blocks.** Given a bound $n$ and a list of booleans $s$,
the parse returns the empty list of payloads if $s$ is empty. If $s$ is nonempty and $n = 0$ it
fails. If $s$ is nonempty and $n = m + 1$, it parses one self-delimiting block from the front of
$s$, then parses the remaining list with bound $m$, and returns the first payload followed by the
payloads of the rest. It fails if either step fails. So the parse succeeds exactly when $s$ is
the concatenation of at most $n$ self-delimiting blocks, and it returns their payloads in order. -/
def undelimitBlocksAux : ℕ → List Bool → Option (List (List Bool))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, input =>
    (undelimit input).bind fun p => (undelimitBlocksAux fuel p.2).map (p.1 :: ·)

/-- **Parsing a list of booleans into self-delimiting blocks.** Given a list of booleans $s$, this
repeatedly parses one self-delimiting block from the front of $s$ until $s$ is used up, allowing
at most as many blocks as the length of $s$, and returns the list of payloads in order. It fails
if some block fails to parse. The bound never binds, since every block uses at least one bit.
So the parse succeeds exactly when $s$ is a concatenation of self-delimiting blocks. -/
def undelimitBlocks (input : List Bool) : Option (List (List Bool)) :=
  undelimitBlocksAux input.length input

theorem length_le_length_flatten_delimit (l : List (List Bool)) :
    l.length ≤ ((l.map delimit).flatten).length := by
  induction l with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      length_delimit]
    omega

private theorem undelimitBlocksAux_flatten_delimit (l : List (List Bool)) (fuel : ℕ)
    (hfuel : l.length ≤ fuel) :
    undelimitBlocksAux fuel ((l.map delimit).flatten) = some l := by
  induction l generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons b t ih =>
    rw [List.length_cons] at hfuel
    cases fuel <;> cases b <;> grind [delimit, undelimitBlocksAux, undelimit_delimit]

theorem undelimitBlocks_flatten_delimit (l : List (List Bool)) :
    undelimitBlocks ((l.map delimit).flatten) = some l :=
  undelimitBlocksAux_flatten_delimit l _ (length_le_length_flatten_delimit l)

@[simp]
theorem mapM_bitDecode_map_bitEncode [BitstringEncoding α] (l : List α) :
    (l.map bitEncode).mapM bitDecode = some l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

/-- `Bool` is encoded as a singleton bitstring. -/
instance : BitstringEncoding Bool where
  encode b := [b]
  decode l := match l with
    | [b] => some b
    | _ => none
  decode_encode _ := rfl

/-- A pair is encoded as a self-delimiting block for the first component
followed by the encoding of the second. -/
instance [BitstringEncoding α] [BitstringEncoding β] : BitstringEncoding (α × β) where
  encode p := delimit (bitEncode p.1) ++ bitEncode p.2
  decode input :=
    match undelimit input with
    | none => none
    | some (block, rest) =>
      match bitDecode block, bitDecode rest with
      | some a, some b => some (a, b)
      | _, _ => none
  decode_encode p := by simp

/-- A list is encoded as the concatenation of self-delimiting blocks for its
elements. -/
instance [BitstringEncoding α] : BitstringEncoding (List α) where
  encode l := ((l.map bitEncode).map delimit).flatten
  decode input := (undelimitBlocks input).bind (·.mapM bitDecode)
  decode_encode l := by
    rw [undelimitBlocks_flatten_delimit (l.map bitEncode)]
    exact mapM_bitDecode_map_bitEncode l

end BitstringEncoding

namespace ComplexityTheory

/-- **Decision problems.** A decision problem is a function from finite lists of booleans
(bitstrings) to booleans.

Source: inlined from FormalConjectures (absent from Mathlib). -/
abbrev DecisionProblem := List Bool → Bool

/-- **Complexity classes.** A complexity class is a set of decision problems.

Source: inlined from FormalConjectures (absent from Mathlib). -/
abbrev DecisionComplexityClass := Set DecisionProblem

/-- **Polynomial-time computability under given encodings.** Let $e_\alpha$ encode $\alpha$ as
words over an alphabet $\Gamma_\alpha$ and $e_\beta$ encode $\beta$ as words over $\Gamma_\beta$. A
function $f : \alpha \to \beta$ is polynomial-time computable with respect to $e_\alpha$ and
$e_\beta$ when there are a multi-stack Turing machine with finitely many stacks, function labels
and internal states and a finite input stack alphabet, identifications of its input and output
stack alphabets with $\Gamma_\alpha$ and $\Gamma_\beta$, and a polynomial $p$ with natural-number
coefficients, such that for every $a \in \alpha$ the machine, started at its main function in its
initial state with $e_\alpha(a)$ on its input stack and every other stack empty, halts within
$p(n)$ steps, where $n$ is the length of $e_\alpha(a)$, with $e_\beta(f(a))$ on its output stack,
every other stack empty and its internal state equal to its initial state.

Source: inlined from FormalConjectures (absent from Mathlib). -/
def IsPolyTimeWithEncoding {α β Γα Γβ : Type} (ea : Encoding α Γα)
    (eb : Encoding β Γβ) (f : α → β) :=
  Nonempty (Turing.TM2ComputableInPolyTime ea.encode eb.encode f)

/-- **Polynomial-time computable functions.** Let $\alpha$ and $\beta$ be types with canonical
bitstring encodings. A function $f : \alpha \to \beta$ is polynomial-time computable when it is
polynomial-time computable with respect to the canonical bitstring encodings of $\alpha$ and
$\beta$.

Source: inlined from FormalConjectures (absent from Mathlib). -/
def IsPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (f : α → β) : Prop :=
  IsPolyTimeWithEncoding (BitstringEncoding.toEncoding (α := α))
    (BitstringEncoding.toEncoding (α := β)) f

/-- **The complexity class P.** P is the set of decision problems (functions from lists of
booleans to booleans) that are computable in polynomial time by a deterministic multi-stack
Turing machine, with respect to the canonical bitstring encodings of inputs and outputs.

Source: adapted from FormalConjectures,
FormalConjecturesForMathlib/Computability/Complexity.lean (absent from Mathlib). -/
def P : DecisionComplexityClass :=
  { L | IsPolyTime L }

/-- **The complexity class NP.** NP is the set of decision problems $L$ (functions from lists of
booleans to booleans) for which there exist a polynomial $p$ with natural-number coefficients and
a polynomial-time computable function $R$ from pairs of lists of booleans to booleans such that,
for every list of booleans $x$, $L(x)$ is true if and only if there is a list of booleans $w$
whose length is at most $p$ evaluated at the length of $x$ and for which $R(x, w)$ is true.

Polynomial time is measured with respect to the canonical bitstring encodings.

Source: adapted from FormalConjectures,
FormalConjecturesForMathlib/Computability/Complexity.lean (absent from Mathlib). -/
def NP : DecisionComplexityClass :=
  { L | ∃ (p : Polynomial ℕ), ∃ R : (List Bool × List Bool) → Bool,
      IsPolyTime R ∧
      ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) }

/-- **The class coNP.** coNP is the set of decision problems $L$ whose complement, the decision
problem that accepts exactly the bitstrings that $L$ rejects, belongs to NP.

Source: inlined from FormalConjectures (absent from Mathlib). -/
def coNP : DecisionComplexityClass :=
  { L | Lᶜ ∈ NP }

end ComplexityTheory

end MetaMathlibExt

/- END PORT SOURCE library/MathlibExt/Computability/Complexity.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Compile/Bits.lean SHA256 f72f603cb6966511a4aad7726f97fca28e30cd42c4b1fea5f429ee23bb506ac2
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# Bit lists and the arithmetic transducers of the binary register compiler

A register of a binary register program is kept on a stack as a little-endian list of bits, least
significant bit first; leading zeros (at the end of the list) are allowed. Every primitive
statement and every branch condition is computed by one *transducer*: a machine with four states
that reads the bits of two operands in parallel, least significant first, writes output bits and,
once both operands are exhausted, writes a last few bits and a final Boolean. For a statement the
output is the new value of the target register (kept when the final Boolean is true, replaced by
zero otherwise, for truncated subtraction); for a condition the final Boolean is its value.

## Main definitions

* `bv`: the value of a little-endian bit list.
* `Op`: the nine operations (seven statements, two conditions).
* `zipO`: the operands read in parallel, a missing bit read as `none`.
* `trun`: the transducer of an operation on zipped operands.
* `inRep`: the register contents for the decoded binary input.
-/

section

namespace Cslib.Complexity.BinReg.Compile

/-! ### Values of bit lists -/

/- **Value of a little-endian bit list.** The list $b_0 b_1 \dots b_{n-1}$ has value
$\sum_i b_i 2^i$; the empty list has value $0$. -/
def bv : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * bv l

/- **Value of the empty bit list.** It is zero. -/
@[simp] theorem bv_nil : bv [] = 0 := rfl

/- **Value of a bit list with a first bit.** $\mathrm{bv}(b :: l) = b + 2\,\mathrm{bv}(l)$. -/
@[simp] theorem bv_cons (b : Bool) (l : List Bool) : bv (b :: l) = b.toNat + 2 * bv l := rfl

/- **Bit lists are short.** A bit list of length $n$ has value less than $2^n$. -/
theorem bv_lt : ∀ l : List Bool, bv l < 2 ^ l.length
  | [] => by simp
  | b :: l => by
      have := bv_lt l
      have : b.toNat ≤ 1 := Bool.toNat_le b
      rw [bv_cons, List.length_cons, pow_succ]
      omega

/- **Value of a concatenation.** $\mathrm{bv}(l \mathbin{+\!\!+} m) =
\mathrm{bv}(l) + 2^{|l|} \mathrm{bv}(m)$. -/
theorem bv_append : ∀ l m : List Bool, bv (l ++ m) = bv l + 2 ^ l.length * bv m
  | [], m => by simp
  | b :: l, m => by
      rw [List.cons_append, bv_cons, bv_cons, bv_append l m, List.length_cons, pow_succ]
      ring

/- **Zero bit lists.** A bit list has value zero exactly when it contains no `true`. -/
theorem bv_eq_zero_iff : ∀ l : List Bool, bv l = 0 ↔ true ∉ l
  | [] => by simp
  | b :: l => by
      rw [bv_cons, List.mem_cons, not_or]
      have := bv_eq_zero_iff l
      cases b <;> simp_all

/- **Parity of a bit list.** The value of a bit list is odd exactly when its first bit is
`true`. -/
theorem bv_mod_two (l : List Bool) : (bv l % 2 == 1) = l.head?.getD false := by
  cases l with
  | nil => rfl
  | cons b l => cases b <;> simp [Nat.add_mod]

/-! ### Operations and transducers -/

/- **Operations of the binary register compiler.** The seven primitive statements (clear,
increment, copy, add, truncated subtract, double, halve) and the two branch conditions
(less-than and odd). -/
inductive Op
  | zero | inc | copy | add | sub | dbl | half | lt | odd
  deriving DecidableEq

/- **Transducer states.** Every transducer uses two bits of state. -/
abbrev Q := Bool × Bool

/- **Operands read in parallel.** The bits of two operands, least significant first, paired
position by position until both lists end; a position past the end of a list reads `none`. -/
def zipO : List Bool → List Bool → List (Option Bool × Option Bool)
  | [], [] => []
  | x :: a, [] => (some x, none) :: zipO a []
  | [], y :: b => (none, some y) :: zipO [] b
  | x :: a, y :: b => (some x, some y) :: zipO a b

/- **Length of zipped operands.** The operands read in parallel take as many positions as the
longer operand. -/
theorem length_zipO : ∀ a b : List Bool, (zipO a b).length = max a.length b.length
  | [], [] => by simp [zipO]
  | x :: a, [] => by simp [zipO, length_zipO a []]
  | [], y :: b => by simp [zipO, length_zipO [] b]
  | x :: a, y :: b => by simp [zipO, length_zipO a b, Nat.succ_max_succ]

/- **One transducer step.** Given the state and the next bit of each operand (`none` past the
end), the output bits of the step and the next state. A missing bit counts as `false`. -/
def step : Op → Q → Option Bool → Option Bool → List Bool × Q
  | .zero, q, _, _ => ([], q)
  | .inc, q, x, _ => ([x.getD false ^^ q.1], (x.getD false && q.1, q.2))
  | .copy, q, x, _ => ([x.getD false], q)
  | .add, q, x, y =>
      ([x.getD false ^^ y.getD false ^^ q.1],
        ((x.getD false && y.getD false) || (q.1 && (x.getD false ^^ y.getD false)), q.2))
  | .sub, q, x, y =>
      ([x.getD false ^^ y.getD false ^^ q.1],
        (if x.getD false then y.getD false && q.1 else y.getD false || q.1, q.2))
  | .dbl, q, x, _ => ([q.1], (x.getD false, q.2))
  | .half, q, x, _ => if q.1 then ([x.getD false], q) else ([], (true, q.2))
  | .lt, q, x, y => ([], (if x.getD false = y.getD false then q.1 else y.getD false, q.2))
  | .odd, q, x, _ => if q.1 then ([], q) else ([], (true, x.getD false))

/- **End of a transducer run.** Given the state once both operands are exhausted, the last
output bits and the final Boolean. -/
def fin : Op → Q → List Bool × Bool
  | .inc, q => (if q.1 then [true] else [], true)
  | .add, q => (if q.1 then [true] else [], true)
  | .sub, q => ([], !q.1)
  | .dbl, q => ([q.1], true)
  | .lt, q => ([], q.1)
  | .odd, q => ([], q.2)
  | _, _ => ([], true)

/- **Start state of a transducer.** The increment starts with carry one; every other transducer
starts with both state bits false. -/
def start : Op → Q
  | .inc => (true, false)
  | _ => (false, false)

/- **Transducer run.** The output bits (in order) and the final Boolean of the transducer of an
operation, from a state, on zipped operands. -/
def trun (op : Op) : Q → List (Option Bool × Option Bool) → List Bool × Bool
  | q, [] => fin op q
  | q, (x, y) :: r =>
      ((step op q x y).1 ++ (trun op (step op q x y).2 r).1, (trun op (step op q x y).2 r).2)

/- **Transducer at the end of its input.** It returns the last output bits and final Boolean of
`fin`. -/
@[simp] theorem trun_nil (op : Op) (q : Q) : trun op q [] = fin op q := rfl

/- **Transducer on a further position.** It writes the output of one step, then runs on from the
next state. -/
theorem trun_cons (op : Op) (q : Q) (x y : Option Bool) (r : List (Option Bool × Option Bool)) :
    trun op q ((x, y) :: r) =
      ((step op q x y).1 ++ (trun op (step op q x y).2 r).1, (trun op (step op q x y).2 r).2) :=
  rfl

/- **One step writes at most one bit.** -/
theorem length_step_le (op : Op) (q : Q) (x y : Option Bool) : (step op q x y).1.length ≤ 1 := by
  cases op <;> simp only [step] <;> (try split) <;> simp

/- **The end of a run writes at most one bit.** -/
theorem length_fin_le (op : Op) (q : Q) : (fin op q).1.length ≤ 1 := by
  cases op <;> simp only [fin] <;> (try split) <;> simp

/- **Transducer output length.** A transducer writes at most one bit more than the number of
positions it reads. -/
theorem length_trun_le (op : Op) :
    ∀ (q : Q) (zs : List (Option Bool × Option Bool)), (trun op q zs).1.length ≤ zs.length + 1
  | q, [] => length_fin_le op q
  | q, (x, y) :: r => by
      have h1 := length_step_le op q x y
      have h2 := length_trun_le op (step op q x y).2 r
      rw [trun_cons, List.length_append, List.length_cons]
      omega

/-! ### Correctness of the transducers -/

/- **Clearing transducer.** It writes nothing and accepts, so the target becomes zero. -/
theorem trun_zero : ∀ (q : Q) (zs : List (Option Bool × Option Bool)), trun .zero q zs = ([], true)
  | q, [] => rfl
  | q, (x, y) :: r => by rw [trun_cons]; simp [step, trun_zero _ r]

/- **Copying transducer.** It writes the first operand, padded with zeros to the length of the
second, and accepts. -/
theorem trun_copy (q : Q) : ∀ a b : List Bool, trun .copy q (zipO a b) = (a ++
    List.replicate (b.length - a.length) false, true)
  | [], [] => by simp [zipO, fin]
  | x :: a, [] => by
      rw [zipO, trun_cons]; simp [step, trun_copy q a []]
  | [], y :: b => by
      rw [zipO, trun_cons]; simp [step, trun_copy q [] b, List.replicate_succ]
  | x :: a, y :: b => by
      rw [zipO, trun_cons]; simp [step, trun_copy q a b]

/- **Zero bits have value zero.** -/
theorem bv_replicate_false (n : ℕ) : bv (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/- **Value of a copy.** The copying transducer writes a bit list of the value of its first operand
and accepts. -/
theorem bv_trun_copy (q : Q) (a b : List Bool) : bv (trun .copy q (zipO a b)).1 = bv a ∧
    (trun .copy q (zipO a b)).2 = true := by
  rw [trun_copy]; simp [bv_append, bv_replicate_false]

/- **Increment transducer.** From carry $c$, it writes the value of its first operand plus $c$ and
accepts. -/
theorem trun_inc : ∀ (c d : Bool) (a b : List Bool),
    bv (trun .inc (c, d) (zipO a b)).1 = bv a + c.toNat ∧ (trun .inc (c, d) (zipO a b)).2 = true
  | c, d, [], [] => by cases c <;> simp [zipO, fin]
  | c, d, x :: a, [] => by
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_inc (x && c) d a []
      simp only [step, Option.getD_some, List.cons_append, List.nil_append, bv_cons] at h1 h2 ⊢
      refine ⟨?_, h2⟩
      rw [h1]; cases x <;> cases c <;> simp <;> omega
  | c, d, [], y :: b => by
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_inc (false && c) d [] b
      simp only [step, Option.getD_none, List.cons_append, List.nil_append, bv_cons] at h1 h2 ⊢
      refine ⟨?_, h2⟩
      rw [h1]; cases c <;> simp
  | c, d, x :: a, y :: b => by
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_inc (x && c) d a b
      simp only [step, Option.getD_some, List.cons_append, List.nil_append, bv_cons] at h1 h2 ⊢
      refine ⟨?_, h2⟩
      rw [h1]; cases x <;> cases c <;> simp <;> omega

/- The carry of a full adder, in arithmetic form. -/
private theorem add_bits (x y c : Bool) :
    (x ^^ y ^^ c).toNat + 2 * ((x && y) || (c && (x ^^ y))).toNat =
      x.toNat + y.toNat + c.toNat := by
  cases x <;> cases y <;> cases c <;> rfl

/- **Addition transducer.** From carry $c$, it writes $a + b + c$ and accepts. -/
theorem trun_add : ∀ (c d : Bool) (a b : List Bool),
    bv (trun .add (c, d) (zipO a b)).1 = bv a + bv b + c.toNat ∧
      (trun .add (c, d) (zipO a b)).2 = true
  | c, d, [], [] => by cases c <;> simp [zipO, fin]
  | c, d, x :: a, [] => by
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_add ((x && false) || (c && (x ^^ false))) d a []
      simp only [step, Option.getD_some, Option.getD_none, List.cons_append, List.nil_append,
        bv_cons] at h1 h2 ⊢
      refine ⟨?_, h2⟩
      rw [h1]; have := add_bits x false c
      simp only [bv_nil] at *; simp only [Bool.toNat_false] at this
      omega
  | c, d, [], y :: b => by
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_add ((false && y) || (c && (false ^^ y))) d [] b
      simp only [step, Option.getD_some, Option.getD_none, List.cons_append, List.nil_append,
        bv_cons] at h1 h2 ⊢
      refine ⟨?_, h2⟩
      rw [h1]; have := add_bits false y c
      simp only [bv_nil] at *; simp only [Bool.toNat_false] at this
      omega
  | c, d, x :: a, y :: b => by
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_add ((x && y) || (c && (x ^^ y))) d a b
      simp only [step, Option.getD_some, List.cons_append, List.nil_append, bv_cons] at h1 h2 ⊢
      refine ⟨?_, h2⟩
      rw [h1]; have := add_bits x y c
      omega

/- The borrow of a full subtractor, in arithmetic form. -/
private theorem sub_bits (x y c : Bool) :
    (x ^^ y ^^ c).toNat + y.toNat + c.toNat =
      x.toNat + 2 * (if x then y && c else y || c).toNat := by
  cases x <;> cases y <;> cases c <;> rfl

/- **Length of a difference.** The subtraction transducer writes one bit per position. -/
theorem length_trun_sub : ∀ (q : Q) (a b : List Bool),
    (trun .sub q (zipO a b)).1.length = max a.length b.length
  | q, [], [] => by simp [zipO, fin]
  | q, x :: a, [] => by
      rw [zipO, trun_cons]; simp [step, length_trun_sub _ a []]
  | q, [], y :: b => by
      rw [zipO, trun_cons]; simp [step, length_trun_sub _ [] b]
  | q, x :: a, y :: b => by
      rw [zipO, trun_cons]; simp [step, length_trun_sub _ a b, Nat.succ_max_succ]

/- **Subtraction transducer invariant.** From borrow $c$, the output $d$ satisfies $d + b + c = a +
2^n$ if the run ends with a borrow (final Boolean false), and $d + b + c = a$ otherwise, where $n$
is the number of positions. -/
theorem trun_sub_inv : ∀ (c d : Bool) (a b : List Bool),
    bv (trun .sub (c, d) (zipO a b)).1 + bv b + c.toNat =
      bv a + (!(trun .sub (c, d) (zipO a b)).2).toNat * 2 ^ max a.length b.length
  | c, d, [], [] => by cases c <;> simp [zipO, fin]
  | c, d, x :: a, [] => by
      rw [zipO, trun_cons]
      have h1 := trun_sub_inv (if x then false && c else false || c) d a []
      simp only [step, Option.getD_some, Option.getD_none, List.cons_append, List.nil_append,
        bv_cons, List.length_cons, List.length_nil] at h1 ⊢
      have := sub_bits x false c
      simp only [bv_nil, Bool.toNat_false] at *
      rw [Nat.max_eq_left (Nat.zero_le _)] at h1
      rw [Nat.max_eq_left (Nat.zero_le _), pow_succ]
      nlinarith
  | c, d, [], y :: b => by
      rw [zipO, trun_cons]
      have h1 := trun_sub_inv (if false then y && c else y || c) d [] b
      simp only [step, Option.getD_some, Option.getD_none, List.cons_append, List.nil_append,
        bv_cons, List.length_cons, List.length_nil] at h1 ⊢
      have := sub_bits false y c
      simp only [bv_nil, Bool.toNat_false] at *
      rw [Nat.max_eq_right (Nat.zero_le _)] at h1
      rw [Nat.max_eq_right (Nat.zero_le _), pow_succ]
      nlinarith
  | c, d, x :: a, y :: b => by
      rw [zipO, trun_cons]
      have h1 := trun_sub_inv (if x then y && c else y || c) d a b
      simp only [step, Option.getD_some, List.cons_append, List.nil_append,
        bv_cons, List.length_cons] at h1 ⊢
      have := sub_bits x y c
      rw [Nat.succ_max_succ, pow_succ]
      nlinarith

/- **Truncated subtraction transducer.** Started with no borrow, the subtraction transducer
ends with `true` and the output $a - b$ when $a \ge b$, and ends with `false` when $a < b$. -/
theorem trun_sub (d : Bool) (a b : List Bool) :
    bv (if (trun .sub (false, d) (zipO a b)).2 then (trun .sub (false, d) (zipO a b)).1 else []) =
      bv a - bv b := by
  have h := trun_sub_inv false d a b
  have hl := length_trun_sub (false, d) a b
  have hlt := bv_lt (trun .sub (false, d) (zipO a b)).1
  rw [hl] at hlt
  cases hr : (trun .sub (false, d) (zipO a b)).2
  · rw [hr] at h; simp only [Bool.not_false, Bool.toNat_true, one_mul, Bool.toNat_false,
      add_zero] at h
    simp only [Bool.false_eq_true, ↓reduceIte, bv_nil]; omega
  · rw [hr] at h; simp only [Bool.not_true, Bool.toNat_false, zero_mul, add_zero] at h
    simp only [↓reduceIte]; omega

/- **Doubling transducer.** With pending bit $p$, it writes $p + 2a$ and accepts. -/
theorem trun_dbl : ∀ (p d : Bool) (a b : List Bool),
    bv (trun .dbl (p, d) (zipO a b)).1 = p.toNat + 2 * bv a ∧
      (trun .dbl (p, d) (zipO a b)).2 = true
  | p, d, [], [] => by cases p <;> simp [zipO, fin]
  | p, d, x :: a, [] => by
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_dbl x d a []
      simp only [step, Option.getD_some, List.cons_append, List.nil_append, bv_cons] at h1 h2 ⊢
      exact ⟨by rw [h1], h2⟩
  | p, d, [], y :: b => by
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_dbl false d [] b
      simp only [step, Option.getD_none, List.cons_append, List.nil_append, bv_cons] at h1 h2 ⊢
      exact ⟨by rw [h1]; simp, h2⟩
  | p, d, x :: a, y :: b => by
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_dbl x d a b
      simp only [step, Option.getD_some, List.cons_append, List.nil_append, bv_cons] at h1 h2 ⊢
      exact ⟨by rw [h1], h2⟩

/- **Halving transducer after the first bit.** It copies the rest of its first operand and accepts.
-/
theorem trun_half_seen : ∀ (d : Bool) (a b : List Bool),
    bv (trun .half (true, d) (zipO a b)).1 = bv a ∧ (trun .half (true, d) (zipO a b)).2 = true
  | d, [], [] => by simp [zipO, fin]
  | d, x :: a, [] => by
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_half_seen d a []
      simp only [step, ↓reduceIte, Option.getD_some, List.cons_append, List.nil_append,
        bv_cons] at h1 h2 ⊢
      exact ⟨by rw [h1], h2⟩
  | d, [], y :: b => by
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_half_seen d [] b
      simp only [step, ↓reduceIte, Option.getD_none, List.cons_append, List.nil_append,
        bv_cons] at h1 h2 ⊢
      exact ⟨by rw [h1]; simp, h2⟩
  | d, x :: a, y :: b => by
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_half_seen d a b
      simp only [step, ↓reduceIte, Option.getD_some, List.cons_append, List.nil_append,
        bv_cons] at h1 h2 ⊢
      exact ⟨by rw [h1], h2⟩

/- **Halving transducer.** It writes $\lfloor a / 2 \rfloor$ and accepts. -/
theorem trun_half (d : Bool) (a b : List Bool) :
    bv (trun .half (false, d) (zipO a b)).1 = bv a / 2 ∧
      (trun .half (false, d) (zipO a b)).2 = true := by
  match a, b with
  | [], [] => simp [zipO, fin]
  | x :: a, [] =>
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_half_seen d a []
      simp only [step, Bool.false_eq_true, ↓reduceIte, List.nil_append, bv_cons]
      refine ⟨?_, h2⟩
      rw [h1]
      cases x <;> simp
      omega
  | [], y :: b =>
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_half_seen d [] b
      simp only [step, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact ⟨by rw [h1]; simp, h2⟩
  | x :: a, y :: b =>
      rw [zipO, trun_cons]
      obtain ⟨h1, h2⟩ := trun_half_seen d a b
      simp only [step, Bool.false_eq_true, ↓reduceIte, List.nil_append, bv_cons]
      refine ⟨?_, h2⟩
      rw [h1]
      cases x <;> simp
      omega

/- **Comparison transducer.** From the verdict `q.1` on the lower bits, it writes nothing and ends
with $a < b$, or with `q.1` when $a = b$. -/
theorem trun_lt : ∀ (q : Q) (a b : List Bool),
    trun .lt q (zipO a b) =
      ([], if bv a < bv b then true else if bv a = bv b then q.1 else false)
  | q, [], [] => by simp [zipO, fin]
  | (l, d), x :: a, [] => by
      rw [zipO, trun_cons, trun_lt]
      simp only [step, Option.getD_some, Option.getD_none, List.nil_append, bv_cons, bv_nil,
        Prod.mk.injEq, true_and]
      cases l <;> cases x <;>
        simp only [Bool.toNat_false, Bool.toNat_true, ↓reduceIte] <;> split_ifs <;> simp_all
  | (l, d), [], y :: b => by
      rw [zipO, trun_cons, trun_lt]
      simp only [step, Option.getD_some, Option.getD_none, List.nil_append, bv_cons, bv_nil,
        Prod.mk.injEq, true_and]
      cases l <;> cases y <;>
        simp only [Bool.toNat_false, Bool.toNat_true, ↓reduceIte] <;> split_ifs <;> simp_all <;>
        omega
  | (l, d), x :: a, y :: b => by
      rw [zipO, trun_cons, trun_lt]
      simp only [step, Option.getD_some, List.nil_append, bv_cons, Prod.mk.injEq, true_and]
      cases l <;> cases x <;> cases y <;>
        simp only [Bool.toNat_false, Bool.toNat_true, ↓reduceIte] <;> split_ifs <;> simp_all <;>
        omega

/- **Parity transducer after the first bit.** It writes nothing and ends with the parity it
recorded. -/
theorem trun_odd_seen : ∀ (p : Bool) (zs : List (Option Bool × Option Bool)),
    trun .odd (true, p) zs = ([], p)
  | p, [] => rfl
  | p, (x, y) :: r => by rw [trun_cons]; simp [step, trun_odd_seen p r]

/- **Parity transducer.** It writes nothing and ends with whether $a$ is odd. -/
theorem trun_odd (a b : List Bool) :
    trun .odd (false, false) (zipO a b) = ([], bv a % 2 == 1) := by
  rw [bv_mod_two]
  match a, b with
  | [], [] => simp [zipO, fin]
  | x :: a, [] => rw [zipO, trun_cons]; simp [step, trun_odd_seen]
  | [], y :: b => rw [zipO, trun_cons]; simp [step, trun_odd_seen]
  | x :: a, y :: b => rw [zipO, trun_cons]; simp [step, trun_odd_seen]

/-! ### The decoded input -/

/- **Register contents for a binary input.** Mathlib's `Computability.decodeNat` reads a bit
list little-endian with an implicit leading one unless the list ends in `true`; the register
contents are the list itself, followed by an explicit `true` when it ends in `false`. -/
def inRep (x : List Bool) : List Bool :=
  x ++ if x.getLast? = some false then [true] else []

/- **Length of the decoded input.** It is at most one bit longer than the input. -/
theorem length_inRep_le (x : List Bool) : (inRep x).length ≤ x.length + 1 := by
  unfold inRep; split <;> simp

private theorem inRep_cons {b : Bool} {l : List Bool} (hl : l ≠ []) :
    inRep (b :: l) = b :: inRep l := by
  obtain ⟨c, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  simp [inRep, List.getLast?_cons_cons]

private theorem decodePosNum_eq : ∀ x : List Bool, x ≠ [] →
    ((Computability.decodePosNum x : PosNum) : ℕ) = bv (inRep x)
  | [], h => absurd rfl h
  | [false], _ => by simp [Computability.decodePosNum, inRep]
  | [true], _ => by simp [Computability.decodePosNum, inRep]
  | false :: c :: l, _ => by
      rw [inRep_cons (List.cons_ne_nil c l), Computability.decodePosNum, PosNum.cast_bit0,
        decodePosNum_eq (c :: l) (List.cons_ne_nil c l), bv_cons]
      simp; ring
  | true :: c :: l, _ => by
      rw [inRep_cons (List.cons_ne_nil c l), Computability.decodePosNum]
      simp only [reduceCtorEq, ↓reduceIte]
      rw [PosNum.cast_bit1, decodePosNum_eq (c :: l) (List.cons_ne_nil c l), bv_cons]
      simp; ring

/- **Decoding a binary input.** The value of the register contents for a bit list is the
natural number Mathlib's binary decoding assigns to it. -/
theorem bv_inRep (x : List Bool) : bv (inRep x) = Computability.decodeNat x := by
  by_cases hx : x = []
  · subst hx; rfl
  · rw [← decodePosNum_eq x hx]
    simp [Computability.decodeNat, Computability.decodeNum, hx]

/- **Bit length of a decoded input.** The number decoded from a bit list of length $n$ has at
most $n + 1$ bits. -/
theorem size_decodeNat_le (x : List Bool) : Nat.size (Computability.decodeNat x) ≤ x.length + 1 :=
  Nat.size_le.2 <| by
    rw [← bv_inRep]
    exact (bv_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (length_inRep_le x))

end Cslib.Complexity.BinReg.Compile

/- END PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Compile/Bits.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Compile/Code.lean SHA256 9bbe7731aab7643b0eb1e959aba7b07a76511171ffa19734119f579af6fa817a
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# Flattening binary register programs

A structured binary register program is laid out as a list of instructions with numeric jump
targets: a primitive statement becomes one instruction that applies its operation and goes to a
successor address, a branch condition becomes one instruction that jumps to one of two
addresses. `Placed G s a e` says that the instructions `G` contain `s` laid out at addresses
`a, …, a + size s - 1` with exit address `e`; `code` builds such a layout.
-/

section

namespace Cslib.Complexity.BinReg.Compile

/- **Flat instructions.** `prim op i j k next` applies the operation `op` to registers `j` and
`k`, writes the result to register `i` and goes to address `next`; `cond op j k tt ff` evaluates
the condition `op` on registers `j` and `k` and goes to `tt` or `ff`. -/
inductive Ins (R : ℕ)
  | prim (op : Op) (i j k : Fin R) (next : ℕ)
  | cond (op : Op) (j k : Fin R) (tt ff : ℕ)

variable {R : ℕ}

/- **Operation of an instruction.** -/
def Ins.op : Ins R → Op
  | .prim op .. => op
  | .cond op .. => op

/- **First operand register of an instruction.** -/
def Ins.j : Ins R → Fin R
  | .prim _ _ j _ _ => j
  | .cond _ j _ _ _ => j

/- **Second operand register of an instruction.** -/
def Ins.k : Ins R → Fin R
  | .prim _ _ _ k _ => k
  | .cond _ _ k _ _ => k

/- **Size of a laid-out program.** The number of instructions of a structured program: one per
primitive statement and one per branch or loop condition. -/
def size : Stmt R → ℕ
  | .seq s u => size s + size u
  | .ite _ s u => 1 + size s + size u
  | .loop _ b => 1 + size b
  | _ => 1

/- **Every program has an instruction.** -/
theorem one_le_size : ∀ s : Stmt R, 1 ≤ size s
  | .seq s u => by have := one_le_size s; simp only [size]; omega
  | .ite _ s u => by simp only [size]; omega
  | .loop _ b => by simp only [size]; omega
  | .zero _ | .inc _ | .copy _ _ | .add _ _ _ | .sub _ _ _ | .dbl _ | .half _ => le_rfl

/- **Instruction of a branch condition.** `lt i j` compares registers `i` and `j`; `odd i` reads
register `i` (as both operands). -/
def condIns : Cond R → ℕ → ℕ → Ins R
  | .lt i j, tt, ff => .cond .lt i j tt ff
  | .odd i, tt, ff => .cond .odd i i tt ff

/- **Condition operations.** The operation a condition instruction evaluates, with its value on
the operand values. -/
theorem condIns_eval (c : Cond R) (tt ff : ℕ) (σ : Regs R) :
    ∃ op j k, condIns c tt ff = .cond op j k tt ff ∧
      ∀ a b : List Bool, bv a = σ j → bv b = σ k →
        trun op (start op) (zipO a b) = ([], c.eval σ) := by
  cases c with
  | lt i j =>
      refine ⟨.lt, i, j, rfl, fun a b ha hb => ?_⟩
      change trun .lt (false, false) (zipO a b) = _
      rw [trun_lt, ha, hb]
      simp only [Cond.eval]
      split_ifs with h1 h2 <;> simp_all
  | odd i =>
      refine ⟨.odd, i, i, rfl, fun a b ha _ => ?_⟩
      change trun .odd (false, false) (zipO a b) = _
      rw [trun_odd, ha]
      rfl

/- **A program laid out in flat code.** `Placed G s a e`: the instructions `G` hold the
structured program `s` at addresses `a` to `a + size s - 1`, with exit address `e`. -/
def Placed (G : ℕ → Option (Ins R)) : Stmt R → ℕ → ℕ → Prop
  | .zero i, a, e => G a = some (.prim .zero i i i e)
  | .inc i, a, e => G a = some (.prim .inc i i i e)
  | .copy i j, a, e => G a = some (.prim .copy i j j e)
  | .add i j k, a, e => G a = some (.prim .add i j k e)
  | .sub i j k, a, e => G a = some (.prim .sub i j k e)
  | .dbl i, a, e => G a = some (.prim .dbl i i i e)
  | .half i, a, e => G a = some (.prim .half i i i e)
  | .seq s u, a, e => Placed G s a (a + size s) ∧ Placed G u (a + size s) e
  | .ite c s u, a, e =>
      G a = some (condIns c (a + 1) (a + 1 + size s)) ∧ Placed G s (a + 1) e ∧
        Placed G u (a + 1 + size s) e
  | .loop c b, a, e => G a = some (condIns c (a + 1) e) ∧ Placed G b (a + 1) a

/- **Placement reads only its own addresses.** -/
theorem Placed.congr {G G' : ℕ → Option (Ins R)} :
    ∀ {s : Stmt R} {a e : ℕ}, Placed G s a e →
      (∀ pc, a ≤ pc → pc < a + size s → G' pc = G pc) → Placed G' s a e
  | .zero _, a, _, h, hG | .inc _, a, _, h, hG | .copy _ _, a, _, h, hG
  | .add _ _ _, a, _, h, hG | .sub _ _ _, a, _, h, hG | .dbl _, a, _, h, hG
  | .half _, a, _, h, hG => by
      simp only [Placed] at h ⊢
      rw [hG a le_rfl (Nat.lt_add_of_pos_right (one_le_size _))]; exact h
  | .seq s u, a, e, ⟨h1, h2⟩, hG => by
      simp only [size] at hG
      exact ⟨h1.congr fun pc h h' => hG pc h (by omega),
        h2.congr fun pc h h' => hG pc (by omega) (by omega)⟩
  | .ite c s u, a, e, ⟨h0, h1, h2⟩, hG => by
      simp only [size] at hG
      exact ⟨by rw [hG a le_rfl (by omega)]; exact h0,
        h1.congr fun pc h h' => hG pc (by omega) (by omega),
        h2.congr fun pc h h' => hG pc (by omega) (by omega)⟩
  | .loop c b, a, e, ⟨h0, h1⟩, hG => by
      simp only [size] at hG
      exact ⟨by rw [hG a le_rfl (by omega)]; exact h0,
        h1.congr fun pc h h' => hG pc (by omega) (by omega)⟩

/- **Flat code of a structured program.** The instruction at address `pc` of the layout of `s`
at address `a` with exit address `e`, or `none` outside the layout. -/
def code : Stmt R → ℕ → ℕ → ℕ → Option (Ins R)
  | .zero i, a, e, pc => if pc = a then some (.prim .zero i i i e) else none
  | .inc i, a, e, pc => if pc = a then some (.prim .inc i i i e) else none
  | .copy i j, a, e, pc => if pc = a then some (.prim .copy i j j e) else none
  | .add i j k, a, e, pc => if pc = a then some (.prim .add i j k e) else none
  | .sub i j k, a, e, pc => if pc = a then some (.prim .sub i j k e) else none
  | .dbl i, a, e, pc => if pc = a then some (.prim .dbl i i i e) else none
  | .half i, a, e, pc => if pc = a then some (.prim .half i i i e) else none
  | .seq s u, a, e, pc =>
      if pc < a + size s then code s a (a + size s) pc else code u (a + size s) e pc
  | .ite c s u, a, e, pc =>
      if pc = a then some (condIns c (a + 1) (a + 1 + size s))
      else if pc < a + 1 + size s then code s (a + 1) e pc else code u (a + 1 + size s) e pc
  | .loop c b, a, e, pc => if pc = a then some (condIns c (a + 1) e) else code b (a + 1) a pc

/- **Flat code is empty outside its layout.** -/
theorem code_eq_none : ∀ (s : Stmt R) (a e pc : ℕ), (pc < a ∨ a + size s ≤ pc) →
    code s a e pc = none
  | .zero _, a, _, pc, h | .inc _, a, _, pc, h | .copy _ _, a, _, pc, h
  | .add _ _ _, a, _, pc, h | .sub _ _ _, a, _, pc, h | .dbl _, a, _, pc, h
  | .half _, a, _, pc, h => by
      simp only [code, size] at h ⊢
      rw [if_neg (by omega)]
  | .seq s u, a, e, pc, h => by
      simp only [code, size] at h ⊢
      split_ifs with h1
      · exact code_eq_none s _ _ _ (by omega)
      · exact code_eq_none u _ _ _ (by omega)
  | .ite c s u, a, e, pc, h => by
      simp only [code, size] at h ⊢
      split_ifs with h0 h1
      · omega
      · exact code_eq_none s _ _ _ (by omega)
      · exact code_eq_none u _ _ _ (by omega)
  | .loop c b, a, e, pc, h => by
      simp only [code, size] at h ⊢
      split_ifs with h0
      · omega
      · exact code_eq_none b _ _ _ (by omega)

/- **Flat code is a layout.** The flat code of `s` at address `a` with exit `e` holds `s` at
address `a` with exit `e`. -/
theorem placed_code : ∀ (s : Stmt R) (a e : ℕ), Placed (code s a e) s a e
  | .zero _, _, _ | .inc _, _, _ | .copy _ _, _, _ | .add _ _ _, _, _ | .sub _ _ _, _, _
  | .dbl _, _, _ | .half _, _, _ => by simp [Placed, code]
  | .seq s u, a, e => by
      refine ⟨(placed_code s a (a + size s)).congr fun pc h h' => ?_,
        (placed_code u (a + size s) e).congr fun pc h h' => ?_⟩
      · simp only [code]; rw [if_pos h']
      · simp only [code]; rw [if_neg (by omega)]
  | .ite c s u, a, e => by
      refine ⟨by simp [code], (placed_code s (a + 1) e).congr fun pc h h' => ?_,
        (placed_code u (a + 1 + size s) e).congr fun pc h h' => ?_⟩
      · simp only [code]; rw [if_neg (by omega), if_pos h']
      · simp only [code]; rw [if_neg (by omega), if_neg (by omega)]
  | .loop c b, a, e => by
      refine ⟨by simp [code], (placed_code b (a + 1) a).congr fun pc h h' => ?_⟩
      simp only [code]; rw [if_neg (by omega)]

end Cslib.Complexity.BinReg.Compile

/- END PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Compile/Code.lean -/

/- BEGIN PORT SOURCE library/MathlibExt/Computability/TuringMachine/Program.lean SHA256 6901a3bf66c5ccbf2a0cc59d7948dad4178ab5b6ce66158b258ae401df83ff6b
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Copyright 2026 Joshua Tan.
Authors: Joshua Tan (original development); ported by Adam Kiezun and Metamate.

Adapted from `Prog.lean` of `JoshuaTan42/millennium-cook-levin` at commit
`879c4835640119ad009abeb62ebd7a96f87eb9e8`
(<https://github.com/JoshuaTan42/millennium-cook-levin/blob/879c4835640119ad009abeb62ebd7a96f87eb9e8/Prog.lean>),
licensed under the Apache License, Version 2.0
(<https://www.apache.org/licenses/LICENSE-2.0>). Changes: module-system header and imports,
`MetaMathlibExt` namespaces, `iter_none` (from `Emb.lean`/`Comp.lean`) added as the shared copy.
-/



/-!
# A program library for `TM2` machines

Generic building blocks for writing `Turing.TM2` machines by hand, each with an **exact** step
count:

* `Run M n c d`: `n` steps of `M` lead from `c` to `d`; sequencing is `Run.trans`.
* unary counters: the value `n` on stack `k` is `List.replicate n u`, stack `k` holding nothing
  else;
* `incr`, `decr`: one step each;
* `xfer`: pop a counter to empty and push a copy onto every target (drain / move / copy);
* `cmp`: non-destructive three-way comparison of two counters;
* `forLoop`: iterate a body once per unit of a counter, with the loop index kept on a stack;
* `emit`: push a constant list of symbols.

Machines are arbitrary `M : Λ → TM2.Stmt Γ Λ σ` with dependent alphabets `Γ : K → Type`.
A primitive occupies some labels of `Λ`; its lemma takes hypotheses `M l = …` for those labels
(discharged by `rfl` for a concrete machine). Branching on "was the pop empty?" needs one bit of
state, provided by `[Flag σ]`.

The library is used by the Cook-Levin port (SAT verifier and clause generators) and by the stack
embedding in `MathlibExt.Computability.TuringMachine.StackEmbedding`.
-/

section

namespace MetaMathlibExt.TM2Program

open Turing Function

/-- **Flag bit of a machine state.** A flag on a type $\sigma$ of machine states consists of a map
$\mathrm{tag} : \mathrm{Bool} \to \sigma$ that stores a bit in a state and a map
$\mathrm{untag} : \sigma \to \mathrm{Bool}$ that reads it back, such that
$\mathrm{untag}(\mathrm{tag}(\beta)) = \beta$ for every bit $\beta$. The program primitives use it
to branch on whether a pop found a symbol. -/
class Flag (σ : Type) where
  /-- Store a bit in the state. -/
  tag : Bool → σ
  /-- Read the stored bit back. -/
  untag : σ → Bool
  /-- Reading back what was stored. -/
  untag_tag : ∀ b, untag (tag b) = b

instance : Flag Bool := ⟨id, id, fun _ => rfl⟩

@[simp] theorem flag_untag_tag {σ : Type} [Flag σ] (b : Bool) :
    Flag.untag (σ := σ) (Flag.tag (σ := σ) b) = b :=
  Flag.untag_tag (σ := σ) b

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-! ### Runs and sequencing -/

/-- **A halted run stays halted.** Let $f : \sigma \to \mathrm{Option}\,\sigma$ be a partial step
function and let $\hat f$ be its lift to $\mathrm{Option}\,\sigma$, which sends $\mathrm{none}$ to
$\mathrm{none}$ and $\mathrm{some}\,x$ to $f(x)$. Then $\hat f^{\,n}(\mathrm{none}) = \mathrm{none}$
for every $n \in \mathbb{N}$. -/
theorem iter_none {σ : Type} (f : σ → Option σ) (n : ℕ) : (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply]; exact ih

section Run

variable (M : Λ → TM2.Stmt Γ Λ σ)

/-- **Exact-length runs of a TM2 machine.** Let $M$ be a TM2 machine, given by a statement for
each label, and let $c$ and $d$ be configurations. For $n \in \mathbb{N}$, $M$ runs from $c$ to
$d$ in exactly $n$ steps when applying the step function of $M$ $n$ times, starting at $c$, is
defined at every step (no configuration before the last one has halted) and ends at $d$. -/
def Run (n : ℕ) (c d : TM2.Cfg Γ Λ σ) : Prop :=
  (flip bind (TM2.step M))^[n] (some c) = some d

variable {M}

theorem Run.zero (c : TM2.Cfg Γ Λ σ) : Run M 0 c c := rfl

theorem Run.head {n : ℕ} {c d e : TM2.Cfg Γ Λ σ} (h₁ : TM2.step M c = some d)
    (h₂ : Run M n d e) : Run M (n + 1) c e := by
  unfold Run
  rw [iterate_succ_apply]
  exact (congrArg _ h₁).trans h₂

theorem Run.trans {n m : ℕ} {c d e : TM2.Cfg Γ Λ σ} (h₁ : Run M n c d) (h₂ : Run M m d e) :
    Run M (n + m) c e := by
  unfold Run at *
  rw [add_comm, iterate_add_apply, h₁, h₂]

theorem Run.of_eq {n m : ℕ} {c d : TM2.Cfg Γ Λ σ} (h : Run M n c d) (hn : n = m) :
    Run M m c d := hn ▸ h

/-- **A single step executes the statement at the current label.** Let $M$ be a TM2 machine, $l$
a label, $v$ an internal state, $S$ an assignment of a list of symbols to each stack, and $d$ a
configuration. If executing the statement $M(l)$ from state $v$ and stacks $S$ yields $d$, then
$M$ runs in exactly one step from the configuration with label $l$, state $v$ and stacks $S$ to
$d$. -/
theorem Run.single {l : Λ} {v : σ} {S : ∀ k, List (Γ k)} {d : TM2.Cfg Γ Λ σ}
    (h : TM2.stepAux (M l) v S = d) : Run M 1 ⟨some l, v, S⟩ d :=
  Run.head (by simp [TM2.step, h]) (Run.zero _)

end Run

/-! ### Unary counters -/

/-- **Unary counter.** The unary counter with unit symbol $u$ and value $n \in \mathbb{N}$ is the
list $u^n$ consisting of exactly $n$ copies of $u$. -/
abbrev cnt {α : Type} (u : α) (n : ℕ) : List α := List.replicate n u

theorem cnt_length {α : Type} (u : α) (n : ℕ) : (cnt u n).length = n :=
  List.length_replicate

theorem cnt_succ {α : Type} (u : α) (n : ℕ) : cnt u (n + 1) = u :: cnt u n := rfl

@[simp] theorem cnt_zero {α : Type} (u : α) : cnt u 0 = [] := rfl

theorem cnt_add {α : Type} (u : α) (m n : ℕ) : cnt u m ++ cnt u n = cnt u (m + n) :=
  List.replicate_add m n u |>.symm

theorem cnt_injective {α : Type} (u : α) : Injective (cnt u) := fun m n h => by
  simpa using congrArg List.length h

/-! ### Increment and decrement -/

section IncDec

variable [Flag σ] {M : Λ → TM2.Stmt Γ Λ σ}

/-- **Counter increment.** For a stack $k$, a symbol $u$ of stack $k$ (the unit of a unary
counter) and a label $\ell$, this statement pushes $u$ onto stack $k$ and then goes to label
$\ell$. -/
def incr (k : K) (u : Γ k) (next : Λ) : TM2.Stmt Γ Λ σ :=
  .push k (fun _ => u) (.goto fun _ => next)

/-- **Decrement.** For a stack $k$ and labels $\ell_0$ and $\ell_+$, this machine statement pops
stack $k$, stores in the state whether a symbol was popped, and goes to $\ell_+$ if a symbol was
popped and to $\ell_0$ if stack $k$ was empty. -/
def decr (k : K) (ifZero ifPos : Λ) : TM2.Stmt Γ Λ σ :=
  .pop k (fun _ o => Flag.tag o.isSome)
    (.branch Flag.untag (.goto fun _ => ifPos) (.goto fun _ => ifZero))

omit [Flag σ] in
theorem incr_run {self next : Λ} {k : K} {u : Γ k} (hp : M self = incr k u next) (v : σ)
    (S : ∀ k, List (Γ k)) :
    Run M 1 ⟨some self, v, S⟩ ⟨some next, v, update S k (u :: S k)⟩ :=
  Run.single (by simp [hp, incr, TM2.stepAux])

omit [Flag σ] in
theorem incr_run_cnt {self next : Λ} {k : K} {u : Γ k} (hp : M self = incr k u next) (v : σ)
    {S : ∀ k, List (Γ k)} {n : ℕ} (hS : S k = cnt u n) :
    Run M 1 ⟨some self, v, S⟩ ⟨some next, v, update S k (cnt u (n + 1))⟩ := by
  simpa [hS, cnt_succ] using incr_run hp v S

theorem decr_run_pos {self ifZero ifPos : Λ} {k : K} (hp : M self = decr k ifZero ifPos)
    (v : σ) {S : ∀ k, List (Γ k)} {x : Γ k} {r : List (Γ k)} (hS : S k = x :: r) :
    Run M 1 ⟨some self, v, S⟩ ⟨some ifPos, Flag.tag true, update S k r⟩ :=
  Run.single (by simp [hp, decr, TM2.stepAux, hS])

theorem decr_run_cnt {self ifZero ifPos : Λ} {k : K} {u : Γ k} (hp : M self = decr k ifZero ifPos)
    (v : σ) {S : ∀ k, List (Γ k)} {n : ℕ} (hS : S k = cnt u (n + 1)) :
    Run M 1 ⟨some self, v, S⟩ ⟨some ifPos, Flag.tag true, update S k (cnt u n)⟩ :=
  decr_run_pos hp v hS

theorem decr_run_zero {self ifZero ifPos : Λ} {k : K} (hp : M self = decr k ifZero ifPos)
    (v : σ) {S : ∀ k, List (Γ k)} (hS : S k = []) :
    Run M 1 ⟨some self, v, S⟩ ⟨some ifZero, Flag.tag false, S⟩ := by
  refine Run.single ?_
  have hu : update S k [] = S := by rw [← hS, update_eq_self]
  simp only [hp, decr, TM2.stepAux, hS, List.head?_nil, Option.isSome_none, List.tail_nil, hu,
    Flag.untag_tag, Bool.cond_false]

end IncDec

/-! ### Transfer: drain, move, copy -/

section Xfer

/-- **Pushing symbols onto several stacks.** Let $ps$ be a list of pairs $(k, x)$ of a stack index
$k$ and a symbol $x$ of the alphabet of stack $k$, and let $q$ be a statement of a TM2 machine.
This is the statement that, for each pair $(k, x)$ of $ps$ in list order, pushes $x$ onto stack
$k$, and then continues with $q$. -/
def pushAll (ps : List (Σ k, Γ k)) (q : TM2.Stmt Γ Λ σ) : TM2.Stmt Γ Λ σ :=
  ps.foldr (fun p q => .push p.1 (fun _ => p.2) q) q

/-- **Adding units to target stacks.** Let $ps$ be a list of pairs $(j, x)$ of a stack $j$ and a
symbol $x$ of stack $j$, let $i \in \mathbb{N}$ and let $S$ be stacks. The resulting stacks are
as follows: if $(k, x)$ is the first pair in $ps$ whose stack is $k$, stack $k$ holds $i$ copies
of $x$ followed by $S_k$ (so the copies are on top); if no pair in $ps$ has stack $k$, stack $k$
holds $S_k$.

When the stacks in the pairs of $ps$ are distinct, the first pair with stack $k$ is the only one. -/
def addU (ps : List (Σ k, Γ k)) (i : ℕ) (S : ∀ k, List (Γ k)) : ∀ k, List (Γ k) :=
  fun k => (List.dlookup k ps).elim (S k) (fun x => cnt x i ++ S k)

theorem addU_zero (ps : List (Σ k, Γ k)) (S : ∀ k, List (Γ k)) : addU ps 0 S = S := by
  funext k; unfold addU; cases List.dlookup k ps <;> rfl

theorem addU_addU (ps : List (Σ k, Γ k)) (i j : ℕ) (S : ∀ k, List (Γ k)) :
    addU ps i (addU ps j S) = addU ps (i + j) S := by
  funext k; unfold addU
  cases List.dlookup k ps <;> simp [← List.append_assoc]

theorem addU_of_not_mem {ps : List (Σ k, Γ k)} {k : K} (hk : k ∉ ps.keys) (i : ℕ)
    (S : ∀ k, List (Γ k)) : addU ps i S k = S k := by
  simp [addU, List.dlookup_eq_none.2 hk]

theorem addU_update {ps : List (Σ k, Γ k)} {k : K} (hk : k ∉ ps.keys) (i : ℕ)
    (S : ∀ k, List (Γ k)) (l : List (Γ k)) :
    addU ps i (update S k l) = update (addU ps i S) k l := by
  funext k'
  by_cases h : k' = k
  · subst h; simp [addU_of_not_mem hk]
  · simp only [addU, update_of_ne h]

theorem stepAux_pushAll {ps : List (Σ k, Γ k)} (hps : ps.NodupKeys) (q : TM2.Stmt Γ Λ σ)
    (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (pushAll ps q) v S = TM2.stepAux q v (addU ps 1 S) := by
  induction ps generalizing S with
  | nil => rfl
  | cons p ps ih =>
      obtain ⟨a, x⟩ := p
      rw [List.nodupKeys_cons] at hps
      simp only [pushAll, List.foldr_cons, TM2.stepAux] at ih ⊢
      rw [ih hps.2]
      congr 1
      funext k
      by_cases h : k = a
      · subst h
        simp [addU, List.dlookup_eq_none.2 hps.1, List.dlookup_cons_eq]
      · simp only [addU, update_of_ne h, List.dlookup_cons_ne ps ⟨a, x⟩ h]

variable [Flag σ] {M : Λ → TM2.Stmt Γ Λ σ}

/-- **Counter transfer loop.** For a stack $k$, a list $ps$ of pairs $(t, x)$ of a stack $t$ and a
symbol $x$ of stack $t$, and labels $\ell$ and $\ell'$, this machine statement pops stack $k$,
stores in the state whether a symbol was popped, and branches on it: if a symbol was popped, it
pushes $x$ onto $t$ for each pair $(t, x)$ of $ps$ in list order and goes to $\ell$; if stack $k$
was empty, it goes to $\ell'$.

Placed at label $\ell$, it pops $k$ until $k$ is empty and pushes one copy of every target symbol
per popped symbol: with $ps$ empty it drains $k$, with one target it moves the counter, and with
two targets it copies it. -/
def xfer (k : K) (ps : List (Σ k, Γ k)) (self next : Λ) : TM2.Stmt Γ Λ σ :=
  .pop k (fun _ o => Flag.tag o.isSome)
    (.branch Flag.untag (pushAll ps (.goto fun _ => self)) (.goto fun _ => next))

/-- **Running a counter transfer.** Let $M$ be a multi-stack machine whose state carries a
flag bit, and suppose that at label $\ell$ it executes the transfer loop that empties stack $k$
into the targets $p_1, \dots, p_m$ and then goes to label $\ell'$. Here each target $p_i$ is a
pair of a stack $t_i$ and a symbol $x_i$ of its alphabet, the stacks $t_1, \dots, t_m$ are
distinct, and $k$ is none of them. Let $u$ be a symbol of stack $k$. Then for every $n$, every
state $v$ and all stack contents $S$ in which stack $k$ holds exactly $u^n$, the machine goes in
exactly $n + 1$ steps from label $\ell$ with state $v$ and stacks $S$ to label $\ell'$ with the
state that stores the flag value false and the stacks obtained from $S$ by emptying stack $k$
and then pushing $n$ copies of $x_i$ on each stack $t_i$. -/
theorem xfer_run {self next : Λ} {k : K} {ps : List (Σ k, Γ k)}
    (hp : M self = xfer k ps self next) (hps : ps.NodupKeys) (hk : k ∉ ps.keys) (u : Γ k) :
    ∀ (n : ℕ) (v : σ) (S : ∀ k, List (Γ k)), S k = cnt u n →
      Run M (n + 1) ⟨some self, v, S⟩ ⟨some next, Flag.tag false, addU ps n (update S k [])⟩ := by
  intro n
  induction n with
  | zero =>
      intro v S hS
      have hu : update S k [] = S := by rw [← cnt_zero u, ← hS, update_eq_self]
      refine Run.single ?_
      simp only [hp, xfer, TM2.stepAux, hS, cnt_zero, List.head?_nil, Option.isSome_none,
        List.tail_nil, Flag.untag_tag, Bool.cond_false, addU_zero]
  | succ n ih =>
      intro v S hS
      set S₁ := addU ps 1 (update S k (cnt u n)) with hS₁
      have h₁ : S₁ k = cnt u n := by rw [hS₁, addU_of_not_mem hk, update_self]
      have hstep : TM2.step M ⟨some self, v, S⟩ = some ⟨some self, Flag.tag true, S₁⟩ := by
        simp only [TM2.step, hp, xfer, TM2.stepAux, hS, cnt_succ, List.head?_cons,
          Option.isSome_some, List.tail_cons, Flag.untag_tag, Bool.cond_true, stepAux_pushAll hps,
          hS₁]
      have key := Run.head hstep (ih (Flag.tag true) S₁ h₁)
      have : addU ps n (update S₁ k []) = addU ps (n + 1) (update S k []) := by
        rw [hS₁, ← addU_update hk, update_idem, addU_addU, add_comm]
      rw [this] at key
      exact key

end Xfer

theorem addU_single_self {k : K} (x : Γ k) (i : ℕ) (S : ∀ k, List (Γ k)) :
    addU [⟨k, x⟩] i S k = cnt x i ++ S k := by
  simp [addU, List.dlookup_cons_eq]

theorem addU_single_ne {k k' : K} (x : Γ k) (i : ℕ) (S : ∀ k, List (Γ k)) (h : k' ≠ k) :
    addU [⟨k, x⟩] i S k' = S k' := by
  simp [addU, List.dlookup_cons_ne _ ⟨k, x⟩ h]

omit [DecidableEq K] in
theorem single_nodupKeys {k : K} (x : Γ k) : List.NodupKeys [(⟨k, x⟩ : Σ k, Γ k)] := by
  simp [List.NodupKeys]

/-! ### Comparison of two counters -/

section Cmp

theorem compare_succ_succ (m n : ℕ) : compare (m + 1) (n + 1) = compare m n := by
  rcases lt_trichotomy m n with h | h | h
  · rw [Nat.compare_eq_lt.2 h, Nat.compare_eq_lt.2 (by omega)]
  · rw [Nat.compare_eq_eq.2 h, Nat.compare_eq_eq.2 (by omega)]
  · rw [Nat.compare_eq_gt.2 h, Nat.compare_eq_gt.2 (by omega)]

variable [Flag σ] {M : Λ → TM2.Stmt Γ Λ σ}

/-- **One round of counter comparison.** For stacks $a, b, t_a, t_b$, symbols $u_{t_a}$ of stack
$t_a$ and $u_{t_b}$ of stack $t_b$, and labels $\mathit{self}$, $\mathit{lt}$, $\mathit{eq}$ and
$\mathit{gt}$, this machine statement pops stack $a$ and then stack $b$; after each pop it stores
in the state whether the pop found a symbol and branches on it. If both pops found a symbol, it
pushes $u_{t_a}$ onto $t_a$, then $u_{t_b}$ onto $t_b$, and goes to $\mathit{self}$. If only the
pop of $a$ found a symbol, it pushes $u_{t_a}$ onto $t_a$ and goes to $\mathit{gt}$; if only the
pop of $b$ found one, it pushes $u_{t_b}$ onto $t_b$ and goes to $\mathit{lt}$; if neither did,
it goes to $\mathit{eq}$. -/
def cmpStep (a b ta tb : K) (uta : Γ ta) (utb : Γ tb)
    (self lt eq gt : Λ) : TM2.Stmt Γ Λ σ :=
  .pop a (fun _ o => Flag.tag o.isSome) <| .branch Flag.untag
    (.pop b (fun _ o => Flag.tag o.isSome) <| .branch Flag.untag
      (.push ta (fun _ => uta) <| .push tb (fun _ => utb) <| .goto fun _ => self)
      (.push ta (fun _ => uta) <| .goto fun _ => gt))
    (.pop b (fun _ o => Flag.tag o.isSome) <| .branch Flag.untag
      (.push tb (fun _ => utb) <| .goto fun _ => lt)
      (.goto fun _ => eq))

/-- **The comparison loop.** Let $a, b, t_a, t_b$ be pairwise distinct stacks with unit symbols
$u_a, u_b, u_{t_a}, u_{t_b}$, and let $r$ map each ordering to a label. Suppose the machine $M$
has at label $\ell$ the comparison round of $a$ and $b$ with scratch stacks $t_a, t_b$ and units
$u_{t_a}, u_{t_b}$ that repeats at $\ell$ and exits to $r(\mathrm{lt})$, $r(\mathrm{eq})$ and
$r(\mathrm{gt})$: it pops $a$ and $b$, pushes $u_{t_a}$ onto $t_a$ if $a$ was non-empty and
$u_{t_b}$ onto $t_b$ if $b$ was non-empty, and goes to $\ell$ if both were non-empty, to
$r(\mathrm{lt})$ if only $b$ was, to $r(\mathrm{eq})$ if neither was and to $r(\mathrm{gt})$ if
only $a$ was. Then for all $m, n, p, q \in \mathbb{N}$, every state $v$ and all stacks $S$ in
which $a, b, t_a, t_b$ hold exactly $u_a^m, u_b^n, u_{t_a}^p, u_{t_b}^q$ respectively, there are
a state $v'$ and stacks $S'$ such that exactly $\min(m, n) + 1$ steps of $M$ lead from label
$\ell$ with state $v$ and stacks $S$ to label $r(\mathrm{compare}(m, n))$ with state $v'$ and
stacks $S'$, where in $S'$ the stack $a$ holds $u_a^{m - \min(m, n+1)}$, $b$ holds
$u_b^{n - \min(n, m+1)}$, $t_a$ holds $u_{t_a}^{p + \min(m, n+1)}$, $t_b$ holds
$u_{t_b}^{q + \min(n, m+1)}$, and every other stack is as in $S$. -/
theorem cmpLoop_run {a b ta tb : K} {ua : Γ a} {ub : Γ b} {uta : Γ ta} {utb : Γ tb}
    {self : Λ} {r : Ordering → Λ}
    (hp : M self = cmpStep a b ta tb uta utb self (r .lt) (r .eq) (r .gt))
    (hab : a ≠ b) (hata : a ≠ ta) (hatb : a ≠ tb) (hbta : b ≠ ta) (hbtb : b ≠ tb)
    (htt : ta ≠ tb) :
    ∀ (m n p q : ℕ) (v : σ) (S : ∀ k, List (Γ k)), S a = cnt ua m → S b = cnt ub n →
      S ta = cnt uta p → S tb = cnt utb q →
      ∃ (v' : σ) (S' : ∀ k, List (Γ k)),
        Run M (min m n + 1) ⟨some self, v, S⟩ ⟨some (r (compare m n)), v', S'⟩ ∧
        S' a = cnt ua (m - min m (n + 1)) ∧ S' b = cnt ub (n - min n (m + 1)) ∧
        S' ta = cnt uta (p + min m (n + 1)) ∧ S' tb = cnt utb (q + min n (m + 1)) ∧
        ∀ k, k ≠ a → k ≠ b → k ≠ ta → k ≠ tb → S' k = S k := by
  intro m
  induction m with
  | zero =>
      intro n p q v S ha hb hta htb
      rcases n with _ | n
      · refine ⟨Flag.tag false, S, Run.single ?_, by simpa using ha, by simpa using hb,
          by simpa using hta, by simpa using htb, fun _ _ _ _ _ => rfl⟩
        have hua : update S a [] = S := by rw [← cnt_zero ua, ← ha, update_eq_self]
        have hub : update S b [] = S := by rw [← cnt_zero ub, ← hb, update_eq_self]
        simp only [hp, cmpStep, TM2.stepAux, ha, cnt_zero, List.head?_nil, List.tail_nil,
          Option.isSome_none, Flag.untag_tag, Bool.cond_false, hua, hb, hub]
        rfl
      · refine ⟨Flag.tag true, update (update S b (cnt ub n)) tb (utb :: cnt utb q),
          Run.single ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Nat.compare_eq_lt.2 (by omega)]
          have hua : update S a [] = S := by rw [← cnt_zero ua, ← ha, update_eq_self]
          simp only [hp, cmpStep, TM2.stepAux, ha, cnt_zero, List.head?_nil, List.tail_nil,
            Option.isSome_none, Flag.untag_tag, Bool.cond_false, hua, hb, cnt_succ,
            List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
            update_of_ne hbtb.symm, htb]
        · simp [update_of_ne hatb, update_of_ne hab, ha]
        · simp [update_of_ne hbtb]
        · simp [update_of_ne htt, update_of_ne hbta.symm, hta]
        · simp [cnt_succ]
        · intro k h1 h2 h3 h4; simp [update_of_ne h4, update_of_ne h2]
  | succ m ih =>
      intro n p q v S ha hb hta htb
      rcases n with _ | n
      · refine ⟨Flag.tag false, update (update S a (cnt ua m)) ta (uta :: cnt uta p),
          Run.single ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Nat.compare_eq_gt.2 (by omega)]
          have hub : update (update S a (cnt ua m)) b [] = update S a (cnt ua m) := by
            rw [← cnt_zero ub, ← hb, ← update_of_ne hab.symm (cnt ua m) S, update_eq_self]
          simp only [hp, cmpStep, TM2.stepAux, ha, cnt_succ, List.head?_cons, List.tail_cons,
            Option.isSome_some, Flag.untag_tag, Bool.cond_true, update_of_ne hab.symm, hb,
            cnt_zero, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, hub,
            update_of_ne hata.symm, hta]
        · simp [update_of_ne hata]
        · simp [update_of_ne hbta, update_of_ne hab.symm, hb]
        · simp [cnt_succ]
        · simp [update_of_ne htt.symm, update_of_ne hatb.symm, htb]
        · intro k h1 h2 h3 h4; simp [update_of_ne h3, update_of_ne h1]
      · set S₁ := update (update (update (update S a (cnt ua m)) b (cnt ub n)) ta
          (uta :: cnt uta p)) tb (utb :: cnt utb q) with hS₁
        have h₁a : S₁ a = cnt ua m := by
          simp [hS₁, update_of_ne hatb, update_of_ne hata, update_of_ne hab]
        have h₁b : S₁ b = cnt ub n := by simp [hS₁, update_of_ne hbtb, update_of_ne hbta]
        have h₁ta : S₁ ta = cnt uta (p + 1) := by
          simp [hS₁, update_of_ne htt, cnt_succ]
        have h₁tb : S₁ tb = cnt utb (q + 1) := by simp [hS₁, cnt_succ]
        obtain ⟨v', S', hrun, h'a, h'b, h'ta, h'tb, h'k⟩ :=
          ih n (p + 1) (q + 1) (Flag.tag true) S₁ h₁a h₁b h₁ta h₁tb
        refine ⟨v', S', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have hstep : TM2.step M ⟨some self, v, S⟩ = some ⟨some self, Flag.tag true, S₁⟩ := by
            simp only [TM2.step, hp, cmpStep, TM2.stepAux, ha, cnt_succ, List.head?_cons,
              List.tail_cons, Option.isSome_some, Flag.untag_tag, Bool.cond_true,
              update_of_ne hab.symm, hb, update_of_ne hbta.symm, update_of_ne hata.symm, hta,
              update_of_ne htt.symm, update_of_ne hbtb.symm, update_of_ne hatb.symm, htb, hS₁]
          have := Run.head hstep hrun
          rw [compare_succ_succ]
          exact this.of_eq (by omega)
        · rw [h'a]; congr 1; omega
        · rw [h'b]; congr 1; omega
        · rw [h'ta]; congr 1; omega
        · rw [h'tb]; congr 1; omega
        · intro k h1 h2 h3 h4
          rw [h'k k h1 h2 h3 h4]
          simp [hS₁, update_of_ne h1, update_of_ne h2, update_of_ne h3, update_of_ne h4]

/-- **Non-destructive comparison of two counters.** Let $M$ be a TM2 machine whose state type
carries a flag bit, let $a, b, t_a, t_b$ be pairwise distinct stacks with symbols $u_a$, $u_b$,
$u_{t_a}$, $u_{t_b}$ of their alphabets, let $\ell$ be a label and let $r$, $r'$, $o$ map each
ordering to a label. Suppose that $M$ has at $\ell$ the comparison round of $a$ and $b$ with
scratch stacks $t_a, t_b$ and units $u_{t_a}, u_{t_b}$ that goes to $\ell$ again and exits to
$r(\mathrm{lt})$, $r(\mathrm{eq})$ and $r(\mathrm{gt})$, and that for every ordering $\omega$,
$M$ has at $r(\omega)$ the counter transfer loop of $t_a$ into the single target $(a, u_a)$ that
repeats at $r(\omega)$ and exits to $r'(\omega)$, and has at $r'(\omega)$ the counter transfer
loop of $t_b$ into the single target $(b, u_b)$ that repeats at $r'(\omega)$ and exits to
$o(\omega)$. Write $\mathrm{compare}(m, n)$ for the ordering of natural numbers $m$ and $n$, and
$[m \ne n]$ for $1$ if $m \ne n$ and $0$ otherwise. Then for all $m, n \in \mathbb{N}$, every
state $v$ and all stacks $S$ in which $a$ holds exactly $u_a^m$, $b$ holds exactly $u_b^n$ and
$t_a$ and $t_b$ are empty, $M$ runs in exactly $3\min(m, n) + 3 + [m \ne n]$ steps from label
$\ell$ with state $v$ and stacks $S$ to label $o(\mathrm{compare}(m, n))$ with the state that
stores the flag value false and with the same stacks $S$. -/
theorem cmp_run {a b ta tb : K} {ua : Γ a} {ub : Γ b} {uta : Γ ta} {utb : Γ tb}
    {self : Λ} {r rB out : Ordering → Λ}
    (hp : M self = cmpStep a b ta tb uta utb self (r .lt) (r .eq) (r .gt))
    (hA : ∀ o, M (r o) = xfer ta [⟨a, ua⟩] (r o) (rB o))
    (hB : ∀ o, M (rB o) = xfer tb [⟨b, ub⟩] (rB o) (out o))
    (hab : a ≠ b) (hata : a ≠ ta) (hatb : a ≠ tb) (hbta : b ≠ ta) (hbtb : b ≠ tb)
    (htt : ta ≠ tb) (m n : ℕ) (v : σ) (S : ∀ k, List (Γ k)) (ha : S a = cnt ua m)
    (hb : S b = cnt ub n) (hta : S ta = []) (htb : S tb = []) :
    Run M (3 * min m n + 3 + (if m = n then 0 else 1)) ⟨some self, v, S⟩
      ⟨some (out (compare m n)), Flag.tag false, S⟩ := by
  obtain ⟨v', S', h₁, h'a, h'b, h'ta, h'tb, h'k⟩ :=
    cmpLoop_run hp hab hata hatb hbta hbtb htt m n 0 0 v S ha hb hta htb
  have h₂ := xfer_run (hA (compare m n)) (single_nodupKeys ua) (by simpa using hata.symm) uta
    (0 + min m (n + 1)) v' S' h'ta
  set S'' := addU [⟨a, ua⟩] (0 + min m (n + 1)) (update S' ta []) with hS''
  have h''tb : S'' tb = cnt utb (0 + min n (m + 1)) := by
    rw [hS'', addU_single_ne _ _ _ hatb.symm, update_of_ne htt.symm, h'tb]
  have h₃ := xfer_run (hB (compare m n)) (single_nodupKeys ub) (by simpa using hbtb.symm) utb
    (0 + min n (m + 1)) (Flag.tag false) S'' h''tb
  have hfin : addU [⟨b, ub⟩] (0 + min n (m + 1)) (update S'' tb []) = S := by
    funext k
    by_cases h1 : k = b
    · subst h1
      rw [addU_single_self, update_of_ne hbtb, hS'', addU_single_ne _ _ _ hab.symm,
        update_of_ne hbta, h'b, hb, cnt_add]
      congr 1; omega
    rw [addU_single_ne _ _ _ h1]
    by_cases h2 : k = tb
    · subst h2; rw [update_self, htb]
    rw [update_of_ne h2]
    by_cases h3 : k = a
    · subst h3
      rw [hS'', addU_single_self, update_of_ne hata, h'a, ha, cnt_add]
      congr 1; omega
    rw [hS'', addU_single_ne _ _ _ h3]
    by_cases h4 : k = ta
    · subst h4; rw [update_self, hta]
    rw [update_of_ne h4, h'k k h3 h1 h4 h2]
  rw [hfin] at h₃
  refine (h₁.trans (h₂.trans h₃)).of_eq ?_
  split_ifs with h <;> omega

end Cmp

/-! ### For-loops over a counter -/

/-- **Sum of consecutive values.** For $f : \mathbb{N} \to \mathbb{N}$ and $i, j \in \mathbb{N}$,
$\mathrm{sumFrom}(f, i, j) = f(i) + f(i+1) + \dots + f(i+j-1)$ is the sum of $f(t)$ over the
$j$ indices $t$ with $i \le t < i + j$; it is $0$ when $j = 0$. -/
def sumFrom (f : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => f i + sumFrom f (i + 1) j

theorem sumFrom_const (c i j : ℕ) : sumFrom (fun _ => c) i j = j * c := by
  induction j generalizing i with
  | zero => simp [sumFrom]
  | succ j ih => rw [sumFrom, ih, Nat.succ_mul, Nat.add_comm]

/-- **Termwise bound on a sum of consecutive values.** Let $f : \mathbb{N} \to \mathbb{N}$ and
$c, i, j \in \mathbb{N}$. If $f(t) \le c$ for every $t$ with $i \le t < i + j$, then
$\mathrm{sumFrom}(f, i, j) = f(i) + f(i+1) + \dots + f(i+j-1)$ is at most $j \cdot c$. -/
theorem sumFrom_le {f : ℕ → ℕ} {c : ℕ} :
    ∀ (i j : ℕ), (∀ t, i ≤ t → t < i + j → f t ≤ c) → sumFrom f i j ≤ j * c := by
  intro i j
  induction j generalizing i with
  | zero => intro _; simp [sumFrom]
  | succ j ih =>
      intro h
      have h1 := h i le_rfl (by omega)
      have h2 := ih (i + 1) (fun t ht1 ht2 => h t (by omega) (by omega))
      rw [sumFrom, Nat.succ_mul]; omega

section For

variable [Flag σ] {M : Λ → TM2.Stmt Γ Λ σ}

/-- **Loop head of a for loop over a counter.** For stacks $c$ and $c'$, a symbol $u'$ of stack
$c'$ and labels $b$ and $r$, the loop head is the statement that pops stack $c$, replaces the
machine state by the state whose flag bit records whether a symbol was popped, and branches on
that bit: if a symbol was popped, it pushes $u'$ onto the index stack $c'$ and goes to label $b$
(the loop body); if $c$ was empty, it goes to label $r$. -/
def forHead (c cd : K) (ucd : Γ cd) (body rest : Λ) : TM2.Stmt Γ Λ σ :=
  .pop c (fun _ o => Flag.tag o.isSome) <| .branch Flag.untag
    (.push cd (fun _ => ucd) <| .goto fun _ => body) (.goto fun _ => rest)

/-- **A for loop over a counter, for any composable notion of run.** Let $M$ be a multi-stack
machine with decidable equality on stack indices and a flag bit on its states, with
$\mathrm{tag}(\beta)$ the state storing the bit $\beta$; write $(\ell, v, S)$ for the configuration
at label $\ell$ with state $v$ and stacks $S$, and $u^m$ for a stack holding exactly $m$ copies of
$u$. Let $R(m, x, y)$ be a relation between a natural number $m$ and configurations $x, y$ of $M$
such that $R(m, x, y)$ holds whenever $M$ runs from $x$ to $y$ in exactly $m$ steps, and
$R(a, x, y)$ and $R(b, y, z)$ imply $R(a + b, x, z)$.
Let $c \ne c'$ be stacks with a symbol $u$ of stack $c$ and a symbol $u'$ of stack $c'$, and let
$h, b, r, e$ be labels such that $M(h)$ is the loop head on $c$ with index stack $c'$, symbol $u'$,
body $b$ and exit $r$, and $M(r)$ is the transfer that drains $c'$, pushing one $u$ onto $c$ per
popped symbol, and then goes to $e$. Let $n \in \mathbb{N}$, $\mathrm{cost} : \mathbb{N} \to
\mathbb{N}$, and let $P(i, S)$ be a predicate such that $P(i, S)$ implies $P(i, S')$ whenever $S$
and $S'$ agree on every stack other than $c$ and $c'$. Assume that for every $i < n$ and all stack
contents $S$ with $S_c = u^{n-1-i}$, $S_{c'} = u'^{\,i+1}$ and $P(i, S)$, there are a state $v'$ and
stack contents $S'$ with $R(\mathrm{cost}(i), (b, \mathrm{tag}(\mathrm{true}), S), (h, v', S'))$,
$S'_c = S_c$, $S'_{c'} = S_{c'}$ and $P(i + 1, S')$. Then for every state $v$ and all stack contents
$S$ with $S_c = u^n$, $S_{c'}$ empty and $P(0, S)$, there are stack contents $S'$ with
$R(\sum_{i < n} (\mathrm{cost}(i) + 1) + n + 2, (h, v, S), (e, \mathrm{tag}(\mathrm{false}), S'))$,
$S'_c = u^n$, $S'_{c'}$ empty and $P(n, S')$. -/
private theorem forLoop_of_rel (R : ℕ → TM2.Cfg Γ Λ σ → TM2.Cfg Γ Λ σ → Prop)
    (hRun : ∀ {m x y}, Run M m x y → R m x y)
    (hTrans : ∀ {a b x y z}, R a x y → R b y z → R (a + b) x z)
    {c cd : K} {uc : Γ c} {ucd : Γ cd} {head body rest next : Λ}
    (hHead : M head = forHead c cd ucd body rest)
    (hRest : M rest = xfer cd [⟨c, uc⟩] rest next) (hc : c ≠ cd) (n : ℕ)
    (P : ℕ → (∀ k, List (Γ k)) → Prop)
    (hP : ∀ i S S', (∀ k, k ≠ c → k ≠ cd → S' k = S k) → P i S → P i S')
    (cost : ℕ → ℕ)
    (hbody : ∀ i < n, ∀ S : ∀ k, List (Γ k), S c = cnt uc (n - 1 - i) → S cd = cnt ucd (i + 1) →
      P i S → ∃ (v' : σ) (S' : ∀ k, List (Γ k)),
        R (cost i) ⟨some body, Flag.tag true, S⟩ ⟨some head, v', S'⟩ ∧
        S' c = S c ∧ S' cd = S cd ∧ P (i + 1) S')
    (v : σ) (S : ∀ k, List (Γ k)) (hSc : S c = cnt uc n) (hScd : S cd = []) (h0 : P 0 S) :
    ∃ S' : ∀ k, List (Γ k),
      R (sumFrom (fun i => cost i + 1) 0 n + n + 2) ⟨some head, v, S⟩
        ⟨some next, Flag.tag false, S'⟩ ∧
      S' c = cnt uc n ∧ S' cd = [] ∧ P n S' := by
  -- the loop proper, from iteration `i` with `j` iterations left
  have loop : ∀ j i, i + j = n → ∀ (v : σ) (S : ∀ k, List (Γ k)), S c = cnt uc j →
      S cd = cnt ucd i → P i S → ∃ S' : ∀ k, List (Γ k),
        R (sumFrom (fun i => cost i + 1) i j + 1) ⟨some head, v, S⟩
          ⟨some rest, Flag.tag false, S'⟩ ∧ S' c = [] ∧ S' cd = cnt ucd n ∧ P n S' := by
    intro j
    induction j with
    | zero =>
        intro i hi v S h1 h2 h3
        obtain rfl : i = n := by omega
        refine ⟨S, hRun (Run.single ?_), h1, h2, h3⟩
        have hu : update S c [] = S := by rw [← cnt_zero uc, ← h1, update_eq_self]
        simp only [hHead, forHead, TM2.stepAux, h1, cnt_zero, List.head?_nil, List.tail_nil,
          Option.isSome_none, Flag.untag_tag, Bool.cond_false, hu]
    | succ j ih =>
        intro i hi v S h1 h2 h3
        set S₁ := update (update S c (cnt uc j)) cd (ucd :: cnt ucd i) with hS₁
        have h₁c : S₁ c = cnt uc (n - 1 - i) := by
          rw [hS₁, update_of_ne hc, update_self]; congr 1; omega
        have h₁cd : S₁ cd = cnt ucd (i + 1) := by rw [hS₁, update_self]; rfl
        have h₁P : P i S₁ := hP i S S₁ (fun k hk1 hk2 => by
          rw [hS₁, update_of_ne hk2, update_of_ne hk1]) h3
        obtain ⟨v', S₂, hrun, h₂c, h₂cd, h₂P⟩ := hbody i (by omega) S₁ h₁c h₁cd h₁P
        obtain ⟨S', hrun', h'c, h'cd, h'P⟩ := ih (i + 1) (by omega) v' S₂
          (by rw [h₂c, h₁c]; congr 1; omega) (by rw [h₂cd, h₁cd]) h₂P
        refine ⟨S', ?_, h'c, h'cd, h'P⟩
        have hstep : TM2.step M ⟨some head, v, S⟩ = some ⟨some body, Flag.tag true, S₁⟩ := by
          simp only [TM2.step, hHead, forHead, TM2.stepAux, h1, cnt_succ, List.head?_cons,
            List.tail_cons, Option.isSome_some, Flag.untag_tag, Bool.cond_true,
            update_of_ne (Ne.symm hc), h2, hS₁]
        convert hTrans (hRun (Run.head hstep (Run.zero _))) (hTrans hrun hrun') using 1
        simp only [sumFrom]; omega
  obtain ⟨S', hrun, h'c, h'cd, h'P⟩ := loop n 0 (by omega) v S hSc hScd h0
  have hx :=
    xfer_run hRest (single_nodupKeys uc) (by simpa using hc.symm) ucd n (Flag.tag false) S' h'cd
  refine ⟨addU [⟨c, uc⟩] n (update S' cd []), ?_, ?_, ?_, ?_⟩
  · convert hTrans hrun (hRun hx) using 1; omega
  · rw [addU_single_self, update_of_ne hc, h'c, List.append_nil]
  · rw [addU_single_ne _ _ _ (Ne.symm hc), update_self]
  · exact hP n S' _ (fun k hk1 hk2 => by rw [addU_single_ne _ _ _ hk1, update_of_ne hk2]) h'P

/-- **Exact running time of a for loop over a counter.** Let $M$ be a multi-stack machine whose
states carry a flag bit, with $\mathrm{tag}(\beta)$ the state storing the bit $\beta$; write $(\ell,
v, S)$ for the configuration at label $\ell$ with state $v$ and stack contents $S$, and $u^m$ for a
stack holding exactly $m$ copies of the symbol $u$. Let $c \ne c'$ be stacks with a symbol $u$ of
stack $c$ and a symbol $u'$ of stack $c'$, and let $h, b, r, e$ be labels such that at $h$ the
machine runs the loop head on $c$ with index stack $c'$ (pop $c$; if a symbol was popped, push $u'$
onto $c'$ and go to $b$, otherwise go to $r$), and at $r$ it runs the transfer that drains $c'$,
pushing one $u$ onto $c$ per popped symbol, and then goes to $e$. Let $n \in \mathbb{N}$, let
$\mathrm{cost} : \mathbb{N} \to \mathbb{N}$, and let $P(i, S)$ be a predicate such that $P(i, S)$
implies $P(i, S')$ whenever $S$ and $S'$ agree on every stack other than $c$ and $c'$. Assume that
for every $i < n$ and all stack contents $S$ with $S_c = u^{n-1-i}$, $S_{c'} = u'^{\,i+1}$ and $P(i,
S)$, there are a state $v'$ and stack contents $S'$ such that $M$ goes from $(b,
\mathrm{tag}(\mathrm{true}), S)$ to $(h, v', S')$ in exactly $\mathrm{cost}(i)$ steps, with $S'_c =
S_c$, $S'_{c'} = S_{c'}$ and $P(i + 1, S')$. Then for every state $v$ and all stack contents $S$
with $S_c = u^n$, $S_{c'}$ empty and $P(0, S)$, there are stack contents $S'$ such that $M$ goes
from $(h, v, S)$ to $(e, \mathrm{tag}(\mathrm{false}), S')$ in exactly $\sum_{i < n}
(\mathrm{cost}(i) + 1) + n + 2$ steps, with $S'_c = u^n$, $S'_{c'}$ empty and $P(n, S')$. -/
theorem forLoop_run {c cd : K} {uc : Γ c} {ucd : Γ cd} {head body rest next : Λ}
    (hHead : M head = forHead c cd ucd body rest)
    (hRest : M rest = xfer cd [⟨c, uc⟩] rest next) (hc : c ≠ cd) (n : ℕ)
    (P : ℕ → (∀ k, List (Γ k)) → Prop)
    (hP : ∀ i S S', (∀ k, k ≠ c → k ≠ cd → S' k = S k) → P i S → P i S')
    (cost : ℕ → ℕ)
    (hbody : ∀ i < n, ∀ S : ∀ k, List (Γ k), S c = cnt uc (n - 1 - i) → S cd = cnt ucd (i + 1) →
      P i S → ∃ (v' : σ) (S' : ∀ k, List (Γ k)),
        Run M (cost i) ⟨some body, Flag.tag true, S⟩ ⟨some head, v', S'⟩ ∧
        S' c = S c ∧ S' cd = S cd ∧ P (i + 1) S')
    (v : σ) (S : ∀ k, List (Γ k)) (hSc : S c = cnt uc n) (hScd : S cd = []) (h0 : P 0 S) :
    ∃ S' : ∀ k, List (Γ k),
      Run M (sumFrom (fun i => cost i + 1) 0 n + n + 2) ⟨some head, v, S⟩
        ⟨some next, Flag.tag false, S'⟩ ∧
      S' c = cnt uc n ∧ S' cd = [] ∧ P n S' :=
  forLoop_of_rel (Run M) id Run.trans hHead hRest hc n P hP cost hbody v S hSc hScd h0

end For

/-! ### Emitting constant symbols -/

section Emit

/-- **Pushing a list of symbols onto one stack.** Let $k$ be a stack index, $xs = [x_1, \dots, x_m]$
a list of symbols of the alphabet of stack $k$, and $q$ a statement of a TM2 machine. This is the
statement that pushes $x_1, \dots, x_m$ onto stack $k$ in that order, so that $x_m$ ends on top
when $m \ge 1$, and then continues with $q$. -/
def pushList (k : K) (xs : List (Γ k)) (q : TM2.Stmt Γ Λ σ) : TM2.Stmt Γ Λ σ :=
  xs.foldr (fun x q => .push k (fun _ => x) q) q

theorem stepAux_pushList (k : K) (xs : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ)
    (S : ∀ k, List (Γ k)) :
    TM2.stepAux (pushList k xs q) v S = TM2.stepAux q v (update S k (xs.reverse ++ S k)) := by
  induction xs generalizing S with
  | nil => simp [pushList]
  | cons x xs ih =>
      simp only [pushList, List.foldr_cons, TM2.stepAux] at ih ⊢
      rw [ih, update_self, update_idem]
      simp

variable {M : Λ → TM2.Stmt Γ Λ σ}

/-- **Pushing a constant list.** For a stack $k$, a list $(x_1, \dots, x_m)$ of symbols of
stack $k$ and a label $\ell$, this statement pushes $x_1, \dots, x_m$ onto stack $k$ in this order,
so that $x_m$ ends on top, and then goes to label $\ell$. The machine executes it in a single
step. -/
def emit (k : K) (xs : List (Γ k)) (next : Λ) : TM2.Stmt Γ Λ σ :=
  pushList k xs (.goto fun _ => next)

theorem emit_run {self next : Λ} {k : K} {xs : List (Γ k)} (hp : M self = emit k xs next)
    (v : σ) (S : ∀ k, List (Γ k)) :
    Run M 1 ⟨some self, v, S⟩ ⟨some next, v, update S k (xs.reverse ++ S k)⟩ :=
  Run.single (by rw [hp, emit, stepAux_pushList]; rfl)

end Emit

/-! ### Counter arithmetic -/

section Arith

omit [DecidableEq K] in
theorem pair_nodupKeys {a b : K} (x : Γ a) (y : Γ b) (h : a ≠ b) :
    List.NodupKeys [(⟨a, x⟩ : Σ k, Γ k), ⟨b, y⟩] := by
  simp [List.NodupKeys, h]

theorem addU_pair_fst {a b : K} (x : Γ a) (y : Γ b) (i : ℕ) (S : ∀ k, List (Γ k)) :
    addU [⟨a, x⟩, ⟨b, y⟩] i S a = cnt x i ++ S a := by
  simp [addU, List.dlookup_cons_eq]

theorem addU_pair_snd {a b : K} (x : Γ a) (y : Γ b) (i : ℕ) (S : ∀ k, List (Γ k)) (h : b ≠ a) :
    addU [⟨a, x⟩, ⟨b, y⟩] i S b = cnt y i ++ S b := by
  simp [addU, List.dlookup_cons_ne _ ⟨a, x⟩ h, List.dlookup_cons_eq]

theorem addU_pair_ne {a b k : K} (x : Γ a) (y : Γ b) (i : ℕ) (S : ∀ k, List (Γ k))
    (ha : k ≠ a) (hb : k ≠ b) : addU [⟨a, x⟩, ⟨b, y⟩] i S k = S k := by
  simp [addU, List.dlookup_cons_ne _ ⟨a, x⟩ ha, List.dlookup_cons_ne _ ⟨b, y⟩ hb]

variable [Flag σ] {M : Λ → TM2.Stmt Γ Λ σ}

/-- **Copying a counter through a scratch stack.** Let $a, c, t$ be pairwise distinct stacks with
unit symbols $u_a, u_c, u_t$. Write $\mathrm{xfer}(k, ps, \ell, \ell')$ for the transfer loop at
label $\ell$ that pops stack $k$ until it is empty, pushing $x$ onto stack $j$ for each pair
$(j, x)$ in $ps$ per popped symbol, and then goes to $\ell'$. Suppose the machine $M$ has
$M(l_1) = \mathrm{xfer}(a, [(c, u_c), (t, u_t)], l_1, l_2)$ and
$M(l_2) = \mathrm{xfer}(t, [(a, u_a)], l_2, \mathit{next})$. Let $m, p \in \mathbb{N}$, let $v$
be a state and let $S$ be stacks in which $a$ holds exactly $u_a^m$, $c$ holds $u_c^p$ and $t$ is
empty. Then exactly $2m + 2$ steps of $M$ lead from label $l_1$ with state $v$ and stacks $S$ to
label $\mathit{next}$ with the state storing the flag false and the stacks $S$ with $c$ replaced
by $u_c^{m+p}$. -/
theorem copy_run {a c t : K} {ua : Γ a} {uc : Γ c} {ut : Γ t} {l₁ l₂ next : Λ}
    (h₁ : M l₁ = xfer a [⟨c, uc⟩, ⟨t, ut⟩] l₁ l₂) (h₂ : M l₂ = xfer t [⟨a, ua⟩] l₂ next)
    (hac : a ≠ c) (hat : a ≠ t) (hct : c ≠ t) (m p : ℕ) (v : σ) (S : ∀ k, List (Γ k))
    (ha : S a = cnt ua m) (hc : S c = cnt uc p) (ht : S t = []) :
    Run M (2 * m + 2) ⟨some l₁, v, S⟩ ⟨some next, Flag.tag false, update S c (cnt uc (m + p))⟩ := by
  have r₁ := xfer_run h₁ (pair_nodupKeys uc ut hct) (by simp [hac, hat]) ua m v S ha
  set S₁ := addU [⟨c, uc⟩, ⟨t, ut⟩] m (update S a []) with hS₁
  have h₁t : S₁ t = cnt ut m := by
    rw [hS₁, addU_pair_snd _ _ _ _ hct.symm, update_of_ne hat.symm, ht, List.append_nil]
  have r₂ := xfer_run h₂ (single_nodupKeys ua) (by simp [hat.symm]) ut m (Flag.tag false) S₁ h₁t
  have hfin : addU [⟨a, ua⟩] m (update S₁ t []) = update S c (cnt uc (m + p)) := by
    funext k
    by_cases hka : k = a
    · subst hka
      rw [addU_single_self, update_of_ne hat, hS₁, addU_pair_ne _ _ _ _ hac hat, update_self,
        update_of_ne hac, ha, List.append_nil]
    rw [addU_single_ne _ _ _ hka]
    by_cases hkt : k = t
    · subst hkt; rw [update_self, update_of_ne hct.symm, ht]
    rw [update_of_ne hkt]
    by_cases hkc : k = c
    · subst hkc
      rw [hS₁, addU_pair_fst, update_of_ne (Ne.symm hac), hc, cnt_add, update_self]
    rw [hS₁, addU_pair_ne _ _ _ _ hkc hkt, update_of_ne hka, update_of_ne hkc]
  rw [hfin] at r₂
  exact (r₁.trans r₂).of_eq (by omega)

/-- **Adding two counters into a third.** Let $a, b, c, t$ be stacks with $a \ne c$, $a \ne t$,
$b \ne c$, $b \ne t$ and $c \ne t$, with unit symbols $u_a, u_b, u_c, u_t$. Write
$\mathrm{xfer}(k, ps, \ell, \ell')$ for the transfer loop at label $\ell$ that pops stack $k$ until
it is empty, pushing $x$ onto stack $j$ for each pair $(j, x)$ in $ps$ per popped symbol, and then
goes to $\ell'$. Suppose the machine $M$ has
$M(l_1) = \mathrm{xfer}(a, [(c, u_c), (t, u_t)], l_1, l_2)$,
$M(l_2) = \mathrm{xfer}(t, [(a, u_a)], l_2, l_3)$,
$M(l_3) = \mathrm{xfer}(b, [(c, u_c), (t, u_t)], l_3, l_4)$ and
$M(l_4) = \mathrm{xfer}(t, [(b, u_b)], l_4, \mathit{next})$. Let $m, n, p \in \mathbb{N}$, let $v$
be a state and let $S$ be stacks in which $a$ holds exactly $u_a^m$, $b$ holds $u_b^n$, $c$ holds
$u_c^p$ and $t$ is empty. Then exactly $2m + 2n + 4$ steps of $M$ lead from label $l_1$ with
state $v$ and stacks $S$ to label $\mathit{next}$ with the state storing the flag false and the
stacks $S$ with $c$ replaced by $u_c^{m+n+p}$. -/
theorem add_run {a b c t : K} {ua : Γ a} {ub : Γ b} {uc : Γ c} {ut : Γ t}
    {l₁ l₂ l₃ l₄ next : Λ}
    (h₁ : M l₁ = xfer a [⟨c, uc⟩, ⟨t, ut⟩] l₁ l₂) (h₂ : M l₂ = xfer t [⟨a, ua⟩] l₂ l₃)
    (h₃ : M l₃ = xfer b [⟨c, uc⟩, ⟨t, ut⟩] l₃ l₄) (h₄ : M l₄ = xfer t [⟨b, ub⟩] l₄ next)
    (hac : a ≠ c) (hat : a ≠ t) (hbc : b ≠ c) (hbt : b ≠ t) (hct : c ≠ t) (m n p : ℕ) (v : σ)
    (S : ∀ k, List (Γ k)) (ha : S a = cnt ua m) (hb : S b = cnt ub n) (hc : S c = cnt uc p)
    (ht : S t = []) :
    Run M (2 * m + 2 * n + 4) ⟨some l₁, v, S⟩
      ⟨some next, Flag.tag false, update S c (cnt uc (m + n + p))⟩ := by
  have r₁ := copy_run h₁ h₂ hac hat hct m p v S ha hc ht
  have r₂ := copy_run h₃ h₄ hbc hbt hct n (m + p) (Flag.tag false) (update S c (cnt uc (m + p)))
    (by rw [update_of_ne hbc, hb]) (by rw [update_self]) (by rw [update_of_ne hct.symm, ht])
  rw [update_idem, show n + (m + p) = m + n + p by omega] at r₂
  exact (r₁.trans r₂).of_eq (by omega)

/-- **Multiplying unary counters.** Let $M$ be a multi-stack machine whose states carry a flag
bit, with $\mathrm{tag}(\mathrm{false})$ the state storing the bit false; write $(\ell, v, S)$ for
the configuration at label $\ell$ with state $v$ and stack contents $S$, and $u^m$ for a stack
holding exactly $m$ copies of the symbol $u$. Let $a, a', b, c, t$ be pairwise distinct stacks
with symbols $u_a, u_{a'}, u_b, u_c, u_t$ of the respective stacks, and let $h, \ell_1, \ell_2, r,
e$ be labels such that: at $h$ the machine runs the loop head on $a$ with index stack $a'$ (pop
$a$; if a symbol was popped, push $u_{a'}$ onto $a'$ and go to $\ell_1$, otherwise go to $r$); at
$\ell_1$ it runs the transfer that drains $b$, pushing $u_c$ onto $c$ and $u_t$ onto $t$ per
popped symbol, and then goes to $\ell_2$; at $\ell_2$ it runs the transfer that drains $t$,
pushing $u_b$ onto $b$ per popped symbol, and then goes to $h$; and at $r$ it runs the transfer
that drains $a'$, pushing $u_a$ onto $a$ per popped symbol, and then goes to $e$. Then for all
$m, n, p \in \mathbb{N}$, every state $v$ and all stack contents $S$ with $S_a = u_a^m$, $S_{a'}$
empty, $S_b = u_b^n$, $S_c = u_c^p$ and $S_t$ empty, $M$ goes from $(h, v, S)$ to
$(e, \mathrm{tag}(\mathrm{false}), S')$ in exactly $m(2n + 3) + m + 2$ steps, where $S'$ agrees
with $S$ on every stack except $c$ and $S'_c = u_c^{mn + p}$. -/
theorem mul_run {a ad b c t : K} {ua : Γ a} {uad : Γ ad} {ub : Γ b} {uc : Γ c} {ut : Γ t}
    {head body l₂ rest next : Λ}
    (hHead : M head = forHead a ad uad body rest)
    (hBody : M body = xfer b [⟨c, uc⟩, ⟨t, ut⟩] body l₂)
    (hL₂ : M l₂ = xfer t [⟨b, ub⟩] l₂ head)
    (hRest : M rest = xfer ad [⟨a, ua⟩] rest next)
    (hnd : [a, ad, b, c, t].Nodup) (m n p : ℕ) (v : σ) (S : ∀ k, List (Γ k))
    (ha : S a = cnt ua m) (had : S ad = []) (hb : S b = cnt ub n) (hc : S c = cnt uc p)
    (ht : S t = []) :
    Run M (m * (2 * n + 3) + m + 2) ⟨some head, v, S⟩
      ⟨some next, Flag.tag false, update S c (cnt uc (m * n + p))⟩ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨haad, hab, hac, hat⟩, ⟨hadb, hadc, hadt⟩, ⟨hbc, hbt⟩, hct, -⟩ := hnd
  let P : ℕ → (∀ k, List (Γ k)) → Prop := fun i S' =>
    ∀ k, k ≠ a → k ≠ ad → S' k = update S c (cnt uc (i * n + p)) k
  have h0 : P 0 S := fun k _ _ => by
    by_cases hkc : k = c
    · subst hkc; rw [update_self, hc]; simp
    · rw [update_of_ne hkc]
  obtain ⟨S', hrun, h'a, h'ad, h'P⟩ := forLoop_run (c := a) (cd := ad) (uc := ua) (ucd := uad)
    hHead hRest haad m P (fun i S₁ S₂ h hP k h1 h2 => by rw [h k h1 h2, hP k h1 h2])
    (fun _ => 2 * n + 2)
    (fun i _ S₁ h₁a h₁ad hP => by
      have hb₁ : S₁ b = cnt ub n := by
        rw [hP b (Ne.symm hab) (Ne.symm hadb), update_of_ne hbc, hb]
      have hc₁ : S₁ c = cnt uc (i * n + p) := by
        rw [hP c (Ne.symm hac) (Ne.symm hadc), update_self]
      have ht₁ : S₁ t = [] := by
        rw [hP t (Ne.symm hat) (Ne.symm hadt), update_of_ne (Ne.symm hct), ht]
      refine ⟨_, _, copy_run hBody hL₂ hbc hbt hct n (i * n + p) (Flag.tag true) S₁ hb₁ hc₁ ht₁,
        by rw [update_of_ne hac], by rw [update_of_ne hadc], fun k h1 h2 => ?_⟩
      by_cases hkc : k = c
      · subst hkc
        rw [update_self, update_self]
        congr 1; rw [Nat.succ_mul]; omega
      · rw [update_of_ne hkc, hP k h1 h2, update_of_ne hkc, update_of_ne hkc])
    v S ha had h0
  have hS' : S' = update S c (cnt uc (m * n + p)) := by
    funext k
    by_cases hka : k = a
    · subst hka; rw [h'a, update_of_ne hac, ha]
    by_cases hkad : k = ad
    · subst hkad; rw [h'ad, update_of_ne hadc, had]
    exact h'P k hka hkad
  rw [hS', sumFrom_const] at hrun
  exact hrun

end Arith

/-! ### Prepending emission: repeated blocks and gaps -/

section Gap

/-- **Repeated block.** For a list $ys$ and $n \in \mathbb{N}$, $\mathrm{rep}(ys, n)$ is the
concatenation of $n$ copies of $ys$; it is the empty list when $n = 0$. -/
def rep {α : Type} (ys : List α) (n : ℕ) : List α := (List.replicate n ys).flatten

@[simp] theorem rep_zero {α : Type} (ys : List α) : rep ys 0 = [] := rfl

theorem rep_succ {α : Type} (ys : List α) (n : ℕ) : rep ys (n + 1) = ys ++ rep ys n := by
  simp [rep, List.replicate_succ]

theorem rep_succ' {α : Type} (ys : List α) (n : ℕ) : rep ys (n + 1) = rep ys n ++ ys := by
  simp [rep, List.replicate_succ']

theorem rep_add {α : Type} (ys : List α) (m n : ℕ) : rep ys (m + n) = rep ys m ++ rep ys n := by
  unfold rep; rw [List.replicate_add, List.flatten_append]

variable [Flag σ] {M : Λ → TM2.Stmt Γ Λ σ}

/-- **Prepending a constant list.** For a stack $k$, a list $(y_1, \dots, y_m)$ of symbols of
stack $k$ and a label $\ell$, this statement pushes $y_m, \dots, y_1$ onto stack $k$ in this order
and then goes to label $\ell$; it is the constant-list push of the reversed list. Afterwards
$y_1, \dots, y_m$ sit on top of stack $k$, read from the top down. -/
def emitR (k : K) (ys : List (Γ k)) (next : Λ) : TM2.Stmt Γ Λ σ := emit k ys.reverse next

omit [Flag σ] in
theorem emitR_run {self next : Λ} {k : K} {ys : List (Γ k)} (hp : M self = emitR k ys next)
    (v : σ) (S : ∀ k, List (Γ k)) :
    Run M 1 ⟨some self, v, S⟩ ⟨some next, v, update S k (ys ++ S k)⟩ := by
  simpa using emit_run (M := M) hp v S

/-- **Draining a counter while prepending a block.** Let $k$ and $o$ be stack indices, $ys$ a list
of symbols of the alphabet of stack $o$, and $\ell$ and $\ell'$ labels. This is the TM2 statement
that pops stack $k$ and sets the internal state to the flag bit recording whether a symbol was
popped. If one was, it prepends $ys$ to stack $o$ (so that $ys$ reads from the top down) and goes
to $\ell$; if stack $k$ was empty, it goes to $\ell'$.

Used as the statement at label $\ell$ with $k \ne o$, it empties a unary counter on stack $k$ and
prepends one copy of $ys$ to stack $o$ per unit removed, then goes to $\ell'$. -/
def xferE (k o : K) (ys : List (Γ o)) (self next : Λ) : TM2.Stmt Γ Λ σ :=
  .pop k (fun _ o => Flag.tag o.isSome)
    (.branch Flag.untag (pushList o ys.reverse (.goto fun _ => self)) (.goto fun _ => next))

theorem xferE_run {self next : Λ} {k o : K} {ys : List (Γ o)}
    (hp : M self = xferE k o ys self next) (hko : k ≠ o) (u : Γ k) :
    ∀ (n : ℕ) (v : σ) (S : ∀ k, List (Γ k)), S k = cnt u n →
      Run M (n + 1) ⟨some self, v, S⟩
        ⟨some next, Flag.tag false, update (update S k []) o (rep ys n ++ S o)⟩ := by
  intro n
  induction n with
  | zero =>
      intro v S hS
      refine Run.single ?_
      have hu : update S k [] = S := by rw [← cnt_zero u, ← hS, update_eq_self]
      simp only [hp, xferE, TM2.stepAux, hS, cnt_zero, List.head?_nil, Option.isSome_none,
        List.tail_nil, Flag.untag_tag, Bool.cond_false, hu, rep_zero, List.nil_append,
        update_eq_self]
  | succ n ih =>
      intro v S hS
      set S₁ := update (update S k (cnt u n)) o (ys ++ S o) with hS₁
      have h₁ : S₁ k = cnt u n := by rw [hS₁, update_of_ne hko, update_self]
      have hstep : TM2.step M ⟨some self, v, S⟩ = some ⟨some self, Flag.tag true, S₁⟩ := by
        simp only [TM2.step, hp, xferE, TM2.stepAux, hS, cnt_succ, List.head?_cons,
          Option.isSome_some, List.tail_cons, Flag.untag_tag, Bool.cond_true, stepAux_pushList,
          List.reverse_reverse, update_of_ne (Ne.symm hko), hS₁]
      have key := Run.head hstep (ih (Flag.tag true) S₁ h₁)
      have hfin : update (update S₁ k []) o (rep ys n ++ S₁ o) =
          update (update S k []) o (rep ys (n + 1) ++ S o) := by
        funext j
        by_cases hjo : j = o
        · subst hjo; rw [update_self, update_self, hS₁, update_self, rep_succ', List.append_assoc]
        rw [update_of_ne hjo, update_of_ne hjo]
        by_cases hjk : j = k
        · subst hjk; rw [update_self, update_self]
        rw [update_of_ne hjk, update_of_ne hjk, hS₁, update_of_ne hjo, update_of_ne hjk]
      rw [hfin] at key
      exact key

/-- **Gap emission.** Let $P, Q, T_1, T_2, o$ be pairwise distinct stacks, with unit symbols
$u_P, u_Q, u_{T_1}, u_{T_2}$ for the first four, and let $ys$ be a list of symbols of stack $o$.
Write $\mathrm{xfer}(k, ps, \ell, \ell')$ for the transfer loop at label $\ell$ that pops stack
$k$ until it is empty, pushing $x$ onto stack $j$ for each pair $(j, x)$ in $ps$ per popped
symbol, and then goes to $\ell'$. Let $r, r_B, \mathit{out}$ map each ordering to a label, with
$\mathit{out}(\mathrm{eq}) = \mathit{next}$ and $\mathit{out}(\omega) = \mathit{emit}$ for every
ordering $\omega \ne \mathrm{eq}$. Suppose the machine $M$ has: at label $\mathit{dec}$ the
decrement of $P$ that goes to $\mathit{cmp}$ if a symbol was popped and to $\mathit{ifZero}$ if
$P$ was empty; at label $\mathit{cmp}$ the comparison round of $P$ and $Q$ with scratch stacks
$T_1, T_2$ and units $u_{T_1}, u_{T_2}$ that repeats at $\mathit{cmp}$ and exits to
$r(\mathrm{lt})$, $r(\mathrm{eq})$ and $r(\mathrm{gt})$; for every ordering $\omega$,
$M(r(\omega)) = \mathrm{xfer}(T_1, [(P, u_P)], r(\omega), r_B(\omega))$ and
$M(r_B(\omega)) = \mathrm{xfer}(T_2, [(Q, u_Q)], r_B(\omega), \mathit{out}(\omega))$; and at
label $\mathit{emit}$ the statement that prepends $ys$ to stack $o$ (so that $ys$ reads top-down)
and goes to $\mathit{dec}$. Let $q \in \mathbb{N}$. Then for every $g \in \mathbb{N}$, every
state $v$ and all stacks $S$ in which $P$ holds exactly $u_P^{q+g+1}$, $Q$ holds $u_Q^q$, and
$T_1$ and $T_2$ are empty, exactly $g(3q + 6) + 3q + 4$ steps of $M$ lead from label
$\mathit{dec}$ with state $v$ and stacks $S$ to label $\mathit{next}$ with the state storing the
flag false and the stacks $S$ with $P$ replaced by $u_P^q$ and $o$ replaced by $g$ copies of $ys$
concatenated, followed by the old contents of $o$. -/
theorem emitDiff_run {P Q T1 T2 o : K} {uP : Γ P} {uQ : Γ Q} {uT1 : Γ T1} {uT2 : Γ T2}
    {ys : List (Γ o)} {dec cmpL emitL ifZero next : Λ} {r rB out : Ordering → Λ}
    (hdec : M dec = decr P ifZero cmpL)
    (hcmp : M cmpL = cmpStep P Q T1 T2 uT1 uT2 cmpL (r .lt) (r .eq) (r .gt))
    (hr : ∀ o, M (r o) = xfer T1 [⟨P, uP⟩] (r o) (rB o))
    (hrB : ∀ o, M (rB o) = xfer T2 [⟨Q, uQ⟩] (rB o) (out o))
    (hout : ∀ o, out o = if o = .eq then next else emitL)
    (hemit : M emitL = emitR o ys dec)
    (hnd : [P, Q, T1, T2, o].Nodup) (q : ℕ) :
    ∀ (gap : ℕ) (v : σ) (S : ∀ k, List (Γ k)), S P = cnt uP (q + gap + 1) → S Q = cnt uQ q →
      S T1 = [] → S T2 = [] →
      Run M (gap * (3 * q + 6) + 3 * q + 4) ⟨some dec, v, S⟩
        ⟨some next, Flag.tag false, update (update S P (cnt uP q)) o (rep ys gap ++ S o)⟩ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hPQ, hP1, hP2, hPo⟩, ⟨hQ1, hQ2, hQo⟩, ⟨h12, h1o⟩, h2o, -⟩ := hnd
  intro gap
  induction gap with
  | zero =>
      intro v S hP hQ h1 h2
      have r₁ := decr_run_cnt hdec v hP
      have r₂ := cmp_run hcmp hr hrB hPQ hP1 hP2 hQ1 hQ2 h12 q q (Flag.tag true)
        (update S P (cnt uP q)) (by rw [update_self]) (by rw [update_of_ne (Ne.symm hPQ), hQ])
        (by rw [update_of_ne (Ne.symm hP1), h1]) (by rw [update_of_ne (Ne.symm hP2), h2])
      rw [hout (compare q q), Nat.compare_eq_eq.2 rfl,
        if_pos (rfl : Ordering.eq = Ordering.eq)] at r₂
      have := (r₁.trans r₂).of_eq (show _ = 0 * (3 * q + 6) + 3 * q + 4 by
        simp only [min_self, if_pos]; omega)
      have e : update (update S P (cnt uP q)) o (S o) = update S P (cnt uP q) := by
        rw [← update_of_ne (Ne.symm hPo) (cnt uP q) S, update_eq_self]
      rw [rep_zero, List.nil_append, e]
      exact this
  | succ gap ih =>
      intro v S hP hQ h1 h2
      have r₁ := decr_run_cnt hdec v (show S P = cnt uP (q + gap + 1 + 1) by rw [hP]; rfl)
      have r₂ := cmp_run hcmp hr hrB hPQ hP1 hP2 hQ1 hQ2 h12 (q + gap + 1) q (Flag.tag true)
        (update S P (cnt uP (q + gap + 1))) (by rw [update_self])
        (by rw [update_of_ne (Ne.symm hPQ), hQ])
        (by rw [update_of_ne (Ne.symm hP1), h1]) (by rw [update_of_ne (Ne.symm hP2), h2])
      rw [hout (compare (q + gap + 1) q), Nat.compare_eq_gt.2 (by omega),
        if_neg (show Ordering.gt ≠ Ordering.eq by decide)] at r₂
      have r₃ := emitR_run hemit (Flag.tag false) (update S P (cnt uP (q + gap + 1)))
      set S₂ := update (update S P (cnt uP (q + gap + 1))) o
        (ys ++ update S P (cnt uP (q + gap + 1)) o) with hS₂
      have r₄ := ih (Flag.tag false) S₂ (by rw [hS₂, update_of_ne hPo, update_self])
        (by rw [hS₂, update_of_ne hQo, update_of_ne (Ne.symm hPQ), hQ])
        (by rw [hS₂, update_of_ne h1o, update_of_ne (Ne.symm hP1), h1])
        (by rw [hS₂, update_of_ne h2o, update_of_ne (Ne.symm hP2), h2])
      have hfin : update (update S₂ P (cnt uP q)) o (rep ys gap ++ S₂ o) =
          update (update S P (cnt uP q)) o (rep ys (gap + 1) ++ S o) := by
        funext j
        by_cases hjo : j = o
        · subst hjo
          rw [update_self, update_self, hS₂, update_self, update_of_ne (Ne.symm hPo), rep_succ',
            List.append_assoc]
        rw [update_of_ne hjo, update_of_ne hjo]
        by_cases hjP : j = P
        · subst hjP; rw [update_self, update_self]
        rw [update_of_ne hjP, update_of_ne hjP, hS₂, update_of_ne hjo, update_of_ne hjP]
      rw [hfin] at r₄
      refine (r₁.trans (r₂.trans (r₃.trans r₄))).of_eq ?_
      have : min (q + gap + 1) q = q := by omega
      rw [this, if_neg (show ¬(q + gap + 1 = q) by omega)]
      have := Nat.add_one_mul gap (3 * q + 6)
      omega

end Gap

/-! ### Runs of unspecified length, and for-loops with data-dependent bodies -/

section Reach

variable {M : Λ → TM2.Stmt Γ Λ σ}

/-- **Reachability for a TM2 machine.** For a TM2 machine $M$ and configurations $c$ and $d$, $d$
is reachable from $c$ when there is some $n \in \mathbb{N}$ such that $M$ runs from $c$ to $d$
in exactly $n$ steps. -/
def Reach (M : Λ → TM2.Stmt Γ Λ σ) (c d : TM2.Cfg Γ Λ σ) : Prop := ∃ n, Run M n c d

theorem Run.reach {n : ℕ} {c d : TM2.Cfg Γ Λ σ} (h : Run M n c d) : Reach M c d := ⟨n, h⟩

theorem Reach.refl (c : TM2.Cfg Γ Λ σ) : Reach M c c := ⟨0, Run.zero c⟩

theorem Reach.of_eq {c d : TM2.Cfg Γ Λ σ} (h : c = d) : Reach M c d := h ▸ Reach.refl c

theorem Reach.trans {c d e : TM2.Cfg Γ Λ σ} (h₁ : Reach M c d) (h₂ : Reach M d e) :
    Reach M c e := by
  obtain ⟨n, h₁⟩ := h₁; obtain ⟨m, h₂⟩ := h₂; exact ⟨n + m, h₁.trans h₂⟩

variable [Flag σ]

/-- **A for loop over a counter reaches its exit.** Let $M$ be a multi-stack machine whose states
carry a flag bit, with $\mathrm{tag}(\beta)$ the state storing the bit $\beta$; write $(\ell, v, S)$
for the configuration at label $\ell$ with state $v$ and stack contents $S$, and $u^m$ for a stack
holding exactly $m$ copies of the symbol $u$. Let $c \ne c'$ be stacks with a symbol $u$ of stack
$c$ and a symbol $u'$ of stack $c'$, and let $h, b, r, e$ be labels such that at $h$ the machine
runs the loop head on $c$ with index stack $c'$ (pop $c$; if a symbol was popped, push $u'$ onto
$c'$ and go to $b$, otherwise go to $r$), and at $r$ it runs the transfer that drains $c'$, pushing
one $u$ onto $c$ per popped symbol, and then goes to $e$. Let $n \in \mathbb{N}$, and let $P(i, S)$
be a predicate such that $P(i, S)$ implies $P(i, S')$ whenever $S$ and $S'$ agree on every stack
other than $c$ and $c'$. Assume that for every $i < n$ and all stack contents $S$ with $S_c =
u^{n-1-i}$, $S_{c'} = u'^{\,i+1}$ and $P(i, S)$, there are a state $v'$ and stack contents $S'$ such
that $M$ goes from $(b, \mathrm{tag}(\mathrm{true}), S)$ to $(h, v', S')$ in finitely many steps,
with $S'_c = S_c$, $S'_{c'} = S_{c'}$ and $P(i + 1, S')$. Then for every state $v$ and all stack
contents $S$ with $S_c = u^n$, $S_{c'}$ empty and $P(0, S)$, there are stack contents $S'$ such that
$M$ goes from $(h, v, S)$ to $(e, \mathrm{tag}(\mathrm{false}), S')$ in finitely many steps, with
$S'_c = u^n$, $S'_{c'}$ empty and $P(n, S')$. -/
theorem forLoop_reach {c cd : K} {uc : Γ c} {ucd : Γ cd} {head body rest next : Λ}
    (hHead : M head = forHead c cd ucd body rest)
    (hRest : M rest = xfer cd [⟨c, uc⟩] rest next) (hc : c ≠ cd) (n : ℕ)
    (P : ℕ → (∀ k, List (Γ k)) → Prop)
    (hP : ∀ i S S', (∀ k, k ≠ c → k ≠ cd → S' k = S k) → P i S → P i S')
    (hbody : ∀ i < n, ∀ S : ∀ k, List (Γ k), S c = cnt uc (n - 1 - i) → S cd = cnt ucd (i + 1) →
      P i S → ∃ (v' : σ) (S' : ∀ k, List (Γ k)),
        Reach M ⟨some body, Flag.tag true, S⟩ ⟨some head, v', S'⟩ ∧
        S' c = S c ∧ S' cd = S cd ∧ P (i + 1) S')
    (v : σ) (S : ∀ k, List (Γ k)) (hSc : S c = cnt uc n) (hScd : S cd = []) (h0 : P 0 S) :
    ∃ S' : ∀ k, List (Γ k),
      Reach M ⟨some head, v, S⟩ ⟨some next, Flag.tag false, S'⟩ ∧
      S' c = cnt uc n ∧ S' cd = [] ∧ P n S' :=
  -- `Reach` ignores the step count, so any `cost` will do
  forLoop_of_rel (fun _ => Reach M) Run.reach Reach.trans hHead hRest hc n P hP (fun _ => 0)
    hbody v S hSc hScd h0

end Reach

/-! ### Runs with an upper bound on their length (time bounds) -/

section Bound

variable {M : Λ → TM2.Stmt Γ Λ σ}

/-- **Runs within a step budget.** For a TM2 machine $M$, a bound $B \in \mathbb{N}$ and
configurations $c$ and $d$, $M$ runs from $c$ to $d$ within $B$ steps when there is some
$n \le B$ such that $M$ runs from $c$ to $d$ in exactly $n$ steps. -/
def RunLe (M : Λ → TM2.Stmt Γ Λ σ) (B : ℕ) (c d : TM2.Cfg Γ Λ σ) : Prop :=
  ∃ n, n ≤ B ∧ Run M n c d

/-- **Budgeted run.** For a machine $M$, numbers $K, X \in \mathbb{N}$ and configurations $c$ and
$d$, the budgeted run from $c$ to $d$ with $K$ steps already spent and budget $X$ holds when there
is an $n \in \mathbb{N}$ with $K + n \le X$ such that $n$ steps of $M$ lead from $c$ to $d$.

It is used for goal-directed chaining of runs: the chaining lemmas only increase $K$. -/
def Bud (M : Λ → TM2.Stmt Γ Λ σ) (K X : ℕ) (c d : TM2.Cfg Γ Λ σ) : Prop :=
  ∃ n, K + n ≤ X ∧ Run M n c d

theorem Run.le {n B : ℕ} {c d : TM2.Cfg Γ Λ σ} (h : Run M n c d) (hn : n ≤ B) :
    RunLe M B c d := ⟨n, hn, h⟩

theorem RunLe.reach {B : ℕ} {c d : TM2.Cfg Γ Λ σ} (h : RunLe M B c d) : Reach M c d :=
  let ⟨n, _, h⟩ := h; ⟨n, h⟩

theorem RunLe.mono {B B' : ℕ} {c d : TM2.Cfg Γ Λ σ} (h : RunLe M B c d) (hB : B ≤ B') :
    RunLe M B' c d :=
  let ⟨n, hn, h⟩ := h; ⟨n, hn.trans hB, h⟩

theorem RunLe.refl (B : ℕ) (c : TM2.Cfg Γ Λ σ) : RunLe M B c c := ⟨0, Nat.zero_le _, Run.zero c⟩

theorem RunLe.trans {a b : ℕ} {c d e : TM2.Cfg Γ Λ σ} (h₁ : RunLe M a c d)
    (h₂ : RunLe M b d e) : RunLe M (a + b) c e := by
  obtain ⟨n, hn, h₁⟩ := h₁; obtain ⟨m, hm, h₂⟩ := h₂; exact ⟨n + m, by omega, h₁.trans h₂⟩

theorem Bud.start {X : ℕ} {c d : TM2.Cfg Γ Λ σ} (h : Bud M 0 X c d) : RunLe M X c d := by
  obtain ⟨n, hn, h⟩ := h; exact ⟨n, by omega, h⟩

theorem Run.bud {a K X : ℕ} {c d e : TM2.Cfg Γ Λ σ} (h₁ : Run M a c d)
    (h₂ : Bud M (K + a) X d e) : Bud M K X c e := by
  obtain ⟨n, hn, h₂⟩ := h₂; exact ⟨a + n, by omega, h₁.trans h₂⟩

theorem RunLe.bud {a K X : ℕ} {c d e : TM2.Cfg Γ Λ σ} (h₁ : RunLe M a c d)
    (h₂ : Bud M (K + a) X d e) : Bud M K X c e := by
  obtain ⟨m, hm, h₁⟩ := h₁; obtain ⟨n, hn, h₂⟩ := h₂; exact ⟨m + n, by omega, h₁.trans h₂⟩

theorem Bud.fin {K X : ℕ} {c d : TM2.Cfg Γ Λ σ} (hK : K ≤ X) (h : c = d) : Bud M K X c d :=
  h ▸ ⟨0, by omega, Run.zero c⟩

variable [Flag σ]

/-- **Time bound for a for loop over a counter.** Let $M$ be a multi-stack machine whose states
carry a flag bit, with $\mathrm{tag}(\beta)$ the state storing the bit $\beta$; write $(\ell, v, S)$
for the configuration at label $\ell$ with state $v$ and stack contents $S$, and $u^m$ for a stack
holding exactly $m$ copies of the symbol $u$. Let $c \ne c'$ be stacks with a symbol $u$ of stack
$c$ and a symbol $u'$ of stack $c'$, and let $h, b, r, e$ be labels such that at $h$ the machine
runs the loop head on $c$ with index stack $c'$ (pop $c$; if a symbol was popped, push $u'$ onto
$c'$ and go to $b$, otherwise go to $r$), and at $r$ it runs the transfer that drains $c'$, pushing
one $u$ onto $c$ per popped symbol, and then goes to $e$. Let $n \in \mathbb{N}$, let $B \in
\mathbb{N}$, and let $P(i, S)$ be a predicate such that $P(i, S)$ implies $P(i, S')$ whenever $S$
and $S'$ agree on every stack other than $c$ and $c'$. Assume that for every $i < n$ and all stack
contents $S$ with $S_c = u^{n-1-i}$, $S_{c'} = u'^{\,i+1}$ and $P(i, S)$, there are a state $v'$ and
stack contents $S'$ such that $M$ goes from $(b, \mathrm{tag}(\mathrm{true}), S)$ to $(h, v', S')$
in at most $B$ steps, with $S'_c = S_c$, $S'_{c'} = S_{c'}$ and $P(i + 1, S')$. Then for every state
$v$ and all stack contents $S$ with $S_c = u^n$, $S_{c'}$ empty and $P(0, S)$, there are stack
contents $S'$ such that $M$ goes from $(h, v, S)$ to $(e, \mathrm{tag}(\mathrm{false}), S')$ in at
most $n(B + 1) + n + 2$ steps, with $S'_c = u^n$, $S'_{c'}$ empty and $P(n, S')$. -/
theorem forLoop_le {c cd : K} {uc : Γ c} {ucd : Γ cd} {head body rest next : Λ}
    (hHead : M head = forHead c cd ucd body rest)
    (hRest : M rest = xfer cd [⟨c, uc⟩] rest next) (hc : c ≠ cd) (n B : ℕ)
    (P : ℕ → (∀ k, List (Γ k)) → Prop)
    (hP : ∀ i S S', (∀ k, k ≠ c → k ≠ cd → S' k = S k) → P i S → P i S')
    (hbody : ∀ i < n, ∀ S : ∀ k, List (Γ k), S c = cnt uc (n - 1 - i) → S cd = cnt ucd (i + 1) →
      P i S → ∃ (v' : σ) (S' : ∀ k, List (Γ k)),
        RunLe M B ⟨some body, Flag.tag true, S⟩ ⟨some head, v', S'⟩ ∧
        S' c = S c ∧ S' cd = S cd ∧ P (i + 1) S')
    (v : σ) (S : ∀ k, List (Γ k)) (hSc : S c = cnt uc n) (hScd : S cd = []) (h0 : P 0 S) :
    ∃ S' : ∀ k, List (Γ k),
      RunLe M (n * (B + 1) + n + 2) ⟨some head, v, S⟩ ⟨some next, Flag.tag false, S'⟩ ∧
      S' c = cnt uc n ∧ S' cd = [] ∧ P n S' := by
  -- with every body run bounded by `B`, the bound is `∑_{i < n} (B + 1) = n * (B + 1)`
  simpa only [sumFrom_const] using
    forLoop_of_rel (RunLe M) (fun h => h.le le_rfl) RunLe.trans hHead hRest hc n P hP
      (fun _ => B) hbody v S hSc hScd h0

end Bound

end MetaMathlibExt.TM2Program

/- END PORT SOURCE library/MathlibExt/Computability/TuringMachine/Program.lean -/

/- BEGIN PORT SOURCE library/MathlibExt/Computability/TuringMachine/BitOps.lean SHA256 bb04fc41c8963aa7faa086bf405577a543e1bcbd0741dbe5ddb976f23633ca75
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# Bit-string primitives for `TM2` programs

Building blocks for machines that manipulate binary strings stored on stacks, in the style of
`MetaMathlibExt.TM2Program`: each primitive is a statement schema occupying one label, with an
**exact** step count.

A stack `k` holds a *bit block* followed by a rest: a decoder `d : Γ k → Option Bool` reads a
symbol as a bit (`some b`) or as a marker (`none`), and the block is the maximal prefix of bit
symbols. A block ends at the first marker or at the bottom of the stack.

* `moveB a b d g`: pop the bit block of `a` and push it onto `b`, re-encoded by `g` (so it comes
  out reversed); one step per bit plus one (`moveB_run`).
* `cmpB a b da db ea eb`: compare the bit blocks of `a` and `b` without popping a mismatch:
  matching leading bits are moved to the scratch stacks `ta`, `tb`; the run ends at `eqL` if the
  two blocks are equal and at `neL` otherwise, one step per common leading bit plus one
  (`cmpB_run`, which also states that the moved prefix is the longest common one).
* `moveB_restore`: moving a scratch stack back with `moveB` restores the compared stack exactly,
  provided the scratch stack's old contents end a block (empty or a marker on top), the scratch
  decoder reads back what `cmpB` pushed, and the re-encoding gives back the original symbols.

These are the comparison primitives a `TM2` SAT verifier on binary variable names needs (look up
a variable name in a table of names); the state needs only the one bit of `TM2Program.Flag`.
-/

section

namespace MetaMathlibExt.TM2Program

open Turing Function

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- **Bit test for the top of a stack.** Let $d$ be a decoder that reads each symbol either as a
bit or as a marker. For an optional symbol $o$ (the top of a stack, absent when the stack is
empty), the test is true when $o$ is a symbol that $d$ reads as a bit, and false when $o$ is
absent or $d$ reads it as a marker. -/
def isBit {α : Type} (d : α → Option Bool) (o : Option α) : Bool := (o.bind d).isSome

/-- **Bit on top of a stack.** Let $d$ be a decoder that reads each symbol either as a bit or as
a marker. For an optional symbol $o$ (the top of a stack, absent when the stack is empty), the
bit of $o$ under $d$ is $x$ when $o$ is a symbol that $d$ reads as the bit $x$, and false when $o$
is absent or $d$ reads it as a marker. -/
def bitOf {α : Type} (d : α → Option Bool) (o : Option α) : Bool := (o.bind d).getD false

/-- **Bit blocks.** Let $d$ be a decoder that reads each symbol either as a bit or as a marker. A
list of symbols $s_1, \dots, s_n$ is the bit block of a bit string $p$ under $d$ when $p$ has the
same length $n$ and, for each $i$, $d$ reads $s_i$ as the $i$-th bit of $p$. -/
def IsBitBlock {α : Type} (d : α → Option Bool) (xs : List α) (p : List Bool) : Prop :=
  xs.map d = p.map some

/-- **End of a bit block.** Let $d$ be a decoder that reads each symbol either as a bit or as a
marker. A list of symbols $A$ (the rest of a stack below a block) ends a bit block under $d$ when
$A$ is empty or $d$ reads its first symbol as a marker. -/
def EndsBitBlock {α : Type} (d : α → Option Bool) (A : List α) : Prop := A.head?.bind d = none

theorem IsBitBlock.nil_left {α : Type} {d : α → Option Bool} {p : List Bool}
    (h : IsBitBlock d [] p) : p = [] := by
  cases p with
  | nil => rfl
  | cons _ _ => simp [IsBitBlock] at h

theorem IsBitBlock.cons_left {α : Type} {d : α → Option Bool} {x : α} {xs : List α}
    {p : List Bool} (h : IsBitBlock d (x :: xs) p) :
    ∃ b p', p = b :: p' ∧ d x = some b ∧ IsBitBlock d xs p' := by
  cases p with
  | nil => simp [IsBitBlock] at h
  | cons b p' =>
      simp only [IsBitBlock, List.map_cons, List.cons.injEq] at h
      exact ⟨b, p', rfl, h.1, h.2⟩

theorem IsBitBlock.length_eq {α : Type} {d : α → Option Bool} {xs : List α} {p : List Bool}
    (h : IsBitBlock d xs p) : xs.length = p.length := by
  simpa using congrArg List.length h

/-- Any bit block of the empty bit string is the empty list of symbols. -/
private theorem IsBitBlock.nil_right {α : Type} {d : α → Option Bool} {xs : List α}
    (h : IsBitBlock d xs []) : xs = [] :=
  List.eq_nil_of_map_eq_nil (show xs.map d = [] from h)

/-- For a decoder `d : α → Option Bool`, a bit `b`, and a bit string `p`, every bit block of
`b :: p` under `d` consists of a symbol decoded as `b`, followed by a bit block of `p` under
`d`. -/
private theorem IsBitBlock.cons_right {α : Type} {d : α → Option Bool} {xs : List α} {b : Bool}
    {p : List Bool} (h : IsBitBlock d xs (b :: p)) :
    ∃ x xs', xs = x :: xs' ∧ d x = some b ∧ IsBitBlock d xs' p :=
  List.map_eq_cons_iff.mp (show xs.map d = some b :: p.map some from h)

variable [Flag σ] {M : Λ → TM2.Stmt Γ Λ σ}

/-! ### Moving a bit block -/

section Move

/-- **Bit-moving loop.** For stacks $a$ and $b$, a decoder $d$ reading each symbol of $a$ as a bit
or a marker, an encoder $g$ from bits to symbols of $b$, and labels $\mathit{self}$ and
$\mathit{next}$, the bit-moving loop from $a$ to $b$ is the statement that looks at the top of
$a$: if it is a symbol that $d$ reads as a bit $x$, it pops it, pushes $g(x)$ onto $b$ and goes to
$\mathit{self}$; if it is a marker or $a$ is empty, it goes to $\mathit{next}$. It overwrites the
state with a flag bit, used as scratch. -/
def moveB (a b : K) (d : Γ a → Option Bool) (g : Bool → Γ b) (self next : Λ) :
    TM2.Stmt Γ Λ σ :=
  .peek a (fun _ o => Flag.tag (isBit d o))
    (.branch Flag.untag
      (.pop a (fun _ o => Flag.tag (bitOf d o))
        (.branch Flag.untag
          (.push b (fun _ => g true) (.goto fun _ => self))
          (.push b (fun _ => g false) (.goto fun _ => self))))
      (.goto fun _ => next))

/-- **Running the bit-moving loop.** Let $a \ne b$ be stacks of a program $M$ whose state carries
a flag bit, $d$ a decoder reading each symbol of $a$ as a bit or a marker, $g$ an encoder from bits
to symbols of $b$, and $\mathit{self}$, $\mathit{next}$ labels such that $M$ runs at
$\mathit{self}$ the bit-moving loop from $a$ to $b$ with decoder $d$ and encoder $g$, looping at
$\mathit{self}$ and exiting to $\mathit{next}$. Let $p = p_1 \cdots p_n$ be a bit list and $S$
stack contents in which $a$ holds a bit block for $p$ under $d$ followed by a rest $A$ that ends a
bit block under $d$. Then for every state $v$ there are a state $v'$ and stack contents $S'$ such
that $M$ runs in exactly $n + 1$ steps from label $\mathit{self}$, state $v$ and stacks $S$ to
label $\mathit{next}$, state $v'$ and stacks $S'$, where $S'(a) = A$, $S'(b)$ is
$g(p_n), \dots, g(p_1)$ (top first) followed by $S(b)$, and $S'(k) = S(k)$ for every other stack
$k$. -/
theorem moveB_run {self next : Λ} {a b : K} {d : Γ a → Option Bool} {g : Bool → Γ b}
    (hp : M self = moveB a b d g self next) (hab : a ≠ b) :
    ∀ (p : List Bool) (xs A : List (Γ a)) (v : σ) (S : ∀ k, List (Γ k)),
      S a = xs ++ A → IsBitBlock d xs p → EndsBitBlock d A →
      ∃ v' S', Run M (p.length + 1) ⟨some self, v, S⟩ ⟨some next, v', S'⟩ ∧
        S' a = A ∧ S' b = (p.map g).reverse ++ S b ∧ ∀ k, k ≠ a → k ≠ b → S' k = S k := by
  intro p
  induction p with
  | nil =>
      intro xs A v S hS hxs hA
      obtain rfl := hxs.nil_right
      refine ⟨Flag.tag false, S, Run.single ?_, by simpa using hS, by simp, fun _ _ _ => rfl⟩
      have h2 : isBit d (S a).head? = false := by
        simp only [isBit, hS, List.nil_append]
        simpa [EndsBitBlock] using hA
      simp only [hp, moveB, TM2.stepAux, h2, Flag.untag_tag, Bool.cond_false]
  | cons bit p ih =>
      intro xs A v S hS hxs hA
      obtain ⟨x, xs, rfl, hdx, hxs'⟩ := hxs.cons_right
      set S₁ := update (update S a (xs ++ A)) b (g bit :: S b) with hS₁
      have h₁ : S₁ a = xs ++ A := by
        rw [hS₁, update_of_ne hab, update_self]
      obtain ⟨v', S', hrun, ha', hb', hk'⟩ := ih xs A (Flag.tag bit) S₁ h₁ hxs' hA
      have hstep : TM2.step M ⟨some self, v, S⟩ = some ⟨some self, Flag.tag bit, S₁⟩ := by
        have hh : (S a).head? = some x := by simp [hS]
        have hb : isBit d (some x) = true := by simp [isBit, hdx]
        have hv : bitOf d (some x) = bit := by simp [bitOf, hdx]
        have ht : (S a).tail = xs ++ A := by simp [hS]
        cases bit <;>
          simp [TM2.step, hp, moveB, TM2.stepAux, hh, hb, hv, ht, hS₁, update_of_ne hab.symm]
      refine ⟨v', S', Run.head hstep hrun, ha', ?_, fun k hka hkb => ?_⟩
      · rw [hb', hS₁, update_self]; simp
      · rw [hk' k hka hkb, hS₁, update_of_ne hkb, update_of_ne hka]

end Move

/-! ### Comparing two bit blocks -/

section Compare

/-- **Bit-block comparison statement.** Let $a$ and $b$ be stacks with decoders $d_a$ and $d_b$
that read each symbol either as a bit or as a marker, let $t_a$ and $t_b$ be scratch stacks with
bit encoders $e_a$ and $e_b$, and let $\ell$, $\ell_=$ and $\ell_{\ne}$ be labels. The comparison
statement with loop label $\ell$ performs one round of comparison: if the tops of $a$ and $b$ are
the same bit $x$, it pops both, pushes $e_a(x)$ onto $t_a$ and $e_b(x)$ onto $t_b$, and goes to
$\ell$. Otherwise it changes no stack: it goes to $\ell_=$ if neither top is a bit (each of $a$
and $b$ is empty or has a marker on top), and to $\ell_{\ne}$ if the tops are different bits or
exactly one of them is a bit. It records its tests in the one-bit flag of the machine state. -/
def cmpB (a b ta tb : K) (da : Γ a → Option Bool) (db : Γ b → Option Bool)
    (ea : Bool → Γ ta) (eb : Bool → Γ tb) (self eqL neL : Λ) : TM2.Stmt Γ Λ σ :=
  .peek a (fun _ o => Flag.tag (isBit da o))
    (.branch Flag.untag
      (.peek a (fun _ o => Flag.tag (bitOf da o))
        (.branch Flag.untag
          (.peek b (fun _ o => Flag.tag (decide (o.bind db = some true)))
            (.branch Flag.untag
              (.pop a (fun s _ => s) (.pop b (fun s _ => s)
                (.push ta (fun _ => ea true) (.push tb (fun _ => eb true)
                  (.goto fun _ => self)))))
              (.goto fun _ => neL)))
          (.peek b (fun _ o => Flag.tag (decide (o.bind db = some false)))
            (.branch Flag.untag
              (.pop a (fun s _ => s) (.pop b (fun s _ => s)
                (.push ta (fun _ => ea false) (.push tb (fun _ => eb false)
                  (.goto fun _ => self)))))
              (.goto fun _ => neL)))))
      (.peek b (fun _ o => Flag.tag (isBit db o))
        (.branch Flag.untag (.goto fun _ => neL) (.goto fun _ => eqL))))

variable {a b ta tb : K} {da : Γ a → Option Bool} {db : Γ b → Option Bool}
  {ea : Bool → Γ ta} {eb : Bool → Γ tb} {self eqL neL : Λ}

/-- **Four pairwise distinct stacks.** Four stack indices $a$, $b$, $t_a$, $t_b$ are pairwise
distinct: $a \ne b$, $a \ne t_a$, $a \ne t_b$, $b \ne t_a$, $b \ne t_b$ and $t_a \ne t_b$.

These are the two compared stacks and the two scratch stacks of the bit-block comparison. -/
structure Distinct4 (a b ta tb : K) : Prop where
  /-- The compared stacks differ. -/
  ab : a ≠ b
  /-- `a` is not the first scratch stack. -/
  ata : a ≠ ta
  /-- `a` is not the second scratch stack. -/
  atb : a ≠ tb
  /-- `b` is not the first scratch stack. -/
  bta : b ≠ ta
  /-- `b` is not the second scratch stack. -/
  btb : b ≠ tb
  /-- The scratch stacks differ. -/
  tatb : ta ≠ tb

/-- **Comparison pops a common prefix.** Suppose the program has at label $\ell$ the bit-block
comparison statement of stacks $a$ and $b$ (decoders $d_a$, $d_b$) with scratch stacks $t_a$ and
$t_b$ (encoders $e_a$, $e_b$) and loop label $\ell$, and that $a$, $b$, $t_a$, $t_b$ are pairwise
distinct. Let $p = p_1 \dots p_n$ be a bit string, and take a configuration at label $\ell$, with
any state, in which stack $a$ holds a list $X$ on top of $A$ and stack $b$ holds a list $Y$ on
top of $B$, where $X$ is the bit block $p$ under $d_a$ and $Y$ is the bit block $p$ under $d_b$.
Then in exactly $n$ steps the program reaches a configuration at label $\ell$, with some state,
in which stack $a$ is $A$, stack $b$ is $B$, stack $t_a$ holds $e_a(p_n), \dots, e_a(p_1)$ on top
of its old contents, stack $t_b$ holds $e_b(p_n), \dots, e_b(p_1)$ on top of its old contents,
and every other stack is unchanged. -/
theorem cmpB_prefix (hp : M self = cmpB a b ta tb da db ea eb self eqL neL)
    (hd : Distinct4 a b ta tb) :
    ∀ (p : List Bool) (xs A : List (Γ a)) (ys B : List (Γ b)) (v : σ) (S : ∀ k, List (Γ k)),
      S a = xs ++ A → S b = ys ++ B → IsBitBlock da xs p → IsBitBlock db ys p →
      ∃ v' S', Run M p.length ⟨some self, v, S⟩ ⟨some self, v', S'⟩ ∧
        S' a = A ∧ S' b = B ∧ S' ta = (p.map ea).reverse ++ S ta ∧
        S' tb = (p.map eb).reverse ++ S tb ∧
        ∀ k, k ≠ a → k ≠ b → k ≠ ta → k ≠ tb → S' k = S k := by
  intro p
  induction p with
  | nil =>
      intro xs A ys B v S hSa hSb hxs hys
      obtain rfl := hxs.nil_right
      obtain rfl := hys.nil_right
      exact ⟨v, S, Run.zero _, by simpa using hSa, by simpa using hSb, by simp, by simp,
        fun _ _ _ _ _ => rfl⟩
  | cons bit p ih =>
      intro xs A ys B v S hSa hSb hxs hys
      obtain ⟨x, xs, rfl, hdx, hxs'⟩ := hxs.cons_right
      obtain ⟨y, ys, rfl, hdy, hys'⟩ := hys.cons_right
      set S₁ := update (update (update (update S a (xs ++ A)) b (ys ++ B)) ta
        (ea bit :: S ta)) tb (eb bit :: S tb) with hS₁
      have h₁a : S₁ a = xs ++ A := by
        simp [hS₁, update_of_ne hd.atb, update_of_ne hd.ata, update_of_ne hd.ab]
      have h₁b : S₁ b = ys ++ B := by
        simp [hS₁, update_of_ne hd.btb, update_of_ne hd.bta]
      obtain ⟨v', S', hrun, ha', hb', hta', htb', hk'⟩ :=
        ih xs A ys B (Flag.tag true) S₁ h₁a h₁b hxs' hys'
      have hstep : TM2.step M ⟨some self, v, S⟩ = some ⟨some self, Flag.tag true, S₁⟩ := by
        have hha : (S a).head? = some x := by simp [hSa]
        have hhb : (S b).head? = some y := by simp [hSb]
        have hta : (S a).tail = xs ++ A := by simp [hSa]
        have htb : (S b).tail = ys ++ B := by simp [hSb]
        have hb : isBit da (some x) = true := by simp [isBit, hdx]
        have hv : bitOf da (some x) = bit := by simp [bitOf, hdx]
        cases bit <;>
          simp [TM2.step, hp, cmpB, TM2.stepAux, hha, hhb, hta, htb, hb, hv, hdy, hS₁,
            update_of_ne hd.ab.symm, update_of_ne hd.bta.symm, update_of_ne hd.btb.symm,
            update_of_ne hd.tatb.symm, update_of_ne hd.ata.symm, update_of_ne hd.atb.symm]
      refine ⟨v', S', Run.head hstep hrun, ha', hb', ?_, ?_, fun k h1 h2 h3 h4 => ?_⟩
      · rw [hta', hS₁, update_of_ne hd.tatb, update_self]; simp
      · rw [htb', hS₁, update_self]; simp
      · rw [hk' k h1 h2 h3 h4, hS₁, update_of_ne h4, update_of_ne h3, update_of_ne h2,
          update_of_ne h1]

/-- **Deciding step of the comparison.** Suppose the program has at label $\ell$ the bit-block
comparison statement of stacks $a$ and $b$ (decoders $d_a$, $d_b$; scratch stacks arbitrary) with
loop label $\ell$, equality label $\ell_=$ and mismatch label $\ell_{\ne}$. From a configuration
at label $\ell$, with any state, in which the tops of $a$ and $b$ are not the same bit, the
program takes one step to a configuration with the same stacks and some state, at label $\ell_=$
if neither top is a bit (each of $a$ and $b$ is empty or has a marker on top) and at label
$\ell_{\ne}$ otherwise. -/
theorem cmpB_last (hp : M self = cmpB a b ta tb da db ea eb self eqL neL) (v : σ)
    (S : ∀ k, List (Γ k))
    (h : ¬ ∃ c, (S a).head?.bind da = some c ∧ (S b).head?.bind db = some c) :
    ∃ v', Run M 1 ⟨some self, v, S⟩
      ⟨some (if (S a).head?.bind da = none ∧ (S b).head?.bind db = none then eqL else neL),
        v', S⟩ := by
  cases ha : (S a).head?.bind da with
  | none =>
      cases hb : (S b).head?.bind db with
      | none =>
          refine ⟨Flag.tag false, Run.single ?_⟩
          simp [cmpB, hp, TM2.stepAux, isBit, ha, hb]
      | some c =>
          refine ⟨Flag.tag true, Run.single ?_⟩
          simp [cmpB, hp, TM2.stepAux, isBit, ha, hb]
  | some c =>
      have hb : (S b).head?.bind db ≠ some c := fun hb => h ⟨c, ha, hb⟩
      refine ⟨Flag.tag false, Run.single ?_⟩
      cases c <;> simp [cmpB, hp, TM2.stepAux, isBit, bitOf, ha, hb]

/-- **Correctness of the bit-block comparison.** Suppose the program has at label $\ell$ the
bit-block comparison statement of stacks $a$ and $b$ (decoders $d_a$, $d_b$) with scratch stacks
$t_a$ and $t_b$ (encoders $e_a$, $e_b$), loop label $\ell$, equality label $\ell_=$ and mismatch
label $\ell_{\ne}$, and that $a$, $b$, $t_a$, $t_b$ are pairwise distinct. Let $u$ and $w$ be bit
strings, and take a configuration at label $\ell$, with any state, in which stack $a$ holds a
list $X$ on top of $A$ and stack $b$ holds a list $Y$ on top of $B$, where $X$ is the bit block
$u$ under $d_a$, $Y$ is the bit block $w$ under $d_b$, $A$ ends a bit block under $d_a$ and $B$
ends a bit block under $d_b$. Then there is a common prefix $c = c_1 \dots c_m$ of $u$ and $w$,
after which $u$ and $w$ do not continue with the same bit, such that in exactly $m + 1$ steps the
program reaches a configuration, with some state, at label $\ell_=$ if $u = w$ and at label
$\ell_{\ne}$ otherwise, in which stack $a$ holds $X$ without its first $m$ symbols on top of $A$,
stack $b$ holds $Y$ without its first $m$ symbols on top of $B$, stack $t_a$ holds
$e_a(c_m), \dots, e_a(c_1)$ on top of its old contents, stack $t_b$ holds
$e_b(c_m), \dots, e_b(c_1)$ on top of its old contents, and every other stack is unchanged. -/
theorem cmpB_run (hp : M self = cmpB a b ta tb da db ea eb self eqL neL)
    (hd : Distinct4 a b ta tb) :
    ∀ (u w : List Bool) (xs A : List (Γ a)) (ys B : List (Γ b)) (v : σ) (S : ∀ k, List (Γ k)),
      S a = xs ++ A → S b = ys ++ B → IsBitBlock da xs u → IsBitBlock db ys w → EndsBitBlock da A →
      EndsBitBlock db B →
      ∃ (c : List Bool) (v' : σ) (S' : ∀ k, List (Γ k)), c <+: u ∧ c <+: w ∧
        (∀ bit, (u.drop c.length).head? = some bit → (w.drop c.length).head? ≠ some bit) ∧
        Run M (c.length + 1) ⟨some self, v, S⟩ ⟨some (if u = w then eqL else neL), v', S'⟩ ∧
        S' a = xs.drop c.length ++ A ∧ S' b = ys.drop c.length ++ B ∧
        S' ta = (c.map ea).reverse ++ S ta ∧ S' tb = (c.map eb).reverse ++ S tb ∧
        ∀ k, k ≠ a → k ≠ b → k ≠ ta → k ≠ tb → S' k = S k := by
  intro u
  induction u with
  | nil =>
      intro w xs A ys B v S hSa hSb hxs hys hA hB
      obtain rfl := hxs.nil_right
      have ha : (S a).head?.bind da = none := by rw [hSa, List.nil_append]; exact hA
      cases w with
      | nil =>
          obtain rfl := hys.nil_right
          have hb : (S b).head?.bind db = none := by rw [hSb, List.nil_append]; exact hB
          obtain ⟨v', hrun⟩ := cmpB_last hp v S (by simp [ha])
          refine ⟨[], v', S, List.nil_prefix, List.nil_prefix, by simp, ?_, by simpa using hSa,
            by simpa using hSb, by simp, by simp, fun _ _ _ _ _ => rfl⟩
          simpa [ha, hb] using hrun
      | cons b₂ w =>
          obtain ⟨y, ys', rfl, hdy, -⟩ := hys.cons_right
          obtain ⟨v', hrun⟩ := cmpB_last hp v S (by simp [ha])
          refine ⟨[], v', S, List.nil_prefix, List.nil_prefix, by simp, ?_, by simpa using hSa,
            by simp [hSb], by simp, by simp, fun _ _ _ _ _ => rfl⟩
          simpa [ha, hSb, hdy] using hrun
  | cons b₁ u ih =>
      intro w xs A ys B v S hSa hSb hxs hys hA hB
      obtain ⟨x, xs, rfl, hdx, hxs'⟩ := hxs.cons_right
      have ha : (S a).head?.bind da = some b₁ := by simp [hSa, hdx]
      cases w with
      | nil =>
          obtain rfl := hys.nil_right
          have hb : (S b).head?.bind db = none := by rw [hSb, List.nil_append]; exact hB
          obtain ⟨v', hrun⟩ := cmpB_last hp v S (by simp [ha, hb])
          refine ⟨[], v', S, List.nil_prefix, List.nil_prefix, by simp, ?_, by simp [hSa],
            by simpa using hSb, by simp, by simp, fun _ _ _ _ _ => rfl⟩
          simpa [ha, hb] using hrun
      | cons b₂ w =>
          obtain ⟨y, ys, rfl, hdy, hys'⟩ := hys.cons_right
          have hb : (S b).head?.bind db = some b₂ := by simp [hSb, hdy]
          by_cases h12 : b₁ = b₂
          · subst h12
            obtain ⟨v₁, S₁, hrun₁, h1a, h1b, h1ta, h1tb, h1k⟩ :=
              cmpB_prefix hp hd [b₁] [x] (xs ++ A) [y] (ys ++ B) v S (by simp [hSa])
                (by simp [hSb]) (by simp [IsBitBlock, hdx]) (by simp [IsBitBlock, hdy])
            obtain ⟨c, v', S', hcu, hcw, hmax, hrun, h2a, h2b, h2ta, h2tb, h2k⟩ :=
              ih w xs A ys B v₁ S₁ h1a h1b hxs' hys' hA hB
            refine ⟨b₁ :: c, v', S', List.cons_prefix_cons.2 ⟨rfl, hcu⟩,
              List.cons_prefix_cons.2 ⟨rfl, hcw⟩, by simpa using hmax, ?_, by simpa using h2a,
              by simpa using h2b, ?_, ?_,
              fun k k1 k2 k3 k4 => by rw [h2k k k1 k2 k3 k4, h1k k k1 k2 k3 k4]⟩
            · have h := hrun₁.trans hrun
              simp only [List.cons.injEq, true_and]
              exact h.of_eq (by simp only [List.length_cons, List.length_nil]; omega)
            · rw [h2ta, h1ta]; simp
            · rw [h2tb, h1tb]; simp
          · obtain ⟨v', hrun⟩ := cmpB_last hp v S (by
              rintro ⟨c, hc1, hc2⟩
              rw [ha] at hc1; rw [hb] at hc2
              exact h12 ((Option.some.inj hc1).trans (Option.some.inj hc2).symm))
            refine ⟨[], v', S, List.nil_prefix, List.nil_prefix, by simpa [eq_comm] using h12, ?_,
              by simp [hSa], by simp [hSb], by simp, by simp, fun _ _ _ _ _ => rfl⟩
            simpa [ha, hb, h12] using hrun

/-- **Recovering a bit block from its bits.** Let $d$ be a decoder reading symbols as bits or
markers and $g$ an encoder from bits to symbols such that $g(b) = x$ whenever $d$ reads $x$ as the
bit $b$. If the symbol list $xs$ is a bit block for the bit list $u$ under $d$ and
$c = c_1 \cdots c_m$ is a prefix of $u$, then the first $m$ symbols of $xs$ are
$g(c_1), \dots, g(c_m)$. -/
theorem IsBitBlock.take_eq_map {α : Type} {d : α → Option Bool} {g : Bool → α}
    (hg : ∀ x b, d x = some b → g b = x) :
    ∀ {xs : List α} {u c : List Bool}, IsBitBlock d xs u → c <+: u → xs.take c.length = c.map g
  | xs, u, [], _, _ => by simp
  | [], _, _ :: _, hxs, hc => by
      rw [hxs.nil_left] at hc
      exact absurd hc (by simp)
  | x :: xs, u, b :: c, hxs, hc => by
      obtain ⟨b', u', rfl, hdx, hxs'⟩ := hxs.cons_left
      obtain ⟨rfl, hc'⟩ := List.cons_prefix_cons.1 hc
      simp [hg x b hdx, IsBitBlock.take_eq_map hg hxs' hc']

/-- **Restoring a stack after a comparison.** Let $t \ne a$ be stacks with decoders $d_t$ and
$d_a$ that read each symbol either as a bit or as a marker. Let $e_t$ be a bit encoder for $t$
that $d_t$ reads back ($d_t$ reads $e_t(x)$ as the bit $x$), and let $g_a$ be a bit encoder for
$a$ that inverts $d_a$ ($g_a(x) = s$ whenever $d_a$ reads the symbol $s$ as the bit $x$). Suppose
the program has at label $\ell$ the bit-block move statement from $t$ (decoder $d_t$) onto $a$
(re-encoding $g_a$) with loop label $\ell$ and exit label $\ell'$. Let $X$ be the bit block of a
bit string $u$ under $d_a$ and let $c = c_1 \dots c_m$ be a prefix of $u$. From a configuration
at label $\ell$, with any state, in which stack $t$ holds $e_t(c_m), \dots, e_t(c_1)$ on top of a
list $R$ that ends a bit block under $d_t$, and stack $a$ holds $X$ without its first $m$ symbols
on top of a list $A$, the program reaches in exactly $m + 1$ steps a configuration at label
$\ell'$, with some state, in which stack $t$ is $R$, stack $a$ holds $X$ on top of $A$, and every
other stack is unchanged. -/
theorem moveB_restore {t : K} {dt : Γ t → Option Bool} {et : Bool → Γ t} {ga : Bool → Γ a}
    {self' next : Λ} (hp : M self' = moveB t a dt ga self' next) (hta : t ≠ a)
    (hdt : ∀ bit, dt (et bit) = some bit) (hga : ∀ x bit, da x = some bit → ga bit = x)
    (u c : List Bool) (xs A : List (Γ a)) (R : List (Γ t)) (v : σ) (S : ∀ k, List (Γ k))
    (hxs : IsBitBlock da xs u) (hc : c <+: u) (hSt : S t = (c.map et).reverse ++ R)
    (hSa : S a = xs.drop c.length ++ A) (hR : EndsBitBlock dt R) :
    ∃ v' S', Run M (c.length + 1) ⟨some self', v, S⟩ ⟨some next, v', S'⟩ ∧
      S' t = R ∧ S' a = xs ++ A ∧ ∀ k, k ≠ t → k ≠ a → S' k = S k := by
  have hblk : IsBitBlock dt (c.map et).reverse c.reverse := by
    simp [IsBitBlock, List.map_reverse, hdt]
  obtain ⟨v', S', hrun, ht, ha, hk⟩ := moveB_run hp hta c.reverse _ R v S hSt hblk hR
  refine ⟨v', S', by simpa using hrun, ht, ?_, hk⟩
  rw [ha, hSa, List.map_reverse, List.reverse_reverse, ← hxs.take_eq_map hga hc,
    ← List.append_assoc, List.take_append_drop]

end Compare

end MetaMathlibExt.TM2Program

/- END PORT SOURCE library/MathlibExt/Computability/TuringMachine/BitOps.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Compile/Prims.lean SHA256 c8493d9de85b8d2a1652d25076cf518f87d4812fce27e3b4419a35a1f596e68d
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# Bit-stack primitives for the binary register compiler

Statements of `TM2` machines whose stacks all hold bits and whose state is one bit, each with a
run lemma:

* `move2 a b c`: pop all of `a`, pushing each bit onto both `b` and `c`;
* `drain a`: pop all of `a`;
* `scanS a o`: pop `a` until a `true` is found, and push onto `o` whether one was found;
* `readAB A B act`: pop the next bit of `A` and of `B` (`none` for an empty stack) and continue
  with `act`; with `act := trAct …` this is one step of a transducer, and `trLoop_run` runs the
  transducer to the end.

Moving a stack onto another (`TM2Program.moveB`, reversing it) is reused from
`MathlibExt.Computability.TuringMachine.BitOps`.
-/

section

namespace Cslib.Complexity.BinReg.Compile

open Turing Function MetaMathlibExt.TM2Program

/- **Bit alphabets.** Every stack holds bits. -/
abbrev BΓ (K : Type) : K → Type := fun _ => Bool

variable {K : Type} [DecidableEq K] {Λ : Type}

/-! ### Copying a stack onto two stacks -/

/- **Moving one stack onto two.** Pop the top bit of `a`, push it onto `b` and onto `c`, and go
to `self`; when `a` is empty, go to `next`. -/
def move2 (a b c : K) (self next : Λ) : TM2.Stmt (BΓ K) Λ Bool :=
  .peek a (fun _ o => o.isSome) <| .branch id
    (.pop a (fun _ o => o.getD false) <| .branch id
      (.push b (fun _ => true) <| .push c (fun _ => true) <| .goto fun _ => self)
      (.push b (fun _ => false) <| .push c (fun _ => false) <| .goto fun _ => self))
    (.goto fun _ => next)

/- **Running `move2`.** From `self` with `a` holding `p`, the machine reaches `next` in `|p| + 1`
steps with `a` empty and `p` reversed on top of `b` and of `c`, every other stack unchanged. -/
theorem move2_run {M : Λ → TM2.Stmt (BΓ K) Λ Bool} {a b c : K} {self next : Λ}
    (hM : M self = move2 a b c self next) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ (p : List Bool) (v : Bool) (S : ∀ k, List (BΓ K k)), S a = p →
      ∃ v' S', Run M (p.length + 1) ⟨some self, v, S⟩ ⟨some next, v', S'⟩ ∧ S' a = [] ∧
        S' b = p.reverse ++ S b ∧ S' c = p.reverse ++ S c ∧
        ∀ k, k ≠ a → k ≠ b → k ≠ c → S' k = S k := by
  intro p
  induction p with
  | nil =>
      intro v S hS
      refine ⟨false, S, Run.single ?_, hS, by simp, by simp, fun _ _ _ _ => rfl⟩
      simp [hM, move2, hS]
  | cons x p ih =>
      intro v S hS
      set S₁ := update (update (update S a p) b (x :: S b)) c (x :: S c) with hS₁
      obtain ⟨v', S', hr, h1, h2, h3, h4⟩ := ih x S₁ (by simp [hS₁, update_of_ne hab,
        update_of_ne hac])
      refine ⟨v', S', Run.head ?_ hr, h1, ?_, ?_, fun k k1 k2 k3 => ?_⟩
      · cases x <;> simp [TM2.step, hM, move2, hS, hS₁, update_of_ne hab.symm,
          update_of_ne hac.symm, update_of_ne hbc.symm]
      · rw [h2, hS₁, update_of_ne hbc, update_self]; simp
      · rw [h3, hS₁, update_self]; simp
      · rw [h4 k k1 k2 k3, hS₁, update_of_ne k3, update_of_ne k2, update_of_ne k1]

/-! ### Draining a stack -/

/- **Draining a stack.** Pop `a` and go to `self`; when `a` is empty, go to `next`. -/
def drain (a : K) (self next : Λ) : TM2.Stmt (BΓ K) Λ Bool :=
  .pop a (fun _ o => o.isSome) <| .branch id (.goto fun _ => self) (.goto fun _ => next)

/- **Running `drain`.** From `self` with `a` holding `p`, the machine reaches `next` in `|p| + 1`
steps with `a` empty, every other stack unchanged. -/
theorem drain_run {M : Λ → TM2.Stmt (BΓ K) Λ Bool} {a : K} {self next : Λ}
    (hM : M self = drain a self next) :
    ∀ (p : List Bool) (v : Bool) (S : ∀ k, List (BΓ K k)), S a = p →
      ∃ v' S', Run M (p.length + 1) ⟨some self, v, S⟩ ⟨some next, v', S'⟩ ∧ S' a = [] ∧
        ∀ k, k ≠ a → S' k = S k := by
  intro p
  induction p with
  | nil =>
      intro v S hS
      refine ⟨false, S, Run.single ?_, hS, fun _ _ => rfl⟩
      have hu : update S a [] = S := by rw [← hS, update_eq_self]
      simp [hM, drain, hS, hu]
  | cons x p ih =>
      intro v S hS
      obtain ⟨v', S', hr, h1, h2⟩ := ih true (update S a p) (by simp)
      refine ⟨v', S', Run.head ?_ hr, h1, fun k hk => ?_⟩
      · simp [TM2.step, hM, drain, hS]
      · rw [h2 k hk, update_of_ne hk]

/-! ### Scanning a stack for a set bit -/

/- **Scanning for a set bit.** Pop `a`: on `true` push `true` onto `o` and go to `next`, on
`false` go to `self`; when `a` is empty, push `false` onto `o` and go to `next`. -/
def scanS (a o : K) (self next : Λ) : TM2.Stmt (BΓ K) Λ Bool :=
  .peek a (fun _ o => o.isSome) <| .branch id
    (.pop a (fun _ o => o.getD false) <| .branch id
      (.push o (fun _ => true) <| .goto fun _ => next)
      (.goto fun _ => self))
    (.push o (fun _ => false) <| .goto fun _ => next)

/- **Running `scanS`.** From `self` with `a` holding `p`, the machine reaches `next` within `|p| +
1` steps with whether `p` contains `true` pushed onto `o`, every stack other than `a` and `o`
unchanged. -/
theorem scanS_run {M : Λ → TM2.Stmt (BΓ K) Λ Bool} {a o : K} {self next : Λ}
    (hM : M self = scanS a o self next) (hao : a ≠ o) :
    ∀ (p : List Bool) (v : Bool) (S : ∀ k, List (BΓ K k)), S a = p →
      ∃ v' S', RunLe M (p.length + 1) ⟨some self, v, S⟩ ⟨some next, v', S'⟩ ∧
        S' o = decide (true ∈ p) :: S o ∧ ∀ k, k ≠ a → k ≠ o → S' k = S k := by
  intro p
  induction p with
  | nil =>
      intro v S hS
      refine ⟨false, update S o (false :: S o), (Run.single ?_).le le_rfl, by simp,
        fun k _ hk => by rw [update_of_ne hk]⟩
      simp [hM, scanS, hS]
  | cons x p ih =>
      intro v S hS
      cases x with
      | true =>
          refine ⟨true, update (update S a p) o (true :: S o), (Run.single ?_).le (by simp),
            by simp, fun k k1 k2 => by rw [update_of_ne k2, update_of_ne k1]⟩
          simp [hM, scanS, hS, update_of_ne hao.symm]
      | false =>
          obtain ⟨v', S', hr, h1, h2⟩ := ih false (update S a p) (by simp)
          refine ⟨v', S', (Run.single ?_).le le_rfl |>.trans hr |>.mono (by simp; omega),
            ?_, fun k k1 k2 => ?_⟩
          · simp [hM, scanS, hS]
          · rw [h1, update_of_ne hao.symm]; simp
          · rw [h2 k k1 k2, update_of_ne k1]

/-! ### Transducers -/

/- **Reading the next bit of `B`.** Pop `B` (or read `none` when it is empty) and continue with
`act x y`, where `x` was read from `A` before. -/
def readB (B : K) (act : Option Bool → Option Bool → TM2.Stmt (BΓ K) Λ Bool) (x : Option Bool) :
    TM2.Stmt (BΓ K) Λ Bool :=
  .peek B (fun _ o => o.isSome) <| .branch id
    (.pop B (fun _ o => o.getD false) <| .branch id (act x (some true)) (act x (some false)))
    (act x none)

/- **Reading the next bits of `A` and `B`.** Pop `A` and `B` (reading `none` for an empty stack)
and continue with `act x y` on the two bits read. -/
def readAB (A B : K) (act : Option Bool → Option Bool → TM2.Stmt (BΓ K) Λ Bool) :
    TM2.Stmt (BΓ K) Λ Bool :=
  .peek A (fun _ o => o.isSome) <| .branch id
    (.pop A (fun _ o => o.getD false) <| .branch id
      (readB B act (some true)) (readB B act (some false)))
    (readB B act none)

/- **One read of `A` and `B`.** Executing `readAB` pops one bit of each of `A` and `B` (none from
an empty stack) and continues with `act` on the bits read. -/
theorem stepAux_readAB {A B : K} (hAB : A ≠ B)
    (act : Option Bool → Option Bool → TM2.Stmt (BΓ K) Λ Bool) (v : Bool)
    (S : ∀ k, List (BΓ K k)) : ∃ v',
    TM2.stepAux (readAB A B act) v S =
      TM2.stepAux (act (S A).head? (S B).head?) v'
        (update (update S A (S A).tail) B (S B).tail) := by
  rcases hA : S A with _ | ⟨x, a⟩ <;> rcases hB : S B with _ | ⟨y, b⟩
  · refine ⟨false, ?_⟩
    have eA : update S A [] = S := by rw [← hA, update_eq_self]
    have eB : update S B [] = S := by rw [← hB, update_eq_self]
    simp [readAB, readB, hA, hB, eA, eB]
  · refine ⟨y, ?_⟩
    have eA : update S A [] = S := by rw [← hA, update_eq_self]
    cases y <;> simp [readAB, readB, hA, hB, eA]
  · refine ⟨false, ?_⟩
    have eB : update (update S A a) B [] = update S A a := by
      have h := update_eq_self B (update S A a)
      rwa [update_of_ne hAB.symm, hB] at h
    cases x <;> simp [readAB, readB, hA, update_of_ne hAB.symm, hB, eB]
  · refine ⟨y, ?_⟩
    cases x <;> cases y <;> simp [readAB, readB, hA, update_of_ne hAB.symm, hB]

/- **One transducer step as a statement.** On reading `x` from `A` and `y` from `B` in state
`q`: if both are `none`, write the last output bits of the transducer onto `T` and go to
`fin r` for its final Boolean `r`; otherwise write the step's output bits onto `T` and go to
`next q'` for the next state `q'`. -/
def trAct (op : Op) (q : Q) (T : K) (fin : Bool → Λ) (next : Q → Λ) (x y : Option Bool) :
    TM2.Stmt (BΓ K) Λ Bool :=
  match x, y with
  | none, none => pushList T (Compile.fin op q).1 (.goto fun _ => fin (Compile.fin op q).2)
  | x, y => pushList T (step op q x y).1 (.goto fun _ => next (step op q x y).2)

/- **The last transducer step.** With both operands exhausted, the step writes the last output bits
onto `T` and goes to `fin` of the final Boolean. -/
theorem stepAux_trAct_nn (op : Op) (q : Q) (T : K) (fin : Bool → Λ) (next : Q → Λ) (v : Bool)
    (S : ∀ k, List (BΓ K k)) :
    TM2.stepAux (trAct op q T fin next none none) v S =
      ⟨some (fin (Compile.fin op q).2), v, update S T ((Compile.fin op q).1.reverse ++ S T)⟩ := by
  simp only [trAct, stepAux_pushList]; rfl

/- **An inner transducer step.** With a bit read from some operand, the step writes its output bits
onto `T` and goes to the next state. -/
theorem stepAux_trAct {op : Op} {q : Q} {T : K} {fin : Bool → Λ} {next : Q → Λ}
    {x y : Option Bool} (hxy : x.isSome ∨ y.isSome) (v : Bool) (S : ∀ k, List (BΓ K k)) :
    TM2.stepAux (trAct op q T fin next x y) v S =
      ⟨some (next (step op q x y).2), v, update S T ((step op q x y).1.reverse ++ S T)⟩ := by
  rcases x with _ | x <;> rcases y with _ | y
  · simp at hxy
  all_goals simp only [trAct, stepAux_pushList]; rfl

/- **No positions to read.** Only two empty operands zip to nothing. -/
theorem zipO_eq_nil {a b : List Bool} (h : zipO a b = []) : a = [] ∧ b = [] := by
  cases a <;> cases b <;> simp_all [zipO]

/- **The first position read.** If the zipped operands start with `(x, y)`, the operands start with
`x` and `y` (an absent bit marking an exhausted operand). -/
theorem zipO_eq_cons {a b : List Bool} {x y : Option Bool} {r : List (Option Bool × Option Bool)}
    (h : zipO a b = (x, y) :: r) :
    ∃ a' b', a = x.toList ++ a' ∧ b = y.toList ++ b' ∧ zipO a' b' = r ∧ (x.isSome ∨ y.isSome) ∧
      (x = none → a' = []) ∧ (y = none → b' = []) := by
  cases a <;> cases b <;> simp only [zipO, List.cons.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · exact ⟨[], _, by simp [← h.1.1], by simp [← h.1.2], h.2, by simp [← h.1.2],
      fun _ => rfl, by simp [← h.1.2]⟩
  · exact ⟨_, [], by simp [← h.1.1], by simp [← h.1.2], h.2, by simp [← h.1.1],
      by simp [← h.1.1], fun _ => rfl⟩
  · exact ⟨_, _, by simp [← h.1.1], by simp [← h.1.2], h.2, by simp [← h.1.1],
      by simp [← h.1.1], by simp [← h.1.2]⟩

/- **Running a transducer.** A machine that runs at each `lab q` the transducer step of `op` in
state `q` (reading `A` and `B`, writing `T`) goes, from `lab q` with `A` holding `a` and `B`
holding `b`, in `max |a| |b| + 1` steps to `fin r`, where `r` is the final Boolean of the
transducer, with `A` and `B` empty, the output bits reversed on top of `T` and every other stack
unchanged. -/
theorem trLoop_run {M : Λ → TM2.Stmt (BΓ K) Λ Bool} {A B T : K} (hAB : A ≠ B) (hAT : A ≠ T)
    (hBT : B ≠ T) {op : Op} {lab : Q → Λ} {fin : Bool → Λ}
    (hM : ∀ q, M (lab q) = readAB A B (trAct op q T fin lab)) :
    ∀ (zs : List (Option Bool × Option Bool)) (a b : List Bool) (q : Q) (v : Bool)
      (S : ∀ k, List (BΓ K k)), zipO a b = zs → S A = a → S B = b →
      ∃ v' S', Run M (zs.length + 1) ⟨some (lab q), v, S⟩
        ⟨some (fin (trun op q zs).2), v', S'⟩ ∧ S' A = [] ∧ S' B = [] ∧
        S' T = (trun op q zs).1.reverse ++ S T ∧
        ∀ k, k ≠ A → k ≠ B → k ≠ T → S' k = S k := by
  intro zs
  induction zs with
  | nil =>
      intro a b q v S hz hA hB
      obtain ⟨rfl, rfl⟩ := zipO_eq_nil hz
      obtain ⟨v', hv⟩ := stepAux_readAB hAB (trAct op q T fin lab) v S
      refine ⟨v', _, Run.single (by rw [hM, hv, hA, hB]; exact stepAux_trAct_nn ..), ?_, ?_, ?_,
        fun k k1 k2 k3 => ?_⟩
      · simp [hAB, hAT]
      · simp [hBT]
      · simp [hAT.symm, hBT.symm]
      · simp [update_of_ne k1, update_of_ne k2, update_of_ne k3]
  | cons z r ih =>
      intro a₀ b₀ q v S hz hA hB
      obtain ⟨x, y⟩ := z
      obtain ⟨a, b, rfl, rfl, hr, hxy, hxa, hyb⟩ := zipO_eq_cons hz
      obtain ⟨v₀, hv⟩ := stepAux_readAB hAB (trAct op q T fin lab) v S
      have hhA : (S A).head? = x := by
        rw [hA]; rcases x with _ | x
        · simp [hxa rfl]
        · simp
      have hhB : (S B).head? = y := by
        rw [hB]; rcases y with _ | y
        · simp [hyb rfl]
        · simp
      have htA : (S A).tail = a := by
        rw [hA]; rcases x with _ | x
        · simp [hxa rfl]
        · simp
      have htB : (S B).tail = b := by
        rw [hB]; rcases y with _ | y
        · simp [hyb rfl]
        · simp
      set S₁ := update (update (update S A a) B b) T ((step op q x y).1.reverse ++ S T) with hS₁
      have e1 : (update (update S A a) B b) T = S T := by
        rw [update_of_ne hBT.symm, update_of_ne hAT.symm]
      have hstep : TM2.step M ⟨some (lab q), v, S⟩ =
          some ⟨some (lab (step op q x y).2), v₀, S₁⟩ := by
        simp only [TM2.step, hM, hv, hhA, hhB, stepAux_trAct hxy, htA, htB, e1, hS₁]
      obtain ⟨v', S', hrun, h1, h2, h3, h4⟩ := ih a b (step op q x y).2 v₀ S₁ hr
        (by simp [hS₁, update_of_ne hAT, update_of_ne hAB]) (by simp [hS₁, update_of_ne hBT])
      refine ⟨v', S', (Run.head hstep hrun).of_eq (by simp), h1, h2, ?_, fun k k1 k2 k3 => ?_⟩
      · rw [h3, trun_cons, hS₁, update_self]; simp
      · rw [h4 k k1 k2 k3, hS₁, update_of_ne k3, update_of_ne k2, update_of_ne k1]

end Cslib.Complexity.BinReg.Compile

/- END PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Compile/Prims.lean -/

/- BEGIN PORT SOURCE library/MathlibExt/Computability/TuringMachine/Cleanup.lean SHA256 b511e3f5a83b1066110a85b12129c47fd21f800054631fc714d02a489d11468f
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# Emptying work stacks at the end of a `TM2` run

`FinTM2` outputs (`haltList`) require every stack except the output stack to be empty at the
halt. `cleanS ks self next` empties the stacks `ks` in rounds: each round pops every stack of
`ks` once and records in the state's flag bit (`TM2Program.Flag`) whether some pop found a
symbol; a round that found nothing goes to `next`. Stacks outside `ks` are untouched.

* `stepAux_popAll`: one round as a single `stepAux`.
* `clean_run`: if every stack of `ks` has at most `m` symbols, `next` is reached within `m + 1`
  steps, with flag `false`, the stacks of `ks` empty and the others unchanged.
-/

section

namespace MetaMathlibExt.TM2Program

open Turing Function

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} [Flag σ]

/-- **Popping a list of stacks.** For a list $ks$ of stacks and a statement $q$, this is the
statement that pops the stacks listed in $ks$ in order, once per entry (an empty stack stays
empty), after each pop replacing the state by the one storing the old flag or-ed with whether
that pop found a symbol, and then continues with $q$. -/
def popAll : List K → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | k :: ks, q => .pop k (fun s o => Flag.tag (Flag.untag s || o.isSome)) (popAll ks q)

/-- **Cleanup round.** For a list $ks$ of stacks and labels $\mathit{self}$ and $\mathit{next}$,
the cleanup round is the statement that sets the state to the one storing the flag value false,
pops the stacks listed in $ks$ in order, once per entry (an empty stack stays empty), while
recording in the flag whether some pop found a symbol, and then goes to $\mathit{self}$ if one
did and to $\mathit{next}$ otherwise. -/
def cleanS (ks : List K) (self next : Λ) : TM2.Stmt Γ Λ σ :=
  .load (fun _ => Flag.tag false) <| popAll ks <|
    .branch Flag.untag (.goto fun _ => self) (.goto fun _ => next)

theorem stepAux_popAll (q : TM2.Stmt Γ Λ σ) :
    ∀ (ks : List K), ks.Nodup → ∀ (b : Bool) (S : ∀ k, List (Γ k)),
      TM2.stepAux (popAll ks q) (Flag.tag b) S =
        TM2.stepAux q (Flag.tag (b || ks.any fun k => !(S k).isEmpty))
          (fun k => if k ∈ ks then (S k).tail else S k) := by
  intro ks
  induction ks with
  | nil => intro _ b S; simp [popAll]
  | cons k ks ih =>
      intro hnd v S
      have hk : k ∉ ks := (List.nodup_cons.1 hnd).1
      simp only [popAll, TM2.stepAux, Flag.untag_tag]
      rw [ih (List.nodup_cons.1 hnd).2]
      have hne : ∀ k', k' ∈ ks → k' ≠ k := fun k' hk' he => hk (he ▸ hk')
      have hany : (ks.any fun k' => !(update S k (S k).tail k').isEmpty) =
          ks.any fun k' => !(S k').isEmpty := by
        apply Bool.eq_iff_iff.2
        simp only [List.any_eq_true]
        exact ⟨fun ⟨k', hk', h⟩ => ⟨k', hk', by rwa [update_of_ne (hne k' hk')] at h⟩,
          fun ⟨k', hk', h⟩ => ⟨k', hk', by rwa [update_of_ne (hne k' hk')]⟩⟩
      congr 1
      · rw [hany]
        cases hS : S k <;> simp [hS]
      · funext k'
        by_cases h : k' = k
        · subst h; simp [hk]
        · by_cases h' : k' ∈ ks
          · simp [h, h']
          · simp [h, h']

/-- **A cleanup round on empty stacks exits.** If $M$ runs at $\mathit{self}$ the cleanup round
for a list $ks$ of pairwise distinct stacks, exiting to $\mathit{next}$, and every stack of $ks$ is
empty in $S$, then from label $\mathit{self}$, any state $v$ and stacks $S$, $M$ reaches in one
step label $\mathit{next}$ with flag false and the stacks of $ks$ emptied, the others unchanged. -/
private theorem clean_run_of_empty {M : Λ → TM2.Stmt Γ Λ σ} {ks : List K} {self next : Λ}
    (hM : M self = cleanS ks self next) (hks : ks.Nodup) (v : σ) (S : ∀ k, List (Γ k))
    (he : ∀ k ∈ ks, S k = []) :
    Run M 1 ⟨some self, v, S⟩
      ⟨some next, Flag.tag false, fun k => if k ∈ ks then [] else S k⟩ := by
  refine Run.single ?_
  simp only [hM, cleanS, TM2.stepAux]
  rw [stepAux_popAll _ _ hks]
  have hany : (ks.any fun k => !(S k).isEmpty) = false :=
    List.any_eq_false.2 fun k hk => by simp [he k hk]
  simp only [TM2.stepAux, hany, Bool.false_or, Flag.untag_tag, Bool.cond_false]
  congr 2 with k
  by_cases hk : k ∈ ks <;> simp [hk, he]

/-- **Cleanup empties its stacks.** Let $ks$ be a list of pairwise distinct stacks of a program
$M$ whose state carries a flag bit, and $\mathit{self}$, $\mathit{next}$ labels such that $M$
runs at $\mathit{self}$ the cleanup round for $ks$, looping at $\mathit{self}$ and exiting to
$\mathit{next}$. Let $m$ be a natural number and $S$ stack contents in which every stack of $ks$
holds at most $m$ symbols. Then for every state $v$, $M$ runs in at most $m + 1$ steps from label
$\mathit{self}$, state $v$ and stacks $S$ to label $\mathit{next}$, the state storing the flag
value false, and the stacks $S'$ with $S'(k)$ empty for every $k$ in $ks$ and $S'(k) = S(k)$ for
every other stack $k$. -/
theorem clean_run {M : Λ → TM2.Stmt Γ Λ σ} {ks : List K} {self next : Λ}
    (hM : M self = cleanS ks self next) (hks : ks.Nodup) :
    ∀ (m : ℕ) (v : σ) (S : ∀ k, List (Γ k)), (∀ k ∈ ks, (S k).length ≤ m) →
      RunLe M (m + 1) ⟨some self, v, S⟩
        ⟨some next, Flag.tag false, fun k => if k ∈ ks then [] else S k⟩ := by
  intro m
  induction m with
  | zero =>
      intro v S hl
      have he : ∀ k ∈ ks, S k = [] := fun k hk =>
        List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (hl k hk))
      exact Run.le (clean_run_of_empty hM hks v S he) le_rfl
  | succ m ih =>
      intro v S hl
      set S' : ∀ k, List (Γ k) := fun k => if k ∈ ks then (S k).tail else S k with hS'
      have hl' : ∀ k ∈ ks, (S' k).length ≤ m := by
        intro k hk
        simp only [hS', hk, ite_true, List.length_tail]
        have := hl k hk; omega
      by_cases hany : (ks.any fun k => !(S k).isEmpty) = true
      · have r := ih (Flag.tag true) S' hl'
        have hfin : (fun k => if k ∈ ks then [] else S' k) = fun k => if k ∈ ks then [] else S k :=
          by funext k; by_cases hk : k ∈ ks <;> simp [hS', hk]
        rw [hfin] at r
        refine (Run.head ?_ (Run.zero _) |>.le le_rfl).trans r |>.mono (by omega)
        simp only [TM2.step, hM, cleanS, TM2.stepAux, Option.some.injEq]
        rw [stepAux_popAll _ _ hks]
        simp [TM2.stepAux, hany, hS']
      · have he : ∀ k ∈ ks, S k = [] := by simpa using hany
        exact Run.le (clean_run_of_empty hM hks v S he) (by omega)

end MetaMathlibExt.TM2Program

/- END PORT SOURCE library/MathlibExt/Computability/TuringMachine/Cleanup.lean -/

/- BEGIN PORT SOURCE library/MathlibExt/Computability/TuringMachine/Composition.lean SHA256 64e67792e44cefb7332fa9e513ba50f6d689b7f8c8abf541efb787cc12ef10bb
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Copyright 2026 Joshua Tan.
Authors: Joshua Tan (original development); ported by Adam Kiezun and Metamate.

Adapted from `Comp.lean` of `JoshuaTan42/millennium-cook-levin` at commit
`879c4835640119ad009abeb62ebd7a96f87eb9e8`
(<https://github.com/JoshuaTan42/millennium-cook-levin/blob/879c4835640119ad009abeb62ebd7a96f87eb9e8/Comp.lean>),
licensed under the Apache License, Version 2.0
(<https://www.apache.org/licenses/LICENSE-2.0>). Changes: module-system header and imports,
`MetaMathlibExt` namespaces, Mathlib-pin proof repairs, removal of the source repository's
`Millennium` hypothesis wrapper, the `IsPolyTime` corollaries at the end of this file, and
`iter_none` taken from `MetaMathlibExt.TM2Program`.
-/



/-!
# Composition of polynomial-time two-stack Turing machines

`TM2ComputableInPolyTime` is closed under composition: from machines computing `f : α → β`
and `g : β → γ` in polynomial time we build one machine computing `g ∘ f` in polynomial time.
Mathlib PR #44441 (`TM2ComputableInPolyTime.comp`, stacked on #44440) proves the same result
upstream; once it reaches the pinned Mathlib, prefer it and retire this file.

The composite machine has stacks `K₁ ⊕ K₂ ⊕ Unit`. It runs `M₁`, pops `M₁`'s output onto a
scratch stack and from there onto `M₂`'s input stack (the two reversals cancel), then runs `M₂`.
Each copy loop takes `2m + 1` steps for an intermediate string of length `m`, and
`m ≤ n + c · p₁(n)` where `c` bounds the pushes per step of `M₁` (`pushBound`), so the
composite runs within `p₁ + 4 (X + c p₁) + 2 + p₂ ∘ (X + c p₁)` steps (`compTime`).

## Main declarations

* `MetaMathlibExt.TM2Composition.compComputable`: the composite machine with its time bound.
* `MetaMathlibExt.tm2ComputableInPolyTime_comp`: closure under composition, as `Nonempty`.
* `MetaMathlibExt.ComplexityTheory.IsPolyTime.comp`: closure of `IsPolyTime` under composition.
* `MetaMathlibExt.ComplexityTheory.comp_mem_P`: `P` is closed under polynomial-time preimages.
-/

section

namespace MetaMathlibExt.TM2Composition

open Turing StateTransition Function

local instance (tm : FinTM2) : Fintype tm.K := tm.kFin
local instance (tm : FinTM2) : Fintype tm.Λ := tm.ΛFin
local instance (tm : FinTM2) : Fintype tm.σ := tm.σFin
local instance (tm : FinTM2) : Fintype (tm.Γ tm.k₀) := tm.Γk₀Fin

variable (M₁ M₂ : FinTM2)

/-- **Stack indices of the composite machine.** For finite multi-stack Turing machines $M_1$ and
$M_2$ with stack index sets $K_1$ and $K_2$, the stacks of their composite machine are indexed by
the disjoint union $K_1 \sqcup K_2 \sqcup \{\ast\}$: the stacks of $M_1$, the stacks of $M_2$, and
one scratch stack $\ast$. -/
abbrev CK := M₁.K ⊕ M₂.K ⊕ Unit

/-- **Intermediate alphabet of the composite machine.** For a multi-stack Turing machine (a TM2
machine) $M_2$ with input stack $k_0$, this is the alphabet of the symbols on stack $k_0$ of $M_2$.

When a machine $M_1$ is composed with $M_2$, the composite machine uses this alphabet for its
scratch stack and for the symbol held in its control state. -/
abbrev X := M₂.Γ M₂.k₀

/-- **Stack alphabets of the composite machine.** Let $M_1$ and $M_2$ be finite multi-stack Turing
machines and let $X$ be the alphabet of the input stack of $M_2$. The stacks of their composite
machine are the stacks of $M_1$, the stacks of $M_2$ and one scratch stack. Each stack of $M_1$
keeps its alphabet from $M_1$, each stack of $M_2$ keeps its alphabet from $M_2$, and the scratch
stack has alphabet $X$. -/
abbrev CΓ : CK M₁ M₂ → Type
  | .inl k => M₁.Γ k
  | .inr (.inl k) => M₂.Γ k
  | .inr (.inr _) => X M₂

/-- **Labels of the composite machine.** Let $M_1$ and $M_2$ be finite multi-stack Turing
machines with label sets $\Lambda_1$ and $\Lambda_2$, and let $X$ be the alphabet of the input
stack of $M_2$. The label set of their composite machine is the disjoint union of $\Lambda_1$,
$\Lambda_2$ and two copies of $X \sqcup \{\bot\}$, one for each copy loop: in each copy, $\bot$
labels the step that pops and $x \in X$ labels the step that pushes $x$. -/
abbrev CΛ := M₁.Λ ⊕ M₂.Λ ⊕ (Option (X M₂) ⊕ Option (X M₂))

/-- **States of the composite machine.** Let $M_1$ and $M_2$ be finite multi-stack Turing machines
with internal state sets $\sigma_1$ and $\sigma_2$, and let $X$ be the alphabet of the input stack
of $M_2$. The internal states of their composite machine are the triples in
$\sigma_1 \times \sigma_2 \times (X \sqcup \{\bot\})$: a state of $M_1$, a state of $M_2$, and
either the symbol just popped by a copy loop or $\bot$ when there is none. -/
abbrev Cσ := M₁.σ × M₂.σ × Option (X M₂)

/-- **Pop label of the first copy loop.** In the composite machine of $M_1$ and $M_2$, this is
the label $\mathrm{none}$ in the first copy-loop part of the label set; the composite program
uses it to pop a symbol from $M_1$'s output stack. -/
abbrev pop1 : CΛ M₁ M₂ := .inr (.inr (.inl none))
/-- **Push labels of the first copy loop.** In the composite machine of $M_1$ and $M_2$, for a
symbol $x$ of $M_2$'s input alphabet, this is the label $\mathrm{some}\ x$ in the first copy-loop
part of the label set; the composite program uses it to push $x$ on the scratch stack. -/
abbrev push1 (x : X M₂) : CΛ M₁ M₂ := .inr (.inr (.inl (some x)))
/-- **Pop label of the second copy loop.** In the composite machine of $M_1$ and $M_2$, this is
the label $\mathrm{none}$ in the second copy-loop part of the label set; the composite program
uses it to pop a symbol from the scratch stack. -/
abbrev pop2 : CΛ M₁ M₂ := .inr (.inr (.inr none))
/-- **Push labels of the second copy loop.** In the composite machine of $M_1$ and $M_2$, for a
symbol $x$ of $M_2$'s input alphabet, this is the label $\mathrm{some}\ x$ in the second
copy-loop part of the label set; the composite program uses it to push $x$ on $M_2$'s input
stack. -/
abbrev push2 (x : X M₂) : CΛ M₁ M₂ := .inr (.inr (.inr (some x)))

/-- **Scratch stack of the composite machine.** For multi-stack Turing machines (TM2 machines)
$M_1$ and $M_2$ with stack index types $K_1$ and $K_2$, the composite machine has stack indices
$K_1 \oplus K_2 \oplus \mathrm{Unit}$; its scratch stack is the index given by the unique element
of the $\mathrm{Unit}$ summand. -/
abbrev tmp : CK M₁ M₂ := .inr (.inr ())

/-- **Lifting a statement of the first machine.** Given finite multi-stack Turing machines
$M_1$ and $M_2$, a statement of $M_1$ is translated into a statement of their composite
machine, whose state is a triple $(v_1, v_2, o)$, by recursion on the statement: an operation
on a stack $k$ of $M_1$ acts on the copy of $k$ among the composite stacks, every read or update
of $M_1$'s state reads or updates the component $v_1$ and leaves $v_2$ and $o$ unchanged, a
branch tests $v_1$, a jump to a label $l$ of $M_1$ becomes a jump to the copy of $l$, and
halting becomes a jump to the pop label of the first copy loop, which moves $M_1$'s output. -/
def lift₁ : TM2.Stmt M₁.Γ M₁.Λ M₁.σ → TM2.Stmt (CΓ M₁ M₂) (CΛ M₁ M₂) (Cσ M₁ M₂)
  | .push k f q => .push (.inl k) (fun s => f s.1) (lift₁ q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (lift₁ q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (lift₁ q)
  | .load a q => .load (fun s => (a s.1, s.2)) (lift₁ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (lift₁ q₁) (lift₁ q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => pop1 M₁ M₂)

/-- **Lifting a statement of the second machine.** Given finite multi-stack Turing machines
$M_1$ and $M_2$, a statement of $M_2$ is translated into a statement of their composite
machine, whose state is a triple $(v_1, v_2, o)$, by recursion on the statement: an operation
on a stack $k$ of $M_2$ acts on the copy of $k$ among the composite stacks, every read or update
of $M_2$'s state reads or updates the component $v_2$ and leaves $v_1$ and $o$ unchanged, a
branch tests $v_2$, a jump to a label $l$ of $M_2$ becomes a jump to the copy of $l$, and
halting stays halting. -/
def lift₂ : TM2.Stmt M₂.Γ M₂.Λ M₂.σ → TM2.Stmt (CΓ M₁ M₂) (CΛ M₁ M₂) (Cσ M₁ M₂)
  | .push k f q => .push (.inr (.inl k)) (fun s => f s.2.1) (lift₂ q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (lift₂ q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (lift₂ q)
  | .load a q => .load (fun s => (s.1, a s.2.1, s.2.2)) (lift₂ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (lift₂ q₁) (lift₂ q₂)
  | .goto f => .goto (fun s => .inr (.inl (f s.2.1)))
  | .halt => .halt

variable (φ : M₁.Γ M₁.k₁ → X M₂)

/-- **The program of the composite machine.** Let $M_1$ and $M_2$ be finite multi-stack Turing
machines and $\varphi$ a map from $M_1$'s output alphabet to $M_2$'s input alphabet. At a label
of $M_1$ or of $M_2$ the composite program runs the lifted statement of that machine at that
label. At the pop label of the first copy loop it pops $M_1$'s output stack, stores the image
under $\varphi$ of the popped symbol (or nothing) in the third state component, and jumps to the
push label of the first loop for that image, or to the pop label of the second loop if the
stack was empty. At the push label of the first loop for $x$ it pushes $x$ on the scratch stack
and jumps to the first pop label. At the pop label of the second loop it pops the scratch
stack, stores the popped symbol (or nothing) in the third state component, and jumps to the
push label of the second loop for that symbol, or to the copy of $M_2$'s main label if the
scratch stack was empty. At the push label of the second loop for $x$ it pushes $x$ on $M_2$'s
input stack and jumps to the second pop label. -/
def prog : CΛ M₁ M₂ → TM2.Stmt (CΓ M₁ M₂) (CΛ M₁ M₂) (Cσ M₁ M₂)
  | .inl l => lift₁ M₁ M₂ (M₁.m l)
  | .inr (.inl l) => lift₂ M₁ M₂ (M₂.m l)
  | .inr (.inr (.inl none)) =>
      .pop (.inl M₁.k₁) (fun s o => (s.1, s.2.1, o.map φ))
        (.goto fun s => match s.2.2 with
          | some x => push1 M₁ M₂ x
          | none => pop2 M₁ M₂)
  | .inr (.inr (.inl (some x))) =>
      .push (tmp M₁ M₂) (fun _ => x) (.goto fun _ => pop1 M₁ M₂)
  | .inr (.inr (.inr none)) =>
      .pop (tmp M₁ M₂) (fun s o => (s.1, s.2.1, o))
        (.goto fun s => match s.2.2 with
          | some x => push2 M₁ M₂ x
          | none => .inr (.inl M₂.main))
  | .inr (.inr (.inr (some x))) =>
      .push (.inr (.inl M₂.k₀)) (fun _ => x) (.goto fun _ => pop2 M₁ M₂)

/-- **The composite machine.** Let $M_1$ and $M_2$ be finite multi-stack Turing machines, let $X$ be
the alphabet of the input stack of $M_2$, and let $\varphi$ map the output alphabet of $M_1$ to $X$.
The composite machine has the stacks of $M_1$, the stacks of $M_2$ and one scratch stack with
alphabet $X$; its input stack is that of $M_1$ and its output stack is that of $M_2$. It starts
at the main label of $M_1$, in the state made of the initial states of $M_1$ and $M_2$ and no held
symbol. It runs $M_1$; when $M_1$ halts, it pops the output stack of $M_1$ onto the scratch stack,
translating each symbol by $\varphi$, then pops the scratch stack onto the input stack of $M_2$,
then runs $M_2$ from its main label, and it halts when $M_2$ halts. -/
noncomputable def compTM : FinTM2 where
  K := CK M₁ M₂
  k₀ := .inl M₁.k₀
  k₁ := .inr (.inl M₂.k₁)
  Γ := CΓ M₁ M₂
  Λ := CΛ M₁ M₂
  main := .inl M₁.main
  σ := Cσ M₁ M₂
  initialState := (M₁.initialState, M₂.initialState, none)
  Γk₀Fin := M₁.Γk₀Fin
  m := prog M₁ M₂ φ

/-! ### Stacks of the composite machine -/

/-- **Assembling the stacks of the composite machine.** Given finite multi-stack Turing machines
$M_1$ and $M_2$, contents $S_1$ for the stacks of $M_1$, contents $S_2$ for the stacks of $M_2$,
and a list $t$ of symbols of $M_2$'s input alphabet, the stack contents of their composite
machine put $S_1(k)$ on the copy of each stack $k$ of $M_1$, $S_2(k)$ on the copy of each stack
$k$ of $M_2$, and $t$ on the scratch stack. -/
def mkStk (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂)) :
    ∀ k : CK M₁ M₂, List (CΓ M₁ M₂ k)
  | .inl k => S₁ k
  | .inr (.inl k) => S₂ k
  | .inr (.inr _) => t

variable {M₁ M₂}

theorem update_mkStk_inl (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂))
    (k : M₁.K) (x : List (M₁.Γ k)) :
    update (mkStk M₁ M₂ S₁ S₂ t) (.inl k) x = mkStk M₁ M₂ (update S₁ k x) S₂ t := by
  funext k'
  rcases k' with k' | k' | u
  · by_cases h : k' = k
    · subst h; simp [mkStk]
    · rw [update_of_ne (by simpa using h)]; exact (update_of_ne h _ _).symm
  · rw [update_of_ne (by simp)]; rfl
  · rw [update_of_ne (by simp)]; rfl

theorem update_mkStk_inr (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂))
    (k : M₂.K) (x : List (M₂.Γ k)) :
    update (mkStk M₁ M₂ S₁ S₂ t) (.inr (.inl k)) x = mkStk M₁ M₂ S₁ (update S₂ k x) t := by
  funext k'
  rcases k' with k' | k' | u
  · rw [update_of_ne (by simp)]; rfl
  · by_cases h : k' = k
    · subst h; simp [mkStk]
    · rw [update_of_ne (by simpa using h)]; exact (update_of_ne h _ _).symm
  · rw [update_of_ne (by simp)]; rfl

theorem update_mkStk_tmp (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂))
    (x : List (X M₂)) :
    update (mkStk M₁ M₂ S₁ S₂ t) (tmp M₁ M₂) x = mkStk M₁ M₂ S₁ S₂ x := by
  funext k'
  rcases k' with k' | k' | ⟨⟩
  · rw [update_of_ne (by simp)]; rfl
  · rw [update_of_ne (by simp)]; rfl
  · simp [mkStk]

/-! ### Simulating one statement of `M₁` or `M₂` -/

/-- **Composite label of an $M_1$ label.** A label $l$ of $M_1$ is sent to $l$ viewed as a label of
the $M_1$ part of the composite of $M_1$ and $M_2$, and the halted label is sent to the label that
pops $M_1$'s output stack, which starts the first copy loop. -/
def lab₁ : Option M₁.Λ → CΛ M₁ M₂
  | some l => .inl l
  | none => pop1 M₁ M₂

theorem stepAux_lift₁ (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (v : M₁.σ) (S₁ : ∀ k, List (M₁.Γ k))
    (v₂ : M₂.σ) (o : Option (X M₂)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂)) :
    TM2.stepAux (lift₁ M₁ M₂ q) (v, v₂, o) (mkStk M₁ M₂ S₁ S₂ t) =
      ⟨some (lab₁ (TM2.stepAux q v S₁).l), ((TM2.stepAux q v S₁).var, v₂, o),
        mkStk M₁ M₂ (TM2.stepAux q v S₁).stk S₂ t⟩ := by
  induction q generalizing v S₁ with
  | push k f q ih =>
      simp only [lift₁, TM2.stepAux]
      rw [show mkStk M₁ M₂ S₁ S₂ t (.inl k) = S₁ k from rfl, update_mkStk_inl, ih]
  | peek k f q ih =>
      simp only [lift₁, TM2.stepAux]
      exact ih _ _
  | pop k f q ih =>
      simp only [lift₁, TM2.stepAux]
      rw [show mkStk M₁ M₂ S₁ S₂ t (.inl k) = S₁ k from rfl, update_mkStk_inl, ih]
  | load a q ih =>
      simp only [lift₁, TM2.stepAux]
      exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [lift₁, TM2.stepAux]
      cases f v <;> simp [ih₁, ih₂]
  | goto f => simp [lift₁, TM2.stepAux, lab₁]
  | halt => simp [lift₁, TM2.stepAux, lab₁]

theorem stepAux_lift₂ (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (v : M₂.σ) (S₂ : ∀ k, List (M₂.Γ k))
    (v₁ : M₁.σ) (o : Option (X M₂)) (S₁ : ∀ k, List (M₁.Γ k)) (t : List (X M₂)) :
    TM2.stepAux (lift₂ M₁ M₂ q) (v₁, v, o) (mkStk M₁ M₂ S₁ S₂ t) =
      ⟨(TM2.stepAux q v S₂).l.map (fun l => .inr (.inl l)), (v₁, (TM2.stepAux q v S₂).var, o),
        mkStk M₁ M₂ S₁ (TM2.stepAux q v S₂).stk t⟩ := by
  induction q generalizing v S₂ with
  | push k f q ih =>
      simp only [lift₂, TM2.stepAux]
      rw [show mkStk M₁ M₂ S₁ S₂ t (.inr (.inl k)) = S₂ k from rfl, update_mkStk_inr, ih]
  | peek k f q ih =>
      simp only [lift₂, TM2.stepAux]
      exact ih _ _
  | pop k f q ih =>
      simp only [lift₂, TM2.stepAux]
      rw [show mkStk M₁ M₂ S₁ S₂ t (.inr (.inl k)) = S₂ k from rfl, update_mkStk_inr, ih]
  | load a q ih =>
      simp only [lift₂, TM2.stepAux]
      exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [lift₂, TM2.stepAux]
      cases f v <;> simp [ih₁, ih₂]
  | goto f => simp [lift₂, TM2.stepAux]
  | halt => simp [lift₂, TM2.stepAux]

/-! ### Phase embeddings and one-step simulation -/

/-- **Embedding of $M_1$'s configurations into the composite machine.** A configuration $c$ of $M_1$
is sent to the configuration of the composite of $M_1$ and $M_2$ whose label is the label of $c$
viewed as a label of the $M_1$ part, or the label that pops $M_1$'s output stack (the start of the
first copy loop) if $c$ is halted, whose state is $(v, q_2, \mathrm{none})$ with $v$ the state of
$c$ and $q_2$ the initial state of $M_2$, and whose stacks are the stacks of $c$ on $M_1$'s stacks,
with $M_2$'s stacks and the scratch stack empty. -/
def emb₁ (c : TM2.Cfg M₁.Γ M₁.Λ M₁.σ) : TM2.Cfg (CΓ M₁ M₂) (CΛ M₁ M₂) (Cσ M₁ M₂) :=
  ⟨some (lab₁ c.l), (c.var, M₂.initialState, none), mkStk M₁ M₂ c.stk (fun _ => []) []⟩

/-- **Embedding of $M_2$'s configurations into the composite machine.** A configuration $c$ of $M_2$
is sent to the configuration of the composite of $M_1$ and $M_2$ whose label is the label of $c$
viewed as a label of the $M_2$ part (halted if $c$ is halted), whose state is
$(q_1, v, \mathrm{none})$ with $q_1$ the initial state of $M_1$ and $v$ the state of $c$, and whose
stacks are the stacks of $c$ on $M_2$'s stacks, with $M_1$'s stacks and the scratch stack
empty. -/
def emb₂ (c : TM2.Cfg M₂.Γ M₂.Λ M₂.σ) : TM2.Cfg (CΓ M₁ M₂) (CΛ M₁ M₂) (Cσ M₁ M₂) :=
  ⟨c.l.map (fun l => .inr (.inl l)), (M₁.initialState, c.var, none),
    mkStk M₁ M₂ (fun _ => []) c.stk []⟩

theorem step_emb₁ {c c' : TM2.Cfg M₁.Γ M₁.Λ M₁.σ} (h : TM2.step M₁.m c = some c') :
    TM2.step (prog M₁ M₂ φ) (emb₁ c) = some (emb₁ c') := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [TM2.step] at h
  · simp only [TM2.step, Option.some.injEq] at h
    subst h
    simp only [emb₁, lab₁, TM2.step, prog]
    rw [stepAux_lift₁]
    rfl

theorem step_emb₂ {c c' : TM2.Cfg M₂.Γ M₂.Λ M₂.σ} (h : TM2.step M₂.m c = some c') :
    TM2.step (prog M₁ M₂ φ) (emb₂ c) = some (emb₂ c') := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [TM2.step] at h
  · simp only [TM2.step, Option.some.injEq] at h
    subst h
    simp only [emb₂, Option.map_some, TM2.step, prog]
    rw [stepAux_lift₂]

theorem iter_step {σ : Type} {f : σ → Option σ} {c c' : σ} (h : f c = some c') (n : ℕ) :
    (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [iterate_succ_apply]
  change (flip bind f)^[n] (f c) = _
  rw [h]

/-- **Simulation transports runs.** Let $f : \alpha \to \mathrm{Option}\,\alpha$ and
$g : \beta \to \mathrm{Option}\,\beta$ be partial step functions (a value $\mathrm{none}$ means
halting) and $e : \alpha \to \beta$ a map such that $f(c) = c'$ implies $g(e(c)) = e(c')$ for all
$c, c'$. Then for every $n$ and all $c, d \in \alpha$, if $n$ steps of $f$ starting from $c$ end
at $d$, then $n$ steps of $g$ starting from $e(c)$ end at $e(d)$.

Halted configurations are absorbing, so every intermediate configuration of such a run is live. -/
theorem iter_sim {α β : Type} {f : α → Option α} {g : β → Option β} (e : α → β)
    (H : ∀ c c', f c = some c' → g (e c) = some (e c')) :
    ∀ (n : ℕ) (c d : α), (flip bind f)^[n] (some c) = some d →
      (flip bind g)^[n] (some (e c)) = some (e d) := by
  intro n
  induction n with
  | zero =>
      intro c d h
      simp only [iterate_zero, id, Option.some.injEq] at h ⊢
      rw [h]
  | succ n ih =>
      intro c d h
      rw [iterate_succ_apply'] at h
      change Option.bind ((flip bind f)^[n] (some c)) f = some d at h
      obtain ⟨c', hrun, hstep⟩ := Option.bind_eq_some_iff.mp h
      rw [iterate_succ_apply', ih c c' hrun]
      exact H c' d hstep

/-! ### The copy loops -/

section copy

variable (v₁ : M₁.σ) (v₂ : M₂.σ) (o : Option (X M₂)) (S₁ : ∀ k, List (M₁.Γ k))
  (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂))

theorem step_pop1_cons (y : M₁.Γ M₁.k₁) (ys : List (M₁.Γ M₁.k₁)) (hy : S₁ M₁.k₁ = y :: ys) :
    TM2.step (prog M₁ M₂ φ) ⟨some (pop1 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ t⟩ =
      some ⟨some (push1 M₁ M₂ (φ y)), (v₁, v₂, some (φ y)),
        mkStk M₁ M₂ (update S₁ M₁.k₁ ys) S₂ t⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, hy, update_mkStk_inl]

theorem step_pop1_nil (hy : S₁ M₁.k₁ = []) :
    TM2.step (prog M₁ M₂ φ) ⟨some (pop1 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ t⟩ =
      some ⟨some (pop2 M₁ M₂), (v₁, v₂, none), mkStk M₁ M₂ (update S₁ M₁.k₁ []) S₂ t⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, hy, update_mkStk_inl]

theorem step_push1 (x : X M₂) (s : Cσ M₁ M₂) :
    TM2.step (prog M₁ M₂ φ) ⟨some (push1 M₁ M₂ x), s, mkStk M₁ M₂ S₁ S₂ t⟩ =
      some ⟨some (pop1 M₁ M₂), s, mkStk M₁ M₂ S₁ S₂ (x :: t)⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, update_mkStk_tmp]

theorem step_pop2_cons (x : X M₂) :
    TM2.step (prog M₁ M₂ φ) ⟨some (pop2 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ (x :: t)⟩ =
      some ⟨some (push2 M₁ M₂ x), (v₁, v₂, some x), mkStk M₁ M₂ S₁ S₂ t⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, update_mkStk_tmp]

theorem step_pop2_nil :
    TM2.step (prog M₁ M₂ φ) ⟨some (pop2 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ []⟩ =
      some ⟨some (.inr (.inl M₂.main)), (v₁, v₂, none), mkStk M₁ M₂ S₁ S₂ []⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, update_mkStk_tmp]

theorem step_push2 (x : X M₂) (s : Cσ M₁ M₂) :
    TM2.step (prog M₁ M₂ φ) ⟨some (push2 M₁ M₂ x), s, mkStk M₁ M₂ S₁ S₂ t⟩ =
      some ⟨some (pop2 M₁ M₂), s, mkStk M₁ M₂ S₁ (update S₂ M₂.k₀ (x :: S₂ M₂.k₀)) t⟩ := by
  simp [TM2.step, prog, TM2.stepAux, mkStk, update_mkStk_inr]

end copy

/-- **First copy loop of the composite machine.** Consider the composite program of machines $M_1$
and $M_2$ with symbol translation $\varphi$. Suppose it is at the label that pops $M_1$'s output
stack, with state $(v_1, v_2, o)$, with $M_1$'s stacks holding $S_1$, $M_2$'s stacks holding $S_2$,
the scratch stack holding $t$, and $M_1$'s output stack holding the list $y$. Then after exactly
$2|y| + 1$ steps it is at the label that pops the scratch stack, with state
$(v_1, v_2, \mathrm{none})$, $M_1$'s output stack empty and its other stacks unchanged, $M_2$'s
stacks still $S_2$, and the scratch stack holding the reverse of the list obtained by applying
$\varphi$ to each symbol of $y$, followed by $t$. -/
theorem copy₁ (ys : List (M₁.Γ M₁.k₁)) (v₁ : M₁.σ) (v₂ : M₂.σ) (o : Option (X M₂))
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (t : List (X M₂))
    (hy : S₁ M₁.k₁ = ys) :
    (flip bind (TM2.step (prog M₁ M₂ φ)))^[2 * ys.length + 1]
        (some ⟨some (pop1 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ t⟩) =
      some ⟨some (pop2 M₁ M₂), (v₁, v₂, none),
        mkStk M₁ M₂ (update S₁ M₁.k₁ []) S₂ ((ys.map φ).reverse ++ t)⟩ := by
  induction ys generalizing o S₁ t with
  | nil =>
      rw [List.length_nil, Nat.mul_zero, iter_step (step_pop1_nil φ v₁ v₂ o S₁ S₂ t hy)]
      simp
  | cons y ys ih =>
      rw [show 2 * (y :: ys).length + 1 = (2 * ys.length + 1) + 1 + 1 by
          simp only [List.length_cons]; omega,
        iter_step (step_pop1_cons φ v₁ v₂ o S₁ S₂ t y ys hy), iter_step (step_push1 φ _ _ _ _ _),
        ih _ _ _ (update_self _ _ _)]
      simp [update_idem]

/-- **Second copy loop of the composite machine.** Consider the composite program of machines
$M_1$ and $M_2$ with symbol translation $\varphi$. Suppose it is at the label that pops the
scratch stack, with state $(v_1, v_2, o)$, with $M_1$'s stacks holding $S_1$, $M_2$'s stacks
holding $S_2$, and the scratch stack holding the list $t$. Then after exactly $2|t| + 1$ steps it
is at the start label of $M_2$, with state $(v_1, v_2, \mathrm{none})$, $M_1$'s stacks still
$S_1$, $M_2$'s input stack holding the reverse of $t$ followed by its previous contents, $M_2$'s
other stacks unchanged, and the scratch stack empty. -/
theorem copy₂ (t : List (X M₂)) (v₁ : M₁.σ) (v₂ : M₂.σ) (o : Option (X M₂))
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    (flip bind (TM2.step (prog M₁ M₂ φ)))^[2 * t.length + 1]
        (some ⟨some (pop2 M₁ M₂), (v₁, v₂, o), mkStk M₁ M₂ S₁ S₂ t⟩) =
      some ⟨some (.inr (.inl M₂.main)), (v₁, v₂, none),
        mkStk M₁ M₂ S₁ (update S₂ M₂.k₀ (t.reverse ++ S₂ M₂.k₀)) []⟩ := by
  induction t generalizing o S₂ with
  | nil =>
      rw [List.length_nil, Nat.mul_zero, iter_step (step_pop2_nil φ v₁ v₂ o S₁ S₂)]
      simp
  | cons x t ih =>
      rw [show 2 * (x :: t).length + 1 = (2 * t.length + 1) + 1 + 1 by
          simp only [List.length_cons]; omega,
        iter_step (step_pop2_cons φ v₁ v₂ o S₁ S₂ t x), iter_step (step_push2 φ _ _ _ _ _), ih]
      simp [update_idem]

/-! ### Output length is bounded by input length plus pushes -/

section length

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- **Number of push instructions in a TM2 statement.** For a statement $q$ of a multi-stack
Turing machine (Mathlib's TM2 model), this is the number of push nodes in $q$: a push node counts
$1$ plus the count of its continuation; peek, pop and load nodes count as their continuation; a
branch counts the sum of its two branches; goto and halt count $0$.

It is an upper bound on the number of symbols pushed in one step. -/
def pushes : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q₁ q₂ => pushes q₁ + pushes q₂
  | .goto _ => 0
  | .halt => 0

theorem length_stepAux (k : K) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
      simp only [TM2.stepAux, pushes]
      refine (ih _ _).trans ?_
      by_cases h : k = k'
      · subst h; simp; omega
      · simp [update_of_ne h]
  | peek k' f q ih => exact ih _ _
  | pop k' f q ih =>
      simp only [TM2.stepAux, pushes]
      refine (ih _ _).trans ?_
      by_cases h : k = k'
      · subst h; simp
      · simp [update_of_ne h]
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [TM2.stepAux, pushes]
      cases f v
      · exact (ih₂ v S).trans (by omega)
      · exact (ih₁ v S).trans (by omega)
  | goto f => simp [TM2.stepAux]
  | halt => simp [TM2.stepAux]

end length

/-- **Push bound of a finite multi-stack Turing machine.** For a finite multi-stack Turing
machine $M$ (Mathlib's TM2 model with finitely many labels), the push bound of $M$ is the sum,
over all labels $l$ of $M$, of the number of push instructions in the statement that $M$
assigns to $l$.

No stack of $M$ grows by more than the push bound in a single step. -/
noncomputable def pushBound (M : FinTM2) : ℕ := ∑ l, pushes (M.m l)

theorem length_step (M : FinTM2) (k : M.K) {c c' : M.Cfg} (h : M.step c = some c') :
    (c'.stk k).length ≤ (c.stk k).length + pushBound M := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · simp only [FinTM2.step, TM2.step] at h
    rw [← Option.some.inj h]
    have hl : pushes (M.m l) ≤ pushBound M :=
      Finset.single_le_sum (f := fun l => pushes (M.m l)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)
    exact (length_stepAux k _ v S).trans (Nat.add_le_add_left hl _)

theorem length_iter (M : FinTM2) (k : M.K) :
    ∀ (n : ℕ) (c d : M.Cfg), (flip bind M.step)^[n] (some c) = some d →
      (d.stk k).length ≤ (c.stk k).length + pushBound M * n := by
  intro n
  induction n with
  | zero =>
      intro c d h
      simp only [iterate_zero, id, Option.some.injEq] at h
      subst h; simp
  | succ n ih =>
      intro c d h
      rw [iterate_succ_apply'] at h
      change Option.bind ((flip bind M.step)^[n] (some c)) M.step = some d at h
      obtain ⟨c', hrun, hstep⟩ := Option.bind_eq_some_iff.mp h
      have h₁ := ih c c' hrun
      have h₂ := length_step M k hstep
      rw [Nat.mul_succ]
      omega

/-! ### Monotonicity of `Polynomial ℕ` evaluation -/

/-- **Evaluation of a natural-number polynomial is monotone.** For every polynomial $p$ with
coefficients in $\mathbb{N}$ and all natural numbers $a \le b$, we have $p(a) \le p(b)$. -/
theorem eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; omega
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h n)

/-! ### Initial and halting configurations -/

/-- **Stacks of the initial configuration are no longer than the input.** Let $M$ be a finite
multi-stack Turing machine (Mathlib's TM2 model with finitely many stacks, function labels and
internal states, and a finite input alphabet) with input stack $k_0$, and let $l$ be a list of
symbols from the alphabet of stack $k_0$. Then for every stack $k$ of $M$, the stack $k$ in the
initial configuration of $M$ on input $l$ has length at most the length of $l$.

The initial configuration holds $l$ on stack $k_0$ and leaves every other stack empty. -/
theorem initList_stk_length_le (M : FinTM2) (l : List (M.Γ M.k₀)) (k : M.K) :
    ((initList M l).stk k).length ≤ l.length := by
  by_cases h : k = M.k₀
  · subst h; simp [initList]
  · simp [initList, h]

theorem haltList_stk_self (M : FinTM2) (l : List (M.Γ M.k₁)) : (haltList M l).stk M.k₁ = l := by
  simp [haltList]

theorem update_haltList_stk (M : FinTM2) (l : List (M.Γ M.k₁)) :
    update (haltList M l).stk M.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = M.k₁
  · subst h; simp
  · simp [haltList, h]

theorem update_nil_eq_initList (M : FinTM2) (l : List (M.Γ M.k₀)) :
    update (fun _ => []) M.k₀ l = (initList M l).stk := by
  funext k
  by_cases h : k = M.k₀
  · subst h; simp [initList]
  · simp [initList, h]

theorem initList_compTM (l : List (M₁.Γ M₁.k₀)) :
    initList (compTM M₁ M₂ φ) l = emb₁ (initList M₁ l) := by
  simp only [initList, emb₁, lab₁]
  congr 1
  funext k
  rcases k with k | k | u
  · by_cases h : k = M₁.k₀
    · subst h; simp [mkStk, compTM]; try rfl
    · simp [mkStk, compTM, h]
  · simp [mkStk, compTM]
  · simp [mkStk, compTM]

theorem haltList_compTM (l : List (M₂.Γ M₂.k₁)) :
    haltList (compTM M₁ M₂ φ) l = emb₂ (haltList M₂ l) := by
  simp only [haltList, emb₂, Option.map_none]
  congr 1
  funext k
  rcases k with k | k | u
  · simp [mkStk, compTM]
  · by_cases h : k = M₂.k₁
    · subst h; simp [mkStk, compTM]; try rfl
    · simp [mkStk, compTM, h]
  · simp [mkStk, compTM]

/-! ### The composition theorem -/

section main

variable {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {eγ : γ → List γΓ}
  {f : α → β} {g : β → γ}

/-- **Symbol translation between composed machines.** Let $h_1$ be a polynomial-time TM2
computation of $f : \alpha \to \beta$ and $h_2$ one of $g : \beta \to \gamma$, where $\beta$ is
encoded by lists over an alphabet $\Gamma_\beta$. A symbol $y$ of the output-stack alphabet of
$h_1$'s machine is sent to the symbol of the input-stack alphabet of $h_2$'s machine that
corresponds, under $h_2$'s input alphabet bijection with $\Gamma_\beta$, to the letter that $y$
corresponds to under $h_1$'s output alphabet bijection with $\Gamma_\beta$. -/
def glue (h₁ : TM2ComputableInPolyTime eα eβ f) (h₂ : TM2ComputableInPolyTime eβ eγ g) :
    h₁.tm.Γ h₁.tm.k₁ → X h₂.tm :=
  fun y => h₂.inputAlphabet.symm (h₁.outputAlphabet y)

/-- **Intermediate length bound of the composite machine.** Let $h_1$ be a polynomial-time TM2
computation of $f : \alpha \to \beta$ with polynomial time bound $p_1 \in \mathbb{N}[X]$, and let
$c$ be the push bound of the machine of $h_1$. This is the polynomial
$X + c\,p_1 \in \mathbb{N}[X]$.

Evaluated at the length $n$ of an input, its value $n + c\,p_1(n)$ bounds the length of the
intermediate string that the machine of $h_1$ writes for the composite machine. -/
noncomputable def midPoly (h₁ : TM2ComputableInPolyTime eα eβ f) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C (pushBound h₁.tm) * h₁.time

/-- **Time bound of the composite machine.** Let $p_1, p_2 \in \mathbb{N}[X]$ be the polynomial time
bounds of a machine $M_1$ computing $f$ and a machine $M_2$ computing $g$, and let $c$ be the sum,
over the labels of $M_1$, of the number of push instructions in the statement at that label. The
composite time bound is the polynomial $p_1 + 4(X + c\,p_1) + 2 + p_2 \circ (X + c\,p_1)$.

The two copy loops take $2m + 1$ steps each on an intermediate string of length
$m \le n + c\,p_1(n)$, where $n$ is the input length. -/
noncomputable def compTime (h₁ : TM2ComputableInPolyTime eα eβ f)
    (h₂ : TM2ComputableInPolyTime eβ eγ g) : Polynomial ℕ :=
  h₁.time + Polynomial.C 4 * midPoly h₁ + Polynomial.C 2 + h₂.time.comp (midPoly h₁)

/-- **The composite machine computes the composite function in time.** Let $M_1$ compute
$f : \alpha \to \beta$ in polynomial time from the encoding $e_\alpha$ to $e_\beta$, and let $M_2$
compute $g : \beta \to \gamma$ in polynomial time from $e_\beta$ to $e_\gamma$. For every
$a \in \alpha$, let $n$ be the length of $e_\alpha(a)$ and $T$ the composite time bound. Started on
$e_\alpha(a)$, written in the input alphabet of $M_1$, the composite machine of $M_1$ and $M_2$
(with the glue map from output symbols of $M_1$ to input symbols of $M_2$) reaches within
$T(n)$ steps the halted configuration whose output stack holds $e_\gamma(g(f(a)))$, written in the
output alphabet of $M_2$, whose other stacks are empty and whose internal state is the initial
one. -/
noncomputable def compOutputs (h₁ : TM2ComputableInPolyTime eα eβ f)
    (h₂ : TM2ComputableInPolyTime eβ eγ g) (a : α) :
    TM2OutputsInTime (compTM h₁.tm h₂.tm (glue h₁ h₂))
      (List.map h₁.inputAlphabet.invFun (eα a))
      (some (List.map h₂.outputAlphabet.invFun (eγ (g (f a)))))
      ((compTime h₁ h₂).eval (eα a).length) := by
  let φ := glue h₁ h₂
  let inp := List.map h₁.inputAlphabet.invFun (eα a)
  let L := List.map h₁.outputAlphabet.invFun (eβ (f a))
  let inp₂ := List.map h₂.inputAlphabet.invFun (eβ (f a))
  let out := List.map h₂.outputAlphabet.invFun (eγ (g (f a)))
  obtain ⟨⟨s₁, e₁⟩, hs₁⟩ := h₁.outputsFun a
  obtain ⟨⟨s₂, e₂⟩, hs₂⟩ := h₂.outputsFun (f a)
  change (flip bind h₁.tm.step)^[s₁] (some (initList h₁.tm inp)) =
      some (haltList h₁.tm L) at e₁
  change (flip bind h₂.tm.step)^[s₂] (some (initList h₂.tm inp₂)) =
      some (haltList h₂.tm out) at e₂
  -- Phase 1: run `M₁`.
  have P₁ : (flip bind (TM2.step (prog h₁.tm h₂.tm φ)))^[s₁]
      (some (emb₁ (M₂ := h₂.tm) (initList h₁.tm inp))) =
      some (emb₁ (M₂ := h₂.tm) (haltList h₁.tm L)) :=
    iter_sim (emb₁ (M₂ := h₂.tm)) (fun _ _ h => step_emb₁ φ h) _ _ _ e₁
  -- Copy loop 1.
  have P₂ : (flip bind (TM2.step (prog h₁.tm h₂.tm φ)))^[2 * L.length + 1]
      (some (emb₁ (M₂ := h₂.tm) (haltList h₁.tm L))) =
      some ⟨some (pop2 h₁.tm h₂.tm), (h₁.tm.initialState, h₂.tm.initialState, none),
        mkStk h₁.tm h₂.tm (update (haltList h₁.tm L).stk h₁.tm.k₁ []) (fun _ => [])
          ((L.map φ).reverse ++ [])⟩ :=
    copy₁ φ L _ _ _ _ _ _ (haltList_stk_self _ _)
  -- Copy loop 2, ending in `M₂`'s initial configuration.
  have hT : ((L.map φ).reverse ++ []).reverse ++ [] = inp₂ := by
    simp [L, inp₂, φ, glue, List.map_map, Function.comp_def]
  have P₃ : (flip bind (TM2.step (prog h₁.tm h₂.tm φ)))^[2 * ((L.map φ).reverse ++ []).length + 1]
      (some ⟨some (pop2 h₁.tm h₂.tm), (h₁.tm.initialState, h₂.tm.initialState, none),
        mkStk h₁.tm h₂.tm (update (haltList h₁.tm L).stk h₁.tm.k₁ []) (fun _ => [])
          ((L.map φ).reverse ++ [])⟩) =
      some (emb₂ (M₁ := h₁.tm) (initList h₂.tm inp₂)) := by
    rw [copy₂, update_haltList_stk]
    rw [hT, update_nil_eq_initList]
    rfl
  -- Phase 2: run `M₂`.
  have P₄ : (flip bind (TM2.step (prog h₁.tm h₂.tm φ)))^[s₂]
      (some (emb₂ (M₁ := h₁.tm) (initList h₂.tm inp₂))) =
      some (emb₂ (M₁ := h₁.tm) (haltList h₂.tm out)) :=
    iter_sim (emb₂ (M₁ := h₁.tm)) (fun _ _ h => step_emb₂ φ h) _ _ _ e₂
  refine ⟨⟨s₂ + (2 * ((L.map φ).reverse ++ []).length + 1) + (2 * L.length + 1) +
    s₁, ?_⟩, ?_⟩
  · change (flip bind (compTM h₁.tm h₂.tm φ).step)^[_]
        (some (initList (compTM h₁.tm h₂.tm φ) inp)) =
      Option.map (haltList (compTM h₁.tm h₂.tm φ)) (some out)
    rw [initList_compTM]; simp only [Option.map]; rw [haltList_compTM]
    change (flip bind (TM2.step (prog h₁.tm h₂.tm φ)))^[_] _ = _
    erw [iterate_add_apply, iterate_add_apply, iterate_add_apply]
    erw [P₁, P₂, P₃, P₄]
    rfl
  · -- Time bound.
    change s₁ ≤ h₁.time.eval (eα a).length at hs₁
    change s₂ ≤ h₂.time.eval (eβ (f a)).length at hs₂
    have hlen := length_iter h₁.tm h₁.tm.k₁ _ _ _ e₁
    rw [haltList_stk_self] at hlen
    have hinit := initList_stk_length_le h₁.tm inp h₁.tm.k₁
    have hL : L.length = (eβ (f a)).length := by simp [L]
    have hinp : inp.length = (eα a).length := by simp [inp]
    have hm : (eβ (f a)).length ≤
        (eα a).length + pushBound h₁.tm * h₁.time.eval (eα a).length := by
      have := Nat.mul_le_mul_left (pushBound h₁.tm) hs₁
      omega
    have hp₂ := eval_mono h₂.time hm
    have hmid : (midPoly h₁).eval (eα a).length =
        (eα a).length + pushBound h₁.tm * h₁.time.eval (eα a).length := by
      simp [midPoly]
    simp only [compTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, hmid]
    simp only [List.length_append, List.length_reverse, List.length_map, List.length_nil,
      Nat.add_zero, hL]
    omega

/-- **The composite polynomial-time TM2 computation.** Let $h_1$ be a polynomial-time TM2
computation of $f : \alpha \to \beta$ with respect to encodings $e_\alpha$ and $e_\beta$, and
let $h_2$ be one of $g : \beta \to \gamma$ with respect to $e_\beta$ and $e_\gamma$. This is the
polynomial-time TM2 computation of $g \circ f$ with respect to $e_\alpha$ and $e_\gamma$ whose
machine is the composite machine of the machines of $h_1$ and $h_2$ with the glue map between
them, whose input alphabet bijection is that of $h_1$, whose output alphabet bijection is that of
$h_2$, and whose time bound is the composite time bound of $h_1$ and $h_2$.

It witnesses that polynomial-time TM2 computability is closed under composition. -/
noncomputable def compComputable (h₁ : TM2ComputableInPolyTime eα eβ f)
    (h₂ : TM2ComputableInPolyTime eβ eγ g) : TM2ComputableInPolyTime eα eγ (g ∘ f) where
  tm := compTM h₁.tm h₂.tm (glue h₁ h₂)
  inputAlphabet := h₁.inputAlphabet
  outputAlphabet := h₂.outputAlphabet
  time := compTime h₁ h₂
  outputsFun := compOutputs h₁ h₂

end main

end MetaMathlibExt.TM2Composition

namespace MetaMathlibExt

open Turing

/-- **Polynomial-time TM2-computable functions are closed under composition.** Let $\alpha$,
$\beta$, $\gamma$ be types encoded as lists over alphabets by $e_\alpha$, $e_\beta$, $e_\gamma$.
If $f : \alpha \to \beta$ is computable in polynomial time by a multi-stack Turing machine (a
TM2 machine) with respect to $e_\alpha$ and $e_\beta$, and $g : \beta \to \gamma$ is computable
in polynomial time by a TM2 machine with respect to $e_\beta$ and $e_\gamma$, then there is a TM2
machine computing $g \circ f$ in polynomial time with respect to $e_\alpha$ and $e_\gamma$.

Source: Mathlib PR #44441 states the same result as `TM2ComputableInPolyTime.comp`. -/
theorem tm2ComputableInPolyTime_comp {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ}
    {eβ : β → List βΓ} {eγ : γ → List γΓ} {f : α → β} {g : β → γ}
    (h₁ : TM2ComputableInPolyTime eα eβ f) (h₂ : TM2ComputableInPolyTime eβ eγ g) :
    Nonempty (TM2ComputableInPolyTime eα eγ (g ∘ f)) :=
  ⟨TM2Composition.compComputable h₁ h₂⟩

namespace ComplexityTheory

open Computability

/-- **Composition of polynomial-time functions under encodings.** Let $e_\alpha$, $e_\beta$,
$e_\gamma$ be encodings of types $\alpha$, $\beta$, $\gamma$ as lists over alphabets
$\Gamma_\alpha$, $\Gamma_\beta$, $\Gamma_\gamma$. If $f : \alpha \to \beta$ is polynomial-time
computable with respect to $e_\alpha$ and $e_\beta$, and $g : \beta \to \gamma$ is polynomial-time
computable with respect to $e_\beta$ and $e_\gamma$, then $g \circ f$ is polynomial-time
computable with respect to $e_\alpha$ and $e_\gamma$. -/
theorem IsPolyTimeWithEncoding.comp {α β γ Γα Γβ Γγ : Type} {ea : Encoding α Γα}
    {eb : Encoding β Γβ} {ec : Encoding γ Γγ} {f : α → β} {g : β → γ}
    (hf : IsPolyTimeWithEncoding ea eb f) (hg : IsPolyTimeWithEncoding eb ec g) :
    IsPolyTimeWithEncoding ea ec (g ∘ f) :=
  let ⟨h₁⟩ := hf
  let ⟨h₂⟩ := hg
  tm2ComputableInPolyTime_comp h₁ h₂

/-- **Polynomial-time functions are closed under composition.** Let $\alpha$, $\beta$, $\gamma$ be
types with canonical bitstring encodings. If $f : \alpha \to \beta$ and $g : \beta \to \gamma$ are
polynomial-time computable, then so is $g \circ f$. -/
theorem IsPolyTime.comp {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : β → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (g ∘ f) :=
  IsPolyTimeWithEncoding.comp hf hg

/-- **P is closed under polynomial-time preimages.** Let $L$ be a decision problem on bitstrings and
let $f$ be a polynomial-time computable function from bitstrings to bitstrings. If $L$ is in P,
then $L \circ f$ is in P. In particular P is closed under polynomial-time many-one reductions. -/
theorem comp_mem_P {L : DecisionProblem} {f : List Bool → List Bool} (hL : L ∈ P)
    (hf : IsPolyTime f) : L ∘ f ∈ P :=
  IsPolyTime.comp hf hL

end ComplexityTheory

end MetaMathlibExt

/- END PORT SOURCE library/MathlibExt/Computability/TuringMachine/Composition.lean -/

/- BEGIN PORT SOURCE library/MathlibExt/Computability/TuringMachine/StackEmbedding.lean SHA256 9a9fce495fa8f844a454893893bc73a83624e2760e689b6ea1cd71c3790ae38e
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Copyright 2026 Joshua Tan.
Authors: Joshua Tan (original development); ported by Adam Kiezun and Metamate.

Adapted from `Emb.lean` of `JoshuaTan42/millennium-cook-levin` at commit
`879c4835640119ad009abeb62ebd7a96f87eb9e8`
(<https://github.com/JoshuaTan42/millennium-cook-levin/blob/879c4835640119ad009abeb62ebd7a96f87eb9e8/Emb.lean>),
licensed under the Apache License, Version 2.0
(<https://www.apache.org/licenses/LICENSE-2.0>). Changes: module-system header and imports,
`MetaMathlibExt` namespaces, `iter_none` moved to `MetaMathlibExt.TM2Program` (shared with
`TM2Composition`).
-/



/-!
# Stack embedding: running a sub-machine inside a host machine

An arbitrary **renaming/embedding of stacks and labels**, so that separately built machines,
each written against its own local stack type, run unchanged as sub-machines of one combined
machine.

* `SEmb Γ Γ'`: an injective stack renaming `e : K → K'` with a per-stack alphabet bijection
  `ι k : Γ k ≃ Γ' (e k)` (in every instance `Equiv.refl` after a case split: no casts);
* `mapS E φ`: a statement of the sub-machine, rewritten to act on stacks `e k` and labels `φ l`;
* `Embeds E φ M M'`: the host runs `mapS (M l)` at `φ l`, except where `M` halts;
* `Agree`/`Frame`: the host holds the sub-machine's stacks on the image of `e` / is unchanged
  outside it.

`run_embed`: a run of `M` that ends at a live label is a run of `M'` of the same length, and the
host's stacks at the end agree with `M`'s on the image of `e` and are untouched elsewhere.
-/

section

namespace MetaMathlibExt.TM2Embedding

open MetaMathlibExt.TM2Program Turing Function

/-- **Stack embedding.** Given a family of stack alphabets $\Gamma$ indexed by the stacks $K$ of a
sub-machine and a family $\Gamma'$ indexed by the stacks $K'$ of a host, a stack embedding
consists of an injective map $e : K \to K'$ renaming the stacks together with, for each stack
$k \in K$, a bijection $\iota_k : \Gamma_k \to \Gamma'_{e(k)}$ from the alphabet of $k$ onto the
alphabet of its image. -/
structure SEmb {K K' : Type} (Γ : K → Type) (Γ' : K' → Type) where
  /-- The stack renaming. -/
  e : K → K'
  /-- Distinct sub-machine stacks go to distinct host stacks. -/
  inj : Injective e
  /-- The alphabet of each sub-machine stack, identified with its host stack's. -/
  ι : ∀ k, Γ k ≃ Γ' (e k)

section Embed

variable {K K' : Type} [DecidableEq K] [DecidableEq K'] {Γ : K → Type} {Γ' : K' → Type}
  {Λ Λ' σ : Type} (E : SEmb Γ Γ') (φ : Λ → Λ')

/-- **Translating a statement along a stack embedding.** Let $E$ be a stack embedding with stack
renaming $e$ and alphabet bijections $\iota_k$, and let $\varphi$ map the sub-machine's labels to
the host's labels. The translation of a sub-machine statement is the host statement obtained
recursively, where $s$ denotes the current state. A push of the symbol $f(s)$ on stack $k$
becomes a push of $\iota_k(f(s))$ on stack $e(k)$. A peek or pop on stack $k$ becomes a peek or
pop on stack $e(k)$ whose result is mapped back by $\iota_k^{-1}$ before the state update. A jump
to label $f(s)$ becomes a jump to $\varphi(f(s))$. State updates, branches and halt are kept, with
their sub-statements translated. -/
def mapS : TM2.Stmt Γ Λ σ → TM2.Stmt Γ' Λ' σ
  | .push k f q => .push (E.e k) (fun s => E.ι k (f s)) (mapS q)
  | .peek k f q => .peek (E.e k) (fun s o => f s (o.map (E.ι k).symm)) (mapS q)
  | .pop k f q => .pop (E.e k) (fun s o => f s (o.map (E.ι k).symm)) (mapS q)
  | .load a q => .load a (mapS q)
  | .branch f q₁ q₂ => .branch f (mapS q₁) (mapS q₂)
  | .goto f => .goto fun s => φ (f s)
  | .halt => .halt

/-- **Embedding of a machine in a host.** Let $E$ be a stack embedding and $\varphi$ a map from
the labels of a machine $M$ to the labels of a host machine $M'$ over the same internal states.
Then $M$ embeds in $M'$ along $E$ and $\varphi$ when, for every label $\ell$ of $M$, either the
statement of $M'$ at $\varphi(\ell)$ is the statement of $M$ at $\ell$ translated along $E$ and
$\varphi$, or the statement of $M$ at $\ell$ is the halt statement (in which case $M'$ may do
anything at $\varphi(\ell)$). -/
def Embeds (M : Λ → TM2.Stmt Γ Λ σ) (M' : Λ' → TM2.Stmt Γ' Λ' σ) : Prop :=
  ∀ l, M' (φ l) = mapS E φ (M l) ∨ M l = .halt

/-- **Agreement of host and sub-machine stacks.** Let $E$ be a stack embedding with stack
renaming $e$ and alphabet bijections $\iota_k$. Stack contents $S$ of the sub-machine and $S'$
of the host agree when, for every sub-machine stack $k$, the host stack $e(k)$ holds the list
obtained from $S(k)$ by applying $\iota_k$ to each symbol. -/
def Agree (S : ∀ k, List (Γ k)) (S' : ∀ k', List (Γ' k')) : Prop :=
  ∀ k, S' (E.e k) = (S k).map (E.ι k)

/-- **Frame condition for a stack embedding.** Let $E$ be a stack embedding with stack renaming
$e$. Two contents $S'$ and $S''$ of the host's stacks satisfy the frame condition when every host
stack $k'$ outside the image of $e$ has the same contents in both: $S''(k') = S'(k')$ whenever
$e(k) \ne k'$ for every sub-machine stack $k$. -/
def Frame (S' S'' : ∀ k', List (Γ' k')) : Prop :=
  ∀ k', (∀ k, E.e k ≠ k') → S'' k' = S' k'

variable {E}

omit [DecidableEq K] [DecidableEq K'] in
theorem Frame.refl (S' : ∀ k', List (Γ' k')) : Frame E S' S' := fun _ _ => rfl

omit [DecidableEq K] [DecidableEq K'] in
theorem Frame.trans {S₁ S₂ S₃ : ∀ k', List (Γ' k')} (h₁ : Frame E S₁ S₂) (h₂ : Frame E S₂ S₃) :
    Frame E S₁ S₃ := fun k' hk => (h₂ k' hk).trans (h₁ k' hk)

omit [DecidableEq K] in
theorem Frame.update (S' : ∀ k', List (Γ' k')) (k : K) (l : List (Γ' (E.e k))) :
    Frame E S' (update S' (E.e k) l) := fun _ hk => update_of_ne (hk k).symm _ _

theorem Agree.update {S : ∀ k, List (Γ k)} {S' : ∀ k', List (Γ' k')} (h : Agree E S S') (k : K)
    (l : List (Γ k)) :
    Agree E (Function.update S k l) (Function.update S' (E.e k) (l.map (E.ι k))) := by
  intro k₂
  by_cases hk : k₂ = k
  · subst hk; simp
  · rw [update_of_ne (E.inj.ne hk), update_of_ne hk]; exact h k₂

/-- **Executing a translated statement.** Let $E$ be a stack embedding with stack renaming $e$, and
let $\varphi$ map sub-machine labels to host labels. Let $q$ be a sub-machine statement, $v$ a
state, $S$ sub-machine stacks and $S'$ host stacks that agree with $S$. Let executing $q$ from
state $v$ and stacks $S$ yield the next label $\ell$ (possibly none), state $w$ and stacks $T$.
Then there are host stacks $T'$ such that executing the translation of $q$ along $E$ and
$\varphi$ from state $v$ and stacks $S'$ yields the next label $\varphi(\ell)$ (none if $\ell$ is
none), state $w$ and stacks $T'$. Moreover $T'$ agrees with $T$, and $S'$, $T'$ satisfy the frame
condition. -/
theorem stepAux_mapS (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (S' : ∀ k', List (Γ' k'))
    (hA : Agree E S S') :
    ∃ T' : ∀ k', List (Γ' k'),
      TM2.stepAux (mapS E φ q) v S' =
        ⟨(TM2.stepAux q v S).l.map φ, (TM2.stepAux q v S).var, T'⟩ ∧
      Agree E (TM2.stepAux q v S).stk T' ∧ Frame E S' T' := by
  induction q generalizing v S S' with
  | push k f q ih =>
      obtain ⟨T', h1, h2, h3⟩ := ih v _ _ (hA.update k (f v :: S k))
      refine ⟨T', ?_, h2, (Frame.update S' k _).trans h3⟩
      simp only [mapS, TM2.stepAux, hA k]
      exact h1
  | peek k f q ih =>
      obtain ⟨T', h1, h2, h3⟩ := ih (f v (S k).head?) S S' hA
      refine ⟨T', ?_, h2, h3⟩
      simp only [mapS, TM2.stepAux, hA k, List.head?_map, Option.map_map, Equiv.symm_comp_self,
        Option.map_id_fun, id_eq]
      exact h1
  | pop k f q ih =>
      obtain ⟨T', h1, h2, h3⟩ := ih (f v (S k).head?) _ _ (hA.update k (S k).tail)
      refine ⟨T', ?_, h2, (Frame.update S' k _).trans h3⟩
      simp only [mapS, TM2.stepAux, hA k, List.head?_map, Option.map_map, Equiv.symm_comp_self,
        Option.map_id_fun, id_eq, ← List.map_tail]
      exact h1
  | load a q ih =>
      obtain ⟨T', h1, h2, h3⟩ := ih (a v) S S' hA
      exact ⟨T', by simpa only [mapS, TM2.stepAux] using h1, h2, h3⟩
  | branch f q₁ q₂ ih₁ ih₂ =>
      cases hf : f v
      · obtain ⟨T', h1, h2, h3⟩ := ih₂ v S S' hA
        exact ⟨T', by simpa only [mapS, TM2.stepAux, hf, Bool.cond_false] using h1,
          by simpa only [TM2.stepAux, hf, Bool.cond_false] using h2, h3⟩
      · obtain ⟨T', h1, h2, h3⟩ := ih₁ v S S' hA
        exact ⟨T', by simpa only [mapS, TM2.stepAux, hf, Bool.cond_true] using h1,
          by simpa only [TM2.stepAux, hf, Bool.cond_true] using h2, h3⟩
  | goto f => exact ⟨S', by simp [mapS, TM2.stepAux], hA, Frame.refl S'⟩
  | halt => exact ⟨S', by simp [mapS, TM2.stepAux], hA, Frame.refl S'⟩

/-- **Run embedding.** Let $E$ be a stack embedding with stack renaming $e$, let $\varphi$ map the
labels of a machine $M$ to those of a host machine $M'$, and suppose $M$ embeds in $M'$ along $E$
and $\varphi$. Suppose $M$ goes in exactly $n$ steps from label $\ell$, state $v$ and stacks $S$ to
a live label $\ell'$, state $v'$ and stacks $T$, where the start may also be the halted
configuration with no label (whose image under $\varphi$ again has no label). If host stacks $S'$
agree with $S$, then there are host stacks $T'$ such that $M'$ goes in exactly $n$ steps from
label $\varphi(\ell)$, state $v$ and stacks $S'$ to label $\varphi(\ell')$, state $v'$ and stacks
$T'$. Moreover $T'$ agrees with $T$, and $S'$, $T'$ satisfy the frame condition: host stacks
outside the image of $e$ are unchanged. -/
theorem run_embed {M : Λ → TM2.Stmt Γ Λ σ} {M' : Λ' → TM2.Stmt Γ' Λ' σ} (hM : Embeds E φ M M') :
    ∀ (n : ℕ) (l : Option Λ) (v : σ) (S : ∀ k, List (Γ k)) (l' : Λ) (v' : σ)
      (T : ∀ k, List (Γ k)) (S' : ∀ k', List (Γ' k')),
      Run M n ⟨l, v, S⟩ ⟨some l', v', T⟩ → Agree E S S' →
      ∃ T' : ∀ k', List (Γ' k'),
        Run M' n ⟨l.map φ, v, S'⟩ ⟨some (φ l'), v', T'⟩ ∧ Agree E T T' ∧ Frame E S' T' := by
  intro n
  induction n with
  | zero =>
      intro l v S l' v' T S' h hA
      simp only [Run, iterate_zero, id_eq, Option.some.injEq, TM2.Cfg.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨S', Run.zero _, hA, Frame.refl S'⟩
  | succ n ih =>
      intro l v S l' v' T S' h hA
      unfold Run at h
      rw [iterate_succ_apply] at h
      rcases l with _ | l
      · have : (flip bind (TM2.step M)) (some (⟨none, v, S⟩ : TM2.Cfg Γ Λ σ)) = none := rfl
        rw [this, iter_none] at h
        exact absurd h (by simp)
      · have e : (flip bind (TM2.step M)) (some (⟨some l, v, S⟩ : TM2.Cfg Γ Λ σ)) =
            some (TM2.stepAux (M l) v S) := rfl
        rw [e] at h
        rcases hM l with hl | hl
        · obtain ⟨T₁, h1, h2, h3⟩ := stepAux_mapS φ (M l) v S S' hA
          obtain ⟨T', r, h4, h5⟩ := ih _ _ _ _ _ _ T₁ h h2
          refine ⟨T', Run.head ?_ r, h4, h3.trans h5⟩
          simp only [Option.map_some, TM2.step, hl, h1]
        · rw [hl] at h
          simp only [TM2.stepAux] at h
          cases n with
          | zero => simp at h
          | succ n =>
              rw [iterate_succ_apply] at h
              have : (flip bind (TM2.step M)) (some (⟨none, v, S⟩ : TM2.Cfg Γ Λ σ)) = none :=
                rfl
              rw [this, iter_none] at h
              exact absurd h (by simp)

/-- **Run embedding for bounded runs.** Let $E$ be a stack embedding with stack renaming $e$, let
$\varphi$ map the labels of a machine $M$ to those of a host machine $M'$, and suppose $M$ embeds
in $M'$ along $E$ and $\varphi$. Suppose $M$ goes in at most $B$ steps from label $\ell$, state $v$
and stacks $S$ to label $\ell'$, state $v'$ and stacks $T$, and host stacks $S'$ agree with $S$.
Then there are host stacks $T'$ such that $M'$ goes in at most $B$ steps from label
$\varphi(\ell)$, state $v$ and stacks $S'$ to label $\varphi(\ell')$, state $v'$ and stacks $T'$.
Moreover $T'$ agrees with $T$, and $S'$, $T'$ satisfy the frame condition: host stacks outside
the image of $e$ are unchanged. -/
theorem runLe_embed {M : Λ → TM2.Stmt Γ Λ σ} {M' : Λ' → TM2.Stmt Γ' Λ' σ} (hM : Embeds E φ M M')
    {B : ℕ} {l : Λ} {v : σ} {S : ∀ k, List (Γ k)} {l' : Λ} {v' : σ} {T : ∀ k, List (Γ k)}
    {S' : ∀ k', List (Γ' k')} (h : RunLe M B ⟨some l, v, S⟩ ⟨some l', v', T⟩) (hA : Agree E S S') :
    ∃ T' : ∀ k', List (Γ' k'),
      RunLe M' B ⟨some (φ l), v, S'⟩ ⟨some (φ l'), v', T'⟩ ∧ Agree E T T' ∧ Frame E S' T' := by
  obtain ⟨n, hn, r⟩ := h
  obtain ⟨T', r', h1, h2⟩ := run_embed φ hM n (some l) v S l' v' T S' r hA
  exact ⟨T', ⟨n, hn, r'⟩, h1, h2⟩

end Embed

end MetaMathlibExt.TM2Embedding

/- END PORT SOURCE library/MathlibExt/Computability/TuringMachine/StackEmbedding.lean -/

/- BEGIN PORT SOURCE adapted/Host.lean SHA256 974e1249c3609b0077c1cec91fb515f7a6d35cbafc76e40c5f779b1ba7bec4ee
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Adaptation notice for the Left to Solve port:
Derived from `library/CSLibExt/Computability/Complexity/Host.lean` at atlas-lean
commit `7d281000a1f0f372adbb3271796ff9166787cb02`.
Changes: retained only the raw reduction host through line 475, removed the
canonical encoding-converter import and unused DenseSAT open, and closed the
section and namespace locally. Original source is preserved separately.
-/


/-!
# Generic hosts for component machines

A Karp reduction or an NP verifier written as a hand-made `TM2` program does its work in a
*component*: a program on a few stacks of its own, started with its input on some of them. To
get a `TM2ComputableInPolyTime` out of it, a *host* must move the input off the canonical input
stack, run the component, empty every work stack and leave exactly the answer on the output
stack. This file builds that host once, for every component.

* `Comp`: a component machine (finitely many stacks and labels, state `Bool`).
* `reduction`: from a component that turns the bits `x` on its stack `cX` into `f x` on its stack
  `cO` within `p |x|` steps, a `TM2ComputableInPolyTime` for `f` on raw bit lists;
  `isPolyTime_reduction` composes it with `DecodeBits.computable` and `EncodeBits.computable`.
* `verifier`: from a component that starts with `x` on `cX` and `w` on `cW` and stops at label
  `yes` or `no` according to `f x w` within `p (|x| + |w|)` steps, a `TM2ComputableInPolyTime` on
  the `x # w` input `Verifier.pairEncode`; `isPolyTime_verifier` composes it with
  `Converter.computable`.

The host stacks are `inp | out | X1 | W1 | comp k`, the component's stacks embedded by
`TM2Embedding.SEmb` with `e := comp`. Phase 0 moves each input block onto its component stack
with two `moveB` passes through a buffer (`X1` or `W1`), so the order is kept, and resets the
state. The component then runs embedded (`runLe_embed`); its exit labels lead to a `cleanS` loop
that empties every stack but the output. The cleanup's length is bounded by the stack sizes,
which the step count bounds (`TM2Composition.length_iter`).
-/

section

namespace Cslib.Complexity.Host

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding

/-- **Component machine.** A component machine consists of a finite type $K$ of stacks with
decidable equality, a finite alphabet $\Gamma_k$ for each stack $k$, a finite type $L$ of labels
with decidable equality, a multi-stack Turing machine program assigning to each label in $L$ a
statement over the alphabets $\Gamma$ and the labels $L$ with Boolean internal state, and a list
of the stacks in which every stack occurs exactly once, so that a host can empty all of them. -/
structure Comp where
  /-- Stack indices. -/
  K : Type
  /-- Decidable equality of stack indices. -/
  [decK : DecidableEq K]
  /-- Finitely many stacks. -/
  [finK : Fintype K]
  /-- Stack alphabets. -/
  Γ : K → Type
  /-- Finite alphabets. -/
  [finΓ : ∀ k, Fintype (Γ k)]
  /-- Labels. -/
  L : Type
  /-- Decidable equality of labels. -/
  [decL : DecidableEq L]
  /-- Finitely many labels. -/
  [finL : Fintype L]
  /-- The program. -/
  prog : L → TM2.Stmt Γ L Bool
  /-- The stacks, listed. -/
  ks : List K
  /-- No stack is listed twice. -/
  ks_nodup : ks.Nodup
  /-- Every stack is listed. -/
  mem_ks : ∀ k, k ∈ ks

instance (c : Comp) : DecidableEq c.K := c.decK
instance (c : Comp) : Fintype c.K := c.finK
instance (c : Comp) (k : c.K) : Fintype (c.Γ k) := c.finΓ k
instance (c : Comp) : DecidableEq c.L := c.decL
instance (c : Comp) : Fintype c.L := c.finL

/-! ### Host stacks, alphabets and labels -/

/-- **Stacks of the generic host.** For a component machine $c$ with stack indices $K$, the host
stacks are an input stack, an output stack, two buffers $X_1$ and $W_1$ used in phase 0 (which
moves the input onto the component's stacks), and one copy of each component stack $k \in K$. -/
inductive HK (c : Comp)
  | inp | out | X1 | W1
  | comp (k : c.K)
  deriving DecidableEq

/-- **The list of host stacks.** For a component machine $c$, the host stacks are listed as the
input stack, the output stack, the two buffer stacks $X_1$ and $W_1$, and then the host's copies
of the stacks of $c$, in the order of the list of stacks that $c$ carries. -/
def allKs (c : Comp) : List (HK c) := .inp :: .out :: .X1 :: .W1 :: c.ks.map .comp

theorem allKs_nodup (c : Comp) : (allKs c).Nodup := by
  have h : (c.ks.map HK.comp).Nodup := c.ks_nodup.map fun _ _ h => HK.comp.inj h
  simp [allKs, h]

theorem mem_allKs {c : Comp} (k : HK c) : k ∈ allKs c := by
  cases k <;> simp [allKs, c.mem_ks]

/-- Finitely many host stacks. -/
instance (c : Comp) : Fintype (HK c) := Fintype.ofList (allKs c) mem_allKs

/-- **Alphabets of the generic host.** For a component machine $c$ with stack alphabets
$(\Gamma_k)_k$ and a type $\alpha$, the alphabet of a host stack is $\alpha$ on the input stack,
$\Gamma_k$ on the host copy of the component's stack $k$, and the booleans on the output stack and
on the two phase-0 buffers. -/
abbrev HΓ (c : Comp) (α : Type) : HK c → Type
  | .inp => α
  | .comp k => c.Γ k
  | _ => Bool

/-- **Phase-0 labels of the generic host.** The six labels of a host's phase 0, which moves the
input onto the component's stacks: two for the two passes that move the first block $x$, one that
drops the separator, two for the two passes that move the second block $w$, and one that resets
the state and starts the component. -/
inductive P0 | m1 | m2 | sep | m3 | m4 | go
  deriving DecidableEq

/-- Finitely many phase-0 labels. -/
instance P0.instFintypeEnumFix : Fintype P0 where
  elems := ⟨↑[P0.m1, .m2, .sep, .m3, .m4, .go], by decide⟩
  complete := fun x => by cases x <;> decide

/-- **Labels of the generic host.** For a component machine $c$ with labels $L$, and with $P_0$ the
set of phase-0 labels, the host labels are one label for each $p \in P_0$, one copy of each
component label $l \in L$, and, for each boolean answer $a$, a cleanup label and an output label
carrying $a$. -/
inductive HLab (c : Comp)
  | ph (p : P0)
  | comp (l : c.L)
  | clean (ans : Bool)
  | fin (ans : Bool)
  deriving DecidableEq

/-- **Labels of the generic host as a sum type.** For a component machine $c$ with labels $L$, let
$P_0$ be the set of phase-0 labels and $B = \{\mathrm{false}, \mathrm{true}\}$. The host labels of
$c$ are in bijection with the disjoint union $P_0 \sqcup L \sqcup B \sqcup B$: the phase-0 label
$p$ corresponds to $p$, the host copy of the component label $l$ to $l$, the cleanup label with
answer $a$ to $a$ in the first copy of $B$, and the output label with answer $a$ to $a$ in the
second copy of $B$.

The bijection shows that there are finitely many host labels. -/
def HLab.equiv (c : Comp) : HLab c ≃ P0 ⊕ c.L ⊕ Bool ⊕ Bool where
  toFun
    | .ph p => .inl p | .comp l => .inr (.inl l) | .clean a => .inr (.inr (.inl a))
    | .fin a => .inr (.inr (.inr a))
  invFun
    | .inl p => .ph p | .inr (.inl l) => .comp l | .inr (.inr (.inl a)) => .clean a
    | .inr (.inr (.inr a)) => .fin a
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with p | l | a | a <;> rfl

/-- Finitely many host labels. -/
instance (c : Comp) : Fintype (HLab c) := Fintype.ofEquiv _ (HLab.equiv c).symm

/-- **The component's stacks inside a host.** For a component machine $c$ and an input alphabet
$\alpha$, the stack embedding of $c$ into the host over $\alpha$ sends each stack $k$ of $c$ to
the host's copy of $k$, whose alphabet is the alphabet $\Gamma_k$ of $k$, and identifies the two
alphabets by the identity. Distinct stacks have distinct copies, so the embedding is injective. -/
def emb (c : Comp) (α : Type) : SEmb c.Γ (HΓ c α) where
  e := .comp
  inj _ _ h := HK.comp.inj h
  ι _ := Equiv.refl _

/-- **Agreement with the embedded component.** Let $c$ be a component machine and $\alpha$ an
input alphabet. For stack contents $S$ of $c$ and stack contents $T$ of the host over $\alpha$,
$T$ agrees with $S$ under the embedding of the component's stacks into the host if and only if,
for every stack $k$ of $c$, the host's copy of $k$ holds exactly $S(k)$. -/
theorem agree_emb {c : Comp} {α : Type} {S : ∀ k, List (c.Γ k)} {T : ∀ k, List (HΓ c α k)} :
    Agree (emb c α) S T ↔ ∀ k, T (.comp k) = S k := by
  refine forall_congr' fun k => ?_
  change T (.comp k) = (S k).map id ↔ _
  rw [List.map_id]

/-! ### Generic pieces of a host run -/

/-- **Moving a bit block through a buffer.** Let $a$, $t$, $b$ be pairwise distinct stacks of a
program $M$ with Boolean state, and let $l_1$, $l_2$, $l_3$ be labels such that $M$ runs at $l_1$
the bit-moving loop from $a$ to $t$ with decoder $d$ and encoder $g_t$, looping at $l_1$ and
exiting to $l_2$, and at $l_2$ the bit-moving loop from $t$ to $b$ with decoder $d_t$ and encoder
$g$, looping at $l_2$ and exiting to $l_3$, where $d_t$ decodes $g_t(y)$ to $y$ for every bit $y$.
Let $x = x_1 \cdots x_n$ be a bit list and $S$ stack contents in which $a$ holds a bit block for
$x$ under $d$ followed by a rest $A$ that ends a bit block under $d$, and $t$ is empty. Then for
every state $v$ there are a state $v'$ and stack contents $S'$ such that $M$ runs in exactly
$2n + 2$ steps from label $l_1$, state $v$ and stacks $S$ to label $l_3$, state $v'$ and stacks
$S'$, where $S'(a) = A$, $S'(t)$ is empty, $S'(b)$ is $g(x_1), \dots, g(x_n)$ (top first)
followed by $S(b)$, and $S'(k) = S(k)$ for every other stack $k$. -/
theorem move2_run {K Λ : Type} [DecidableEq K] {Γ : K → Type} {M : Λ → TM2.Stmt Γ Λ Bool}
    {a t b : K} {d : Γ a → Option Bool} {gt : Bool → Γ t} {dt : Γ t → Option Bool}
    {g : Bool → Γ b} {l₁ l₂ l₃ : Λ} (h₁ : M l₁ = moveB a t d gt l₁ l₂)
    (h₂ : M l₂ = moveB t b dt g l₂ l₃) (hat : a ≠ t) (htb : t ≠ b) (hab : a ≠ b)
    (hdt : ∀ y, dt (gt y) = some y) (x : List Bool) (xs A : List (Γ a)) (v : Bool)
    (S : ∀ k, List (Γ k)) (hS : S a = xs ++ A) (hxs : IsBitBlock d xs x)
    (hA : EndsBitBlock d A) (ht : S t = []) :
    ∃ v' S', Run M (2 * x.length + 2) ⟨some l₁, v, S⟩ ⟨some l₃, v', S'⟩ ∧ S' a = A ∧
      S' t = [] ∧ S' b = x.map g ++ S b ∧ ∀ k, k ≠ a → k ≠ t → k ≠ b → S' k = S k := by
  obtain ⟨v₁, S₁, r₁, h1a, h1t, h1k⟩ := moveB_run h₁ hat x xs A v S hS hxs hA
  obtain ⟨v₂, S₂, r₂, h2t, h2b, h2k⟩ := moveB_run h₂ htb x.reverse (x.map gt).reverse [] v₁ S₁
    (by rw [h1t, ht]) (by simp [IsBitBlock, List.map_reverse, hdt])
    (by simp [EndsBitBlock])
  refine ⟨v₂, S₂, (r₁.trans r₂).of_eq (by simp; omega), ?_, h2t, ?_, ?_⟩
  · rw [h2k a hat hab, h1a]
  · rw [h2b, h1k b hab.symm htb.symm]; simp [List.map_reverse]
  · intro k hka hkt hkb; rw [h2k k hkt hkb, h1k k hka hkt]

/-- **Cleanup stacks of the generic host.** For a component machine $c$ and a host stack $o$, the
cleanup stacks are the list of all host stacks with $o$ removed, in the order of the list of
host stacks. The cleanup empties these stacks and leaves the output stack $o$. -/
def cleanKs (c : Comp) (o : HK c) : List (HK c) := (allKs c).filter (· ≠ o)

theorem cleanKs_nodup (c : Comp) (o : HK c) : (cleanKs c o).Nodup := (allKs_nodup c).filter _

/-- **Membership in the cleanup stacks of the generic host.** For a component machine $c$ and host
stacks $o$ and $k$, the stack $k$ belongs to the list of stacks that the cleanup for the output
stack $o$ empties if and only if $k \ne o$. -/
theorem mem_cleanKs {c : Comp} {o k : HK c} : k ∈ cleanKs c o ↔ k ≠ o := by
  simp [cleanKs, mem_allKs]

/-- **Cleanup in a host.** Let $c$ be a component machine, $\alpha$ an input alphabet, $o$ a host
stack, $a$ a bit, and $M$ a host program with Boolean state whose statement at the cleanup label
for $a$ is the cleanup round on the list of all host stacks with $o$ removed, kept in the order
of the list of host stacks, repeating at the cleanup label for $a$ and exiting to the output
label for $a$. If $S$ assigns to every host stack at most $m$ symbols, then for every state $v$,
$M$ runs from the cleanup label for $a$ with state $v$ and stacks $S$ to the output label for $a$
in at most $m + 1$ steps, ending with state false, stack $o$ holding $S(o)$ and every other stack
empty. -/
theorem cleanup_run {c : Comp} {α : Type} {M : HLab c → TM2.Stmt (HΓ c α) (HLab c) Bool}
    {o : HK c} {ans : Bool} (hM : M (.clean ans) = cleanS (cleanKs c o) (.clean ans) (.fin ans))
    (m : ℕ) (v : Bool) (S : ∀ k, List (HΓ c α k)) (hl : ∀ k, (S k).length ≤ m) :
    RunLe M (m + 1) ⟨some (.clean ans), v, S⟩
      ⟨some (.fin ans), false, update (fun _ => []) o (S o)⟩ := by
  have h := clean_run hM (cleanKs_nodup c o) m v S (fun k _ => hl k)
  have e : (fun k => if k ∈ cleanKs c o then [] else S k) = update (fun _ => []) o (S o) := by
    funext k
    by_cases hk : k = o
    · subst hk; simp [mem_cleanKs]
    · simp [mem_cleanKs, hk]
  rwa [e] at h

/-- **Stack lengths grow by at most the push bound per step.** Let $M$ be a finite multi-stack
Turing machine with push bound $B$. If every stack of $S$ has length at most $N$ and $M$ runs in
$n$ steps from a configuration with some label, state $v$ and stacks $S$ to a configuration with
some label, state $v'$ and stacks $S'$, then every stack of $S'$ has length at most $N + Bn$. -/
theorem stk_length_le (M : FinTM2) {n N : ℕ} {S S' : ∀ k, List (M.Γ k)} {v v' : M.σ}
    {l l' : M.Λ} (hS : ∀ k, (S k).length ≤ N) (h : Run M.m n ⟨some l, v, S⟩ ⟨some l', v', S'⟩) :
    ∀ k, (S' k).length ≤ N + TM2Composition.pushBound M * n := fun k =>
  (TM2Composition.length_iter M k n _ _ h).trans (Nat.add_le_add_right (hS k) _)

/-- **Initial configuration of a finite multi-stack machine.** For a finite multi-stack Turing
machine $M$ with input stack $k_0$, main label $\lambda_0$ and initial internal state $\sigma_0$,
and a list $l$ over the alphabet of $k_0$, the initial configuration of $M$ on $l$ has current
label $\lambda_0$, internal state $\sigma_0$, the list $l$ on $k_0$ and every other stack empty. -/
theorem initList_eq (M : FinTM2) (l : List (M.Γ M.k₀)) :
    initList M l = ⟨some M.main, M.initialState, update (fun _ => []) M.k₀ l⟩ := by
  rw [TM2Composition.update_nil_eq_initList]
  rfl

/-- **Halting configuration of a finite multi-stack machine.** For a finite multi-stack Turing
machine $M$ with output stack $k_1$ and initial internal state $\sigma_0$, and a list $l$ over the
alphabet of $k_1$, the halting configuration of $M$ with output $l$ has no current label, internal
state $\sigma_0$, the list $l$ on $k_1$ and every other stack empty. -/
theorem haltList_eq (M : FinTM2) (l : List (M.Γ M.k₁)) :
    haltList M l = ⟨none, M.initialState, update (fun _ => []) M.k₁ l⟩ := by
  simp only [haltList]
  congr 1
  funext k
  by_cases h : k = M.k₁
  · subst h; simp
  · simp [h]

/-- **Stack lengths when only one stack is filled.** Let $c$ be a component machine and consider
its host with input alphabet $\alpha$. If a host stack $o$ holds a list $l$ and every other host
stack is empty, then every host stack has length at most the length of $l$. -/
theorem update_length_le {c : Comp} {α : Type} (o : HK c) (l : List (HΓ c α o)) :
    ∀ k, (update (fun _ => []) o l k).length ≤ l.length := by
  intro k
  by_cases h : k = o
  · subst h; simp
  · simp [h]

/-! ### The reduction host -/

section Reduction

variable (c : Comp) (cX cO : c.K) (gX : Bool → c.Γ cX) (start done : c.L)

/-- **Component labels in the reduction host.** For a component with exit label $\mathit{done}$,
the label $\mathit{done}$ is sent to the host's cleanup label with answer false, and every other
component label $l$ to the host label that runs the component at $l$. -/
def φR (l : c.L) : HLab c := if l = done then .clean false else .comp l

/-- **Reduction host program.** The program of the reduction host for a component with stacks
$c_X$ and $c_O$, an encoding $g_X$ of bits as symbols of $c_X$ and labels $\mathit{start}$ and
$\mathit{done}$. Phase 0 moves the whole input stack onto the buffer $X_1$ with the bit-moving
loop, then moves $X_1$ onto the host's copy of $c_X$ re-encoded by $g_X$ (so in the original
order), then sets the state to false and goes to $\mathit{start}$, or to the cleanup if
$\mathit{start} = \mathit{done}$. At the host label of a component label $l$ it runs the
component's statement at $l$ on the host's copies of the component stacks, with every jump to
$\mathit{done}$ sent to the cleanup. The cleanup pops every stack other than the copy of $c_O$
once per round, repeating while something was popped, and then goes to the final label, which
halts. The phase-0 labels for a separator and a second block halt. -/
def rprog : HLab c → TM2.Stmt (HΓ c Bool) (HLab c) Bool
  | .ph .m1 => moveB (Γ := HΓ c Bool) .inp .X1 some id (.ph .m1) (.ph .m2)
  | .ph .m2 => moveB (Γ := HΓ c Bool) .X1 (.comp cX) some gX (.ph .m2) (.ph .go)
  | .ph .go => .load (fun _ => false) (.goto fun _ => φR c done start)
  | .ph .sep | .ph .m3 | .ph .m4 => .halt
  | .comp l => mapS (emb c Bool) (φR c done) (c.prog l)
  | .clean _ => cleanS (cleanKs c (.comp cO)) (.clean false) (.fin false)
  | .fin _ => .halt

/-- **Reduction host machine.** The reduction host as a finite multi-stack Turing machine: its
stacks are the host stacks with the host alphabets for bit input, its labels are the host labels,
its state is a bit starting at false, its program is the reduction host program started at the
first phase-0 label, its input stack is the input stack (raw bits) and its output stack is the
host's copy of the component's stack $c_O$. -/
def rtm : FinTM2 where
  K := HK c
  k₀ := .inp
  k₁ := .comp cO
  Γ := HΓ c Bool
  Λ := HLab c
  main := .ph .m1
  σ := Bool
  initialState := false
  Γk₀Fin := (inferInstance : Fintype Bool)
  m := rprog c cX cO gX start done

/-- **Step bound of the reduction host.** Let $c$ be a component machine with stacks $c_X$ and
$c_O$, an encoding $g_X$ of bits as symbols of $c_X$ and labels $\mathit{start}$ and
$\mathit{done}$, and let $B$ be the push bound of the reduction host machine built from these
data. For a polynomial $p$ with natural-number coefficients, the step bound of the reduction host
is the polynomial in the variable $X$
$$(B + 1)(2X + 3 + p) + X + 2.$$

At an input length $n$ it counts phase 0 and the component, at most $2n + 3 + p(n)$ steps, then
the cleanup, which takes at most one step more than the longest stack, of length at most $n$
plus $B$ times the steps so far, and the halt. -/
noncomputable def rtime (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C (TM2Composition.pushBound (rtm c cX cO gX start done) + 1) *
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 3 + p) + Polynomial.X + Polynomial.C 2

theorem rtime_eval (p : Polynomial ℕ) (n : ℕ) :
    (rtime c cX cO gX start done p).eval n =
      (2 * n + 3 + p.eval n) +
        (n + TM2Composition.pushBound (rtm c cX cO gX start done) * (2 * n + 3 + p.eval n)) +
          2 := by
  simp only [rtime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  ring

variable {c cX cO gX start done}

/-- **The reduction host embeds the component.** Let $c$ be a component machine with stacks
$c_X$ and $c_O$, a map $g_X$ from bits to the alphabet of $c_X$, and labels $s$ and $d$,
and suppose that $c$ halts at $d$. Rename the labels of $c$ by sending $d$ to the cleanup label
with answer false and every other label $l$ to the host's copy of $l$, and embed the stacks of
$c$ as the host's copies over the bit input alphabet. Then the reduction host built from
$c_X$, $c_O$, $g_X$, $s$ and $d$ embeds $c$: for every label $l$ of $c$, either $c$ halts at
$l$, or the host's statement at the renamed label of $l$ is the statement of $c$ at $l$ with
stacks and labels translated. -/
theorem embeds_rprog (hdone : c.prog done = .halt) :
    Embeds (emb c Bool) (φR c done) c.prog (rprog c cX cO gX start done) := by
  intro l
  by_cases h : l = done
  · subst h; exact .inr hdone
  · left
    rw [show φR c done l = .comp l by simp [φR, h]]
    rfl

/-- **The reduction host's run on one input.** Let $c$ be a component with stacks $c_X$ and $c_O$,
an encoding $g_X$ of bits as symbols of $c_X$, an identification $e_O$ of the alphabet of $c_O$
with the bits, and labels $\mathit{start}$ and $\mathit{done}$, where the component halts at
$\mathit{done}$. Let $p$ be a polynomial with natural-number coefficients and $x$, $o$ bit lists,
and suppose that the component, started at $\mathit{start}$ with state false, with $x$ encoded by
$g_X$ on $c_X$ and every other stack empty, reaches $\mathit{done}$ within $p(|x|)$ steps with
some state and stacks in which $c_O$ holds $o$ translated symbol by symbol by $e_O^{-1}$. Then the
reduction host program, started at its first phase-0 label with state false, $x$ on the input
stack and every other stack empty, halts within $T(|x|)$ steps, where $T$ is the reduction host's
step bound for $p$, with state false, $o$ translated by $e_O^{-1}$ on the host's copy of $c_O$ and
every other stack empty. -/
theorem rprog_run_at (eO : c.Γ cO ≃ Bool) (out : List Bool) (p : Polynomial ℕ)
    (hdone : c.prog done = .halt) (x : List Bool)
    (hrun : ∃ v S', RunLe c.prog (p.eval x.length)
      ⟨some start, false, update (fun _ => []) cX (x.map gX)⟩ ⟨some done, v, S'⟩ ∧
        S' cO = out.map eO.symm) :
    RunLe (rprog c cX cO gX start done) ((rtime c cX cO gX start done p).eval x.length)
      ⟨some (.ph .m1), false, update (fun _ => []) .inp x⟩
      ⟨none, false, update (fun _ => []) (.comp cO) (out.map eO.symm)⟩ := by
  set S₀ : ∀ k, List (HΓ c Bool k) := update (fun _ => []) .inp x with hS₀
  obtain ⟨v₁, S₁, r₁, -, -, h1b, h1k⟩ := move2_run (M := rprog c cX cO gX start done)
    (a := .inp) (t := .X1) (b := .comp cX) (d := some) (gt := id) (dt := some) (g := gX)
    (l₁ := .ph .m1) (l₂ := .ph .m2) (l₃ := .ph .go) rfl rfl (by simp) (by simp) (by simp)
    (fun _ => rfl) x x [] false S₀ (by simp [hS₀]) rfl rfl (by simp [hS₀])
  have r₂ : Run (rprog c cX cO gX start done) 1 ⟨some (.ph .go), v₁, S₁⟩
      ⟨some (φR c done start), false, S₁⟩ := Run.single rfl
  have hag : Agree (emb c Bool) (update (fun _ => []) cX (x.map gX)) S₁ := by
    rw [agree_emb]
    intro k
    by_cases hk : k = cX
    · subst hk; rw [update_self, h1b]; simp [hS₀]
    · rw [update_of_ne hk, h1k _ (by simp) (by simp) (by simpa using hk)]; simp [hS₀]
  obtain ⟨v, S', hr, hO⟩ := hrun
  obtain ⟨T₁, ⟨n₁, hn₁, r₃⟩, hag₁, -⟩ := runLe_embed (φR c done) (embeds_rprog hdone) hr hag
  rw [show φR c done done = .clean false by simp [φR]] at r₃
  have r := (r₁.trans r₂).trans r₃
  have hl := stk_length_le (rtm c cX cO gX start done) (N := x.length)
    (update_length_le (c := c) (α := Bool) .inp x) r
  obtain ⟨n₄, hn₄, r₄⟩ := cleanup_run (M := rprog c cX cO gX start done) (o := .comp cO)
    (ans := false) rfl _ v T₁ hl
  have hT : T₁ (.comp cO) = out.map eO.symm := by rw [agree_emb.1 hag₁ cO, hO]
  rw [hT] at r₄
  have r₅ : Run (rprog c cX cO gX start done) 1
      ⟨some (.fin false), false, update (fun _ => []) (.comp cO) (out.map eO.symm)⟩
      ⟨none, false, update (fun _ => []) (.comp cO) (out.map eO.symm)⟩ := Run.single rfl
  refine ⟨_, ?_, (r.trans r₄).trans r₅⟩
  rw [rtime_eval]
  have h2 := Nat.mul_le_mul_left (TM2Composition.pushBound (rtm c cX cO gX start done))
    (show 2 * x.length + 2 + 1 + n₁ ≤ 2 * x.length + 3 + p.eval x.length by omega)
  omega

/-- **The reduction host's run.** Let $c$ be a component with stacks $c_X$ and $c_O$, an encoding
$g_X$ of bits as symbols of $c_X$, an identification $e_O$ of the alphabet of $c_O$ with the bits,
and labels $\mathit{start}$ and $\mathit{done}$, where the component halts at $\mathit{done}$. Let
$f$ be a function from bit lists to bit lists and $p$ a polynomial with natural-number
coefficients, and suppose that for every bit list $y$ the component, started at $\mathit{start}$
with state false, with $y$ encoded by $g_X$ on $c_X$ and every other stack empty, reaches
$\mathit{done}$ within $p(|y|)$ steps with some state and stacks in which $c_O$ holds $f(y)$
translated symbol by symbol by $e_O^{-1}$. Then for every bit list $x$ the reduction host program,
started at its first phase-0 label with state false, $x$ on the input stack and every other stack
empty, halts within $T(|x|)$ steps, where $T$ is the reduction host's step bound for $p$, with
state false, $f(x)$ translated by $e_O^{-1}$ on the host's copy of $c_O$ and every other stack
empty. -/
theorem rprog_run (eO : c.Γ cO ≃ Bool) (f : List Bool → List Bool) (p : Polynomial ℕ)
    (hdone : c.prog done = .halt)
    (hrun : ∀ x, ∃ v S', RunLe c.prog (p.eval x.length)
      ⟨some start, false, update (fun _ => []) cX (x.map gX)⟩ ⟨some done, v, S'⟩ ∧
        S' cO = (f x).map eO.symm)
    (x : List Bool) :
    RunLe (rprog c cX cO gX start done) ((rtime c cX cO gX start done p).eval x.length)
      ⟨some (.ph .m1), false, update (fun _ => []) .inp x⟩
      ⟨none, false, update (fun _ => []) (.comp cO) ((f x).map eO.symm)⟩ :=
  rprog_run_at eO (f x) p hdone x (hrun x)

/-- **Reduction host.** Let $c$ be a component with stacks $c_X$ and $c_O$, an encoding $g_X$ of
bits as symbols of $c_X$, an identification $e_O$ of the alphabet of $c_O$ with the bits, and
labels $\mathit{start}$ and $\mathit{done}$, where the component halts at $\mathit{done}$. Let $f$
be a function from bit lists to bit lists and $p$ a polynomial with natural-number coefficients.
Suppose that for every bit list $x$ the component, started at $\mathit{start}$ with state false,
with $x$ encoded by $g_X$ on $c_X$ and every other stack empty, reaches $\mathit{done}$ within
$p(|x|)$ steps with some state and stacks in which $c_O$ holds $f(x)$ translated symbol by symbol
by $e_O^{-1}$. Then $f$ is computable in polynomial time on raw bit lists (the identity as input
and output encoding): by the reduction host machine, with the bits as input alphabet, $e_O$ as
output alphabet and the reduction host's step bound for $p$ as time bound. -/
noncomputable def reduction (eO : c.Γ cO ≃ Bool) (f : List Bool → List Bool) (p : Polynomial ℕ)
    (hdone : c.prog done = .halt)
    (hrun : ∀ x, ∃ v S', RunLe c.prog (p.eval x.length)
      ⟨some start, false, update (fun _ => []) cX (x.map gX)⟩ ⟨some done, v, S'⟩ ∧
        S' cO = (f x).map eO.symm) :
    TM2ComputableInPolyTime (fun l : List Bool => l) (fun l : List Bool => l) f where
  tm := rtm c cX cO gX start done
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := eO
  time := rtime c cX cO gX start done p
  outputsFun := fun x => by
    have h := rprog_run eO f p hdone hrun x
    unfold RunLe at h
    refine ⟨⟨Classical.choose h, ?_⟩, (Classical.choose_spec h).1⟩
    erw [List.map_id, initList_eq, Option.map_some, haltList_eq]
    exact (Classical.choose_spec h).2

end Reduction

end Cslib.Complexity.Host

/- END PORT SOURCE adapted/Host.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Compile/Machine.lean SHA256 96761b41d46041b5cac2ce80364f2292b3b8b3ed7d6134f737dc9ac2a3aba254
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# The multi-stack machine of a flat binary register program

A `TM2` component (`Host.Comp`) running flat code `G : ℕ → Option (Ins R)` with `N + 1`
addresses. Every stack holds bits and the state is one bit.

* Stacks: one stack `reg i` per register (its bits, least significant on top), the operand
  stacks `A` and `B`, the scratch stack `T`, the input stack `X` and the output stack `O`.
* Input (`inp1`–`inp3`): move the raw input bits from `X` to the input register through `T`,
  adding a final `true` when the input ends in `false` (`inRep`).
* Instruction at address `pc` (labels carrying `pc`): copy the first operand register onto `A`
  and the second onto `B` through `T` (`cpA1`, `cpA2`, `cpB1`, `cpB2`), run the operation's
  transducer from `A` and `B` onto `T` (`tr pc q`); for a statement, clear the target register
  (`clr`) and move `T` onto it (`mv`) or, when the transducer rejects (truncated subtraction
  below zero), drain `T` (`drT`), and go to the successor address; for a condition, jump on the
  transducer's final Boolean. An address without an instruction halts the program: it goes to
  `out`.
* Output (`out`): scan the output register for a set bit and push the answer onto `O`; then
  `done`.
-/

section

namespace Cslib.Complexity.BinReg.Compile

open Turing Function MetaMathlibExt.TM2Program

/- **Stacks of the register machine.** One stack per register, the operand stacks `A` and `B`,
the scratch stack `T`, the input stack `X` and the output stack `O`. -/
inductive Stk (R : ℕ)
  | reg (i : Fin R)
  | A | B | T | X | O
  deriving DecidableEq

/- **All stacks, listed.** -/
def Stk.all (R : ℕ) : List (Stk R) := .X :: .O :: .A :: .B :: .T :: (List.finRange R).map .reg

/- **No stack is listed twice.** -/
theorem Stk.all_nodup (R : ℕ) : (Stk.all R).Nodup := by
  have h : ((List.finRange R).map Stk.reg).Nodup :=
    (List.nodup_finRange R).map fun _ _ h => Stk.reg.inj h
  simp [Stk.all, h]

/- **Every stack is listed.** -/
theorem Stk.mem_all {R : ℕ} (k : Stk R) : k ∈ Stk.all R := by
  cases k <;> simp [Stk.all]

/- **Finitely many stacks.** -/
instance (R : ℕ) : Fintype (Stk R) := Fintype.ofList (Stk.all R) Stk.mem_all

/- **Labels of the register machine.** Three input labels, the labels of the instruction at
each address `pc ≤ N` (with the transducer state for `tr` and the transducer's final Boolean for
`clr`), the output label and the final label. -/
inductive Lab (N : ℕ)
  | inp1 | inp2 | inp3
  | cpA1 (pc : Fin (N + 1)) | cpA2 (pc : Fin (N + 1)) | cpB1 (pc : Fin (N + 1))
  | cpB2 (pc : Fin (N + 1)) | tr (pc : Fin (N + 1)) (q : Q) | clr (pc : Fin (N + 1)) (r : Bool)
  | mv (pc : Fin (N + 1)) | drT (pc : Fin (N + 1))
  | out | done
  deriving DecidableEq, Fintype

variable {R : ℕ} (N : ℕ)

/- **Addresses as labels.** An address, cut off at `N`. -/
def toPc (n : ℕ) : Fin (N + 1) := ⟨min n N, by omega⟩

/- **Addresses up to `N` are kept.** -/
theorem toPc_val {n : ℕ} (h : n ≤ N) : (toPc N n).val = n := by simp [toPc, h]

variable {N}

/- **Exit of an instruction's transducer.** A statement clears its target next; a condition
jumps to its first target on `true` and its second on `false`. -/
def exitL (pc : Fin (N + 1)) : Ins R → Bool → Lab N
  | .prim .., r => .clr pc r
  | .cond _ _ _ tt ff, r => .cpA1 (toPc N (if r then tt else ff))

/- **Marking a decoded input.** If the top of `T` (the last input bit) is `false`, push `true`
onto the input register; then go to `inp3`. -/
def markS (iIn : Fin R) : TM2.Stmt (BΓ (Stk R)) (Lab N) Bool :=
  .peek .T (fun _ o => decide (o = some false)) <| .branch id
    (.push (.reg iIn) (fun _ => true) <| .goto fun _ => .inp3) (.goto fun _ => .inp3)

variable (N)

/- **Program of the register machine** for flat code `G`, input register `iIn` and output
register `iOut`. -/
def mprog (G : ℕ → Option (Ins R)) (iIn iOut : Fin R) :
    Lab N → TM2.Stmt (BΓ (Stk R)) (Lab N) Bool
  | .inp1 => moveB (Γ := BΓ (Stk R)) .X .T some id .inp1 .inp2
  | .inp2 => markS iIn
  | .inp3 => moveB (Γ := BΓ (Stk R)) .T (.reg iIn) some id .inp3 (.cpA1 (toPc N 0))
  | .cpA1 pc => match G pc.val with
      | none => .goto fun _ => .out
      | some ins => moveB (Γ := BΓ (Stk R)) (.reg ins.j) .T some id (.cpA1 pc) (.cpA2 pc)
  | .cpA2 pc => match G pc.val with
      | none => .halt
      | some ins => move2 .T (.reg ins.j) .A (.cpA2 pc) (.cpB1 pc)
  | .cpB1 pc => match G pc.val with
      | none => .halt
      | some ins => moveB (Γ := BΓ (Stk R)) (.reg ins.k) .T some id (.cpB1 pc) (.cpB2 pc)
  | .cpB2 pc => match G pc.val with
      | none => .halt
      | some ins => move2 .T (.reg ins.k) .B (.cpB2 pc) (.tr pc (start ins.op))
  | .tr pc q => match G pc.val with
      | none => .halt
      | some ins => readAB .A .B (trAct ins.op q .T (exitL pc ins) (Lab.tr pc))
  | .clr pc r => match G pc.val with
      | some (.prim _ i _ _ _) => drain (.reg i) (.clr pc r) (if r then .mv pc else .drT pc)
      | _ => .halt
  | .mv pc => match G pc.val with
      | some (.prim _ i _ _ next) =>
          moveB (Γ := BΓ (Stk R)) .T (.reg i) some id (.mv pc) (.cpA1 (toPc N next))
      | _ => .halt
  | .drT pc => match G pc.val with
      | some (.prim _ _ _ _ next) => drain .T (.drT pc) (.cpA1 (toPc N next))
      | _ => .halt
  | .out => scanS (.reg iOut) .O .out .done
  | .done => .halt

/- **The register machine as a component.** The component for the decider host: the stacks,
alphabets, labels and program above. -/
def comp (G : ℕ → Option (Ins R)) (iIn iOut : Fin R) : Host.Comp where
  K := Stk R
  Γ := BΓ (Stk R)
  L := Lab N
  prog := mprog N G iIn iOut
  ks := Stk.all R
  ks_nodup := Stk.all_nodup R
  mem_ks := Stk.mem_all

end Cslib.Complexity.BinReg.Compile

/- END PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Compile/Machine.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Compile/Instr.lean SHA256 b58aab853048b7748255abf0083b6e2d49780e2ade963103da194ea584d93d19
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# One instruction of the register machine

From a configuration that represents a register file `σ` with registers of at most `B` bits
(`Good`), the register machine executes the instruction at an address in at most `8 B + 8`
steps: a statement updates its target register (`prim_run`), a condition jumps on its value
(`cond_run`).
-/

section

namespace Cslib.Complexity.BinReg.Compile

open Turing Function MetaMathlibExt.TM2Program

/- **Stack contents of the register machine.** -/
abbrev Stks (R : ℕ) := ∀ k : Stk R, List (BΓ (Stk R) k)

variable {R N : ℕ} {G : ℕ → Option (Ins R)} {iIn iOut : Fin R}

/- **Stacks representing a register file.** Register `i` holds a bit list of value `σ i` and
at most `B` bits, and the operand, scratch, input and output stacks are empty. -/
structure Good (S : Stks R) (σ : Regs R) (B : ℕ) : Prop where
  val : ∀ i, bv (S (.reg i)) = σ i
  len : ∀ i, (S (.reg i)).length ≤ B
  eA : S .A = []
  eB : S .B = []
  eT : S .T = []
  eX : S .X = []
  eO : S .O = []

/- **Representations allow longer registers.** A representation with registers of at most `B` bits
has registers of at most any `B' ≥ B` bits. -/
theorem Good.mono {S : Stks R} {σ : Regs R} {B B' : ℕ} (h : Good S σ B) (hB : B ≤ B') :
    Good S σ B' :=
  ⟨h.val, fun i => (h.len i).trans hB, h.eA, h.eB, h.eT, h.eX, h.eO⟩

/-! ### The program at the labels of an instruction -/

section Eqns

variable {p : Fin (N + 1)} {ins : Ins R}

/- **Copying the first operand, first pass.** -/
theorem mprog_cpA1 (hG : G p.val = some ins) :
    mprog N G iIn iOut (.cpA1 p) =
      moveB (Γ := BΓ (Stk R)) (.reg ins.j) .T some id (.cpA1 p) (.cpA2 p) := by
  simp [mprog, hG]

/- **Copying the first operand, second pass.** -/
theorem mprog_cpA2 (hG : G p.val = some ins) :
    mprog N G iIn iOut (.cpA2 p) = move2 .T (.reg ins.j) .A (.cpA2 p) (.cpB1 p) := by
  simp [mprog, hG]

/- **Copying the second operand, first pass.** -/
theorem mprog_cpB1 (hG : G p.val = some ins) :
    mprog N G iIn iOut (.cpB1 p) =
      moveB (Γ := BΓ (Stk R)) (.reg ins.k) .T some id (.cpB1 p) (.cpB2 p) := by
  simp [mprog, hG]

/- **Copying the second operand, second pass.** -/
theorem mprog_cpB2 (hG : G p.val = some ins) :
    mprog N G iIn iOut (.cpB2 p) = move2 .T (.reg ins.k) .B (.cpB2 p) (.tr p (start ins.op)) := by
  simp [mprog, hG]

/- **The transducer of an instruction.** -/
theorem mprog_tr (hG : G p.val = some ins) (q : Q) :
    mprog N G iIn iOut (.tr p q) = readAB .A .B (trAct ins.op q .T (exitL p ins) (Lab.tr p)) := by
  simp [mprog, hG]

end Eqns

/-! ### Copying the operands -/

/- **A bit list is its own bit block.** -/
theorem isBitBlock_self (l : List Bool) : IsBitBlock (α := Bool) some l l := by
  simp [IsBitBlock]

/- **Copying the operands.** From `cpA1 p`, with the operand and scratch stacks empty, the
machine copies the first operand register onto `A` and the second onto `B` and reaches the
transducer of the instruction in its start state, every other stack unchanged. -/
theorem copy_run {p : Fin (N + 1)} {ins : Ins R} (hG : G p.val = some ins) {S : Stks R}
    (hA : S .A = []) (hB : S .B = []) (hT : S .T = []) (v : Bool) :
    ∃ v' S', Run (mprog N G iIn iOut)
      (2 * ((S (.reg ins.j)).length + 1) + 2 * ((S (.reg ins.k)).length + 1))
      ⟨some (.cpA1 p), v, S⟩ ⟨some (.tr p (start ins.op)), v', S'⟩ ∧
      S' .A = S (.reg ins.j) ∧ S' .B = S (.reg ins.k) ∧ S' .T = [] ∧
      ∀ k, k ≠ .A → k ≠ .B → S' k = S k := by
  set xs := S (.reg ins.j) with hxs
  obtain ⟨v₁, S₁, r₁, h1a, h1b, h1k⟩ := moveB_run (mprog_cpA1 (iIn := iIn) (iOut := iOut) hG)
    (by simp) xs xs [] v S (by simp [xs]) (isBitBlock_self xs) rfl
  obtain ⟨v₂, S₂, r₂, h2a, h2b, h2c, h2k⟩ := move2_run (mprog_cpA2 (iIn := iIn) (iOut := iOut) hG)
    (by simp) (by simp) (by simp) xs.reverse v₁ S₁ (by rw [h1b, hT]; simp)
  have e₂ : ∀ k, k ≠ .A → k ≠ .T → S₂ k = S k := by
    intro k hkA hkT
    by_cases hkj : k = .reg ins.j
    · subst hkj; rw [h2b, h1a]; simp [xs]
    · rw [h2k k hkT hkj hkA, h1k k hkj hkT]
  have hys : S₂ (.reg ins.k) = S (.reg ins.k) := e₂ _ (by simp) (by simp)
  set ys := S (.reg ins.k) with hys'
  obtain ⟨v₃, S₃, r₃, h3a, h3b, h3k⟩ := moveB_run (mprog_cpB1 (iIn := iIn) (iOut := iOut) hG)
    (by simp) ys ys [] v₂ S₂ (by simp [hys]) (isBitBlock_self ys) rfl
  obtain ⟨v₄, S₄, r₄, h4a, h4b, h4c, h4k⟩ := move2_run (mprog_cpB2 (iIn := iIn) (iOut := iOut) hG)
    (by simp) (by simp) (by simp) ys.reverse v₃ S₃ (by rw [h3b, h2a]; simp)
  refine ⟨v₄, S₄, ((r₁.trans r₂).trans (r₃.trans r₄)).of_eq (by simp; omega), ?_, ?_, h4a, ?_⟩
  · rw [h4k _ (by simp) (by simp) (by simp), h3k _ (by simp) (by simp), h2c, h1k _ (by simp)
      (by simp), hA]
    simp
  · rw [h4c, h3k _ (by simp) (by simp), e₂ _ (by simp) (by simp), hB]; simp
  · intro k hkA hkB
    by_cases hkT : k = .T
    · subst hkT; rw [h4a, hT]
    by_cases hkk : k = .reg ins.k
    · subst hkk; rw [h4b, h3a]; simp [ys]
    · rw [h4k k hkT hkk hkB, h3k k hkk hkT, e₂ k hkA hkT]

section Prim

variable {p : Fin (N + 1)} {op : Op} {i j k : Fin R} {next : ℕ}

/- **Clearing the target register of a statement.** -/
theorem mprog_clr (hG : G p.val = some (.prim op i j k next)) (r : Bool) :
    mprog N G iIn iOut (.clr p r) = drain (.reg i) (.clr p r) (if r then .mv p else .drT p) := by
  simp [mprog, hG]

/- **Writing the result of a statement into its target register.** -/
theorem mprog_mv (hG : G p.val = some (.prim op i j k next)) :
    mprog N G iIn iOut (.mv p) =
      moveB (Γ := BΓ (Stk R)) .T (.reg i) some id (.mv p) (.cpA1 (toPc N next)) := by
  simp [mprog, hG]

/- **Dropping a rejected result.** -/
theorem mprog_drT (hG : G p.val = some (.prim op i j k next)) :
    mprog N G iIn iOut (.drT p) = drain .T (.drT p) (.cpA1 (toPc N next)) := by
  simp [mprog, hG]

/- **A statement instruction.** From `cpA1 p`, where the instruction at `p` applies `op` to
registers `j` and `k` and writes register `i`, the machine reaches the successor address within
`8 B + 8` steps with register `i` updated to `val`, provided the transducer of `op` computes
`val` (with truncation to zero when it rejects). Each register then has at most `B + 1` bits. -/
theorem prim_run (hG : G p.val = some (.prim op i j k next)) {S : Stks R} {σ : Regs R} {B : ℕ}
    (hS : Good S σ B) (val : ℕ)
    (hval : ∀ a b : List Bool, bv a = σ j → bv b = σ k →
      bv (if (trun op (start op) (zipO a b)).2 then (trun op (start op) (zipO a b)).1
        else []) = val)
    (v : Bool) :
    ∃ v' S', RunLe (mprog N G iIn iOut) (8 * B + 8) ⟨some (.cpA1 p), v, S⟩
      ⟨some (.cpA1 (toPc N next)), v', S'⟩ ∧ Good S' (update σ i val) (B + 1) := by
  obtain ⟨v₁, S₁, r₁, h1A, h1B, h1T, h1k⟩ :=
    copy_run (iIn := iIn) (iOut := iOut) hG hS.eA hS.eB hS.eT v
  simp only [Ins.j, Ins.k, Ins.op] at r₁ h1A h1B
  set a := S (.reg j) with ha
  set b := S (.reg k) with hb
  set o := trun op (start op) (zipO a b) with ho
  have hM : ∀ q, mprog N G iIn iOut (.tr p q) =
      readAB .A .B (trAct op q .T (fun r => .clr p r) (Lab.tr p)) := fun q => mprog_tr hG q
  obtain ⟨v₂, S₂, r₂, h2A, h2B, h2T, h2k⟩ := trLoop_run (M := mprog N G iIn iOut) (A := .A)
    (B := .B) (T := .T) (by simp) (by simp) (by simp) hM (zipO a b) a b (start op)
    v₁ S₁ rfl h1A h1B
  rw [← ho] at h2T
  have hreg : ∀ i', S₂ (.reg i') = S (.reg i') := fun i' => by
    rw [h2k _ (by simp) (by simp) (by simp), h1k _ (by simp) (by simp)]
  have hlenz : (zipO a b).length ≤ B := by
    rw [length_zipO]; exact max_le (hS.len j) (hS.len k)
  have hlo : o.1.length ≤ B + 1 := (length_trun_le _ _ _).trans (by omega)
  have hval' := hval a b (hS.val j) (hS.val k)
  have hc1 : 2 * (a.length + 1) + 2 * (b.length + 1) ≤ 4 * B + 4 := by
    have h1 : a.length ≤ B := hS.len j
    have h2 : b.length ≤ B := hS.len k
    omega
  obtain ⟨v₃, S₃, r₃, h3a, h3k⟩ := drain_run (mprog_clr (iIn := iIn) (iOut := iOut) hG o.2)
    (S₂ (.reg i)) v₂ S₂ rfl
  have hT3 : S₃ .T = o.1.reverse := by rw [h3k _ (by simp), h2T, h1T]; simp
  have h3o : ∀ k', k' ≠ .A → k' ≠ .B → k' ≠ .T → k' ≠ .reg i → S₃ k' = S k' :=
    fun k' kA kB kT ki => by rw [h3k _ ki, h2k _ kA kB kT, h1k _ kA kB]
  have hlen3 : (S₂ (.reg i)).length ≤ B := by rw [hreg]; exact hS.len i
  have fin : ∀ S₄ : Stks R, S₄ .T = [] → (∀ k', k' ≠ .T → k' ≠ .reg i → S₄ k' = S₃ k') →
      bv (S₄ (.reg i)) = val → (S₄ (.reg i)).length ≤ B + 1 →
      Good S₄ (update σ i val) (B + 1) := by
    intro S₄ h4T h4k hv hl
    refine ⟨fun i' => ?_, fun i' => ?_, ?_, ?_, h4T, ?_, ?_⟩
    · by_cases hi : i' = i
      · subst hi; rw [hv, update_self]
      · have hne : (Stk.reg i' : Stk R) ≠ .reg i := by simpa using hi
        rw [update_of_ne hi, h4k _ (by simp) hne, h3o _ (by simp) (by simp) (by simp) hne,
          hS.val]
    · by_cases hi : i' = i
      · subst hi; exact hl
      · have hne : (Stk.reg i' : Stk R) ≠ .reg i := by simpa using hi
        rw [h4k _ (by simp) hne, h3o _ (by simp) (by simp) (by simp) hne]
        exact (hS.len i').trans (Nat.le_succ B)
    · rw [h4k _ (by simp) (by simp), h3k _ (by simp), h2A]
    · rw [h4k _ (by simp) (by simp), h3k _ (by simp), h2B]
    · rw [h4k _ (by simp) (by simp), h3o _ (by simp) (by simp) (by simp) (by simp), hS.eX]
    · rw [h4k _ (by simp) (by simp), h3o _ (by simp) (by simp) (by simp) (by simp), hS.eO]
  have r₂' : Run (mprog N G iIn iOut) ((zipO a b).length + 1) ⟨some (.tr p (start op)), v₁, S₁⟩
      ⟨some (.clr p o.2), v₂, S₂⟩ := r₂
  cases hr : o.2 with
  | true =>
      rw [hr, if_pos rfl] at r₃
      rw [hr] at r₂'
      rw [hr] at hval'
      obtain ⟨v₄, S₄, r₄, h4a, h4b, h4k⟩ := moveB_run (mprog_mv (iIn := iIn) (iOut := iOut) hG)
        (by simp) o.1.reverse o.1.reverse [] v₃ S₃ (by simp [hT3]) (isBitBlock_self _) rfl
      have h4i : S₄ (.reg i) = o.1 := by rw [h4b, h3a]; simp
      refine ⟨v₄, S₄, Run.le (((r₁.trans r₂').trans r₃).trans r₄) ?_,
        fin S₄ h4a (fun k' k1 k2 => h4k k' k1 k2) (by rw [h4i]; simpa using hval')
        (by rw [h4i]; exact hlo)⟩
      simp only [List.length_reverse]
      omega
  | false =>
      rw [hr, if_neg (by simp)] at r₃
      rw [hr] at r₂'
      rw [hr] at hval'
      obtain ⟨v₄, S₄, r₄, h4a, h4k⟩ := drain_run (mprog_drT (iIn := iIn) (iOut := iOut) hG)
        o.1.reverse v₃ S₃ hT3
      have h4i : S₄ (.reg i) = [] := by rw [h4k _ (by simp), h3a]
      refine ⟨v₄, S₄, Run.le (((r₁.trans r₂').trans r₃).trans r₄) ?_,
        fin S₄ h4a (fun k' k1 _ => h4k k' k1) (by rw [h4i]; simpa using hval')
        (by rw [h4i]; simp)⟩
      simp only [List.length_reverse]
      omega

end Prim

/- **A condition instruction.** From `cpA1 p`, where the instruction at `p` evaluates `op` on
registers `j` and `k` and jumps to `tt` or `ff`, the machine reaches `tt` if the condition holds
and `ff` otherwise within `8 B + 8` steps, with the same register file. -/
theorem cond_run {p : Fin (N + 1)} {op : Op} {j k : Fin R} {tt ff : ℕ}
    (hG : G p.val = some (.cond op j k tt ff)) {S : Stks R} {σ : Regs R} {B : ℕ}
    (hS : Good S σ B) (c : Bool)
    (hc : ∀ a b : List Bool, bv a = σ j → bv b = σ k → trun op (start op) (zipO a b) = ([], c))
    (v : Bool) :
    ∃ v' S', RunLe (mprog N G iIn iOut) (8 * B + 8) ⟨some (.cpA1 p), v, S⟩
      ⟨some (.cpA1 (toPc N (if c then tt else ff))), v', S'⟩ ∧ Good S' σ B := by
  obtain ⟨v₁, S₁, r₁, h1A, h1B, h1T, h1k⟩ :=
    copy_run (iIn := iIn) (iOut := iOut) hG hS.eA hS.eB hS.eT v
  simp only [Ins.j, Ins.k, Ins.op] at r₁ h1A h1B
  set a := S (.reg j) with ha
  set b := S (.reg k) with hb
  have hM : ∀ q, mprog N G iIn iOut (.tr p q) = readAB .A .B
      (trAct op q .T (fun r => .cpA1 (toPc N (if r then tt else ff))) (Lab.tr p)) :=
    fun q => mprog_tr hG q
  obtain ⟨v₂, S₂, r₂, h2A, h2B, h2T, h2k⟩ := trLoop_run (M := mprog N G iIn iOut) (A := .A)
    (B := .B) (T := .T) (by simp) (by simp) (by simp) hM (zipO a b) a b (start op)
    v₁ S₁ rfl h1A h1B
  have hcab := hc a b (hS.val j) (hS.val k)
  rw [hcab] at r₂ h2T
  have hlenz : (zipO a b).length ≤ B := by
    rw [length_zipO]; exact max_le (hS.len j) (hS.len k)
  have hc1 : 2 * (a.length + 1) + 2 * (b.length + 1) ≤ 4 * B + 4 := by
    have h1 : a.length ≤ B := hS.len j
    have h2 : b.length ≤ B := hS.len k
    omega
  have h2o : ∀ k', k' ≠ .A → k' ≠ .B → k' ≠ .T → S₂ k' = S k' :=
    fun k' kA kB kT => by rw [h2k _ kA kB kT, h1k _ kA kB]
  refine ⟨v₂, S₂, Run.le (r₁.trans (r₂.of_eq rfl)) (by omega), ⟨fun i => ?_, fun i => ?_, h2A, h2B,
    by rw [h2T, h1T]; rfl, ?_, ?_⟩⟩
  · rw [h2o _ (by simp) (by simp) (by simp), hS.val]
  · rw [h2o _ (by simp) (by simp) (by simp)]; exact hS.len i
  · rw [h2o _ (by simp) (by simp) (by simp), hS.eX]
  · rw [h2o _ (by simp) (by simp) (by simp), hS.eO]

/- **The halting address.** At an address without an instruction the machine goes to the
output phase in one step. -/
theorem halt_run {p : Fin (N + 1)} (hG : G p.val = none) (v : Bool) (S : Stks R) :
    Run (mprog N G iIn iOut) 1 ⟨some (.cpA1 p), v, S⟩ ⟨some .out, v, S⟩ :=
  Run.single (by simp [mprog, hG])

end Cslib.Complexity.BinReg.Compile

/- END PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Compile/Instr.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Compile/Sim.lean SHA256 91efd773b56a46dc24a39828c637e1281af8002a990dcf8a82c60dfbc2ab94b9
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# The register machine simulates binary register programs

If a structured program `s`, laid out in the flat code `G` at address `a` with exit `e`, runs
from registers `σ` to `σ'` in `t` steps, then the register machine goes from address `a` to
address `e`, turning a representation of `σ` with registers of at most `B` bits into a
representation of `σ'` with registers of at most `B + t` bits, within `t (8 (B + t) + 8)` steps
(`sim`).
-/

section

namespace Cslib.Complexity.BinReg.Compile

open Turing Function MetaMathlibExt.TM2Program

/- **Simulation cost.** The number of machine steps allowed for `t` program steps from
registers of at most `B` bits. -/
def cost (t B : ℕ) : ℕ := t * (8 * (B + t) + 8)

/- **The cost grows with the register length.** -/
theorem cost_mono_left {t B B' : ℕ} (h : B ≤ B') : cost t B ≤ cost t B' :=
  Nat.mul_le_mul_left _ (by omega)

private theorem cost_seq (t₁ t₂ B : ℕ) : cost t₁ B + cost t₂ (B + t₁) ≤ cost (t₁ + t₂) B := by
  unfold cost
  have : t₁ * (8 * (B + t₁) + 8) ≤ t₁ * (8 * (B + (t₁ + t₂)) + 8) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : (t₁ + t₂) * (8 * (B + (t₁ + t₂)) + 8) =
      t₁ * (8 * (B + (t₁ + t₂)) + 8) + t₂ * (8 * (B + t₁ + t₂) + 8) := by ring
  omega

private theorem cost_cond (t B : ℕ) : 8 * B + 8 + cost t B ≤ cost (t + 1) B := by
  unfold cost
  have : t * (8 * (B + t) + 8) ≤ t * (8 * (B + (t + 1)) + 8) := Nat.mul_le_mul_left _ (by omega)
  have e : (t + 1) * (8 * (B + (t + 1)) + 8) = t * (8 * (B + (t + 1)) + 8) + (8 * (B + t) + 16) :=
    by ring
  omega

private theorem cost_one (B : ℕ) : 8 * B + 8 ≤ cost 1 B := by unfold cost; omega

variable {R N : ℕ} {G : ℕ → Option (Ins R)} {iIn iOut : Fin R}

/- **One primitive statement.** -/
private theorem sim_prim {op : Op} {i j k : Fin R} {a e : ℕ}
    (hG : G a = some (.prim op i j k e)) (ha : a + 1 ≤ N) {S : Stks R} {σ : Regs R}
    {B : ℕ} (hS : Good S σ B) (val : ℕ)
    (hval : ∀ a b : List Bool, bv a = σ j → bv b = σ k →
      bv (if (trun op (start op) (zipO a b)).2 then (trun op (start op) (zipO a b)).1
        else []) = val)
    (v : Bool) :
    ∃ v' S', RunLe (mprog N G iIn iOut) (cost 1 B) ⟨some (.cpA1 (toPc N a)), v, S⟩
      ⟨some (.cpA1 (toPc N e)), v', S'⟩ ∧ Good S' (update σ i val) (B + 1) := by
  have hG' : G (toPc N a).val = some (.prim op i j k e) := by rw [toPc_val N (by omega)]; exact hG
  obtain ⟨v', S', r, hS'⟩ := prim_run (iIn := iIn) (iOut := iOut) hG' hS val hval v
  exact ⟨v', S', r.mono (cost_one B), hS'⟩

/- **The register machine simulates `Exec`.** -/
theorem sim {s : Stmt R} {σ σ' : Regs R} {t : ℕ} (h : Exec s σ σ' t) :
    ∀ (a e : ℕ), Placed G s a e → a + size s ≤ N → e ≤ N → ∀ (S : Stks R) (B : ℕ),
      Good S σ B → ∀ v : Bool, ∃ v' S', RunLe (mprog N G iIn iOut) (cost t B)
        ⟨some (.cpA1 (toPc N a)), v, S⟩ ⟨some (.cpA1 (toPc N e)), v', S'⟩ ∧ Good S' σ' (B + t) := by
  induction h with
  | zero i σ =>
      intro a e hP ha he S B hS v
      refine sim_prim hP ha hS 0 (fun x y _ _ => ?_) v
      rw [show start Op.zero = (false, false) from rfl, trun_zero]; rfl
  | inc i σ =>
      intro a e hP ha he S B hS v
      refine sim_prim hP ha hS _ (fun x y hx _ => ?_) v
      obtain ⟨h1, h2⟩ := trun_inc true false x y
      rw [show start Op.inc = (true, false) from rfl, h2, if_pos rfl, h1, hx]; rfl
  | copy i j σ =>
      intro a e hP ha he S B hS v
      refine sim_prim hP ha hS _ (fun x y hx _ => ?_) v
      obtain ⟨h1, h2⟩ := bv_trun_copy (start Op.copy) x y
      rw [h2, if_pos rfl, h1, hx]
  | add i j k σ =>
      intro a e hP ha he S B hS v
      refine sim_prim hP ha hS _ (fun x y hx hy => ?_) v
      obtain ⟨h1, h2⟩ := trun_add false false x y
      rw [show start Op.add = (false, false) from rfl, h2, if_pos rfl, h1, hx, hy]; rfl
  | sub i j k σ =>
      intro a e hP ha he S B hS v
      refine sim_prim hP ha hS _ (fun x y hx hy => ?_) v
      rw [show start Op.sub = (false, false) from rfl, trun_sub, hx, hy]
  | dbl i σ =>
      intro a e hP ha he S B hS v
      refine sim_prim hP ha hS _ (fun x y hx _ => ?_) v
      obtain ⟨h1, h2⟩ := trun_dbl false false x y
      rw [show start Op.dbl = (false, false) from rfl, h2, if_pos rfl, h1, hx]; simp
  | half i σ =>
      intro a e hP ha he S B hS v
      refine sim_prim hP ha hS _ (fun x y hx _ => ?_) v
      obtain ⟨h1, h2⟩ := trun_half false x y
      rw [show start Op.half = (false, false) from rfl, h2, if_pos rfl, h1, hx]
  | @seq s u σ σ₁ σ₂ t₁ t₂ _ _ ih₁ ih₂ =>
      intro a e hP ha he S B hS v
      obtain ⟨hP₁, hP₂⟩ := hP
      simp only [size] at ha
      obtain ⟨v₁, S₁, r₁, hS₁⟩ := ih₁ a (a + size s) hP₁ (by omega) (by omega) S B hS v
      obtain ⟨v₂, S₂, r₂, hS₂⟩ := ih₂ (a + size s) e hP₂ (by omega) he S₁ (B + t₁) hS₁ v₁
      exact ⟨v₂, S₂, (r₁.trans r₂).mono (cost_seq t₁ t₂ B), by
        rw [← Nat.add_assoc]; exact hS₂⟩
  | @iteTrue c s u σ σ' t hc _ ih =>
      intro a e hP ha he S B hS v
      obtain ⟨hG, hP₁, -⟩ := hP
      simp only [size] at ha
      obtain ⟨op, j, k, hci, hev⟩ := condIns_eval c (a + 1) (a + 1 + size s) σ
      have hG' : G (toPc N a).val = some (.cond op j k (a + 1) (a + 1 + size s)) := by
        rw [toPc_val N (by omega), hG, hci]
      obtain ⟨v₁, S₁, r₁, hS₁⟩ := cond_run (iIn := iIn) (iOut := iOut) hG' hS (c.eval σ)
        (fun x y hx hy => hev x y hx hy) v
      rw [hc, if_pos rfl] at r₁
      obtain ⟨v₂, S₂, r₂, hS₂⟩ := ih (a + 1) e hP₁ (by omega) he S₁ B hS₁ v₁
      exact ⟨v₂, S₂, (r₁.trans r₂).mono (by have := cost_cond t B; omega),
        hS₂.mono (by omega)⟩
  | @iteFalse c s u σ σ' t hc _ ih =>
      intro a e hP ha he S B hS v
      obtain ⟨hG, -, hP₂⟩ := hP
      simp only [size] at ha
      obtain ⟨op, j, k, hci, hev⟩ := condIns_eval c (a + 1) (a + 1 + size s) σ
      have hG' : G (toPc N a).val = some (.cond op j k (a + 1) (a + 1 + size s)) := by
        rw [toPc_val N (by omega), hG, hci]
      obtain ⟨v₁, S₁, r₁, hS₁⟩ := cond_run (iIn := iIn) (iOut := iOut) hG' hS (c.eval σ)
        (fun x y hx hy => hev x y hx hy) v
      rw [hc, if_neg (by simp)] at r₁
      obtain ⟨v₂, S₂, r₂, hS₂⟩ := ih (a + 1 + size s) e hP₂ (by omega) he S₁ B hS₁ v₁
      exact ⟨v₂, S₂, (r₁.trans r₂).mono (by have := cost_cond t B; omega),
        hS₂.mono (by omega)⟩
  | @loopFalse c body σ hc =>
      intro a e hP ha he S B hS v
      obtain ⟨hG, -⟩ := hP
      simp only [size] at ha
      obtain ⟨op, j, k, hci, hev⟩ := condIns_eval c (a + 1) e σ
      have hG' : G (toPc N a).val = some (.cond op j k (a + 1) e) := by
        rw [toPc_val N (by omega), hG, hci]
      obtain ⟨v₁, S₁, r₁, hS₁⟩ := cond_run (iIn := iIn) (iOut := iOut) hG' hS (c.eval σ)
        (fun x y hx hy => hev x y hx hy) v
      rw [hc, if_neg (by simp)] at r₁
      exact ⟨v₁, S₁, r₁.mono (cost_one B), hS₁.mono (by omega)⟩
  | @loopTrue c body σ σ₁ σ₂ t₁ t₂ hc _ _ ih₁ ih₂ =>
      intro a e hP ha he S B hS v
      obtain ⟨hG, hP₁⟩ := hP
      have hP' : Placed G (.loop c body) a e := ⟨hG, hP₁⟩
      simp only [size] at ha
      obtain ⟨op, j, k, hci, hev⟩ := condIns_eval c (a + 1) e σ
      have hG' : G (toPc N a).val = some (.cond op j k (a + 1) e) := by
        rw [toPc_val N (by omega), hG, hci]
      obtain ⟨v₁, S₁, r₁, hS₁⟩ := cond_run (iIn := iIn) (iOut := iOut) hG' hS (c.eval σ)
        (fun x y hx hy => hev x y hx hy) v
      rw [hc, if_pos rfl] at r₁
      obtain ⟨v₂, S₂, r₂, hS₂⟩ := ih₁ (a + 1) a hP₁ (by omega) (by omega) S₁ B hS₁ v₁
      obtain ⟨v₃, S₃, r₃, hS₃⟩ := ih₂ a e hP' (by simp only [size]; omega) he S₂ (B + t₁) hS₂ v₂
      refine ⟨v₃, S₃, ((r₁.trans r₂).trans r₃).mono ?_, hS₃.mono (by omega)⟩
      have h1 := cost_seq t₁ t₂ B
      have h2 := cost_cond (t₁ + t₂) B
      omega

end Cslib.Complexity.BinReg.Compile

/- END PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Compile/Sim.lean -/

/- BEGIN PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Compile/Phases.lean SHA256 11652e2d3fb9d2e1b07510fdbc2f11d0f0ea4161d09f54e38b6f889a310596ae
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/



/-!
# Input and output of the register machine

* `input_run`: from the raw input bits `x` on `X`, the machine reaches address `0` within
  `2 |x| + 3` steps with the initial register file of `decodeNat x` (registers of at most
  `|x| + 1` bits).
* `output_run`: from the halting address, the machine reaches `done` within `B + 2` steps with
  exactly the answer `σ iOut ≠ 0` on `O`.
-/

section

namespace Cslib.Complexity.BinReg.Compile

open Turing Function MetaMathlibExt.TM2Program

variable {R N : ℕ} {G : ℕ → Option (Ins R)} {iIn iOut : Fin R}

/- **The input phase.** -/
theorem input_run (x : List Bool) :
    ∃ v S, Run (mprog N G iIn iOut) (2 * x.length + 3)
      ⟨some .inp1, false, update (fun _ => []) Stk.X (x.map id)⟩ ⟨some (.cpA1 (toPc N 0)), v, S⟩ ∧
      Good S (initRegs iIn (Computability.decodeNat x)) (x.length + 1) := by
  set S₀ : Stks R := update (fun _ => []) Stk.X (x.map id) with hS₀
  obtain ⟨v₁, S₁, r₁, h1X, h1T, h1k⟩ := moveB_run (M := mprog N G iIn iOut) (self := .inp1)
    (next := .inp2) (a := .X) (b := .T) (d := some) (g := id) rfl (by simp) x x [] false S₀
    (by simp [S₀]) (isBitBlock_self x) rfl
  have h1o : ∀ k, k ≠ .X → k ≠ .T → S₁ k = [] := fun k k1 k2 => by
    rw [h1k k k1 k2, hS₀, update_of_ne k1]
  set ext : List Bool := if x.getLast? = some false then [true] else [] with hext
  have h1T' : S₁ .T = x.reverse := by rw [h1T, hS₀, update_of_ne (by simp)]; simp
  have r₂ : Run (mprog N G iIn iOut) 1 ⟨some .inp2, v₁, S₁⟩
      ⟨some .inp3, decide (x.getLast? = some false), update S₁ (.reg iIn) ext⟩ := by
    refine Run.single ?_
    have e0 : update S₁ (.reg iIn) [] = S₁ := by
      rw [← h1o (.reg iIn) (by simp) (by simp), update_eq_self]
    by_cases hl : x.getLast? = some false
    · simp [mprog, markS, h1T', List.head?_reverse, hl, ext, h1o (.reg iIn) (by simp) (by simp)]
    · simp [mprog, markS, h1T', List.head?_reverse, hl, ext, e0]
  obtain ⟨v₃, S₃, r₃, h3T, h3r, h3k⟩ := moveB_run (M := mprog N G iIn iOut) (self := .inp3)
    (next := .cpA1 (toPc N 0)) (a := .T) (b := .reg iIn) (d := some) (g := id) rfl (by simp)
    x.reverse x.reverse [] _ (update S₁ (.reg iIn) ext) (by simp [update_of_ne, h1T'])
    (isBitBlock_self _) rfl
  have h3i : S₃ (.reg iIn) = inRep x := by rw [h3r]; simp [inRep, ext]
  have h3o : ∀ k, k ≠ .reg iIn → S₃ k = [] := fun k hk => by
    by_cases hkT : k = .T
    · subst hkT; exact h3T
    rw [h3k k hkT hk, update_of_ne hk]
    by_cases hkX : k = .X
    · subst hkX; exact h1X
    exact h1o k hkX hkT
  refine ⟨v₃, S₃, ((r₁.trans r₂).trans r₃).of_eq (by simp; omega), ⟨fun i => ?_, fun i => ?_,
    h3o _ (by simp), h3o _ (by simp), h3o _ (by simp), h3o _ (by simp), h3o _ (by simp)⟩⟩
  · by_cases hi : i = iIn
    · subst hi; rw [h3i, bv_inRep, initRegs, update_self]
    · rw [h3o _ (by simpa using hi), initRegs, update_of_ne hi]; rfl
  · by_cases hi : i = iIn
    · subst hi; rw [h3i]; exact length_inRep_le x
    · rw [h3o _ (by simpa using hi)]; simp

/- **The output phase.** -/
theorem output_run (hG : G N = none) {S : Stks R} {σ : Regs R} {B : ℕ} (hS : Good S σ B)
    (v : Bool) :
    ∃ v' S', RunLe (mprog N G iIn iOut) (1 + (B + 1)) ⟨some (.cpA1 (toPc N N)), v, S⟩
      ⟨some .done, v', S'⟩ ∧ S' .O = [decide (σ iOut ≠ 0)] := by
  have r₁ := halt_run (G := G) (iIn := iIn) (iOut := iOut) (p := toPc N N)
    (by rw [toPc_val N le_rfl]; exact hG) v S
  obtain ⟨v', S', r₂, hO, -⟩ := scanS_run (M := mprog N G iIn iOut) (self := .out)
    (next := .done) (a := .reg iOut) (o := .O) rfl (by simp) (S (.reg iOut)) v S rfl
  refine ⟨v', S', (r₁.le le_rfl).trans (r₂.mono (by have := hS.len iOut; omega)), ?_⟩
  rw [hO, hS.eO, ← hS.val iOut]
  simp only [ne_eq, bv_eq_zero_iff, not_not]

end Cslib.Complexity.BinReg.Compile

/- END PORT SOURCE library/CSLibExt/Computability/Complexity/BinReg/Compile/Phases.lean -/

/- BEGIN PORT SOURCE adapted/Compile.lean SHA256 ab6829f90cae3911c4bde5bafe6bd03b3eb96e71b43ede0aa64c0f6b24e5cc96
Changes: module and import visibility syntax converted for the single-file local port.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Adaptation notice for the Left to Solve port:
Derived from `library/CSLibExt/Computability/Complexity/BinReg/Compile.lean`
at atlas-lean commit `7d281000a1f0f372adbb3271796ff9166787cb02`.
Changes: the final wrapper uses the raw reduction host directly and packages its
machine with natural-number input encoding and singleton Boolean output encoding.
The execution proof is unchanged. Module syntax is retained here for dependency
tracking and will be converted during concatenation.
-/



/-!
# Binary register programs run in polynomial time

A binary register program that, started with `n` in its input register, halts within a number
of steps polynomial in the bit length of `n` decides, through its output register, a problem in
`P` on binary-encoded inputs.

The proof runs the program on a multi-stack machine (`Compile.mprog`) that keeps each register
as a stack of bits, least significant on top, and executes each primitive statement or condition
by a four-state transducer over the bits of its operands (`Compile.Bits`, `Compile.Instr`). A
statement lengthens a register by at most one bit, so a run of `t` program steps from registers
of at most `B` bits takes at most `t (8 (B + t) + 8)` machine steps (`Compile.sim`). The machine
is a component of the decider host `Host.isPolyTime_decider`, with input and output phases in
`Compile.Phases`.
-/

section

namespace Cslib.Complexity.BinReg

open Compile

/-- **Natural-target register-program bound.** If a binary register program computes `g n`
within `q (Nat.size n)` steps, then `g` is polynomial-time computable under the local canonical
binary natural and Boolean encodings. -/
theorem mem_P_of_exec_nat {R : ℕ} (prog : Stmt R) (iIn iOut : Fin R) (g : ℕ → Bool)
    (q : Polynomial ℕ)
    (h : ∀ n, ∃ σ' steps, Exec prog (initRegs iIn n) σ' steps ∧
      steps ≤ q.eval (Nat.size n) ∧ g n = decide (σ' iOut ≠ 0)) :
    _root_.ComplexityTheory.IsPolyTime (fun n : ℕ => g n) := by
  set N := size prog with hN
  set G := code prog 0 N with hGdef
  have hP : Placed G prog 0 N := placed_code prog 0 N
  have hGN : G N = none := code_eq_none prog 0 N N (Or.inr (by omega))
  set Qp : Polynomial ℕ := q.comp (Polynomial.X + 1) with hQp
  set p : Polynomial ℕ := Qp * (Polynomial.C 8 * (Polynomial.X + 1 + Qp) + 8) +
    Polynomial.C 3 * Polynomial.X + Qp + 6 with hp
  let f : List Bool → List Bool := fun x => [g (Computability.decodeNat x)]
  have hraw : Turing.TM2ComputableInPolyTime (fun l : List Bool => l) (fun l : List Bool => l) f := by
    refine Host.reduction (c := comp N G iIn iOut) (cX := (Stk.X : Stk R))
      (cO := (Stk.O : Stk R)) (gX := id) (start := (Lab.inp1 : Lab N))
      (done := (Lab.done : Lab N)) (Equiv.refl Bool) f p rfl (fun x => ?_)
    obtain ⟨σ', t, hE, ht, hg⟩ := h (Computability.decodeNat x)
    obtain ⟨v₁, S₁, r₁, hS₁⟩ := input_run (N := N) (G := G) (iIn := iIn) (iOut := iOut) x
    obtain ⟨v₂, S₂, r₂, hS₂⟩ := sim (iIn := iIn) (iOut := iOut) hE 0 N hP (by simp [N]) le_rfl S₁
      (x.length + 1) hS₁ v₁
    obtain ⟨v₃, S₃, r₃, hO⟩ := output_run (iIn := iIn) (iOut := iOut) hGN hS₂ v₂
    have htQ : t ≤ Qp.eval x.length := by
      rw [hQp, Polynomial.eval_comp]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      exact ht.trans (MetaMathlibExt.TM2Composition.eval_mono q (size_decodeNat_le x))
    have hcost : cost t (x.length + 1) ≤
        Qp.eval x.length * (8 * (x.length + 1 + Qp.eval x.length) + 8) :=
      Nat.mul_le_mul htQ (by omega)
    have hpe : p.eval x.length = Qp.eval x.length * (8 * (x.length + 1 + Qp.eval x.length) + 8) +
        3 * x.length + Qp.eval x.length + 6 := by
      simp only [hp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_ofNat]
    refine ⟨v₃, S₃, ?_, ?_⟩
    · have r := ((r₁.le le_rfl).trans r₂).trans r₃
      refine r.mono ?_
      rw [hpe]
      omega
    · change S₃ (Stk.O : Stk R) = [g (Computability.decodeNat x)]
      rw [hO, hg]
  refine ⟨{
    tm := hraw.tm
    inputAlphabet := hraw.inputAlphabet
    outputAlphabet := hraw.outputAlphabet
    time := hraw.time
    outputsFun := fun n => ?_ }⟩
  change Turing.TM2OutputsInTime hraw.tm
    (List.map hraw.inputAlphabet.invFun (Computability.encodeNat n))
    (some (List.map hraw.outputAlphabet.invFun [g n]))
    (hraw.time.eval (Computability.encodeNat n).length)
  simpa [f] using hraw.outputsFun (Computability.encodeNat n)

end Cslib.Complexity.BinReg

/- END PORT SOURCE adapted/Compile.lean -/

/- Final AKS assembly for the exact binary-primality chunk. -/
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1_H2_R1.H4 := by
  change _root_.ComplexityTheory.IsPolyTime (fun n : ℕ => decide (Nat.Prime n))
  obtain ⟨R, prog, iIn, iOut, q, h⟩ := Cslib.Complexity.BinReg.exists_prog_aksRef
  have hP := Cslib.Complexity.BinReg.mem_P_of_exec_nat prog iIn iOut
    Cslib.Algorithms.Lean.AKS.Ref.aksRef q h
  convert hP using 1
  funext n
  rw [Cslib.Algorithms.Lean.AKS.Ref.aksRef_eq_aksTest]
  exact Bool.eq_iff_iff.mpr
    (by simpa using (Cslib.Algorithms.Lean.AKS.aksTest_iff_prime n).symm)
