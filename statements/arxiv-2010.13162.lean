import Mathlib

/-!
# 4-dimensional aspects of tight contact 3-manifolds

Source: https://arxiv.org/abs/2010.13162

We formalize the combinatorial transverse-braid and open-book Seifert surface framework
underlying the slice-Bennequin inequality and the torus-link Milnor genus bound in
Hedden–Raoux (arXiv:2010.13162):
1. Artin braid words on `n` strands, writhe, transverse self-linking number `sl = w - n`,
   canonical Seifert/Bennequin surface Euler characteristic `χ = n - ℓ`, and link component
   count (orbit count of the induced strand permutation).
2. Universal Bennequin inequality `sl ≤ -χ` with equality if and only if the braid is positive.
3. Markov positive and negative stabilization laws for `sl`, `χ`, and component count,
   cyclic conjugation invariance, and connected-sum / Murasugi plumbing additivity.
4. Exact invariants for positive `(p, q)`-torus braids `T(p, q)`: positivity,
   `sl(T(p,q)) = pq - p - q`, `χ(F_{p,q}) = p + q - pq`, component count `gcd(p, q)`,
   Euler characteristic maximality under any slice-Bennequin bound, and the Milnor
   genus lower bound `(p - 1)(q - 1) ≤ 2g`.
-/

namespace OMA.S_arxiv_2010_13162

/-- A braid word on `n` strands: a list of signed Artin generators `(i, sign)` where
`i : Fin (n - 1)` denotes the crossing between strands `i` and `i + 1` and `sign = true`
indicates a positive crossing `σ_i` (`false` indicates `σ_i⁻¹`). -/
abbrev BraidWord (n : ℕ) : Type := List (Fin (n - 1) × Bool)

/-- The algebraic exponent sum (writhe) of a braid word. -/
def writhe {n : ℕ} (w : BraidWord n) : ℤ :=
  (w.map (fun e => if e.2 then (1 : ℤ) else -1)).sum

/-- The Bennequin self-linking number `sl(β̂) = writhe(β) - n` of the transverse closure
of an `n`-strand braid word `w`. -/
def selfLinking (n : ℕ) (w : BraidWord n) : ℤ :=
  writhe w - (n : ℤ)

/-- Euler characteristic `χ(F_w) = n - w.length` of the canonical Seifert/Bennequin
surface built from `n` disks and `w.length` half-twisted bands. -/
def canonicalSeifertChi (n : ℕ) (w : BraidWord n) : ℤ :=
  (n : ℤ) - (w.length : ℤ)

/-- A braid word is positive if every crossing has positive sign. -/
def isPositive {n : ℕ} (w : BraidWord n) : Prop :=
  ∀ e ∈ w, e.2 = true

/-- Adjacent transposition `(i, i + 1)` on `Fin n` induced by `i : Fin (n - 1)`. -/
def adjSwap {n : ℕ} (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩

/-- The strand permutation in `S_n` induced by an `n`-strand braid word. -/
def braidPerm (n : ℕ) (w : BraidWord n) : Equiv.Perm (Fin n) :=
  w.foldr (fun e σ => adjSwap e.1 * σ) 1

/-- The number of link components of the braid closure `ŵ`, i.e. the number of
cycles (orbits) of `braidPerm n w` acting on `Fin n`. -/
noncomputable def numComponents (n : ℕ) (w : BraidWord n) : ℕ :=
  Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers (braidPerm n w)) (Fin n)))

/-- Embed an `n`-strand braid word into `(n + 1)` strands, leaving the last strand unbraided. -/
def liftWord (n : ℕ) (w : BraidWord n) : BraidWord (n + 1) :=
  w.map (fun e => (⟨e.1.1, by omega⟩, e.2))

/-- Positive Markov stabilization of an `n`-strand braid (`n ≥ 1`) to `n + 1` strands. -/
def posStabilize (n : ℕ) (hn : 1 ≤ n) (w : BraidWord n) : BraidWord (n + 1) :=
  (⟨n - 1, by omega⟩, true) :: liftWord n w

/-- Negative Markov stabilization of an `n`-strand braid (`n ≥ 1`) to `n + 1` strands. -/
def negStabilize (n : ℕ) (hn : 1 ≤ n) (w : BraidWord n) : BraidWord (n + 1) :=
  (⟨n - 1, by omega⟩, false) :: liftWord n w

/-- Connected sum (boundary plumbing) of an `n`-strand braid and an `m`-strand braid
on `n + m - 1` strands, sharing strand `n - 1`. -/
def braidConnectSum (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (w₁ : BraidWord n) (w₂ : BraidWord m) : BraidWord (n + m - 1) :=
  w₁.map (fun e => (⟨e.1.1, by omega⟩, e.2)) ++
  w₂.map (fun e => (⟨e.1.1 + (n - 1), by omega⟩, e.2))

/-- One full `(1/p)`-twist `σ_0 σ_1 ⋯ σ_{p-2}` on `p` strands. -/
def torusStep (p : ℕ) : BraidWord p :=
  (List.finRange (p - 1)).map (fun i => (i, true))

/-- The positive `(p, q)`-torus braid `(σ_0 σ_1 ⋯ σ_{p-2})^q` on `p` strands. -/
def torusBraid (p q : ℕ) : BraidWord p :=
  (List.replicate q (torusStep p)).flatten

/-- Slice-Bennequin, Markov stabilization, plumbing, and `(p, q)`-torus link Milnor
theorems for transverse braids and canonical Seifert/fiber surfaces. -/
theorem main :
    (∀ (n : ℕ) (w : BraidWord n),
      selfLinking n w ≤ -canonicalSeifertChi n w ∧
      (selfLinking n w = -canonicalSeifertChi n w ↔ isPositive w)) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n) (w : BraidWord n),
      selfLinking (n + 1) (posStabilize n hn w) = selfLinking n w ∧
      selfLinking (n + 1) (negStabilize n hn w) = selfLinking n w - 2 ∧
      canonicalSeifertChi (n + 1) (posStabilize n hn w) = canonicalSeifertChi n w ∧
      numComponents (n + 1) (posStabilize n hn w) = numComponents n w ∧
      numComponents (n + 1) (negStabilize n hn w) = numComponents n w) ∧
    (∀ (n : ℕ) (w₁ w₂ : BraidWord n),
      selfLinking n (w₁ ++ w₂) = selfLinking n (w₂ ++ w₁) ∧
      numComponents n (w₁ ++ w₂) = numComponents n (w₂ ++ w₁)) ∧
    (∀ (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (w₁ : BraidWord n) (w₂ : BraidWord m),
      selfLinking (n + m - 1) (braidConnectSum n m hn hm w₁ w₂) =
        selfLinking n w₁ + selfLinking m w₂ + 1 ∧
      canonicalSeifertChi (n + m - 1) (braidConnectSum n m hn hm w₁ w₂) =
        canonicalSeifertChi n w₁ + canonicalSeifertChi m w₂ - 1) ∧
    (∀ (p q : ℕ), 1 ≤ p →
      isPositive (torusBraid p q) ∧
      selfLinking p (torusBraid p q) = (p : ℤ) * q - p - q ∧
      canonicalSeifertChi p (torusBraid p q) = (p : ℤ) + q - p * q ∧
      numComponents p (torusBraid p q) = Nat.gcd p q ∧
      (∀ χ : ℤ, selfLinking p (torusBraid p q) ≤ -χ →
        χ ≤ canonicalSeifertChi p (torusBraid p q)) ∧
      (∀ g : ℕ, 1 ≤ q → selfLinking p (torusBraid p q) ≤ -(1 - 2 * (g : ℤ)) →
        (p - 1) * (q - 1) ≤ 2 * g)) := by
  sorry

end OMA.S_arxiv_2010_13162
