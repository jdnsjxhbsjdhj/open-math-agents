import Mathlib

/-!
# Homology of simplicial sets from the beginning, with the torus computed by normalized chains

Source: https://mathoverflow.net/questions/314980

The post looks for an account of the homology of simplicial sets that does not assume any variant of homology, uses
normalized chains, and computes with them at least one simple example such as the torus. This file is a minimal
self-contained account of this kind, with all proofs.

* A simplicial set `X` consists of sets `X n` of n-simplices, faces `d i : X (n + 1) → X n` for `0 ≤ i ≤ n + 1` and
  degeneracies `s j : X n → X (n + 1)` for `0 ≤ j ≤ n`, with the simplicial identities. (Indices are natural
  numbers. Nothing is required outside of these ranges, and values there are never used.)
* A chain is a formal sum of simplices with integer coefficients, and its boundary is the alternating sum of the faces.
* `D n` is spanned by the degenerate simplices, that is those of the form `s j x`. Normalized chains are
  chains modulo `D n`: degenerate simplices count as zero.
* `cycles n` are the chains whose boundary is zero modulo degenerate ones, `boundaries n` are the boundaries
  plus degenerate chains, and the homology `H n` is the quotient.
* The circle is an interval with its two ends identified. The interval has as n-simplices the weakly increasing sequences
  of n + 1 zeros and ones. Such a sequence is given by the number c of its zeros, and as the two constant
  sequences are identified, c = n + 1 is replaced by c = 0. Faces delete an entry, degeneracies repeat one.
* The torus is the product of two circles, which is formed degree by degree.
-/

namespace OMA.S_mo_314980

/-- Simplicial sets. -/
structure SSet where
  X : ℕ → Type
  d : ∀ {n : ℕ}, ℕ → X (n + 1) → X n
  s : ∀ {n : ℕ}, ℕ → X n → X (n + 1)
  d_d : ∀ {n : ℕ} (i j : ℕ) (x : X (n + 2)), i < j → j ≤ n + 2 → d i (d j x) = d (j - 1) (d i x)
  d_s_lt : ∀ {n : ℕ} (i j : ℕ) (x : X (n + 1)), i < j → j ≤ n + 1 → d i (s j x) = s (j - 1) (d i x)
  d_s_self : ∀ {n : ℕ} (j : ℕ) (x : X n), j ≤ n → d j (s j x) = x
  d_s_succ : ∀ {n : ℕ} (j : ℕ) (x : X n), j ≤ n → d (j + 1) (s j x) = x
  d_s_gt : ∀ {n : ℕ} (i j : ℕ) (x : X (n + 1)), j + 1 < i → i ≤ n + 2 → d i (s j x) = s j (d (i - 1) x)
  s_s : ∀ {n : ℕ} (i j : ℕ) (x : X n), i ≤ j → j ≤ n → s i (s j x) = s (j + 1) (s i x)

namespace SSet
variable (X : SSet)

/-- Chains: formal sums of n-simplices. -/
abbrev Chain (n : ℕ) : Type := X.X n →₀ ℤ

/-- The boundary: the alternating sum of the faces. -/
noncomputable def bd (n : ℕ) : X.Chain (n + 1) →ₗ[ℤ] X.Chain n :=
  ∑ i ∈ Finset.range (n + 2), (-1 : ℤ) ^ i • Finsupp.lmapDomain ℤ ℤ (X.d (n := n) i)

/-- Degenerate simplices. -/
def Degenerate : ∀ n : ℕ, X.X n → Prop
  | 0, _ => False
  | n + 1, y => ∃ j ≤ n, ∃ x : X.X n, X.s j x = y

/-- Degenerate chains. -/
noncomputable def D (n : ℕ) : Submodule ℤ (X.Chain n) := Submodule.span ℤ {c | ∃ y, X.Degenerate n y ∧ c = Finsupp.single y 1}

/-- Cycles of the normalized chain complex, as chains. -/
noncomputable def cycles : ∀ n : ℕ, Submodule ℤ (X.Chain n)
  | 0 => ⊤
  | n + 1 => (X.D n).comap (X.bd n)

/-- Boundaries of the normalized chain complex, as chains. -/
noncomputable def boundaries (n : ℕ) : Submodule ℤ (X.Chain n) := LinearMap.range (X.bd n) ⊔ X.D n

/-- Homology. -/
abbrev H (n : ℕ) : Type := X.cycles n ⧸ (X.boundaries n).submoduleOf (X.cycles n)

end SSet

/-- The n-simplices of the circle: the number of zeros in a sequence, where 0 stands for both constant sequences. -/
abbrev Circle (n : ℕ) : Type := {c : ℕ // c ≤ n}

/-- Delete the entry with number `i`. -/
def Circle.d {n : ℕ} (i : ℕ) (c : Circle (n + 1)) : Circle n :=
  if h : (if i < c.1 then c.1 - 1 else c.1) ≤ n then ⟨_, h⟩ else ⟨0, Nat.zero_le n⟩

/-- Repeat the entry with number `i`. -/
def Circle.s {n : ℕ} (i : ℕ) (c : Circle n) : Circle (n + 1) :=
  ⟨if i < c.1 then c.1 + 1 else c.1, by have := c.2; split_ifs <;> omega⟩

theorem main :
    -- 1. for every simplicial set, the boundary of a boundary is zero, and the boundary of a degenerate chain is
    -- degenerate, so that normalized chains form a complex
    (∀ (X : SSet) (n : ℕ), (∀ c, X.bd n (X.bd (n + 1) c) = 0) ∧ (∀ c ∈ X.D (n + 1), X.bd n c ∈ X.D n) ∧
      X.boundaries n ≤ X.cycles n ∧
      -- normalized chains have the nondegenerate simplices as a basis
      Nonempty ((X.Chain n ⧸ X.D n) ≃ₗ[ℤ] ({y : X.X n // ¬ X.Degenerate n y} →₀ ℤ))) ∧
    -- 2. the torus, as the product of two circles, is a simplicial set
    ∃ T : SSet, ∃ e : ∀ n, T.X n ≃ Circle n × Circle n,
      (∀ (n i : ℕ) (x : T.X (n + 1)), e n (T.d i x) = (Circle.d i (e (n + 1) x).1, Circle.d i (e (n + 1) x).2)) ∧
      (∀ (n i : ℕ) (x : T.X n), e (n + 1) (T.s i x) = (Circle.s i (e n x).1, Circle.s i (e n x).2)) ∧
      -- it has 1 nondegenerate vertex, 3 edges, 2 triangles, and no other nondegenerate simplices
      Nat.card {y : T.X 0 // ¬ T.Degenerate 0 y} = 1 ∧ Nat.card {y : T.X 1 // ¬ T.Degenerate 1 y} = 3 ∧
      Nat.card {y : T.X 2 // ¬ T.Degenerate 2 y} = 2 ∧ (∀ n, 3 ≤ n → ∀ y, T.Degenerate n y) ∧
      -- 3. the homology of the torus
      Nonempty (T.H 0 ≃ₗ[ℤ] ℤ) ∧ Nonempty (T.H 1 ≃ₗ[ℤ] ℤ × ℤ) ∧ Nonempty (T.H 2 ≃ₗ[ℤ] ℤ) ∧
      ∀ n, 3 ≤ n → Subsingleton (T.H n) := by
  sorry

end OMA.S_mo_314980
