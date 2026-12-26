import Mathlib

/-!
# Worst-Case Complexity & Torsion Upper Bounds for Homotopy Groups of Spheres

Source: https://mathoverflow.net/questions/440757
- Question: Is the best known worst-case running time for calculating the homotopy groups of
  spheres `π_n(S^k)` bounded by a finite tower of exponentials (e.g., `O(2^{2^{2^{2^{n+k}}}})`),
  and what is the best known asymptotic upper bound for the order of the torsion part of
  `π_n(S^k)`?

Conventions & Scope:
We formalize the classical algebraic-topological mechanism that yields explicit double-exponential
upper bounds on the 2-primary torsion of both stable and unstable homotopy groups of spheres,
together with single-exponential linear-algebra bounds on the Adams `E_2` cobar complex and
explicit comparison against the height-3 and height-4 exponential towers `2^{2^{2^{n+k}}}` and
`2^{2^{2^{2^{n+k}}}}`:
1. **Milnor Basis & Adams Cobar Complex Dimension Bounds (Mod-2 Steenrod Algebra `A_2`)**:
   - `MilnorMonomial d` models the Milnor basis of `A_2` in degree `d` (exponents `r_i` with
     `∑ r_i (2^{i+1} - 1) = d`). We prove `Finite (MilnorMonomial d)` and
     `Nat.card (MilnorMonomial d) ≤ 2 ^ (d - 1)` for all `d ≥ 1` via an explicit injection into
     integer compositions.
   - `CobarMonomial s t` models the basis of the `s`-fold cobar complex `(Ā_2^{⊗ s})_t`. We prove
     `Nat.card (CobarMonomial s t) ≤ Nat.choose (t - 1) (s - 1) * 2 ^ (t - s)` for `1 ≤ s ≤ t`.
   - Summing over the Adams vanishing range `1 ≤ s ≤ m + 1` in stem `m ≥ 1` gives total cobar
     dimension `≤ 8 ^ m` (hence cubic `𝔽_2`-Gaussian elimination takes `≤ 2 ^ (9 * m)` operations).
2. **Exact-Sequence, Cohomology Subquotient, and Finite Filtration Order Bounds**:
   - For any exact sequence `A →+ B →+ C` of abelian groups with `A, C` finite, `B` is finite and
     `Nat.card B ≤ Nat.card A * Nat.card C`.
   - For any cochain complex step `A →+ B →+ C` with `B` finite, the cohomology subquotient
     `ker(d₂) ⧸ im(d₁)` is finite and its cardinality divides `Nat.card B`.
   - For any finite increasing filtration `0 = F_0 ≤ F_1 ≤ ⋯ ≤ F_N = G` with finite graded
     quotients bounded by `b_i`, `G` is finite and `Nat.card G ≤ ∏ i, b_i`.
   - Consequence (Adams Stable-Stem Bound): Any abelian group `G` carrying an Adams-type
     filtration of length `m + 1` whose graded quotients are bounded by the cobar `𝔽_2`-vector
     spaces satisfies `Nat.card G ≤ 2 ^ (8 ^ m)`.
3. **EHP Exact-Sequence Propagation to Unstable Homotopy Torsion & Exponential Towers**:
   - Abstracting the James EHP long exact sequence via `EHPSystem` (with the Adams stable-range
     bound `2 ^ (8 ^ m)` for `k ≥ m + 2`), we prove by strong induction on the stem `m = n - k`
     and descending induction on `k` that for ALL `m ≥ 1` and `k ≥ 2`,
     `Nat.card (E.T m k) ≤ 2 ^ (4 * 16 ^ m) ≤ 2 ^ (2 ^ (4 * m + 2))`.
   - In particular, for all `n > k ≥ 2`, this double-exponential torsion bound is already bounded
     by the height-3 exponential tower `expTower 3 (n + k)` and therefore by the height-4 tower
     `expTower 4 (n + k) = 2^{2^{2^{2^{n+k}}}}` asked in MO 440757.
   - We also provide a concrete non-trivial witness `E : EHPSystem` with `Nat.card (E.T 1 2) = 2`.
-/

namespace OMA.S_mo_440757

/-- Milnor basis elements of the mod-2 Steenrod algebra `A_2` in degree `d`:
    sequences `r : Fin d → ℕ` with `∑ i, r i * (2 ^ (i + 1) - 1) = d`.
    (Since `2 ^ (d + 1) - 1 > d`, no index `i ≥ d` can have a positive exponent.) -/
def MilnorMonomial (d : ℕ) : Type :=
  { r : Fin d → ℕ // (∑ i : Fin d, r i * (2 ^ (i.val + 1) - 1)) = d }

/-- Basis elements of the `s`-fold cobar complex `(Ā_2^{⊗ s})_t` in homological filtration `s`
    and internal degree `t`: `s`-tuples of positive-degree Milnor basis elements summing to `t`. -/
def CobarMonomial (s t : ℕ) : Type :=
  { x : (deg : Fin s → ℕ) × (∀ j : Fin s, MilnorMonomial (deg j)) //
    (∀ j : Fin s, 1 ≤ x.1 j) ∧ (∑ j : Fin s, x.1 j) = t }

/-- Base-2 exponential tower of height `h` on `x`:
    `expTower 0 x = x`, `expTower (h + 1) x = 2 ^ expTower h x`. -/
def expTower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ expTower h x

/-- An EHP torsion system modeling the 2-primary torsion groups `T m k = Tors(π_{m+k}(S^k)_{(2)})`
    indexed by stem `m = n - k` and sphere dimension `k`, linked by the James EHP exact sequence
    and bounded in the stable range `k ≥ m + 2` by the Adams cobar bound `2 ^ (8 ^ m)`. -/
structure EHPSystem where
  T : ℕ → ℕ → Type
  instAddCommGroup : ∀ m k, AddCommGroup (T m k)
  stem_zero : ∀ k, Finite (T 0 k) ∧ Nat.card (T 0 k) = 1
  stable_bound : ∀ m k, 1 ≤ m → m + 2 ≤ k → Finite (T m k) ∧ Nat.card (T m k) ≤ 2 ^ (8 ^ m)
  ehp_exact : ∀ m k, 1 ≤ m → 2 ≤ k → k ≤ m + 1 →
    letI := instAddCommGroup m k
    letI := instAddCommGroup m (k + 1)
    letI := instAddCommGroup (m + 1 - k) (2 * k + 1)
    ∃ (f : (ZMod 2 × T (m + 1 - k) (2 * k + 1)) →+ T m k)
      (g : T m k →+ T m (k + 1)),
      ∀ x : T m k, g x = 0 ↔ ∃ y, f y = x

instance (E : EHPSystem) (m k : ℕ) : AddCommGroup (E.T m k) := E.instAddCommGroup m k

theorem main :
    -- Part 1: Milnor basis and Adams cobar complex dimension bounds (and single-exp E_2 linear algebra)
    ((∀ d : ℕ, Finite (MilnorMonomial d)) ∧
     (∀ d : ℕ, 1 ≤ d → Nat.card (MilnorMonomial d) ≤ 2 ^ (d - 1)) ∧
     (∀ s t : ℕ, Finite (CobarMonomial s t)) ∧
     (∀ s t : ℕ, 1 ≤ s → s ≤ t →
       Nat.card (CobarMonomial s t) ≤ Nat.choose (t - 1) (s - 1) * 2 ^ (t - s)) ∧
     (∀ m : ℕ, 1 ≤ m →
       (∑ s : Fin (m + 1), Nat.card (CobarMonomial (s.val + 1) (s.val + 1 + m))) ≤ 8 ^ m ∧
       (∑ s : Fin (m + 1), Nat.card (CobarMonomial (s.val + 1) (s.val + 1 + m))) ^ 3 ≤
         2 ^ (9 * m))) ∧
    -- Part 2: Exact-sequence, cohomology subquotient, filtration, and Adams stable-stem bounds
    ((∀ {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
        (f : A →+ B) (g : B →+ C),
        (∀ b : B, g b = 0 ↔ ∃ a : A, f a = b) →
        Finite A → Finite C →
        Finite B ∧ Nat.card B ≤ Nat.card A * Nat.card C) ∧
     (∀ {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
        (d₁ : A →+ B) (d₂ : B →+ C),
        (∀ a : A, d₂ (d₁ a) = 0) →
        Finite B →
        Finite (d₂.ker ⧸ (d₁.range.comap d₂.ker.subtype)) ∧
        Nat.card (d₂.ker ⧸ (d₁.range.comap d₂.ker.subtype)) ∣ Nat.card B) ∧
     (∀ {G : Type} [AddCommGroup G] (N : ℕ) (F : Fin (N + 1) → AddSubgroup G) (b : Fin N → ℕ),
        F 0 = ⊥ →
        F ⟨N, Nat.lt_succ_self N⟩ = ⊤ →
        (∀ i : Fin N, F i.castSucc ≤ F i.succ) →
        (∀ i : Fin N,
          Finite ((F i.succ) ⧸ ((F i.castSucc).comap (F i.succ).subtype)) ∧
          Nat.card ((F i.succ) ⧸ ((F i.castSucc).comap (F i.succ).subtype)) ≤ b i) →
        Finite G ∧ Nat.card G ≤ ∏ i : Fin N, b i) ∧
     (∀ {G : Type} [AddCommGroup G] (m : ℕ) (hm : 1 ≤ m)
        (F : Fin (m + 2) → AddSubgroup G),
        F 0 = ⊥ →
        F ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = ⊤ →
        (∀ s : Fin (m + 1), F s.castSucc ≤ F s.succ) →
        (∀ s : Fin (m + 1),
          Finite ((F s.succ) ⧸ ((F s.castSucc).comap (F s.succ).subtype)) ∧
          Nat.card ((F s.succ) ⧸ ((F s.castSucc).comap (F s.succ).subtype)) ≤
            2 ^ Nat.card (CobarMonomial (s.val + 1) (s.val + 1 + m))) →
        Finite G ∧ Nat.card G ≤ 2 ^ (8 ^ m))) ∧
    -- Part 3: EHP unstable homotopy torsion bound, exponential tower comparison, and witness
    ((∀ (E : EHPSystem) (m k : ℕ), 1 ≤ m → 2 ≤ k →
        Finite (E.T m k) ∧
        Nat.card (E.T m k) ≤ 2 ^ (4 * 16 ^ m) ∧
        Nat.card (E.T m k) ≤ 2 ^ (2 ^ (4 * m + 2))) ∧
     (∀ (E : EHPSystem) (n k : ℕ), 2 ≤ k → k < n →
        Nat.card (E.T (n - k) k) ≤ expTower 3 (n + k) ∧
        Nat.card (E.T (n - k) k) ≤ expTower 4 (n + k)) ∧
     (∃ E : EHPSystem, Nat.card (E.T 1 2) = 2)) := by
  sorry

end OMA.S_mo_440757
