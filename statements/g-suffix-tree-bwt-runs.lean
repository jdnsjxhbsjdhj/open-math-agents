import Mathlib

/-!
# Run-Linear BWT Structure of Compressed Suffix Trees and Suffix Arrays

Source: https://lefttosolve.com/cs/p/g-suffix-tree-bwt-runs
Reference: Gagie, Navarro, Prezza, "Fully Functional Suffix Trees and Optimal Text Searching
in BWT-Runs Bounded Space" (arXiv:1809.02792v2, JACM 2020).

For any non-empty text `T : Fin n → α` over a linearly ordered alphabet and its sorted
cyclic suffix array `SA : Equiv.Perm (Fin n)` with `r = bwtRuns T SA` equal-letter BWT runs,
we formalize the exact `O(r)`-run structural foundation of the r-index and BWT-run-compressed
suffix trees:
1. **Run-linear LF-mapping**: `lf` has unit slope within every BWT run, and every value `lf i`
   is recovered in closed form from the `r`-entry run-head table `lfRunTable T SA`.
2. **Gagie–Navarro–Prezza `Φ`-function bound**: the suffix-array predecessor map `phi`
   satisfies `phi (cyclicPred p) = cyclicPred (phi p)` everywhere except at most `r` text
   positions (the BWT run boundaries).
3. **LCP run-step recurrence**: within every BWT run, `lcp` increases by exactly `1` under
   the LF-mapping (bounding irreducible LCP positions by `r - 1`).
4. **Backward-search interval contiguity**: for any suffix-array interval `[l, u]` and
   character `c`, the image of `{i ∈ [l, u] | bwt i = c}` under `lf` is order-convex.
-/

namespace OMA.S_g_suffix_tree_bwt_runs

/-- Cyclic forward shift by `k` positions modulo `n`. -/
def cyclicShift {n : ℕ} (p k : Fin n) : Fin n :=
  ⟨(p.val + k.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt)⟩

/-- Cyclic predecessor modulo `n`. -/
def cyclicPred {n : ℕ} (p : Fin n) : Fin n :=
  ⟨(p.val + n - 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt)⟩

/-- Strict lexicographic order on cyclic rotations of `T` starting at `p` and `q`. -/
def rotLt {n : ℕ} {α : Type*} [LinearOrder α] (T : Fin n → α) (p q : Fin n) : Prop :=
  ∃ k : Fin n,
    (∀ j : Fin n, j < k → T (cyclicShift p j) = T (cyclicShift q j)) ∧
    T (cyclicShift p k) < T (cyclicShift q k)

/-- `SA` is the sorted cyclic suffix array of `T`. -/
def IsSuffixArray {n : ℕ} {α : Type*} [LinearOrder α]
    (T : Fin n → α) (SA : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i < j → rotLt T (SA i) (SA j)

/-- The Burrows–Wheeler Transform `BWT[i] = T[SA[i] - 1 mod n]`. -/
def bwt {n : ℕ} {α : Type*} (T : Fin n → α) (SA : Equiv.Perm (Fin n)) (i : Fin n) : α :=
  T (cyclicPred (SA i))

/-- The LF-mapping `LF(i) = SA⁻¹(SA[i] - 1 mod n)`. -/
def lf {n : ℕ} (SA : Equiv.Perm (Fin n)) (i : Fin n) : Fin n :=
  SA.symm (cyclicPred (SA i))

/-- The suffix-array predecessor function `Φ(p) = SA[SA⁻¹(p) - 1 mod n]`. -/
def phi {n : ℕ} (SA : Equiv.Perm (Fin n)) (p : Fin n) : Fin n :=
  SA (cyclicPred (SA.symm p))

/-- Whether index `i` starts a new equal-letter run in `BWT`. -/
def isRunStart {n : ℕ} {α : Type*} [DecidableEq α]
    (T : Fin n → α) (SA : Equiv.Perm (Fin n)) (i : Fin n) : Bool :=
  if h : 0 < i.val then
    decide (bwt T SA ⟨i.val - 1, by have := i.isLt; omega⟩ ≠ bwt T SA i)
  else
    true

/-- Number of equal-letter runs `r` in the BWT of `T`. -/
def bwtRuns {n : ℕ} {α : Type*} [DecidableEq α]
    (T : Fin n → α) (SA : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => isRunStart T SA i = true)).card

/-- The run-head table `{(s, LF(s))}` storing one entry per BWT run. -/
def lfRunTable {n : ℕ} {α : Type*} [DecidableEq α]
    (T : Fin n → α) (SA : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  (Finset.univ.filter (fun i : Fin n => isRunStart T SA i = true)).image (fun s => (s, lf SA s))

/-- Longest common prefix length of the cyclic rotations starting at `p` and `q`. -/
def lcp {n : ℕ} {α : Type*} [DecidableEq α] (T : Fin n → α) (p q : Fin n) : ℕ :=
  (Finset.univ.filter (fun k : Fin n =>
    ∀ j : Fin n, j ≤ k → T (cyclicShift p j) = T (cyclicShift q j))).card

theorem main :
    ∀ {n : ℕ} {α : Type*} [LinearOrder α] (T : Fin n → α) (SA : Equiv.Perm (Fin n)),
      IsSuffixArray T SA →
      -- (1) Run-linear LF-mapping and exact r-entry run-head table recovery
      ((lfRunTable T SA).card = bwtRuns T SA ∧
        (∀ (i : Fin n) (h : i.val + 1 < n),
          bwt T SA i = bwt T SA ⟨i.val + 1, h⟩ →
          (lf SA ⟨i.val + 1, h⟩).val = (lf SA i).val + 1) ∧
        (∀ i : Fin n, ∃ s : Fin n,
          (s, lf SA s) ∈ lfRunTable T SA ∧ s ≤ i ∧
          (∀ t : Fin n, s < t → t ≤ i → isRunStart T SA t = false) ∧
          (lf SA i).val = (lf SA s).val + (i.val - s.val))) ∧
      -- (2) Gagie–Navarro–Prezza Φ-function O(r)-discontinuity bound
      ((Finset.univ.filter (fun p : Fin n =>
          phi SA (cyclicPred p) ≠ cyclicPred (phi SA p))).card ≤ bwtRuns T SA) ∧
      -- (3) LCP run-step recurrence under LF
      (∀ (i : Fin n) (h : i.val + 1 < n),
        bwt T SA i = bwt T SA ⟨i.val + 1, h⟩ →
        lcp T (SA (lf SA i)) (SA (lf SA ⟨i.val + 1, h⟩)) =
          lcp T (SA i) (SA ⟨i.val + 1, h⟩) + 1) ∧
      -- (4) Backward-search interval contiguity
      (∀ (l u i₁ i₂ k : Fin n) (c : α),
        l ≤ i₁ → i₁ ≤ u → l ≤ i₂ → i₂ ≤ u →
        bwt T SA i₁ = c → bwt T SA i₂ = c →
        lf SA i₁ ≤ k → k ≤ lf SA i₂ →
        ∃ i : Fin n, l ≤ i ∧ i ≤ u ∧ bwt T SA i = c ∧ lf SA i = k) := by
  sorry

end OMA.S_g_suffix_tree_bwt_runs
