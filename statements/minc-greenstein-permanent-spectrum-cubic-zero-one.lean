import Mathlib

/-!
# Greenstein's permanent spectrum of 3-regular zero-one matrices of order 13

Source: https://yair-lavi.com/mincs-list/problem-3/
Credit: @Omar3xf

The problem (B. Greenstein, 1978; Minc's Problem 3; Cheon and Wanless, Linear Algebra Appl. 403
(2005), doi:10.1016/j.laa.2005.02.030; Yair Lavi's Minc's list): determine the set `P₁₃` of integers
`m` for which there is a `13 × 13` matrix `A` with entries in `{0, 1}`, every row and every column
summing to `3`, and `m = ∑_{σ ∈ S₁₃} ∏_{i=1}^{13} A_{i,σ(i)}`, the permanent of `A`. Equivalently,
the numbers of perfect matchings of simple 3-regular bipartite graphs with `13` vertices in each
part, disconnected graphs allowed.

Conventions of this translation.
* The source asks to determine `P₁₃` and offers no candidate set. `main` names one,
  `spectrum13`, so that the question becomes a statement to prove or refute: `P₁₃ = spectrum13`.
  A proof determines `P₁₃`. A refutation shows only that this candidate is wrong; it does not
  determine `P₁₃`.
* Where the candidate comes from: an exhaustive computer enumeration, not a proof. nauty's `genbg`
  (version 2.9.3, run as `genbg -c -d3:3 -D3:3 n n`) lists every connected 3-regular bipartite
  graph with `n` vertices in each colour class, up to isomorphism preserving the classes
  (479,741 graphs for `n = 13`). The permanent of each biadjacency matrix was computed by dynamic
  programming over sets of columns. A disconnected graph has the product of the permanents of its
  components, each a connected 3-regular bipartite graph with `3 ≤ k ≤ n - 3` vertices per class.
  So `P_n` is the connected part together with all products `a · b`, `a ∈ P_k`, `b ∈ P_(n-k)`,
  `3 ≤ k ≤ n - 3`. The same computation reproduces the published complete sets for
  `n = 6, …, 11` (Bol'shakov 1986 for `n ≤ 8`; McKone, OEIS A185179, for `n = 9, 10, 11`) and gives
  189 values for `n = 12`, the count reported by Zeng's 2026 manuscript. For `n = 13` it gives the
  335 values of `spectrum13`, which include all 275 values that McKone's OEIS file
  (https://oeis.org/A185179/a185179_1.txt) lists as known at order `13`.
* Entries are integers (`A` is a matrix over `ℤ` whose entries are `0` or `1`), and `P13` is a set
  of integers, as in the source. The permanent is written as in the source, `∑ σ, ∏ i, A i (σ i)`;
  it equals Mathlib's `Matrix.permanent A = ∑ σ, ∏ i, A (σ i) i` after reindexing by `σ⁻¹`.
-/

namespace OMA.S_minc_greenstein_permanent_spectrum_cubic_zero_one

/-- `P₁₃`: the integers `m` such that some `13 × 13` matrix `A` with entries in `{0, 1}` and every
row sum and every column sum equal to `3` has permanent `m = ∑_{σ ∈ S₁₃} ∏ᵢ A i (σ i)`. -/
def P13 : Set ℤ :=
  {m | ∃ A : Matrix (Fin 13) (Fin 13) ℤ,
    (∀ i j, A i j = 0 ∨ A i j = 1) ∧
    (∀ i, ∑ j, A i j = 3) ∧
    (∀ j, ∑ i, A i j = 3) ∧
    m = ∑ σ : Equiv.Perm (Fin 13), ∏ i, A i (σ i)}

/-- The candidate value set: every integer from `153` to `336`, and the 151 further values
listed (335 values in all, the least `153`, the largest `1944 = 6 · 6 · 6 · 9`). -/
def spectrum13 : Set ℤ :=
  Set.Icc 153 336 ∪
    ({338, 339, 340, 342, 343, 344, 345, 346, 348, 349, 350, 351, 352, 354, 355, 356, 357,
      358, 360, 362, 363, 364, 366, 367, 368, 369, 370, 371, 372, 374, 375, 376, 377, 378,
      380, 381, 382, 384, 386, 387, 388, 390, 391, 392, 396, 398, 399, 400, 402, 403, 404,
      405, 406, 408, 411, 414, 415, 416, 418, 420, 423, 424, 425, 426, 429, 430, 432, 434,
      438, 440, 441, 442, 444, 447, 450, 452, 455, 456, 459, 460, 462, 464, 466, 468, 472,
      474, 477, 480, 481, 482, 486, 492, 494, 495, 498, 500, 504, 507, 510, 513, 516, 520,
      522, 523, 527, 528, 531, 533, 534, 540, 544, 546, 552, 558, 564, 567, 572, 576, 582,
      585, 588, 594, 600, 606, 612, 620, 624, 630, 636, 637, 640, 648, 660, 672, 676, 684,
      702, 750, 756, 816, 864, 900, 918, 936, 972, 1014, 1053, 1080, 1116, 1152, 1944} : Set ℤ)

/-- Greenstein's problem at order `13`, with the candidate made explicit: `P₁₃` is exactly
`spectrum13`. -/
theorem main : P13 = spectrum13 := by
  sorry

end OMA.S_minc_greenstein_permanent_spectrum_cubic_zero_one
