import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5
import Mathlib

/-!
Reduction of the minimal-counterexample step (n ≥ 8) of the discrete second-band bound.

- `H1`: the finite case `n = 8`, that is, no labelling of 161 points with 15 classes.
- `H2` (open): the case `n ≥ 9`, with three more proved properties of a minimal counterexample.
`main` proves these properties, for `M = 2n - 1` and directions mod `2M`:
  1. at every class `c` the maximal angles have two orientations; each orientation has at most `2^(n-3)`
     apexes, so BOTH orientations occur at every class;
  2. at most `2^(n-2) + 2^(n-3)` points have a ray in two given adjacent directions;
  3. for every `c` in `[1, 2n-5]` there is a tight triangle `i < j < k`: its two path labels are exactly
     `c - 1` and `c + 2`, its third label is one of these, and its points are on one side of the domino
     `{c, c + 1}`.

The parent property on bad paths in large sets is dropped from `H2`: it follows from the induction hypothesis.
`H2` is equivalent to the parent for `n ≥ 9`. It is not known to be easier. Both leaves are deep: for `n = 8`
only external SAT certificates are known, and for `n ≥ 9` no proof is known.

The section `Tools` is adapted from `lean/Apex.lean` of @Ezio99 (github.com/Ezio99/sendov-second-band,
Apache 2.0), as in the parent reduction. Tight triangles are a notion of github.com/metavert-io/erdos-504.

-- Credit: @bigdegenenergy (this reduction), @Ezio99 (tools for the apex inequality)
-/

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1

def H1 : Prop :=
  ∀ a : Fin 161 → Fin 161 → Fin 15,
    (∀ i j k : Fin 161, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j)) →
    (∀ i j k : Fin 161, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) →
    (∀ j k₁ k₂ : Fin 161, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 14)) →
    (∀ i₁ i₂ j : Fin 161, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 14)) →
    False

def H2 : Prop :=
  let V : (n N : ℕ) → (Fin N → Fin N → Fin (2 * n - 1)) → Prop := fun n N a =>
    (∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j)) ∧
    (∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) ∧
    (∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2)) ∧
    (∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
  ∀ (n N : ℕ) (a : Fin N → Fin N → Fin (2 * n - 1)),
    9 ≤ n → N = 2 ^ (n - 1) + 2 ^ (n - 3) + 1 → V n N a →
    (∀ (m K : ℕ) (b : Fin K → Fin K → Fin (2 * m - 1)), 4 ≤ m → m < n → V m K b →
      K ≤ 2 ^ (m - 1) + 2 ^ (m - 3)) →
    (let M := 2 * n - 1
      let dir : Fin N → Fin N → ℕ := fun p q => if p < q then (a p q : ℕ) else (a q p : ℕ) + M
      let apex : ℕ → Set (Fin N) := fun u => {p | ∃ q r : Fin N, q ≠ p ∧ r ≠ p ∧
        dir p q + 1 ≡ u [MOD 2 * M] ∧ dir p r ≡ u + 1 + M [MOD 2 * M]}
      let near : ℕ → Set (Fin N) := fun s => {p | ∃ q : Fin N, q ≠ p ∧ (dir p q = s ∨ dir p q + 1 = s)}
      (∀ c < M, (apex c).ncard ≤ 2 ^ (n - 3) ∧ (apex (c + M)).ncard ≤ 2 ^ (n - 3) ∧
        2 ^ (n - 3) < (apex c).ncard + (apex (c + M)).ncard) ∧
      (∀ s, 1 ≤ s → s < 2 * M → (near s).ncard ≤ 2 ^ (n - 2) + 2 ^ (n - 3)) ∧
      ∀ c, 1 ≤ c → c + 5 ≤ 2 * n → ∃ i j k : Fin N, i < j ∧ j < k ∧
        (i ∈ near (c + 1) ↔ j ∈ near (c + 1)) ∧ (j ∈ near (c + 1) ↔ k ∈ near (c + 1)) ∧
        (((a i j : ℕ) + 1 = c ∧ (a j k : ℕ) = c + 2) ∨ ((a j k : ℕ) + 1 = c ∧ (a i j : ℕ) = c + 2)) ∧
        ((a i k : ℕ) + 1 = c ∨ (a i k : ℕ) = c + 2)) →
    False

section Tools

/-- Direction of the ray from `p` to `q`, in `[0, 2M)`. -/
private def dir {M N : ℕ} (a : Fin N → Fin N → Fin M) (p q : Fin N) : ℕ :=
  if p < q then (a p q : ℕ) else (a q p : ℕ) + M

private lemma dir_lt {M N : ℕ} (a : Fin N → Fin N → Fin M) (p q : Fin N) : dir a p q < 2 * M := by
  unfold dir
  split_ifs
  · have := (a p q).isLt; omega
  · have := (a q p).isLt; omega

private lemma dir_of_lt {M N : ℕ} (a : Fin N → Fin N → Fin M) {p q : Fin N} (h : p < q) :
    dir a p q = (a p q : ℕ) := by
  simp [dir, h]

private lemma dir_of_gt {M N : ℕ} (a : Fin N → Fin N → Fin M) {p q : Fin N} (h : q < p) :
    dir a p q = (a q p : ℕ) + M := by
  simp [dir, not_lt.mpr h.le]

/-- Two rays of one point never differ by `M - 1`, `M` or `M + 1` (mod `2M`). -/
private lemma angle {M N : ℕ} (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    {p q r : Fin N} (hq : q ≠ p) (hr : r ≠ p) :
    dir a p r + 1 ≠ dir a p q + M ∧ dir a p r ≠ dir a p q + M ∧ dir a p r ≠ dir a p q + M + 1 ∧
    dir a p r + M + 1 ≠ dir a p q ∧ dir a p r + M ≠ dir a p q ∧ dir a p r + M ≠ dir a p q + 1 := by
  rcases lt_or_gt_of_ne hq with hq' | hq' <;> rcases lt_or_gt_of_ne hr with hr' | hr'
  · rw [dir_of_gt a hq', dir_of_gt a hr']
    have h1 := hWAL q r p hq' hr'
    have h2 := hWAL r q p hr' hq'
    have := (a q p).isLt
    have := (a r p).isLt
    omega
  · rw [dir_of_gt a hq', dir_of_lt a hr']
    have h1 := hNZ q p r hq' hr'
    have := (a q p).isLt
    have := (a p r).isLt
    omega
  · rw [dir_of_lt a hq', dir_of_gt a hr']
    have h1 := hNZ r p q hr' hq'
    have := (a r p).isLt
    have := (a p q).isLt
    omega
  · rw [dir_of_lt a hq', dir_of_lt a hr']
    have h1 := hWAR p q r hq' hr'
    have h2 := hWAR p r q hr' hq'
    have := (a p q).isLt
    have := (a p r).isLt
    omega

/-- `p` has a ray in direction `s - 1` or `s`. -/
private def near {M N : ℕ} (a : Fin N → Fin N → Fin M) (p : Fin N) (s : ℕ) : Prop :=
  ∃ q : Fin N, q ≠ p ∧ (dir a p q = s ∨ dir a p q + 1 = s)

private lemma near_sep {M N : ℕ} (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    {i j : Fin N} (hij : i < j) {s : ℕ}
    (hs : s = (a i j : ℕ) ∨ s = (a i j : ℕ) + 1 ∨ s = (a i j : ℕ) + M ∨ s = (a i j : ℕ) + 1 + M) :
    ¬(near a i s ↔ near a j s) := by
  have hdi : dir a i j = (a i j : ℕ) := dir_of_lt a hij
  have hdj : dir a j i = (a i j : ℕ) + M := dir_of_gt a hij
  have hji : j ≠ i := hij.ne'
  have hij' : i ≠ j := hij.ne
  intro hiff
  rcases hs with hs | hs | hs | hs
  · have hi : near a i s := ⟨j, hji, Or.inl (by omega)⟩
    obtain ⟨q, hq, hqs⟩ := hiff.mp hi
    have := angle a hNZ hWAR hWAL hq hij'
    omega
  · have hi : near a i s := ⟨j, hji, Or.inr (by omega)⟩
    obtain ⟨q, hq, hqs⟩ := hiff.mp hi
    have := angle a hNZ hWAR hWAL hq hij'
    omega
  · have hj : near a j s := ⟨i, hij', Or.inl (by omega)⟩
    obtain ⟨q, hq, hqs⟩ := hiff.mpr hj
    have := angle a hNZ hWAR hWAL hq hji
    omega
  · have hj : near a j s := ⟨i, hij', Or.inr (by omega)⟩
    obtain ⟨q, hq, hqs⟩ := hiff.mpr hj
    have := angle a hNZ hWAR hWAL hq hji
    omega

private lemma card_le_two_pow_of_near {M N : ℕ} (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (d : ℕ) (pos : Fin d → ℕ) (T : Finset (Fin N))
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i < j → ∃ k : Fin d,
      pos k = (a i j : ℕ) ∨ pos k = (a i j : ℕ) + 1 ∨ pos k = (a i j : ℕ) + M ∨
        pos k = (a i j : ℕ) + 1 + M) :
    T.card ≤ 2 ^ d := by
  classical
  let f : Fin N → (Fin d → Bool) := fun p k => decide (near a p (pos k))
  have hinj : Set.InjOn f T := by
    intro x hx y hy hxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨k, hk⟩ := hsep x hx y hy hlt
      have hk' := congr_fun hxy k
      simp only [f, decide_eq_decide] at hk'
      exact near_sep a hNZ hWAR hWAL hlt hk hk'
    · obtain ⟨k, hk⟩ := hsep y hy x hx hgt
      have hk' := congr_fun hxy k
      simp only [f, decide_eq_decide] at hk'
      exact near_sep a hNZ hWAR hWAL hgt hk hk'.symm
  have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
  simpa using hle

private lemma sample_exists {n c d0 : ℕ} (hn : 3 ≤ n) (hc : c < 2 * n - 1) (hd : d0 < 2 * n - 1)
    (h1 : d0 + 1 ≠ c) (h2 : d0 ≠ c) (h3 : d0 ≠ c + 1) (h4 : d0 + 1 ≠ c + (2 * n - 1))
    (h5 : d0 + (2 * n - 1) ≠ c + 1) :
    ∃ k : Fin (n - 2), c + 3 + 2 * (k : ℕ) = d0 ∨ c + 3 + 2 * (k : ℕ) = d0 + 1 ∨
      c + 3 + 2 * (k : ℕ) = d0 + (2 * n - 1) ∨ c + 3 + 2 * (k : ℕ) = d0 + 1 + (2 * n - 1) := by
  by_cases h : c + 2 ≤ d0
  · exact ⟨⟨(d0 - c - 2) / 2, by omega⟩, by dsimp only; omega⟩
  · exact ⟨⟨(d0 + (2 * n - 1) - c - 2) / 2, by omega⟩, by dsimp only; omega⟩

end Tools

private lemma modEq_lit {L x y : ℕ} (hx : x < 2 * L) (hy : y < 2 * L) (h : x ≡ y [MOD L]) :
    x = y ∨ x = y + L ∨ y = x + L := by
  have hL : 0 < L := by omega
  have h' : x % L = y % L := h
  have ex := Nat.div_add_mod x L
  have ey := Nat.div_add_mod y L
  have qx : x / L < 2 := (Nat.div_lt_iff_lt_mul hL).mpr hx
  have qy : y / L < 2 := (Nat.div_lt_iff_lt_mul hL).mpr hy
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp qx) with a | a <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp qy) with b | b <;>
    rw [a] at ex <;> rw [b] at ey <;> simp only [mul_zero, mul_one] at ex ey <;> omega

section Caps

variable {n N : ℕ} (hn : 4 ≤ n) (a : Fin N → Fin N → Fin (2 * n - 1))
  (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
  (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 1 - 1))
  (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 1 - 1))
include hn hNZ hWAR hWAL

/-- Points with rays in the directions `u - 1` and `u + 1 + M`, for `u = c` (`b = 0`) or `u = c + M`. -/
private def Ori {M N : ℕ} (a : Fin N → Fin N → Fin M) (b : Bool) (c : ℕ) (p : Fin N) : Prop :=
  ∃ q r : Fin N, q ≠ p ∧ r ≠ p ∧
    if b then dir a p q + 1 = c + M ∧ dir a p r = c + 1
    else (dir a p q + 1 = c ∨ dir a p q + 1 = c + 2 * M) ∧
      (dir a p r = c + 1 + M ∨ dir a p r + 2 * M = c + 1 + M)

/-- One orientation of a maximal angle has at most `2^(n-3)` apexes. -/
private lemma card_ori (b : Bool) {c : ℕ} (hc : c < 2 * n - 1) (T : Finset (Fin N))
    (hT : ∀ p ∈ T, Ori a b c p) : T.card ≤ 2 ^ (n - 3) := by
  apply card_le_two_pow_of_near a hNZ hWAR hWAL (n - 3) (fun k => c + 4 + 2 * (k : ℕ)) T
  intro i hi j hj hij
  obtain ⟨q, r, hq, hr, h1⟩ := hT i hi
  obtain ⟨q', r', hq', hr', h2⟩ := hT j hj
  have hdi : dir a i j = (a i j : ℕ) := dir_of_lt a hij
  have hdj : dir a j i = (a i j : ℕ) + (2 * n - 1) := dir_of_gt a hij
  have hlt := (a i j).isLt
  have g1 := angle a hNZ hWAR hWAL hq hij.ne'
  have g2 := angle a hNZ hWAR hWAL hr hij.ne'
  have g3 := angle a hNZ hWAR hWAL hq' hij.ne
  have g4 := angle a hNZ hWAR hWAL hr' hij.ne
  rw [hdi] at g1 g2
  rw [hdj] at g3 g4
  generalize (a i j : ℕ) = d0 at *
  clear hT hNZ hWAR hWAL hdi hdj hi hj
  have key : (d0 + 1 ≠ c + (2 * n - 1) ∧ d0 + 2 ≠ c + (2 * n - 1)) ∧
      (d0 ≠ c ∧ d0 ≠ c + 1 ∧ d0 ≠ c + 2) ∧ (d0 + 1 ≠ c ∧ d0 + 2 ≠ c) ∧
      (d0 + (2 * n - 1) ≠ c + 1 ∧ d0 + (2 * n - 1) ≠ c + 2) := by
    generalize 2 * n - 1 = M at *
    cases b
    · simp only [Bool.false_eq_true, if_false] at h1 h2
      obtain ⟨h1, h1'⟩ := h1
      obtain ⟨h2, h2'⟩ := h2
      refine ⟨?_, ?_, ?_, ?_⟩
      · clear g2 g3 g4 h1' h2 h2'; rcases h1 with h | h <;> omega
      · clear g1 g3 g4 h1 h2 h2'; rcases h1' with h | h <;> omega
      · clear g1 g2 g4 h1 h1' h2'; rcases h2 with h | h <;> omega
      · clear g1 g2 g3 h1 h1' h2; rcases h2' with h | h <;> omega
    · simp only [if_true] at h1 h2
      obtain ⟨h1, h1'⟩ := h1
      obtain ⟨h2, h2'⟩ := h2
      refine ⟨?_, ?_, ?_, ?_⟩
      · clear g1 g2 g4 h1 h1' h2'; omega
      · clear g1 g2 g3 h1 h1' h2; omega
      · clear g2 g3 g4 h1' h2 h2'; omega
      · clear g1 g3 g4 h1 h2 h2'; omega
  clear g1 g2 g3 g4 h1 h2
  have key : c + 3 ≤ d0 ∨ d0 + 3 ≤ c := by omega
  rcases key with h | h
  · exact ⟨⟨(d0 - c - 3) / 2, by omega⟩, by dsimp only; omega⟩
  · exact ⟨⟨(d0 + (2 * n - 1) - c - 3) / 2, by omega⟩, by dsimp only; omega⟩

/-- At most `2^(n-2) + 2^(n-3)` points have a ray in direction `s - 1` or `s`. -/
private lemma card_near {s : ℕ} (hs1 : 1 ≤ s) (hs : s < 2 * (2 * n - 1)) (T : Finset (Fin N))
    (hT : ∀ p ∈ T, near a p s) : T.card ≤ 2 ^ (n - 2) + 2 ^ (n - 3) := by
  classical
  obtain ⟨b, c, hc, hsc⟩ : ∃ (b : Bool) (c : ℕ), c < 2 * n - 1 ∧
      s = c + (if b then 2 * n - 1 else 0) := by
    by_cases h : s < 2 * n - 1
    · exact ⟨false, s, h, by simp⟩
    · exact ⟨true, s - (2 * n - 1), by omega, by simp; omega⟩
  have hO : (T.filter (fun p => Ori a b c p)).card ≤ 2 ^ (n - 3) :=
    card_ori hn a hNZ hWAR hWAL b hc _ (fun p hp => (Finset.mem_filter.mp hp).2)
  have hR : (T.filter (fun p => ¬ Ori a b c p)).card ≤ 2 ^ (n - 2) := by
    apply card_le_two_pow_of_near a hNZ hWAR hWAL (n - 2) (fun k => c + 3 + 2 * (k : ℕ))
    intro i hi j hj hij
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
    obtain ⟨q, hq, h1⟩ := hT i hi1
    obtain ⟨q', hq', h2⟩ := hT j hj1
    have hdi : dir a i j = (a i j : ℕ) := dir_of_lt a hij
    have hdj : dir a j i = (a i j : ℕ) + (2 * n - 1) := dir_of_gt a hij
    have hlt := (a i j).isLt
    have g1 := angle a hNZ hWAR hWAL hq hij.ne'
    have g3 := angle a hNZ hWAR hWAL hq' hij.ne
    have hi3 := fun h => hi2 ⟨q, j, hq, hij.ne', h⟩
    have hj3 := fun h => hj2 ⟨q', i, hq', hij.ne, h⟩
    rw [hdi] at g1 hi3
    rw [hdj] at g3 hj3
    generalize (a i j : ℕ) = d0 at *
    have b1 := dir_lt a i q
    have b2 := dir_lt a j q'
    cases b
    · simp only [Bool.false_eq_true, if_false, imp_false, not_and_or, not_or] at hi3 hj3 hsc
      clear hT hNZ hWAR hWAL hO
      refine sample_exists (by omega) hc hlt ?_ ?_ ?_ ?_ ?_ <;>
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
    · simp only [if_true, imp_false, not_and_or] at hi3 hj3 hsc
      clear hT hNZ hWAR hWAL hO
      refine sample_exists (by omega) hc hlt ?_ ?_ ?_ ?_ ?_ <;>
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
  have := Finset.card_filter_add_card_filter_not (s := T) (fun p => Ori a b c p)
  omega

end Caps

theorem main : H1 → H2 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5.H3 := by
  classical
  intro h1 h2 n N h8 hN a tb nz war wal ih apex path
  rcases Nat.lt_or_ge 8 n with h9 | h9
  swap
  · obtain rfl : n = 8 := by omega
    obtain rfl : N = 161 := by rw [hN]; norm_num
    exact h1 a tb nz war wal
  have war' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 1 - 1) := by
    rw [show 2 * n - 1 - 1 = 2 * n - 2 by omega]; exact war
  have wal' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 1 - 1) := by
    rw [show 2 * n - 1 - 1 = 2 * n - 2 by omega]; exact wal
  have hn4 : 4 ≤ n := by omega
  refine h2 n N a h9 hN ⟨tb, nz, war, wal⟩
    (fun m K b h4 hm hb => ih h4 hm b hb.1 hb.2.1 hb.2.2.1 hb.2.2.2) ⟨?_, ?_, ?_⟩
  · intro c hc
    have capA : {p : Fin N | ∃ q r : Fin N, q ≠ p ∧ r ≠ p ∧
        dir a p q + 1 ≡ c [MOD 2 * (2 * n - 1)] ∧
          dir a p r ≡ c + 1 + (2 * n - 1) [MOD 2 * (2 * n - 1)]}.ncard ≤ 2 ^ (n - 3) := by
      rw [Set.ncard_eq_toFinset_card']
      apply card_ori hn4 a nz war' wal' false hc
      intro p hp
      rw [Set.mem_toFinset] at hp
      obtain ⟨q, r, hq, hr, e1, e2⟩ := hp
      have b1 := dir_lt a p q
      have b2 := dir_lt a p r
      have e1' := modEq_lit (by omega) (by omega) e1
      have e2' := modEq_lit (by omega) (by omega) e2
      refine ⟨q, r, hq, hr, ?_⟩
      simp only [Bool.false_eq_true, if_false]
      constructor <;> omega
    have capB : {p : Fin N | ∃ q r : Fin N, q ≠ p ∧ r ≠ p ∧
        dir a p q + 1 ≡ c + (2 * n - 1) [MOD 2 * (2 * n - 1)] ∧
          dir a p r ≡ c + (2 * n - 1) + 1 + (2 * n - 1) [MOD 2 * (2 * n - 1)]}.ncard ≤
            2 ^ (n - 3) := by
      rw [Set.ncard_eq_toFinset_card']
      apply card_ori hn4 a nz war' wal' true hc
      intro p hp
      rw [Set.mem_toFinset] at hp
      obtain ⟨q, r, hq, hr, e1, e2⟩ := hp
      have b1 := dir_lt a p q
      have b2 := dir_lt a p r
      have e1' := modEq_lit (by omega) (by omega) e1
      have e2' := modEq_lit (by omega) (by omega) e2
      refine ⟨q, r, hq, hr, ?_⟩
      simp only [if_true]
      constructor <;> omega
    have hap : 2 ^ (n - 3) < {p : Fin N | ∃ q r : Fin N, q ≠ p ∧ r ≠ p ∧
        ((dir a p q + 1 ≡ c [MOD 2 * (2 * n - 1)] ∧
            dir a p r ≡ c + 1 + (2 * n - 1) [MOD 2 * (2 * n - 1)]) ∨
         (dir a p q + 1 ≡ c + (2 * n - 1) [MOD 2 * (2 * n - 1)] ∧
            dir a p r ≡ c + 1 [MOD 2 * (2 * n - 1)]))}.ncard := apex c hc
    refine ⟨capA, capB, lt_of_lt_of_le hap (le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
      (Set.ncard_union_le _ _))⟩
    rintro p ⟨q, r, hq, hr, h | h⟩
    · exact Or.inl ⟨q, r, hq, hr, h⟩
    · refine Or.inr ⟨q, r, hq, hr, h.1, h.2.trans ?_⟩
      have e : c + (2 * n - 1) + 1 + (2 * n - 1) = c + 1 + 2 * (2 * n - 1) := by omega
      show c + 1 ≡ c + (2 * n - 1) + 1 + (2 * n - 1) [MOD 2 * (2 * n - 1)]
      rw [e]
      exact (Nat.add_mod_right _ _).symm
  · intro s hs1 hs
    have h : {p : Fin N | near a p s}.ncard ≤ 2 ^ (n - 2) + 2 ^ (n - 3) := by
      rw [Set.ncard_eq_toFinset_card']
      exact card_near hn4 a nz war' wal' hs1 hs _ (fun p hp => by simpa using hp)
    exact h
  · intro c hc1 hc2
    have side : ∃ P : Finset (Fin N), 2 ^ (n - 2) + 2 ^ (n - 4) < P.card ∧
        ∀ i ∈ P, ∀ j ∈ P, (near a i (c + 1) ↔ near a j (c + 1)) := by
      have hs := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
        (fun p => near a p (c + 1))
      rw [Finset.card_univ, Fintype.card_fin] at hs
      have p1 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
        rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]; ring
      have p2 : 2 ^ (n - 3) = 2 * 2 ^ (n - 4) := by
        rw [show n - 3 = (n - 4) + 1 by omega, pow_succ]; ring
      by_cases hb : 2 ^ (n - 2) + 2 ^ (n - 4) <
          (Finset.univ.filter (fun p => near a p (c + 1))).card
      · refine ⟨_, hb, fun i hi j hj => ?_⟩
        exact iff_of_true (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      · refine ⟨Finset.univ.filter (fun p => ¬ near a p (c + 1)), by omega, fun i hi j hj => ?_⟩
        exact iff_of_false (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    obtain ⟨P, hP, hiff⟩ := side
    have hav : ∀ i ∈ P, ∀ j ∈ P, i < j → (a i j : ℕ) ≠ c ∧ (a i j : ℕ) ≠ c + 1 := by
      intro i hi j hj hij
      constructor
      · intro h
        exact near_sep a nz war' wal' hij (s := c + 1) (Or.inr (Or.inl (by omega))) (hiff i hi j hj)
      · intro h
        exact near_sep a nz war' wal' hij (s := c + 1) (Or.inl (by omega)) (hiff i hi j hj)
    obtain ⟨i, hi, j, hj, k, hk, hij, hjk, x, y, hxy, e1, e2, e3, e4⟩ := path c hc1 hc2 P hP
    have v1 := hav i hi j hj hij
    have v2 := hav j hj k hk hjk
    have v3 := hav i hi k hk (hij.trans hjk)
    have t := tb i j k hij hjk
    simp only [Fin.le_def] at t
    refine ⟨i, j, k, hij, hjk, hiff i hi j hj, hiff j hj k hk, ?_, ?_⟩
    · rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · left; omega
      · right; omega
    · rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> omega

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1
