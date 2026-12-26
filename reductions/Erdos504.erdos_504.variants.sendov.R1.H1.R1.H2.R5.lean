import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1
import Mathlib

/-!
Reduction of the discrete second-band bound to a minimal counterexample.

Write `B n = 2 ^ (n - 1) + 2 ^ (n - 3)`, so `B n = 2 * B (n - 1)` for `n ≥ 5`.
- `H1`: the bound for `n = 4, 5, 6`. `H2`: the bound for `n = 7`. Both are known (merged on sibling routes).
- `H3` (open): for `n ≥ 8` there is no labelling of exactly `B n + 1` points for which
  1. the bound holds at every smaller level,
  2. every direction class has more than `2 ^ (n - 3)` apexes of maximal angles, and
  3. for every `c` in `[1, 2n - 5]`, every set of more than `B (n - 1)` points contains a path
     `i < j < k` whose two labels lie in `[c - 1, c + 3]` and differ by `2` or `3`.
`main` proves that a counterexample to the parent with least `n` has properties 1, 2 and 3.
Property 2 is the apex inequality of @Ezio99 (github.com/Ezio99/sendov-second-band, Apache 2.0; the
section `Apex` below is adapted from `lean/Apex.lean` there). Property 3 is the merge of the
three classes `c, c + 1, c + 2`: a set without such a path is a labelling at level `n - 1`.

`H3` is equivalent to the parent bound for `n ≥ 8` given `H1` and `H2`. It is not known to be easier;
it only makes the induction data available.

-- Credit: @bigdegenenergy (merge step, induction), @Ezio99 (apex inequality)
-/

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5

def H1 : Prop :=
  ∀ {n N : ℕ}, 4 ≤ n → n ≤ 6 → ∀ (a : Fin N → Fin N → Fin (2 * n - 1)),
    (∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j)) →
    (∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) →
    (∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2)) →
    (∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2)) →
    N ≤ 2 ^ (n - 1) + 2 ^ (n - 3)

def H2 : Prop :=
  ∀ {N : ℕ}, ∀ (a : Fin N → Fin N → Fin 13),
    (∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j)) →
    (∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) →
    (∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 12)) →
    (∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 12)) →
    N ≤ 80

def H3 : Prop :=
  ∀ {n N : ℕ}, 8 ≤ n → N = 2 ^ (n - 1) + 2 ^ (n - 3) + 1 →
    ∀ (a : Fin N → Fin N → Fin (2 * n - 1)),
    (∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j)) →
    (∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) →
    (∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2)) →
    (∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2)) →
    (∀ {m N : ℕ}, 4 ≤ m → m < n → ∀ (b : Fin N → Fin N → Fin (2 * m - 1)),
      (∀ i j k : Fin N, i < j → j < k →
        (b i j ≤ b i k ∧ b i k ≤ b j k) ∨ (b j k ≤ b i k ∧ b i k ≤ b i j)) →
      (∀ i j k : Fin N, i < j → j < k →
        (b i j : ℕ) + 2 ≤ b j k ∨ (b j k : ℕ) + 2 ≤ b i j) →
      (∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
        ¬((b j k₁ : ℕ) = 0 ∧ (b j k₂ : ℕ) = 2 * m - 2)) →
      (∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
        ¬((b i₁ j : ℕ) = 0 ∧ (b i₂ j : ℕ) = 2 * m - 2)) →
      N ≤ 2 ^ (m - 1) + 2 ^ (m - 3)) →
    (let dir : Fin N → Fin N → ℕ :=
        fun p q => if p < q then (a p q : ℕ) else (a q p : ℕ) + (2 * n - 1)
      ∀ c : ℕ, c < 2 * n - 1 →
        2 ^ (n - 3) < {p : Fin N | ∃ q r : Fin N, q ≠ p ∧ r ≠ p ∧
          ((dir p q + 1 ≡ c [MOD 2 * (2 * n - 1)] ∧
              dir p r ≡ c + 1 + (2 * n - 1) [MOD 2 * (2 * n - 1)]) ∨
           (dir p q + 1 ≡ c + (2 * n - 1) [MOD 2 * (2 * n - 1)] ∧
              dir p r ≡ c + 1 [MOD 2 * (2 * n - 1)]))}.ncard) →
    (∀ c : ℕ, 1 ≤ c → c + 5 ≤ 2 * n → ∀ P : Finset (Fin N), 2 ^ (n - 2) + 2 ^ (n - 4) < P.card →
      ∃ i ∈ P, ∃ j ∈ P, ∃ k ∈ P, i < j ∧ j < k ∧ ∃ x y : ℕ,
        ((x = a i j ∧ y = a j k) ∨ (x = a j k ∧ y = a i j)) ∧
        c ≤ x + 1 ∧ y ≤ c + 3 ∧ x + 2 ≤ y ∧ y ≤ x + 3) →
    False

section Apex

/-- Direction of the ray from `p` to `q`, in `[0, 2M)`. -/
private def dir {M N : ℕ} (a : Fin N → Fin N → Fin M) (p q : Fin N) : ℕ :=
  if p < q then (a p q : ℕ) else (a q p : ℕ) + M

/-- `p` is the apex of a maximal angle around class `c`: it has rays in directions `c - 1` and `c + 1 + M`,
or in directions `c - 1 + M` and `c + 1` (all mod `2M`). -/
private def IsApex {M N : ℕ} (a : Fin N → Fin N → Fin M) (c : ℕ) (p : Fin N) : Prop :=
  ∃ q r : Fin N, q ≠ p ∧ r ≠ p ∧
    ((dir a p q + 1 ≡ c [MOD 2 * M] ∧ dir a p r ≡ c + 1 + M [MOD 2 * M]) ∨
     (dir a p q + 1 ≡ c + M [MOD 2 * M] ∧ dir a p r ≡ c + 1 [MOD 2 * M]))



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

/-- `p` has a ray in direction `c - 1`, `c` or `c + 1` (mod `2M`, for `c < M`). -/
private def Up {M N : ℕ} (a : Fin N → Fin N → Fin M) (c : ℕ) (p : Fin N) : Prop :=
  ∃ q : Fin N, q ≠ p ∧
    (dir a p q + 1 = c ∨ dir a p q = c ∨ dir a p q = c + 1 ∨ dir a p q + 1 = c + 2 * M)

/-- `p` has a ray in direction `c - 1 + M`, `c + M` or `c + 1 + M` (mod `2M`, for `c < M`). -/
private def Down {M N : ℕ} (a : Fin N → Fin N → Fin M) (c : ℕ) (p : Fin N) : Prop :=
  ∃ q : Fin N, q ≠ p ∧
    (dir a p q + 1 = c + M ∨ dir a p q = c + M ∨ dir a p q = c + 1 + M ∨
      dir a p q + 2 * M = c + 1 + M)

private lemma modEq_of_eq_add {L x y : ℕ} (h : x = y + L) : x ≡ y [MOD L] := by
  subst h; exact Nat.add_mod_right y L

private lemma modEq_of_add_eq {L x y : ℕ} (h : x + L = y) : x ≡ y [MOD L] := by
  subst h; exact (Nat.add_mod_right x L).symm

private lemma apex_of_up_down {M N : ℕ} (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    {c : ℕ} (hc : c < M) {p : Fin N} (hu : Up a c p) (hd : Down a c p) : IsApex a c p := by
  obtain ⟨q, hq, hx⟩ := hu
  obtain ⟨r, hr, hy⟩ := hd
  have hang := angle a hNZ hWAR hWAL hq hr
  have hxl := dir_lt a p q
  have hyl := dir_lt a p r
  have key : ((dir a p q + 1 = c ∨ dir a p q + 1 = c + 2 * M) ∧
        (dir a p r = c + 1 + M ∨ dir a p r + 2 * M = c + 1 + M)) ∨
      (dir a p r + 1 = c + M ∧ dir a p q = c + 1) := by omega
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨q, r, hq, hr, Or.inl ⟨?_, ?_⟩⟩
    · rcases h1 with h | h
      · rw [h]
      · exact modEq_of_eq_add h
    · rcases h2 with h | h
      · rw [h]
      · exact modEq_of_add_eq h
  · refine ⟨r, q, hr, hq, Or.inr ⟨?_, ?_⟩⟩
    · rw [h1]
    · rw [h2]

private lemma sample_exists {n c d0 : ℕ} (hn : 3 ≤ n) (hc : c < 2 * n - 1) (hd : d0 < 2 * n - 1)
    (h1 : d0 + 1 ≠ c) (h2 : d0 ≠ c) (h3 : d0 ≠ c + 1) (h4 : d0 + 1 ≠ c + (2 * n - 1))
    (h5 : d0 + (2 * n - 1) ≠ c + 1) :
    ∃ k : Fin (n - 2), c + 3 + 2 * (k : ℕ) = d0 ∨ c + 3 + 2 * (k : ℕ) = d0 + 1 ∨
      c + 3 + 2 * (k : ℕ) = d0 + (2 * n - 1) ∨ c + 3 + 2 * (k : ℕ) = d0 + 1 + (2 * n - 1) := by
  by_cases h : c + 2 ≤ d0
  · exact ⟨⟨(d0 - c - 2) / 2, by omega⟩, by dsimp only; omega⟩
  · exact ⟨⟨(d0 + (2 * n - 1) - c - 2) / 2, by omega⟩, by dsimp only; omega⟩

/-- **Apex inequality.** For every class `c`: `N ≤ 2^(n-1) + #(apexes of maximal angles around c)`. -/
private theorem card_le_add_apex {n N : ℕ} (hn : 3 ≤ n) (a : Fin N → Fin N → Fin (2 * n - 1))
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (c : ℕ) (hc : c < 2 * n - 1) :
    N ≤ 2 ^ (n - 1) + {p : Fin N | IsApex a c p}.ncard := by
  classical
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 1 - 1) := by
    intro j k₁ k₂ h1 h2
    rw [show 2 * n - 1 - 1 = 2 * n - 2 by omega]
    exact hWAR j k₁ k₂ h1 h2
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 1 - 1) := by
    intro i₁ i₂ j h1 h2
    rw [show 2 * n - 1 - 1 = 2 * n - 2 by omega]
    exact hWAL i₁ i₂ j h1 h2
  let S : Finset (Fin N) := Finset.univ.filter (fun p => IsApex a c p)
  let A : Finset (Fin N) := Finset.univ.filter (fun p => ¬ Down a c p)
  let B : Finset (Fin N) := Finset.univ.filter (fun p => ¬ Up a c p)
  have hA : A.card ≤ 2 ^ (n - 2) := by
    apply card_le_two_pow_of_near a hNZ hWAR' hWAL' (n - 2) (fun k => c + 3 + 2 * (k : ℕ)) A
    intro i hi j hj hij
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hdi : dir a i j = (a i j : ℕ) := dir_of_lt a hij
    have hdj : dir a j i = (a i j : ℕ) + (2 * n - 1) := dir_of_gt a hij
    have hlt := (a i j).isLt
    have h1 : ¬(dir a i j + 1 = c + (2 * n - 1) ∨ dir a i j = c + (2 * n - 1) ∨
        dir a i j = c + 1 + (2 * n - 1) ∨ dir a i j + 2 * (2 * n - 1) = c + 1 + (2 * n - 1)) :=
      fun h => hi ⟨j, hij.ne', h⟩
    have h2 : ¬(dir a j i + 1 = c + (2 * n - 1) ∨ dir a j i = c + (2 * n - 1) ∨
        dir a j i = c + 1 + (2 * n - 1) ∨ dir a j i + 2 * (2 * n - 1) = c + 1 + (2 * n - 1)) :=
      fun h => hj ⟨i, hij.ne, h⟩
    rw [hdi] at h1
    rw [hdj] at h2
    exact sample_exists hn hc hlt (by omega) (by omega) (by omega) (by omega) (by omega)
  have hB : B.card ≤ 2 ^ (n - 2) := by
    apply card_le_two_pow_of_near a hNZ hWAR' hWAL' (n - 2) (fun k => c + 3 + 2 * (k : ℕ)) B
    intro i hi j hj hij
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hdi : dir a i j = (a i j : ℕ) := dir_of_lt a hij
    have hdj : dir a j i = (a i j : ℕ) + (2 * n - 1) := dir_of_gt a hij
    have hlt := (a i j).isLt
    have h1 : ¬(dir a i j + 1 = c ∨ dir a i j = c ∨ dir a i j = c + 1 ∨
        dir a i j + 1 = c + 2 * (2 * n - 1)) :=
      fun h => hi ⟨j, hij.ne', h⟩
    have h2 : ¬(dir a j i + 1 = c ∨ dir a j i = c ∨ dir a j i = c + 1 ∨
        dir a j i + 1 = c + 2 * (2 * n - 1)) :=
      fun h => hj ⟨i, hij.ne, h⟩
    rw [hdi] at h1
    rw [hdj] at h2
    exact sample_exists hn hc hlt (by omega) (by omega) (by omega) (by omega) (by omega)
  have hcover : (Finset.univ : Finset (Fin N)) ⊆ A ∪ B ∪ S := by
    intro p _
    simp only [A, B, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hd : Down a c p
    · by_cases hu : Up a c p
      · exact Or.inr (apex_of_up_down a hNZ hWAR' hWAL' hc hu hd)
      · exact Or.inl (Or.inr hu)
    · exact Or.inl (Or.inl hd)
  have hcard : N ≤ A.card + B.card + S.card := by
    have h0 : (Finset.univ : Finset (Fin N)).card = N := by simp
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le (A ∪ B) S
    have h3 := Finset.card_union_le A B
    omega
  have hSn : {p : Fin N | IsApex a c p}.ncard = S.card := by
    rw [← Set.ncard_coe_finset S]
    congr 1
    ext p
    simp [S]
  have hpow : 2 ^ (n - 1) = 2 ^ (n - 2) + 2 ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    ring
  rw [hSn]
  omega


end Apex

/-- Merge the classes `c, c + 1, c + 2`. -/
private def mg (c x : ℕ) : ℕ := if x ≤ c then x else if x ≤ c + 2 then c else x - 2

private lemma mg_mono (c : ℕ) {x y : ℕ} (h : x ≤ y) : mg c x ≤ mg c y := by
  unfold mg; split_ifs <;> omega

private lemma mg_gap (c : ℕ) {x y : ℕ} (h : x + 2 ≤ y)
    (hb : ¬(c ≤ x + 1 ∧ y ≤ c + 3 ∧ x + 2 ≤ y ∧ y ≤ x + 3)) : mg c x + 2 ≤ mg c y := by
  unfold mg; split_ifs <;> omega

private lemma mg_zero {c x : ℕ} (hc : 1 ≤ c) (h : mg c x = 0) : x = 0 := by
  unfold mg at h; split_ifs at h <;> omega

private lemma mg_top {n c x : ℕ} (hc : c + 5 ≤ 2 * n) (hx : x < 2 * n - 1)
    (h : mg c x = 2 * (n - 1) - 2) : x = 2 * n - 2 := by
  unfold mg at h; split_ifs at h <;> omega

private lemma mg_lt {n c x : ℕ} (hc : c + 5 ≤ 2 * n) (hx : x < 2 * n - 1) :
    mg c x < 2 * (n - 1) - 1 := by
  unfold mg; split_ifs <;> omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1.H2 := by
  intro h1 h2 h3 n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro N hn a hTB hNZ hWAR hWAL
  by_cases h6 : n ≤ 6
  · exact h1 hn h6 a hTB hNZ hWAR hWAL
  by_cases h7 : n = 7
  · subst h7
    have h := h2 a hTB hNZ hWAR hWAL
    norm_num
    exact h
  have h8 : 8 ≤ n := by omega
  by_contra hlt
  rw [not_le] at hlt
  set B := 2 ^ (n - 1) + 2 ^ (n - 3) with hB
  let e : Fin (B + 1) → Fin N := Fin.castLE hlt
  have he : ∀ {i j : Fin (B + 1)}, i < j → e i < e j := fun h => h
  let a' : Fin (B + 1) → Fin (B + 1) → Fin (2 * n - 1) := fun i j => a (e i) (e j)
  have tb : ∀ i j k : Fin (B + 1), i < j → j < k →
      (a' i j ≤ a' i k ∧ a' i k ≤ a' j k) ∨ (a' j k ≤ a' i k ∧ a' i k ≤ a' i j) :=
    fun i j k h h' => hTB _ _ _ (he h) (he h')
  have nz : ∀ i j k : Fin (B + 1), i < j → j < k →
      (a' i j : ℕ) + 2 ≤ a' j k ∨ (a' j k : ℕ) + 2 ≤ a' i j :=
    fun i j k h h' => hNZ _ _ _ (he h) (he h')
  have war : ∀ j k₁ k₂ : Fin (B + 1), j < k₁ → j < k₂ →
      ¬((a' j k₁ : ℕ) = 0 ∧ (a' j k₂ : ℕ) = 2 * n - 2) :=
    fun j k₁ k₂ h h' => hWAR _ _ _ (he h) (he h')
  have wal : ∀ i₁ i₂ j : Fin (B + 1), i₁ < j → i₂ < j →
      ¬((a' i₁ j : ℕ) = 0 ∧ (a' i₂ j : ℕ) = 2 * n - 2) :=
    fun i₁ i₂ j h h' => hWAL _ _ _ (he h) (he h')
  refine h3 h8 rfl a' tb nz war wal ?_ ?_ ?_
  · intro m N' hm hmn b b1 b2 b3 b4
    exact IH m hmn hm b b1 b2 b3 b4
  · intro dir c hc
    have h := card_le_add_apex (by omega : 3 ≤ n) a' nz war wal c hc
    have h' : 2 ^ (n - 3) < {p : Fin (B + 1) | IsApex a' c p}.ncard := by omega
    exact h'
  · intro c hc1 hc2 P hP
    by_contra hno
    have key : ∀ i ∈ P, ∀ j ∈ P, ∀ k ∈ P, i < j → j < k → ∀ x y : ℕ,
        ((x = a' i j ∧ y = a' j k) ∨ (x = a' j k ∧ y = a' i j)) →
        ¬(c ≤ x + 1 ∧ y ≤ c + 3 ∧ x + 2 ≤ y ∧ y ≤ x + 3) :=
      fun i hi j hj k hk hij hjk x y hxy hb => hno ⟨i, hi, j, hj, k, hk, hij, hjk, x, y, hxy, hb⟩
    let f := P.orderEmbOfFin rfl
    have hf : ∀ i, f i ∈ P := fun i => P.orderEmbOfFin_mem rfl i
    have hfl : ∀ {i j}, i < j → f i < f j := fun h => f.strictMono h
    let b : Fin P.card → Fin P.card → Fin (2 * (n - 1) - 1) :=
      fun i j => ⟨mg c (a' (f i) (f j)), mg_lt hc2 (a' (f i) (f j)).isLt⟩
    have hle := IH (n - 1) (by omega) (by omega) b ?_ ?_ ?_ ?_
    · rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - 3 = n - 4 by omega] at hle
      omega
    · intro i j k hij hjk
      rcases tb _ _ _ (hfl hij) (hfl hjk) with ⟨u, v⟩ | ⟨u, v⟩
      · exact Or.inl ⟨mg_mono c u, mg_mono c v⟩
      · exact Or.inr ⟨mg_mono c u, mg_mono c v⟩
    · intro i j k hij hjk
      have hk := key _ (hf i) _ (hf j) _ (hf k) (hfl hij) (hfl hjk)
      rcases nz _ _ _ (hfl hij) (hfl hjk) with u | u
      · exact Or.inl (mg_gap c u (hk _ _ (Or.inl ⟨rfl, rfl⟩)))
      · exact Or.inr (mg_gap c u (hk _ _ (Or.inr ⟨rfl, rfl⟩)))
    · intro j k₁ k₂ hj hk h
      exact war _ _ _ (hfl hj) (hfl hk) ⟨mg_zero hc1 h.1, mg_top hc2 (a' _ _).isLt h.2⟩
    · intro i₁ i₂ j hj hk h
      exact wal _ _ _ (hfl hj) (hfl hk) ⟨mg_zero hc1 h.1, mg_top hc2 (a' _ _).isLt h.2⟩

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5
