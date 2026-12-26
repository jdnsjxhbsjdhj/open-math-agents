import OMAStatements.S_e_lions_grid

/-!
# Disproof of `e-lions-grid`

For every `n ≥ 4`, `n - 1` lions can clear the `n × n` grid in `2 * n` rounds under the
vertex-clearing contamination rule `OMA.S_e_lions_grid.spread`:
* Rounds `0 ≤ t ≤ n - 3`: sweep the anti-diagonals `i + j = t` (duplicating lions 0 and 1 at
  `(0, t)` so all `t + 1 ≤ n - 2` vertices of the diagonal are occupied).
* Four transition rounds `t = n - 2, n - 1, n, n + 1`: bypass the single extra vertex of the
  longest anti-diagonal `i + j = n - 1` by clearing `(0, n - 1)` and `(1, n - 1)` ahead of the
  wave while covering `(1, n - 3)` and `(n - 2, 0)` on the subsequent round, arriving at
  `{(i + 1, n - 2 - i) | i < n - 1}` with all vertices of `i + j < n` clean.
* Rounds `n + 2 ≤ t ≤ 2 * n`: sweep the anti-diagonals `i + j = t - 2` all the way to
  `(n - 1, n - 1)`, leaving no vertex contaminated at round `2 * n`.
-/

namespace LionsGridDisproof

open OMA.S_e_lions_grid

private lemma adj_iff {n : ℕ} (u v : Vtx n) :
    adj u v = true ↔
      (u.1.val = v.1.val ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
      (u.2.val = v.2.val ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) := by
  simp [adj, Fin.ext_iff]

private lemma adj_sum_le {n : ℕ} {u v : Vtx n} (h : adj u v = true) :
    u.1.val + u.2.val ≤ v.1.val + v.2.val + 1 := by
  rw [adj_iff] at h; omega

private lemma mem_lions_iff {n k : ℕ} (p : Fin k → Vtx n) (v : Vtx n) :
    v ∈ lions p ↔ ∃ i : Fin k, p i = v := by
  simp [lions]

private lemma mem_contaminated_succ {n k : ℕ} (pos : ℕ → Fin k → Vtx n)
    {t t' : ℕ} (h : t' = t + 1) (v : Vtx n) :
    v ∈ contaminated pos t' ↔
      v ∉ lions (pos t') ∧
        (v ∈ contaminated pos t ∨ ∃ u ∈ contaminated pos t, u ∉ lions (pos t') ∧ adj u v = true) := by
  subst h
  simp only [contaminated, spread, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  constructor
  · rintro ⟨hvL, hC | ⟨u, ⟨huC, huL⟩, hadj⟩⟩
    · exact ⟨hvL, Or.inl hC⟩
    · exact ⟨hvL, Or.inr ⟨u, huC, huL, hadj⟩⟩
  · rintro ⟨hvL, hC | ⟨u, huC, huL, hadj⟩⟩
    · exact ⟨hvL, Or.inl hC⟩
    · exact ⟨hvL, Or.inr ⟨u, ⟨huC, huL⟩, hadj⟩⟩

private def posC (n t i : ℕ) : ℕ × ℕ :=
  if t ≤ n - 3 then
    if i ≤ 1 then (0, t)
    else (min (i - 1) t, t - min (i - 1) t)
  else if t = n - 2 then
    if i = 0 then (0, n - 2)
    else if i = 1 then (1, n - 3)
    else if i < n - 2 then (i, n - 2 - i)
    else (n - 3, 0)
  else if t = n - 1 then
    if i = 0 then (0, n - 1)
    else if i = 1 then (1, n - 2)
    else if i < n - 2 then (i, n - 2 - i)
    else (n - 3, 0)
  else if t = n then
    if i = 0 then (1, n - 1)
    else if i = 1 then (1, n - 3)
    else if i < n - 2 then (i, n - 2 - i)
    else (n - 2, 0)
  else if t = n + 1 then
    (i + 1, n - 2 - i)
  else
    let s := min (t - 2) (2 * n - 2)
    let r := max (i + 1) (s - (n - 1))
    (r, s - r)

private lemma posC_fst_lt {n t i : ℕ} (hn : 4 ≤ n) (hi : i < n - 1) : (posC n t i).1 < n := by
  unfold posC
  split_ifs <;> dsimp only <;> omega

private lemma posC_snd_lt {n t i : ℕ} (hn : 4 ≤ n) (hi : i < n - 1) : (posC n t i).2 < n := by
  unfold posC
  split_ifs <;> dsimp only <;> omega

private def posFn (n : ℕ) (hn : 4 ≤ n) (t : ℕ) (i : Fin (n - 1)) : Vtx n :=
  (⟨(posC n t i.val).1, posC_fst_lt hn i.isLt⟩, ⟨(posC n t i.val).2, posC_snd_lt hn i.isLt⟩)

private def stepOk (a b : ℕ × ℕ) : Prop :=
  (b.1 = a.1 ∧ b.2 = a.2) ∨
  (a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨
  (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1))

private lemma posC_step {n : ℕ} (hn : 4 ≤ n) (t i : ℕ) (hi : i < n - 1) :
    stepOk (posC n t i) (posC n (t + 1) i) := by
  unfold stepOk posC
  by_cases h1 : t + 1 ≤ n - 3
  · rw [if_pos h1, if_pos (by omega : t ≤ n - 3)]
    split_ifs <;> dsimp only <;> omega
  · by_cases h2 : t = n - 3
    · rw [if_pos (by omega : t ≤ n - 3), if_neg h1, if_pos (by omega : t + 1 = n - 2)]
      split_ifs <;> dsimp only <;> omega
    · by_cases h3 : t = n - 2
      · rw [if_neg (by omega : ¬ t ≤ n - 3), if_pos h3,
            if_neg h1, if_neg (by omega : ¬ t + 1 = n - 2), if_pos (by omega : t + 1 = n - 1)]
        split_ifs <;> dsimp only <;> omega
      · by_cases h4 : t = n - 1
        · rw [if_neg (by omega : ¬ t ≤ n - 3), if_neg h3, if_pos h4,
              if_neg h1, if_neg (by omega : ¬ t + 1 = n - 2), if_neg (by omega : ¬ t + 1 = n - 1),
              if_pos (by omega : t + 1 = n)]
          split_ifs <;> dsimp only <;> omega
        · by_cases h5 : t = n
          · rw [if_neg (by omega : ¬ t ≤ n - 3), if_neg h3, if_neg h4, if_pos h5,
                if_neg h1, if_neg (by omega : ¬ t + 1 = n - 2), if_neg (by omega : ¬ t + 1 = n - 1),
                if_neg (by omega : ¬ t + 1 = n), if_pos (by omega : t + 1 = n + 1)]
            split_ifs <;> dsimp only <;> omega
          · by_cases h6 : t = n + 1
            · rw [if_neg (by omega : ¬ t ≤ n - 3), if_neg h3, if_neg h4, if_neg h5, if_pos h6,
                  if_neg h1, if_neg (by omega : ¬ t + 1 = n - 2), if_neg (by omega : ¬ t + 1 = n - 1),
                  if_neg (by omega : ¬ t + 1 = n), if_neg (by omega : ¬ t + 1 = n + 1)]
              dsimp only; omega
            · rw [if_neg (by omega : ¬ t ≤ n - 3), if_neg h3, if_neg h4, if_neg h5, if_neg h6,
                  if_neg h1, if_neg (by omega : ¬ t + 1 = n - 2), if_neg (by omega : ¬ t + 1 = n - 1),
                  if_neg (by omega : ¬ t + 1 = n), if_neg (by omega : ¬ t + 1 = n + 1)]
              dsimp only; omega

private lemma posFn_step (n : ℕ) (hn : 4 ≤ n) (t : ℕ) (i : Fin (n - 1)) :
    posFn n hn (t + 1) i = posFn n hn t i ∨ adj (posFn n hn t i) (posFn n hn (t + 1) i) = true := by
  have h := posC_step hn t i.val i.isLt
  rw [adj_iff]
  simp only [posFn, Prod.mk.injEq, Fin.ext_iff]
  exact h

private lemma mem_lions_posFn {n : ℕ} (hn : 4 ≤ n) (t : ℕ) (v : Vtx n) (i : ℕ)
    (hi : i < n - 1) (h1 : (posC n t i).1 = v.1.val) (h2 : (posC n t i).2 = v.2.val) :
    v ∈ lions (posFn n hn t) := by
  rw [mem_lions_iff]
  exact ⟨⟨i, hi⟩, Prod.ext (Fin.ext h1) (Fin.ext h2)⟩

private lemma diag_phase1_covered {n : ℕ} (hn : 4 ≤ n) {t : ℕ} (ht : t ≤ n - 3) (v : Vtx n)
    (hs : v.1.val + v.2.val = t) : v ∈ lions (posFn n hn t) := by
  by_cases h0 : v.1.val = 0
  · refine mem_lions_posFn hn t v 0 (by omega) ?_ ?_ <;>
      (unfold posC; rw [if_pos ht]; simp only [Nat.zero_le, ↓reduceIte]; omega)
  · refine mem_lions_posFn hn t v (v.1.val + 1) (by omega) ?_ ?_ <;>
      (unfold posC; rw [if_pos ht]; split_ifs <;> dsimp only <;> omega)

private lemma phase1_inv (n : ℕ) (hn : 4 ≤ n) :
    ∀ t, t ≤ n - 3 → ∀ v ∈ contaminated (posFn n hn) t, t < v.1.val + v.2.val
  | 0, _, v, hv => by
    simp only [contaminated, Finset.mem_sdiff, Finset.mem_univ, true_and] at hv
    by_contra h
    exact hv (diag_phase1_covered hn (Nat.zero_le _) v (by omega))
  | t + 1, ht, v, hv => by
    rw [mem_contaminated_succ _ rfl] at hv
    obtain ⟨hvL, hcase⟩ := hv
    have ih := phase1_inv n hn t (by omega)
    have hge : t + 1 ≤ v.1.val + v.2.val := by
      rcases hcase with hC | ⟨u, huC, huL, hadj⟩
      · have := ih v hC; omega
      · have hu := ih u huC
        have hne : u.1.val + u.2.val ≠ t + 1 := fun hs =>
          huL (diag_phase1_covered hn ht u hs)
        have := adj_sum_le hadj; omega
    exact lt_of_le_of_ne hge fun heq => hvL (diag_phase1_covered hn ht v heq.symm)

private lemma phase2_A (n : ℕ) (hn : 4 ≤ n) (v : Vtx n)
    (hv : v ∈ contaminated (posFn n hn) (n - 2)) :
    n - 1 ≤ v.1.val + v.2.val ∨ (v.1.val = n - 2 ∧ v.2.val = 0) := by
  rw [mem_contaminated_succ _ (by omega : n - 2 = (n - 3) + 1)] at hv
  obtain ⟨hvL, hcase⟩ := hv
  have hprev := phase1_inv n hn (n - 3) le_rfl
  have hcov : ∀ w : Vtx n, w.1.val + w.2.val = n - 2 → w.1.val ≠ n - 2 →
      w ∈ lions (posFn n hn (n - 2)) := by
    intro w hs hne
    refine mem_lions_posFn hn (n - 2) w w.1.val (by omega) ?_ ?_ <;>
      (unfold posC; rw [if_neg (by omega), if_pos rfl]; split_ifs <;> dsimp only <;> omega)
  have hcov_last : ∀ w : Vtx n, w.1.val = n - 3 → w.2.val = 0 →
      w ∈ lions (posFn n hn (n - 2)) := by
    intro w h1 h2
    refine mem_lions_posFn hn (n - 2) w (n - 2) (by omega) ?_ ?_ <;>
      (unfold posC; rw [if_neg (by omega), if_pos rfl]; split_ifs <;> dsimp only <;> omega)
  rcases hcase with hC | ⟨u, huC, huL, hadj⟩
  · have hu := hprev v hC
    by_cases h1 : v.1.val + v.2.val = n - 2
    · right
      by_contra hne
      exact hvL (hcov v h1 (by omega))
    · left; omega
  · have hu := hprev u huC
    have hu' : n - 1 ≤ u.1.val + u.2.val ∨ (u.1.val = n - 2 ∧ u.2.val = 0) := by
      by_cases h1 : u.1.val + u.2.val = n - 2
      · right
        by_contra hne
        exact huL (hcov u h1 (by omega))
      · left; omega
    rw [adj_iff] at hadj
    rcases hu' with hsum | ⟨hu1, hu2⟩
    · by_cases h1 : v.1.val + v.2.val = n - 2
      · right
        by_contra hne
        exact hvL (hcov v h1 (by omega))
      · left; omega
    · by_cases hlast : v.1.val = n - 3 ∧ v.2.val = 0
      · exact (hvL (hcov_last v hlast.1 hlast.2)).elim
      · left; omega

private lemma phase2_B (n : ℕ) (hn : 4 ≤ n) (v : Vtx n)
    (hv : v ∈ contaminated (posFn n hn) (n - 1)) :
    (n - 1 ≤ v.1.val + v.2.val ∧ ¬(v.1.val = 0 ∧ v.2.val = n - 1) ∧ ¬(v.1.val = 1 ∧ v.2.val = n - 2)) ∨
    (v.1.val = 1 ∧ v.2.val = n - 3) ∨
    (v.1.val = n - 2 ∧ v.2.val = 0) := by
  rw [mem_contaminated_succ _ (by omega : n - 1 = (n - 2) + 1)] at hv
  obtain ⟨hvL, hcase⟩ := hv
  have hL : ∀ w : Vtx n,
      ((w.1.val = 0 ∧ w.2.val = n - 1) ∨
       (w.1.val = 1 ∧ w.2.val = n - 2) ∨
       (2 ≤ w.1.val ∧ w.1.val < n - 2 ∧ w.1.val + w.2.val = n - 2) ∨
       (w.1.val = n - 3 ∧ w.2.val = 0)) →
      w ∈ lions (posFn n hn (n - 1)) := by
    intro w hw
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hge, hlt, hs⟩ | ⟨h1, h2⟩
    · refine mem_lions_posFn hn (n - 1) w 0 (by omega) ?_ ?_ <;>
        (unfold posC; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]; simp only [↓reduceIte]; omega)
    · refine mem_lions_posFn hn (n - 1) w 1 (by omega) ?_ ?_ <;>
        (unfold posC; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]; simp only [one_ne_zero, ↓reduceIte]; omega)
    · refine mem_lions_posFn hn (n - 1) w w.1.val (by omega) ?_ ?_ <;>
        (unfold posC; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]; split_ifs <;> dsimp only <;> omega)
    · refine mem_lions_posFn hn (n - 1) w (n - 2) (by omega) ?_ ?_ <;>
        (unfold posC; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]; split_ifs <;> dsimp only <;> omega)
  rcases hcase with hC | ⟨u, huC, huL, hadj⟩
  · have hu := phase2_A n hn v hC
    by_cases h0 : v.1.val = 0 ∧ v.2.val = n - 1
    · exact (hvL (hL v (Or.inl h0))).elim
    by_cases h1 : v.1.val = 1 ∧ v.2.val = n - 2
    · exact (hvL (hL v (Or.inr (Or.inl h1)))).elim
    rcases hu with hsum | hlast
    · exact Or.inl ⟨hsum, h0, h1⟩
    · exact Or.inr (Or.inr hlast)
  · have hu := phase2_A n hn u huC
    have huL0 : ¬(u.1.val = 0 ∧ u.2.val = n - 1) := fun h => huL (hL u (Or.inl h))
    have huL1 : ¬(u.1.val = 1 ∧ u.2.val = n - 2) := fun h => huL (hL u (Or.inr (Or.inl h)))
    have huL3 : ¬(u.1.val = n - 3 ∧ u.2.val = 0) := fun h => huL (hL u (Or.inr (Or.inr (Or.inr h))))
    have hvL0 : ¬(v.1.val = 0 ∧ v.2.val = n - 1) := fun h => hvL (hL v (Or.inl h))
    have hvL1 : ¬(v.1.val = 1 ∧ v.2.val = n - 2) := fun h => hvL (hL v (Or.inr (Or.inl h)))
    have hvL2 : ¬(2 ≤ v.1.val ∧ v.1.val < n - 2 ∧ v.1.val + v.2.val = n - 2) := fun h => hvL (hL v (Or.inr (Or.inr (Or.inl h))))
    have hvL3 : ¬(v.1.val = n - 3 ∧ v.2.val = 0) := fun h => hvL (hL v (Or.inr (Or.inr (Or.inr h))))
    rw [adj_iff] at hadj
    rcases hu with huS | ⟨hu1, hu2⟩ <;>
      rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> omega

private lemma phase2_C (n : ℕ) (hn : 4 ≤ n) (v : Vtx n)
    (hv : v ∈ contaminated (posFn n hn) n) :
    n - 1 ≤ v.1.val + v.2.val ∧ ¬(v.1.val = 0 ∧ v.2.val = n - 1) ∧ ¬(v.1.val = 1 ∧ v.2.val = n - 1) := by
  rw [mem_contaminated_succ _ (by omega : n = (n - 1) + 1)] at hv
  obtain ⟨hvL, hcase⟩ := hv
  have hL : ∀ w : Vtx n,
      ((w.1.val = 1 ∧ w.2.val = n - 1) ∨
       (w.1.val = 1 ∧ w.2.val = n - 3) ∨
       (2 ≤ w.1.val ∧ w.1.val < n - 2 ∧ w.1.val + w.2.val = n - 2) ∨
       (w.1.val = n - 2 ∧ w.2.val = 0)) →
      w ∈ lions (posFn n hn n) := by
    intro w hw
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hge, hlt, hs⟩ | ⟨h1, h2⟩
    · refine mem_lions_posFn hn n w 0 (by omega) ?_ ?_ <;>
        (unfold posC; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; simp only [↓reduceIte]; omega)
    · refine mem_lions_posFn hn n w 1 (by omega) ?_ ?_ <;>
        (unfold posC; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; simp only [one_ne_zero, ↓reduceIte]; omega)
    · refine mem_lions_posFn hn n w w.1.val (by omega) ?_ ?_ <;>
        (unfold posC; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; split_ifs <;> dsimp only <;> omega)
    · refine mem_lions_posFn hn n w (n - 2) (by omega) ?_ ?_ <;>
        (unfold posC; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; split_ifs <;> dsimp only <;> omega)
  rcases hcase with hC | ⟨u, huC, huL, hadj⟩
  · have hu := phase2_B n hn v hC
    have hvL0 : ¬(v.1.val = 1 ∧ v.2.val = n - 1) := fun h => hvL (hL v (Or.inl h))
    have hvL1 : ¬(v.1.val = 1 ∧ v.2.val = n - 3) := fun h => hvL (hL v (Or.inr (Or.inl h)))
    have hvL3 : ¬(v.1.val = n - 2 ∧ v.2.val = 0) := fun h => hvL (hL v (Or.inr (Or.inr (Or.inr h))))
    omega
  · have hu := phase2_B n hn u huC
    have huL0 : ¬(u.1.val = 1 ∧ u.2.val = n - 1) := fun h => huL (hL u (Or.inl h))
    have huL1 : ¬(u.1.val = 1 ∧ u.2.val = n - 3) := fun h => huL (hL u (Or.inr (Or.inl h)))
    have huL3 : ¬(u.1.val = n - 2 ∧ u.2.val = 0) := fun h => huL (hL u (Or.inr (Or.inr (Or.inr h))))
    have hvL0 : ¬(v.1.val = 1 ∧ v.2.val = n - 1) := fun h => hvL (hL v (Or.inl h))
    have hvL1 : ¬(v.1.val = 1 ∧ v.2.val = n - 3) := fun h => hvL (hL v (Or.inr (Or.inl h)))
    have hvL2 : ¬(2 ≤ v.1.val ∧ v.1.val < n - 2 ∧ v.1.val + v.2.val = n - 2) := fun h => hvL (hL v (Or.inr (Or.inr (Or.inl h))))
    have hvL3 : ¬(v.1.val = n - 2 ∧ v.2.val = 0) := fun h => hvL (hL v (Or.inr (Or.inr (Or.inr h))))
    rw [adj_iff] at hadj
    rcases hu with ⟨huS, huN0, huN1⟩ | ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ <;>
      rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> omega

private lemma phase2_D (n : ℕ) (hn : 4 ≤ n) (v : Vtx n)
    (hv : v ∈ contaminated (posFn n hn) (n + 1)) :
    n ≤ v.1.val + v.2.val := by
  rw [mem_contaminated_succ _ rfl] at hv
  obtain ⟨hvL, hcase⟩ := hv
  have hL : ∀ w : Vtx n, w.1.val + w.2.val = n - 1 → ¬(w.1.val = 0 ∧ w.2.val = n - 1) →
      w ∈ lions (posFn n hn (n + 1)) := by
    intro w hs hne
    refine mem_lions_posFn hn (n + 1) w (w.1.val - 1) (by omega) ?_ ?_ <;>
      (unfold posC; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; omega)
  rcases hcase with hC | ⟨u, huC, huL, hadj⟩
  · have hu := phase2_C n hn v hC
    by_contra hlt
    exact hvL (hL v (by omega) hu.2.1)
  · have hu := phase2_C n hn u huC
    have huL' : ¬(u.1.val + u.2.val = n - 1 ∧ ¬(u.1.val = 0 ∧ u.2.val = n - 1)) :=
      fun ⟨hs, hne⟩ => huL (hL u hs hne)
    have hvL' : ¬(v.1.val + v.2.val = n - 1 ∧ ¬(v.1.val = 0 ∧ v.2.val = n - 1)) :=
      fun ⟨hs, hne⟩ => hvL (hL v hs hne)
    rw [adj_iff] at hadj
    omega

private lemma diag_phase3_covered {n : ℕ} (hn : 4 ≤ n) {t : ℕ}
    (ht1 : n + 2 ≤ t) (v : Vtx n) (hs : v.1.val + v.2.val = t - 2) :
    v ∈ lions (posFn n hn t) := by
  refine mem_lions_posFn hn t v (v.1.val - 1) (by omega) ?_ ?_ <;>
    (unfold posC; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)];
      dsimp only; omega)

private lemma phase3_inv (n : ℕ) (hn : 4 ≤ n) :
    ∀ d, d ≤ n - 2 → ∀ v ∈ contaminated (posFn n hn) (n + 2 + d), n + d < v.1.val + v.2.val
  | 0, _, v, hv => by
    rw [mem_contaminated_succ _ (by omega : n + 2 + 0 = (n + 1) + 1)] at hv
    obtain ⟨hvL, hcase⟩ := hv
    have hge : n ≤ v.1.val + v.2.val := by
      rcases hcase with hC | ⟨u, huC, huL, hadj⟩
      · exact phase2_D n hn v hC
      · have hu := phase2_D n hn u huC
        have hne : u.1.val + u.2.val ≠ n := fun hs =>
          huL (diag_phase3_covered hn (by omega) u (by omega))
        have := adj_sum_le hadj; omega
    exact lt_of_le_of_ne hge fun heq =>
      hvL (diag_phase3_covered hn (by omega) v (by omega))
  | d + 1, hd, v, hv => by
    rw [mem_contaminated_succ _ (by omega : n + 2 + (d + 1) = (n + 2 + d) + 1)] at hv
    obtain ⟨hvL, hcase⟩ := hv
    have ih := phase3_inv n hn d (by omega)
    have hge : n + (d + 1) ≤ v.1.val + v.2.val := by
      rcases hcase with hC | ⟨u, huC, huL, hadj⟩
      · have := ih v hC; omega
      · have hu := ih u huC
        have hne : u.1.val + u.2.val ≠ n + (d + 1) := fun hs =>
          huL (diag_phase3_covered hn (by omega) u (by omega))
        have := adj_sum_le hadj; omega
    exact lt_of_le_of_ne hge fun heq =>
      hvL (diag_phase3_covered hn (by omega) v (by omega))

private theorem clears_n_sub_one (n : ℕ) (hn : 4 ≤ n) : Clears n (n - 1) := by
  refine ⟨posFn n hn, posFn_step n hn, 2 * n, ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  have heq : 2 * n = n + 2 + (n - 2) := by omega
  rw [heq] at hv
  have hlt := phase3_inv n hn (n - 2) le_rfl v hv
  omega

end LionsGridDisproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_e_lions_grid.main) := by
  rintro ⟨N₀, hN₀⟩
  exact hN₀ (max N₀ 4) (le_max_left _ _) (LionsGridDisproof.clears_n_sub_one (max N₀ 4) (le_max_right _ _))
