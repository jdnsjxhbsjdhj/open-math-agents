import OMAStatements.S_oeis_a221671

-- Reduction oeis-a221671.R1 of A221671 (most squares in a non-constant arithmetic progression).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- What is proved here, with no gaps: the lower bound a(n) >= A193832(n) for every n >= 1, and the
-- whole statement for n = 1, 2, 3.
-- Idea: in the progression 1 + 24 t (t = 0, 1, 2, ...) the squares are the squares of the numbers
-- prime to 6. With u(j) = j (3 j + 1) / 2 one has 1 + 24 u(j) = (6 j + 1)^2 and
-- 1 + 24 (u(j) + 2 j + 1) = (6 j + 5)^2, and u(j) is exactly the length of the first j rows of
-- A193832. So the first n terms of this progression contain at least A193832(n) squares, row by
-- row (2 j + 1 squares from position u(j), 2 j + 2 from position u(j) + 2 j + 1).
-- What is left (both are upper bounds):
-- H1: no 4 terms of a non-constant arithmetic progression of length 4 are all squares (Fermat's
--     four-squares theorem, proved by Euler; not yet in Mathlib).
-- H2: for every n >= 6 an arithmetic progression of length n has at most A193832(n) squares.

namespace OMA.R_oeis_a221671_R1

open OMA.S_oeis_a221671

/-- Four squares in a non-constant arithmetic progression of length 4 are impossible
(Fermat, proved by Euler): at most 3 of 4 terms are squares. -/
def H1 : Prop :=
  ∀ i d : ℤ, 0 < d → numSq 4 i d ≤ 3

/-- The upper bound for every length n at least 6. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ i d : ℤ, 0 < d → numSq n i d ≤ A193832 n

theorem two_mul_tri (m : ℕ) : 2 * (m * (3 * m + 1) / 2) = m * (3 * m + 1) := by
  apply Nat.two_mul_div_two_of_even
  have h : m * (3 * m + 1) = m * (m + 1) + 2 * (m * m) := by ring
  rw [h]
  exact (Nat.even_mul_succ_self m).add (even_two_mul _)

theorem tri_succ (m : ℕ) : ((m + 1) * (3 * (m + 1) + 1) / 2) = (m * (3 * m + 1) / 2) + (3 * m + 2) := by
  have h : (m + 1) * (3 * (m + 1) + 1) = m * (3 * m + 1) + (3 * m + 2) * 2 := by ring
  rw [h, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]

theorem le_tri (m : ℕ) : m ≤ (m * (3 * m + 1) / 2) := by
  have h := two_mul_tri m
  have h2 : 2 * m ≤ m * (3 * m + 1) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · nlinarith
  omega

theorem rowsList_succ (m : ℕ) :
    ((List.range (m + 1)).flatMap fun j => row (j + 1)) = ((List.range m).flatMap fun j => row (j + 1)) ++ (List.replicate (2 * m + 1) (2 * m + 1) ++
      List.replicate (m + 1) (2 * m + 2)) := by
  simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, row]
  have h : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have h' : 2 * (m + 1) = 2 * m + 2 := by ring
  rw [h, h']

theorem length_rowsList (m : ℕ) : (((List.range m).flatMap fun j => row (j + 1))).length = (m * (3 * m + 1) / 2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [rowsList_succ, List.length_append, List.length_append, List.length_replicate,
      List.length_replicate, ih, tri_succ]
    ring

theorem card_mono {n n' : ℕ} (h : n ≤ n') : (((Finset.range n).filter fun t : ℕ => IsSquare ((1 : ℤ) + (t : ℤ) * 24))).card ≤ (((Finset.range n').filter fun t : ℕ => IsSquare ((1 : ℤ) + (t : ℤ) * 24))).card := by
  apply Finset.card_le_card
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
  exact ⟨by omega, ht.2⟩

theorem square_at (m : ℕ) : IsSquare ((1 : ℤ) + ((m * (3 * m + 1) / 2) : ℤ) * 24) := by
  have h : ((2 * (m * (3 * m + 1) / 2) : ℕ) : ℤ) = ((m * (3 * m + 1) : ℕ) : ℤ) := by rw [two_mul_tri]
  push_cast at h
  exact ⟨6 * m + 1, by linear_combination 12 * h⟩

theorem square_at' (m : ℕ) : IsSquare ((1 : ℤ) + (((m * (3 * m + 1) / 2) + 2 * m + 1 : ℕ) : ℤ) * 24) := by
  have h : ((2 * (m * (3 * m + 1) / 2) : ℕ) : ℤ) = ((m * (3 * m + 1) : ℕ) : ℤ) := by rw [two_mul_tri]
  push_cast at h ⊢
  exact ⟨6 * m + 5, by linear_combination 12 * h⟩

theorem card_bound (m : ℕ) :
    2 * m + 1 ≤ (((Finset.range ((m * (3 * m + 1) / 2) + 1)).filter fun t : ℕ => IsSquare ((1 : ℤ) + (t : ℤ) * 24))).card ∧ 2 * m + 2 ≤ (((Finset.range ((m * (3 * m + 1) / 2) + 2 * m + 2)).filter fun t : ℕ => IsSquare ((1 : ℤ) + (t : ℤ) * 24))).card := by
  have step2 : ∀ m : ℕ, (((Finset.range ((m * (3 * m + 1) / 2) + 1)).filter fun t : ℕ => IsSquare ((1 : ℤ) + (t : ℤ) * 24))).card + 1 ≤ (((Finset.range ((m * (3 * m + 1) / 2) + 2 * m + 2)).filter fun t : ℕ => IsSquare ((1 : ℤ) + (t : ℤ) * 24))).card := by
    intro m
    have hsub : insert ((m * (3 * m + 1) / 2) + 2 * m + 1) (((Finset.range ((m * (3 * m + 1) / 2) + 1)).filter fun t : ℕ => IsSquare ((1 : ℤ) + (t : ℤ) * 24))) ⊆ ((Finset.range ((m * (3 * m + 1) / 2) + 2 * m + 2)).filter fun t : ℕ => IsSquare ((1 : ℤ) + (t : ℤ) * 24)) := by
      intro t ht
      rw [Finset.mem_insert] at ht
      simp only [Finset.mem_filter, Finset.mem_range]
      rcases ht with rfl | ht
      · exact ⟨by omega, square_at' m⟩
      · simp only [Finset.mem_filter, Finset.mem_range] at ht
        exact ⟨by omega, ht.2⟩
    have hnot : (m * (3 * m + 1) / 2) + 2 * m + 1 ∉ ((Finset.range ((m * (3 * m + 1) / 2) + 1)).filter fun t : ℕ => IsSquare ((1 : ℤ) + (t : ℤ) * 24)) := by
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at this
    exact this
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · have : (0 : ℕ) ∈ ((Finset.range ((0 * (3 * 0 + 1) / 2) + 1)).filter fun t : ℕ => IsSquare ((1 : ℤ) + (t : ℤ) * 24)) := by
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by norm_num, ⟨1, by norm_num⟩⟩
      exact Finset.card_pos.mpr ⟨0, this⟩
    · have := step2 0
      have h0 : (0 : ℕ) ∈ ((Finset.range ((0 * (3 * 0 + 1) / 2) + 1)).filter fun t : ℕ => IsSquare ((1 : ℤ) + (t : ℤ) * 24)) := by
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by norm_num, ⟨1, by norm_num⟩⟩
      have := Finset.card_pos.mpr ⟨0, h0⟩
      omega
  | succ m ih =>
    have h1 : (((Finset.range ((m * (3 * m + 1) / 2) + 2 * m + 2)).filter fun t : ℕ => IsSquare ((1 : ℤ) + (t : ℤ) * 24))).card + 1 ≤ (((Finset.range (((m + 1) * (3 * (m + 1) + 1) / 2) + 1)).filter fun t : ℕ => IsSquare ((1 : ℤ) + (t : ℤ) * 24))).card := by
      have hsub : insert (((m + 1) * (3 * (m + 1) + 1) / 2)) (((Finset.range ((m * (3 * m + 1) / 2) + 2 * m + 2)).filter fun t : ℕ => IsSquare ((1 : ℤ) + (t : ℤ) * 24))) ⊆ ((Finset.range (((m + 1) * (3 * (m + 1) + 1) / 2) + 1)).filter fun t : ℕ => IsSquare ((1 : ℤ) + (t : ℤ) * 24)) := by
        intro t ht
        rw [Finset.mem_insert] at ht
        simp only [Finset.mem_filter, Finset.mem_range]
        rcases ht with rfl | ht
        · exact ⟨by omega, square_at (m + 1)⟩
        · simp only [Finset.mem_filter, Finset.mem_range] at ht
          refine ⟨?_, ht.2⟩
          rw [tri_succ]; omega
      have hnot : ((m + 1) * (3 * (m + 1) + 1) / 2) ∉ ((Finset.range ((m * (3 * m + 1) / 2) + 2 * m + 2)).filter fun t : ℕ => IsSquare ((1 : ℤ) + (t : ℤ) * 24)) := by
        simp only [Finset.mem_filter, Finset.mem_range]; rw [tri_succ]; omega
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at this
      exact this
    have h2 := step2 (m + 1)
    constructor <;> omega

theorem rowsList_getD_le (m : ℕ) : ∀ i, i < (m * (3 * m + 1) / 2) → (((List.range m).flatMap fun j => row (j + 1))).getD i 0 ≤ (((Finset.range (i + 1)).filter fun t : ℕ => IsSquare ((1 : ℤ) + (t : ℤ) * 24))).card := by
  induction m with
  | zero => intro i hi; simp at hi
  | succ m ih =>
    intro i hi
    rw [rowsList_succ]
    by_cases him : i < (m * (3 * m + 1) / 2)
    · rw [List.getD_append _ _ _ _ (by rw [length_rowsList]; exact him)]
      exact ih i him
    · push Not at him
      rw [List.getD_append_right _ _ _ _ (by rw [length_rowsList]; exact him), length_rowsList]
      have hc := card_bound m
      by_cases hr : i - (m * (3 * m + 1) / 2) < 2 * m + 1
      · rw [List.getD_append _ _ _ _ (by rw [List.length_replicate]; exact hr),
          List.getD_replicate _ hr]
        exact le_trans hc.1 (card_mono (by omega))
      · push Not at hr
        rw [List.getD_append_right _ _ _ _ (by rw [List.length_replicate]; exact hr),
          List.length_replicate]
        have hu := tri_succ m
        rw [List.getD_replicate _ (by omega)]
        exact le_trans hc.2 (card_mono (by omega))

theorem A193832_le_card (n : ℕ) (hn : 1 ≤ n) : A193832 n ≤ (((Finset.range n).filter fun t : ℕ => IsSquare ((1 : ℤ) + (t : ℤ) * 24))).card := by
  have h := rowsList_getD_le n (n - 1) (by have := le_tri n; omega)
  have e : n - 1 + 1 = n := by omega
  rw [e] at h
  exact h

theorem numSq_eq (n : ℕ) : numSq n 1 24 = (((Finset.range n).filter fun t : ℕ => IsSquare ((1 : ℤ) + (t : ℤ) * 24))).card := by
  unfold numSq
  rw [← Set.ncard_coe_finset]
  congr 1
  ext t
  simp

theorem numSq_le (n : ℕ) (i d : ℤ) : numSq n i d ≤ n := by
  classical
  unfold numSq
  have hs : {t : ℕ | t < n ∧ IsSquare (i + (t : ℤ) * d)} =
      (((Finset.range n).filter fun t : ℕ => IsSquare (i + (t : ℤ) * d) : Finset ℕ) : Set ℕ) := by
    ext t; simp
  rw [hs, Set.ncard_coe_finset]
  exact le_trans (Finset.card_filter_le _ _) (by simp)

theorem bdd (n : ℕ) : BddAbove {c : ℕ | ∃ i d : ℤ, 0 < d ∧ c = numSq n i d} := by
  refine ⟨n, ?_⟩
  rintro c ⟨i, d, -, rfl⟩
  exact numSq_le n i d

/-- The lower bound, for every n at least 1. -/
theorem lower (n : ℕ) (hn : 1 ≤ n) : A193832 n ≤ a n := by
  refine le_trans (A193832_le_card n hn) ?_
  rw [← numSq_eq]
  exact le_csSup (bdd n) ⟨1, 24, by norm_num, rfl⟩

theorem upper (n b : ℕ) (h : ∀ i d : ℤ, 0 < d → numSq n i d ≤ b) : a n ≤ b := by
  refine csSup_le ⟨numSq n 0 1, 0, 1, by norm_num, rfl⟩ ?_
  rintro c ⟨i, d, hd, rfl⟩
  exact h i d hd

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a221671.main := by
  intro h1 h2 n hn h5
  apply le_antisymm _ (lower n hn)
  rcases (show n ≤ 3 ∨ n = 4 ∨ 6 ≤ n by omega) with h | rfl | h
  · interval_cases n <;> exact upper _ _ (fun i d _ => le_trans (numSq_le _ i d) (by decide))
  · exact upper 4 _ (fun i d hd => le_trans (h1 i d hd) (by decide))
  · exact upper n _ (h2 n h)

end OMA.R_oeis_a221671_R1
