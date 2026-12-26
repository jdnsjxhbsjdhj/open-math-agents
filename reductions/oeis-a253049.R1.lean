import OMAStatements.S_oeis_a253049

-- Reduction oeis-a253049.R1 of A253049 (primes right after a prime in the Yellowstone permutation).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Write y n for yellowstone n (A098550, 1-indexed). The target: if y k and y (k+1) are both
-- prime then y (k+1) is 3, 13, 31 or 43, and each of the four does occur right after a prime.
--
-- What is proved here, with no gaps:
-- (a) the first 205 terms of the sequence, computed from the statement ysList itself by one
--     Boolean certificate checked by the kernel (decide +kernel); from them the second half of
--     the target, the first half for k + 1 at most 205, and the index of every prime below 98
--     (the last one, 97, is y 204);
-- (b) the basic theory of the sequence: every step is well defined (the candidate set is never
--     empty, a large power of y (n-2) is a candidate), adjacent terms are coprime, terms from
--     the second on exceed 1, the sequence is injective, and y (n+4) is the least unused number
--     that is coprime to y (n+3) and shares a factor with y (n+2);
-- (c) a prime term y (n+4) divides y (n+2);
-- (d) prompt arrival: if the first multiple of a prime p > 3 is 2p, at index F, and every even
--     number below p occurred before F, then y (F+2) = p.
-- What is left: H1 (for a prime p > 97 the first term divisible by p is 2p, the first half of
-- the conjecture of N. J. A. Sloane recorded in OEIS A098550) and H2 (when 2p occurs, p a prime
-- above 97, every even number below p has already occurred). Both hold for each of the 8225716
-- primes p > 97 whose first multiple is among the first 300000000 terms (checked numerically,
-- not proved).
--
-- Proof of the target from H1 and H2. Let p = y k and q = y (k+1) be primes. If p < 98 or
-- q < 98, the prime is one of the first 205 terms, so by injectivity k + 1 is at most 205 and
-- the certificate decides. Otherwise k is at least 4 and, by (c), p divides y (k-2). Let F be
-- the first index of a multiple of p. By H1, y F = 2p; by H2 and (d), y (F+2) = p = y k, so
-- F = k-2 by injectivity and y (k-2) = 2p. In the same way y (k-1) = 2q. Then the adjacent
-- terms y (k-2) and y (k-1) are both even, which contradicts (b).
-- Background: D. L. Applegate, H. Havermann, R. G. Selcoe, V. Shevelev, N. J. A. Sloane and
-- R. Zumkeller, The Yellowstone Permutation, J. Integer Seq. 18 (2015), Article 15.6.7.

namespace OMA.R_oeis_a253049_R1
open OMA.S_oeis_a253049

/-- For a prime p above 97, the first term of the sequence divisible by p is 2p. -/
def H1 : Prop := ∀ p j : ℕ, Nat.Prime p → 97 < p → 1 ≤ j → p ∣ yellowstone j →
    (∀ i : ℕ, 1 ≤ i → i < j → ¬ p ∣ yellowstone i) → yellowstone j = 2 * p

/-- When 2p occurs, p a prime above 97, every even number below p has already occurred. -/
def H2 : Prop := ∀ p n m : ℕ, Nat.Prime p → 97 < p → yellowstone n = 2 * p →
    Even m → 0 < m → m < p → ∃ i : ℕ, 1 ≤ i ∧ i < n ∧ yellowstone i = m

/-! ## Reading the list -/

theorem ysList_length (k : ℕ) : (ysList k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ysList, List.length_append, ih]; rfl

theorem ysList_initial (k j : ℕ) : ysList k <+: ysList (k + j) := by
  induction j with
  | zero => exact List.prefix_refl _
  | succ j ih => rw [← Nat.add_assoc, ysList]; exact ih.trans (List.prefix_append _ _)

/-- Every term can be read off any long enough `ysList m`. -/
theorem yellowstone_eq_getD (n m : ℕ) (h : n ≤ m + 3) :
    yellowstone n = (ysList m).getD (n - 1) 0 := by
  unfold yellowstone
  rcases Nat.lt_or_ge n 1 with h0 | h0
  · obtain rfl : n = 0 := by omega
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rfl
    · have hp := ysList_initial 0 m
      rw [Nat.zero_add] at hp
      simp only [List.getD_eq_getElem?_getD]
      rw [List.prefix_iff_eq_take.1 hp, List.getElem?_take, if_pos (by
        simp only [zero_le_one, Nat.sub_eq_zero_of_le, ysList, List.length_cons, List.length_nil,
          zero_add, Nat.reduceAdd, Nat.zero_lt_succ])]
  rcases Nat.le_total n m with hnm | hnm
  · have hp := ysList_initial n (m - n)
    rw [Nat.add_sub_cancel' hnm] at hp
    simp only [List.getD_eq_getElem?_getD]
    rw [List.prefix_iff_eq_take.1 hp, List.getElem?_take, if_pos (by rw [ysList_length]; omega)]
  · have hp := ysList_initial m (n - m)
    rw [Nat.add_sub_cancel' hnm] at hp
    simp only [List.getD_eq_getElem?_getD]
    rw [List.prefix_iff_eq_take.1 hp, List.getElem?_take, if_pos (by rw [ysList_length]; omega)]

/-- The defining recursion in terms of `yellowstone`. -/
theorem yellowstone_succ_spec (k : ℕ) :
    yellowstone (k + 4) = sInf {m : ℕ | 0 < m ∧ m ∉ ysList k ∧
      Nat.Coprime m (yellowstone (k + 3)) ∧ 1 < Nat.gcd m (yellowstone (k + 2))} := by
  rw [yellowstone_eq_getD (k + 4) (k + 1) (by omega), yellowstone_eq_getD (k + 3) k (by omega),
    yellowstone_eq_getD (k + 2) k (by omega)]
  conv_lhs => rw [ysList]
  have hl := ysList_length k
  rw [show k + 3 - 1 = (ysList k).length - 1 by omega,
    show k + 2 - 1 = (ysList k).length - 2 by omega,
    show k + 4 - 1 = (ysList k).length by omega]
  simp only [List.getD_eq_getElem?_getD, List.length_append, List.length_cons, List.length_nil,
    zero_add, Nat.lt_add_one, getElem?_pos, Std.le_refl, List.getElem_append_right, Nat.sub_self,
    List.getElem_cons_zero, Option.getD_some]

/-- Membership in `ysList k` is occurrence among the first `k + 3` terms. -/
theorem mem_ysList (k m : ℕ) :
    m ∈ ysList k ↔ ∃ i, 1 ≤ i ∧ i ≤ k + 3 ∧ yellowstone i = m := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [ysList_length] at hj
    refine ⟨j + 1, by omega, by omega, ?_⟩
    rw [yellowstone_eq_getD (j + 1) k (by omega), Nat.add_sub_cancel,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [ysList_length]; omega),
      Option.getD_some]
  · rintro ⟨i, hi1, hi2, rfl⟩
    refine ⟨i - 1, by rw [ysList_length]; omega, ?_⟩
    rw [yellowstone_eq_getD i k hi2, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [ysList_length]; omega), Option.getD_some]

/-! ## The first 205 terms -/

/-- One step of the recursion, given the next value and a check that every smaller
candidate fails. -/
theorem ysList_succ_of (k v : ℕ)
    (hv : 0 < v ∧ v ∉ ysList k ∧
      Nat.Coprime v ((ysList k).getD ((ysList k).length - 1) 0) ∧
      1 < Nat.gcd v ((ysList k).getD ((ysList k).length - 2) 0))
    (hlt : ∀ m < v, ¬ (0 < m ∧ m ∉ ysList k ∧
      Nat.Coprime m ((ysList k).getD ((ysList k).length - 1) 0) ∧
      1 < Nat.gcd m ((ysList k).getD ((ysList k).length - 2) 0))) :
    ysList (k + 1) = ysList k ++ [v] := by
  rw [ysList]
  congr 2
  refine le_antisymm (Nat.sInf_le hv) (le_csInf ⟨v, hv⟩ fun m hm => ?_)
  by_contra h
  exact hlt m (Nat.lt_of_not_le h) hm

/-- The Boolean step check is sound. -/
theorem step_of_bool (l : List ℕ) (v : ℕ)
    (h : (decide (0 < v) && !(l.contains v) &&
      (Nat.gcd v (l.getD (l.length - 1) 0) == 1) &&
      decide (1 < Nat.gcd v (l.getD (l.length - 2) 0)) &&
      (List.range v).all (fun m => decide (Nat.gcd m (l.getD (l.length - 2) 0) ≤ 1) ||
        (Nat.gcd m (l.getD (l.length - 1) 0) != 1) || (m == 0) || l.contains m)) = true) :
    (0 < v ∧ v ∉ l ∧ Nat.Coprime v (l.getD (l.length - 1) 0) ∧
      1 < Nat.gcd v (l.getD (l.length - 2) 0)) ∧
    (∀ m < v, ¬ (0 < m ∧ m ∉ l ∧ Nat.Coprime m (l.getD (l.length - 1) 0) ∧
      1 < Nat.gcd m (l.getD (l.length - 2) 0))) := by
  simp only [List.contains_eq_mem, List.getD_eq_getElem?_getD, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, beq_iff_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq, not_and, not_lt] at h ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨⟨h1, h2, h3, h4⟩, fun m hm a b c => ?_⟩
  rcases h5 m hm with ((e | e) | e) | e
  · omega
  · exact absurd c e
  · omega
  · exact absurd e b

/-- The first `L.length` terms, from one Boolean certificate over all initial segments. -/
theorem ysList_eq_take (L : List ℕ) (h3 : L.take 3 = [1, 2, 3])
    (hc : (List.range L.length).all (fun i => decide (i < 3) ||
      (fun (l : List ℕ) (v : ℕ) => (decide (0 < v) && !(l.contains v) &&
      (Nat.gcd v (l.getD (l.length - 1) 0) == 1) &&
      decide (1 < Nat.gcd v (l.getD (l.length - 2) 0)) &&
      (List.range v).all (fun m => decide (Nat.gcd m (l.getD (l.length - 2) 0) ≤ 1) ||
        (Nat.gcd m (l.getD (l.length - 1) 0) != 1) || (m == 0) || l.contains m)))
        (L.take i) (L.getD i 0)) = true) :
    ∀ k, k + 3 ≤ L.length → ysList k = L.take (k + 3) := by
  intro k
  induction k with
  | zero => intro _; rw [ysList]; exact h3.symm
  | succ k ih =>
    intro hk
    have hi := List.all_eq_true.1 hc (k + 3) (List.mem_range.2 (by omega))
    simp only [show ¬ (k + 3 < 3) from by omega, decide_false, Bool.false_or] at hi
    have hs := step_of_bool _ _ hi
    rw [← ih (by omega)] at hs
    rw [ysList_succ_of k _ hs.1 hs.2, ih (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega)]
    simp only [List.take_add_one, Option.getD_some,
      List.getElem?_eq_getElem (show k + 3 < L.length by omega), Option.toList_some]

theorem ysList_cert : ysList (205 - 3) =
    (1 :: 2 :: 3 :: 4 :: 9 :: 8 :: 15 :: 14 :: 5 :: 6 :: 25 :: 12 :: 35 :: 16 :: 7 :: 10 :: 21
      :: 20 :: 27 :: 22 :: 39 :: 11 :: 13 :: 33 :: 26 :: 45 :: 28 :: 51 :: 32 :: 17 :: 18 :: 85
      :: 24 :: 55 :: 34 :: 65 :: 36 :: 91 :: 30 :: 49 :: 38 :: 63 :: 19 :: 42 :: 95 :: 44 :: 57
      :: 40 :: 69 :: 50 :: 23 :: 48 :: 115 :: 52 :: 75 :: 46 :: 81 :: 56 :: 87 :: 62 :: 29 :: 31
      :: 58 :: 93 :: 64 :: 99 :: 68 :: 77 :: 54 :: 119 :: 60 :: 133 :: 66 :: 161 :: 72 :: 175 ::
      74 :: 105 :: 37 :: 70 :: 111 :: 76 :: 117 :: 80 :: 123 :: 86 :: 41 :: 43 :: 82 :: 129 :: 88
      :: 135 :: 92 :: 125 :: 78 :: 145 :: 84 :: 155 :: 94 :: 165 :: 47 :: 90 :: 329 :: 96 :: 203
      :: 100 :: 147 :: 104 :: 141 :: 98 :: 153 :: 106 :: 171 :: 53 :: 102 :: 265 :: 108 :: 185 ::
      112 :: 195 :: 116 :: 143 :: 114 :: 121 :: 118 :: 187 :: 59 :: 110 :: 177 :: 122 :: 159 ::
      61 :: 120 :: 427 :: 124 :: 183 :: 128 :: 189 :: 130 :: 201 :: 136 :: 67 :: 126 :: 335 ::
      132 :: 205 :: 134 :: 215 :: 138 :: 235 :: 142 :: 225 :: 71 :: 140 :: 213 :: 146 :: 207 ::
      73 :: 144 :: 365 :: 148 :: 219 :: 152 :: 231 :: 158 :: 209 :: 79 :: 154 :: 237 :: 160 ::
      243 :: 164 :: 249 :: 170 :: 83 :: 150 :: 581 :: 156 :: 217 :: 162 :: 245 :: 166 :: 255 ::
      172 :: 221 :: 168 :: 169 :: 174 :: 247 :: 176 :: 273 :: 178 :: 259 :: 89 :: 182 :: 267 ::
      184 :: 261 :: 188 :: 279 :: 190 :: 291 :: 196 :: 97 :: 180 :: []) :=
  (ysList_eq_take
    (1 :: 2 :: 3 :: 4 :: 9 :: 8 :: 15 :: 14 :: 5 :: 6 :: 25 :: 12 :: 35 :: 16 :: 7 :: 10 :: 21
      :: 20 :: 27 :: 22 :: 39 :: 11 :: 13 :: 33 :: 26 :: 45 :: 28 :: 51 :: 32 :: 17 :: 18 :: 85
      :: 24 :: 55 :: 34 :: 65 :: 36 :: 91 :: 30 :: 49 :: 38 :: 63 :: 19 :: 42 :: 95 :: 44 :: 57
      :: 40 :: 69 :: 50 :: 23 :: 48 :: 115 :: 52 :: 75 :: 46 :: 81 :: 56 :: 87 :: 62 :: 29 :: 31
      :: 58 :: 93 :: 64 :: 99 :: 68 :: 77 :: 54 :: 119 :: 60 :: 133 :: 66 :: 161 :: 72 :: 175 ::
      74 :: 105 :: 37 :: 70 :: 111 :: 76 :: 117 :: 80 :: 123 :: 86 :: 41 :: 43 :: 82 :: 129 :: 88
      :: 135 :: 92 :: 125 :: 78 :: 145 :: 84 :: 155 :: 94 :: 165 :: 47 :: 90 :: 329 :: 96 :: 203
      :: 100 :: 147 :: 104 :: 141 :: 98 :: 153 :: 106 :: 171 :: 53 :: 102 :: 265 :: 108 :: 185 ::
      112 :: 195 :: 116 :: 143 :: 114 :: 121 :: 118 :: 187 :: 59 :: 110 :: 177 :: 122 :: 159 ::
      61 :: 120 :: 427 :: 124 :: 183 :: 128 :: 189 :: 130 :: 201 :: 136 :: 67 :: 126 :: 335 ::
      132 :: 205 :: 134 :: 215 :: 138 :: 235 :: 142 :: 225 :: 71 :: 140 :: 213 :: 146 :: 207 ::
      73 :: 144 :: 365 :: 148 :: 219 :: 152 :: 231 :: 158 :: 209 :: 79 :: 154 :: 237 :: 160 ::
      243 :: 164 :: 249 :: 170 :: 83 :: 150 :: 581 :: 156 :: 217 :: 162 :: 245 :: 166 :: 255 ::
      172 :: 221 :: 168 :: 169 :: 174 :: 247 :: 176 :: 273 :: 178 :: 259 :: 89 :: 182 :: 267 ::
      184 :: 261 :: 188 :: 279 :: 190 :: 291 :: 196 :: 97 :: 180 :: [])
    rfl (by decide +kernel) (205 - 3) (by decide +kernel)).trans
      (List.take_of_length_le (by decide +kernel))

/-- `yellowstone n` for `n ≤ 205` is the `(n-1)`-st entry of the explicit list. -/
theorem yellowstone_eq_L (n : ℕ) (h : n ≤ 205) :
    yellowstone n =
    (1 :: 2 :: 3 :: 4 :: 9 :: 8 :: 15 :: 14 :: 5 :: 6 :: 25 :: 12 :: 35 :: 16 :: 7 :: 10 :: 21
      :: 20 :: 27 :: 22 :: 39 :: 11 :: 13 :: 33 :: 26 :: 45 :: 28 :: 51 :: 32 :: 17 :: 18 :: 85
      :: 24 :: 55 :: 34 :: 65 :: 36 :: 91 :: 30 :: 49 :: 38 :: 63 :: 19 :: 42 :: 95 :: 44 :: 57
      :: 40 :: 69 :: 50 :: 23 :: 48 :: 115 :: 52 :: 75 :: 46 :: 81 :: 56 :: 87 :: 62 :: 29 :: 31
      :: 58 :: 93 :: 64 :: 99 :: 68 :: 77 :: 54 :: 119 :: 60 :: 133 :: 66 :: 161 :: 72 :: 175 ::
      74 :: 105 :: 37 :: 70 :: 111 :: 76 :: 117 :: 80 :: 123 :: 86 :: 41 :: 43 :: 82 :: 129 :: 88
      :: 135 :: 92 :: 125 :: 78 :: 145 :: 84 :: 155 :: 94 :: 165 :: 47 :: 90 :: 329 :: 96 :: 203
      :: 100 :: 147 :: 104 :: 141 :: 98 :: 153 :: 106 :: 171 :: 53 :: 102 :: 265 :: 108 :: 185 ::
      112 :: 195 :: 116 :: 143 :: 114 :: 121 :: 118 :: 187 :: 59 :: 110 :: 177 :: 122 :: 159 ::
      61 :: 120 :: 427 :: 124 :: 183 :: 128 :: 189 :: 130 :: 201 :: 136 :: 67 :: 126 :: 335 ::
      132 :: 205 :: 134 :: 215 :: 138 :: 235 :: 142 :: 225 :: 71 :: 140 :: 213 :: 146 :: 207 ::
      73 :: 144 :: 365 :: 148 :: 219 :: 152 :: 231 :: 158 :: 209 :: 79 :: 154 :: 237 :: 160 ::
      243 :: 164 :: 249 :: 170 :: 83 :: 150 :: 581 :: 156 :: 217 :: 162 :: 245 :: 166 :: 255 ::
      172 :: 221 :: 168 :: 169 :: 174 :: 247 :: 176 :: 273 :: 178 :: 259 :: 89 :: 182 :: 267 ::
      184 :: 261 :: 188 :: 279 :: 190 :: 291 :: 196 :: 97 :: 180 :: []).getD (n - 1) 0 := by
  rw [yellowstone_eq_getD n (205 - 3) (by omega), ysList_cert]

theorem y_one : yellowstone 1 = 1 := by rw [yellowstone_eq_L 1 (by omega)]; rfl
theorem y_two : yellowstone 2 = 2 := by rw [yellowstone_eq_L 2 (by omega)]; rfl
theorem y_three : yellowstone 3 = 3 := by rw [yellowstone_eq_L 3 (by omega)]; rfl

theorem not_prime_of_bool (n : ℕ)
    (h : (decide (n < 2) || (List.range n).any (fun d => decide (1 < d) && n % d == 0)) = true) :
    ¬ Nat.Prime n := by
  intro hp
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨d, hd, h1, h2⟩
  · exact absurd hp.two_le (by omega)
  · rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h2) with h | h <;> omega

/-- In the first 205 terms, a prime directly after a prime is one of 3, 13, 31, 43. -/
theorem consecutive_primes_cert (k : ℕ) (hk1 : 1 ≤ k) (hk : k + 1 ≤ 205)
    (hp : Nat.Prime (yellowstone k)) (hq : Nat.Prime (yellowstone (k + 1))) :
    yellowstone (k + 1) ∈ ({3, 13, 31, 43} : Finset ℕ) := by
  have cert : (List.range (205 - 1)).all (fun i =>
      (fun n => decide (n < 2) || (List.range n).any (fun d => decide (1 < d) && n % d == 0))
        ((1 :: 2 :: 3 :: 4 :: 9 :: 8 :: 15 :: 14 :: 5 :: 6 :: 25 :: 12 :: 35 :: 16 :: 7 :: 10 :: 21
      :: 20 :: 27 :: 22 :: 39 :: 11 :: 13 :: 33 :: 26 :: 45 :: 28 :: 51 :: 32 :: 17 :: 18 :: 85
      :: 24 :: 55 :: 34 :: 65 :: 36 :: 91 :: 30 :: 49 :: 38 :: 63 :: 19 :: 42 :: 95 :: 44 :: 57
      :: 40 :: 69 :: 50 :: 23 :: 48 :: 115 :: 52 :: 75 :: 46 :: 81 :: 56 :: 87 :: 62 :: 29 :: 31
      :: 58 :: 93 :: 64 :: 99 :: 68 :: 77 :: 54 :: 119 :: 60 :: 133 :: 66 :: 161 :: 72 :: 175 ::
      74 :: 105 :: 37 :: 70 :: 111 :: 76 :: 117 :: 80 :: 123 :: 86 :: 41 :: 43 :: 82 :: 129 :: 88
      :: 135 :: 92 :: 125 :: 78 :: 145 :: 84 :: 155 :: 94 :: 165 :: 47 :: 90 :: 329 :: 96 :: 203
      :: 100 :: 147 :: 104 :: 141 :: 98 :: 153 :: 106 :: 171 :: 53 :: 102 :: 265 :: 108 :: 185 ::
      112 :: 195 :: 116 :: 143 :: 114 :: 121 :: 118 :: 187 :: 59 :: 110 :: 177 :: 122 :: 159 ::
      61 :: 120 :: 427 :: 124 :: 183 :: 128 :: 189 :: 130 :: 201 :: 136 :: 67 :: 126 :: 335 ::
      132 :: 205 :: 134 :: 215 :: 138 :: 235 :: 142 :: 225 :: 71 :: 140 :: 213 :: 146 :: 207 ::
      73 :: 144 :: 365 :: 148 :: 219 :: 152 :: 231 :: 158 :: 209 :: 79 :: 154 :: 237 :: 160 ::
      243 :: 164 :: 249 :: 170 :: 83 :: 150 :: 581 :: 156 :: 217 :: 162 :: 245 :: 166 :: 255 ::
      172 :: 221 :: 168 :: 169 :: 174 :: 247 :: 176 :: 273 :: 178 :: 259 :: 89 :: 182 :: 267 ::
      184 :: 261 :: 188 :: 279 :: 190 :: 291 :: 196 :: 97 :: 180 :: []).getD i 0) ||
      (fun n => decide (n < 2) || (List.range n).any (fun d => decide (1 < d) && n % d == 0))
        ((1 :: 2 :: 3 :: 4 :: 9 :: 8 :: 15 :: 14 :: 5 :: 6 :: 25 :: 12 :: 35 :: 16 :: 7 :: 10 :: 21
      :: 20 :: 27 :: 22 :: 39 :: 11 :: 13 :: 33 :: 26 :: 45 :: 28 :: 51 :: 32 :: 17 :: 18 :: 85
      :: 24 :: 55 :: 34 :: 65 :: 36 :: 91 :: 30 :: 49 :: 38 :: 63 :: 19 :: 42 :: 95 :: 44 :: 57
      :: 40 :: 69 :: 50 :: 23 :: 48 :: 115 :: 52 :: 75 :: 46 :: 81 :: 56 :: 87 :: 62 :: 29 :: 31
      :: 58 :: 93 :: 64 :: 99 :: 68 :: 77 :: 54 :: 119 :: 60 :: 133 :: 66 :: 161 :: 72 :: 175 ::
      74 :: 105 :: 37 :: 70 :: 111 :: 76 :: 117 :: 80 :: 123 :: 86 :: 41 :: 43 :: 82 :: 129 :: 88
      :: 135 :: 92 :: 125 :: 78 :: 145 :: 84 :: 155 :: 94 :: 165 :: 47 :: 90 :: 329 :: 96 :: 203
      :: 100 :: 147 :: 104 :: 141 :: 98 :: 153 :: 106 :: 171 :: 53 :: 102 :: 265 :: 108 :: 185 ::
      112 :: 195 :: 116 :: 143 :: 114 :: 121 :: 118 :: 187 :: 59 :: 110 :: 177 :: 122 :: 159 ::
      61 :: 120 :: 427 :: 124 :: 183 :: 128 :: 189 :: 130 :: 201 :: 136 :: 67 :: 126 :: 335 ::
      132 :: 205 :: 134 :: 215 :: 138 :: 235 :: 142 :: 225 :: 71 :: 140 :: 213 :: 146 :: 207 ::
      73 :: 144 :: 365 :: 148 :: 219 :: 152 :: 231 :: 158 :: 209 :: 79 :: 154 :: 237 :: 160 ::
      243 :: 164 :: 249 :: 170 :: 83 :: 150 :: 581 :: 156 :: 217 :: 162 :: 245 :: 166 :: 255 ::
      172 :: 221 :: 168 :: 169 :: 174 :: 247 :: 176 :: 273 :: 178 :: 259 :: 89 :: 182 :: 267 ::
      184 :: 261 :: 188 :: 279 :: 190 :: 291 :: 196 :: 97 :: 180 :: []).getD (i + 1) 0) ||
      [3, 13, 31, 43].contains
        ((1 :: 2 :: 3 :: 4 :: 9 :: 8 :: 15 :: 14 :: 5 :: 6 :: 25 :: 12 :: 35 :: 16 :: 7 :: 10 :: 21
      :: 20 :: 27 :: 22 :: 39 :: 11 :: 13 :: 33 :: 26 :: 45 :: 28 :: 51 :: 32 :: 17 :: 18 :: 85
      :: 24 :: 55 :: 34 :: 65 :: 36 :: 91 :: 30 :: 49 :: 38 :: 63 :: 19 :: 42 :: 95 :: 44 :: 57
      :: 40 :: 69 :: 50 :: 23 :: 48 :: 115 :: 52 :: 75 :: 46 :: 81 :: 56 :: 87 :: 62 :: 29 :: 31
      :: 58 :: 93 :: 64 :: 99 :: 68 :: 77 :: 54 :: 119 :: 60 :: 133 :: 66 :: 161 :: 72 :: 175 ::
      74 :: 105 :: 37 :: 70 :: 111 :: 76 :: 117 :: 80 :: 123 :: 86 :: 41 :: 43 :: 82 :: 129 :: 88
      :: 135 :: 92 :: 125 :: 78 :: 145 :: 84 :: 155 :: 94 :: 165 :: 47 :: 90 :: 329 :: 96 :: 203
      :: 100 :: 147 :: 104 :: 141 :: 98 :: 153 :: 106 :: 171 :: 53 :: 102 :: 265 :: 108 :: 185 ::
      112 :: 195 :: 116 :: 143 :: 114 :: 121 :: 118 :: 187 :: 59 :: 110 :: 177 :: 122 :: 159 ::
      61 :: 120 :: 427 :: 124 :: 183 :: 128 :: 189 :: 130 :: 201 :: 136 :: 67 :: 126 :: 335 ::
      132 :: 205 :: 134 :: 215 :: 138 :: 235 :: 142 :: 225 :: 71 :: 140 :: 213 :: 146 :: 207 ::
      73 :: 144 :: 365 :: 148 :: 219 :: 152 :: 231 :: 158 :: 209 :: 79 :: 154 :: 237 :: 160 ::
      243 :: 164 :: 249 :: 170 :: 83 :: 150 :: 581 :: 156 :: 217 :: 162 :: 245 :: 166 :: 255 ::
      172 :: 221 :: 168 :: 169 :: 174 :: 247 :: 176 :: 273 :: 178 :: 259 :: 89 :: 182 :: 267 ::
      184 :: 261 :: 188 :: 279 :: 190 :: 291 :: 196 :: 97 :: 180 :: []).getD (i + 1) 0)) = true := by
    decide +kernel
  have hi := List.all_eq_true.1 cert (k - 1) (List.mem_range.2 (by omega))
  rw [yellowstone_eq_L k (by omega)] at hp
  rw [yellowstone_eq_L (k + 1) hk] at hq ⊢
  rw [show k + 1 - 1 = k - 1 + 1 by omega] at hq ⊢
  rcases Bool.or_eq_true_iff.1 hi with h | h
  · rcases Bool.or_eq_true_iff.1 h with h | h
    · exact absurd hp (not_prime_of_bool _ h)
    · exact absurd hq (not_prime_of_bool _ h)
  · simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at h
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact h

/-- Second half of the target, outright. -/
theorem main_right :
    ∀ q ∈ ({3, 13, 31, 43} : Finset ℕ),
      ∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (yellowstone k) ∧ yellowstone (k + 1) = q := by
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨2, by omega, by rw [yellowstone_eq_L 2 (by omega)]; decide,
      by rw [yellowstone_eq_L 3 (by omega)]; rfl⟩
  · exact ⟨22, by omega, by rw [yellowstone_eq_L 22 (by omega)]; decide,
      by rw [yellowstone_eq_L 23 (by omega)]; rfl⟩
  · exact ⟨61, by omega, by rw [yellowstone_eq_L 61 (by omega)]; decide,
      by rw [yellowstone_eq_L 62 (by omega)]; rfl⟩
  · exact ⟨87, by omega, by rw [yellowstone_eq_L 87 (by omega)]; decide,
      by rw [yellowstone_eq_L 88 (by omega)]; rfl⟩

/-- Every prime below 98 occurs among the first 204 terms. -/
theorem small_primes_appear (p : ℕ) (hp98 : p < 98) (hp : Nat.Prime p) :
    ∃ k, 1 ≤ k ∧ k ≤ 204 ∧ yellowstone k = p := by
  have cert : (List.range 98).all (fun p =>
      (decide (p < 2) || (List.range p).any (fun d => decide (1 < d) && p % d == 0)) ||
      (List.range 204).any (fun i =>
        (1 :: 2 :: 3 :: 4 :: 9 :: 8 :: 15 :: 14 :: 5 :: 6 :: 25 :: 12 :: 35 :: 16 :: 7 :: 10 :: 21
      :: 20 :: 27 :: 22 :: 39 :: 11 :: 13 :: 33 :: 26 :: 45 :: 28 :: 51 :: 32 :: 17 :: 18 :: 85
      :: 24 :: 55 :: 34 :: 65 :: 36 :: 91 :: 30 :: 49 :: 38 :: 63 :: 19 :: 42 :: 95 :: 44 :: 57
      :: 40 :: 69 :: 50 :: 23 :: 48 :: 115 :: 52 :: 75 :: 46 :: 81 :: 56 :: 87 :: 62 :: 29 :: 31
      :: 58 :: 93 :: 64 :: 99 :: 68 :: 77 :: 54 :: 119 :: 60 :: 133 :: 66 :: 161 :: 72 :: 175 ::
      74 :: 105 :: 37 :: 70 :: 111 :: 76 :: 117 :: 80 :: 123 :: 86 :: 41 :: 43 :: 82 :: 129 :: 88
      :: 135 :: 92 :: 125 :: 78 :: 145 :: 84 :: 155 :: 94 :: 165 :: 47 :: 90 :: 329 :: 96 :: 203
      :: 100 :: 147 :: 104 :: 141 :: 98 :: 153 :: 106 :: 171 :: 53 :: 102 :: 265 :: 108 :: 185 ::
      112 :: 195 :: 116 :: 143 :: 114 :: 121 :: 118 :: 187 :: 59 :: 110 :: 177 :: 122 :: 159 ::
      61 :: 120 :: 427 :: 124 :: 183 :: 128 :: 189 :: 130 :: 201 :: 136 :: 67 :: 126 :: 335 ::
      132 :: 205 :: 134 :: 215 :: 138 :: 235 :: 142 :: 225 :: 71 :: 140 :: 213 :: 146 :: 207 ::
      73 :: 144 :: 365 :: 148 :: 219 :: 152 :: 231 :: 158 :: 209 :: 79 :: 154 :: 237 :: 160 ::
      243 :: 164 :: 249 :: 170 :: 83 :: 150 :: 581 :: 156 :: 217 :: 162 :: 245 :: 166 :: 255 ::
      172 :: 221 :: 168 :: 169 :: 174 :: 247 :: 176 :: 273 :: 178 :: 259 :: 89 :: 182 :: 267 ::
      184 :: 261 :: 188 :: 279 :: 190 :: 291 :: 196 :: 97 :: 180 :: []).getD i 0 == p)) = true := by
    decide +kernel
  have hi := List.all_eq_true.1 cert p (List.mem_range.2 hp98)
  rcases Bool.or_eq_true_iff.1 hi with h | h
  · exact absurd hp (not_prime_of_bool _ h)
  · simp only [List.any_eq_true, List.mem_range, beq_iff_eq] at h
    obtain ⟨i, hi, he⟩ := h
    exact ⟨i + 1, by omega, by omega, by rw [yellowstone_eq_L (i + 1) (by omega)]; exact he⟩

/-! ## Basic theory: well-definedness, coprimality, injectivity, the greedy rule -/

/-- If `y (k+2) > 1` is coprime to `y (k+3)`, the candidate set at step `k` is nonempty
(a large power of `y (k+2)` is a candidate), so `y (k+4)` is its least element. -/
theorem greedy_of (k : ℕ) (hx : 1 < yellowstone (k + 2))
    (hc : Nat.Coprime (yellowstone (k + 2)) (yellowstone (k + 3))) :
    (0 < yellowstone (k + 4) ∧ yellowstone (k + 4) ∉ ysList k ∧
      Nat.Coprime (yellowstone (k + 4)) (yellowstone (k + 3)) ∧
      1 < Nat.gcd (yellowstone (k + 4)) (yellowstone (k + 2))) ∧
    ∀ m, 0 < m → m ∉ ysList k → Nat.Coprime m (yellowstone (k + 3)) →
      1 < Nat.gcd m (yellowstone (k + 2)) → yellowstone (k + 4) ≤ m := by
  have hne : ({m : ℕ | 0 < m ∧ m ∉ ysList k ∧ Nat.Coprime m (yellowstone (k + 3)) ∧
      1 < Nat.gcd m (yellowstone (k + 2))}).Nonempty := by
    refine ⟨yellowstone (k + 2) ^ ((ysList k).sum + 1), ?_, ?_, ?_, ?_⟩
    · exact Nat.pow_pos (by omega)
    · intro hmem
      have h1 := List.le_sum_of_mem hmem
      have h2 : (ysList k).sum + 1 < yellowstone (k + 2) ^ ((ysList k).sum + 1) :=
        Nat.lt_pow_self hx
      omega
    · exact Nat.Coprime.pow_left _ hc
    · rw [Nat.gcd_eq_right (dvd_pow_self _ (Nat.succ_ne_zero _))]
      exact hx
  rw [yellowstone_succ_spec k]
  exact ⟨Nat.sInf_mem hne, fun m h1 h2 h3 h4 => Nat.sInf_le ⟨h1, h2, h3, h4⟩⟩

theorem invariant (k : ℕ) : 1 < yellowstone (k + 2) ∧ 1 < yellowstone (k + 3) ∧
    Nat.Coprime (yellowstone (k + 2)) (yellowstone (k + 3)) := by
  induction k with
  | zero => rw [y_two, y_three]; decide
  | succ k ih =>
    obtain ⟨⟨hpos, hnot, hcop, -⟩, -⟩ := greedy_of k ih.1 ih.2.2
    have h1 : yellowstone (k + 4) ≠ 1 := by
      intro h
      apply hnot
      rw [mem_ysList]
      exact ⟨1, le_rfl, by omega, by rw [y_one, h]⟩
    show 1 < yellowstone (k + 3) ∧ 1 < yellowstone (k + 4) ∧
      Nat.Coprime (yellowstone (k + 3)) (yellowstone (k + 4))
    exact ⟨ih.2.1, by omega, hcop.symm⟩

theorem greedy (k : ℕ) :
    (0 < yellowstone (k + 4) ∧ yellowstone (k + 4) ∉ ysList k ∧
      Nat.Coprime (yellowstone (k + 4)) (yellowstone (k + 3)) ∧
      1 < Nat.gcd (yellowstone (k + 4)) (yellowstone (k + 2))) ∧
    ∀ m, 0 < m → m ∉ ysList k → Nat.Coprime m (yellowstone (k + 3)) →
      1 < Nat.gcd m (yellowstone (k + 2)) → yellowstone (k + 4) ≤ m :=
  greedy_of k (invariant k).1 (invariant k).2.2

theorem gt_one (n : ℕ) (hn : 2 ≤ n) : 1 < yellowstone n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  exact (invariant k).1

theorem pos (n : ℕ) (hn : 1 ≤ n) : 0 < yellowstone n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    rw [y_one]; omega
  · have := gt_one n h
    omega

theorem coprime_succ (n : ℕ) (hn : 1 ≤ n) :
    Nat.Coprime (yellowstone n) (yellowstone (n + 1)) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    rw [y_one]; exact Nat.coprime_one_left _
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact (invariant k).2.2

theorem small (n : ℕ) (h1 : 1 ≤ n) (h3 : n ≤ 3) : yellowstone n ≤ 3 := by
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl
  · rw [y_one]; omega
  · rw [y_two]; omega
  · rw [y_three]

theorem unused (k i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k + 3) :
    yellowstone i ≠ yellowstone (k + 4) := by
  intro h
  exact (greedy k).1.2.1 ((mem_ysList k _).2 ⟨i, hi, hik, h⟩)

theorem lt_ne (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : yellowstone i ≠ yellowstone j := by
  rcases Nat.lt_or_ge j 4 with hj | hj
  · rcases (show (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) by omega)
      with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [y_one, y_two]; omega
    · rw [y_one, y_three]; omega
    · rw [y_two, y_three]; omega
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 4 := ⟨j - 4, by omega⟩
    exact unused k i hi (by omega)

theorem inj (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (h : yellowstone i = yellowstone j) : i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (lt_ne i j hi hlt)
  · exact heq
  · exact absurd h.symm (lt_ne j i hj hgt)

/-- The greedy rule: `y (k+4)` is at most every unused admissible number. -/
theorem minimal (k m : ℕ) (hm : 0 < m)
    (hu : ∀ i, 1 ≤ i → i ≤ k + 3 → yellowstone i ≠ m)
    (hc : Nat.Coprime m (yellowstone (k + 3))) (hg : 1 < Nat.gcd m (yellowstone (k + 2))) :
    yellowstone (k + 4) ≤ m := by
  refine (greedy k).2 m hm ?_ hc hg
  intro hmem
  obtain ⟨i, hi1, hi2, he⟩ := (mem_ysList k m).1 hmem
  exact hu i hi1 hi2 he

/-- A prime term divides the term two places back. -/
theorem prime_dvd_two_back (k : ℕ) (hp : Nat.Prime (yellowstone (k + 4))) :
    yellowstone (k + 4) ∣ yellowstone (k + 2) := by
  by_contra h
  have hc := (Nat.Prime.coprime_iff_not_dvd hp).2 h
  have hg := (greedy k).1.2.2.2
  rw [hc] at hg
  omega

/-! ## Prompt arrival and the main argument -/

/-- Under H1 and H2, a prime `p > 97` at index `j + 4` has `y (j + 2) = 2 p`. -/
theorem prime_slot (h1 : H1) (h2 : H2) (p j : ℕ) (hp : Nat.Prime p) (hp97 : 97 < p)
    (hy : yellowstone (j + 4) = p) : yellowstone (j + 2) = 2 * p := by
  classical
  have hdiv : p ∣ yellowstone (j + 2) := by
    have := prime_dvd_two_back j (by rw [hy]; exact hp)
    rwa [hy] at this
  have hex : ∃ i, 1 ≤ i ∧ p ∣ yellowstone i := ⟨j + 2, by omega, hdiv⟩
  have hF1 : 1 ≤ Nat.find hex ∧ p ∣ yellowstone (Nat.find hex) := Nat.find_spec hex
  have hFle : Nat.find hex ≤ j + 2 := Nat.find_min' hex ⟨by omega, hdiv⟩
  have hbefore : ∀ i, 1 ≤ i → i < Nat.find hex → ¬ p ∣ yellowstone i :=
    fun i hi hiF hd => Nat.find_min hex hiF ⟨hi, hd⟩
  obtain ⟨F, hFdef⟩ : ∃ F, F = Nat.find hex := ⟨_, rfl⟩
  rw [← hFdef] at hF1 hFle hbefore
  have hyF : yellowstone F = 2 * p := h1 p F hp hp97 hF1.1 hF1.2 hbefore
  have hF4 : 4 ≤ F := by
    by_contra hlt
    have := small F hF1.1 (by omega)
    omega
  obtain ⟨g, hg⟩ : ∃ g, F = g + 2 := ⟨F - 2, by omega⟩
  have hcopF : Nat.Coprime (yellowstone F) (yellowstone (F + 1)) := coprime_succ F (by omega)
  rw [hyF] at hcopF
  have hcp : Nat.Coprime p (yellowstone (F + 1)) :=
    Nat.Coprime.coprime_dvd_left (dvd_mul_left p 2) hcopF
  have hle : yellowstone (g + 4) ≤ p := by
    apply minimal g p hp.pos
    · intro i hi1 hi2 he
      rcases Nat.lt_or_ge i F with hlt | hge
      · exact hbefore i hi1 hlt (he ▸ dvd_refl p)
      · rcases (show i = F ∨ i = F + 1 by omega) with rfl | rfl
        · rw [hyF] at he
          omega
        · rw [he, Nat.Coprime, Nat.gcd_self] at hcp
          exact hp.one_lt.ne' hcp
    · rw [show g + 3 = F + 1 by omega]
      exact hcp
    · rw [show g + 2 = F by omega, hyF, Nat.gcd_eq_left (dvd_mul_left p 2)]
      exact hp.one_lt
  have hpos := pos (g + 4) (by omega)
  have hshare := (greedy g).1.2.2.2
  rw [show g + 2 = F by omega, hyF] at hshare
  have heq : yellowstone (g + 4) = p := by
    by_contra hne
    have hlt : yellowstone (g + 4) < p := lt_of_le_of_ne hle hne
    have heven : Even (yellowstone (g + 4)) := by
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      have c2 : Nat.Coprime (yellowstone (g + 4)) 2 := Nat.coprime_two_right.2 hodd
      have cp : Nat.Coprime (yellowstone (g + 4)) p := Nat.Coprime.symm
        ((Nat.Prime.coprime_iff_not_dvd hp).2 (fun hd => absurd (Nat.le_of_dvd hpos hd) (by omega)))
      have c2p := Nat.Coprime.mul_right c2 cp
      rw [c2p] at hshare
      omega
    obtain ⟨i, hi1, hiF, hie⟩ := h2 p F (yellowstone (g + 4)) hp hp97 hyF heven hpos hlt
    exact lt_ne i (g + 4) hi1 (by omega) hie
  have hidx := inj (g + 4) (j + 4) (by omega) (by omega) (heq.trans hy.symm)
  rw [show j + 2 = F by omega]
  exact hyF

/-- Under H1 and H2, two adjacent primes cannot both exceed 97. -/
theorem large_case (h1 : H1) (h2 : H2) (k : ℕ) (hk : 1 ≤ k)
    (hp : Nat.Prime (yellowstone k)) (hq : Nat.Prime (yellowstone (k + 1)))
    (hp97 : 97 < yellowstone k) (hq97 : 97 < yellowstone (k + 1)) : False := by
  have hk4 : 4 ≤ k := by
    by_contra hlt
    have := small k hk (by omega)
    omega
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
  have e1 := prime_slot h1 h2 _ j hp hp97 rfl
  have e2 := prime_slot h1 h2 _ (j + 1) hq hq97 (by rw [show j + 1 + 4 = j + 4 + 1 by omega])
  have c := coprime_succ (j + 2) (by omega)
  rw [e1, show j + 2 + 1 = j + 1 + 2 by omega, e2] at c
  have c1 := Nat.Coprime.coprime_dvd_left (dvd_mul_right 2 _) c
  have c2 := Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 _) c1
  exact absurd c2 (by decide)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a253049.main := by
  intro h1 h2
  refine ⟨?_, main_right⟩
  intro k hk hp hq
  by_cases hp97 : yellowstone k ≤ 97
  · obtain ⟨t, ht1, ht, hte⟩ := small_primes_appear (yellowstone k) (by omega) hp
    have hkt := inj t k ht1 hk hte
    exact consecutive_primes_cert k hk (by omega) hp hq
  by_cases hq97 : yellowstone (k + 1) ≤ 97
  · obtain ⟨t, ht1, ht, hte⟩ := small_primes_appear (yellowstone (k + 1)) (by omega) hq
    have hkt := inj t (k + 1) ht1 (by omega) hte
    exact consecutive_primes_cert k hk (by omega) hp hq
  exact (large_case h1 h2 k hk hp hq (by omega) (by omega)).elim

end OMA.R_oeis_a253049_R1
