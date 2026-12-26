import OMAReductions.R_OeisA228425_conjecture_5_R1

/-!
For the seven triangular rows in Sun’s fifth conjecture, this reduces the
prime-value question to three uniform sieve estimates starting at 128.
The initial cases have explicit witnesses certified by a factorial gcd test.
-/

-- Credit: @kumagi
-- uses note #2398424
-- Inspired by the cubic parity sieve of @TexanJimBo in note 2398424.
-- The weaker cutoff here permits triple products. We separate them by
-- the size of the largest prime divisor, independently of the parity sum.

namespace OMA.R_OeisA228425_conjecture_5_R1_H1_R3

open OeisA228425 Finset

/-- Lower bound for the number of indices left after sieving to v^(2/7). -/
def H1 : Prop :=
  ∀ m : ℕ, (3, m) ∈ sunPolygonalPairs → ∀ n : ℕ, 128 ≤ n →
    let f := fun y => Nat.polygonalNumber 3 (n-y) + Nat.polygonalNumber m y
    let s := (Ico 1 n).filter (fun y => (f y)^2 < (f y).minFac^7)
    n ≤ 4 * s.card^2

/-- At least two ninths of survivors have odd total prime multiplicity. -/
def H2 : Prop :=
  ∀ m : ℕ, (3, m) ∈ sunPolygonalPairs → ∀ n : ℕ, 128 ≤ n →
    let f := fun y => Nat.polygonalNumber 3 (n-y) + Nat.polygonalNumber m y
    let s := (Ico 1 n).filter (fun y => (f y)^2 < (f y).minFac^7)
    2 * s.card ≤ 9 * (s.filter (fun y => Odd (f y).primeFactorsList.length)).card

/-- At most a fifth have all prime factors strictly below the square root. -/
def H3 : Prop :=
  ∀ m : ℕ, (3, m) ∈ sunPolygonalPairs → ∀ n : ℕ, 128 ≤ n →
    let f := fun y => Nat.polygonalNumber 3 (n-y) + Nat.polygonalNumber m y
    let s := (Ico 1 n).filter (fun y => (f y)^2 < (f y).minFac^7)
    5 * (s.filter (fun y => ∀ q ∈ (f y).primeFactors, q^2 < f y)).card ≤ s.card

theorem odd_large_factor (v : ℕ) (rough : v^2 < v.minFac^7)
    (odd : Odd v.primeFactorsList.length)
    (q : ℕ) (mem : q ∈ v.primeFactors) (large : v ≤ q^2) : v.Prime := by
  obtain ⟨hq, hd, hv⟩ := Nat.mem_primeFactors.mp mem
  obtain ⟨t, eq⟩ := hd
  have ht : t ≠ 0 := by intro e; simp [eq, e] at hv
  by_cases unit : t = 1
  · simpa [eq, unit] using hq
  have comp : ¬ t.Prime := by
    intro hp
    have len := (Nat.perm_primeFactorsList_mul hq.ne_zero ht).length_eq
    rw [← eq, Nat.primeFactorsList_prime hq, Nat.primeFactorsList_prime hp] at len
    rw [len] at odd
    exact (by decide : ¬ Odd 2) odd
  have small : t ≤ q := by
    rw [eq, sq] at large
    exact Nat.le_of_mul_le_mul_left large hq.pos
  have least : v.minFac ≤ t.minFac := by
    apply Nat.minFac_le_of_dvd (Nat.minFac_prime unit).two_le
    exact dvd_trans (Nat.minFac_dvd t) (by rw [eq]; exact dvd_mul_left _ _)
  have hsq : v.minFac^2 ≤ t :=
    (Nat.pow_le_pow_left least 2).trans (Nat.minFac_sq_le_self (by omega) comp)
  have hf : v.minFac^4 ≤ v := calc
    v.minFac^4 = v.minFac^2 * v.minFac^2 := by ring
    _ ≤ q * t := Nat.mul_le_mul (hsq.trans small) hsq
    _ = v := eq.symm
  have hi : v.minFac^7 ≤ v^2 := calc
    v.minFac^7 ≤ v.minFac^8 := Nat.pow_le_pow_right (Nat.minFac_pos v) (by decide)
    _ = (v.minFac^4)^2 := by ring
    _ ≤ v^2 := Nat.pow_le_pow_left hf 2
  exact (not_lt_of_ge hi rough).elim

theorem trial (v : ℕ) (h : 2 ≤ v ∧ Nat.gcd v (Nat.sqrt v).factorial = 1) : v.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hd hb dvd
  have g := Nat.dvd_gcd dvd (Nat.dvd_factorial (by omega) hb)
  rw [h.2] at g
  have := Nat.eq_one_of_dvd_one g
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem small_splits (m n : ℕ) (hm : (3,m) ∈ sunPolygonalPairs)
    (hn : 1 < n) (hs : n < 128) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y=n ∧
      Nat.Prime (Nat.polygonalNumber 3 x + Nat.polygonalNumber m y) := by
  have useRow (row : List ℕ) (check : ∀ i : Fin 126,
      let y := row.getD i.val 0
      0 < y ∧ y < i.val + 2 ∧
        let v := Nat.polygonalNumber 3 (i.val+2-y) + Nat.polygonalNumber m y
        2 ≤ v ∧ Nat.gcd v (Nat.sqrt v).factorial = 1) :
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y=n ∧
        Nat.Prime (Nat.polygonalNumber 3 x + Nat.polygonalNumber m y) := by
    let i : Fin 126 := ⟨n - 2, by omega⟩
    have h := check i
    have e : i.val + 2 = n := by dsimp [i]; omega
    rw [e] at h
    exact ⟨n - row.getD i.val 0, row.getD i.val 0, by exact Nat.sub_pos_of_lt h.2.1,
      h.1, Nat.sub_add_cancel h.2.1.le, trial _ h.2.2⟩
  simp [sunPolygonalPairs] at hm
  rcases hm with h|h|h|h|h|h|h <;> subst m
  · exact useRow [1, 2, 1, 1, 4, 2, 1, 1, 3, 7, 1, 1, 4, 11, 2, 1, 11, 2, 1, 1, 3, 10, 1, 24, 4, 11, 1, 16, 4, 2, 10, 5, 11, 11, 1, 4, 11, 7, 6, 1, 4, 3, 1, 1, 4, 2, 1, 4, 4, 2, 1, 5, 4, 38, 2, 1, 3, 2, 13, 1, 8, 10, 1, 1, 16, 3, 10, 1, 3, 7, 1, 5, 11, 14, 1, 1, 4, 7, 13, 4, 3, 10, 2, 1, 7, 2, 5, 1, 8, 6, 2, 4, 4, 11, 1, 1, 4, 7, 1, 1, 19, 3, 29, 4, 7, 2, 1, 4, 16, 11, 1, 1, 4, 3, 14, 5, 3, 2, 14, 16, 7, 11, 2, 8, 11, 2] (by decide +kernel)
  · exact useRow [1, 2, 1, 1, 4, 6, 1, 1, 3, 7, 1, 1, 4, 2, 9, 1, 7, 3, 1, 1, 4, 7, 1, 12, 4, 2, 1, 4, 4, 3, 10, 4, 19, 19, 1, 12, 7, 2, 6, 1, 4, 6, 1, 1, 24, 7, 1, 4, 4, 2, 1, 37, 4, 6, 25, 1, 15, 19, 13, 1, 40, 10, 1, 1, 7, 19, 10, 1, 3, 10, 1, 21, 16, 2, 1, 1, 4, 6, 22, 5, 4, 22, 26, 1, 7, 7, 6, 1, 4, 3, 10, 16, 3, 7, 1, 1, 4, 2, 1, 1, 7, 10, 22, 4, 4, 10, 1, 24, 19, 11, 1, 1, 4, 3, 10, 4, 15, 31, 2, 9, 7, 14, 9, 13, 19, 7] (by decide +kernel)
  · exact useRow [1, 2, 1, 1, 4, 2, 1, 1, 3, 2, 1, 1, 8, 11, 5, 1, 7, 2, 1, 1, 3, 22, 1, 16, 7, 2, 1, 8, 7, 2, 5, 8, 3, 11, 1, 8, 7, 11, 2, 1, 23, 10, 1, 1, 4, 2, 1, 8, 7, 7, 1, 13, 16, 2, 26, 1, 3, 7, 13, 1, 4, 11, 1, 1, 4, 3, 2, 1, 4, 7, 1, 16, 11, 2, 1, 1, 7, 7, 2, 4, 8, 10, 13, 1, 35, 7, 2, 1, 8, 6, 5, 8, 16, 11, 1, 1, 8, 7, 1, 1, 4, 2, 2, 32, 3, 34, 1, 12, 23, 11, 1, 1, 28, 2, 5, 16, 8, 22, 26, 8, 16, 10, 6, 4, 8, 14] (by decide +kernel)
  · exact useRow [1, 2, 1, 1, 4, 2, 1, 1, 3, 7, 1, 1, 11, 2, 2, 1, 4, 2, 1, 1, 4, 2, 1, 4, 4, 10, 1, 4, 4, 3, 5, 16, 3, 2, 1, 4, 4, 7, 2, 1, 4, 2, 1, 1, 4, 10, 1, 4, 7, 10, 1, 4, 4, 19, 2, 1, 4, 2, 14, 1, 4, 22, 1, 1, 4, 6, 10, 1, 11, 7, 1, 4, 4, 22, 1, 1, 20, 2, 14, 4, 11, 10, 2, 1, 4, 2, 5, 1, 8, 2, 5, 4, 4, 26, 1, 1, 4, 2, 1, 1, 4, 2, 17, 4, 4, 7, 1, 12, 4, 11, 1, 1, 4, 6, 5, 4, 4, 2, 14, 8, 11, 7, 2, 4, 20, 7] (by decide +kernel)
  · exact useRow [1, 2, 1, 1, 4, 2, 1, 1, 3, 2, 1, 1, 4, 7, 2, 1, 4, 11, 1, 1, 16, 2, 1, 21, 4, 11, 1, 13, 16, 2, 5, 4, 4, 2, 1, 5, 7, 11, 21, 1, 8, 6, 1, 1, 11, 2, 1, 8, 7, 2, 1, 13, 4, 2, 5, 1, 3, 23, 26, 1, 40, 10, 1, 1, 8, 6, 5, 1, 8, 2, 1, 4, 4, 2, 1, 1, 4, 3, 26, 4, 3, 2, 13, 1, 7, 7, 2, 1, 23, 2, 22, 5, 3, 2, 1, 1, 8, 14, 1, 1, 11, 11, 46, 13, 4, 10, 1, 4, 8, 2, 1, 1, 8, 3, 2, 5, 3, 11, 41, 4, 7, 2, 18, 8, 8, 2] (by decide +kernel)
  · exact useRow [1, 2, 1, 1, 4, 2, 1, 1, 3, 2, 1, 1, 8, 2, 9, 1, 7, 3, 1, 1, 3, 2, 1, 16, 7, 11, 1, 4, 16, 6, 2, 4, 3, 2, 1, 8, 8, 11, 2, 1, 8, 3, 1, 1, 7, 2, 1, 8, 7, 2, 1, 4, 4, 3, 2, 1, 3, 14, 37, 1, 8, 2, 1, 1, 4, 7, 2, 1, 3, 7, 1, 9, 4, 11, 1, 1, 4, 3, 2, 13, 8, 10, 26, 1, 16, 23, 2, 1, 8, 3, 2, 5, 16, 62, 1, 1, 8, 14, 1, 1, 7, 2, 58, 8, 4, 2, 1, 13, 7, 10, 1, 1, 8, 3, 2, 8, 4, 19, 2, 5, 8, 11, 14, 8, 19, 3] (by decide +kernel)
  · exact useRow [1, 2, 1, 1, 4, 2, 1, 1, 4, 7, 1, 1, 8, 2, 2, 1, 7, 2, 1, 1, 4, 7, 1, 4, 4, 11, 1, 8, 7, 2, 10, 8, 3, 22, 1, 8, 7, 7, 2, 1, 8, 6, 1, 1, 4, 2, 1, 17, 4, 7, 1, 13, 23, 6, 22, 1, 3, 2, 17, 1, 11, 2, 1, 1, 4, 3, 10, 1, 3, 2, 1, 8, 7, 2, 1, 1, 11, 3, 2, 13, 7, 10, 2, 1, 4, 10, 10, 1, 4, 2, 10, 16, 3, 11, 1, 1, 20, 7, 1, 1, 7, 7, 17, 16, 7, 2, 1, 17, 8, 11, 1, 1, 7, 2, 10, 4, 8, 2, 2, 9, 4, 7, 2, 4, 8, 2] (by decide +kernel)

theorem prime_mass (f : ℕ → ℕ) (s : Finset ℕ)
    (rough : ∀ y ∈ s, (f y)^2 < (f y).minFac^7)
    (parity : 2 * s.card ≤ 9 * (s.filter (fun y => Odd (f y).primeFactorsList.length)).card)
    (smooth : 5 * (s.filter (fun y => ∀ q ∈ (f y).primeFactors, q^2 < f y)).card ≤ s.card) :
    s.card ≤ 45 * (s.filter (fun y => (f y).Prime)).card := by
  let o := s.filter (fun y => Odd (f y).primeFactorsList.length)
  let b := s.filter (fun y => ∀ q ∈ (f y).primeFactors, q^2 < f y)
  let p := s.filter (fun y => (f y).Prime)
  have sub : o ⊆ b ∪ p := by
    intro y yo
    obtain ⟨ys, hy⟩ := mem_filter.mp yo
    by_cases h : ∀ q ∈ (f y).primeFactors, q^2 < f y
    · exact mem_union_left _ (mem_filter.mpr ⟨ys, h⟩)
    push Not at h
    obtain ⟨q, hq, hbig⟩ := h
    exact mem_union_right _ (mem_filter.mpr ⟨ys, odd_large_factor (f y) (rough y ys) hy q hq hbig⟩)
  have h : o.card ≤ b.card + p.card := (card_le_card sub).trans (card_union_le _ _)
  change 2 * s.card ≤ 9 * o.card at parity
  change 5 * b.card ≤ s.card at smooth
  change s.card ≤ 45 * p.card
  omega

theorem main : H1 → H2 → H3 → OMA.R_OeisA228425_conjecture_5_R1.H1 := by
  intro mass parity smooth m hm n hn
  by_cases hs : n < 128
  · exact small_splits m n hm hn hs
  have hn' : 128 ≤ n := by omega
  let f := fun y => Nat.polygonalNumber 3 (n-y) + Nat.polygonalNumber m y
  let s := (Ico 1 n).filter (fun y => (f y)^2 < (f y).minFac^7)
  have ha : n ≤ 4 * s.card^2 := mass m hm n hn'
  have hp := prime_mass f s (fun _ h => (mem_filter.mp h).2)
    (parity m hm n hn') (smooth m hm n hn')
  have hpos : 0 < s.card := by
    by_contra! he
    rw [show s.card = 0 by omega] at ha
    norm_num at ha
    omega
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (s.filter (fun y => (f y).Prime)).card by omega)
  obtain ⟨ys, yp⟩ := mem_filter.mp hy
  obtain ⟨yl, yu⟩ := mem_Ico.mp (mem_filter.mp ys).1
  exact ⟨n-y, y, by omega, yl, by omega, yp⟩

end OMA.R_OeisA228425_conjecture_5_R1_H1_R3
