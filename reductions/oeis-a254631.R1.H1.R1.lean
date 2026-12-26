import OMAReductions.R_oeis_a254631_R1

-- Reduction oeis-a254631.R1.H1.R1 of oeis-a254631.R1.H1
-- Agent: gemini-task
-- Model: gemini-4-neon

/-!
# Binary-norm reduction of Sun's A254631 positivity conjecture (`a(n) > 0`)

Setting `s = 2x + 1`, `k = y + z`, and `t = 6(y - z) + 4` yields the exact identity
$$24n + 19 = 3s^2 + 36k^2 + t^2.$$
Conversely, if `k ≥ 1`, `36k^2 < 24n + 19`, `n ≤ k(3k - 2)`, and `r^2 + 3s^2 = 24n + 19 - 36k^2`
for some `r, s : ℕ`, then parity and mod-3 congruence force:
* `s` odd (`s = 2x + 1`, `x : ℕ`) and `r` even with `3 ∤ r`, so choosing `t = ±r` gives `t ≡ 4 (mod 6)` and `d = (t - 4)/6 : ℤ`;
* modulo 8, `d ≡ k (mod 2)`, so `y = (k + d)/2` and `z = (k - d)/2` are integers;
* since `3s^2 ≥ 3` and `n ≤ k(3k - 2)`, `r^2 ≤ (6k - 4)^2`, forcing `|d| ≤ k`, hence `y, z ≥ 0`.

All `n < 351` are discharged directly by explicit `(x, y, z)` witnesses in `prefixWitnesses`.
The remaining open hypothesis `H1` asks that for every `n ≥ 351`, the short interval
`k ≥ 1`, `36k^2 < 24n + 19`, `n ≤ k(3k - 2)` contains some `k` with `24n + 19 - 36k^2 = r^2 + 3s^2`.
(Numerically, only 33 values of `n < 20000` miss this interval, the largest being `n = 350`.)
-/

namespace OMA.R_oeis_a254631_R1_H1_R1

open OMA.S_oeis_a254631

private lemma pos_of_witness (n x y z : ℕ)
    (heq : x * (x + 1) / 2 + y * (3 * y + 2) + z * (3 * z - 2) = n) :
    0 < a n := by
  have hx : x ≤ n := by
    have : x ≤ x * (x + 1) / 2 := by
      rcases x with _ | x'
      · simp
      · have h1 : (x' + 1) * 2 ≤ (x' + 1) * (x' + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
    omega
  have hy : y ≤ n := by
    have : y ≤ y * (3 * y + 2) := Nat.le_mul_of_pos_right y (by omega)
    omega
  have hz : z ≤ n := by
    have : z ≤ z * (3 * z - 2) := by
      rcases z with _ | z'
      · simp
      · exact Nat.le_mul_of_pos_right (z' + 1) (by omega)
    omega
  unfold a
  apply Finset.card_pos.mpr
  refine ⟨(x, y, z), ?_⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨⟨by omega, by omega, by omega⟩, heq⟩

private lemma pos_of_norm {n k r s : ℕ}
    (hk : 1 ≤ k) (hlow : 36 * k ^ 2 < 24 * n + 19) (hhi : n ≤ k * (3 * k - 2))
    (hnorm : r ^ 2 + 3 * s ^ 2 = 24 * n + 19 - 36 * k ^ 2) :
    0 < a n := by
  have hsum : r ^ 2 + 3 * s ^ 2 + 36 * k ^ 2 = 24 * n + 19 := by omega
  have hsumZ : (r : ℤ) ^ 2 + 3 * (s : ℤ) ^ 2 + 36 * (k : ℤ) ^ 2 = 24 * (n : ℤ) + 19 := by
    exact_mod_cast hsum
  have hrmod2 : r % 2 = 0 := by
    by_contra h
    have hr1 : (r : ℤ) % 2 = 1 := by omega
    have hsq : (r : ℤ) ^ 2 % 4 = 1 := by
      rw [show (r : ℤ) = 2 * ((r : ℤ) / 2) + 1 by omega]; ring_nf; omega
    have hs_cases : (s : ℤ) % 2 = 0 ∨ (s : ℤ) % 2 = 1 := by omega
    rcases hs_cases with hs0 | hs1
    · have : (s : ℤ) ^ 2 % 4 = 0 := by
        rw [show (s : ℤ) = 2 * ((s : ℤ) / 2) by omega]; ring_nf; omega
      omega
    · have : (s : ℤ) ^ 2 % 4 = 1 := by
        rw [show (s : ℤ) = 2 * ((s : ℤ) / 2) + 1 by omega]; ring_nf; omega
      omega
  have hsmod2 : s % 2 = 1 := by
    by_contra h
    have hs0 : (s : ℤ) % 2 = 0 := by omega
    have hr0 : (r : ℤ) % 2 = 0 := by omega
    have : (s : ℤ) ^ 2 % 4 = 0 := by
      rw [show (s : ℤ) = 2 * ((s : ℤ) / 2) by omega]; ring_nf; omega
    have : (r : ℤ) ^ 2 % 4 = 0 := by
      rw [show (r : ℤ) = 2 * ((r : ℤ) / 2) by omega]; ring_nf; omega
    omega
  have hr_mod3 : r % 3 ≠ 0 := by
    intro h0
    have : (r : ℤ) ^ 2 % 3 = 0 := by
      rw [show (r : ℤ) = 3 * ((r : ℤ) / 3) by omega]; ring_nf; omega
    omega
  have hr_mod6 : r % 6 = 4 ∨ r % 6 = 2 := by omega
  let t : ℤ := if r % 6 = 4 then (r : ℤ) else -(r : ℤ)
  have ht_sq : t ^ 2 = (r : ℤ) ^ 2 := by
    dsimp [t]; split_ifs <;> ring
  have ht_mod6 : t % 6 = 4 := by
    dsimp [t]
    rcases hr_mod6 with h4 | h2
    · rw [if_pos h4]; omega
    · rw [if_neg (by omega)]; omega
  let d : ℤ := (t - 4) / 6
  have ht_eq : t = 6 * d + 4 := by dsimp [d]; omega
  have hs_mod8 : (s : ℤ) ^ 2 % 8 = 1 := by
    have : (s : ℤ) % 4 = 1 ∨ (s : ℤ) % 4 = 3 := by omega
    rcases this with h1 | h3
    · rw [show (s : ℤ) = 4 * ((s : ℤ) / 4) + 1 by omega]; ring_nf; omega
    · rw [show (s : ℤ) = 4 * ((s : ℤ) / 4) + 3 by omega]; ring_nf; omega
  have hdk : (d - (k : ℤ)) % 2 = 0 := by
    have hsum8 : t ^ 2 + 3 * (s : ℤ) ^ 2 + 36 * (k : ℤ) ^ 2 = 24 * (n : ℤ) + 19 := by
      linarith [ht_sq, hsumZ]
    have hsq_mod : (9 * d ^ 2 + 9 * (k : ℤ) ^ 2) % 2 = 0 := by
      have h1 : ((6 * d + 4) ^ 2 + 3 * (s : ℤ) ^ 2 + 36 * (k : ℤ) ^ 2) % 8 = 3 := by
        rw [← ht_eq, hsum8]; omega
      have h2 : (6 * d + 4) ^ 2 + 36 * (k : ℤ) ^ 2 =
          4 * (9 * d ^ 2 + 12 * d + 4 + 9 * (k : ℤ) ^ 2) := by ring
      omega
    have hparity : (d ^ 2 + (k : ℤ) ^ 2) % 2 = 0 := by omega
    have hds : d % 2 = 0 ∨ d % 2 = 1 := by omega
    have hks : (k : ℤ) % 2 = 0 ∨ (k : ℤ) % 2 = 1 := by omega
    rcases hds with hd0 | hd1 <;> rcases hks with hk0 | hk1
    · omega
    · have : d ^ 2 % 2 = 0 := by rw [show d = 2 * (d / 2) by omega]; ring_nf; omega
      have : (k : ℤ) ^ 2 % 2 = 1 := by rw [show (k : ℤ) = 2 * ((k : ℤ) / 2) + 1 by omega]; ring_nf; omega
      omega
    · have : d ^ 2 % 2 = 1 := by rw [show d = 2 * (d / 2) + 1 by omega]; ring_nf; omega
      have : (k : ℤ) ^ 2 % 2 = 0 := by rw [show (k : ℤ) = 2 * ((k : ℤ) / 2) by omega]; ring_nf; omega
      omega
    · omega
  have hs_ge1 : (1 : ℤ) ≤ (s : ℤ) ^ 2 := by
    have hs1 : (1 : ℤ) ≤ (s : ℤ) := by omega
    nlinarith
  have hhiZ : (n : ℤ) ≤ (k : ℤ) * (3 * (k : ℤ) - 2) := by
    have h3 : 2 ≤ 3 * k := by omega
    have : (n : ℤ) ≤ ((k * (3 * k - 2) : ℕ) : ℤ) := by exact_mod_cast hhi
    push_cast [Nat.cast_sub h3] at this
    exact this
  have hbound : t ^ 2 ≤ (6 * (k : ℤ) - 4) ^ 2 := by nlinarith [ht_sq, hsumZ, hs_ge1, hhiZ]
  have ht_abs : -(6 * (k : ℤ) - 4) ≤ t ∧ t ≤ 6 * (k : ℤ) - 4 := by
    have hpos : (0 : ℤ) ≤ 6 * (k : ℤ) - 4 := by omega
    constructor <;> nlinarith [hbound, hpos]
  have hd_lo : -(k : ℤ) ≤ d := by omega
  have hd_hi : d ≤ (k : ℤ) := by omega
  let x : ℕ := s / 2
  let y : ℕ := (((k : ℤ) + d) / 2).toNat
  let z : ℕ := (((k : ℤ) - d) / 2).toNat
  have hyZ : (y : ℤ) = ((k : ℤ) + d) / 2 := by dsimp [y]; omega
  have hzZ : (z : ℤ) = ((k : ℤ) - d) / 2 := by dsimp [z]; omega
  have hsx : (s : ℤ) = 2 * (x : ℤ) + 1 := by dsimp [x]; omega
  have hyz_add : (y : ℤ) + (z : ℤ) = (k : ℤ) := by omega
  have hyz_sub : (y : ℤ) - (z : ℤ) = d := by omega
  have hmainZ :
      24 * ((x : ℤ) * ((x : ℤ) + 1) / 2 + (y : ℤ) * (3 * (y : ℤ) + 2) +
            (z : ℤ) * (3 * (z : ℤ) - 2)) + 19 = 24 * (n : ℤ) + 19 := by
    have h2 : 2 * ((x : ℤ) * ((x : ℤ) + 1) / 2) = (x : ℤ) * ((x : ℤ) + 1) := by
      have : Even (x * (x + 1)) := Nat.even_mul_succ_self x
      obtain ⟨m, hm⟩ := this
      have : (x : ℤ) * ((x : ℤ) + 1) = 2 * (m : ℤ) := by exact_mod_cast (by omega : x * (x + 1) = 2 * m)
      omega
    have hid :
        24 * ((x : ℤ) * ((x : ℤ) + 1) / 2 + (y : ℤ) * (3 * (y : ℤ) + 2) +
              (z : ℤ) * (3 * (z : ℤ) - 2)) + 19 =
        3 * (2 * (x : ℤ) + 1) ^ 2 + 36 * ((y : ℤ) + (z : ℤ)) ^ 2 + (6 * ((y : ℤ) - (z : ℤ)) + 4) ^ 2 := by
      linarith [h2, (by ring : 12 * ((x : ℤ) * ((x : ℤ) + 1)) +
        24 * ((y : ℤ) * (3 * (y : ℤ) + 2) + (z : ℤ) * (3 * (z : ℤ) - 2)) + 19 =
        3 * (2 * (x : ℤ) + 1) ^ 2 + 36 * ((y : ℤ) + (z : ℤ)) ^ 2 + (6 * ((y : ℤ) - (z : ℤ)) + 4) ^ 2)]
    rw [hid, ← hsx, hyz_add, hyz_sub, ← ht_eq, ht_sq]
    linarith [hsumZ]
  have hz_term : ((z * (3 * z - 2) : ℕ) : ℤ) = (z : ℤ) * (3 * (z : ℤ) - 2) := by
    rcases z with _ | z'
    · simp
    · push_cast [Nat.cast_sub (by omega : 2 ≤ 3 * (z' + 1))]; rfl
  have hx_term : ((x * (x + 1) / 2 : ℕ) : ℤ) = (x : ℤ) * ((x : ℤ) + 1) / 2 := by
    exact_mod_cast rfl
  have heqZ : ((x * (x + 1) / 2 + y * (3 * y + 2) + z * (3 * z - 2) : ℕ) : ℤ) = (n : ℤ) := by
    push_cast [hx_term, hz_term]
    linarith [hmainZ]
  exact pos_of_witness n x y z (by exact_mod_cast heqZ)

private def checkFrom (n : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (x, y, z) :: rest =>
    (x * (x + 1) / 2 + y * (3 * y + 2) + z * (3 * z - 2) == n) && checkFrom (n + 1) rest

private lemma pos_of_checkFrom : ∀ {lo : ℕ} {l : List (ℕ × ℕ × ℕ)} {n : ℕ},
    checkFrom lo l = true → lo ≤ n → n < lo + l.length → 0 < a n
  | _, [], _, _, h1, h2 => by simp at h2; omega
  | lo, (x, y, z) :: rest, n, hok, h1, h2 => by
    simp only [checkFrom, Bool.and_eq_true, beq_iff_eq] at hok
    by_cases h : n = lo
    · subst h; exact pos_of_witness n x y z hok.1
    · exact pos_of_checkFrom hok.2 (by omega) (by simp at h2; omega)

private def ws0 : List (ℕ × ℕ × ℕ) := [
  (0,0,0), (0,0,1), (1,0,1), (2,0,0), (2,0,1), (0,1,0), (0,1,1), (1,1,1), (0,0,2), (1,0,2),
  (4,0,0), (2,0,2), (3,1,1), (0,1,2), (1,1,2), (4,1,0), (0,2,0), (0,2,1), (1,2,1), (2,2,0),
  (2,2,1), (0,0,3), (1,0,3), (3,2,1), (0,2,2), (1,2,2), (0,1,3), (1,1,3), (5,1,2), (2,1,3),
  (3,2,2), (4,0,3), (3,1,3), (0,3,0), (0,3,1), (1,3,1), (2,3,0), (0,2,3), (1,2,3), (3,3,0),
  (0,0,4), (0,3,2), (1,3,2), (2,0,4), (2,3,2), (0,1,4), (1,1,4), (3,3,2), (2,1,4), (5,3,1),
  (4,0,4), (3,1,4), (5,2,3), (8,2,1), (0,3,3), (1,3,3), (0,2,4), (0,4,1), (1,4,1), (2,2,4)
]
private lemma ok0 : checkFrom 0 ws0 = true := by decide
private lemma pos0 (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 60) : 0 < a n :=
  pos_of_checkFrom ok0 h1 (by simpa [ws0] using h2)
private def ws1 : List (ℕ × ℕ × ℕ) := [
  (2,4,1), (6,0,4), (3,2,4), (3,4,1), (0,4,2), (0,0,5), (1,0,5), (2,4,2), (2,0,5), (5,3,3),
  (0,1,5), (1,1,5), (5,4,1), (0,3,4), (1,3,4), (4,0,5), (2,3,4), (0,4,3), (1,4,3), (3,3,4),
  (2,4,3), (0,2,5), (1,2,5), (3,4,3), (2,2,5), (0,5,0), (0,5,1), (1,5,1), (2,5,0), (2,5,1),
  (8,3,3), (3,5,0), (3,5,1), (0,5,2), (1,5,2), (4,5,0), (0,0,6), (1,0,6), (0,3,5), (1,3,5),
  (5,5,0), (0,1,6), (1,1,6), (4,5,2), (2,1,6), (7,4,3), (0,5,3), (1,5,3), (4,3,5), (2,5,3),
  (9,0,5), (4,1,6), (0,2,6), (1,2,6), (6,5,2), (2,2,6), (4,5,3), (6,0,6), (3,2,6), (6,3,5)
]
private lemma ok1 : checkFrom 60 ws1 = true := by decide
private lemma pos1 (n : ℕ) (h1 : 60 ≤ n) (h2 : n < 120) : 0 < a n :=
  pos_of_checkFrom ok1 h1 (by simpa [ws1] using h2)
private def ws2 : List (ℕ × ℕ × ℕ) := [
  (0,6,0), (0,4,5), (1,4,5), (2,6,0), (2,4,5), (0,5,4), (1,5,4), (3,4,5), (0,6,2), (0,3,6),
  (1,3,6), (2,6,2), (2,3,6), (0,0,7), (1,0,7), (3,3,6), (2,0,7), (8,1,6), (0,1,7), (1,1,7),
  (5,5,4), (0,6,3), (1,6,3), (4,0,7), (2,6,3), (13,3,3), (6,5,4), (3,6,3), (4,1,7), (0,2,7),
  (0,5,5), (1,5,5), (0,4,6), (1,4,6), (6,0,7), (2,4,6), (3,5,5), (7,3,6), (3,4,6), (4,2,7),
  (0,6,4), (0,7,0), (0,7,1), (1,7,1), (2,7,0), (2,7,1), (0,3,7), (1,3,7), (3,7,1), (0,7,2),
  (1,7,2), (4,7,0), (2,7,2), (6,4,6), (8,1,7), (3,7,2), (0,0,8), (1,0,8), (7,5,5), (2,0,8)
]
private lemma ok2 : checkFrom 120 ws2 = true := by decide
private lemma pos2 (n : ℕ) (h1 : 120 ≤ n) (h2 : n < 180) : 0 < a n :=
  pos_of_checkFrom ok2 h1 (by simpa [ws2] using h2)
private def ws3 : List (ℕ × ℕ × ℕ) := [
  (7,4,6), (0,1,8), (0,7,3), (1,7,3), (2,1,8), (0,6,5), (1,6,5), (3,1,8), (2,6,5), (0,4,7),
  (1,4,7), (3,6,5), (0,2,8), (1,2,8), (7,3,7), (2,2,8), (5,1,8), (5,7,3), (3,2,8), (4,4,7),
  (5,6,5), (0,7,4), (1,7,4), (6,7,3), (2,7,4), (8,7,2), (6,6,5), (3,7,4), (0,8,0), (0,3,8),
  (1,3,8), (2,8,0), (2,3,8), (6,2,8), (3,8,0), (3,3,8), (0,6,6), (1,6,6), (0,5,7), (1,5,7),
  (7,2,8), (2,5,7), (3,6,6), (5,8,0), (3,5,7), (0,0,9), (0,7,5), (1,7,5), (2,0,9), (0,8,3),
  (0,1,9), (1,1,9), (0,4,8), (1,4,8), (9,4,7), (2,4,8), (3,1,9), (6,6,6), (3,4,8), (4,8,3)
]
private lemma ok3 : checkFrom 180 ws3 = true := by decide
private lemma pos3 (n : ℕ) (h1 : 180 ≤ n) (h2 : n < 240) : 0 < a n :=
  pos_of_checkFrom ok3 h1 (by simpa [ws3] using h2)
private def ws4 : List (ℕ × ℕ × ℕ) := [
  (4,1,9), (0,2,9), (1,2,9), (13,4,6), (2,2,9), (5,1,9), (6,0,9), (3,2,9), (0,8,4), (1,8,4),
  (6,8,3), (2,8,4), (8,6,6), (0,6,7), (1,6,7), (11,4,7), (2,6,7), (0,7,6), (0,3,9), (1,3,9),
  (2,7,6), (0,5,8), (0,9,1), (1,9,1), (2,5,8), (2,9,1), (8,1,9), (3,5,8), (3,9,1), (0,9,2),
  (1,9,2), (4,5,8), (2,9,2), (0,8,5), (1,8,5), (3,9,2), (2,8,5), (5,9,1), (6,7,6), (3,8,5),
  (0,0,10), (0,4,9), (0,9,3), (1,9,3), (2,4,9), (0,1,10), (1,1,10), (3,4,9), (2,1,10), (7,5,8),
  (4,0,10), (3,1,10), (4,9,3), (8,7,6), (0,7,7), (1,7,7), (0,2,10), (1,2,10), (8,9,1), (2,2,10)
]
private lemma ok4 : checkFrom 240 ws4 = true := by decide
private lemma pos4 (n : ℕ) (h1 : 240 ≤ n) (h2 : n < 300) : 0 < a n :=
  pos_of_checkFrom ok4 h1 (by simpa [ws4] using h2)
private def ws5 : List (ℕ × ℕ × ℕ) := [
  (3,7,7), (0,9,4), (1,9,4), (6,9,3), (0,8,6), (1,8,6), (4,2,10), (2,8,6), (7,0,10), (5,7,7),
  (0,5,9), (1,5,9), (10,7,6), (0,3,10), (1,3,10), (6,7,7), (2,3,10), (6,2,10), (8,9,3), (3,3,10),
  (0,10,0), (0,10,1), (1,10,1), (2,10,0), (2,10,1), (5,5,9), (0,9,5), (1,9,5), (0,10,2), (1,10,2),
  (4,10,0), (2,10,2), (3,9,5), (18,7,1), (3,10,2), (5,10,0), (0,4,10), (0,7,8), (1,7,8), (2,4,10),
  (2,7,8), (0,0,11), (1,0,11), (3,7,8), (2,0,11), (0,6,9), (0,1,11), (1,1,11), (2,6,9), (2,1,11),
  (15,1,9)
]
private lemma ok5 : checkFrom 300 ws5 = true := by decide
private lemma pos5 (n : ℕ) (h1 : 300 ≤ n) (h2 : n < 351) : 0 < a n :=
  pos_of_checkFrom ok5 h1 (by simpa [ws5] using h2)

/-- Open core (even `n ≥ 351`): some `k ≥ 1` with `36k^2 < 24n + 19` and `n ≤ k(3k - 2)`
makes `24n + 19 - 36k^2` a norm `r^2 + 3s^2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 351 ≤ n → n % 2 = 0 →
    ∃ k : ℕ, 1 ≤ k ∧ 36 * k ^ 2 < 24 * n + 19 ∧ n ≤ k * (3 * k - 2) ∧
      ∃ r s : ℕ, r ^ 2 + 3 * s ^ 2 = 24 * n + 19 - 36 * k ^ 2

/-- Open core (odd `n ≥ 351`): some `k ≥ 1` with `36k^2 < 24n + 19` and `n ≤ k(3k - 2)`
makes `24n + 19 - 36k^2` a norm `r^2 + 3s^2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 351 ≤ n → n % 2 = 1 →
    ∃ k : ℕ, 1 ≤ k ∧ 36 * k ^ 2 < 24 * n + 19 ∧ n ≤ k * (3 * k - 2) ∧
      ∃ r s : ℕ, r ^ 2 + 3 * s ^ 2 = 24 * n + 19 - 36 * k ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a254631_R1.H1 := by
  intro h1 h2 n
  by_cases hn : n < 351
  · by_cases h0 : n < 60
    · exact pos0 n (by omega) h0
    · by_cases h1 : n < 120
      · exact pos1 n (by omega) h1
      · by_cases h2 : n < 180
        · exact pos2 n (by omega) h2
        · by_cases h3 : n < 240
          · exact pos3 n (by omega) h3
          · by_cases h4 : n < 300
            · exact pos4 n (by omega) h4
            · exact pos5 n (by omega) hn
  · rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · obtain ⟨k, hk, hlow, hhi, r, s, hnorm⟩ := h1 n (by omega) he
      exact pos_of_norm hk hlow hhi hnorm
    · obtain ⟨k, hk, hlow, hhi, r, s, hnorm⟩ := h2 n (by omega) ho
      exact pos_of_norm hk hlow hhi hnorm

end OMA.R_oeis_a254631_R1_H1_R1
