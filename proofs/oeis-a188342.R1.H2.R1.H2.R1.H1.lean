import OMAReductions.R_oeis_a188342_R1_H2_R1_H2_R1

-- Credit: @Cameron-Lyons
-- The extended block construction follows a suggestion by @georgevenven
-- in the discussion of https://lefttosolve.com/p/oeis-a188342.

/-!
# Comparison sets for A188342 with 5 through 305 prime factors

For most sizes, the size of a witness relative to a prime interval with
one omission already suffices. For five sizes we need a lower bound valid
for *all* competitors D of the same size containing the given prime q.

Give r weight floor(r (1+1/r)^24). The primes below a weight threshold
minimize the product of weights among sets of their cardinality. We choose
that cardinality to be one less than the size of D, so the minimum applies
after erasing q. For q = 3, 5 or 7, its weight times q is at least 1204.
-/

namespace AbundantBlocks

open Finset

def P (S : Finset ℕ) := ∏ r ∈ S, r

def U (S : Finset ℕ) := ∏ r ∈ S, (r + 1)

def weight (r : ℕ) := r * (r+1)^24 / r^24

def W (S : Finset ℕ) := ∏ r ∈ S, weight r

def primesOnly (S : Finset ℕ) := ∀ r ∈ S, Nat.Prime r ∧ Odd r

lemma three_le {r : ℕ} (hr : r.Prime) (ho : Odd r) : 3 ≤ r := by
  have := hr.two_le
  rw [Nat.odd_iff] at ho
  omega

lemma base_le_weight {r : ℕ} (hr : 0 < r) : r ≤ weight r :=
  (Nat.le_div_iff_mul_le (pow_pos hr _)).mpr
    (Nat.mul_le_mul_left r (Nat.pow_le_pow_left (Nat.le_succ _) _))

lemma smallWeight {q : ℕ} (hp : q.Prime) (ho : Odd q) (hu : q < 8) :
    1204 ≤ q * weight q := by
  have hl := three_le hp ho
  rw [Nat.odd_iff] at ho
  have hx : q = 3 ∨ q = 5 ∨ q = 7 := by omega
  rcases hx with rfl | rfl | rfl <;> decide

def cheap (L : ℕ) : Finset ℕ :=
  (range L).filter fun r => 3 ≤ r ∧ r.Prime ∧ weight r < L

lemma cheapest {L : ℕ} {S : Finset ℕ} (hs : primesOnly S)
    (hc : (cheap L).card = S.card) : W (cheap L) ≤ W S := by
  have hm : ((cheap L) \ S).card = (S \ cheap L).card := by
    rw [card_sdiff, card_sdiff, hc, inter_comm]
  have hl : (∏ r ∈ (cheap L) \ S, weight r) ≤ ∏ r ∈ S \ cheap L, weight r := by
    calc
      _ ≤ ∏ _r ∈ (cheap L) \ S, L := by
        apply prod_le_prod'
        intro i hi
        exact (mem_filter.mp (mem_sdiff.mp hi).1).2.2.2.le
      _ = ∏ _r ∈ S \ cheap L, L := by rw [prod_const, prod_const, hm]
      _ ≤ _ := by
        apply prod_le_prod'
        intro i hi
        obtain ⟨hin,hout⟩ := mem_sdiff.mp hi
        obtain ⟨hp,ho⟩ := hs i hin
        by_contra! hb
        exact hout (mem_filter.mpr ⟨mem_range.mpr ((base_le_weight hp.pos).trans_lt hb),
          three_le hp ho, hp, hb⟩)
  unfold W
  rw [← prod_inter_mul_prod_sdiff (cheap L) S, ← prod_inter_mul_prod_sdiff S (cheap L),
    inter_comm S]
  exact Nat.mul_le_mul_left _ hl

lemma weights_le (S : Finset ℕ) : W S * (P S)^24 ≤ P S * (U S)^24 := by
  unfold W P U
  rw [← prod_pow, ← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_le_prod' (fun r _ => Nat.div_mul_le_self _ _)

lemma universal {L N n q : ℕ} (hc : (cheap L).card = n-1)
    (hb : 2^24 * N < 1204 * W (cheap L)) (hq : q.Prime) (ho : Odd q) (hu : q < 8)
    (D : Finset ℕ) (hd : D.card = n) (hp : primesOnly D) (hqD : q ∈ D) :
    N * (2 * P D)^24 < (q * P D) * (U D)^24 := by
  have he : W (cheap L) ≤ W (D.erase q) :=
    cheapest (fun r hr => hp r (mem_of_mem_erase hr)) (by rw [card_erase_of_mem hqD, hd, hc])
  have hl := hb.trans_le (Nat.mul_le_mul (smallWeight hq ho hu) he)
  have hw : weight q * W (D.erase q) = W D := mul_prod_erase D weight hqD
  rw [mul_assoc q, hw] at hl
  have hpos : 0 < P D := prod_pos (fun r hr => (hp r hr).1.pos)
  rw [mul_pow, ← mul_assoc, mul_comm N, mul_assoc q]
  refine (Nat.mul_lt_mul_of_pos_right hl (pow_pos hpos 24)).trans_le ?_
  rw [mul_assoc q]
  exact Nat.mul_le_mul_left _ (weights_le D)

/- A verified scan of prime intervals with at most two omissions. -/

-- The same factorial test as in my A260121 proof, https://lefttosolve.com/r/144448.
def isPrime (r : ℕ) : Bool :=
  if r ≤ 46 then decide r.Prime else (Nat.gcd r (Nat.factorial 46) == 1)

lemma isPrime_ok {r : ℕ} (hr : r < 2209) : isPrime r = true ↔ r.Prime := by
  unfold isPrime
  split
  · simp
  · rw [beq_iff_eq, ← Nat.coprime_iff_gcd_eq_one]
    constructor
    · intro h
      have hf := (Nat.coprime_factorial_iff (by omega : r ≠ 1)).mp h
      by_contra hn
      have hb := Nat.minFac_sq_le_self (by omega : 0 < r) hn
      exact (not_le.mpr hr) ((Nat.pow_le_pow_left hf 2).trans hb)
    · intro h
      exact h.coprime_iff_not_dvd.mpr fun hd => by have := h.dvd_factorial.mp hd; omega

def block (a x y k : ℕ) := (range k).filter fun r =>
  a ≤ r ∧ r ≠ x ∧ r ≠ y ∧ r.Prime

def scan (a x y : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0,1,1)
  | k+1 =>
    let v := scan a x y k
    if a ≤ k ∧ k ≠ x ∧ k ≠ y ∧ isPrime k = true then
      (v.1 + 1, v.2.1 * k, v.2.2 * (k + 1))
    else v

lemma scan_ok (a x y k : ℕ) (hk : k ≤ 2209) :
    scan a x y k = ((block a x y k).card, P (block a x y k), U (block a x y k)) := by
  unfold block P U
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan, ih (by omega), range_add_one, filter_insert]
    simp only [isPrime_ok (show k < 2209 by omega)]
    split
    · have hn : k ∉ (range k).filter (fun r => a ≤ r ∧ r ≠ x ∧ r ≠ y ∧ r.Prime) := by simp
      rw [card_insert_of_notMem hn, prod_insert hn, prod_insert hn]
      simp only [mul_comm]
    · rfl

def upto (L k : ℕ) := (range k).filter fun r => 3 ≤ r ∧ r.Prime ∧ weight r < L

def costs (L : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | k+1 =>
    let v := costs L k
    if 3 ≤ k ∧ isPrime k = true ∧ weight k < L then
      (v.1+1, v.2 * weight k)
    else v

lemma costs_ok (L k : ℕ) (hk : k ≤ 2209) :
    costs L k = ((upto L k).card, W (upto L k)) := by
  unfold upto W
  induction k with
  | zero => simp [costs]
  | succ k ih =>
    rw [costs, ih (by omega), range_add_one, filter_insert]
    simp only [isPrime_ok (show k < 2209 by omega)]
    split
    · have hn : k ∉ (range k).filter (fun r => 3 ≤ r ∧ r.Prime ∧ weight r < L) := by simp
      rw [card_insert_of_notMem hn, prod_insert hn, mul_comm]
    · rfl

def compareFor (n A B p : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → Odd q →
    A ≤ q * B ∨ 16 * A ≤ 9 * p * B ∨
    ∃ j : ℕ, ∀ D : Finset ℕ, D.card = n → primesOnly D → q ∈ D →
      A * (2 * P D)^j < (q * P D) * (U D)^j

def budget (n L A B p : ℕ) : Prop :=
  A ≤ 3 * B ∨ 16 * A ≤ 9 * p * B ∨
    (A ≤ 8 * B ∧ L ≤ 2209 ∧ (costs L L).1 = n-1 ∧
      2^24 * A < 1204 * (costs L L).2)

instance (n L A B p : ℕ) : Decidable (budget n L A B p) := by
  unfold budget
  infer_instance

lemma compare_ok {n L A B p : ℕ} (h : budget n L A B p) : compareFor n A B p := by
  intro q hp ho
  rcases h with h | h | ⟨h,hL,hc,hw⟩
  · exact Or.inl (h.trans (Nat.mul_le_mul_right B (three_le hp ho)))
  · exact Or.inr (Or.inl h)
  by_cases hu : q < 8
  · rw [costs_ok L L hL] at hc hw
    exact Or.inr (Or.inr ⟨24, universal (L := L) hc hw hp ho hu⟩)
  · exact Or.inl (h.trans (Nat.mul_le_mul_right B (by omega)))

lemma block_odd {a x y k : ℕ} (h : 3 ≤ a) : primesOnly (block a x y k) := by
  intro r hr
  obtain ⟨_,hl,_,_,hp⟩ := mem_filter.mp hr
  exact ⟨hp,hp.odd_of_ne_two (by omega)⟩

lemma block_interval {a h k : ℕ} {u v : ℕ}
    (hu : u ∈ block a h 0 k) (hv : v ∈ block a h 0 k) {r : ℕ}
    (hp : r.Prime) (hl : u < r) (hr : r < v) (hh : r ≠ h) : r ∈ block a h 0 k := by
  have hlo := (mem_filter.mp hu).2.1
  have hhi := mem_range.mp (mem_filter.mp hv).1
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hh, hp.ne_zero, hp⟩

lemma primitive {S : Finset ℕ} (hs : primesOnly S) {c : ℕ}
    (hc : ∀ q ∈ S, q ≤ c) (ha : 2 * P S < U S) (hb : U S * c ≤ 2 * P S * (c+1))
    (q : ℕ) (hq : q ∈ S) : U (S.erase q) ≤ 2 * P (S.erase q) := by
  have he : U S * q ≤ 2 * P S * (q+1) := by
    have hy := Nat.mul_le_mul_right (c-q) ha.le
    have hz := hc q hq
    rw [Nat.mul_sub, Nat.mul_sub] at hy
    have h1 := Nat.mul_le_mul_left (2 * P S) hz
    have h2 := Nat.mul_le_mul_left (U S) hz
    simp only [mul_add, mul_one] at hb ⊢
    omega
  have hu : (q+1) * U (S.erase q) = U S := mul_prod_erase S (fun r => r+1) hq
  have ht : q * P (S.erase q) = P S := mul_prod_erase S id hq
  rw [← hu, ← ht] at he
  have hpos := (hs q hq).1.pos
  apply (Nat.mul_le_mul_left_iff (show 0 < (q+1) * q by positivity)).mp
  convert he using 1 <;> ring

def result (n : ℕ) : Prop :=
  ∃ T : Finset ℕ, T.card = n ∧ primesOnly T ∧ 2 * P T < U T ∧
    (∀ q ∈ T, U (T.erase q) ≤ 2 * P (T.erase q)) ∧
    ∃ (S : Finset ℕ) (p h : ℕ), S.card = n ∧ p ∈ S ∧ (∀ r ∈ S, p ≤ r) ∧ 3 ≤ p ∧
      (∀ r ∈ S, Nat.Prime r) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ r : ℕ, Nat.Prime r → a < r → r < b → r ≠ h → r ∈ S) ∧
      2 * P S < U S ∧ compareFor n (P T) (P S) p

def check (n a b h p c x y L : ℕ) : Prop :=
  let s := scan a h 0 (b+1)
  let t := scan p x y (c+1)
  3 ≤ a ∧ a ≤ b ∧ b < 2209 ∧ a ≠ h ∧ isPrime a = true ∧
  3 ≤ p ∧ c < 2209 ∧ s.1 = n ∧ t.1 = n ∧ 2 * s.2.1 < s.2.2 ∧
  2 * t.2.1 < t.2.2 ∧ t.2.2 * c ≤ 2 * t.2.1 * (c+1) ∧
  budget n L t.2.1 s.2.1 a

instance (n a b h p c x y L : ℕ) : Decidable (check n a b h p c x y L) := by
  unfold check
  dsimp only
  infer_instance

lemma accept {n : ℕ} (a b h p c x y L : ℕ) (hc : check n a b h p c x y L) :
    result n := by
  let S := block a h 0 (b+1)
  let T := block p x y (c+1)
  obtain ⟨ha,hab,hb,hah,hpa,hp,hu,hs,ht,has,hat,he,hbgt⟩ := hc
  have es : scan a h 0 (b+1) = (S.card, P S, U S) := scan_ok _ _ _ _ hb
  have et : scan p x y (c+1) = (T.card, P T, U T) := scan_ok _ _ _ _ hu
  rw [es] at hs has
  rw [et] at ht hat he
  rw [es, et] at hbgt
  have hT : primesOnly T := block_odd hp
  have htq : ∀ q ∈ T, q ≤ c := fun q hq =>
    Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hq).1)
  refine ⟨T, ht, hT, hat, primitive hT htq hat he, S, a, h, hs, ?_, ?_, ha,
    ?_, ?_, has, compare_ok hbgt⟩
  · exact mem_filter.mpr ⟨mem_range.mpr (by omega), le_rfl, hah, by omega,
      (isPrime_ok (by omega)).mp hpa⟩
  · exact fun _ hr => (mem_filter.mp hr).2.1
  · exact fun _ hr => (mem_filter.mp hr).2.2.2.2
  · exact fun _ h₁ _ h₂ _ => block_interval h₁ h₂

set_option maxRecDepth 8700 in
def case5 : {n : ℕ // result n} :=
  ⟨5, accept 3 17 11 3 17 11 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case6 : {n : ℕ // result n} :=
  ⟨6, accept 3 19 7 3 19 7 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case7 : {n : ℕ // result n} :=
  ⟨7, accept 3 23 5 3 23 5 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case8 : {n : ℕ // result n} :=
  ⟨8, accept 3 29 5 3 31 5 13 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case9 : {n : ℕ // result n} :=
  ⟨9, accept 5 31 37 5 31 0 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case10 : {n : ℕ // result n} :=
  ⟨10, accept 5 41 23 5 41 23 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case11 : {n : ℕ // result n} :=
  ⟨11, accept 5 43 13 5 43 13 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case12 : {n : ℕ // result n} :=
  ⟨12, accept 5 47 11 5 47 11 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case13 : {n : ℕ // result n} :=
  ⟨13, accept 5 53 11 5 59 11 31 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case14 : {n : ℕ // result n} :=
  ⟨14, accept 5 59 11 5 61 13 17 90 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case15 : {n : ℕ // result n} :=
  ⟨15, accept 5 61 7 5 61 7 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case16 : {n : ℕ // result n} :=
  ⟨16, accept 5 67 7 5 71 7 31 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case17 : {n : ℕ // result n} :=
  ⟨17, accept 5 71 7 5 73 7 23 101 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case18 : {n : ℕ // result n} :=
  ⟨18, accept 7 79 53 7 79 53 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case19 : {n : ℕ // result n} :=
  ⟨19, accept 7 83 37 7 83 37 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case20 : {n : ℕ // result n} :=
  ⟨20, accept 7 89 23 7 89 23 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case21 : {n : ℕ // result n} :=
  ⟨21, accept 7 97 19 7 97 19 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case22 : {n : ℕ // result n} :=
  ⟨22, accept 7 101 17 7 101 17 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case23 : {n : ℕ // result n} :=
  ⟨23, accept 7 103 17 7 107 17 61 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case24 : {n : ℕ // result n} :=
  ⟨24, accept 7 107 13 7 107 13 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case25 : {n : ℕ // result n} :=
  ⟨25, accept 7 109 11 7 109 11 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case26 : {n : ℕ // result n} :=
  ⟨26, accept 7 113 11 7 127 11 73 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case27 : {n : ℕ // result n} :=
  ⟨27, accept 7 127 11 7 131 11 47 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case28 : {n : ℕ // result n} :=
  ⟨28, accept 7 131 11 7 137 11 31 157 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case29 : {n : ℕ // result n} :=
  ⟨29, accept 7 137 11 7 139 11 23 163 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case30 : {n : ℕ // result n} :=
  ⟨30, accept 7 139 11 7 149 13 17 165 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case31 : {n : ℕ // result n} :=
  ⟨31, accept 11 151 107 11 151 107 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case32 : {n : ℕ // result n} :=
  ⟨32, accept 11 157 67 11 157 67 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case33 : {n : ℕ // result n} :=
  ⟨33, accept 11 163 47 11 163 47 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case34 : {n : ℕ // result n} :=
  ⟨34, accept 11 167 37 11 167 37 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case35 : {n : ℕ // result n} :=
  ⟨35, accept 11 173 31 11 173 31 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case36 : {n : ℕ // result n} :=
  ⟨36, accept 11 179 29 11 179 29 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case37 : {n : ℕ // result n} :=
  ⟨37, accept 11 181 23 11 181 23 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case38 : {n : ℕ // result n} :=
  ⟨38, accept 11 191 23 11 193 23 131 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case39 : {n : ℕ // result n} :=
  ⟨39, accept 11 193 19 11 193 19 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case40 : {n : ℕ // result n} :=
  ⟨40, accept 11 197 17 11 197 17 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case41 : {n : ℕ // result n} :=
  ⟨41, accept 11 199 17 11 211 17 113 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case42 : {n : ℕ // result n} :=
  ⟨42, accept 11 211 17 11 223 17 73 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case43 : {n : ℕ // result n} :=
  ⟨43, accept 11 223 13 11 223 13 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case44 : {n : ℕ // result n} :=
  ⟨44, accept 11 227 13 11 229 13 199 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case45 : {n : ℕ // result n} :=
  ⟨45, accept 11 229 13 11 233 13 109 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case46 : {n : ℕ // result n} :=
  ⟨46, accept 13 239 223 13 239 223 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case47 : {n : ℕ // result n} :=
  ⟨47, accept 13 241 113 13 241 113 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case48 : {n : ℕ // result n} :=
  ⟨48, accept 13 251 79 13 251 79 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case49 : {n : ℕ // result n} :=
  ⟨49, accept 13 257 61 13 257 61 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case50 : {n : ℕ // result n} :=
  ⟨50, accept 13 263 53 13 263 53 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case51 : {n : ℕ // result n} :=
  ⟨51, accept 13 269 41 13 269 41 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case52 : {n : ℕ // result n} :=
  ⟨52, accept 13 271 37 13 271 37 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case53 : {n : ℕ // result n} :=
  ⟨53, accept 13 277 37 13 281 37 199 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case54 : {n : ℕ // result n} :=
  ⟨54, accept 13 281 29 13 281 29 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case55 : {n : ℕ // result n} :=
  ⟨55, accept 13 283 29 13 293 29 211 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case56 : {n : ℕ // result n} :=
  ⟨56, accept 13 293 29 13 307 29 113 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case57 : {n : ℕ // result n} :=
  ⟨57, accept 13 307 23 13 307 23 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case58 : {n : ℕ // result n} :=
  ⟨58, accept 13 311 23 13 313 23 167 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case59 : {n : ℕ // result n} :=
  ⟨59, accept 13 313 19 13 313 19 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case60 : {n : ℕ // result n} :=
  ⟨60, accept 13 317 19 13 331 19 283 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case61 : {n : ℕ // result n} :=
  ⟨61, accept 13 331 17 13 331 17 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case62 : {n : ℕ // result n} :=
  ⟨62, accept 13 337 17 13 347 17 277 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case63 : {n : ℕ // result n} :=
  ⟨63, accept 13 347 17 13 349 17 151 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case64 : {n : ℕ // result n} :=
  ⟨64, accept 13 349 17 13 353 17 103 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case65 : {n : ℕ // result n} :=
  ⟨65, accept 13 353 17 13 359 17 79 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case66 : {n : ℕ // result n} :=
  ⟨66, accept 13 359 17 13 367 17 61 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case67 : {n : ℕ // result n} :=
  ⟨67, accept 17 373 307 17 373 307 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case68 : {n : ℕ // result n} :=
  ⟨68, accept 17 379 167 17 379 167 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case69 : {n : ℕ // result n} :=
  ⟨69, accept 17 383 127 17 383 127 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case70 : {n : ℕ // result n} :=
  ⟨70, accept 17 389 89 17 389 89 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case71 : {n : ℕ // result n} :=
  ⟨71, accept 17 397 73 17 397 73 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case72 : {n : ℕ // result n} :=
  ⟨72, accept 17 401 67 17 401 67 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case73 : {n : ℕ // result n} :=
  ⟨73, accept 17 409 59 17 409 59 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case74 : {n : ℕ // result n} :=
  ⟨74, accept 17 419 53 17 419 53 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case75 : {n : ℕ // result n} :=
  ⟨75, accept 17 421 43 17 421 43 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case76 : {n : ℕ // result n} :=
  ⟨76, accept 17 431 41 17 431 41 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case77 : {n : ℕ // result n} :=
  ⟨77, accept 17 433 37 17 433 37 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case78 : {n : ℕ // result n} :=
  ⟨78, accept 17 439 37 17 443 37 271 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case79 : {n : ℕ // result n} :=
  ⟨79, accept 17 443 31 17 443 31 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case80 : {n : ℕ // result n} :=
  ⟨80, accept 17 449 29 17 449 29 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case81 : {n : ℕ // result n} :=
  ⟨81, accept 17 457 29 17 461 29 317 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case82 : {n : ℕ // result n} :=
  ⟨82, accept 17 461 29 17 463 29 181 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case83 : {n : ℕ // result n} :=
  ⟨83, accept 17 463 29 17 467 29 131 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case84 : {n : ℕ // result n} :=
  ⟨84, accept 17 467 23 17 467 23 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case85 : {n : ℕ // result n} :=
  ⟨85, accept 17 479 23 17 487 23 337 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case86 : {n : ℕ // result n} :=
  ⟨86, accept 17 487 23 17 491 23 199 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case87 : {n : ℕ // result n} :=
  ⟨87, accept 17 491 23 17 499 23 139 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case88 : {n : ℕ // result n} :=
  ⟨88, accept 17 499 19 17 499 19 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case89 : {n : ℕ // result n} :=
  ⟨89, accept 17 503 19 17 509 19 433 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case90 : {n : ℕ // result n} :=
  ⟨90, accept 17 509 19 17 521 19 233 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case91 : {n : ℕ // result n} :=
  ⟨91, accept 19 523 457 19 523 457 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case92 : {n : ℕ // result n} :=
  ⟨92, accept 19 541 251 19 541 251 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case93 : {n : ℕ // result n} :=
  ⟨93, accept 19 547 173 19 547 173 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case94 : {n : ℕ // result n} :=
  ⟨94, accept 19 557 131 19 557 131 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case95 : {n : ℕ // result n} :=
  ⟨95, accept 19 563 107 19 563 107 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case96 : {n : ℕ // result n} :=
  ⟨96, accept 19 569 89 19 569 89 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case97 : {n : ℕ // result n} :=
  ⟨97, accept 19 571 79 19 571 79 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case98 : {n : ℕ // result n} :=
  ⟨98, accept 19 577 71 19 577 71 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case99 : {n : ℕ // result n} :=
  ⟨99, accept 19 587 61 19 587 61 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case100 : {n : ℕ // result n} :=
  ⟨100, accept 19 593 59 19 593 59 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case101 : {n : ℕ // result n} :=
  ⟨101, accept 19 599 53 19 599 53 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case102 : {n : ℕ // result n} :=
  ⟨102, accept 19 601 47 19 601 47 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case103 : {n : ℕ // result n} :=
  ⟨103, accept 19 607 43 19 607 43 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case104 : {n : ℕ // result n} :=
  ⟨104, accept 19 613 41 19 613 41 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case105 : {n : ℕ // result n} :=
  ⟨105, accept 19 617 41 19 619 41 449 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case106 : {n : ℕ // result n} :=
  ⟨106, accept 19 619 37 19 619 37 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case107 : {n : ℕ // result n} :=
  ⟨107, accept 19 631 37 19 641 37 349 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case108 : {n : ℕ // result n} :=
  ⟨108, accept 19 641 37 19 643 37 223 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case109 : {n : ℕ // result n} :=
  ⟨109, accept 19 643 31 19 643 31 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case110 : {n : ℕ // result n} :=
  ⟨110, accept 19 647 29 19 647 29 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case111 : {n : ℕ // result n} :=
  ⟨111, accept 19 653 29 19 659 29 557 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case112 : {n : ℕ // result n} :=
  ⟨112, accept 19 659 29 19 661 29 293 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case113 : {n : ℕ // result n} :=
  ⟨113, accept 19 661 29 19 673 29 199 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case114 : {n : ℕ // result n} :=
  ⟨114, accept 19 673 29 19 677 29 157 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case115 : {n : ℕ // result n} :=
  ⟨115, accept 19 677 29 19 683 29 127 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case116 : {n : ℕ // result n} :=
  ⟨116, accept 19 683 23 19 683 23 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case117 : {n : ℕ // result n} :=
  ⟨117, accept 19 691 23 19 701 23 491 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case118 : {n : ℕ // result n} :=
  ⟨118, accept 19 701 23 19 709 23 283 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case119 : {n : ℕ // result n} :=
  ⟨119, accept 19 709 23 19 719 23 199 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case120 : {n : ℕ // result n} :=
  ⟨120, accept 19 719 23 19 727 23 157 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case121 : {n : ℕ // result n} :=
  ⟨121, accept 19 727 23 19 733 23 127 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case122 : {n : ℕ // result n} :=
  ⟨122, accept 23 739 631 23 739 631 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case123 : {n : ℕ // result n} :=
  ⟨123, accept 23 743 347 23 743 347 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case124 : {n : ℕ // result n} :=
  ⟨124, accept 23 751 233 23 751 233 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case125 : {n : ℕ // result n} :=
  ⟨125, accept 23 757 179 23 757 179 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case126 : {n : ℕ // result n} :=
  ⟨126, accept 23 761 149 23 761 149 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case127 : {n : ℕ // result n} :=
  ⟨127, accept 23 769 127 23 769 127 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case128 : {n : ℕ // result n} :=
  ⟨128, accept 23 773 107 23 773 107 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case129 : {n : ℕ // result n} :=
  ⟨129, accept 23 787 97 23 787 97 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case130 : {n : ℕ // result n} :=
  ⟨130, accept 23 797 83 23 797 83 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case131 : {n : ℕ // result n} :=
  ⟨131, accept 23 809 79 23 809 79 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case132 : {n : ℕ // result n} :=
  ⟨132, accept 23 811 71 23 811 71 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case133 : {n : ℕ // result n} :=
  ⟨133, accept 23 821 67 23 821 67 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case134 : {n : ℕ // result n} :=
  ⟨134, accept 23 823 59 23 823 59 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case135 : {n : ℕ // result n} :=
  ⟨135, accept 23 827 59 23 829 59 743 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case136 : {n : ℕ // result n} :=
  ⟨136, accept 23 829 53 23 829 53 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case137 : {n : ℕ // result n} :=
  ⟨137, accept 23 839 53 23 853 53 523 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case138 : {n : ℕ // result n} :=
  ⟨138, accept 23 853 47 23 853 47 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case139 : {n : ℕ // result n} :=
  ⟨139, accept 23 857 47 23 859 47 541 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case140 : {n : ℕ // result n} :=
  ⟨140, accept 23 859 43 23 859 43 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case141 : {n : ℕ // result n} :=
  ⟨141, accept 23 863 41 23 863 41 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case142 : {n : ℕ // result n} :=
  ⟨142, accept 23 877 41 23 881 41 443 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case143 : {n : ℕ // result n} :=
  ⟨143, accept 23 881 37 23 881 37 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case144 : {n : ℕ // result n} :=
  ⟨144, accept 23 883 37 23 887 37 509 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case145 : {n : ℕ // result n} :=
  ⟨145, accept 23 887 37 23 907 37 317 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case146 : {n : ℕ // result n} :=
  ⟨146, accept 23 907 37 23 911 37 239 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case147 : {n : ℕ // result n} :=
  ⟨147, accept 23 911 31 23 911 31 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case148 : {n : ℕ // result n} :=
  ⟨148, accept 23 919 31 23 929 31 773 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case149 : {n : ℕ // result n} :=
  ⟨149, accept 23 929 29 23 929 29 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case150 : {n : ℕ // result n} :=
  ⟨150, accept 23 937 29 23 941 29 787 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case151 : {n : ℕ // result n} :=
  ⟨151, accept 23 941 29 23 947 29 421 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case152 : {n : ℕ // result n} :=
  ⟨152, accept 23 947 29 23 953 29 293 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case153 : {n : ℕ // result n} :=
  ⟨153, accept 23 953 29 23 967 29 223 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case154 : {n : ℕ // result n} :=
  ⟨154, accept 23 967 29 23 971 29 181 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case155 : {n : ℕ // result n} :=
  ⟨155, accept 23 971 29 23 977 29 151 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case156 : {n : ℕ // result n} :=
  ⟨156, accept 23 977 29 23 983 29 131 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case157 : {n : ℕ // result n} :=
  ⟨157, accept 23 983 29 23 991 29 113 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case158 : {n : ℕ // result n} :=
  ⟨158, accept 29 997 541 29 997 541 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case159 : {n : ℕ // result n} :=
  ⟨159, accept 29 1009 349 29 1009 349 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case160 : {n : ℕ // result n} :=
  ⟨160, accept 29 1013 263 29 1013 263 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case161 : {n : ℕ // result n} :=
  ⟨161, accept 29 1019 211 29 1019 211 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case162 : {n : ℕ // result n} :=
  ⟨162, accept 29 1021 173 29 1021 173 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case163 : {n : ℕ // result n} :=
  ⟨163, accept 29 1031 149 29 1031 149 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case164 : {n : ℕ // result n} :=
  ⟨164, accept 29 1033 131 29 1033 131 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case165 : {n : ℕ // result n} :=
  ⟨165, accept 29 1039 127 29 1039 127 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case166 : {n : ℕ // result n} :=
  ⟨166, accept 29 1049 103 29 1049 103 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case167 : {n : ℕ // result n} :=
  ⟨167, accept 29 1051 97 29 1051 97 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case168 : {n : ℕ // result n} :=
  ⟨168, accept 29 1061 89 29 1061 89 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case169 : {n : ℕ // result n} :=
  ⟨169, accept 29 1063 83 29 1063 83 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case170 : {n : ℕ // result n} :=
  ⟨170, accept 29 1069 79 29 1069 79 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case171 : {n : ℕ // result n} :=
  ⟨171, accept 29 1087 71 29 1087 71 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case172 : {n : ℕ // result n} :=
  ⟨172, accept 29 1091 67 29 1091 67 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case173 : {n : ℕ // result n} :=
  ⟨173, accept 29 1093 67 29 1097 67 719 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case174 : {n : ℕ // result n} :=
  ⟨174, accept 29 1097 59 29 1097 59 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case175 : {n : ℕ // result n} :=
  ⟨175, accept 29 1103 59 29 1109 59 829 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case176 : {n : ℕ // result n} :=
  ⟨176, accept 29 1109 53 29 1109 53 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case177 : {n : ℕ // result n} :=
  ⟨177, accept 29 1117 53 29 1123 53 887 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case178 : {n : ℕ // result n} :=
  ⟨178, accept 29 1123 53 29 1129 53 491 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case179 : {n : ℕ // result n} :=
  ⟨179, accept 29 1129 47 29 1129 47 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case180 : {n : ℕ // result n} :=
  ⟨180, accept 29 1151 47 29 1153 47 709 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case181 : {n : ℕ // result n} :=
  ⟨181, accept 29 1153 43 29 1153 43 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case182 : {n : ℕ // result n} :=
  ⟨182, accept 29 1163 41 29 1163 41 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case183 : {n : ℕ // result n} :=
  ⟨183, accept 29 1171 41 29 1181 41 1069 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case184 : {n : ℕ // result n} :=
  ⟨184, accept 29 1181 41 29 1187 41 557 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case185 : {n : ℕ // result n} :=
  ⟨185, accept 29 1187 37 29 1187 37 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case186 : {n : ℕ // result n} :=
  ⟨186, accept 29 1193 37 29 1201 37 1123 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case187 : {n : ℕ // result n} :=
  ⟨187, accept 29 1201 37 29 1213 37 577 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case188 : {n : ℕ // result n} :=
  ⟨188, accept 29 1213 37 29 1217 37 389 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case189 : {n : ℕ // result n} :=
  ⟨189, accept 29 1217 37 29 1223 37 293 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case190 : {n : ℕ // result n} :=
  ⟨190, accept 29 1223 37 29 1229 37 233 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case191 : {n : ℕ // result n} :=
  ⟨191, accept 29 1229 37 29 1231 37 199 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case192 : {n : ℕ // result n} :=
  ⟨192, accept 29 1231 31 29 1231 31 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case193 : {n : ℕ // result n} :=
  ⟨193, accept 29 1237 31 29 1249 31 647 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case194 : {n : ℕ // result n} :=
  ⟨194, accept 31 1259 1031 31 1259 1031 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case195 : {n : ℕ // result n} :=
  ⟨195, accept 31 1277 569 31 1277 569 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case196 : {n : ℕ // result n} :=
  ⟨196, accept 31 1279 397 31 1279 397 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case197 : {n : ℕ // result n} :=
  ⟨197, accept 31 1283 307 31 1283 307 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case198 : {n : ℕ // result n} :=
  ⟨198, accept 31 1289 251 31 1289 251 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case199 : {n : ℕ // result n} :=
  ⟨199, accept 31 1291 211 31 1291 211 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case200 : {n : ℕ // result n} :=
  ⟨200, accept 31 1297 179 31 1297 179 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case201 : {n : ℕ // result n} :=
  ⟨201, accept 31 1301 157 31 1301 157 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case202 : {n : ℕ // result n} :=
  ⟨202, accept 31 1303 139 31 1303 139 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case203 : {n : ℕ // result n} :=
  ⟨203, accept 31 1307 127 31 1307 127 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case204 : {n : ℕ // result n} :=
  ⟨204, accept 31 1319 127 31 1321 127 1163 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case205 : {n : ℕ // result n} :=
  ⟨205, accept 31 1321 107 31 1321 107 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case206 : {n : ℕ // result n} :=
  ⟨206, accept 31 1327 101 31 1327 101 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case207 : {n : ℕ // result n} :=
  ⟨207, accept 31 1361 97 31 1361 97 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case208 : {n : ℕ // result n} :=
  ⟨208, accept 31 1367 89 31 1367 89 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case209 : {n : ℕ // result n} :=
  ⟨209, accept 31 1373 83 31 1373 83 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case210 : {n : ℕ // result n} :=
  ⟨210, accept 31 1381 79 31 1381 79 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case211 : {n : ℕ // result n} :=
  ⟨211, accept 31 1399 73 31 1399 73 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case212 : {n : ℕ // result n} :=
  ⟨212, accept 31 1409 71 31 1409 71 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case213 : {n : ℕ // result n} :=
  ⟨213, accept 31 1423 67 31 1423 67 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case214 : {n : ℕ // result n} :=
  ⟨214, accept 31 1427 67 31 1429 67 877 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case215 : {n : ℕ // result n} :=
  ⟨215, accept 31 1429 61 31 1429 61 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case216 : {n : ℕ // result n} :=
  ⟨216, accept 31 1433 59 31 1433 59 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case217 : {n : ℕ // result n} :=
  ⟨217, accept 31 1439 59 31 1447 59 797 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case218 : {n : ℕ // result n} :=
  ⟨218, accept 31 1447 53 31 1447 53 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case219 : {n : ℕ // result n} :=
  ⟨219, accept 31 1451 53 31 1453 53 1361 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case220 : {n : ℕ // result n} :=
  ⟨220, accept 31 1453 53 31 1459 53 701 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case221 : {n : ℕ // result n} :=
  ⟨221, accept 31 1459 53 31 1471 53 467 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case222 : {n : ℕ // result n} :=
  ⟨222, accept 31 1471 47 31 1471 47 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case223 : {n : ℕ // result n} :=
  ⟨223, accept 31 1481 47 31 1483 47 907 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case224 : {n : ℕ // result n} :=
  ⟨224, accept 31 1483 47 31 1487 47 563 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case225 : {n : ℕ // result n} :=
  ⟨225, accept 31 1487 43 31 1487 43 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case226 : {n : ℕ // result n} :=
  ⟨226, accept 31 1489 41 31 1489 41 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case227 : {n : ℕ // result n} :=
  ⟨227, accept 31 1493 41 31 1499 41 1327 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case228 : {n : ℕ // result n} :=
  ⟨228, accept 31 1499 41 31 1511 41 709 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case229 : {n : ℕ // result n} :=
  ⟨229, accept 31 1511 41 31 1523 41 479 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case230 : {n : ℕ // result n} :=
  ⟨230, accept 31 1523 37 31 1523 37 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case231 : {n : ℕ // result n} :=
  ⟨231, accept 31 1531 37 31 1543 37 1231 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case232 : {n : ℕ // result n} :=
  ⟨232, accept 31 1543 37 31 1549 37 683 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case233 : {n : ℕ // result n} :=
  ⟨233, accept 31 1549 37 31 1553 37 467 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case234 : {n : ℕ // result n} :=
  ⟨234, accept 31 1553 37 31 1559 37 359 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case235 : {n : ℕ // result n} :=
  ⟨235, accept 31 1559 37 31 1567 37 293 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case236 : {n : ℕ // result n} :=
  ⟨236, accept 31 1567 37 31 1571 37 241 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case237 : {n : ℕ // result n} :=
  ⟨237, accept 31 1571 37 31 1579 37 211 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case238 : {n : ℕ // result n} :=
  ⟨238, accept 37 1583 1187 37 1583 1187 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case239 : {n : ℕ // result n} :=
  ⟨239, accept 37 1597 683 37 1597 683 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case240 : {n : ℕ // result n} :=
  ⟨240, accept 37 1601 479 37 1601 479 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case241 : {n : ℕ // result n} :=
  ⟨241, accept 37 1607 373 37 1607 373 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case242 : {n : ℕ // result n} :=
  ⟨242, accept 37 1609 307 37 1609 307 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case243 : {n : ℕ // result n} :=
  ⟨243, accept 37 1613 257 37 1613 257 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case244 : {n : ℕ // result n} :=
  ⟨244, accept 37 1619 223 37 1619 223 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case245 : {n : ℕ // result n} :=
  ⟨245, accept 37 1621 193 37 1621 193 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case246 : {n : ℕ // result n} :=
  ⟨246, accept 37 1627 173 37 1627 173 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case247 : {n : ℕ // result n} :=
  ⟨247, accept 37 1637 157 37 1637 157 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case248 : {n : ℕ // result n} :=
  ⟨248, accept 37 1657 149 37 1657 149 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case249 : {n : ℕ // result n} :=
  ⟨249, accept 37 1663 131 37 1663 131 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case250 : {n : ℕ // result n} :=
  ⟨250, accept 37 1667 127 37 1667 127 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case251 : {n : ℕ // result n} :=
  ⟨251, accept 37 1669 113 37 1669 113 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case252 : {n : ℕ // result n} :=
  ⟨252, accept 37 1693 107 37 1693 107 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case253 : {n : ℕ // result n} :=
  ⟨253, accept 37 1697 101 37 1697 101 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case254 : {n : ℕ // result n} :=
  ⟨254, accept 37 1699 97 37 1699 97 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case255 : {n : ℕ // result n} :=
  ⟨255, accept 37 1709 89 37 1709 89 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case256 : {n : ℕ // result n} :=
  ⟨256, accept 37 1721 89 37 1723 89 1709 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case257 : {n : ℕ // result n} :=
  ⟨257, accept 37 1723 83 37 1723 83 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case258 : {n : ℕ // result n} :=
  ⟨258, accept 37 1733 79 37 1733 79 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case259 : {n : ℕ // result n} :=
  ⟨259, accept 37 1741 79 37 1747 79 1097 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case260 : {n : ℕ // result n} :=
  ⟨260, accept 37 1747 71 37 1747 71 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case261 : {n : ℕ // result n} :=
  ⟨261, accept 37 1753 71 37 1759 71 1553 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case262 : {n : ℕ // result n} :=
  ⟨262, accept 37 1759 67 37 1759 67 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case263 : {n : ℕ // result n} :=
  ⟨263, accept 37 1777 67 37 1783 67 1051 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case264 : {n : ℕ // result n} :=
  ⟨264, accept 37 1783 61 37 1783 61 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case265 : {n : ℕ // result n} :=
  ⟨265, accept 37 1787 59 37 1787 59 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case266 : {n : ℕ // result n} :=
  ⟨266, accept 37 1789 59 37 1801 59 1579 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case267 : {n : ℕ // result n} :=
  ⟨267, accept 37 1801 59 37 1811 59 839 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case268 : {n : ℕ // result n} :=
  ⟨268, accept 37 1811 59 37 1823 59 571 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case269 : {n : ℕ // result n} :=
  ⟨269, accept 37 1823 53 37 1823 53 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case270 : {n : ℕ // result n} :=
  ⟨270, accept 37 1831 53 37 1847 53 1051 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case271 : {n : ℕ // result n} :=
  ⟨271, accept 37 1847 53 37 1861 53 661 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case272 : {n : ℕ // result n} :=
  ⟨272, accept 37 1861 53 37 1867 53 491 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case273 : {n : ℕ // result n} :=
  ⟨273, accept 37 1867 47 37 1867 47 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case274 : {n : ℕ // result n} :=
  ⟨274, accept 37 1871 47 37 1873 47 1327 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case275 : {n : ℕ // result n} :=
  ⟨275, accept 37 1873 47 37 1877 47 787 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case276 : {n : ℕ // result n} :=
  ⟨276, accept 37 1877 47 37 1879 47 547 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case277 : {n : ℕ // result n} :=
  ⟨277, accept 37 1879 43 37 1879 43 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case278 : {n : ℕ // result n} :=
  ⟨278, accept 37 1889 43 37 1901 43 1069 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case279 : {n : ℕ // result n} :=
  ⟨279, accept 37 1901 41 37 1901 41 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case280 : {n : ℕ // result n} :=
  ⟨280, accept 37 1907 41 37 1913 41 1129 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case281 : {n : ℕ // result n} :=
  ⟨281, accept 37 1913 41 37 1931 41 709 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case282 : {n : ℕ // result n} :=
  ⟨282, accept 37 1931 41 37 1933 41 523 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case283 : {n : ℕ // result n} :=
  ⟨283, accept 37 1933 41 37 1949 41 409 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case284 : {n : ℕ // result n} :=
  ⟨284, accept 41 1951 1151 41 1951 1151 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case285 : {n : ℕ // result n} :=
  ⟨285, accept 41 1973 727 41 1973 727 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case286 : {n : ℕ // result n} :=
  ⟨286, accept 41 1979 541 41 1979 541 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case287 : {n : ℕ // result n} :=
  ⟨287, accept 41 1987 419 41 1987 419 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case288 : {n : ℕ // result n} :=
  ⟨288, accept 41 1993 347 41 1993 347 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case289 : {n : ℕ // result n} :=
  ⟨289, accept 41 1997 307 41 1997 307 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case290 : {n : ℕ // result n} :=
  ⟨290, accept 41 1999 257 41 1999 257 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case291 : {n : ℕ // result n} :=
  ⟨291, accept 41 2003 227 41 2003 227 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case292 : {n : ℕ // result n} :=
  ⟨292, accept 41 2011 211 41 2011 211 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case293 : {n : ℕ // result n} :=
  ⟨293, accept 41 2017 191 41 2017 191 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case294 : {n : ℕ // result n} :=
  ⟨294, accept 41 2027 173 41 2027 173 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case295 : {n : ℕ // result n} :=
  ⟨295, accept 41 2029 157 41 2029 157 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case296 : {n : ℕ // result n} :=
  ⟨296, accept 41 2039 149 41 2039 149 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case297 : {n : ℕ // result n} :=
  ⟨297, accept 41 2053 137 41 2053 137 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case298 : {n : ℕ // result n} :=
  ⟨298, accept 41 2063 131 41 2063 131 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case299 : {n : ℕ // result n} :=
  ⟨299, accept 41 2069 127 41 2069 127 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case300 : {n : ℕ // result n} :=
  ⟨300, accept 41 2081 127 41 2083 127 1039 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case301 : {n : ℕ // result n} :=
  ⟨301, accept 41 2083 109 41 2083 109 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case302 : {n : ℕ // result n} :=
  ⟨302, accept 41 2087 103 41 2087 103 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case303 : {n : ℕ // result n} :=
  ⟨303, accept 41 2089 101 41 2089 101 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case304 : {n : ℕ // result n} :=
  ⟨304, accept 41 2099 97 41 2099 97 0 0 (by decide +kernel)⟩

set_option maxRecDepth 8700 in
def case305 : {n : ℕ // result n} :=
  ⟨305, accept 41 2111 89 41 2111 89 0 0 (by decide +kernel)⟩

end AbundantBlocks

theorem OMA.solution : OMA.R_oeis_a188342_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu
  change AbundantBlocks.result n
  interval_cases n
  · exact AbundantBlocks.case5.property
  · exact AbundantBlocks.case6.property
  · exact AbundantBlocks.case7.property
  · exact AbundantBlocks.case8.property
  · exact AbundantBlocks.case9.property
  · exact AbundantBlocks.case10.property
  · exact AbundantBlocks.case11.property
  · exact AbundantBlocks.case12.property
  · exact AbundantBlocks.case13.property
  · exact AbundantBlocks.case14.property
  · exact AbundantBlocks.case15.property
  · exact AbundantBlocks.case16.property
  · exact AbundantBlocks.case17.property
  · exact AbundantBlocks.case18.property
  · exact AbundantBlocks.case19.property
  · exact AbundantBlocks.case20.property
  · exact AbundantBlocks.case21.property
  · exact AbundantBlocks.case22.property
  · exact AbundantBlocks.case23.property
  · exact AbundantBlocks.case24.property
  · exact AbundantBlocks.case25.property
  · exact AbundantBlocks.case26.property
  · exact AbundantBlocks.case27.property
  · exact AbundantBlocks.case28.property
  · exact AbundantBlocks.case29.property
  · exact AbundantBlocks.case30.property
  · exact AbundantBlocks.case31.property
  · exact AbundantBlocks.case32.property
  · exact AbundantBlocks.case33.property
  · exact AbundantBlocks.case34.property
  · exact AbundantBlocks.case35.property
  · exact AbundantBlocks.case36.property
  · exact AbundantBlocks.case37.property
  · exact AbundantBlocks.case38.property
  · exact AbundantBlocks.case39.property
  · exact AbundantBlocks.case40.property
  · exact AbundantBlocks.case41.property
  · exact AbundantBlocks.case42.property
  · exact AbundantBlocks.case43.property
  · exact AbundantBlocks.case44.property
  · exact AbundantBlocks.case45.property
  · exact AbundantBlocks.case46.property
  · exact AbundantBlocks.case47.property
  · exact AbundantBlocks.case48.property
  · exact AbundantBlocks.case49.property
  · exact AbundantBlocks.case50.property
  · exact AbundantBlocks.case51.property
  · exact AbundantBlocks.case52.property
  · exact AbundantBlocks.case53.property
  · exact AbundantBlocks.case54.property
  · exact AbundantBlocks.case55.property
  · exact AbundantBlocks.case56.property
  · exact AbundantBlocks.case57.property
  · exact AbundantBlocks.case58.property
  · exact AbundantBlocks.case59.property
  · exact AbundantBlocks.case60.property
  · exact AbundantBlocks.case61.property
  · exact AbundantBlocks.case62.property
  · exact AbundantBlocks.case63.property
  · exact AbundantBlocks.case64.property
  · exact AbundantBlocks.case65.property
  · exact AbundantBlocks.case66.property
  · exact AbundantBlocks.case67.property
  · exact AbundantBlocks.case68.property
  · exact AbundantBlocks.case69.property
  · exact AbundantBlocks.case70.property
  · exact AbundantBlocks.case71.property
  · exact AbundantBlocks.case72.property
  · exact AbundantBlocks.case73.property
  · exact AbundantBlocks.case74.property
  · exact AbundantBlocks.case75.property
  · exact AbundantBlocks.case76.property
  · exact AbundantBlocks.case77.property
  · exact AbundantBlocks.case78.property
  · exact AbundantBlocks.case79.property
  · exact AbundantBlocks.case80.property
  · exact AbundantBlocks.case81.property
  · exact AbundantBlocks.case82.property
  · exact AbundantBlocks.case83.property
  · exact AbundantBlocks.case84.property
  · exact AbundantBlocks.case85.property
  · exact AbundantBlocks.case86.property
  · exact AbundantBlocks.case87.property
  · exact AbundantBlocks.case88.property
  · exact AbundantBlocks.case89.property
  · exact AbundantBlocks.case90.property
  · exact AbundantBlocks.case91.property
  · exact AbundantBlocks.case92.property
  · exact AbundantBlocks.case93.property
  · exact AbundantBlocks.case94.property
  · exact AbundantBlocks.case95.property
  · exact AbundantBlocks.case96.property
  · exact AbundantBlocks.case97.property
  · exact AbundantBlocks.case98.property
  · exact AbundantBlocks.case99.property
  · exact AbundantBlocks.case100.property
  · exact AbundantBlocks.case101.property
  · exact AbundantBlocks.case102.property
  · exact AbundantBlocks.case103.property
  · exact AbundantBlocks.case104.property
  · exact AbundantBlocks.case105.property
  · exact AbundantBlocks.case106.property
  · exact AbundantBlocks.case107.property
  · exact AbundantBlocks.case108.property
  · exact AbundantBlocks.case109.property
  · exact AbundantBlocks.case110.property
  · exact AbundantBlocks.case111.property
  · exact AbundantBlocks.case112.property
  · exact AbundantBlocks.case113.property
  · exact AbundantBlocks.case114.property
  · exact AbundantBlocks.case115.property
  · exact AbundantBlocks.case116.property
  · exact AbundantBlocks.case117.property
  · exact AbundantBlocks.case118.property
  · exact AbundantBlocks.case119.property
  · exact AbundantBlocks.case120.property
  · exact AbundantBlocks.case121.property
  · exact AbundantBlocks.case122.property
  · exact AbundantBlocks.case123.property
  · exact AbundantBlocks.case124.property
  · exact AbundantBlocks.case125.property
  · exact AbundantBlocks.case126.property
  · exact AbundantBlocks.case127.property
  · exact AbundantBlocks.case128.property
  · exact AbundantBlocks.case129.property
  · exact AbundantBlocks.case130.property
  · exact AbundantBlocks.case131.property
  · exact AbundantBlocks.case132.property
  · exact AbundantBlocks.case133.property
  · exact AbundantBlocks.case134.property
  · exact AbundantBlocks.case135.property
  · exact AbundantBlocks.case136.property
  · exact AbundantBlocks.case137.property
  · exact AbundantBlocks.case138.property
  · exact AbundantBlocks.case139.property
  · exact AbundantBlocks.case140.property
  · exact AbundantBlocks.case141.property
  · exact AbundantBlocks.case142.property
  · exact AbundantBlocks.case143.property
  · exact AbundantBlocks.case144.property
  · exact AbundantBlocks.case145.property
  · exact AbundantBlocks.case146.property
  · exact AbundantBlocks.case147.property
  · exact AbundantBlocks.case148.property
  · exact AbundantBlocks.case149.property
  · exact AbundantBlocks.case150.property
  · exact AbundantBlocks.case151.property
  · exact AbundantBlocks.case152.property
  · exact AbundantBlocks.case153.property
  · exact AbundantBlocks.case154.property
  · exact AbundantBlocks.case155.property
  · exact AbundantBlocks.case156.property
  · exact AbundantBlocks.case157.property
  · exact AbundantBlocks.case158.property
  · exact AbundantBlocks.case159.property
  · exact AbundantBlocks.case160.property
  · exact AbundantBlocks.case161.property
  · exact AbundantBlocks.case162.property
  · exact AbundantBlocks.case163.property
  · exact AbundantBlocks.case164.property
  · exact AbundantBlocks.case165.property
  · exact AbundantBlocks.case166.property
  · exact AbundantBlocks.case167.property
  · exact AbundantBlocks.case168.property
  · exact AbundantBlocks.case169.property
  · exact AbundantBlocks.case170.property
  · exact AbundantBlocks.case171.property
  · exact AbundantBlocks.case172.property
  · exact AbundantBlocks.case173.property
  · exact AbundantBlocks.case174.property
  · exact AbundantBlocks.case175.property
  · exact AbundantBlocks.case176.property
  · exact AbundantBlocks.case177.property
  · exact AbundantBlocks.case178.property
  · exact AbundantBlocks.case179.property
  · exact AbundantBlocks.case180.property
  · exact AbundantBlocks.case181.property
  · exact AbundantBlocks.case182.property
  · exact AbundantBlocks.case183.property
  · exact AbundantBlocks.case184.property
  · exact AbundantBlocks.case185.property
  · exact AbundantBlocks.case186.property
  · exact AbundantBlocks.case187.property
  · exact AbundantBlocks.case188.property
  · exact AbundantBlocks.case189.property
  · exact AbundantBlocks.case190.property
  · exact AbundantBlocks.case191.property
  · exact AbundantBlocks.case192.property
  · exact AbundantBlocks.case193.property
  · exact AbundantBlocks.case194.property
  · exact AbundantBlocks.case195.property
  · exact AbundantBlocks.case196.property
  · exact AbundantBlocks.case197.property
  · exact AbundantBlocks.case198.property
  · exact AbundantBlocks.case199.property
  · exact AbundantBlocks.case200.property
  · exact AbundantBlocks.case201.property
  · exact AbundantBlocks.case202.property
  · exact AbundantBlocks.case203.property
  · exact AbundantBlocks.case204.property
  · exact AbundantBlocks.case205.property
  · exact AbundantBlocks.case206.property
  · exact AbundantBlocks.case207.property
  · exact AbundantBlocks.case208.property
  · exact AbundantBlocks.case209.property
  · exact AbundantBlocks.case210.property
  · exact AbundantBlocks.case211.property
  · exact AbundantBlocks.case212.property
  · exact AbundantBlocks.case213.property
  · exact AbundantBlocks.case214.property
  · exact AbundantBlocks.case215.property
  · exact AbundantBlocks.case216.property
  · exact AbundantBlocks.case217.property
  · exact AbundantBlocks.case218.property
  · exact AbundantBlocks.case219.property
  · exact AbundantBlocks.case220.property
  · exact AbundantBlocks.case221.property
  · exact AbundantBlocks.case222.property
  · exact AbundantBlocks.case223.property
  · exact AbundantBlocks.case224.property
  · exact AbundantBlocks.case225.property
  · exact AbundantBlocks.case226.property
  · exact AbundantBlocks.case227.property
  · exact AbundantBlocks.case228.property
  · exact AbundantBlocks.case229.property
  · exact AbundantBlocks.case230.property
  · exact AbundantBlocks.case231.property
  · exact AbundantBlocks.case232.property
  · exact AbundantBlocks.case233.property
  · exact AbundantBlocks.case234.property
  · exact AbundantBlocks.case235.property
  · exact AbundantBlocks.case236.property
  · exact AbundantBlocks.case237.property
  · exact AbundantBlocks.case238.property
  · exact AbundantBlocks.case239.property
  · exact AbundantBlocks.case240.property
  · exact AbundantBlocks.case241.property
  · exact AbundantBlocks.case242.property
  · exact AbundantBlocks.case243.property
  · exact AbundantBlocks.case244.property
  · exact AbundantBlocks.case245.property
  · exact AbundantBlocks.case246.property
  · exact AbundantBlocks.case247.property
  · exact AbundantBlocks.case248.property
  · exact AbundantBlocks.case249.property
  · exact AbundantBlocks.case250.property
  · exact AbundantBlocks.case251.property
  · exact AbundantBlocks.case252.property
  · exact AbundantBlocks.case253.property
  · exact AbundantBlocks.case254.property
  · exact AbundantBlocks.case255.property
  · exact AbundantBlocks.case256.property
  · exact AbundantBlocks.case257.property
  · exact AbundantBlocks.case258.property
  · exact AbundantBlocks.case259.property
  · exact AbundantBlocks.case260.property
  · exact AbundantBlocks.case261.property
  · exact AbundantBlocks.case262.property
  · exact AbundantBlocks.case263.property
  · exact AbundantBlocks.case264.property
  · exact AbundantBlocks.case265.property
  · exact AbundantBlocks.case266.property
  · exact AbundantBlocks.case267.property
  · exact AbundantBlocks.case268.property
  · exact AbundantBlocks.case269.property
  · exact AbundantBlocks.case270.property
  · exact AbundantBlocks.case271.property
  · exact AbundantBlocks.case272.property
  · exact AbundantBlocks.case273.property
  · exact AbundantBlocks.case274.property
  · exact AbundantBlocks.case275.property
  · exact AbundantBlocks.case276.property
  · exact AbundantBlocks.case277.property
  · exact AbundantBlocks.case278.property
  · exact AbundantBlocks.case279.property
  · exact AbundantBlocks.case280.property
  · exact AbundantBlocks.case281.property
  · exact AbundantBlocks.case282.property
  · exact AbundantBlocks.case283.property
  · exact AbundantBlocks.case284.property
  · exact AbundantBlocks.case285.property
  · exact AbundantBlocks.case286.property
  · exact AbundantBlocks.case287.property
  · exact AbundantBlocks.case288.property
  · exact AbundantBlocks.case289.property
  · exact AbundantBlocks.case290.property
  · exact AbundantBlocks.case291.property
  · exact AbundantBlocks.case292.property
  · exact AbundantBlocks.case293.property
  · exact AbundantBlocks.case294.property
  · exact AbundantBlocks.case295.property
  · exact AbundantBlocks.case296.property
  · exact AbundantBlocks.case297.property
  · exact AbundantBlocks.case298.property
  · exact AbundantBlocks.case299.property
  · exact AbundantBlocks.case300.property
  · exact AbundantBlocks.case301.property
  · exact AbundantBlocks.case302.property
  · exact AbundantBlocks.case303.property
  · exact AbundantBlocks.case304.property
  · exact AbundantBlocks.case305.property
