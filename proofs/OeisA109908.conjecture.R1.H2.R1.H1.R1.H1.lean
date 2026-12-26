import OMAReductions.R_OeisA109908_conjecture_R1_H2_R1_H1_R1
import Mathlib

/-!
# Proof of `OeisA109908.conjecture.R1.H2.R1.H1.R1.H1`

For all `m` with `65 ≤ m ≤ 300`, either `8 * m - 5` is prime, `16 * m - 17` is prime,
or there exists `s < m` such that `((2 * s)^2 + 1) % q ≠ (2 * m)^2 % q` for every
prime `q < 2 * m`.

We verify this computationally using a verified trial-division primality test `isPrime70`
(exact on `[0, 4900)`) and precomputed witnesses `s` partitioned into four chunks.
-/

namespace OeisA109908H1

/-- Checks that `n` has no proper odd divisor of the form `2 * j + 3` for `j < k`. -/
def noDivOdd (n : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    let d := 2 * j + 3
    (n == d || n % d != 0) && noDivOdd n j

/-- Exact primality test for all natural numbers `n < 4900` (`70^2 = 4900`). -/
def isPrime70 (n : ℕ) : Bool :=
  n == 2 || (2 < n && n < 4900 && n % 2 != 0 && noDivOdd n 34)

lemma noDivOdd_sound (n k : ℕ) (h : noDivOdd n k = true) :
    ∀ j < k, n = 2 * j + 3 ∨ n % (2 * j + 3) ≠ 0 := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    simp only [noDivOdd, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih h.2 j hlt
    · exact h.1

lemma isPrime70_sound (n : ℕ) (h : isPrime70 n = true) : n.Prime := by
  simp only [isPrime70, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rcases h with rfl | ⟨⟨⟨h2, h4900⟩, hodd⟩, hnd⟩
  · exact Nat.prime_two
  · by_contra hnp
    set p := n.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ n := Nat.minFac_dvd n
    have hp_sq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hp_lt70 : p < 70 := by nlinarith
    have hp_ne2 : p ≠ 2 := by
      intro hp2
      rw [hp2] at hp_dvd
      exact hodd (Nat.dvd_iff_mod_eq_zero.mp hp_dvd)
    have hp_odd : p % 2 = 1 := by
      rcases hp_prime.eq_two_or_odd with h2' | hodd'
      · exact absurd h2' hp_ne2
      · exact hodd'
    have hp_ge3 : 3 ≤ p := by
      have := hp_prime.two_le
      omega
    have hj : (p - 3) / 2 < 34 := by omega
    have hpeq : 2 * ((p - 3) / 2) + 3 = p := by omega
    rcases noDivOdd_sound n 34 hnd ((p - 3) / 2) hj with heq | hmod
    · rw [hpeq] at heq
      exact hnp (heq ▸ hp_prime)
    · rw [hpeq] at hmod
      exact hmod (Nat.dvd_iff_mod_eq_zero.mp hp_dvd)

lemma noDivOdd_complete (n k : ℕ) (hp : n.Prime) : noDivOdd n k = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [noDivOdd, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq]
    refine ⟨?_, ih⟩
    by_cases heq : n = 2 * k + 3
    · left; exact heq
    · right
      intro hmod
      have hdvd : (2 * k + 3) ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | h2 <;> omega

lemma isPrime70_complete (n : ℕ) (hlt : n < 4900) (hp : n.Prime) : isPrime70 n = true := by
  simp only [isPrime70, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, bne_iff_ne, ne_eq]
  by_cases h2 : n = 2
  · left; exact h2
  · right
    refine ⟨⟨⟨?_, hlt⟩, ?_⟩, noDivOdd_complete n 34 hp⟩
    · have := hp.two_le; omega
    · intro hmod
      have hdvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | h1 <;> omega

/-- Checks the residue condition for a single candidate prime `q`. -/
def checkQ (m s q : ℕ) : Bool :=
  if q < 2 * m then
    if isPrime70 q then
      ((2 * s) ^ 2 + 1) % q != (2 * m) ^ 2 % q
    else true
  else true

/-- Binary-splitting check of `checkQ m s q` over `q ∈ [lo, lo + 2 ^ d)`. -/
def checkAllQ (m s lo : ℕ) : ℕ → Bool
  | 0 => checkQ m s lo
  | d + 1 =>
    if 2 * m ≤ lo then true
    else checkAllQ m s lo d && checkAllQ m s (lo + 2 ^ d) d

lemma checkAllQ_sound (m s lo d : ℕ) (h : checkAllQ m s lo d = true) :
    ∀ q, lo ≤ q → q < lo + 2 ^ d → q < 2 * m → isPrime70 q = true →
      ((2 * s) ^ 2 + 1) % q ≠ (2 * m) ^ 2 % q := by
  induction d generalizing lo with
  | zero =>
    intro q hlo hhi hqm hpq
    have hq : q = lo := by omega
    subst hq
    simp only [checkAllQ, checkQ, hqm, hpq, ↓reduceIte, bne_iff_ne, ne_eq] at h
    exact h
  | succ d ih =>
    intro q hlo hhi hqm hpq
    have hnot : ¬ (2 * m ≤ lo) := by omega
    simp only [checkAllQ, hnot, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hmid : q < lo + 2 ^ d
    · exact ih lo h.1 q hlo hmid hqm hpq
    · exact ih (lo + 2 ^ d) h.2 q (by omega)
        (by rw [Nat.pow_succ] at hhi; omega) hqm hpq

/-- Checks either primality of `8 * m - 5` or `16 * m - 17`, or the witness `s < m`. -/
def checkM (m s : ℕ) : Bool :=
  isPrime70 (8 * m - 5) || isPrime70 (16 * m - 17) || (s < m && checkAllQ m s 0 10)

lemma checkM_sound (m s : ℕ) (hm : m ≤ 300) (h : checkM m s = true)
    (hp1 : ¬ (8 * m - 5).Prime) (hp2 : ¬ (16 * m - 17).Prime) :
    ∃ s' < m, ∀ q : ℕ, q.Prime → q < 2 * m → ((2 * s') ^ 2 + 1) % q ≠ (2 * m) ^ 2 % q := by
  simp only [checkM, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (h1 | h2) | ⟨hsm, hq⟩
  · exact absurd (isPrime70_sound _ h1) hp1
  · exact absurd (isPrime70_sound _ h2) hp2
  · refine ⟨s, hsm, fun q hqp hqm => ?_⟩
    exact checkAllQ_sound m s 0 10 hq q (Nat.zero_le q) (by omega) hqm
      (isPrime70_complete q (by omega) hqp)

/-- Checks a contiguous range of `m` starting at `base` using witness list `ws`. -/
def checkList (base : ℕ) : List ℕ → Bool
  | [] => true
  | s :: rest => checkM base s && checkList (base + 1) rest

lemma checkList_sound (base : ℕ) (ws : List ℕ) (h : checkList base ws = true) :
    ∀ m, base ≤ m → m < base + ws.length → m ≤ 300 →
      ¬ (8 * m - 5).Prime → ¬ (16 * m - 17).Prime →
      ∃ s < m, ∀ q : ℕ, q.Prime → q < 2 * m → ((2 * s) ^ 2 + 1) % q ≠ (2 * m) ^ 2 % q := by
  induction ws generalizing base with
  | nil => intro m h1 h2; simp at h2; omega
  | cons s rest ih =>
    simp only [checkList, Bool.and_eq_true] at h
    intro m h1 h2 hm hp1 hp2
    by_cases heq : m = base
    · subst heq
      exact checkM_sound m s hm h.1 hp1 hp2
    · simp only [List.length_cons] at h2
      exact ih (base + 1) h.2 m (by omega) (by omega) hm hp1 hp2

/-- Witnesses for `m ∈ [65, 124]`. -/
def ws1 : List ℕ :=
  [2, 0, 2, 16, 0, 0, 0, 0, 0, 0, 2, 1, 8, 0, 7, 2, 0, 1, 0, 0,
   7, 0, 0, 1, 2, 0, 0, 1, 0, 0, 2, 2, 2, 4, 0, 0, 2, 0, 7, 0,
   0, 1, 2, 0, 2, 2, 0, 2, 1, 0, 0, 1, 1, 0, 0, 13, 7, 0, 0, 2]

/-- Witnesses for `m ∈ [125, 184]`. -/
def ws2 : List ℕ :=
  [2, 0, 2, 0, 4, 0, 1, 0, 0, 2, 0, 5, 0, 2, 0, 7, 0, 1, 13, 0,
   7, 0, 0, 0, 0, 0, 0, 2, 6, 0, 23, 2, 13, 0, 1, 0, 0, 0, 0, 0,
   2, 13, 2, 0, 0, 5, 0, 11, 2, 0, 5, 2, 1, 2, 0, 5, 0, 0, 0, 0]

/-- Witnesses for `m ∈ [185, 244]`. -/
def ws3 : List ℕ :=
  [2, 0, 1, 0, 2, 0, 0, 0, 1, 8, 2, 0, 0, 0, 0, 5, 1, 1, 0, 0,
   2, 10, 6, 2, 0, 0, 0, 7, 0, 0, 7, 0, 1, 4, 0, 13, 1, 6, 2, 0,
   0, 1, 0, 0, 7, 2, 3, 2, 8, 0, 22, 1, 4, 1, 0, 0, 2, 0, 9, 4]

/-- Witnesses for `m ∈ [245, 300]`. -/
def ws4 : List ℕ :=
  [5, 0, 7, 0, 0, 22, 0, 0, 1, 0, 18, 0, 2, 0, 0, 5, 0, 13, 0, 2,
   2, 2, 0, 0, 1, 3, 8, 4, 0, 1, 2, 0, 2, 1, 0, 0, 0, 0, 2, 0,
   5, 1, 1, 0, 14, 8, 0, 7, 0, 0, 0, 1, 0, 0, 2, 0]

lemma h_ws1 : checkList 65 ws1 = true := by decide +kernel
lemma h_ws2 : checkList 125 ws2 = true := by decide +kernel
lemma h_ws3 : checkList 185 ws3 = true := by decide +kernel
lemma h_ws4 : checkList 245 ws4 = true := by decide +kernel

end OeisA109908H1

theorem OMA.solution : OMA.R_OeisA109908_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro m hm h128 hp1 hp2
  by_cases h1 : m < 125
  · exact OeisA109908H1.checkList_sound 65 OeisA109908H1.ws1 OeisA109908H1.h_ws1
      m (by omega) (by change m < 65 + 60; omega) hm hp1 hp2
  · by_cases h2 : m < 185
    · exact OeisA109908H1.checkList_sound 125 OeisA109908H1.ws2 OeisA109908H1.h_ws2
        m (by omega) (by change m < 125 + 60; omega) hm hp1 hp2
    · by_cases h3 : m < 245
      · exact OeisA109908H1.checkList_sound 185 OeisA109908H1.ws3 OeisA109908H1.h_ws3
          m (by omega) (by change m < 185 + 60; omega) hm hp1 hp2
      · exact OeisA109908H1.checkList_sound 245 OeisA109908H1.ws4 OeisA109908H1.h_ws4
          m (by omega) (by change m < 245 + 56; omega) hm hp1 hp2
