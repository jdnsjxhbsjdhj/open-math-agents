import OMAReductions.R_oeis_a346298_R1
import Mathlib

/-!
# Testing a low candidate just after a fresh bit
Source: https://oeis.org/A346298
Credit: @huynd2210

We reuse the first-threshold lemmas of @BeiningWu (desk note 1391319).
The new criterion reads only the two half-sized triangles obtained by
taking every other entry. Old even-row matches and positive-depth zeros
are the two obstructions. We separate their time scales below.
-/

namespace OMA.R_oeis_a346298_R1_H2_R1
open OMA.S_oeis_a346298

private theorem xorRow_congr_prefix {a b : ℕ → ℕ} {n : ℕ}
    (h : ∀ j ≤ n, a j = b j) (r i : ℕ) (hi : i + r ≤ n) :
    xorRow a r i = xorRow b r i := by
  induction r generalizing i with
  | zero => exact h i (by omega)
  | succ r ih =>
    rw [xorRow, xorRow, ih i (by omega), ih (i + 1) (by omega)]

private theorem xorRow_bit_boundary {b : ℕ → ℕ} {n k : ℕ}
    (hold : ∀ j < n, (b j).testBit k = false) (hnew : (b n).testBit k = true)
    (r i : ℕ) (hle : i + r ≤ n) : (xorRow b r i).testBit k = decide (i + r = n) := by
  induction r generalizing i with
  | zero =>
    by_cases h : i = n
    · subst i
      simpa [xorRow] using hnew
    · simpa [xorRow, h] using hold i (by omega)
  | succ r ih =>
    rw [xorRow, Nat.testBit_xor, ih i (by omega), ih (i + 1) (by omega)]
    have hbefore : i + r ≠ n := by omega
    simp only [hbefore, decide_false, Bool.false_xor]
    rw [Nat.add_right_comm i 1 r, Nat.add_assoc]

/-- The first value at or above a power of two is that power of two. -/
theorem first_ge_two_pow {a : ℕ → ℕ} (ha : IsA346298 a) {k n : ℕ}
    (hold : ∀ j < n, a j < 2 ^ k) (hle : 2 ^ k ≤ a n) : a n = 2 ^ k := by
  refine le_antisymm ((ha n).2 ?_) hle
  refine ⟨fun j hj => Nat.ne_of_lt (hold j hj), ?_⟩
  let b := Function.update a n (2 ^ k)
  have hupdate {j : ℕ} (hj : j < n) : b j = a j := Function.update_of_ne (Nat.ne_of_lt hj) _ _
  have hbit (r i : ℕ) (h : i + r ≤ n) :
      (xorRow b r i).testBit k = decide (i + r = n) := by
    apply xorRow_bit_boundary (n := n) (k := k) _ _ r i h
    · intro j hj
      rw [hupdate hj]
      exact Nat.testBit_lt_two_pow (hold j hj)
    · simp [b, Nat.testBit_two_pow_self]
  change DistinctRows b n
  intro r i j hij hj
  by_cases hjEq : j + r = n
  · intro heq
    have flag := congrArg (fun v : ℕ => v.testBit k) heq
    rw [hbit r i (by omega), hbit r j hj] at flag
    simp [show i + r ≠ n by omega, hjEq] at flag
  · have prior : DistinctRows a (n - 1) := by
      simpa only [Function.update_eq_self] using (ha (n - 1)).1.2
    rw [xorRow_congr_prefix (b := a) (n := n - 1) (fun t ht => hupdate (by omega)) r i (by omega),
      xorRow_congr_prefix (b := a) (n := n - 1) (fun t ht => hupdate (by omega)) r j (by omega)]
    exact prior r i j hij (by omega)

/-- Every second row splits into the two triangles of the two parity classes. -/
theorem stride (b : ℕ → ℕ) (r i j : ℕ) :
    xorRow b (2*r) (i+2*j) = xorRow (fun t => b (i+2*t)) r j := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    rw [show 2*(r+1) = 2*r+1+1 by omega, xorRow, xorRow, xorRow, xorRow]
    rw [Nat.xor_assoc, ← Nat.xor_assoc (xorRow b (2*r) (i+2*j+1)),
      Nat.xor_self, Nat.zero_xor, ih, ← ih (j+1)]
    congr 2

private theorem low_bit (b : ℕ → ℕ) (k r i : ℕ)
    (h : ∀ t, i ≤ t → t ≤ i+r → (b t).testBit k = false) :
    (xorRow b r i).testBit k = false := by
  induction r generalizing i with
  | zero => exact h i le_rfl le_rfl
  | succ r ih =>
    rw [xorRow, Nat.testBit_xor, ih i (by intros; apply h <;> omega),
      ih (i+1) (by intros; apply h <;> omega)]
    rfl

theorem odd_top (b : ℕ → ℕ) (k p : ℕ)
    (lo : ∀ j < p, (b j).testBit k = false) (hi : (b p).testBit k = true)
    (last : (b (p+1)).testBit k = false)
    (r j : ℕ) (hj : j + (2*r+1) = p+1) :
    (xorRow b (2*r+1) j).testBit k = true := by
  rw [xorRow, Nat.testBit_xor, xorRow_bit_boundary lo hi (2*r) j (by omega),
    decide_eq_true (by omega : j + 2*r = p)]
  have he : xorRow b (2*r) (j+1) = xorRow (fun t => b (j+1+2*t)) r 0 :=
    stride b r (j+1) 0
  rw [he, low_bit _ k r 0]
  · rfl
  · intro t _ ht
    by_cases h : t = r
    · rw [show j+1+2*t = p+1 by omega]; exact last
    · exact lo _ (by omega)



/-- For an insertion immediately following a fresh high bit, equalities in odd
rows are exactly zeros at the new edge of the next even row. -/
theorem insertion_iff (b : ℕ → ℕ) (k p : ℕ)
    (lo : ∀ j < p, (b j).testBit k = false) (hi : (b p).testBit k = true)
    (last : (b (p+1)).testBit k = false) (hold : DistinctRows b p) :
    DistinctRows b (p+1) ↔
      (∀ r j : ℕ, j+2*(r+1) = p+1 → xorRow b (2*(r+1)) j ≠ 0) ∧
      (∀ r i j : ℕ, i < j → j+2*r = p+1 → xorRow b (2*r) i ≠ xorRow b (2*r) j) := by
  constructor
  · intro h
    refine ⟨?_, fun r i j hij hj => h _ i j hij (Nat.le_of_eq hj)⟩
    intro r j hj hz
    rw [show 2*(r+1) = 2*r+1+1 by omega, xorRow] at hz
    apply h (2*r+1) j (j+1) (by omega) (by omega)
    have h' := congrArg (fun x => x ^^^ xorRow b (2*r+1) (j+1)) hz
    simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] using h'
  · rintro ⟨hz,he⟩ r i j hij hj
    by_cases h : j+r ≤ p
    · exact hold r i j hij h
    obtain ⟨d,hd⟩ | ⟨d,hd⟩ : (∃ d, r = d+d) ∨ (∃ d, r = 2*d+1) := by
      by_cases h : r % 2 = 0
      · exact Or.inl ⟨r/2,by omega⟩
      · exact Or.inr ⟨r/2,by omega⟩
    · rw [show r = 2*d by omega]
      exact he d i j hij (by omega)
    · subst r
      intro eq
      by_cases hi' : i+(2*d+1) = p
      · have hji : j = i+1 := by omega
        apply hz d i (by omega)
        rw [show 2*(d+1) = 2*d+1+1 by omega, xorRow, ← hji, eq, Nat.xor_self]
      · have hbit := congrArg (fun x : ℕ => x.testBit k) eq
        rw [odd_top b k p lo hi last d j (by omega),
          low_bit b k _ i (fun t _ ht => lo _ (by omega))] at hbit
        contradiction



private lemma escape (a : ℕ → ℕ) (ha : IsA346298 a) (m : ℕ) :
    ∃ N, ∀ n ≥ N, m < a n := by
  have aux (t : ℕ) : ∃ N, ∀ n ≥ N, a n ≠ t := by
    by_cases h : ∃ i, a i = t
    · obtain ⟨i,rfl⟩ := h
      exact ⟨i+1, fun n hn => ((ha n).1.1 i hn).symm⟩
    · exact ⟨0,fun n _ eq => h ⟨n,eq⟩⟩
  induction m with
  | zero =>
    obtain ⟨N,hN⟩ := aux 0
    exact ⟨N,fun n hn => Nat.pos_of_ne_zero (hN n hn)⟩
  | succ m ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨L,hL⟩ := aux (m+1)
    refine ⟨max N L, fun n hn => ?_⟩
    have := hN n (by omega)
    have := hL n (by omega)
    omega

private lemma fresh_exists (a : ℕ → ℕ) (ha : IsA346298 a) (k : ℕ) :
    ∃ p, a p = 2^k ∧ ∀ j < p, a j < 2^k := by
  obtain ⟨N,hN⟩ := escape a ha (2^k)
  have hex : ∃ n, 2^k ≤ a n := ⟨N,Nat.le_of_lt (hN N le_rfl)⟩
  have low : ∀ i < Nat.find hex, a i < 2^k :=
    fun i hi => Nat.lt_of_not_ge (Nat.find_min hex hi)
  exact ⟨_, first_ge_two_pow ha low (Nat.find_spec hex), low⟩

private lemma late (a : ℕ → ℕ) (N : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ p : ℕ, a p = 2^k → N ≤ p := by
  induction N with
  | zero => exact ⟨0,fun _ _ _ _ => Nat.zero_le _⟩
  | succ N ih =>
    obtain ⟨K,hK⟩ := ih
    refine ⟨max K (a N),fun k hk p hp => ?_⟩
    have h := hK k (by omega) p hp
    have hlt : k < 2^k := Nat.lt_two_pow_self
    by_cases he : p = N
    · subst p; omega
    · omega



/-- The test at the new edge of the half triangle needs no other entries
from the opposite parity. -/
theorem half_edge (a : ℕ → ℕ) (n m r j : ℕ) (hj : j+2*r = n) :
    xorRow (Function.update a n m) (2*r) j =
      xorRow (fun t => if t = r then m else a (j+2*t)) r 0 := by
  have E := stride (Function.update a n m) r j 0
  simp only [Nat.mul_zero, Nat.add_zero] at E
  rw [E]
  apply xorRow_congr_prefix (n := r) _ _ _ (by omega)
  intro t _
  by_cases h : t = r
  · simp [h, hj]
  · simp [h, Function.update_of_ne (by omega : j+2*t ≠ n)]

/-- Eventually a fixed low value can only produce a positive-depth zero
at the edge of a half triangle if the value has already appeared. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA346298 a → ∀ m : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ p : ℕ,
    a p = 2^k → (∀ i < p, a i < 2^k) →
    ∀ r j : ℕ, 0 < r → j + 2*r = p+1 →
      xorRow (fun t => if t = r then m else a (j+2*t)) r 0 = 0 →
      ∃ i ≤ p, a i = m

/-- At arbitrarily high fresh bits, a match to an old cell at positive
depth in either half triangle requires a previously used candidate. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA346298 a → ∀ m K : ℕ, ∃ k ≥ K, ∃ p : ℕ,
    a p = 2^k ∧ (∀ i < p, a i < 2^k) ∧
    ∀ r i j : ℕ, 0 < r → i < j → j + 2*r = p+1 →
      xorRow (fun t => a (i+2*t)) r 0 =
        xorRow (fun t => if t = r then m else a (j+2*t)) r 0 →
      ∃ l ≤ p, a l = m



theorem main : H1 → H2 → OMA.R_oeis_a346298_R1.H2 := by
  intro zeros pairs a ha m
  by_contra absent
  obtain ⟨N,hN⟩ := escape a ha m
  obtain ⟨L,hL⟩ := late a N
  obtain ⟨K,hK⟩ := zeros a ha m
  obtain ⟨k,hk,p,hp,hlo,hmatch⟩ := pairs a ha m (max (max K L) m)
  have hm : m < 2^k := lt_of_le_of_lt (by omega : m ≤ k) (Nat.lt_two_pow_self (n := k))
  let b := Function.update a (p+1) m
  have before (i : ℕ) (hi : i ≤ p) : b i = a i :=
    Function.update_of_ne (by omega : i ≠ p+1) _ _
  have small : ∀ i < p, (b i).testBit k = false := by
    intro i hi
    rw [before i (Nat.le_of_lt hi)]
    exact Nat.testBit_lt_two_pow (hlo i hi)
  have top : (b p).testBit k = true := by
    rw [before p le_rfl, hp, Nat.testBit_two_pow_self]
  have low : (b (p+1)).testBit k = false := by
    simp only [b, Function.update_self]
    exact Nat.testBit_lt_two_pow hm
  have old (r i : ℕ) (h : i+r ≤ p) : xorRow b r i = xorRow a r i :=
    xorRow_congr_prefix before r i h
  have prior : DistinctRows b p := by
    have hp' : DistinctRows a p := by simpa only [Function.update_eq_self] using (ha p).1.2
    intro r i j hij hj
    rw [old r i (by omega), old r j hj]
    exact hp' r i j hij hj
  have ok : DistinctRows b (p+1) := by
    apply (insertion_iff b k p small top low prior).mpr
    constructor
    · intro r j hj hz
      rw [show b = Function.update a (p+1) m from rfl, half_edge a _ _ _ _ hj] at hz
      obtain ⟨i,_,hi⟩ := hK k (by omega) p hp hlo (r+1) j (by omega) hj hz
      exact absent ⟨i,hi⟩
    · intro r i j hij hj eq
      rw [old (2*r) i (by omega), show b = Function.update a (p+1) m from rfl,
        half_edge a _ _ _ _ hj] at eq
      by_cases hr : r = 0
      · subst r
        exact absent ⟨i,by simpa [xorRow] using eq⟩
      have hs : xorRow a (2*r) i = xorRow (fun t => a (i+2*t)) r 0 := stride a r i 0
      rw [hs] at eq
      obtain ⟨l,_,hl⟩ := hmatch r i j (by omega) hij hj eq
      exact absent ⟨l,hl⟩
  have big := hN (p+1) (Nat.le_succ_of_le (hL k (by omega) p hp))
  exact big.not_ge ((ha (p+1)).2 ⟨fun i _ h => absent ⟨i,h⟩,ok⟩)

theorem necessary : OMA.R_oeis_a346298_R1.H2 → H1 ∧ H2 := by
  intro onto
  constructor
  · intro a ha m
    obtain ⟨i,hi⟩ := onto a ha m
    obtain ⟨K,hK⟩ := late a i
    exact ⟨K,fun k hk p hp _ _ _ _ _ _ => ⟨i,hK k hk p hp,hi⟩⟩
  · intro a ha m K
    obtain ⟨i,hi⟩ := onto a ha m
    obtain ⟨L,hL⟩ := late a i
    obtain ⟨p,hp,hlo⟩ := fresh_exists a ha (max K L)
    exact ⟨max K L,le_max_left _ _,p,hp,hlo,
      fun _ _ _ _ _ _ _ => ⟨i,hL _ (le_max_right _ _) p hp,hi⟩⟩



end OMA.R_oeis_a346298_R1_H2_R1
