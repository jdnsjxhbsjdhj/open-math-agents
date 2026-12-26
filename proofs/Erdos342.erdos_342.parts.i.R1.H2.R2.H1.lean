import OMAReductions.R_Erdos342_erdos_342_parts_i_R1_H2_R2

/-!
# Ulam terms up to 500

Intersect a bit set with a shifted reflection to find representations of each
integer as a sum. The kernel checks the resulting recurrence and phase bounds,
and strong induction identifies this finite set with the Ulam terms.
-/

open Erdos342 OMA.R_Erdos342_erdos_342_parts_i_R1

namespace OMA.Ulam500

/-- The candidate set, indexed by value, and its reflection about 250. -/
def front : ℕ :=
  0x20028000001080204a0005205004040040850002800109020000004020014200a50002802402020528000081204084004044a00842120422180501405295e

def back : ℕ :=
  0xf52940501403088409084200a44040042040902000029408080480280014a0085000804000000812100028001420400404014094000a40802100000028008

/-- Keep the smaller summand of each distinct pair adding to x. -/
def pairs (x : ℕ) : ℕ :=
  front &&& (back >>> (500 - x)) &&& (2 ^ ((x + 1) / 2) - 1)

abbrev Row (x : ℕ) : Prop :=
  back.testBit (500 - x) = front.testBit x ∧
  (2 < x → (front.testBit x = true ↔ (pairs x).isPowerOfTwo)) ∧
  (front.testBit x = true → x ≠ 2 →
    100000 * (40925 * x / 100000) + 21000 ≤ 40925 * x ∧
    40927 * x ≤ 100000 * (40925 * x / 100000) + 76000)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : (List.range 501).all (fun x => decide (Row x)) = true := by
  decide +kernel

theorem row {x : ℕ} (hx : x ≤ 500) : Row x := by
  exact of_decide_eq_true (List.all_eq_true.mp checked x (List.mem_range.mpr (by omega)))

theorem pairs_bit {x : ℕ} (hx : x ≤ 500) (y : ℕ) :
    (pairs x).testBit y = true ↔
      front.testBit y = true ∧ front.testBit (x - y) = true ∧ y < x - y := by
  simp only [pairs, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq]
  by_cases h : y < x - y
  · rw [show 500 - x + y = 500 - (x - y) by omega, (row (x := x - y) (by omega)).1]
    exact ⟨fun ⟨⟨hy, hz⟩, _⟩ => ⟨hy, hz, h⟩, fun ⟨hy, hz, _⟩ => ⟨⟨hy, hz⟩, by omega⟩⟩
  · have h' : ¬ y < (x + 1) / 2 := by omega
    simp [h, h']

/-- A set of witnesses encoded injectively by bit positions is a singleton
exactly when the encoding is a power of two. -/
theorem oneBit {α : Type} {P : α → Prop} {f : α → ℕ} {m : ℕ}
    (bits : ∀ y, m.testBit y = true ↔ ∃ p, P p ∧ f p = y)
    (inj : ∀ p q, P p → P q → f p = f q → p = q) :
    m.isPowerOfTwo ↔ ∃! p, P p := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨p, hp, he⟩ := (bits k).mp (by rw [hk, Nat.testBit_two_pow_self])
    refine ⟨p, hp, fun q hq => inj q p hq hp ?_⟩
    have h := (bits (f q)).mpr ⟨q, hq, rfl⟩
    rw [hk, Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact h.symm.trans he.symm
  · rintro ⟨p, hp, hu⟩
    refine ⟨f p, Nat.eq_of_testBit_eq fun y => ?_⟩
    rw [Bool.eq_iff_iff, bits, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [hu q hq]
    · exact fun h => ⟨p, hp, h⟩

theorem pairs_unique {a : ℕ → ℕ} (ha : IsUlamSequence a) {x n : ℕ}
    (hx : x ≤ 500) (hn : x ≤ a n) (prev : ∀ j, j < n → a j < x)
    (ih : ∀ y, y < x → (front.testBit y = true ↔ ∃ i, a i = y)) :
    (pairs x).isPowerOfTwo ↔ UniqueUlamSum a n x := by
  have inc := strictlyIncreasing ha
  unfold UniqueUlamSum
  apply oneBit (f := fun p : ℕ × ℕ => a p.1)
  · intro y
    rw [pairs_bit hx]
    constructor
    · rintro ⟨hy, hz, hlt⟩
      obtain ⟨i, hi⟩ := (ih y (by omega)).mp hy
      have hpos := inc.monotone (Nat.zero_le i)
      rw [ha.1] at hpos
      obtain ⟨j, hj⟩ := (ih (x - y) (by omega)).mp hz
      refine ⟨(i,j), ⟨inc.lt_iff_lt.mp ?_, inc.lt_iff_lt.mp ?_, ?_⟩, hi⟩ <;>
        dsimp <;> omega
    · rintro ⟨⟨i,j⟩, ⟨hij, hj, he⟩, hi⟩
      change i < j at hij
      change j < n at hj
      change x = a i + a j at he
      change a i = y at hi
      have hlt := inc hij
      have hjx := prev j hj
      exact ⟨(ih y (by omega)).mpr ⟨i, hi⟩,
        (ih (x-y) (by omega)).mpr ⟨j, by omega⟩, by omega⟩
  · intro p q hp hq he
    apply Prod.ext (inc.injective he)
    have hs := hp.2.2.symm.trans hq.2.2
    rw [he] at hs
    exact inc.injective (Nat.add_left_cancel hs)

/-- At the first index reaching x, the preceding terms are exactly the
terms below x. Minimality in the Ulam rule therefore decides membership. -/
theorem correct {a : ℕ → ℕ} (ha : IsUlamSequence a) (x : ℕ) (hx : x ≤ 500) :
    front.testBit x = true ↔ ∃ i, a i = x := by
  have inc := strictlyIncreasing ha
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hsmall : x ≤ 2
    · interval_cases x
      · constructor
        · intro h
          exact absurd h (by decide)
        · rintro ⟨i, hi⟩
          have h := inc.monotone (Nat.zero_le i)
          rw [ha.1, hi] at h
          omega
      · exact iff_of_true (by decide) ⟨0, ha.1⟩
      · exact iff_of_true (by decide) ⟨1, ha.2.1⟩
    have hex : ∃ j, x ≤ a j := ⟨x, inc.id_le x⟩
    let n := Nat.find hex
    have hn : x ≤ a n := Nat.find_spec hex
    have prev (j : ℕ) (hj : j < n) : a j < x :=
      Nat.lt_of_not_ge (Nat.find_min hex hj)
    have hn2 : 1 < n := inc.lt_iff_lt.mp (by rw [ha.2.1]; omega)
    have rule := ha.2.2 n hn2
    rw [(row hx).2.1 (by omega), pairs_unique ha hx hn prev (fun y hy => ih y hy (by omega))]
    constructor
    · intro hu
      exact ⟨n, le_antisymm (le_of_not_gt fun hlt =>
        rule.2.2 x (prev (n-1) (by omega)) hlt hu) hn⟩
    · rintro ⟨j, hj⟩
      have hnj : n ≤ j := le_of_not_gt fun h => (prev j h).ne hj
      have he : a n = x := le_antisymm ((inc.monotone hnj).trans_eq hj) hn
      rw [← he]
      exact rule.2.1

end OMA.Ulam500

open OMA.Ulam500

theorem OMA.solution : OMA.R_Erdos342_erdos_342_parts_i_R1_H2_R2.H1 := by
  intro a ha i hi hne
  have bit := (correct ha (a i) hi).mpr ⟨i, rfl⟩
  exact ⟨40925 * a i / 100000, (row hi).2.2 bit hne⟩
