import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1
import Mathlib

/-!
# Grade three from `n = 8` on: the case `n = 8` is finite, and few points change alike at a slot

Reduction of Erdos504.erdos_504.variants.sendov.R1.H1.R2.H2.R1.H4.  Put B = C(n-2, 2) and
c = 2 C(n-1, 3) + B.  A counterexample has c + 1 points, and at each of the K = 2n-1 slots more than
B points have a sign change.

* H1 is the case n = 8 (86 points, K = 15).  It is finite.  The same bound is proved by a dual
  certificate tree for the sibling step R1.H1.R1.H2.R5.H3.R1.H1.R1.H1.
* H2 is the case 9 ≤ n.  It is open and conjectural.  Compared with the parent it has one more
  hypothesis: at each slot at most B words go from true to false, and at most B words go from false
  to true.  So the number of changes at a slot is between B + 1 and 2 B.
* Proved here: this hypothesis (lemma same_way, valid for each grade).  Two points that change at
  slot t in the same direction and have the same other changes cannot be joined, and there are
  C(n-2, r-1) possible sets of other changes.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1

def H1 : Prop :=
  ∀ (d : Fin 86 → Fin 86 → ℕ) (b : Fin 86 → ℕ → Bool),
    (∀ x y, x ≠ y → d x y < 2 * 15) →
    (∀ x y, x ≠ y → d y x + 15 = d x y ∨ d x y + 15 = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * 15 - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ 15 ∧ 2 ≤ v ∧ v ≤ 15 ∧ 2 ≤ w ∧ w ≤ 15) ∨
      (15 ≤ u ∧ u + 2 ≤ 2 * 15 ∧ 15 ≤ v ∧ v + 2 ≤ 2 * 15 ∧ 15 ≤ w ∧ w + 2 ≤ 2 * 15)) →
    (∀ x t, b x (t + 15) = !(b x t)) →
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
    (∀ x, ((Finset.range 15).filter (fun t => b x t ≠ b x (t + 1))).card = 3) →
    (∀ t < 15, 15 < (Finset.univ.filter (fun x => b x t ≠ b x (t + 1))).card) →
    False

def H2 : Prop :=
  ∀ {n K N : ℕ}, 9 ≤ n → K = 2 * n - 1 → N = 2 * (n - 1).choose 3 + (n - 2).choose 2 + 1 →
    ∀ (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool),
    (∀ x y, x ≠ y → d x y < 2 * K) →
    (∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * K - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ K ∧ 2 ≤ v ∧ v ≤ K ∧ 2 ≤ w ∧ w ≤ K) ∨
      (K ≤ u ∧ u + 2 ≤ 2 * K ∧ K ≤ v ∧ v + 2 ≤ 2 * K ∧ K ≤ w ∧ w + 2 ≤ 2 * K)) →
    (∀ x t, b x (t + K) = !(b x t)) →
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
    (∀ x, ((Finset.range K).filter (fun t => b x t ≠ b x (t + 1))).card = 3) →
    (∀ t < K, (n - 2).choose 2 < (Finset.univ.filter (fun x => b x t ≠ b x (t + 1))).card) →
    (∀ t < K, ∀ s : Bool, (Finset.univ.filter (fun x => b x t = s ∧ b x (t + 1) = !s)).card
      ≤ (n - 2).choose 2) →
    (∀ t < K, ∃ x y, b x t = true ∧ b x (t + 1) = false ∧ b y t = false ∧ b y (t + 1) = true ∧
      ∀ i ≤ n - 2, b y (t + 2 + 2 * i) = !(b x (t + 2 + 2 * i))) →
    False

open OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1 (still_window collide)

/-- At most `C(n-2, r-1)` points of grade `r` change at slot `t` from `s` to `!s`. -/
lemma same_way {n K N r : ℕ} (hn : 4 ≤ n) (hK : K = 2 * n - 1)
    (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
    (rev : ∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x)
    (anti : ∀ x t, b x (t + K) = !(b x t))
    (isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    (gr : ∀ x, ((Finset.range K).filter (fun t => b x t ≠ b x (t + 1))).card = r)
    (t : ℕ) (ht : t < K) (s : Bool) :
    (Finset.univ.filter (fun x => b x t = s ∧ b x (t + 1) = !s)).card ≤ (n - 2).choose (r - 1) := by
  let f : Fin N → Finset ℕ := fun x => (Finset.range (n - 2)).filter
      (fun i => b x (t + 2 + 2 * i) ≠ b x (t + 2 + 2 * (i + 1)))
  have key : (Finset.univ.filter (fun x => b x t = s ∧ b x (t + 1) = !s)).card
      ≤ ((Finset.range (n - 2)).powersetCard (r - 1)).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro x hx
      obtain ⟨h0, h1⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hne : b x t ≠ b x (t + 1) := by rw [h0, h1]; cases s <;> simp
      have hw := still_window hn hK (anti x) (isl x) t hne
      rw [gr x] at hw
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      simp only [f]
      omega
    · intro x hx y hy hf
      obtain ⟨x0, x1⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      obtain ⟨y0, y1⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      by_contra hne
      have ix := isl x t (by rw [x0, x1]; cases s <;> simp)
      have iy := isl y t (by rw [y0, y1]; cases s <;> simp)
      refine collide hn hK d b rev anti fit t ht x y hne (x0.trans y0.symm) (x1.trans y1.symm) ?_
      intro i
      induction i with
      | zero =>
        intro _
        rw [Nat.mul_zero, Nat.add_zero, ← ix, ← iy, x1, y1]
      | succ i ih =>
        intro hi
        have h := ih (by omega)
        have h2 : (b x (t + 2 + 2 * i) ≠ b x (t + 2 + 2 * (i + 1)) ↔
            b y (t + 2 + 2 * i) ≠ b y (t + 2 + 2 * (i + 1))) := by
          have h3 := Finset.ext_iff.mp hf i
          have hi' : i < n - 2 := by omega
          simpa only [f, Finset.mem_filter, Finset.mem_range, hi', true_and] using h3
        revert h h2
        cases b x (t + 2 + 2 * i) <;> cases b y (t + 2 + 2 * i) <;>
          cases b x (t + 2 + 2 * (i + 1)) <;> cases b y (t + 2 + 2 * (i + 1)) <;> simp
  rwa [Finset.card_powersetCard, Finset.card_range] at key

theorem main : H1 → H2 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1.H4 := by
  intro h1 h2 n K N hn hK hN d b bd rev tri anti isl fit gr heavy opp
  rcases Nat.eq_or_lt_of_le hn with h8 | h9
  · subst h8
    obtain rfl : N = 86 := by rw [hN]; decide
    obtain rfl : K = 15 := hK
    exact h1 d b bd rev tri anti isl fit gr heavy
  · exact h2 h9 hK hN d b bd rev tri anti isl fit gr heavy
      (fun t ht s => same_way (by omega) hK d b rev anti isl fit gr t ht s) opp

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1
