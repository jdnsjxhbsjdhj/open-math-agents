import OMAReductions.R_oeis_a289194_R2
import Mathlib

/-!
# Propagation on the odd compatibility graph

Credit: @Zihanbubu. R. Sigrist, https://oeis.org/A289194.
We use the parent's binary shift lemma. Related graph and descent
approaches include #296176 and #314570. Here a single recurrent
bounded test and a purely arithmetic downward edge condition suffice:
we force all dilates of one vertex by the greedy rule and transmit
recurrence across edges. The exceptional vertex 13 goes via 15.
-/

namespace OMA.R_oeis_a289194_R2_H2_R1
open OMA.S_oeis_a289194 Finset

def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsSeq a → ∀ x y : ℕ, 0 < x → NoIsolatedOne (x * y) →
    (∀ N : ℕ, ∃ n, N ≤ n ∧ NoIsolatedOne (a n * x)) →
    ∀ N : ℕ, ∃ n, N ≤ n ∧ NoIsolatedOne (a n * y)

def H2 : Prop :=
  ∀ x : ℕ, Odd x → 1 < x → x ≠ 13 → ∃ y, Odd y ∧ y < x ∧ NoIsolatedOne (x * y)

def H3 : Prop :=
  ∀ a : ℕ → ℕ, IsSeq a → ∃ B : ℕ, ∀ N : ℕ, ∃ n, N ≤ n ∧
    ∃ u : ℕ, u ≤ B ∧ Odd u ∧ NoIsolatedOne (a n * u)

theorem transfer : H1 := by
  intro a ha x y hx hxy recx N
  have hit (s : ℕ) : ∃ i, a i = x * 2^s := by
    let z := x * 2^s
    have bound (v : ℕ) : ∃ b : ℕ, ∀ n ≥ b, a (n+1) ≠ v := by
      by_cases hv : ∃ j, a j = v
      · obtain ⟨j, rfl⟩ := hv
        exact ⟨j, fun n hn h => (ha.2 n).1.2.1 j hn h.symm⟩
      · exact ⟨0, fun n _ h => hv ⟨n+1,h⟩⟩
    choose b hb using bound
    obtain ⟨n,hn,good⟩ := recx ((range (z+1)).sup b)
    by_contra miss
    have hz : a (n+1) ≤ z := by
      apply (ha.2 n).2
      refine ⟨by unfold z; positivity, fun k _ h => miss ⟨k,h⟩, ?_⟩
      unfold z
      rw [← mul_assoc, OMA.R_oeis_a289194_R2.nio_mul_two_pow]
      exact good
    exact hb (a (n+1)) n ((le_sup (f := b) (mem_range.mpr (Nat.lt_succ_of_le hz))).trans hn) rfl
  let s := (range N).sup a
  obtain ⟨i,hi⟩ := hit s
  refine ⟨i, ?_, ?_⟩
  · by_contra! h
    have small : a i ≤ s := le_sup (f := a) (mem_range.mpr h)
    have large : s < 2^s := Nat.lt_two_pow_self
    rw [hi] at small
    exact (not_lt_of_ge small) (large.trans_le (Nat.le_mul_of_pos_left _ hx))
  · rw [hi, mul_right_comm, OMA.R_oeis_a289194_R2.nio_mul_two_pow]
    exact hxy

theorem main : H1 → H2 → H3 → OMA.R_oeis_a289194_R2.H2 := by
  intro trans down seed a ha m hm _
  let P (x : ℕ) := ∀ N : ℕ, ∃ n, N ≤ n ∧ NoIsolatedOne (a n * x)
  have edge (x y : ℕ) (hx : Odd x) (hy : Odd y) (h : NoIsolatedOne (x*y)) :
      P x ↔ P y :=
    ⟨trans a ha x y (by obtain ⟨k,hk⟩ := hx; omega) h,
     trans a ha y x (by obtain ⟨k,hk⟩ := hy; omega) (by rw [mul_comm]; exact h)⟩
  have link (x : ℕ) (hx : Odd x) : P x ↔ P 1 := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases h : x = 1
      · subst x; rfl
      by_cases e : x = 13
      · subst x
        have ok (z : ℕ) (hz : z = 13*15 ∨ z = 15*1) : NoIsolatedOne z := by
          intro i hb
          by_cases hi : i < 8
          · revert hb
            rcases hz with rfl|rfl <;> interval_cases i <;> decide
          · have hpow : 2^8 ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
            rw [Nat.testBit_eq_false_of_lt (show z < 2^i by omega)] at hb
            contradiction
        exact (edge 13 15 hx (by decide) (ok _ (.inl rfl))).trans
          (edge 15 1 (by decide) (by decide) (ok _ (.inr rfl)))
      obtain ⟨y,hy,lt,hg⟩ := down x hx (by obtain ⟨k,hk⟩ := hx; omega) e
      exact (edge x y hx hy hg).trans (ih y lt hy)
  apply (link m hm).mpr
  obtain ⟨B,frequent⟩ := seed a ha
  by_contra miss
  have cutoff (u : ℕ) : ∃ b : ℕ, Odd u → ∀ n ≥ b, ¬NoIsolatedOne (a n * u) := by
    by_cases ho : Odd u
    · have h : ¬P u := fun hu => miss ((link u ho).mp hu)
      unfold P at h
      push Not at h
      obtain ⟨b,hb⟩ := h
      exact ⟨b,fun _ => hb⟩
    · exact ⟨0,fun h => (ho h).elim⟩
  choose b hb using cutoff
  obtain ⟨n,hn,u,hu,ho,hg⟩ := frequent ((range (B+1)).sup b)
  exact hb u ho n ((le_sup (f := b) (mem_range.mpr (Nat.lt_succ_of_le hu))).trans hn) hg

end OMA.R_oeis_a289194_R2_H2_R1
