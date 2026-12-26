import OMAStatements.S_oeis_a276463
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a276463_R2
open Finset OMA.S_oeis_a276463

/- The children of a positive decimal prefix q are the ten numbers 10q through 10q+9.
   S counts visits to these children, and Q counts ordered pairs of visits to the same
   child (including the diagonal). The threshold 9 comes from deleting one child.
   We only need an unbounded excess of S² over 9Q relative to S, along a subsequence. -/

/-- Recurrence of the nine nonzero single digits. -/
def H1 : Prop :=
  ∀ q : ℕ, 0 < q → q < 10 → ∀ B : ℕ, ∃ N : ℕ,
    B < ((range N).filter fun i => A276457 i = q).card

/-- Prefix transfer. Visits to q are bounded by a quadratic in visits to its entire
    child block, with a prefix-dependent additive constant. -/
def H2 : Prop :=
  let F := fun N x : ℕ => ((range N).filter fun i => A276457 i = x).card
  ∀ q : ℕ, 0 < q → ∃ K : ℕ, ∀ N : ℕ,
    F N q ≤ K + (∑ x ∈ Ico (10*q) (10*q+10), F N x)^2

/-- For each slope B, at arbitrarily large times the deficit S² - 9Q is at least
    B*S up to a fixed additive error. Bounded blocks satisfy this automatically. -/
def H3 : Prop :=
  let F := fun N x : ℕ => ((range N).filter fun i => A276457 i = x).card
  ∀ q : ℕ, 0 < q → ∀ B : ℕ, ∃ K : ℕ, ∀ n : ℕ, ∃ N ≥ n,
    let D := Ico (10*q) (10*q+10)
    let S := ∑ x ∈ D, F N x
    let Q := ∑ x ∈ D, (F N x)^2
    9*Q + B*S ≤ S^2 + K

/-- Quantitative deletion bound. A light bin forces many collisions in the other nine. -/
lemma deletion (D : Finset ℕ) (hd : D.card = 10) (f : ℕ → ℕ) (x B : ℕ)
    (hx : x ∈ D) (hb : f x ≤ B) :
    (∑ y ∈ D, f y)^2 ≤ 9 * (∑ y ∈ D, (f y)^2) + 2*B*(∑ y ∈ D, f y) := by
  have hc : (D.erase x).card = 9 := by rw [card_erase_of_mem hx, hd]
  have h : (∑ y ∈ D.erase x, f y)^2 ≤
      (D.erase x).card * (∑ y ∈ D.erase x, (f y)^2) := sq_sum_le_card_mul_sum_sq
  rw [hc] at h
  rw [← add_sum_erase D f hx, ← add_sum_erase D (fun y => (f y)^2) hx]
  have ha := Nat.mul_le_mul_right (f x + ∑ y ∈ D.erase x, f y) hb
  nlinarith [Nat.zero_le ((f x)^2)]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a276463.main := by
  intro seed transfer spread
  let F := fun N x : ℕ => ((range N).filter fun i => A276457 i = x).card
  have recurrent (x : ℕ) (hx : 0 < x) : ∀ B : ℕ, ∃ N : ℕ, B < F N x := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases small : x < 10
      · exact seed x hx small
      let q := x / 10
      let D := Ico (10*q) (10*q+10)
      let S := fun n => ∑ y ∈ D, F n y
      have hq : 0 < q := by unfold q; omega
      have hlt : q < x := by unfold q; omega
      have hd : D.card = 10 := by simp [D]
      have hmem : x ∈ D := by apply mem_Ico.mpr; unfold q; omega
      obtain ⟨L, bound⟩ := transfer q hq
      intro B
      obtain ⟨K, hk⟩ := spread q hq (2*B+1)
      obtain ⟨n, hn⟩ := ih q hlt hq (L + K^2)
      obtain ⟨N, hnN, hN⟩ := hk n
      have mono : F n q ≤ F N q := by
        apply card_le_card
        exact filter_subset_filter _ (range_mono hnN)
      have hmass : K < S N := by
        by_contra! hs
        have h1 : F N q ≤ L + S N ^ 2 := bound N
        have h2 : S N ^ 2 ≤ K^2 := Nat.pow_le_pow_left hs 2
        omega
      refine ⟨N, ?_⟩
      by_contra! light
      have low := deletion D hd (F N) x B hmem light
      change 9 * (∑ y ∈ D, (F N y)^2) + (2*B+1)*S N ≤ S N ^ 2 + K at hN
      rw [add_mul, one_mul] at hN
      change S N ^ 2 ≤ 9 * (∑ y ∈ D, (F N y)^2) + 2*B*S N at low
      omega
  intro m
  by_cases h : m = 0
  · exact ⟨0, by simp [h, A276457, terms]⟩
  obtain ⟨N, hN⟩ := recurrent m (Nat.pos_of_ne_zero h) 0
  obtain ⟨i, hi⟩ := card_pos.mp hN
  exact ⟨i, (mem_filter.mp hi).2⟩

end OMA.R_oeis_a276463_R2
