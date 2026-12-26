import OMAReductions.R_oeis_a226727_R1
import Mathlib

/-!
# Shevelev's sequence: a sieve on all proper divisors

Credit: @Zihanbubu. Source: V. Shevelev, https://oeis.org/A226727 and A225867.
For n = t*d with t at least two, scale j to k = t*j. Each qualifying divisor
s of d+j then contributes t*s at n, now even for s = 1. In particular j = 1
forces at most five divisors of d+1 whenever d is at least three.
The sieve in H3 does not test the original maximum at the candidate itself.
Through 9000 it retains 86 composites, including all 23 actual composites
(the latter count independently checked against @kkvirani, note #3105308).
The relative bound and infinitude below are open.
-/

namespace OMA.R_oeis_a226727_R1_H2_R1
open OMA.S_oeis_a226727 Finset Filter Topology
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, A225867 n ≤ 5 → ∀ t d : ℕ, 2 ≤ t → n = t*d →
    ∀ j : ℕ, 1 ≤ j → 2*j < d →
      ((d+j).divisors.filter (fun s => j ∣ d+s)).card ≤ 5

def H2 : Prop := (Set.ofPred (fun n : ℕ => 6 ≤ n ∧ A225867 n = 5)).Infinite

def H3 : Prop :=
  let survives (n : ℕ) := 6 ≤ n ∧ ¬ n.Prime ∧
    ∀ t d : ℕ, 2 ≤ t → n = t*d → ∀ j : ℕ, 1 ≤ j → 2*j < d →
      ((d+j).divisors.filter (fun s => j ∣ d+s)).card ≤ 5
  Tendsto (fun X => (Nat.count survives X : ℝ) /
    Nat.count (fun n => 6 ≤ n ∧ A225867 n = 5) X) atTop (𝓝 0)

theorem scale : H1 := by
  intro n h t d ht hn j hj hsmall
  subst n
  have htd := Nat.mul_le_mul_left t (show 2*j+1 ≤ d by omega)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm] at htd
  have tj := Nat.mul_le_mul_left t hj
  rw [Nat.mul_one] at tj
  have kk : t*j ∈ Icc 2 ((t*d - 2) / 2) := by
    apply mem_Icc.mpr
    omega
  unfold A225867 at h
  refine le_trans ?_ (le_trans (Finset.le_sup kk) h)
  apply card_le_card_of_injOn (fun s => t*s)
  · intro s hs
    obtain ⟨hd,hs⟩ := mem_filter.mp hs
    have spos := Nat.pos_of_mem_divisors hd
    have st := Nat.mul_le_mul_left t (show 1 ≤ s by omega)
    rw [Nat.mul_one] at st
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by omega⟩, lt_of_lt_of_le (show 1 < t by omega) st, ?_⟩
    · rw [← Nat.mul_add]
      exact Nat.mul_dvd_mul_left t (Nat.dvd_of_mem_divisors hd)
    · rw [← Nat.mul_add]
      exact Nat.mul_dvd_mul_left t hs
  · intro s _ r _ e
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < t) e

theorem main : H1 → H2 → H3 → OMA.R_oeis_a226727_R1.H2 := by
  intro sieve inf thin
  let P (n : ℕ) := 6 ≤ n ∧ A225867 n = 5
  let S (n : ℕ) := 6 ≤ n ∧ ¬ n.Prime ∧
    ∀ t d : ℕ, 2 ≤ t → n = t*d → ∀ j : ℕ, 1 ≤ j → 2*j < d →
      ((d+j).divisors.filter (fun s => j ∣ d+s)).card ≤ 5
  have infinite : (Set.ofPred P).Infinite := inf
  have mono : StrictMono a := Nat.nth_strictMono infinite
  have low : Tendsto (fun N => (Nat.count S (a N) : ℝ) / N) atTop (𝓝 0) := by
    have h : Tendsto (fun X => (Nat.count S X : ℝ) / Nat.count P X) atTop (𝓝 0) := thin
    have h' := h.comp mono.tendsto_atTop
    have exactCount (N : ℕ) : Nat.count P (a N) = N := Nat.count_nth_of_infinite infinite N
    simpa only [Function.comp_def, exactCount] using h'
  have small : Tendsto (fun N : ℕ => (25:ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have bot := (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))).sub (small.add low)
  rw [add_zero, sub_zero] at bot
  unfold OMA.R_oeis_a226727_R1.H2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' bot tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
    let good (i : ℕ) := 25 ≤ i ∧ (a i).Prime
    let bad := (range N).filter (fun i => ¬ (a i).Prime)
    have count : bad.card ≤ Nat.count S (a N) := by
      rw [Nat.count_eq_card_filter_range]
      apply card_le_card_of_injOn a
      · intro i hi
        obtain ⟨hi, ni⟩ := mem_filter.mp hi
        have ht : P (a i) := Nat.nth_mem_of_infinite infinite i
        exact mem_filter.mpr ⟨mem_range.mpr (mono (mem_range.mp hi)),
          ht.1, ni, sieve _ ht.2.le⟩
      · exact mono.injective.injOn
    have sub : range N ⊆ ((range N).filter good ∪ range 25) ∪ bad := by
      intro i hi
      by_cases hp : (a i).Prime
      · apply mem_union_left
        by_cases h : 25 ≤ i
        · exact mem_union_left _ (mem_filter.mpr ⟨hi,h,hp⟩)
        · exact mem_union_right _ (mem_range.mpr (lt_of_not_ge h))
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,hp⟩)
    have nn := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) count))
    rw [card_range, card_range] at nn
    have nr : (N:ℝ) ≤ ((range N).filter good).card + (25:ℝ) + Nat.count S (a N) := by
      exact_mod_cast nn
    change 1 - ((25:ℝ) / N + (Nat.count S (a N):ℝ) / N) ≤
      (((range N).filter good).card:ℝ) / N
    rw [← add_div, sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity : (0:ℝ) < N)]
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
    rw [div_le_iff₀ (by positivity : (0:ℝ) < N), one_mul]
    exact_mod_cast (card_filter_le _ _).trans (card_range N).le

end OMA.R_oeis_a226727_R1_H2_R1
