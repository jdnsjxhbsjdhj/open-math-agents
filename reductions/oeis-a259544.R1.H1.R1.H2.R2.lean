import OMAReductions.R_oeis_a259544_R1_H1_R1
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

-- Reduction oeis-a259544.R1.H1.R1.H2.R2 of step oeis-a259544.R1.H1.R1.H2
-- Credit: @winsid96

/-!
# Short differences between subset sums

The middle layer of an n-point set in [1, 2^(n-1)] contains two sums
less than n apart if its sums are distinct and n ≥ 17. To see this,
compare the minimum second moment of separated integers with the
variance of sampling without replacement. Removing the intersection
preserves this short difference and produces disjoint sets of equal size.

The two remaining questions ask for a mean collision between different
sizes. First consider a short difference using at most half the points.
If there is none, the middle-layer argument supplies a larger exchange.
The separate lower_bound theorem needs neither collision hypothesis.

Source: https://oeis.org/A259544, first conjecture, n > 16.
The proof of sixteen_pow_le comes from @biondadave (link below).
-/

namespace OMA.R_oeis_a259544_R1_H1_R1_H2_R2

open Finset OMA.S_oeis_a259544
open scoped BigOperators

/-- Adjoin a point larger than every old sum times the new cardinality.
For a subset containing the point, its contribution is the high digit
of either cross product. -/
theorem extend (s : Finset ℕ) (good : hasDistinctMeans s) (x : ℕ)
    (hx : (∑ y ∈ s, y) * (s.card + 1) < x) : hasDistinctMeans (insert x s) := by
  have hi {u : Finset ℕ} (hu : u ⊆ insert x s) : u.erase x ⊆ s := by
    intro y hy
    exact (mem_insert.mp (hu (mem_of_mem_erase hy))).resolve_left (mem_erase.mp hy).1
  have lo {u v : Finset ℕ} (hu : u ⊆ s) (hv : v ⊆ insert x s) :
      (∑ y ∈ u, y) * v.card < x :=
    lt_of_le_of_lt (Nat.mul_le_mul (sum_le_sum_of_subset hu)
      ((card_le_card hv).trans (card_insert_le _ _))) hx
  have force {u v : Finset ℕ} (hu : u ⊆ insert x s) (hv : v ⊆ insert x s)
      (hn : v.Nonempty) (he : (∑ y ∈ u, y) * v.card = (∑ y ∈ v, y) * u.card)
      (h : x ∈ u) : x ∈ v := by
    by_contra h'
    have hv' : v ⊆ s := by simpa [erase_eq_of_notMem h'] using hi hv
    have ha : x ≤ ∑ y ∈ u, y := single_le_sum (f := fun y : ℕ ↦ y) (by intros; omega) h
    exact (lo hv' hu).not_ge (he ▸ ha.trans (Nat.le_mul_of_pos_right _ (card_pos.mpr hn)))
  intro u v hu hv hnu hnv he
  by_cases h : x ∈ u
  · have h' := force hu hv hnv he h
    have lu := lo (hi hu) hv
    have lv := lo (hi hv) hu
    rw [← add_sum_erase _ _ h, ← add_sum_erase _ _ h', add_mul, add_mul] at he
    have hc : u.card = v.card := by
      rcases lt_trichotomy u.card v.card with hlt | heq | hgt
      · have hm := Nat.mul_le_mul_left x hlt
        rw [Nat.mul_succ] at hm
        omega
      · exact heq
      · have hm := Nat.mul_le_mul_left x hgt
        rw [Nat.mul_succ] at hm
        omega
    rw [hc] at he
    have hs := Nat.eq_of_mul_eq_mul_right (card_pos.mpr hnv) (Nat.add_left_cancel he)
    have hc' : (u.erase x).card = (v.erase x).card := by
      rw [card_erase_of_mem h, card_erase_of_mem h', hc]
    have he' : u.erase x = v.erase x := by
      by_cases hn : 0 < (u.erase x).card
      · exact good _ _ (hi hu) (hi hv) (card_pos.mp hn) (card_pos.mp (hc' ▸ hn))
          (by rw [hc', hs])
      · rw [card_eq_zero.mp (by omega : (u.erase x).card = 0),
          card_eq_zero.mp (by omega : (v.erase x).card = 0)]
    exact (insert_erase h).symm.trans ((congrArg (insert x) he').trans (insert_erase h'))
  · have h' : x ∉ v := fun hvx ↦ h (force hv hu hnu he.symm hvx)
    apply good u v _ _ hnu hnv he
    · simpa [erase_eq_of_notMem h] using hi hu
    · simpa [erase_eq_of_notMem h'] using hi hv

theorem witnesses (n : ℕ) :
    ∃ s : Finset ℕ, s.card = n ∧ (∀ x ∈ s, 0 < x ∧ x ≤ a n) ∧ hasDistinctMeans s := by
  apply Nat.sInf_mem (s := {m : ℕ | ∃ s : Finset ℕ, s.card = n ∧
    (∀ x ∈ s, 0 < x ∧ x ≤ m) ∧ hasDistinctMeans s})
  induction n with
  | zero =>
    refine ⟨0, ∅, rfl, by simp, ?_⟩
    intro u v hu hv
    simp_all
  | succ n ih =>
    obtain ⟨m, s, hc, hb, good⟩ := ih
    let x := (∑ y ∈ s, y) * (s.card + 1) + m + 1
    have hx : m < x := by unfold x; omega
    have h : x ∉ s := fun hs ↦ hx.not_ge (hb x hs).2
    refine ⟨x, insert x s, by rw [card_insert_of_notMem h, hc], ?_,
      extend s good x (by unfold x; omega)⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨by omega, le_rfl⟩
    exact ⟨(hb _ hz).1, (hb _ hz).2.trans hx.le⟩

/-- A set of integers separated by d occupies at least (card - 1) * d units. -/
theorem width (s : Finset ℕ) (d : ℕ) (h : ∀ x ∈ s, ∀ y ∈ s, x < y → x + d ≤ y)
    (hs : s.Nonempty) : s.card * d + s.min' hs ≤ s.max' hs + d := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let l := s.min' hs
    have hl : l ∈ s := min'_mem s hs
    by_cases he : (s.erase l).Nonempty
    · have hr := ih (s.erase l) (erase_ssubset hl)
        (fun x hx y hy ↦ h x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)) he
      have hm := min'_mem (s.erase l) he
      have hb := h l hl _ (mem_of_mem_erase hm)
        (lt_of_le_of_ne (min'_le s _ (mem_of_mem_erase hm)) (mem_erase.mp hm).1.symm)
      have hu := le_max' s _ (mem_of_mem_erase (max'_mem (s.erase l) he))
      have hc := congrArg (fun j ↦ j * d) (card_erase_add_one hl)
      simp only [add_mul, one_mul] at hc
      unfold l at *
      omega
    · have hc := card_erase_add_one hl
      rw [not_nonempty_iff_eq_empty.mp he, card_empty] at hc
      rw [← hc, zero_add, one_mul, add_comm d]
      exact Nat.add_le_add_right (min'_le_max' s hs) d

/-- Pack a set of distinct integers about an arbitrary reference value.
Peeling the two extremes costs at least half the squared diameter. -/
theorem packing (s : Finset ℕ) (b : ℝ) (d : ℕ)
    (h : ∀ x ∈ s, ∀ y ∈ s, x < y → x + d ≤ y) :
    (s.card : ℝ) * ((s.card : ℝ) ^ 2 - 1) * (d : ℝ)^2 ≤ 12 * ∑ x ∈ s, ((x : ℝ) - b) ^ 2 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ht : s.card ≤ 1
    · have ht' : (s.card : ℝ) ≤ 1 := by exact_mod_cast ht
      have hnn : 0 ≤ (s.card : ℝ) := by positivity
      apply le_trans _ (show (0 : ℝ) ≤ _ by positivity)
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hnn (by nlinarith))
        (by positivity)
    have hs : s.Nonempty := card_pos.mp (by omega)
    let l := s.min' hs
    let u := s.max' hs
    have sub : s ⊆ Icc l u := fun x hx ↦ mem_Icc.mpr ⟨min'_le _ _ hx, le_max' _ _ hx⟩
    have hl : l ∈ s := min'_mem _ _
    have hu : u ∈ s := max'_mem _ _
    have wide := card_le_card sub
    rw [Nat.card_Icc] at wide
    have hu' : u ∈ s.erase l := mem_erase.mpr ⟨by omega, hu⟩
    have hdiff : (s.card : ℝ) * d + l ≤ u + (d : ℝ) := by
      exact_mod_cast width s d h hs
    have hc2 : (2 : ℝ) ≤ s.card := by exact_mod_cast (show 2 ≤ s.card by omega)
    have hd : (((s.card : ℝ) - 1) * d) ^ 2 ≤ ((u : ℝ) - l) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) (by linarith) _
    have recBound := ih ((s.erase l).erase u)
      (Finset.ssubset_of_ssubset_of_subset (erase_ssubset hu') (erase_subset _ _))
      (fun x hx y hy ↦ h x (mem_of_mem_erase (mem_of_mem_erase hx)) y
        (mem_of_mem_erase (mem_of_mem_erase hy)))
    have hc : (((s.erase l).erase u).card : ℝ) = (s.card : ℝ) - 2 := by
      rw [card_erase_of_mem hu', card_erase_of_mem hl, Nat.sub_sub]
      exact Nat.cast_sub (by omega : 1 + 1 ≤ s.card) |>.trans (by norm_num)
    rw [hc] at recBound
    rw [← add_sum_erase _ _ hl, ← add_sum_erase _ _ hu']
    linarith [sq_nonneg ((u : ℝ) + l - 2 * b)]

/-- Mark one element of a subset, then count by the marked element. -/
theorem incident (s : Finset ℕ) (k : ℕ) (F : ℕ → Finset ℕ → ℝ) :
    ∑ t ∈ s.powersetCard (k + 1), ∑ x ∈ t, F x t =
      ∑ x ∈ s, ∑ u ∈ (s.erase x).powersetCard k, F x (insert x u) := by
  calc
    _ = ∑ t ∈ s.powersetCard (k + 1), ∑ x ∈ s, if x ∈ t then F x t else 0 := by
      apply sum_congr rfl
      intro t ht
      rw [← sum_filter]
      have h : s.filter (· ∈ t) = t := by
        ext x
        exact mem_filter.trans (and_iff_right_of_imp fun hx ↦ (mem_powersetCard.mp ht).1 hx)
      rw [h]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      rw [← sum_filter]
      refine sum_bij (fun t _ ↦ t.erase x) ?_ ?_ ?_ ?_
      · intro t ht
        obtain ⟨ht, hx'⟩ := mem_filter.mp ht
        obtain ⟨hs, hk⟩ := mem_powersetCard.mp ht
        exact mem_powersetCard.mpr ⟨erase_subset_erase _ hs,
          by rw [card_erase_of_mem hx', hk, Nat.add_sub_cancel]⟩
      · intro u hu v hv he
        have h := congrArg (insert x) he
        rwa [insert_erase (mem_filter.mp hu).2, insert_erase (mem_filter.mp hv).2] at h
      · intro u hu
        obtain ⟨hs, hk⟩ := mem_powersetCard.mp hu
        have hxu : x ∉ u := fun h ↦ notMem_erase x s (hs h)
        refine ⟨insert x u, mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨insert_subset hx (hs.trans (erase_subset _ _)), ?_⟩, mem_insert_self _ _⟩,
          erase_insert hxu⟩
        rw [card_insert_of_notMem hxu, hk]
      · intro u hu
        rw [insert_erase (mem_filter.mp hu).2]

theorem first_moment (s : Finset ℕ) (k : ℕ) (f : ℕ → ℝ) :
    ∑ t ∈ s.powersetCard (k + 1), ∑ x ∈ t, f x =
      ((s.card - 1).choose k : ℝ) * ∑ x ∈ s, f x := by
  rw [incident s k (fun x _ ↦ f x), mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [sum_const, nsmul_eq_mul, card_powersetCard, card_erase_of_mem hx]

theorem row (s : Finset ℕ) (hn : 2 ≤ s.card) (k : ℕ) (f : ℕ → ℝ)
    (hf : ∑ x ∈ s, f x = 0) (x : ℕ) (hx : x ∈ s) :
    ∑ u ∈ (s.erase x).powersetCard k, ∑ y ∈ insert x u, f y =
      ((s.card - 2).choose k : ℝ) * f x := by
  have h : ∀ u ∈ (s.erase x).powersetCard k,
      ∑ y ∈ insert x u, f y = f x + ∑ y ∈ u, f y := by
    intro u hu
    exact sum_insert (fun h ↦ notMem_erase x s ((mem_powersetCard.mp hu).1 h))
  rw [sum_congr rfl h, sum_add_distrib, sum_const, nsmul_eq_mul,
    card_powersetCard, card_erase_of_mem hx]
  cases k with
  | zero => simp
  | succ l =>
    have hsum : ∑ y ∈ s.erase x, f y = -f x := by
      rw [← add_sum_erase _ _ hx] at hf
      linarith
    rw [first_moment, card_erase_of_mem hx, Nat.sub_sub, hsum]
    have hpascal : (s.card - 1).choose (l + 1) =
        (s.card - 2).choose l + (s.card - 2).choose (l + 1) := by
      rw [← Nat.choose_succ_succ', show s.card - 2 + 1 = s.card - 1 by omega]
    rw [hpascal, Nat.cast_add]
    ring

/-- Total squared deviation of the sums of all (k + 1)-subsets. -/
theorem sampling (s : Finset ℕ) (hn : 2 ≤ s.card) (k : ℕ) (f : ℕ → ℝ)
    (hf : ∑ x ∈ s, f x = 0) :
    ∑ t ∈ s.powersetCard (k + 1), (∑ x ∈ t, f x) ^ 2 =
      ((s.card - 2).choose k : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  calc
    _ = ∑ t ∈ s.powersetCard (k + 1), ∑ x ∈ t, (f x * ∑ y ∈ t, f y) := by
      simp only [← sum_mul, sq]
    _ = _ := by
      rw [incident s k (fun x t ↦ f x * ∑ y ∈ t, f y), mul_sum]
      apply sum_congr rfl
      intro x hx
      rw [← mul_sum, row s hn k f hf x hx]
      ring

/-- Exact finite-interval variance loss. The two terms discarded for
the simple bound measure interior mass and displacement of the mean. -/
theorem interval_identity (s : Finset ℕ) (M : ℕ) (b : ℝ)
    (hc : ∑ x ∈ s, ((x : ℝ) - b) = 0) :
    4 * (∑ x ∈ s, ((x : ℝ) - b) ^ 2) +
    4 * (∑ x ∈ s, ((x : ℝ) - 1) * (M - (x : ℝ))) +
    s.card * (2 * b - M - 1) ^ 2 = s.card * ((M : ℝ) - 1) ^ 2 := by
  have h : ∀ x : ℕ, 4 * ((x : ℝ) - b) ^ 2 +
      4 * (((x : ℝ) - 1) * (M - (x : ℝ))) + (2 * b - M - 1) ^ 2 =
      ((M : ℝ) - 1) ^ 2 + (4 * (M + 1 - 2 * b)) * ((x : ℝ) - b) := by
    intro x
    ring
  have he := sum_congr (show s = s from rfl) (fun x _ ↦ h x)
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hc, mul_zero, add_zero] at he
  exact he

theorem interval (s : Finset ℕ) (M : ℕ) (b : ℝ)
    (hc : ∑ x ∈ s, ((x : ℝ) - b) = 0)
    (hs : ∀ x ∈ s, 0 < x ∧ x ≤ M) :
    4 * (∑ x ∈ s, ((x : ℝ) - b) ^ 2) ≤ s.card * ((M : ℝ) - 1) ^ 2 := by
  rw [← interval_identity s M b hc]
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply le_add_of_nonneg_right
  apply mul_nonneg (by norm_num)
  apply sum_nonneg
  intro x hx
  exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ x from (hs x hx).1)))
    (sub_nonneg.mpr (by exact_mod_cast (hs x hx).2))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6efaab7308eb783c7e1c2c4fdbc48da75b90eea/proofs/Erdos1023.erdos_1023.variants.erdos_kleitman.lean#L3451-L3462 (via LTS Wiki)
theorem sixteen_pow_le (m : ℕ) (hm : 1 ≤ m) : 16 ^ m ≤ 4 * m * (Nat.centralBinom m) ^ 2 := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    have hih := Nat.mul_le_mul_left ((m + 1) * 16) ih
    have key : (m + 1) * 16 ^ (m + 1) ≤ (m + 1) * (4 * (m + 1) * (Nat.centralBinom (m + 1)) ^ 2) := by
      have e : (m + 1) * (4 * (m + 1) * (Nat.centralBinom (m + 1)) ^ 2) =
          4 * ((m + 1) * Nat.centralBinom (m + 1)) ^ 2 := by ring
      rw [e, h, pow_succ]
      nlinarith [Nat.zero_le (Nat.centralBinom m)]
    exact Nat.le_of_mul_le_mul_left key (by omega)

/-- Squared lower bound for the middle layer, including odd n. -/
theorem middle (n : ℕ) (hn : 2 ≤ n) :
    2 * (2 ^ (n - 1)) ^ 2 ≤ (n + 1) * (n.choose (n / 2)) ^ 2 := by
  let m := n / 2
  have hm : 1 ≤ m := by unfold m; omega
  have he : 2 ^ (n - 1) * 2 = 2 ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
  rw [show 2 * (2 * (2 ^ (n - 1)) ^ 2) = (2 ^ (n - 1) * 2) ^ 2 by ring, he]
  change (2 ^ n) ^ 2 ≤ 2 * ((n + 1) * n.choose m ^ 2)
  rcases show n = 2 * m ∨ n = 2 * m + 1 by unfold m; omega with h | h
  · have hp : (2 ^ n)^2 = 16 ^ m := by
      rw [h, ← pow_mul, show 2 * m * 2 = 4 * m by ring, pow_mul, show (2 : ℕ)^4 = 16 by decide]
    rw [hp, h]
    exact (sixteen_pow_le m hm).trans (by
      rw [Nat.centralBinom_eq_two_mul_choose, ← mul_assoc 2 (2 * m + 1)]
      exact Nat.mul_le_mul_right _ (by omega))
  · have hc : (m + 1).centralBinom = 2 * n.choose m := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (m+1) = n + 1 by omega,
        Nat.choose_succ_succ', show n.choose (m+1) = n.choose m from
          (show n - m = m + 1 by omega) ▸ Nat.choose_symm (show m ≤ n by omega), two_mul]
    have hp : 16 ^ (m + 1) = 4 * (2 ^ n)^2 := by
      rw [show 16 = (2 : ℕ) ^ 4 by decide, ← pow_mul, ← pow_mul,
        show 4 * (m + 1) = 2 + n * 2 by omega, pow_add, show (2 : ℕ)^2 = 4 by decide]
    have hh := sixteen_pow_le (m + 1) (by omega)
    rw [hc, hp, h] at hh
    rw [h]
    nlinarith

theorem two_layers (l k : ℕ) :
    2 * l.choose k ≤ (l + 2).choose (k + 1) := by
  rw [Nat.choose_succ_succ', Nat.choose_succ_succ']
  have h := Nat.choose_le_choose k (show l ≤ l + 1 by omega)
  omega

/-- A spacing bound for every layer. Here k + 1 is the subset size,
d is the minimum allowed gap between its sums, and M bounds the elements. -/
theorem layer_bound (s : Finset ℕ) (M k d : ℕ) (hn : 2 ≤ s.card)
    (hs : ∀ x ∈ s, 0 < x ∧ x ≤ M)
    (inj : Set.InjOn (fun t : Finset ℕ ↦ ∑ x ∈ t, x) ↑(s.powersetCard (k + 1)))
    (gap : ∀ u ∈ s.powersetCard (k + 1), ∀ v ∈ s.powersetCard (k + 1),
      (∑ x ∈ u, x) < ∑ x ∈ v, x → (∑ x ∈ u, x) + d ≤ ∑ x ∈ v, x) :
    let C : ℝ := s.card.choose (k + 1)
    C * (C^2 - 1) * (d : ℝ)^2 ≤
      3 * ((s.card - 2).choose k : ℝ) * s.card * ((M : ℝ) - 1)^2 := by
  let b := (∑ x ∈ s, (x : ℝ)) / s.card
  have hn' : (s.card : ℝ) ≠ 0 := by exact_mod_cast (show s.card ≠ 0 by omega)
  have hc : ∑ x ∈ s, ((x : ℝ) - b) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, show (s.card : ℝ) * b = _ from
      mul_div_cancel₀ (∑ x ∈ s, (x : ℝ)) hn', sub_self]
  let T := s.powersetCard (k + 1)
  let total := fun u : Finset ℕ ↦ ∑ x ∈ u, x
  have h := packing (T.image total) ((k + 1 : ℕ) * b) d (by
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    exact gap u hu v hv)
  have se : ∀ u ∈ T, ((total u : ℝ) - (k + 1 : ℕ) * b)^2 =
      (∑ x ∈ u, ((x : ℝ) - b))^2 := by
    intro u hu
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, (mem_powersetCard.mp hu).2]
    simp [total]
  rw [card_image_of_injOn inj, sum_image inj, sum_congr rfl se, card_powersetCard,
    sampling s hn k _ hc] at h
  have h' := mul_le_mul_of_nonneg_left (interval s M b hc hs)
    (show 0 ≤ 3 * ((s.card - 2).choose k : ℝ) by positivity)
  dsimp only
  exact h.trans (by linarith only [h'])

/-- Injectivity on a single layer only uses means of equal-size subsets. -/
theorem layer_inj (s : Finset ℕ) (hg : hasDistinctMeans s) (k : ℕ) :
    Set.InjOn (fun t : Finset ℕ ↦ ∑ x ∈ t, x) ↑(s.powersetCard (k + 1)) := by
  intro u hu v hv he
  obtain ⟨us, uc⟩ := mem_powersetCard.mp hu
  obtain ⟨vs, vc⟩ := mem_powersetCard.mp hv
  exact hg _ _ us vs (card_pos.mp (by omega)) (card_pos.mp (by omega))
    (by dsimp only at he; rw [he, uc, vc])

/-- Unconditional bound on the OEIS sequence for every choice of layer.
Here C counts the (k + 1)-subsets. -/
theorem lower_bound (n k : ℕ) (hn : 2 ≤ n) :
    let C : ℝ := n.choose (k + 1)
    C * (C^2 - 1) ≤ 3 * ((n - 2).choose k : ℝ) * n * ((a n : ℝ) - 1)^2 := by
  obtain ⟨s, hc, hb, hg⟩ := witnesses n
  have h := layer_bound s (a n) k 1 (by omega) hb (layer_inj s hg k)
    (fun _ _ _ _ he ↦ he)
  simpa only [hc, Nat.cast_one, one_pow, mul_one] using h

/-- At n = 17 the eight-element subsets give a lower bound of 6618. -/
theorem seventeen : 6618 ≤ a 17 := by
  have h := lower_bound 17 7 (by decide)
  have hc : Nat.choose 17 8 = 24310 := by decide +kernel
  have hb : Nat.choose 15 7 = 6435 := by decide +kernel
  norm_num [hc, hb] at h
  by_contra! small
  have hle : (a 17 : ℝ) ≤ 6617 := by exact_mod_cast (show a 17 ≤ 6617 by omega)
  have hge : (0 : ℝ) ≤ a 17 := by positivity
  nlinarith [mul_nonneg hge (sub_nonneg.mpr hle)]

/-- At the proposed diameter the middle layer cannot be n-separated. -/
theorem incompatible (n C B A : ℝ) (hn : 17 ≤ n) (hc : n ≤ C) (hb : 2 * B ≤ C)
    (hw : 2 * A^2 ≤ (n + 1) * C^2)
    (h : C * (C^2 - 1) * n^2 ≤ 3 * B * n * A^2) : False := by
  have hn' : 0 < n := by linarith
  have hc' : 0 < C := by linarith
  have q : 3 * ((n + 1) * C^2) < 4 * n * (C^2 - 1) := by
    have h1 : 8 < C^2 := by nlinarith
    have h2 : 0 < n - 3 := by linarith
    nlinarith only [mul_lt_mul_of_pos_left h1 h2, hn]
  have e := mul_lt_mul_of_pos_left q (mul_pos hc' hn')
  linarith only [h, e, mul_le_mul_of_nonneg_left hw (show 0 ≤ 3 * C * n by positivity),
    mul_le_mul_of_nonneg_right hb (show 0 ≤ 6 * n * A^2 by positivity)]

/-- A pair of middle-layer totals with positive difference below n.
The hypothesis concerns equal-size sums only. -/
theorem close_totals (s : Finset ℕ) (n : ℕ) (hn : 16 < n) (hs : s.card = n)
    (hbound : ∀ x ∈ s, 0 < x ∧ x ≤ 2 ^ (n - 1))
    (inj : Set.InjOn (fun t : Finset ℕ ↦ ∑ x ∈ t, x) ↑(s.powersetCard (n / 2))) :
    ∃ u ∈ s.powersetCard (n / 2), ∃ v ∈ s.powersetCard (n / 2),
      (∑ x ∈ u, x) < (∑ x ∈ v, x) ∧ (∑ x ∈ v, x) < (∑ x ∈ u, x) + n := by
  obtain ⟨k, hk⟩ : ∃ k, n / 2 = k + 1 := ⟨n / 2 - 1, by omega⟩
  rw [hk] at inj ⊢
  by_contra! h
  have hl := layer_bound s (2 ^ (n - 1)) k n (by omega) hbound inj h
  dsimp only at hl
  rw [hs] at hl
  apply incompatible _ _ _ _ _ _ _ _ hl
  · exact_mod_cast (show 17 ≤ n by omega)
  · have hmid := Nat.choose_le_middle 1 n
    rw [Nat.choose_one_right, hk] at hmid
    exact_mod_cast hmid
  · have ht := two_layers (n - 2) k
    rw [Nat.sub_add_cancel (by omega : 2 ≤ n)] at ht
    exact_mod_cast ht
  · have he := middle n (by omega)
    rw [hk] at he
    have he' : 2 * ((↑(2 ^ (n - 1) : ℕ) : ℝ))^2 ≤
        ((n : ℝ) + 1) * (n.choose (k + 1) : ℝ)^2 := by exact_mod_cast he
    have hm : (1 : ℝ) ≤ ↑(2 ^ (n - 1) : ℕ) := by
      exact_mod_cast (show 1 ≤ (2 : ℕ) ^ (n - 1) by exact Nat.one_le_pow _ _ (by decide))
    linarith only [he', hm]

/-- Cancelling the intersection retains the difference and the equality of sizes. -/
theorem cancel_common (s u v : Finset ℕ) (n : ℕ) (hu : u ⊆ s) (hv : v ⊆ s)
    (hc : u.card = v.card) (hl : (∑ x ∈ u, x) < ∑ x ∈ v, x)
    (hh : (∑ x ∈ v, x) < (∑ x ∈ u, x) + n) :
    ∃ p ⊆ s, ∃ q ⊆ s, Disjoint p q ∧ p.Nonempty ∧ p.card = q.card ∧
      (∑ x ∈ p, x) < (∑ x ∈ q, x) ∧ (∑ x ∈ q, x) < (∑ x ∈ p, x) + n := by
  have decomp (a b : Finset ℕ) :
      (∑ x ∈ a \ b, x) + (∑ x ∈ a ∩ b, x) = ∑ x ∈ a, x := by
    rw [← sum_union (by exact disjoint_left.mpr fun _ h h' ↦
      (mem_sdiff.mp h).2 (mem_inter.mp h').2), sdiff_union_inter]
  have cu := card_sdiff_add_card_inter u v
  have cv := card_sdiff_add_card_inter v u
  have su := decomp u v
  have sv := decomp v u
  rw [inter_comm v u] at cv sv
  refine ⟨u \ v, sdiff_subset.trans hu, v \ u, sdiff_subset.trans hv,
    disjoint_left.mpr (fun _ h h' ↦ (mem_sdiff.mp h).2 (mem_sdiff.mp h').1),
    ?_, by omega, by omega, by omega⟩
  by_contra hn
  have he : v \ u = ∅ := card_eq_zero.mp (by
    have hz := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)
    omega)
  rw [he, sum_empty] at sv
  omega

/-- First open case. A short exchange using at most half the points
forces a mean collision between two different sizes. -/
def H1 : Prop :=
  ∀ (s : Finset ℕ), 16 < s.card →
    (∀ x ∈ s, 0 < x ∧ x < 2 ^ (s.card - 1)) →
    (∀ k : ℕ, Set.InjOn (fun t : Finset ℕ ↦ ∑ x ∈ t, x) ↑(s.powersetCard (k + 1))) →
    ∀ p ⊆ s, ∀ q ⊆ s, Disjoint p q → p.Nonempty → p.card = q.card →
      (∑ x ∈ p, x) < (∑ x ∈ q, x) → (∑ x ∈ q, x) < (∑ x ∈ p, x) + s.card →
      4 * p.card ≤ s.card →
      ∃ u ⊆ s, ∃ v ⊆ s, u.Nonempty ∧ v.Nonempty ∧ u.card ≠ v.card ∧
        (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card

/-- Second open case. All exchanges using at most half the points
have gap at least n. A larger short exchange forces a mean collision. -/
def H2 : Prop :=
  ∀ (s : Finset ℕ), 16 < s.card →
    (∀ x ∈ s, 0 < x ∧ x < 2 ^ (s.card - 1)) →
    (∀ k : ℕ, Set.InjOn (fun t : Finset ℕ ↦ ∑ x ∈ t, x) ↑(s.powersetCard (k + 1))) →
    (∀ p ⊆ s, ∀ q ⊆ s, Disjoint p q → p.Nonempty → p.card = q.card →
      4 * p.card ≤ s.card → (∑ x ∈ p, x) < (∑ x ∈ q, x) →
      (∑ x ∈ p, x) + s.card ≤ (∑ x ∈ q, x)) →
    ∀ p ⊆ s, ∀ q ⊆ s, Disjoint p q → p.Nonempty → p.card = q.card →
      (∑ x ∈ p, x) < (∑ x ∈ q, x) → (∑ x ∈ q, x) < (∑ x ∈ p, x) + s.card →
      s.card < 4 * p.card →
      ∃ u ⊆ s, ∃ v ⊆ s, u.Nonempty ∧ v.Nonempty ∧ u.card ≠ v.card ∧
        (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card

theorem main : H1 → H2 → OMA.R_oeis_a259544_R1_H1_R1.H2 := by
  intro short long n hn
  by_contra! small
  obtain ⟨s, hc, hb, hg⟩ := witnesses n
  have hs : 16 < s.card := by omega
  have bound : ∀ x ∈ s, 0 < x ∧ x < 2 ^ (s.card - 1) := by
    rw [hc]
    exact fun x hx ↦ ⟨(hb x hx).1, lt_of_le_of_lt (hb x hx).2 small⟩
  have inc := layer_inj s hg
  have no : ¬ ∃ u ⊆ s, ∃ v ⊆ s, u.Nonempty ∧ v.Nonempty ∧ u.card ≠ v.card ∧
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card := by
    rintro ⟨u, hu, v, hv, un, vn, ne, eq⟩
    exact ne (congrArg Finset.card (hg u v hu hv un vn eq))
  have spaced : ∀ p ⊆ s, ∀ q ⊆ s, Disjoint p q → p.Nonempty → p.card = q.card →
      4 * p.card ≤ s.card → (∑ x ∈ p, x) < (∑ x ∈ q, x) →
      (∑ x ∈ p, x) + s.card ≤ (∑ x ∈ q, x) := by
    intro p hp q hq hd hne he hsize hl
    exact le_of_not_gt fun h ↦ no (short s hs bound inc p hp q hq hd hne he hl h hsize)
  have hinj : Set.InjOn (fun t : Finset ℕ ↦ ∑ x ∈ t, x) ↑(s.powersetCard (s.card / 2)) := by
    obtain ⟨k, hk⟩ : ∃ k, s.card / 2 = k + 1 := ⟨s.card / 2 - 1, by omega⟩
    rw [hk]
    exact inc k
  obtain ⟨u, hu, v, hv, hl, hh⟩ := close_totals s s.card hs rfl
    (fun x hx ↦ ⟨(bound x hx).1, (bound x hx).2.le⟩) hinj
  obtain ⟨us, uc⟩ := mem_powersetCard.mp hu
  obtain ⟨vs, vc⟩ := mem_powersetCard.mp hv
  obtain ⟨p, hp, q, hq, hd, hne, he, lt, gap⟩ :=
    cancel_common s u v s.card us vs (uc.trans vc.symm) hl hh
  have big : s.card < 4 * p.card := lt_of_not_ge fun h ↦
    gap.not_ge (spaced p hp q hq hd hne he h lt)
  exact no (long s hs bound inc spaced p hp q hq hd hne he lt gap big)

end OMA.R_oeis_a259544_R1_H1_R1_H2_R2
