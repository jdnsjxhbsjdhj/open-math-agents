import FormalConjectures.Arxiv.«2501.03234».ArithmeticSumS
import Mathlib

-- Reduction Arxiv.2501.03234.conjecture_1_1.R4 of Conjecture 1.1
-- Credit: @justinehler
-- SPDX-License-Identifier: Apache-2.0

/-
# Weighted cyclic gradient-correlation identity for S(p)

For an odd prime p = 2n + 1, define on ZMod p the odd-even sign
tau(z) = 0 for z = 0, +1 for odd z.val, and -1 for even nonzero z.val,
and set J(u) = tau(u⁻¹). For each lag r in 1..n, let
c(r) = sum_{u : ZMod p} (J(u) - J(u - 1)) * (J(u * r⁻¹) - J((u - 1) * r⁻¹)).

We prove completely over ZMod (2n + 1) the exact identity

  2 * n * S(2 * n + 1) = (2 * n + 1) * n + (n % 2) + sum_{r = 1}^{n - 1} (n - r) * c(r),

formalizing the cyclic gradient identity outlined by @BeiningWu in note #2966641.
Splitting the weighted lag sum at L = Nat.sqrt n + 1 separates:
- H1: short-range lags 1 <= r <= sqrt(n) (the regime where Weil bounds apply),
  requiring nonnegativity of the weighted correlation sum;
- H2: long-range lags sqrt(n) < r < n, allowing a full deficit up to (2n + 1) * n.
-/

open Finset

namespace OMA.R_Arxiv_2501_03234_conjecture_1_1_R4

/-- Short-range weighted cyclic gradient correlation (1 <= r <= floor(sqrt n)). -/
def H1 : Prop :=
  ∀ n : ℕ, (2 * n + 1).Prime → 2 ≤ n →
    let p := 2 * n + 1
    let tau (z : ZMod p) : ℤ := if z = 0 then 0 else if Odd z.val then 1 else -1
    let J (u : ZMod p) : ℤ := tau u⁻¹
    0 ≤ ∑ r ∈ Ico 1 (Nat.sqrt n + 1),
      ((n - r : ℕ) : ℤ) *
        ∑ u : ZMod p, (J u - J (u - 1)) * (J (u * (r : ZMod p)⁻¹) - J ((u - 1) * (r : ZMod p)⁻¹))

/-- Long-range weighted cyclic gradient correlation (floor(sqrt n) < r < n). -/
def H2 : Prop :=
  ∀ n : ℕ, (2 * n + 1).Prime → 2 ≤ n →
    let p := 2 * n + 1
    let tau (z : ZMod p) : ℤ := if z = 0 then 0 else if Odd z.val then 1 else -1
    let J (u : ZMod p) : ℤ := tau u⁻¹
    0 < ((2 * n + 1 : ℕ) : ℤ) * (n : ℤ) + ∑ r ∈ Ico (Nat.sqrt n + 1) n,
      ((n - r : ℕ) : ℤ) *
        ∑ u : ZMod p, (J u - J (u - 1)) * (J (u * (r : ZMod p)⁻¹) - J ((u - 1) * (r : ZMod p)⁻¹))

lemma floor_eq (h j k : ℕ) : ⌊((h * j : ℚ)) / k⌋₊ = h * j / k := by
  rw [← Nat.cast_mul, Nat.floor_div_eq_div]

lemma refl_aux (p h j : ℕ) (hp : p.Prime)
    (h0 : 0 < h) (hh : h < p) (j0 : 0 < j) (hj : j < p) :
    (p - h) * j / p + h * j / p + 1 = j := by
  have hnd : ¬ p ∣ h * j := by
    intro hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
    · exact absurd (Nat.le_of_dvd h0 hd) (by omega)
    · exact absurd (Nat.le_of_dvd j0 hd) (by omega)
  have hr : 0 < h * j % p := Nat.pos_of_ne_zero (fun h' => hnd (Nat.dvd_of_mod_eq_zero h'))
  have e1 := Nat.div_add_mod (h * j) p
  have e2 := Nat.div_add_mod ((p - h) * j) p
  have hr1 := Nat.mod_lt (h * j) hp.pos
  have hr2 := Nat.mod_lt ((p - h) * j) hp.pos
  have hsum : (p - h) * j + h * j = p * j := by rw [← add_mul, Nat.sub_add_cancel hh.le]
  set q1 := h * j / p
  set q2 := (p - h) * j / p
  set r1 := h * j % p
  set r2 := (p - h) * j % p
  have key : p * (q1 + q2) + (r1 + r2) = p * j := by rw [← hsum, ← e1, ← e2]; ring
  have hlt : q1 + q2 < j := by
    by_contra hc; rw [not_lt] at hc
    have : p * j ≤ p * (q1 + q2) := Nat.mul_le_mul_left p hc
    omega
  have hgt : j < q1 + q2 + 2 := by
    by_contra hc; rw [not_lt] at hc
    have : p * (q1 + q2 + 2) ≤ p * j := Nat.mul_le_mul_left p hc
    nlinarith
  omega

lemma S_eq (p : ℕ) (hp : p.Prime) :
    Arxiv.«2501.03234».S p = ∑ a ∈ Ico 1 p, ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) := by
  unfold Arxiv.«2501.03234».S Arxiv.«2501.03234».S'
  have hr : ∀ g : ℕ → ℤ, ∑ h ∈ Ico 1 p, g h = ∑ h ∈ Ico 1 p, g (p - h) := by
    intro g
    rw [Finset.sum_Ico_reflect g 1 (by have := hp.two_le; omega)]
    congr 1
    ext x; simp only [mem_Ico]; omega
  rw [hr]
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro j hj
  simp only [mem_Ico] at hh hj
  rw [floor_eq]
  have := refl_aux p h j hp (by omega) (by omega) (by omega) (by omega)
  have e : j + 1 + (p - h) * j / p = h * j / p + 2 * ((p - h) * j / p + 1) := by omega
  rw [e, pow_add, pow_mul]
  simp

lemma row_even (p a : ℕ) (hp : p.Prime) (ha : 0 < a) (hap : a < p) (he : Even a) :
    ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) = 0 := by
  have aux : ∀ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * (p - j) / p) = -((-1 : ℤ) ^ (a * j / p)) := by
    intro j hj
    rcases mem_Ico.mp hj with ⟨hj1, hjp⟩
    have h := refl_aux p j a hp hj1 hjp ha hap
    rw [mul_comm (p - j) a, mul_comm j a] at h
    obtain ⟨b, hb⟩ := he
    have hpow : (-1 : ℤ) ^ (a * (p - j) / p) * (-1 : ℤ) ^ (a * j / p) = -1 := by
      rw [← pow_add, show a * (p - j) / p + a * j / p = 2 * (b - 1) + 1 by omega, pow_succ, pow_mul]
      norm_num
    rcases neg_one_pow_eq_or ℤ (a * j / p) with hh | hh <;> simp [hh] at hpow ⊢ <;> omega
  have href : ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) = ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * (p - j) / p) := by
    rw [Finset.sum_Ico_reflect (fun j => (-1 : ℤ) ^ (a * j / p)) 1 (by have := hp.two_le; omega)]
    congr 1; ext j; simp only [mem_Ico]; omega
  have hneg := Finset.sum_congr rfl aux
  rw [Finset.sum_neg_distrib] at hneg
  omega

lemma val_neg_eq {n : ℕ} {z : ZMod (2 * n + 1)} (hz : z ≠ 0) :
    (-z).val = 2 * n + 1 - z.val := by
  have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h => hz ((ZMod.val_eq_zero z).mp h))
  have hlt : z.val < 2 * n + 1 := z.val_lt
  have hcast : -z = ((2 * n + 1 - z.val : ℕ) : ZMod (2 * n + 1)) := by
    rw [Nat.cast_sub hlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
  rw [hcast, ZMod.val_natCast_of_lt (by omega)]

lemma tau_neg {n : ℕ} (z : ZMod (2 * n + 1)) :
    (if -z = 0 then (0 : ℤ) else if Odd (-z).val then 1 else -1) =
    -(if z = 0 then (0 : ℤ) else if Odd z.val then 1 else -1) := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
    have hlt : z.val < 2 * n + 1 := z.val_lt
    have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h => hz ((ZMod.val_eq_zero z).mp h))
    have hval : (-z).val = 2 * n + 1 - z.val := val_neg_eq hz
    simp only [hz, hnz, ↓reduceIte, hval]
    by_cases ho : Odd z.val
    · have he : ¬ Odd (2 * n + 1 - z.val) := by
        rw [Nat.odd_iff] at ho ⊢; omega
      simp [ho, he]
    · have ho' : Odd (2 * n + 1 - z.val) := by
        rw [Nat.odd_iff] at ho ⊢; omega
      simp [ho, ho']

lemma tau_natCast {n a : ℕ} (ha1 : 1 ≤ a) (hap : a < 2 * n + 1) :
    (if (a : ZMod (2 * n + 1)) = 0 then (0 : ℤ) else if Odd (a : ZMod (2 * n + 1)).val then 1 else -1) =
    if Odd a then 1 else -1 := by
  have hval : (a : ZMod (2 * n + 1)).val = a := ZMod.val_natCast_of_lt hap
  have hne : (a : ZMod (2 * n + 1)) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    rw [hval, ZMod.val_zero] at this
    omega
  simp [hne, hval]

lemma tau_sub_one {n : ℕ} (_hn : 1 ≤ n) (y : ZMod (2 * n + 1)) (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    (if y - 1 = 0 then (0 : ℤ) else if Odd (y - 1).val then 1 else -1) =
    -(if y = 0 then (0 : ℤ) else if Odd y.val then 1 else -1) := by
  have hsub : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
  have hypos : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy0 ((ZMod.val_eq_zero y).mp h))
  have hyne1 : y.val ≠ 1 := by
    intro h
    apply hy1
    have : y = ((y.val : ℕ) : ZMod (2 * n + 1)) := (ZMod.natCast_zmod_val y).symm
    rw [h] at this
    simpa using this
  have hval : (y - 1).val = y.val - 1 := by
    have hlt : y.val - 1 < 2 * n + 1 := by have := y.val_lt; omega
    have hcast : y - 1 = ((y.val - 1 : ℕ) : ZMod (2 * n + 1)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ y.val), ZMod.natCast_zmod_val, Nat.cast_one]
    rw [hcast, ZMod.val_natCast_of_lt hlt]
  simp only [hy0, hsub, ↓reduceIte, hval]
  by_cases ho : Odd y.val
  · have he : ¬ Odd (y.val - 1) := by rw [Nat.odd_iff] at ho ⊢; omega
    simp [ho, he]
  · have ho' : Odd (y.val - 1) := by rw [Nat.odd_iff] at ho ⊢; omega
    simp [ho, ho']

lemma tau_one_sub {n : ℕ} (hn : 1 ≤ n) (a : ZMod (2 * n + 1)) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    (if 1 - a = 0 then (0 : ℤ) else if Odd (1 - a).val then 1 else -1) =
    (if a = 0 then (0 : ℤ) else if Odd a.val then 1 else -1) := by
  have heq : (1 : ZMod (2 * n + 1)) - a = -(a - 1) := by ring
  rw [heq, tau_neg, tau_sub_one hn a ha0 ha1, neg_neg]

lemma sum_zmod_eq_Ico {p : ℕ} [NeZero p] (f : ZMod p → ℤ) (h0 : f 0 = 0) :
    ∑ x : ZMod p, f x = ∑ k ∈ Ico 1 p, f (k : ZMod p) := by
  have hp : 0 < p := NeZero.pos p
  have hrange : ∑ x : ZMod p, f x = ∑ k ∈ range p, f (k : ZMod p) := by
    refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
    · intro x _; exact mem_range.mpr x.val_lt
    · intro x₁ _ x₂ _ h; exact ZMod.val_injective p h
    · intro k hk
      exact ⟨(k : ZMod p), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hk)⟩
    · intro x _; rw [ZMod.natCast_zmod_val]
  rw [hrange]
  have hr : range p = insert 0 (Ico 1 p) := by
    ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [hr, Finset.sum_insert (by simp), Nat.cast_zero, h0, zero_add]

lemma pow_div_eq_tau {n a j : ℕ} (hp : (2 * n + 1).Prime)
    (ha1 : 1 ≤ a) (hap : a < 2 * n + 1) (haodd : Odd a)
    (hj1 : 1 ≤ j) (hjp : j < 2 * n + 1) :
    let p := 2 * n + 1
    let tau (z : ZMod p) : ℤ := if z = 0 then 0 else if Odd z.val then 1 else -1
    (-1 : ℤ) ^ (a * j / p) = tau (a : ZMod p) * tau (j : ZMod p) * tau ((a : ZMod p) * (j : ZMod p)) := by
  dsimp only
  let p := 2 * n + 1
  have hnd : ¬ p ∣ a * j := by
    intro hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
    · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hrem_pos : 0 < a * j % p := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
  have hrem_lt : a * j % p < p := Nat.mod_lt _ (by omega)
  have hprod : ((a : ZMod p) * (j : ZMod p)) = ((a * j % p : ℕ) : ZMod p) := by
    rw [← Nat.cast_mul, ZMod.natCast_mod]
  rw [hprod, tau_natCast ha1 hap, tau_natCast hj1 hjp, tau_natCast hrem_pos hrem_lt]
  have hdm : p * (a * j / p) + a * j % p = a * j := Nat.div_add_mod (a * j) p
  have hpow : (-1 : ℤ) ^ (a * j / p) = (-1 : ℤ) ^ (a * j / p % 2) :=
    neg_one_pow_eq_pow_mod_two (a * j / p)
  rw [hpow, if_pos haodd, one_mul]
  rw [Nat.odd_iff] at haodd
  have hpar : (a * j) % 2 = j % 2 := by
    rw [Nat.mul_mod, haodd, one_mul, Nat.mod_mod]
  have hpmod2 : p % 2 = 1 := by dsimp only [p]; omega
  have hdm2 : (a * j) % 2 = ((a * j / p) % 2 + (a * j % p) % 2) % 2 := by
    conv_lhs => rw [← hdm]
    rw [Nat.add_mod, Nat.mul_mod, hpmod2, one_mul, Nat.mod_mod]
  by_cases hj : Odd j <;> by_cases hr : Odd (a * j % p)
  · rw [if_pos hj, if_pos hr]
    rw [Nat.odd_iff] at hj hr
    have hq : a * j / p % 2 = 0 := by omega
    simp [hq]
  · rw [if_pos hj, if_neg hr]
    rw [Nat.odd_iff] at hj hr
    have hq : a * j / p % 2 = 1 := by omega
    simp [hq]
  · rw [if_neg hj, if_pos hr]
    rw [Nat.odd_iff] at hj hr
    have hq : a * j / p % 2 = 1 := by omega
    simp [hq]
  · rw [if_neg hj, if_neg hr]
    rw [Nat.odd_iff] at hj hr
    have hq : a * j / p % 2 = 0 := by omega
    simp [hq]

lemma S_eq_triple_tau {n : ℕ} (hp : (2 * n + 1).Prime) :
    let p := 2 * n + 1
    let tau (z : ZMod p) : ℤ := if z = 0 then 0 else if Odd z.val then 1 else -1
    2 * Arxiv.«2501.03234».S p = ∑ a : ZMod p, ∑ j : ZMod p, tau a * tau j * tau (a * j) := by
  dsimp only
  let p := 2 * n + 1
  have : NeZero p := ⟨by dsimp only [p]; omega⟩
  let tau (z : ZMod p) : ℤ := if z = 0 then 0 else if Odd z.val then 1 else -1
  have hSodd : Arxiv.«2501.03234».S p =
      ∑ a ∈ (Ico 1 p).filter Odd, ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) := by
    rw [S_eq p hp, ← Finset.sum_filter_add_sum_filter_not (Ico 1 p) Odd]
    have hzero : ∑ a ∈ (Ico 1 p).filter (fun a => ¬ Odd a), ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      rw [mem_filter, mem_Ico] at ha
      exact row_even p a hp (by omega) ha.1.2 (Nat.not_odd_iff_even.mp ha.2)
    rw [hzero, add_zero]
  have hOuter : ∑ a : ZMod p, ∑ j : ZMod p, tau a * tau j * tau (a * j) =
      ∑ a ∈ Ico 1 p, ∑ j ∈ Ico 1 p, tau (a : ZMod p) * tau (j : ZMod p) * tau ((a : ZMod p) * (j : ZMod p)) := by
    rw [sum_zmod_eq_Ico (fun a => ∑ j : ZMod p, tau a * tau j * tau (a * j)) (by simp [tau])]
    apply Finset.sum_congr rfl
    intro a _
    exact sum_zmod_eq_Ico (fun j => tau (a : ZMod p) * tau j * tau ((a : ZMod p) * j)) (by simp [tau])
  change 2 * Arxiv.«2501.03234».S p = ∑ a : ZMod p, ∑ j : ZMod p, tau a * tau j * tau (a * j)
  rw [hOuter, ← Finset.sum_filter_add_sum_filter_not (Ico 1 p) Odd]
  have heven_eq_odd :
      ∑ a ∈ (Ico 1 p).filter (fun a => ¬ Odd a),
        ∑ j ∈ Ico 1 p, tau (a : ZMod p) * tau (j : ZMod p) * tau ((a : ZMod p) * (j : ZMod p)) =
      ∑ a ∈ (Ico 1 p).filter Odd,
        ∑ j ∈ Ico 1 p, tau (a : ZMod p) * tau (j : ZMod p) * tau ((a : ZMod p) * (j : ZMod p)) := by
    refine Finset.sum_bij (fun a _ => p - a) ?_ ?_ ?_ ?_
    · intro a ha
      rw [mem_filter, mem_Ico] at ha ⊢
      rw [Nat.odd_iff] at ha ⊢
      dsimp only [p] at ha ⊢; omega
    · intro a₁ ha₁ a₂ ha₂ h
      rw [mem_filter, mem_Ico] at ha₁ ha₂
      omega
    · intro b hb
      rw [mem_filter, mem_Ico] at hb
      refine ⟨p - b, ?_, by omega⟩
      rw [mem_filter, mem_Ico]
      rw [Nat.odd_iff] at hb ⊢
      dsimp only [p] at hb ⊢; omega
    · intro a ha
      rw [mem_filter, mem_Ico] at ha
      apply Finset.sum_congr rfl
      intro j _
      have hcast : ((p - a : ℕ) : ZMod p) = -(a : ZMod p) := by
        rw [Nat.cast_sub ha.1.2.le, ZMod.natCast_self, zero_sub]
      rw [hcast, neg_mul]
      have h1 : tau (-(a : ZMod p)) = -tau (a : ZMod p) := tau_neg (n := n) (a : ZMod p)
      have h2 : tau (-((a : ZMod p) * (j : ZMod p))) = -tau ((a : ZMod p) * (j : ZMod p)) :=
        tau_neg (n := n) ((a : ZMod p) * (j : ZMod p))
      rw [h1, h2]
      ring
  rw [heven_eq_odd, ← two_mul, hSodd]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  rw [mem_filter, mem_Ico] at ha
  apply Finset.sum_congr rfl
  intro j hj
  rw [mem_Ico] at hj
  exact pow_div_eq_tau hp ha.1.1 ha.1.2 ha.2 hj.1 hj.2

lemma tau_add_inv_split {n : ℕ} (hp : (2 * n + 1).Prime) (a : ZMod (2 * n + 1)) :
    let p := 2 * n + 1
    let tau (z : ZMod p) : ℤ := if z = 0 then 0 else if Odd z.val then 1 else -1
    let A := Finset.univ.filter (fun x : ZMod p => tau x = 1 ∧ tau x⁻¹ = 1)
    tau a + tau a⁻¹ = (if a ∈ A then 2 else 0) + (if -a ∈ A then -2 else 0) := by
  have : Fact (2 * n + 1).Prime := ⟨hp⟩
  dsimp only
  let p := 2 * n + 1
  let tau (z : ZMod p) : ℤ := if z = 0 then 0 else if Odd z.val then 1 else -1
  let A := Finset.univ.filter (fun x : ZMod p => tau x = 1 ∧ tau x⁻¹ = 1)
  change tau a + tau a⁻¹ = (if a ∈ A then 2 else 0) + (if -a ∈ A then -2 else 0)
  have h1 : tau (-a) = -tau a := tau_neg (n := n) a
  have h2 : tau (-a)⁻¹ = -tau a⁻¹ := by rw [inv_neg]; exact tau_neg (n := n) a⁻¹
  simp only [A, mem_filter, mem_univ, true_and, h1, h2]
  by_cases ha : a = 0
  · subst ha; simp [tau]
  · have hai : a⁻¹ ≠ 0 := inv_ne_zero ha
    have hv1 : tau a = 1 ∨ tau a = -1 := by
      dsimp only [tau]; rw [if_neg ha]; split_ifs <;> simp
    have hv2 : tau a⁻¹ = 1 ∨ tau a⁻¹ = -1 := by
      dsimp only [tau]; rw [if_neg hai]; split_ifs <;> simp
    rcases hv1 with hta | hta <;> rcases hv2 with htai | htai <;> simp [hta, htai]

lemma S_eq_A_sum {n : ℕ} (hp : (2 * n + 1).Prime) :
    let p := 2 * n + 1
    let tau (z : ZMod p) : ℤ := if z = 0 then 0 else if Odd z.val then 1 else -1
    let A := Finset.univ.filter (fun x : ZMod p => tau x = 1 ∧ tau x⁻¹ = 1)
    Arxiv.«2501.03234».S p =
      2 * ∑ a ∈ A, ∑ r ∈ Ico 1 (n + 1), tau (r : ZMod p) * tau (a * (r : ZMod p)) := by
  have : Fact (2 * n + 1).Prime := ⟨hp⟩
  dsimp only
  let p := 2 * n + 1
  let tau (z : ZMod p) : ℤ := if z = 0 then 0 else if Odd z.val then 1 else -1
  let K (a : ZMod p) : ℤ := ∑ x : ZMod p, tau x * tau (a * x)
  let A := Finset.univ.filter (fun x : ZMod p => tau x = 1 ∧ tau x⁻¹ = 1)
  change Arxiv.«2501.03234».S p =
    2 * ∑ a ∈ A, ∑ r ∈ Ico 1 (n + 1), tau (r : ZMod p) * tau (a * (r : ZMod p))
  have hK_neg : ∀ a : ZMod p, K (-a) = -K a := by
    intro a
    dsimp only [K]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [neg_mul]
    have htn : tau (-(a * x)) = -tau (a * x) := tau_neg (n := n) (a * x)
    rw [htn]; ring
  have hK_inv : ∀ a : ZMod p, K a⁻¹ = K a := by
    intro a
    by_cases ha : a = 0
    · subst ha; simp [K]
    · dsimp only [K]
      refine (Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ ?_).symm
      intro x
      simp only [Equiv.mulLeft₀_apply]
      rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul, mul_comm]
  have hK_half : ∀ a : ZMod p, K a = 2 * ∑ r ∈ Ico 1 (n + 1), tau (r : ZMod p) * tau (a * (r : ZMod p)) := by
    intro a
    dsimp only [K]
    rw [sum_zmod_eq_Ico (fun x => tau x * tau (a * x)) (by simp [tau])]
    have hsplit : Ico 1 p = Ico 1 (n + 1) ∪ Ico (n + 1) p := by
      ext r; simp only [mem_Ico, mem_union]; dsimp only [p]; omega
    have hdisj : Disjoint (Ico 1 (n + 1)) (Ico (n + 1) p) := by
      rw [Finset.disjoint_left]; intro r hr1 hr2; rw [mem_Ico] at hr1 hr2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hhi : ∑ r ∈ Ico (n + 1) p, tau (r : ZMod p) * tau (a * (r : ZMod p)) =
        ∑ r ∈ Ico 1 (n + 1), tau (r : ZMod p) * tau (a * (r : ZMod p)) := by
      refine Finset.sum_bij (fun r _ => p - r) ?_ ?_ ?_ ?_
      · intro r hr; rw [mem_Ico] at hr ⊢; dsimp only [p] at hr ⊢; omega
      · intro r₁ hr₁ r₂ hr₂ h; rw [mem_Ico] at hr₁ hr₂; omega
      · intro s hs; rw [mem_Ico] at hs; exact ⟨p - s, by rw [mem_Ico]; dsimp only [p] at hs ⊢; omega, by omega⟩
      · intro r hr
        rw [mem_Ico] at hr
        have hc : ((p - r : ℕ) : ZMod p) = -(r : ZMod p) := by
          rw [Nat.cast_sub hr.2.le, ZMod.natCast_self, zero_sub]
        rw [hc, mul_neg]
        have h1 : tau (-(r : ZMod p)) = -tau (r : ZMod p) := tau_neg (n := n) (r : ZMod p)
        have h2 : tau (-(a * (r : ZMod p))) = -tau (a * (r : ZMod p)) := tau_neg (n := n) (a * (r : ZMod p))
        rw [h1, h2]; ring
    rw [hhi, two_mul]
  have hS2 : 2 * Arxiv.«2501.03234».S p = ∑ a : ZMod p, tau a * K a := by
    have h := S_eq_triple_tau hp
    dsimp only at h
    rw [h]
    apply Finset.sum_congr rfl
    intro a _
    dsimp only [K]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _; ring
  have hSinv : ∑ a : ZMod p, tau a * K a = ∑ a : ZMod p, tau a⁻¹ * K a := by
    refine Fintype.sum_equiv (Equiv.inv (ZMod p)) _ _ ?_
    intro a
    simp only [Equiv.inv_apply, inv_inv]
    rw [hK_inv]
  have h4S : 4 * Arxiv.«2501.03234».S p = ∑ a : ZMod p, (tau a + tau a⁻¹) * K a := by
    have hsum : ∑ a : ZMod p, (tau a + tau a⁻¹) * K a =
        (∑ a : ZMod p, tau a * K a) + ∑ a : ZMod p, tau a⁻¹ * K a := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _; ring
    rw [hsum, ← hSinv, ← hS2]; ring
  have hsplitA : ∑ a : ZMod p, (tau a + tau a⁻¹) * K a = 4 * ∑ a ∈ A, K a := by
    have hstep : ∀ a : ZMod p, (tau a + tau a⁻¹) * K a =
        (if a ∈ A then 2 * K a else 0) + (if -a ∈ A then (-2) * K a else 0) := by
      intro a
      have hs := tau_add_inv_split hp a
      dsimp only at hs
      change tau a + tau a⁻¹ = (if a ∈ A then 2 else 0) + (if -a ∈ A then -2 else 0) at hs
      rw [hs]; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun a _ => hstep a), Finset.sum_add_distrib]
    have hpos : ∑ a : ZMod p, (if a ∈ A then 2 * K a else 0) = 2 * ∑ a ∈ A, K a := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
    have hneg : ∑ a : ZMod p, (if -a ∈ A then (-2) * K a else 0) = 2 * ∑ a ∈ A, K a := by
      have hre : ∑ a : ZMod p, (if -a ∈ A then (-2) * K a else 0) =
          ∑ a : ZMod p, (if a ∈ A then 2 * K a else 0) := by
        refine Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ ?_
        intro a
        simp only [Equiv.neg_apply]
        split_ifs
        · rw [hK_neg]; ring
        · rfl
      rw [hre, hpos]
    rw [hpos, hneg]; ring
  have hSA : Arxiv.«2501.03234».S p = ∑ a ∈ A, K a := by linarith
  rw [hSA, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _ => hK_half a)

lemma c_r_eq_A_sum {n : ℕ} (hp : (2 * n + 1).Prime) {r : ZMod (2 * n + 1)} (_hr : r ≠ 0) :
    let p := 2 * n + 1
    let tau (z : ZMod p) : ℤ := if z = 0 then 0 else if Odd z.val then 1 else -1
    let J (u : ZMod p) : ℤ := tau u⁻¹
    let A := Finset.univ.filter (fun x : ZMod p => tau x = 1 ∧ tau x⁻¹ = 1)
    ∑ u : ZMod p, (J u - J (u - 1)) * (J (u * r⁻¹) - J ((u - 1) * r⁻¹)) =
      2 * tau r + 4 * ∑ a ∈ A, (tau (r - a * r) - tau (r + a * r)) := by
  have : Fact (2 * n + 1).Prime := ⟨hp⟩
  have hn1 : 1 ≤ n := by have := hp.two_le; omega
  dsimp only
  let p := 2 * n + 1
  let tau (z : ZMod p) : ℤ := if z = 0 then 0 else if Odd z.val then 1 else -1
  let J (u : ZMod p) : ℤ := tau u⁻¹
  let A := Finset.univ.filter (fun x : ZMod p => tau x = 1 ∧ tau x⁻¹ = 1)
  change ∑ u : ZMod p, (J u - J (u - 1)) * (J (u * r⁻¹) - J ((u - 1) * r⁻¹)) =
    2 * tau r + 4 * ∑ a ∈ A, (tau (r - a * r) - tau (r + a * r))
  have hJ_neg : ∀ u : ZMod p, J (-u) = -J u := by
    intro u; dsimp only [J]; rw [inv_neg]; exact tau_neg (n := n) u⁻¹
  have hexp : ∑ u : ZMod p, (J u - J (u - 1)) * (J (u * r⁻¹) - J ((u - 1) * r⁻¹)) =
      (∑ u : ZMod p, J u * J (u * r⁻¹)) +
      (∑ u : ZMod p, J (u - 1) * J ((u - 1) * r⁻¹)) -
      (∑ u : ZMod p, J u * J ((u - 1) * r⁻¹)) -
      (∑ u : ZMod p, J (u - 1) * J (u * r⁻¹)) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro u _; ring
  have hdiag2 : ∑ u : ZMod p, J (u - 1) * J ((u - 1) * r⁻¹) = ∑ u : ZMod p, J u * J (u * r⁻¹) :=
    Fintype.sum_equiv (Equiv.subRight (1 : ZMod p)) _ _ (fun _ => rfl)
  have hcross_eq : ∑ u : ZMod p, J u * J ((u - 1) * r⁻¹) = ∑ u : ZMod p, J (u - 1) * J (u * r⁻¹) := by
    refine Fintype.sum_equiv (Equiv.subLeft (1 : ZMod p)) _ _ ?_
    intro u
    simp only [Equiv.subLeft_apply]
    have e1 : (1 - u) - 1 = -u := by ring
    have e2 : (u - 1) * r⁻¹ = -((1 - u) * r⁻¹) := by ring
    rw [e1, e2, hJ_neg u, hJ_neg ((1 - u) * r⁻¹)]
    ring
  have hdiag1 : ∑ u : ZMod p, J u * J (u * r⁻¹) = ∑ c : ZMod p, tau (r * c) * tau c := by
    refine Fintype.sum_equiv (Equiv.inv (ZMod p)) _ _ ?_
    intro u
    simp only [Equiv.inv_apply, J, mul_inv]
    rw [inv_inv, mul_comm u⁻¹ r, mul_comm (tau u⁻¹)]
  have hcross1 : -(∑ u : ZMod p, J (u - 1) * J (u * r⁻¹)) = ∑ c : ZMod p, tau (r * c) * J (1 - c) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.inv (ZMod p)) _ _ ?_
    intro u
    simp only [Equiv.inv_apply]
    by_cases hu0 : u = 0
    · subst hu0; simp [J, tau]
    · by_cases hu1 : u = 1
      · subst hu1; simp [J, tau]
      · have hc0 : u⁻¹ ≠ 0 := inv_ne_zero hu0
        have hc1 : u⁻¹ ≠ 1 := by
          intro h; apply hu1; rw [← inv_inv u, h, inv_one]
        have h1mc : 1 - u⁻¹ ≠ 0 := sub_ne_zero.mpr hc1.symm
        have h1mc1 : 1 - u⁻¹ ≠ 1 := by intro h; apply hc0; linear_combination -h
        have hy0 : (1 - u⁻¹)⁻¹ ≠ 0 := inv_ne_zero h1mc
        have hy1 : (1 - u⁻¹)⁻¹ ≠ 1 := by
          intro h; apply h1mc1; rw [← inv_inv (1 - u⁻¹), h, inv_one]
        have halg : (u - 1)⁻¹ = (1 - u⁻¹)⁻¹ - 1 := by
          have hu1' : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
          apply mul_left_cancel₀ hu1'
          have hmul : (u - 1) * (1 - u⁻¹)⁻¹ = u := by
            rw [show u - 1 = u * (1 - u⁻¹) by rw [mul_sub, mul_one, mul_inv_cancel₀ hu0],
              mul_assoc, mul_inv_cancel₀ h1mc, mul_one]
          rw [mul_inv_cancel₀ hu1', mul_sub, mul_one, hmul]
          ring
        have hJeq : -J (u - 1) = J (1 - u⁻¹) := by
          dsimp only [J]
          rw [halg]
          have hsub : tau ((1 - u⁻¹)⁻¹ - 1) = -tau (1 - u⁻¹)⁻¹ := tau_sub_one hn1 (1 - u⁻¹)⁻¹ hy0 hy1
          rw [hsub, neg_neg]
        have hJ2 : J (u * r⁻¹) = tau (r * u⁻¹) := by
          dsimp only [J]; rw [mul_inv, inv_inv, mul_comm u⁻¹ r]
        rw [hJ2]
        linear_combination tau (r * u⁻¹) * hJeq
  have h2sum : ∑ u : ZMod p, (J u - J (u - 1)) * (J (u * r⁻¹) - J ((u - 1) * r⁻¹)) =
      2 * ∑ c : ZMod p, tau (r * c) * (tau c + J (1 - c)) := by
    rw [hexp, hdiag2, hcross_eq]
    have hc : ∑ c : ZMod p, tau (r * c) * (tau c + J (1 - c)) =
        (∑ c : ZMod p, tau (r * c) * tau c) + ∑ c : ZMod p, tau (r * c) * J (1 - c) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro c _; ring
    rw [hc, ← hdiag1, ← hcross1]
    ring
  rw [h2sum]
  have hre : ∑ c : ZMod p, tau (r * c) * (tau c + J (1 - c)) =
      ∑ a : ZMod p, tau (r * (1 - a)) * (tau (1 - a) + J a) := by
    refine Fintype.sum_equiv (Equiv.subLeft (1 : ZMod p)) _ _ ?_
    intro c
    simp only [Equiv.subLeft_apply]
    rw [show (1 : ZMod p) - (1 - c) = c by ring]
  rw [hre]
  have hterm : ∀ a : ZMod p, tau (r * (1 - a)) * (tau (1 - a) + J a) =
      (if a = 0 then tau r else 0) + tau (r * (1 - a)) * (tau a + tau a⁻¹) := by
    intro a
    by_cases ha0 : a = 0
    · subst ha0; simp [tau, J]
      have h1v : (1 : ZMod p).val = 1 := ZMod.val_natCast_of_lt (by dsimp only [p]; omega)
      simp [h1v]
    · by_cases ha1 : a = 1
      · subst ha1; simp [tau]
      · simp only [ha0, ↓reduceIte, zero_add]
        have h1 : tau (1 - a) = tau a := tau_one_sub hn1 a ha0 ha1
        rw [h1]
  rw [Finset.sum_congr rfl (fun a _ => hterm a), Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', mem_univ, ↓reduceIte]
  have hsplit : ∑ a : ZMod p, tau (r * (1 - a)) * (tau a + tau a⁻¹) =
      2 * ∑ a ∈ A, (tau (r - a * r) - tau (r + a * r)) := by
    have hs : ∀ a : ZMod p, tau (r * (1 - a)) * (tau a + tau a⁻¹) =
        (if a ∈ A then 2 * tau (r - a * r) else 0) +
        (if -a ∈ A then (-2) * tau (r * (1 - a)) else 0) := by
      intro a
      have hsp := tau_add_inv_split hp a
      dsimp only at hsp
      change tau a + tau a⁻¹ = (if a ∈ A then 2 else 0) + (if -a ∈ A then -2 else 0) at hsp
      rw [hsp]
      have e : r * (1 - a) = r - a * r := by ring
      split_ifs <;> simp only [e] <;> ring
    rw [Finset.sum_congr rfl (fun a _ => hs a), Finset.sum_add_distrib]
    have h1 : ∑ a : ZMod p, (if a ∈ A then 2 * tau (r - a * r) else 0) =
        2 * ∑ a ∈ A, tau (r - a * r) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
    have h2 : ∑ a : ZMod p, (if -a ∈ A then (-2) * tau (r * (1 - a)) else 0) =
        -(2 * ∑ a ∈ A, tau (r + a * r)) := by
      have hre2 : ∑ a : ZMod p, (if -a ∈ A then (-2) * tau (r * (1 - a)) else 0) =
          ∑ a : ZMod p, (if a ∈ A then (-2) * tau (r + a * r) else 0) := by
        refine Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ ?_
        intro a
        simp only [Equiv.neg_apply]
        rw [show r * (1 - a) = r + -a * r by ring]
      rw [hre2, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
      ring
    rw [h1, h2, Finset.sum_sub_distrib]; ring
  rw [hsplit]; ring

lemma diff_tau_eq {n r : ℕ} (hp : (2 * n + 1).Prime)
    (hr1 : 1 ≤ r) (hrn : r ≤ n) {a : ZMod (2 * n + 1)} (ha : a ≠ 0) :
    let p := 2 * n + 1
    let tau (z : ZMod p) : ℤ := if z = 0 then 0 else if Odd z.val then 1 else -1
    let y := a * (r : ZMod p)
    let s := min y.val (p - y.val)
    tau ((r : ZMod p) - y) - tau ((r : ZMod p) + y) =
      tau (r : ZMod p) * tau y * (if r < s then 2 else if r = s then 1 else 0) := by
  have : Fact (2 * n + 1).Prime := ⟨hp⟩
  dsimp only
  let p := 2 * n + 1
  let tau (z : ZMod p) : ℤ := if z = 0 then 0 else if Odd z.val then 1 else -1
  let y := a * (r : ZMod p)
  change tau ((r : ZMod p) - y) - tau ((r : ZMod p) + y) =
    tau (r : ZMod p) * tau y *
      (if r < min y.val (p - y.val) then 2 else if r = min y.val (p - y.val) then 1 else 0)
  have hr0 : (r : ZMod p) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by dsimp only [p]; omega), ZMod.val_zero] at this
    omega
  have hy0 : y ≠ 0 := mul_ne_zero ha hr0
  have hpos_case : ∀ (u v : ℕ), 1 ≤ u → u ≤ n → 1 ≤ v → v ≤ n →
      tau ((u : ZMod p) - (v : ZMod p)) - tau ((u : ZMod p) + (v : ZMod p)) =
        tau (u : ZMod p) * tau (v : ZMod p) * (if u < v then 2 else if u = v then 1 else 0) := by
    intro u v hu1 hun hv1 hvn
    have hadd : (u : ZMod p) + (v : ZMod p) = ((u + v : ℕ) : ZMod p) := (Nat.cast_add u v).symm
    have htau_u : tau (u : ZMod p) = if Odd u then 1 else -1 := tau_natCast hu1 (by omega)
    have htau_v : tau (v : ZMod p) = if Odd v then 1 else -1 := tau_natCast hv1 (by omega)
    have htau_add : tau ((u : ZMod p) + (v : ZMod p)) = -(tau (u : ZMod p) * tau (v : ZMod p)) := by
      rw [hadd]
      have hta : tau ((u + v : ℕ) : ZMod p) = if Odd (u + v) then 1 else -1 :=
        tau_natCast (by omega) (by omega)
      rw [hta, htau_u, htau_v]
      by_cases hou : Odd u <;> by_cases hov : Odd v
      · have hne : ¬ Odd (u + v) := by rw [Nat.odd_iff] at hou hov ⊢; omega
        simp [hou, hov, hne]
      · have ho : Odd (u + v) := by rw [Nat.odd_iff] at hou hov ⊢; omega
        simp [hou, hov, ho]
      · have ho : Odd (u + v) := by rw [Nat.odd_iff] at hou hov ⊢; omega
        simp [hou, hov, ho]
      · have hne : ¬ Odd (u + v) := by rw [Nat.odd_iff] at hou hov ⊢; omega
        simp [hou, hov, hne]
    by_cases hlt : u < v
    · have hsub : (u : ZMod p) - (v : ZMod p) = -((v - u : ℕ) : ZMod p) := by
        rw [Nat.cast_sub hlt.le]; ring
      have htau_sub : tau ((u : ZMod p) - (v : ZMod p)) = tau (u : ZMod p) * tau (v : ZMod p) := by
        rw [hsub]
        have htn : tau (-((v - u : ℕ) : ZMod p)) = -tau ((v - u : ℕ) : ZMod p) :=
          tau_neg (n := n) _
        have htc : tau ((v - u : ℕ) : ZMod p) = if Odd (v - u) then 1 else -1 :=
          tau_natCast (by omega) (by omega)
        rw [htn, htc, htau_u, htau_v]
        by_cases hou : Odd u <;> by_cases hov : Odd v
        · have hne : ¬ Odd (v - u) := by rw [Nat.odd_iff] at hou hov ⊢; omega
          simp [hou, hov, hne]
        · have ho : Odd (v - u) := by rw [Nat.odd_iff] at hou hov ⊢; omega
          simp [hou, hov, ho]
        · have ho : Odd (v - u) := by rw [Nat.odd_iff] at hou hov ⊢; omega
          simp [hou, hov, ho]
        · have hne : ¬ Odd (v - u) := by rw [Nat.odd_iff] at hou hov ⊢; omega
          simp [hou, hov, hne]
      rw [if_pos hlt, htau_sub, htau_add]; ring
    · by_cases heq : u = v
      · subst heq
        rw [if_neg hlt, if_pos rfl, sub_self]
        have h0 : tau 0 = 0 := by simp [tau]
        rw [h0, htau_add]; ring
      · have hgt : v < u := by omega
        have hsub : (u : ZMod p) - (v : ZMod p) = ((u - v : ℕ) : ZMod p) :=
          (Nat.cast_sub hgt.le).symm
        have htau_sub : tau ((u : ZMod p) - (v : ZMod p)) = -(tau (u : ZMod p) * tau (v : ZMod p)) := by
          rw [hsub]
          have htc : tau ((u - v : ℕ) : ZMod p) = if Odd (u - v) then 1 else -1 :=
            tau_natCast (by omega) (by omega)
          rw [htc, htau_u, htau_v]
          by_cases hou : Odd u <;> by_cases hov : Odd v
          · have hne : ¬ Odd (u - v) := by rw [Nat.odd_iff] at hou hov ⊢; omega
            simp [hou, hov, hne]
          · have ho : Odd (u - v) := by rw [Nat.odd_iff] at hou hov ⊢; omega
            simp [hou, hov, ho]
          · have ho : Odd (u - v) := by rw [Nat.odd_iff] at hou hov ⊢; omega
            simp [hou, hov, ho]
          · have hne : ¬ Odd (u - v) := by rw [Nat.odd_iff] at hou hov ⊢; omega
            simp [hou, hov, hne]
        rw [if_neg hlt, if_neg heq, htau_sub, htau_add]; ring
  have hy_pos : 1 ≤ y.val := Nat.pos_of_ne_zero (fun h => hy0 ((ZMod.val_eq_zero y).mp h))
  have hy_lt : y.val < p := y.val_lt
  by_cases hle : y.val ≤ n
  · have hs : min y.val (p - y.val) = y.val := min_eq_left (by dsimp only [p]; omega)
    rw [hs]
    have hycast : (y.val : ZMod p) = y := ZMod.natCast_zmod_val y
    have h := hpos_case r y.val hr1 hrn hy_pos hle
    simpa only [hycast] using h
  · have hs : min y.val (p - y.val) = p - y.val := min_eq_right (by dsimp only [p]; omega)
    rw [hs]
    have hneg_val : ((p - y.val : ℕ) : ZMod p) = -y := by
      rw [Nat.cast_sub hy_lt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
    have h := hpos_case r (p - y.val) hr1 hrn (by dsimp only [p] at hy_lt ⊢; omega) (by dsimp only [p] at hy_lt ⊢; omega)
    rw [hneg_val] at h
    have htn : tau (-y) = -tau y := tau_neg (n := n) y
    rw [htn, sub_neg_eq_add, ← sub_eq_add_neg] at h
    linarith

lemma sum_involution_pair {n : ℕ} (hp : (2 * n + 1).Prime) (g : ℕ → ℕ → ℤ) :
    let p := 2 * n + 1
    let tau (z : ZMod p) : ℤ := if z = 0 then 0 else if Odd z.val then 1 else -1
    let A := Finset.univ.filter (fun x : ZMod p => tau x = 1 ∧ tau x⁻¹ = 1)
    let absZ (z : ZMod p) : ℕ := min z.val (p - z.val)
    2 * ∑ a ∈ A, ∑ r ∈ Ico 1 (n + 1), tau (r : ZMod p) * tau (a * (r : ZMod p)) * g r (absZ (a * (r : ZMod p))) =
      ∑ a ∈ A, ∑ r ∈ Ico 1 (n + 1),
        tau (r : ZMod p) * tau (a * (r : ZMod p)) *
          (g r (absZ (a * (r : ZMod p))) + g (absZ (a * (r : ZMod p))) r) := by
  have : Fact (2 * n + 1).Prime := ⟨hp⟩
  dsimp only
  let p := 2 * n + 1
  let tau (z : ZMod p) : ℤ := if z = 0 then 0 else if Odd z.val then 1 else -1
  let A := Finset.univ.filter (fun x : ZMod p => tau x = 1 ∧ tau x⁻¹ = 1)
  let absZ (z : ZMod p) : ℕ := min z.val (p - z.val)
  change 2 * ∑ a ∈ A, ∑ r ∈ Ico 1 (n + 1), tau (r : ZMod p) * tau (a * (r : ZMod p)) * g r (absZ (a * (r : ZMod p))) =
    ∑ a ∈ A, ∑ r ∈ Ico 1 (n + 1),
      tau (r : ZMod p) * tau (a * (r : ZMod p)) *
        (g r (absZ (a * (r : ZMod p))) + g (absZ (a * (r : ZMod p))) r)
  have hswap :
      ∑ x ∈ A ×ˢ Ico 1 (n + 1),
        tau (x.2 : ZMod p) * tau (x.1 * (x.2 : ZMod p)) * g x.2 (absZ (x.1 * (x.2 : ZMod p))) =
      ∑ x ∈ A ×ˢ Ico 1 (n + 1),
        tau (x.2 : ZMod p) * tau (x.1 * (x.2 : ZMod p)) * g (absZ (x.1 * (x.2 : ZMod p))) x.2 := by
    have hmem : ∀ x ∈ A ×ˢ Ico 1 (n + 1),
        (x.1⁻¹, absZ (x.1 * (x.2 : ZMod p))) ∈ A ×ˢ Ico 1 (n + 1) := by
      intro x hx
      rw [mem_product, mem_filter, mem_Ico] at hx ⊢
      have ha0 : x.1 ≠ 0 := by
        intro h; rw [h] at hx; simp [tau] at hx
      have hr0 : (x.2 : ZMod p) ≠ 0 := by
        intro h
        have := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by dsimp only [p]; omega), ZMod.val_zero] at this
        omega
      have hy0 : x.1 * (x.2 : ZMod p) ≠ 0 := mul_ne_zero ha0 hr0
      have hy_pos : 1 ≤ (x.1 * (x.2 : ZMod p)).val :=
        Nat.pos_of_ne_zero (fun h => hy0 ((ZMod.val_eq_zero _).mp h))
      have hy_lt : (x.1 * (x.2 : ZMod p)).val < p := (x.1 * (x.2 : ZMod p)).val_lt
      refine ⟨⟨mem_univ _, hx.1.2.2, by rw [inv_inv]; exact hx.1.2.1⟩, ?_, ?_⟩
      · dsimp only [absZ, p] at hy_lt ⊢; omega
      · dsimp only [absZ, p] at hy_lt ⊢; omega
    have hrel : ∀ x ∈ A ×ˢ Ico 1 (n + 1),
        ((absZ (x.1 * (x.2 : ZMod p)) : ZMod p) = x.1 * (x.2 : ZMod p) ∨
         (absZ (x.1 * (x.2 : ZMod p)) : ZMod p) = -(x.1 * (x.2 : ZMod p))) := by
      intro x _
      set y := x.1 * (x.2 : ZMod p)
      have hy_lt : y.val < p := y.val_lt
      by_cases hle : y.val ≤ n
      · left; dsimp only [absZ]; rw [min_eq_left (by dsimp only [p]; omega), ZMod.natCast_zmod_val]
      · right; dsimp only [absZ]
        rw [min_eq_right (by dsimp only [p]; omega), Nat.cast_sub hy_lt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
    have hinv : ∀ x ∈ A ×ˢ Ico 1 (n + 1),
        ((x.1⁻¹)⁻¹, absZ (x.1⁻¹ * (absZ (x.1 * (x.2 : ZMod p)) : ZMod p))) = x := by
      intro x hx
      have hx' := hx
      rw [mem_product, mem_filter, mem_Ico] at hx'
      have ha0 : x.1 ≠ 0 := by intro h; rw [h] at hx'; simp [tau] at hx'
      have hcast : (x.2 : ZMod p).val = x.2 := ZMod.val_natCast_of_lt (by dsimp only [p]; omega)
      rcases hrel x hx with h | h
      · apply Prod.ext (inv_inv x.1)
        rw [h, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
        dsimp only [absZ, p]; rw [hcast]; omega
      · apply Prod.ext (inv_inv x.1)
        rw [h, mul_neg, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
        have hr0 : (x.2 : ZMod p) ≠ 0 := by
          intro hz; have := congrArg ZMod.val hz; rw [hcast, ZMod.val_zero] at this; omega
        dsimp only [absZ]
        rw [val_neg_eq hr0, hcast]; dsimp only [p]; omega
    refine Finset.sum_bij' (fun x _ => (x.1⁻¹, absZ (x.1 * (x.2 : ZMod p))))
      (fun x _ => (x.1⁻¹, absZ (x.1 * (x.2 : ZMod p)))) hmem hmem hinv hinv ?_
    intro x hx
    have hx' := hx
    rw [mem_product, mem_filter, mem_Ico] at hx'
    have ha0 : x.1 ≠ 0 := by intro h; rw [h] at hx'; simp [tau] at hx'
    have hinv_snd : absZ (x.1⁻¹ * (absZ (x.1 * (x.2 : ZMod p)) : ZMod p)) = x.2 :=
      congrArg Prod.snd (hinv x hx)
    rw [hinv_snd]
    rcases hrel x hx with h | h
    · rw [h, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul, mul_comm (tau (x.2 : ZMod p))]
    · rw [h, mul_neg, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
      have h1 : tau (-(x.1 * (x.2 : ZMod p))) = -tau (x.1 * (x.2 : ZMod p)) := tau_neg (n := n) _
      have h2 : tau (-(x.2 : ZMod p)) = -tau (x.2 : ZMod p) := tau_neg (n := n) _
      rw [h1, h2]; ring
  simp_rw [← Finset.sum_product']
  have hadd : ∑ x ∈ A ×ˢ Ico 1 (n + 1),
        tau (x.2 : ZMod p) * tau (x.1 * (x.2 : ZMod p)) *
          (g x.2 (absZ (x.1 * (x.2 : ZMod p))) + g (absZ (x.1 * (x.2 : ZMod p))) x.2) =
      (∑ x ∈ A ×ˢ Ico 1 (n + 1),
        tau (x.2 : ZMod p) * tau (x.1 * (x.2 : ZMod p)) * g x.2 (absZ (x.1 * (x.2 : ZMod p)))) +
      (∑ x ∈ A ×ˢ Ico 1 (n + 1),
        tau (x.2 : ZMod p) * tau (x.1 * (x.2 : ZMod p)) * g (absZ (x.1 * (x.2 : ZMod p))) x.2) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _; ring
  rw [hadd, ← hswap, two_mul]

lemma min_tau_eq_phi {n r : ℕ} (hp : (2 * n + 1).Prime)
    (hr1 : 1 ≤ r) (hrn : r ≤ n) {a : ZMod (2 * n + 1)} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ham1 : a ≠ -1) :
    let p := 2 * n + 1
    let tau (z : ZMod p) : ℤ := if z = 0 then 0 else if Odd z.val then 1 else -1
    let phi (z : ZMod p) : ℤ := tau z * (2 * (z.val : ℤ) - (p : ℤ))
    let y := a * (r : ZMod p)
    let s := min y.val (p - y.val)
    4 * (min r s : ℤ) * tau (r : ZMod p) * tau y =
      phi ((1 - a) * (r : ZMod p)) - phi ((1 + a) * (r : ZMod p)) := by
  have : Fact (2 * n + 1).Prime := ⟨hp⟩
  dsimp only
  let p := 2 * n + 1
  let tau (z : ZMod p) : ℤ := if z = 0 then 0 else if Odd z.val then 1 else -1
  let phi (z : ZMod p) : ℤ := tau z * (2 * (z.val : ℤ) - (p : ℤ))
  let y := a * (r : ZMod p)
  change 4 * (min (r : ℤ) ((min y.val (p - y.val) : ℕ) : ℤ)) * tau (r : ZMod p) * tau y =
    phi ((1 - a) * (r : ZMod p)) - phi ((1 + a) * (r : ZMod p))
  have hphi_neg : ∀ z : ZMod p, phi (-z) = phi z := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp [phi, tau]
    · dsimp only [phi]
      have htn : tau (-z) = -tau z := tau_neg (n := n) z
      rw [htn, val_neg_eq hz, Nat.cast_sub z.val_lt.le]
      dsimp only [p]; push_cast; ring
  have hpos_case : ∀ (u v : ℕ), 1 ≤ u → u ≤ n → 1 ≤ v → v ≤ n → u ≠ v →
      4 * (min u v : ℤ) * tau (u : ZMod p) * tau (v : ZMod p) =
        phi ((u : ZMod p) - (v : ZMod p)) - phi ((u : ZMod p) + (v : ZMod p)) := by
    intro u v hu1 hun hv1 hvn hne
    have htau_u : tau (u : ZMod p) = if Odd u then 1 else -1 := tau_natCast hu1 (by omega)
    have htau_v : tau (v : ZMod p) = if Odd v then 1 else -1 := tau_natCast hv1 (by omega)
    have hadd_cast : (u : ZMod p) + (v : ZMod p) = ((u + v : ℕ) : ZMod p) := (Nat.cast_add u v).symm
    have hadd_val : ((u : ZMod p) + (v : ZMod p)).val = u + v := by
      rw [hadd_cast, ZMod.val_natCast_of_lt (by dsimp only [p]; omega)]
    have htau_add : tau ((u : ZMod p) + (v : ZMod p)) = -(tau (u : ZMod p) * tau (v : ZMod p)) := by
      rw [hadd_cast]
      have hta : tau ((u + v : ℕ) : ZMod p) = if Odd (u + v) then 1 else -1 :=
        tau_natCast (by omega) (by omega)
      rw [hta, htau_u, htau_v]
      by_cases hou : Odd u <;> by_cases hov : Odd v
      · have h : ¬ Odd (u + v) := by rw [Nat.odd_iff] at hou hov ⊢; omega
        simp [hou, hov, h]
      · have h : Odd (u + v) := by rw [Nat.odd_iff] at hou hov ⊢; omega
        simp [hou, hov, h]
      · have h : Odd (u + v) := by rw [Nat.odd_iff] at hou hov ⊢; omega
        simp [hou, hov, h]
      · have h : ¬ Odd (u + v) := by rw [Nat.odd_iff] at hou hov ⊢; omega
        simp [hou, hov, h]
    have hphi_add : phi ((u : ZMod p) + (v : ZMod p)) =
        -(tau (u : ZMod p) * tau (v : ZMod p)) * (2 * ((u + v : ℕ) : ℤ) - (p : ℤ)) := by
      dsimp only [phi]; rw [htau_add, hadd_val]
    have hdiff_phi : ∀ (a' b' : ℕ), 1 ≤ b' → b' < a' → a' ≤ n →
        phi ((a' : ZMod p) - (b' : ZMod p)) =
          -(tau (a' : ZMod p) * tau (b' : ZMod p)) * (2 * ((a' - b' : ℕ) : ℤ) - (p : ℤ)) := by
      intro a' b' hb1 hba han
      have hc : (a' : ZMod p) - (b' : ZMod p) = ((a' - b' : ℕ) : ZMod p) := (Nat.cast_sub hba.le).symm
      have hv : ((a' : ZMod p) - (b' : ZMod p)).val = a' - b' := by
        rw [hc, ZMod.val_natCast_of_lt (by dsimp only [p]; omega)]
      have hta' : tau (a' : ZMod p) = if Odd a' then 1 else -1 := tau_natCast (by omega) (by omega)
      have htb' : tau (b' : ZMod p) = if Odd b' then 1 else -1 := tau_natCast (by omega) (by omega)
      have htd : tau ((a' : ZMod p) - (b' : ZMod p)) = -(tau (a' : ZMod p) * tau (b' : ZMod p)) := by
        rw [hc]
        have htc : tau ((a' - b' : ℕ) : ZMod p) = if Odd (a' - b') then 1 else -1 :=
          tau_natCast (by omega) (by omega)
        rw [htc, hta', htb']
        by_cases hoa : Odd a' <;> by_cases hob : Odd b'
        · have h : ¬ Odd (a' - b') := by rw [Nat.odd_iff] at hoa hob ⊢; omega
          simp [hoa, hob, h]
        · have h : Odd (a' - b') := by rw [Nat.odd_iff] at hoa hob ⊢; omega
          simp [hoa, hob, h]
        · have h : Odd (a' - b') := by rw [Nat.odd_iff] at hoa hob ⊢; omega
          simp [hoa, hob, h]
        · have h : ¬ Odd (a' - b') := by rw [Nat.odd_iff] at hoa hob ⊢; omega
          simp [hoa, hob, h]
      dsimp only [phi]; rw [htd, hv]
    by_cases hlt : u < v
    · have hmin : (min u v : ℤ) = (u : ℤ) := min_eq_left (Int.ofNat_le.mpr hlt.le)
      have hsub : phi ((u : ZMod p) - (v : ZMod p)) = phi ((v : ZMod p) - (u : ZMod p)) := by
        rw [← hphi_neg ((u : ZMod p) - (v : ZMod p)), neg_sub]
      rw [hmin, hsub, hdiff_phi v u hu1 hlt hvn, hphi_add]
      push_cast [Nat.cast_sub hlt.le]
      ring
    · have hgt : v < u := by omega
      have hmin : (min u v : ℤ) = (v : ℤ) := min_eq_right (Int.ofNat_le.mpr hgt.le)
      rw [hmin, hdiff_phi u v hv1 hgt hun, hphi_add]
      push_cast [Nat.cast_sub hgt.le]
      ring
  have hr0 : (r : ZMod p) ≠ 0 := by
    intro h; have := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by dsimp only [p]; omega), ZMod.val_zero] at this; omega
  have hy0 : y ≠ 0 := mul_ne_zero ha0 hr0
  have hy_pos : 1 ≤ y.val := Nat.pos_of_ne_zero (fun h => hy0 ((ZMod.val_eq_zero y).mp h))
  have hy_lt : y.val < p := y.val_lt
  have h1a : (1 - a) * (r : ZMod p) = (r : ZMod p) - y := by dsimp only [y]; ring
  have h2a : (1 + a) * (r : ZMod p) = (r : ZMod p) + y := by dsimp only [y]; ring
  rw [h1a, h2a]
  by_cases hle : y.val ≤ n
  · have hs : min y.val (p - y.val) = y.val := min_eq_left (by dsimp only [p]; omega)
    have hne : r ≠ y.val := by
      intro h
      have : (r : ZMod p) = y := by rw [h, ZMod.natCast_zmod_val]
      have : (1 - a) * (r : ZMod p) = 0 := by rw [h1a, this, sub_self]
      have : 1 - a = 0 := (mul_eq_zero.mp this).resolve_right hr0
      exact ha1 (by linear_combination -this)
    rw [hs]
    have hyc : (y.val : ZMod p) = y := ZMod.natCast_zmod_val y
    simpa only [hyc] using hpos_case r y.val hr1 hrn hy_pos hle hne
  · have hs : min y.val (p - y.val) = p - y.val := min_eq_right (by dsimp only [p]; omega)
    have hnegc : ((p - y.val : ℕ) : ZMod p) = -y := by
      rw [Nat.cast_sub hy_lt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
    have hne : r ≠ p - y.val := by
      intro h
      have : (r : ZMod p) = -y := by rw [h, hnegc]
      have : (1 + a) * (r : ZMod p) = 0 := by rw [h2a, this, neg_add_cancel]
      have : 1 + a = 0 := (mul_eq_zero.mp this).resolve_right hr0
      exact ham1 (by linear_combination this)
    rw [hs]
    have h := hpos_case r (p - y.val) hr1 hrn (by dsimp only [p] at hy_lt ⊢; omega) (by dsimp only [p] at hy_lt ⊢; omega) hne
    rw [hnegc] at h
    have htn : tau (-y) = -tau y := tau_neg (n := n) y
    rw [htn, sub_neg_eq_add, ← sub_eq_add_neg] at h
    linarith

lemma sum_phi_cancel {n : ℕ} (hp : (2 * n + 1).Prime)
    {a : ZMod (2 * n + 1)} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ham1 : a ≠ -1) :
    let p := 2 * n + 1
    let tau (z : ZMod p) : ℤ := if z = 0 then 0 else if Odd z.val then 1 else -1
    let absZ (z : ZMod p) : ℕ := min z.val (p - z.val)
    4 * ∑ r ∈ Ico 1 (n + 1), (min r (absZ (a * (r : ZMod p))) : ℤ) * tau (r : ZMod p) * tau (a * (r : ZMod p)) = 0 := by
  have : Fact (2 * n + 1).Prime := ⟨hp⟩
  dsimp only
  let p := 2 * n + 1
  let tau (z : ZMod p) : ℤ := if z = 0 then 0 else if Odd z.val then 1 else -1
  let phi (z : ZMod p) : ℤ := tau z * (2 * (z.val : ℤ) - (p : ℤ))
  change 4 * ∑ r ∈ Ico 1 (n + 1),
    (min (r : ℤ) ((min (a * (r : ZMod p)).val (p - (a * (r : ZMod p)).val) : ℕ) : ℤ)) *
      tau (r : ZMod p) * tau (a * (r : ZMod p)) = 0
  have hphi_neg : ∀ z : ZMod p, phi (-z) = phi z := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp [phi, tau]
    · dsimp only [phi]
      have htn : tau (-z) = -tau z := tau_neg (n := n) z
      rw [htn, val_neg_eq hz, Nat.cast_sub z.val_lt.le]
      dsimp only [p]; push_cast; ring
  have hphi_sum : ∀ (c : ZMod p), c ≠ 0 →
      2 * ∑ r ∈ Ico 1 (n + 1), phi (c * (r : ZMod p)) = ∑ z : ZMod p, phi z := by
    intro c hc
    have hbij : ∑ z : ZMod p, phi z = ∑ x : ZMod p, phi (c * x) :=
      (Fintype.sum_equiv (Equiv.mulLeft₀ c hc) (fun x => phi (c * x)) phi (fun _ => rfl)).symm
    rw [hbij, sum_zmod_eq_Ico (fun x => phi (c * x)) (by simp [phi, tau])]
    have hsplit : Ico 1 p = Ico 1 (n + 1) ∪ Ico (n + 1) p := by
      ext r; simp only [mem_Ico, mem_union]; dsimp only [p]; omega
    have hdisj : Disjoint (Ico 1 (n + 1)) (Ico (n + 1) p) := by
      rw [Finset.disjoint_left]; intro r hr1 hr2; rw [mem_Ico] at hr1 hr2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hhi : ∑ r ∈ Ico (n + 1) p, phi (c * (r : ZMod p)) = ∑ r ∈ Ico 1 (n + 1), phi (c * (r : ZMod p)) := by
      refine Finset.sum_bij (fun r _ => p - r) ?_ ?_ ?_ ?_
      · intro r hr; rw [mem_Ico] at hr ⊢; dsimp only [p] at hr ⊢; omega
      · intro r₁ hr₁ r₂ hr₂ h; rw [mem_Ico] at hr₁ hr₂; omega
      · intro s hs; rw [mem_Ico] at hs; exact ⟨p - s, by rw [mem_Ico]; dsimp only [p] at hs ⊢; omega, by omega⟩
      · intro r hr
        rw [mem_Ico] at hr
        have hc' : ((p - r : ℕ) : ZMod p) = -(r : ZMod p) := by
          rw [Nat.cast_sub hr.2.le, ZMod.natCast_self, zero_sub]
        rw [hc', mul_neg, hphi_neg]
    rw [hhi, two_mul]
  rw [Finset.mul_sum]
  have hstep : ∀ r ∈ Ico 1 (n + 1),
      4 * (min (r : ℤ) ((min (a * (r : ZMod p)).val (p - (a * (r : ZMod p)).val) : ℕ) : ℤ) *
        tau (r : ZMod p) * tau (a * (r : ZMod p))) =
      phi ((1 - a) * (r : ZMod p)) - phi ((1 + a) * (r : ZMod p)) := by
    intro r hr
    rw [mem_Ico] at hr
    have h := min_tau_eq_phi hp hr.1 (by omega) ha0 ha1 ham1
    dsimp only at h
    linear_combination h
  rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib]
  have h1a : (1 : ZMod p) - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have h2a : (1 : ZMod p) + a ≠ 0 := by
    intro h; exact ham1 (by linear_combination h)
  have s1 := hphi_sum (1 - a) h1a
  have s2 := hphi_sum (1 + a) h2a
  linarith

lemma alt_sum_tau_one (n : ℕ) :
    ∑ r ∈ Ico 1 (n + 1), (if Odd r then (1 : ℤ) else -1) = ((n % 2 : ℕ) : ℤ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), ih]
    by_cases h : Odd (k + 1)
    · rw [if_pos h]; rw [Nat.odd_iff] at h; omega
    · rw [if_neg h]; rw [Nat.odd_iff] at h; omega

lemma alt_sum_tau_lin (n : ℕ) :
    ∑ r ∈ Ico 1 (n + 1), ((2 * n + 1 : ℤ) - 2 * (r : ℤ)) * (if Odd r then (1 : ℤ) else -1) = (n : ℤ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
    have hprev : ∑ r ∈ Ico 1 (k + 1), ((2 * ((k + 1 : ℕ) : ℤ) + 1) - 2 * (r : ℤ)) * (if Odd r then (1 : ℤ) else -1) =
        (∑ r ∈ Ico 1 (k + 1), ((2 * (k : ℤ) + 1) - 2 * (r : ℤ)) * (if Odd r then (1 : ℤ) else -1)) +
        2 * ∑ r ∈ Ico 1 (k + 1), (if Odd r then (1 : ℤ) else -1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro r _; push_cast; ring
    rw [hprev, ih, alt_sum_tau_one k]
    by_cases h : Odd (k + 1)
    · rw [if_pos h]; rw [Nat.odd_iff] at h; push_cast; omega
    · rw [if_neg h]; rw [Nat.odd_iff] at h; push_cast; omega

lemma sum_Ico_nat (n : ℕ) :
    2 * ∑ r ∈ Ico 1 (n + 1), (r : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), mul_add, ih]
    push_cast; ring

lemma gradient_identity {n : ℕ} (hp : (2 * n + 1).Prime) :
    let p := 2 * n + 1
    let tau (z : ZMod p) : ℤ := if z = 0 then 0 else if Odd z.val then 1 else -1
    let J (u : ZMod p) : ℤ := tau u⁻¹
    2 * (n : ℤ) * Arxiv.«2501.03234».S p =
      ((p : ℕ) : ℤ) * (n : ℤ) + ((n % 2 : ℕ) : ℤ) +
      ∑ r ∈ Ico 1 n, ((n - r : ℕ) : ℤ) *
        ∑ u : ZMod p, (J u - J (u - 1)) * (J (u * (r : ZMod p)⁻¹) - J ((u - 1) * (r : ZMod p)⁻¹)) := by
  have : Fact (2 * n + 1).Prime := ⟨hp⟩
  have hn1 : 1 ≤ n := by have := hp.two_le; omega
  dsimp only
  let p := 2 * n + 1
  let tau (z : ZMod p) : ℤ := if z = 0 then 0 else if Odd z.val then 1 else -1
  let J (u : ZMod p) : ℤ := tau u⁻¹
  let A := Finset.univ.filter (fun x : ZMod p => tau x = 1 ∧ tau x⁻¹ = 1)
  let absZ (z : ZMod p) : ℕ := min z.val (p - z.val)
  let c (r : ℕ) : ℤ :=
    ∑ u : ZMod p, (J u - J (u - 1)) * (J (u * (r : ZMod p)⁻¹) - J ((u - 1) * (r : ZMod p)⁻¹))
  change 2 * (n : ℤ) * Arxiv.«2501.03234».S p =
    ((p : ℕ) : ℤ) * (n : ℤ) + ((n % 2 : ℕ) : ℤ) + ∑ r ∈ Ico 1 n, ((n - r : ℕ) : ℤ) * c r
  have hc_eq : ∀ r ∈ Ico 1 (n + 1), c r =
      2 * (if Odd r then (1 : ℤ) else -1) +
      4 * ∑ a ∈ A, tau (r : ZMod p) * tau (a * (r : ZMod p)) *
        (if r < absZ (a * (r : ZMod p)) then (2 : ℤ) else if r = absZ (a * (r : ZMod p)) then 1 else 0) := by
    intro r hr
    rw [mem_Ico] at hr
    have hr0 : (r : ZMod p) ≠ 0 := by
      intro h; have := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by dsimp only [p]; omega), ZMod.val_zero] at this; omega
    have h1 := c_r_eq_A_sum hp hr0
    dsimp only at h1
    change c r = 2 * tau (r : ZMod p) + 4 * ∑ a ∈ A, (tau ((r : ZMod p) - a * (r : ZMod p)) - tau ((r : ZMod p) + a * (r : ZMod p))) at h1
    have htr : tau (r : ZMod p) = if Odd r then 1 else -1 := tau_natCast hr.1 (by omega)
    rw [h1]
    congr 1
    · rw [htr]
    · congr 1
      apply Finset.sum_congr rfl
      intro a ha
      have ha0 : a ≠ 0 := by
        rw [mem_filter] at ha
        intro h; rw [h] at ha; simp [tau] at ha
      exact diff_tau_eq hp hr.1 (by omega) ha0
  -- Identity 1: sum_{r=1}^n c(r) = 2 * (n % 2) + 2 * S(p)
  have hsum_c : ∑ r ∈ Ico 1 (n + 1), c r = 2 * ((n % 2 : ℕ) : ℤ) + 2 * Arxiv.«2501.03234».S p := by
    rw [Finset.sum_congr rfl hc_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        alt_sum_tau_one n, Finset.sum_comm]
    have hpair := sum_involution_pair hp (fun r s => if r < s then (2 : ℤ) else if r = s then 1 else 0)
    dsimp only at hpair
    have hconst : ∀ (r s : ℕ),
        (if r < s then (2 : ℤ) else if r = s then 1 else 0) +
        (if s < r then (2 : ℤ) else if s = r then 1 else 0) = 2 := by
      intro r s; by_cases h1 : r < s <;> by_cases h2 : r = s <;> split_ifs <;> omega
    simp_rw [hconst] at hpair
    have hS := S_eq_A_sum hp
    dsimp only at hS
    have hA2 : ∑ a ∈ A, ∑ r ∈ Ico 1 (n + 1), tau (r : ZMod p) * tau (a * (r : ZMod p)) * 2 =
        Arxiv.«2501.03234».S p := by
      rw [hS, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _; ring
    rw [hA2] at hpair
    linarith
  -- Identity 2: sum_{r=1}^n (p - 2r) * c(r) = 2 * p * S(p) - 2 * p * n
  have hsum_lin : ∑ r ∈ Ico 1 (n + 1), ((p : ℤ) - 2 * (r : ℤ)) * c r =
      2 * (p : ℤ) * Arxiv.«2501.03234».S p - 2 * (p : ℤ) * (n : ℤ) := by
    have hrc : ∑ r ∈ Ico 1 (n + 1), (r : ℤ) * c r =
        (∑ r ∈ Ico 1 (n + 1), 2 * (r : ℤ) * (if Odd r then (1 : ℤ) else -1)) +
        2 * (n : ℤ) * ((n : ℤ) + 1) := by
      have hterm : ∀ r ∈ Ico 1 (n + 1), (r : ℤ) * c r =
          2 * (r : ℤ) * (if Odd r then (1 : ℤ) else -1) +
          4 * ∑ a ∈ A, tau (r : ZMod p) * tau (a * (r : ZMod p)) *
            ((r : ℤ) * (if r < absZ (a * (r : ZMod p)) then (2 : ℤ) else if r = absZ (a * (r : ZMod p)) then 1 else 0)) := by
        intro r hr
        rw [hc_eq r hr, mul_add, mul_left_comm (r : ℤ) 4, Finset.mul_sum]
        congr 1
        · ring
        · congr 1; apply Finset.sum_congr rfl; intro a _; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      have hpair := sum_involution_pair hp
        (fun r s => (r : ℤ) * (if r < s then (2 : ℤ) else if r = s then 1 else 0))
      dsimp only at hpair
      have hmin_add : ∀ (r s : ℕ),
          (r : ℤ) * (if r < s then (2 : ℤ) else if r = s then 1 else 0) +
          (s : ℤ) * (if s < r then (2 : ℤ) else if s = r then 1 else 0) = 2 * (min r s : ℤ) := by
        intro r s
        by_cases h1 : r < s
        · rw [if_pos h1, if_neg (by omega), if_neg (by omega), min_eq_left (Int.ofNat_le.mpr h1.le)]; ring
        · by_cases h2 : r = s
          · subst h2; simp [min_self]; ring
          · have h3 : s < r := by omega
            rw [if_neg h1, if_neg h2, if_pos h3, min_eq_right (Int.ofNat_le.mpr h3.le)]; ring
      simp_rw [hmin_add] at hpair
      have h1mem : (1 : ZMod p) ∈ A := by
        rw [mem_filter]
        have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
        have h1v : (1 : ZMod p).val = 1 := ZMod.val_natCast_of_lt (by dsimp only [p]; omega)
        exact ⟨mem_univ _, by simp [tau, h10, h1v], by simp [tau, h10, h1v]⟩
      have hA_eval : 4 * ∑ a ∈ A, ∑ r ∈ Ico 1 (n + 1),
          (min r (absZ (a * (r : ZMod p))) : ℤ) * tau (r : ZMod p) * tau (a * (r : ZMod p)) =
          2 * (n : ℤ) * ((n : ℤ) + 1) := by
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ h1mem]
        have hrest : ∑ a ∈ A.erase 1, 4 * ∑ r ∈ Ico 1 (n + 1),
            (min r (absZ (a * (r : ZMod p))) : ℤ) * tau (r : ZMod p) * tau (a * (r : ZMod p)) = 0 := by
          apply Finset.sum_eq_zero
          intro a ha
          rw [mem_erase, mem_filter] at ha
          have ha0 : a ≠ 0 := by intro h; rw [h] at ha; simp [tau] at ha
          have ham1 : a ≠ -1 := by
            intro h
            have h1v : (1 : ZMod p).val = 1 := ZMod.val_natCast_of_lt (by dsimp only [p]; omega)
            have ht1 : tau (1 : ZMod p) = 1 := by simp [tau, one_ne_zero, h1v]
            have htn1 : tau (-(1 : ZMod p)) = -tau (1 : ZMod p) := tau_neg (n := n) 1
            have htm1 : tau (-1 : ZMod p) = -1 := by rw [htn1, ht1]
            rw [h] at ha
            have := ha.2.2.1
            omega
          exact sum_phi_cancel hp ha0 ha.1 ham1
        rw [hrest, add_zero]
        have h1sum : ∑ r ∈ Ico 1 (n + 1),
            (min r (absZ ((1 : ZMod p) * (r : ZMod p))) : ℤ) * tau (r : ZMod p) * tau ((1 : ZMod p) * (r : ZMod p)) =
            ∑ r ∈ Ico 1 (n + 1), (r : ℤ) := by
          apply Finset.sum_congr rfl
          intro r hr
          rw [mem_Ico] at hr
          rw [one_mul]
          have hv : (r : ZMod p).val = r := ZMod.val_natCast_of_lt (by dsimp only [p]; omega)
          have habs : absZ (r : ZMod p) = r := by dsimp only [absZ, p]; rw [hv]; omega
          have htr : tau (r : ZMod p) = if Odd r then 1 else -1 := tau_natCast hr.1 (by omega)
          have ht : tau (r : ZMod p) * tau (r : ZMod p) = 1 := by
            rw [htr]; split_ifs <;> ring
          rw [habs, min_self]
          linear_combination (r : ℤ) * ht
        rw [h1sum]
        linarith [sum_Ico_nat n]
      have hreord : ∑ a ∈ A, ∑ r ∈ Ico 1 (n + 1),
          tau (r : ZMod p) * tau (a * (r : ZMod p)) * (2 * (min r (absZ (a * (r : ZMod p))) : ℤ)) =
          2 * ∑ a ∈ A, ∑ r ∈ Ico 1 (n + 1),
            (min r (absZ (a * (r : ZMod p))) : ℤ) * tau (r : ZMod p) * tau (a * (r : ZMod p)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _; ring
      rw [hreord] at hpair
      linarith
    have hlin_decomp : ∑ r ∈ Ico 1 (n + 1), ((p : ℤ) - 2 * (r : ℤ)) * c r =
        (p : ℤ) * (∑ r ∈ Ico 1 (n + 1), c r) - 2 * ∑ r ∈ Ico 1 (n + 1), (r : ℤ) * c r := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro r _; ring
    have hpcast : (p : ℤ) = 2 * (n : ℤ) + 1 := by dsimp only [p]; push_cast; ring
    have halt_decomp : (p : ℤ) * ((n % 2 : ℕ) : ℤ) -
        ∑ r ∈ Ico 1 (n + 1), 2 * (r : ℤ) * (if Odd r then (1 : ℤ) else -1) = (n : ℤ) := by
      have h := alt_sum_tau_lin n
      have h1 : ∑ r ∈ Ico 1 (n + 1), ((p : ℤ) - 2 * (r : ℤ)) * (if Odd r then (1 : ℤ) else -1) =
          (p : ℤ) * ∑ r ∈ Ico 1 (n + 1), (if Odd r then (1 : ℤ) else -1) -
          ∑ r ∈ Ico 1 (n + 1), 2 * (r : ℤ) * (if Odd r then (1 : ℤ) else -1) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro r _; ring
      rw [alt_sum_tau_one n, hpcast] at h1
      rw [hpcast]
      linarith
    rw [hlin_decomp, hsum_c, hrc]
    nlinarith [halt_decomp, hpcast]
  -- Combine Identity 1 and Identity 2
  have hdiff : ∑ r ∈ Ico 1 (n + 1), ((p : ℤ) - 2 * (r : ℤ)) * c r - ∑ r ∈ Ico 1 (n + 1), c r =
      2 * ∑ r ∈ Ico 1 n, ((n - r : ℕ) : ℤ) * c r := by
    rw [← Finset.sum_sub_distrib]
    have hpcast : (p : ℤ) = 2 * (n : ℤ) + 1 := by dsimp only [p]; push_cast; ring
    have htop : ∑ r ∈ Ico 1 (n + 1), (((p : ℤ) - 2 * (r : ℤ)) * c r - c r) =
        ∑ r ∈ Ico 1 n, (((p : ℤ) - 2 * (r : ℤ)) * c r - c r) := by
      rw [Finset.sum_Ico_succ_top hn1, hpcast]; ring
    rw [htop, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [mem_Ico] at hr
    rw [hpcast, Nat.cast_sub hr.2.le]; ring
  have hpcast : (p : ℤ) = 2 * (n : ℤ) + 1 := by dsimp only [p]; push_cast; ring
  have hpS : (p : ℤ) * Arxiv.«2501.03234».S p = (2 * (n : ℤ) + 1) * Arxiv.«2501.03234».S p := by
    rw [hpcast]
  linarith [hsum_c, hsum_lin, hdiff, hpS]

theorem main : H1 → H2 → type_of% @Arxiv.«2501.03234».conjecture_1_1 := by
  intro h1 h2 k hk hodd
  obtain ⟨n, rfl⟩ := hodd
  have hn1 : 1 ≤ n := by
    have := hk.two_le
    omega
  by_cases hn2 : 2 ≤ n
  · have hid := gradient_identity hk
    dsimp only at hid
    have hL1 : 1 ≤ Nat.sqrt n + 1 := by omega
    have hLn : Nat.sqrt n + 1 ≤ n := by
      have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      by_cases hs : Nat.sqrt n ≤ 1
      · omega
      · nlinarith
    have hsplit := (Finset.sum_Ico_consecutive
      (f := fun r => ((n - r : ℕ) : ℤ) *
        ∑ u : ZMod (2 * n + 1),
          ((if u⁻¹ = 0 then (0 : ℤ) else if Odd u⁻¹.val then 1 else -1) -
           (if (u - 1)⁻¹ = 0 then (0 : ℤ) else if Odd (u - 1)⁻¹.val then 1 else -1)) *
          ((if (u * (r : ZMod (2 * n + 1))⁻¹)⁻¹ = 0 then (0 : ℤ) else if Odd (u * (r : ZMod (2 * n + 1))⁻¹)⁻¹.val then 1 else -1) -
           (if ((u - 1) * (r : ZMod (2 * n + 1))⁻¹)⁻¹ = 0 then (0 : ℤ) else if Odd ((u - 1) * (r : ZMod (2 * n + 1))⁻¹)⁻¹.val then 1 else -1)))
      hL1 hLn).symm
    have ha1 := h1 n hk hn2
    have ha2 := h2 n hk hn2
    dsimp only at ha1 ha2
    have hmod : (0 : ℤ) ≤ ((n % 2 : ℕ) : ℤ) := by positivity
    have hpos : (0 : ℤ) < 2 * (n : ℤ) * Arxiv.«2501.03234».S (2 * n + 1) := by
      rw [hid, hsplit]; linarith
    nlinarith
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    have h3 : Arxiv.«2501.03234».S (2 * 1 + 1) = 2 := by
      rw [show 2 * 1 + 1 = 3 by rfl, S_eq 3 hk]
      decide
    omega

end OMA.R_Arxiv_2501_03234_conjecture_1_1_R4
