import OMAReductions.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `Arxiv.2501.03234.conjecture_4_2.R1.H2.R2.H1`.

Using `inverse_decomposition` from the parent reduction, for every prime `p ≥ 100000` with
`p % 3 = 1`, the target inequality `(p : ℤ) + 5 < 6 * R(p)` is equivalent to `2 * (p : ℤ) < S(p)`.
We express `S(p)` as the sum of odd floor-sign rows `∑ i ∈ range (p / 2), floorRow p i` via
complementary quotient reflection and even-row cancellation, then split the odd rows at the
growing cutoff `L = Nat.sqrt (p / 10)`:

* `H1`: the short odd rows `i < Nat.sqrt (p / 10)` contribute strictly more than `3 * p`;
* `H2`: the long odd rows `Nat.sqrt (p / 10) ≤ i < p / 2` contribute at least `-p`.
-/

namespace OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1

open Finset

/-- Short odd rows `i < Nat.sqrt (p / 10)` contribute strictly more than `3 * p`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 ≤ p → p % 3 = 1 →
    3 * (p : ℤ) < ∑ i ∈ range (Nat.sqrt (p / 10)),
      ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ ((2 * i + 1) * j / p)

/-- Long odd rows `Nat.sqrt (p / 10) ≤ i < p / 2` contribute at least `-p`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 ≤ p → p % 3 = 1 →
    -(p : ℤ) ≤ ∑ i ∈ Ico (Nat.sqrt (p / 10)) (p / 2),
      ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ ((2 * i + 1) * j / p)

lemma floor_nat_div (a j p : ℕ) : ⌊(a * j : ℚ) / p⌋₊ = a * j / p := by
  rw [← Nat.cast_mul, Nat.floor_div_eq_div]

private lemma quotient_reflect (p h j : ℕ) (hp : p.Prime)
    (hh : h ∈ Ico 1 p) (hj : j ∈ Ico 1 p) :
    (p - h) * j / p + h * j / p + 1 = j := by
  obtain ⟨h1, h2⟩ := mem_Ico.mp hh
  obtain ⟨j1, j2⟩ := mem_Ico.mp hj
  have hnd : ¬ p ∣ h * j := by
    intro hd
    rcases hp.dvd_mul.mp hd with hdiv | hdiv
    · exact (not_le_of_gt h2) (Nat.le_of_dvd h1 hdiv)
    · exact (not_le_of_gt j2) (Nat.le_of_dvd j1 hdiv)
  have hr : 0 < h * j % p := Nat.pos_of_ne_zero (fun hz => hnd (Nat.dvd_of_mod_eq_zero hz))
  have e1 := Nat.div_add_mod (h * j) p
  have e2 := Nat.div_add_mod ((p - h) * j) p
  have hr1 := Nat.mod_lt (h * j) hp.pos
  have hr2 := Nat.mod_lt ((p - h) * j) hp.pos
  have hsum : (p - h) * j + h * j = p * j := by
    rw [← add_mul, Nat.sub_add_cancel h2.le]
  set q1 := h * j / p
  set q2 := (p - h) * j / p
  set r1 := h * j % p
  set r2 := (p - h) * j % p
  have key : p * (q1 + q2) + (r1 + r2) = p * j := by
    rw [← hsum, ← e1, ← e2]
    ring
  have hlt : q1 + q2 < j := by
    by_contra hc
    rw [not_lt] at hc
    have : p * j ≤ p * (q1 + q2) := Nat.mul_le_mul_left p hc
    omega
  have hgt : j < q1 + q2 + 2 := by
    by_contra hc
    rw [not_lt] at hc
    have : p * (q1 + q2 + 2) ≤ p * j := Nat.mul_le_mul_left p hc
    nlinarith
  omega

private lemma sum_Ico_reflect_one (p : ℕ) (f : ℕ → ℤ) :
    ∑ a ∈ Ico 1 p, f (p - a) = ∑ a ∈ Ico 1 p, f a := by
  simpa using (Finset.sum_Ico_reflect f 1 (m := p) (n := p) (by omega))

private lemma S_eq_floor_rows (p : ℕ) (hp : p.Prime) :
    Arxiv.«2501.03234».S p = ∑ a ∈ Ico 1 p, ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) := by
  unfold Arxiv.«2501.03234».S
  rw [← sum_Ico_reflect_one p (fun a => Arxiv.«2501.03234».S' a p)]
  apply sum_congr rfl
  intro a ha
  unfold Arxiv.«2501.03234».S'
  apply sum_congr rfl
  intro j hj
  rw [floor_nat_div]
  have hq := quotient_reflect p a j hp ha hj
  have he : j + 1 + (p - a) * j / p = a * j / p + 2 * ((p - a) * j / p + 1) := by omega
  rw [he, pow_add, pow_mul]
  simp

private lemma floor_row_even (p a : ℕ) (hp : p.Prime) (ha : a ∈ Ico 1 p) (he : Even a) :
    (∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p)) = 0 := by
  have hpair : (∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * (p - j) / p)) =
      -(∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    have hq := quotient_reflect p j a hp hj ha
    rw [mul_comm (p - j) a, mul_comm j a] at hq
    obtain ⟨b, hb⟩ := he
    have hmod : (a * (p - j) / p + a * j / p) % 2 = 1 := by omega
    by_cases h0 : (a * j / p) % 2 = 0
    · have h1 : (a * (p - j) / p) % 2 = 1 := by omega
      simp [neg_one_pow_eq_pow_mod_two, h0, h1]
    · have h1 : (a * j / p) % 2 = 1 := by omega
      have h2 : (a * (p - j) / p) % 2 = 0 := by omega
      simp [neg_one_pow_eq_pow_mod_two, h1, h2]
  have hs : (∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p)) =
      -(∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p)) := by
    calc
      _ = ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * (p - j) / p) :=
        (sum_Ico_reflect_one p (fun j => (-1 : ℤ) ^ (a * j / p))).symm
      _ = _ := hpair
  omega

private lemma split_Ico_odd_even {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    ∑ a ∈ Ico 1 (2 * n + 1), f a =
      (∑ i ∈ range n, f (2 * i + 1)) + ∑ i ∈ range n, f (2 * i + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring,
      sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega), ih,
      sum_range_succ, sum_range_succ]
    ac_rfl

theorem S_eq_odd_floor_rows (p : ℕ) (hp : p.Prime) (ho : Odd p) :
    Arxiv.«2501.03234».S p =
      ∑ i ∈ range (p / 2), ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ ((2 * i + 1) * j / p) := by
  obtain ⟨n, hn⟩ := ho
  have hp_eq : p = 2 * n + 1 := by omega
  subst p
  rw [S_eq_floor_rows (2 * n + 1) hp, split_Ico_odd_even, show (2 * n + 1) / 2 = n by omega]
  have hz : (∑ i ∈ range n, ∑ j ∈ Ico 1 (2 * n + 1),
      (-1 : ℤ) ^ ((2 * i + 2) * j / (2 * n + 1))) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hi' := mem_range.mp hi
    exact floor_row_even (2 * n + 1) (2 * i + 2) hp
      (mem_Ico.mpr ⟨by omega, by omega⟩) ⟨i + 1, by omega⟩
  rw [hz, add_zero]

private lemma sqrt_div_ten_le_half (p : ℕ) (hp : 100000 ≤ p) :
    Nat.sqrt (p / 10) ≤ p / 2 := by
  have h1 : Nat.sqrt (p / 10) ≤ p / 10 := Nat.sqrt_le_self (p / 10)
  omega

theorem main : H1 → H2 → OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2.H1 := by
  intro h1 h2 p _ hbig hmod3
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hhead := h1 p hp hbig hmod3
  have htail := h2 p hp hbig hmod3
  have hsplit : Arxiv.«2501.03234».S p =
      (∑ i ∈ range (Nat.sqrt (p / 10)),
        ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ ((2 * i + 1) * j / p)) +
      (∑ i ∈ Ico (Nat.sqrt (p / 10)) (p / 2),
        ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ ((2 * i + 1) * j / p)) := by
    rw [S_eq_odd_floor_rows p hp hodd,
      sum_range_add_sum_Ico _ (sqrt_div_ten_le_half p hbig)]
  have hS : 2 * (p : ℤ) < Arxiv.«2501.03234».S p := by linarith
  have hid := OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2.inverse_decomposition
    (p := p) hodd (by omega : 7 ≤ p)
  simp only [if_pos hmod3] at hid
  dsimp only
  linarith

end OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1
