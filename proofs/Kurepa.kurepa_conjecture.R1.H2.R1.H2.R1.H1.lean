import OMAReductions.R_Kurepa_kurepa_conjecture_R1_H2_R1_H2_R1

-- Step Kurepa.kurepa_conjecture.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Kurepa.kurepa_conjecture.R1.H2.R1.H2.R1
-- Credit: @chrisneeley

/-! Wilson reflection identifies the interior alternating reciprocal-factorial sum with
`-left_factorial p` in `ZMod p`. The gcd certificate of @BeiningWu for
`Kurepa.kurepa_conjecture.R1.H2.R2.H1` shows `left_factorial p % p ≠ 0` for every prime in
`(50000, 200000]`, hence on `(50000, 51000]`. -/

namespace OMA.KurepaAltRange

open Kurepa Finset

theorem factorial_reflect_mul {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : k < p) :
    ((p - 1 - k).factorial : ZMod p) * (k.factorial : ZMod p) = (-1 : ZMod p) ^ (k + 1) := by
  induction k with
  | zero =>
    simp [ZMod.wilsons_lemma]
  | succ m ih =>
    have hm : m < p := by omega
    have hih := ih hm
    have hstep : p - 1 - m = (p - 1 - (m + 1)) + 1 := by omega
    have hfac1 : ((p - 1 - m).factorial : ZMod p) =
        ((p - 1 - m : ℕ) : ZMod p) * ((p - 1 - (m + 1)).factorial : ZMod p) := by
      conv_lhs => rw [hstep, Nat.factorial_succ]
      rw [← hstep, Nat.cast_mul]
    have hneg : ((p - 1 - m : ℕ) : ZMod p) = -((m + 1 : ℕ) : ZMod p) := by
      have hsum : ((p - 1 - m : ℕ) : ZMod p) + ((m + 1 : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, show p - 1 - m + (m + 1) = p by omega, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left hsum
    have hmul : -(((p - 1 - (m + 1)).factorial : ZMod p) * ((m + 1).factorial : ZMod p)) =
        (-1 : ZMod p) ^ (m + 1) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      rw [hfac1, hneg] at hih
      linear_combination hih
    calc ((p - 1 - (m + 1)).factorial : ZMod p) * ((m + 1).factorial : ZMod p)
        = -(-(((p - 1 - (m + 1)).factorial : ZMod p) * ((m + 1).factorial : ZMod p))) := by ring
      _ = -((-1 : ZMod p) ^ (m + 1)) := by rw [hmul]
      _ = (-1 : ZMod p) ^ (m + 1 + 1) := by rw [pow_succ]; ring

theorem factorial_ne_zero_zmod {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k < p) :
    (k.factorial : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ k.factorial := (ZMod.natCast_eq_zero_iff _ p).mp h0
  have hle : p ≤ k := hp.dvd_factorial.mp hdvd
  omega

theorem left_factorial_eq_neg_interior_sum {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (left_factorial p : ZMod p) =
      -(∑ k ∈ Finset.Icc 1 (p - 2), (-1 : ZMod p) ^ k * (k.factorial : ZMod p)⁻¹) := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := by
    have := hp.eq_two_or_odd; omega
  have href : (left_factorial p : ZMod p) =
      ∑ k ∈ Finset.range p, ((p - 1 - k).factorial : ZMod p) := by
    unfold left_factorial
    rw [Nat.cast_sum]
    exact (Finset.sum_range_reflect (fun k => (k.factorial : ZMod p)) p).symm
  have hterm : ∀ k ∈ Finset.range p,
      ((p - 1 - k).factorial : ZMod p) =
        -((-1 : ZMod p) ^ k * (k.factorial : ZMod p)⁻¹) := by
    intro k hk
    have hlt : k < p := Finset.mem_range.mp hk
    have hne : (k.factorial : ZMod p) ≠ 0 := factorial_ne_zero_zmod hp hlt
    have hm := factorial_reflect_mul hlt
    have h1 : ((p - 1 - k).factorial : ZMod p) =
        (-1 : ZMod p) ^ (k + 1) * (k.factorial : ZMod p)⁻¹ := by
      calc ((p - 1 - k).factorial : ZMod p)
          = ((p - 1 - k).factorial : ZMod p) * (k.factorial : ZMod p) * (k.factorial : ZMod p)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
        _ = (-1 : ZMod p) ^ (k + 1) * (k.factorial : ZMod p)⁻¹ := by rw [hm]
    rw [h1, pow_succ]
    ring
  rw [href, Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
  congr 1
  have hsplit1 : Finset.range p = insert (p - 1) (Finset.range (p - 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert]; omega
  have hsplit2 : Finset.range (p - 1) = insert 0 (Finset.Icc 1 (p - 2)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit1, Finset.sum_insert (by simp), hsplit2, Finset.sum_insert (by simp)]
  have hlast_sign : (-1 : ZMod p) ^ (p - 1) = 1 := by
    have hev : Even (p - 1) := Nat.even_iff.mpr (by omega)
    exact hev.neg_one_pow
  have hlast_fac : (((p - 1).factorial : ZMod p))⁻¹ = -1 := by
    rw [ZMod.wilsons_lemma p]
    norm_num
  have hzero_term : (-1 : ZMod p) ^ 0 * ((0 : ℕ).factorial : ZMod p)⁻¹ = 1 := by simp
  rw [hlast_sign, hlast_fac, hzero_term]
  ring


end OMA.KurepaAltRange

namespace OMA.KurepaRange

open Finset Nat Kurepa

-- The binary split follows the earlier finite-range proof by @circular-reference-101.
private def combine (x y : ℕ × ℕ) : ℕ × ℕ :=
  (x.1 * y.1, x.2 + x.1 * y.2)

private def factorialBlock : ℕ → ℕ → ℕ × ℕ
  | 0, a => (a + 1, 1)
  | d + 1, a => combine (factorialBlock d a) (factorialBlock d (a + 2 ^ d))

private def interval (a n : ℕ) : ℕ × ℕ :=
  (∏ i ∈ range n, (a + i + 1),
    ∑ j ∈ range n, ∏ i ∈ range j, (a + i + 1))

private theorem combine_interval (a n m : ℕ) :
    combine (interval a n) (interval (a + n) m) = interval a (n + m) := by
  unfold combine interval
  refine Prod.ext ?_ ?_
  · simp only [prod_range_add, Nat.add_assoc]
  · simp only [sum_range_add, prod_range_add, mul_sum, Nat.add_assoc]

private theorem factorialBlock_spec (d a : ℕ) :
    factorialBlock d a = interval a (2 ^ d) := by
  induction d generalizing a with
  | zero => simp [factorialBlock, interval]
  | succ d ih =>
    have h : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    rw [factorialBlock, ih, ih, h]
    exact combine_interval _ _ _

private def blockWidth : List ℕ → ℕ
  | [] => 0
  | d :: ds => 2 ^ d + blockWidth ds

private def factorialBlocks : List ℕ → ℕ → ℕ × ℕ
  | [], _ => (1, 0)
  | d :: ds, a => combine (factorialBlock d a) (factorialBlocks ds (a + 2 ^ d))

private theorem factorialBlocks_spec (ds : List ℕ) (a : ℕ) :
    factorialBlocks ds a = interval a (blockWidth ds) := by
  induction ds generalizing a with
  | nil => simp [factorialBlocks, interval, blockWidth]
  | cons d ds ih =>
    rw [factorialBlocks, factorialBlock_spec, ih, blockWidth]
    exact combine_interval _ _ _

private def factorialChunks : List ℕ := [17, 16, 11, 10, 8, 6]

private theorem factorialBlocks_left :
    (factorialBlocks factorialChunks 0).2 = left_factorial 200000 := by
  rw [factorialBlocks_spec, show blockWidth factorialChunks = 200000 by decide]
  dsimp only [interval]
  unfold left_factorial
  refine sum_congr rfl fun j _ => ?_
  simpa only [Nat.zero_add] using prod_range_add_one_eq_factorial j

private def oddProduct : ℕ → ℕ → ℕ
  | 0, a => 2 * a + 1
  | d + 1, a => oddProduct d a * oddProduct d (a + 2 ^ d)

private theorem odd_dvd_product (d a m : ℕ) (hlo : a ≤ m) (hhi : m < a + 2 ^ d) :
    (2 * m + 1) ∣ oddProduct d a := by
  induction d generalizing a with
  | zero =>
    simp only [pow_zero] at hhi
    have : m = a := by omega
    subst m
    exact dvd_rfl
  | succ d ih =>
    rw [oddProduct]
    by_cases h : m < a + 2 ^ d
    · exact dvd_mul_of_dvd_left (ih a hlo h) _
    · have hmid : a + 2 ^ d ≤ m := Nat.le_of_not_gt h
      have htop : m < a + 2 ^ d + 2 ^ d := by
        rw [pow_succ, Nat.mul_two, ← Nat.add_assoc] at hhi
        exact hhi
      exact dvd_mul_of_dvd_right (ih (a + 2 ^ d) hmid htop) _

private def oddBlocks : List ℕ → ℕ → ℕ
  | [], _ => 1
  | d :: ds, a => oddProduct d a * oddBlocks ds (a + 2 ^ d)

private theorem odd_dvd_blocks (ds : List ℕ) (a m : ℕ) (hlo : a ≤ m)
    (hhi : m < a + blockWidth ds) : (2 * m + 1) ∣ oddBlocks ds a := by
  induction ds generalizing a with
  | nil => simp [blockWidth] at hhi; omega
  | cons d ds ih =>
    rw [oddBlocks]
    simp only [blockWidth] at hhi
    by_cases h : m < a + 2 ^ d
    · exact dvd_mul_of_dvd_left (odd_dvd_product d a m hlo h) _
    · exact dvd_mul_of_dvd_right (ih (a + 2 ^ d) (by omega) (by omega)) _

private def oddChunks : List ℕ := [16, 13, 10, 7, 6, 5, 4, 3]

private theorem transfer_dvd (p n : ℕ) (hp : 0 < p) (hle : p ≤ n)
    (hd : p ∣ left_factorial p) : p ∣ left_factorial n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  unfold left_factorial at hd ⊢
  rw [sum_range_add]
  exact Nat.dvd_add hd (Finset.dvd_sum fun i _ => Nat.dvd_factorial hp (by omega))

-- A single gcd checks every odd divisor in the range.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem certificate :
    Nat.gcd (factorialBlocks factorialChunks 0).2 (oddBlocks oddChunks 25000) = 1 := by
  decide +kernel

end OMA.KurepaRange

open Kurepa OMA.KurepaRange OMA.KurepaAltRange in
theorem OMA.solution : OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi hp _ hz
  have hid := left_factorial_eq_neg_interior_sum hp (by omega)
  rw [hz, neg_zero] at hid
  have hmod : left_factorial p % p = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ p).mp hid)
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with he | ho
    · omega
    · exact ho
  have hleft := transfer_dvd p 200000 hp.pos (by omega) (Nat.dvd_of_mod_eq_zero hmod)
  rw [← factorialBlocks_left] at hleft
  have hm : p / 2 < 25000 + blockWidth oddChunks := by
    rw [show blockWidth oddChunks = 75000 by decide]
    omega
  have hprod := odd_dvd_blocks oddChunks 25000 (p / 2) (by omega) hm
  have heq : 2 * (p / 2) + 1 = p := by omega
  rw [heq] at hprod
  have hd := Nat.dvd_gcd hleft hprod
  rw [certificate] at hd
  have hle := Nat.le_of_dvd (by decide : 0 < 1) hd
  omega
