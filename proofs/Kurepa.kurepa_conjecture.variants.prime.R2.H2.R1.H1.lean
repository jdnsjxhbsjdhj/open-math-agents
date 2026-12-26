import OMAReductions.R_Kurepa_kurepa_conjecture_variants_prime_R2_H2_R1

open Finset Nat

-- Binary splitting adapted from @circular-reference-101's variants.gcd.R1.H1.
-- Compute both factorials together, then check a single gcd for the entire interval.
private def block : ℕ → ℕ → ℕ × ℕ
  | 0, a => (a + 1, 1)
  | d + 1, a =>
    let x := block d a
    let y := block d (a + 2 ^ d)
    (x.1 * y.1, x.2 + x.1 * y.2)

private theorem block_spec (d a : ℕ) :
    block d a = (∏ i ∈ range (2 ^ d), (a + i + 1),
      ∑ j ∈ range (2 ^ d), ∏ i ∈ range j, (a + i + 1)) := by
  induction d generalizing a with
  | zero => simp [block]
  | succ d ih =>
    rw [block, ih, ih, show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by rw [pow_succ]; omega]
    simp only [sum_range_add, prod_range_add, mul_sum, Nat.add_assoc]

private theorem certificate : Nat.gcd (block 14 0).1 (block 14 0).2 = 2 := by
  decide +kernel

private theorem exclude (d p : ℕ) (hp : 2 < p) (hle : p ≤ 2 ^ d)
    (hc : Nat.gcd (block d 0).1 (block d 0).2 = 2) : Kurepa.left_factorial p % p ≠ 0 := by
  rw [block_spec] at hc
  simp only [Nat.zero_add, prod_range_add_one_eq_factorial] at hc
  intro h
  have hd : p ∣ ∑ j ∈ range (2 ^ d), j.factorial := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    rw [hk, sum_range_add]
    refine Nat.dvd_add (Nat.dvd_of_mod_eq_zero h) (Finset.dvd_sum fun i _ => ?_)
    exact Nat.dvd_factorial (by omega) (by omega)
  have hdiv := Nat.dvd_gcd (Nat.dvd_factorial (by omega : 0 < p) hle) hd
  rw [hc] at hdiv
  exact hp.not_ge (Nat.le_of_dvd (by decide) hdiv)

theorem OMA.solution : OMA.R_Kurepa_kurepa_conjecture_variants_prime_R2_H2_R1.H1 := by
  intro p lo hi _
  exact exclude 14 p (by omega) (by norm_num; omega) certificate
