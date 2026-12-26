import OMAReductions.R_mo_374173_R1_H1_R1_H2_R1_H2_R1

open Finset

-- Only six bases are needed for the size test after filtering the base-five digits.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sieve : ∀ j : Fin 306, let k := j.val
    5 ≤ k → (∀ i ∈ range (1 + Nat.log 5 k), k / 5^i % 5 ≠ 1) →
    (∃ i ∈ range (1 + Nat.log 5 k), k / 5^i % 5 = 2) →
    ((∃ i ∈ range (1 + Nat.log 5 k), k / 5^i % 5 = 3) ∨
      3 ≤ ((range (1 + Nat.log 5 k)).filter (fun i => k / 5^i % 5 = 2)).card) →
    k ∉ ({1, 2, 3, 4, 5, 9, 11, 17, 29} : Finset ℕ) →
    k ∉ ({7, 13, 25, 59, 61, 71, 191, 193} : Finset ℕ) →
    (∀ p ∈ [3, 11, 17, 19, 23, 131], p.Prime → p ≤ k →
      p < (∏ i ∈ range (1 + Nat.log p k),
        (if k / p ^ i % p = 0 then 1 else p - k / p ^ i % p)) + 2) →
    k = 53 ∨ k = 63 ∨ k = 73 ∨ k = 89 ∨ k = 263 ∨ k = 273 := by
  decide +kernel

-- In all six cases only two digits contribute. The units digit of 273 in base 7 is zero.
private lemma missing {p a b r : ℕ}
    (h : ∀ x y : Fin p, ¬ Nat.ModEq p (x.val.choose a * y.val.choose b) r)
    {x y : ℕ} (hx : x < p) (hy : y < p) : ¬ Nat.ModEq p (x.choose a * y.choose b) r :=
  h ⟨x, hx⟩ ⟨y, hy⟩

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_374173_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi he hf hsize h1 h2 h3
  have hk := sieve ⟨k, by omega⟩ hlo h1 h2 h3 he hf (fun p _ => hsize p)
  change k = 53 ∨ k = 63 ∨ k = 73 ∨ k = 89 ∨ k = 263 ∨ k = 273 at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨11, 3, by decide, by decide, by decide, fun f hf => ?_⟩
    rw [show 1 + Nat.log 11 53 = 2 by decide, prod_range_succ, prod_range_succ, prod_range_zero, one_mul]
    exact missing (a := 9) (b := 4) (by decide +kernel) (hf 0) (hf 1)
  · refine ⟨11, 3, by decide, by decide, by decide, fun f hf => ?_⟩
    rw [show 1 + Nat.log 11 63 = 2 by decide, prod_range_succ, prod_range_succ, prod_range_zero, one_mul]
    exact missing (a := 8) (b := 5) (by decide +kernel) (hf 0) (hf 1)
  · refine ⟨11, 2, by decide, by decide, by decide, fun f hf => ?_⟩
    rw [show 1 + Nat.log 11 73 = 2 by decide, prod_range_succ, prod_range_succ, prod_range_zero, one_mul]
    exact missing (a := 7) (b := 6) (by decide +kernel) (hf 0) (hf 1)
  · refine ⟨13, 3, by decide, by decide, by decide, fun f hf => ?_⟩
    rw [show 1 + Nat.log 13 89 = 2 by decide, prod_range_succ, prod_range_succ, prod_range_zero, one_mul]
    exact missing (a := 11) (b := 6) (by decide +kernel) (hf 0) (hf 1)
  · refine ⟨17, 3, by decide, by decide, by decide, fun f hf => ?_⟩
    rw [show 1 + Nat.log 17 263 = 2 by decide, prod_range_succ, prod_range_succ, prod_range_zero, one_mul]
    exact missing (a := 8) (b := 15) (by decide +kernel) (hf 0) (hf 1)
  · refine ⟨7, 3, by decide, by decide, by decide, fun f hf => ?_⟩
    rw [show 1 + Nat.log 7 273 = 3 by decide, prod_range_succ, prod_range_succ, prod_range_succ,
      prod_range_zero, one_mul, show 273 / 7^0 % 7 = 0 by decide, Nat.choose_zero_right, one_mul]
    exact missing (a := 4) (b := 5) (by decide +kernel) (hf 1) (hf 2)
