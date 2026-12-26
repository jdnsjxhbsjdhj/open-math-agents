import OMAReductions.R_mo_486980_R1

-- Reduction mo-486980.R1.H3.R1 of step mo-486980.R1.H3
-- Credit: @Falcury

namespace OMA.R_mo_486980_R1_H3_R1

open Finset OMA.S_mo_486980

/- C is twice the fraction of ones in a window of t consecutive
binary digits of 3^n, ending just below position k-h. Positions
below the units digit are padded with zeros. Both bounds concern
averages over exponents n AND offsets h. No individual power has
to satisfy a digit frequency estimate. -/

/-- First moment: lower bound on the total number of ones. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let t := Nat.sqrt k
    let B := Ico (nExc k) (2 * nExc k + k) ×ˢ range k
    let C := fun z : ℕ × ℕ =>
      (2 : ℝ) * ((Nat.digits 2 ((3 ^ z.1 % 2 ^ (k - z.2)) / 2 ^ (k - z.2 - t))).count 1) / t
    (B.card : ℝ) ≤ (∑ z ∈ B, C z) + ((k : ℝ) ^ (7/8 : ℝ))^2 / 100

/-- Second moment: upper bound on the total number of ordered
pairs of ones in the same window, including diagonal pairs. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let t := Nat.sqrt k
    let B := Ico (nExc k) (2 * nExc k + k) ×ˢ range k
    let C := fun z : ℕ × ℕ =>
      (2 : ℝ) * ((Nat.digits 2 ((3 ^ z.1 % 2 ^ (k - z.2)) / 2 ^ (k - z.2 - t))).count 1) / t
    (∑ z ∈ B, (C z)^2) ≤ (B.card : ℝ) + ((k : ℝ) ^ (7/8 : ℝ))^2 / 100

lemma variance {B A : Finset (ℕ × ℕ)} {C : ℕ × ℕ → ℝ} {e : ℝ}
    (h₁ : (B.card : ℝ) ≤ (∑ z ∈ B, C z) + e)
    (h₂ : (∑ z ∈ B, (C z)^2) ≤ (B.card : ℝ) + e)
    (hsub : A ⊆ B) (hz : ∀ z ∈ A, C z = 0) : (A.card : ℝ) ≤ 3*e := by
  calc
    _ = ∑ z ∈ A, ((C z)^2 - 2*C z + 1) := by
      have one : (A.card : ℝ) = ∑ _z ∈ A, (1:ℝ) := by simp
      rw [one]
      apply sum_congr rfl
      intro z h
      rw [hz z h]
      norm_num
    _ ≤ ∑ z ∈ B, ((C z)^2 - 2*C z + 1) := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro z _ _
      nlinarith [sq_nonneg (C z - 1)]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
      linarith

/-- A delay at (n,k) also gives an empty window at (n+j,k-h)
whenever the bits dropped, steps taken and window length fit. -/
lemma emptyWindow {n k i j h t : ℕ}
    (hi : (3^n % 2^k) * 3^i < 2^k) (hs : j+h+t ≤ i) (hk : h+t ≤ k) :
    (3^(n+j) % 2^(k-h)) / 2^(k-h-t) = 0 := by
  let r := 3^n % 2^k
  have he : 3^(n+j) % 2^(k-h) = (r*3^j) % 2^(k-h) := by
    have hd : 2^(k-h) ∣ (2:ℕ)^k := pow_dvd_pow _ (by omega)
    rw [pow_add, Nat.mul_mod, Nat.mul_mod r, show r % 2^(k-h) = 3^n % 2^(k-h)
      from Nat.mod_mod_of_dvd _ hd]
  rw [he]
  apply Nat.div_eq_of_lt
  apply lt_of_le_of_lt (Nat.mod_le _ _)
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^(h+t)))
  calc
    r * 3^j * 2^(h+t) ≤ r * 3^j * 3^(h+t) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ ≤ r * 3^i := by
      rw [mul_assoc, ← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ < 2^k := hi
    _ = _ := by rw [← pow_add, show k-h-t+(h+t) = k by omega]

lemma scales {k : ℕ} (hk : 16 ≤ k) :
    2 * (Nat.sqrt k : ℝ) ≤ (k : ℝ) ^ (7/8 : ℝ) ∧ (k : ℝ) ^ (7/8 : ℝ) ≤ k := by
  have one : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have four : (4:ℝ) ≤ (k:ℝ) ^ (3/4:ℝ) := calc
    _ = Real.sqrt 16 := by norm_num
    _ ≤ Real.sqrt k := Real.sqrt_le_sqrt (by exact_mod_cast hk)
    _ ≤ _ := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    have hs : (Nat.sqrt k : ℝ)^2 ≤ k := by exact_mod_cast Nat.sqrt_le' k
    rw [← Real.rpow_mul_natCast (by positivity),
      show (7/8:ℝ) * ((2:ℕ):ℝ) = 3/4 + 1 by norm_num,
      Real.rpow_add (by linarith), Real.rpow_one, mul_pow]
    exact mul_le_mul (by norm_num; exact four) hs (by positivity) (by positivity)
  · simpa using Real.rpow_le_rpow_of_exponent_le one (by norm_num : (7/8:ℝ) ≤ 1)

theorem main : H1 → H2 → OMA.R_mo_486980_R1.H3 := by
  rintro ⟨K,hK⟩ ⟨L,hL⟩
  refine ⟨8/7,by norm_num,max 16 (max K L),?_⟩
  intro k hk n hn hn' _ i hi
  rw [show (1:ℝ) / (8/7) = 7/8 by norm_num]
  by_contra! h
  let R := (k:ℝ)^(7/8:ℝ)
  let d := ⌊R/4⌋₊
  let t := Nat.sqrt k
  let A := Icc n (n+d) ×ˢ range (d+1)
  let B := Ico (nExc k) (2 * nExc k + k) ×ˢ range k
  let C := fun z : ℕ × ℕ =>
    (2 : ℝ) * ((Nat.digits 2 ((3 ^ z.1 % 2 ^ (k - z.2)) / 2 ^ (k - z.2 - t))).count 1) / t
  obtain ⟨ht,hk'⟩ := scales (k := k) (by omega)
  change 2*(t:ℝ) ≤ R at ht
  change R ≤ (k:ℝ) at hk'
  change R ≤ (i:ℝ) at h
  have hd : (d:ℝ) ≤ R/4 := Nat.floor_le (by unfold R; positivity)
  have hdk : d < k := by
    have pos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    exact_mod_cast (show (d:ℝ) < k by linarith)
  have hdt : d+d+t ≤ k := by
    exact_mod_cast (show (d:ℝ)+d+t ≤ k by linarith)
  have hdi : d+d+t ≤ i := by
    exact_mod_cast (show (d:ℝ)+d+t ≤ i by linarith)
  have sub : A ⊆ B := by
    rintro ⟨p,q⟩ hm
    simp only [A, B, mem_product, mem_Icc, mem_Ico, mem_range] at hm ⊢
    omega
  have hz : ∀ z ∈ A, C z = 0 := by
    rintro ⟨p,q⟩ hm
    simp only [A, mem_product, mem_Icc, mem_range] at hm
    have he := emptyWindow (j := p-n) (h := q) (t := t) hi (by omega) (by omega)
    rw [show n+(p-n) = p by omega] at he
    simp [C,he]
  have hv := variance (C := C) (hK k (by omega)) (hL k (by omega)) sub hz
  have hc : A.card = (d+1)*(d+1) := by
    unfold A
    rw [card_product, Nat.card_Icc, card_range]
    congr 1
    omega
  rw [hc] at hv
  push_cast at hv
  have hf : R/4 < (d:ℝ)+1 := Nat.lt_floor_add_one _
  have hs := pow_lt_pow_left₀ hf (by unfold R; positivity) (by decide : 2 ≠ 0)
  change ((d:ℝ)+1)*((d:ℝ)+1) ≤ 3*(R^2/100) at hv
  nlinarith [sq_nonneg R]

end OMA.R_mo_486980_R1_H3_R1
