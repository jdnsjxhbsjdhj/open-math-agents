import OMAReductions.R_Erdos342_erdos_342_parts_i_R1

/-!
# Detecting a change of frequency by five-term progressions

For a term x above 500, use a reference frequency u chosen separately for x.
It needs a margin of 1/100 at x and a phase spread of at most 48/100 on
[128x, 512x]. The location of this latter interval of phases is free.

If t fails at x, the frequency difference δ satisfies δ x > 1/100.
Choose a progression with step d near 0.27 / δ in the distant block.
At frequency u its four phase increments must coincide, so each is at
most 0.12 in absolute value. At frequency t the same integer lift of the
step still works if all five phases are in the broad arc. But now each
increment has magnitude at least 0.14, too large for four such increments.
-/

namespace OMA.R_Erdos342_erdos_342_parts_i_R1_H2_R2

open Erdos342

/-- Finite integer bounds on the first 500 values of the ambient number line.
Both endpoints of the frequency interval lie in the same allowed band. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsUlamSequence a → ∀ i : ℕ, a i ≤ 500 → a i ≠ 2 →
    ∃ z : ℕ, 100000 * z + 21000 ≤ 40925 * a i ∧
      40927 * a i ≤ 100000 * z + 76000

/-- Local phase concentration. Only the phase of the original term is anchored. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsUlamSequence a → ∀ i : ℕ, 500 < a i →
    ∃ u c : ℝ, u ∈ Set.Icc (40925/100000 : ℝ) (40927/100000) ∧
      Int.fract (u * a i) ∈ Set.Icc (22/100 : ℝ) (75/100) ∧
      ∀ j : ℕ, 128 * a i ≤ a j → a j ≤ 512 * a i →
        Int.fract (u * a j) ∈ Set.Icc c (c + 48/100)

/-- An integer question about the gaps of five-term progressions in a finite block.
The gap need only approximate the requested scale within a factor of 7/6. -/
def H3 : Prop :=
  ∀ a : ℕ → ℕ, IsUlamSequence a → ∀ i : ℕ, 500 < a i →
    ∀ D : ℕ, 13000 ≤ D → D ≤ 27 * a i →
      ∃ b d : ℕ, 128 * a i ≤ b ∧ b + 4*d ≤ 512 * a i ∧ D ≤ d ∧ 6*d ≤ 7*D ∧
        ∀ k : ℕ, k ≤ 4 → ∃ j : ℕ, a j = b + k*d

theorem inBand (y : ℝ) (z : ℤ) (hl : (z : ℝ) + 21/100 ≤ y)
    (hr : y ≤ (z : ℝ) + 76/100) :
    Int.fract y ∈ Set.Icc (21/100 : ℝ) (76/100) := by
  have hz : ⌊y⌋ = z := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  rw [Int.fract, hz]
  constructor <;> linarith

/-- An increment congruent to D modulo one is forced to be D - z if the
entire range of possible increments is less than one away from D - z. -/
theorem slopeBound (B D c w : ℝ) (z : ℤ)
    (h : ∀ k : ℕ, k ≤ 4 → Int.fract (B + k * D) ∈ Set.Icc c (c + w))
    (hz : |D - (z : ℝ)| + w < 1) :
    4 * |D - (z : ℝ)| ≤ w := by
  have step (k : ℕ) (hk : k < 4) :
      Int.fract (B + (↑(k+1) : ℝ) * D) =
        Int.fract (B + k * D) + (D - (z : ℝ)) := by
    obtain ⟨hl, hu⟩ := h k (by omega)
    obtain ⟨hl', hu'⟩ := h (k+1) hk
    have hb := abs_lt.mp (show |D - (z : ℝ)| < 1 - w by linarith)
    let e : ℤ := ⌊B + (↑(k+1) : ℝ) * D⌋ - ⌊B + k * D⌋ - z
    have he : (e : ℝ) = Int.fract (B + k * D) + (D - (z : ℝ)) -
        Int.fract (B + (↑(k+1) : ℝ) * D) := by
      simp only [e, Int.fract, Int.cast_sub, Nat.cast_add, Nat.cast_one]
      ring
    have el : (-1 : ℝ) < (e : ℝ) := by linarith
    have eu : (e : ℝ) < 1 := by linarith
    have el' : (-1 : ℤ) < e := by exact_mod_cast el
    have eu' : e < 1 := by exact_mod_cast eu
    have : e = 0 := by omega
    rw [this, Int.cast_zero] at he
    linarith
  have total (k : ℕ) (hk : k ≤ 4) :
      Int.fract (B + k * D) = Int.fract B + k * (D - (z : ℝ)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [step k hk, ih (by omega), Nat.cast_succ]
      ring
  obtain ⟨h0, h0'⟩ := h 0 (by decide)
  obtain ⟨h4, h4'⟩ := h 4 le_rfl
  have ht := total 4 le_rfl
  norm_num at h0 h0' h4 h4' ht
  rw [← abs_of_pos (show (0 : ℝ) < 4 by norm_num), ← abs_mul]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem incompatible (A B U T c : ℝ)
    (hu : ∀ k : ℕ, k ≤ 4 → Int.fract (A + k * U) ∈ Set.Icc c (c + 48/100))
    (ht : ∀ k : ℕ, k ≤ 4 →
      Int.fract (B + k * T) ∈ Set.Icc (21/100 : ℝ) (76/100))
    (hlo : 26/100 ≤ |T - U|) (hhi : |T - U| ≤ 32/100) : False := by
  let z : ℤ := ⌊A + U⌋ - ⌊A⌋
  obtain ⟨h0, h0'⟩ := hu 0 (by decide)
  obtain ⟨h1, h1'⟩ := hu 1 (by decide)
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, Int.fract]
    at h0 h0' h1 h1'
  have hz : |U - (z : ℝ)| ≤ 48/100 := by
    simp only [z, Int.cast_sub]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have su := slopeBound A U c (48/100) z hu (by linarith)
  have tri := abs_sub_le T U (z : ℝ)
  have st := slopeBound B T (21/100) (55/100) z
    (by rw [show (21/100 : ℝ) + 55/100 = 76/100 by norm_num]
        exact ht) (by linarith)
  have tri' := abs_sub_le T (z : ℝ) U
  rw [abs_sub_comm (z : ℝ) U] at tri'
  linarith

/-- Round the reciprocal scale down, leaving room for the gap approximation. -/
theorem chooseScale (δ : ℝ) (x : ℕ) (hδ : 0 < δ) (hu : δ ≤ 2/100000)
    (hx : 1/100 < δ * x) :
    ∃ D : ℕ, 13000 ≤ D ∧ D ≤ 27*x ∧
      ∀ d : ℕ, D ≤ d → 6*d ≤ 7*D → 26/100 ≤ δ*d ∧ δ*d ≤ 32/100 := by
  let D : ℕ := ⌊(27/100) / δ⌋₊
  have hl : (D : ℝ) * δ ≤ 27/100 :=
    (le_div_iff₀ hδ).mp (Nat.floor_le (by positivity))
  have hr : 27/100 < ((D : ℝ) + 1) * δ :=
    (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
  refine ⟨D, ?_, ?_, ?_⟩
  · have h : (13000 : ℝ) ≤ D := by
      apply le_of_mul_le_mul_right _ hδ
      linarith
    exact_mod_cast h
  · have h : (D : ℝ) ≤ 27 * x := by
      apply le_of_mul_le_mul_right _ hδ
      linarith
    exact_mod_cast h
  · intro d hd hd'
    have h : (D : ℝ) ≤ d := by exact_mod_cast hd
    have h' : 6 * (d : ℝ) ≤ 7 * D := by exact_mod_cast hd'
    constructor
    · linarith [mul_le_mul_of_nonneg_right h hδ.le]
    · linarith [mul_le_mul_of_nonneg_right h' hδ.le]

theorem main : H1 → H2 → H3 → OMA.R_Erdos342_erdos_342_parts_i_R1.H2 := by
  intro hsmall hlocal hgap a ha t ht i hne hbad
  obtain ⟨htl, htu⟩ := ht
  by_cases hs : a i ≤ 500
  · obtain ⟨z, hl, hr⟩ := hsmall a ha i hs hne
    have hl' : 100000 * (z : ℝ) + 21000 ≤ 40925 * a i := by exact_mod_cast hl
    have hr' : 40927 * (a i : ℝ) ≤ 100000 * z + 76000 := by exact_mod_cast hr
    have hn : 0 ≤ (a i : ℝ) := by positivity
    exfalso
    apply hbad
    apply inBand _ (z : ℤ)
    · push_cast
      linarith [mul_le_mul_of_nonneg_right htl hn]
    · push_cast
      linarith [mul_le_mul_of_nonneg_right htu hn]
  have hi : 500 < a i := by omega
  obtain ⟨u, c, ⟨hul, huu⟩, ⟨hxl, hxu⟩, hblock⟩ := hlocal a ha i hi
  have hx : 1/100 < |t-u| * a i := by
    by_contra! h
    rw [← abs_of_nonneg (Nat.cast_nonneg (a i) : (0 : ℝ) ≤ a i), ← abs_mul] at h
    obtain ⟨h₁, h₂⟩ := abs_le.mp h
    simp only [Int.fract] at hxl hxu
    exact hbad (inBand _ ⌊u * a i⌋ (by linarith) (by linarith))
  have hpos : 0 < |t-u| := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg (a i))]
  have hδ : |t-u| ≤ 2/100000 := abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨D, hl, hr, hscale⟩ := chooseScale _ _ hpos hδ hx
  obtain ⟨b, d, hb, hend, hd, hd', hap⟩ := hgap a ha i hi D hl hr
  have hdiff := hscale d hd hd'
  rw [← abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d), ← abs_mul, sub_mul] at hdiff
  have points (k : ℕ) (hk : k ≤ 4) :
      ∃ j : ℕ, 128 * a i ≤ a j ∧ a j ≤ 512 * a i ∧
        ∀ r : ℝ, r * b + k * (r * d) = r * a j := by
    obtain ⟨j, hj⟩ := hap k hk
    have := Nat.mul_le_mul_right d hk
    refine ⟨j, by omega, by omega, ?_⟩
    intro r
    rw [hj]
    push_cast
    ring
  by_contra hnone
  apply incompatible (u*b) (t*b) (u*d) (t*d) c _ _ hdiff.1 hdiff.2
  · intro k hk
    obtain ⟨j, hjl, hju, he⟩ := points k hk
    rw [he u]
    exact hblock j hjl hju
  · intro k hk
    obtain ⟨j, hjl, hju, he⟩ := points k hk
    rw [he t]
    by_contra hout
    exact hnone ⟨j, by omega, hju, by omega, hout⟩

end OMA.R_Erdos342_erdos_342_parts_i_R1_H2_R2
