import OMAReductions.R_Erdos821_erdos_821_variants_lichtman_R3
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log

/-! Credit: @bigdegenenergy for the smooth shifted prime reduction. -/

open Filter

namespace OMA.R_Erdos821_erdos_821_variants_lichtman_R3_H1_R1

/-- The analytic input sampled only at dyadic scales, with no exception for 2. -/
def H1 : Prop :=
  ∃ (θ C : ℝ) (A : ℕ), 0 ≤ θ ∧ θ < 1 - 0.71568 ∧ 0 < C ∧
    ∀ᶠ j : ℕ in atTop, ∃ s : Finset ℕ,
      C * (2 : ℝ)^j / Real.log ((2 : ℝ)^j)^A ≤ (s.card : ℝ) ∧
      ∀ p ∈ s, p.Prime ∧ p ≤ 2^j ∧
        ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ ((2 : ℝ)^j)^θ

/-- A monotone function inherits a dyadic lower bound, up to a factor of two. -/
def H2 : Prop :=
  ∀ (F : ℕ → ℝ) (C : ℝ) (A : ℕ), Monotone F → 0 < C →
    (∀ᶠ j : ℕ in atTop, C * (2 : ℝ)^j / Real.log ((2 : ℝ)^j)^A ≤ F (2^j)) →
    ∀ᶠ x : ℕ in atTop, (C / 2) * (x : ℝ) / (Real.log (x : ℝ))^A ≤ F x

/-- A linear lower bound divided by a log power eventually exceeds any fixed loss. -/
def H3 : Prop :=
  ∀ (A : ℕ) (C B : ℝ), 0 < C → 0 < B →
    ∀ᶠ x : ℕ in atTop, B ≤ C * (x : ℝ) / (Real.log (x : ℝ))^A

theorem dyadic_interpolation : H2 := by
  intro F C A hF hC h
  obtain ⟨J, hJ⟩ := eventually_atTop.mp h
  apply eventually_atTop.mpr
  refine ⟨2 ^ (max J 1), ?_⟩
  intro x hx
  let j := Nat.log 2 x
  have hx0 : x ≠ 0 := by
    have hp : 0 < (2 : ℕ) ^ (max J 1) := by positivity
    omega
  have hj : max J 1 ≤ j := Nat.le_log_of_pow_le (by decide) hx
  have hj1 : 1 ≤ j := (le_max_right J 1).trans hj
  have hlow : 2 ^ j ≤ x := Nat.pow_log_le_self 2 hx0
  have hhigh : x < 2 ^ j * 2 := by
    simpa only [pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) x
  have hlow' : (2 : ℝ) ^ j ≤ (x : ℝ) := by exact_mod_cast hlow
  have hhigh' : (x : ℝ) < (2 : ℝ)^j * 2 := by exact_mod_cast hhigh
  have hp : (1 : ℝ) < (2 : ℝ)^j := one_lt_pow₀ (by norm_num) (by omega)
  have hpos := Real.log_pos hp
  have hl := Real.log_le_log (by positivity : 0 < (2 : ℝ)^j) hlow'
  have hA := pow_le_pow_left₀ hpos.le hl A
  calc
    _ ≤ C * (2 : ℝ)^j / (Real.log (x : ℝ))^A := by
      apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ (Real.log (x : ℝ))^A)
      nlinarith only [mul_le_mul_of_nonneg_left hhigh'.le hC.le]
    _ ≤ C * (2 : ℝ)^j / Real.log ((2 : ℝ)^j)^A :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hpos _) hA
    _ ≤ F (2^j) := hJ j ((le_max_left J 1).trans hj)
    _ ≤ F x := hF hlow

theorem log_growth : H3 := by
  intro A C B hC hB
  have h := (isLittleO_log_rpow_rpow_atTop (A : ℝ) (show (0 : ℝ) < 1 by norm_num)).bound
    (div_pos hC hB)
  have h' : ∀ᶠ x : ℕ in atTop,
      ‖Real.log (x : ℝ) ^ (A : ℝ)‖ ≤ C / B * ‖(x : ℝ) ^ (1 : ℝ)‖ :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  filter_upwards [h', eventually_ge_atTop (2 : ℕ)] with x hx hx2
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hx0 : (0 : ℝ) ≤ x := by positivity
  have hl := Real.log_pos hx1
  rw [Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg (pow_nonneg hl.le _),
    Real.norm_of_nonneg hx0] at hx
  apply (le_div_iff₀ (pow_pos hl _)).2
  have hh := mul_le_mul_of_nonneg_right hx hB.le
  rwa [mul_assoc, mul_comm (x : ℝ) B, ← mul_assoc, div_mul_cancel₀ _ hB.ne',
    mul_comm] at hh

theorem main : H1 → H2 → H3 → OMA.R_Erdos821_erdos_821_variants_lichtman_R3.H1 := by
  classical
  intro ha hinter hgrowth
  obtain ⟨θ, C, A, hθ, hθ', hC, h⟩ := ha
  let s (x : ℕ) := (Finset.range (x + 1)).filter (fun p => p.Prime ∧
    ∀ (q : ℕ), q ∈ (p - 1).primeFactors → (q : ℝ) ≤ (x : ℝ)^θ)
  have hs (x p : ℕ) : p ∈ s x ↔ p.Prime ∧ p ≤ x ∧
      ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ (x : ℝ)^θ := by
    simp only [s, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    tauto
  have hmon : Monotone (fun x : ℕ => ((s x).card : ℝ)) := by
    intro x y hxy
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hprime, hpx, hq⟩ := (hs x p).1 hp
    refine (hs y p).2 ⟨hprime, hpx.trans hxy, fun q hq' => (hq q hq').trans ?_⟩
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hxy) hθ
  have hdyadic : ∀ᶠ j : ℕ in atTop,
      C * (2 : ℝ)^j / Real.log ((2 : ℝ)^j)^A ≤ ((s (2^j)).card : ℝ) := by
    filter_upwards [h] with j hj
    obtain ⟨t, ht, hp⟩ := hj
    apply ht.trans
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro p hpt
    obtain ⟨hprime, hpx, hq⟩ := hp p hpt
    refine (hs _ _).2 ⟨hprime, hpx, ?_⟩
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hq
  refine ⟨θ, C / 4, A, hθ, hθ', by positivity, ?_⟩
  filter_upwards [hinter _ C A hmon hC hdyadic,
    hgrowth A (C / 4) 1 (by positivity) zero_lt_one] with x hx hlarge
  have hcard : ((s x).card : ℝ) ≤ (((s x).erase 2).card : ℝ) + 1 := by
    by_cases h2 : 2 ∈ s x
    · exact_mod_cast (Finset.card_erase_add_one h2).ge
    · rw [Finset.erase_eq_of_notMem h2]
      linarith
  refine ⟨(s x).erase 2, ?_, ?_⟩
  · have heq : (C / 2) * (x : ℝ) / Real.log (x : ℝ)^A =
        2 * ((C / 4) * (x : ℝ) / Real.log (x : ℝ)^A) := by ring
    rw [heq] at hx
    linarith
  · intro p hp
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    obtain ⟨hprime, hpx, hq⟩ := (hs x p).1 hmem
    exact ⟨hprime, by have := hprime.two_le; omega, hpx, hq⟩

end OMA.R_Erdos821_erdos_821_variants_lichtman_R3_H1_R1
