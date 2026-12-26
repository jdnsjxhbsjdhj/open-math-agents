import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Separation at low phases and an exponential window for the remaining phases. -/

namespace OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1

open Arxiv.«2607.05739» Filter
open scoped Topology

def H1 : Prop :=
  ∀ (n : ℕ) (k : ℤ), 2^96 ≤ n → k ≤ 21 →
    (1/2 : ℝ) < |angleSum n - (k:ℝ)*Real.pi|

def H2 : Prop :=
  let d := fun x : ℝ => Real.log (1+x/2)-Real.log (1-x/2)-Real.arctan x
  let c := -Real.log (1/2) - ∑' r : ℕ, d (1/((r:ℝ)+1))
  ∀ k : ℤ, 22 ≤ k → k ≤ 28 →
    let t := Real.exp ((k:ℝ)*Real.pi-c)
    let n := ⌊t⌋₊
    2^96 ≤ n → Odd (n:ℤ) →
    (∀ p : ℕ, p.Prime → p%4=3 → ¬ (p:ℤ) ∣ A (n%p)) →
    2/(n:ℝ)^2 < |t-((n:ℝ)+1/2+5/(24*(n:ℝ)))|

def H3 : Prop :=
  let d := fun x : ℝ => Real.log (1+x/2)-Real.log (1-x/2)-Real.arctan x
  let c := -Real.log (1/2) - ∑' r : ℕ, d (1/((r:ℝ)+1))
  ∀ k : ℤ, 29 ≤ k →
    let t := Real.exp ((k:ℝ)*Real.pi-c)
    let n := ⌊t⌋₊
    2^96 ≤ n → Odd (n:ℤ) →
    (∀ p : ℕ, p.Prime → p%4=3 → ¬ (p:ℤ) ∣ A (n%p)) →
    2/(n:ℝ)^2 < |t-((n:ℝ)+1/2+5/(24*(n:ℝ)))|

private theorem phase_window {n : ℕ} {k : ℤ} (hn : 2^96 ≤ n)
    (small : |angleSum n - (k:ℝ)*Real.pi| ≤ 1/(2:ℝ)^(n/8)) :
    let d := fun x : ℝ => Real.log (1+x/2)-Real.log (1-x/2)-Real.arctan x
    let c := -Real.log (1/2) - ∑' r : ℕ, d (1/((r:ℝ)+1))
    let t := Real.exp ((k:ℝ)*Real.pi-c)
    ⌊t⌋₊ = n ∧ |t-((n:ℝ)+1/2+5/(24*(n:ℝ)))| ≤ 2/(n:ℝ)^2 := by
  intro d c t
  have h64 : 64 ≤ n := by omega
  have hn64 : (64:ℝ) ≤ n := by exact_mod_cast h64
  have hbig : 1000*(n:ℝ)^4 ≤ (2:ℝ)^(n/8) := by
    exact_mod_cast ArctanPhase.quartic_le_exp (show 2^64 ≤ n by omega)
  let R := angleSum n-Real.log ((n:ℝ)+1/2)-c
  let η := (k:ℝ)*Real.pi-angleSum n
  have hη : |η| ≤ 1/(1000*(n:ℝ)^4) := by
    dsimp only [η]
    rw [abs_sub_comm]
    exact small.trans (one_div_le_one_div_of_le (by positivity) hbig)
  obtain ⟨lo,hi⟩ := ArctanPhase.explicit_remainder (show 1 ≤ n by omega)
  change 5/(24*((n:ℝ)+1)^2)-3/(64*(n:ℝ)^4) ≤ R at lo
  change R ≤ 5/(24*(n:ℝ)^2) at hi
  have ht : Real.exp ((k:ℝ)*Real.pi-c) = ((n:ℝ)+1/2)*Real.exp (R+η) := by
    rw [← Real.exp_log (show 0 < (n:ℝ)+1/2 by positivity), ← Real.exp_add]
    congr 1
    dsimp only [R,η]
    ring
  have err := ArctanPhase.inversion_error hn64 lo hi hη
  obtain ⟨low,high⟩ := ArctanPhase.inversion_unit_interval hn64 lo hi hη
  change ⌊Real.exp ((k:ℝ)*Real.pi-c)⌋₊ = n ∧ _
  refine ⟨(Nat.floor_eq_iff (Real.exp_pos _).le).mpr ⟨?_, ?_⟩, ?_⟩
  · rw [ht]
    linarith only [low]
  · rw [ht]
    exact high
  · simpa only [t, ht] using err

open private gap_error rationalError rationalGap
  from OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1

private theorem rational_of_phase {n : ℕ} {k : ℤ} (hn : 1 ≤ n)
    (hgap : 1/(2:ℝ)^(n/8) < |angleSum n - (k:ℝ)*Real.pi|) :
    ∃ M : ℕ, 1/(2:ℚ)^(min M (n/8)) + rationalError n M k < |rationalGap n M k| := by
  let C : ℝ := (2*|1-4*(k:ℝ)|+(n:ℝ))*2
  have hC : Tendsto (fun M : ℕ => C*(1/2:ℝ)^M) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ)<1)).const_mul C
  have hlimit : ∀ᶠ M : ℕ in atTop,
      C*(1/2:ℝ)^M < (|angleSum n-(k:ℝ)*Real.pi|-1/(2:ℝ)^(n/8))/2 :=
    hC.eventually_lt_const (by linarith)
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((eventually_ge_atTop (n/8)).and hlimit)
  obtain ⟨hle, hsmall⟩ := hM M le_rfl
  refine ⟨M, (Rat.cast_lt (K := ℝ)).mp ?_⟩
  rw [min_eq_right hle]
  push_cast
  have herr := gap_error hn M k
  change |(rationalGap n M k : ℝ) - (angleSum n-(k:ℝ)*Real.pi)| ≤
    (rationalError n M k : ℝ) at herr
  have heq : (rationalError n M k : ℝ) = C*(1/2:ℝ)^M := by
    unfold rationalError
    push_cast
    dsimp only [C]
    ring
  rw [heq] at herr ⊢
  have htri := abs_add_le (angleSum n-(k:ℝ)*Real.pi-(rationalGap n M k : ℝ))
    (rationalGap n M k : ℝ)
  rw [sub_add_cancel, abs_sub_comm (angleSum n-(k:ℝ)*Real.pi) (rationalGap n M k : ℝ)] at htri
  linarith only [htri, herr, hsmall]

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1.H2 := by
  intro low finite tail n k hn hodd _ sieve
  apply rational_of_phase (by omega)
  by_contra! small
  have hi : 22 ≤ k := by
    by_contra! hk
    have hp : (2:ℝ) ≤ (2:ℝ)^(n/8) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ n/8 by omega)
    exact (not_lt_of_ge (small.trans (one_div_le_one_div_of_le (by norm_num) hp)))
      (low n k hn (by omega))
  let d := fun x : ℝ => Real.log (1+x/2)-Real.log (1-x/2)-Real.arctan x
  let c := -Real.log (1/2) - ∑' r : ℕ, d (1/((r:ℝ)+1))
  let t := Real.exp ((k:ℝ)*Real.pi-c)
  have hw : 2^96 ≤ ⌊t⌋₊ → Odd (⌊t⌋₊:ℤ) →
      (∀ p : ℕ, p.Prime → p%4=3 → ¬ (p:ℤ) ∣ A (⌊t⌋₊%p)) →
      2/(⌊t⌋₊:ℝ)^2 < |t-((⌊t⌋₊:ℝ)+1/2+5/(24*(⌊t⌋₊:ℝ)))| := by
    by_cases hk : k ≤ 28
    · exact finite k hi hk
    · exact tail k (by omega)
  obtain ⟨floor_eq, error⟩ := phase_window hn small
  change ⌊t⌋₊ = n at floor_eq
  rw [floor_eq] at hw
  exact (not_lt_of_ge error) (hw hn hodd sieve)

end OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1
