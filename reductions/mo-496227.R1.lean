import OMAStatements.S_mo_496227
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_496227
open MatrixGroups MeasureTheory Set

namespace OMA.R_mo_496227_R1

/-- The exact completed Mellin formula after symmetrizing about the centre.
For negative root number the formula removes one forced central factor. -/
def H1 : Prop :=
  ∀ (k : ℕ) (hk : 0 < (k : ℤ)) (f : LevelOneCuspForm k), Even k →
    ∀ x : ℝ, 0 < x →
      let integrand (t : ℝ) : ℝ :=
        (if k % 4 = 0 ∨ 1 ≤ t then 1 else -1) *
          (t ^ ((k : ℝ) / 2 - 1) * (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re) *
          (if k % 4 = 0 then Real.cosh (x * |Real.log t|)
           else if x = 0 then |Real.log t| else Real.sinh (x * |Real.log t|) / x)
      IntegrableOn integrand (Ioi 0) ∧
      (ModularForm.Λ (Γ := 𝒮ℒ) hk f (((k : ℝ) / 2 + x : ℝ) : ℂ)).re =
        (if k % 4 = 0 then 1 else x) * ∫ t in Ioi (0 : ℝ), integrand t

/-- For each ordinate on the imaginary axis, the normalized kernel increases
with the distance from the centre. -/
def H2 : Prop :=
  ∀ (k : ℕ) (u : ℝ), 0 ≤ u →
    MonotoneOn (fun x : ℝ ↦ if k % 4 = 0 then Real.cosh (x * u)
      else if x = 0 then u else Real.sinh (x * u) / x) (Ici 0)

/-- A single eigenform has a positive integrated lower bound on every cell of
a finite uniform grid. This only calls for integrals at grid endpoints. -/
def H3 : Prop :=
  ∀ k : ℕ, 0 < (k : ℤ) → 3 ≤ Module.finrank ℂ (LevelOneCuspForm k) →
    Even k ∧ ∃ (f : LevelOneCuspForm k) (c : ℝ) (N : ℕ),
      IsNormalizedHeckeEigenform f ∧ 0 < N ∧
        let integrand (x t : ℝ) : ℝ :=
          (if k % 4 = 0 ∨ 1 ≤ t then 1 else -1) *
            (t ^ ((k : ℝ) / 2 - 1) * (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re) *
            (if k % 4 = 0 then Real.cosh (x * |Real.log t|)
             else if x = 0 then |Real.log t| else Real.sinh (x * |Real.log t|) / x)
        let grid (j : ℕ) : ℝ := (j : ℝ) / (2 * (N : ℝ))
        ∀ j < N,
          let lower (t : ℝ) : ℝ :=
            min (c * integrand (grid j) t) (c * integrand (grid (j + 1)) t)
          IntegrableOn lower (Ioi 0) ∧ 0 < ∫ t in Ioi (0 : ℝ), lower t

private theorem grid_cover {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hx : 0 < x) (hx' : x ≤ 1 / 2) :
    ∃ j < N, (j : ℝ) / (2 * (N : ℝ)) ≤ x ∧
      x ≤ ((j + 1 : ℕ) : ℝ) / (2 * (N : ℝ)) := by
  let D : ℝ := 2 * (N : ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  let m := ⌈D * x⌉₊
  have hm : 0 < m := Nat.one_le_ceil_iff.mpr (mul_pos hD hx)
  have hmN : m ≤ N := Nat.ceil_le.mpr (by dsimp [D]; nlinarith)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, m = j + 1 := ⟨m - 1, by omega⟩
  refine ⟨j, by omega, ?_, ?_⟩
  · have hjm : j < m := by omega
    have h : (j : ℝ) < D * x := Nat.lt_ceil.mp hjm
    exact (div_le_iff₀ hD).mpr (by linarith)
  · have h : D * x ≤ (m : ℝ) := Nat.le_ceil _
    rw [hj] at h
    exact (le_div_iff₀ hD).mpr (by linarith)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_496227.main := by
  intro h₁ h₂ h₃ k hk hdim
  obtain ⟨he, f, c, N, hf, hN, hcert⟩ := h₃ k hk hdim
  refine ⟨f, hf, ?_⟩
  intro s hs hs'
  let x : ℝ := s - 1 / 2
  have hx : 0 < x := sub_pos.mpr hs
  have hx' : x ≤ 1 / 2 := by dsimp [x]; linarith
  obtain ⟨j, hj, hleft, hright⟩ := grid_cover hN hx hx'
  let a : ℝ := (j : ℝ) / (2 * (N : ℝ))
  let b : ℝ := ((j + 1 : ℕ) : ℝ) / (2 * (N : ℝ))
  let density (t : ℝ) : ℝ :=
    (if k % 4 = 0 ∨ 1 ≤ t then 1 else -1) *
      (t ^ ((k : ℝ) / 2 - 1) * (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re)
  let kernel (y u : ℝ) : ℝ := if k % 4 = 0 then Real.cosh (y * u)
    else if y = 0 then u else Real.sinh (y * u) / y
  let integrand (y t : ℝ) : ℝ := density t * kernel y |Real.log t|
  let lower (t : ℝ) : ℝ := min (c * integrand a t) (c * integrand b t)
  obtain ⟨hLow, hPos⟩ := hcert j hj
  obtain ⟨hInt, hEq⟩ := h₁ k hk f he x hx
  change IntegrableOn lower (Ioi 0) at hLow
  change 0 < ∫ t in Ioi (0 : ℝ), lower t at hPos
  change IntegrableOn (integrand x) (Ioi 0) at hInt
  have hMono : ∀ t : ℝ, lower t ≤ c * integrand x t := by
    intro t
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hb : 0 ≤ b := ha.trans (hleft.trans hright)
    have hL : kernel a |Real.log t| ≤ kernel x |Real.log t| :=
      h₂ k |Real.log t| (abs_nonneg _) ha hx.le hleft
    have hR : kernel x |Real.log t| ≤ kernel b |Real.log t| :=
      h₂ k |Real.log t| (abs_nonneg _) hx.le hb hright
    change min (c * (density t * kernel a |Real.log t|))
      (c * (density t * kernel b |Real.log t|)) ≤ c * (density t * kernel x |Real.log t|)
    simp only [← mul_assoc]
    rcases le_total 0 (c * density t) with hn | hn
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hL hn)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hR hn)
  have hIntegral := integral_mono hLow (hInt.const_mul c) hMono
  rw [integral_const_mul] at hIntegral
  have hNonzero : (∫ t in Ioi (0 : ℝ), integrand x t) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hIntegral
    exact (not_lt_of_ge hIntegral) hPos
  have hFactor : (if k % 4 = 0 then 1 else x) ≠ 0 := by split <;> positivity
  have hLam : ModularForm.Λ (Γ := 𝒮ℒ) hk f (((k : ℝ) / 2 + x : ℝ) : ℂ) ≠ 0 := by
    intro hz
    have hh := congrArg Complex.re hz
    rw [hEq, Complex.zero_re] at hh
    exact (mul_ne_zero hFactor hNonzero) hh
  have harg : s + ((k : ℝ) - 1) / 2 = (k : ℝ) / 2 + x := by dsimp [x]; ring
  rw [harg, ModularForm.L]
  apply mul_ne_zero hLam
  apply div_ne_zero (by norm_num)
  unfold Complex.Gammaℂ
  have hbase : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  refine mul_ne_zero (mul_ne_zero (by norm_num) (Complex.cpow_ne_zero_iff.mpr (Or.inl hbase))) ?_
  apply Complex.Gamma_ne_zero_of_re_pos
  simp only [Complex.ofReal_re]
  positivity

end OMA.R_mo_496227_R1
