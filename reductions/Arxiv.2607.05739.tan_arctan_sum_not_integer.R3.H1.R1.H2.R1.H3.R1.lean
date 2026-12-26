import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1

open Arxiv.«2607.05739»

def H1 : Prop :=
  let d := fun x : ℝ => Real.log (1+x/2)-Real.log (1-x/2)-Real.arctan x
  let c := -Real.log (1/2) - ∑' r : ℕ, d (1/((r:ℝ)+1))
  ∀ (k n : ℕ), 58 ≤ k → k ≤ 232 → k % 2 = 0 → 1 ≤ n →
    let gap := (k:ℝ)*(Real.pi/2) - c - Real.log ((n:ℝ)+1/2)
    0 < gap → gap < 1/(3*(n:ℝ)^2) → False

def H2 : Prop :=
  let d := fun x : ℝ => Real.log (1+x/2)-Real.log (1-x/2)-Real.arctan x
  let c := -Real.log (1/2) - ∑' r : ℕ, d (1/((r:ℝ)+1))
  ∀ (k : ℤ) (n : ℕ), 117 ≤ k → 2^96 ≤ n → Odd (n:ℤ) →
    (∀ p : ℕ, p.Prime → p%4=3 → ¬ (p:ℤ) ∣ A (n%p)) →
    let center : ℝ := (n:ℝ)+1/2+5/(24*(n:ℝ))
    let radius : ℝ := 2/(n:ℝ)^2
    let phase : ℝ := (k:ℝ)*Real.pi - c
    phase < Real.log (center-radius) ∨ Real.log (center+radius) < phase

private theorem log_window {N z : ℝ} (hN : 64 ≤ N)
    (h : |Real.exp z - (N+1/2+5/(24*N))| ≤ 2/N^2) :
    0 < z - Real.log (N+1/2) ∧ z - Real.log (N+1/2) < 1/(3*N^2) := by
  have hn : 0 < N := by linarith
  have hx : 0 < N+1/2 := by positivity
  have hlo : 0 < 5/(24*N)-2/N^2 := by
    field_simp
    linarith only [hN]
  have hup : 5/(24*N)+2/N^2 < (N+1/2)*(1/(3*N^2)) := by
    field_simp
    linarith only [hN]
  have e₁ : Real.exp (Real.log (N+1/2)) < Real.exp z := by
    rw [Real.exp_log hx]
    linarith only [hlo, (abs_le.mp h).1]
  have e₂ : Real.exp z < Real.exp (Real.log (N+1/2)+1/(3*N^2)) := by
    rw [Real.exp_add,Real.exp_log hx]
    have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/(3*N^2))) hx.le
    linarith only [hup, (abs_le.mp h).2, hmul]
  exact ⟨by linarith only [Real.exp_lt_exp.mp e₁], by linarith only [Real.exp_lt_exp.mp e₂]⟩

theorem main : H1 → H2 → OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1.H3 := by
  intro finite tail k hk t n hn hodd hsieve
  by_contra! close
  have hN : (64:ℝ) ≤ n := by exact_mod_cast (show 64 ≤ n by omega)
  let d := fun x : ℝ => Real.log (1+x/2)-Real.log (1-x/2)-Real.arctan x
  let c := -Real.log (1/2) - ∑' r : ℕ, d (1/((r:ℝ)+1))
  let z : ℝ := (k:ℝ)*Real.pi - c
  let center : ℝ := (n:ℝ)+1/2+5/(24*(n:ℝ))
  let radius : ℝ := 2/(n:ℝ)^2
  change |Real.exp z - center| ≤ radius at close
  by_cases hlast : k ≤ 116
  · let j : ℕ := (2*k).toNat
    have hj : (j:ℤ) = 2*k := Int.toNat_of_nonneg (by omega)
    have hjR : (j:ℝ) = 2*(k:ℝ) := by exact_mod_cast hj
    have hz : (j:ℝ)*(Real.pi/2) - c = z := by rw [hjR]; dsimp [z]; ring
    obtain ⟨lo, hi⟩ := log_window hN close
    have no := finite j n (by omega) (by omega) (by omega) (by omega)
    dsimp only at no
    rw [hz] at no
    exact no lo hi
  · have hlo : 0 < center-radius := by
      dsimp [center, radius]
      have hnpos : 0 < (n:ℝ) := by linarith
      have hp : 0 < 5/(24*(n:ℝ))-2/(n:ℝ)^2 := by
        field_simp
        linarith only [hN]
      linarith only [hp,hN]
    have hhi : 0 < center+radius := by
      dsimp [center, radius]
      have : 0 < (n:ℝ) := by linarith
      positivity
    obtain h | h := tail k n (by omega) hn hodd hsieve
    · have bound := Real.exp_lt_exp.mpr h
      rw [Real.exp_log hlo] at bound
      linarith only [bound, (abs_le.mp close).1]
    · have bound := Real.exp_lt_exp.mpr h
      rw [Real.exp_log hhi] at bound
      linarith only [bound, (abs_le.mp close).2]

end OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1
