import OMAReductions.R_mo_495980_R1
import Mathlib

/-! The cusp parabolics reduce every integer dilation to one of the indicated
representatives. The negative orbit has a one-step preperiod. -/
open OMA.S_mo_495980 OMA.R_mo_495980_R1

theorem OMA.solution : OMA.R_mo_495980_R1.H3 := by
  intro P hi hf
  have posCycle (n : ℕ) :
      P ((7:ℚ)^(n+16)*cusp) = P ((7:ℚ)^n*cusp) := by
    let m : ℤ := 13742794229664*7^n
    have h := hi.1 ((7:ℚ)^n*cusp) m
    convert h using 2 <;> push_cast [m] <;> norm_num [pow_add,cusp] <;> ring
  have negCycle (n : ℕ) :
      P (cusp/(7:ℚ)^(n+10)) = P (cusp/(7:ℚ)^(n+1)) := by
    let r : ℚ := cusp/(7:ℚ)^(n+1)
    let m : ℤ := 3614200*7^n
    have hr : 0<r := by dsimp [r,cusp]; positivity
    have hm : 0≤(m:ℚ) := by dsimp [m]; positivity
    have nz : 1+189*(m:ℚ)*r ≠ 0 := by positivity
    have h := hi.2 r m nz
    have id : r/(1+189*(m:ℚ)*r)=cusp/(7:ℚ)^(n+10) := by
      dsimp [r,m,cusp]
      push_cast
      rw [pow_add,pow_succ]
      field_simp
      <;> ring
    rw [id] at h
    exact h
  have pos (n : ℕ) : P ((7:ℚ)^n*cusp)≠P 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n<16
      · exact hf.1 n small
      · obtain ⟨m,rfl⟩ : ∃ m, n=m+16 := ⟨n-16,by omega⟩
        rw [posCycle]
        exact ih m (by omega)
  have neg (n : ℕ) : P (cusp/(7:ℚ)^n)≠P 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n<10
      · exact hf.2 n small
      · obtain ⟨m,rfl⟩ : ∃ m, n=m+10 := ⟨n-10,by omega⟩
        rw [negCycle]
        exact ih (m+1) (by omega)
  intro k
  cases k with
  | ofNat n => simpa using pos n
  | negSucc n => simpa [zpow_negSucc,div_eq_mul_inv,mul_comm] using neg (n+1)
