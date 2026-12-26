import OMAStatements.S_mo_441627
import Mathlib

open OMA.S_mo_441627

theorem OMA.solution : type_of% @OMA.S_mo_441627.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Weighted energy flux identity
    intro α X u divAX Xu h1 h2; rw [h1, h2]; ring
  · -- (2) 1D uniqueness for nearly incompressible transport
    intro a b α X u hab hα hX hdAX hdu hua x hx
    let E : ℝ → ℝ := fun s => α s * X s * u s ^ 2
    have hconst : ∀ s ∈ Set.Icc a b, HasDerivAt E 0 s := fun s hs => by
      have hu2 : HasDerivAt (fun τ => u τ ^ 2) (2 * u s * deriv u s) s := by
        have := (hdu s hs).1.hasDerivAt.fun_pow 2
        have hv : (2 : ℕ) * u s ^ (2 - 1) * deriv u s = 2 * u s * deriv u s := by push_cast; ring
        rwa [hv] at this
      have h := (hdAX s hs).fun_mul hu2
      have hv : 0 * u s ^ 2 + α s * X s * (2 * u s * deriv u s) = 0 := by
        calc 0 * u s ^ 2 + α s * X s * (2 * u s * deriv u s)
            = 2 * α s * u s * (X s * deriv u s) := by ring
          _ = 0 := by rw [(hdu s hs).2, mul_zero]
      rwa [hv] at h
    have hcont : ContinuousOn E (Set.Icc a b) := fun s hs => (hconst s hs).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ E (interior (Set.Icc a b)) := fun s hs =>
      (hconst s (interior_subset hs)).differentiableAt.differentiableWithinAt
    have hder0 : ∀ s ∈ interior (Set.Icc a b), deriv E s = 0 := fun s hs =>
      (hconst s (interior_subset hs)).deriv
    have hle : E x ≤ E a := by
      have hanti : AntitoneOn E (Set.Icc a b) :=
        antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont hdiff fun s hs => (hder0 s hs).le
      exact hanti ⟨le_rfl, hab⟩ hx hx.1
    have hge : E a ≤ E x := by
      have hmono : MonotoneOn E (Set.Icc a b) :=
        monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff fun s hs => (hder0 s hs).ge
      exact hmono ⟨le_rfl, hab⟩ hx hx.1
    have hEx : E x = 0 := by
      have : E x = E a := le_antisymm hle hge
      rw [this]; dsimp only [E]; rw [hua]; ring
    dsimp only [E] at hEx
    have hα_ne : α x ≠ 0 := by linarith [hα x hx]
    have hu2 : u x ^ 2 = 0 :=
      (mul_eq_zero.mp hEx).resolve_left (mul_ne_zero hα_ne (hX x hx))
    exact sq_eq_zero_iff.mp hu2
  · -- (3) Non-characteristic flux coercivity and upper bound
    intro α Xnu c0 M L hα hc0_nn hc0 hM hL
    exact ⟨by nlinarith, mul_le_mul hM hL (abs_nonneg Xnu) (by linarith)⟩
  · -- (4) Characteristic failure X = (x, -y), u = x y
    dsimp only
    intro x y
    have hdx1 : deriv (fun s : ℝ => s) x = 1 := (hasDerivAt_id' x).deriv
    have hdx2 : deriv (fun t : ℝ => -t) y = -1 := (hasDerivAt_id' y).fun_neg.deriv
    have hdu1 : deriv (fun s : ℝ => s * y) x = y := by
      simpa using ((hasDerivAt_id' x).mul_const y).deriv
    have hdu2 : deriv (fun t : ℝ => x * t) y = x := by
      simpa using ((hasDerivAt_id' y).const_mul x).deriv
    rw [hdx1, hdx2, hdu1, hdu2]
    exact ⟨by ring, by ring, rfl, by ring, by ring⟩
