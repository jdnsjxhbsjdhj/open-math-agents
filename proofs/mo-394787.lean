import OMAStatements.S_mo_394787
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_394787 InnerProductSpace

lemma box_cos {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : ContDiff ℝ 2 u) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    boxTot (fun y φ => u y * Real.cos (k * φ)) x θ
      = (Laplacian.laplacian u x - k ^ 2 * u x) * Real.cos (k * θ) := by
  have h1 : Laplacian.laplacian (fun y => u y * Real.cos (k * θ)) x
      = Real.cos (k * θ) * Laplacian.laplacian u x := by
    have h := InnerProductSpace.laplacian_smul (Real.cos (k * θ)) (hu.contDiffAt (x := x))
    have e : (fun y => u y * Real.cos (k * θ)) = Real.cos (k * θ) • u := by
      funext y; simp [mul_comm]
    rw [e, h]; simp
  have hl : ∀ φ : ℝ, HasDerivAt (fun φ : ℝ => k * φ) k φ := fun φ => by
    simpa using (hasDerivAt_id φ).const_mul k
  have h2 : deriv (fun φ => u x * Real.cos (k * φ)) = fun φ => u x * (-Real.sin (k * φ) * k) := by
    funext φ
    exact ((hl φ).cos.const_mul (u x)).deriv
  have h3 : deriv (fun φ => u x * (-Real.sin (k * φ) * k)) θ
      = u x * (-(Real.cos (k * θ) * k) * k) :=
    (((hl θ).sin.neg.mul_const k).const_mul (u x)).deriv
  unfold boxTot
  simp only [h1, h2, h3]
  ring

lemma palais (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (G : Type) [Group G] (ρ : G →* (H ≃ₗᵢ[ℝ] H)) (S : H → ℝ) (hS : ∀ g x, S (ρ g x) = S x)
    (x : H) (hx : ∀ g, ρ g x = x) (hd : DifferentiableAt ℝ S x)
    (h : ∀ v, (∀ g, ρ g v = v) → fderiv ℝ S x v = 0) : fderiv ℝ S x = 0 := by
  have hL : ∀ g v, fderiv ℝ S x (ρ g v) = fderiv ℝ S x v := by
    intro g v
    have h1 : HasFDerivAt S (fderiv ℝ S x) (ρ g x) := by rw [hx g]; exact hd.hasFDerivAt
    have h2 : HasFDerivAt (ρ g) ((ρ g).toContinuousLinearEquiv : H →L[ℝ] H) x :=
      (ρ g).toContinuousLinearEquiv.hasFDerivAt
    have h3 := h1.comp x h2
    have e : S ∘ (ρ g) = S := funext (hS g)
    rw [e] at h3
    have h4 := h3.unique hd.hasFDerivAt
    exact congrArg (fun L : H →L[ℝ] ℝ => L v) h4
  obtain ⟨w, hw⟩ := (InnerProductSpace.toDual ℝ H).surjective (fderiv ℝ S x)
  have hw' : ∀ v, fderiv ℝ S x v = inner ℝ w v := by
    intro v; rw [← hw]; simp
  have hfix : ∀ g, ρ g w = w := by
    intro g
    refine ext_inner_right ℝ fun v => ?_
    obtain ⟨v, rfl⟩ := (ρ g).surjective v
    rw [(ρ g).inner_map_map, ← hw', ← hw', hL]
  have h0 := h w hfix
  rw [hw', inner_self_eq_zero] at h0
  rw [← hw, h0, map_zero]

end OMA_Helpers

open OMA_Helpers OMA.S_mo_394787 in
theorem OMA.solution : type_of% @OMA.S_mo_394787.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro H _ _ _ G _ ρ S hS x hx hd h
    exact palais H G ρ S hS x hx hd h
  · have hf : fderiv ℝ (fun p : ℝ × ℝ => p.2) 0 = ContinuousLinearMap.snd ℝ ℝ ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fderiv
    refine ⟨fun t => (ContinuousLinearMap.fst ℝ ℝ ℝ + t • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ), fun p => p.2, 0, ?_, ?_, contDiff_snd, ?_, ?_, ?_, ?_⟩
    · refine ContinuousLinearMap.ext fun p => Prod.ext ?_ ?_ <;> simp
    · intro s t
      refine ContinuousLinearMap.ext fun p => Prod.ext ?_ ?_
      · simp; ring
      · simp
    · intro t y; simp
    · intro t; simp
    · intro v hv
      rw [hf]
      have := congrArg Prod.fst (hv 1)
      simpa using this
    · rw [hf]
      intro h
      have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) h
      simp at this
  · intro n u hu k m
    simp only [box_cos u hu k]
    constructor
    · intro h x
      have := h x 0
      simp at this
      linarith
    · intro h x θ
      rw [h x]; ring
  · intro n u F
    simp [boxTot]
  · intro n u hu k hk h x
    simp only [box_cos u hu k] at h
    have h0 := h x 0
    have h1 := h x (Real.pi / 3 / k)
    rw [mul_div_cancel₀ _ hk, Real.cos_pi_div_three] at h1
    simp at h0
    have : u x ^ 3 = 0 := by
      rw [h0] at h1
      linarith [h1, mul_pow (u x) (1/2) 3]
    exact pow_eq_zero_iff (by norm_num) |>.1 this
