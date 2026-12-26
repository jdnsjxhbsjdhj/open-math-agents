import OMAStatements.S_mo_379920
import Mathlib

open Matrix OMA.S_mo_379920

namespace OMA_Helpers

variable {n : ℕ}

theorem sym_lie (ξ v : Fin n → ℝ) : symbol ξ (lie ξ v) = 0 := by
  have h1 : (lie ξ v) *ᵥ ξ = (v ⬝ᵥ ξ) • ξ + (ξ ⬝ᵥ ξ) • v := by
    ext i
    simp [lie, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, mul_comm]
  have h2 : (lie ξ v).trace = 2 * (v ⬝ᵥ ξ) := by
    simp only [lie, Matrix.trace_add, Matrix.trace_vecMulVec, dotProduct_comm ξ v]
    ring
  unfold symbol
  rw [h1, h2]
  ext i j
  simp [lie, vecMulVec_apply]
  ring

theorem sym_bianchi (ξ : Fin n → ℝ) (h : Matrix (Fin n) (Fin n) ℝ) :
    symbol ξ h + lie ξ (bianchi ξ h) = (ξ ⬝ᵥ ξ) • h := by
  ext i j
  simp [lie, symbol, bianchi, vecMulVec_apply]
  ring

theorem mul_deriv {M N : ℝ → Matrix (Fin n) (Fin n) ℝ} {M' N' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hM : HasMDeriv M M' t) (hN : HasMDeriv N N' t) :
    HasMDeriv (fun s => M s * N s) (M' * N t + M t * N') t := by
  intro i j
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hM i k).mul (hN k j)

theorem frame_deriv (g u : ℝ → Matrix (Fin n) (Fin n) ℝ) (R A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (hg : HasMDeriv g ((-2 : ℝ) • R) t) (hu : HasMDeriv u (A * u t) t) :
    HasMDeriv (fun s => (u s)ᵀ * g s * u s)
      ((u t)ᵀ * ((-2 : ℝ) • R + Aᵀ * g t + g t * A) * u t) t := by
  have hT : HasMDeriv (fun s => (u s)ᵀ) (A * u t)ᵀ t := fun i j => hu j i
  have h := mul_deriv (mul_deriv hT hg) hu
  convert h using 1
  rw [Matrix.transpose_mul]
  noncomm_ring

theorem skew_iff (g R A : Matrix (Fin n) (Fin n) ℝ) (hg : gᵀ = g) (hR : Rᵀ = R) :
    (-2 : ℝ) • R + Aᵀ * g + g * A = 0 ↔ ∃ S, Sᵀ = -S ∧ g * A = R + S := by
  constructor
  · intro h
    refine ⟨g * A - R, ?_, by abel⟩
    rw [Matrix.transpose_sub, Matrix.transpose_mul, hg, hR]
    ext i j
    have := congrFun (congrFun h i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.zero_apply, smul_eq_mul] at this ⊢
    linarith
  · rintro ⟨S, hS, h⟩
    have h2 : Aᵀ * g = R - S := by
      have := congrArg Matrix.transpose h
      rw [Matrix.transpose_mul, hg, Matrix.transpose_add, hR, hS] at this
      rw [this, sub_eq_add_neg]
    rw [h, h2]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.zero_apply, smul_eq_mul]
    ring

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_379920.main := by
  intro n
  refine ⟨sym_lie, ?_, sym_bianchi, frame_deriv, skew_iff, ?_⟩
  · intro ξ h _ hξ
    constructor
    · intro h0
      have hb := sym_bianchi ξ h
      rw [h0, zero_add] at hb
      have hne : ξ ⬝ᵥ ξ ≠ 0 := fun h => hξ (dotProduct_self_eq_zero.mp h)
      refine ⟨(ξ ⬝ᵥ ξ)⁻¹ • bianchi ξ h, ?_⟩
      have : lie ξ ((ξ ⬝ᵥ ξ)⁻¹ • bianchi ξ h) = (ξ ⬝ᵥ ξ)⁻¹ • lie ξ (bianchi ξ h) := by
        simp [lie, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec]
      rw [this, hb, smul_smul, inv_mul_cancel₀ hne, one_smul]
    · rintro ⟨v, rfl⟩
      exact sym_lie ξ v
  · intro g u R A hg hu hgs hA hR s t
    have key : ∀ x, HasMDeriv (fun s => (u s)ᵀ * g s * u s) 0 x := by
      intro x
      have h := frame_deriv g u (R x) (A x) x (hg x) (hu x)
      rw [(skew_iff (g x) (R x) (A x) (hgs x) (hR x)).mpr ⟨0, by simp, by simp [hA x]⟩] at h
      simpa using h
    ext i j
    exact is_const_of_deriv_eq_zero (fun x => (key x i j).differentiableAt)
      (fun x => (key x i j).deriv) s t
