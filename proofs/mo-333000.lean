import OMAStatements.S_mo_333000
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_333000

lemma denom_ne (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : UpperHalfPlane) :
    ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  have hdet := γ.2
  rw [Matrix.det_fin_two] at hdet
  simp at him hre
  have h0 : γ.1 1 0 = 0 := by
    rcases him with h | h
    · exact h
    · exact absurd h τ.im_pos.ne'
  have h1 : γ.1 1 1 = 0 := by
    rw [h0] at hre
    simpa using hre
  rw [h0, h1] at hdet
  simp at hdet

lemma coe_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : UpperHalfPlane) :
    ((g • τ : UpperHalfPlane) : ℂ) =
      ((g.1 0 0 : ℂ) * τ + (g.1 0 1 : ℂ)) / ((g.1 1 0 : ℂ) * τ + (g.1 1 1 : ℂ)) := by
  simpa using UpperHalfPlane.coe_specialLinearGroup_apply g τ

lemma level (d : ℕ) (hd : 0 < d) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (c : ℤ)
    (hc : γ.1 1 0 = d * c) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, g.1 0 0 = γ.1 0 0 ∧ g.1 1 0 = c ∧
      g.1 1 1 = γ.1 1 1 ∧ ∀ τ, scaleUpper d hd (γ • τ) = g • scaleUpper d hd τ := by
  have hdet := γ.2
  rw [Matrix.det_fin_two, hc] at hdet
  obtain ⟨g, h0, h1, h2, h3⟩ : ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      g.1 0 0 = γ.1 0 0 ∧ g.1 0 1 = d * γ.1 0 1 ∧ g.1 1 0 = c ∧ g.1 1 1 = γ.1 1 1 :=
    ⟨⟨!![γ.1 0 0, d * γ.1 0 1; c, γ.1 1 1], by rw [Matrix.det_fin_two_of]; linarith⟩,
      rfl, rfl, rfl, rfl⟩
  refine ⟨g, h0, h2, h3, fun τ => ?_⟩
  apply UpperHalfPlane.ext
  have e : ∀ t, ((scaleUpper d hd t : UpperHalfPlane) : ℂ) = d * t := fun _ => rfl
  rw [coe_smul, e, e, coe_smul, h0, h1, h2, h3, hc, ← mul_div_assoc]
  push_cast
  congr 1 <;> ring

lemma levelMod (M d N : ℕ) (hd : 0 < d) (h : M * d ∣ N) (k : ℤ) (f : UpperHalfPlane → ℂ)
    (G H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    (hG : ∀ γ ∈ G, (N : ℤ) ∣ γ.1 1 0)
    (hGH : ∀ γ ∈ G, ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, g.1 0 0 = γ.1 0 0 →
      (M : ℤ) ∣ g.1 1 0 → g.1 1 1 = γ.1 1 1 → g ∈ H)
    (hf : IsWeightKMod H k f) : IsWeightKMod G k (levelRaise d hd f) := by
  intro γ hγ τ
  obtain ⟨m, hm⟩ := hG γ hγ
  obtain ⟨n, rfl⟩ := h
  have hc : γ.1 1 0 = d * (M * (n * m)) := by rw [hm]; push_cast; ring
  obtain ⟨g, h0, h1, h2, h3⟩ := level d hd γ _ hc
  have := hf g (hGH γ hγ g h0 ⟨_, h1⟩ h2) (scaleUpper d hd τ)
  unfold levelRaise
  rw [h3, this, h1, h2, hc]
  have e : ((scaleUpper d hd τ : UpperHalfPlane) : ℂ) = d * τ := rfl
  rw [e]
  congr 2
  push_cast
  ring

lemma mem1 (N : ℕ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    γ ∈ CongruenceSubgroup.Gamma1 N ↔
      (N : ℤ) ∣ 1 - γ.1 0 0 ∧ (N : ℤ) ∣ 1 - γ.1 1 1 ∧ (N : ℤ) ∣ γ.1 1 0 := by
  rw [CongruenceSubgroup.Gamma1_mem, ← ZMod.intCast_eq_intCast_iff_dvd_sub,
    ← ZMod.intCast_eq_intCast_iff_dvd_sub, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_one]

lemma mem0 (N : ℕ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    γ ∈ CongruenceSubgroup.Gamma0 N ↔ (N : ℤ) ∣ γ.1 1 0 := by
  rw [CongruenceSubgroup.Gamma0_mem, ← ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma neg_mem0 (N : ℕ) :
    (-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ∈ CongruenceSubgroup.Gamma0 N := by
  rw [mem0]; simp

end OMA_Helpers

open OMA_Helpers OMA.S_mo_333000 in
theorem OMA.solution : type_of% @OMA.S_mo_333000.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro γ τ
    have hne := denom_ne γ τ
    have hdet := γ.2
    rw [Matrix.det_fin_two] at hdet
    have hdet' : (γ.1 0 0 : ℂ) * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by exact_mod_cast hdet
    have h1 := ((hasDerivAt_id (τ : ℂ)).const_mul (γ.1 0 0 : ℂ)).add_const (γ.1 0 1 : ℂ)
    have h2 := ((hasDerivAt_id (τ : ℂ)).const_mul (γ.1 1 0 : ℂ)).add_const (γ.1 1 1 : ℂ)
    refine (h1.div h2 hne).congr_deriv ?_
    rw [inv_eq_one_div]
    simp only [id]
    congr 1
    linear_combination hdet'
  · intro k f γ τ hc him hf h1 h2
    have hne := denom_ne γ τ
    rw [h1] at h2
    set w := (γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ) with hw
    have h3 : w ^ (k - 2) = 1 := by
      apply mul_right_cancel₀ hf
      rw [one_mul, zpow_sub₀ hne]
      calc _ = w ^ k * f τ * (w ^ 2)⁻¹ := by
            rw [div_eq_mul_inv]; norm_cast; ring
        _ = _ := h2
    have h4 : 1 < ‖w‖ := by
      refine lt_of_lt_of_le ?_ (Complex.abs_im_le_norm w)
      have : w.im = γ.1 1 0 * τ.im := by simp [hw]
      rw [this, abs_mul, abs_of_pos τ.im_pos]
      have : (1 : ℝ) ≤ |(γ.1 1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc
      nlinarith
    have h5 := congrArg norm h3
    rw [norm_zpow, norm_one, zpow_eq_one_iff_right₀ (by positivity) h4.ne'] at h5
    omega
  · intro p hp a b k hk
    constructor
    · intro h
      have h0 := congrArg (Polynomial.eval 0) h
      have h1 := congrArg (Polynomial.eval 1) h
      simp at h0 h1
      have h2 : p ^ (k - 1) = p ^ 1 := by rw [pow_one]; exact_mod_cast h0
      have h3 := Nat.pow_right_injective hp.two_le h2
      constructor <;> [linarith; omega]
    · rintro ⟨rfl, rfl⟩
      simp
  · intro M d N hd h k f
    have hM : (M : ℤ) ∣ N := by exact_mod_cast (Dvd.intro _ rfl).trans h
    refine ⟨levelMod M d N hd h k f _ _ (fun γ hγ => (mem0 _ _).1 hγ)
      (fun γ hγ g h0 h1 h2 => (mem0 _ _).2 h1),
      levelMod M d N hd h k f _ _ (fun γ hγ => ((mem1 _ _).1 hγ).2.2)
      (fun γ hγ g h0 h1 h2 => (mem1 _ _).2 ?_)⟩
    have := (mem1 _ _).1 hγ
    rw [h0, h2]
    exact ⟨hM.trans this.1, hM.trans this.2.1, h1⟩
  · intro d hd a s ha
    have hinj : Function.Injective (fun n : ℕ => d * n) :=
      fun x y h => Nat.eq_of_mul_eq_mul_left hd h
    rw [← tsum_mul_left, ← hinj.tsum_eq]
    · apply tsum_congr
      intro n
      simp only [oldformCoeff, dvd_mul_right, if_true, Nat.mul_div_cancel_left n hd]
      rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow, Complex.cpow_neg]
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    · intro n hn
      by_contra hcon
      apply hn
      have : ¬ d ∣ n := fun ⟨m, hm⟩ => hcon ⟨m, hm.symm⟩
      simp [oldformCoeff, this]
  · intro N k hk f hf τ
    have h := hf (-1) (neg_mem0 N) τ
    rw [ModularGroup.SL_neg_smul, one_smul] at h
    simp [hk.neg_one_zpow] at h
    exact self_eq_neg.1 h
  · intro N
    refine ⟨neg_mem0 N, ?_⟩
    rw [mem1]
    have : (N : ℤ) ∣ 2 ↔ N = 1 ∨ N = 2 := by
      rw [← Nat.dvd_prime Nat.prime_two]; norm_cast
    rw [← this]
    simp
