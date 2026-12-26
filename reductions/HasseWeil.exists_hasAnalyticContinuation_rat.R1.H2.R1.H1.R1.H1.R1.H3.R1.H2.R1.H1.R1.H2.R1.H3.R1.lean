import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# Hecke periods over a real quadratic field

For each ordinary ideal class take the two signs of the norm form.
The real theta kernel has a linear factor. Its period over a subgroup
of totally positive units recovers the series of ideals. The change of
residue class under a diagonal matrix therefore contributes a sign
from the second embedding.

Use this sign together with the quadratic Gauss factor to obtain the
specified character on the group of level twelve times the discriminant
times the square of the modulus norm. Holomorphy and the coefficients
come from the ideal series, while decay at every cusp follows from the
transformation of the kernel.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b0a7a860da3edde51553c2dc34bdfa7741069277/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.lean

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1

open Filter NumberField UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup MeasureTheory
open scoped Classical Topology ModularForm MatrixGroups UpperHalfPlane nonZeroDivisors Manifold
noncomputable section

private lemma gamma0_le_of_dvd {K₀ K : ℕ} (h : K₀ ∣ K) : Gamma0 K ≤ Gamma0 K₀ := by
  intro γ hγ
  rw [Gamma0_mem] at hγ ⊢
  have h0 := congrArg (ZMod.castHom h (ZMod K₀)) hγ
  simpa [map_intCast, map_zero] using h0

private lemma slash_SL_sum {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    ((fun z : ℍ => ∑ i ∈ s, F i z) ∣[(1 : ℤ)] mapGL ℝ γ) τ =
      ∑ i ∈ s, ((F i ∣[(1 : ℤ)] mapGL ℝ γ) τ) := by
  change ((fun z : ℍ => ∑ i ∈ s, F i z) ∣[(1 : ℤ)] γ) τ = ∑ i ∈ s, ((F i ∣[(1 : ℤ)] γ) τ)
  simp only [ModularForm.SL_slash_apply, Finset.sum_mul]

private lemma slash_SL_smul (c : ℂ) (f : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    ((fun z : ℍ => c * f z) ∣[(1 : ℤ)] mapGL ℝ γ) τ = c * ((f ∣[(1 : ℤ)] mapGL ℝ γ) τ) := by
  change ((fun z : ℍ => c * f z) ∣[(1 : ℤ)] γ) τ = c * ((f ∣[(1 : ℤ)] γ) τ)
  simp only [ModularForm.SL_slash_apply, mul_assoc]

private lemma gamma0_mul_mod_eq_one {K m : ℕ} (hmK : m ∣ K) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 K) :
    (γ 0 0 : ZMod m) * (γ 1 1 : ZMod m) = 1 := by
  have hcK : (γ 1 0 : ZMod K) = 0 := Gamma0_mem.mp hγ
  have hcm : (γ 1 0 : ZMod m) = 0 := by
    have h0 := congrArg (ZMod.castHom hmK (ZMod m)) hcK
    simpa [map_intCast, map_zero] using h0
  have hdet : ((γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 : ℤ) : ZMod m) = 1 := by
    have h := γ.prop
    rw [Matrix.det_fin_two] at h
    rw [h]
    simp
  push_cast at hdet
  simpa [hcm] using hdet

private lemma gamma0_gcd_d_eq_one {K M : ℕ} (hMK : M ∣ K) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 K) :
    Int.gcd (γ 1 1) M = 1 := by
  have hcK : ((K : ℤ) ∣ γ 1 0) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) K).mp (Gamma0_mem.mp hγ)
  have hcM : ((M : ℤ) ∣ γ 1 0) := dvd_trans (Int.ofNat_dvd.mpr hMK) hcK
  obtain ⟨q, hq⟩ := hcM
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.prop
    rwa [Matrix.det_fin_two] at h
  have hcop : IsCoprime (γ 1 1) (M : ℤ) :=
    ⟨γ 0 0, -(γ 0 1 * q), by linear_combination hdet + γ 0 1 * hq⟩
  exact Int.isCoprime_iff_gcd_eq_one.mp hcop

private lemma rt_zero_sum {ι : Type} [Fintype ι] {f : ι → ℍ → ℂ}
    (h : ∀ i, IsZeroAtImInfty (f i)) :
    IsZeroAtImInfty (fun z => ∑ i, f i z) := by
  have ht := tendsto_finsetSum (f := f) (x := atImInfty) (a := fun _ => (0 : ℂ))
    Finset.univ (fun i _ => h i)
  simpa only [Finset.sum_const_zero] using! ht

private lemma rt_zero_smul (c : ℂ) {f : ℍ → ℂ} (h : IsZeroAtImInfty f) :
    IsZeroAtImInfty (fun z => c * f z) := by
  change Tendsto f atImInfty (𝓝 0) at h
  simpa only [mul_zero] using! h.const_mul c

/-- Unfold the ideal series over a period of the totally positive units.
The sign of the second embedding contributes the odd factor in the
transformation of the residue weights. -/
def H1 : Prop :=
  ∀ (F : Subfield ℂ) [NumberField F] (σ_F : F ≃ₐ[ℚ] F)
    (𝔣 : Ideal (𝓞 F)) (χ : Ideal (𝓞 F) → ℂ),
    Module.finrank ℚ F = 2 →
    (∀ x : F, starRingEnd ℂ (x : ℂ) = (x : ℂ)) →
    σ_F ≠ 1 →
    let σ_O : 𝓞 F ≃+* 𝓞 F := RingOfIntegers.mapRingEquiv σ_F.toRingEquiv
    ∀ h𝔣 : 𝔣 ≠ ⊥,
    𝔣.map σ_O = 𝔣 →
    χ ⊤ = 1 →
    χ ⊥ = 0 →
    (∀ J₁ J₂ : Ideal (𝓞 F), χ (J₁ * J₂) = χ J₁ * χ J₂) →
    (∀ J : Ideal (𝓞 F), ¬ IsCoprime J 𝔣 → χ J = 0) →
    (∀ J : Ideal (𝓞 F), IsCoprime J 𝔣 → ∃ m : ℕ, 0 < m ∧ (χ J) ^ m = 1) →
    (∃ J : Ideal (𝓞 F), χ (J.map σ_O) ≠ χ J) →
    (∀ α : 𝓞 F, α ≠ 0 → α - 1 ∈ 𝔣 →
      χ (Ideal.span {α}) = if 0 < ((σ_O α : F) : ℂ).re then (1 : ℂ) else -1) →
    let m := Ideal.absNorm 𝔣
    letI : NeZero m := ⟨mt Ideal.absNorm_eq_zero_iff.mp h𝔣⟩
    ∃ (k : ℕ) (a b c : Fin k → ℤ) (A B C D T : Fin k → ℝ)
      (w : Fin k → ZMod m × ZMod m → ℂ)
      (θ : Fin k → ZMod m × ZMod m → ℍ → ℂ),
      (∀ i, b i ^ 2 - 4 * a i * c i = discr F ∧ 0 < discr F ∧ 0 < T i ∧
        ∀ x y : ℝ, (A i*x + B i*y)*(C i*x + D i*y) =
          (a i : ℝ)*x^2 + b i*x*y + c i*y^2) ∧
      (∀ i (d : ℤ), d ≠ 0 → Int.gcd d m = 1 → ∀ h : ZMod m × ZMod m,
        w i ((d : ZMod m)*h.1, (d : ZMod m)*h.2) =
          (if 0 < d then (1 : ℂ) else -1) * χ (Ideal.span {(d : 𝓞 F)}) * w i h) ∧
      (∀ i h τ, θ i h τ =
        ∫ t in (0:ℝ)..(T i), ∑' v : ℤ × ℤ,
          let p := ((h.1.val : ℤ) + (m : ℤ) * v.1, (h.2.val : ℤ) + (m : ℤ) * v.2)
          let x := (A i) * (p.1 : ℝ) + (B i) * (p.2 : ℝ)
          let y := (C i) * (p.1 : ℝ) + (D i) * (p.2 : ℝ)
          let X := x * Real.exp t
          let Y := y * Real.exp (-t)
          (↑(Real.sqrt τ.im * (X + Y)) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) * (↑(x * y) : ℂ) -
              (↑(Real.pi * τ.im * (X - Y)^2) : ℂ))) ∧
      (∀ τ : ℍ, (∑' J : Ideal (𝓞 F), χ J * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) *
        (Ideal.absNorm J : ℂ))) = ∑ i, ∑ h, w i h * θ i h τ)

/-- The quadratic and central characters on integers prime to the level. -/
def H2 : Prop :=
  ∀ (F : Subfield ℂ) [NumberField F] (σ_F : F ≃ₐ[ℚ] F)
    (𝔣 : Ideal (𝓞 F)) (χ : Ideal (𝓞 F) → ℂ),
    Module.finrank ℚ F = 2 →
    (∀ x : F, starRingEnd ℂ (x : ℂ) = (x : ℂ)) →
    σ_F ≠ 1 →
    let σ_O : 𝓞 F ≃+* 𝓞 F := RingOfIntegers.mapRingEquiv σ_F.toRingEquiv
    𝔣 ≠ ⊥ →
    𝔣.map σ_O = 𝔣 →
    χ ⊤ = 1 →
    χ ⊥ = 0 →
    (∀ J₁ J₂ : Ideal (𝓞 F), χ (J₁ * J₂) = χ J₁ * χ J₂) →
    (∀ J : Ideal (𝓞 F), ¬ IsCoprime J 𝔣 → χ J = 0) →
    (∀ J : Ideal (𝓞 F), IsCoprime J 𝔣 → ∃ m : ℕ, 0 < m ∧ (χ J) ^ m = 1) →
    (∃ J : Ideal (𝓞 F), χ (J.map σ_O) ≠ χ J) →
    (∀ α : 𝓞 F, α ≠ 0 → α - 1 ∈ 𝔣 →
      χ (Ideal.span {α}) = if 0 < ((σ_O α : F) : ℂ).re then (1 : ℂ) else -1) →
    (∀ p : ℕ, p.Prime → ¬ (p ∣ 3 * (discr F).natAbs * Ideal.absNorm 𝔣) →
      χ (Ideal.span {(p : 𝓞 F)}) =
        (if (Ideal.span {(p : 𝓞 F)}).IsPrime then (-1 : ℂ) else 1) *
          (if p % 3 = 1 then (1 : ℂ) else -1)) →
    ∀ d : ℤ, Int.gcd d (12 * (discr F).natAbs * Ideal.absNorm 𝔣) = 1 →
      ((if 0 < d then (1 : ℂ) else -1) * (jacobiSym (discr F) d.natAbs : ℂ)) *
          χ (Ideal.span {(d : 𝓞 F)}) =
        if d % 3 = 1 then (1 : ℂ) else -1

/-- Transformation and decay of a period of the indefinite theta kernel.
The period need not be holomorphic for an arbitrary upper endpoint. -/
def H3 : Prop :=
  ∀ (a b c : ℤ) (A B C D T : ℝ), 0 < b^2 - 4*a*c → 0 < T →
    (∀ x y : ℝ, (A*x + B*y)*(C*x + D*y) = (a : ℝ)*x^2 + b*x*y + c*y^2) →
    ∀ m : ℕ, 0 < m → ∀ θ : ZMod m × ZMod m → ℍ → ℂ,
    (∀ h τ, θ h τ =
      ∫ t in (0:ℝ)..T, ∑' v : ℤ × ℤ,
        let p := ((h.1.val : ℤ) + (m : ℤ) * v.1, (h.2.val : ℤ) + (m : ℤ) * v.2)
        let x := A * (p.1 : ℝ) + B * (p.2 : ℝ)
        let y := C * (p.1 : ℝ) + D * (p.2 : ℝ)
        let X := x * Real.exp t
        let Y := y * Real.exp (-t)
        (↑(Real.sqrt τ.im * (X + Y)) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) * (↑(x * y) : ℂ) -
            (↑(Real.pi * τ.im * (X - Y)^2) : ℂ))) →
    let N := 4 * (b^2 - 4*a*c).natAbs * m^2
    (∀ (h : ZMod m × ZMod m) (γ : SL(2, ℤ)), γ ∈ Gamma0 N → ∀ τ : ℍ,
      ((θ h ∣[(1 : ℤ)] mapGL ℝ γ) τ) = (jacobiSym (b^2 - 4*a*c) (γ 1 1).natAbs : ℂ) *
        θ ((γ 0 0 : ZMod m)*h.1, (γ 0 0 : ZMod m)*h.2) τ) ∧
    ∀ (h : ZMod m × ZMod m) (γ : SL(2, ℤ)),
      IsZeroAtImInfty (θ h ∣[(1 : ℤ)] mapGL ℝ γ)

/-- Holomorphy and Fourier expansion of the ideal series. -/
def H4 : Prop :=
  ∀ (F : Subfield ℂ) [NumberField F] (χ : Ideal (𝓞 F) → ℂ),
    χ ⊥ = 0 → (∀ J, ‖χ J‖ ≤ 1) →
    let f := fun τ : ℍ => ∑' J : Ideal (𝓞 F), χ J * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) *
      (Ideal.absNorm J : ℂ))
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧ ∀ τ : ℍ,
      HasSum (fun n : ℕ => (∑' J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n}, χ J.1) *
        Function.Periodic.qParam 1 τ ^ n) (f τ)

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 F _ σ_F 𝔣 χ hrank hreal hσ_ne σ_O h𝔣_bot h𝔣_inv hχ_top hχ_bot hχ_mul hχ_supp
    hχ_root hχ_nsc hχ_ray hχ_cent
  set m : ℕ := Ideal.absNorm 𝔣 with hm_def
  have hm_ne : m ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp h𝔣_bot
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne
  haveI : NeZero m := ⟨hm_ne⟩
  obtain ⟨k, a, b, c, A, B, C, D, T, w, θ, hforms, hweq, hint, hf₁_apply⟩ :=
    h1 F σ_F 𝔣 χ hrank hreal hσ_ne h𝔣_bot h𝔣_inv hχ_top hχ_bot hχ_mul hχ_supp hχ_root hχ_nsc
      hχ_ray
  have hD_pos : 0 < (discr F).natAbs := Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
  set K₀ : ℕ := 4 * (discr F).natAbs * m ^ 2 with hK₀_def
  set K : ℕ := 12 * (discr F).natAbs * m ^ 2 with hK_def
  have hK₀_pos : 0 < K₀ := by positivity
  have hK_pos : 0 < K := by positivity
  haveI : NeZero K₀ := ⟨hK₀_pos.ne'⟩
  haveI : NeZero K := ⟨hK_pos.ne'⟩
  have hK₀K : K₀ ∣ K := ⟨3, by rw [hK₀_def, hK_def]; ring⟩
  have hdivK : (3 * (discr F).natAbs * m) ∣ K := ⟨4 * m, by rw [hK_def]; ring⟩
  have h12divK : (12 * (discr F).natAbs * m) ∣ K := ⟨m, by rw [hK_def]; ring⟩
  have hmK : m ∣ K := ⟨12 * (discr F).natAbs * m, by rw [hK_def]; ring⟩
  have hθ (i : Fin k) :=
    h3 (a i) (b i) (c i) (A i) (B i) (C i) (D i) (T i)
      (by rw [(hforms i).1]; exact (hforms i).2.1)
      (hforms i).2.2.1 (hforms i).2.2.2 m hm_pos (θ i) (hint i)
  have hθ_trans (i : Fin k) (h : ZMod m × ZMod m) (γ : SL(2, ℤ))
      (hγ : γ ∈ Gamma0 K₀) (τ : ℍ) :
      ((θ i h ∣[(1 : ℤ)] mapGL ℝ γ) τ) =
        (jacobiSym (discr F) (γ 1 1).natAbs : ℂ) *
        θ i ((γ 0 0 : ZMod m)*h.1, (γ 0 0 : ZMod m)*h.2) τ := by
    have hv := (hθ i).1 h γ
    rw [(hforms i).1] at hv
    exact hv hγ τ
  let f₁_mod := fun τ : ℍ => ∑' J : Ideal (𝓞 F), χ J * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) *
    (Ideal.absNorm J : ℂ))
  have hf₁_slash : ∀ γ ∈ Gamma0 K, ∀ τ : ℍ,
      ((f₁_mod : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) τ =
        (if (γ 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1) * f₁_mod τ := by
    intro γ hγ τ
    have hγ₀ : γ ∈ Gamma0 K₀ := gamma0_le_of_dvd hK₀K hγ
    have hmul_mod : (γ 0 0 : ZMod m) * (γ 1 1 : ZMod m) = 1 := gamma0_mul_mod_eq_one hmK hγ
    have hgcd_m : Int.gcd (γ 1 1) m = 1 := gamma0_gcd_d_eq_one hmK hγ
    have hgcd_12 : Int.gcd (γ 1 1) (12 * (discr F).natAbs * m) = 1 :=
      gamma0_gcd_d_eq_one h12divK hγ
    have hγd_ne : γ 1 1 ≠ 0 := by
      intro h0
      rw [h0, Int.gcd_zero_left] at hgcd_12
      have h1 : 12 * (discr F).natAbs * m = 1 := by
        simpa [Int.natAbs_mul] using hgcd_12
      have hge : 12 ≤ 12 * (discr F).natAbs * m := by nlinarith
      omega
    have hcent := h2 F σ_F 𝔣 χ hrank hreal hσ_ne h𝔣_bot h𝔣_inv hχ_top hχ_bot hχ_mul hχ_supp hχ_root hχ_nsc hχ_ray
      hχ_cent (γ 1 1) hgcd_12
    have hfun_eq : (f₁_mod : ℍ → ℂ) =
        fun z : ℍ => ∑ i : Fin k, ∑ h : ZMod m × ZMod m, w i h * (θ i h : ℍ → ℂ) z :=
      funext hf₁_apply
    rw [hfun_eq, slash_SL_sum]
    have hinner : ∀ i : Fin k,
        ((fun z : ℍ => ∑ h : ZMod m × ZMod m, w i h * (θ i h : ℍ → ℂ) z) ∣[(1 : ℤ)]
          mapGL ℝ γ) τ =
          (if (γ 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1) *
            ∑ h : ZMod m × ZMod m, w i h * (θ i h : ℍ → ℂ) τ := by
      intro i
      rw [slash_SL_sum]
      have hterm : ∀ h : ZMod m × ZMod m,
          ((fun z : ℍ => w i h * (θ i h : ℍ → ℂ) z) ∣[(1 : ℤ)] mapGL ℝ γ) τ =
            (jacobiSym (discr F) (γ 1 1).natAbs : ℂ) *
              (w i h * (θ i ((γ 0 0 : ZMod m) * h.1, (γ 0 0 : ZMod m) * h.2) : ℍ → ℂ) τ) := by
        intro h
        rw [slash_SL_smul, hθ_trans i h γ hγ₀ τ]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      let e : ZMod m × ZMod m ≃ ZMod m × ZMod m :=
        { toFun := fun h => ((γ 0 0 : ZMod m) * h.1, (γ 0 0 : ZMod m) * h.2)
          invFun := fun h => ((γ 1 1 : ZMod m) * h.1, (γ 1 1 : ZMod m) * h.2)
          left_inv := fun h => by
            ext <;> dsimp <;> rw [← mul_assoc, mul_comm (γ 1 1 : ZMod m), hmul_mod, one_mul]
          right_inv := fun h => by
            ext <;> dsimp <;> rw [← mul_assoc, hmul_mod, one_mul] }
      have hreindex :
          (∑ h : ZMod m × ZMod m, w i h * (θ i (e h) : ℍ → ℂ) τ) =
            ∑ h' : ZMod m × ZMod m, w i (e.symm h') * (θ i h' : ℍ → ℂ) τ := by
        refine Finset.sum_equiv e (by simp) fun h _ => ?_
        rw [e.symm_apply_apply]
      change (jacobiSym (discr F) (γ 1 1).natAbs : ℂ) *
          (∑ h : ZMod m × ZMod m, w i h * (θ i (e h) : ℍ → ℂ) τ) = _
      rw [hreindex]
      have hweq_sum :
          (∑ h' : ZMod m × ZMod m, w i (e.symm h') * (θ i h' : ℍ → ℂ) τ) =
            ((if 0 < γ 1 1 then (1 : ℂ) else -1) * χ (Ideal.span {(γ 1 1 : 𝓞 F)})) *
              ∑ h' : ZMod m × ZMod m, w i h' * (θ i h' : ℍ → ℂ) τ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h' _ => ?_
        change w i ((γ 1 1 : ZMod m) * h'.1, (γ 1 1 : ZMod m) * h'.2) * (θ i h' : ℍ → ℂ) τ = _
        simp only [hweq i (γ 1 1) hγd_ne hgcd_m h', mul_assoc]
      rw [hweq_sum, ← mul_assoc, ← hcent]
      ring
    simp_rw [hinner, ← Finset.mul_sum]
  have hbound (J : Ideal (𝓞 F)) : ‖χ J‖ ≤ 1 := by
    by_cases hj : IsCoprime J 𝔣
    · obtain ⟨n, hn, he⟩ := hχ_root J hj
      exact (Complex.norm_eq_one_of_pow_eq_one he hn.ne').le
    · rw [hχ_supp J hj,norm_zero]
      exact zero_le_one
  obtain ⟨hholo,hexp⟩ := h4 F χ hχ_bot hbound
  have hvanish (γ : SL(2, ℤ)) : IsZeroAtImInfty (f₁_mod ∣[(1 : ℤ)] mapGL ℝ γ) := by
    have he : (f₁_mod ∣[(1 : ℤ)] mapGL ℝ γ) =
        fun z : ℍ => ∑ i : Fin k, ∑ h : ZMod m × ZMod m, w i h * ((θ i h ∣[(1 : ℤ)] mapGL ℝ γ) z) := by
      have eq : f₁_mod = fun z => ∑ i, ∑ h, w i h * θ i h z := funext hf₁_apply
      funext τ
      rw [eq,slash_SL_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [slash_SL_sum]
      exact Finset.sum_congr rfl fun h _ => slash_SL_smul _ _ _ _
    rw [he]
    exact rt_zero_sum fun i => rt_zero_sum fun h => rt_zero_smul _ ((hθ i).2 h γ)
  let f : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1 :=
    { toFun := f₁_mod
      slash_action_eq' := by
        rintro _ ⟨γ,hg,rfl⟩
        obtain ⟨_,hγ,hc⟩ := (Gamma1_mem K γ).mp hg
        have h3K : 3 ∣ K := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hdivK
        have hd : (γ 1 1 : ℤ) % 3 = 1 := by
          have hv := congrArg (ZMod.castHom h3K (ZMod 3)) hγ
          rw [map_intCast,map_one] at hv
          have hx : (3 : ℤ) ∣ γ 1 1 - 1 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by rw [Int.cast_sub, Int.cast_one,hv,sub_self])
          omega
        funext τ
        rw [hf₁_slash γ (Gamma0_mem.mpr hc),if_pos hd,one_mul]
      holo' := hholo
      zero_at_cusps' := by
        intro x hx
        have hx' : IsCusp x 𝒮ℒ := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hx
        rw [OnePoint.isZeroAt_iff_forall_SL2Z hx']
        exact fun γ _ => hvanish γ }
  refine ⟨K,hK_pos,hdivK,f,hf₁_slash,fun n => ?_⟩
  have hp : (1 : ℝ) ∈ ((Gamma1 K).map (mapGL ℝ)).strictPeriods := by
    rw [← strictWidthInfty_Gamma1 K]
    exact Subgroup.strictWidthInfty_mem_strictPeriods _
  exact (ModularFormClass.qExpansion_coeff_unique (f := f) zero_lt_one hp hexp n).symm

end

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
