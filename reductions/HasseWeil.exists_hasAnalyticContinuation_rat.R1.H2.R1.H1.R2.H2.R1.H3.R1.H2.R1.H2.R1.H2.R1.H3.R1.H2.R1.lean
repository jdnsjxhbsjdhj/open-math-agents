import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
# Weight-one Hecke equations from the Artin series

Factor each local polynomial over the complex numbers. The image of
order 48 is solvable, and the determinant shows oddness. It suffices to
realise the imprimitive Artin series as a cusp form at a level with the
prescribed prime support. Its coefficients give the Hecke equations by
averaging translations, and conjugacy gives the trace at every prime
above a good rational prime.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

noncomputable section

open Complex Real UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Classical MatrixGroups ModularForm

lemma dp_odd (L : Subfield ℂ) (c : L ≃ₐ[ℚ] L)
    (ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hc : ∀ x : L, (c x : ℂ) = starRingEnd ℂ (x : ℂ))
    (hs : Complex.I * (Real.sqrt 3 : ℂ) ∈ L)
    (hact : ∀ σ : L ≃ₐ[ℚ] L, (σ ⟨Complex.I * (Real.sqrt 3 : ℂ),hs⟩ : ℂ) =
      Matrix.det (ρ σ).1 * (Complex.I * (Real.sqrt 3 : ℂ))) :
    Matrix.det (ρ c).1 = -1 := by
  have ht := hact c
  rw [hc] at ht
  change starRingEnd ℂ (Complex.I * (Real.sqrt 3 : ℂ)) = _ at ht
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul] at ht
  have hn := mul_ne_zero Complex.I_ne_zero (show (Real.sqrt 3 : ℂ) ≠ 0 by norm_num)
  apply mul_right_cancel₀ hn
  rw [neg_one_mul]
  exact ht.symm

private lemma dp_perm_small (X : Type) [Finite X] (h : Nat.card X ≤ 3) :
    Group.IsSolvable (Equiv.Perm X) := by
  classical
  letI := Fintype.ofFinite X
  letI : Group.IsSolvable (alternatingGroup X) :=
    Group.isSolvable_of_comm (alternatingGroup.isMulCommutative_of_card_le_three h).is_comm.comm
  refine Group.isSolvable_of_ker_le_range (alternatingGroup X).subtype Equiv.Perm.sign ?_
  exact (Subgroup.range_subtype (alternatingGroup X)).ge

-- The kernel of the action on the three left cosets of a Sylow 2-subgroup
-- is contained in that subgroup, which is nilpotent.
private lemma dp_order_fortyeight (G : Type) [Group G] [Finite G] (h : Nat.card G = 48) :
    Group.IsSolvable G := by
  have hd : 2 ^ 4 ∣ Nat.card G := by rw [h]; decide
  obtain ⟨P, hP⟩ := Sylow.exists_subgroup_card_pow_prime 2 hd
  letI : Group.IsNilpotent P := (IsPGroup.of_card hP).isNilpotent
  have hc : Nat.card (G ⧸ P) ≤ 3 := by
    rw [← P.index_eq_card]
    have he := P.index_mul_card
    rw [hP, h] at he
    norm_num at he
    omega
  letI : Group.IsSolvable (Equiv.Perm (G ⧸ P)) := dp_perm_small _ hc
  refine Group.isSolvable_of_ker_le_range P.subtype (MulAction.toPermHom G (G ⧸ P)) ?_
  rw [P.range_subtype, ← P.normalCore_eq_ker]
  exact P.normalCore_le

lemma dp_solvable : Group.IsSolvable (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := by
  apply dp_order_fortyeight
  rw [Matrix.card_GL_field, Fin.prod_univ_two, ZMod.card]
  decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/339f5c780ed2c3174ed554954946a4a4ee7b866f/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.lean
private lemma sum_roots_of_unity {p m : ℕ} (hp : p.Prime) :
    ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
        (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))) ^ j =
      if p ∣ m then (1 : ℂ) else 0 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ)) with hζ_def
  by_cases hdvd : p ∣ m
  · obtain ⟨k, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      rw [hζ_def]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (((p * k : ℕ) : ℂ)) / (p : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hp0]
      rw [harg, Complex.exp_eq_one_iff]
      exact ⟨(k : ℤ), by push_cast; rfl⟩
    simp [hζ1, hp0]
  · have hζne : ζ ≠ 1 := by
      intro h1
      rw [hζ_def, Complex.exp_eq_one_iff] at h1
      obtain ⟨r, hr⟩ := h1
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hm_eq : (m : ℂ) = (r : ℂ) * (p : ℂ) := by
        have hmul := congrArg (fun z : ℂ => z * (p : ℂ)) hr
        have hlhs : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (p : ℂ) * (p : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) := by
          field_simp [hp0]
        have hrhs : (r : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (p : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I) * ((r : ℂ) * (p : ℂ)) := by ring
        rw [hlhs, hrhs] at hmul
        exact mul_left_cancel₀ h2piI hmul
      have hm_int : (m : ℤ) = r * (p : ℤ) := by exact_mod_cast hm_eq
      have hpdvd_int : (p : ℤ) ∣ (m : ℤ) := ⟨r, by linarith⟩
      exact hdvd (Int.ofNat_dvd.mp hpdvd_int)
    have hζp : ζ ^ p = 1 := by
      rw [hζ_def, ← Complex.exp_nat_mul]
      have harg : (p : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (p : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hp0]
      rw [harg, Complex.exp_eq_one_iff]
      exact ⟨(m : ℤ), by push_cast; rfl⟩
    rw [if_neg hdvd, geom_sum_eq hζne, hζp, sub_self, zero_div, mul_zero]

private lemma hasSum_weight1_hecke_qExpansion {K p : ℕ} [NeZero K] (hp : p.Prime)
    (χ : ℂ) (f : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1) (τ : ℍ) :
    let c : ℕ → ℂ := fun n => (qExpansion 1 f).coeff n
    HasSum
      (fun n : ℕ =>
        (c (p * n) + (if ¬ p ∣ K ∧ p ∣ n then χ * c (n / p) else 0)) •
          (Function.Periodic.qParam (1 : ℝ) τ) ^ n)
      ((if p ∣ K then 0 else χ * f (ofComplex ((p : ℂ) * (τ : ℂ)))) +
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) := by
  intro c
  let Γ := (Gamma1 K).map (mapGL ℝ)
  have hh : 0 < Γ.strictWidthInfty := Γ.strictWidthInfty_pos
  have hΓ : Γ.strictWidthInfty ∈ Γ.strictPeriods := Γ.strictWidthInfty_mem_strictPeriods
  have hwidth : Γ.strictWidthInfty = 1 := strictWidthInfty_Gamma1 K
  have hsum_all : ∀ z : ℍ,
      HasSum (fun m : ℕ => c m * (Function.Periodic.qParam (1 : ℝ) z) ^ m) (f z) := by
    intro z
    have hs := ModularForm.hasSum_qExpansion f hh hΓ z
    rw [hwidth] at hs
    exact hs
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_inj : Function.Injective (fun n : ℕ => p * n) :=
    fun a b hab => Nat.eq_of_mul_eq_mul_left hp.pos hab
  set q : ℂ := Function.Periodic.qParam (1 : ℝ) τ with hq_def
  have hpart1 :
      HasSum
        (fun n : ℕ => (if ¬ p ∣ K ∧ p ∣ n then χ * c (n / p) else 0) * q ^ n)
        (if p ∣ K then 0 else χ * f (ofComplex ((p : ℂ) * (τ : ℂ)))) := by
    by_cases hdiv : p ∣ K
    · simp only [hdiv, ↓reduceIte, not_true_eq_false, false_and, zero_mul]
      exact hasSum_zero
    · simp only [hdiv, ↓reduceIte, not_false_eq_true, true_and]
      have him1 : 0 < ((p : ℂ) * (τ : ℂ)).im := by
        rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
        exact mul_pos hp_pos τ.im_pos
      have hq1 : Function.Periodic.qParam (1 : ℝ) (ofComplex ((p : ℂ) * (τ : ℂ))) = q ^ p := by
        rw [hq_def, Function.Periodic.qParam, Function.Periodic.qParam,
          ofComplex_apply_of_im_pos him1, ← Complex.exp_nat_mul]
        congr 1
        simp only [Complex.ofReal_one, div_one]
        ring
      have h1_base : HasSum (fun m : ℕ => χ * c m * q ^ (p * m))
          (χ * f (ofComplex ((p : ℂ) * (τ : ℂ)))) := by
        have hs := (hsum_all (ofComplex ((p : ℂ) * (τ : ℂ)))).mul_left χ
        refine hs.congr_fun fun m => ?_
        rw [hq1, ← pow_mul]
        ring
      have hcomp :
          ((fun n : ℕ => (if p ∣ n then χ * c (n / p) else 0) * q ^ n) ∘
            (fun m : ℕ => p * m)) =
            fun m : ℕ => χ * c m * q ^ (p * m) := by
        funext m
        simp [Nat.mul_div_right m hp.pos]
      rw [← hcomp] at h1_base
      refine (hp_inj.hasSum_iff ?_).mp h1_base
      intro n hn
      have hndvd : ¬ p ∣ n := by
        intro hd
        obtain ⟨m, rfl⟩ := hd
        exact hn ⟨m, rfl⟩
      simp [hndvd]
  have hpart2 :
      HasSum
        (fun n : ℕ => c (p * n) * q ^ n)
        (((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) := by
    have hsum_j : ∀ j ∈ Finset.range p,
        HasSum
          (fun m : ℕ =>
            c m * (Function.Periodic.qParam (1 : ℝ)
              (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) ^ m)
          (f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) :=
      fun j _ => hsum_all _
    have hsum_all_j := (hasSum_sum hsum_j).mul_left ((p : ℂ)⁻¹)
    have hterm_eq : ∀ m : ℕ,
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
            c m * (Function.Periodic.qParam (1 : ℝ)
              (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) ^ m =
          c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ)) *
            (if p ∣ m then (1 : ℂ) else 0) := by
      intro m
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hfactor : ∀ j ∈ Finset.range p,
          c m * (Function.Periodic.qParam (1 : ℝ)
              (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) ^ m =
            (c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ))) *
              (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))) ^ j := by
        intro j _
        have him_j : 0 < (((τ : ℂ) + (j : ℂ)) / (p : ℂ)).im := by
          rw [div_eq_mul_inv, Complex.mul_im]
          have hinv_im : ((p : ℂ)⁻¹).im = 0 := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
          have hinv_re : ((p : ℂ)⁻¹).re = (p : ℝ)⁻¹ := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
          rw [hinv_im, hinv_re, mul_zero, zero_add, Complex.add_im, Complex.natCast_im, add_zero]
          exact mul_pos τ.im_pos (inv_pos.mpr hp_pos)
        rw [Function.Periodic.qParam, ofComplex_apply_of_im_pos him_j,
          ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_assoc (c m), ← Complex.exp_add]
        congr 2
        simp only [Complex.ofReal_one, div_one]
        field_simp [hp0]
      rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
      calc ((p : ℂ)⁻¹) *
            ((c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ))) *
              ∑ j ∈ Finset.range p,
                (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))) ^ j)
          = (c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ))) *
              (((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
                (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))) ^ j) := by ring
        _ = c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ)) *
              (if p ∣ m then (1 : ℂ) else 0) := by rw [sum_roots_of_unity hp]
    have hsum_simp := hsum_all_j.congr_fun fun m => (hterm_eq m).symm
    have hsupp : ∀ m ∉ Set.range (fun n : ℕ => p * n),
        c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ)) *
          (if p ∣ m then (1 : ℂ) else 0) = 0 := by
      intro m hm
      have hndvd : ¬ p ∣ m := by
        intro hd
        obtain ⟨n, rfl⟩ := hd
        exact hm ⟨n, rfl⟩
      simp [hndvd]
    have hcomp2 := (hp_inj.hasSum_iff hsupp).mpr hsum_simp
    refine hcomp2.congr_fun fun n => ?_
    simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte, mul_one]
    congr 1
    rw [hq_def, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    simp only [Complex.ofReal_one, div_one]
    push_cast
    field_simp [hp0]
  have hcomb := hpart1.add hpart2
  refine hcomb.congr_fun fun n => ?_
  simp only [smul_eq_mul]
  ring

private lemma function_of_recurrence {K p : ℕ} [NeZero K] (hp : p.Prime)
    (χ : ℂ) (f : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1) (lam : ℂ)
    (hrec : ∀ n : ℕ, (qExpansion 1 f).coeff (p * n) +
      (if ¬ p ∣ K ∧ p ∣ n then χ * (qExpansion 1 f).coeff (n / p) else 0) =
        lam * (qExpansion 1 f).coeff n) (τ : ℍ) :
    (if p ∣ K then 0 else χ * f (ofComplex ((p : ℂ) * (τ : ℂ)))) +
      ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
      lam * f τ := by
  have per : (1 : ℝ) ∈ ((Gamma1 K).map (mapGL ℝ)).strictPeriods := by
    have h := ((Gamma1 K).map (mapGL ℝ)).strictWidthInfty_mem_strictPeriods
    rwa [strictWidthInfty_Gamma1 K] at h
  have hsum := hasSum_weight1_hecke_qExpansion hp χ f τ
  dsimp only at hsum
  apply hsum.unique
  refine ((ModularForm.hasSum_qExpansion f one_pos per τ).mul_left lam).congr_fun fun n => ?_
  rw [hrec n, smul_eq_mul, mul_assoc]

private lemma oct_roots (t d : ℂ) : ∃ a b : ℂ, a+b = t ∧ a*b = d := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (t^2 - 4*d) (by decide : 0 < (2 : ℕ))
  refine ⟨(t+z)/2, (t-z)/2, by ring, ?_⟩
  linear_combination -hz / 4

private lemma oct_char (p : ℕ) (hp : p.Prime) (h : p ≠ 3) :
    (((if (p : ℤ) % 3 = 1 then 1 else if (p : ℤ) % 3 = 2 then -1 else 0) : ℤ) : ℂ) =
      if p % 3 = 1 then (1 : ℂ) else -1 := by
  have hn : ¬ 3 ∣ p := fun hd => h (((Nat.dvd_prime hp).mp hd).resolve_left (by decide)).symm
  have h0 : p % 3 ≠ 0 := fun he => hn (Nat.dvd_of_mod_eq_zero he)
  by_cases h1 : p % 3 = 1
  · rw [if_pos (by omega : (p : ℤ) % 3 = 1), if_pos h1, Int.cast_one]
  · rw [if_neg (by omega : ¬ (p : ℤ) % 3 = 1), if_pos (by omega : (p : ℤ) % 3 = 2),
      if_neg h1, Int.cast_neg, Int.cast_one]

/-- Solvable Artin modularity in terms of the imprimitive Euler series.
The two roots need only be specified using one prime above each p. -/
def H1 : Prop :=
  ∀ (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (c : L ≃ₐ[ℚ] L) (ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) ℂ),
    (∀ x : L, (c x : ℂ) = starRingEnd ℂ (x : ℂ)) →
    (∃ h : Complex.I * (Real.sqrt 3 : ℂ) ∈ L, ∀ g : L ≃ₐ[ℚ] L,
      (g ⟨Complex.I * (Real.sqrt 3 : ℂ),h⟩ : ℂ) =
        (ρ g).1.det * (Complex.I * (Real.sqrt 3 : ℂ))) →
    (∀ v : Fin 2 → ℂ, v ≠ 0 → ∃ g, ∀ z : ℂ, (ρ g).1.mulVec v ≠ z • v) →
    (ρ c).1.det = -1 → Group.IsSolvable ρ.range →
    ∀ (S : ℕ), 0 < S → 3 ∣ S → ∀ a b : ℕ → ℂ,
    (∀ p : ℕ, p.Prime → ¬ p ∣ S →
      ∃ (P : Ideal (integralClosure ℤ L)) (g : L ≃ₐ[ℚ] L),
        P.IsMaximal ∧ ((p : ℤ) : integralClosure ℤ L) ∈ P ∧
        (∀ τ : L ≃ₐ[ℚ] L, (∀ x : integralClosure ℤ L,
          ∃ y : integralClosure ℤ L, (y : L) = τ (x : L) ∧ y - x ∈ P) → τ = 1) ∧
        (∀ x : integralClosure ℤ L, ∃ y : integralClosure ℤ L,
          (y : L) = g (x : L) ∧ y - x ^ p ∈ P) ∧
        a p + b p = (ρ g).1.trace ∧ a p * b p = (ρ g).1.det) →
    ∃ K : ℕ, 0 < K ∧ (∀ p : ℕ, p.Prime → (p ∣ K ↔ p ∣ S)) ∧
      ∃ f : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1,
        (∀ γ : SL(2, ℤ), γ ∈ Gamma0 K →
          (f : ℍ → ℂ) ∣[(1 : ℤ)] γ =
            (((if γ 1 1 % 3 = 1 then 1 else if γ 1 1 % 3 = 2 then -1 else 0) : ℤ) : ℂ) • (f : ℍ → ℂ)) ∧
        ∀ n : ℕ, (qExpansion 1 f).coeff n =
          if n.Coprime S then ∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p + 1),
            a p ^ j * b p ^ (n.factorization p - j) else 0

/-- Frobenius at a rational prime outside the discriminant. Its trace is
independent of the choice of the prime above p and the determinant is
the quadratic character modulo three. -/
def H2 : Prop :=
  ∀ (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) ℂ),
    (∃ h : Complex.I * (Real.sqrt 3 : ℂ) ∈ L, ∀ g : L ≃ₐ[ℚ] L,
      (g ⟨Complex.I * (Real.sqrt 3 : ℂ),h⟩ : ℂ) =
        (ρ g).1.det * (Complex.I * (Real.sqrt 3 : ℂ))) →
    ∀ p : ℕ, p.Prime → p ≠ 3 → ∀ P : Ideal (integralClosure ℤ L), P.IsMaximal →
      ((p : ℤ) : integralClosure ℤ L) ∈ P →
      ∃ σ : L ≃ₐ[ℚ] L,
        (∀ x : integralClosure ℤ L, ∃ y : integralClosure ℤ L,
          (y : L) = σ (x : L) ∧ y - x ^ p ∈ P) ∧
        (ρ σ).1.det = (if p % 3 = 1 then (1 : ℂ) else -1) ∧
        ∀ Q : Ideal (integralClosure ℤ L), Q.IsMaximal →
          ((p : ℤ) : integralClosure ℤ L) ∈ Q →
          (∀ τ : L ≃ₐ[ℚ] L, (∀ x : integralClosure ℤ L,
            ∃ y : integralClosure ℤ L, (y : L) = τ (x : L) ∧ y - x ∈ Q) → τ = 1) →
          ∀ g : L ≃ₐ[ℚ] L, (∀ x : integralClosure ℤ L,
            ∃ y : integralClosure ℤ L, (y : L) = g (x : L) ∧ y - x ^ p ∈ Q) →
            (ρ σ).1.trace = (ρ g).1.trace

/-- Euler coefficients on integers coprime to the modulus satisfy the Hecke recurrence. -/
def H3 : Prop :=
  ∀ (S : ℕ), 3 ∣ S → ∀ a b : ℕ → ℂ,
    let f := fun n : ℕ => if n.Coprime S then
      ∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p + 1),
        a p ^ j * b p ^ (n.factorization p - j)
      else (0 : ℂ)
    f 1 = 1 ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ S → ∀ n : ℕ,
      f (p*n) + a p * b p * (if p ∣ n then f (n / p) else 0) = (a p + b p) * f n

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro hmod hfrob hrec L _ _ c ρ hc hζ hirr hi S hS h3 hu
  obtain ⟨e⟩ := hi
  haveI : Group.IsSolvable (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := dp_solvable
  have hsol : Group.IsSolvable (MonoidHom.range ρ) :=
    Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
  have hodd : (ρ c).1.det = -1 := by
    obtain ⟨t,ht⟩ := hζ
    exact dp_odd L c ρ hc t ht
  choose! P hP hpP hin using hu
  have hne (p : ℕ) (h : ¬ p ∣ S) : p ≠ 3 := by rintro rfl; exact h h3
  choose! σ hσ hdet ht using (fun (p : ℕ) (hp : p.Prime) (hd : ¬ p ∣ S) =>
    hfrob L ρ hζ p hp (hne p hd) (P p) (hP p hp hd) (hpP p hp hd))
  choose a b hadd hmul using (fun p => oct_roots (ρ (σ p)).1.trace (ρ (σ p)).1.det)
  obtain ⟨K,hK,hsup,f,hchar,hcoeff⟩ := hmod L c ρ hc hζ hirr hodd hsol S hS h3 a b
    (fun p hp hd => ⟨P p,σ p,hP p hp hd,hpP p hp hd,hin p hp hd,hσ p hp hd,hadd p,hmul p⟩)
  letI : NeZero K := ⟨hK.ne'⟩
  obtain ⟨h1,hr⟩ := hrec S h3 a b
  have hone : (qExpansion 1 f).coeff 1 = 1 := (hcoeff 1).trans h1
  refine ⟨K,hK,(hsup 3 Nat.prime_three).mpr h3,fun p hp => (hsup p hp).mp,
    f,fun p => a p + b p,?_,hchar,?_,?_⟩
  · intro hz
    rw [hz] at hone
    simp [UpperHalfPlane.qExpansion_zero] at hone
  · intro p hp hd τ
    have hd' : ¬ p ∣ S := fun h => hd ((hsup p hp).mpr h)
    have h := function_of_recurrence hp (a p * b p) f (a p + b p) (fun n => ?_) τ
    · rw [if_neg hd, hmul, hdet p hp hd'] at h
      rw [oct_char p hp (hne p hd')]
      exact h
    · simp only [hcoeff]
      simpa only [hd, not_false_eq_true, true_and, mul_ite, mul_zero] using hr p hp hd' n
  · intro p hp hd Q hQ hpQ huQ g hg
    exact (hadd p).trans (ht p hp hd Q hQ hpQ huQ g hg)

end

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
