import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2403a0be0f9eff6f525558c70f6b3456ab04a9c5/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.lean#L71-L279

/-!
# Completing a weight-one eigensystem at the original level

The level in the conclusion may equal the input level. The shifts at primes
dividing the level commute and preserve the prescribed good-prime equations
on Fourier coefficients. A minimal nonzero invariant subspace then gives
a common eigenvector. The finite dimension needed here follows by taking
the norm to level one and testing at finitely many points.

The remaining inputs are preservation of the character space by each
bad-prime average and finite generation of the additive group generated
by the coefficients of each form. The Hecke recurrence makes this group
stable under multiplication by each eigenvalue, so the determinant trick
proves integrality for both good and bad primes.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1

open Complex Real UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Classical MatrixGroups ModularForm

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

private lemma weight1_hecke_eigen_coeff {K p : ℕ} [NeZero K] (hp : p.Prime)
    (χ : ℂ) (f : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1) (lam : ℂ)
    (heig : ∀ τ : ℍ,
      (if p ∣ K then 0 else χ * f (ofComplex ((p : ℂ) * (τ : ℂ)))) +
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
        lam * f τ)
    (n : ℕ) :
    let c : ℕ → ℂ := fun k => (qExpansion 1 f).coeff k
    c (p * n) + (if ¬ p ∣ K ∧ p ∣ n then χ * c (n / p) else 0) = lam * c n := by
  intro c
  let Γ := (Gamma1 K).map (mapGL ℝ)
  have hh : (0 : ℝ) < 1 := zero_lt_one
  have hΓ : (1 : ℝ) ∈ Γ.strictPeriods := by
    have h := Γ.strictWidthInfty_mem_strictPeriods
    rwa [strictWidthInfty_Gamma1 K] at h
  have hhas : ∀ τ : ℍ,
      HasSum
        (fun k : ℕ =>
          (c (p * k) + (if ¬ p ∣ K ∧ p ∣ k then χ * c (k / p) else 0)) •
            (Function.Periodic.qParam (1 : ℝ) τ) ^ k)
        ((lam • f) τ) := by
    intro τ
    have h := hasSum_weight1_hecke_qExpansion hp χ f τ
    rw [heig τ] at h
    exact h
  have huniq := ModularFormClass.qExpansion_coeff_unique (f := lam • f) hh hΓ hhas n
  have hsmul : (qExpansion 1 (lam • f)).coeff n = lam * c n := by
    rw [ModularForm.qExpansion_smul hh hΓ lam f]
    simp [c]
  exact huniq.trans hsmul

section Dimension

open Matrix

private theorem detects_level_one (k : ℤ) :
    ∃ S : Finset ℍ, ∀ f : ModularForm 𝒮ℒ k, (∀ z ∈ S, f z = 0) → f = 0 := by
  classical
  let K (S : Finset ℍ) : Submodule ℂ (ModularForm 𝒮ℒ k) := {
    carrier := { f | ∀ z ∈ S, f z = 0 }
    zero_mem' := by simp
    add_mem' := by
      intro f g hf hg z hz
      change f z + g z = 0
      rw [hf z hz, hg z hz, add_zero]
    smul_mem' := by
      intro c f hf z hz
      change c • f z = 0
      rw [hf z hz, smul_zero] }
  obtain ⟨_, ⟨S, rfl⟩, hmin⟩ :=
    wellFounded_lt.has_min (Set.range K) ⟨_, ∅, rfl⟩
  refine ⟨S, fun f hf => ?_⟩
  ext z
  have le : K (insert z S) ≤ K S := fun _ h x hx => h x (Finset.mem_insert_of_mem hx)
  have eq : K (insert z S) = K S :=
    le.eq_or_lt.resolve_right (hmin _ ⟨_, rfl⟩)
  have hf' : f ∈ K (insert z S) := eq.symm ▸ (show f ∈ K S from hf)
  exact hf' z (Finset.mem_insert_self _ _)

private theorem cuspFinite (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] [Γ.HasDetOne] (k : ℤ) :
    FiniteDimensional ℂ (CuspForm Γ k) := by
  obtain ⟨S, hs⟩ := detects_level_one (k * Nat.card (𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ))
  let ev : CuspForm Γ k →ₗ[ℂ] (↥S → ℂ) := {
    toFun := fun f z => f z.val
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  apply FiniteDimensional.of_injective ev
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  suffices h : ModularForm.norm 𝒮ℒ f = 0 by simpa [ModularForm.norm_eq_zero_iff] using h
  apply hs
  intro z hz
  have h : f z = 0 := congrFun hf ⟨z, hz⟩
  simpa [Finset.prod_eq_zero_iff, QuotientGroup.exists_mk] using ⟨1, by simpa using h⟩

end Dimension


private abbrev Seq := ℕ → ℂ

private def down (p : ℕ) : Module.End ℂ Seq where
  toFun a n := a (p * n)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private lemma down_commute (p q : ℕ) (a : Seq) :
    down p (down q a) = down q (down p a) := by
  funext n
  exact congrArg a (mul_left_comm q p n)

private noncomputable def good (p : ℕ) (χ : ℂ) : Module.End ℂ Seq where
  toFun a n := a (p * n) + (if p ∣ n then χ * a (n / p) else 0)
  map_add' := by
    intro a b
    funext n
    simp only [Pi.add_apply]
    split <;> ring
  map_smul' := by
    intro r a
    funext n
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split <;> ring

private lemma good_down (q p : ℕ) (hq : q.Prime) (hqp : ¬ q ∣ p) (χ : ℂ) (a : Seq) :
    good q χ (down p a) = down p (good q χ a) := by
  funext n
  change a (p * (q * n)) + (if q ∣ n then χ * a (p * (n / q)) else 0) =
    a (q * (p * n)) + (if q ∣ p * n then χ * a (p * n / q) else 0)
  rw [mul_left_comm p q n]
  by_cases h : q ∣ n
  · rw [if_pos h, if_pos (dvd_mul_of_dvd_right h p), Nat.mul_div_assoc p h]
  · rw [if_neg h, if_neg (mt hq.dvd_mul.mp (not_or.mpr ⟨hqp, h⟩))]

private lemma simultaneous (U : Submodule ℂ Seq) [FiniteDimensional ℂ U]
    (hne : U ≠ ⊥) (K : ℕ)
    (stable : ∀ p : ℕ, p.Prime → p ∣ K → ∀ a ∈ U, down p a ∈ U) :
    ∃ a ∈ U, a ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ K → ∃ c : ℂ, down p a = c • a := by
  let P := fun V : Submodule ℂ Seq =>
    V ≤ U ∧ V ≠ ⊥ ∧ ∀ p : ℕ, p.Prime → p ∣ K → ∀ a ∈ V, down p a ∈ V
  have ex : ∃ d, ∃ V : Submodule ℂ Seq, P V ∧ Module.finrank ℂ V = d :=
    ⟨_, U, ⟨le_rfl, hne, stable⟩, rfl⟩
  obtain ⟨V, ⟨hVU, hV, hst⟩, hd⟩ := Nat.find_spec ex
  have := Submodule.finiteDimensional_of_le hVU
  have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV
  obtain ⟨a, ha, hne'⟩ := V.ne_bot_iff.mp hV
  refine ⟨a, hVU ha, hne', ?_⟩
  intro p hp hdiv
  let S : Module.End ℂ V := (down p).restrict (fun {x} hx => hst p hp hdiv x hx)
  obtain ⟨c, hc⟩ := S.exists_eigenvalue
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  let E : Submodule ℂ Seq := {
    carrier := {b | b ∈ V ∧ down p b = c • b}
    zero_mem' := ⟨V.zero_mem, by simp⟩
    add_mem' := by
      rintro b d ⟨hb, eb⟩ ⟨hd', ed⟩
      exact ⟨V.add_mem hb hd', by rw [map_add, eb, ed, smul_add]⟩
    smul_mem' := by
      rintro r b ⟨hb, eb⟩
      exact ⟨V.smul_mem r hb, by rw [map_smul, eb, smul_comm]⟩ }
  have hEV : E ≤ V := fun _ h => h.1
  have hE : P E := by
    refine ⟨hEV.trans hVU, E.ne_bot_iff.mpr ⟨v.val, ⟨v.property, ?_⟩, ?_⟩, ?_⟩
    · exact congrArg (fun x : V => x.val) hv.apply_eq_smul
    · exact fun h => hv.2 (Subtype.ext h)
    · intro q hq hqK b hb
      refine ⟨hst q hq hqK b hb.1, ?_⟩
      rw [down_commute p q, hb.2, map_smul]
  have hmin : Nat.find ex ≤ Module.finrank ℂ E := Nat.find_min' ex ⟨E, hE, rfl⟩
  have eq := Submodule.eq_of_le_of_finrank_eq hEV
    (le_antisymm (Submodule.finrank_mono hEV) (hd.trans_le hmin))
  have haE : a ∈ E := eq.symm ▸ ha
  exact ⟨c, haE.2⟩

private lemma complete_at_level (K : ℕ) (χ lam : ℕ → ℂ)
    (V : Submodule ℂ Seq) [FiniteDimensional ℂ V]
    (stable : ∀ p : ℕ, p.Prime → p ∣ K → ∀ a ∈ V, down p a ∈ V)
    (a₀ : Seq) (ha₀ : a₀ ∈ V) (hne : a₀ ≠ 0)
    (hgood : ∀ p : ℕ, p.Prime → ¬ p ∣ K → good p (χ p) a₀ = lam p • a₀) :
    ∃ a ∈ V, a ≠ 0 ∧ ∃ mu : ℕ → ℂ,
      (∀ p : ℕ, p.Prime → ∀ n : ℕ,
        a (p * n) + (if ¬ p ∣ K ∧ p ∣ n then χ p * a (n / p) else 0) = mu p * a n) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ K → mu p = lam p) := by
  let U : Submodule ℂ Seq := {
    carrier := {a | a ∈ V ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ K → good p (χ p) a = lam p • a}
    zero_mem' := ⟨V.zero_mem, by intros; simp⟩
    add_mem' := by
      rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
      refine ⟨V.add_mem ha hb, ?_⟩
      intro p hp hpb
      rw [map_add, ea p hp hpb, eb p hp hpb, smul_add]
    smul_mem' := by
      rintro c a ⟨ha, ea⟩
      refine ⟨V.smul_mem c ha, ?_⟩
      intro p hp hpb
      rw [map_smul, ea p hp hpb, smul_comm] }
  have sub : U ≤ V := fun _ h => h.1
  have := Submodule.finiteDimensional_of_le sub
  have hU : U ≠ ⊥ := U.ne_bot_iff.mpr ⟨a₀, ⟨ha₀, hgood⟩, hne⟩
  obtain ⟨a, ha, hne', eig⟩ := simultaneous U hU K (by
    intro p hp hd b hb
    refine ⟨stable p hp hd b hb.1, ?_⟩
    intro q hq hqK
    have hqp : ¬ q ∣ p := fun h => hqK (h.trans hd)
    rw [good_down q p hq hqp, hb.2 q hq hqK, map_smul])
  choose! c hc using eig
  refine ⟨a, sub ha, hne', fun p => if p ∣ K then c p else lam p, ?_, ?_⟩
  · intro p hp n
    by_cases hd : p ∣ K
    · have eq := congrFun (hc p hp hd) n
      change a (p * n) = c p * a n at eq
      simpa [hd] using eq
    · have eq := congrFun (ha.2 p hp hd) n
      change a (p * n) + (if p ∣ n then χ p * a (n / p) else 0) = lam p * a n at eq
      simpa [hd] using eq
  · intro p _ hd
    exact if_neg hd

private lemma integral_of_recurrence (a : Seq) (hne : a ≠ 0)
    (hfg : (Submodule.span ℤ (Set.range a)).FG) (K p : ℕ) (χ : ℤ) (c : ℂ)
    (hrec : ∀ n : ℕ, a (p * n) +
      (if ¬ p ∣ K ∧ p ∣ n then (χ : ℂ) * a (n / p) else 0) = c * a n) :
    IsIntegral ℤ c := by
  let M := Submodule.span ℤ (Set.range a)
  have mem (n : ℕ) : a n ∈ M := Submodule.subset_span ⟨n, rfl⟩
  have hM : M ≠ ⊥ := by
    intro h
    apply hne
    funext n
    have hn := mem n
    rw [h] at hn
    simpa using hn
  refine isIntegral_of_smul_mem_submodule M hM hfg c ?_
  intro y hy
  change y ∈ Submodule.span ℤ (Set.range a) at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    rw [smul_eq_mul, ← hrec n]
    refine M.add_mem (mem _) ?_
    split
    · simpa only [zsmul_eq_mul] using M.smul_mem χ (mem (n / p))
    · exact M.zero_mem
  | zero => rw [smul_zero]; exact M.zero_mem
  | add x y _ _ hx hy => rw [smul_add]; exact M.add_mem hx hy
  | smul z x _ hx => rw [smul_comm]; exact M.smul_mem z hx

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

def H1 : Prop :=
  let chi3 (d : ℤ) : ℤ := if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0
  ∀ (K : ℕ), 0 < K → 3 ∣ K → ∀ p : ℕ, p.Prime → p ∣ K →
    ∀ f : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1,
      (∀ γ : SL(2, ℤ), γ ∈ Gamma0 K →
        (f : ℍ → ℂ) ∣[(1 : ℤ)] γ = (chi3 (γ 1 1) : ℂ) • (f : ℍ → ℂ)) →
      ∃ g : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1,
        (∀ γ : SL(2, ℤ), γ ∈ Gamma0 K →
          (g : ℍ → ℂ) ∣[(1 : ℤ)] γ = (chi3 (γ 1 1) : ℂ) • (g : ℍ → ℂ)) ∧
        (∀ τ : ℍ, g τ = ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
          f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))))

def H2 : Prop :=
  let chi3 (d : ℤ) : ℤ := if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0
  ∀ (K : ℕ), 0 < K → 3 ∣ K → ∀ f : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1,
    (∀ γ : SL(2, ℤ), γ ∈ Gamma0 K →
      (f : ℍ → ℂ) ∣[(1 : ℤ)] γ = (chi3 (γ 1 1) : ℂ) • (f : ℍ → ℂ)) →
    (Submodule.span ℤ (Set.range fun n : ℕ => (qExpansion 1 f).coeff n)).FG

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro hbad hfg
  dsimp only [OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4]
  intro K hK h3K h₀ lam hne hchar hgood
  letI : NeZero K := ⟨hK.ne'⟩
  let chi3 : ℤ → ℤ := fun d => if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0
  let Γ := (Gamma1 K).map (mapGL ℝ)
  have : Γ.IsArithmetic := by unfold Γ; infer_instance
  have : Γ.HasDetOne := by unfold Γ; infer_instance
  have := cuspFinite Γ 1
  have per : (1 : ℝ) ∈ Γ.strictPeriods := by
    have h := Γ.strictWidthInfty_mem_strictPeriods
    rwa [strictWidthInfty_Gamma1 K] at h
  let S : Submodule ℂ (CuspForm Γ 1) := {
    carrier := {f | ∀ γ : SL(2, ℤ), γ ∈ Gamma0 K →
      (f : ℍ → ℂ) ∣[(1 : ℤ)] γ = (chi3 (γ 1 1) : ℂ) • (f : ℍ → ℂ)}
    zero_mem' := by
      intro γ _
      rw [FunLike.coe_zero, SlashAction.zero_slash, smul_zero]
    add_mem' := by
      intro f g hf hg γ hγ
      rw [FunLike.coe_add, SlashAction.add_slash, hf γ hγ, hg γ hγ, smul_add]
    smul_mem' := by
      intro r f hf γ hγ
      rw [FunLike.coe_smul, ModularForm.SL_smul_slash, hf γ hγ, smul_comm] }
  let C : CuspForm Γ 1 →ₗ[ℂ] Seq := {
    toFun := fun f n => (qExpansion 1 f).coeff n
    map_add' := by
      intro f g
      ext n
      change (qExpansion 1 (⇑f + ⇑g)).coeff n = _
      rw [ModularForm.qExpansion_add one_pos per f g]
      simp
    map_smul' := by
      intro a f
      ext n
      change (qExpansion 1 (a • ⇑f)).coeff n = _
      rw [ModularForm.qExpansion_smul one_pos per a f]
      simp }
  let V := S.map C
  have sub : V ≤ LinearMap.range C := by
    rintro _ ⟨f, _, rfl⟩
    exact ⟨f, rfl⟩
  have := Submodule.finiteDimensional_of_le sub
  have stable : ∀ p : ℕ, p.Prime → p ∣ K → ∀ a ∈ V, down p a ∈ V := by
    rintro p hp hd _ ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hU⟩ := hbad K hK h3K p hp hd f hf
    refine ⟨g, hg, ?_⟩
    funext n
    change (qExpansion 1 g).coeff n = (qExpansion 1 f).coeff (p * n)
    symm
    apply ModularFormClass.qExpansion_coeff_unique (f := g)
      (c := fun m => (qExpansion 1 f).coeff (p * m)) one_pos per _ n
    intro τ
    rw [hU τ]
    simpa [hd] using hasSum_weight1_hecke_qExpansion hp 0 f τ
  have h₀ne : C h₀ ≠ 0 := by
    intro e
    apply hne
    have hq0 : qExpansion 1 (ModularFormClass.modularForm h₀) = 0 := by
      ext n
      rw [map_zero]
      exact congrFun e n
    have hmod0 : ModularFormClass.modularForm h₀ = 0 :=
      (ModularForm.qExpansion_eq_zero_iff one_pos per (ModularFormClass.modularForm h₀)).mp hq0
    ext z
    exact DFunLike.congr_fun hmod0 z
  have he : ∀ p : ℕ, p.Prime → ¬ p ∣ K →
      good p (chi3 p : ℂ) (C h₀) = lam p • C h₀ := by
    intro p hp hd
    funext n
    change (qExpansion 1 h₀).coeff (p * n) +
      (if p ∣ n then (chi3 p : ℂ) * (qExpansion 1 h₀).coeff (n / p) else 0) =
        lam p * (qExpansion 1 h₀).coeff n
    have h := weight1_hecke_eigen_coeff hp (chi3 p : ℂ) h₀ (lam p) (by
      intro τ
      rw [if_neg hd]
      exact hgood p hp hd τ) n
    simpa [hd] using h
  obtain ⟨_, ⟨f, hf, rfl⟩, hfne, mu, hrec, hmatch⟩ :=
    complete_at_level K (fun p => (chi3 p : ℂ)) lam V stable (C h₀)
      ⟨h₀, hchar, rfl⟩ h₀ne he
  refine ⟨K, hK, h3K, dvd_refl K, f, mu, ?_, hf, ?_, ?_, hmatch⟩
  · intro hz
    apply hfne
    rw [hz, map_zero]
  · intro p hp
    exact function_of_recurrence hp (chi3 p : ℂ) f (mu p) (hrec p hp)
  · intro p hp
    exact integral_of_recurrence (C f) hfne (hfg K hK h3K f hf)
      K p (chi3 p) (mu p) (hrec p hp)

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
