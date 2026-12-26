import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @drdedge

namespace QAverage

open UpperHalfPlane

private theorem average (p : ℕ) (hp : p.Prime) (b : ℕ → ℂ) (f : ℍ → ℂ)
    (h : ∀ z : ℍ, HasSum (fun n : ℕ => b n * Function.Periodic.qParam 1 (z : ℂ) ^ n) (f z))
    (z : ℍ) :
    HasSum (fun n : ℕ => b (p * n) * Function.Periodic.qParam 1 (z : ℂ) ^ n)
      ((p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, f (ofComplex (((z : ℂ) + (j : ℂ)) / (p : ℂ)))) := by
  let τ : ℕ → ℍ := fun j => ofComplex (((z : ℂ) + (j : ℂ)) / (p : ℂ))
  let ω := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  let q := Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (p : ℂ))
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hω : IsPrimitiveRoot ω p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hq : q ^ p = Function.Periodic.qParam 1 (z : ℂ) := by
    unfold q Function.Periodic.qParam
    rw [← Complex.exp_nat_mul, mul_comm (p : ℂ), div_mul_cancel₀ _ hp',
      Complex.ofReal_one, div_one]
  have hτ (j : ℕ) : Function.Periodic.qParam 1 (τ j : ℂ) = q * ω ^ j := by
    have hy : 0 < (((z : ℂ) + (j : ℂ)) / (p : ℂ)).im := by
      rw [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
      exact div_pos z.im_pos (by exact_mod_cast hp.pos)
    unfold τ
    rw [ofComplex_apply_of_im_pos hy, UpperHalfPlane.coe_mk]
    unfold Function.Periodic.qParam q ω
    rw [Complex.ofReal_one, div_one, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    ring
  let d : ℕ → ℂ := fun n =>
    (p : ℂ)⁻¹ * (b n * q ^ n * ∑ j ∈ Finset.range p, (ω ^ n) ^ j)
  have hd : HasSum d ((p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, f (τ j)) := by
    have hs : HasSum (fun n : ℕ => ∑ j ∈ Finset.range p,
        b n * Function.Periodic.qParam 1 (τ j : ℂ) ^ n) (∑ j ∈ Finset.range p, f (τ j)) :=
      hasSum_sum (s := Finset.range p) (a := fun j => f (τ j))
        (f := fun j n => b n * Function.Periodic.qParam 1 (τ j : ℂ) ^ n)
        (fun j _ => h (τ j))
    apply (hs.mul_left ((p : ℂ)⁻¹)).congr_fun
    intro n
    unfold d
    refine congrArg ((p : ℂ)⁻¹ * ·) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hτ, mul_pow, ← mul_assoc, pow_right_comm ω j n]
  have hi : Function.Injective (fun n : ℕ => p * n) :=
    fun _ _ e => Nat.mul_left_cancel hp.pos e
  have hzero (n : ℕ) (hn : n ∉ Set.range (fun m : ℕ => p * m)) : d n = 0 := by
    have hnd : ¬p ∣ n := by
      rintro ⟨m, hm⟩
      exact hn ⟨m, hm.symm⟩
    have hprim := hω.pow_of_coprime n (hp.coprime_iff_not_dvd.mpr hnd).symm
    simp only [d, hprim.geom_sum_eq_zero hp.one_lt, mul_zero]
  apply ((hi.hasSum_iff hzero).mpr hd).congr_fun
  intro n
  simp only [Function.comp_apply, d, pow_mul, hω.pow_eq_one, hq, one_pow,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [mul_comm _ (p : ℂ), inv_mul_cancel_left₀ hp']

end QAverage

namespace QHecke

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup

private theorem dilate (p : ℕ) (hp : p.Prime) (b : ℕ → ℂ) (f : ℍ → ℂ)
    (h : ∀ z : ℍ, HasSum (fun n : ℕ => b n * Function.Periodic.qParam 1 (z : ℂ) ^ n) (f z))
    (z : ℍ) :
    HasSum (fun n : ℕ => (if p ∣ n then (p : ℂ) * b (n / p) else 0) *
        Function.Periodic.qParam 1 (z : ℂ) ^ n)
      ((p : ℂ) * f (ofComplex ((p : ℂ) * (z : ℂ)))) := by
  let g := fun n : ℕ => (if p ∣ n then (p : ℂ) * b (n / p) else 0) *
      Function.Periodic.qParam 1 (z : ℂ) ^ n
  have hi : Function.Injective (fun n : ℕ => p * n) :=
    fun _ _ e => Nat.mul_left_cancel hp.pos e
  have hz (n : ℕ) (hn : n ∉ Set.range (fun m : ℕ => p * m)) : g n = 0 := by
    have hnd : ¬ p ∣ n := fun ⟨m,hm⟩ => hn ⟨m,hm.symm⟩
    simp [g,hnd]
  have hpos : 0 < ((p : ℂ) * (z : ℂ)).im := by
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (Nat.cast_pos.mpr hp.pos) z.im_pos
  have hq : Function.Periodic.qParam 1 ((ofComplex ((p : ℂ) * (z : ℂ))) : ℂ) =
      Function.Periodic.qParam 1 (z : ℂ) ^ p := by
    rw [ofComplex_apply_of_im_pos hpos]
    unfold Function.Periodic.qParam
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  apply (hi.hasSum_iff hz).mp
  apply ((h (ofComplex ((p : ℂ) * (z : ℂ)))).mul_left (p : ℂ)).congr_fun
  intro n
  simp only [Function.comp_apply, g, if_pos (dvd_mul_right p n), Nat.mul_div_cancel_left n hp.pos,
    hq, pow_mul, mul_assoc]

private theorem eigen (m : ℕ) (hm : 0 < m)
    (f : CuspForm ((Gamma0 m).map (mapGL ℝ)) 2) :
    let b := fun n : ℕ => (qExpansion 1 f).coeff n
    b 1 = 1 →
    (∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
      b (q*n) + (if q ∣ m then 0 else if q ∣ n then (q : ℂ) * b (n/q) else 0) =
        b q * b n) →
    f ≠ 0 ∧ ∀ q : ℕ, q.Prime → ∀ z : ℍ,
      (if q ∣ m then 0 else (q : ℂ) * f (ofComplex ((q : ℂ) * (z : ℂ)))) +
      (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f (ofComplex (((z : ℂ) + (j : ℂ)) / (q : ℂ))) =
      b q * f z := by
  intro b h1 he
  haveI : NeZero m := ⟨hm.ne'⟩
  have hs : (1 : ℝ) ∈ ((Gamma0 m).map (mapGL ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples 1
  have h0 : b 0 = 0 := CuspFormClass.qExpansion_coeff_zero f one_pos hs
  have h (z : ℍ) : HasSum (fun n : ℕ => b n * Function.Periodic.qParam 1 (z : ℂ) ^ n)
      (f z) := ModularForm.hasSum_qExpansion f one_pos hs z
  constructor
  · intro hf
    change (qExpansion 1 f).coeff 1 = 1 at h1
    rw [hf] at h1
    simp [UpperHalfPlane.qExpansion_zero] at h1
  intro q hq z
  have ha := QAverage.average q hq b f h z
  have hv : HasSum (fun n : ℕ => (if q ∣ m then 0 else if q ∣ n then
        (q : ℂ) * b (n/q) else 0) * Function.Periodic.qParam 1 (z : ℂ) ^ n)
      (if q ∣ m then 0 else (q : ℂ) * f (ofComplex ((q : ℂ) * (z : ℂ)))) := by
    by_cases hqm : q ∣ m
    · simp [hqm, hasSum_zero]
    · simp only [if_neg hqm]
      exact dilate q hq b f h z
  rw [add_comm]
  apply HasSum.unique (ha.add hv)
  apply ((h z).mul_left (b q)).congr_fun
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h0]
  · simp only [← add_mul, he q hq n hn, mul_assoc]

end QHecke

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open NumberField IsDedekindDomain Ideal
open scoped Classical ModularForm MatrixGroups

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H4 := by
  exact QHecke.eigen
