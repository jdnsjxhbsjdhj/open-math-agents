import OMAReductions.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib
-- Credit: @MonMothma1ABY
/-!
# Separating the characters in the prime gap estimate

This proves H2 in @bigdegenenergy's #367813. The orthogonality method is
as in Davenport, Multiplicative Number Theory, Chapter 28. The divisor
sum estimate adapts the argument in our #368299.
-/
open Finset

namespace SplitPsi

open ArithmeticFunction

theorem omitted (q : ℕ) (hq : 0 < q) (x : ℕ) :
    (∑ m ∈ (Icc 1 x).filter (fun m => ¬ Nat.Coprime m q), ArithmeticFunction.vonMangoldt m)
      ≤ (q : ℝ) * Real.log (x : ℝ) := by
  by_cases hx : x = 0
  · simp [hx]
  let M := ∏ p ∈ Icc 1 q, p ^ Nat.log p x
  have mp : 0 < M := Finset.prod_pos fun p hp =>
    pow_pos (show 0 < p from (mem_Icc.mp hp).1) _
  have mb : M ≤ x^q := by
    calc
      _ ≤ ∏ _p ∈ Icc 1 q, x :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => Nat.pow_log_le_self p hx)
      _ = _ := by simp [Nat.card_Icc]
  rw [← Finset.sum_filter_ne_zero]
  calc
    _ ≤ ∑ m ∈ M.divisors, ArithmeticFunction.vonMangoldt m := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
      intro m hm
      obtain ⟨hm,hv⟩ := mem_filter.mp hm
      obtain ⟨hi,hc⟩ := mem_filter.mp hm
      obtain ⟨p,k,hp,_,rfl⟩ := (isPrimePow_nat_iff m).mp (vonMangoldt_ne_zero_iff.mp hv)
      have pd : p ∣ q := hp.dvd_iff_not_coprime.mpr (fun h => hc (h.pow_left k))
      have pq : p ∈ Icc 1 q := mem_Icc.mpr ⟨hp.pos, Nat.le_of_dvd hq pd⟩
      have kl := Nat.le_log_of_pow_le hp.one_lt (mem_Icc.mp hi).2
      exact Nat.mem_divisors.mpr ⟨(pow_dvd_pow p kl).trans
        (Finset.dvd_prod_of_mem (fun t => t ^ Nat.log t x) pq), mp.ne'⟩
    _ = Real.log (M : ℝ) := vonMangoldt_sum
    _ ≤ Real.log ((x : ℝ)^q) := Real.log_le_log (by positivity) (by exact_mod_cast mb)
    _ = _ := Real.log_pow _ _

end SplitPsi

namespace SplitPsi
open scoped Classical

theorem orth (q : ℕ) [NeZero q] (a : ℕ) (ha : Nat.Coprime a q) (x : ℕ) (f : ℕ → ℝ) :
    (q.totient : ℂ) * ((∑ n ∈ (Icc 1 x).filter (fun n => n % q = a % q), f n : ℝ) : ℂ) =
      ∑ χ : DirichletCharacter ℂ q, (χ (a : ZMod q))⁻¹ *
        (∑ n ∈ Icc 1 x, χ (n : ZMod q) * (f n : ℂ)) := by
  have unit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have inv (χ : DirichletCharacter ℂ q) : (χ (a : ZMod q))⁻¹ = χ (a : ZMod q)⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, ZMod.mul_inv_of_unit _ unit, map_one]
  simp only [Complex.ofReal_sum, mul_sum, inv, ← mul_assoc]
  rw [sum_filter, sum_comm (s := univ)]
  refine sum_congr rfl fun n _ => ?_
  rw [← sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ unit (n : ZMod q)]
  simp [ZMod.natCast_eq_natCast_iff', eq_comm (a := a % q), ite_mul]

end SplitPsi

open ArithmeticFunction SplitPsi
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro q hq a ha x
  let _ : NeZero q := ⟨hq.ne'⟩
  let f : ℕ → ℝ := fun n => vonMangoldt n
  let S := Icc 1 x
  let A := ∑ n ∈ S.filter (fun n => n % q = a % q), f n
  let T := ∑ n ∈ S, f n
  let E := ∑ n ∈ S.filter (fun n => ¬ Nat.Coprime n q), f n
  let W (χ : DirichletCharacter ℂ q) := ∑ n ∈ S, χ (n : ZMod q) * (f n : ℂ)
  let U (χ : DirichletCharacter ℂ q) := (χ (a : ZMod q))⁻¹ * W χ
  let R := (univ : Finset (DirichletCharacter ℂ q)).erase 1
  have hu := (ZMod.isUnit_iff_coprime a q).mpr ha
  -- The principal character restores all but the weight on nonunits.
  have he : U 1 + (E : ℂ) = T := by
    have hw : W 1 = ((∑ n ∈ S.filter (fun n => Nat.Coprime n q), f n : ℝ) : ℂ) := by
      unfold W
      rw [Complex.ofReal_sum, Finset.sum_filter]
      refine sum_congr rfl fun n _ => ?_
      by_cases hn : Nat.Coprime n q
      · rw [if_pos hn, MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hn), one_mul]
      · rw [if_neg hn, MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n q).mp hn), zero_mul]
    unfold U
    rw [MulChar.one_apply hu, inv_one, one_mul, hw, ← Complex.ofReal_add]
    exact congrArg (fun r : ℝ => (r : ℂ)) (sum_filter_add_sum_filter_not S (fun n => Nat.Coprime n q) f)
  have hex : (((q.totient : ℝ) * A - T : ℝ) : ℂ) = (∑ χ ∈ R, U χ) - (E : ℂ) := by
    have ho : (q.totient : ℂ) * (A : ℂ) = ∑ χ, U χ := orth q a ha x f
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast, ho,
      ← sum_erase_add _ _ (mem_univ (1 : DirichletCharacter ℂ q)), ← he]
    unfold R
    ring
  have hpos : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hE : 0 ≤ E := sum_nonneg (fun _ _ => vonMangoldt_nonneg)
  have hb : |(q.totient : ℝ) * A - T| ≤ (∑ χ ∈ R, ‖W χ‖) + (q : ℝ) * Real.log x := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hex]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
      have hnorm : ‖χ (a : ZMod q)‖ = 1 := χ.unit_norm_eq_one hu.unit
      simp [U, norm_inv, hnorm]
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hE]
      exact omitted q hq x
  have goal : |A - T / (q.totient : ℝ)| ≤
      ((∑ χ ∈ R, ‖W χ‖) + (q : ℝ) * Real.log x) / (q.totient : ℝ) := by
    rw [← mul_div_cancel_left₀ A hpos.ne', ← sub_div, abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right hb hpos.le
  refine goal.trans (div_le_div_of_nonneg_right (add_le_add_left ?_ _) hpos.le)
  refine le_of_eq (sum_congr ?_ fun _ _ => rfl)
  ext χ
  simp [R]

