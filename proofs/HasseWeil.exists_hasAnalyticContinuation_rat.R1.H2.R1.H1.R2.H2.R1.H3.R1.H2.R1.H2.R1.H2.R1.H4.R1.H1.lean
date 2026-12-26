import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @drdedge

/-!
# The weight-one average at primes dividing the level

Index the translates by ℤ/pℤ. Right multiplication by a matrix with
bottom row (c,d) acts on these indices by two multiplications by the
unit d and a translation. The correcting matrix has lower-right entry
congruent to d modulo the level, so all translates pick up the same
character. Rationality of the translating matrices preserves cuspidality.
-/

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups UpperHalfPlane ModularForm

noncomputable section
namespace WeightOneAverage

variable {p K : ℕ} [NeZero p]

private def sign (d : ℤ) : ℤ :=
  if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0

private lemma restrict_cast {u v : ℤ} {m : ℕ} (hm : m ∣ K)
    (h : (u : ZMod K) = v) : (u : ZMod m) = v := by
  simpa only [map_intCast] using congrArg (ZMod.castHom hm (ZMod m)) h

private lemma sign_eq (h3 : 3 ∣ K) {u v : ℤ} (h : (u : ZMod K) = v) :
    sign u = sign v := by
  have hh : u % 3 = v % 3 := (ZMod.intCast_eq_intCast_iff' u v 3).mp (restrict_cast h3 h)
  simp only [sign, hh]

private def rep (F : Type) [Field F] [CharZero F] (i : ZMod p) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero !![1, (i.val : F); 0, (p : F)]
    (by simp [Matrix.det_fin_two, NeZero.ne p])

private lemma entries (F : Type) [Field F] [CharZero F] (i : ZMod p) :
    (rep F i).val = !![1, (i.val : F); 0, (p : F)] := rfl

private lemma rep_map (i : ZMod p) :
    GeneralLinearGroup.map (Rat.castHom ℝ) (rep ℚ i) = rep ℝ i := by
  apply GeneralLinearGroup.ext
  intro a b
  rw [GeneralLinearGroup.map_apply]
  change Rat.castHom ℝ ((rep ℚ i).val a b) = (rep ℝ i).val a b
  rw [entries, entries]
  fin_cases a <;> fin_cases b <;> simp [-ZMod.natCast_val]

private lemma slash_rep (f : ℍ → ℂ) (i : ZMod p) (τ : ℍ) :
    (f ∣[(1 : ℤ)] rep ℝ i) τ =
      (p : ℂ)⁻¹ * f (ofComplex (((τ : ℂ) + (i.val : ℂ)) / (p : ℂ))) := by
  have hdet : 0 < (rep ℝ i).det.val := by
    change 0 < (rep ℝ i).val.det
    simp [entries, Matrix.det_fin_two, Nat.cast_pos, NeZero.pos p]
  have hact : ((rep ℝ i • τ : ℍ) : ℂ) = ((τ : ℂ) + i.val) / p := by
    rw [coe_smul_of_det_pos hdet]
    simp [num, denom, entries, -ZMod.natCast_val]
  rw [← hact, ofComplex_apply, ModularForm.slash_apply]
  rw [σ, if_pos hdet]
  simp [denom, entries, mul_comm]

private def average (p : ℕ) [NeZero p] (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ i : ZMod p, f ∣[(1 : ℤ)] rep ℝ i

private lemma average_apply (f : ℍ → ℂ) (τ : ℍ) :
    average p f τ = (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p,
      f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) := by
  rw [average, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · exact fun i _ => Finset.mem_range.mpr (ZMod.val_lt i)
  · exact fun _ _ _ _ h => ZMod.val_injective p h
  · intro j hj
    exact ⟨(j : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩
  · exact fun i _ => slash_rep f i τ

private abbrev level (K : ℕ) := (Gamma1 K).map (mapGL ℝ)

private lemma cuspidal [NeZero K] (f : CuspForm (level K) 1)
    {c : OnePoint ℝ} (hc : IsCusp c (level K)) : c.IsZeroAt (average p f) 1 := by
  unfold average
  refine Finset.sum_induction _ (fun h => c.IsZeroAt h 1) (fun _ _ => OnePoint.IsZeroAt.add)
    (CuspFormClass.zero_at_cusps (0 : CuspForm (level K) 1) hc) ?_
  intro i _
  rw [← OnePoint.IsZeroAt.smul_iff]
  apply CuspFormClass.zero_at_cusps
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc ⊢
  obtain ⟨x, rfl⟩ := hc
  refine ⟨rep ℚ i • x, ?_⟩
  rw [← Rat.coe_castHom, OnePoint.map_smul, rep_map]

/-- The permutation comes from the action on the affine index, with
the missing index at infinity fixed because p divides the level. -/
private lemma transport (hpK : p ∣ K) (A : SL(2, ℤ)) (hA : A ∈ Gamma0 K) :
    ∃ e : Equiv.Perm (ZMod p), ∀ i : ZMod p,
      ∃ B : SL(2, ℤ), B ∈ Gamma0 K ∧ (B 1 1 : ZMod K) = A 1 1 ∧
        rep ℝ i * mapGL ℝ A = mapGL ℝ B * rep ℝ (e i) := by
  let a := A 0 0
  let b := A 0 1
  let c := A 1 0
  let d := A 1 1
  have hdet : a * d - b * c = 1 := by
    simpa only [det_fin_two] using A.det_coe
  have hcK : (c : ZMod K) = 0 := Gamma0_mem.mp hA
  have hcp : (c : ZMod p) = 0 := by
    simpa only [map_intCast, map_zero] using congrArg (ZMod.castHom hpK (ZMod p)) hcK
  have had : (a : ZMod p) * d = 1 := by
    simpa [hcp] using congrArg (Int.cast : ℤ → ZMod p) hdet
  let u : (ZMod p)ˣ := ⟨d, a, (mul_comm _ _).trans had, had⟩
  let e : Equiv.Perm (ZMod p) := (u.mulRight.trans (Equiv.addLeft (b : ZMod p))).trans u.mulRight
  refine ⟨e, fun i => ?_⟩
  have hlin : (a : ZMod p) * e i = b + i * d := by
    change (a : ZMod p) * (((b : ZMod p) + i * d) * d) = _
    rw [mul_left_comm, had, mul_one]
  let r : ℤ := i.val
  let s : ℤ := (e i).val
  have hdiv : (p : ℤ) ∣ b + r * d - (a + r * c) * s := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [r, s, hcp, ZMod.natCast_zmod_val, hlin]
  obtain ⟨q, hq⟩ := hdiv
  let B : SL(2, ℤ) := ⟨!![a + r*c, q; (p : ℤ)*c, d - c*s], by
    simp [det_fin_two]
    linear_combination hdet + c * hq⟩
  refine ⟨B, ?_, ?_, ?_⟩
  · rw [Gamma0_mem]
    change (((p : ℤ) * c : ℤ) : ZMod K) = 0
    simp [hcK]
  · change ((d - c*s : ℤ) : ZMod K) = (d : ZMod K)
    simp [hcK]
  · have he := congrArg (Int.cast : ℤ → ℝ) hq
    dsimp [r, s, a, b, c, d] at he
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast] at he
    have hcast (M : SL(2, ℤ)) (x y : Fin 2) :
        (mapGL ℝ M).val x y = (M x y : ℝ) := rfl
    apply GeneralLinearGroup.ext
    intro x y
    simp only [GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hcast, entries]
    fin_cases x <;> fin_cases y <;> simp [B, a, c, d, r, s, -ZMod.natCast_val] <;>
      first | ring1 | linear_combination he

private lemma transform (h3 : 3 ∣ K) (hpK : p ∣ K) (f : ℍ → ℂ)
    (hf : ∀ A : SL(2, ℤ), A ∈ Gamma0 K → f ∣[(1 : ℤ)] A = (sign (A 1 1) : ℂ) • f)
    (A : SL(2, ℤ)) (hA : A ∈ Gamma0 K) :
    average p f ∣[(1 : ℤ)] A = (sign (A 1 1) : ℂ) • average p f := by
  obtain ⟨e, he⟩ := transport hpK A hA
  change average p f ∣[(1 : ℤ)] (mapGL ℝ A) = _
  unfold average
  rw [SlashAction.sum_slash, Finset.smul_sum]
  refine Fintype.sum_equiv e _ _ (fun i => ?_)
  obtain ⟨B, hB, hmod, hmul⟩ := he i
  have chev : f ∣[(1 : ℤ)] (mapGL ℝ B) = (sign (A 1 1) : ℂ) • f := by
    rw [← sign_eq h3 hmod]
    exact hf B hB
  rw [← SlashAction.slash_mul, hmul, SlashAction.slash_mul, chev,
    ModularForm.smul_slash, map_intCast]

end WeightOneAverage

open WeightOneAverage

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro K hK h3 p hp hpK f hf
  letI : NeZero K := ⟨hK.ne'⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have ht := WeightOneAverage.transform h3 hpK (f : ℍ → ℂ) hf
  let g : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1 := {
    toFun := average p f
    slash_action_eq' := by
      rintro _ ⟨A, hA, rfl⟩
      have h1 : (A 1 1 : ZMod K) = ((1 : ℤ) : ZMod K) := by
        simpa only [Int.cast_one] using ((Gamma1_mem K A).mp hA).2.1
      have hs : WeightOneAverage.sign (A 1 1) = 1 :=
        (sign_eq h3 h1).trans (by decide)
      have h := ht A (Gamma1_in_Gamma0 K hA)
      rw [hs, Int.cast_one, one_smul] at h
      exact h
    holo' := MDifferentiable.sum (t := (Finset.univ : Finset (ZMod p)))
      (fun i _ => (CuspFormClass.holo f).slash 1 (rep ℝ i))
    zero_at_cusps' hc := cuspidal f hc
  }
  exact ⟨g, ht, fun τ => average_apply f τ⟩

end
