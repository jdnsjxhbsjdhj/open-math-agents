import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c5324b196306fdeb428b13551b30df65ba7917c/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H1.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c5324b196306fdeb428b13551b30df65ba7917c/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H3.R1.H1.R1.H1.lean

/-!
# Deligne–Serre mod-3 lifting for weight-2 cusp forms on `Γ₀(K)`

Proves `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3`.

We combine:
1. Finite-dimensionality of `CuspForm (Γ₀(K)) 2` over `ℂ`;
2. Stability and `q`-expansion action of the weight-2 Hecke operators `T_p` (`p ∤ K`) on
   `CuspForm (Γ₀(K)) 2`, yielding commutativity of `{T_p : p ∤ K}`;
3. Pure commutative algebra on the finite-dimensional commutative `ℂ`-algebra
   `𝕋_ℂ = ℂ[T_p : p ∤ K] ⊆ End_ℂ(S₂(Γ₀(K)))`: the mod-`I` eigenform `h` gives a prime ideal
   `𝔭₀ ⊂ 𝕋 = ℤ[T_p]` containing `3` and `T_p - a p` (`p ∤ S`). Since `𝕋_ℂ` is finite-dimensional
   over `ℂ`, it has finitely many maximal ideals whose product is nilpotent, so some maximal ideal
   `𝔮` pulls back inside `𝔭₀`, yielding a `ℂ`-character `χ : 𝕋_ℂ →ₐ[ℂ] ℂ`, a subring `R₀ ⊆ ℂ`
   with maximal ideal `I₀` containing `3` and `χ(T_p) - a p`, and a nonzero simultaneous
   eigenform `g ∈ S₂(Γ₀(K))`.
-/

namespace DeligneSerreMod3Lifting

open Complex Real UpperHalfPlane CongruenceSubgroup Matrix Matrix.SpecialLinearGroup
open scoped Classical MatrixGroups UpperHalfPlane ModularForm

noncomputable section

/-! ## Section 1: Finite-dimensionality of `CuspForm Γ k` -/

private theorem detects_level_one (k : ℤ) :
    ∃ S : Finset ℍ, ∀ f : ModularForm 𝒮ℒ k, (∀ z ∈ S, f z = 0) → f = 0 := by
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

/-! ## Section 2: Good-prime weight-2 Hecke operators `T_p` on `CuspForm (Γ₀(K)) 2` -/

abbrev G (N : ℕ) := (Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)

namespace HeckeOp

section Up

variable {p N : ℕ} [NeZero p]

def Dq (i : Fin p) : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, (i.val : ℚ); 0, (p : ℚ)]
    (by simp [Matrix.det_fin_two, NeZero.ne p])

def D (i : Fin p) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.map (Rat.castHom ℝ) (Dq i)

lemma matrixD (i : Fin p) : (D i).val = !![1, (i.val : ℝ); 0, (p : ℝ)] := by
  ext a b
  rw [D, GeneralLinearGroup.map_apply]
  change Rat.castHom ℝ (!![1, (i.val : ℚ); 0, (p : ℚ)] a b) = _
  fin_cases a <;> fin_cases b <;> simp

lemma detD (i : Fin p) : ((D i).det.val : ℝ) = (p : ℝ) := by
  change (D i).val.det = _
  rw [matrixD]
  simp [Matrix.det_fin_two]

lemma actD (i : Fin p) (z : ℍ) : ((D i • z : ℍ) : ℂ) = ((z : ℂ) + i.val) / p := by
  have hd : 0 < (D i).det.val := by rw [detD]; exact_mod_cast NeZero.pos p
  rw [coe_smul_of_det_pos hd]
  simp [num, denom, matrixD]

lemma slashD (f : ℍ → ℂ) (i : Fin p) (z : ℍ) :
    (f ∣[(2 : ℤ)] D i) z = f (D i • z) / p := by
  have hd : 0 < (D i).det.val := by rw [detD]; exact_mod_cast NeZero.pos p
  rw [ModularForm.slash_def]
  simp [σ, denom, matrixD, Nat.cast_pos, NeZero.pos p]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp

def U (p : ℕ) [NeZero p] (f : ℍ → ℂ) : ℍ → ℂ := ∑ i : Fin p, f ∣[(2 : ℤ)] D i

lemma zero [NeZero N] (f : CuspForm (G N) 2) {c : OnePoint ℝ} (hc : IsCusp c (G N)) :
    c.IsZeroAt (U p f) 2 := by
  have aux (i : Fin p) : c.IsZeroAt ((f : ℍ → ℂ) ∣[(2 : ℤ)] D i) 2 := by
    apply OnePoint.IsZeroAt.smul_iff.mp
    apply CuspFormClass.zero_at_cusps
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc ⊢
    obtain ⟨x, rfl⟩ := hc
    exact ⟨Dq i • x, OnePoint.map_smul (Rat.castHom ℝ) (Dq i) x⟩
  unfold U
  induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact CuspFormClass.zero_at_cusps (0 : CuspForm (G N) 2) hc
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (aux i).add ih

lemma permute (A : SL(2, ℤ)) (hA : A ∈ Gamma0 N) (hpN : p ∣ N) :
    ∃ e : Fin p → Fin p, Function.Bijective e ∧ ∀ i,
      ∃ B ∈ G N, D i * Matrix.SpecialLinearGroup.mapGL ℝ A = B * D (e i) := by
  let a : ℤ := A 0 0
  let b : ℤ := A 0 1
  let c : ℤ := A 1 0
  let d : ℤ := A 1 1
  have hd : a * d - b * c = 1 := by
    simpa only [Matrix.det_fin_two] using A.det_coe
  have hc : (c : ZMod N) = 0 := Gamma0_mem.mp hA
  have hc' : (c : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mpr <|
      dvd_trans (by exact_mod_cast hpN : (p : ℤ) ∣ (N : ℤ))
        ((ZMod.intCast_zmod_eq_zero_iff_dvd c N).mp hc)
  have had : (a : ZMod p) * d = 1 := by
    have h := congrArg (fun x : ℤ => (x : ZMod p)) hd
    simpa [hc'] using h
  let e : Fin p → Fin p := fun i =>
    ⟨(((b : ZMod p) + i.val * d) * d).val, ZMod.val_lt _⟩
  have he (i : Fin p) : ((e i).val : ZMod p) = ((b : ZMod p) + i.val * d) * d :=
    ZMod.natCast_zmod_val _
  have hrel (i : Fin p) : (a : ZMod p) * (e i).val = b + (i.val : ZMod p) * d := by
    rw [he, mul_left_comm, had, mul_one]
  refine ⟨e, Finite.injective_iff_bijective.mp ?_, ?_⟩
  · intro i j hij
    have h := hrel i
    rw [hij, hrel j] at h
    have h' := congrArg (fun x : ZMod p => (a : ZMod p) * x) (add_left_cancel h)
    have heq : (j.val : ZMod p) = i.val := by
      rwa [mul_left_comm, had, mul_one, mul_left_comm, had, mul_one] at h'
    exact Fin.val_injective (Nat.ModEq.eq_of_lt_of_lt
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp heq.symm) i.isLt j.isLt)
  · intro i
    let x : ℤ := i.val
    let y : ℤ := (e i).val
    have divis : (p : ℤ) ∣ b + x * d - (a + x * c) * y := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [x, y, hc', hrel]
    obtain ⟨t, ht⟩ := divis
    let B : SL(2, ℤ) := ⟨!![a + x * c, t; (p : ℤ) * c, d - c * y], by
      simp [Matrix.det_fin_two]
      linear_combination hd + c * ht⟩
    have hB : B ∈ Gamma0 N := by
      rw [Gamma0_mem]
      change (((p : ℤ) * c : ℤ) : ZMod N) = 0
      simp [hc]
    refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
    have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
    dsimp [x, y, a, b, c, d] at ht'
    push_cast at ht'
    apply GeneralLinearGroup.ext
    intro r s
    simp only [GeneralLinearGroup.coe_mul, matrixD, Matrix.mul_apply, Fin.sum_univ_two]
    have cast (C : SL(2, ℤ)) (u v : Fin 2) :
        (Matrix.SpecialLinearGroup.mapGL ℝ C).val u v = (C u v : ℝ) := rfl
    simp only [cast]
    fin_cases r <;> fin_cases s <;> simp [B, a, c, d, x, y] <;>
      first | ring1 | linear_combination ht'

lemma invariant_up (f : CuspForm (G N) 2) (hpN : p ∣ N) (γ : GL (Fin 2) ℝ) (hγ : γ ∈ G N) :
    (U p f) ∣[(2 : ℤ)] γ = U p f := by
  obtain ⟨A, hA, rfl⟩ := hγ
  obtain ⟨e, he, h⟩ := permute A hA hpN
  unfold U
  rw [SlashAction.sum_slash]
  apply Finset.sum_bijective e he (by simp)
  intro i _
  obtain ⟨B, hB, hAB⟩ := h i
  rw [← SlashAction.slash_mul, hAB, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f B hB]

def up [NeZero N] (f : CuspForm (G N) 2) (hpN : p ∣ N) : CuspForm (G N) 2 where
  toFun := U p f
  slash_action_eq' := invariant_up f hpN
  holo' := MDifferentiable.sum (t := (Finset.univ : Finset (Fin p)))
    (fun i _ => (CuspFormClass.holo f).slash 2 (D i))
  zero_at_cusps' hc := zero f hc

open Function.Periodic in
lemma q_act (i : Fin p) (z : ℍ) :
    qParam 1 ((D i • z : ℍ) : ℂ) = qParam 1 ((z : ℂ) / p) *
      Complex.exp (2 * Real.pi * Complex.I / p) ^ i.val := by
  rw [← Complex.exp_nat_mul]
  simp only [qParam, actD, Complex.ofReal_one, div_one, ← Complex.exp_add]
  congr 1
  ring

open Function.Periodic in
lemma q_pow (z : ℍ) : qParam 1 ((z : ℂ) / p) ^ p = qParam 1 z := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  field_simp

open Function.Periodic in
lemma sum_q (z : ℍ) (m : ℕ) (a : ℂ) :
    (∑ i : Fin p, a * qParam 1 ((D i • z : ℍ) : ℂ) ^ m / p) =
      if p ∣ m then a * qParam 1 ((z : ℂ) / p) ^ m else 0 := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  have pow (i : Fin p) : qParam 1 ((D i • z : ℍ) : ℂ) ^ m =
      qParam 1 ((z : ℂ) / p) ^ m * (ζ ^ m) ^ i.val := by
    rw [q_act, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  simp_rw [pow, ← mul_assoc]
  rw [← Finset.sum_div, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => (ζ ^ m) ^ i)]
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd m).mpr h]
    simp
  · rw [geom_sum_eq (mt (hζ.pow_eq_one_iff_dvd m).mp h), ← pow_mul, Nat.mul_comm, pow_mul,
      hζ.pow_eq_one]
    simp

open Function.Periodic in
lemma up_coeff [NeZero N] (f : CuspForm (G N) 2) (hpN : p ∣ N) (n : ℕ) :
    (qExpansion 1 (up f hpN)).coeff n = (qExpansion 1 f).coeff (p * n) := by
  have period : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  symm
  apply ModularFormClass.qExpansion_coeff_unique (c := fun n => (qExpansion 1 f).coeff (p * n))
    (f := up f hpN) (by norm_num : (0 : ℝ) < 1) period _ n
  intro z
  have S := hasSum_sum (s := Finset.univ) (fun (i : Fin p) _ =>
    (ModularForm.hasSum_qExpansion f (by norm_num : (0 : ℝ) < 1) period (D i • z)).div_const (p : ℂ))
  simp_rw [sum_q] at S
  have hi : Function.Injective (fun m : ℕ => p * m) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (NeZero.pos p) h
  have S' := (hi.hasSum_iff (f := fun m : ℕ => if p ∣ m then
    (qExpansion 1 f).coeff m * qParam 1 ((z : ℂ) / p) ^ m else 0)
    (by intro m hm; exact if_neg (fun h => hm (by obtain ⟨k, rfl⟩ := h; exact ⟨k, rfl⟩)))).mpr S
  change HasSum _ ((U p f) z)
  simp only [U, Finset.sum_apply, slashD]
  simpa only [Function.comp_def, dvd_mul_right, if_true, pow_mul, q_pow, smul_eq_mul] using S'

end Up

section GoodCosets

variable {p N : ℕ} [NeZero p]

def E (p : ℕ) [NeZero p] : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, 1]
    (by simp [Matrix.det_fin_two, NeZero.ne p])

lemma matrixE (p : ℕ) [NeZero p] : (E p).val = !![(p : ℝ), 0; 0, 1] := rfl

def Dext : Option (Fin p) → GL (Fin 2) ℝ
  | some i => D i
  | none => E p

private def slope [Fact p.Prime] (x y : ZMod p) : Option (Fin p) :=
  if x = 0 then none else some ⟨(y / x).val, ZMod.val_lt _⟩

private lemma slope_none [Fact p.Prime] {x y : ZMod p} (h : slope x y = none) : x = 0 := by
  by_contra hn
  simp [slope, hn] at h

private lemma slope_some [Fact p.Prime] {x y : ZMod p} {j : Fin p} (h : slope x y = some j) :
    y = x * j.val := by
  by_cases hn : x = 0
  · simp [slope, hn] at h
  · simp only [slope, if_neg hn, Option.some.injEq] at h
    subst j
    rw [ZMod.natCast_zmod_val]
    field_simp

private lemma cross [Fact p.Prime] {x y z w : ZMod p} (h : slope x y = slope z w) :
    x * w - y * z = 0 := by
  cases hj : slope z w with
  | none => rw [slope_none (h.trans hj), slope_none hj]; ring
  | some j => rw [slope_some (h.trans hj), slope_some hj]; ring

private lemma slope_inj [Fact p.Prime] (a b c d : ZMod p) (hd : a * d - b * c = 1) :
    Function.Injective (fun i : Option (Fin p) => match i with
      | none => slope c d
      | some k => slope (a + (k.val : ZMod p) * c) (b + (k.val : ZMod p) * d)) := by
  have neq (i : Fin p) :
      slope (a + (i.val : ZMod p) * c) (b + (i.val : ZMod p) * d) ≠ slope c d := by
    intro h
    have h' := cross h
    have : (1 : ZMod p) = 0 := by linear_combination h' - hd
    exact one_ne_zero this
  intro i j
  cases i <;> cases j
  · simp
  · intro h; exact (neq _ h.symm).elim
  · intro h; exact (neq _ h).elim
  · rename_i i j
    change slope (a + (i.val : ZMod p) * c) (b + (i.val : ZMod p) * d) =
      slope (a + (j.val : ZMod p) * c) (b + (j.val : ZMod p) * d) → _
    intro h
    have h' := cross h
    have eq : (i.val : ZMod p) = j.val := by
      linear_combination ((j.val : ZMod p) - i.val) * hd - h'
    exact congrArg some (Fin.val_injective (Nat.ModEq.eq_of_lt_of_lt
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq) i.isLt j.isLt))

theorem permute_good (A : SL(2, ℤ)) (hA : A ∈ Gamma0 N) (hp : p.Prime) (hpN : ¬ p ∣ N) :
    ∃ e : Option (Fin p) → Option (Fin p), Function.Bijective e ∧ ∀ i,
      ∃ B ∈ G N, Dext i * Matrix.SpecialLinearGroup.mapGL ℝ A = B * Dext (e i) := by
  let : Fact p.Prime := ⟨hp⟩
  let a : ℤ := A 0 0
  let b : ℤ := A 0 1
  let c : ℤ := A 1 0
  let d : ℤ := A 1 1
  have hd : a * d - b * c = 1 := by
    simpa only [Matrix.det_fin_two] using A.det_coe
  have hc : (c : ZMod N) = 0 := Gamma0_mem.mp hA
  let e : Option (Fin p) → Option (Fin p) := fun i => match i with
    | none => slope (c : ZMod p) d
    | some k => slope ((a : ZMod p) + (k.val : ZMod p) * c) (b + (k.val : ZMod p) * d)
  have detp : (a : ZMod p) * d - b * c = 1 := by
    simpa using congrArg (fun z : ℤ => (z : ZMod p)) hd
  have cast (C : SL(2, ℤ)) (u v : Fin 2) :
      (Matrix.SpecialLinearGroup.mapGL ℝ C).val u v = (C u v : ℝ) := rfl
  refine ⟨e, Finite.injective_iff_bijective.mp (slope_inj (p := p) a b c d detp), ?_⟩
  intro i
  cases hi : e i with
  | none =>
    cases i with
    | none =>
      change slope (c : ZMod p) d = none at hi
      obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp (slope_none hi)
      have tn : (N : ℤ) ∣ t := by
        have hcop : IsCoprime (N : ℤ) (p : ℤ) :=
          (hp.coprime_iff_not_dvd.mpr hpN).symm.isCoprime
        apply hcop.dvd_of_dvd_mul_left
        rw [← ht]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd c N).mp hc
      let B : SL(2, ℤ) := ⟨!![a, p * b; t, d], by
        simp [Matrix.det_fin_two]
        linear_combination hd + b * ht⟩
      have hB : B ∈ Gamma0 N := by
        apply Gamma0_mem.mpr
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd t N).mpr tn
      refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
      have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
      dsimp [c] at ht'
      push_cast at ht'
      apply GeneralLinearGroup.ext
      intro r s
      simp only [GeneralLinearGroup.coe_mul, Dext, matrixE, Matrix.mul_apply, Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [B, a, b, d] <;> first | ring1 | linear_combination ht'
    | some i =>
      let x : ℤ := i.val
      change slope ((a : ZMod p) + (i.val : ZMod p) * (c : ZMod p))
        ((b : ZMod p) + (i.val : ZMod p) * (d : ZMod p)) = none at hi
      have divis : (p : ℤ) ∣ a + x * c := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [x] using slope_none hi
      obtain ⟨t, ht⟩ := divis
      let B : SL(2, ℤ) := ⟨!![t, b + x * d; c, p * d], by
        simp [Matrix.det_fin_two]
        linear_combination hd - d * ht⟩
      have hB : B ∈ Gamma0 N := Gamma0_mem.mpr hc
      refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
      have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
      dsimp [x, a, c] at ht'
      push_cast at ht'
      apply GeneralLinearGroup.ext
      intro r s
      simp only [GeneralLinearGroup.coe_mul, Dext, matrixE, matrixD, Matrix.mul_apply,
        Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [B, b, c, d, x] <;> first | ring1 | linear_combination ht'
  | some j =>
    let y : ℤ := j.val
    cases i with
    | none =>
      change slope (c : ZMod p) d = some j at hi
      have divis : (p : ℤ) ∣ d - c * y := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [y] using sub_eq_zero.mpr (slope_some hi)
      obtain ⟨t, ht⟩ := divis
      let B : SL(2, ℤ) := ⟨!![p * a, b - a * y; c, t], by
        simp [Matrix.det_fin_two]
        linear_combination hd - a * ht⟩
      have hB : B ∈ Gamma0 N := Gamma0_mem.mpr hc
      refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
      have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
      dsimp [y, d, c] at ht'
      push_cast at ht'
      apply GeneralLinearGroup.ext
      intro r s
      simp only [GeneralLinearGroup.coe_mul, Dext, matrixE, matrixD, Matrix.mul_apply,
        Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [B, a, b, c, y] <;> first | ring1 | linear_combination ht'
    | some i =>
      let x : ℤ := i.val
      change slope ((a : ZMod p) + (i.val : ZMod p) * (c : ZMod p))
        ((b : ZMod p) + (i.val : ZMod p) * (d : ZMod p)) = some j at hi
      have divis : (p : ℤ) ∣ b + x * d - (a + x * c) * y := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [x, y] using sub_eq_zero.mpr (slope_some hi)
      obtain ⟨t, ht⟩ := divis
      let B : SL(2, ℤ) := ⟨!![a + x * c, t; (p : ℤ) * c, d - c * y], by
        simp [Matrix.det_fin_two]
        linear_combination hd + c * ht⟩
      have hB : B ∈ Gamma0 N := by
        rw [Gamma0_mem]
        change (((p : ℤ) * c : ℤ) : ZMod N) = 0
        simp [hc]
      refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
      have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
      dsimp [x, y, a, b, c, d] at ht'
      push_cast at ht'
      apply GeneralLinearGroup.ext
      intro r s
      simp only [GeneralLinearGroup.coe_mul, Dext, matrixD, Matrix.mul_apply, Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [B, a, c, d, x, y] <;>
        first | ring1 | linear_combination ht'

end GoodCosets

section GoodHecke

variable {N p : ℕ} [NeZero N] [NeZero p]

def Vq (p : ℕ) [NeZero p] : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![(p : ℚ), 0; 0, 1]
    (by simp [Matrix.det_fin_two, NeZero.ne p])

def V (p : ℕ) [NeZero p] : GL (Fin 2) ℝ :=
  GeneralLinearGroup.map (Rat.castHom ℝ) (Vq p)

lemma matrixV (p : ℕ) [NeZero p] : (V p).val = !![(p : ℝ), 0; 0, 1] := by
  ext a b
  rw [V, GeneralLinearGroup.map_apply]
  change Rat.castHom ℝ (!![(p : ℚ), 0; 0, 1] a b) = _
  fin_cases a <;> fin_cases b <;> simp

lemma detV (p : ℕ) [NeZero p] : ((V p).det.val : ℝ) = (p : ℝ) := by
  change (V p).val.det = _
  rw [matrixV]
  simp [Matrix.det_fin_two]

lemma actV (p : ℕ) [NeZero p] (z : ℍ) : ((V p • z : ℍ) : ℂ) = p * (z : ℂ) := by
  have hd : 0 < (V p).det.val := by rw [detV]; exact_mod_cast NeZero.pos p
  rw [coe_smul_of_det_pos hd]
  simp [num, denom, matrixV]

lemma slashV (p : ℕ) [NeZero p] (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[(2 : ℤ)] V p) z = f (V p • z) * p := by
  have hd : 0 < (V p).det.val := by rw [detV]; exact_mod_cast NeZero.pos p
  rw [ModularForm.slash_def]
  simp [σ, denom, matrixV, Nat.cast_pos, NeZero.pos p]

omit [NeZero N] in
lemma conjV (A : SL(2, ℤ)) (hA : A ∈ Gamma0 (p * N)) :
    ∃ B ∈ G N, V p * Matrix.SpecialLinearGroup.mapGL ℝ A = B * V p := by
  let a : ℤ := A 0 0
  let b : ℤ := A 0 1
  let c : ℤ := A 1 0
  let d : ℤ := A 1 1
  have hd : a * d - b * c = 1 := by
    simpa only [Matrix.det_fin_two] using A.det_coe
  have hc : (c : ZMod (p * N)) = 0 := Gamma0_mem.mp hA
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c (p * N)).mp hc
  push_cast at ht
  let B : SL(2, ℤ) := ⟨!![a, p * b; N * t, d], by
    simp [Matrix.det_fin_two]
    rw [ht] at hd
    linear_combination hd⟩
  have hB : B ∈ Gamma0 N := by
    rw [Gamma0_mem]
    change (((N : ℤ) * t : ℤ) : ZMod N) = 0
    simp
  refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
  have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
  dsimp [c] at ht'
  push_cast at ht'
  apply GeneralLinearGroup.ext
  intro r s
  simp only [GeneralLinearGroup.coe_mul, matrixV, Matrix.mul_apply, Fin.sum_univ_two]
  have cast (C : SL(2, ℤ)) (u v : Fin 2) :
      (Matrix.SpecialLinearGroup.mapGL ℝ C).val u v = (C u v : ℝ) := rfl
  simp only [cast]
  fin_cases r <;> fin_cases s <;> simp [B, a, b, d, ht'] <;> ring

def old (p : ℕ) [NeZero p] (f : CuspForm (G N) 2) : CuspForm (G (p * N)) 2 where
  toFun := f
  slash_action_eq' := by
    rintro _ ⟨A, hA, rfl⟩
    apply SlashInvariantFormClass.slash_action_eq f
    refine ⟨A, Gamma0_mem.mpr ?_, rfl⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr
      ((show (N : ℤ) ∣ ((p * N : ℕ) : ℤ) by simp).trans
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ (p * N)).mp (Gamma0_mem.mp hA)))
  holo' := CuspFormClass.holo f
  zero_at_cusps' := by
    intro c hc
    apply CuspFormClass.zero_at_cusps
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
    exact hc

def shifted (p : ℕ) [NeZero p] (f : CuspForm (G N) 2) : CuspForm (G (p * N)) 2 where
  toFun := (f : ℍ → ℂ) ∣[(2 : ℤ)] V p
  slash_action_eq' := by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨B, hB, e⟩ := conjV A hA
    rw [← SlashAction.slash_mul, e, SlashAction.slash_mul,
      SlashInvariantFormClass.slash_action_eq f B hB]
  holo' := (CuspFormClass.holo f).slash 2 (V p)
  zero_at_cusps' := by
    intro c hc
    apply OnePoint.IsZeroAt.smul_iff.mp
    apply CuspFormClass.zero_at_cusps
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc ⊢
    obtain ⟨x, rfl⟩ := hc
    exact ⟨Vq p • x, OnePoint.map_smul (Rat.castHom ℝ) (Vq p) x⟩

open Function.Periodic in
lemma shifted_coeff (p : ℕ) [NeZero p] (f : CuspForm (G N) 2) (m : ℕ) :
    (qExpansion 1 (shifted p f)).coeff m =
    if p ∣ m then (qExpansion 1 f).coeff (m / p) * p else 0 := by
  have period : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  have period' : (1 : ℝ) ∈ (G (p * N)).strictPeriods := by simp [G]
  symm
  apply ModularFormClass.qExpansion_coeff_unique
    (c := fun n => if p ∣ n then (qExpansion 1 f).coeff (n / p) * p else 0)
    (f := shifted p f) (by norm_num : (0 : ℝ) < 1) period' _ m
  intro z
  have hi : Function.Injective (fun n : ℕ => p * n) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (NeZero.pos p) h
  apply (hi.hasSum_iff (by
    intro n hn
    have h : ¬ p ∣ n := fun h => hn (by obtain ⟨k, rfl⟩ := h; exact ⟨k, rfl⟩)
    simp [h])).mp
  have hq : qParam 1 ((V p • z : ℍ) : ℂ) = qParam 1 z ^ p := by
    simp only [qParam, actV, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
    congr 1
    ring
  change HasSum _ (((f : ℍ → ℂ) ∣[(2 : ℤ)] V p) z)
  rw [slashV]
  simpa only [Function.comp_def, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ (NeZero.pos p),
    pow_mul, hq, smul_eq_mul, mul_right_comm _ (p : ℂ)] using
      (ModularForm.hasSum_qExpansion f (by norm_num : (0 : ℝ) < 1) period (V p • z)).mul_right (p : ℂ)

lemma E_eq_V (p : ℕ) [NeZero p] : E p = V p := by
  apply GeneralLinearGroup.ext
  intro i j
  rw [matrixE, matrixV]

def slashSum (p : ℕ) [NeZero p] (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ i : Option (Fin p), f ∣[(2 : ℤ)] Dext i

omit [NeZero N] in
lemma invariant_good (f : CuspForm (G N) 2) (hp : p.Prime) (hpN : ¬ p ∣ N)
    (γ : GL (Fin 2) ℝ) (hγ : γ ∈ G N) :
    (slashSum p f) ∣[(2 : ℤ)] γ = slashSum p f := by
  obtain ⟨A, hA, rfl⟩ := hγ
  obtain ⟨e, he, h⟩ := permute_good A hA hp hpN
  unfold slashSum
  rw [SlashAction.sum_slash]
  apply Finset.sum_bijective e he (by simp)
  intro i _
  obtain ⟨B, hB, hAB⟩ := h i
  rw [← SlashAction.slash_mul, hAB, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f B hB]

def raised (p : ℕ) [NeZero p] (f : CuspForm (G N) 2) : CuspForm (G (p * N)) 2 :=
  shifted p f + up (old p f) (dvd_mul_right p N)

lemma action (p : ℕ) [NeZero p] (f : CuspForm (G N) 2) :
    (raised p f : ℍ → ℂ) = slashSum p f := by
  unfold slashSum
  rw [Fintype.sum_option]
  simp only [Dext, E_eq_V]
  rfl

def hecke (f : CuspForm (G N) 2) (hp : p.Prime) (hpN : ¬ p ∣ N) : CuspForm (G N) 2 where
  toFun := raised p f
  slash_action_eq' := by
    intro γ hγ
    rw [action]
    exact invariant_good f hp hpN γ hγ
  holo' := CuspFormClass.holo (raised p f)
  zero_at_cusps' := by
    intro c hc
    apply CuspFormClass.zero_at_cusps (raised p f)
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
    exact hc

lemma hecke_apply (f : CuspForm (G N) 2) (hp : p.Prime) (hpN : ¬ p ∣ N) (τ : ℍ) :
    hecke f hp hpN τ =
      (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) := by
  have h1 : (hecke f hp hpN : ℍ → ℂ) τ = ((f : ℍ → ℂ) ∣[(2 : ℤ)] V p) τ +
      ∑ i : Fin p, ((f : ℍ → ℂ) ∣[(2 : ℤ)] D i) τ := by
    change (raised p f : ℍ → ℂ) τ = _
    rw [action, slashSum, Finset.sum_apply, Fintype.sum_option]
    simp [Dext, E_eq_V]
  rw [h1, slashV]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hV_eq : V p • τ = ofComplex ((p : ℂ) * (τ : ℂ)) := by
    apply UpperHalfPlane.ext
    have him : 0 < ((p : ℂ) * (τ : ℂ)).im := by
      rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
      exact mul_pos hp_pos τ.im_pos
    rw [actV, ofComplex_apply_of_im_pos him]
  have hD_eq : ∀ i : Fin p, D i • τ = ofComplex (((τ : ℂ) + (i.val : ℂ)) / (p : ℂ)) := by
    intro i
    apply UpperHalfPlane.ext
    have him : 0 < (((τ : ℂ) + (i.val : ℂ)) / (p : ℂ)).im := by
      rw [div_eq_mul_inv, Complex.mul_im]
      have hinv_im : ((p : ℂ)⁻¹).im = 0 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
      have hinv_re : ((p : ℂ)⁻¹).re = (p : ℝ)⁻¹ := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
      rw [hinv_im, hinv_re, mul_zero, zero_add, Complex.add_im, Complex.natCast_im, add_zero]
      exact mul_pos τ.im_pos (inv_pos.mpr hp_pos)
    rw [actD, ofComplex_apply_of_im_pos him]
  rw [hV_eq, mul_comm (f _)]
  congr 1
  simp_rw [slashD, hD_eq]
  rw [← Finset.sum_div, div_eq_inv_mul]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun j => f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) p

lemma hecke_coeff (f : CuspForm (G N) 2) (hp : p.Prime) (hpN : ¬ p ∣ N) (n : ℕ) :
    (qExpansion 1 (hecke f hp hpN)).coeff n = (qExpansion 1 f).coeff (p * n) +
      if p ∣ n then (p : ℂ) * (qExpansion 1 f).coeff (n / p) else 0 := by
  have period : (1 : ℝ) ∈ (G (p * N)).strictPeriods := by simp [G]
  change (qExpansion 1 (raised p f)).coeff n = _
  rw [raised, FunLike.coe_add, ModularForm.qExpansion_add one_pos period, map_add,
    shifted_coeff, up_coeff]
  rw [add_comm, mul_comm _ (p : ℂ)]
  rfl

def heckeLin (hp : p.Prime) (hpN : ¬ p ∣ N) : Module.End ℂ (CuspForm (G N) 2) where
  toFun f := hecke f hp hpN
  map_add' f g := by
    ext τ
    simp only [CuspForm.coe_add, Pi.add_apply, hecke_apply]
    rw [Finset.sum_add_distrib]
    ring
  map_smul' c f := by
    ext τ
    simp only [CuspForm.coe_smul, Pi.smul_apply, smul_eq_mul, hecke_apply, RingHom.id_apply]
    rw [← Finset.mul_sum]
    ring

end GoodHecke

private lemma cuspForm_ext_qExpansion {N : ℕ} [NeZero N] (f g : CuspForm (G N) 2)
    (h : ∀ n : ℕ, (qExpansion 1 f).coeff n = (qExpansion 1 g).coeff n) : f = g := by
  have period : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  have hq0 : qExpansion 1 (ModularFormClass.modularForm (f - g)) = 0 := by
    ext n
    change (qExpansion 1 (⇑f - ⇑g)).coeff n = 0
    rw [ModularForm.qExpansion_sub one_pos period f g, map_sub, h n, sub_self]
  have hmod0 : ModularFormClass.modularForm (f - g) = 0 :=
    (ModularForm.qExpansion_eq_zero_iff one_pos period _).mp hq0
  apply sub_eq_zero.mp
  ext z
  exact DFunLike.congr_fun hmod0 z

private lemma heckeLin_comm {K p q : ℕ} [NeZero K]
    (hp : p.Prime) (hpK : ¬ p ∣ K) (hq : q.Prime) (hqK : ¬ q ∣ K) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : NeZero q := ⟨hq.ne_zero⟩
    heckeLin (N := K) hp hpK * heckeLin (N := K) hq hqK =
      heckeLin (N := K) hq hqK * heckeLin (N := K) hp hpK := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero q := ⟨hq.ne_zero⟩
  apply LinearMap.ext
  intro f
  apply cuspForm_ext_qExpansion
  intro n
  by_cases hpq : p = q
  · subst hpq; rfl
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hq_pn : q ∣ p * n ↔ q ∣ n := hcop.symm.dvd_mul_left
  have hp_qn : p ∣ q * n ↔ p ∣ n := hcop.dvd_mul_left
  change (qExpansion 1 (hecke (hecke f hq hqK) hp hpK)).coeff n =
    (qExpansion 1 (hecke (hecke f hp hpK) hq hqK)).coeff n
  simp only [hecke_coeff, hq_pn, hp_qn]
  by_cases hpn : p ∣ n <;> by_cases hqn : q ∣ n
  · have hq_np : q ∣ n / p := by
      have : q ∣ p * (n / p) := by rwa [Nat.mul_div_cancel' hpn]
      exact hcop.symm.dvd_mul_left.mp this
    have hp_nq : p ∣ n / q := by
      have : p ∣ q * (n / q) := by rwa [Nat.mul_div_cancel' hqn]
      exact hcop.dvd_mul_left.mp this
    have hmul : q * (p * n) = p * (q * n) := by ring
    have hdiv1 : p * n / q = p * (n / q) := Nat.mul_div_assoc p hqn
    have hdiv2 : q * n / p = q * (n / p) := Nat.mul_div_assoc q hpn
    have hdiv3 : n / p / q = n / q / p := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
    simp only [hpn, hqn, hq_np, hp_nq, ↓reduceIte, hmul, hdiv1, hdiv2, hdiv3]
    ring
  · have hq_np : ¬ q ∣ n / p := by
      intro hd
      exact hqn (Nat.dvd_trans hd (Nat.div_dvd_of_dvd hpn))
    have hdiv2 : q * n / p = q * (n / p) := Nat.mul_div_assoc q hpn
    have hmul : q * (p * n) = p * (q * n) := by ring
    simp only [hpn, hqn, hq_np, ↓reduceIte, hmul, hdiv2]
    ring
  · have hp_nq : ¬ p ∣ n / q := by
      intro hd
      exact hpn (Nat.dvd_trans hd (Nat.div_dvd_of_dvd hqn))
    have hdiv1 : p * n / q = p * (n / q) := Nat.mul_div_assoc p hqn
    have hmul : q * (p * n) = p * (q * n) := by ring
    simp only [hpn, hqn, hp_nq, ↓reduceIte, hmul, hdiv1]
    ring
  · have hmul : q * (p * n) = p * (q * n) := by ring
    simp only [hpn, hqn, ↓reduceIte, hmul]

end HeckeOp

/-! ## Section 3: Pure Commutative Algebra Lifting for Finite-Dimensional `ℂ`-Algebras -/

section CommAlg

variable {B : Type*} [CommRing B] [Algebra ℂ B] [FiniteDimensional ℂ B]

private lemma isMaximal_of_isPrime_fd {𝔮 : Ideal B} (h𝔮 : 𝔮.IsPrime) : 𝔮.IsMaximal := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  haveI : IsDomain (B ⧸ 𝔮) := Ideal.Quotient.isDomain 𝔮
  haveI : FiniteDimensional ℂ (B ⧸ 𝔮) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ ℂ 𝔮).toLinearMap Ideal.Quotient.mk_surjective
  refine ⟨exists_pair_ne (B ⧸ 𝔮), mul_comm, fun {x} hx => ?_⟩
  let L : (B ⧸ 𝔮) →ₗ[ℂ] (B ⧸ 𝔮) := LinearMap.mulLeft ℂ x
  have hinj : Function.Injective L := fun a b hab =>
    mul_left_cancel₀ hx (by simpa [L] using hab)
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨y, hy⟩ := hsurj 1
  exact ⟨y, by simpa [L, mul_comm] using hy⟩

private lemma finite_maximalIdeals_fd : Set.Finite { 𝔮 : Ideal B | 𝔮.IsMaximal } := by
  by_contra hinf
  obtain ⟨s, hs_sub, hs_card⟩ :=
    Set.Infinite.exists_subset_card_eq hinf (Module.finrank ℂ B + 1)
  have hcop : Pairwise fun i j : s => IsCoprime i.1 j.1 := by
    intro i j hij
    have hi : i.1.IsMaximal := hs_sub i.2
    have hj : j.1.IsMaximal := hs_sub j.2
    have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    exact Ideal.isCoprime_iff_sup_eq.mpr (hi.coprime_of_ne hj hne)
  let e := Ideal.quotientInfRingEquivPiQuotient (fun i : s => i.1) hcop
  let f : B →ₗ[ℂ] ∀ i : s, B ⧸ i.1 := {
    toFun := fun b i => Ideal.Quotient.mk i.1 b
    map_add' := fun _ _ => by ext; simp
    map_smul' := fun c b => by
      ext i
      exact map_smul (Ideal.Quotient.mkₐ ℂ i.1) c b }
  have hf_surj : Function.Surjective f := by
    intro y
    obtain ⟨q, hq⟩ := e.surjective y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨b, ?_⟩
    ext i
    exact congrFun hq i
  have hle : Module.finrank ℂ (∀ i : s, B ⧸ i.1) ≤ Module.finrank ℂ B :=
    LinearMap.finrank_le_finrank_of_surjective hf_surj
  have hpi : Module.finrank ℂ (∀ i : s, B ⧸ i.1) = ∑ i : s, Module.finrank ℂ (B ⧸ i.1) :=
    Module.finrank_pi_fintype ℂ
  have hge : s.card ≤ ∑ i : s, Module.finrank ℂ (B ⧸ i.1) := by
    calc s.card = ∑ _i : s, 1 := by simp
      _ ≤ ∑ i : s, Module.finrank ℂ (B ⧸ i.1) := by
        apply Finset.sum_le_sum
        intro i _
        haveI : i.1.IsMaximal := hs_sub i.2
        letI : Field (B ⧸ i.1) := Ideal.Quotient.field i.1
        exact Module.finrank_pos
  omega

private lemma exists_finset_maximalIdeals_prod_pow_eq_bot [Nontrivial B] :
    ∃ (Ms : Finset (Ideal B)) (N : ℕ), 0 < N ∧
      (∀ 𝔮 ∈ Ms, 𝔮.IsMaximal) ∧ (∏ 𝔮 ∈ Ms, 𝔮) ^ N = ⊥ := by
  let Ms : Finset (Ideal B) := finite_maximalIdeals_fd (B := B).toFinset
  have hMs : ∀ 𝔮 ∈ Ms, 𝔮.IsMaximal := fun 𝔮 h𝔮 =>
    (Set.Finite.mem_toFinset _).mp h𝔮
  let J : Ideal B := ∏ 𝔮 ∈ Ms, 𝔮
  have hJ_le_rad : J ≤ (⊥ : Ideal B).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P hP => ?_
    have hPmax : P.IsMaximal := isMaximal_of_isPrime_fd hP.2
    have hPmem : P ∈ Ms := (Set.Finite.mem_toFinset _).mpr hPmax
    exact Ideal.prod_le_inf.trans (Finset.inf_le hPmem)
  haveI : IsNoetherianRing B := isNoetherian_of_tower ℂ inferInstance
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJ_le_rad (IsNoetherian.noetherian J)
  refine ⟨Ms, n + 1, Nat.succ_pos n, hMs, ?_⟩
  rw [eq_bot_iff]
  exact (Ideal.pow_le_pow_right (Nat.le_succ n)).trans hn

private lemma algHom_of_isMaximal_fd {𝔮 : Ideal B} (h𝔮 : 𝔮.IsMaximal) :
    ∃ χ : B →ₐ[ℂ] ℂ, RingHom.ker χ.toRingHom = 𝔮 := by
  haveI : 𝔮.IsMaximal := h𝔮
  letI : Field (B ⧸ 𝔮) := Ideal.Quotient.field 𝔮
  haveI : FiniteDimensional ℂ (B ⧸ 𝔮) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ ℂ 𝔮).toLinearMap Ideal.Quotient.mk_surjective
  haveI : Algebra.IsIntegral ℂ (B ⧸ 𝔮) := Algebra.IsIntegral.of_finite ℂ (B ⧸ 𝔮)
  have hbij : Function.Bijective (Algebra.ofId ℂ (B ⧸ 𝔮)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := B ⧸ 𝔮)
  let e : ℂ ≃ₐ[ℂ] (B ⧸ 𝔮) := AlgEquiv.ofBijective (Algebra.ofId ℂ (B ⧸ 𝔮)) hbij
  let χ : B →ₐ[ℂ] ℂ := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ 𝔮)
  refine ⟨χ, ?_⟩
  ext b
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    AlgHom.comp_apply, AlgEquiv.coe_algHom, χ]
  constructor
  · intro hb
    have h0 : (Ideal.Quotient.mkₐ ℂ 𝔮) b = 0 := by
      have := congrArg e hb
      simpa using this
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  · intro hb
    have h0 : (Ideal.Quotient.mkₐ ℂ 𝔮) b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
    simp [h0]

private lemma ideal_comap_mul_le {A C : Type*} [CommRing A] [CommRing C] (f : A →+* C)
    (I₁ I₂ : Ideal C) : I₁.comap f * I₂.comap f ≤ (I₁ * I₂).comap f := by
  rw [Ideal.mul_le]
  intro a ha b hb
  rw [Ideal.mem_comap, map_mul]
  exact Ideal.mul_mem_mul ha hb

private lemma ideal_pow_mono {A : Type*} [CommRing A] {I₁ I₂ : Ideal A}
    (hle : I₁ ≤ I₂) (k : ℕ) : I₁ ^ k ≤ I₂ ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact Ideal.mul_mono ih hle

private lemma ideal_prod_comap_le {A C ι : Type*} [CommRing A] [CommRing C] (f : A →+* C)
    (s : Finset ι) (F : ι → Ideal C) :
    ∏ i ∈ s, (F i).comap f ≤ (∏ i ∈ s, F i).comap f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact (Ideal.mul_mono le_rfl ih).trans (ideal_comap_mul_le f _ _)

private lemma ideal_pow_comap_le {A C : Type*} [CommRing A] [CommRing C] (f : A →+* C)
    (J : Ideal C) (k : ℕ) : (J.comap f) ^ k ≤ (J ^ k).comap f := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (Ideal.mul_mono ih le_rfl).trans (ideal_comap_mul_le f _ _)

private lemma ideal_le_of_pow_le_prime {A : Type*} [CommRing A] {P J : Ideal A}
    (hP : P.IsPrime) {k : ℕ} (hk : J ^ k ≤ P) : J ≤ P := by
  induction k with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top] at hk
    exact absurd (top_le_iff.mp hk) hP.ne_top
  | succ n ih =>
    rw [pow_succ] at hk
    rcases hP.mul_le.mp hk with h1 | h2
    · exact ih h1
    · exact h2

private lemma exists_mem_le_of_prod_le_prime {A ι : Type*} [CommRing A] {P : Ideal A}
    (hP : P.IsPrime) (s : Finset ι) (F : ι → Ideal A) (hprod : ∏ i ∈ s, F i ≤ P) :
    ∃ i ∈ s, F i ≤ P := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Ideal.one_eq_top] at hprod
    exact absurd (top_le_iff.mp hprod) hP.ne_top
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat] at hprod
    rcases hP.mul_le.mp hprod with ha | ht
    · exact ⟨a, Finset.mem_insert_self a t, ha⟩
    · obtain ⟨i, hi, hle⟩ := ih ht
      exact ⟨i, Finset.mem_insert_of_mem hi, hle⟩

private lemma lift_prime_to_eigenvector {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Nontrivial B] (eval : B →ₐ[ℂ] Module.End ℂ V) (heval_inj : Function.Injective eval)
    (𝕋 : Subring B) (𝔭₀ : Ideal 𝕋) (h𝔭₀ : 𝔭₀.IsPrime) :
    ∃ (g : V) (χ : B →ₐ[ℂ] ℂ) (R₀ : Subring ℂ) (I₀ : Ideal R₀),
      g ≠ 0 ∧
      (∀ T : B, eval T g = χ T • g) ∧
      I₀.IsMaximal ∧
      (∀ T : 𝕋, χ T.1 ∈ R₀) ∧
      (∀ T ∈ 𝔭₀, ∃ hmem : χ T.1 ∈ R₀, (⟨χ T.1, hmem⟩ : R₀) ∈ I₀) := by
  obtain ⟨Ms, N, hN_pos, hMs_max, hMs_pow⟩ :=
    exists_finset_maximalIdeals_prod_pow_eq_bot (B := B)
  have hprod_le : (∏ 𝔮 ∈ Ms, 𝔮.comap 𝕋.subtype) ^ N ≤ 𝔭₀ := by
    have h1 : (∏ 𝔮 ∈ Ms, 𝔮.comap 𝕋.subtype) ^ N ≤ ((∏ 𝔮 ∈ Ms, 𝔮) ^ N).comap 𝕋.subtype :=
      (ideal_pow_mono (ideal_prod_comap_le 𝕋.subtype Ms id) N).trans
        (ideal_pow_comap_le 𝕋.subtype _ N)
    rw [hMs_pow] at h1
    have hbot : (⊥ : Ideal B).comap 𝕋.subtype = ⊥ := by
      ext x
      rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.mem_bot]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    rw [hbot] at h1
    exact h1.trans bot_le
  have hprod_le' : ∏ 𝔮 ∈ Ms, 𝔮.comap 𝕋.subtype ≤ 𝔭₀ :=
    ideal_le_of_pow_le_prime h𝔭₀ hprod_le
  obtain ⟨𝔮, h𝔮_mem, h𝔮_le⟩ :=
    exists_mem_le_of_prod_le_prime h𝔭₀ Ms (fun 𝔮 => 𝔮.comap 𝕋.subtype) hprod_le'
  have h𝔮_max : 𝔮.IsMaximal := hMs_max 𝔮 h𝔮_mem
  obtain ⟨χ, hχ_ker⟩ := algHom_of_isMaximal_fd h𝔮_max
  let φ : 𝕋 →+* ℂ := χ.toRingHom.comp 𝕋.subtype
  let R₀ : Subring ℂ := φ.range
  let P₀ : Ideal R₀ := Ideal.map φ.rangeRestrict 𝔭₀
  have hP₀_ne_top : P₀ ≠ ⊤ := by
    intro htop
    have h1 : (1 : R₀) ∈ P₀ := htop ▸ Submodule.mem_top
    have hcomap : Ideal.comap φ.rangeRestrict P₀ = 𝔭₀ ⊔ RingHom.ker φ.rangeRestrict :=
      Ideal.comap_map_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective 𝔭₀
    have hker_le : RingHom.ker φ.rangeRestrict ≤ 𝔭₀ := by
      intro x hx
      apply h𝔮_le
      rw [Ideal.mem_comap, ← hχ_ker, RingHom.mem_ker]
      exact congrArg Subtype.val hx
    have h1' : (1 : 𝕋) ∈ 𝔭₀ := by
      have : (1 : 𝕋) ∈ Ideal.comap φ.rangeRestrict P₀ := by
        rw [Ideal.mem_comap, map_one]; exact h1
      rw [hcomap, sup_eq_left.mpr hker_le] at this
      exact this
    exact h𝔭₀.ne_top (Ideal.eq_top_of_isUnit_mem 𝔭₀ h1' isUnit_one)
  obtain ⟨I₀, hI₀_max, hP₀_le_I₀⟩ := Ideal.exists_le_maximal P₀ hP₀_ne_top
  let J : Ideal B := ∏ 𝔮' ∈ Ms.erase 𝔮, 𝔮' ^ N
  have h𝔮J_bot : 𝔮 ^ N * J = ⊥ := by
    have h1 : 𝔮 ^ N * J = ∏ 𝔮' ∈ Ms, 𝔮' ^ N :=
      Finset.mul_prod_erase Ms (fun 𝔮' => 𝔮' ^ N) h𝔮_mem
    have h2 : ∏ 𝔮' ∈ Ms, 𝔮' ^ N = (∏ 𝔮' ∈ Ms, 𝔮') ^ N :=
      Finset.prod_pow Ms N (fun 𝔮' => 𝔮')
    rw [h1, h2, hMs_pow]
  have h𝔮J_cop : IsCoprime (𝔮 ^ N) J := by
    apply IsCoprime.prod_right
    intro 𝔮' h𝔮'
    have hne : 𝔮 ≠ 𝔮' := (Finset.mem_erase.mp h𝔮').1.symm
    have h𝔮'_max : 𝔮'.IsMaximal := hMs_max 𝔮' (Finset.mem_erase.mp h𝔮').2
    exact (Ideal.isCoprime_iff_sup_eq.mpr (h𝔮_max.coprime_of_ne h𝔮'_max hne)).pow
  have hJ_ne_bot : J ≠ ⊥ := by
    intro hbot
    have htop : 𝔮 ^ N = ⊤ := by
      have := Ideal.isCoprime_iff_sup_eq.mp h𝔮J_cop
      rwa [hbot, sup_bot_eq] at this
    have hle : 𝔮 ^ N ≤ 𝔮 := Ideal.pow_le_self hN_pos.ne'
    rw [htop] at hle
    exact h𝔮_max.ne_top (top_le_iff.mp hle)
  obtain ⟨e, heJ, he_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ_ne_bot
  have he1_ne : eval e ≠ 0 := fun h0 => he_ne (heval_inj (h0.trans (map_zero eval).symm))
  have hex_v0 : ∃ v₀ : V, eval e v₀ ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact he1_ne (LinearMap.ext hall)
  obtain ⟨v₀, hv₀⟩ := hex_v0
  have hex_kill : ∃ k : ℕ, ∀ T ∈ 𝔮 ^ k, eval T (eval e v₀) = 0 := by
    refine ⟨N, fun T hT => ?_⟩
    have hTe : T * e ∈ 𝔮 ^ N * J := Ideal.mul_mem_mul hT heJ
    rw [h𝔮J_bot, Ideal.mem_bot] at hTe
    have : eval T (eval e v₀) = eval (T * e) v₀ := by rw [map_mul]; rfl
    rw [this, hTe, map_zero, LinearMap.zero_apply]
  let k₀ : ℕ := Nat.find hex_kill
  have hk₀_spec : ∀ T ∈ 𝔮 ^ k₀, eval T (eval e v₀) = 0 := Nat.find_spec hex_kill
  have hk₀_ne_zero : k₀ ≠ 0 := by
    intro h0
    have h1 := hk₀_spec 1 (by rw [h0, pow_zero, Ideal.one_eq_top]; trivial)
    rw [map_one] at h1
    exact hv₀ h1
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_ne_zero
  have hm_not : ¬ ∀ T ∈ 𝔮 ^ m, eval T (eval e v₀) = 0 :=
    Nat.find_min hex_kill (by omega)
  push_neg at hm_not
  obtain ⟨T₀, hT₀_mem, hg_ne⟩ := hm_not
  let g : V := eval T₀ (eval e v₀)
  have hg_kill : ∀ S ∈ 𝔮, eval S g = 0 := by
    intro S hS
    have hST₀ : S * T₀ ∈ 𝔮 ^ k₀ := by
      rw [hm, pow_succ']
      exact Ideal.mul_mem_mul hS hT₀_mem
    have : eval S g = eval (S * T₀) (eval e v₀) := by rw [map_mul]; rfl
    rw [this]
    exact hk₀_spec (S * T₀) hST₀
  have hg_eig : ∀ T : B, eval T g = χ T • g := by
    intro T
    have hmem : T - algebraMap ℂ B (χ T) ∈ 𝔮 := by
      rw [← hχ_ker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        map_sub, AlgHom.commutes]
      simp
    have h0 := hg_kill _ hmem
    rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply] at h0
    exact sub_eq_zero.mp h0
  refine ⟨g, χ, R₀, I₀, hg_ne, hg_eig, hI₀_max, fun T => ⟨T, rfl⟩, fun T hT => ?_⟩
  refine ⟨⟨T, rfl⟩, ?_⟩
  exact hP₀_le_I₀ (Ideal.mem_map_of_mem φ.rangeRestrict hT)

end CommAlg

/-! ## Section 4: Main Proof of Deligne–Serre Mod-3 Lifting -/

theorem main_proof :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro K S hK_pos hS_pos hKS h lam a R I hI_max h3I hh_R hh1 hhecke hcong
  haveI : NeZero K := ⟨hK_pos.ne'⟩
  let V := CuspForm (G K) 2
  haveI : (G K).IsArithmetic := by unfold G; infer_instance
  haveI : (G K).HasDetOne := by unfold G; infer_instance
  haveI : FiniteDimensional ℂ V := cuspFinite (G K) 2
  have hperiod : (1 : ℝ) ∈ (G K).strictPeriods := by simp [G]
  have coeff_zero : ∀ n : ℕ, (qExpansion 1 (0 : V)).coeff n = 0 := fun n => by
    change (qExpansion 1 (0 : ℍ → ℂ)).coeff n = 0
    rw [UpperHalfPlane.qExpansion_zero]
    rfl
  -- `h ≠ 0` since `(qExpansion 1 h).coeff 1 ∉ I`
  have hh_ne : h ≠ 0 := by
    intro h0
    obtain ⟨h1, hnotI⟩ := hh1
    apply hnotI
    have hc0 : (⟨(qExpansion 1 h).coeff 1, h1⟩ : R) = 0 := by
      apply Subtype.ext
      simpa [h0] using coeff_zero 1
    rw [hc0]
    exact I.zero_mem
  haveI : Nontrivial V := ⟨⟨h, 0, hh_ne⟩⟩
  -- Define the set of good-prime Hecke operators in `Module.End ℂ V`
  let T_op : ∀ (p : ℕ), p.Prime → ¬ p ∣ K → Module.End ℂ V := fun p hp hpK =>
    letI : NeZero p := ⟨hp.ne_zero⟩
    HeckeOp.heckeLin (N := K) hp hpK
  let S_op : Set (Module.End ℂ V) :=
    { T | ∃ (p : ℕ) (hp : p.Prime) (hpK : ¬ p ∣ K), T = T_op p hp hpK }
  have hS_comm : ∀ x ∈ S_op, ∀ y ∈ S_op, x * y = y * x := by
    rintro _ ⟨p, hp, hpK, rfl⟩ _ ⟨q, hq, hqK, rfl⟩
    exact HeckeOp.heckeLin_comm hp hpK hq hqK
  -- Build the finite-dimensional commutative `ℂ`-algebra `B = ℂ[T_p : p ∤ K]`
  let B_sub : Subalgebra ℂ (Module.End ℂ V) := Algebra.adjoin ℂ S_op
  have hB_comm : ∀ x y : B_sub, x * y = y * x := by
    have h1 : ∀ x ∈ B_sub, ∀ y ∈ S_op, x * y = y * x := by
      intro x hx y hy
      induction hx using Algebra.adjoin_induction with
      | mem x hx => exact hS_comm x hx y hy
      | algebraMap c =>
        simp [Algebra.commutes]
      | add x₁ x₂ _ _ ih₁ ih₂ =>
        rw [add_mul, mul_add, ih₁, ih₂]
      | mul x₁ x₂ _ _ ih₁ ih₂ =>
        rw [mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc]
    intro x y
    rcases y with ⟨y, hy⟩
    apply Subtype.ext
    change x.1 * y = y * x.1
    induction hy using Algebra.adjoin_induction with
    | mem y hy => exact h1 x.1 x.2 y hy
    | algebraMap c =>
      simp [Algebra.commutes]
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      rw [mul_add, add_mul, ih₁, ih₂]
    | mul y₁ y₂ _ _ ih₁ ih₂ =>
      rw [← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
  letI instCommRingB : CommRing B_sub :=
    { (inferInstance : Ring B_sub) with mul_comm := hB_comm }
  haveI : FiniteDimensional ℂ B_sub := show Module.Finite ℂ B_sub.toSubmodule from inferInstance
  haveI : Nontrivial B_sub := ⟨⟨1, 0, fun h10 => by
    have h10' : (1 : Module.End ℂ V) = 0 := congrArg Subtype.val h10
    exact hh_ne (by simpa using congrArg (fun T : Module.End ℂ V => T h) h10')⟩⟩
  -- Build the `ℤ`-Hecke subring `𝕋 ⊆ B_sub`
  let S_B : Set B_sub :=
    { T | ∃ (p : ℕ) (hp : p.Prime) (hpK : ¬ p ∣ K), T.1 = T_op p hp hpK }
  let 𝕋 : Subring B_sub := Subring.closure S_B
  -- Define `inR` and `inI` predicates on `V`
  let inR : V → Prop := fun f => ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ R
  let inI : V → Prop := fun f => ∀ n : ℕ,
    ∃ hm : (qExpansion 1 f).coeff n ∈ R, (⟨(qExpansion 1 f).coeff n, hm⟩ : R) ∈ I
  have inR_zero : inR 0 := fun n => by
    rw [coeff_zero n]; exact R.zero_mem
  have inI_zero : inI 0 := fun n => ⟨inR_zero n, by
    have : (⟨(qExpansion 1 (0 : V)).coeff n, inR_zero n⟩ : R) = 0 := by
      apply Subtype.ext; exact coeff_zero n
    rw [this]; exact I.zero_mem⟩
  have coeff_add : ∀ (f g : V) (n : ℕ),
      (qExpansion 1 (⇑(f + g) : ℍ → ℂ)).coeff n =
        (qExpansion 1 f).coeff n + (qExpansion 1 g).coeff n := by
    intro f g n
    rw [CuspForm.coe_add, ModularForm.qExpansion_add one_pos hperiod f g, map_add]
  have coeff_smul : ∀ (c : ℂ) (f : V) (n : ℕ),
      (qExpansion 1 (⇑(c • f) : ℍ → ℂ)).coeff n = c * (qExpansion 1 f).coeff n := by
    intro c f n
    rw [CuspForm.coe_smul, ModularForm.qExpansion_smul one_pos hperiod c f]
    simp
  have coeff_neg : ∀ (f : V) (n : ℕ),
      (qExpansion 1 (⇑(-f) : ℍ → ℂ)).coeff n = -(qExpansion 1 f).coeff n := by
    intro f n
    rw [CuspForm.coe_neg, ModularForm.qExpansion_neg one_pos hperiod f, map_neg]
  have coeff_sub : ∀ (f g : V) (n : ℕ),
      (qExpansion 1 (⇑(f - g) : ℍ → ℂ)).coeff n =
        (qExpansion 1 f).coeff n - (qExpansion 1 g).coeff n := by
    intro f g n
    rw [CuspForm.coe_sub, ModularForm.qExpansion_sub one_pos hperiod f g, map_sub]
  have inR_add : ∀ {f g : V}, inR f → inR g → inR (f + g) := fun {f g} hf hg n => by
    rw [coeff_add]; exact R.add_mem (hf n) (hg n)
  have inR_neg : ∀ {f : V}, inR f → inR (-f) := fun {f} hf n => by
    rw [coeff_neg]; exact R.neg_mem (hf n)
  have inI_add : ∀ {f g : V}, inI f → inI g → inI (f + g) := fun {f g} hf hg n => by
    obtain ⟨hfR, hfI⟩ := hf n
    obtain ⟨hgR, hgI⟩ := hg n
    have hR : (qExpansion 1 (⇑(f + g) : ℍ → ℂ)).coeff n ∈ R := by
      rw [coeff_add]; exact R.add_mem hfR hgR
    refine ⟨hR, ?_⟩
    have heq : (⟨(qExpansion 1 (⇑(f + g) : ℍ → ℂ)).coeff n, hR⟩ : R) =
        ⟨(qExpansion 1 f).coeff n, hfR⟩ + ⟨(qExpansion 1 g).coeff n, hgR⟩ := by
      apply Subtype.ext; exact coeff_add f g n
    rw [heq]; exact I.add_mem hfI hgI
  have inI_neg : ∀ {f : V}, inI f → inI (-f) := fun {f} hf n => by
    obtain ⟨hfR, hfI⟩ := hf n
    have hR : (qExpansion 1 (⇑(-f) : ℍ → ℂ)).coeff n ∈ R := by
      rw [coeff_neg]; exact R.neg_mem hfR
    refine ⟨hR, ?_⟩
    have heq : (⟨(qExpansion 1 (⇑(-f) : ℍ → ℂ)).coeff n, hR⟩ : R) =
        -⟨(qExpansion 1 f).coeff n, hfR⟩ := by
      apply Subtype.ext; exact coeff_neg f n
    rw [heq]; exact I.neg_mem hfI
  have inI_smul : ∀ (r : R) {f : V}, inI f → inI ((r : ℂ) • f) := fun r {f} hf n => by
    obtain ⟨hfR, hfI⟩ := hf n
    have hR : (qExpansion 1 (⇑((r : ℂ) • f) : ℍ → ℂ)).coeff n ∈ R := by
      rw [coeff_smul]; exact R.mul_mem r.2 hfR
    refine ⟨hR, ?_⟩
    have heq : (⟨(qExpansion 1 (⇑((r : ℂ) • f) : ℍ → ℂ)).coeff n, hR⟩ : R) =
        r * ⟨(qExpansion 1 f).coeff n, hfR⟩ := by
      apply Subtype.ext; exact coeff_smul r f n
    rw [heq]; exact I.mul_mem_left r hfI
  -- Subring of `B_sub` preserving `inR`, `inI`, and acting as scalar mod `inI` on `h`
  let Good : Subring B_sub := {
    carrier := { T : B_sub | (∀ f : V, inR f → inR (T.1 f)) ∧
      (∀ f : V, inI f → inI (T.1 f)) ∧ ∃ r : R, inI (T.1 h - (r : ℂ) • h) }
    zero_mem' := ⟨fun _ _ => inR_zero, fun _ _ => inI_zero, ⟨0, by simpa using inI_zero⟩⟩
    one_mem' := ⟨fun _ hf => hf, fun _ hf => hf, ⟨1, by simpa using inI_zero⟩⟩
    add_mem' := by
      rintro T₁ T₂ ⟨hR₁, hI₁, r₁, hr₁⟩ ⟨hR₂, hI₂, r₂, hr₂⟩
      refine ⟨fun f hf => inR_add (hR₁ f hf) (hR₂ f hf),
        fun f hf => inI_add (hI₁ f hf) (hI₂ f hf), ⟨r₁ + r₂, ?_⟩⟩
      have heq : (T₁ + T₂).1 h - (((r₁ + r₂ : R) : ℂ) • h) =
          (T₁.1 h - (r₁ : ℂ) • h) + (T₂.1 h - (r₂ : ℂ) • h) := by
        change T₁.1 h + T₂.1 h - ((r₁ : ℂ) + (r₂ : ℂ)) • h = _
        rw [add_smul]; abel
      rw [heq]
      exact inI_add hr₁ hr₂
    neg_mem' := by
      rintro T ⟨hR, hI, r, hr⟩
      refine ⟨fun f hf => inR_neg (hR f hf), fun f hf => inI_neg (hI f hf), ⟨-r, ?_⟩⟩
      have heq : (-T).1 h - (((-r : R) : ℂ) • h) = -(T.1 h - (r : ℂ) • h) := by
        change -T.1 h - (-(r : ℂ)) • h = _
        rw [_root_.neg_smul]; abel
      rw [heq]
      exact inI_neg hr
    mul_mem' := by
      rintro T₁ T₂ ⟨hR₁, hI₁, r₁, hr₁⟩ ⟨hR₂, hI₂, r₂, hr₂⟩
      refine ⟨fun f hf => hR₁ _ (hR₂ f hf), fun f hf => hI₁ _ (hI₂ f hf), ⟨r₁ * r₂, ?_⟩⟩
      have heq : (T₁ * T₂).1 h - (((r₁ * r₂ : R) : ℂ) • h) =
          T₁.1 (T₂.1 h - (r₂ : ℂ) • h) + (r₂ : ℂ) • (T₁.1 h - (r₁ : ℂ) • h) := by
        change T₁.1 (T₂.1 h) - ((r₁ : ℂ) * (r₂ : ℂ)) • h = _
        rw [map_sub, map_smul, smul_sub, mul_comm (r₁ : ℂ) (r₂ : ℂ), mul_smul]
        abel
      rw [heq]
      exact inI_add (hI₁ _ hr₂) (inI_smul r₂ hr₁) }
  have h𝕋_le_Good : 𝕋 ≤ Good := by
    rw [Subring.closure_le]
    rintro T ⟨p, hp, hpK, hT⟩
    letI : NeZero p := ⟨hp.ne_zero⟩
    have hcoeff : ∀ (f : V) (n : ℕ),
        (qExpansion 1 (T.1 f)).coeff n = (qExpansion 1 f).coeff (p * n) +
          if p ∣ n then (p : ℂ) * (qExpansion 1 f).coeff (n / p) else 0 := by
      intro f n
      rw [hT]
      exact HeckeOp.hecke_coeff f hp hpK n
    refine ⟨?_, ?_, ?_⟩
    · intro f hf n
      rw [hcoeff]
      refine R.add_mem (hf (p * n)) ?_
      split_ifs
      · exact R.mul_mem (natCast_mem R p) (hf (n / p))
      · exact R.zero_mem
    · intro f hf n
      obtain ⟨hR1, hI1⟩ := hf (p * n)
      obtain ⟨hR2, hI2⟩ := hf (n / p)
      have hR : (qExpansion 1 (T.1 f)).coeff n ∈ R := by
        rw [hcoeff]
        refine R.add_mem hR1 ?_
        split_ifs
        · exact R.mul_mem (natCast_mem R p) hR2
        · exact R.zero_mem
      refine ⟨hR, ?_⟩
      by_cases hpn : p ∣ n
      · have heq : (⟨(qExpansion 1 (T.1 f)).coeff n, hR⟩ : R) =
            ⟨(qExpansion 1 f).coeff (p * n), hR1⟩ +
              (p : R) * ⟨(qExpansion 1 f).coeff (n / p), hR2⟩ := by
          apply Subtype.ext
          push_cast
          simp [hcoeff, hpn]
        rw [heq]
        exact I.add_mem hI1 (I.mul_mem_left (p : R) hI2)
      · have heq : (⟨(qExpansion 1 (T.1 f)).coeff n, hR⟩ : R) =
            ⟨(qExpansion 1 f).coeff (p * n), hR1⟩ := by
          apply Subtype.ext
          simp [hcoeff, hpn]
        rw [heq]
        exact hI1
    · obtain ⟨hlp, hrel⟩ := hhecke p hp hpK
      refine ⟨⟨lam p, hlp⟩, fun n => ?_⟩
      obtain ⟨hLHS_R, hLHS_I⟩ := hrel n
      have hval : (qExpansion 1 (⇑(T.1 h - ((⟨lam p, hlp⟩ : R) : ℂ) • h) : ℍ → ℂ)).coeff n =
          (qExpansion 1 h).coeff (p * n) +
            (if p ∣ n then (p : ℂ) * (qExpansion 1 h).coeff (n / p) else 0) -
            lam p * (qExpansion 1 h).coeff n := by
        rw [coeff_sub, hcoeff, coeff_smul]
      have hmem_sub : (qExpansion 1 (⇑(T.1 h - ((⟨lam p, hlp⟩ : R) : ℂ) • h) : ℍ → ℂ)).coeff n ∈ R := by
        rw [hval]; exact hLHS_R
      refine ⟨hmem_sub, ?_⟩
      have heq : (⟨(qExpansion 1 (⇑(T.1 h - ((⟨lam p, hlp⟩ : R) : ℂ) • h) : ℍ → ℂ)).coeff n, hmem_sub⟩ : R) =
          ⟨(qExpansion 1 h).coeff (p * n) +
            (if p ∣ n then (p : ℂ) * (qExpansion 1 h).coeff (n / p) else 0) -
            lam p * (qExpansion 1 h).coeff n, hLHS_R⟩ := by
        apply Subtype.ext; exact hval
      rw [heq]
      exact hLHS_I
  -- Extract the unique mod-`I` eigenvalue homomorphism `ψ : 𝕋 →+* R ⧸ I`
  have hscalar_uniq : ∀ (T : B_sub) (r₁ r₂ : R),
      inI (T.1 h - (r₁ : ℂ) • h) → inI (T.1 h - (r₂ : ℂ) • h) →
      Ideal.Quotient.mk I r₁ = Ideal.Quotient.mk I r₂ := by
    intro T r₁ r₂ hr₁ hr₂
    have hdiff : inI (((r₂ - r₁ : R) : ℂ) • h) := by
      have heq : (((r₂ - r₁ : R) : ℂ) • h) = (T.1 h - (r₁ : ℂ) • h) + -(T.1 h - (r₂ : ℂ) • h) := by
        push_cast; rw [sub_smul]; abel
      rw [heq]
      exact inI_add hr₁ (inI_neg hr₂)
    obtain ⟨h1R, h1notI⟩ := hh1
    obtain ⟨hdR, hdI⟩ := hdiff 1
    have hmulI : (r₂ - r₁) * ⟨(qExpansion 1 h).coeff 1, h1R⟩ ∈ I := by
      have heq : (r₂ - r₁) * ⟨(qExpansion 1 h).coeff 1, h1R⟩ =
          ⟨(qExpansion 1 (((r₂ - r₁ : R) : ℂ) • h)).coeff 1, hdR⟩ := by
        apply Subtype.ext
        exact (coeff_smul ((r₂ - r₁ : R) : ℂ) h 1).symm
      rw [heq]
      exact hdI
    have hsub : r₂ - r₁ ∈ I := (hI_max.isPrime.mem_or_mem hmulI).resolve_right h1notI
    rw [Ideal.Quotient.eq]
    simpa using I.neg_mem hsub
  have hex_r : ∀ T : 𝕋, ∃ r : R, inI (T.1.1 h - (r : ℂ) • h) :=
    fun T => (h𝕋_le_Good T.2).2.2
  let ψ_fun : 𝕋 → R ⧸ I := fun T => Ideal.Quotient.mk I (hex_r T).choose
  have hψ_spec : ∀ (T : 𝕋) (r : R), inI (T.1.1 h - (r : ℂ) • h) →
      ψ_fun T = Ideal.Quotient.mk I r := fun T r hr =>
    hscalar_uniq T.1 _ r (hex_r T).choose_spec hr
  let ψ : 𝕋 →+* R ⧸ I := {
    toFun := ψ_fun
    map_one' := hψ_spec 1 1 (by simpa using inI_zero)
    map_zero' := hψ_spec 0 0 (by simpa using inI_zero)
    map_add' := fun T₁ T₂ => by
      have hr₁ := (hex_r T₁).choose_spec
      have hr₂ := (hex_r T₂).choose_spec
      have hadd : inI ((T₁ + T₂).1.1 h - (((hex_r T₁).choose + (hex_r T₂).choose : R) : ℂ) • h) := by
        have heq : (T₁ + T₂).1.1 h - (((hex_r T₁).choose + (hex_r T₂).choose : R) : ℂ) • h =
            (T₁.1.1 h - ((hex_r T₁).choose : ℂ) • h) + (T₂.1.1 h - ((hex_r T₂).choose : ℂ) • h) := by
          change T₁.1.1 h + T₂.1.1 h - (((hex_r T₁).choose : ℂ) + ((hex_r T₂).choose : ℂ)) • h = _
          rw [add_smul]; abel
        rw [heq]; exact inI_add hr₁ hr₂
      rw [hψ_spec (T₁ + T₂) _ hadd, map_add]
    map_mul' := fun T₁ T₂ => by
      have hr₁ := (hex_r T₁).choose_spec
      have hr₂ := (hex_r T₂).choose_spec
      have hI₁ := (h𝕋_le_Good T₁.2).2.1
      have hmul : inI ((T₁ * T₂).1.1 h - (((hex_r T₁).choose * (hex_r T₂).choose : R) : ℂ) • h) := by
        have heq : (T₁ * T₂).1.1 h - (((hex_r T₁).choose * (hex_r T₂).choose : R) : ℂ) • h =
            T₁.1.1 (T₂.1.1 h - ((hex_r T₂).choose : ℂ) • h) +
              ((hex_r T₂).choose : ℂ) • (T₁.1.1 h - ((hex_r T₁).choose : ℂ) • h) := by
          change T₁.1.1 (T₂.1.1 h) - (((hex_r T₁).choose : ℂ) * ((hex_r T₂).choose : ℂ)) • h = _
          rw [map_sub, map_smul, smul_sub, mul_comm ((hex_r T₁).choose : ℂ), mul_smul]; abel
        rw [heq]; exact inI_add (hI₁ _ hr₂) (inI_smul _ hr₁)
      rw [hψ_spec (T₁ * T₂) _ hmul, map_mul] }
  haveI : I.IsMaximal := hI_max
  haveI : I.IsPrime := hI_max.isPrime
  haveI : IsDomain (R ⧸ I) := Ideal.Quotient.isDomain I
  let 𝔭₀ : Ideal 𝕋 := RingHom.ker ψ
  have h𝔭₀_prime : 𝔭₀.IsPrime := RingHom.ker_isPrime ψ
  have h3_mem_𝔭₀ : (3 : 𝕋) ∈ 𝔭₀ := by
    change ψ 3 = 0
    rw [map_ofNat]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr h3I
  -- Lift prime `𝔭₀ ⊂ 𝕋` to a nonzero simultaneous eigenform `g ∈ V` and character `χ : B_sub →ₐ[ℂ] ℂ`
  obtain ⟨g, χ, R₀, I₀, hg_ne, hg_eig, hI₀_max, hχ_R₀, hχ_I₀⟩ :=
    lift_prime_to_eigenvector (B := B_sub) B_sub.val Subtype.val_injective 𝕋 𝔭₀ h𝔭₀_prime
  have h3_I₀ : (3 : R₀) ∈ I₀ := by
    obtain ⟨hmem, hI⟩ := hχ_I₀ (3 : 𝕋) h3_mem_𝔭₀
    have heq : (⟨χ ((3 : 𝕋) : B_sub), hmem⟩ : R₀) = (3 : R₀) := by
      apply Subtype.ext
      change χ 3 = 3
      rw [map_ofNat]
    rwa [heq] at hI
  -- Define `μ : ℕ → ℂ` from `χ` on `T_p`
  let μ : ℕ → ℂ := fun p =>
    if hp : p.Prime ∧ ¬ p ∣ K then
      χ ⟨T_op p hp.1 hp.2, Algebra.subset_adjoin ⟨p, hp.1, hp.2, rfl⟩⟩
    else 0
  refine ⟨g, μ, R₀, I₀, hg_ne, ?_, hI₀_max, h3_I₀, ?_⟩
  · intro p hp hpK τ
    letI : NeZero p := ⟨hp.ne_zero⟩
    let TpB : B_sub := ⟨T_op p hp hpK, Algebra.subset_adjoin ⟨p, hp, hpK, rfl⟩⟩
    have hμp : μ p = χ TpB := by simp [μ, hp, hpK, TpB]
    have heig := congrArg (fun f : V => f τ) (hg_eig TpB)
    rw [← hμp] at heig
    rw [← HeckeOp.hecke_apply g hp hpK τ]
    simpa [TpB, T_op, HeckeOp.heckeLin] using heig
  · intro p hp hpS
    have hpK : ¬ p ∣ K := fun hdiv => hpS (dvd_trans hdiv hKS)
    let TpB : B_sub := ⟨T_op p hp hpK, Algebra.subset_adjoin ⟨p, hp, hpK, rfl⟩⟩
    let Tp𝕋 : 𝕋 := ⟨TpB, Subring.subset_closure ⟨p, hp, hpK, rfl⟩⟩
    have hμp : μ p = χ Tp𝕋.1 := by simp [μ, hp, hpK, TpB, Tp𝕋]
    have hmem : μ p ∈ R₀ := hμp ▸ hχ_R₀ Tp𝕋
    refine ⟨hmem, ?_⟩
    -- Show `Tp𝕋 - a p ∈ 𝔭₀`
    have hdiff_𝔭₀ : Tp𝕋 - (a p : 𝕋) ∈ 𝔭₀ := by
      change ψ (Tp𝕋 - (a p : 𝕋)) = 0
      rw [map_sub, map_intCast]
      obtain ⟨hlp, hrel⟩ := hhecke p hp hpK
      have hTp_inI : inI (Tp𝕋.1.1 h - ((⟨lam p, hlp⟩ : R) : ℂ) • h) := by
        intro n
        letI : NeZero p := ⟨hp.ne_zero⟩
        obtain ⟨hLHS_R, hLHS_I⟩ := hrel n
        have hval : (qExpansion 1 (⇑(Tp𝕋.1.1 h - ((⟨lam p, hlp⟩ : R) : ℂ) • h) : ℍ → ℂ)).coeff n =
            (qExpansion 1 h).coeff (p * n) +
              (if p ∣ n then (p : ℂ) * (qExpansion 1 h).coeff (n / p) else 0) -
              lam p * (qExpansion 1 h).coeff n := by
          rw [coeff_sub, coeff_smul]
          change (qExpansion 1 (HeckeOp.hecke h hp hpK)).coeff n - _ = _
          rw [HeckeOp.hecke_coeff]
        have hmem_sub : (qExpansion 1 (⇑(Tp𝕋.1.1 h - ((⟨lam p, hlp⟩ : R) : ℂ) • h) : ℍ → ℂ)).coeff n ∈ R := by
          rw [hval]; exact hLHS_R
        refine ⟨hmem_sub, ?_⟩
        have heq : (⟨(qExpansion 1 (⇑(Tp𝕋.1.1 h - ((⟨lam p, hlp⟩ : R) : ℂ) • h) : ℍ → ℂ)).coeff n, hmem_sub⟩ : R) =
            ⟨(qExpansion 1 h).coeff (p * n) +
              (if p ∣ n then (p : ℂ) * (qExpansion 1 h).coeff (n / p) else 0) -
              lam p * (qExpansion 1 h).coeff n, hLHS_R⟩ := by
          apply Subtype.ext; exact hval
        rw [heq]
        exact hLHS_I
      have hψTp : ψ Tp𝕋 = Ideal.Quotient.mk I ⟨lam p, hlp⟩ :=
        hψ_spec Tp𝕋 ⟨lam p, hlp⟩ hTp_inI
      rw [hψTp]
      obtain ⟨hlp', hcong_p⟩ := hcong p hp hpS
      have heq_lp : (⟨lam p, hlp⟩ : R) = ⟨lam p, hlp'⟩ := rfl
      rw [heq_lp, ← map_intCast (Ideal.Quotient.mk I), ← map_sub]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hcong_p
    obtain ⟨hdiff_mem, hdiff_I⟩ := hχ_I₀ (Tp𝕋 - (a p : 𝕋)) hdiff_𝔭₀
    have heq_sub : (⟨χ (Tp𝕋 - (a p : 𝕋)).1, hdiff_mem⟩ : R₀) = ⟨μ p, hmem⟩ - (a p : R₀) := by
      apply Subtype.ext
      change χ (Tp𝕋.1 - (a p : B_sub)) = μ p - (a p : ℂ)
      rw [map_sub, map_intCast, hμp]
    rwa [heq_sub] at hdiff_I

end

end DeligneSerreMod3Lifting

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 :=
  DeligneSerreMod3Lifting.main_proof
