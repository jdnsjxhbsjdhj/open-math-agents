import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c5324b196306fdeb428b13551b30df65ba7917c/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H1.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c5324b196306fdeb428b13551b30df65ba7917c/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H3.R1.H1.R1.H1.lean

/-!
Proves `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1.H3`:
for every positive level `M`, the weight-2 cusp form space `CuspForm ((Gamma0 M).map (mapGL ℝ)) 2`
is finite-dimensional over `ℂ` and closed under the weight-2 Hecke operator `T_p` for every prime
`p` not dividing `M`.
-/

namespace CuspFormFiniteAndHecke

open Complex Real UpperHalfPlane CongruenceSubgroup Matrix Matrix.SpecialLinearGroup
open scoped Classical MatrixGroups UpperHalfPlane ModularForm

noncomputable section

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

private abbrev G (N : ℕ) := (Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)

namespace HeckeOp

section Up

variable {p N : ℕ} [NeZero p]

private def Dq (i : Fin p) : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, (i.val : ℚ); 0, (p : ℚ)]
    (by simp [Matrix.det_fin_two, NeZero.ne p])

private def D (i : Fin p) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.map (Rat.castHom ℝ) (Dq i)

private lemma matrixD (i : Fin p) : (D i).val = !![1, (i.val : ℝ); 0, (p : ℝ)] := by
  ext a b
  rw [D, GeneralLinearGroup.map_apply]
  change Rat.castHom ℝ (!![1, (i.val : ℚ); 0, (p : ℚ)] a b) = _
  fin_cases a <;> fin_cases b <;> simp

private lemma detD (i : Fin p) : ((D i).det.val : ℝ) = (p : ℝ) := by
  change (D i).val.det = _
  rw [matrixD]
  simp [Matrix.det_fin_two]

private lemma actD (i : Fin p) (z : ℍ) : ((D i • z : ℍ) : ℂ) = ((z : ℂ) + i.val) / p := by
  have hd : 0 < (D i).det.val := by rw [detD]; exact_mod_cast NeZero.pos p
  rw [coe_smul_of_det_pos hd]
  simp [num, denom, matrixD]

private lemma slashD (f : ℍ → ℂ) (i : Fin p) (z : ℍ) :
    (f ∣[(2 : ℤ)] D i) z = f (D i • z) / p := by
  have hd : 0 < (D i).det.val := by rw [detD]; exact_mod_cast NeZero.pos p
  rw [ModularForm.slash_def]
  simp [σ, denom, matrixD, Nat.cast_pos, NeZero.pos p]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp

private def U (p : ℕ) [NeZero p] (f : ℍ → ℂ) : ℍ → ℂ := ∑ i : Fin p, f ∣[(2 : ℤ)] D i

private lemma zero [NeZero N] (f : CuspForm (G N) 2) {c : OnePoint ℝ} (hc : IsCusp c (G N)) :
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

private lemma permute (A : SL(2, ℤ)) (hA : A ∈ Gamma0 N) (hpN : p ∣ N) :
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

private lemma invariant_up (f : CuspForm (G N) 2) (hpN : p ∣ N) (γ : GL (Fin 2) ℝ) (hγ : γ ∈ G N) :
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

private def up [NeZero N] (f : CuspForm (G N) 2) (hpN : p ∣ N) : CuspForm (G N) 2 where
  toFun := U p f
  slash_action_eq' := invariant_up f hpN
  holo' := MDifferentiable.sum (t := (Finset.univ : Finset (Fin p)))
    (fun i _ => (CuspFormClass.holo f).slash 2 (D i))
  zero_at_cusps' hc := zero f hc

end Up

section GoodCosets

variable {p N : ℕ} [NeZero p]

private def E (p : ℕ) [NeZero p] : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, 1]
    (by simp [Matrix.det_fin_two, NeZero.ne p])

private lemma matrixE (p : ℕ) [NeZero p] : (E p).val = !![(p : ℝ), 0; 0, 1] := rfl

private def Dext : Option (Fin p) → GL (Fin 2) ℝ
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

private theorem permute_good (A : SL(2, ℤ)) (hA : A ∈ Gamma0 N) (hp : p.Prime) (hpN : ¬ p ∣ N) :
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

private def Vq (p : ℕ) [NeZero p] : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![(p : ℚ), 0; 0, 1]
    (by simp [Matrix.det_fin_two, NeZero.ne p])

private def V (p : ℕ) [NeZero p] : GL (Fin 2) ℝ :=
  GeneralLinearGroup.map (Rat.castHom ℝ) (Vq p)

private lemma matrixV (p : ℕ) [NeZero p] : (V p).val = !![(p : ℝ), 0; 0, 1] := by
  ext a b
  rw [V, GeneralLinearGroup.map_apply]
  change Rat.castHom ℝ (!![(p : ℚ), 0; 0, 1] a b) = _
  fin_cases a <;> fin_cases b <;> simp

private lemma detV (p : ℕ) [NeZero p] : ((V p).det.val : ℝ) = (p : ℝ) := by
  change (V p).val.det = _
  rw [matrixV]
  simp [Matrix.det_fin_two]

private lemma actV (p : ℕ) [NeZero p] (z : ℍ) : ((V p • z : ℍ) : ℂ) = p * (z : ℂ) := by
  have hd : 0 < (V p).det.val := by rw [detV]; exact_mod_cast NeZero.pos p
  rw [coe_smul_of_det_pos hd]
  simp [num, denom, matrixV]

private lemma slashV (p : ℕ) [NeZero p] (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[(2 : ℤ)] V p) z = f (V p • z) * p := by
  have hd : 0 < (V p).det.val := by rw [detV]; exact_mod_cast NeZero.pos p
  rw [ModularForm.slash_def]
  simp [σ, denom, matrixV, Nat.cast_pos, NeZero.pos p]

omit [NeZero N] in
private lemma conjV (A : SL(2, ℤ)) (hA : A ∈ Gamma0 (p * N)) :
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

private def old (p : ℕ) [NeZero p] (f : CuspForm (G N) 2) : CuspForm (G (p * N)) 2 where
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

private def shifted (p : ℕ) [NeZero p] (f : CuspForm (G N) 2) : CuspForm (G (p * N)) 2 where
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

private lemma E_eq_V (p : ℕ) [NeZero p] : E p = V p := by
  apply GeneralLinearGroup.ext
  intro i j
  rw [matrixE, matrixV]

private def slashSum (p : ℕ) [NeZero p] (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ i : Option (Fin p), f ∣[(2 : ℤ)] Dext i

omit [NeZero N] in
private lemma invariant_good (f : CuspForm (G N) 2) (hp : p.Prime) (hpN : ¬ p ∣ N)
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

private def raised (p : ℕ) [NeZero p] (f : CuspForm (G N) 2) : CuspForm (G (p * N)) 2 :=
  shifted p f + up (old p f) (dvd_mul_right p N)

private lemma action (p : ℕ) [NeZero p] (f : CuspForm (G N) 2) :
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

end GoodHecke

end HeckeOp

end

end CuspFormFiniteAndHecke

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro M hM
  haveI : NeZero M := ⟨hM.ne'⟩
  refine ⟨CuspFormFiniteAndHecke.cuspFinite _ 2, fun p hp hpM f => ?_⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  exact ⟨CuspFormFiniteAndHecke.HeckeOp.hecke f hp hpM,
    CuspFormFiniteAndHecke.HeckeOp.hecke_apply f hp hpM⟩
