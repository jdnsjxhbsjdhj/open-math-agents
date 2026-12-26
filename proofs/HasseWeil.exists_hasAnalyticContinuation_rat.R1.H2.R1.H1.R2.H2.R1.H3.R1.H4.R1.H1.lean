import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c5324b196306fdeb428b13551b30df65ba7917c/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H3.R1.H2.R1.H1.lean#L22-L1580

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H4_R1_H1

section PartUp

/-
# The U operator on weight-two cusp forms

When p divides N, the matrices with rows (1,i), (0,p) are permuted
modulo left multiplication by Γ₀(N) under its right action.
The sum of their weight-two translates has coefficients a(pn).
-/
open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup
noncomputable section
namespace HasseWeilUp

abbrev G (N : ℕ) := (Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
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
    have divis : (p : ℤ) ∣ b + x*d - (a+x*c)*y := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [x, y, hc', hrel]
    obtain ⟨t, ht⟩ := divis
    let B : SL(2, ℤ) := ⟨!![a+x*c, t; (p : ℤ)*c, d-c*y], by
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
    fin_cases r <;> fin_cases s <;> simp [B, a,c,d,x,y] <;>
      first | ring1 | linear_combination ht'

lemma invariant (f : CuspForm (G N) 2) (hpN : p ∣ N) (γ : GL (Fin 2) ℝ) (hγ : γ ∈ G N) :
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
  slash_action_eq' := invariant f hpN
  holo' := MDifferentiable.sum (t := (Finset.univ : Finset (Fin p))) (fun i _ => (CuspFormClass.holo f).slash 2 (D i))
  zero_at_cusps' hc := zero f hc

end HasseWeilUp
end
end PartUp

section Block2
/- The good-prime Hecke representatives are permuted under the right action of Γ₀(N). -/

open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup HasseWeilUp
noncomputable section
namespace GoodCosets

variable {p N : ℕ} [NeZero p]

def E (p : ℕ) [NeZero p] : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, 1]
    (by simp [Matrix.det_fin_two, NeZero.ne p])

lemma matrixE (p : ℕ) [NeZero p] : (E p).val = !![(p : ℝ), 0; 0, 1] := rfl

def Dext : Option (Fin p) → GL (Fin 2) ℝ
  | some i => D i
  | none => E p

end GoodCosets

namespace GoodCosets
def slashSum (p : ℕ) [NeZero p] (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ i : Option (Fin p), f ∣[(2 : ℤ)] Dext i
end GoodCosets
end
end Block2

section Block4
/-
# Commutation of a good Hecke operator with a prime Atkin–Lehner matrix

For each representative Dᵢ, pick j using the row of Dᵢ W which is nonzero
modulo q. Then Dᵢ W = C Dⱼ, where C has determinant p, both diagonal entries
divisible by p, and lower left divisible by pN. Thus C W⁻¹ belongs to Γ₀(pN).
The projective lines j are distinct because det W is a unit modulo q.
-/
open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup HasseWeilUp GoodCosets
noncomputable section
namespace HasseWeilCommute

variable {p q N : ℕ} [NeZero q]

section Slopes
variable [Fact q.Prime]

private def slope (x y : ZMod q) : Option (Fin q) :=
  if x = 0 then none else some ⟨(y / x).val, ZMod.val_lt _⟩

private lemma slope_none {x y : ZMod q} (h : slope x y = none) : x = 0 := by
  by_contra hn
  simp [slope, hn] at h

private lemma slope_some {x y : ZMod q} {j : Fin q} (h : slope x y = some j) :
    y = x * j.val := by
  by_cases hn : x = 0
  · simp [slope, hn] at h
  · simp only [slope, if_neg hn, Option.some.injEq] at h
    subst j
    rw [ZMod.natCast_zmod_val]
    field_simp

private lemma cross {x y z w : ZMod q} (h : slope x y = slope z w) :
    x * w - y * z = 0 := by
  cases hj : slope z w with
  | none => rw [slope_none (h.trans hj), slope_none hj]; ring
  | some j => rw [slope_some (h.trans hj), slope_some hj]; ring

private lemma inj (a b c d : ZMod q) (hd : a*d-b*c ≠ 0) :
    Function.Injective (fun i : Option (Fin q) => match i with
      | none => slope c d
      | some k => slope (a + (k.val : ZMod q)*c) (b + (k.val : ZMod q)*d)) := by
  have neq (i : Fin q) : slope (a + (i.val : ZMod q)*c) (b + (i.val : ZMod q)*d) ≠ slope c d := by
    intro h
    apply hd
    linear_combination cross h
  intro i j
  cases i <;> cases j
  · simp
  · intro h; exact (neq _ h.symm).elim
  · intro h; exact (neq _ h).elim
  · rename_i i j
    change slope (a + (i.val : ZMod q)*c) (b + (i.val : ZMod q)*d) =
      slope (a + (j.val : ZMod q)*c) (b + (j.val : ZMod q)*d) → _
    intro h
    have eq : (i.val : ZMod q) = j.val := by
      apply mul_left_cancel₀ hd
      linear_combination -cross h
    exact congrArg some (Fin.val_injective (Nat.ModEq.eq_of_lt_of_lt
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq) i.isLt j.isLt))

end Slopes

private lemma leftFactor (a b : ℤ) (hab : (p:ℤ)*a - (N:ℤ)*b = 1)
    (W : GL (Fin 2) ℝ) (hW : W.val = !![(p:ℝ)*a,b; ((p*N:ℕ):ℝ), (p:ℝ)])
    (u v w t : ℤ) (hdet : (p:ℤ)*u*t - N*v*w = 1) :
    ∃ B ∈ G (p*N), (B * W).val = !![(p:ℝ)*u,v; ((p*N:ℕ):ℝ)*w,(p:ℝ)*t] := by
  let C : SL(2, ℤ) := ⟨!![(p:ℤ)*u - v*N, -u*b + v*a; p*N*(w-t), -(N:ℤ)*w*b+p*t*a], by
    simp [Matrix.det_fin_two]
    linear_combination ((p:ℤ)*u*t-N*v*w) * hab + hdet⟩
  have hC : C ∈ Gamma0 (p*N) := by
    apply Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    change ((↑(p*N:ℕ) : ℤ) ∣ (p:ℤ)*N*(w-t))
    rw [Nat.cast_mul]
    exact dvd_mul_right _ _
  refine ⟨_, ⟨C, hC, rfl⟩, ?_⟩
  have cast (B : SL(2, ℤ)) (i j : Fin 2) :
      (Matrix.SpecialLinearGroup.mapGL ℝ B).val i j = (B i j : ℝ) := rfl
  have h := congrArg (fun z : ℤ => (z : ℝ)) hab
  push_cast at h
  ext i j
  simp only [GeneralLinearGroup.coe_mul, hW, Matrix.mul_apply, Fin.sum_univ_two, cast]
  fin_cases i <;> fin_cases j <;> simp [C]
  · linear_combination (p:ℝ)*u*h
  · linear_combination (v:ℝ)*h
  · linear_combination (p:ℝ)*N*w*h
  · linear_combination (p:ℝ)*t*h

theorem permute (hq : q.Prime) (hqn : ¬ q ∣ p*N) (a b : ℤ) (hab : (p:ℤ)*a - (N:ℤ)*b = 1)
    (W : GL (Fin 2) ℝ) (hW : W.val = !![(p:ℝ)*a,b; ((p*N:ℕ):ℝ), (p:ℝ)]) :
    ∃ e : Option (Fin q) → Option (Fin q), Function.Bijective e ∧ ∀ i,
      ∃ B ∈ G (p*N), Dext i * W = B * W * Dext (e i) := by
  let : Fact q.Prime := ⟨hq⟩
  have hpn : (p:ZMod q)*N ≠ 0 := by
    rw [← Nat.cast_mul, Ne, ZMod.natCast_eq_zero_iff]
    exact hqn
  have hp : (p : ZMod q) ≠ 0 := left_ne_zero_of_mul hpn
  have det : (p:ZMod q)*a*p - b*((p:ZMod q)*N) ≠ 0 := by
    have h := congrArg (fun z : ℤ => (z : ZMod q)) hab
    push_cast at h
    intro he
    apply hp
    linear_combination he - (p:ZMod q)*h
  let e : Option (Fin q) → Option (Fin q) := fun i => match i with
    | none => slope ((p:ZMod q)*N) p
    | some k => slope ((p:ZMod q)*a + (k.val:ZMod q)*(p*N)) (b + (k.val:ZMod q)*p)
  refine ⟨e, Finite.injective_iff_bijective.mp (inj _ _ _ _ det), ?_⟩
  intro i
  cases hi : e i with
  | none =>
    cases i with
    | none => exact (hpn (slope_none hi)).elim
    | some i =>
      change slope ((p:ZMod q)*(a:ZMod q) + (i.val:ZMod q)*((p:ZMod q)*(N:ZMod q))) ((b:ZMod q) + (i.val:ZMod q)*(p:ZMod q)) = none at hi
      have divis : (q:ℤ) ∣ a + i.val*(N:ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        apply mul_left_cancel₀ hp
        linear_combination slope_none hi
      obtain ⟨u, hu⟩ := divis
      obtain ⟨B, hB, eq⟩ := leftFactor a b hab W hW u (b+i.val*(p:ℤ)) 1 q (by
        linear_combination hab - (p:ℤ)*hu)
      refine ⟨B, hB, ?_⟩
      have h := congrArg (fun z : ℤ => (z : ℝ)) hu
      push_cast at h
      apply GeneralLinearGroup.ext
      intro r s
      rw [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_mul, eq, hW]
      simp only [Dext, matrixD, matrixE, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases r <;> fin_cases s <;> simp <;> first | ring1 | linear_combination (p:ℝ)*h
  | some j =>
    cases i with
    | none =>
      change slope ((p:ZMod q)*(N:ZMod q)) (p:ZMod q) = some j at hi
      have divis : (q:ℤ) ∣ 1 - (N:ℤ)*j.val := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        apply mul_left_cancel₀ hp
        linear_combination slope_some hi
      obtain ⟨t, ht⟩ := divis
      obtain ⟨B, hB, eq⟩ := leftFactor a b hab W hW (q*a) (b-(p:ℤ)*a*j.val) 1 t (by
        linear_combination hab - (p:ℤ)*a*ht)
      refine ⟨B, hB, ?_⟩
      have h := congrArg (fun z : ℤ => (z : ℝ)) ht
      push_cast at h
      apply GeneralLinearGroup.ext
      intro r s
      rw [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_mul, eq, hW]
      simp only [Dext, matrixD, matrixE, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases r <;> fin_cases s <;> simp <;> first | ring1 | linear_combination (p:ℝ)*h
    | some i =>
      change slope ((p:ZMod q)*(a:ZMod q) + (i.val:ZMod q)*((p:ZMod q)*(N:ZMod q))) ((b:ZMod q) + (i.val:ZMod q)*(p:ZMod q)) = some j at hi
      have divis : (q:ℤ) ∣ b+i.val*(p:ℤ)-((p:ℤ)*a+i.val*((p:ℤ)*N))*j.val := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        exact sub_eq_zero.mpr (slope_some hi)
      obtain ⟨v, hv⟩ := divis
      obtain ⟨B, hB, eq⟩ := leftFactor a b hab W hW (a+i.val*(N:ℤ)) v q (1-(N:ℤ)*j.val) (by
        linear_combination hab + (N:ℤ)*hv)
      refine ⟨B, hB, ?_⟩
      have h := congrArg (fun z : ℤ => (z : ℝ)) hv
      push_cast at h
      apply GeneralLinearGroup.ext
      intro r s
      rw [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_mul, eq, hW]
      simp only [Dext, matrixD, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases r <;> fin_cases s <;> simp <;> first | ring1 | linear_combination h

theorem commute (_hp : 0 < p) (hq : q.Prime) (hqn : ¬ q ∣ p*N)
    (a b : ℤ) (hab : (p:ℤ)*a - (N:ℤ)*b = 1)
    (W : GL (Fin 2) ℝ) (hW : W.val = !![(p:ℝ)*a,b; ((p*N:ℕ):ℝ), (p:ℝ)])
    (f : CuspForm (G (p*N)) 2) :
    slashSum q ((f : ℍ → ℂ) ∣[(2 : ℤ)] W) = (slashSum q f) ∣[(2 : ℤ)] W := by
  obtain ⟨e, he, h⟩ := permute hq hqn a b hab W hW
  symm
  unfold slashSum
  rw [SlashAction.sum_slash]
  apply Finset.sum_bijective e he (by simp)
  intro i _
  obtain ⟨B, hB, hBW⟩ := h i
  rw [← SlashAction.slash_mul, hBW, SlashAction.slash_mul, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f B hB]

end HasseWeilCommute
end
end Block4

section Block5
/-
# Trace to a level with one prime removed
Writing pA−NB=1, the p+1 representatives are the p translations used by U
and W with rows (pA,B), (pN,p). Right multiplication by Γ₀(N)
permutes this family modulo left multiplication by Γ₀(pN).
-/

open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup HasseWeilUp
noncomputable section
namespace PrimeTrace

variable {p N : ℕ} [NeZero p]

section Slopes
variable [Fact p.Prime]

private def slope (x y : ZMod p) : Option (Fin p) :=
  if x = 0 then none else some ⟨(y / x).val, ZMod.val_lt _⟩

private lemma slope_none {x y : ZMod p} (h : slope x y = none) : x = 0 := by
  by_contra hn
  simp [slope, hn] at h

private lemma slope_some {x y : ZMod p} {j : Fin p} (h : slope x y = some j) :
    y = x * j.val := by
  by_cases hn : x = 0
  · simp [slope, hn] at h
  · simp only [slope, if_neg hn, Option.some.injEq] at h
    subst j
    rw [ZMod.natCast_zmod_val]
    field_simp

private lemma cross {x y z w : ZMod p} (h : slope x y = slope z w) :
    x * w - y * z = 0 := by
  cases hj : slope z w with
  | none => rw [slope_none (h.trans hj), slope_none hj]; ring
  | some j => rw [slope_some (h.trans hj), slope_some hj]; ring

private lemma inj (a b c d : ZMod p) (hd : a*d-b*c=1) :
    Function.Injective (fun i : Option (Fin p) => match i with
      | none => slope c d
      | some k => slope (a + (k.val : ZMod p)*c) (b + (k.val : ZMod p)*d)) := by
  have neq (i : Fin p) : slope (a + (i.val : ZMod p)*c) (b + (i.val : ZMod p)*d) ≠ slope c d := by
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
    change slope (a + (i.val : ZMod p)*c) (b + (i.val : ZMod p)*d) = slope (a + (j.val : ZMod p)*c) (b + (j.val : ZMod p)*d) → _
    intro h
    have h' := cross h
    have eq : (i.val : ZMod p) = j.val := by
      linear_combination ((j.val : ZMod p) - i.val) * hd - h'
    exact congrArg some (Fin.val_injective (Nat.ModEq.eq_of_lt_of_lt
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq) i.isLt j.isLt))

end Slopes

variable {A B : ℤ}

def Wq (h : (p:ℤ)*A - N*B = 1) : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![(p:ℚ)*A, B; (p:ℚ)*N, p] (by
    have h' : (p:ℚ)*A - N*B = 1 := by exact_mod_cast h
    have hp : (p:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne p
    rw [show Matrix.det !![(p:ℚ)*A, B; (p:ℚ)*N, p] = (p:ℚ) by
      simp [Matrix.det_fin_two]
      linear_combination (p:ℚ)*h']
    exact hp)

def W (h : (p:ℤ)*A - N*B = 1) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.map (Rat.castHom ℝ) (Wq h)

lemma matW (h : (p:ℤ)*A - N*B = 1) :
    (W h).val = !![(p:ℝ)*A, B; (p:ℝ)*N, p] := by
  ext a b
  rw [W, GeneralLinearGroup.map_apply]
  change Rat.castHom ℝ (!![(p:ℚ)*A, B; (p:ℚ)*N, p] a b) = _
  fin_cases a <;> fin_cases b <;> simp

def rep (h : (p:ℤ)*A - N*B = 1) : Option (Fin p) → GL (Fin 2) ℝ
  | none => W h
  | some j => D j

private lemma cast (C : SL(2, ℤ)) (u v : Fin 2) :
    (Matrix.SpecialLinearGroup.mapGL ℝ C).val u v = (C u v : ℝ) := rfl

private lemma factor [Fact p.Prime] (h : (p:ℤ)*A - N*B = 1)
    (x y z w : ℤ) (hz : (z : ZMod N) = 0) (hd : x*w - y*z = 1)
    (X : GL (Fin 2) ℝ)
    (hX : X.val = !![(x:ℝ), y; (p:ℝ)*z, (p:ℝ)*w])
    (j : Option (Fin p)) (hj : slope (x:ZMod p) y = j) :
    ∃ C ∈ G (p*N), X = C * rep h j := by
  cases j with
  | none =>
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp (slope_none hj)
    subst x
    let C : SL(2, ℤ) := ⟨!![(p:ℤ)*t-N*y, A*y-B*t; (p:ℤ)*(z-N*w), (p:ℤ)*A*w-B*z], by
      simp [Matrix.det_fin_two]
      linear_combination hd + ((p:ℤ)*t*w-y*z)*h⟩
    have hC : C ∈ Gamma0 (p*N) := by
      apply Gamma0_mem.mpr
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      change ((↑(p*N):ℤ) ∣ (p:ℤ)*(z-N*w))
      rw [Nat.cast_mul]
      exact mul_dvd_mul_left _ (dvd_sub ((ZMod.intCast_zmod_eq_zero_iff_dvd z N).mp hz)
        (dvd_mul_right _ _))
    refine ⟨_, ⟨C, hC, rfl⟩, ?_⟩
    have h' : (p:ℝ)*A - N*B = 1 := by exact_mod_cast h
    apply GeneralLinearGroup.ext
    intro r s
    simp only [GeneralLinearGroup.coe_mul, hX, rep, matW, Matrix.mul_apply, Fin.sum_univ_two, cast]
    fin_cases r <;> fin_cases s <;> simp [C]
    · linear_combination -(p:ℝ)*t*h'
    · linear_combination -(y:ℝ)*h'
    · linear_combination -(p:ℝ)*z*h'
    · linear_combination -(p:ℝ)*w*h'
  | some j =>
    have divis : (p:ℤ) ∣ y - x*j.val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using sub_eq_zero.mpr (slope_some hj)
    obtain ⟨t, ht⟩ := divis
    let C : SL(2, ℤ) := ⟨!![x,t; (p:ℤ)*z,w-z*j.val], by
      simp [Matrix.det_fin_two]
      linear_combination hd + z*ht⟩
    have hC : C ∈ Gamma0 (p*N) := by
      apply Gamma0_mem.mpr
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      change ((↑(p*N):ℤ) ∣ (p:ℤ)*z)
      rw [Nat.cast_mul]
      exact mul_dvd_mul_left _ ((ZMod.intCast_zmod_eq_zero_iff_dvd z N).mp hz)
    refine ⟨_, ⟨C, hC, rfl⟩, ?_⟩
    have ht' : (y:ℝ) - x*j.val = (p:ℝ)*t := by exact_mod_cast ht
    apply GeneralLinearGroup.ext
    intro r s
    simp only [GeneralLinearGroup.coe_mul, hX, rep, matrixD, Matrix.mul_apply, Fin.sum_univ_two, cast]
    fin_cases r <;> fin_cases s <;> simp [C] <;> first | ring1 | linear_combination ht'

private lemma slope_mul [Fact p.Prime] {k : ZMod p} (hk : k ≠ 0) (x y : ZMod p) :
    slope (k*x) (k*y) = slope x y := by
  simp only [slope, mul_eq_zero, hk, false_or, mul_div_mul_left _ _ hk]

private lemma perm (hp : p.Prime) (h : (p:ℤ)*A - N*B = 1)
    (T : SL(2, ℤ)) (hT : T ∈ Gamma0 N) :
    ∃ e : Option (Fin p) → Option (Fin p), Function.Bijective e ∧ ∀ i,
      ∃ C ∈ G (p*N), rep h i * Matrix.SpecialLinearGroup.mapGL ℝ T = C * rep h (e i) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let a : ℤ := T 0 0
  let b : ℤ := T 0 1
  let c : ℤ := T 1 0
  let d : ℤ := T 1 1
  have hd : a * d - b * c = 1 := by
    simpa only [Matrix.det_fin_two] using T.det_coe
  have hc : (c : ZMod N) = 0 := Gamma0_mem.mp hT
  let e : Option (Fin p) → Option (Fin p) := fun i => match i with
    | none => slope (c : ZMod p) d
    | some k => slope ((a : ZMod p) + (k.val : ZMod p)*c) (b + (k.val : ZMod p)*d)
  have detp : (a : ZMod p) * d - b * c = 1 := by
    simpa using congrArg (fun z : ℤ => (z : ZMod p)) hd
  refine ⟨e, Finite.injective_iff_bijective.mp (inj (p := p) (a:ZMod p) (b:ZMod p) (c:ZMod p) (d:ZMod p) detp), ?_⟩
  intro i
  cases i with
  | none =>
    apply factor h ((p:ℤ)*A*a+B*c) ((p:ℤ)*A*b+B*d) (N*a+c) (N*b+d)
    · simp [hc]
    · linear_combination hd + (a*d-b*c)*h
    · ext r s
      simp only [GeneralLinearGroup.coe_mul, rep, matW, Matrix.mul_apply, Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [a,b,c,d] <;> ring
    · have hB : (B:ZMod p) ≠ 0 := by
        intro hB
        have eq := congrArg (fun z : ℤ => (z : ZMod p)) h
        simp [hB] at eq
      simp [e,slope_mul hB]
  | some i =>
    apply factor h (a+i.val*c) (b+i.val*d) c d hc
    · linear_combination hd
    · ext r s
      simp only [GeneralLinearGroup.coe_mul, rep, matrixD, Matrix.mul_apply, Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [a,b,c,d]
    · simp [e]

private lemma invariant (hp : p.Prime) (h : (p:ℤ)*A - N*B = 1)
    (f : CuspForm (G (p*N)) 2) (γ : GL (Fin 2) ℝ) (hγ : γ ∈ G N) :
    (((f : ℍ → ℂ) ∣[(2:ℤ)] W h) + U p f) ∣[(2:ℤ)] γ =
      ((f : ℍ → ℂ) ∣[(2:ℤ)] W h) + U p f := by
  have total : ((f : ℍ → ℂ) ∣[(2:ℤ)] W h) + U p f =
      ∑ i : Option (Fin p), (f : ℍ → ℂ) ∣[(2:ℤ)] rep h i := by
    rw [Fintype.sum_option]
    rfl
  obtain ⟨T,hT,rfl⟩ := hγ
  obtain ⟨e,he,hc⟩ := perm hp h T hT
  rw [total,SlashAction.sum_slash]
  apply Finset.sum_bijective e he (by simp)
  intro i _
  obtain ⟨C,hC,eq⟩ := hc i
  rw [← SlashAction.slash_mul, eq, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f C hC]

theorem trace (hp : p.Prime) (h : (p:ℤ)*A - N*B = 1) [NeZero N]
    (f : CuspForm (G (p*N)) 2) :
    ∃ g : CuspForm (G N) 2, (g : ℍ → ℂ) = ((f : ℍ → ℂ) ∣[(2:ℤ)] W h) + U p f := by
  let g : CuspForm (G N) 2 := {
    toFun := ((f : ℍ → ℂ) ∣[(2:ℤ)] W h) + U p f
    slash_action_eq' := invariant hp h f
    holo' := ((CuspFormClass.holo f).slash 2 (W h)).add
      (CuspFormClass.holo (up f (dvd_mul_right p N)))
    zero_at_cusps' := by
      intro c hc
      have hc' : IsCusp c (G (p*N)) := by
        rwa [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
      refine OnePoint.IsZeroAt.add ?_ (HasseWeilUp.zero f hc')
      apply OnePoint.IsZeroAt.smul_iff.mp
      apply CuspFormClass.zero_at_cusps
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc ⊢
      obtain ⟨x,rfl⟩ := hc
      exact ⟨Wq h • x, OnePoint.map_smul (Rat.castHom ℝ) (Wq h) x⟩ }
  exact ⟨g,rfl⟩

end PrimeTrace
end
end Block5

section BlockW
open scoped MatrixGroups UpperHalfPlane ModularForm Classical
open Matrix UpperHalfPlane CongruenceSubgroup HasseWeilUp GoodCosets PrimeTrace
noncomputable section

private lemma scalar_act (p : ℕ) (hp : 0 < p) (f : ℍ → ℂ)
    (S : GL (Fin 2) ℝ) (hS : S.val = !![(p : ℝ), 0; 0, (p : ℝ)]) :
    f ∣[(2 : ℤ)] S = f := by
  have detS : S.det.val = (p : ℝ) * p := by
    change S.val.det = _
    rw [hS]
    simp [Matrix.det_fin_two]
  have pos : 0 < S.det.val := by rw [detS]; positivity
  have pn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  funext z
  have h : S • z = z := by
    apply UpperHalfPlane.ext
    rw [coe_smul_of_det_pos pos]
    simp [num, denom, hS, pn]
  rw [ModularForm.slash_apply, h]
  simp [σ, hS, denom, detS, abs_of_pos, Nat.cast_pos, hp]
  field_simp

private lemma invSq {p N : ℕ} (hp : 0 < p) (g : CuspForm (G (p*N)) 2)
    (W : GL (Fin 2) ℝ) (a b : ℤ) (hab : (p : ℤ)*a - N*b = 1)
    (hw : W.val = !![(p : ℝ) * a,b; ((p*N : ℕ) : ℝ), (p : ℝ)]) :
    (g : ℍ → ℂ) ∣[(2 : ℤ)] (W * W) = g := by
  let A : SL(2, ℤ) :=
    ⟨!![(p : ℤ)*a^2 + N*b, b*(a+1); (p : ℤ)*N*(a+1), (N : ℤ)*b + p],
      by
        simp [Matrix.det_fin_two]
        have e := congrArg (fun x : ℤ => x^2) hab
        simp only [one_pow] at e
        linear_combination e⟩
  have ha : A ∈ Gamma0 (p*N) := by
    apply Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact ⟨a+1,by simp [A]⟩
  let S : GL (Fin 2) ℝ := GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, (p : ℝ)]
    (by simp [Matrix.det_fin_two, hp.ne'])
  have hS : S.val = !![(p : ℝ), 0; 0, (p : ℝ)] := rfl
  have he : W * W = SpecialLinearGroup.mapGL ℝ A * S := by
    apply GeneralLinearGroup.ext
    rw [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_mul, hw, hS]
    have cast (i j : Fin 2) : (SpecialLinearGroup.mapGL ℝ A).val i j = (A i j : ℝ) := rfl
    intro i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, cast]
    fin_cases i <;> fin_cases j <;> simp [A] <;> ring
  have mem : SpecialLinearGroup.mapGL ℝ A ∈ G (p*N) := ⟨A, ha, rfl⟩
  rw [he, SlashAction.slash_mul, SlashInvariantFormClass.slash_action_eq g _ mem]
  exact scalar_act p hp _ S hS

private lemma normalizes_W {p M : ℕ} [NeZero p] {x y : ℤ}
    (h : (p : ℤ) * x - (M : ℤ) * y = 1) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 (p * M)) :
    ∃ γ' ∈ Gamma0 (p * M),
      Matrix.SpecialLinearGroup.mapGL ℝ γ' * W h = W h * Matrix.SpecialLinearGroup.mapGL ℝ γ := by
  let a : ℤ := γ 0 0
  let b : ℤ := γ 0 1
  let c : ℤ := γ 1 0
  let d : ℤ := γ 1 1
  have hd : a * d - b * c = 1 := by simpa only [Matrix.det_fin_two] using γ.det_coe
  have hc : ((p * M : ℕ) : ℤ) ∣ c := (ZMod.intCast_zmod_eq_zero_iff_dvd c (p * M)).mp (Gamma0_mem.mp hγ)
  obtain ⟨k, hk⟩ := hc
  push_cast at hk
  let e00 : ℤ := p * x * a + p * M * y * k - p * M * x * b - M * y * d
  let e01 : ℤ := -x * y * a - M * y ^ 2 * k + p * x ^ 2 * b + x * y * d
  let e10 : ℤ := (p * M : ℤ) * (a + p * k - M * b - d)
  let e11 : ℤ := -M * y * a - p * M * y * k + p * M * x * b + p * x * d
  have hd' : a * d - b * ((p : ℤ) * M * k) = 1 := by rw [← hk]; exact hd
  have hdet' : e00 * e11 - e01 * e10 = 1 := by
    calc e00 * e11 - e01 * e10
        = ((p : ℤ) * x - (M : ℤ) * y) ^ 2 * (a * d - b * ((p : ℤ) * M * k)) := by
          dsimp [e00, e01, e10, e11]; ring
      _ = 1 := by rw [h, hd']; ring
  let γ' : SL(2, ℤ) := ⟨!![e00, e01; e10, e11], by simpa [Matrix.det_fin_two] using hdet'⟩
  have hγ' : γ' ∈ Gamma0 (p * M) := by
    rw [Gamma0_mem]
    change (e10 : ZMod (p * M)) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul]
    exact dvd_mul_right _ _
  refine ⟨γ', hγ', ?_⟩
  have cast (C : SL(2, ℤ)) (u v : Fin 2) :
      (Matrix.SpecialLinearGroup.mapGL ℝ C).val u v = (C u v : ℝ) := rfl
  have hkR : (c : ℝ) = (p : ℝ) * (M : ℝ) * (k : ℝ) := by exact_mod_cast hk
  have hR : (p : ℝ) * (x : ℝ) - (M : ℝ) * (y : ℝ) = 1 := by exact_mod_cast h
  apply GeneralLinearGroup.ext
  intro r s
  simp only [GeneralLinearGroup.coe_mul, matW, Matrix.mul_apply, Fin.sum_univ_two, cast]
  fin_cases r <;> fin_cases s <;>
    simp [γ', e00, e01, e10, e11, a, b, c, d, hkR]
  · linear_combination ((M : ℝ) * (k : ℝ) * (p : ℝ) * (y : ℝ) + (a : ℝ) * (p : ℝ) * (x : ℝ)) * hR
  · linear_combination ((b : ℝ) * (p : ℝ) * (x : ℝ) + (d : ℝ) * (y : ℝ)) * hR
  · linear_combination ((M : ℝ) * (a : ℝ) * (p : ℝ) + (M : ℝ) * (k : ℝ) * (p : ℝ) ^ 2) * hR
  · linear_combination ((M : ℝ) * (b : ℝ) * (p : ℝ) + (d : ℝ) * (p : ℝ)) * hR

private def translateW {p M : ℕ} [NeZero p] [NeZero M] {x y : ℤ}
    (h : (p : ℤ) * x - (M : ℤ) * y = 1) (f : CuspForm (G (p * M)) 2) :
    CuspForm (G (p * M)) 2 where
  toFun := (f : ℍ → ℂ) ∣[(2 : ℤ)] W h
  slash_action_eq' γ hγ := by
    obtain ⟨A, hA, rfl⟩ := hγ
    obtain ⟨A', hA', hAA'⟩ := normalizes_W h A hA
    have hmem : Matrix.SpecialLinearGroup.mapGL ℝ A' ∈ G (p * M) := ⟨A', hA', rfl⟩
    rw [← SlashAction.slash_mul, ← hAA', SlashAction.slash_mul,
      SlashInvariantFormClass.slash_action_eq f _ hmem]
  holo' := (CuspFormClass.holo f).slash 2 (W h)
  zero_at_cusps' := by
    intro c hc
    apply OnePoint.IsZeroAt.smul_iff.mp
    apply CuspFormClass.zero_at_cusps
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc ⊢
    obtain ⟨z, rfl⟩ := hc
    exact ⟨Wq h • z, OnePoint.map_smul (Rat.castHom ℝ) (Wq h) z⟩

private lemma coe_translateW {p M : ℕ} [NeZero p] [NeZero M] {x y : ℤ}
    (h : (p : ℤ) * x - (M : ℤ) * y = 1) (f : CuspForm (G (p * M)) 2) :
    (translateW h f : ℍ → ℂ) = (f : ℍ → ℂ) ∣[(2 : ℤ)] W h :=
  rfl

private lemma translateW_apply {p M : ℕ} [NeZero p] [NeZero M] {x y : ℤ}
    (h : (p : ℤ) * x - (M : ℤ) * y = 1) (f : CuspForm (G (p * M)) 2) (τ : ℍ) :
    translateW h f τ =
      (p : ℂ) * ((((p * M : ℕ) : ℂ) * (τ : ℂ) + (p : ℂ)) ^ 2)⁻¹ *
        f (ofComplex ((((p : ℂ) * (x : ℂ)) * (τ : ℂ) + (y : ℂ)) /
          (((p * M : ℕ) : ℂ) * (τ : ℂ) + (p : ℂ)))) := by
  have hR : (p : ℝ) * (x : ℝ) - (M : ℝ) * (y : ℝ) = 1 := by exact_mod_cast h
  have hdet : (W h).det.val = (p : ℝ) := by
    change (W h).val.det = (p : ℝ)
    simp only [matW, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination (p : ℝ) * hR
  have hpos : 0 < (W h).det.val := by rw [hdet]; exact_mod_cast NeZero.pos p
  have hsmul : ((W h • τ : ℍ) : ℂ) =
      (((p : ℂ) * (x : ℂ)) * (τ : ℂ) + (y : ℂ)) / ((((p * M : ℕ) : ℂ)) * (τ : ℂ) + (p : ℂ)) := by
    rw [coe_smul_of_det_pos hpos]
    simp [num, denom, matW]
  have him : 0 < ((((p : ℂ) * (x : ℂ)) * (τ : ℂ) + (y : ℂ)) /
      ((((p * M : ℕ) : ℂ)) * (τ : ℂ) + (p : ℂ))).im := by
    rw [← hsmul]
    exact (W h • τ).im_pos
  have hpt : W h • τ = ofComplex ((((p : ℂ) * (x : ℂ)) * (τ : ℂ) + (y : ℂ)) /
      ((((p * M : ℕ) : ℂ)) * (τ : ℂ) + (p : ℂ))) := by
    ext
    rw [hsmul, ofComplex_apply_of_im_pos him]
  change ((f : ℍ → ℂ) ∣[(2 : ℤ)] W h) τ = _
  rw [ModularForm.slash_apply, hpt]
  have hp_pos_R : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  simp only [σ, hpos, hdet, hp_pos_R, ↓reduceIte, ContinuousAlgEquiv.refl_apply, abs_of_pos hp_pos_R,
    denom, matW, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Int.reduceSub, zpow_one, _root_.zpow_neg, zpow_two,
    Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_intCast]
  push_cast
  ring

private lemma slashSum_apply {q : ℕ} [NeZero q] (f : ℍ → ℂ) (τ : ℍ) :
    slashSum q f τ =
      (q : ℂ) * f (ofComplex ((q : ℂ) * (τ : ℂ))) +
        ((q : ℂ)⁻¹) * ∑ j ∈ Finset.range q, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (q : ℂ))) := by
  unfold slashSum
  rw [Finset.sum_apply, Fintype.sum_option]
  have hE : (f ∣[(2 : ℤ)] Dext (none : Option (Fin q))) τ =
      (q : ℂ) * f (ofComplex ((q : ℂ) * (τ : ℂ))) := by
    have hdet : (E q).det.val = (q : ℝ) := by
      change (E q).val.det = (q : ℝ)
      simp only [matrixE, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hpos : 0 < (E q).det.val := by rw [hdet]; exact_mod_cast NeZero.pos q
    have hsmul : ((E q • τ : ℍ) : ℂ) = (q : ℂ) * (τ : ℂ) := by
      rw [coe_smul_of_det_pos hpos]; simp [num, denom, matrixE]
    have him : 0 < ((q : ℂ) * (τ : ℂ)).im := by rw [← hsmul]; exact (E q • τ).im_pos
    have hpt : E q • τ = ofComplex ((q : ℂ) * (τ : ℂ)) := by
      ext; rw [hsmul, ofComplex_apply_of_im_pos him]
    change (f ∣[(2 : ℤ)] E q) τ = _
    rw [ModularForm.slash_apply, hpt]
    have hq_pos_R : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
    simp only [σ, hpos, hdet, hq_pos_R, ↓reduceIte, ContinuousAlgEquiv.refl_apply, abs_of_pos hq_pos_R,
      denom, matrixE, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Int.reduceSub, zpow_one, _root_.zpow_neg, zpow_two,
      Complex.ofReal_natCast, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, zero_add,
      one_pow, inv_one, mul_one]
    ring
  rw [hE]
  congr 1
  simp only [Dext, Finset.sum_apply, slashD]
  rw [← Finset.sum_div, div_eq_inv_mul]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun j => f (ofComplex (((τ : ℂ) + (j : ℂ)) / (q : ℂ))))]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have him : 0 < (((τ : ℂ) + (i.val : ℂ)) / (q : ℂ)).im := by
    rw [← actD i τ]; exact (D i • τ).im_pos
  ext
  rw [actD, ofComplex_apply_of_im_pos him]

private lemma U_apply {p : ℕ} [NeZero p] (f : ℍ → ℂ) (τ : ℍ) :
    U p f τ =
      ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) := by
  unfold U
  simp only [Finset.sum_apply, slashD]
  rw [← Finset.sum_div, div_eq_inv_mul]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun j => f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))))]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have him : 0 < (((τ : ℂ) + (i.val : ℂ)) / (p : ℂ)).im := by
    rw [← actD i τ]; exact (D i • τ).im_pos
  ext
  rw [actD, ofComplex_apply_of_im_pos him]

private lemma sum_double_range_comm {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (F : ℕ → ℂ) :
    ∑ k ∈ Finset.range q, ∑ j ∈ Finset.range p, F (k + q * j) =
      ∑ j ∈ Finset.range p, ∑ k ∈ Finset.range q, F (j + p * k) := by
  have h1 : ∑ k ∈ Finset.range q, ∑ j ∈ Finset.range p, F (k + q * j) =
      ∑ m ∈ Finset.range (q * p), F m := by
    rw [← Finset.sum_product']
    refine Finset.sum_nbij (fun x : ℕ × ℕ => x.1 + q * x.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx; simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hx ⊢; nlinarith
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hx hy
      have hmod : (x.1 + q * x.2) % q = (y.1 + q * y.2) % q := congrArg (· % q) hxy
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at hmod
      have hdiv : (x.1 + q * x.2) / q = (y.1 + q * y.2) / q := congrArg (· / q) hxy
      rw [Nat.add_mul_div_left _ _ hq, Nat.add_mul_div_left _ _ hq,
        Nat.div_eq_of_lt hx.1, Nat.div_eq_of_lt hy.1, zero_add, zero_add] at hdiv
      exact Prod.ext hmod hdiv
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_range] at hm
      refine ⟨(m % q, m / q), ?_, Nat.mod_add_div m q⟩
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
      exact ⟨Nat.mod_lt m hq, Nat.div_lt_of_lt_mul (by linarith)⟩
  have h2 : ∑ j ∈ Finset.range p, ∑ k ∈ Finset.range q, F (j + p * k) =
      ∑ m ∈ Finset.range (p * q), F m := by
    rw [← Finset.sum_product']
    refine Finset.sum_nbij (fun x : ℕ × ℕ => x.1 + p * x.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx; simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hx ⊢; nlinarith
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hx hy
      have hmod : (x.1 + p * x.2) % p = (y.1 + p * y.2) % p := congrArg (· % p) hxy
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at hmod
      have hdiv : (x.1 + p * x.2) / p = (y.1 + p * y.2) / p := congrArg (· / p) hxy
      rw [Nat.add_mul_div_left _ _ hp, Nat.add_mul_div_left _ _ hp,
        Nat.div_eq_of_lt hx.1, Nat.div_eq_of_lt hy.1, zero_add, zero_add] at hdiv
      exact Prod.ext hmod hdiv
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_range] at hm
      refine ⟨(m % p, m / p), ?_, Nat.mod_add_div m p⟩
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
      exact ⟨Nat.mod_lt m hp, Nat.div_lt_of_lt_mul (by linarith)⟩
  rw [h1, h2, Nat.mul_comm]

private lemma hecke_comm_U {N p q : ℕ} [NeZero N] (hp : p.Prime) (hq : q.Prime) (hcop : p.Coprime q)
    (f : CuspForm (G N) 2) (μ : ℂ)
    (hf : ∀ τ : ℍ,
      (q : ℂ) * f (ofComplex ((q : ℂ) * (τ : ℂ))) +
        ((q : ℂ)⁻¹) * ∑ k ∈ Finset.range q, f (ofComplex (((τ : ℂ) + (k : ℂ)) / (q : ℂ))) =
        μ * f τ)
    (g : ℍ → ℂ)
    (hg : ∀ τ : ℍ, g τ =
      ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))))
    (τ : ℍ) :
    (q : ℂ) * g (ofComplex ((q : ℂ) * (τ : ℂ))) +
      ((q : ℂ)⁻¹) * ∑ k ∈ Finset.range q, g (ofComplex (((τ : ℂ) + (k : ℂ)) / (q : ℂ))) =
      μ * g τ := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hper : Function.Periodic ((f : ℍ → ℂ) ∘ ofComplex) (1 : ℂ) := by
    have h1 : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
    simpa using SlashInvariantFormClass.periodic_comp_ofComplex f h1
  have him_qτ : 0 < ((q : ℂ) * (τ : ℂ)).im := by
    rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos hq_pos τ.im_pos
  have him_div_p : ∀ j : ℕ, 0 < (((τ : ℂ) + (j : ℂ)) / (p : ℂ)).im := fun j => by
    rw [div_eq_mul_inv, Complex.mul_im]
    have hinv_im : ((p : ℂ)⁻¹).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
    have hinv_re : ((p : ℂ)⁻¹).re = (p : ℝ)⁻¹ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hinv_im, hinv_re, mul_zero, zero_add, Complex.add_im, Complex.natCast_im, add_zero]
    exact mul_pos τ.im_pos (inv_pos.mpr hp_pos)
  have him_div_q : ∀ k : ℕ, 0 < (((τ : ℂ) + (k : ℂ)) / (q : ℂ)).im := fun k => by
    rw [div_eq_mul_inv, Complex.mul_im]
    have hinv_im : ((q : ℂ)⁻¹).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
    have hinv_re : ((q : ℂ)⁻¹).re = (q : ℝ)⁻¹ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hinv_im, hinv_re, mul_zero, zero_add, Complex.add_im, Complex.natCast_im, add_zero]
    exact mul_pos τ.im_pos (inv_pos.mpr hq_pos)
  have hterm1 : (q : ℂ) * g (ofComplex ((q : ℂ) * (τ : ℂ))) =
      ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
        (q : ℂ) * f (ofComplex ((q : ℂ) * (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)) : ℂ))) := by
    rw [hg, ofComplex_apply_of_im_pos him_qτ, mul_left_comm, Finset.mul_sum]
    congr 1
    symm
    refine Finset.sum_nbij (fun j : ℕ => (q * j) % p) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hp.pos))
    · intro j₁ hj₁ j₂ hj₂ hmod
      simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_left_of_coprime hcop hmod) hj₁ hj₂
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_range] at hr
      let : NeZero p := ⟨hp.ne_zero⟩
      obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime q p).mpr hcop.symm
      let j : ℕ := ((u⁻¹ : (ZMod p)ˣ).val * (r : ZMod p)).val
      refine ⟨j, Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt _)), ?_⟩
      have hj_zmod : (j : ZMod p) = (u⁻¹ : (ZMod p)ˣ).val * (r : ZMod p) := ZMod.natCast_zmod_val _
      have hprod : ((q * j : ℕ) : ZMod p) = (r : ZMod p) := by
        push_cast
        rw [hj_zmod, ← hu, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      have hmod : q * j ≡ r [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hprod
      rw [Nat.ModEq, Nat.mod_eq_of_lt hr] at hmod
      exact hmod
    · intro j _
      congr 1
      rw [ofComplex_apply_of_im_pos (him_div_p j)]
      have hdiv : q * j = p * (q * j / p) + (q * j) % p := (Nat.div_add_mod (q * j) p).symm
      have harg : (q : ℂ) * (((τ : ℂ) + (j : ℂ)) / (p : ℂ)) =
          ((q : ℂ) * (τ : ℂ) + (((q * j) % p : ℕ) : ℂ)) / (p : ℂ) +
            ((q * j / p : ℕ) : ℂ) * (1 : ℂ) := by
        have hdivC : (q : ℂ) * (j : ℂ) =
            (p : ℂ) * ((q * j / p : ℕ) : ℂ) + (((q * j) % p : ℕ) : ℂ) := by exact_mod_cast hdiv
        field_simp [hp0]; linear_combination hdivC
      rw [harg]
      exact hper.nat_mul (q * j / p) _
  have hterm2 :
      ((q : ℂ)⁻¹) * ∑ k ∈ Finset.range q, g (ofComplex (((τ : ℂ) + (k : ℂ)) / (q : ℂ))) =
      ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
        ((q : ℂ)⁻¹) * ∑ k ∈ Finset.range q,
          f (ofComplex (((ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)) : ℂ) + (k : ℂ)) / (q : ℂ))) := by
    simp_rw [hg]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc, mul_comm ((q : ℂ)⁻¹), mul_assoc]
    congr 2
    have hL : ∑ k ∈ Finset.range q, ∑ j ∈ Finset.range p,
        f (ofComplex (((ofComplex (((τ : ℂ) + (k : ℂ)) / (q : ℂ)) : ℂ) + (j : ℂ)) / (p : ℂ))) =
        ∑ k ∈ Finset.range q, ∑ j ∈ Finset.range p,
          f (ofComplex (((τ : ℂ) + ((k + q * j : ℕ) : ℂ)) / ((p : ℂ) * (q : ℂ)))) := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      rw [ofComplex_apply_of_im_pos (him_div_q k)]; congr 2; push_cast; field_simp [hp0, hq0]; ring
    have hR : ∑ j ∈ Finset.range p, ∑ k ∈ Finset.range q,
        f (ofComplex (((ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)) : ℂ) + (k : ℂ)) / (q : ℂ))) =
        ∑ j ∈ Finset.range p, ∑ k ∈ Finset.range q,
          f (ofComplex (((τ : ℂ) + ((j + p * k : ℕ) : ℂ)) / ((p : ℂ) * (q : ℂ)))) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [ofComplex_apply_of_im_pos (him_div_p j)]; congr 2; push_cast; field_simp [hp0, hq0]; ring
    rw [hL, hR]
    exact sum_double_range_comm hp.pos hq.pos
      (fun m => f (ofComplex (((τ : ℂ) + (m : ℂ)) / ((p : ℂ) * (q : ℂ)))))
  rw [hterm1, hterm2, ← mul_add, ← Finset.sum_add_distrib]
  have hsum_eq : ∑ j ∈ Finset.range p,
      ((q : ℂ) * f (ofComplex ((q : ℂ) * (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)) : ℂ))) +
        ((q : ℂ)⁻¹) * ∑ k ∈ Finset.range q,
          f (ofComplex (((ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)) : ℂ) + (k : ℂ)) / (q : ℂ)))) =
      ∑ j ∈ Finset.range p, μ * f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) :=
    Finset.sum_congr rfl fun j _ => hf (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))
  rw [hsum_eq, ← Finset.mul_sum, hg τ]
  ring

end
end BlockW
end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H4_R1_H1

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup in
open scoped ModularForm Classical in
theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H4_R1.H1 := by
  intro N p hN hp hpN _ x y hbez f
  have hM_pos : 0 < N / p := Nat.div_pos (Nat.le_of_dvd hN hpN) hp.pos
  have hN_eq : p * (N / p) = N := Nat.mul_div_cancel' hpN
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero (N / p) := ⟨hM_pos.ne'⟩
  haveI : NeZero N := ⟨hN.ne'⟩
  let f' : CuspForm (OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H4_R1_H1.HasseWeilUp.G (p * (N / p))) 2 :=
    f.copy f rfl (by rw [hN_eq])
  let g' := OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H4_R1_H1.translateW hbez f'
  let g : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2 := g'.copy g' rfl (by rw [hN_eq])
  obtain ⟨h, hh⟩ := OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H4_R1_H1.PrimeTrace.trace hp hbez g'
  have hg_eq : ∀ τ : ℍ, g τ =
      (p : ℂ) * (((N : ℂ) * (τ : ℂ) + (p : ℂ)) ^ 2)⁻¹ *
        f (ofComplex ((((p : ℂ) * (x : ℂ)) * (τ : ℂ) + (y : ℂ)) /
          ((N : ℂ) * (τ : ℂ) + (p : ℂ)))) := fun τ => by
    have h1 := OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H4_R1_H1.translateW_apply hbez f' τ
    change g' τ = _
    rw [h1]
    simp only [hN_eq]
    rfl
  have hgg : ((g' : ℍ → ℂ) ∣[(2 : ℤ)] OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H4_R1_H1.PrimeTrace.W hbez) = f' := by
    change ((f' : ℍ → ℂ) ∣[(2 : ℤ)] OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H4_R1_H1.PrimeTrace.W hbez)
      ∣[(2 : ℤ)] OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H4_R1_H1.PrimeTrace.W hbez = f'
    rw [← SlashAction.slash_mul]
    exact OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H4_R1_H1.invSq hp.pos f' _ x y hbez
      (by simpa [Nat.cast_mul] using OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H4_R1_H1.PrimeTrace.matW hbez)
  have hh_eq : ∀ τ : ℍ, h τ = f τ +
      ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, g (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) := fun τ => by
    have h1 : h τ = f' τ + OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H4_R1_H1.HasseWeilUp.U p g' τ := by
      have hfun := congrFun hh τ
      rw [Pi.add_apply, hgg] at hfun
      exact hfun
    rw [h1, OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H4_R1_H1.U_apply]
    rfl
  refine ⟨g, h, hg_eq, hh_eq, fun q hq hqN μ hf_eig τ => ?_⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have hqN' : ¬ q ∣ p * (N / p) := by rwa [hN_eq]
  have hf_slash : OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H4_R1_H1.GoodCosets.slashSum q f' = μ • (f' : ℍ → ℂ) := by
    funext z
    rw [OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H4_R1_H1.slashSum_apply]
    exact hf_eig z
  have hg_slash : OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H4_R1_H1.GoodCosets.slashSum q g' = μ • (g' : ℍ → ℂ) := by
    have hcomm := OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H4_R1_H1.HasseWeilCommute.commute
      hp.pos hq hqN' x y hbez _
      (by simpa [Nat.cast_mul] using OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H4_R1_H1.PrimeTrace.matW hbez) f'
    have hdet : 0 < (OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H4_R1_H1.PrimeTrace.W hbez).det.val := by
      have hR : (p : ℝ) * (x : ℝ) - ((N / p : ℕ) : ℝ) * (y : ℝ) = 1 := by
        have h1 := congrArg (fun z : ℤ => (z : ℝ)) hbez
        push_cast at h1
        exact h1
      have hd : (OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H4_R1_H1.PrimeTrace.W hbez).val.det = (p : ℝ) := by
        simp only [OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H4_R1_H1.PrimeTrace.matW,
          Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        linear_combination (p : ℝ) * hR
      change 0 < (OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H4_R1_H1.PrimeTrace.W hbez).val.det
      rw [hd]; exact_mod_cast hp.pos
    have hσ : UpperHalfPlane.σ (OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H4_R1_H1.PrimeTrace.W hbez) μ = μ := by
      simp only [UpperHalfPlane.σ, hdet, ↓reduceIte, ContinuousAlgEquiv.refl_apply]
    dsimp only [g']
    rw [OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H4_R1_H1.coe_translateW,
      hcomm, hf_slash, ModularForm.smul_slash, hσ]
  have hg_eig : ∀ z : ℍ,
      (q : ℂ) * g (ofComplex ((q : ℂ) * (z : ℂ))) +
        ((q : ℂ)⁻¹) * ∑ k ∈ Finset.range q, g (ofComplex (((z : ℂ) + (k : ℂ)) / (q : ℂ))) =
        μ * g z := fun z => by
    have h1 := congrFun hg_slash z
    rw [OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H4_R1_H1.slashSum_apply] at h1
    exact h1
  have hcop : p.Coprime q := by
    refine hp.coprime_iff_not_dvd.mpr ?_
    intro hpq
    exact hqN ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq ▸ hpN)
  have hUg_eig := OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H4_R1_H1.hecke_comm_U
    hp hq hcop g μ hg_eig
    (fun z => ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, g (ofComplex (((z : ℂ) + (j : ℂ)) / (p : ℂ))))
    (fun _ => rfl) τ
  have hfτ := hf_eig τ
  simp_rw [hh_eq]
  rw [mul_add, Finset.sum_add_distrib, mul_add]
  linear_combination hfτ + hUg_eig
