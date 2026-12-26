import OMAStatements.S_mo_487343
import Mathlib

namespace OMA.P_mo_487343

open OMA.S_mo_487343

lemma dual_ext {x y : DualNumber ℝ} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  TrivSqZeroExt.ext h1 h2

def dmk (a b : ℝ) : DualNumber ℝ := ⟨a, b⟩

@[simp] lemma dmk_fst (a b : ℝ) : (dmk a b).fst = a := rfl
@[simp] lemma dmk_snd (a b : ℝ) : (dmk a b).snd = b := rfl

lemma dmk_mul (a b c d : ℝ) : dmk a b * dmk c d = dmk (a * c) (a * d + b * c) := by
  apply dual_ext
  · exact TrivSqZeroExt.fst_mul (dmk a b) (dmk c d)
  · have h := TrivSqZeroExt.snd_mul (dmk a b) (dmk c d)
    simp only [smul_eq_mul] at h
    exact h

lemma dmk_add (a b c d : ℝ) : dmk a b + dmk c d = dmk (a + c) (b + d) := by
  apply dual_ext <;> rfl

lemma hClass_eq : hClass = dmk 0 1 := rfl

lemma hClass_sq : hClass ^ 2 = 0 := by
  rw [sq, hClass_eq, dmk_mul]
  apply dual_ext <;> simp [dmk]

lemma p1Prod_eq (d : ℕ) (ħ : ℝ) (hħ : ħ ≠ 0) :
    p1Prod d ħ = dmk ((d.factorial : ℝ) * ħ ^ d) ((d.factorial : ℝ) * ħ ^ (d - 1) * harm d) := by
  induction d with
  | zero =>
    apply dual_ext <;> simp [p1Prod, harm, dmk]
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp [Finset.mem_Icc]; omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp [Finset.mem_Icc]
    have hprod : p1Prod (n + 1) ħ = (hClass + dmk (((n + 1 : ℕ) : ℝ) * ħ) 0) * p1Prod n ħ := by
      unfold p1Prod; rw [hIcc, Finset.prod_insert hnotmem]; rfl
    have hharm : harm (n + 1) = 1 / ((n + 1 : ℕ) : ℝ) + harm n := by
      unfold harm; rw [hIcc, Finset.sum_insert hnotmem]
    rw [hprod, ih, hharm, hClass_eq, dmk_add, dmk_mul]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    apply dual_ext
    · change (0 + ((n + 1 : ℕ) : ℝ) * ħ) * ((n.factorial : ℝ) * ħ ^ n) =
        ((n + 1).factorial : ℝ) * ħ ^ (n + 1)
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]; ring
    · change (0 + ((n + 1 : ℕ) : ℝ) * ħ) * ((n.factorial : ℝ) * ħ ^ (n - 1) * harm n) +
        (1 + 0) * ((n.factorial : ℝ) * ħ ^ n) =
        ((n + 1).factorial : ℝ) * ħ ^ (n + 1 - 1) * (1 / ((n + 1 : ℕ) : ℝ) + harm n)
      cases n with
      | zero => simp [harm]
      | succ k =>
        rw [show k + 1 + 1 - 1 = k + 1 from rfl, show k + 1 - 1 = k from rfl,
          Nat.factorial_succ (k + 1), Nat.cast_mul, pow_succ ħ k]
        field_simp [hn1, hħ]; ring

lemma p1Prod_sq (d : ℕ) (ħ : ℝ) (hħ : ħ ≠ 0) :
    p1Prod d ħ ^ 2 =
      dmk ((d.factorial : ℝ) ^ 2 * ħ ^ (2 * d))
        (2 * (d.factorial : ℝ) ^ 2 * ħ ^ (2 * d - 1) * harm d) := by
  rw [sq, p1Prod_eq d ħ hħ, dmk_mul]
  apply dual_ext
  · change ((d.factorial : ℝ) * ħ ^ d) * ((d.factorial : ℝ) * ħ ^ d) =
      (d.factorial : ℝ) ^ 2 * ħ ^ (2 * d)
    rw [two_mul, pow_add]; ring
  · change ((d.factorial : ℝ) * ħ ^ d) * ((d.factorial : ℝ) * ħ ^ (d - 1) * harm d) +
      ((d.factorial : ℝ) * ħ ^ (d - 1) * harm d) * ((d.factorial : ℝ) * ħ ^ d) =
      2 * (d.factorial : ℝ) ^ 2 * ħ ^ (2 * d - 1) * harm d
    cases d with
    | zero => simp [harm]
    | succ k =>
      have hp : ħ ^ (2 * (k + 1) - 1) = ħ ^ (k + 1) * ħ ^ k := by
        rw [← pow_add]; congr 1; omega
      have hp2 : ħ ^ (k + 1) = ħ ^ k * ħ := pow_succ ħ k
      rw [show k + 1 - 1 = k from rfl, hp, hp2]; ring

lemma p1Prod_sq_mul_inv (d : ℕ) (ħ : ℝ) (hħ : ħ ≠ 0) :
    p1Prod d ħ ^ 2 * p1InvSq d ħ = 1 := by
  rw [p1Prod_sq d ħ hħ]
  have hinv : p1InvSq d ħ = dmk (1 / ((d.factorial : ℝ) ^ 2 * ħ ^ (2 * d)))
      (-(2 * harm d) / ((d.factorial : ℝ) ^ 2 * ħ ^ (2 * d + 1))) := rfl
  rw [hinv, dmk_mul]
  have hf : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hp : ħ ^ (2 * d) ≠ 0 := pow_ne_zero _ hħ
  apply dual_ext
  · change ((d.factorial : ℝ) ^ 2 * ħ ^ (2 * d)) *
      (1 / ((d.factorial : ℝ) ^ 2 * ħ ^ (2 * d))) = 1
    field_simp [hf, hp]
  · change ((d.factorial : ℝ) ^ 2 * ħ ^ (2 * d)) *
        (-(2 * harm d) / ((d.factorial : ℝ) ^ 2 * ħ ^ (2 * d + 1))) +
      (2 * (d.factorial : ℝ) ^ 2 * ħ ^ (2 * d - 1) * harm d) *
        (1 / ((d.factorial : ℝ) ^ 2 * ħ ^ (2 * d))) = 0
    cases d with
    | zero => simp [harm]
    | succ k =>
      have hp1 : ħ ^ (2 * (k + 1) + 1) = ħ ^ (2 * (k + 1)) * ħ := pow_succ ħ _
      have hp2 : ħ ^ (2 * (k + 1)) = ħ ^ (2 * (k + 1) - 1) * ħ := by
        rw [← pow_succ]; congr 1
      have hp3 : ħ ^ (2 * (k + 1) - 1) ≠ 0 := pow_ne_zero _ hħ
      rw [hp1, hp2]
      field_simp [hf, hp3, hħ]
      ring

lemma p1Term_eq (d : ℕ) (t₀ t₁ ħ : ℝ) (hħ : ħ ≠ 0) :
    p1Term d t₀ t₁ ħ =
      dmk (Real.exp (t₀ / ħ) * Real.exp ((d : ℝ) * t₁) / ((d.factorial : ℝ) ^ 2 * ħ ^ (2 * d)))
        (Real.exp (t₀ / ħ) * Real.exp ((d : ℝ) * t₁) * (t₁ - 2 * harm d) /
          ((d.factorial : ℝ) ^ 2 * ħ ^ (2 * d + 1))) := by
  have hf : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hp : ħ ^ (2 * d) ≠ 0 := pow_ne_zero _ hħ
  have hp1 : ħ ^ (2 * d + 1) = ħ ^ (2 * d) * ħ := pow_succ ħ _
  have ht : p1Term d t₀ t₁ ħ =
      dmk (Real.exp (t₀ / ħ)) (Real.exp (t₀ / ħ) * (t₁ / ħ)) *
      dmk (Real.exp ((d : ℝ) * t₁)) 0 *
      dmk (1 / ((d.factorial : ℝ) ^ 2 * ħ ^ (2 * d)))
        (-(2 * harm d) / ((d.factorial : ℝ) ^ 2 * ħ ^ (2 * d + 1))) := rfl
  rw [ht, dmk_mul, dmk_mul]
  apply dual_ext
  · simp only [dmk_fst]
    ring
  · simp only [dmk_snd]
    rw [hp1]
    field_simp [hf, hp, hħ]
    ring

lemma p1Term_step (d : ℕ) (t₀ t₁ ħ : ℝ) (hħ : ħ ≠ 0) :
    (hClass + dmk (((d + 1 : ℕ) : ℝ) * ħ) 0) ^ 2 * p1Term (d + 1) t₀ t₁ ħ =
      dmk (Real.exp t₁) 0 * p1Term d t₀ t₁ ħ := by
  have hf : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hp : ħ ^ (2 * d) ≠ 0 := pow_ne_zero _ hħ
  have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
    ext k; simp [Finset.mem_Icc]; omega
  have hnotmem : d + 1 ∉ Finset.Icc 1 d := by simp [Finset.mem_Icc]
  have hharm : harm (d + 1) = 1 / ((d + 1 : ℕ) : ℝ) + harm d := by
    unfold harm; rw [hIcc, Finset.sum_insert hnotmem]
  have hexp : Real.exp (((d + 1 : ℕ) : ℝ) * t₁) = Real.exp t₁ * Real.exp ((d : ℝ) * t₁) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have hfact : ((d + 1).factorial : ℝ) = ((d + 1 : ℕ) : ℝ) * (d.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hpow2 : ħ ^ (2 * (d + 1)) = ħ ^ (2 * d) * ħ ^ 2 := by
    rw [← pow_add]; congr 1
  have hpow3 : ħ ^ (2 * (d + 1) + 1) = ħ ^ (2 * d) * ħ ^ 3 := by
    rw [← pow_add]; congr 1
  have hpow1 : ħ ^ (2 * d + 1) = ħ ^ (2 * d) * ħ := pow_succ ħ _
  rw [p1Term_eq (d + 1) t₀ t₁ ħ hħ, p1Term_eq d t₀ t₁ ħ hħ, sq, hClass_eq, dmk_add, dmk_mul,
    dmk_mul, dmk_mul]
  apply dual_ext
  · change ((0 + ((d + 1 : ℕ) : ℝ) * ħ) * (0 + ((d + 1 : ℕ) : ℝ) * ħ)) *
      (Real.exp (t₀ / ħ) * Real.exp (((d + 1 : ℕ) : ℝ) * t₁) /
        (((d + 1).factorial : ℝ) ^ 2 * ħ ^ (2 * (d + 1)))) =
      Real.exp t₁ * (Real.exp (t₀ / ħ) * Real.exp ((d : ℝ) * t₁) /
        ((d.factorial : ℝ) ^ 2 * ħ ^ (2 * d)))
    rw [hexp, hfact, hpow2]
    field_simp [hf, hd1, hp, hħ]
    ring
  · change ((0 + ((d + 1 : ℕ) : ℝ) * ħ) * (0 + ((d + 1 : ℕ) : ℝ) * ħ)) *
        (Real.exp (t₀ / ħ) * Real.exp (((d + 1 : ℕ) : ℝ) * t₁) * (t₁ - 2 * harm (d + 1)) /
          (((d + 1).factorial : ℝ) ^ 2 * ħ ^ (2 * (d + 1) + 1))) +
      ((0 + ((d + 1 : ℕ) : ℝ) * ħ) * (1 + 0) + (1 + 0) * (0 + ((d + 1 : ℕ) : ℝ) * ħ)) *
        (Real.exp (t₀ / ħ) * Real.exp (((d + 1 : ℕ) : ℝ) * t₁) /
          (((d + 1).factorial : ℝ) ^ 2 * ħ ^ (2 * (d + 1)))) =
      Real.exp t₁ * (Real.exp (t₀ / ħ) * Real.exp ((d : ℝ) * t₁) * (t₁ - 2 * harm d) /
        ((d.factorial : ℝ) ^ 2 * ħ ^ (2 * d + 1))) +
      0 * (Real.exp (t₀ / ħ) * Real.exp ((d : ℝ) * t₁) /
        ((d.factorial : ℝ) ^ 2 * ħ ^ (2 * d)))
    rw [hexp, hfact, hharm, hpow2, hpow3, hpow1]
    field_simp [hf, hd1, hp, hħ]
    ring

lemma hasDerivT1_p1Term (d : ℕ) (t₀ t₁ ħ : ℝ) (hħ : ħ ≠ 0) :
    hasDerivT1 (fun t => p1Term d t₀ t ħ) t₁
      (TrivSqZeroExt.inl ħ⁻¹ * (hClass + TrivSqZeroExt.inl ((d : ℝ) * ħ)) * p1Term d t₀ t₁ ħ) := by
  have hfn : ∀ t, p1Term d t₀ t ħ =
      dmk (Real.exp (t₀ / ħ) * Real.exp ((d : ℝ) * t) / ((d.factorial : ℝ) ^ 2 * ħ ^ (2 * d)))
        (Real.exp (t₀ / ħ) * Real.exp ((d : ℝ) * t) * (t - 2 * harm d) /
          ((d.factorial : ℝ) ^ 2 * ħ ^ (2 * d + 1))) :=
    fun t => p1Term_eq d t₀ t ħ hħ
  have hinl : ∀ r : ℝ, TrivSqZeroExt.inl r = dmk r 0 := fun _ => rfl
  set c0 : ℝ := Real.exp (t₀ / ħ) / ((d.factorial : ℝ) ^ 2 * ħ ^ (2 * d))
  set c1 : ℝ := Real.exp (t₀ / ħ) / ((d.factorial : ℝ) ^ 2 * ħ ^ (2 * d + 1))
  have he : HasDerivAt (fun t : ℝ => Real.exp ((d : ℝ) * t)) (Real.exp ((d : ℝ) * t₁) * (d : ℝ)) t₁ := by
    have hmul : HasDerivAt (fun t : ℝ => (d : ℝ) * t) (d : ℝ) t₁ :=
      ((hasDerivAt_id t₁).const_mul (d : ℝ)).congr_deriv (mul_one _)
    exact hmul.exp
  constructor
  · have hfun : (fun t => (p1Term d t₀ t ħ).fst) = fun t => c0 * Real.exp ((d : ℝ) * t) := by
      funext t; rw [hfn t, dmk_fst]; simp only [c0]; ring
    rw [hfun]
    have hd := he.const_mul c0
    refine hd.congr_deriv ?_
    rw [hfn t₁, hinl, hinl, hClass_eq, dmk_add, dmk_mul, dmk_mul, dmk_fst]
    simp only [c0]; field_simp [hħ]; ring
  · have hfun : (fun t => (p1Term d t₀ t ħ).snd) =
        fun t => c1 * (Real.exp ((d : ℝ) * t) * (t - 2 * harm d)) := by
      funext t; rw [hfn t, dmk_snd]; simp only [c1]; ring
    rw [hfun]
    have hlin : HasDerivAt (fun t => t - 2 * harm d) 1 t₁ := (hasDerivAt_id t₁).sub_const _
    have hd := (he.mul hlin).const_mul c1
    refine hd.congr_deriv ?_
    rw [hfn t₁, hinl, hinl, hClass_eq, dmk_add, dmk_mul, dmk_mul, dmk_snd]
    simp only [c1, pow_succ]; field_simp [hħ]; ring

end OMA.P_mo_487343

open OMA.P_mo_487343 OMA.S_mo_487343 in
theorem OMA.solution : type_of% @OMA.S_mo_487343.main := by
  intro d t₀ t₁ ħ hħ
  refine ⟨hClass_sq, p1Prod_eq d ħ hħ, p1Prod_sq_mul_inv d ħ hħ, ?_,
    p1Term_eq d t₀ t₁ ħ hħ, ?_, hasDerivT1_p1Term d t₀ t₁ ħ hħ, ?_⟩
  · rw [mul_comm]; exact p1Prod_sq_mul_inv d ħ hħ
  · apply dual_ext <;> simp [p1InvSq, harm]
  · have h1 := hasDerivT1_p1Term (d + 1) t₀ t₁ ħ hħ
    have hinl : ∀ r : ℝ, (TrivSqZeroExt.inl r : DualNumber ℝ) = dmk r 0 := fun _ => rfl
    set α : DualNumber ℝ := hClass + dmk (((d + 1 : ℕ) : ℝ) * ħ) 0
    have hsimp : ∀ t, TrivSqZeroExt.inl ħ *
        (TrivSqZeroExt.inl ħ⁻¹ * (hClass + TrivSqZeroExt.inl (((d + 1 : ℕ) : ℝ) * ħ)) *
          p1Term (d + 1) t₀ t ħ) = α * p1Term (d + 1) t₀ t ħ := fun t => by
      have hhi : dmk ħ 0 * dmk ħ⁻¹ 0 = 1 := by
        rw [dmk_mul]; apply dual_ext <;> simp [dmk, mul_inv_cancel₀ hħ]
      rw [hinl, hinl, hinl]
      calc dmk ħ 0 * (dmk ħ⁻¹ 0 * α * p1Term (d + 1) t₀ t ħ)
          = (dmk ħ 0 * dmk ħ⁻¹ 0) * (α * p1Term (d + 1) t₀ t ħ) := by ring
        _ = α * p1Term (d + 1) t₀ t ħ := by rw [hhi, one_mul]
    simp_rw [hsimp]
    have hconst_fst : ∀ t, (α * p1Term (d + 1) t₀ t ħ).fst =
        α.fst * (p1Term (d + 1) t₀ t ħ).fst := fun t =>
      TrivSqZeroExt.fst_mul α (p1Term (d + 1) t₀ t ħ)
    have hconst_snd : ∀ t, (α * p1Term (d + 1) t₀ t ħ).snd =
        α.fst * (p1Term (d + 1) t₀ t ħ).snd + α.snd * (p1Term (d + 1) t₀ t ħ).fst := fun t => by
      have h := TrivSqZeroExt.snd_mul α (p1Term (d + 1) t₀ t ħ)
      simp only [smul_eq_mul] at h
      exact h
    have htarget : α * (TrivSqZeroExt.inl ħ⁻¹ * (hClass + TrivSqZeroExt.inl (((d + 1 : ℕ) : ℝ) * ħ)) *
          p1Term (d + 1) t₀ t₁ ħ) =
        TrivSqZeroExt.inl (Real.exp t₁ / ħ) * p1Term d t₀ t₁ ħ := by
      have hsq : α * (TrivSqZeroExt.inl ħ⁻¹ * (hClass + TrivSqZeroExt.inl (((d + 1 : ℕ) : ℝ) * ħ)) *
            p1Term (d + 1) t₀ t₁ ħ) =
          dmk ħ⁻¹ 0 * (α ^ 2 * p1Term (d + 1) t₀ t₁ ħ) := by
        rw [hinl, hinl]; change α * (dmk ħ⁻¹ 0 * α * p1Term (d + 1) t₀ t₁ ħ) = _; ring
      rw [hsq, p1Term_step d t₀ t₁ ħ hħ, ← mul_assoc, hinl]
      congr 1; rw [dmk_mul]; apply dual_ext <;> simp [dmk, div_eq_inv_mul]
    rw [← htarget]
    constructor
    · simp_rw [hconst_fst]
      simpa using h1.1.const_mul α.fst
    · simp_rw [hconst_snd]
      have h2 := (h1.2.const_mul α.fst).add (h1.1.const_mul α.snd)
      refine h2.congr_deriv ?_
      set X : DualNumber ℝ := TrivSqZeroExt.inl ħ⁻¹ *
        (hClass + TrivSqZeroExt.inl (((d + 1 : ℕ) : ℝ) * ħ)) * p1Term (d + 1) t₀ t₁ ħ
      have h : (α * X).snd = α.fst * X.snd + α.snd * X.fst := by
        change (dmk α.fst α.snd * dmk X.fst X.snd).snd = _
        rw [dmk_mul, dmk_snd]
      rw [h]
