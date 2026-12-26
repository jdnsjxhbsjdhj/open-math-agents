import OMAStatements.S_mo_32726
import Mathlib

namespace OMA_H_S
open Polynomial OMA.S_mo_32726

lemma coeffT {k : Type*} [CommRing k] (p : ℕ) [Fact p.Prime] (f : Polynomial k) (m : ℕ) :
    (cartierTrace p f).coeff m = f.coeff (m * p + (p - 1)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold cartierTrace
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range] at h
    have : m ≤ m * p := Nat.le_mul_of_pos_right m hp
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]

noncomputable def T {k : Type*} [CommRing k] (p : ℕ) [Fact p.Prime] :
    Polynomial k →+ Polynomial k where
  toFun := cartierTrace p
  map_zero' := by ext m; simp [coeffT]
  map_add' a b := by ext m; simp [coeffT]

lemma expand_eq {k : Type*} [CommRing k] (p : ℕ) (g : Polynomial k) :
    expandP k p g = expand k p g := by
  unfold expandP
  rw [coe_eval₂RingHom, expand_eq_comp_X_pow]
  rfl

lemma lin {k : Type*} [CommRing k] (p : ℕ) [Fact p.Prime] (f g : Polynomial k) :
    cartierTrace p (expandP k p g * f) = g * cartierTrace p f := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [expand_eq]
  induction g using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add, add_mul, add_mul, ← ha, ← hb]
    exact map_add (T p) _ _
  | monomial n a =>
    ext m
    rw [expand_monomial, coeffT, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
      mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul', coeffT]
    by_cases h : n ≤ m
    · have h1 : n * p ≤ m * p := Nat.mul_le_mul_right p h
      rw [if_pos h, if_pos (by omega)]
      congr 2
      rw [Nat.sub_mul]; omega
    · have h1 : (m+1) * p ≤ n * p := Nat.mul_le_mul_right p (by omega)
      rw [Nat.add_mul] at h1
      rw [if_neg h, if_neg (by omega)]

lemma faith {k : Type*} [CommRing k] (p : ℕ) [Fact p.Prime] (f : Polynomial k)
    (h : ∀ j < p, cartierTrace p (f * X ^ j) = 0) : f = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  ext d
  have hm := Nat.mod_lt d hp
  have := congrArg (fun q => q.coeff (d / p)) (h (p - 1 - d % p) (by omega))
  simp only [coeffT, coeff_zero] at this
  have e : d / p * p + (p - 1) = d + (p - 1 - d % p) := by
    have := Nat.div_add_mod d p
    rw [Nat.mul_comm] at this
    omega
  rw [e, coeff_mul_X_pow] at this
  simpa using this

lemma decomp {k : Type*} [CommRing k] (p : ℕ) [Fact p.Prime] (h : Polynomial k) :
    h = ∑ j ∈ Finset.range p, expandP k p (cartierTrace p (h * X ^ (p-1-j))) * X ^ j := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [← sub_eq_zero]
  apply faith p
  intro i hi
  change T p ((h - _) * X ^ i) = 0
  rw [sub_mul, map_sub, Finset.sum_mul, map_sum, sub_eq_zero]
  change cartierTrace p (h * X ^ i) = ∑ j ∈ Finset.range p,
    cartierTrace p (expandP k p (cartierTrace p (h * X ^ (p-1-j))) * X ^ j * X ^ i)
  simp only [mul_assoc, ← pow_add, lin]
  have key : ∀ j ∈ Finset.range p, cartierTrace p (X ^ (j+i) : Polynomial k)
      = if j = p - 1 - i then 1 else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    ext m
    rw [coeffT, coeff_X_pow]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · split_ifs <;> simp <;> omega
    · have : p ≤ m * p := Nat.le_mul_of_pos_left p hm
      rw [if_neg (by omega)]
      split_ifs
      · rw [coeff_one, if_neg (by omega)]
      · simp
  rw [Finset.sum_congr rfl (fun j hj => by rw [key j hj])]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega))]
  congr 3
  omega

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_32726.main := by
  open OMA.S_mo_32726 Polynomial in
  refine ⟨?_, fun p _ k _ f g => OMA_H_S.lin p f g, fun p _ k _ f h => OMA_H_S.faith p f h, ?_⟩
  · intro p _ k _ _ _
    letI : Module (FPush k p) (FPush k p →ₗ[k] k) := frobUpperShriekModule k p
    have hp : p.Prime := Fact.out
    have hex : ∃ φ : FPush k p →ₗ[k] k, φ ≠ 0 := by
      have h1 : (1 : FPush k p) ≠ 0 := one_ne_zero
      obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k h1
      exact ⟨φ, fun h => hφ (by rw [h]; rfl)⟩
    obtain ⟨φ, hφ⟩ := hex
    let F : FPush k p →ₗ[FPush k p] (FPush k p →ₗ[k] k) :=
      { toFun := fun a => a • φ
        map_add' := fun a b => add_smul a b φ
        map_smul' := fun a b => mul_smul a b φ }
    have inj : Function.Injective F := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      by_contra h0
      apply hφ
      ext x
      have := LinearMap.congr_fun ha (a⁻¹ * x)
      change φ (a * (a⁻¹ * x)) = 0 at this
      rwa [mul_inv_cancel_left₀ h0] at this
    let G : FPush k p →ₗ[k] (FPush k p →ₗ[k] k) :=
      { toFun := F
        map_add' := F.map_add
        map_smul' := fun r a => by
          ext x
          change φ ((r • a) * x) = r • φ (a * x)
          rw [smul_mul_assoc, map_smul] }
    have surj : Function.Surjective G :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq (K := k) (V := FPush k p)).symm).1 inj
    exact ⟨(LinearEquiv.ofBijective F ⟨inj, surj⟩).symm⟩
  · intro p _ k _ φ hφ
    have hp : 0 < p := (Fact.out : p.Prime).pos
    let f : Polynomial k := ∑ j ∈ Finset.range p, expandP k p (φ (X ^ j)) * X ^ (p-1-j)
    have hf : ∀ h, φ h = cartierTrace p (f * h) := by
      intro h
      conv_lhs => rw [OMA_H_S.decomp p h]
      change _ = OMA_H_S.T p (f * h)
      rw [map_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      change _ = cartierTrace p (expandP k p (φ (X ^ j)) * X ^ (p-1-j) * h)
      rw [hφ, mul_assoc, OMA_H_S.lin, mul_comm (X ^ (p-1-j)) h, mul_comm]
    refine ⟨f, hf, fun f' hf' => ?_⟩
    rw [← sub_eq_zero]
    apply OMA_H_S.faith p
    intro j _
    change OMA_H_S.T p ((f' - f) * X ^ j) = 0
    rw [sub_mul, map_sub, sub_eq_zero]
    exact (hf' _).symm.trans (hf _)
