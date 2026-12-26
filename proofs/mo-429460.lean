import OMAStatements.S_mo_429460
import Mathlib

open Polynomial

namespace OMA_Helpers

theorem ker_eq_range (K : Type) [Field K] (a b : ℕ) :
    LinearMap.ker (LinearMap.mulLeft K
      ((Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ (a + b)}) X) ^ a)) =
    LinearMap.range (LinearMap.mulLeft K
      ((Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ (a + b)}) X) ^ b)) := by
  ext y
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.mulLeft_apply, ← map_pow, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · intro h
    rw [pow_add] at h
    obtain ⟨g, rfl⟩ := (mul_dvd_mul_iff_left (pow_ne_zero a X_ne_zero)).1 h
    exact ⟨Ideal.Quotient.mk _ g, by rw [LinearMap.mulLeft_apply, ← map_pow, ← map_mul]⟩
  · rintro ⟨z, hz⟩
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [LinearMap.mulLeft_apply, ← map_pow, ← map_mul, Ideal.Quotient.eq,
      Ideal.mem_span_singleton] at hz
    have h1 : (X : K[X]) ^ (a + b) ∣ X ^ a * (X ^ b * g - f) := hz.mul_left _
    have h2 : (X : K[X]) ^ (a + b) ∣ X ^ a * (X ^ b * g) := ⟨g, by ring⟩
    have h3 := dvd_sub h2 h1
    rwa [← mul_sub, sub_sub_cancel] at h3

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_429460.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro q e hq he hc m
    haveI : NeZero e := ⟨by omega⟩
    constructor
    · have h : IsOfFinOrder (q : ZMod e) := by
        have := (isOfFinOrder_of_finite (ZMod.unitOfCoprime q hc))
        rw [← Units.isOfFinOrder_val] at this
        simpa using this
      exact h.orderOf_pos
    · have h1 : 1 ≤ q ^ m := Nat.one_le_pow _ _ (by omega)
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one,
        pow_orderOf_eq_one, sub_self]
  · intro K _ p hp
    obtain ⟨n, rfl⟩ : ∃ n, p = 1 + n := ⟨p - 1, by omega⟩
    intro R xbar mulX mulXp
    have hn : 1 + n - 1 = n := by omega
    constructor
    · have h := OMA_Helpers.ker_eq_range K 1 n
      rw [pow_one] at h
      simp only [mulX, mulXp, hn]
      exact h
    · have h := OMA_Helpers.ker_eq_range K n 1
      rw [pow_one, add_comm n 1] at h
      simp only [mulX, mulXp, hn]
      exact h
  · intro K G M N _ _ _ _ _ _ ρM ρN f
    refine forall_congr' fun g => ?_
    rw [LinearMap.mem_ker]
    change _ ↔ f.comp (ρM g) - (ρN g).comp f = 0
    rw [sub_eq_zero, LinearMap.ext_iff]
    rfl
