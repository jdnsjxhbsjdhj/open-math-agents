import OMAStatements.S_mo_179084
import Mathlib

namespace OMA.P_mo_179084

open OMA.S_mo_179084

lemma finrank_comap_range {K A B C : Type*} [Field K]
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    (f : A →ₗ[K] B) (g : B →ₗ[K] C) (hfg : g.comp f = 0) :
    LinearMap.range f ≤ LinearMap.ker g ∧
      Module.finrank K ((LinearMap.range f).comap (LinearMap.ker g).subtype) =
        Module.finrank K (LinearMap.range f) := by
  have hle : LinearMap.range f ≤ LinearMap.ker g := by
    rintro _ ⟨a, rfl⟩
    change g (f a) = 0
    have := LinearMap.congr_fun hfg a
    simpa using this
  constructor
  · exact hle
  · refine LinearEquiv.finrank_eq ?_
    refine LinearEquiv.ofBijective
      (LinearMap.codRestrict (LinearMap.range f)
        ((LinearMap.ker g).subtype.comp ((LinearMap.range f).comap (LinearMap.ker g).subtype).subtype)
        (fun x => x.2))
      ⟨?_, ?_⟩
    · intro x y hxy
      have := congrArg (fun z : LinearMap.range f => z.1) hxy
      exact Subtype.ext (Subtype.ext this)
    · rintro ⟨b, hb⟩
      exact ⟨⟨⟨b, hle hb⟩, hb⟩, Subtype.ext rfl⟩

end OMA.P_mo_179084

open OMA.P_mo_179084 OMA.S_mo_179084 in
theorem OMA.solution : type_of% @OMA.S_mo_179084.main := by
  intro K _ n V _ _ _ d A B C _ _ _ _ _ _ _ _ _ f g
  have hEuler : cohEuler (K := K) V d = chainEuler (K := K) V := by
    unfold cohEuler chainEuler cohDim
    have hker_sum :
        ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val *
            ((if h : i.val < n then Module.finrank K (LinearMap.ker (d ⟨i.val, h⟩))
              else Module.finrank K (V i) : ℕ) : ℤ) =
          ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val * (Module.finrank K (V i) : ℤ) -
          ∑ j : Fin n, (-1 : ℤ) ^ j.val * (Module.finrank K (LinearMap.range (d j)) : ℤ) := by
      have hterm : ∀ i : Fin (n + 1),
          ((if h : i.val < n then Module.finrank K (LinearMap.ker (d ⟨i.val, h⟩))
            else Module.finrank K (V i) : ℕ) : ℤ) =
          (Module.finrank K (V i) : ℤ) -
          (if h : i.val < n then (Module.finrank K (LinearMap.range (d ⟨i.val, h⟩)) : ℤ) else 0) := by
        intro i
        split_ifs with h
        · have hrk := LinearMap.finrank_range_add_finrank_ker (d ⟨i.val, h⟩)
          have hfin : Module.finrank K (V (⟨i.val, h⟩ : Fin n).castSucc) = Module.finrank K (V i) := rfl
          rw [hfin] at hrk
          omega
        · omega
      simp_rw [hterm, mul_sub, Finset.sum_sub_distrib]
      congr 1
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.isLt, dite_true, Fin.val_last, lt_self_iff_false,
        dite_false, mul_zero, add_zero]
    have him_sum :
        ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val *
            ((if h : 0 < i.val then
                Module.finrank K (LinearMap.range (d ⟨i.val - 1, by omega⟩))
              else 0 : ℕ) : ℤ) =
          -∑ j : Fin n, (-1 : ℤ) ^ j.val * (Module.finrank K (LinearMap.range (d j)) : ℤ) := by
      rw [Fin.sum_univ_succ]
      have hz : (if h : 0 < (0 : Fin (n + 1)).val then
          Module.finrank K (LinearMap.range (d ⟨(0 : Fin (n + 1)).val - 1, by omega⟩))
          else 0) = 0 := by simp
      rw [hz]
      simp only [Nat.cast_zero, mul_zero, zero_add]
      rw [← Finset.sum_neg_distrib (f := fun j : Fin n => (-1 : ℤ) ^ j.val * (Module.finrank K (LinearMap.range (d j)) : ℤ))]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hp : (if h : 0 < j.succ.val then
          Module.finrank K (LinearMap.range (d ⟨j.succ.val - 1, by omega⟩))
          else 0) = Module.finrank K (LinearMap.range (d j)) := by
        rw [dif_pos (by simp [Fin.val_succ])]
        congr 2
      rw [hp, Fin.val_succ, pow_succ]; ring
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hker_sum, him_sum]
    ring
  refine ⟨?_, ?_, hEuler, ?_, ?_⟩
  · intro hfg
    rcases finrank_comap_range f g hfg with ⟨hle, hfr⟩
    refine ⟨hle, ?_⟩
    have hq := Submodule.finrank_quotient_add_finrank ((LinearMap.range f).comap (LinearMap.ker g).subtype)
    omega
  · intro hfg
    rcases finrank_comap_range f g hfg with ⟨hle, hfr⟩
    have hq := Submodule.finrank_quotient_add_finrank ((LinearMap.range f).comap (LinearMap.ker g).subtype)
    constructor
    · intro heq
      have hker : Module.finrank K (LinearMap.range f) = Module.finrank K (LinearMap.ker g) :=
        congrArg (fun S : Submodule K B => Module.finrank K S) heq
      omega
    · intro h0
      have hker : Module.finrank K (LinearMap.range f) = Module.finrank K (LinearMap.ker g) := by omega
      exact Submodule.eq_of_le_of_finrank_eq hle hker
  · intro h0
    have heq : cohEuler (K := K) V d = 0 := by
      unfold cohEuler
      simp [h0]
    linarith
  · have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range f)
    omega
