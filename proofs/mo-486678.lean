import OMAStatements.S_mo_486678
import Mathlib

open OMA.S_mo_486678 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_486678.main := by
  have H : ∀ n a x y z, z * tdpPoly n a x y z = (x * z + 1) ^ n - (y * z + 1) ^ a :=
    fun n a x y z => by
      simp [tdpPoly, mul_sub, add_pow, sum_range_succ', mul_sum]
      congr 1 <;> exact sum_congr rfl fun i _ => by ring
  have D : ∀ n x z, tdpDx n x z = n * (x * z + 1) ^ (n - 1) := by
    rintro (_ | n) x z
    · simp [tdpDx]
    rw [tdpDx, Nat.add_sub_cancel, add_pow, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← Nat.cast_mul, ← Nat.add_one_mul_choose_eq]
    push_cast
    ring
  have S : ∀ n x z, HasDerivAt _ (tdpDx n x z) x := fun n x z =>
    (HasDerivAt.fun_sum fun i _ => ((hasDerivAt_pow (i + 1) x).const_mul
      (n.choose (i + 1) : ℂ)).mul_const (z ^ i)).congr_deriv
      (sum_congr rfl fun i _ => by push_cast; ring)
  refine ⟨H, fun n a x y z => ⟨(S n x z).sub_const _, (S a y z).const_sub _⟩,
    fun n a x y z => ⟨D n x z, by rw [neg_mul, ← D]; rfl⟩,
    fun n a hn ha x y z ⟨hp, hx, hy⟩ => ?_, fun n a x y => ?_, fun n a => ?_,
    fun n a z hz => ?_, fun x y z => ?_⟩
  · have hu := eq_zero_of_pow_eq_zero
      ((mul_eq_zero.1 ((D n x z).symm.trans hx)).resolve_left (by simp; omega))
    have hv := eq_zero_of_pow_eq_zero
      ((mul_eq_zero.1 ((D a y z).symm.trans (neg_eq_zero.1 hy))).resolve_left (by simp; omega))
    have := H n a x y z
    rw [hp, hu, hv, zero_pow (by omega : n ≠ 0), zero_pow (by omega : a ≠ 0), mul_one,
      sub_zero] at this
    simp [this] at hu
  · cases n <;> cases a <;> simp [tdpPoly, sum_range_succ']
  · rw [← Nat.isCoprime_iff_coprime]
    exact ⟨fun ⟨x, y, h⟩ => ⟨x, -y, by linarith⟩, fun ⟨u, v, h⟩ => ⟨u, -v, by linarith⟩⟩
  · let e := (Equiv.mulRight₀ z hz).trans (Equiv.addRight 1)
    exact ⟨(e.prodCongr e).subtypeEquiv fun p => by
      rw [← mul_right_inj' hz, H, mul_one]; rfl, fun _ => rfl⟩
  · norm_num [tdpPoly, sum_range_succ, Nat.choose]
    ring
