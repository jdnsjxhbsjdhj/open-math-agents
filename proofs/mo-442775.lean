import OMAStatements.S_mo_442775
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_442775.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro z₀ n hn V _ _ A v hv z hz
    have hz' : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
    have h := ((((hasDerivAt_id z).sub_const z₀).pow n).smul_const v)
    refine h.congr_deriv ?_
    rw [map_smul, hv, smul_smul, smul_smul]
    congr 1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [id, Nat.add_sub_cancel, mul_one]
    field_simp
    ring
  · intro ι _ S p a j hj hp
    have key : ∀ z : ℂ, z ≠ p j → (z - p j) * (∑ i ∈ S, a i / (z - p i))
        = a j + ∑ i ∈ S.erase j, ((z - p j) / (z - p i)) * a i := by
      intro z hz
      have hz' : z - p j ≠ 0 := sub_ne_zero.mpr hz
      rw [← Finset.add_sum_erase S _ hj, mul_add, Finset.mul_sum]
      congr 1
      · field_simp
      · refine Finset.sum_congr rfl fun i _ => ?_
        ring
    refine ⟨key, ?_⟩
    have hc : ContinuousAt (fun z : ℂ => a j + ∑ i ∈ S.erase j,
        ((z - p j) / (z - p i)) * a i) (p j) := by
      refine continuousAt_const.add (tendsto_finsetSum _ fun i hi => ?_)
      have hi' := Finset.mem_erase.mp hi
      have hne : p j - p i ≠ 0 := sub_ne_zero.mpr (hp i hi'.2 hi'.1).symm
      exact ((continuousAt_id.sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) hne).mul continuousAt_const
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {p j}ᶜ))
    simp only [sub_self, zero_div, zero_mul, Finset.sum_const_zero, add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (key z hz).symm
  · intro P J P' J' M z hP hJ hne h
    refine ⟨(hP.mul hJ).congr_deriv h, ?_⟩
    field_simp
    linear_combination h
