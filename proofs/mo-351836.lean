import OMAStatements.S_mo_351836
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_351836.main := by
  constructor
  · intro X _ H U hH hUH hUne hUopen
    have hpre_sub : IsOpen ((Subtype.val : H → X) ⁻¹' U) := hUopen
    obtain ⟨W, hWopen, hW⟩ := isOpen_induced_iff.mp hpre_sub
    have hUW : U = H ∩ W := by
      ext x; constructor
      · intro hx
        have hxH : x ∈ H := hUH hx
        have : (⟨x, hxH⟩ : H) ∈ Subtype.val ⁻¹' U := hx
        rw [← hW] at this
        exact ⟨hxH, this⟩
      · rintro ⟨hxH, hxW⟩
        have : (⟨x, hxH⟩ : H) ∈ Subtype.val ⁻¹' W := hxW
        rw [hW] at this
        exact this
    have hpre : IsPreconnected U := by
      intro A B hA hB hUAB hUA hUB
      obtain ⟨a, haU, haA⟩ := hUA
      obtain ⟨b, hbU, hbB⟩ := hUB
      have hHWA : (H ∩ (W ∩ A)).Nonempty := ⟨a, hUH haU, (hUW ▸ haU).2, haA⟩
      have hHWB : (H ∩ (W ∩ B)).Nonempty := ⟨b, hUH hbU, (hUW ▸ hbU).2, hbB⟩
      obtain ⟨z, hzH, ⟨hzW, hzA⟩, ⟨_, hzB⟩⟩ :=
        hH.isPreirreducible (W ∩ A) (W ∩ B) (hWopen.inter hA) (hWopen.inter hB) hHWA hHWB
      exact ⟨z, hUW.symm ▸ ⟨hzH, hzW⟩, hzA, hzB⟩
    have hconn : IsConnected U := ⟨hUne, hpre⟩
    refine ⟨hconn, fun χ hχ x y ↦ ?_⟩
    have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hpre
    exact hχ.apply_eq_of_isPreconnected (isPreconnected_univ) (Set.mem_univ x) (Set.mem_univ y)
  · intro K _ d C _ _ _ δ _
    let r : ℕ → ℤ := fun j ↦
      if hj : j < d then (Module.finrank K (LinearMap.range (δ ⟨j, hj⟩)) : ℤ) else 0
    let k : ℕ → ℤ := fun j ↦
      if hj : j < d then (Module.finrank K (LinearMap.ker (δ ⟨j, hj⟩)) : ℤ) else (Module.finrank K (C ⟨d, Nat.lt_succ_self d⟩) : ℤ)
    have hC_eq : ∀ i : Fin (d + 1), (Module.finrank K (C i) : ℤ) = k i.val + r i.val := by
      intro i
      by_cases hi : i.val < d
      · simp only [k, r, dif_pos hi]
        have hrk : Module.finrank K (LinearMap.range (δ ⟨i.val, hi⟩)) +
            Module.finrank K (LinearMap.ker (δ ⟨i.val, hi⟩)) = Module.finrank K (C i) :=
          LinearMap.finrank_range_add_finrank_ker (δ ⟨i.val, hi⟩)
        omega
      · have hid : i.val = d := by omega
        have hieq : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hid
        simp only [k, r, hid, dif_neg (lt_irrefl d), add_zero]
        exact congrArg (fun j : Fin (d + 1) ↦ (Module.finrank K (C j) : ℤ)) hieq
    have hk_eq : ∀ i : Fin (d + 1),
        ((if hi : i.val < d then Module.finrank K (LinearMap.ker (δ ⟨i.val, hi⟩)) else Module.finrank K (C i)) : ℤ) = k i.val := by
      intro i
      by_cases hi : i.val < d
      · simp only [dif_pos hi, k]
      · have hid : i.val = d := by omega
        have hieq : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hid
        simp only [dif_neg hi, k, hid, dif_neg (lt_irrefl d)]
        exact congrArg (fun j : Fin (d + 1) ↦ (Module.finrank K (C j) : ℤ)) hieq
    have hr_eq : ∀ i : Fin (d + 1),
        ((if hi0 : 0 < i.val then Module.finrank K (LinearMap.range (δ ⟨i.val - 1, by omega⟩)) else 0) : ℤ) =
          if i.val = 0 then 0 else r (i.val - 1) := by
      intro i
      by_cases hi0 : i.val = 0
      · have hnot : ¬ (0 < i.val) := by omega
        simp only [dif_neg hnot, if_pos hi0, Nat.cast_zero]
      · have hpos : 0 < i.val := by omega
        have hlt : i.val - 1 < d := by omega
        simp only [dif_pos hpos, if_neg hi0, r, dif_pos hlt]
    have hs1 : (∑ i : Fin (d + 1), (-1 : ℤ) ^ i.val * (if i.val = 0 then 0 else r (i.val - 1))) =
        ∑ j : Fin d, (-1 : ℤ) ^ (j.val + 1) * r j.val := by
      rw [Fin.sum_univ_succ]; simp
    have hs2 : (∑ i : Fin (d + 1), (-1 : ℤ) ^ i.val * r i.val) =
        ∑ j : Fin d, (-1 : ℤ) ^ j.val * r j.val := by
      rw [Fin.sum_univ_castSucc]; simp [r, dif_neg (lt_irrefl d)]
    have htele : (∑ i : Fin (d + 1), (-1 : ℤ) ^ i.val * (if i.val = 0 then 0 else r (i.val - 1))) +
        (∑ i : Fin (d + 1), (-1 : ℤ) ^ i.val * r i.val) = 0 := by
      rw [hs1, hs2, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [pow_succ]; ring
    calc (∑ i : Fin (d + 1), (-1 : ℤ) ^ i.val * (Module.finrank K (C i) : ℤ))
        = (∑ i : Fin (d + 1), (-1 : ℤ) ^ i.val * k i.val) +
          (∑ i : Fin (d + 1), (-1 : ℤ) ^ i.val * r i.val) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hC_eq i, mul_add]
      _ = (∑ i : Fin (d + 1), (-1 : ℤ) ^ i.val * k i.val) -
          (∑ i : Fin (d + 1), (-1 : ℤ) ^ i.val * (if i.val = 0 then 0 else r (i.val - 1))) := by
          linarith [htele]
      _ = ∑ i : Fin (d + 1), (-1 : ℤ) ^ i.val * (k i.val - (if i.val = 0 then 0 else r (i.val - 1))) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hk_eq i, hr_eq i]
