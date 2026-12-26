import OMAStatements.S_mo_406136

open OMA.S_mo_406136

namespace OMA.P_mo_406136

def zeroComplex : CochainOps (fun _ => ℂ) where
  d _ := 0
  d_sq _ _ := rfl

def exampleComplex : CochainOps (fun _ => ℂ × ℂ) where
  d n := if n = 1 then (LinearMap.inl ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ ℂ) else 0
  d_sq n x := by
    split_ifs with hnext h
    · omega
    · rfl
    · rfl
    · rfl

def exampleInclusion : CochainHom zeroComplex exampleComplex where
  map _ := LinearMap.inl ℂ ℂ ℂ
  comm n x := by
    change (0, 0) = exampleComplex.d n (x, 0)
    by_cases hn : n = 1 <;> simp only [exampleComplex, hn, if_true, if_false] <;> rfl

def exampleQuotient : CochainHom exampleComplex zeroComplex where
  map _ := LinearMap.snd ℂ ℂ ℂ
  comm n x := by
    change (exampleComplex.d n x).2 = (0 : ℂ)
    by_cases hn : n = 1 <;> simp only [exampleComplex, hn, if_true, if_false] <;> rfl

end OMA.P_mo_406136

open OMA.P_mo_406136

theorem OMA.solution : type_of% @OMA.S_mo_406136.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro AU AS _ _ _ _ dU dS ρ
    constructor
    · intro surj dd α hα
      constructor
      · rintro ⟨β, hβ, γ, hγ⟩
        have hclosed : IsDClosed11 dS (ρ.map 1 1 β - α) := by
          constructor
          · rw [map_sub, ← ρ.comm_del, hβ.1, hα.1, map_zero, sub_self]
          · rw [map_sub, ← ρ.comm_delBar, hβ.2, hα.2, map_zero, sub_self]
        obtain ⟨f, hf⟩ := dd _ hclosed ⟨γ, hγ⟩
        obtain ⟨g, hg⟩ := surj f
        have hbar : dU.delBar 1 1 (dU.del 0 1 (dU.delBar 0 0 g)) = 0 := by
          have h := dU.anticomm 0 1 (dU.delBar 0 0 g)
          simpa only [dU.delBar_sq, map_zero, zero_add] using h
        refine ⟨β - dU.del 0 1 (dU.delBar 0 0 g), ⟨?_, ?_⟩, ?_⟩
        · rw [map_sub, hβ.1, dU.del_sq, sub_zero]
        · rw [map_sub, hβ.2, hbar, sub_zero]
        · rw [map_sub, ρ.comm_del, ρ.comm_delBar, hg, ← hf, sub_sub_cancel]
      · rintro ⟨β, hβ, hρ⟩
        exact ⟨β, hβ, 0, by rw [hρ, sub_self, map_zero]⟩
    · rintro ⟨σ, hσ⟩ α hα
      refine ⟨σ.map 1 1 α, ⟨?_, ?_⟩, hσ 1 1 α⟩
      · rw [← σ.comm_del, hα.1, map_zero]
      · rw [← σ.comm_delBar, hα.2, map_zero]
  · intro K E Q _ _ _ _ _ _ dK dE dQ ι π hex c _
    constructor
    · rintro ⟨b, hb, q, hq⟩ e he
      obtain ⟨t, ht⟩ := (hex 0).2.1 q
      have hker : π.map 1 (e - (b - dE.d 0 t)) = 0 := by
        rw [map_sub, map_sub, he, π.comm, ht, ← hq, sub_sub_cancel, sub_self]
      obtain ⟨k, hk⟩ := ((hex 1).2.2 _).mp hker
      refine ⟨k, ?_⟩
      rw [ι.comm 1 k, hk, map_sub, map_sub, hb, dE.d_sq, sub_self, sub_zero]
    · intro h
      obtain ⟨e, he⟩ := (hex 1).2.1 c
      obtain ⟨k, hk⟩ := h e he
      have hker : π.map 1 (ι.map 1 k) = 0 := ((hex 1).2.2 _).mpr ⟨k, rfl⟩
      refine ⟨e - ι.map 1 k, ?_, 0, ?_⟩
      · rw [map_sub, ← ι.comm 1 k, hk, sub_self]
      · rw [map_sub, he, hker, sub_zero, sub_self, map_zero]
  · refine ⟨fun _ => ℂ, fun _ => ℂ × ℂ, fun _ => ℂ,
      fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
      fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
      zeroComplex, exampleComplex, zeroComplex, exampleInclusion, exampleQuotient,
      1, ?_, rfl, ?_⟩
    · intro n
      refine ⟨?_, ?_, ?_⟩
      · intro x y h
        exact congrArg Prod.fst h
      · intro y
        exact ⟨(0, y), rfl⟩
      · intro x
        change x.2 = 0 ↔ ∃ k : ℂ, (k, 0) = x
        constructor
        · intro hx
          exact ⟨x.1, Prod.ext rfl hx.symm⟩
        · rintro ⟨k, rfl⟩
          rfl
    · rintro ⟨b, hb, q, hq⟩
      have hz : b.2 = 0 := by
        simpa [exampleComplex, LinearMap.inl] using congrArg Prod.fst hb
      change b.2 - 1 = 0 at hq
      exact one_ne_zero ((sub_eq_zero.mp hq).symm.trans hz)
  · intro n W α
    let V := EuclideanSpace ℂ (Fin n)
    let p : V →ₗ[ℂ] W := W.orthogonalProjectionOnto.toLinearMap
    let r : V →ₗ[ℂ] V := LinearMap.id - W.starProjection.toLinearMap
    let β (u v : V) := α (p u) (p v) + inner ℂ (r v) (r u)
    have hp (u : W) : p u.1 = u := W.orthogonalProjectionOnto_mem_subspace_eq_self u
    have hr (u : W) : r u.1 = 0 := by
      change u.1 - (p u.1).1 = 0
      rw [hp, sub_self]
    have restricts (u v : W) : β u.1 v.1 = α u v := by
      simp [β, hp, hr]
    have sesq (h : IsSesquilinear α) : IsSesquilinear β := by
      obtain ⟨ha, hs, ha', hs'⟩ := h
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro u v w
        simp only [β, map_add, ha, inner_add_right (𝕜 := ℂ) (r w) (r u) (r v)]
        abel
      · intro c u w
        simp only [β, map_smul, hs, inner_smul_right, mul_add]
      · intro u v w
        simp only [β, map_add, ha', inner_add_left (𝕜 := ℂ) (r v) (r w) (r u)]
        abel
      · intro c u w
        simp only [β, map_smul, hs', inner_smul_left, mul_add, starRingEnd_apply]
    have herm (h : IsHermitianForm α) : IsHermitianForm β := by
      refine ⟨sesq h.1, fun u v => ?_⟩
      simp only [β, map_add, h.2 (p u) (p v), inner_conj_symm (𝕜 := ℂ) (r u) (r v)]
    refine ⟨fun h => ⟨β, sesq h, restricts⟩, fun h => ⟨β, herm h, restricts⟩,
      fun h => ⟨β, ⟨herm h.1, ?_⟩, restricts⟩⟩
    intro v hv
    have hzero : α 0 0 = 0 := by
      simpa using h.1.1.2.1 (0 : ℂ) (0 : W) (0 : W)
    have hi : 0 ≤ (inner ℂ (r v) (r v)).re := inner_self_nonneg (𝕜 := ℂ)
    change 0 < (α (p v) (p v) + inner ℂ (r v) (r v)).re
    rw [Complex.add_re]
    by_cases hpv : p v = 0
    · have hrv : r v ≠ 0 := by
        change v - (p v).1 ≠ 0
        simpa [hpv] using hv
      rw [hpv, hzero, Complex.zero_re, zero_add]
      exact (re_inner_self_pos (𝕜 := ℂ)).mpr hrv
    · exact add_pos_of_pos_of_nonneg (h.2 _ hpv) hi
