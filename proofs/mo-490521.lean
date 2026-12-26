import OMAStatements.S_mo_490521

open OMA.S_mo_490521

namespace OMA.P490521

theorem mem_of_tate (l : ℕ) {P : Type} [AddCommGroup P] (P0 : AddSubgroup P)
    [AddGroup.FG (P ⧸ P0)] (x : ℕ → P) (hx : x ∈ Tate l P) : ∀ n, x n ∈ P0 := by
  obtain ⟨h0, hs⟩ := hx
  have : Module.Finite ℤ (P ⧸ P0) := Module.Finite.iff_addGroup_fg.2 inferInstance
  set y : ℕ → P ⧸ P0 := fun n => (x n : P ⧸ P0) with hy
  have ys : ∀ n, l • y (n + 1) = y n := fun n => by
    simp only [hy]
    rw [← hs n]; rfl
  have shift : ∀ m n, l ^ m • y (n + m) = y n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro n
      rw [pow_succ, mul_smul, ← add_assoc, ys, ih]
  have tors : ∀ n, l ^ n • y n = 0 := by
    intro n
    have := shift n 0
    rw [zero_add] at this
    rw [this]; simp [hy, h0]
  let K : ℕ →o Submodule ℤ (P ⧸ P0) :=
    ⟨fun m => LinearMap.ker ((l ^ m : ℕ) • (LinearMap.id : (P ⧸ P0) →ₗ[ℤ] (P ⧸ P0))), by
      intro a b hab z hz
      simp only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply] at hz ⊢
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [pow_add, mul_comm, mul_smul, hz, smul_zero]⟩
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian ℤ (P ⧸ P0)) K
  intro n
  have h1 : y (n + m) ∈ K (n + m) := by
    change y (n + m) ∈ LinearMap.ker _
    simp only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply]
    exact tors (n + m)
  rw [← hm (n + m) (Nat.le_add_left _ _)] at h1
  change y (n + m) ∈ LinearMap.ker _ at h1
  simp only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply] at h1
  rw [shift] at h1
  exact (QuotientAddGroup.eq_zero_iff _).1 h1

end OMA.P490521

theorem OMA.solution : type_of% @OMA.S_mo_490521.main := by
  intro l PA PX _ _ PA0 PX0 _ _ α hα
  have mA := OMA.P490521.mem_of_tate l PA0
  have mX := OMA.P490521.mem_of_tate l PX0
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨h0, hs⟩
    refine ⟨by simp [h0], fun n => ?_⟩
    change l • α (x (n + 1)) = α (x n)
    rw [← map_nsmul, hs]
  · intro x hx x' hx' h
    funext n
    exact hα.injOn (mA x hx n) (mA x' hx' n) (congrFun h n)
  · intro z hz
    have hz0 := mX z hz
    choose x hx hxz using fun n => hα.surjOn (hz0 n)
    refine ⟨x, ⟨?_, fun n => ?_⟩, funext hxz⟩
    · apply hα.injOn (hx 0) PA0.zero_mem
      rw [hxz, map_zero, hz.1]
    · apply hα.injOn (PA0.nsmul_mem (hx _) _) (hx n)
      rw [map_nsmul, hxz, hxz, hz.2]
