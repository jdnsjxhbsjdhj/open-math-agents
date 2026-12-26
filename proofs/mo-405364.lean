import OMAStatements.S_mo_405364

namespace OMA.P_mo_405364
open OMA.S_mo_405364

theorem cyc_iff {i j : Interval} (f : HomZero i j) :
    f ∈ Cycles i j ↔ ∀ k (x : Kernel i k), ((f.2 k x : Kernel j k) : Stalk) = f.1 • (x : Stalk) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h k x
    have := LinearMap.congr_fun (congrFun h k) x
    simpa [differential, sub_eq_zero] using this
  · intro h
    funext k
    apply LinearMap.ext
    intro x
    simp [differential, h]

theorem off_diag {i j : Interval} (f : HomZero i j) (hf : f ∈ Cycles i j) (hij : i ≠ j) :
    f.1 = 0 := by
  rw [cyc_iff] at hf
  have hmem : (Pi.single 0 1 : Stalk) ∈ Kernel i j := by
    simp [augmentation, hij]
  have hy : augmentation j j (f.2 j ⟨_, hmem⟩ : Stalk) = 0 := (f.2 j ⟨_, hmem⟩).2
  rw [hf j ⟨_, hmem⟩] at hy
  simpa [augmentation] using hy

end OMA.P_mo_405364

open OMA.S_mo_405364 OMA.P_mo_405364 in
/-- Any complement of the boundaries works: cycles are scalars on the diagonal and zero off it. -/
theorem OMA.solution : type_of% @OMA.S_mo_405364.main := by
  classical
  refine ⟨fun i j => (Submodule.exists_isCompl (Boundaries i j)).choose,
    fun i j => (Submodule.exists_isCompl (Boundaries i j)).choose_spec, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [cyc_iff]
    intro k x
    simp [identity]
  · intro i j k g f hg hf
    rw [cyc_iff] at hg hf ⊢
    intro l x
    simp only [compZero, LinearMap.comp_apply]
    rw [hg, hf, mul_smul]
  · intro i j k g f hg hf
    by_cases hjk : j = k
    · subst hjk
      exact Submodule.smul_mem _ _ hf
    · have hc : compLeft g f = 0 := by
        simp [compLeft, off_diag g hg hjk]
      rw [hc]
      exact Submodule.zero_mem _
  · intro i j k g f hg hf
    have hf0 := hf
    rw [cyc_iff] at hf
    by_cases hij : i = j
    · subst hij
      have hc : compRight (k := k) g f = f.1 • g := by
        funext l
        apply LinearMap.ext
        intro x
        have hx : f.2 l x = f.1 • x := Subtype.ext (by rw [hf]; rfl)
        simp only [compRight, LinearMap.comp_apply, Pi.smul_apply, LinearMap.smul_apply]
        rw [hx, map_smul]
      rw [hc]
      exact Submodule.smul_mem _ _ hg
    · have h1 : f.1 = 0 := off_diag f hf0 hij
      have hc : compRight (k := k) g f = 0 := by
        funext l
        apply LinearMap.ext
        intro x
        have hx : f.2 l x = 0 := Subtype.ext (by rw [hf, h1, zero_smul]; rfl)
        simp [compRight, hx]
      rw [hc]
      exact Submodule.zero_mem _
