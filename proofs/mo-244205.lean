import OMAStatements.S_mo_244205

open OMA.S_mo_244205

theorem OMA.solution : type_of% @OMA.S_mo_244205.main := by
  intro K V ι _ _ _ Δ ev
  let E (f : ι → K) : Submodule K V :=
    ⨅ i : ι, LinearMap.ker (Δ i - f i • LinearMap.id)
  have mem_E (f : ι → K) (v : V) : v ∈ E f ↔ ∀ i, Δ i v = f i • v := by
    simp [E, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]
  have stable (T : V →ₗ[K] V) (hT : ∀ i, T.comp (Δ i) = (Δ i).comp T)
      (v : V) (hv : v ∈ E ev) : T v ∈ E ev := by
    apply (mem_E ev (T v)).2
    intro i
    have h := congrArg (fun g : V →ₗ[K] V => g v) (hT i)
    change T (Δ i v) = Δ i (T v) at h
    rw [← h, (mem_E ev v).1 hv i, map_smul]
  refine ⟨stable, ?_, ?_⟩
  · intro hc j
    exact stable (Δ j) (hc j)
  · intro B ev' hB hne u v hu hv
    classical
    have hd : ∃ i, ev i ≠ ev' i := by
      by_contra! h
      exact hne (funext h)
    obtain ⟨i, hi⟩ := hd
    have h := hB i u v
    rw [(mem_E ev u).1 hu i, (mem_E ev' v).1 hv i, map_smul, map_smul] at h
    change ev i * B u v = ev' i * B u v at h
    have hz : (ev i - ev' i) * B u v = 0 := by
      rw [sub_mul, h, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hi)
