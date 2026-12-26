import OMAStatements.S_mo_482910

open OMA.S_mo_482910

theorem OMA.solution : type_of% @OMA.S_mo_482910.main := by
  intro K V G _ _ _ _ ρ ι _ π A hid hsum hcomm hA
  have hid' : ∀ i v, π i (π i v) = π i v := fun i v => by
    simpa using LinearMap.congr_fun (hid i) v
  have hcomm' : ∀ i g v, π i (ρ g v) = ρ g (π i v) := fun i g v => by
    simpa using LinearMap.congr_fun (hcomm i g) v
  have hsum' : ∀ v, ∑ i, π i v = v := fun v => by
    rw [← LinearMap.sum_apply, hsum, LinearMap.id_apply]
  constructor
  · intro hT i w hw
    obtain ⟨u, rfl⟩ := hw
    constructor
    · intro hinv
      exact ⟨π i u, (hT _).1 hinv, hid' i u⟩
    · rintro ⟨a, ha, hau⟩ g
      rw [← hau, ← hcomm', (hT a).2 ha g]
  · intro hW v
    have hinvi : ∀ i, (∀ g, ρ g v = v) → ∀ g, ρ g (π i v) = π i v := fun i hinv g => by
      rw [← hcomm', hinv g]
    constructor
    · intro hinv
      rw [← hsum' v]
      refine Submodule.sum_mem _ (fun i _ => hA i ?_)
      exact (hW i (π i v) ⟨v, rfl⟩).1 (hinvi i hinv)
    · intro ha g
      have hi : ∀ i, ρ g (π i v) = π i v := fun i =>
        (hW i (π i v) ⟨v, rfl⟩).2 ⟨v, ha, rfl⟩ g
      rw [← hsum' v, map_sum]
      exact Finset.sum_congr rfl (fun i _ => hi i)
