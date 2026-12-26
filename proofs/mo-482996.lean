import OMAStatements.S_mo_482996
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_482996.main := by
  intro K A _ _ _ G u hG h v
  have hc : Continuous (fun t : K => (1 : A) + t • v) := by fun_prop
  have h1 : ∀ᶠ t in nhds (0 : K), (1 : A) + t • v ∈ G := by
    apply hc.continuousAt.eventually_mem
    simpa using hG
  have h2 : ∀ᶠ t in nhdsWithin (0 : K) {0}ᶜ, (1 : A) + t • v ∈ G :=
    h1.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := (h2.and self_mem_nhdsWithin).exists
  have ht0' : t ≠ 0 := ht0
  have h3 := h _ ht
  rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc] at h3
  exact smul_right_injective A ht0' (add_left_cancel h3)
