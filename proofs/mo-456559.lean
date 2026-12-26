import OMAStatements.S_mo_456559
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_456559.main := by
  intro G X _ _ H hN R hR
  refine ⟨?_, ?_⟩
  · intro x hx g h hh
    have h1 : g⁻¹ * h * g ∈ H := by
      simpa using hN.conj_mem h hh g⁻¹
    have h2 := hx _ h1
    calc h • g • x = g • ((g⁻¹ * h * g) • x) := by
          simp only [smul_smul]
          congr 1
          group
      _ = g • x := by rw [h2]
  · intro x
    constructor
    · intro hx
      exact ⟨fun h _ => hx h, fun r _ => hx r⟩
    · rintro ⟨hx, hr⟩ g
      obtain ⟨r, hrR, h, hh, rfl⟩ := hR g
      rw [mul_smul, hx h hh, hr r hrR]
