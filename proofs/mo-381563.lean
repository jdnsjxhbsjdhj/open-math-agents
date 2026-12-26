import OMAStatements.S_mo_381563
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_381563.main := by
  intro R M I _ _ _ _ N P
  dsimp only
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro m l; simp
  · intro c₁ h₁ c₂ h₂ m l
    change N m l (c₁ (m * l) + c₂ (m * l)) = P l (c₁ m + c₂ m)
    rw [map_add, map_add, h₁ m l, h₂ m l]
  · intro r c hc m l
    change N m l (r • c (m * l)) = P l (r • c m)
    rw [map_smul, map_smul, hc m l]
  · intro f hNf hPf c hc m l
    rw [hNf, hc m l, hPf]
  · intro m l₁ l₂ hNcomm hNP12 hNP21 c hc
    have h1 := hc (m * l₁) l₂
    have h2 := hc (m * l₂) l₁
    calc P l₂ (P l₁ (c m))
        = P l₂ (N m l₁ (c (m * l₁))) := by rw [hc m l₁]
      _ = N m l₁ (P l₂ (c (m * l₁))) := (hNP12 _).symm
      _ = N m l₁ (N (m * l₁) l₂ (c (m * l₁ * l₂))) := by rw [h1]
      _ = N m l₁ (N (m * l₁) l₂ (c (m * l₂ * l₁))) := by
            rw [show m * l₁ * l₂ = m * l₂ * l₁ by rw [mul_assoc, mul_comm l₁ l₂, ← mul_assoc]]
      _ = N m l₂ (N (m * l₂) l₁ (c (m * l₂ * l₁))) := hNcomm _
      _ = N m l₂ (P l₁ (c (m * l₂))) := by rw [h2]
      _ = P l₁ (N m l₂ (c (m * l₂))) := hNP21 _
      _ = P l₁ (P l₂ (c m)) := by rw [hc m l₂]
