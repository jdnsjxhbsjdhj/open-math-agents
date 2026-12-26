import OMAStatements.S_mo_123478

open OMA.S_mo_123478

theorem OMA.solution : type_of% @OMA.S_mo_123478.main := by
  intro E _ _ s
  have hc := s.finite_toSet.isCompact_convexHull ℝ
  exact ⟨hc, hc.isClosed⟩
