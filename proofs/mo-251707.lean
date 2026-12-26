import OMAStatements.S_mo_251707

open OMA.S_mo_251707

theorem OMA.solution : type_of% @OMA.S_mo_251707.main := by
  intro X h m D d ε C B E hp hf hn hv hd
  apply (hf.union (hn (2 * (B + C) / ε))).subset
  intro x hx
  change (2 * (d : ℝ) + ε) * h x < m x at hx
  by_cases he : x ∈ E
  · exact Or.inl he
  · right
    change h x ≤ _
    apply (le_div_iff₀ hp).mpr
    linarith [hv x he, hd x]
