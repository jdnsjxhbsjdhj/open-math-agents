import OMAStatements.S_mo_222046

open Filter Topology

/-- Alternate the indicators of the irrationals and the rationals.  A subsequence
of constant parity vanishes on a dense set, but the full sequence oscillates everywhere. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_222046.main) := by
  classical
  intro principle
  let Q : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  let f (n : ℕ) (x : ℝ) : ℝ :=
    if n % 2 = 0 then (if x ∈ Q then 0 else 1) else (if x ∈ Q then 1 else 0)
  have claim := principle f (fun _ => 0) ?_
  · obtain ⟨D, dense, conv⟩ := claim
    obtain ⟨x, hx⟩ := dense.nonempty
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((conv x hx).eventually (gt_mem_nhds zero_lt_one))
    have he := hN (2 * N) (by omega)
    have ho := hN (2 * N + 1) (by omega)
    by_cases h : x ∈ Q <;> simp [f, h, Nat.add_mod] at he ho
  intro φ _
  by_cases even : ∃ᶠ j in atTop, φ j % 2 = 0
  · obtain ⟨ψ, inc, parity⟩ := extraction_of_frequently_atTop even
    refine ⟨ψ, inc, Q, Rat.denseRange_cast, fun x hx => ?_⟩
    simp [f, parity, hx]
  · obtain ⟨ψ, inc, parity⟩ := extraction_of_frequently_atTop (not_frequently.mp even).frequently
    refine ⟨ψ, inc, Qᶜ, dense_irrational, fun x hx => ?_⟩
    simp [f, parity, show x ∉ Q from hx]
