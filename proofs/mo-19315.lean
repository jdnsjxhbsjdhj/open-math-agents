import OMAStatements.S_mo_19315
import Mathlib

open OMA.S_mo_19315

theorem OMA.solution : type_of% @OMA.S_mo_19315.main := by
  refine ⟨rfl, ?_, ?_⟩
  · intro g h v w
    refine ⟨?_, ?_, ?_⟩
    · simp [move, mul]
      grind
    · simp [pair, move]
      grind
    · simp [move]
  intro K M _ _ β c ρ d b₁ b₀ c₁ c₂ r₁ ra
  have left (g : D) : mul unit g = g := by simp [mul, unit]
  have right (g : D) : mul g unit = g := by simp [mul, unit]
  constructor
  · intro H
    have splitD (x : K) (g : D) : d x g = d x unit + d 0 g := by
      simpa only [b₀, c₁, left, r₁, Lean.Grind.AddCommMonoid.add_zero] using H x unit 0 g
    refine ⟨fun x => d x unit, fun g => d 0 g, splitD, ?_, ?_, ?_⟩
    · intro x y
      simpa only [b₁, c₁, left, r₁, Lean.Grind.AddCommMonoid.add_zero] using H x unit y unit
    · intro g x
      have e := H 0 g x unit
      rw [right, c₂, Lean.Grind.AddCommMonoid.zero_add, Lean.Grind.AddCommMonoid.add_zero,
        splitD (β g x) g] at e
      grind
    · intro g h
      have e := H 0 g 0 h
      rw [b₀, Lean.Grind.AddCommMonoid.zero_add, Lean.Grind.AddCommMonoid.zero_add,
        splitD (c g h) (mul g h)] at e
      exact e
  · rintro ⟨F, a, hd, hf, he, hc⟩ x g y h
    rw [hd, hf, hf, he, hd, hd, ra]
    have e := hc g h
    grind
