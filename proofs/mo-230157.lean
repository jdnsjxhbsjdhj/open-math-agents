import OMAStatements.S_mo_230157
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_230157.main := by
  dsimp only
  refine ⟨fun n hn ↦ by omega, by omega, fun d ↦ by omega, ?_, ?_⟩
  · intro k
    exact ⟨3 * k + 3, by omega, by omega⟩
  · intro Idx CH _ deg
    constructor
    · constructor
      · intro h
        refine ⟨fun i ↦ (h i).2, fun i x hx ↦ ?_⟩
        exact (h i).1 (by rw [hx, map_zero])
      · rintro ⟨hsurj, hker⟩ i
        refine ⟨?_, hsurj i⟩
        intro x y hxy
        have h0 : deg i (x - y) = 0 := by rw [map_sub, hxy, sub_self]
        exact sub_eq_zero.mp (hker i (x - y) h0)
    · intro i x m hm hx hmx
      have hdeg0 : deg i x = 0 := by
        have h1 : (m : ℤ) * deg i x = 0 := by
          have := congrArg (deg i) hmx
          simpa [map_nsmul, nsmul_eq_mul] using this
        have hm0 : (m : ℤ) ≠ 0 := by omega
        exact (mul_eq_zero.mp h1).resolve_left hm0
      refine ⟨hdeg0, fun hbij ↦ hx (hbij.1 (by rw [hdeg0, map_zero]))⟩
