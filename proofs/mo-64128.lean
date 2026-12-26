import OMAStatements.S_mo_64128
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_64128.main := by
  constructor
  · intro K _ g S
    simp [← (⟨⟨⟨fun f ↦ ⟨.of (f s(·, ·)), by ext; simp [Sym2.eq_swap]⟩, fun _ _ ↦ rfl⟩,
        fun _ _ ↦ rfl⟩, (Sym2.lift ⟨_, fun i j ↦ congrFun₂ ·.2 j i⟩),
        Sym2.lift.right_inv, fun _ ↦ rfl⟩ : (_ → K) ≃ₗ[K] S).finrank_eq,
      Sym2.card, Nat.choose_two_right]
    ring_nf
  · refine ⟨fun r g h ↦ ?_, fun g h ↦ by cases g <;> simp; ring_nf; omega⟩
    have := g.two_dvd_mul_add_one
    have := r.two_dvd_mul_add_one
    obtain ⟨d, rfl⟩ := Nat.le.dest h
    simp
    ring_nf at *
    omega
