import OMAStatements.S_mo_404856
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_404856.main := by
  intro p _ hp
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h')
  refine ⟨?_, ?_⟩
  · intro a r ha
    have key : ((‖∑ x : ZMod p, ZMod.stdAddChar (a * x ^ 2 + r * x)‖ : ℝ) : ℂ) ^ 2 = (p : ℂ) := by
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum, Finset.sum_comm]
      have h1 : ∀ y : ZMod p, (∑ x : ZMod p, (ZMod.stdAddChar (a * x ^ 2 + r * x) : ℂ) *
          (starRingEnd ℂ) (ZMod.stdAddChar (a * y ^ 2 + r * y))) =
          ∑ t : ZMod p, (ZMod.stdAddChar (a * t ^ 2 + r * t) : ℂ) *
            ZMod.stdAddChar (y * (2 * a * t)) := by
        intro y
        rw [← Equiv.sum_comp (Equiv.addRight y)]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 1
        simp only [Equiv.coe_addRight]
        ring
      rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_comm]
      simp_rw [← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
      rw [Finset.sum_eq_single 0]
      · simp [ZMod.card]
      · intro t _ ht
        simp [h2, ha, ht]
      · simp
    exact_mod_cast key
  · have h : ∀ x d : ZMod p, (ZMod.stdAddChar (x ^ 2) * ZMod.stdAddChar (-3 * (x + d) ^ 2) *
        ZMod.stdAddChar (3 * (x + 2 * d) ^ 2) * ZMod.stdAddChar (-(x + 3 * d) ^ 2) : ℂ) = 1 := by
      intro x d
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
        ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))]
      congr 1
      ring
    simp_rw [h]
    simp [ZMod.card, sq]
