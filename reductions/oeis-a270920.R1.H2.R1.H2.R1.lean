import OMAReductions.R_oeis_a270920_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a270920_R1_H2_R1_H2_R1

/-- A square root of -2 gives an integral norm by a small lattice vector. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → IsSquare (-2 : ZMod m) → ∃ a b : ℕ, m = a^2 + 2*b^2

/-- Only the obstructed inputs still need a fifth-power shift. -/
def H2 : Prop :=
  ∀ n : ℕ, 450 < n →
    (∀ d m : ℕ, 0 < m → 8*n+1 = d^2*m → ¬ IsSquare (-2 : ZMod m)) →
    ∃ t : ℕ, ∃ z : ℤ, |z^5| ≤ n ∧ (n : ℤ) = t + z^5 ∧
      ∃ u v : ℕ, 1 < u ∧ 0 < v ∧ 8*t+1 = u^2 + 2*v^2

-- Reducing modulo four forces u odd and v even. Division by two is exact
-- since the two consecutive factors have even product.
private lemma decodeNorm {t u v : ℕ} (h : 8*t+1 = u^2 + 2*v^2) :
    ∃ x y : ℕ, u = 2*x+1 ∧ v = 2*y ∧ t = x*(x+1)/2 + y^2 := by
  obtain ⟨x, hx | hx⟩ := Nat.even_or_odd' u
  · rw [hx] at h
    ring_nf at h
    omega
  obtain ⟨y, hy | hy⟩ := Nat.even_or_odd' v
  · refine ⟨x, y, hx, hy, ?_⟩
    rw [hx, hy] at h
    have he : x*(x+1) + 2*y^2 = 2*t := by nlinarith
    omega
  · rw [hx, hy] at h
    ring_nf at h
    omega

theorem main : H1 → H2 → OMA.R_oeis_a270920_R1_H2_R1.H2 := by
  intro h₁ h₂ n hn hn₀
  by_cases hs : ∃ d m : ℕ, 0 < m ∧ 8*n+1 = d^2*m ∧ IsSquare (-2 : ZMod m)
  · obtain ⟨d, m, hm, he, hr⟩ := hs
    obtain ⟨a, b, hab⟩ := h₁ m hm hr
    have h : 8*n+1 = (d*a)^2 + 2*(d*b)^2 := by rw [he, hab]; ring
    obtain ⟨x, y, _, _, hx⟩ := decodeNorm h
    -- A zero index can be replaced by 1, paid for by (-1)^5.
    by_cases hzero : x = 0
    · subst x
      simp at hx
      have hy : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at hx; omega)
      refine ⟨1, y, -1, by decide, hy, ?_, ?_⟩
      · norm_num; omega
      · norm_num
        exact_mod_cast hx
    by_cases hy : y = 0
    · subst y
      simp at hx
      refine ⟨x, 1, -1, Nat.pos_of_ne_zero hzero, by decide, ?_, ?_⟩
      · norm_num; omega
      · norm_num
        exact_mod_cast hx
    refine ⟨x, y, 0, Nat.pos_of_ne_zero hzero, Nat.pos_of_ne_zero hy, ?_, ?_⟩
    · simp
    · simp only [zero_pow (by decide : 5 ≠ 0), add_zero]
      exact_mod_cast hx
  · obtain ⟨t, z, hz, he, u, v, hu, hv, h⟩ :=
      h₂ n hn (fun d m hm hd hr => hs ⟨d, m, hm, hd, hr⟩)
    obtain ⟨x, y, hx, hy, ht⟩ := decodeNorm h
    refine ⟨x, y, z, by omega, by omega, hz, ?_⟩
    rw [he, ht]
    push_cast
    rfl

end OMA.R_oeis_a270920_R1_H2_R1_H2_R1
