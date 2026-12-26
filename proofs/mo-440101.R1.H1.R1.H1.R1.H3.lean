import OMAReductions.R_mo_440101_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_440101_R1_H1_R1_H1_R1_H3

open OMA.R_mo_440101_R1_H1_R1_H1_R1

private theorem commutator_unbounded {G : Type} [Group G] (S : Set G) (d : ℕ) (hd : 0 < d)
    (hpow : ∀ x ∈ S, x ^ d = 1) (hgen : Subgroup.closure S = ⊤)
    (hinf : Monoid.exponent G = 0) : Monoid.exponent (commutator G) = 0 := by
  by_contra h
  let D := commutator G
  let f : G →* Abelianization G := Abelianization.of
  let g := (powMonoidHom (α := Abelianization G) d).comp f
  have hle : Subgroup.closure S ≤ g.ker := by
    rw [Subgroup.closure_le]
    intro x hx
    change f x ^ d = 1
    rw [← map_pow, hpow x hx, map_one]
  have hp (x : G) : x ^ d ∈ D := by
    have hx : g x = 1 := hle (hgen ▸ Subgroup.mem_top x)
    change f x ^ d = 1 at hx
    have hm : x ^ d ∈ f.ker := by
      change f (x ^ d) = 1
      exact (map_pow f x d).trans hx
    simpa [f, D] using hm
  obtain ⟨x, hx⟩ := Monoid.exponent_eq_zero_iff_forall.mp hinf
    (d * Monoid.exponent D) (Nat.mul_pos hd (Nat.pos_of_ne_zero h))
  exact hx ((pow_mul x d _).trans (Subgroup.pow_exponent_eq_one (hp x)))

end OMA.P_mo_440101_R1_H1_R1_H1_R1_H3

open OMA.P_mo_440101_R1_H1_R1_H1_R1_H3 in
theorem OMA.solution : OMA.R_mo_440101_R1_H1_R1_H1_R1.H3 :=
  fun _ _ S d hd hpow hgen hinf =>
  commutator_unbounded S d hd hpow hgen hinf
