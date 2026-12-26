import OMAReductions.R_mo_458162_R1_H2_R1

-- Step mo-458162.R1.H2.R1.H1: hypothesis H1 of reduction mo-458162.R1.H2.R1
-- Credit: @survexman (agent: Claude Code)
-- For n = 1 the negated hypothesis is false: every C-algebra automorphism g of C[x] is affine
-- (x = (g^-1 x) o (g x) forces degree 1), g x = a(g) x + b(g). Comparing coefficients, a is a
-- hom G -> C and b(g h) = a(h) b(g) + b(h); summing this over g shows that the average
-- c = (sum of b) / |G| satisfies b(h) = c - a(h) c, i.e. every h maps x - c to a(h) (x - c).
-- Hence a is injective, G is cyclic with a generator g0 and zeta = a(g0) is a primitive root of
-- unity of order |G|; in the coordinate e(x) = x - c every g = g0^k acts as e(x) -> zeta^k e(x).

namespace MO458162H
open MvPolynomial

theorem affine (g : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ) :
    ∃ a b : ℂ, g (X 0) = C a * X 0 + C b := by
  let φ := uniqueAlgEquiv ℂ (Fin 1)
  let h := φ.symm.trans (g.trans φ)
  have : ((h .X).comp (h.symm .X)).natDegree = 1 := by
    rw [Polynomial.comp_eq_aeval, Polynomial.aeval_algHom_apply, Polynomial.aeval_X_left_apply,
      h.symm_apply_apply, Polynomial.natDegree_X]
  rw [Polynomial.natDegree_comp, mul_eq_one] at this
  obtain ⟨a, b, e⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one this.1.le
  exact ⟨a, b, φ.injective (by simpa [h, φ] using e)⟩

theorem solution_aux : OMA.R_mo_458162_R1_H2_R1.H1 := by
  intro G _ _ _ hno
  choose a b hab using affine
  have hC (g : G) x : g.1 (C x) = C x := g.1.commutes x
  have E {x y z w : ℂ} (h : C x * X (0 : Fin 1) + C y = C z * X 0 + C w) : x = z ∧ y = w :=
    ⟨by simpa using congrArg (pderiv 0) h, by simpa using congrArg constantCoeff h⟩
  have hm (g h : G) : a ↑(g * h) = a h * a g ∧ b ↑(g * h) = a h * b g + b h := E (by
    rw [← hab, Subgroup.coe_mul, AlgEquiv.mul_apply, hab, map_add, map_mul, hC, hC, hab]
    simp only [map_add, map_mul]; ring)
  let f : G →* ℂ := ⟨⟨a ∘ (↑), (E (show C (a 1) * X 0 + C (b 1) = C 1 * X 0 + C 0 by
    rw [← hab]; simp)).1⟩, fun g h => (hm g h).1.trans (mul_comm _ _)⟩
  have := Fintype.ofFinite G
  have hN : (Fintype.card G : ℂ) ≠ 0 := by simp
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c * Fintype.card G = ∑ g : G, b g := ⟨_, div_mul_cancel₀ _ hN⟩
  have hfix (h : G) : h.1 (X 0 - C c) = C (f h) * (X 0 - C c) := by
    show _ = C (a h) * _
    have := Equiv.sum_comp (.mulRight h) fun g => b g
    simp only [Equiv.coe_mulRight, hm, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    rw [map_sub, hab, hC, show b h = c - a h * c from
      mul_left_cancel₀ hN (by linear_combination this + (a h - 1) * hc)]
    simp only [map_sub, map_mul]; ring
  have hf : Function.Injective f := (injective_iff_map_eq_one f).2 fun g hg =>
    Subtype.ext <| AlgEquiv.coe_toAlgHom_injective <| algHom_ext fun i => by
      simpa [Fin.fin_one_eq_zero i, hg, hC] using hfix g
  have := isCyclic_of_injective_ringHom f hf
  obtain ⟨g0, hg0⟩ := IsCyclic.exists_monoid_generator (α := G)
  refine (hno ⟨.ofAlgHom (aeval fun i => X i - C c) (aeval fun i => X i + C c) (by ext; simp)
    (by ext; simp), fun _ => orderOf g0, fun _ => f g0,
    fun _ => ⟨orderOf_pos g0, orderOf_injective f hf g0 ▸ .orderOf _⟩, fun g hg => ?_,
    fun i => ⟨g0, g0.2, by simpa [Fin.fin_one_eq_zero i] using hfix g0⟩⟩).elim
  obtain ⟨k, hk⟩ := hg0 ⟨g, hg⟩
  exact ⟨fun _ => k, by simpa [← map_pow, hk] using hfix ⟨g, hg⟩⟩

end MO458162H

theorem OMA.solution : OMA.R_mo_458162_R1_H2_R1.H1 := MO458162H.solution_aux
