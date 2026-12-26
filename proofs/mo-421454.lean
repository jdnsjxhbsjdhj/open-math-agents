import OMAStatements.S_mo_421454
import Mathlib

open OMA.S_mo_421454

theorem OMA.solution : type_of% @OMA.S_mo_421454.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A R' R _ _ _ π hsq f g hg
    refine ⟨?_, ?_⟩
    · intro g' hg' a x hx
      have hdiff : g' a - g a ∈ RingHom.ker π := by
        rw [RingHom.mem_ker, map_sub]
        have h1 : π (g' a) = f a := congrFun (congrArg DFunLike.coe hg') a
        have h2 : π (g a) = f a := congrFun (congrArg DFunLike.coe hg) a
        rw [h1, h2, sub_self]
      have h0 : (g' a - g a) * x = 0 := hsq _ _ hdiff hx
      linear_combination h0
    · refine ⟨{
        toFun := fun ⟨h, hh⟩ =>
          { toAddMonoidHom := h.toAddMonoidHom - g.toAddMonoidHom
            mem_ker := fun a => by
              rw [RingHom.mem_ker]
              change π (h a - g a) = 0
              rw [map_sub]
              have h1 : π (h a) = f a := congrFun (congrArg DFunLike.coe hh) a
              have h2 : π (g a) = f a := congrFun (congrArg DFunLike.coe hg) a
              rw [h1, h2, sub_self]
            leibniz := fun a b => by
              change h (a * b) - g (a * b) =
                g a * (h b - g b) + g b * (h a - g a)
              have ha : h a - g a ∈ RingHom.ker π := by
                rw [RingHom.mem_ker, map_sub]
                have h1 : π (h a) = f a := congrFun (congrArg DFunLike.coe hh) a
                have h2 : π (g a) = f a := congrFun (congrArg DFunLike.coe hg) a
                rw [h1, h2, sub_self]
              have hb : h b - g b ∈ RingHom.ker π := by
                rw [RingHom.mem_ker, map_sub]
                have h1 : π (h b) = f b := congrFun (congrArg DFunLike.coe hh) b
                have h2 : π (g b) = f b := congrFun (congrArg DFunLike.coe hg) b
                rw [h1, h2, sub_self]
              have h0 : (h a - g a) * (h b - g b) = 0 := hsq _ _ ha hb
              rw [map_mul, map_mul]
              linear_combination h0 }
        invFun := fun d =>
          have hd1 : d.toAddMonoidHom 1 = 0 := by
            have h1 := d.leibniz 1 1
            simp only [mul_one, map_one, one_mul] at h1
            have : d.toAddMonoidHom 1 + d.toAddMonoidHom 1 = d.toAddMonoidHom 1 + 0 := by
              rw [add_zero]; exact h1.symm
            exact add_left_cancel this
          ⟨{ toFun := fun a => g a + d.toAddMonoidHom a
             map_one' := by rw [map_one, hd1, add_zero]
             map_mul' := fun a b => by
               have h0 : d.toAddMonoidHom a * d.toAddMonoidHom b = 0 :=
                 hsq _ _ (d.mem_ker a) (d.mem_ker b)
               rw [map_mul, d.leibniz a b]
               linear_combination -h0
             map_zero' := by rw [map_zero, map_zero, add_zero]
             map_add' := fun a b => by rw [map_add, map_add]; ring },
           by
             ext a
             change π (g a + d.toAddMonoidHom a) = f a
             rw [map_add, RingHom.mem_ker.mp (d.mem_ker a), add_zero]
             exact congrFun (congrArg DFunLike.coe hg) a⟩
        left_inv := fun ⟨h, hh⟩ => by
          apply Subtype.ext; ext a
          change g a + (h a - g a) = h a
          ring
        right_inv := fun d => by
          cases d with
          | mk φ hker hleib =>
            dsimp only
            congr 1
            apply AddMonoidHom.ext; intro a
            change (g a + φ a) - g a = φ a
            ring }⟩
  · intro k R' R _ _ _ _ _ π hsurj f
    obtain ⟨r', hr'⟩ := hsurj (f Polynomial.X)
    refine ⟨Polynomial.aeval r', ?_⟩
    apply Polynomial.algHom_ext
    simp [hr']
  · intro x y hx hy
    rw [RingHom.mem_ker] at hx hy
    have hcast : ∀ z : ZMod 4, (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)) z = 0 →
        z = 0 ∨ z = 2 := by decide
    rcases hcast x hx with rfl | rfl <;> rcases hcast y hy with rfl | rfl <;> decide
  · let ev : Polynomial ℤ →+* ZMod 2 := Polynomial.eval₂RingHom (Int.castRingHom (ZMod 2)) 0
    have hker : ∀ p ∈ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 2 - Polynomial.C 2}, ev p = 0 := by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rw [map_mul, map_sub, map_pow]
      have hx0 : ev Polynomial.X = 0 := Polynomial.eval₂_X _ _
      have hc2 : ev (Polynomial.C 2) = 0 := by
        change Polynomial.eval₂ (Int.castRingHom (ZMod 2)) 0 (Polynomial.C 2) = 0
        rw [Polynomial.eval₂_C]; decide
      rw [hx0, hc2]
      simp
    refine ⟨Ideal.Quotient.lift _ ev hker, ?_⟩
    change Polynomial.eval₂ (Int.castRingHom (ZMod 2)) 0 Polynomial.X = 0
    exact Polynomial.eval₂_X _ _
  · refine ⟨fun g => ?_⟩
    let x : ZMod 4 := g (Ideal.Quotient.mk _ Polynomial.X)
    have hx : x ^ 2 = (2 : ZMod 4) := by
      let I : Ideal (Polynomial ℤ) := Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 2 - Polynomial.C 2}
      let q : Polynomial ℤ →+* RamAlg := Ideal.Quotient.mk I
      have h0 : q (Polynomial.X ^ 2 - Polynomial.C 2) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      have hg0 : g (q Polynomial.X) ^ 2 - g (q (Polynomial.C 2)) = 0 := by
        simpa [map_sub, map_pow] using congrArg g h0
      have hc2 : g (q (Polynomial.C 2)) = (2 : ZMod 4) := by
        have hp2 : (Polynomial.C (2 : ℤ) : Polynomial ℤ) = 2 := by simp
        exact (congrArg (g.comp q) hp2).trans (by simp [map_ofNat])
      rw [hc2] at hg0
      exact sub_eq_zero.mp hg0
    have hnosq : ∀ y : ZMod 4, y ^ 2 ≠ (2 : ZMod 4) := by decide
    exact hnosq x hx
