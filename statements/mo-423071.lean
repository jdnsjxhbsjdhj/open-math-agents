import Mathlib

/- Algebraic core of the moduli space of 1-cocycles Z^1(W, H) and its affine GIT quotient
functions appearing in Fargues-Scholze. For a group W acting on a group H by automorphisms,
defines the set of 1-cocycles Z^1(W, H), proves that coboundary conjugation
(g . c)(w) = g * c(w) * (w . g)^{-1} is a genuine left action of H on Z^1(W, H), proves that
for a normal subgroup P <= W acting trivially on H the inflation map Z^1(W/P, H) -> Z^1(W, H)
is an H-equivariant injection onto cocycles trivial on P (modeling the colimit transition maps
Z^1(W_E/P, Ghat) -> Z^1(W_E, Ghat)), and proves that for trivial action and H = GL_n(K), the
matrix trace excursion function c |-> tr(c(w)) is H-invariant. -/
namespace OMA.S_mo_423071

/-- A 1-cocycle `c : W → H` for an action `σ : W →* MulAut H`. -/
structure Cocycle (W H : Type*) [Group W] [Group H] (σ : W →* MulAut H) where
  toFun : W → H
  map_mul' : ∀ w₁ w₂ : W, toFun (w₁ * w₂) = toFun w₁ * σ w₁ (toFun w₂)

/-- The coboundary conjugation action of `H` on `Z¹(W, H)`. -/
def coboundaryAct {W H : Type*} [Group W] [Group H] {σ : W →* MulAut H}
    (g : H) (c : Cocycle W H σ) : Cocycle W H σ where
  toFun w := g * c.toFun w * (σ w g)⁻¹
  map_mul' w₁ w₂ := by
    rw [c.map_mul', map_mul, map_mul, map_inv, map_mul]
    simp [mul_assoc]

theorem main :
    ∀ (W H : Type*) [Group W] [Group H] (σ : W →* MulAut H),
      (∀ c : Cocycle W H σ, coboundaryAct 1 c = c) ∧
      (∀ (g₁ g₂ : H) (c : Cocycle W H σ),
        coboundaryAct (g₁ * g₂) c = coboundaryAct g₁ (coboundaryAct g₂ c)) ∧
      (∀ (P : Subgroup W) [P.Normal] (hP : ∀ p ∈ P, σ p = 1),
        let σbar : (W ⧸ P) →* MulAut H := QuotientGroup.lift P σ hP
        let infl : Cocycle (W ⧸ P) H σbar → Cocycle W H σ := fun c =>
          ⟨fun w => c.toFun (QuotientGroup.mk w), fun w₁ w₂ => by
            have h := c.map_mul' (QuotientGroup.mk w₁) (QuotientGroup.mk w₂)
            change c.toFun (QuotientGroup.mk (w₁ * w₂)) =
              c.toFun (QuotientGroup.mk w₁) * σ w₁ (c.toFun (QuotientGroup.mk w₂)) at h
            exact h⟩
        Function.Injective infl ∧
        (∀ g c, infl (coboundaryAct g c) = coboundaryAct g (infl c)) ∧
        (Set.range infl = { c : Cocycle W H σ | ∀ p ∈ P, c.toFun p = 1 })) ∧
      (∀ (K : Type*) [CommRing K] (n : ℕ)
        (g : Matrix.GeneralLinearGroup (Fin n) K)
        (c : Cocycle W (Matrix.GeneralLinearGroup (Fin n) K) 1) (w : W),
        Matrix.trace ((coboundaryAct g c).toFun w).val = Matrix.trace (c.toFun w).val) := by
  sorry

end OMA.S_mo_423071
