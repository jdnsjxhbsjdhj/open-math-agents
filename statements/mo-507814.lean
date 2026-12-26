import Mathlib

namespace OMA.S_mo_507814

/-!
Definition of the equivariant derived category for schemes (MathOverflow 507814).

The post asks how to define the equivariant derived category D_G(X) for a
scheme X over an arbitrary commutative ring R (not necessarily a field of
characteristic zero) with an affine group scheme action G/R, and why the
naive derived category D(Coh_G(X)) is not the right object.

We formalize the exact modular-representation-theory obstruction behind why
naive G-invariants fail over general commutative rings:
1. Left exactness of G-invariants: for any commutative ring R, group G, and
   G-equivariant R-linear map f : M ->ₗ[R] N between linear representations,
   f restricts to a linear map M^G ->ₗ[R] N^G, and preserves injectivity
   (so (-)^G preserves kernels / monomorphisms).
2. Failure of right exactness in characteristic 2: for G = Multiplicative (ZMod 2)
   acting on the regular representation M = ZMod 2 × ZMod 2 by swapping
   coordinates, and the augmentation eps : M ->ₗ[ZMod 2] ZMod 2 sending
   (a, b) ↦ a + b to the trivial representation N = ZMod 2, eps is
   G-equivariant and surjective, yet every fixed point (a, b) ∈ M^G satisfies
   a = b, so eps(a, b) = 0. Hence the induced map M^G -> N^G is not
   surjective (it is identically zero).

Scope caveat: this formalizes the left-exactness vs non-right-exactness
obstruction for G-invariants over ZMod 2 (a key source of failure of naive
equivariant constructions outside characteristic zero), not the Bernstein-Lunts
resolution, quotient-stack derived categories, or affine group schemes.
-/

def fixedSub {R G M : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
    (ρ : G →* (M →ₗ[R] M)) : Submodule R M where
  carrier := { m : M | ∀ g : G, ρ g m = m }
  zero_mem' g := map_zero (ρ g)
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  smul_mem' r x hx g := by rw [map_smul, hx g]

def swapRep : Multiplicative (ZMod 2) →* ((ZMod 2 × ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2)) where
  toFun g :=
    if Multiplicative.toAdd g = 0 then LinearMap.id
    else
      { toFun := fun p => (p.2, p.1)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro p
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro p
    have hg : Multiplicative.toAdd g = 0 ∨ Multiplicative.toAdd g = 1 := by
      generalize Multiplicative.toAdd g = x
      fin_cases x
      · left; rfl
      · right; rfl
    have hh : Multiplicative.toAdd h = 0 ∨ Multiplicative.toAdd h = 1 := by
      generalize Multiplicative.toAdd h = x
      fin_cases x
      · left; rfl
      · right; rfl
    rcases hg with hg0 | hg1 <;> rcases hh with hh0 | hh1
    · simp [hg0, hh0]
    · simp [hg0, hh1]
    · simp [hg1, hh0]
    · have hadd : (1 : ZMod 2) + 1 = 0 := by decide
      simp [hg1, hh1, hadd]

def trivRep : Multiplicative (ZMod 2) →* (ZMod 2 →ₗ[ZMod 2] ZMod 2) where
  toFun _ := LinearMap.id
  map_one' := rfl
  map_mul' _ _ := rfl

def augMap : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun p := p.1 + p.2
  map_add' p q := by dsimp; ring
  map_smul' r p := by dsimp; ring

theorem main :
    (∀ (R G M N : Type) [CommRing R] [Group G]
      [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
      (ρM : G →* (M →ₗ[R] M)) (ρN : G →* (N →ₗ[R] N))
      (f : M →ₗ[R] N),
      (∀ g : G, ∀ m : M, f (ρM g m) = ρN g (f m)) →
      (∀ m ∈ fixedSub ρM, f m ∈ fixedSub ρN) ∧
      (Function.Injective f →
        ∀ m₁ ∈ fixedSub ρM, ∀ m₂ ∈ fixedSub ρM, f m₁ = f m₂ → m₁ = m₂)) ∧
    ((∀ g : Multiplicative (ZMod 2), ∀ p : ZMod 2 × ZMod 2,
        augMap (swapRep g p) = trivRep g (augMap p)) ∧
      Function.Surjective augMap ∧
      (∃ y ∈ fixedSub trivRep, ∀ p ∈ fixedSub swapRep, augMap p ≠ y)) := by
  sorry

end OMA.S_mo_507814
