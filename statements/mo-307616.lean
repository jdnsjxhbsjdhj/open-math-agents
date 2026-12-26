import Mathlib

/- The classical limit of Khovanov homology through the Lee deformation. A link diagram is given by its edges E and crossings X, each crossing having four edges D x 0..3 in cyclic order, so the strands join 0 to 2 and 1 to 3. In the Lee basis a generator is a resolution v together with a two colouring c of edges that is constant on the circles of v, and the differential keeps c, with a nonzero coefficient on each edge of the cube. The theorem computes the homology for all such coefficients with square zero, shows such coefficients exist, and counts the answer as two to the number of link components. -/
namespace OMA.S_mo_307616

variable {E X : Type} [Fintype E] [Fintype X] [DecidableEq E] [DecidableEq X]

def Compat (D : X → Fin 4 → E) (v : X → Bool) (c : E → Bool) : Prop :=
  ∀ x, if v x then c (D x 1) = c (D x 2) ∧ c (D x 3) = c (D x 0)
    else c (D x 0) = c (D x 1) ∧ c (D x 2) = c (D x 3)

abbrev Gen (D : X → Fin 4 → E) := {p : (X → Bool) × (E → Bool) // Compat D p.1 p.2}

open Classical in
noncomputable def diff {K : Type} [Field K] (D : X → Fin 4 → E)
    (lam : (X → Bool) → X → (E → Bool) → K) : (Gen D → K) →ₗ[K] (Gen D → K) where
  toFun f p := ∑ x, if h : p.1.1 x = true ∧ Compat D (Function.update p.1.1 x false) p.1.2
    then lam (Function.update p.1.1 x false) x p.1.2 *
      f ⟨(Function.update p.1.1 x false, p.1.2), h.2⟩ else 0
  map_add' f g := by
    funext p
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split <;> simp [mul_add]
  map_smul' a f := by
    funext p
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split
    · ring
    · simp

def Good {K : Type} [Field K] (D : X → Fin 4 → E) (lam : (X → Bool) → X → (E → Bool) → K) : Prop :=
  (∀ v x c, v x = false → Compat D v c → Compat D (Function.update v x true) c → lam v x c ≠ 0) ∧
  diff D lam ∘ₗ diff D lam = 0

abbrev Frozen (D : X → Fin 4 → E) :=
  {p : Gen D // ∀ x, p.1.2 (D x 0) ≠ p.1.2 (D x 2) ∧ p.1.2 (D x 1) ≠ p.1.2 (D x 3)}

def Strand (D : X → Fin 4 → E) (e e' : E) : Prop :=
  ∃ x, (e = D x 0 ∧ e' = D x 2) ∨ (e = D x 1 ∧ e' = D x 3)

theorem main :
    ∀ (K : Type) [Field K] (E X : Type) [Fintype E] [Fintype X] [DecidableEq E] [DecidableEq X]
      (D : X → Fin 4 → E),
      (∃ lam : (X → Bool) → X → (E → Bool) → K, Good D lam) ∧
      (∀ lam : (X → Bool) → X → (E → Bool) → K, Good D lam →
        (∃ e : (LinearMap.ker (diff D lam) ⧸
              (LinearMap.range (diff D lam)).comap (LinearMap.ker (diff D lam)).subtype)
            ≃ₗ[K] (Frozen D → K),
          ∀ (z : LinearMap.ker (diff D lam)) (p : Frozen D),
            e (Submodule.Quotient.mk z) p = (z : Gen D → K) p.1) ∧
        (∀ par : E → Bool, (∀ x, par (D x 2) = !par (D x 0) ∧ par (D x 3) = !par (D x 1)) →
          Module.finrank K (LinearMap.ker (diff D lam) ⧸
              (LinearMap.range (diff D lam)).comap (LinearMap.ker (diff D lam)).subtype)
            = 2 ^ Nat.card (Quot (Strand D)))) := by
  sorry

end OMA.S_mo_307616
