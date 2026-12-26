import Mathlib

/-!
# Composition of Correspondences (Spans) and Grothendieck Group Completion

Source: https://mathoverflow.net/q/131011 (question body).

The question asks whether Kasparov bivariant `KK`-theory admits a universal
characterization as an abelianization / stabilization of correspondences of
differentiable stacks, analogous to motivic cohomology.

We formalize the two exact foundational constructions behind abelianized
correspondence categories:
1. Category-like composition of correspondences (spans) `X ← M → Y` via
   fiber products `M₁ ×_Y M₂ = { (m₁, m₂) | r₁ m₁ = l₂ m₂ }`:
   - Left and right identity laws: the diagonal span `X ← X → X` acts as a
     two-sided identity up to canonical span-preserving bijection.
   - Associativity: `(M₁ ×_Y M₂) ×_Z M₃` is canonically in span-preserving
     bijection with `M₁ ×_Y (M₂ ×_Z M₃)` (intertwining both outer legs!).
2. Universal Grothendieck-group abelianization of any commutative monoid `M`:
   using `Setoid` relation `(a, b) ≈ (c, d) ↔ ∃ e, a + d + e = b + c + e`, the
   quotient `K(M) = Quotient (grothSetoid M)` is an additive commutative group
   with canonical monoid map `ι(m) = ⟦(m, 0)⟧`, and every `AddMonoidHom`
   `f : M →+ G` into an `AddCommGroup G` factors uniquely through `ι`!

Not stated: differentiable stacks, smooth groupoid `C*`-algebras, Kasparov
`KK`-theory, and motivic cohomology, which are not currently in Mathlib.

Credit: @yhay81
-/

namespace OMA.S_mo_131011

universe u v w z

/-- Fiber-product composition of two spans `X ←[l₁] M₁ [r₁]→ Y` and `Y ←[l₂] M₂ [r₂]→ Z`. -/
def spanComp {Y : Type v} {M₁ : Type u} {M₂ : Type w}
    (r₁ : M₁ → Y) (l₂ : M₂ → Y) : Type (max u w) :=
  { p : M₁ × M₂ // r₁ p.1 = l₂ p.2 }

/-- Grothendieck-group equivalence relation on `M × M`. -/
def grothSetoid (M : Type u) [AddCommMonoid M] : Setoid (M × M) where
  r p q := ∃ e : M, p.1 + q.2 + e = p.2 + q.1 + e
  iseqv := by
    refine ⟨fun p => ⟨0, by abel⟩, ?_, ?_⟩
    · rintro p q ⟨e, he⟩
      exact ⟨e, by simpa [add_comm, add_left_comm, add_assoc] using he.symm⟩
    · rintro p q r ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
      refine ⟨q.1 + q.2 + e₁ + e₂, ?_⟩
      have h1 : (p.1 + q.2 + e₁) + (q.1 + r.2 + e₂) = (p.2 + q.1 + e₁) + (q.2 + r.1 + e₂) :=
        congrArg₂ (· + ·) he₁ he₂
      calc p.1 + r.2 + (q.1 + q.2 + e₁ + e₂)
          = (p.1 + q.2 + e₁) + (q.1 + r.2 + e₂) := by abel
        _ = (p.2 + q.1 + e₁) + (q.2 + r.1 + e₂) := h1
        _ = p.2 + r.1 + (q.1 + q.2 + e₁ + e₂) := by abel

theorem main : (∀ (X Y : Type u) (M : Type v) (l : M → X) (r : M → Y), (∃ e : spanComp (id : X → X) l ≃ M, ∀ p, l (e p) = p.1.1 ∧ r (e p) = r p.1.2) ∧ (∃ e : spanComp r (id : Y → Y) ≃ M, ∀ p, l (e p) = l p.1.1 ∧ r (e p) = p.1.2)) ∧ (∀ (X Y Z W : Type u) (M₁ M₂ M₃ : Type v) (l₁ : M₁ → X) (r₁ : M₁ → Y) (l₂ : M₂ → Y) (r₂ : M₂ → Z) (l₃ : M₃ → Z) (r₃ : M₃ → W), ∃ e : spanComp (fun p : spanComp r₁ l₂ => r₂ p.1.2) l₃ ≃ spanComp r₁ (fun q : spanComp r₂ l₃ => l₂ q.1.1), ∀ p, l₁ (e p).1.1 = l₁ p.1.1.1.1 ∧ r₃ (e p).1.2.1.2 = r₃ p.1.2) ∧ (∀ (M : Type u) [AddCommMonoid M] (G : Type v) [AddCommGroup G] (f : M →+ G), ∃! g : Quotient (grothSetoid M) → G, (∀ m : M, g (Quotient.mk (grothSetoid M) (m, 0)) = f m) ∧ ∀ p q : M × M, g (Quotient.mk (grothSetoid M) (p.1 + q.1, p.2 + q.2)) = g (Quotient.mk (grothSetoid M) p) + g (Quotient.mk (grothSetoid M) q)) := by sorry

end OMA.S_mo_131011
