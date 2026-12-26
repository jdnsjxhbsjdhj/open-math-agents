import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Order.Directed

/-!
Source: https://mathoverflow.net/questions/262544
Credit: @Kay0k1

Exactness of the compact-support construction at the middle term of
a natural sequence of equivariant KK groups. The ordered indices model
G-compact supports under inclusion. We use the filtered colimit description
by representatives: equality means agreement on some larger support.
The theorem identifies eventual vanishing with coming from an arbitrary
support, assuming stagewise exactness. It does not construct KK groups
or establish the other equivariant homology axioms.
-/

namespace OMA.S_mo_262544

structure System {I : Type} [Preorder I] (obj : I → Type)
    [∀ i, AddCommGroup (obj i)] where
  push : ∀ {i j}, i ≤ j → obj i →+ obj j
  ident : ∀ i (x : obj i), push (le_refl i) x = x
  comp : ∀ {i j k} (h : i ≤ j) (l : j ≤ k) (x : obj i),
    push l (push h x) = push (h.trans l) x


theorem main :
    ∀ (I : Type) [Preorder I] [IsDirectedOrder I]
      (X Y Z : I → Type) [∀ i, AddCommGroup (X i)]
      [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]
      (A : System X) (B : System Y) (C : System Z) (f : ∀ i, X i →+ Y i)
      (g : ∀ i, Y i →+ Z i),
      (∀ i j (h : i ≤ j) x, B.push h (f i x) = f j (A.push h x)) →
      (∀ i j (h : i ≤ j) x, C.push h (g i x) = g j (B.push h x)) →
      (∀ i y, g i y = 0 ↔ ∃ x, f i x = y) →
      ∀ i (y : Y i),
        (∃ j, ∃ h : i ≤ j, C.push h (g i y) = 0) ↔
        ∃ k, ∃ x : X k, ∃ j, ∃ h : i ≤ j, ∃ l : k ≤ j,
          B.push l (f k x) = B.push h y := by
  sorry

end OMA.S_mo_262544
