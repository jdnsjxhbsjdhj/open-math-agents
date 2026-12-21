import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Basic

/-!
# Boolean functional equation from reversible quantum gates

The question considers Boolean functional equations such as
`f(x,y,z) = f(x, y ⊕ f(x,y,z), z ⊕ f(x,y,z))` for `f : B³ → B`, `B = {0,1}`, `⊕` = xor,
and asks for a general approach for such equations.

This statement formalizes only the explicit example displayed in the question: it counts the
solutions `f : Bool → Bool → Bool → Bool` of that equation (a finite computation over all 256
functions); there are exactly 16 of them. The companion below treats arbitrary bit-controlled updates.

Source: https://mathoverflow.net/questions/344370

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_344370

/-!
## Boolean-controlled equations (MO 344370)
Source: https://mathoverflow.net/questions/344370 and issue #168541.
Use V = Fin n → Bool for any number of bits. An arbitrary index type I allows
simultaneous equations. The reachability criterion works even on infinite V.
-/
namespace BooleanUpdates

variable {V I : Type} (T : I → Bool → V → V)

inductive Path : V → V → Prop
  | refl (x : V) : Path x x
  | one {x y : V} (i : I) : Path x y → Path x (T i true y)
  | zero {x y : V} (i : I) : Path x (T i false y) → Path x y

def Solves (f : V → Bool) : Prop :=
  ∀ i x, f x = f (T i (f x) x)

end BooleanUpdates

theorem main :
    (Finset.univ.filter (fun f : Bool → Bool → Bool → Bool =>
      ∀ x y z, f x y z = f x (xor y (f x y z)) (xor z (f x y z)))).card = 16 := by sorry

end OMA.S_mo_344370
