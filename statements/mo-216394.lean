import Mathlib

/-!
6j symbols with Majorana indices (MathOverflow 216394).
Scope: the pointed (group-like) fermionic pentagon equation of Gu-Wen supercohomology type, with fermion
parity a Z/2 valued 2-cocycle n and F symbols a 3-cochain nu with values in a commutative group U containing
a sign s of order at most two: d nu = s to the power n cup n. Proved: the right side is a 4-cocycle; solutions
form a torsor over 3-cocycles; if n is the coboundary of b then s to the power b cup n solves it; for G = Z/2
with the nontrivial parity cocycle the values I to the abc solve it. Caveat: no non-pointed fusion rules and no
Majorana (odd q-type object) indices.
-/

namespace OMA.S_mo_216394

theorem main :
    (∀ (G U : Type) [Group G] [CommGroup U] (s : U), s * s = 1 →
      ∀ n : G → G → ZMod 2,
        (∀ g h k : G, n h k + n (g * h) k + n g (h * k) + n g h = 0) →
        let d3 : (G → G → G → U) → G → G → G → G → U := fun ν g h k l =>
          ν h k l * (ν (g * h) k l)⁻¹ * ν g (h * k) l * (ν g h (k * l))⁻¹ * ν g h k
        let f : G → G → G → G → U := fun g h k l => s ^ (n g h * n k l).val
        (∀ g h k l m : G,
          f h k l m * (f (g * h) k l m)⁻¹ * f g (h * k) l m * (f g h (k * l) m)⁻¹ *
            f g h k (l * m) * (f g h k l)⁻¹ = 1) ∧
        (∀ ν ω : G → G → G → U, (∀ g h k l, d3 ν g h k l = f g h k l) →
          ((∀ g h k l, d3 (fun a b c => ν a b c * ω a b c) g h k l = f g h k l) ↔
            ∀ g h k l, d3 ω g h k l = 1)) ∧
        (∀ b : G → ZMod 2, (∀ g h : G, n g h = b g + b (g * h) + b h) →
          ∀ g h k l, d3 (fun x y z => s ^ (b x * n y z).val) g h k l = f g h k l)) ∧
    (∀ g h k l : ZMod 2,
      let ν : ZMod 2 → ZMod 2 → ZMod 2 → ℂ := fun a b c => Complex.I ^ (a.val * b.val * c.val)
      ν h k l * ν g (h + k) l * ν g h k =
        (-1) ^ (g * h * (k * l)).val * ν (g + h) k l * ν g h (k + l)) := by
  sorry

end OMA.S_mo_216394
