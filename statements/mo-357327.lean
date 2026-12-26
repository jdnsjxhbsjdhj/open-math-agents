/-
ℓ-adic and profinite completion of homotopy groups: inverse-limit universal property and ℓ-primary splitting

Source: https://mathoverflow.net/questions/357327
Recalling Toën's programme on schematic homotopy types (Champs Affines) and
asking about the ℓ-adic direction, the answer highlights Artin–Mazur's étale
homotopy type, Quillen's work on the Adams conjecture, and Sullivan's lectures
on localization and profinite/ℓ-adic completion of homotopy types.

We formalize the exact group-theoretic and arithmetic core underlying ℓ-adic
completion and localization of finite / finitely generated homotopy groups:
1. Inverse-limit universal property (modelling profinite / ℓ-adic completion
   lim_n G_n of an inverse system of groups f_n : G_{n+1} →* G_n):
   The compatible-sequence subgroup invLim G f ≤ (∀ n, G n) satisfies the exact
   universal bijection with compatible cones of group homomorphisms from any H!
2. Vanishing of prime-to-ℓ torsion under ℓ-adic completion:
   For ANY prime ℓ and ANY m, k : ℕ with Nat.Coprime m ℓ, EVERY additive group
   homomorphism ZMod m →+ ZMod (ℓ^k) is identically zero (so the ℓ-completion
   kills all prime-to-ℓ torsion in π_n)!
3. Exact coprime primary splitting (CRT decomposition of finite homotopy groups):
   For ANY coprime m, n : ℕ, ZMod (m * n) ≃+ ZMod m × ZMod n!
4. Invertibility of prime-to-ℓ elements in ZMod (ℓ^k) and of ℓ in ZMod m:
   For ANY prime ℓ, m, k : ℕ with Nat.Coprime m ℓ:
   - multiplication by (m : ZMod (ℓ^k)) is bijective (every prime-to-ℓ element
     is already invertible in the ℓ-adic tower ZMod (ℓ^k)!);
   - multiplication by (ℓ : ZMod m) is bijective!

Not formalized: constructing Artin–Mazur's pro-homotopy type of a scheme or
Toën's affine-stack schematic homotopy type.

Conventions: Explicit universe u; inverse limits as Subgroup (∀ n, G n);
cyclic groups via ZMod.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_357327

universe u

/-- Inverse limit subgroup of a sequential inverse system of groups f_n : G_{n+1} →* G_n. -/
def invLim (G : ℕ → Type u) [∀ n, Group (G n)] (f : ∀ n, G (n + 1) →* G n) :
    Subgroup (∀ n, G n) where
  carrier := {g | ∀ n, f n (g (n + 1)) = g n}
  mul_mem' {a b} ha hb n := by simp [map_mul, ha n, hb n]
  one_mem' n := map_one (f n)
  inv_mem' {a} ha n := by simp [map_inv, ha n]

theorem main : (∀ (G : ℕ → Type u) [∀ n, Group (G n)] (f : ∀ n, G (n + 1) →* G n) (H : Type u) [Group H], Nonempty ((H →* invLim G f) ≃ {φ : ∀ n, H →* G n // ∀ n, (f n).comp (φ (n + 1)) = φ n})) ∧ (∀ (ℓ m k : ℕ), Nat.Coprime m ℓ → ∀ (φ : ZMod m →+ ZMod (ℓ ^ k)), φ = 0) ∧ (∀ (m n : ℕ), Nat.Coprime m n → Nonempty (ZMod (m * n) ≃+ ZMod m × ZMod n)) ∧ (∀ (ℓ m k : ℕ), Nat.Coprime m ℓ → Function.Bijective (fun x : ZMod (ℓ ^ k) => (m : ZMod (ℓ ^ k)) * x) ∧ Function.Bijective (fun x : ZMod m => (ℓ : ZMod m) * x)) := by sorry

end OMA.S_mo_357327
