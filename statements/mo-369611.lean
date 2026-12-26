/-
Surjectivity of cohomology along chains of contractible divisors

Source: https://mathoverflow.net/questions/369611
Given a contractible divisor D inside Y (with a contraction morphism Y -> Z
that is an isomorphism away from D and contracts D to a point, as highlighted
in the comment), the question asks about surjectivity of H^n(Y, C) -> H^n(D, C)
for n >= dim Y, and whether a chain C = D_0 subset D_1 subset ... subset D_c
subset Y of successive contractible divisors yields a surjection
H^n(Y, C) -> H^n(C, C).

We formalize the exact cohomological algebra underlying both the single
contraction step and the higher-codimension chain induction:
1. Contraction Mayer-Vietoris step: in an exact sequence of k-vector spaces
     HYn --i*--> HDn --delta--> HZn1 --f*--> HYn1
   (arising from Y -> Z contracting D to a point in degree n >= 1 where the
   cohomology of a point vanishes), the restriction map i* : HYn -> HDn is
   surjective if and only if delta = 0; in particular, i* is surjective
   whenever f* : HZn1 -> HYn1 is injective (and hence whenever HZn1 is
   subsingleton, e.g. n >= m for a cohomological-dimension bound m where
   H^k(Z) = 0 for k > m).
2. Higher-codimension chain induction: given a sequence of vector-space
   families H i n (i : Nat, n : Nat) with restriction maps
   r i n : H (i + 1) n -> H i n and a dimension sequence d with
   d (i + 1) = d i + 1, if each step r i n is surjective for n >= d (i + 1),
   then the composed restriction H (c + 1) n -> H 0 n is surjective for all
   n >= d (c + 1) = d 0 + c + 1.
3. Necessity of intermediate surjectivity: there exist linear maps
   g : Fin 2 -> k -> Fin 2 -> k and f : Fin 2 -> k -> Fin 1 -> k such that
   f is surjective while f.comp g is not surjective.

Not formalized: perverse-sheaf decomposition theorem (BBD) giving
injectivity of f* : H^{n+1}(Z, C) -> H^{n+1}(Y, C) for algebraic contractions.

Conventions: Cohomology groups are modeled as vector spaces over a field k
in universe u.
Credit: @yhay81
-/
import Mathlib

universe u

namespace OMA.S_mo_369611

/-- Composed restriction map from H (c + 1) n down to H 0 n. -/
def chainMap {k : Type u} [Field k] (H : ℕ → ℕ → Type u)
    [∀ i n, AddCommGroup (H i n)] [∀ i n, Module k (H i n)]
    (r : ∀ i n, H (i + 1) n →ₗ[k] H i n) (n : ℕ) :
    ∀ c : ℕ, H c n →ₗ[k] H 0 n
  | 0 => LinearMap.id
  | c + 1 => (chainMap H r n c).comp (r c n)

theorem main : ∀ (k : Type u) [Field k], (∀ (HYn HDn HZn1 HYn1 : Type u) [AddCommGroup HYn] [Module k HYn] [AddCommGroup HDn] [Module k HDn] [AddCommGroup HZn1] [Module k HZn1] [AddCommGroup HYn1] [Module k HYn1] (iStar : HYn →ₗ[k] HDn) (delta : HDn →ₗ[k] HZn1) (fStar : HZn1 →ₗ[k] HYn1), iStar.range = delta.ker → delta.range = fStar.ker → (Function.Surjective iStar ↔ delta = 0) ∧ (Function.Injective fStar → Function.Surjective iStar) ∧ (Subsingleton HZn1 → Function.Surjective iStar)) ∧ (∀ (H : ℕ → ℕ → Type u) [∀ i n, AddCommGroup (H i n)] [∀ i n, Module k (H i n)] (r : ∀ i n, H (i + 1) n →ₗ[k] H i n) (d : ℕ → ℕ), (∀ i, d (i + 1) = d i + 1) → (∀ i n, d (i + 1) ≤ n → Function.Surjective (r i n)) → ∀ c n, d 0 + c + 1 ≤ n → Function.Surjective (chainMap H r n (c + 1))) ∧ (∃ (g : (Fin 2 → k) →ₗ[k] (Fin 2 → k)) (f : (Fin 2 → k) →ₗ[k] (Fin 1 → k)), Function.Surjective f ∧ ¬ Function.Surjective (f.comp g)) := by sorry

end OMA.S_mo_369611
