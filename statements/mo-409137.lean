import Mathlib

/-!
# Cycle-Addition Embeddings on Chow Varieties

Source: https://mathoverflow.net/questions/409137 (question body studying the
closed immersion `i : C → C + C'` induced by the monoidal addition on effective
cycles `C_{d,r}(X)`).

Modeling effective `r`-cycles as finitely supported natural-number combinations
`M := α →₀ ℕ` (with degree homomorphism `deg : M →+ ℕ := fun c ↦ c.sum fun _ n ↦ n`):
1. For any fixed cycle `c' : M`, translation `i c := c + c'` is injective.
2. `deg (c + c') = deg c + deg c'`, so `i` maps the degree-`d` slice
   `{c | deg c = d}` injectively into `{c | deg c = d + deg c'}`.
3. Translation respects iterated additions: adding `c'` then `c''` equals
   adding `c' + c''`, and adding `0` is the identity.
4. Non-surjectivity / isolated-component jump: for any nonempty `α` and `a : α`,
   adding a rigid cycle `c' = single a 1` to the singleton degree-`0` slice
   `{0}` gives `{single a 1}`, and for any two distinct points `a ≠ b : α`,
   `single b 1` lies in the degree-`1` slice outside the image of `i`.

What is not formalized: Chow varieties as projective schemes, Lawson
suspension, or Jason Starr's non-stability surface counterexample in degree `2`.

Credit: @yhay81
-/

namespace OMA.S_mo_409137

theorem main : ∀ (α : Type), let deg : (α →₀ ℕ) →+ ℕ := { toFun := fun c ↦ c.sum fun _ n ↦ n, map_zero' := Finsupp.sum_zero_index, map_add' := fun a b ↦ Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) }; (∀ c' : α →₀ ℕ, Function.Injective (fun c ↦ c + c') ∧ (∀ c : α →₀ ℕ, deg (c + c') = deg c + deg c') ∧ (∀ c'' : α →₀ ℕ, (c' + c'') = c'' + c')) ∧ (∀ a b : α, a ≠ b → deg (Finsupp.single b 1) = deg 0 + deg (Finsupp.single a 1) ∧ ∀ c : α →₀ ℕ, deg c = 0 → c + Finsupp.single a 1 ≠ Finsupp.single b 1) := by sorry

end OMA.S_mo_409137
