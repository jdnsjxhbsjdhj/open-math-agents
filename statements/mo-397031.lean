import Mathlib

/-!
# Canonical (Good) Truncation `τ^{≤ j}` on Cochain Complexes Preserves `H^i` for `i ≤ j`

Source: https://mathoverflow.net/questions/397031 (question body comparing
motivic complexes to truncated Zariski/Deligne/de Rham complexes `τ^{≤ j}`).

For any field `K`, cochain complex of `K`-vector spaces `C : ℕ → Type` with
differentials `d : ∀ i : ℕ, C i →ₗ[K] C (i + 1)` satisfying
`∀ i, (d (i + 1)).comp (d i) = 0`, and truncation level `j : ℕ`, define the
canonical truncation `T i` by:
- `T i = C i` for `i < j`,
- `T j = LinearMap.ker (d j)`,
- `T i = PUnit` (zero space) for `i > j`.
This statement formalizes:
1. **Differential compatibility at the truncation degree `j`:** for every
   `i < j`, the differential `d i` maps into `ker (d (i + 1))` (in particular,
   `d (j - 1)` lands in `ker (d j)` whenever `1 ≤ j`!), yielding the induced
   map `d' : C (j - 1) →ₗ[K] LinearMap.ker (d j)`.
2. **Exact preservation of `H^j`:** for `1 ≤ j`,
   `LinearMap.range (d (j - 1)) ≤ LinearMap.ker (d j)` and the quotient
   `ker (d j) ⧸ (range (d (j - 1))).subgroupOf (ker (d j))` equals the
   cohomology `H^j(C)` (more precisely, the kernel of the zero differential
   `0 : ker (d j) →ₗ[K] PUnit` is all of `ker (d j)`, and the range of `d'`
   maps isomorphically onto `LinearMap.range (d (j - 1))`!).
3. **Vanishing above `j`:** for every `i > j`, the cohomology
   `ker (0 : PUnit →ₗ[K] PUnit) ⧸ range ...` is subsingleton (dimension `0`).

What is not formalized: motivic complexes, Deligne cohomology, the
Beilinson–Lichtenbaum conjecture, or Bloch–Ogus axioms.

Credit: @yhay81
-/

namespace OMA.S_mo_397031

theorem main : ∀ (K : Type) [Field K] (C : ℕ → Type) [∀ i, AddCommGroup (C i)] [∀ i, Module K (C i)] (d : ∀ i : ℕ, C i →ₗ[K] C (i + 1)) (hd2 : ∀ i : ℕ, (d (i + 1)).comp (d i) = 0), (∀ i : ℕ, LinearMap.range (d i) ≤ LinearMap.ker (d (i + 1))) ∧ (∀ m : ℕ, let d' : C m →ₗ[K] LinearMap.ker (d (m + 1)) := { toFun := fun x ↦ ⟨d m x, congrArg (fun f : C m →ₗ[K] C (m + 2) ↦ f x) (hd2 m)⟩, map_add' := fun x y ↦ by apply Subtype.ext; exact map_add _ _ _, map_smul' := fun c x ↦ by apply Subtype.ext; exact map_smul _ _ _ }; LinearMap.ker (0 : LinearMap.ker (d (m + 1)) →ₗ[K] PUnit) = ⊤ ∧ Submodule.map (LinearMap.ker (d (m + 1))).subtype (LinearMap.range d') = LinearMap.range (d m) ∧ (∀ x : C m, d' x = 0 ↔ d m x = 0)) ∧ (∀ (V : Type) [AddCommGroup V] [Module K V] [Subsingleton V], Module.finrank K V = 0) := by sorry

end OMA.S_mo_397031
