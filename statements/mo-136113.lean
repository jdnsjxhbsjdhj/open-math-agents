import Mathlib

/-!
# Grothendieck Axiom `AB.4*`: Products of Short Exact Sequences Are Exact

Source: https://mathoverflow.net/questions/136113 (question body recalling
Grothendieck's axiom `AB.4*` — exactness of products — and `AB.4*-n` for
quasi-coherent sheaves on Deligne–Mumford stacks).

For any ring `R`, index type `ι : Type`, and families of `R`-modules
`A, B, C : ι → Type` with `R`-linear maps `f i : A i →ₗ[R] B i` and
`g i : B i →ₗ[R] C i`:
1. The product maps `Πf : (∀ i, A i) →ₗ[R] (∀ i, B i)` (`fun a i ↦ f i (a i)`)
   and `Πg : (∀ i, B i) →ₗ[R] (∀ i, C i)` satisfy:
   - `Πf` is injective iff `∀ i, Injective (f i)`.
   - `Πg` is surjective iff `∀ i, Surjective (g i)`.
   - `range Πf = ker Πg` whenever `∀ i, range (f i) = ker (g i)`
     (so arbitrary products preserve short exact sequences — `AB.4*`!).

What is not formalized: proving `QC(X)` satisfies `AB.4*-n` for a tame
Deligne–Mumford stack `X`.

Credit: @yhay81
-/

namespace OMA.S_mo_136113

theorem main : ∀ (R ι : Type) [CommRing R] (A B C : ι → Type) [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)] [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] (f : ∀ i, A i →ₗ[R] B i) (g : ∀ i, B i →ₗ[R] C i), let Pf : (∀ i, A i) →ₗ[R] (∀ i, B i) := { toFun := fun a i ↦ f i (a i), map_add' := fun a b ↦ funext fun i ↦ map_add (f i) (a i) (b i), map_smul' := fun r a ↦ funext fun i ↦ map_smul (f i) r (a i) }; let Pg : (∀ i, B i) →ₗ[R] (∀ i, C i) := { toFun := fun b i ↦ g i (b i), map_add' := fun a b ↦ funext fun i ↦ map_add (g i) (a i) (b i), map_smul' := fun r a ↦ funext fun i ↦ map_smul (g i) r (a i) }; (∀ i, Function.Injective (f i)) → (∀ i, Function.Surjective (g i)) → (∀ i, LinearMap.range (f i) = LinearMap.ker (g i)) → Function.Injective Pf ∧ Function.Surjective Pg ∧ LinearMap.range Pf = LinearMap.ker Pg := by sorry

end OMA.S_mo_136113
