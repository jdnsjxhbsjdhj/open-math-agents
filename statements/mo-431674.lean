import Mathlib

/-!
# Galois Cohomology `H⁰ = M^G` and `H¹ = Z¹(G, M) / B¹(G, M)` Submodule Structure

Source: https://mathoverflow.net/questions/431674 (question body on the
Galois cohomology `H^i_c(Gal(L/K), 𝒪_{L'})` for a Lubin–Tate extension `L/K`
with `Gal(L/K) ≃ 𝒪_Kˣ`).

For any commutative ring `R`, group `G`, and `R`-linear `G`-representation
`M` (`[AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]`),
define:
- `Z1 := {c : G → M | ∀ g h : G, c (g * h) = c g + g • c h}` (1-cocycles),
- `B1 := {c : G → M | ∃ m : M, ∀ g : G, c g = g • m - m}` (1-coboundaries),
- `H0 := {m : M | ∀ g : G, g • m = m}` (invariants).
This statement formalizes:
1. **`H⁰`, `Z¹`, and `B¹` are `R`-submodules** with `B¹ ≤ Z¹` (every coboundary
   satisfies the 1-cocycle identity and `c 1 = 0` for every `c ∈ Z¹`).
2. **Trivial-action collapse:** if `∀ (g : G) (m : M), g • m = m`, then
   `H⁰ = ⊤`, `B¹ = ⊥`, and `Z¹` is exactly the set of additive-valued group
   homomorphisms `{c : G → M | ∀ g h : G, c (g * h) = c g + c h}`.
3. **Exact `H⁰` kernel of coboundary map:** the coboundary map
   `d : M →ₗ[R] (G → M)`, `m ↦ (fun g ↦ g • m - m)`, has `ker d = H⁰` and
   `range d = B¹` (so `M / H⁰ ≃ₗ[R] B¹`).

What is not formalized: profinite/continuous topology on `Gal(L/K) ≃ 𝒪_Kˣ`,
`p`-adic completion `L'`, or Tate's vanishing theorem for `H^i_c(G, L')`.

Credit: @yhay81
-/

namespace OMA.S_mo_431674

theorem main : ∀ (R G M : Type) [CommRing R] [Group G] [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M], let H0 : Submodule R M := { carrier := {m | ∀ g : G, g • m = m}, add_mem' := fun ha hb g ↦ by rw [smul_add, ha g, hb g], zero_mem' := fun g ↦ smul_zero g, smul_mem' := fun r x hx g ↦ by rw [smul_comm, hx g] }; let Z1 : Submodule R (G → M) := { carrier := {c | ∀ g h : G, c (g * h) = c g + g • c h}, add_mem' := fun ha hb g h ↦ by simp only [Set.mem_ofPred_eq, Pi.add_apply, smul_add] at *; rw [ha g h, hb g h]; abel, zero_mem' := fun g h ↦ by simp, smul_mem' := fun r c hc g h ↦ by simp only [Set.mem_ofPred_eq, Pi.smul_apply] at *; rw [hc g h, smul_add, smul_comm g r] }; let B1 : Submodule R (G → M) := { carrier := {c | ∃ m : M, ∀ g : G, c g = g • m - m}, add_mem' := fun ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ ↦ ⟨m₁ + m₂, fun g ↦ by simp only [Pi.add_apply, h₁ g, h₂ g, smul_add]; abel⟩, zero_mem' := ⟨0, fun g ↦ by simp⟩, smul_mem' := fun r c ⟨m, hm⟩ ↦ ⟨r • m, fun g ↦ by simp only [Pi.smul_apply, hm g, smul_sub, smul_comm g r]⟩ }; B1 ≤ Z1 ∧ (∀ c ∈ Z1, c 1 = 0) ∧ ((∀ (g : G) (m : M), g • m = m) → H0 = ⊤ ∧ B1 = ⊥ ∧ Z1.carrier = {c : G → M | ∀ g h : G, c (g * h) = c g + c h}) ∧ (let d : M →ₗ[R] (G → M) := { toFun := fun m g ↦ g • m - m, map_add' := fun a b ↦ by funext g; simp only [Pi.add_apply, smul_add]; abel, map_smul' := fun r m ↦ by funext g; simp only [Pi.smul_apply, RingHom.id_apply, smul_sub, smul_comm g r] }; LinearMap.ker d = H0 ∧ LinearMap.range d = B1) := by sorry

end OMA.S_mo_431674
