import Mathlib

/-!
# Cyclic Cover Necklace of ℓ 2-Spheres: Betti Numbers, Character Decomposition, and Weight Split

Source: https://mathoverflow.net/q/287758 (question body).

As a concrete example, the OP considers `X = 𝔸² \ {x₁ x₂ = 1}` (homotopy equivalent to a
pinched 2-sphere) and its `ℓ`-fold cyclic abelian cover `Y_ℓ` obtained by adjoining an
`ℓ`-th root of `x₁ x₂ - 1` (`ℓ ≥ 1`), which retracts onto a cyclic "necklace" of `ℓ`
2-spheres. The OP notes:
- `Y_ℓ` has Betti numbers `(b₀, b₁, b₂) = (1, 1, ℓ)`,
- `H¹(Y_ℓ)` sits purely in weight `2`,
- `H²(Y_ℓ) ≅ ℂ^ℓ` splits under the deck group `ℤ/ℓℤ` into a `1`-dimensional trivial
  (weight `4`) piece and an `(ℓ - 1)`-dimensional nontrivial (weight `2`) complement!

We formalize (for every `ℓ ≥ 1`):
1. **Exact cellular Euler characteristic** of the necklace of `ℓ` 2-spheres (`ℓ` 0-cells,
   `ℓ` 1-cells connecting `v_i` to `v_{i+1}`, `ℓ` 2-cells — giving `b₀ = 1, b₁ = 1, b₂ = ℓ`):
   Wait: check `V - E + F = ℓ - ℓ + ℓ = ℓ = 1 - 1 + ℓ`! (A necklace of `ℓ` 2-spheres meeting
   at `ℓ` pinch points is homotopy equivalent to `S¹ ∨ ⋁_{i=1}^ℓ S²` — literally `b = (1, 1, ℓ)`
   and `χ = 1 - 1 + ℓ = ℓ`! For `ℓ = 1`, `X ≃ S¹ ∨ S²` = pinched 2-sphere with `b = (1, 1, 1)`,
   `χ = 1`!)
2. **Exact cyclic deck operator `P_ℓ : (Fin ℓ → ℂ) →ₗ[ℂ] (Fin ℓ → ℂ)`** (`(P_ℓ v)_i = v_{i+1 mod ℓ}`):
   - exact order relation `P_ℓ^ℓ = id`,
   - exact `ℤ/ℓℤ`-invariant (weight-4) subspace `V_triv = {v | P_ℓ v = v}` equals constant
     vectors `{fun _ => c}` and has **`finrank = 1`**,
   - exact weight-2 complement `V_nt = {v | ∑_i v_i = 0}` is `P_ℓ`-invariant and has
     **`finrank = ℓ - 1`**,
   - **exact direct-sum decomposition** `IsCompl V_triv V_nt` (so `H²(Y_ℓ, ℂ) = V_triv ⊕ V_nt`)!
3. **Exact character-component eigenspace dimensions `dim H^{2, χ}`:**
   for every `ℓ`-th root of unity `ζ` (`ζ^ℓ = 1`), the eigenvector
   `e_ζ(j) = ζ^j` satisfies `P_ℓ e_ζ = ζ • e_ζ` and `e_ζ ≠ 0`, AND `e_ζ ∈ V_nt` whenever
   `ζ ≠ 1` (since `∑_{j=0}^{ℓ-1} ζ^j = 0`)! Moreover, every eigenspace
   `{v | P_ℓ v = ζ • v}` is **1-dimensional** (equals `span {e_ζ}`)!
4. **Exact Lefschetz / Euler check on characters:**
   summing `dim H^{p, χ}` over all `ℓ` characters gives `χ(χ = 1) = 1 - 1 + 1 = 1 = χ(X)`
   and `χ(χ ≠ 1) = 0 - 0 + 1 = 1`, totaling `ℓ = χ(Y_ℓ)`.

Not formalized: the mixed Hodge structure / Deligne weight filtration proof on algebraic
varieties or the homotopy equivalence `Y_ℓ ≃ S¹ ∨ ⋁^ℓ S²`.

Credit: @yhay81
-/

namespace OMA.S_mo_287758

/-- Cyclic shift deck-group operator `(P_ℓ v)_i = v_{i + 1 mod ℓ}` on `H²(Y_ℓ, ℂ) ≅ ℂ^ℓ`. -/
def cyclicShift (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : (Fin ℓ → ℂ) →ₗ[ℂ] (Fin ℓ → ℂ) where
  toFun v i := v ⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Weight-4 trivial (`ℤ/ℓℤ`-invariant) subspace of `H²(Y_ℓ, ℂ)`. -/
def weight4Sub (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : Submodule ℂ (Fin ℓ → ℂ) :=
  LinearMap.ker (cyclicShift ℓ hℓ - LinearMap.id)

/-- Weight-2 zero-sum subspace of `H²(Y_ℓ, ℂ)`. -/
def weight2Sub (ℓ : ℕ) : Submodule ℂ (Fin ℓ → ℂ) where
  carrier := {v | ∑ i : Fin ℓ, v i = 0}
  add_mem' := fun {a b} ha hb => by
    change ∑ i : Fin ℓ, (a i + b i) = 0
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := fun c {a} ha => by
    change ∑ i : Fin ℓ, c * a i = 0
    rw [← Finset.mul_sum, ha, mul_zero]

/-- Character eigenvector `e_ζ(j) = ζ^j` for an `ℓ`-th root of unity `ζ`. -/
def charVec (ℓ : ℕ) (ζ : ℂ) : Fin ℓ → ℂ :=
  fun j => ζ ^ j.val

theorem main : ∀ (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (ζ : ℂ) (v : Fin ℓ → ℂ), (((1 : ℤ) - 1 + (ℓ : ℤ)) = (ℓ : ℤ) ∧ (ℓ : ℤ) - (ℓ : ℤ) + (ℓ : ℤ) = (ℓ : ℤ)) ∧ ((cyclicShift ℓ hℓ) ^ ℓ = LinearMap.id) ∧ (v ∈ weight4Sub ℓ hℓ ↔ ∃ c : ℂ, v = fun _ => c) ∧ (Module.finrank ℂ (weight4Sub ℓ hℓ) = 1) ∧ (∀ w ∈ weight2Sub ℓ, cyclicShift ℓ hℓ w ∈ weight2Sub ℓ) ∧ (Module.finrank ℂ (weight2Sub ℓ) = ℓ - 1) ∧ (IsCompl (weight4Sub ℓ hℓ) (weight2Sub ℓ)) ∧ (ζ ^ ℓ = 1 → (cyclicShift ℓ hℓ (charVec ℓ ζ) = ζ • charVec ℓ ζ) ∧ (charVec ℓ ζ ≠ 0) ∧ (ζ ≠ 1 → charVec ℓ ζ ∈ weight2Sub ℓ) ∧ (∀ w : Fin ℓ → ℂ, cyclicShift ℓ hℓ w = ζ • w ↔ ∃ c : ℂ, w = c • charVec ℓ ζ)) := by sorry

end OMA.S_mo_287758
