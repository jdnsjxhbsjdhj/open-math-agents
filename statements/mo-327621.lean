import Mathlib

/-!
# Biquaternionic structures `Mat_2(ℂ)` on `E ⊗ ℂ²` and HKLR twistor reality involutions

Source: https://mathoverflow.net/questions/327621
- Question body: Recalls the Hitchin-Karlhede-Lindström-Roček (HKLR) twistor construction:
  given a complex vector space `E` (modeled on `H^0(s, N(-1))` of complex dimension `2n`),
  the tensor product `E ⊗_ℂ ℂ²` (realized as `E × E`, complex dimension `4n`) carries a
  biquaternionic structure via the tautological action of `Mat_2(ℂ)` on `ℂ²`; when equipped
  with an antiholomorphic involution `τ` induced from the standard antipodal involution
  `(z_0, z_1) ↦ (-conj z_1, conj z_0)` on `ℂℙ¹`, the real fixed subspace `M^τ` inherits a
  hypercomplex structure.

Formalized as exact self-contained theorems in Mathlib:
1. The standard `ℂ`-algebra isomorphism `QuaternionAlgebra ℂ (-1) 0 (-1) ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ`
   sending `(1, i, j, k)` to the Pauli/quaternionic matrices `I_0 = diag(i, -i)`,
   `J_0 = [[0, -1], [1, 0]]`, `K_0 = [[0, -i], [-i, 0]]`, verifying
   `I_0^2 = J_0^2 = K_0^2 = I_0 * J_0 * K_0 = -1`, `I_0 * J_0 = K_0`, `J_0 * K_0 = I_0`, `K_0 * I_0 = J_0`.
2. For any `ℂ`-vector space `E` (in `Type u`), the tautological action of `Matrix (Fin 2) (Fin 2) ℂ`
   on `E × E` (representing `E ⊗_ℂ ℂ²`) is a genuine `ℂ`-algebra homomorphism
   `Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Module.End ℂ (E × E)`, and when `Module.finrank ℂ E = 2 * n`,
   `Module.finrank ℂ (E × E) = 4 * n`.
3. Given the standard antipodal map `antipodal (z_0, z_1) = (-conj z_1, conj z_0)` on `ℂ²`:
   it is `ℂ`-antilinear, satisfies `antipodal ∘ antipodal = -id`, commutes with `I_0, J_0, K_0`,
   and has no fixed lines in `ℂ² \ {0}` (i.e., induces a fixed-point-free antiholomorphic
   involution on `ℂℙ¹`).
4. Given any quaternionic structure `jE : E →ₗ[ℝ] E` (`jE (I • v) = -I • jE v`, `jE (jE v) = -v`),
   the induced map `tau jE (v_0, v_1) = (-jE v_1, jE v_0)` on `E × E` is `ℂ`-antilinear,
   is a genuine involution (`tau jE (tau jE x) = x`), commutes with the actions of `I_0, J_0, K_0`,
   so its fixed-point `ℝ`-subspace `fixedTau jE` carries a genuine hypercomplex structure
   (`I, J, K ∈ End_ℝ(fixedTau jE)` with `I^2 = J^2 = K^2 = IJK = -id`), is `ℝ`-linearly
   isomorphic to `E` via `v ↦ (v, jE v)` (hence `dim_ℝ(fixedTau jE) = 4 * n` when
   `dim_ℂ E = 2 * n`), and satisfies the twistor reality relation
   `ev (antipodal w) x = jE (ev w x)` for all `w ∈ ℂ²` and `x ∈ fixedTau jE`.

Not formalized: holomorphic fiber bundles `Z → ℂℙ¹`, Kodaira-Spencer isomorphism
`T_s M ≅ H^0(s, N)`, or integrability of the resulting almost hypercomplex structure on a manifold.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_327621

/-- Pauli/quaternion basis matrices in `Mat_2(ℂ)`. -/
def matI : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![Complex.I, 0], ![0, -Complex.I]]
def matJ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, -1], ![1, 0]]
def matK : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, -Complex.I], ![-Complex.I, 0]]

/-- Tautological `Mat_2(ℂ)` action on `E × E` (realizing `E ⊗_ℂ ℂ²`). -/
def matAct {E : Type u} [AddCommGroup E] [Module ℂ E] (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Module.End ℂ (E × E) where
  toFun x := (M 0 0 • x.1 + M 0 1 • x.2, M 1 0 • x.1 + M 1 1 • x.2)
  map_add' x y := by
    apply Prod.ext <;> simp [smul_add, add_add_add_comm]
  map_smul' c x := by
    apply Prod.ext <;> simp [smul_add, smul_comm c]

/-- Standard antipodal quaternionic structure on `ℂ²`: `(z_0, z_1) ↦ (-conj z_1, conj z_0)`. -/
def antipodal (w : ℂ × ℂ) : ℂ × ℂ :=
  (-star w.2, star w.1)

/-- Induced real structure (twistor involution) on `E × E` from a quaternionic structure `jE`. -/
def tau {E : Type u} [AddCommGroup E] [Module ℂ E] (jE : E →ₗ[ℝ] E) (x : E × E) : E × E :=
  (-jE x.2, jE x.1)

/-- Twistor evaluation `ev w (v_0, v_1) = w_0 • v_0 + w_1 • v_1`. -/
def ev {E : Type u} [AddCommGroup E] [Module ℂ E] (w : ℂ × ℂ) (x : E × E) : E :=
  w.1 • x.1 + w.2 • x.2

/-- Real fixed-point subspace `M^τ = {x ∈ E × E | τ x = x}`. -/
def fixedTau {E : Type u} [AddCommGroup E] [Module ℂ E] (jE : E →ₗ[ℝ] E) : Submodule ℝ (E × E) where
  carrier := {x | tau jE x = x}
  zero_mem' := by simp [tau]
  add_mem' ha hb := by
    have h1 := congrArg Prod.fst ha; have h2 := congrArg Prod.snd ha
    have h3 := congrArg Prod.fst hb; have h4 := congrArg Prod.snd hb
    apply Prod.ext <;> simp [tau] at h1 h2 h3 h4 ⊢
    · rw [h1, h3, add_comm]
    · rw [h2, h4]
  smul_mem' r x hx := by
    have h1 := congrArg Prod.fst hx; have h2 := congrArg Prod.snd hx
    apply Prod.ext <;> simp [tau, map_smul] at h1 h2 ⊢
    · rw [← smul_neg, h1]
    · rw [h2]

theorem main : Nonempty (QuaternionAlgebra ℂ (-1) 0 (-1) ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) ∧ (matI * matI = -1 ∧ matJ * matJ = -1 ∧ matK * matK = -1 ∧ matI * matJ = matK ∧ matJ * matK = matI ∧ matK * matI = matJ ∧ matI * matJ * matK = -1) ∧ ((∀ c : ℂ, ∀ w : ℂ × ℂ, antipodal (c • w) = star c • antipodal w) ∧ (∀ w : ℂ × ℂ, antipodal (antipodal w) = -w) ∧ (∀ w : ℂ × ℂ, w ≠ 0 → ∀ c : ℂ, antipodal w ≠ c • w)) ∧ ∀ (E : Type u) [AddCommGroup E] [Module ℂ E] (n : ℕ) (jE : E →ₗ[ℝ] E), Module.finrank ℂ E = 2 * n → (∀ v : E, jE (Complex.I • v) = -Complex.I • jE v) → (∀ v : E, jE (jE v) = -v) → (∃ φ : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Module.End ℂ (E × E), ∀ M, φ M = matAct M) ∧ Module.finrank ℂ (E × E) = 4 * n ∧ (∀ c : ℂ, ∀ x : E × E, tau jE (c • x) = star c • tau jE x) ∧ (∀ x : E × E, tau jE (tau jE x) = x) ∧ (∀ x : E × E, matAct matI (tau jE x) = tau jE (matAct matI x) ∧ matAct matJ (tau jE x) = tau jE (matAct matJ x) ∧ matAct matK (tau jE x) = tau jE (matAct matK x)) ∧ (∃ I J K : Module.End ℝ (fixedTau jE), I * I = -1 ∧ J * J = -1 ∧ K * K = -1 ∧ I * J = K ∧ J * K = I ∧ K * I = J) ∧ Module.finrank ℝ (fixedTau jE) = 4 * n ∧ (∀ w : ℂ × ℂ, ∀ x ∈ fixedTau jE, ev (antipodal w) x = jE (ev w x)) := by sorry

end OMA.S_mo_327621
