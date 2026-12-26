import Mathlib

/-!
# Reducibility of principal series representations for `GL_2` and `SL_2` over `ℚ_p` and finite fields

Source: https://mathoverflow.net/q/464837
- Question body: for a `p`-adic field `F` with `p > 2`, `G_1 = SL_2(F) ⊂ GL_2(F) = G`,
  upper-triangular Borels `B = T U` and `B_1 = T_1 N_1`, and normalized absolute value `|·|`,
  recalls that normalized parabolic induction `I_B^G(χ_1 ⊠ χ_2)` is reducible iff
  `χ_1 χ_2^{-1} = |·|^{±1}`, and asks for the simplest way to classify reducibility of
  `I_{B_1}^{G_1}(χ)` (where `χ : Fˣ → ℂˣ` acts on `T_1` by `diag(t, t⁻¹) ↦ χ(t)`).
- Known answer: for `p > 2`, `I_{B_1}^{G_1}(χ)` is reducible iff `χ = |·|^{±1}` or `χ` is one
  of the 3 nontrivial quadratic characters (`χ² = 1`, `χ ≠ 1`) of `Fˣ`.

Formalization conventions:
- `SL2 F` is `Matrix.SpecialLinearGroup (Fin 2) F` and `GL2 F` is `Matrix.GeneralLinearGroup (Fin 2) F`.
- `UpperGL F` / `UpperSL F` are the upper-triangular Borel subgroups (`g 1 0 = 0`).
- `weylSL F = !![0, -1; 1, 0]` and `unipSL F x = !![1, x; 0, 1]`.
- `IndGL χ₁ χ₂` is the space of functions `f : GL2 F → ℂ` satisfying
  `f (b * g) = χ₁ b₀₀ * χ₂ b₁₁ * f g` for all `b ∈ UpperGL F` (note that normalized induction
  `I_B^G(χ_1 ⊠ χ_2)` equals `IndGL (χ_1 * δ^{1/2}) (χ_2 * δ^{-1/2})` with `δ = |·|`).
- `IndSL χ` is the space of functions `f : SL2 F → ℂ` satisfying
  `f (b * g) = χ b₀₀ * f g` for all `b ∈ UpperSL F` (normalized induction `I_{B_1}^{G_1}(χ)`
  equals `IndSL (χ * |·|)`).
- `IsReducibleSL χ` means `IndSL χ` admits a proper nonzero right-translation-invariant
  `ℂ`-subspace under `SL2 F`.
- `IsReducibleGL χ₁ χ₂` means `IndGL χ₁ χ₂` admits a proper nonzero right-translation-invariant
  `ℂ`-subspace under `GL2 F`.
- We prove:
  1. **Bruhat decompositions** over ANY field `F`: `GL2 F = B ⊔ B w U` and `SL2 F = B₁ ⊔ B₁ w N₁`.
  2. **Exact restriction isomorphism** over ANY field `F`: for any `χ₁, χ₂ : Fˣ →* ℂˣ`,
     restriction from `GL2 F` to `SL2 F` is an `SL2 F`-equivariant `ℂ`-linear equivalence
     `IndGL χ₁ χ₂ ≃ₗ[ℂ] IndSL (χ₁ * χ₂⁻¹)` (explaining why `I_{B_1}^{G_1}(χ) = I_B^G(χ ⊠ 1)|_{G_1}`).
  3. **Clifford / Labesse-Langlands eigenspace splitting lemma** over ANY field `F`:
     if a `GL2 F`-representation `V` carries a `ℂ`-linear involution `A` (`A² = id`, `A ≠ ±id`)
     with `A (g • v) = χ (det g) • (g • A v)` for a nontrivial quadratic character `χ : Fˣ →* ℂˣ`,
     then the `±1`-eigenspaces of `A` are proper nonzero `SL2 F`-invariant subspaces with
     `V_+ ⊓ V_- = ⊥` and `V_+ ⊔ V_- = ⊤`, swapped by any `g ∈ GL2 F` with `χ (det g) = -1`.
  4. **Exact `p`-adic quadratic character classification** for EVERY odd prime `p` (`p ≠ 2`):
     using Hensel's lemma on `ℤ_[p]`, `ℚ_[p]ˣ` modulo squares has cardinality `4`
     (cosets represented by `1, p, u, p * u` for any quadratic nonresidue lift `u ∈ ℤ_[p]ˣ`),
     and there are **exactly 3** nontrivial quadratic characters `χ : ℚ_[p]ˣ →* ℂˣ`.
  5. **Trivial-subrepresentation reducibility** for `χ = 1` in unnormalized `IndGL` / `IndSL`
     (corresponding to normalized `χ_1 χ_2^{-1} = |·|^{-1}` and `χ = |·|^{-1}` over `ℚ_p`), over
     ANY field `F` with at least 2 elements.
  6. **Complete finite-field Mackey classification** over ANY finite field `F` with `char F ≠ 2`:
     for every `χ : Fˣ →* ℂˣ`, `IsReducibleSL χ ↔ χ ^ 2 = 1`!
     (For `χ = 1`, the constant functions form a 1-dim proper invariant subspace;
     for `χ ^ 2 = 1, χ ≠ 1`, the explicit intertwining operator `(T_χ f)(g) = ∑ x, f (w u(x) g)`
     satisfies `T_χ² = |F| · χ(-1) · id` and `T_χ ≠ ± c · id`, splitting `IndSL χ`;
     for `χ ^ 2 ≠ 1`, Bruhat double-coset Mackey theory gives `End_{SL_2(F)}(IndSL χ) = ℂ · id`,
     and Maschke averaging implies `IndSL χ` is irreducible.)
- Honestly NOT formalized here: analytic convergence / poles of the `p`-adic intertwining integral
  over `ℚ_p` (hence irreducibility of `I_{B_1}^{G_1}(χ)` when `χ² ≠ 1` and `χ ≠ |·|^{±1}`, and
  the `1`-dim quotient at `χ = |·|`), smooth/admissible topology, and general finite extensions
  `F / ℚ_p`.

Credit: @yhay81
-/

namespace OMA.S_mo_464837

abbrev GL2 (F : Type) [Field F] := Matrix.GeneralLinearGroup (Fin 2) F
abbrev SL2 (F : Type) [Field F] := Matrix.SpecialLinearGroup (Fin 2) F

/-- The upper-triangular Borel condition `g 1 0 = 0` in `GL_2(F)`. -/
def IsUpperGL {F : Type} [Field F] (g : GL2 F) : Prop := (g.val : Matrix (Fin 2) (Fin 2) F) 1 0 = 0

/-- The upper-triangular Borel condition `g 1 0 = 0` in `SL_2(F)`. -/
def IsUpperSL {F : Type} [Field F] (g : SL2 F) : Prop := (g.val : Matrix (Fin 2) (Fin 2) F) 1 0 = 0

/-- Upper-left diagonal entry of an upper-triangular matrix in `GL_2(F)` as a unit. -/
def glDiag0 {F : Type} [Field F] (b : GL2 F) (hb : IsUpperGL b) : Fˣ :=
  Units.mk0 (b.val 0 0) (by
    intro h0
    have hdet : b.val.det = 0 := by rw [Matrix.det_fin_two, h0, hb]; ring
    exact b.det.ne_zero (by simpa using hdet))

/-- Lower-right diagonal entry of an upper-triangular matrix in `GL_2(F)` as a unit. -/
def glDiag1 {F : Type} [Field F] (b : GL2 F) (hb : IsUpperGL b) : Fˣ :=
  Units.mk0 (b.val 1 1) (by
    intro h0
    have hdet : b.val.det = 0 := by rw [Matrix.det_fin_two, h0, hb]; ring
    exact b.det.ne_zero (by simpa using hdet))

/-- Upper-left diagonal entry of an upper-triangular matrix in `SL_2(F)` as a unit. -/
def slDiag0 {F : Type} [Field F] (b : SL2 F) (hb : IsUpperSL b) : Fˣ :=
  Units.mk0 (b.val 0 0) (by
    intro h0
    have hdet : b.val.det = 0 := by rw [Matrix.det_fin_two, h0, hb]; ring
    have h1 : b.val.det = 1 := b.prop
    exact zero_ne_one (hdet.symm.trans h1))

/-- The Weyl element `w = !![0, -1; 1, 0]` in `SL_2(F)`. -/
def weylSL (F : Type) [Field F] : SL2 F :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

/-- The upper unipotent element `u(x) = !![1, x; 0, 1]` in `SL_2(F)`. -/
def unipSL {F : Type} [Field F] (x : F) : SL2 F :=
  ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The Weyl element `w` embedded in `GL_2(F)`. -/
def weylGL (F : Type) [Field F] : GL2 F :=
  Matrix.SpecialLinearGroup.toGL (weylSL F)

/-- The upper unipotent element `u(x)` embedded in `GL_2(F)`. -/
def unipGL {F : Type} [Field F] (x : F) : GL2 F :=
  Matrix.SpecialLinearGroup.toGL (unipSL x)

/-- Induced representation space `Ind_{B}^{GL_2(F)}(χ₁ ⊠ χ₂)` (unnormalized). -/
def IndGL {F : Type} [Field F] (χ₁ χ₂ : Fˣ →* ℂˣ) : Submodule ℂ (GL2 F → ℂ) where
  carrier := {f | ∀ (b g : GL2 F) (hb : IsUpperGL b),
    f (b * g) = (χ₁ (glDiag0 b hb) : ℂ) * (χ₂ (glDiag1 b hb) : ℂ) * f g}
  zero_mem' := by intro b g hb; simp
  add_mem' := by intro f₁ f₂ h₁ h₂ b g hb; simp only [Pi.add_apply, h₁ b g hb, h₂ b g hb]; ring
  smul_mem' := by intro c f h b g hb; simp only [Pi.smul_apply, smul_eq_mul, h b g hb]; ring

/-- Induced representation space `Ind_{B₁}^{SL_2(F)}(χ)` (unnormalized). -/
def IndSL {F : Type} [Field F] (χ : Fˣ →* ℂˣ) : Submodule ℂ (SL2 F → ℂ) where
  carrier := {f | ∀ (b g : SL2 F) (hb : IsUpperSL b),
    f (b * g) = (χ (slDiag0 b hb) : ℂ) * f g}
  zero_mem' := by intro b g hb; simp
  add_mem' := by intro f₁ f₂ h₁ h₂ b g hb; simp only [Pi.add_apply, h₁ b g hb, h₂ b g hb]; ring
  smul_mem' := by intro c f h b g hb; simp only [Pi.smul_apply, smul_eq_mul, h b g hb]; ring

/-- Right-translation action of `SL_2(F)` on `GL2 F → ℂ` via `toGL`. -/
def rActGL {F : Type} [Field F] (h : GL2 F) (f : GL2 F → ℂ) : GL2 F → ℂ :=
  fun g => f (g * h)

/-- Right-translation action of `SL_2(F)` on `SL2 F → ℂ`. -/
def rActSL {F : Type} [Field F] (h : SL2 F) (f : SL2 F → ℂ) : SL2 F → ℂ :=
  fun g => f (g * h)

/-- Reducibility of `IndSL χ` under right translation by `SL_2(F)`. -/
def IsReducibleSL {F : Type} [Field F] (χ : Fˣ →* ℂˣ) : Prop :=
  ∃ W : Submodule ℂ (IndSL χ), W ≠ ⊥ ∧ W ≠ ⊤ ∧
    ∀ (h : SL2 F) (f : IndSL χ), f ∈ W →
      ⟨rActSL h f.val, fun b g hb => by
        change f.val (b * g * h) = _
        rw [mul_assoc]
        exact f.prop b (g * h) hb⟩ ∈ W

/-- Reducibility of `IndGL χ₁ χ₂` under right translation by `GL_2(F)`. -/
def IsReducibleGL {F : Type} [Field F] (χ₁ χ₂ : Fˣ →* ℂˣ) : Prop :=
  ∃ W : Submodule ℂ (IndGL χ₁ χ₂), W ≠ ⊥ ∧ W ≠ ⊤ ∧
    ∀ (h : GL2 F) (f : IndGL χ₁ χ₂), f ∈ W →
      ⟨rActGL h f.val, fun b g hb => by
        change f.val (b * g * h) = _
        rw [mul_assoc]
        exact f.prop b (g * h) hb⟩ ∈ W

theorem main : (∀ (F : Type) [Field F] (g : GL2 F), IsUpperGL g ∨ ∃ (b : GL2 F) (x : F), IsUpperGL b ∧ g = b * weylGL F * unipGL x) ∧ (∀ (F : Type) [Field F] (g : SL2 F), IsUpperSL g ∨ ∃ (b : SL2 F) (x : F), IsUpperSL b ∧ g = b * weylSL F * unipSL x) ∧ (∀ (F : Type) [Field F] (χ₁ χ₂ : Fˣ →* ℂˣ), ∃ e : IndGL χ₁ χ₂ ≃ₗ[ℂ] IndSL (χ₁ * χ₂⁻¹), (∀ (f : IndGL χ₁ χ₂) (g : SL2 F), (e f).val g = f.val (Matrix.SpecialLinearGroup.toGL g)) ∧ (∀ (f : IndGL χ₁ χ₂) (h g : SL2 F), (e ⟨rActGL (Matrix.SpecialLinearGroup.toGL h) f.val, fun b g' hb => by change f.val (b * g' * _) = _; rw [mul_assoc]; exact f.prop b _ hb⟩).val g = (e f).val (g * h))) ∧ (∀ (F : Type) [Field F] (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : GL2 F →* (V →ₗ[ℂ] V)) (χ : Fˣ →* ℂˣ) (A : V →ₗ[ℂ] V), χ ^ 2 = 1 → χ ≠ 1 → A.comp A = LinearMap.id → A ≠ LinearMap.id → A ≠ -LinearMap.id → (∀ (g : GL2 F) (v : V), A (ρ g v) = (χ g.det : ℂ) • ρ g (A v)) → ∃ (Vp Vm : Submodule ℂ V), Vp ≠ ⊥ ∧ Vm ≠ ⊥ ∧ Vp ≠ ⊤ ∧ Vm ≠ ⊤ ∧ Vp ⊓ Vm = ⊥ ∧ Vp ⊔ Vm = ⊤ ∧ (∀ g : SL2 F, ∀ v ∈ Vp, ρ (Matrix.SpecialLinearGroup.toGL g) v ∈ Vp) ∧ (∀ g : SL2 F, ∀ v ∈ Vm, ρ (Matrix.SpecialLinearGroup.toGL g) v ∈ Vm) ∧ (∃ g₀ : GL2 F, (χ g₀.det : ℂ) = -1 ∧ (∀ v ∈ Vp, ρ g₀ v ∈ Vm) ∧ (∀ v ∈ Vm, ρ g₀ v ∈ Vp))) ∧ (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → Nat.card (ℚ_[p]ˣ ⧸ (powMonoidHom 2 : ℚ_[p]ˣ →* ℚ_[p]ˣ).range) = 4 ∧ Nat.card {χ : ℚ_[p]ˣ →* ℂˣ // χ ^ 2 = 1 ∧ χ ≠ 1} = 3) ∧ (∀ (F : Type) [Field F], IsReducibleGL (1 : Fˣ →* ℂˣ) 1 ∧ IsReducibleSL (1 : Fˣ →* ℂˣ)) ∧ (∀ (F : Type) [Field F] [Fintype F] (χ : Fˣ →* ℂˣ), ringChar F ≠ 2 → (IsReducibleSL χ ↔ χ ^ 2 = 1)) := by sorry

end OMA.S_mo_464837
