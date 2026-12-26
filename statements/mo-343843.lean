import Mathlib

/-!
# 2D Dijkgraaf–Witten TQFT: Commutative Frobenius Algebra Z_G(S¹) = Z(ℂ[G]) and Z_G(Σ_g)

Source: https://mathoverflow.net/q/343843 (question body and comments).

For a finite group `G`, the `(2, 1)`-dimensional (untwisted) Dijkgraaf–Witten TQFT assigns
to the circle `S¹` the space of class functions on `G` (`Z_G(S¹) = Cl(G, ℂ) ≅ Z(ℂ[G])`),
which carries the structure of a commutative Frobenius algebra, and to a closed oriented
surface `Σ_g` of genus `g` the partition function
`Z_G(Σ_g) = |Hom(π₁(Σ_g), G)| / |G| = |G|^{2g-2} ∑_χ (dim χ)^{2-2g}`.

We formalize:
1. **Commutative Frobenius algebra structure on class functions `Cl(G, ℂ)`** (`IsClassFn f := ∀ g x, f (x * g * x⁻¹) = f g`):
   - Convolution `(f₁ ⋆ f₂)(g) = ∑ h : G, f₁ h * f₂ (h⁻¹ * g)` preserves `IsClassFn`, is
     associative, **commutative**, and has unit `δ₁(g) = if g = 1 then 1 else 0` (`IsClassFn δ₁`).
   - Counit `ε(f) = f 1` and Frobenius pairing `⟨f₁, f₂⟩ = ε(f₁ ⋆ f₂) = ∑ h : G, f₁ h * f₂ h⁻¹`:
     symmetric, associative (Frobenius identity `⟨f₁ ⋆ f₂, f₃⟩ = ⟨f₁, f₂ ⋆ f₃⟩`), and
     **nondegenerate** on `Cl(G, ℂ)` (`(∀ f₂, IsClassFn f₂ → ⟨f₁, f₂⟩ = 0) → f₁ = 0`).
2. **Commutator element `κ_G` and genus-`g` partition functions `Z_G(Σ_g)`:**
   - `commCount G x := #{(a, b) ∈ G × G | a * b * a⁻¹ * b⁻¹ = x}` (as a function `G → ℂ`)
     is a class function (`IsClassFn (commCount G)`).
   - `Z_G(S²) = ε(δ₁) / |G| = 1 / |G|`.
   - `Z_G(T²) = ε(κ_G) / |G| = #{(a, b) ∈ G × G | a * b = b * a} / |G|` (Burnside commuting
     pairs count).
   - `Z_G(Σ₂) = ε(κ_G ⋆ κ_G) / |G| = #{(a₁, b₁, a₂, b₂) ∈ G⁴ | [a₁,b₁][a₂,b₂] = 1} / |G|`.
   - For any finite **abelian** group `G`, `κ_G(x) = if x = 1 then |G|² else 0`, hence
     `Z_G(Σ_g) = |G|^{2g - 1}` for every `g : ℕ` (via iterated convolution `convPow`).
3. **Explicit nonabelian check on `G = S₃ = Equiv.Perm (Fin 3)` (irrep dimensions `1, 1, 2`):**
   - `Z_{S₃}(S²) = 1 / 6 = 6^{-2} (1 + 1 + 2^2)`,
   - `Z_{S₃}(T²) = 3 = 6^0 (1 + 1 + 2^0)`,
   - `Z_{S₃}(Σ₂) = 81 = 6^2 (1 + 1 + 2^{-2})`,
   matching the Frobenius–Burnside formula `|G|^{2g-2} ∑_χ (dim χ)^{2-2g}`!

Not formalized: the cobordism hypothesis / 2-Morita uniqueness of the extension from `(2, 1)`
to `(2, 1, 0)` (comments C0–C4), or twisted cocycles `ω ∈ Z²(BG, U(1))`.

Credit: @yhay81
-/

namespace OMA.S_mo_343843

/-- Predicate that `f : G → ℂ` is a class function (central element of `ℂ[G]`). -/
def IsClassFn {G : Type} [Group G] (f : G → ℂ) : Prop :=
  ∀ g x : G, f (x * g * x⁻¹) = f g

/-- Convolution product in the group algebra `ℂ[G]`. -/
def conv {G : Type} [Group G] [Fintype G] (f₁ f₂ : G → ℂ) : G → ℂ :=
  fun g => ∑ h : G, f₁ h * f₂ (h⁻¹ * g)

/-- Unit element `δ₁ ∈ ℂ[G]`. -/
def deltaOne (G : Type) [Group G] [DecidableEq G] : G → ℂ :=
  fun g => if g = 1 then 1 else 0

/-- Counit `ε(f) = f(1)` on `ℂ[G]`. -/
def counit {G : Type} [Group G] (f : G → ℂ) : ℂ := f 1

/-- Frobenius pairing `⟨f₁, f₂⟩ = ε(f₁ ⋆ f₂)`. -/
def frobPair {G : Type} [Group G] [Fintype G] (f₁ f₂ : G → ℂ) : ℂ :=
  counit (conv f₁ f₂)

/-- Iterated convolution power `f^{⋆g}`. -/
def convPow {G : Type} [Group G] [Fintype G] [DecidableEq G] (f : G → ℂ) : ℕ → (G → ℂ)
  | 0 => deltaOne G
  | g + 1 => conv f (convPow f g)

/-- Commutator multiplicity function `κ_G(x) = #{(a, b) ∈ G² | a b a⁻¹ b⁻¹ = x}`. -/
def commCount (G : Type) [Group G] [Fintype G] [DecidableEq G] : G → ℂ :=
  fun x => ((Finset.univ.filter fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹ = x).card : ℂ)

/-- Genus-`g` untwisted 2D Dijkgraaf–Witten partition function `Z_G(Σ_g) = (κ_G^{⋆g})(1) / |G|`. -/
noncomputable def dwZ (G : Type) [Group G] [Fintype G] [DecidableEq G] (g : ℕ) : ℂ :=
  counit (convPow (commCount G) g) / (Fintype.card G : ℂ)

theorem main : ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (f₁ f₂ f₃ : G → ℂ), (IsClassFn (deltaOne G)) ∧ (IsClassFn f₁ → IsClassFn f₂ → IsClassFn (conv f₁ f₂)) ∧ (conv (conv f₁ f₂) f₃ = conv f₁ (conv f₂ f₃)) ∧ (conv (deltaOne G) f₁ = f₁ ∧ conv f₁ (deltaOne G) = f₁) ∧ (IsClassFn f₁ → conv f₁ f₂ = conv f₂ f₁) ∧ (frobPair f₁ f₂ = ∑ h : G, f₁ h * f₂ h⁻¹) ∧ (frobPair f₁ f₂ = frobPair f₂ f₁) ∧ (frobPair (conv f₁ f₂) f₃ = frobPair f₁ (conv f₂ f₃)) ∧ (IsClassFn f₁ → (∀ g : G → ℂ, IsClassFn g → frobPair f₁ g = 0) → f₁ = 0) ∧ (IsClassFn (commCount G)) ∧ (dwZ G 0 = 1 / (Fintype.card G : ℂ)) ∧ (dwZ G 1 = ((Finset.univ.filter fun p : G × G => p.1 * p.2 = p.2 * p.1).card : ℂ) / (Fintype.card G : ℂ)) ∧ (dwZ G 2 = ((Finset.univ.filter fun q : (G × G) × (G × G) => (q.1.1 * q.1.2 * q.1.1⁻¹ * q.1.2⁻¹) * (q.2.1 * q.2.2 * q.2.1⁻¹ * q.2.2⁻¹) = 1).card : ℂ) / (Fintype.card G : ℂ)) ∧ ((∀ a b : G, a * b = b * a) → ∀ g : ℕ, 1 ≤ g → dwZ G g = (Fintype.card G : ℂ) ^ (2 * g - 1)) ∧ (dwZ (Equiv.Perm (Fin 3)) 0 = (1 : ℂ) / 6 ∧ dwZ (Equiv.Perm (Fin 3)) 1 = 3 ∧ dwZ (Equiv.Perm (Fin 3)) 2 = 81 ∧ (6 : ℚ) ^ (-2 : ℤ) * (1 + 1 + 2 ^ (2 : ℤ)) = 1 / 6 ∧ (6 : ℚ) ^ (0 : ℤ) * (1 + 1 + 2 ^ (0 : ℤ)) = 3 ∧ (6 : ℚ) ^ (2 : ℤ) * (1 + 1 + 2 ^ (-2 : ℤ)) = 81) := by sorry

end OMA.S_mo_343843
