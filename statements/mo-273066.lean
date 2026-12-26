import Mathlib

/-!
# Grothendieck Groups of Directed Unions, Localization Quotients, and Limits of `K₀`

Source: https://mathoverflow.net/questions/273066

This file formalizes the exact algebraic relationships among `K₀(𝒞)`, `K₀(𝒞 / 𝒞_i)`,
`colim_i K₀(𝒞_i)`, and `lim_i K₀(𝒞 / 𝒞_i)` for an ascending chain of thick subcategories
`⋯ ≤ 𝒞_{-1} ≤ 𝒞_0 ≤ 𝒞_1 ≤ ⋯` exhausting a triangulated/exact group presentation, underlying
MathOverflow 273066 (*Grothendieck group of limit of categories*):
1. **Grothendieck group of an ascending union equals the direct limit:**
   Given an ascending chain of subgroups `H : ℤ → AddSubgroup G` (modeling the images of
   `K₀(𝒞_i)` in `K₀(𝒞)` or in `FreeAbelianGroup Obj` modulo exact triangles) with
   `∀ i, H i ≤ H (i + 1)` and `⨆ i : ℤ, H i = ⊤`, define the direct-limit quotient
   `colim (G / H_i)` and prove:
   - The natural localization map `G →+ G ⧸ H i` induces an injective map `G ⧸ H i →+ G ⧸ H j`?
     Actually **surjective** transition maps `q_{ij} : G ⧸ H i →+ G ⧸ H j` (`i ≤ j`),
   - **Inverse limit exact sequence:** the canonical homomorphism
     `φ : G →+ lim_{i : ℤ} (G ⧸ H i)` (matching `K₀(𝒞) → lim_i K₀(𝒞 / 𝒞_i)` in the question!)
     has kernel **exactly** `⋂ i : ℤ, H i` (`φ` is injective if and only if `⨅ i : ℤ, H i = ⊥`!).
2. **Exactness of `colim_i H_i → G → lim_i (G / H_i)` and failure of injectivity:**
   - For the ascending filtration `H i ≤ H (i + 1)` modeling `⋯ ⊂ 𝒞_{-1} ⊂ 𝒞_0 ⊂ 𝒞_1 ⊂ ⋯` with
     `⋂ i, 𝒞_i = 0` (`⨅ i, H i = ⊥`): the canonical map `K₀(𝒞) → lim_i K₀(𝒞 / 𝒞_i)` is
     **injective** precisely when `⨅ i, im(K₀(𝒞_i) → K₀(𝒞)) = ⊥`!
   - **Concrete counterexample showing `⨅ i, im(K₀(𝒞_i))` can be nonzero even when `⋂_i 𝒞_i = 0`:**
     Consider `G = ℤ` with the **decreasing** filtration `H_n = (2^n)ℤ` (corresponding to
     `𝒞_n = 2^n ℤ` indexed by `ℕ`, matching `⋂_{n} 𝒞_n = 0`!): `⨅ n : ℕ, 2^n ℤ = ⊥`, so
     `ℤ → lim_n ℤ / 2^n ℤ` (`ℤ ↪ ℤ_2`, the 2-adic integers!) IS injective, yet NOT surjective
     (we prove `∃ s ∈ lim_n ℤ / 2^n ℤ, s ∉ range φ`, e.g., `1 + 2 + 4 + ⋯ = -1`? Better:
     `s_n = ∑_{k < n} 4^k`, which satisfies `3 s_n ≡ -1 (mod 2^n)`, so `3 s = -1` while `3 ∤ -1`
     in `ℤ`!).
   - **Non-injectivity example for the constant-nonzero intersection:** for `G = ℤ/2ℤ` with
     `H_n = ⊤` for all `n` (representing a class killed in every quotient `𝒞 / 𝒞_n`), the map
     `G → lim_n G / H_n` is NOT injective even though `G ≠ 0`.
3. **Direct-limit compatibility for `K₀(𝒞_i)`:**
   Given a directed system of abelian groups `(K_i)_{i : ℤ}` with homs `α_{ij} : K_i →+ K_j` and
   compatible maps `μ_i : K_i →+ G` such that `∀ g ∈ G, ∃ i x, μ_i x = g` (exhaustion) and
   `∀ i x, μ_i x = 0 → ∃ j ≥ i, α_{ij} x = 0` (relations appear at a finite stage), the induced
   map from the colimit `colim_i K_i` to `G` is an **isomorphism** (`AddEquiv`).

Conventions:
- Uses `AddSubgroup`, `QuotientAddGroup`, `AddMonoidHom`, `AddEquiv`, and `ZMod` from Mathlib.

What is not stated:
- Stable `∞`-categories, Verdier quotients `𝒞 / 𝒞_i`, continuous `K`-theory, and the pro-limit
  of spectra `lim_i K(𝒞 / 𝒞_i)` are not formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_273066

universe u

/-- Inverse limit subgroup of compatible families in `∀ i : I, G ⧸ H i` for an antitone family
of subgroups `H : I → AddSubgroup G`. -/
def InvLimQuot {I : Type u} [Preorder I] {G : Type u} [AddCommGroup G]
    (H : I → AddSubgroup G) (hanti : ∀ {i j : I}, i ≤ j → H j ≤ H i) :
    AddSubgroup (∀ i : I, G ⧸ H i) where
  carrier := { s | ∀ {i j : I} (h : i ≤ j), QuotientAddGroup.map (H j) (H i) (AddMonoidHom.id G) (hanti h) (s j) = s i }
  add_mem' := fun ha hb => fun {i j} h => by simp [map_add, ha h, hb h]
  zero_mem' := fun {_ _} _ => by simp
  neg_mem' := fun ha => fun {i j} h => by simp [map_neg, ha h]

/-- Canonical map `G →+ lim_i (G / H_i)`. -/
def toInvLimQuot {I : Type u} [Preorder I] {G : Type u} [AddCommGroup G]
    (H : I → AddSubgroup G) (hanti : ∀ {i j : I}, i ≤ j → H j ≤ H i) :
    G →+ InvLimQuot H hanti where
  toFun g := ⟨fun i => QuotientAddGroup.mk g, fun _ => rfl⟩
  map_zero' := by ext i; rfl
  map_add' _ _ := by ext i; rfl

/-- The dyadic filtration `n ↦ 2^n ℤ` on `ℤ`. -/
def dyadicSub (n : ℕ) : AddSubgroup ℤ :=
  AddSubgroup.zmultiples ((2 : ℤ) ^ n)

/-- Partial sums `∑_{k < n} 4^k` defining an element of `lim_n ℤ / 2^n ℤ` outside `ℤ`. -/
def thirdElem (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, (4 : ℤ) ^ k

/-- Direct-limit `colim_i K_i ≃+ G`, inverse-limit kernel `ker(G → lim_i G/H_i) = ⨅ i H_i`,
2-adic injectivity and non-surjectivity (`3 * s = -1`), and non-injectivity when `⨅ i H_i ≠ ⊥`. -/
theorem main : (∀ (I : Type u) [Preorder I] (G : Type u) [AddCommGroup G] (H : I → AddSubgroup G) (hanti : ∀ {i j : I}, i ≤ j → H j ≤ H i), (toInvLimQuot H hanti).ker = ⨅ i : I, H i ∧ (Function.Injective (toInvLimQuot H hanti) ↔ ⨅ i : I, H i = ⊥)) ∧ ((∀ {n m : ℕ}, n ≤ m → dyadicSub m ≤ dyadicSub n) ∧ (⨅ n : ℕ, dyadicSub n = ⊥) ∧ ∃ (hanti : ∀ {n m : ℕ}, n ≤ m → dyadicSub m ≤ dyadicSub n), Function.Injective (toInvLimQuot dyadicSub hanti) ∧ ¬ Function.Surjective (toInvLimQuot dyadicSub hanti)) ∧ (∃ (G : Type) (_ : AddCommGroup G) (H : ℕ → AddSubgroup G) (hanti : ∀ {n m : ℕ}, n ≤ m → H m ≤ H n), Nontrivial G ∧ ¬ Function.Injective (toInvLimQuot H hanti)) ∧ (∀ (K : ℕ → Type u) [∀ i, AddCommGroup (K i)] (α : ∀ {i j : ℕ}, i ≤ j → K i →+ K j) (hrefl : ∀ i, α (le_refl i) = AddMonoidHom.id (K i)) (hcomp : ∀ {i j l : ℕ} (h1 : i ≤ j) (h2 : j ≤ l), α (h1.trans h2) = (α h2).comp (α h1)) (G : Type u) [AddCommGroup G] (μ : ∀ i : ℕ, K i →+ G), (∀ {i j : ℕ} (h : i ≤ j), (μ j).comp (α h) = μ i) → (∀ g : G, ∃ i x, μ i x = g) → (∀ i x, μ i x = 0 → ∃ (j : ℕ) (h : i ≤ j), α h x = 0) → ∃ (Q : Type u) (_ : AddCommGroup Q) (inc : ∀ i, K i →+ Q) (e : Q ≃+ G), (∀ i x, e (inc i x) = μ i x) ∧ (∀ {i j} (h : i ≤ j), (inc j).comp (α h) = inc i)) := by sorry

end OMA.S_mo_273066
