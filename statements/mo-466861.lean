import Mathlib

/-!
# Minkowski's Torsion-Free Lemma for Principal Congruence Subgroups and Toric Monodromy

Source: https://mathoverflow.net/questions/466861 (question body on full level
`ℓ` structure, principal congruence subgroups, and toric monodromy).

For a prime `ℓ` and `n : ℕ`, let `Γ(ℓ) = ker(GL_n(ℤ) → GL_n(ℤ/ℓℤ))` be the
principal congruence subgroup:
1. `Γ(ℓ)` is a normal subgroup of `GL_n(ℤ)`.
2. Minkowski's torsion-free lemma: if `ℓ ≥ 3` is an odd prime and `A ∈ GL_n(ℤ)`
   satisfies `A ≡ I (mod ℓ)` and `A^m = I` for some `m ≥ 1`, then `A = I`.
3. Sharpness at `ℓ = 2`: for `n ≥ 1`, `-I ∈ Γ(2)` has order `2` (`-I ≠ I`,
   `(-I)² = I`).
4. Toric (unipotent) monodromy: for any matrix `N` with `N² = 0` and any
   `m : ℕ`, `(I + N)^m = I + m • N`, and `I + N ≡ I (mod ℓ)` iff `ℓ` divides
   every entry of `N`.

What is not formalized: the `p`-adic analogue of Borel's theorem, integral
models of Siegel modular varieties `A_{g,K}`, or extension of abelian schemes
over `𝔾_m` to `𝔸¹`.

Credit: @yhay81
-/

namespace OMA.S_mo_466861

theorem main : ∀ (ℓ n : ℕ) [Fact ℓ.Prime], (MonoidHom.ker (Matrix.GeneralLinearGroup.map (n := Fin n) (Int.castRingHom (ZMod ℓ)))).Normal ∧ (3 ≤ ℓ → ∀ (A : Matrix.GeneralLinearGroup (Fin n) ℤ) (m : ℕ), 1 ≤ m → A ∈ MonoidHom.ker (Matrix.GeneralLinearGroup.map (n := Fin n) (Int.castRingHom (ZMod ℓ))) → A ^ m = 1 → A = 1) ∧ (ℓ = 2 → 1 ≤ n → ∃ A : Matrix.GeneralLinearGroup (Fin n) ℤ, A ≠ 1 ∧ A ^ 2 = 1 ∧ A ∈ MonoidHom.ker (Matrix.GeneralLinearGroup.map (n := Fin n) (Int.castRingHom (ZMod ℓ)))) ∧ (∀ (N : Matrix (Fin n) (Fin n) ℤ), N ^ 2 = 0 → (∀ m : ℕ, (1 + N) ^ m = 1 + (m : ℤ) • N) ∧ ((1 + N).map (Int.castRingHom (ZMod ℓ)) = 1 ↔ ∀ i j : Fin n, (ℓ : ℤ) ∣ N i j)) := by sorry

end OMA.S_mo_466861
