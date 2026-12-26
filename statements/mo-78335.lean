import Mathlib

/-!
# Vector Bundle Transition Cocycles Under Base Change `R ↪ K`

Source: https://mathoverflow.net/questions/78335 (question body on integral
models of `Bun_n(X)` over a DVR `ℛ` with fraction field `𝒦`).

For any injective ring homomorphism `ι : R →+* K` between commutative rings
and any `n : ℕ`:
1. The induced base-change homomorphism
   `Matrix.GeneralLinearGroup.map ι : GL (Fin n) R →* GL (Fin n) K` is
   **injective** (and preserves the `1`-cocycle relation `g_{ij} * g_{jk} = g_{ik}`).
2. Exact image characterization (when `h ∈ GL (Fin n) K` extends to `GL (Fin n) R`):
   `h ∈ MonoidHom.range (Matrix.GeneralLinearGroup.map ι)` iff every entry of
   both `h.val` and `h.inv` lies in `Set.range ι`!

What is not formalized: algebraicity or smoothness of the moduli stack
`Bun_n(𝒳)` over `Spec ℛ`.

Credit: @yhay81
-/

namespace OMA.S_mo_78335

theorem main : ∀ (R K : Type) [CommRing R] [CommRing K] (ι : R →+* K) (n : ℕ), Function.Injective ι → Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin n) ι) ∧ (∀ h : Matrix.GeneralLinearGroup (Fin n) K, (∃ g : Matrix.GeneralLinearGroup (Fin n) R, Matrix.GeneralLinearGroup.map ι g = h) ↔ (∀ i j : Fin n, h.val i j ∈ Set.range ι) ∧ (∀ i j : Fin n, h.inv i j ∈ Set.range ι)) := by sorry

end OMA.S_mo_78335
