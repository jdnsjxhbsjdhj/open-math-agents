import Mathlib

/-!
# The Nygaard Filtration `Fil^r_N R = {x ∈ R | p^r ∣ φ(x)}` on Frobenius Rings

Source: https://mathoverflow.net/questions/440690 (question body on the
Nygaard filtration on Fontaine's crystalline period ring `𝔸_{cris}` defined
via its Frobenius endomorphism `φ`).

For any commutative ring `R`, ring endomorphism `φ : R →+* R`, element
`p : R`, and `r : ℕ`, define the `r`-th Nygaard step
`Nyg r := {x : R | p ^ r ∣ φ x}`. This statement formalizes:
1. **Ideal structure:** `Nyg r` is an `Ideal R` for every `r : ℕ`.
2. **Decreasing exhaustive filtration:** `Nyg 0 = ⊤` and `Nyg (r + 1) ≤ Nyg r`
   for all `r : ℕ` (more generally `r ≤ s → Nyg s ≤ Nyg r`).
3. **Multiplicativity:** for all `r, s : ℕ` and `x, y : R`,
   `x ∈ Nyg r → y ∈ Nyg s → x * y ∈ Nyg (r + s)` (making `Nyg` a filtered
   ring structure!).
4. **`p`-adic compatibility:** if `p ∣ φ p` (for instance `φ p = p`), then
   `p ^ r ∈ Nyg r` for every `r : ℕ` (in fact `Ideal.span {p ^ r} ≤ Nyg r`).

What is not formalized: divided power envelopes `𝔸_{cris}(𝒪_𝒞 / p)`,
`p`-adic completeness, or the comparison isomorphism with Fontaine's `𝔸_{cris}`.

Credit: @yhay81
-/

namespace OMA.S_mo_440690

theorem main : ∀ (R : Type) [CommRing R] (φ : R →+* R) (p : R), let Nyg : ℕ → Ideal R := fun r ↦ { carrier := {x | p ^ r ∣ φ x}, add_mem' := fun ha hb ↦ by change p ^ r ∣ φ (_ + _); rw [map_add]; exact dvd_add ha hb, zero_mem' := by simp, smul_mem' := fun c x hx ↦ by change p ^ r ∣ φ (c * x); rw [map_mul]; exact dvd_mul_of_dvd_right hx _ }; Nyg 0 = ⊤ ∧ (∀ r s : ℕ, r ≤ s → Nyg s ≤ Nyg r) ∧ (∀ (r s : ℕ) (x y : R), x ∈ Nyg r → y ∈ Nyg s → x * y ∈ Nyg (r + s)) ∧ (p ∣ φ p → ∀ r : ℕ, Ideal.span {p ^ r} ≤ Nyg r) := by sorry

end OMA.S_mo_440690
