/-
Blow-up semiorthogonal decomposition: Gram determinant and Betti/Euler additivity

Source: https://mathoverflow.net/questions/271022
For a nonsingular complete intersection S ⊂ X of codimension c = 2k > 2 and
the blow-up X̃ = Bl_S(X), the question contrasts the Pandharipande–Maulik
blow-up/blow-down correspondence in Gromov–Witten theory with Bondal–Orlov's
semiorthogonal decomposition of D^b Coh(X̃) into D^b Coh(X) and c - 1 copies
of D^b Coh(S).

We formalize the exact linear-algebraic and cohomological additivity theorems
underlying both Bondal–Orlov's semiorthogonal decomposition and the blow-up
cohomology formula:
1. Block upper-triangular Euler/Gram matrix for a semiorthogonal decomposition
   ⟨A, B⟩ (Hom(B, A) = 0, so the lower-left block vanishes!):
   For ANY commutative ring R, sizes m, n : ℕ, blocks G_A : M_m(R), G_B : M_n(R),
   and extension block M : M_{m×n}(R):
   det (fromBlocks G_A M 0 G_B) = det G_A * det G_B, and
   trace (fromBlocks G_A M 0 G_B) = trace G_A + trace G_B!
   In particular, if both G_A and G_B are unimodular (det = 1), so is the
   semiorthogonal gluing!
2. Iterated blow-up Betti and Euler characteristic formula (codimension c ≥ 1):
   b_m(Bl_S X) = b_m(X) + ∑_{j=1}^{c-1} b_{m - 2 j}(S)!
   For ALL finite Betti sequences bX : Fin (d + 1) → ℤ, bS : Fin (e + 1) → ℤ,
   and codimension c ≥ 1 (with total degree bound N = max d (e + 2 * (c - 1))):
   - Total Betti sum: ∑_{m=0}^N blowupBetti c bX bS m = (∑ bX) + (c - 1) * (∑ bS);
   - Exact Euler characteristic additivity (since (-1)^{2j} = +1!):
     ∑_{m=0}^N (-1)^m * blowupBetti c bX bS m = χ(X) + (c - 1) * χ(S)!
   (Matching K₀(Bl_S X) ≃ K₀(X) ⊕ K₀(S)^{⊕(c-1)} from Bondal–Orlov!)

Not formalized: the derived-category Bondal–Orlov equivalence or the
Pandharipande–Maulik Gromov–Witten blow-up/blow-down correspondence.

Conventions: Explicit universe u; block matrices via Matrix.fromBlocks; Betti
and Euler sums over ℤ.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_271022

universe u

/-- Blow-up Betti rank b_m(Bl_S X) = b_m(X) + ∑_{j=1}^{c-1} b_{m-2j}(S). -/
def blowupBetti {d e : ℕ} (c : ℕ) (bX : Fin (d + 1) → ℤ) (bS : Fin (e + 1) → ℤ) (m : ℕ) : ℤ :=
  (if hm : m ≤ d then bX ⟨m, by omega⟩ else 0) +
  ∑ j ∈ Finset.Icc 1 (c - 1),
    if hj : 2 * j ≤ m ∧ m - 2 * j ≤ e then bS ⟨m - 2 * j, by omega⟩ else 0

theorem main : (∀ (R : Type u) [CommRing R] (m n : ℕ) (GA : Matrix (Fin m) (Fin m) R) (GB : Matrix (Fin n) (Fin n) R) (M : Matrix (Fin m) (Fin n) R), (Matrix.fromBlocks GA M 0 GB).det = GA.det * GB.det ∧ (Matrix.fromBlocks GA M 0 GB).trace = GA.trace + GB.trace) ∧ (∀ (d e c : ℕ) (bX : Fin (d + 1) → ℤ) (bS : Fin (e + 1) → ℤ), 1 ≤ c → let N := max d (e + 2 * (c - 1)); (∑ m ∈ Finset.range (N + 1), blowupBetti c bX bS m = (∑ i : Fin (d + 1), bX i) + ((c - 1 : ℕ) : ℤ) * (∑ i : Fin (e + 1), bS i)) ∧ (∑ m ∈ Finset.range (N + 1), (-1 : ℤ) ^ m * blowupBetti c bX bS m = (∑ i : Fin (d + 1), (-1 : ℤ) ^ i.1 * bX i) + ((c - 1 : ℕ) : ℤ) * (∑ i : Fin (e + 1), (-1 : ℤ) ^ i.1 * bS i))) := by sorry

end OMA.S_mo_271022
