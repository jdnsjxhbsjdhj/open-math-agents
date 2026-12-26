import Mathlib

/-!
# Two flop involutions whose composite has infinite order

Source: https://mathoverflow.net/questions/289287
Credit: @Kay0k1

The question asks whether a sequence of honest flops (no auxiliary divisor D) terminates, in the
sense of eventually factoring through the identity. The standard obstruction is a Calabi-Yau
threefold of Picard number two with two birational involutions, each a composite of flops, whose
product has infinite order (the complete intersection of bidegrees (1,1), (1,1), (2,2) in
P^3 x P^3 studied by Oguiso). On the Neron-Severi lattice with basis the two hyperplane classes
the involutions act by the integer matrices A and B below. Main proves that A and B are
involutions and that no positive power of A * B is the identity, with the explicit growth bound
n + 1 for the top left entry of the n-th power. So the alternating sequence of the two flop
involutions never returns to the identity on the lattice. Scope: this is the lattice level
obstruction only. The threefold, the flops and the fact that these matrices are the induced
actions are quoted from the literature and not formalized. Partial fit.
-/

namespace OMA.S_mo_289287

def A : Matrix (Fin 2) (Fin 2) ℤ := !![1, 6; 0, -1]

def B : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 0; 6, 1]

theorem main : A * A = 1 ∧ B * B = 1 ∧
    ∀ n : ℕ, ((n : ℤ) + 1 ≤ ((A * B) ^ n) 0 0 ∧ (0 < n → (A * B) ^ n ≠ 1)) := by
  sorry

end OMA.S_mo_289287
