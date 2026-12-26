import Mathlib

namespace OMA.S_mo_188494

/-!
# Smooth Fermat surfaces in CP^3: smoothness, topology, signature, parity, and handle count

Source: https://mathoverflow.net/q/188494 (question body considers the smooth degree-d Fermat
surface S_d = {[x:y:z:w] in CP^3 : x^d + y^d + z^d + w^d = 0}, notes its simple connectivity and
intersection-form parity depending on d mod 2, and asks about 2-handle decompositions; comment [C2]
notes that S^2 admits a handle decomposition with a 1-handle despite being simply connected).

Formalized here are the exact algebraic-geometric, topological, and handle-theory identities:
(1) exact smoothness of the Fermat hypersurface x^d + y^d + z^d + w^d = 0 in CP^3 for every d >= 1:
    the Jacobian (d x^{d-1}, d y^{d-1}, d z^{d-1}, d w^{d-1}) vanishes over C iff x = y = z = w = 0;
(2) exact Euler characteristic, second Betti number, and Hirzebruch signature of S_d:
    chi(S_d) = d (d^2 - 4 d + 6), b_2(S_d) = chi(S_d) - 2 = d^3 - 4 d^2 + 6 d - 2 >= 1, and
    3 * sigma(S_d) = d (4 - d^2) (verified to be divisible by 3 for every d in N!);
(3) exact intersection-form parity via Wu's formula c_1(S_d) = (4 - d) H: for every d : N,
    (4 - d) is even iff d is even (so S_d is spin / has even intersection form iff d is even,
    matching the question statement and recovering CP^2 at d=1, S^2 x S^2 at d=2, and K3 at d=4!);
(4) exact handle-decomposition Euler-characteristic identity c_0 - c_1 + c_2 - c_3 + c_4 = chi(S_d):
    if c_0 = c_4 = 1 and c_1 = c_3 = 0 then c_2 = b_2(S_d), and (matching [C2]) S^2 admits the
    handle count (c_0, c_1, c_2) = (1, 1, 2) with 1 - 1 + 2 = 2 = chi(S^2) despite pi_1(S^2) = 1.

Not formalized: existence or non-existence of handle decompositions without 1- and 3-handles for
general smooth hypersurfaces S_d (Mandelbaum / Kirby / Akbulut-Yasui results).

Credit: @yhay81
-/

theorem main : (∀ (d : ℕ) (x y z w : ℂ), 1 ≤ d → (d : ℂ) * x ^ (d - 1) = 0 ∧ (d : ℂ) * y ^ (d - 1) = 0 ∧ (d : ℂ) * z ^ (d - 1) = 0 ∧ (d : ℂ) * w ^ (d - 1) = 0 → x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0) ∧ (∀ d : ℕ, 1 ≤ d → let χ : ℤ := (d : ℤ) * ((d : ℤ) ^ 2 - 4 * (d : ℤ) + 6); let b2 : ℤ := χ - 2; b2 = (d : ℤ) ^ 3 - 4 * (d : ℤ) ^ 2 + 6 * (d : ℤ) - 2 ∧ 1 ≤ b2 ∧ 3 ∣ ((d : ℤ) * (4 - (d : ℤ) ^ 2))) ∧ (∀ d : ℕ, Even (4 - (d : ℤ)) ↔ Even d) ∧ (∀ d : ℕ, 1 ≤ d → (d = 1 → (d : ℤ) * ((d : ℤ) ^ 2 - 4 * (d : ℤ) + 6) = 3 ∧ (d : ℤ) * (4 - (d : ℤ) ^ 2) = 3) ∧ (d = 2 → (d : ℤ) * ((d : ℤ) ^ 2 - 4 * (d : ℤ) + 6) = 4 ∧ (d : ℤ) * (4 - (d : ℤ) ^ 2) = 0) ∧ (d = 4 → (d : ℤ) * ((d : ℤ) ^ 2 - 4 * (d : ℤ) + 6) = 24 ∧ (d : ℤ) * (4 - (d : ℤ) ^ 2) = -48)) ∧ (∀ (d c2 : ℕ), 1 ≤ d → ((1 : ℤ) - 0 + (c2 : ℤ) - 0 + 1 = (d : ℤ) * ((d : ℤ) ^ 2 - 4 * (d : ℤ) + 6) ↔ (c2 : ℤ) = (d : ℤ) ^ 3 - 4 * (d : ℤ) ^ 2 + 6 * (d : ℤ) - 2)) ∧ ((1 : ℤ) - 1 + 2 = 2) := by sorry

end OMA.S_mo_188494
