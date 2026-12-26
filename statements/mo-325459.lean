import Mathlib

/-!
# Adjunction, Chern Classes, and Euler Characteristics of Calabi-Yau Hypersurfaces

Source: https://mathoverflow.net/q/325459 (question body and comments C0-C2).

The question asks about the topology of Calabi-Yau threefolds, specifically taking the quintic
threefold `X_5 ⊂ ℂℙ⁴` as the prototypical example.

We formalize over `ℤ` (using exact truncated polynomial series `(1 + H)^{n+2} / (1 + d H)` in
`ℤ[H] / (H^{n+1})`):
1. General smooth degree-`d` hypersurface `X_d ⊂ ℂℙ^{n+1}` adjunction total Chern class
   `c(X_d) = (1 + H)^{n+2} · ∑_{j=0}^n (-d)^j H^j`:
   - `c(X_d) * (1 + d H) = (1 + H)^{n+2}` modulo `H^{n+1}`,
   - `c_0(X_d) = 1`, `c_1(X_d) = n + 2 - d`, so the Calabi-Yau condition `c_1(X_d) = 0` holds
     **if and only if** `d = n + 2`.
2. Topological Euler characteristic `χ(X_d) = d · c_n(X_d)` (integrating `c_n(X_d)` against
   `[X_d] = d H`) for the Calabi-Yau family `d = n + 2`:
   - `n = 1`, cubic elliptic curve `X_3 ⊂ ℂℙ²`: `c_1 = 0`, `χ(X_3) = 0`.
   - `n = 2`, quartic K3 surface `X_4 ⊂ ℂℙ³`: `c_1 = 0`, `c_2 = 6`, `χ(X_4) = 24`.
   - `n = 3`, quintic Calabi-Yau threefold `X_5 ⊂ ℂℙ⁴`: `c_1 = 0`, `c_2 = 10`, `c_3 = -40`,
     `χ(X_5) = -200`.
   - `n = 4`, sextic Calabi-Yau fourfold `X_6 ⊂ ℂℙ⁵`: `c_1 = 0`, `c_2 = 15`, `c_3 = -70`,
     `c_4 = 435`, `χ(X_6) = 2610`.
3. Quintic complex-structure moduli count and Hodge-diamond consistency:
   - `dim H^0(ℙ⁴, O(5)) = C(9, 4) = 126`, `dim PGL(5, ℂ) = 24`, plus `1` scaling parameter
     gives `h^{2,1}(X_5) = 126 - 25 = 101`,
   - with `h^{1,1}(X_5) = 1` (Lefschetz hyperplane), `2 (h^{1,1} - h^{2,1}) = -200 = χ(X_5)`,
   - total Betti sum `b_0 + b_1 + b_2 + b_3 + b_4 + b_5 + b_6 = 1 + 0 + 1 + 204 + 1 + 0 + 1 = 208`
     with alternating sum `1 - 0 + 1 - 204 + 1 - 0 + 1 = -200`.
4. General closed formula for `χ(X_d)` of a smooth hypersurface of degree `d` in `ℂℙ^{n+1}`
   for `n = 1, 2, 3`:
   - `n = 1`: `χ = d (3 - d) = 2 - 2 g` where `g = (d - 1)(d - 2) / 2` (degree-genus formula!),
   - `n = 2`: `χ = d (d² - 4 d + 6)` (Noether check: `d = 1` gives `3 = χ(ℙ²)`, `d = 2` gives `4 = χ(ℙ¹×ℙ¹)`, `d = 3` gives `9`, `d = 4` gives `24`),
   - `n = 3`: `χ = -d (d³ - 5 d² + 10 d - 10)` (`d = 1` gives `4 = χ(ℙ³)`, `d = 2` gives `4 = χ(Q³)`, `d = 5` gives `-200`).
5. Contrast with `K3 × E` (comment C2): `χ(K3 × E) = χ(K3) · χ(E) = 24 * 0 = 0 ≠ -200`,
   with `h^{1,1} = 21`, `h^{2,1} = 21`, `2(h^{1,1} - h^{2,1}) = 0`.

Not formalized: Lefschetz hyperplane theorem, higher homotopy groups `π_k(X_5)`, or rationality /
formality of simply connected 6-manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_325459

/-- Degree-`k` coefficient of the adjunction total Chern class `(1 + H)^{n+2} / (1 + d H)` in `ℤ`. -/
def chernHyp (n d k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1), (Nat.choose (n + 2) (k - j) : ℤ) * (-d : ℤ) ^ j

/-- Topological Euler characteristic `d · c_n(X_d)` of a smooth degree-`d` hypersurface in `ℂℙ^{n+1}`. -/
def eulerHyp (n d : ℕ) : ℤ := (d : ℤ) * chernHyp n d n

theorem main : (∀ n d k : ℕ, ∑ i ∈ Finset.range (k + 1), chernHyp n d i * (if k - i = 0 then (1 : ℤ) else if k - i = 1 then d else 0) = (Nat.choose (n + 2) k : ℤ)) ∧ (∀ n d : ℕ, chernHyp n d 0 = 1 ∧ chernHyp n d 1 = (n : ℤ) + 2 - d ∧ (chernHyp n d 1 = 0 ↔ d = n + 2)) ∧ (chernHyp 1 3 1 = 0 ∧ eulerHyp 1 3 = 0) ∧ (chernHyp 2 4 1 = 0 ∧ chernHyp 2 4 2 = 6 ∧ eulerHyp 2 4 = 24) ∧ (chernHyp 3 5 1 = 0 ∧ chernHyp 3 5 2 = 10 ∧ chernHyp 3 5 3 = -40 ∧ eulerHyp 3 5 = -200) ∧ (chernHyp 4 6 1 = 0 ∧ chernHyp 4 6 2 = 15 ∧ chernHyp 4 6 3 = -70 ∧ chernHyp 4 6 4 = 435 ∧ eulerHyp 4 6 = 2610) ∧ (Nat.choose 9 4 = 126 ∧ Nat.choose 9 4 - (24 + 1) = 101 ∧ 2 * ((1 : ℤ) - 101) = eulerHyp 3 5 ∧ (1 : ℤ) - 0 + 1 - (2 + 2 * 101) + 1 - 0 + 1 = eulerHyp 3 5) ∧ (∀ d : ℕ, (eulerHyp 1 d = (d : ℤ) * (3 - d) ∧ (1 ≤ d → eulerHyp 1 d = 2 - (d - 1) * (d - 2))) ∧ eulerHyp 2 d = (d : ℤ) * ((d : ℤ) ^ 2 - 4 * d + 6) ∧ eulerHyp 3 d = -(d : ℤ) * ((d : ℤ) ^ 3 - 5 * (d : ℤ) ^ 2 + 10 * d - 10)) ∧ (eulerHyp 2 1 = 3 ∧ eulerHyp 2 2 = 4 ∧ eulerHyp 2 3 = 9 ∧ eulerHyp 3 1 = 4 ∧ eulerHyp 3 2 = 4 ∧ eulerHyp 2 4 * eulerHyp 1 3 = 0 ∧ eulerHyp 2 4 * eulerHyp 1 3 ≠ eulerHyp 3 5) := by sorry

end OMA.S_mo_325459
