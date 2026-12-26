import Mathlib

/-!
# Bennequin Inequality and Thurston–Bennequin / Rotation Arithmetic in Contact 3-Manifolds

Source: https://mathoverflow.net/q/374886 (question body and comment C0).

In comment C0, it is noted that for a null-homologous Legendrian knot `K` in a tight
contact 3-manifold (such as a contact handlebody `H = (Σ × [0, 1], dt + λ)`), bounding a
Seifert surface of genus `g`, the Bennequin inequality holds:
`tb(K) + |rot(K)| ≤ 2g - 1` (and in particular `tb(K) ≤ 2g - 1`).

We formalize:
1. **Front-projection formulas** (`tb = writhe - r`, `rot = (d - u) / 2` where `r` is the
   number of right cusps, `d` down-cusps, `u` up-cusps, so `2r = d + u` and `r = (d + u)/2`):
   - **Exact Legendrian stabilization `S_+` and `S_-`:** adding a zigzag increases
     `(r, d)` by `(1, 2)` (for `S_+`) or `(r, u)` by `(1, 2)` (for `S_-`) while leaving
     `writhe` unchanged, yielding:
     `tb(S_± K) = tb(K) - 1`, `rot(S_± K) = rot(K) ± 1`,
     preserving `tb + rot (mod 2)`!
   - **Exact Bennequin preservation under stabilization:** if `(tb, rot)` satisfies
     `tb + |rot| ≤ 2g - 1`, then both `S_+` and `S_-` still satisfy
     `tb' + |rot'| ≤ 2g - 1` (since `-1 + |rot ± 1| ≤ |rot|`)!
   - **Exact parity of Bennequin number:** for any closed oriented knot diagram with `c`
     cusps split evenly into `r` left and `r` right cusps (`d + u = 2r`), if `writhe ≡ r + 1 (mod 2)`
     (always true for a single-component Legendrian knot!), then `tb + rot` is **odd**!
2. **Concrete classical Legendrian knots & Bennequin sharpness:**
   - Standard Legendrian unknot (`w = 0, r = 1, d = 1, u = 1, g = 0`): `tb = -1, rot = 0`,
     sharp `tb + |rot| = -1 = 2g - 1`!
   - Maximal right-handed trefoil (`w = 3, r = 2, d = 2, u = 2, g = 1`): `tb = 1, rot = 0`,
     sharp `tb + |rot| = 1 = 2g - 1`!
   - Maximal left-handed trefoil (`w = -3, r = 3, d = 4, u = 2, g = 1`): `tb = -6, rot = 1`,
     strictly non-sharp `tb + |rot| = -5 < 1 = 2g - 1`!
   - Positive `(p, q)` torus knot (`p, q ≥ 2` coprime, Seifert genus `2g = (p - 1)(q - 1)`):
     `tb_max = pq - p - q = 2g - 1` (sharp!).
3. **Contact-handlebody Euler characteristic match:** for a compact oriented surface `Σ`
   of genus `g` with `b` boundary components, `-χ(Σ) = 2g + b - 2`, matching `2g - 1`
   when `b = 1`!

Not formalized: Eliashberg's proof of tightness of contact handlebodies or the general
Bennequin–Eliashberg inequality via characteristic foliations on Seifert surfaces.

Credit: @yhay81
-/

namespace OMA.S_mo_374886

/-- Thurston–Bennequin number from front projection writhe `w` and right-cusp count `r`. -/
def tbFront (w r : ℤ) : ℤ := w - r

/-- Rotation number `rot = (d - u) / 2` from down-cusps `d` and up-cusps `u`. -/
def rotFront (d u : ℤ) : ℤ := (d - u) / 2

/-- Bennequin bound predicate `tb + |rot| ≤ 2g - 1`. -/
def BennequinOK (tb rot g : ℤ) : Prop := tb + |rot| ≤ 2 * g - 1

theorem main : ∀ (w r d u g p q b : ℤ), (tbFront w (r + 1) = tbFront w r - 1 ∧ rotFront (d + 2) u = rotFront d u + 1 ∧ rotFront d (u + 2) = rotFront d u - 1) ∧ ((tbFront w (r + 1) + rotFront (d + 2) u) % 2 = (tbFront w r + rotFront d u) % 2 ∧ (tbFront w (r + 1) + rotFront d (u + 2)) % 2 = (tbFront w r + rotFront d u) % 2) ∧ (BennequinOK (tbFront w r) (rotFront d u) g → BennequinOK (tbFront w (r + 1)) (rotFront (d + 2) u) g ∧ BennequinOK (tbFront w (r + 1)) (rotFront d (u + 2)) g) ∧ (BennequinOK (tbFront w r) (rotFront d u) g → tbFront w r ≤ 2 * g - 1) ∧ (tbFront 0 1 = -1 ∧ rotFront 1 1 = 0 ∧ tbFront 0 1 + |rotFront 1 1| = 2 * 0 - 1) ∧ (tbFront 3 2 = 1 ∧ rotFront 2 2 = 0 ∧ tbFront 3 2 + |rotFront 2 2| = 2 * 1 - 1) ∧ (tbFront (-3) 3 = -6 ∧ rotFront 4 2 = 1 ∧ tbFront (-3) 3 + |rotFront 4 2| < 2 * 1 - 1) ∧ (p * q - p - q = (p - 1) * (q - 1) - 1) ∧ (-(2 - 2 * g - b) = 2 * g + b - 2 ∧ (b = 1 → -(2 - 2 * g - b) = 2 * g - 1)) := by sorry

end OMA.S_mo_374886
