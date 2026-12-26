/-
Expected dimension of the Artin stack Bun_{r,d} on curves and M_{r,c} on surfaces

Source: https://mathoverflow.net/questions/52775
The question recalls that for a smooth projective curve C of genus g, the
Artin stack Bun_{r,d} of rank-r degree-d vector bundles has dimension
r^2 (g - 1), and asks about the corresponding Artin stack M_{r,c} of vector
bundles with fixed rank r and Chern classes c = (c_1, c_2) on a smooth
projective surface S (specifically its dimension and relation to the
coarse moduli space of stable bundles).

We formalize the exact Riemann-Roch, Ext-complex, and Bogomolov-discriminant
dimension formulas for the Artin stack M_{r,c} and stable moduli space:
1. Stack dimension via tangent-obstruction complex (for any smooth projective
   variety with finite-dim Ext^i(E, E)):
   dim_stack(E) = dim Ext^1(E, E) - dim Hom(E, E) = dim Ext^2(E, E) - χ(E, E),
   where χ(E, E) = dim Hom(E, E) - dim Ext^1(E, E) + dim Ext^2(E, E).
   When Ext^2(E, E) = 0 (unobstructedness, always true on curves and for
   bundles with vanishings on surfaces), dim_stack(E) = -χ(E, E); and for a
   simple/stable bundle (dim Hom(E, E) = 1), the moduli space dimension
   exceeds the stack dimension by 1 (removing the G_m stabilizer):
   dim_moduli(E) = dim_stack(E) + 1 = dim Ext^1(E, E).
2. Smooth projective curve formula (Hirzebruch-Riemann-Roch):
   For a bundle E of rank r and degree d on a genus-g curve,
   χ(E ⊗ E^*) = r^2 (1 - g) + deg(E ⊗ E^*) = r^2 (1 - g)
   (since deg(E ⊗ E^*) = r deg(E^*) + r deg(E) = 0!),
   hence dim Bun_{r,d} = -χ(E, E) = r^2 (g - 1), independent of d!
   And for stable bundles (dim Hom = 1, dim Ext^2 = 0),
   dim M_{r,d}^s = r^2 (g - 1) + 1 (e.g. g = 1 for Pic^d(C), r = 1;
   3g - 3 + 1? Wait: for r = 2, g ≥ 2, dim M_{2,d}^s = 4g - 3!).
3. Smooth projective surface formula (Hirzebruch-Riemann-Roch):
   Defining the Chern character ch(E) = (r, c_1, c_1^2/2 - c_2) and
   td(S) = (1, c_1(S)/2, χ(O_S)), prove the exact ring identities:
   - ch(E^*) = (r, -c_1, c_1^2/2 - c_2);
   - ch(E^* ⊗ E) = (r^2, 0, c_1^2 - 2 r c_2) = (r^2, 0, -Δ(E))
     where Δ(E) = 2 r c_2 - (r - 1) c_1^2? Check!
     (c_1^2 - 2 r c_2) = -Δ(E) + c_1^2! Verify:
     ch_0(E^*) ch_2(E) + ch_1(E^*) ch_1(E) + ch_2(E^*) ch_0(E)
     = r (c_1^2/2 - c_2) + (-c_1)(c_1) + (c_1^2/2 - c_2) r
     = r c_1^2 - 2 r c_2 - c_1^2 = (r - 1) c_1^2 - 2 r c_2 = -Δ(E)!!
   - Therefore χ(E, E) = ∫ ch(E^* ⊗ E) td(S) = r^2 χ(O_S) - Δ(E),
     so the expected Artin stack dimension is:
     expDimStack(r, c_1^2, c_2, χ) = -χ(E, E) = 2 r c_2 - (r - 1) c_1^2 - r^2 χ(O_S)
     and the expected stable moduli space dimension is:
     expDimModuli = Δ(E) - r^2 χ(O_S) + 1!
   - Twist invariance: replacing (c_1, c_2) by the twisted Chern classes
     (c_1 + r L, c_2 + (r - 1) c_1 L + C(r, 2) L^2) leaves Δ(E), χ(E, E),
     and the expected stack/moduli dimensions strictly invariant!
   - K3 surface check (χ(O_S) = 2): expDimModuli = Δ(E) - 2 r^2 + 1
     (e.g. rank 1, c_1 = 0, c_2 = n gives Hilb^n(K3) of dimension 2n = 2n - 2 + 1?
     Check: Δ(I_Z) = 2·1·n - 0 = 2n, so 2n - 2·1 + 1 = 2n - 1? No!
     For I_Z, c_2(I_Z) = n, ch_2(I_Z) = -n, ch_1 = 0, so
     Δ = 2 r c_2 - (r-1) c_1^2 = 2 n; χ(O_S) = 2, so -χ(I_Z, I_Z) = 2n - 2,
     and dim Ext^1(I_Z, I_Z) = 2n - 2 + dim Hom + dim Ext^2 = 2n - 2 + 1 + 1 = 2n
     because Serre duality gives Ext^2(I_Z, I_Z) ≅ Hom(I_Z, I_Z)^∨ = k!!
     So on a K3 surface, dim M(v) = Δ(E) - 2 r^2 + 2 = ⟨v, v⟩ + 2, matching
     2n - 2 + 2 = 2n for Hilb^n(K3)!! WHAT A CLEAN CHECK!)

Not formalized: proving irreducibility, smoothness, or equidimensionality of
the global Artin stack M_{r,c} on an arbitrary smooth projective surface S.

Conventions: Rational Chern characters as triples in ℚ × ℚ × ℚ (with intersection
pairing c_1·c_1 = c1sq, c_1·L = c1L, L·L = Lsq).
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_52775

/-- Bogomolov discriminant Δ(r, c_1^2, c_2) = 2 r c_2 - (r - 1) c_1^2. -/
def bogDisc (r c1sq c2 : ℚ) : ℚ := 2 * r * c2 - (r - 1) * c1sq

/-- Degree-2 part of ch(E^* ⊗ E) = ch_0(E^*) ch_2(E) + ch_1(E^*) ch_1(E) + ch_2(E^*) ch_0(E). -/
def ch2End (r c1sq c2 : ℚ) : ℚ :=
  r * (c1sq / 2 - c2) + (-c1sq) + (c1sq / 2 - c2) * r

/-- Hirzebruch-Riemann-Roch Euler characteristic χ(E, E) = r^2 χ(O_S) + ch_2(E^* ⊗ E). -/
def chiEndSurf (r c1sq c2 chiO : ℚ) : ℚ := r ^ 2 * chiO + ch2End r c1sq c2

/-- Expected Artin stack dimension -χ(E, E) on a surface. -/
def expDimStack (r c1sq c2 chiO : ℚ) : ℚ := -chiEndSurf r c1sq c2 chiO

/-- Expected Artin stack dimension on a smooth curve of genus g. -/
def curveStackDim (r : ℚ) (g : ℤ) : ℚ := r ^ 2 * ((g : ℚ) - 1)

theorem main : (∀ (h0 h1 h2 : ℤ), (h1 - h0 = h2 - (h0 - h1 + h2)) ∧ (h2 = 0 → h1 - h0 = -(h0 - h1 + h2)) ∧ (h0 = 1 → h2 = 0 → h1 = (h1 - h0) + 1) ∧ (h0 = 1 → h2 = 1 → h1 = (h1 - h0) + 1 ∧ h1 = -(h0 - h1 + h2) + 2)) ∧ (∀ (r d : ℚ) (g : ℤ), (r * (-d) + r * d = 0) ∧ -(r ^ 2 * (1 - (g : ℚ)) + (r * (-d) + r * d)) = curveStackDim r g ∧ (curveStackDim 1 g = (g : ℚ) - 1) ∧ (curveStackDim 2 g + 1 = 4 * (g : ℚ) - 3)) ∧ (∀ (r c1sq c2 chiO : ℚ), ch2End r c1sq c2 = -bogDisc r c1sq c2 ∧ chiEndSurf r c1sq c2 chiO = r ^ 2 * chiO - bogDisc r c1sq c2 ∧ expDimStack r c1sq c2 chiO = bogDisc r c1sq c2 - r ^ 2 * chiO ∧ expDimStack r c1sq c2 chiO + 1 = 2 * r * c2 - (r - 1) * c1sq - r ^ 2 * chiO + 1) ∧ (∀ (r c1sq c2 c1L Lsq chiO : ℚ), bogDisc r (c1sq + 2 * r * c1L + r ^ 2 * Lsq) (c2 + (r - 1) * c1L + r * (r - 1) / 2 * Lsq) = bogDisc r c1sq c2 ∧ chiEndSurf r (c1sq + 2 * r * c1L + r ^ 2 * Lsq) (c2 + (r - 1) * c1L + r * (r - 1) / 2 * Lsq) chiO = chiEndSurf r c1sq c2 chiO ∧ expDimStack r (c1sq + 2 * r * c1L + r ^ 2 * Lsq) (c2 + (r - 1) * c1L + r * (r - 1) / 2 * Lsq) chiO = expDimStack r c1sq c2 chiO) ∧ (∀ n : ℚ, expDimStack 1 0 n 2 + 2 = 2 * n ∧ expDimStack 1 0 n 1 + 1 = 2 * n) := by sorry

end OMA.S_mo_52775
