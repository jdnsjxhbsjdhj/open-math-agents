import Mathlib

/-!
# Complex multiplication on the lemniscate curve

Source: https://mathoverflow.net/questions/423538
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The post asks to explain division points of the lemniscate and their link with abelian
extensions of Q(i). On the lemniscate curve y^2 = 1 - x^4 over any field with i^2 = -1,
main gives the explicit complex multiplication: [i](x,y) = (i x, y) stays on the curve;
the (1+i)-map (x,y) -> ((1+i) x / y, (1 + x^4) / y^2) stays on the curve; applying it twice
equals [i] composed with the Fagnano duplication (2 x y / (1 + x^4), (1 - 6 x^4 + x^8) / (1 + x^4)^2),
which again lies on the curve. Scope: this is the Z[i]-action whose division points Abel used;
the ray class field theorem itself (Takagi) is not formalized.
-/

namespace OMA.S_mo_423538

theorem main :
    ∀ (K : Type) [Field K] (i x y : K), i ^ 2 = -1 →
      y ^ 2 = 1 - x ^ 4 → y ≠ 0 → 1 + x ^ 4 ≠ 0 →
      (y ^ 2 = 1 - (i * x) ^ 4) ∧
      (((1 + x ^ 4) / y ^ 2) ^ 2 = 1 - ((1 + i) * x / y) ^ 4) ∧
      ((1 + i) * ((1 + i) * x / y) / ((1 + x ^ 4) / y ^ 2) =
        i * (2 * x * y / (1 + x ^ 4))) ∧
      ((1 + ((1 + i) * x / y) ^ 4) / ((1 + x ^ 4) / y ^ 2) ^ 2 =
        (1 - 6 * x ^ 4 + (x ^ 4) ^ 2) / (1 + x ^ 4) ^ 2) ∧
      (((1 - 6 * x ^ 4 + (x ^ 4) ^ 2) / (1 + x ^ 4) ^ 2) ^ 2 =
        1 - (2 * x * y / (1 + x ^ 4)) ^ 4) := by
  sorry

end OMA.S_mo_423538
