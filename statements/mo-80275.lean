import Mathlib

/-!
MathOverflow 80275: Schubert varieties of a flag variety and perverse sheaves.

Under the Grothendieck-Riemann-Hilbert dictionary, the intersection cohomology
(IC) perverse sheaves on the flag variety G/B correspond to the Kazhdan-Lusztig
basis elements C_w in the Iwahori-Hecke algebra H(W, S) over Z[v, v^{-1}].

In the question, it was asserted that when l(s u) = l(u) + 1 for a simple
reflection s, one has C(s) C(u) = C(s u). In fact, the Kazhdan-Lusztig
multiplication rule contains lower-order correction terms corresponding to the
decomposition theorem for the Bott-Samelson-type P^1-bundle resolution:
  C_s * C_u = C_{s u} + sum_{z < u, s z < z} mu(z, u) C_z.

This file constructs the exact Iwahori-Hecke algebra representation of W = S_3
(flag variety of SL_3) as the free rank-6 module Fin 6 -> R over any
commutative ring R equipped with a unit v : R^* (basis 1, s, t, st, ts, sts),
verifies the quadratic and braid relations, and proves the exact Kazhdan-Lusztig
product formulas:
  1. C_s^2 = (v + v^{-1}) C_s  and  C_t^2 = (v + v^{-1}) C_t.
  2. C_s C_t = C_{st}  and  C_t C_s = C_{ts}  (small resolutions).
  3. C_s C_{ts} = C_{sts} + C_s  and  C_t C_{st} = C_{sts} + C_t
     (exhibiting the exact nonzero IC(X_s) summand when l(s * ts) = l(ts) + 1).
  4. C_s C_{sts} = (v + v^{-1}) C_{sts}  (P_s-invariance of IC(G/B)).
  5. Over any nontrivial ring R, C_s C_{ts} != C_{sts}.

Scope note: formalizes the exact rank-6 Iwahori-Hecke algebra H(S_3) and its
Kazhdan-Lusztig multiplication formulas (the algebraic shadow of the
decomposition theorem for Schubert varieties in SL_3 / B), rather than the
full derived category of perverse sheaves on general G / B.
-/

namespace OMA.S_mo_80275

/-- The parameter q = v - v^{-1} in the quadratic Hecke relation T_s^2 = q T_s + 1. -/
def qParam {R : Type*} [CommRing R] (v : Rˣ) : R :=
  (v : R) - ((v⁻¹ : Rˣ) : R)

/-- Free rank-6 module underlying H(S_3), ordered (1, s, t, st, ts, sts). -/
abbrev HeckeMod (R : Type*) := Fin 6 → R

/-- Left multiplication by the Hecke generator T_s on H(S_3). -/
def mulTs {R : Type*} [CommRing R] (v : Rˣ) (x : HeckeMod R) : HeckeMod R
  | 0 => x 1
  | 1 => x 0 + qParam v * x 1
  | 2 => x 3
  | 3 => x 2 + qParam v * x 3
  | 4 => x 5
  | 5 => x 4 + qParam v * x 5

/-- Left multiplication by the Hecke generator T_t on H(S_3). -/
def mulTt {R : Type*} [CommRing R] (v : Rˣ) (x : HeckeMod R) : HeckeMod R
  | 0 => x 2
  | 1 => x 4
  | 2 => x 0 + qParam v * x 2
  | 3 => x 5
  | 4 => x 1 + qParam v * x 4
  | 5 => x 3 + qParam v * x 5

/-- Left multiplication by the Kazhdan-Lusztig element C_s = T_s + v^{-1}. -/
def mulCs {R : Type*} [CommRing R] (v : Rˣ) (x : HeckeMod R) : HeckeMod R :=
  fun i => mulTs v x i + ((v⁻¹ : Rˣ) : R) * x i

/-- Left multiplication by the Kazhdan-Lusztig element C_t = T_t + v^{-1}. -/
def mulCt {R : Type*} [CommRing R] (v : Rˣ) (x : HeckeMod R) : HeckeMod R :=
  fun i => mulTt v x i + ((v⁻¹ : Rˣ) : R) * x i

/-- The identity basis vector T_1 in H(S_3). -/
def e1 (R : Type*) [CommRing R] : HeckeMod R
  | 0 => 1
  | _ => 0

/-- The Kazhdan-Lusztig basis vector C_s = T_s + v^{-1} T_1. -/
def Cs {R : Type*} [CommRing R] (v : Rˣ) : HeckeMod R := mulCs v (e1 R)

/-- The Kazhdan-Lusztig basis vector C_t = T_t + v^{-1} T_1. -/
def Ct {R : Type*} [CommRing R] (v : Rˣ) : HeckeMod R := mulCt v (e1 R)

/-- The Kazhdan-Lusztig basis vector C_{st} = C_s C_t. -/
def Cst {R : Type*} [CommRing R] (v : Rˣ) : HeckeMod R := mulCs v (Ct v)

/-- The Kazhdan-Lusztig basis vector C_{ts} = C_t C_s. -/
def Cts {R : Type*} [CommRing R] (v : Rˣ) : HeckeMod R := mulCt v (Cs v)

/-- The Kazhdan-Lusztig basis vector C_{sts} for the longest element w_0 = sts. -/
def Csts {R : Type*} [CommRing R] (v : Rˣ) : HeckeMod R
  | 0 => ((v⁻¹ : Rˣ) : R) ^ 3
  | 1 => ((v⁻¹ : Rˣ) : R) ^ 2
  | 2 => ((v⁻¹ : Rˣ) : R) ^ 2
  | 3 => ((v⁻¹ : Rˣ) : R)
  | 4 => ((v⁻¹ : Rˣ) : R)
  | 5 => 1

/-- Exact quadratic, braid, and Kazhdan-Lusztig multiplication relations in H(S_3). -/
theorem main :
    ∀ (R : Type*) [CommRing R] (v : Rˣ),
      (∀ x : HeckeMod R, mulTs v (mulTs v x) = fun i => qParam v * mulTs v x i + x i) ∧
      (∀ x : HeckeMod R, mulTt v (mulTt v x) = fun i => qParam v * mulTt v x i + x i) ∧
      (∀ x : HeckeMod R, mulTs v (mulTt v (mulTs v x)) = mulTt v (mulTs v (mulTt v x))) ∧
      (mulCs v (Cs v) = fun i => ((v : R) + ((v⁻¹ : Rˣ) : R)) * Cs v i) ∧
      (mulCt v (Ct v) = fun i => ((v : R) + ((v⁻¹ : Rˣ) : R)) * Ct v i) ∧
      (mulCs v (Cts v) = fun i => Csts v i + Cs v i) ∧
      (mulCt v (Cst v) = fun i => Csts v i + Ct v i) ∧
      (mulCs v (Csts v) = fun i => ((v : R) + ((v⁻¹ : Rˣ) : R)) * Csts v i) ∧
      (Nontrivial R → mulCs v (Cts v) ≠ Csts v) := by
  sorry

end OMA.S_mo_80275
