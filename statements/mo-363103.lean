/-
Deligne-Rapoport M_* locally of finite presentation: Weierstrass discriminant descent

Source: https://mathoverflow.net/questions/363103
The question considers Deligne-Rapoport's stack M_* of generalized elliptic
curves over Z whose geometric fibers are smooth or n-gons with char(k) ∤ n,
and asks about descending a generalized elliptic curve E/A over a direct limit
of rings A = colim A_i to some finite stage A_i.

We formalize the exact finite-presentation descent theorems for elliptic-curve
Weierstrass equations (smoothness and nodal-curve / n-gon coprimality!) over
a directed colimit of commutative rings A = colim A_i:
1. Weierstrass invariants c_4, c_6, Δ over any commutative ring R:
   Define the exact Tate/Deligne-Rapoport invariants for a generalized
   Weierstrass model (a_1, a_2, a_3, a_4, a_6) ∈ R^5:
   b_2 = a_1^2 + 4 a_2, b_4 = 2 a_4 + a_1 a_3, b_6 = a_3^2 + 4 a_6,
   b_8 = a_1^2 a_6 + 4 a_2 a_6 - a_1 a_3 a_4 + a_2 a_3^2 - a_4^2,
   c_4 = b_2^2 - 24 b_4, c_6 = -b_2^3 + 36 b_2 b_4 - 216 b_6,
   Δ = -b_2^2 b_8 - 8 b_4^3 - 27 b_6^2 + 9 b_2 b_4 b_6.
   Prove the fundamental syzygy identity over ANY commutative ring R:
     c_4^3 - c_6^2 = 1728 * Δ!
   Consequently, a Weierstrass model is:
   - smooth iff Δ ∈ Rˣ (unit),
   - nodal (multiplicative reduction / n-gon!) iff c_4 ∈ Rˣ (so no geometric
     fiber is a cusp, i.e., (Δ, c_4) = R — the exact open condition defining
     the Deligne-Rapoport compactification M̄_{1,1} over Z[1/6] / Z!!),
   - and notice (Δ, c_4) = R is invariant under every ring homomorphism
     f : R ->+* S (if u Δ + v c_4 = 1 then f(u) f(Δ) + f(v) f(c_4) = 1)!
2. Exact directed-colimit descent of BOTH smoothness (Δ ∈ Aˣ) AND the
   Deligne-Rapoport semistable / n-gon condition ((Δ, c_4) = A AND n ∈ Aˣ!):
   Given any directed system of commutative rings (I, ≤, A_i, tr_{ij}) with
   colimit (L, ι_i) (surjective + kernel characterization):
   - Every Weierstrass model W = (a_1, a_2, a_3, a_4, a_6) over L descends
     to a Weierstrass model W_i over some stage A_i (functoriality of c_4, c_6, Δ)!
   - If W is smooth over L (IsUnit (Δ(W))), then W_j is smooth over A_j
     (IsUnit (Δ(W_j))) for some j ≥ i!
   - If W is semistable (smooth or nodal) over L (∃ u v : L, u Δ(W) + v c_4(W) = 1),
     then W_j is semistable over A_j (∃ u' v' : A_j, u' Δ(W_j) + v' c_4(W_j) = 1)
     for some j ≥ i!
   - If char(k) ∤ n holds universally over L (i.e. IsUnit (n : L), matching
     the M_* condition for an n-gon over Z[1/n]!), then IsUnit (n : A_j) holds
     at some finite stage j ≥ i!

Not formalized: constructing the algebraic stack M_* as a fibred category
over Sch/Z or proving openness of geometric reducedness for general proper
flat curves (EGA IV.12.2.4).

Conventions: Explicit universes u, v; Weierstrass 5-tuples over commutative
rings; directed ring colimits via explicit surj + ker_eq axioms.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_363103

universe u v

/-- A generalized Weierstrass 5-tuple (a₁, a₂, a₃, a₄, a₆) over a commutative ring R. -/
structure WModel (R : Type v) where
  a₁ : R
  a₂ : R
  a₃ : R
  a₄ : R
  a₆ : R

/-- Pushforward of a Weierstrass model along a ring homomorphism. -/
def WModel.map {R S : Type v} [CommRing R] [CommRing S] (f : R →+* S) (W : WModel R) : WModel S :=
  ⟨f W.a₁, f W.a₂, f W.a₃, f W.a₄, f W.a₆⟩

def WModel.b₂ {R : Type v} [CommRing R] (W : WModel R) : R := W.a₁ ^ 2 + 4 * W.a₂
def WModel.b₄ {R : Type v} [CommRing R] (W : WModel R) : R := 2 * W.a₄ + W.a₁ * W.a₃
def WModel.b₆ {R : Type v} [CommRing R] (W : WModel R) : R := W.a₃ ^ 2 + 4 * W.a₆
def WModel.b₈ {R : Type v} [CommRing R] (W : WModel R) : R :=
  W.a₁ ^ 2 * W.a₆ + 4 * W.a₂ * W.a₆ - W.a₁ * W.a₃ * W.a₄ + W.a₂ * W.a₃ ^ 2 - W.a₄ ^ 2
def WModel.c₄ {R : Type v} [CommRing R] (W : WModel R) : R := W.b₂ ^ 2 - 24 * W.b₄
def WModel.c₆ {R : Type v} [CommRing R] (W : WModel R) : R :=
  -W.b₂ ^ 3 + 36 * W.b₂ * W.b₄ - 216 * W.b₆
def WModel.disc {R : Type v} [CommRing R] (W : WModel R) : R :=
  -W.b₂ ^ 2 * W.b₈ - 8 * W.b₄ ^ 3 - 27 * W.b₆ ^ 2 + 9 * W.b₂ * W.b₄ * W.b₆

/-- Directed system of commutative rings with colimit L. -/
structure DirSys (I : Type u) [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I] where
  A : I → Type v
  instCR : ∀ i, CommRing (A i)
  tr : ∀ {i j : I}, i ≤ j → A i →+* A j
  tr_comp : ∀ {i j k} (hij : i ≤ j) (hjk : j ≤ k), (tr hjk).comp (tr hij) = tr (hij.trans hjk)
  L : Type v
  instCRL : CommRing L
  ι : ∀ i, A i →+* L
  ι_comm : ∀ {i j} (hij : i ≤ j), (ι j).comp (tr hij) = ι i
  surj : ∀ a : L, ∃ i : I, ∃ x : A i, ι i x = a
  ker_eq : ∀ (i : I) (x : A i), ι i x = 0 → ∃ (j : I) (hij : i ≤ j), tr hij x = 0

theorem main : (∀ (R : Type v) [CommRing R] (W : WModel R), W.c₄ ^ 3 - W.c₆ ^ 2 = 1728 * W.disc) ∧ (∀ (R S : Type v) [CommRing R] [CommRing S] (f : R →+* S) (W : WModel R), (W.map f).c₄ = f W.c₄ ∧ (W.map f).c₆ = f W.c₆ ∧ (W.map f).disc = f W.disc) ∧ (∀ (I : Type u) [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I] (D : DirSys I), letI := D.instCR; letI := D.instCRL; (∀ W : WModel D.L, ∃ (i : I) (Wi : WModel (D.A i)), Wi.map (D.ι i) = W) ∧ (∀ (i : I) (Wi : WModel (D.A i)), IsUnit (D.ι i Wi.disc) → ∃ (j : I) (hij : i ≤ j), IsUnit (Wi.map (D.tr hij)).disc) ∧ (∀ (i : I) (Wi : WModel (D.A i)), (∃ u v : D.L, u * D.ι i Wi.disc + v * D.ι i Wi.c₄ = 1) → ∃ (j : I) (hij : i ≤ j), ∃ u' v' : D.A j, u' * (Wi.map (D.tr hij)).disc + v' * (Wi.map (D.tr hij)).c₄ = 1) ∧ (∀ n : ℕ, IsUnit (n : D.L) → ∃ i : I, IsUnit (n : D.A i))) := by sorry

end OMA.S_mo_363103
