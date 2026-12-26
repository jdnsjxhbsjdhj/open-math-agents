import Mathlib

/-!
# Pontryagin Square and w₂² = p₁ (mod 4) for SO(3)-Bundles over Torsion-Free 4-Manifolds

Source: https://mathoverflow.net/q/61043 (question body and comments C0–C1).

For an `SO(n)`-bundle `E`, reducing the total Pontryagin class modulo `2` gives
`w_{2i}²(E) = p_i(E) (mod 2)`. For an `SO(3)`-bundle over a smooth closed oriented 4-manifold
`M` whose `H²(M; ℤ)` is torsion-free (such as a K3 surface), the refinement holds modulo `4`:
`P(w₂(E)) = p₁(E) (mod 4)`, where `P : H²(M; ℤ/2) → H⁴(M; ℤ/4)` is the Pontryagin square.

We formalize:
1. **Pontryagin square on any symmetric bilinear lattice `(L, B)` over `ℤ`:**
   For `x ∈ L / 2L`, choosing any integral lift `c ∈ L` gives `P_B(x) := (B c c : ZMod 4)`.
   - Well-definedness: `B (c + 2 a) (c + 2 a) ≡ B c c (mod 4)` for all `c, a ∈ L`.
   - Quadratic refinement identity: `P_B([c + d]) = P_B([c]) + P_B([d]) + 2 (B c d : ZMod 4)`.
   - Mod-2 reduction: `(P_B([c])).val % 2 = (B c c : ZMod 2).val`, i.e., `P_B(x) ≡ x ∪ x (mod 2)`.
   - Even lattice property: if `∀ c, 2 ∣ B c c`, then `P_B(x) ∈ {0, 2} ⊆ ZMod 4` for every `x`.
2. **Splitting-principle `w(E)² = p(E) (mod 2)` and `p₁(ad V) ≡ P(w₂) (mod 4)`:**
   - In `(ZMod 2)[X]`, for any finite family of formal roots `x : Fin n → (ZMod 2)[X]`,
     `(∏ i, (1 + x i))² = ∏ i, (1 + (x i)²)`, yielding `w_{2i}² ≡ p_i (mod 2)`.
   - For a `U(2)`-bundle `V` with Chern roots `α, β ∈ ℤ` (`c₁ = α + β`, `c₂ = α β`), the
     underlying real bundle has `p₁(V_ℝ) = c₁² - 2 c₂` and its adjoint `SO(3)`-bundle
     `ad(V)` (weights `α - β, β - α, 0`) satisfies `p₁(ad V) = (α - β)² = c₁² - 4 c₂`,
     hence `(p₁(ad V) : ZMod 4) = (c₁² : ZMod 4) = P(w₂(ad V))` (and `≡ c₁² (mod 2)`).
3. **K3 intersection lattice `II_{3,19} = U^⊕3 ⊕ (-E_8)^⊕2`:**
   - Explicitly constructed via the hyperbolic plane `U = ((0, 1), (1, 0))` and the finite `E_8`
     Cartan matrix (`det U = -1`, `det E_8 = 1`, so `det II_{3,19} = -1`, unimodular!).
   - Symmetric, **even** (`∀ v, 2 ∣ B_{K3}(v, v)`), and `E_8` is strictly positive definite
     (so `II_{3,19}` has signature `3 - 19 = -16`).
   - Exhibits an explicit class `v` with `P_{K3}([v]) = 2 ≠ 0` in `ZMod 4` (showing `P(w₂)` is
     genuinely non-trivial on K3 even though `w₂² = 0 (mod 2)`!).

Not formalized: the topological construction of the cochain-level Pontryagin square via `∪₁`
for spaces whose `H²(M; ℤ)` contains 2-torsion, or the general Dold–Whitney classification
of `SO(3)`-bundles over 4-complexes.

Credit: @yhay81
-/

namespace OMA.S_mo_61043

/-- The submodule `2L = {2a | a ∈ L}` of an additive abelian group `L`. -/
def twoL (L : Type) [AddCommGroup L] : Submodule ℤ L :=
  LinearMap.range ((2 : ℤ) • (LinearMap.id : L →ₗ[ℤ] L))

/-- Pontryagin square on the mod-2 quotient of a symmetric bilinear lattice `(L, B)`. -/
def pontSq {L : Type} [AddCommGroup L] (B : L →ₗ[ℤ] L →ₗ[ℤ] ℤ)
    (hsym : ∀ x y, B x y = B y x) :
    (L ⧸ twoL L) → ZMod 4 :=
  Quotient.lift (fun c => ((B c c : ℤ) : ZMod 4)) (fun c d hcd => by
    have hmem : c - d ∈ twoL L :=
      (Submodule.quotientRel_def _).mp hcd
    rcases hmem with ⟨a, ha⟩
    have hc : c = d + (2 : ℤ) • a := by
      change (2 : ℤ) • a = c - d at ha
      rw [ha, add_sub_cancel]
    rw [hc]
    have hcalc : B (d + (2 : ℤ) • a) (d + (2 : ℤ) • a) =
        B d d + 4 * (B d a + B a a) := by
      simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
        hsym a d]
      ring
    rw [hcalc]; push_cast
    change ((B d d : ℤ) : ZMod 4) + (4 : ZMod 4) * _ = _
    have h4 : (4 : ZMod 4) = 0 := by decide
    rw [h4, zero_mul, add_zero])

/-- Hyperbolic plane `U = ((0, 1), (1, 0))` matrix over `ℤ`. -/
def hypU : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![0, 1], ![1, 0]]

/-- Finite `E_8` Cartan matrix over `ℤ` (Bourbaki numbering). -/
def cartanE8 : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j =>
    if i = j then 2
    else if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) then -1
    else if (i.val = 1 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 1) then -1
    else if (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) then -1
    else if (i.val = 3 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 3) then -1
    else if (i.val = 4 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 4) then -1
    else if (i.val = 5 ∧ j.val = 6) ∨ (i.val = 6 ∧ j.val = 5) then -1
    else if (i.val = 6 ∧ j.val = 7) ∨ (i.val = 7 ∧ j.val = 6) then -1
    else 0

/-- The K3 intersection lattice type `ℤ^6 × ℤ^16 ≅ U^⊕3 ⊕ (-E_8)^⊕2`. -/
abbrev K3Vec : Type := (Fin 3 → Fin 2 → ℤ) × (Fin 2 → Fin 8 → ℤ)

/-- The symmetric bilinear intersection form of a K3 surface: `3 U ⊕ 2 (-E_8)`. -/
def k3Form : K3Vec →ₗ[ℤ] K3Vec →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ
    (fun v w =>
      (∑ k : Fin 3, dotProduct (v.1 k) (hypU.mulVec (w.1 k))) -
      (∑ l : Fin 2, dotProduct (v.2 l) (cartanE8.mulVec (w.2 l))))
    (fun v₁ v₂ w => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_dotProduct, Finset.sum_add_distrib]
      ring)
    (fun c v w => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_dotProduct, smul_eq_mul,
        ← Finset.mul_sum]
      ring)
    (fun v w₁ w₂ => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.mulVec_add, dotProduct_add,
        Finset.sum_add_distrib]
      ring)
    (fun c v w => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.mulVec_smul, dotProduct_smul,
        smul_eq_mul, ← Finset.mul_sum]
      ring)

theorem main : ∀ (L : Type) [AddCommGroup L] (B : L →ₗ[ℤ] L →ₗ[ℤ] ℤ) (hsym : ∀ x y, B x y = B y x) (n : ℕ) (x : Fin n → Polynomial (ZMod 2)) (α β : ℤ), (∀ c d : L, pontSq B hsym (Submodule.Quotient.mk (c + d)) = pontSq B hsym (Submodule.Quotient.mk c) + pontSq B hsym (Submodule.Quotient.mk d) + (2 : ZMod 4) * ((B c d : ℤ) : ZMod 4)) ∧ (∀ c : L, (pontSq B hsym (Submodule.Quotient.mk c)).val % 2 = ((B c c : ℤ) : ZMod 2).val) ∧ ((∀ c : L, 2 ∣ B c c) → ∀ q, pontSq B hsym q = 0 ∨ pontSq B hsym q = 2) ∧ ((∏ i : Fin n, (1 + x i)) ^ 2 = ∏ i : Fin n, (1 + x i ^ 2)) ∧ (α ^ 2 + β ^ 2 = (α + β) ^ 2 - 2 * (α * β)) ∧ ((α - β) ^ 2 = (α + β) ^ 2 - 4 * (α * β)) ∧ ((((α - β) ^ 2 : ℤ) : ZMod 4) = (((α + β) ^ 2 : ℤ) : ZMod 4)) ∧ (∀ v w : K3Vec, k3Form v w = k3Form w v) ∧ (∀ v : K3Vec, 2 ∣ k3Form v v) ∧ (hypU.det = -1 ∧ cartanE8.det = 1 ∧ hypU.det ^ 3 * (-cartanE8).det ^ 2 = -1) ∧ (∀ u : Fin 8 → ℚ, 0 ≤ dotProduct u ((cartanE8.map Int.cast).mulVec u) ∧ (dotProduct u ((cartanE8.map Int.cast).mulVec u) = 0 ↔ u = 0)) ∧ (∀ hsymK : ∀ v w : K3Vec, k3Form v w = k3Form w v, ∃ v : K3Vec, pontSq k3Form hsymK (Submodule.Quotient.mk v) = 2) := by sorry

end OMA.S_mo_61043
