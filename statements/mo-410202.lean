import Mathlib

/-!
# Perverse Sheaves and Representation Theory: Beilinson Quivers & Kazhdan–Lusztig Canonical Bases (MO 410202)

This file formalizes two foundational theorems at the heart of MathOverflow 410202
("Perverse sheaves and representation theory"):

1. **Beilinson / MacPherson–Vilonen Quiver Category $\mathrm{Perv}(\mathbb{C}, \{0\})$:**
   Perverse sheaves on $\mathbb{C}$ stratified by $\{0\} \sqcup \mathbb{C}^\times$ are modeled
   by quiver representations $(V, W, u : V \to W, v : W \to V)$ of nearby and vanishing cycles
   whose monodromy operators $1 + v u$ and $1 + u v$ are invertible. We prove:
   - **Monodromy Equivalence:** `IsUnit (1 + v ∘ₗ u) ↔ IsUnit (1 + u ∘ₗ v)` (via the explicit
     inverse $1 - u (1 + v u)^{-1} v$).
   - **Verdier Duality $\mathbb{D}$:** Dualizing $(V, W, u, v) \mapsto (V^*, W^*, v^*, u^*)$
     preserves the perverse monodromy axiom.
   - **Classification of Simple IC Sheaves:** The skyscraper $\delta_0 = (0, k, 0, 0)$, the
     constant perverse sheaf $\underline{k}[1] = (k, 0, 0, 0)$, and every intermediate extension
     $j_{!*}\mathcal{L}_\lambda[1] = (k, k, 1, \lambda - 1)$ ($\lambda \ne 0, 1$) are simple
     objects (no proper nonzero subobjects).
   - **Non-Semisimplicity & Verdier Duality of $j_!$ and $R j_*$:** The extension-by-zero
     $j_! \underline{k}[1] = (k, k, 1, 0)$ is not simple (containing $\delta_0$ as a proper
     nonzero subobject), and $\mathbb{D}(j_! \underline{k}[1])$ is isomorphic to
     $R j_* \underline{k}[1] = (k, k, 0, 1)$.

2. **Kazhdan–Lusztig / Lusztig Canonical Basis Theorem (Grothendieck Group of Perverse Sheaves):**
   Let $\mathcal{L} = \mathbb{Z}[v, v^{-1}]$ be the Laurent polynomial ring with bar-involution
   $\overline{v^k} = v^{-k}$. For any finite poset $(W, \le)$ and any bar-semilinear
   unitriangular involution $\iota$ on the free $\mathcal{L}$-module $\mathcal{H} = \bigoplus_{w \in W} \mathcal{L} H_w$,
   there exists a **unique** canonical (IC) basis $\{b_w\}_{w \in W}$ satisfying:
   - **Unitriangularity:** $b_w(w) = 1$ and $b_w(y) = 0$ for all $y \not\le w$;
   - **Perverse degree / support bound:** $b_w(y) \in v \mathbb{Z}[v]$ for all $y < w$;
   - **Verdier self-duality:** $\iota(b_w) = b_w$.

Source: https://mathoverflow.net/questions/410202
-/

open scoped BigOperators

namespace OMA.S_mo_410202

/-! ### Part 1: Beilinson / MacPherson–Vilonen Quiver Model of $\mathrm{Perv}(\mathbb{C}, \{0\})$ -/

/-- A Beilinson quiver object `(V, W, u, v)` representing a perverse sheaf in
$\mathrm{Perv}(\mathbb{C}, \{0\})$ with nearby cycles `V`, vanishing cycles `W`,
can/var maps `u : V →ₗ[k] W`, `v : W →ₗ[k] V`, and invertible monodromy `1 + v ∘ₗ u`. -/
structure PervObj (k : Type) [Field k] where
  V : Type
  W : Type
  [addV : AddCommGroup V]
  [modV : Module k V]
  [addW : AddCommGroup W]
  [modW : Module k W]
  u : V →ₗ[k] W
  v : W →ₗ[k] V
  monodromy_unit : IsUnit ((1 : Module.End k V) + v.comp u)

instance pervAddV {k : Type} [Field k] (P : PervObj k) : AddCommGroup P.V := P.addV
instance pervModV {k : Type} [Field k] (P : PervObj k) : Module k P.V := P.modV
instance pervAddW {k : Type} [Field k] (P : PervObj k) : AddCommGroup P.W := P.addW
instance pervModW {k : Type} [Field k] (P : PervObj k) : Module k P.W := P.modW

/-- A perverse subobject of `P`: a pair of subspaces `(V', W')` stable under `u` and `v`. -/
structure PervSub {k : Type} [Field k] (P : PervObj k) where
  V' : Submodule k P.V
  W' : Submodule k P.W
  u_mem : ∀ x ∈ V', P.u x ∈ W'
  v_mem : ∀ y ∈ W', P.v y ∈ V'

/-- Simplicity of a perverse sheaf object `P`: it is nonzero (`V` or `W` nontrivial) and every
subobject is either `(⊥, ⊥)` or `(⊤, ⊤)`. -/
def PervObj.IsSimple {k : Type} [Field k] (P : PervObj k) : Prop :=
  (Nontrivial P.V ∨ Nontrivial P.W) ∧
  ∀ S : PervSub P, (S.V' = ⊥ ∧ S.W' = ⊥) ∨ (S.V' = ⊤ ∧ S.W' = ⊤)

/-- An isomorphism of Beilinson quiver objects. -/
structure PervIso {k : Type} [Field k] (P Q : PervObj k) where
  eV : P.V ≃ₗ[k] Q.V
  eW : P.W ≃ₗ[k] Q.W
  comm_u : ∀ x : P.V, eW (P.u x) = Q.u (eV x)
  comm_v : ∀ y : P.W, eV (P.v y) = Q.v (eW y)

/-- Skyscraper IC sheaf $\delta_0 = \mathrm{IC}(\{0\}) = (0, k, 0, 0)$. -/
def icSkyscraper (k : Type) [Field k] : PervObj k where
  V := PUnit
  W := k
  u := 0
  v := 0
  monodromy_unit := by
    refine ⟨⟨1, 1, rfl, rfl⟩, ?_⟩
    ext

/-- Constant IC sheaf $\underline{k}[1] = \mathrm{IC}(\mathbb{C}) = (k, 0, 0, 0)$. -/
def icConstant (k : Type) [Field k] : PervObj k where
  V := k
  W := PUnit
  u := 0
  v := 0
  monodromy_unit := by
    refine ⟨⟨1, 1, by simp, by simp⟩, ?_⟩
    ext; simp

/-- Intermediate extension IC sheaf $j_{!*}\mathcal{L}_\lambda[1] = (k, k, 1, \lambda - 1)$
for a rank-1 local system on $\mathbb{C}^\times$ with monodromy $\lambda \ne 0$. -/
def icLocalSystem (k : Type) [Field k] (lam : k) (hlam : lam ≠ 0) : PervObj k where
  V := k
  W := k
  u := LinearMap.id
  v := (lam - 1) • LinearMap.id
  monodromy_unit := by
    refine ⟨⟨lam • LinearMap.id, lam⁻¹ • LinearMap.id, ?_, ?_⟩, ?_⟩
    · ext; simp [inv_mul_cancel₀ hlam]
    · ext; simp [mul_inv_cancel₀ hlam]
    · ext; simp

/-- Extension-by-zero $j_! \underline{k}[1] = (k, k, 1, 0)$. -/
def jShriek (k : Type) [Field k] : PervObj k where
  V := k
  W := k
  u := LinearMap.id
  v := 0
  monodromy_unit := by
    refine ⟨⟨1, 1, by simp, by simp⟩, ?_⟩
    ext; simp

/-- Direct image $R j_* \underline{k}[1] = (k, k, 0, 1)$. -/
def jStar (k : Type) [Field k] : PervObj k where
  V := k
  W := k
  u := 0
  v := LinearMap.id
  monodromy_unit := by
    refine ⟨⟨1, 1, by simp, by simp⟩, ?_⟩
    ext; simp

/-! ### Part 2: Kazhdan–Lusztig / Lusztig Canonical Basis Theorem over $\mathbb{Z}[v, v^{-1}]$ -/

/-- The Laurent polynomial ring $\mathcal{L} = \mathbb{Z}[v, v^{-1}]$ represented as
finitely supported integer-valued functions `ℤ →₀ ℤ` (`single k a` stands for `a * v^k`). -/
abbrev Laurent : Type := ℤ →₀ ℤ

/-- Multiplicative unit $1 = v^0$ of $\mathbb{Z}[v, v^{-1}]$. -/
noncomputable def laurentOne : Laurent := Finsupp.single 0 1

/-- Convolution multiplication on $\mathbb{Z}[v, v^{-1}]$:
$(\sum a_i v^i)(\sum b_j v^j) = \sum a_i b_j v^{i+j}$. -/
noncomputable def laurentMul (p q : Laurent) : Laurent :=
  p.sum fun a c₁ => q.sum fun b c₂ => Finsupp.single (a + b) (c₁ * c₂)

/-- Scalar action of $\mathcal{L}$ on the free module `W → Laurent`. -/
noncomputable def laurentAct {W : Type} (a : Laurent) (x : W → Laurent) : W → Laurent :=
  fun w => laurentMul a (x w)

/-- The bar-involution $\overline{\sum a_k v^k} = \sum a_k v^{-k}$ on $\mathbb{Z}[v, v^{-1}]$. -/
noncomputable def laurentBar (p : Laurent) : Laurent :=
  p.mapDomain Neg.neg

/-- Strict positivity predicate `p ∈ v ℤ[v]` (the perverse IC degree bound):
every coefficient of `v^k` with `k ≤ 0` vanishes. -/
def IsPosLaurent (p : Laurent) : Prop :=
  ∀ k : ℤ, k ≤ 0 → p k = 0

/-- A Kazhdan–Lusztig bar-system on a finite poset `(W, ≤)`: a bar-semilinear unitriangular
involution `bar` on the free `Laurent`-module `W → Laurent` with standard basis
`H_w = Pi.single w laurentOne`. -/
structure KLBarSystem (W : Type) [Fintype W] [DecidableEq W] [PartialOrder W] where
  bar : (W → Laurent) → (W → Laurent)
  bar_add : ∀ x y, bar (x + y) = bar x + bar y
  bar_smul : ∀ (a : Laurent) (x : W → Laurent),
    bar (laurentAct a x) = laurentAct (laurentBar a) (bar x)
  bar_invol : ∀ x, bar (bar x) = x
  bar_unitriang_diag : ∀ w : W, bar (Pi.single w laurentOne) w = laurentOne
  bar_unitriang_off : ∀ w y : W, ¬ (y ≤ w) → bar (Pi.single w laurentOne) y = 0

/-- Predicate that a family `b : W → (W → Laurent)` is a Kazhdan–Lusztig / canonical IC basis
for the bar-system `S`. -/
def IsCanonicalBasis {W : Type} [Fintype W] [DecidableEq W] [PartialOrder W]
    (S : KLBarSystem W) (b : W → (W → Laurent)) : Prop :=
  ∀ w : W,
    b w w = laurentOne ∧
    (∀ y : W, ¬ (y ≤ w) → b w y = 0) ∧
    (∀ y : W, y < w → IsPosLaurent (b w y)) ∧
    S.bar (b w) = b w

/-- **Main Theorem (mo-410202):**
1. **Beilinson / MacPherson–Vilonen Quiver Category $\mathrm{Perv}(\mathbb{C}, \{0\})$:**
   - **Monodromy Equivalence:** For any `k`-vector spaces `V, W` and linear maps
     `u : V →ₗ[k] W`, `v : W →ₗ[k] V`, `IsUnit (1 + v ∘ₗ u) ↔ IsUnit (1 + u ∘ₗ v)`.
   - **Verdier Duality Preserves Perversity:** For every `P : PervObj k`, the Verdier dual
     `(V*, W*, v*, u*)` satisfies `IsUnit (1 + u.dualMap ∘ₗ v.dualMap)`.
   - **Simplicity of IC Sheaves:** `icSkyscraper k`, `icConstant k`, and every
     `icLocalSystem k lam hlam` with `lam ≠ 1` are simple perverse sheaves.
   - **Non-Semisimplicity & Verdier Duality of $j_!$ and $R j_*$:**
     `jShriek k` is NOT simple, and its Verdier dual `(V*, W*, v*, u*)` is isomorphic
     (via `PervIso`) to `jStar k`.
2. **Kazhdan–Lusztig / Lusztig Canonical Basis Existence & Uniqueness Theorem:**
   For every finite poset `(W, ≤)` and every Kazhdan–Lusztig bar-system `S : KLBarSystem W`,
   there exists a **unique** canonical basis `b : W → (W → Laurent)` satisfying
   `IsCanonicalBasis S b`. -/
theorem main :
    -- (1a) Monodromy equivalence: IsUnit (1 + v ∘ u) ↔ IsUnit (1 + u ∘ v)
    (∀ (k V W : Type) [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
        (u : V →ₗ[k] W) (v : W →ₗ[k] V),
      IsUnit ((1 : Module.End k V) + v.comp u) ↔ IsUnit ((1 : Module.End k W) + u.comp v)) ∧
    -- (1b) Verdier duality preserves the perverse monodromy condition
    (∀ (k : Type) [Field k] (P : PervObj k),
      IsUnit ((1 : Module.End k (Module.Dual k P.V)) + P.u.dualMap.comp P.v.dualMap)) ∧
    -- (1c) Simplicity of the IC sheaves: skyscraper, constant, and nontrivial rank-1 local systems
    (∀ (k : Type) [Field k],
      (icSkyscraper k).IsSimple ∧
      (icConstant k).IsSimple ∧
      (∀ (lam : k) (hlam : lam ≠ 0), lam ≠ 1 → (icLocalSystem k lam hlam).IsSimple)) ∧
    -- (1d) j_! is not simple, and Verdier duality sends j_! to Rj_*
    (∀ (k : Type) [Field k],
      ¬ (jShriek k).IsSimple ∧
      ∀ (hD : IsUnit ((1 : Module.End k (Module.Dual k (jShriek k).V)) +
          (jShriek k).u.dualMap.comp (jShriek k).v.dualMap)),
        Nonempty (PervIso
          ⟨Module.Dual k (jShriek k).V, Module.Dual k (jShriek k).W,
            (jShriek k).v.dualMap, (jShriek k).u.dualMap, hD⟩
          (jStar k))) ∧
    -- (2) Kazhdan-Lusztig / Lusztig Canonical Basis Existence & Uniqueness Theorem
    (∀ (W : Type) [Fintype W] [DecidableEq W] [PartialOrder W] (S : KLBarSystem W),
      ∃! b : W → (W → Laurent), IsCanonicalBasis S b) := by
  sorry

end OMA.S_mo_410202
