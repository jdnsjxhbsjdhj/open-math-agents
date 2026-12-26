import Mathlib

/-!
# Kähler Small Resolutions of 3-Dimensional ADE / cDV Singularities

Source: https://mathoverflow.net/questions/49146
- Question: "Kähler small resolution of 3-dim ADE singularities"
  In Tristan Hübsch's book on Calabi–Yau manifolds it is stated that 3-dimensional ADE
  singularities admit a crepant resolution, but this resolution need not be Kähler.
  When does a 3-dimensional ADE (compound du Val / $cA_n$) singularity admit a Kähler
  (or projective) small resolution?

Conventions & Scope:
This file formalizes four core algebraic-geometric, convex-analytic, and toric theorems
characterizing when 3-dimensional ADE ($cA_m$) singularities admit projective/Kähler small
resolutions and when small/crepant resolutions fail to be Kähler:
1. **Conifold ($cA_1$ threefold ordinary double point $xy = zw$), Small Projective Resolutions,
   Smooth $\mathcal{O}_{\mathbb{P}^1}(-1)^{\oplus 2}$ Atlas, and the Atiyah Flop**:
   - The two small projective resolutions $\pi_1 : \widetilde{V}_1 \to V$ and
     $\pi_2 : \widetilde{V}_2 \to V$ inside $V \times \mathbb{P}^1$ are bijections away from
     the singular origin $0 \in V$, with codimension-$2$ exceptional fiber $\pi_i^{-1}(0) \simeq \mathbb{P}^1$.
   - $\widetilde{V}_1$ is covered by two affine charts isomorphic to $K^3$ with explicit
     $\mathcal{O}_{\mathbb{P}^1}(-1)^{\oplus 2}$ transition map
     $(y, z, \lambda) \mapsto (\lambda z, \lambda y, \lambda^{-1})$ on $\lambda \ne 0$.
   - The Atiyah flop induces an explicit isomorphism
     $\widetilde{V}_1 \setminus \pi_1^{-1}(0) \simeq \widetilde{V}_2 \setminus \pi_2^{-1}(0)$
     commuting with the projections to $V$.
2. **Small Projective/Kähler Resolutions of General Factorized 3-dim $cA_m$ Singularities
   $xy = \prod_{i=0}^m (z - a_i w)$ (Katz–Pinkham–Reid Construction)**:
   - For any $m \ge 1$ and pairwise distinct $a_0, \dots, a_m \in K$, the iterated blowup
     $\pi : \widetilde{V}_a \to V_a$ inside $V_a \times (\mathbb{P}^1)^m$ is a bijection over
     $V_a \setminus \{0\}$.
   - Its exceptional fiber $\pi^{-1}(0)$ decomposes as an $A_m$ Dynkin chain of $m$ copies of
     $\mathbb{P}^1$: adjacent components meet at a unique point and non-adjacent components are
     disjoint.
3. **Kleiman–Moishezon Kähler Cone Criterion and Algebraic Obstructions**:
   - For a finite family of exceptional curve classes $C_1, \dots, C_m$ in a finite-dimensional
     real homology space $E = \mathbb{R}^d$, there exists a Kähler class $\omega \in E^*$ with
     $\omega(C_i) > 0$ for all $i$ if and only if there is no non-trivial non-negative linear
     relation $\sum_i \lambda_i C_i = 0$ ($\lambda_i \ge 0$, not all zero).
   - Consequently, any flopped-node homological cancellation $C_i + C_j = 0$ (Clemens–Friedman)
     obstructs Kählerity, and no positive multiple of a Kähler class on a small resolution can
     be the pullback of a $\mathbb{Q}$-Cartier divisor from the singular base (the
     non-$\mathbb{Q}$-factoriality obstruction).
4. **Toric Kählerity Dichotomy (Regular vs. Non-Regular Crepant Triangulations)**:
   - Both small triangulations of the $cA_1$ conifold lattice square
     $\mathrm{conv}\{(0,0), (1,0), (1,1), (0,1)\}$ admit strictly convex piecewise-linear Kähler
     support functions (corresponding to the two projective small resolutions).
   - By contrast, the classic 6-vertex pinwheel triangulation of the lattice triangle
     $\mathrm{conv}\{(0,0), (4,0), (0,4)\}$ with interior vertices $(1,1), (2,1), (1,2)$
     partitions the triangle into $7$ positively oriented triangles yet admits NO strictly convex
     piecewise-linear Kähler support function (a non-Kähler crepant toric resolution).
-/

namespace OMA.S_mo_49146

/-! ### Projective line $\mathbb{P}^1(K)$ and homogeneous bilinear equations -/

section Proj1Def

variable (K : Type*) [Field K]

/-- Nonzero pairs in `K × K`. -/
abbrev NonzeroPair := { p : K × K // p.1 ≠ 0 ∨ p.2 ≠ 0 }

/-- Projective equivalence on nonzero pairs: `(u₁, v₁) ~ (u₂, v₂) ↔ u₁ v₂ = v₁ u₂`. -/
def proj1Setoid : Setoid (NonzeroPair K) where
  r p q := p.1.1 * q.1.2 = p.1.2 * q.1.1
  iseqv := {
    refl := fun p => mul_comm p.1.1 p.1.2
    symm := fun {p q} h => by
      calc q.1.1 * p.1.2 = p.1.2 * q.1.1 := mul_comm _ _
        _ = p.1.1 * q.1.2 := h.symm
        _ = q.1.2 * p.1.1 := mul_comm _ _
    trans := fun {p q r} h1 h2 => by
      rcases q.2 with hq1 | hq2
      · apply mul_right_cancel₀ hq1
        calc (p.1.1 * r.1.2) * q.1.1 = p.1.1 * (q.1.1 * r.1.2) := by ring
          _ = p.1.1 * (q.1.2 * r.1.1) := by rw [h2]
          _ = (p.1.1 * q.1.2) * r.1.1 := by ring
          _ = (p.1.2 * q.1.1) * r.1.1 := by rw [h1]
          _ = (p.1.2 * r.1.1) * q.1.1 := by ring
      · apply mul_right_cancel₀ hq2
        calc (p.1.1 * r.1.2) * q.1.2 = (p.1.1 * q.1.2) * r.1.2 := by ring
          _ = (p.1.2 * q.1.1) * r.1.2 := by rw [h1]
          _ = p.1.2 * (q.1.1 * r.1.2) := by ring
          _ = p.1.2 * (q.1.2 * r.1.1) := by rw [h2]
          _ = (p.1.2 * r.1.1) * q.1.2 := by ring
  }

/-- The projective line $\mathbb{P}^1(K)$. -/
def Proj1 := Quotient (proj1Setoid K)

variable {K}

/-- Construct `[u : v] ∈ Proj1 K` from a nonzero pair. -/
def Proj1.mk (u v : K) (h : u ≠ 0 ∨ v ≠ 0) : Proj1 K :=
  Quotient.mk (proj1Setoid K) ⟨(u, v), h⟩

/-- The point `[0 : 1] ∈ Proj1 K`. -/
def Proj1.zeroOne : Proj1 K := Proj1.mk 0 1 (Or.inr one_ne_zero)

/-- The point `[1 : 0] ∈ Proj1 K`. -/
def Proj1.oneZero : Proj1 K := Proj1.mk 1 0 (Or.inl one_ne_zero)

/-- The homogeneous linear equation `a * v = b * u` on `[u : v] ∈ Proj1 K`. -/
def Proj1.satisfiesEq (a b : K) : Proj1 K → Prop :=
  Quotient.lift (fun p : NonzeroPair K => a * p.1.2 = b * p.1.1) <| by
    intro p q hpq
    apply propext
    constructor <;> intro h
    · rcases p.2 with hp1 | hp2
      · apply mul_right_cancel₀ hp1
        calc (a * q.1.2) * p.1.1 = a * (p.1.1 * q.1.2) := by ring
          _ = a * (p.1.2 * q.1.1) := by rw [hpq]
          _ = (a * p.1.2) * q.1.1 := by ring
          _ = (b * p.1.1) * q.1.1 := by rw [h]
          _ = (b * q.1.1) * p.1.1 := by ring
      · apply mul_right_cancel₀ hp2
        calc (a * q.1.2) * p.1.2 = (a * p.1.2) * q.1.2 := by ring
          _ = (b * p.1.1) * q.1.2 := by rw [h]
          _ = b * (p.1.1 * q.1.2) := by ring
          _ = b * (p.1.2 * q.1.1) := by rw [hpq]
          _ = (b * q.1.1) * p.1.2 := by ring
    · rcases q.2 with hq1 | hq2
      · apply mul_right_cancel₀ hq1
        calc (a * p.1.2) * q.1.1 = a * (p.1.2 * q.1.1) := by ring
          _ = a * (p.1.1 * q.1.2) := by rw [← hpq]
          _ = (a * q.1.2) * p.1.1 := by ring
          _ = (b * q.1.1) * p.1.1 := by rw [h]
          _ = (b * p.1.1) * q.1.1 := by ring
      · apply mul_right_cancel₀ hq2
        calc (a * p.1.2) * q.1.2 = (a * q.1.2) * p.1.2 := by ring
          _ = (b * q.1.1) * p.1.2 := by rw [h]
          _ = b * (p.1.2 * q.1.1) := by ring
          _ = b * (p.1.1 * q.1.2) := by rw [← hpq]
          _ = (b * p.1.1) * q.1.2 := by ring

/-- The homogeneous bilinear compatibility equation `u₁ * v₂ = g * v₁ * u₂` on `Proj1 K × Proj1 K`. -/
def Proj1.compatEq (g : K) : Proj1 K → Proj1 K → Prop :=
  Quotient.lift₂ (fun p q : NonzeroPair K => p.1.1 * q.1.2 = g * p.1.2 * q.1.1) <| by
    intro p₁ q₁ p₂ q₂ hp hq
    have step1 : p₁.1.1 * q₁.1.2 = g * p₁.1.2 * q₁.1.1 ↔ p₂.1.1 * q₁.1.2 = g * p₂.1.2 * q₁.1.1 := by
      constructor <;> intro h
      · rcases p₁.2 with h1 | h2
        · apply mul_right_cancel₀ h1
          calc (p₂.1.1 * q₁.1.2) * p₁.1.1 = p₂.1.1 * (p₁.1.1 * q₁.1.2) := by ring
            _ = p₂.1.1 * (g * p₁.1.2 * q₁.1.1) := by rw [h]
            _ = g * (p₁.1.2 * p₂.1.1) * q₁.1.1 := by ring
            _ = g * (p₁.1.1 * p₂.1.2) * q₁.1.1 := by rw [← hp]
            _ = (g * p₂.1.2 * q₁.1.1) * p₁.1.1 := by ring
        · apply mul_right_cancel₀ h2
          calc (p₂.1.1 * q₁.1.2) * p₁.1.2 = (p₁.1.2 * p₂.1.1) * q₁.1.2 := by ring
            _ = (p₁.1.1 * p₂.1.2) * q₁.1.2 := by rw [← hp]
            _ = p₂.1.2 * (p₁.1.1 * q₁.1.2) := by ring
            _ = p₂.1.2 * (g * p₁.1.2 * q₁.1.1) := by rw [h]
            _ = (g * p₂.1.2 * q₁.1.1) * p₁.1.2 := by ring
      · rcases p₂.2 with h1 | h2
        · apply mul_right_cancel₀ h1
          calc (p₁.1.1 * q₁.1.2) * p₂.1.1 = p₁.1.1 * (p₂.1.1 * q₁.1.2) := by ring
            _ = p₁.1.1 * (g * p₂.1.2 * q₁.1.1) := by rw [h]
            _ = g * (p₁.1.1 * p₂.1.2) * q₁.1.1 := by ring
            _ = g * (p₁.1.2 * p₂.1.1) * q₁.1.1 := by rw [hp]
            _ = (g * p₁.1.2 * q₁.1.1) * p₂.1.1 := by ring
        · apply mul_right_cancel₀ h2
          calc (p₁.1.1 * q₁.1.2) * p₂.1.2 = (p₁.1.1 * p₂.1.2) * q₁.1.2 := by ring
            _ = (p₁.1.2 * p₂.1.1) * q₁.1.2 := by rw [hp]
            _ = p₁.1.2 * (p₂.1.1 * q₁.1.2) := by ring
            _ = p₁.1.2 * (g * p₂.1.2 * q₁.1.1) := by rw [h]
            _ = (g * p₁.1.2 * q₁.1.1) * p₂.1.2 := by ring
    have step2 : p₂.1.1 * q₁.1.2 = g * p₂.1.2 * q₁.1.1 ↔ p₂.1.1 * q₂.1.2 = g * p₂.1.2 * q₂.1.1 := by
      constructor <;> intro h
      · rcases q₁.2 with h1 | h2
        · apply mul_right_cancel₀ h1
          calc (p₂.1.1 * q₂.1.2) * q₁.1.1 = p₂.1.1 * (q₁.1.1 * q₂.1.2) := by ring
            _ = p₂.1.1 * (q₁.1.2 * q₂.1.1) := by rw [hq]
            _ = (p₂.1.1 * q₁.1.2) * q₂.1.1 := by ring
            _ = (g * p₂.1.2 * q₁.1.1) * q₂.1.1 := by rw [h]
            _ = (g * p₂.1.2 * q₂.1.1) * q₁.1.1 := by ring
        · apply mul_right_cancel₀ h2
          calc (p₂.1.1 * q₂.1.2) * q₁.1.2 = (p₂.1.1 * q₁.1.2) * q₂.1.2 := by ring
            _ = (g * p₂.1.2 * q₁.1.1) * q₂.1.2 := by rw [h]
            _ = g * p₂.1.2 * (q₁.1.1 * q₂.1.2) := by ring
            _ = g * p₂.1.2 * (q₁.1.2 * q₂.1.1) := by rw [hq]
            _ = (g * p₂.1.2 * q₂.1.1) * q₁.1.2 := by ring
      · rcases q₂.2 with h1 | h2
        · apply mul_right_cancel₀ h1
          calc (p₂.1.1 * q₁.1.2) * q₂.1.1 = p₂.1.1 * (q₁.1.2 * q₂.1.1) := by ring
            _ = p₂.1.1 * (q₁.1.1 * q₂.1.2) := by rw [← hq]
            _ = (p₂.1.1 * q₂.1.2) * q₁.1.1 := by ring
            _ = (g * p₂.1.2 * q₂.1.1) * q₁.1.1 := by rw [h]
            _ = (g * p₂.1.2 * q₁.1.1) * q₂.1.1 := by ring
        · apply mul_right_cancel₀ h2
          calc (p₂.1.1 * q₁.1.2) * q₂.1.2 = (p₂.1.1 * q₂.1.2) * q₁.1.2 := by ring
            _ = (g * p₂.1.2 * q₂.1.1) * q₁.1.2 := by rw [h]
            _ = g * p₂.1.2 * (q₁.1.2 * q₂.1.1) := by ring
            _ = g * p₂.1.2 * (q₁.1.1 * q₂.1.2) := by rw [← hq]
            _ = (g * p₂.1.2 * q₁.1.1) * q₂.1.2 := by ring
    exact propext (step1.trans step2)

end Proj1Def

/-! ### Pillar 1: Conifold ($cA_1$) Small Resolutions, Smooth Atlas, and Atiyah Flop -/

section Pillar1Def

variable (K : Type*) [Field K]

/-- The 3-dimensional $cA_1$ conifold singularity $V = \{(x,y,z,w) \in K^4 \mid xy = zw\}$. -/
def Conifold := { p : K × K × K × K // p.1 * p.2.1 = p.2.2.1 * p.2.2.2 }

/-- The singular origin $(0,0,0,0)$ of the conifold. -/
def Conifold.origin : Conifold K := ⟨(0, 0, 0, 0), by simp⟩

/-- First small projective resolution $\widetilde{V}_1 \subset V \times \mathbb{P}^1$:
    $x v = z u$ and $w v = y u$. -/
def ConifoldRes1 :=
  { q : Conifold K × Proj1 K //
      q.2.satisfiesEq q.1.1.1 q.1.1.2.2.1 ∧
      q.2.satisfiesEq q.1.1.2.2.2 q.1.1.2.1 }

/-- Second small projective resolution $\widetilde{V}_2 \subset V \times \mathbb{P}^1$:
    $x t = w s$ and $z t = y s$. -/
def ConifoldRes2 :=
  { q : Conifold K × Proj1 K //
      q.2.satisfiesEq q.1.1.1 q.1.1.2.2.2 ∧
      q.2.satisfiesEq q.1.1.2.2.1 q.1.1.2.1 }

/-- First affine chart $U_0 \cong K^3 \hookrightarrow \widetilde{V}_1$:
    $(y, z, \lambda) \mapsto ((\lambda z, y, z, \lambda y), [\lambda : 1])$. -/
def conifoldChart0 (c : K × K × K) : ConifoldRes1 K :=
  ⟨(⟨(c.2.2 * c.2.1, c.1, c.2.1, c.2.2 * c.1), by ring⟩,
    Proj1.mk c.2.2 1 (Or.inr one_ne_zero)),
   ⟨by change (c.2.2 * c.2.1) * 1 = c.2.1 * c.2.2; ring,
    by change (c.2.2 * c.1) * 1 = c.1 * c.2.2; ring⟩⟩

/-- Second affine chart $U_1 \cong K^3 \hookrightarrow \widetilde{V}_1$:
    $(x, w, \mu) \mapsto ((x, \mu w, \mu x, w), [1 : \mu])$. -/
def conifoldChart1 (c : K × K × K) : ConifoldRes1 K :=
  ⟨(⟨(c.1, c.2.2 * c.2.1, c.2.2 * c.1, c.2.1), by ring⟩,
    Proj1.mk 1 c.2.2 (Or.inl one_ne_zero)),
   ⟨by change c.1 * c.2.2 = (c.2.2 * c.1) * 1; ring,
    by change c.2.1 * c.2.2 = (c.2.2 * c.2.1) * 1; ring⟩⟩

end Pillar1Def

/-! ### Pillar 2: Factorized 3-dim $cA_m$ Singularity and Its Small Projective Resolution -/

section Pillar2Def

variable {K : Type*} [Field K]

/-- Linear branch factor $g_i(z, w) = z - a_i w$. -/
def branchFactor {m : ℕ} (a : Fin (m + 1) → K) (i : Fin (m + 1)) (z w : K) : K :=
  z - a i * w

/-- Prefix product $P_k(z, w) = \prod_{i \le k} (z - a_i w)$. -/
def prefixProd {m : ℕ} (a : Fin (m + 1) → K) (k : Fin m) (z w : K) : K :=
  ∏ i : Fin (m + 1), if i.val ≤ k.val then branchFactor a i z w else 1

/-- Suffix product $Q_k(z, w) = \prod_{i > k} (z - a_i w)$. -/
def suffixProd {m : ℕ} (a : Fin (m + 1) → K) (k : Fin m) (z w : K) : K :=
  ∏ i : Fin (m + 1), if k.val < i.val then branchFactor a i z w else 1

/-- The 3-dimensional $cA_m$ singularity $V_a = \{(x, y, z, w) \mid xy = \prod_{i=0}^m (z - a_i w)\}$. -/
def cASing {m : ℕ} (a : Fin (m + 1) → K) :=
  { p : K × K × K × K // p.1 * p.2.1 = ∏ i : Fin (m + 1), branchFactor a i p.2.2.1 p.2.2.2 }

/-- The singular origin $(0,0,0,0) \in V_a$ (for $m \ge 0$, since $m + 1 \ge 1$). -/
def cASing.origin {m : ℕ} (a : Fin (m + 1) → K) : cASing a :=
  ⟨(0, 0, 0, 0), by
    have h0 : branchFactor a ⟨0, Nat.zero_lt_succ m⟩ 0 0 = 0 := by simp [branchFactor]
    have hprod : (∏ i : Fin (m + 1), branchFactor a i 0 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨0, Nat.zero_lt_succ m⟩) h0
    simp [hprod]⟩

/-- The small projective resolution $\widetilde{V}_a \subset V_a \times (\mathbb{P}^1)^m$ of $V_a$. -/
def cASmallRes {m : ℕ} (a : Fin (m + 1) → K) :=
  { q : cASing a × (Fin m → Proj1 K) //
      (∀ k : Fin m, (q.2 k).satisfiesEq q.1.1.1 (prefixProd a k q.1.1.2.2.1 q.1.1.2.2.2)) ∧
      (∀ k : Fin m, (q.2 k).satisfiesEq (suffixProd a k q.1.1.2.2.1 q.1.1.2.2.2) q.1.1.2.1) ∧
      (∀ (k : Fin m) (hk : k.val + 1 < m),
        Proj1.compatEq (branchFactor a ⟨k.val + 1, by omega⟩ q.1.1.2.2.1 q.1.1.2.2.2)
          (q.2 k) (q.2 ⟨k.val + 1, hk⟩)) }

/-- The $r$-th rational curve component $C_r \subset (\mathbb{P}^1)^m$ in the $A_m$ Dynkin chain. -/
def dynkinComponent (K : Type*) [Field K] (m : ℕ) (r : Fin m) : Set (Fin m → Proj1 K) :=
  { ξ | (∀ k : Fin m, k.val < r.val → ξ k = Proj1.zeroOne) ∧
        (∀ k : Fin m, r.val < k.val → ξ k = Proj1.oneZero) }

/-- The exceptional fiber of `cASmallRes a` over the origin, projected to `(Fin m → Proj1 K)`. -/
def cAExcFiber {m : ℕ} (a : Fin (m + 1) → K) : Set (Fin m → Proj1 K) :=
  { ξ | ∃ q : cASmallRes a, q.1.1 = cASing.origin a ∧ q.1.2 = ξ }

end Pillar2Def

/-! ### Pillar 3: Kleiman–Moishezon Kähler Cone Criterion & Obstructions -/

section Pillar3Def

/-- Existence of a Kähler / ample linear functional positive on every exceptional curve class. -/
def HasKahlerClass {d m : ℕ} (C : Fin m → (Fin d → ℝ)) : Prop :=
  ∃ ω : (Fin d → ℝ) →ₗ[ℝ] ℝ, ∀ i : Fin m, 0 < ω (C i)

/-- Existence of a non-trivial non-negative homological relation among exceptional curve classes. -/
def HasNonnegCurveRelation {d m : ℕ} (C : Fin m → (Fin d → ℝ)) : Prop :=
  ∃ lam : Fin m → ℝ, (∀ i, 0 ≤ lam i) ∧ (∃ i, 0 < lam i) ∧ (∑ i : Fin m, lam i • C i = 0)

end Pillar3Def

/-! ### Pillar 4: Toric Kählerity Criterion (Conifold Square vs. 6-Vertex Pinwheel) -/

section Pillar4Def

/-- Twice the signed area of the 2D triangle `(p, q, r)`. -/
def det2 (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- Strict convexity of a piecewise-linear support function across an interior edge `(p, q)`
    separating opposite vertices `r` and `s` (i.e., strict positivity of the toric intersection
    number $D_\psi \cdot C_{pq} > 0$ for every affine wall relation). -/
def WallConvex (p q r s : ℝ × ℝ) (ψp ψq ψr ψs : ℝ) : Prop :=
  ∀ (ar as_ bp bq : ℝ),
    0 < ar → 0 < as_ →
    ar + as_ = bp + bq →
    ar * r.1 + as_ * s.1 = bp * p.1 + bq * q.1 →
    ar * r.2 + as_ * s.2 = bp * p.2 + bq * q.2 →
    0 < ar * ψr + as_ * ψs - bp * ψp - bq * ψq

/-- Vertices of the $cA_1$ conifold lattice square: `(0,0), (1,0), (1,1), (0,1)`. -/
def conifoldSquareV : Fin 4 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (0, 1)

/-- Vertices of the 6-point pinwheel triangulation of `conv{(0,0),(4,0),(0,4)}`:
    outer triangle `A=(0,0), B=(4,0), C=(0,4)` and inner triangle `p₁=(1,1), p₂=(2,1), p₃=(1,2)`. -/
def pinwheelV : Fin 6 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (4, 0)
  | 2 => (0, 4)
  | 3 => (1, 1)
  | 4 => (2, 1)
  | 5 => (1, 2)

/-- The 7 triangles of the 6-vertex pinwheel triangulation. -/
def pinwheelTris : Fin 7 → Fin 6 × Fin 6 × Fin 6
  | 0 => (3, 4, 5)
  | 1 => (0, 1, 3)
  | 2 => (1, 4, 3)
  | 3 => (1, 2, 4)
  | 4 => (2, 5, 4)
  | 5 => (2, 0, 5)
  | 6 => (0, 3, 5)

end Pillar4Def

/-! ### Main Theorem -/

theorem main :
    -- Pillar 1: Conifold (cA₁) small resolutions, O(-1)⊕O(-1) smooth atlas, and Atiyah flop
    (∀ (K : Type) [Field K],
      (∀ p : Conifold K, p ≠ Conifold.origin K →
        (∃! ξ : Proj1 K, ∃ q : ConifoldRes1 K, q.1 = (p, ξ)) ∧
        (∃! ξ : Proj1 K, ∃ q : ConifoldRes2 K, q.1 = (p, ξ))) ∧
      (∀ ξ : Proj1 K,
        (∃ q : ConifoldRes1 K, q.1 = (Conifold.origin K, ξ)) ∧
        (∃ q : ConifoldRes2 K, q.1 = (Conifold.origin K, ξ))) ∧
      (Function.Injective (conifoldChart0 K) ∧
       Function.Injective (conifoldChart1 K) ∧
       (∀ q : ConifoldRes1 K,
          (∃ c : K × K × K, conifoldChart0 K c = q) ∨
          (∃ c : K × K × K, conifoldChart1 K c = q)) ∧
       (∀ y z lam : K, lam ≠ 0 →
          conifoldChart0 K (y, z, lam) = conifoldChart1 K (lam * z, lam * y, lam⁻¹))) ∧
      (∃ (f : { q : ConifoldRes1 K // q.1.1 ≠ Conifold.origin K } →
              { q : ConifoldRes2 K // q.1.1 ≠ Conifold.origin K }),
        Function.Bijective f ∧ ∀ q, (f q).1.1.1 = q.1.1.1)) ∧
    -- Pillar 2: General factorized 3-dim cA_m small resolution and A_m Dynkin chain exceptional fiber
    (∀ (K : Type) [Field K] (m : ℕ) (hm : 1 ≤ m) (a : Fin (m + 1) → K),
      Function.Injective a →
      (∀ p : cASing a, p ≠ cASing.origin a →
        ∃! ξ : Fin m → Proj1 K, ∃ q : cASmallRes a, q.1 = (p, ξ)) ∧
      (cAExcFiber a = ⋃ r : Fin m, dynkinComponent K m r) ∧
      (∀ r : Fin m, ∃ e : Proj1 K → dynkinComponent K m r, Function.Bijective e) ∧
      (∀ r s : Fin m, r.val + 1 = s.val →
        ∃! ξ : Fin m → Proj1 K, ξ ∈ dynkinComponent K m r ∩ dynkinComponent K m s) ∧
      (∀ r s : Fin m, r.val + 1 < s.val →
        dynkinComponent K m r ∩ dynkinComponent K m s = ∅)) ∧
    -- Pillar 3: Kleiman–Moishezon Kähler cone criterion and algebraic obstructions
    (∀ (d m : ℕ) (C : Fin m → (Fin d → ℝ)),
      (HasKahlerClass C ↔ ¬ HasNonnegCurveRelation C) ∧
      ((∃ i j : Fin m, C i + C j = 0) → ¬ HasKahlerClass C) ∧
      (∀ (k : ℕ) (push : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ)),
        (∃ i : Fin m, push (C i) = 0) →
        ∀ ω : (Fin d → ℝ) →ₗ[ℝ] ℝ, (∀ i : Fin m, 0 < ω (C i)) →
          ¬ ∃ (q : ℝ) (L : (Fin k → ℝ) →ₗ[ℝ] ℝ), 0 < q ∧ q • ω = L.comp push)) ∧
    -- Pillar 4: Toric Kählerity dichotomy (conifold square vs. non-regular 6-vertex pinwheel)
    ((0 < det2 (conifoldSquareV 0) (conifoldSquareV 1) (conifoldSquareV 2) ∧
      0 < det2 (conifoldSquareV 0) (conifoldSquareV 2) (conifoldSquareV 3) ∧
      (∃ ψ : Fin 4 → ℝ,
        WallConvex (conifoldSquareV 0) (conifoldSquareV 2)
          (conifoldSquareV 1) (conifoldSquareV 3) (ψ 0) (ψ 2) (ψ 1) (ψ 3)) ∧
      (∃ ψ : Fin 4 → ℝ,
        WallConvex (conifoldSquareV 1) (conifoldSquareV 3)
          (conifoldSquareV 0) (conifoldSquareV 2) (ψ 1) (ψ 3) (ψ 0) (ψ 2))) ∧
     ((∀ t : Fin 7,
        let tri := pinwheelTris t
        0 < det2 (pinwheelV tri.1) (pinwheelV tri.2.1) (pinwheelV tri.2.2)) ∧
      (∑ t : Fin 7,
        let tri := pinwheelTris t
        det2 (pinwheelV tri.1) (pinwheelV tri.2.1) (pinwheelV tri.2.2)) =
        det2 (pinwheelV 0) (pinwheelV 1) (pinwheelV 2) ∧
      ¬ ∃ ψ : Fin 6 → ℝ,
          WallConvex (pinwheelV 1) (pinwheelV 3) (pinwheelV 0) (pinwheelV 4)
            (ψ 1) (ψ 3) (ψ 0) (ψ 4) ∧
          WallConvex (pinwheelV 2) (pinwheelV 4) (pinwheelV 1) (pinwheelV 5)
            (ψ 2) (ψ 4) (ψ 1) (ψ 5) ∧
          WallConvex (pinwheelV 0) (pinwheelV 5) (pinwheelV 2) (pinwheelV 3)
            (ψ 0) (ψ 5) (ψ 2) (ψ 3))) := by
  sorry

end OMA.S_mo_49146
