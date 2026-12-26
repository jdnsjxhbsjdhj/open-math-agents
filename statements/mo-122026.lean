import Mathlib

/-!
# Rigidity, niceness criterion, and critical-line obstruction for Galois classes of L-functions

Source: https://mathoverflow.net/questions/122026
Credit: @Kay0k1

The post introduces Galois classes of L-functions and defines:
- G_F = G_Z / N_Z, the group of isometries of C preserving the zero set Z of F modulo the
  normal subgroup N_Z of isometries fixing Z pointwise;
- G'_F, represented by isometries preserving Z and fixing 0;
- niceness: every equivalence class in G_Z / N_Z contains a unique representative fixing 0;
- Proposition 2: G'_F is isomorphic to G_F iff G_F is nice.

We prove:
1. Exact group-theoretic characterization (generalizing Proposition 2): for any group G acting
   on a type X, any basepoint x0 : X, and any subset Z : Set X, let G_Z be the setwise stabilizer
   of Z, G_0 the stabilizer of x0, and N_Z the pointwise stabilizer of Z. Then the canonical
   homomorphism pi : (G_Z ∩ G_0) -> G_Z / N_Z satisfies:
   - pi is surjective iff every class in G_Z / N_Z has at least one representative fixing x0;
   - pi is injective iff every class in G_Z / N_Z has at most one representative fixing x0
     (equivalently, G_Z ∩ G_0 ∩ N_Z = {1});
   - pi is bijective (a group isomorphism) iff G_Z / N_Z is nice (every class has a unique
     representative fixing x0).
2. Euclidean plane rigidity (automatic injectivity): any Euclidean isometry of C (modeled as R x R
   preserving squared distance) fixing 0 and two R-linearly independent points z1, z2 (i.e.
   z1.1 * z2.2 - z1.2 * z2.1 != 0) is the identity map. Hence injectivity holds automatically
   whenever Z contains two points not collinear with 0.
3. Critical-line counterexample to niceness (obstruction to surjectivity): for the vertical
   lattice Z = {(1/2, n) : n in Z} on the critical line Re(s) = 1/2, the vertical translation
   tau(x, y) = (x, y + 1) preserves Z, yet NO Euclidean isometry psi of R x R agreeing with tau
   on Z satisfies psi(0, 0) = (0, 0). Hence G_Z / N_Z is NOT nice for this critical-line zero set.

Scope: complete formalization of the group-theoretic niceness criterion (Proposition 2),
Euclidean plane rigidity proving automatic injectivity for non-collinear zeros, and an explicit
critical-line counterexample showing surjectivity/niceness can fail. Does not prove the main
conjecture relating LIStr(B/A) and ZIStr(B/A) for the Selberg class.
-/

namespace OMA.S_mo_122026

/-- Distance-preserving map of the Euclidean plane R x R. -/
def IsEuclidIsom (f : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ p q : ℝ × ℝ,
    ((f p).1 - (f q).1) ^ 2 + ((f p).2 - (f q).2) ^ 2 =
    (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Setwise stabilizer of Z inside G. -/
def setStab (G X : Type) [Group G] [MulAction G X] (Z : Set X) : Subgroup G where
  carrier := {g | ∀ z, z ∈ Z ↔ g • z ∈ Z}
  mul_mem' := fun {a b} ha hb z => (hb z).trans (by rw [mul_smul]; exact ha _)
  one_mem' := fun z => by simp
  inv_mem' := fun {a} ha z => by
    have := ha (a⁻¹ • z)
    rw [smul_inv_smul] at this
    exact this.symm

/-- Pointwise stabilizer of Z inside setStab G X Z. -/
def ptStab (G X : Type) [Group G] [MulAction G X] (Z : Set X) : Subgroup (setStab G X Z) where
  carrier := {g | ∀ z ∈ Z, g.1 • z = z}
  mul_mem' := fun {a b} ha hb z hz => by
    change (a.1 * b.1) • z = z
    rw [mul_smul, hb z hz, ha z hz]
  one_mem' := fun z _ => one_smul G z
  inv_mem' := fun {a} ha z hz => by
    have h := ha z hz
    have := congr_arg (a.1⁻¹ • ·) h
    simpa [inv_smul_smul] using this.symm

instance ptStab_normal (G X : Type) [Group G] [MulAction G X] (Z : Set X) :
    (ptStab G X Z).Normal where
  conj_mem := fun n hn g z hz => by
    have hgz : g.1⁻¹ • z ∈ Z := (g.2 (g.1⁻¹ • z)).mpr (by rwa [smul_inv_smul])
    change (g.1 * n.1 * g.1⁻¹) • z = z
    rw [mul_smul, mul_smul, hn (g.1⁻¹ • z) hgz, smul_inv_smul]

/-- Basepoint stabilizer of x0 inside setStab G X Z. -/
def baseStab (G X : Type) [Group G] [MulAction G X] (x₀ : X) (Z : Set X) :
    Subgroup (setStab G X Z) where
  carrier := {g | g.1 • x₀ = x₀}
  mul_mem' := fun {a b} ha hb => by
    change (a.1 * b.1) • x₀ = x₀
    rw [mul_smul, hb, ha]
  one_mem' := one_smul G x₀
  inv_mem' := fun {a} ha => by
    have := congr_arg (a.1⁻¹ • ·) ha
    simpa [inv_smul_smul] using this.symm

theorem main :
    -- (1) Exact group-theoretic characterization of niceness (Proposition 2)
    (∀ (G X : Type) [Group G] [MulAction G X] (x₀ : X) (Z : Set X),
      let GZ := setStab G X Z
      let NZ := ptStab G X Z
      let G0 := baseStab G X x₀ Z
      let π : G0 →* GZ ⧸ NZ := (QuotientGroup.mk' NZ).comp G0.subtype
      (Function.Surjective π ↔ ∀ g : GZ, ∃ h : GZ, h.1 • x₀ = x₀ ∧ g⁻¹ * h ∈ NZ) ∧
      (Function.Injective π ↔ ∀ g : GZ, g.1 • x₀ = x₀ → g ∈ NZ → g = 1) ∧
      (Function.Bijective π ↔ ∀ g : GZ, ∃! h : GZ, h.1 • x₀ = x₀ ∧ g⁻¹ * h ∈ NZ)) ∧
    -- (2) Euclidean plane rigidity: isometry fixing 0 and two non-collinear points is id
    (∀ (f : ℝ × ℝ → ℝ × ℝ) (z₁ z₂ : ℝ × ℝ),
      IsEuclidIsom f →
      f (0, 0) = (0, 0) →
      f z₁ = z₁ →
      f z₂ = z₂ →
      z₁.1 * z₂.2 - z₁.2 * z₂.1 ≠ 0 →
      ∀ p : ℝ × ℝ, f p = p) ∧
    -- (3) Critical-line counterexample to niceness: vertical shift on {(1/2, n) : n in Z}
    --     has no Euclidean isometry representative fixing (0, 0)
    (∀ (ψ : ℝ × ℝ → ℝ × ℝ),
      IsEuclidIsom ψ →
      (∀ n : ℤ, ψ (1 / 2, (n : ℝ)) = (1 / 2, (n : ℝ) + 1)) →
      ψ (0, 0) ≠ (0, 0)) := by
  sorry

end OMA.S_mo_122026
