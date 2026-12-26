import Mathlib

/-!
# The spherical unitary dual of SL(3,R) as a space over the plane of the two Casimirs

Source: https://mathoverflow.net/questions/515373
Credit: @Kay0k1

The post asks for the unitary dual of G = PSL(3,R) = SL(3,R) as a topological space, as a space over the plane by the two Casimirs, and
as a stratified space.  main answers these questions for the spherical part of the dual, that is, for the irreducible unitary
representations with a nonzero vector fixed by SO(3).

Dictionary.  A spherical irreducible representation is determined by its infinitesimal character, an unordered triple of complex
numbers lam_1, lam_2, lam_3 with sum 0.  We write lam = i z.  The list of the unitary ones is classical (Vakhutinski, Speh, Vogan):
* z real: the spherical tempered representations, induced from unitary characters of the Borel subgroup;
* z = (x + i s, x - i s, -2 x) with x real and 0 < s < 1/2: the spherical complementary series;
* the same with s = 1/2: the degenerate series, induced from unitary characters of a maximal parabolic subgroup;
* z = (i, -i, 0), so that lam is the half sum of the positive roots: the trivial representation.
On the spherical dual the topology of Fell is the topology of the parameters lam, that is, a quotient topology.

The Casimirs are given by p = z_1 z_2 + z_1 z_3 + z_2 z_3 and q = - z_1 z_2 z_3.  In terms of lam, the sum of the lam_j^2 is 2 p, so the
quadratic Casimir is 2 p - 2 up to normalization, and the product of the lam_j is i q.
-/

namespace OMA.S_mo_515373

open Complex Topology

/-- The parameters of the spherical tempered representations. -/
def IsTempered (z : Fin 3 → ℂ) : Prop := z 0 + z 1 + z 2 = 0 ∧ ∀ j, (z j).im = 0

/-- The parameters x + i s, x - i s, - 2 x, in some order. -/
def IsPair (s : ℝ) (z : Fin 3 → ℂ) : Prop :=
  ∃ (x : ℝ) (σ : Equiv.Perm (Fin 3)), z ∘ σ = ![x + s * I, x - s * I, -2 * x]

/-- The parameters of the spherical complementary series. -/
def IsComplementary (z : Fin 3 → ℂ) : Prop := ∃ s : ℝ, 0 < s ∧ s < 1 / 2 ∧ IsPair s z

/-- The parameters of the degenerate series. -/
def IsDegenerate (z : Fin 3 → ℂ) : Prop := IsPair (1 / 2) z

/-- The parameter of the trivial representation. -/
def IsTrivial (z : Fin 3 → ℂ) : Prop := ∃ σ : Equiv.Perm (Fin 3), z ∘ σ = ![I, -I, 0]

/-- The ordered parameters of the spherical irreducible unitary representations. -/
def Params : Set (Fin 3 → ℂ) := {z | IsTempered z ∨ IsComplementary z ∨ IsDegenerate z ∨ IsTrivial z}

/-- Two ordered parameters give the same representation if they differ by an element of the Weyl group. -/
def weyl : Setoid Params where
  r z w := ∃ σ : Equiv.Perm (Fin 3), z.1 = w.1 ∘ σ
  iseqv := {
    refl := fun z => ⟨1, rfl⟩
    symm := fun {z w} ⟨σ, h⟩ => ⟨σ⁻¹, by rw [h]; funext j; simp⟩
    trans := fun {z w u} ⟨σ, h⟩ ⟨τ, h'⟩ => ⟨σ.trans τ, by rw [h, h']; rfl⟩ }

/-- The spherical unitary dual, with the quotient topology. -/
def SphericalDual : Type := Quotient weyl

instance : TopologicalSpace SphericalDual := inferInstanceAs (TopologicalSpace (Quotient weyl))

/-- The two Casimirs of an ordered parameter. -/
noncomputable def casimirs (z : Fin 3 → ℂ) : ℝ × ℝ :=
  ((z 0 * z 1 + z 0 * z 2 + z 1 * z 2).re, (-(z 0 * z 1 * z 2)).re)

/-- The points of the dual whose parameters satisfy a condition. -/
def stratum (P : (Fin 3 → ℂ) → Prop) : Set SphericalDual := {π | ∃ z : Params, P z.1 ∧ Quotient.mk weyl z = π}

theorem main :
    -- the Casimirs define a map from the spherical dual to the plane
    ∃ cas : SphericalDual → ℝ × ℝ, (∀ z : Params, cas (Quotient.mk weyl z) = casimirs z.1) ∧
    -- on parameters the Casimirs are real, so taking real parts loses nothing
    (∀ z ∈ Params, z 0 * z 1 + z 0 * z 2 + z 1 * z 2 = ((casimirs z).1 : ℂ) ∧ -(z 0 * z 1 * z 2) = ((casimirs z).2 : ℂ)) ∧
    -- this map is a homeomorphism onto a closed subset of the plane, given by one inequality
    IsClosedEmbedding cas ∧
    Set.range cas = {c | 27 * c.2 ^ 2 ≤ (1 - 4 * c.1) * (1 - c.1) ^ 2} ∧
    -- the strata over the plane
    stratum IsTempered = cas ⁻¹' {c | 4 * c.1 ^ 3 + 27 * c.2 ^ 2 ≤ 0} ∧
    stratum IsComplementary = cas ⁻¹' {c | 0 < 4 * c.1 ^ 3 + 27 * c.2 ^ 2 ∧ 27 * c.2 ^ 2 < (1 - 4 * c.1) * (1 - c.1) ^ 2} ∧
    stratum IsDegenerate = cas ⁻¹' {c | c.1 ≤ 1 / 4 ∧ 27 * c.2 ^ 2 = (1 - 4 * c.1) * (1 - c.1) ^ 2} ∧
    stratum IsTrivial = cas ⁻¹' {(1, 0)} ∧
    -- which strata are open and which are closed
    (IsClosed (stratum IsTempered) ∧ ¬ IsOpen (stratum IsTempered)) ∧
    (IsOpen (stratum IsComplementary) ∧ ¬ IsClosed (stratum IsComplementary)) ∧
    (IsClosed (stratum IsDegenerate) ∧ ¬ IsOpen (stratum IsDegenerate)) ∧
    -- the trivial representation is an isolated point
    (∃ π, stratum IsTrivial = {π}) ∧ IsClosed (stratum IsTrivial) ∧ IsOpen (stratum IsTrivial) := by
  sorry

end OMA.S_mo_515373
