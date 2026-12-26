import Mathlib

/-!
# Simultaneous resolution of a family of surfaces with a node after a double base change

Source: https://mathoverflow.net/questions/255850

Local form of Atiyah's theorem quoted in the post. The family V → B is C³ → C, (x, y, z) ↦ xy + z², whose fibre over 0
has an ordinary double point and whose other fibres are smooth. The base change is the double cover s ↦ t = s². The
pulled back family W is the threefold xy = (s - z)(s + z), singular at the origin, and R is the subset of W × P¹ of
the points with a line [v_0 : v_1] such that x v_1 = (s - z) v_0 and (s + z) v_1 = y v_0.

* R is covered by two open charts with coordinates in C³, with polynomial formulas for the map to W and holomorphic
  transition map, and the parameter s is a coordinate function in both. So R is smooth and R → B' is a submersion.
* R → W is proper and surjective, injective away from the origin, and the fibre over the origin is all of P¹.
* For s ≠ 0 the fibre of R over s is homeomorphic to the fibre of V over s². For s = 0 the singular fibre is
  replaced by its resolution, with transition map (a, y) ↦ (1/a, -a² y), the one of the cotangent bundle of P¹.

Global families over a curve are not formalized: this is the statement near one node.
-/

namespace OMA.S_mo_255850

abbrev C3 := ℂ × ℂ × ℂ

abbrev P1 := Projectivization ℂ (Fin 2 → ℂ)

/-- The quotient topology of the projective line. -/
noncomputable instance : TopologicalSpace P1 :=
  TopologicalSpace.coinduced (fun v : {v : Fin 2 → ℂ // v ≠ 0} => Projectivization.mk ℂ v.1 v.2) inferInstance

def fam (p : C3) : ℂ := p.1 * p.2.1 + p.2.2 ^ 2

/-- The family pulled back by `s ↦ s²`. -/
abbrev W := {q : C3 × ℂ // fam q.1 = q.2 ^ 2}

/-- The simultaneous resolution. -/
abbrev R := {r : (C3 × ℂ) × P1 // fam r.1.1 = r.1.2 ^ 2 ∧ ∀ (v : Fin 2 → ℂ) (hv : v ≠ 0),
  Projectivization.mk ℂ v hv = r.2 → r.1.1.1 * v 1 = (r.1.2 - r.1.1.2.2) * v 0 ∧
    (r.1.2 + r.1.1.2.2) * v 1 = r.1.1.2.1 * v 0}

def toW (r : R) : W := ⟨r.1.1, r.2.1⟩

theorem main :
    (∀ p : C3, fderiv ℂ fam p = 0 ↔ p = 0) ∧
    (∃ φ ψ : ℂ × ℂ × ℂ → R, Topology.IsOpenEmbedding φ ∧ Topology.IsOpenEmbedding ψ ∧
      Set.range φ ∪ Set.range ψ = Set.univ ∧
      (∀ a y s, (toW (φ (a, y, s))).1 = ((a * (2 * s - a * y), y, a * y - s), s)) ∧
      (∀ b x s, (toW (ψ (b, x, s))).1 = ((x, b * (2 * s - b * x), s - b * x), s)) ∧
      (∀ a y s, a ≠ 0 → φ (a, y, s) = ψ (a⁻¹, a * (2 * s - a * y), s)) ∧
      (∀ q q', φ q = ψ q' → q.1 ≠ 0)) ∧
    (IsProperMap toW ∧ Function.Surjective toW ∧
      (∀ r r', toW r = toW r' → (toW r).1.1 ≠ 0 → r = r') ∧
      ∀ l : P1, ∃ r : R, r.1 = ((0, 0), l)) ∧
    (∀ s : ℂ, s ≠ 0 → ∃ h : {r : R // r.1.1.2 = s} ≃ₜ {p : C3 // fam p = s ^ 2}, ∀ r, (h r).1 = r.1.1.1.1) := by
  sorry

end OMA.S_mo_255850
