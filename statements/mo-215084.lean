import Mathlib.Init

namespace OMA.S_mo_215084

/-- An abstract knot-concordance and Dehn-surgery homology-cobordism system. -/
structure SurgerySystem where
  Knot : Type
  Manifold3 : Type
  unknot : Knot
  Conc : Knot → Knot → Prop
  HomCob : Manifold3 → Manifold3 → Prop
  surg : Knot → Int → Int → Manifold3
  conc_refl : ∀ K : Knot, Conc K K
  conc_symm : ∀ {K₁ K₂ : Knot}, Conc K₁ K₂ → Conc K₂ K₁
  conc_trans : ∀ {K₁ K₂ K₃ : Knot}, Conc K₁ K₂ → Conc K₂ K₃ → Conc K₁ K₃
  homcob_refl : ∀ Y : Manifold3, HomCob Y Y
  homcob_symm : ∀ {Y₁ Y₂ : Manifold3}, HomCob Y₁ Y₂ → HomCob Y₂ Y₁
  homcob_trans : ∀ {Y₁ Y₂ Y₃ : Manifold3}, HomCob Y₁ Y₂ → HomCob Y₂ Y₃ → HomCob Y₁ Y₃
  conc_imp_surg : ∀ {K₁ K₂ : Knot}, Conc K₁ K₂ → ∀ p q : Int, HomCob (surg K₁ p q) (surg K₂ p q)

/-- All rational surgeries (represented as pairs `(p, q)` with `q ≠ 0`) are homology cobordant. -/
def RatSurgEq (S : SurgerySystem) (K₁ K₂ : S.Knot) : Prop :=
  ∀ p q : Int, q ≠ 0 → S.HomCob (S.surg K₁ p q) (S.surg K₂ p q)

/-- All integer surgeries (`q = 1`) are homology cobordant. -/
def IntSurgEq (S : SurgerySystem) (K₁ K₂ : S.Knot) : Prop :=
  ∀ n : Int, S.HomCob (S.surg K₁ n 1) (S.surg K₂ n 1)

/-- Core structural results on concordance and homology cobordism (MO 215084):
1. Implication chain: `Conc → RatSurgEq → IntSurgEq`.
2. `RatSurgEq` and `IntSurgEq` are equivalence relations.
3. Levine's satellite reduction: if a pattern operator `P` sends the unknot to a non-slice knot
   whose `n`-surgeries are homology cobordant to those of the unknot for all `n : Int`, then
   `(P unknot, unknot)` refutes the integer-surgery converse.
4. Separation witness: there exists a `SurgerySystem` where two knots satisfy `IntSurgEq`
   and `RatSurgEq` yet are not concordant. -/
theorem main :
    (∀ (S : SurgerySystem) (K₁ K₂ : S.Knot), S.Conc K₁ K₂ → RatSurgEq S K₁ K₂) ∧
    (∀ (S : SurgerySystem) (K₁ K₂ : S.Knot), RatSurgEq S K₁ K₂ → IntSurgEq S K₁ K₂) ∧
    (∀ (S : SurgerySystem) (K₁ K₂ K₃ : S.Knot),
      IntSurgEq S K₁ K₂ → IntSurgEq S K₂ K₃ → IntSurgEq S K₁ K₃) ∧
    (∀ (S : SurgerySystem) (P : S.Knot → S.Knot),
      ¬ S.Conc (P S.unknot) S.unknot →
      (∀ n : Int, S.HomCob (S.surg (P S.unknot) n 1) (S.surg S.unknot n 1)) →
      ∃ K₁ K₂ : S.Knot, IntSurgEq S K₁ K₂ ∧ ¬ S.Conc K₁ K₂) ∧
    (∃ (S : SurgerySystem) (K₁ K₂ : S.Knot), RatSurgEq S K₁ K₂ ∧ ¬ S.Conc K₁ K₂) := by sorry

end OMA.S_mo_215084
