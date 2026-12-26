import Mathlib

/-!
# Iterated specialization of sheaves

Source: https://mathoverflow.net/questions/396055

For submanifolds N ⊂ M of X the question asks when specialization along N agrees with specialization along M
followed by specialization along N, where N sits in the zero section of the normal bundle of M.

Setting (real, as in Kashiwara and Schapira): X = ℝ × ℝ with coordinates (x, y), M = (x = 0), N = the origin.
Both normal bundles are X itself, and the two deformation maps are (x, y, t) ↦ (t x, y) and
(x, y, t) ↦ (t x, t y). The specialization of a sheaf F is ν(F) = i^* j_* p^* F, where j is the inclusion of
t > 0 and i that of t = 0, built from the pullback and pushforward functors of sheaves on topological spaces.

main: for all sheaves F and global sections s, s', the locus where the germs of ν(s) and ν(s') differ is the
normal cone of the locus where the germs of s and s' differ. So the normal cones C_N(D) and C_N(C_M(D)) of
every such locus D have to agree if ν_N(F) and ν_N(ν_M(F)) are to be identified compatibly with sections.
This fails in general: there is a sheaf F, the constant sheaf with fibre Bool on a parabola tangent to M, for
which ν_N(F) and ν_N(ν_M(F)) are not isomorphic by any map.
-/

namespace OMA.S_mo_396055

open CategoryTheory TopCat TopologicalSpace Opposite

/-- The plane X, also used for the total spaces of the two normal bundles. -/
abbrev P : TopCat.{0} := TopCat.of (ℝ × ℝ)

/-- The total space of the deformation to the normal bundle. -/
abbrev Def : TopCat.{0} := TopCat.of ((ℝ × ℝ) × ℝ)

/-- The part t > 0 of the deformation. -/
abbrev Pos : TopCat.{0} := TopCat.of {q : (ℝ × ℝ) × ℝ // 0 < q.2}

/-- The inclusion of the part t > 0. -/
def j : Pos ⟶ Def := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion of the normal bundle as the fibre t = 0. -/
def i : P ⟶ Def := TopCat.ofHom ⟨fun v => (v, 0), by fun_prop⟩

/-- The deformation map for the line M = (x = 0). -/
def pM : Pos ⟶ P := TopCat.ofHom ⟨fun q => (q.1.2 * q.1.1.1, q.1.1.2), by fun_prop⟩

/-- The deformation map for the origin N. -/
def pN : Pos ⟶ P := TopCat.ofHom ⟨fun q => (q.1.2 * q.1.1.1, q.1.2 * q.1.1.2), by fun_prop⟩

/-- Specialization i^* j_* p^* attached to a deformation map p. -/
noncomputable def ν (p : Pos ⟶ P) : P.Sheaf (Type) ⥤ P.Sheaf (Type) :=
  Sheaf.pullback (Type) p ⋙ Sheaf.pushforward (Type) j ⋙ Sheaf.pullback (Type) i

/-- Global sections. -/
abbrev Γ {X : TopCat.{0}} (F : X.Sheaf (Type)) : Type := F.obj.obj (op ⊤)

/-- Pullback of a global section. -/
noncomputable def pull {X Y : TopCat.{0}} (f : X ⟶ Y) (F : Y.Sheaf (Type)) (s : Γ F) :
    Γ ((Sheaf.pullback (Type) f).obj F) :=
  ((Sheaf.pullbackPushforwardAdjunction (Type) f).unit.app F).hom.app (op ⊤) s

/-- Specialization of a global section. -/
noncomputable def νΓ (p : Pos ⟶ P) (F : P.Sheaf (Type)) (s : Γ F) : Γ ((ν p).obj F) :=
  pull i ((Sheaf.pushforward (Type) j).obj ((Sheaf.pullback (Type) p).obj F)) (pull p F s)

/-- The locus where two global sections have different germs. -/
def differ {X : TopCat.{0}} (F : X.Sheaf (Type)) (s s' : Γ F) : Set X :=
  {x | F.presheaf.germ ⊤ x trivial s ≠ F.presheaf.germ ⊤ x trivial s'}

/-- The normal cone of a subset, for the deformation map p. -/
def cone (p : Pos ⟶ P) (D : Set P) : Set P := {v | i v ∈ closure (j '' (p ⁻¹' D))}

theorem main :
    (∀ (p : Pos ⟶ P) (F : P.Sheaf (Type)) (s s' : Γ F),
      differ ((ν p).obj F) (νΓ p F s) (νΓ p F s') = cone p (differ F s s')) ∧
    ∃ F : P.Sheaf (Type), IsEmpty ((ν pN).obj F ≅ (ν pN).obj ((ν pM).obj F)) := by
  sorry

end OMA.S_mo_396055
