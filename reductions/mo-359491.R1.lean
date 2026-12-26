import OMAStatements.S_mo_359491
import Mathlib

/-!
Elimination of finite generation for MathOverflow 359491 via sparse-support wreath products.

We reduce the existence of a finitely generated amenable group satisfying a law that is not
uniformly amenable to `H1`, the exact same question without the finite-generation hypothesis.
`H2` passes from any such group to a countable subgroup whose commutator subgroup is not
uniformly amenable (via downward closure and Keller's extension theorem for uniform amenability).
`H3` embeds the commutator subgroup of any countable amenable group `C` satisfying a law into
a 2-generated amenable subgroup `G = <f0, t> <= C Wr Z` whose base generator `f0` is supported
on powers of 2, lifting the law of `C` to `w([x1, y1], ..., [xn, yn]) = 1`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_359491_R1
open OMA.S_mo_359491

/-- Existence of an amenable group (not necessarily finitely generated) that satisfies a
nontrivial law and is not uniformly amenable. -/
def H1 : Prop :=
  ∃ (L : Type) (_ : Group L),
    Folner L ∧ ¬ UniformlyAmenable L ∧ SatisfiesLaw L

/-- Downward countable and commutator reduction: every amenable group satisfying a law that is
not uniformly amenable yields a countable amenable group satisfying a law whose commutator
subgroup is not uniformly amenable. -/
def H2 : Prop :=
  ∀ (L : Type) [Group L],
    Folner L → ¬ UniformlyAmenable L → SatisfiesLaw L →
    ∃ (C : Type) (_ : Group C),
      Countable C ∧ Folner C ∧ ¬ UniformlyAmenable ↥(commutator C) ∧ SatisfiesLaw C

/-- Sparse wreath embedding: every countable amenable group satisfying a law whose commutator
subgroup is not uniformly amenable yields a finitely generated amenable group satisfying a law
that is not uniformly amenable. -/
def H3 : Prop :=
  ∀ (C : Type) [Group C],
    Countable C → Folner C → ¬ UniformlyAmenable ↥(commutator C) → SatisfiesLaw C →
    ∃ (G : Type) (_ : Group G),
      Group.FG G ∧ Folner G ∧ ¬ UniformlyAmenable G ∧ SatisfiesLaw G

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_359491.main := by
  rintro ⟨L, hGL, hFL, hUAL, hSL⟩ h2 h3
  obtain ⟨C, hGC, hCnt, hFC, hUAC, hSC⟩ := @h2 L hGL hFL hUAL hSL
  exact @h3 C hGC hCnt hFC hUAC hSC

end OMA.R_mo_359491_R1
