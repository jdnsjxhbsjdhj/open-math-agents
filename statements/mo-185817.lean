import Mathlib

/-!
# The braiding hidden in the complement of the diagonal

Source: https://mathoverflow.net/questions/185817
Credit: @Kay0k1

The post asks for a precise comparison between chiral (factorization) categories on the
complex line and E_2 (braided monoidal) categories, and why the construction of Mirkovic-Vilonen
and Richarz (external product on the complement of the diagonal in X x X, then a specialization
to the diagonal) yields a braided monoidal structure. The topological input of every such
construction is the ordered configuration space of two points, i.e. the complement of the
diagonal, which is the space of binary operations of the E_2 (little disks) operad.

main states, with Conf2 the complement of the diagonal in C x C and ConfR the same over R:
1. the coordinate swap on Conf2 is homotopic to the identity (explicit homotopy: rotate the two
   points by a half turn around their midpoint); this homotopy is the braiding;
2. the full turn loop rot (both points rotate once around their midpoint) is the half turn
   followed by the swapped half turn: rot (s + 1/2) is the swap of rot s;
3. the full turn loop is not null homotopic in Conf2: the square of the braiding is not trivial,
   so the structure is braided and not symmetric (lifted through the exponential covering);
4. over R the swap is not homotopic to the identity: E_1 binary operations admit no
   commutativity homotopy at all.
-/

namespace OMA.S_mo_185817

/-- Ordered configuration space of two points of the complex line. -/
abbrev Conf2 := {p : ℂ × ℂ // p.1 ≠ p.2}

/-- Ordered configuration space of two points of the real line. -/
abbrev ConfR := {p : ℝ × ℝ // p.1 ≠ p.2}

/-- The coordinate swap on Conf2. -/
def swapC : C(Conf2, Conf2) :=
  ⟨fun p => ⟨(p.1.2, p.1.1), p.2.symm⟩,
    (continuous_subtype_val.snd.prodMk continuous_subtype_val.fst).subtype_mk _⟩

/-- The coordinate swap on ConfR. -/
def swapR : C(ConfR, ConfR) :=
  ⟨fun p => ⟨(p.1.2, p.1.1), p.2.symm⟩,
    (continuous_subtype_val.snd.prodMk continuous_subtype_val.fst).subtype_mk _⟩

/-- Two points rotating around their midpoint 1/2; at time s they have turned by 2 pi s. -/
noncomputable def rot (s : ℝ) : ℂ × ℂ :=
  (1 / 2 - Complex.exp (2 * Real.pi * Complex.I * s) / 2,
    1 / 2 + Complex.exp (2 * Real.pi * Complex.I * s) / 2)

/-- The base configuration (0, 1). -/
def base : Conf2 := ⟨(0, 1), by norm_num⟩

/-- The full turn loop at the base configuration. -/
noncomputable def fullTwist : Path base base where
  toFun t := ⟨rot t, by
    intro h
    have h2 : Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) = 0 := by
      simp only [rot] at h
      linear_combination -h
    exact Complex.exp_ne_zero _ h2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold rot
    fun_prop
  source' := by
    apply Subtype.ext
    simp [rot, base]
    norm_num
  target' := by
    apply Subtype.ext
    simp [rot, base]
    norm_num

theorem main :
    ContinuousMap.Homotopic swapC (ContinuousMap.id Conf2) ∧
      (∀ s : ℝ, rot (s + 1 / 2) = ((rot s).2, (rot s).1)) ∧
      ¬ fullTwist.Homotopic (Path.refl base) ∧
      ¬ ContinuousMap.Homotopic swapR (ContinuousMap.id ConfR) := by
  sorry

end OMA.S_mo_185817
