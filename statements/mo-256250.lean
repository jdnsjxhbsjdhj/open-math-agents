import Mathlib

/-!
# Numerical motives, semisimplicity and the standard conjectures D and C

Source: https://mathoverflow.net/questions/256250

The post lists what is missing in each construction of pure motives. For numerical and homological motives it says: numerical motives are
abelian semisimple, conjecture D (homological = numerical equivalence) is needed to compare them with Weil cohomologies, and conjecture C
(Kuenneth projectors) is needed for the Tannakian structure. The theorem proves the linear algebra behind these claims, at the level of
endomorphism algebras. A is an F-algebra of even self-correspondences acting on E-valued cohomology V + W with supertraces in F.
1. The quotient of A by numerical equivalence is finite dimensional and semisimple (Jannsen), without any conjecture.
2. If the projector onto even cohomology is in A (sign conjecture, the weak form of C) and F has characteristic 0, then A is semisimple if and only if
   homological and numerical equivalence agree on A. So D is exactly what homological motives are missing.
3. The sign projector cannot be dropped in 2.
4. D is not automatic: there is such an algebra A with the sign projector for which numerical equivalence is strictly coarser and A is not semisimple.
-/

namespace OMA.S_mo_256250

/-- Pairs of an endomorphism of the even cohomology V and an endomorphism of the odd cohomology W of a smooth projective variety. An
algebra of self-correspondences modulo homological equivalence is a subalgebra of it. -/
abbrev EvenEnd (E V W : Type) [Field E] [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W] : Type :=
  Module.End E V × Module.End E W

section
variable {F E V W : Type} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
  [AddCommGroup W] [Module E W] [Module F W] [IsScalarTower F E W]

/-- The supertrace. By the Lefschetz trace formula it computes the intersection numbers of correspondences. -/
noncomputable def str (a : EvenEnd E V W) : E := LinearMap.trace E V a.1 - LinearMap.trace E W a.2

/-- The correspondences in A that are numerically equivalent to zero: those a with str (a b) = 0 for every b in A. -/
noncomputable def numIdeal (A : Subalgebra F (EvenEnd E V W)) : Ideal A where
  carrier := {a | ∀ b : A, str (a.1 * b.1) = 0}
  zero_mem' := fun b => by simp [str]
  add_mem' := fun {x y} hx hy b => by
    have h1 := hx b
    have h2 := hy b
    simp only [str, Prod.fst_mul, Prod.snd_mul] at h1 h2
    simp only [str, Subalgebra.coe_add, add_mul, Prod.fst_add, Prod.snd_add, map_add, Prod.fst_mul, Prod.snd_mul]
    linear_combination h1 + h2
  smul_mem' := fun c x hx b => by
    have h := hx (b * c)
    simp only [str, Subalgebra.coe_mul, Prod.fst_mul, Prod.snd_mul] at h
    simp only [str, smul_eq_mul, Subalgebra.coe_mul, Prod.fst_mul, Prod.snd_mul]
    rw [mul_assoc, LinearMap.trace_mul_comm, mul_assoc c.1.2, LinearMap.trace_mul_comm E c.1.2, mul_assoc, mul_assoc]
    exact h

instance (A : Subalgebra F (EvenEnd E V W)) : (numIdeal A).IsTwoSided where
  mul_mem_of_left := fun {a} c ha b => by
    have h := ha (c * b)
    rw [Subalgebra.coe_mul, ← mul_assoc] at h
    exact h

end

theorem main :
    (∀ (F E V W : Type) [Field F] [Field E] [Algebra F E]
      [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V] [FiniteDimensional E V]
      [AddCommGroup W] [Module E W] [Module F W] [IsScalarTower F E W] [FiniteDimensional E W]
      (A : Subalgebra F (EvenEnd E V W)), (∀ a ∈ A, str a ∈ Set.range (algebraMap F E)) →
        (Module.Finite F (A ⧸ numIdeal A) ∧ IsSemisimpleRing (A ⧸ numIdeal A)) ∧
        (CharZero F → ((1, 0) : EvenEnd E V W) ∈ A → (IsSemisimpleRing A ↔ numIdeal A = ⊥))) ∧
    (∀ (F : Type) [Field F], ∃ A : Subalgebra F (EvenEnd F F F),
      (∀ a ∈ A, str a ∈ Set.range (algebraMap F F)) ∧ IsSemisimpleRing A ∧ numIdeal A = ⊤) ∧
    (∀ (F : Type) [Field F], ∃ A : Subalgebra F (EvenEnd F (F × F) F), Module.Finite F A ∧
      (∀ a ∈ A, str a ∈ Set.range (algebraMap F F)) ∧ ((1, 0) : EvenEnd F (F × F) F) ∈ A ∧ numIdeal A ≠ ⊥ ∧ ¬ IsSemisimpleRing A) := by
  sorry

end OMA.S_mo_256250
