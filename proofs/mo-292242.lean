import OMAStatements.S_mo_292242

/-!
# Generalized eigenspace equals eigenspace: the semisimplicity criterion

Source: https://mathoverflow.net/questions/292242
Credit: @Kay0k1

The post asks whether the implication from the Tate conjecture to the semisimplicity of
the Galois action, proved by Moonen in characteristic zero, is known in positive
characteristic. In the finite field setting the relevant statement (often called S) is
that for N = Frobenius - 1 on cohomology the generalized eigenspace for eigenvalue 1 equals
the eigenspace, and the classical argument of Tate and Milne deriving it from the Tate
conjecture runs through the following linear algebra, which is what main proves for an
arbitrary endomorphism N of a vector space: (1) ker N and im N meet trivially if and only
if ker N^2 = ker N; (2) in finite dimension, ker N^2 = ker N forces the space to split as
ker N direct sum im N, so N acts semisimply at the eigenvalue 0. In the application the
trivial intersection of ker N and im N comes from the nondegeneracy of the pairing between
Tate classes supplied by the Tate conjecture together with numerical versus homological
equivalence.
Scope: this linear algebra step only. Cycle class maps, l-adic cohomology, the Tate
conjecture and the full semisimplicity of the Galois representation are not formalized,
and the characteristic p question is not decided. Weak fit, flagged.
-/

open OMA.S_mo_292242

theorem OMA.solution : type_of% @OMA.S_mo_292242.main := by
  intro K V _ _ _ f
  have A : LinearMap.ker f ⊓ LinearMap.range f = ⊥ ↔
      LinearMap.ker (f * f) = LinearMap.ker f := by
    constructor
    · intro h
      ext x
      constructor
      · intro hx
        have hx' : f (f x) = 0 := LinearMap.mem_ker.1 hx
        have hm : f x ∈ LinearMap.ker f ⊓ LinearMap.range f :=
          ⟨LinearMap.mem_ker.2 hx', LinearMap.mem_range_self f x⟩
        rw [h] at hm
        exact LinearMap.mem_ker.2 ((Submodule.mem_bot K).1 hm)
      · intro hx
        have hx' : f x = 0 := LinearMap.mem_ker.1 hx
        refine LinearMap.mem_ker.2 ?_
        show f (f x) = 0
        rw [hx', map_zero]
    · intro h
      rw [eq_bot_iff]
      rintro y ⟨hy, x, rfl⟩
      have hx : x ∈ LinearMap.ker (f * f) := LinearMap.mem_ker.2 (LinearMap.mem_ker.1 hy)
      rw [h] at hx
      exact (Submodule.mem_bot K).2 (LinearMap.mem_ker.1 hx)
  refine ⟨A, fun hfd h => ?_⟩
  have hd : Disjoint (LinearMap.ker f) (LinearMap.range f) := disjoint_iff.2 (A.2 h)
  refine ⟨hd, codisjoint_iff.2 (Submodule.eq_top_of_disjoint _ _ ?_ hd)⟩
  rw [add_comm]
  exact f.finrank_range_add_finrank_ker.ge
