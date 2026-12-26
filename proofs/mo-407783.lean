import OMAStatements.S_mo_407783

/-!
# Finiteness of mod l K-groups through the Bockstein sequence, and the case of a point

Source: https://mathoverflow.net/questions/407783
Credit: @Kay0k1

K_i(X, Z/l) is a Z/l-module, so finitely generated means finite, and it sits in the universal
coefficient sequence 0 -> K_i(X)/l -> K_i(X, Z/l) -> K_(i-1)(X)[l] -> 0. Proved:
(1) for any short exact sequence of abelian groups 0 -> A -> B -> C -> 0 (f injective,
g surjective, kernel of g equal to the image of f), B is finite iff A and C are finite;
so K_i(X, Z/l) is infinite exactly when K_i(X)/l or the l-torsion of K_(i-1)(X) is infinite;
(2) the input for a point: the multiplicative group of C is l-divisible (so K_1(C)/l = 0)
and has only finitely many elements of order dividing l (so its l-torsion is finite).
Scope and caveat (partial fit): K-theory itself is not formalized, the exact sequence is
taken as input. Whether infinite generation really occurs for i > 0 is not decided here;
it would follow from a variety with infinite l-torsion in K_0 (infinite l-torsion in Chow
groups of complex varieties is reported in the literature), and that is not formalized.
-/

open OMA.S_mo_407783

theorem OMA.solution : type_of% @OMA.S_mo_407783.main := by
  constructor
  · intro A B C _ _ _ f g hf hg hex
    constructor
    · intro hB
      haveI := hB
      exact ⟨Finite.of_injective f hf, Finite.of_surjective g hg⟩
    · rintro ⟨hA, hC⟩
      haveI := hA
      haveI := hC
      choose s hs using hg
      have hk : ∀ b : B, ∃ a : A, f a = b - s (g b) := fun b =>
        (hex _).mp (by rw [map_sub, hs, sub_self])
      choose t ht using hk
      apply Finite.of_injective (fun b : B => ((g b, t b) : C × A))
      intro b b' h
      simp only [Prod.mk.injEq] at h
      have e1 := ht b
      have e2 := ht b'
      rw [h.1, h.2] at e1
      exact sub_left_injective (e1.symm.trans e2)
  · intro l hl
    refine ⟨fun z => IsAlgClosed.exists_pow_nat_eq z hl, ?_⟩
    have hne : (Polynomial.X ^ l - Polynomial.C (1 : ℂ)) ≠ 0 :=
      Polynomial.X_pow_sub_C_ne_zero hl 1
    apply (Polynomial.X ^ l - Polynomial.C (1 : ℂ)).roots.toFinset.finite_toSet.subset
    intro z hz
    have hz' : z ^ l = 1 := hz
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
      Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    rw [hz', sub_self]
