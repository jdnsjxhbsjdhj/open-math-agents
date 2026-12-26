import Mathlib

/- Excision long exact sequence, Euler characteristic additivity, and Five-Lemma
specialization isomorphism for compactified smooth schemes (mo-306553).
When comparing the etale cohomology of a non-projective smooth scheme X over
Z[1/N] with its singular cohomology via a smooth compactification
X = Xbar \ D (with D a smooth divisor / closed complement), the specialization
morphism sp induces a morphism of excision long exact sequences:
  ... -> H^{i-1}_c(D) -> H^i_c(X) -> H^i_c(Xbar) -> H^i_c(D) -> H^{i+1}_c(X) -> ...
We prove:
1. (Five-Lemma specialization) Given any morphism of long exact sequences
   (indexed by Z) between abelian groups (A_i, B_i, C_i) and (A'_i, B'_i, C'_i)
   representing (H^i_c(X), H^i_c(Xbar), H^i_c(D)), if the specialization maps
   spB_i : B_i -> B'_i and spC_i : C_i -> C'_i are bijective (isomorphisms) for
   all i in Z, then spA_i : A_i -> A'_i is bijective (an isomorphism) for all i.
2. (Euler characteristic additivity) For a bounded long exact sequence of
   finite-dimensional vector spaces over a field k,
     0 -> A_0 -> B_0 -> C_0 -> A_1 -> B_1 -> C_1 -> ... -> A_m -> B_m -> C_m -> 0,
   the alternating sum of dimensions vanishes:
     sum_{i=0}^m (-1)^i * (dim A_i - dim B_i + dim C_i) = 0,
   i.e., chi(A) = chi(B) - chi(C).
Does not formalize the etale site, Nagata compactification, smooth base change,
or Artin's comparison theorem. -/
namespace OMA.S_mo_306553

/-- A long exact sequence of abelian groups indexed by Z:
... -> C_{i-1} --d--> A_i --f--> B_i --g--> C_i --d--> A_{i+1} -> ... -/
structure LongExactSeq (A B C : ℤ → Type*)
    [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (C i)] where
  f : ∀ i, A i →+ B i
  g : ∀ i, B i →+ C i
  d : ∀ i, C i →+ A (i + 1)
  exact_B : ∀ i, Function.Exact (f i) (g i)
  exact_C : ∀ i, Function.Exact (g i) (d i)
  exact_A : ∀ i, Function.Exact (d i) (f (i + 1))

/-- A morphism between two long exact sequences (modeling specialization). -/
structure LESMorphism
    {A B C A' B' C' : ℤ → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (C i)]
    [∀ i, AddCommGroup (A' i)] [∀ i, AddCommGroup (B' i)] [∀ i, AddCommGroup (C' i)]
    (L : LongExactSeq A B C) (L' : LongExactSeq A' B' C') where
  mA : ∀ i, A i →+ A' i
  mB : ∀ i, B i →+ B' i
  mC : ∀ i, C i →+ C' i
  comm_f : ∀ i a, mB i (L.f i a) = L'.f i (mA i a)
  comm_g : ∀ i b, mC i (L.g i b) = L'.g i (mB i b)
  comm_d : ∀ i c, mA (i + 1) (L.d i c) = L'.d i (mC i c)

theorem main :
    (∀ {A B C A' B' C' : ℤ → Type*}
      [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (C i)]
      [∀ i, AddCommGroup (A' i)] [∀ i, AddCommGroup (B' i)] [∀ i, AddCommGroup (C' i)]
      {L : LongExactSeq A B C} {L' : LongExactSeq A' B' C'}
      (φ : LESMorphism L L'),
      (∀ i, Function.Bijective (φ.mB i)) →
      (∀ i, Function.Bijective (φ.mC i)) →
      ∀ i, Function.Bijective (φ.mA i)) ∧
    (∀ (k : Type*) [Field k] (n : ℕ)
      (V : ℕ → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
      [∀ i, Module.Finite k (V i)]
      (δ : ∀ i, V i →ₗ[k] V (i + 1)),
      Function.Injective (δ 0) →
      (∀ i, i < n → Function.Exact (δ i) (δ (i + 1))) →
      Function.Surjective (δ n) →
      ∑ i ∈ Finset.range (n + 2), (-1 : ℤ) ^ i * (Module.finrank k (V i) : ℤ) = 0) := by
  sorry

end OMA.S_mo_306553
