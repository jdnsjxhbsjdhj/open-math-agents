import OMAStatements.S_mo_271788

open OMA.S_mo_271788
open OMA.S_mo_271788.HigherSignatureSystem

theorem OMA.solution : type_of% @OMA.S_mo_271788.main := by
  have splitSig (S : HigherSignatureSystem) (k : Nat) (M : S.Manifold)
      (f : S.RefMap (k + 1) M) (x : TorusCohom (k + 1)) :
      S.higherSig M f x =
        S.higherSig M (S.proj f) (evenPart x) +
        S.higherSig (S.cutManifold f) (S.cutMap f) (oddPart x) := by
    unfold higherSig
    simp only [sumOverSubsets, evenPart, oddPart,
      S.basis_even_proj, S.basis_odd_cut]
  refine ⟨splitSig, ?_, ?_⟩
  · intro S k
    induction k with
    | zero =>
      intro M f x y c
      unfold higherSig
      simp only [sumOverSubsets, Int.add_mul,
        Int.mul_assoc, and_self]
    | succ k ih =>
      intro M f x y c
      obtain ⟨he, ce⟩ := ih M (S.proj f) (evenPart x) (evenPart y) c
      obtain ⟨ho, co⟩ := ih (S.cutManifold f) (S.cutMap f) (oddPart x) (oddPart y) c
      constructor
      · refine (splitSig S k M f (fun I => x I + y I)).trans ?_
        refine (congrArg₂ (· + ·) he ho).trans ?_
        rw [splitSig S k M f x, splitSig S k M f y]
        omega
      · refine (splitSig S k M f (fun I => c * x I)).trans ?_
        refine (congrArg₂ (· + ·) ce co).trans ?_
        rw [splitSig S k M f x, Int.mul_add]
  · intro S k
    induction k with
    | zero =>
      intro M M' h f x
      unfold higherSig
      simp only [sumOverSubsets,
        S.basis_zero_eq_signature, S.signature_homotopy_invariant h]
    | succ k ih =>
      intro M M' h f x
      obtain ⟨hN, hcut⟩ := S.codim1_splitting h f
      rw [splitSig, splitSig S k M f, S.proj_naturality h f, hcut,
        ih M M' h, ih _ _ hN]
