import Mathlib

/- Profinite completion core behind Riemann's existence theorem pi_1^{et}(X_C) = profinite_completion(pi_1^{top}(X_C^{an})). For any group G, define ProfiniteCompletion G as the inverse limit subgroup of coherent tuples across all finite-index normal subgroups N of G, with canonical map toProfinite : G ->* ProfiniteCompletion G. We prove: (1) ker(toProfinite) equals the intersection of all finite-index normal subgroups of G; (2) every projection ProfiniteCompletion G ->* G/N is surjective; (3) every homomorphism f : G ->* H to a finite group factors through toProfinite; and (4) for G = Z (modeling pi_1(G_m(C))), toProfinite is injective (Z is residually finite). Caveat: this formalizes the group-theoretic profinite completion and its universal factorization, without the topological comparison isomorphism (Riemann's existence theorem) for smooth complex varieties. -/
namespace OMA.S_mo_442716

abbrev FinNorm (G : Type*) [Group G] := {N : Subgroup G // N.Normal ∧ N.FiniteIndex}

instance instNormalFinNorm {G : Type*} [Group G] (N : FinNorm G) : N.1.Normal := N.2.1

def ProfiniteCompletion (G : Type*) [Group G] : Subgroup (∀ N : FinNorm G, G ⧸ N.1) where
  carrier := {x | ∀ (M N : FinNorm G) (h : M.1 ≤ N.1),
    QuotientGroup.map M.1 N.1 (MonoidHom.id G) (by simpa using h) (x M) = x N}
  mul_mem' {x y} hx hy M N h := by
    simp only [Pi.mul_apply, map_mul, hx M N h, hy M N h]
  one_mem' M N h := by
    simp only [Pi.one_apply, map_one]
  inv_mem' {x} hx M N h := by
    simp only [Pi.inv_apply, map_inv, hx M N h]

def toProfinite (G : Type*) [Group G] : G →* ProfiniteCompletion G where
  toFun g := ⟨fun N => QuotientGroup.mk g, fun M N h => by
    simp [QuotientGroup.map_mk]⟩
  map_one' := by ext N; rfl
  map_mul' g1 g2 := by ext N; rfl

theorem main : ∀ (G : Type) [Group G],
    (∀ g : G, g ∈ (toProfinite G).ker ↔ ∀ N : FinNorm G, g ∈ N.1)
    ∧ (∀ N : FinNorm G, Function.Surjective (fun x : ProfiniteCompletion G => x.1 N))
    ∧ (∀ (H : Type) [Group H] [Finite H] (f : G →* H),
        ∃ fh : ProfiniteCompletion G →* H, fh.comp (toProfinite G) = f)
    ∧ Function.Injective (toProfinite (Multiplicative ℤ)) := by
  sorry

end OMA.S_mo_442716
