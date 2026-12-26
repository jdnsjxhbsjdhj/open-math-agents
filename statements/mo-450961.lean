import Mathlib

namespace OMA.S_mo_450961

/-!
# Donaldson's (2+1)D TQFT: Lagrangian relation composition, Mayer-Vietoris kernel, and Plucker sign

Source: https://mathoverflow.net/q/450961 (question body summarizes Donaldson's (2+1)D TQFT
assigning Lambda^* H_1(F) to closed oriented surfaces and |ker i_*| to cobordisms W with
i_* : H_1(dW) -> H_1(W) surjective, and asks how functoriality
F_{DA}(W') o F_{DA}(W) = F_{DA}(W U_{F_1} W') holds).

Formalized here are the exact algebraic and homological foundations of functoriality:
(1) exact dimension of the surface state space Lambda^* H_1(F_g): dim(Lambda^*(R^{2g})) = 4^g
    (i.e. 2^{2g}) and multiplicativity 2^{a + b} = 2^a * 2^b under disjoint union;
(2) exact linear-relation composition category law: for submodules K <= V_0 x V_1 and
    K' <= V_1 x V_2, the composite K' o K = {(v_0, v_2) | exists v_1, (v_0, v_1) in K and
    (v_1, v_2) in K'} is a submodule of V_0 x V_2, composition is associative, and the
    diagonal Delta_V = {(v, v)} (cylinder F x [0, 1]) is the two-sided identity;
(3) exact Mayer-Vietoris gluing identity for ker(i_*): given boundary maps
    i_0 : V_0 -> A, i_1 : V_1 -> A, j_1 : V_1 -> B, j_2 : V_2 -> B with
    K = {(v_0, v_1) | i_0 v_0 = i_1 v_1} and K' = {(v_1, v_2) | j_1 v_1 = j_2 v_2},
    the glued map d : V_0 x V_2 -> (A x B) / {(i_1 v_1, j_1 v_1) | v_1 in V_1}
    sending (v_0, v_2) to [(i_0 v_0, j_2 v_2)] satisfies ker d = K' o K identically;
(4) exact Plucker sign ambiguity: any unimodular change of Z-basis P in GL_k(Z) has
    det P in {1, -1} (so the top exterior product defining |ker i_*| is well-defined up to sign).

Not formalized: the exterior-algebra convolution formula identifying the linear map
induced by |K' o K| with the composition of the maps induced by |K| and |K'| (including
excess-intersection vanishing when K and K' are not transverse).

Credit: @yhay81
-/

def relComp {V0 V1 V2 : Type} [AddCommGroup V0] [Module ℝ V0] [AddCommGroup V1] [Module ℝ V1]
    [AddCommGroup V2] [Module ℝ V2]
    (K : Submodule ℝ (V0 × V1)) (K' : Submodule ℝ (V1 × V2)) : Submodule ℝ (V0 × V2) where
  carrier := {p | ∃ v1 : V1, (p.1, v1) ∈ K ∧ (v1, p.2) ∈ K'}
  add_mem' := by
    rintro ⟨a0, a2⟩ ⟨b0, b2⟩ ⟨a1, ha1, ha2⟩ ⟨b1, hb1, hb2⟩
    exact ⟨a1 + b1, K.add_mem ha1 hb1, K'.add_mem ha2 hb2⟩
  zero_mem' := ⟨0, K.zero_mem, K'.zero_mem⟩
  smul_mem' := by
    rintro r ⟨a0, a2⟩ ⟨a1, ha1, ha2⟩
    exact ⟨r • a1, K.smul_mem r ha1, K'.smul_mem r ha2⟩

theorem main : (∀ g a b : ℕ, (2 : ℕ) ^ (2 * g) = 4 ^ g ∧ (2 : ℕ) ^ (a + b) = 2 ^ a * 2 ^ b) ∧ (∀ (V0 V1 V2 V3 : Type) [AddCommGroup V0] [Module ℝ V0] [AddCommGroup V1] [Module ℝ V1] [AddCommGroup V2] [Module ℝ V2] [AddCommGroup V3] [Module ℝ V3] (K1 : Submodule ℝ (V0 × V1)) (K2 : Submodule ℝ (V1 × V2)) (K3 : Submodule ℝ (V2 × V3)), relComp (relComp K1 K2) K3 = relComp K1 (relComp K2 K3) ∧ relComp (LinearMap.id : V0 →ₗ[ℝ] V0).graph K1 = K1 ∧ relComp K1 (LinearMap.id : V1 →ₗ[ℝ] V1).graph = K1) ∧ (∀ (V0 V1 V2 A B : Type) [AddCommGroup V0] [Module ℝ V0] [AddCommGroup V1] [Module ℝ V1] [AddCommGroup V2] [Module ℝ V2] [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B] (i0 : V0 →ₗ[ℝ] A) (i1 : V1 →ₗ[ℝ] A) (j1 : V1 →ₗ[ℝ] B) (j2 : V2 →ₗ[ℝ] B), let K : Submodule ℝ (V0 × V1) := LinearMap.ker (i0.comp (LinearMap.fst ℝ V0 V1) - i1.comp (LinearMap.snd ℝ V0 V1)); let K' : Submodule ℝ (V1 × V2) := LinearMap.ker (j1.comp (LinearMap.fst ℝ V1 V2) - j2.comp (LinearMap.snd ℝ V1 V2)); let glueSub : Submodule ℝ (A × B) := LinearMap.range (i1.prod j1); let glueMap : (V0 × V2) →ₗ[ℝ] ((A × B) ⧸ glueSub) := glueSub.mkQ.comp (i0.prodMap j2); LinearMap.ker glueMap = relComp K K') ∧ (∀ (k : ℕ) (P : Matrix (Fin k) (Fin k) ℤ), IsUnit P.det → P.det = 1 ∨ P.det = -1) := by sorry

end OMA.S_mo_450961
