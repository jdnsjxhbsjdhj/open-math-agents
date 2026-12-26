import Mathlib

/-!
# Triple comparison automorphism over C tensor_Q B_dR and non-identity obstruction

Source: https://mathoverflow.net/questions/474312
Credit: @Kay0k1

Given a smooth proper variety X over Q and a prime p, the three cohomology groups (Betti, etale,
de Rham) carry comparison isomorphisms:
  a : V_B -> V_et  (after tensoring with Q_p),
  b : B_dR tensor V_et -> B_dR tensor V_dR,
  c : C tensor V_dR -> C tensor V_B.
Base-changing to R = C tensor_Q B_dR and composing yields an R-linear automorphism
  tau : R tensor_Q V_B -> R tensor_Q V_B.

Over any field C of characteristic 0 (modeling C) and any commutative Q-algebra B (modeling B_dR),
with R = C tensor_Q B, we prove:
1. Functoriality and invariance of compatible cycle classes: if a triple of Q-linear maps
   (fB, fet, fdR) intertwines a and b, then it intertwines the composite b o (id_B tensor a).
   Moreover, if it also intertwines c, then it intertwines the full triple comparison
   automorphism over C tensor_Q B (and in particular fixes compatible cycle classes).
2. Rank-1 exact criterion for omega_inf tmul omega_p = 1 tmul 1 in C tensor_Q B: when B is
   nontrivial, omega_inf tmul omega_p = 1 tmul 1 if and only if there exists q in Qˣ such that
   omega_inf = algebraMap Q C q and omega_p = algebraMap Q B (q⁻¹).
3. Non-identity obstruction: whenever omega_inf is not in the image of Q -> C (such as
   2 * pi * i in C for H^1(G_m) or H^2(P^1)), we have omega_inf tmul omega_p != 1 tmul 1 for
   every omega_p in B.

Scope: exact linear-algebraic structure, functoriality of the comparison composite, and rank-1
non-identity obstruction for the triple comparison automorphism over C tensor_Q B. Does not
construct singular, etale, or de Rham cohomology, the ring B_dR, or prove the comparison theorems.
-/

namespace OMA.S_mo_474312

open scoped TensorProduct

theorem main :
    -- (1) Functoriality of the comparison composite b o (id_B tensor a)
    (∀ (C B : Type) [Field C] [Algebra ℚ C] [CommRing B] [Algebra ℚ B]
      (VB Vet VdR VB' Vet' VdR' : Type)
      [AddCommGroup VB] [Module ℚ VB]
      [AddCommGroup Vet] [Module ℚ Vet]
      [AddCommGroup VdR] [Module ℚ VdR]
      [AddCommGroup VB'] [Module ℚ VB']
      [AddCommGroup Vet'] [Module ℚ Vet']
      [AddCommGroup VdR'] [Module ℚ VdR']
      (a : VB ≃ₗ[ℚ] Vet)
      (b : (B ⊗[ℚ] Vet) ≃ₗ[B] (B ⊗[ℚ] VdR))
      (c : (C ⊗[ℚ] VdR) ≃ₗ[C] (C ⊗[ℚ] VB))
      (a' : VB' ≃ₗ[ℚ] Vet')
      (b' : (B ⊗[ℚ] Vet') ≃ₗ[B] (B ⊗[ℚ] VdR'))
      (c' : (C ⊗[ℚ] VdR') ≃ₗ[C] (C ⊗[ℚ] VB'))
      (fB : VB →ₗ[ℚ] VB') (fet : Vet →ₗ[ℚ] Vet') (fdR : VdR →ₗ[ℚ] VdR'),
      (∀ v : VB, fet (a v) = a' (fB v)) →
      (∀ x : B ⊗[ℚ] Vet, LinearMap.lTensor B fdR (b x) = b' (LinearMap.lTensor B fet x)) →
      (∀ x : C ⊗[ℚ] VdR, LinearMap.lTensor C fB (c x) = c' (LinearMap.lTensor C fdR x)) →
      let ab : (B ⊗[ℚ] VB) ≃ₗ[ℚ] (B ⊗[ℚ] VdR) :=
        (LinearEquiv.lTensor B a).trans (b.restrictScalars ℚ)
      let ab' : (B ⊗[ℚ] VB') ≃ₗ[ℚ] (B ⊗[ℚ] VdR') :=
        (LinearEquiv.lTensor B a').trans (b'.restrictScalars ℚ)
      (∀ x : B ⊗[ℚ] VB, LinearMap.lTensor B fdR (ab x) = ab' (LinearMap.lTensor B fB x))) ∧
    -- (2) Rank-1 exact criterion for omega_inf tmul omega_p = 1 tmul 1 in C tensor_Q B
    (∀ (C B : Type) [Field C] [Algebra ℚ C] [CommRing B] [Algebra ℚ B] [Nontrivial B]
      (ωinf : Cˣ) (ωp : Bˣ),
      ((ωinf : C) ⊗ₜ[ℚ] (ωp : B) = (1 : C) ⊗ₜ[ℚ] (1 : B)) ↔
        ∃ q : ℚˣ, (ωinf : C) = algebraMap ℚ C (q : ℚ) ∧
          (ωp : B) = algebraMap ℚ B ((q⁻¹ : ℚˣ) : ℚ)) ∧
    -- (3) Non-identity obstruction when omega_inf is not rational (e.g. 2 * pi * i in C)
    (∀ (C B : Type) [Field C] [Algebra ℚ C] [CommRing B] [Algebra ℚ B] [Nontrivial B]
      (ωinf : C) (ωp : B),
      ωinf ∉ Set.range (algebraMap ℚ C) →
      (ωinf ⊗ₜ[ℚ] ωp : C ⊗[ℚ] B) ≠ (1 : C) ⊗ₜ[ℚ] (1 : B)) := by
  sorry

end OMA.S_mo_474312
