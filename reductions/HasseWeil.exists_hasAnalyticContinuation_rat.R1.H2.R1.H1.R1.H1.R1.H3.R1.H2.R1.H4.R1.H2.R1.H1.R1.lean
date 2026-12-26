import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# A residual old class suffices for level lowering

Over the integers, let the full Hecke algebra act on the lattice of
cuspidal Fourier expansions. A sum of degeneracy images may be an
eigenvector after reduction even when none of its summands is one.
The action of the good operators descends to the image. Its residual
ideal extends to a maximal ideal of the full integral algebra.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Classical

/-- A nonzero residual old class at a strictly smaller level. -/
def H1 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∀ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x ≠ 0) →
    let N := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    let a := fun p : ℕ => (p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)
    ∀ K S : ℕ, 0 < K → 0 < S → ¬ K ∣ N →
      ∀ (f : CuspForm ((Gamma0 K).map (mapGL ℝ)) 2) (R : Subring ℂ) (I : Ideal R),
        let b := fun n : ℕ => (qExpansion 1 f).coeff n
        b 1 = 1 →
        (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
          b (p*n) + (if p ∣ K then 0 else if p ∣ n then (p : ℂ) * b (n/p) else 0) = b p * b n) →
        I.IsMaximal → (3 : R) ∈ I →
        (∀ p : ℕ, p.Prime → ¬ p ∣ S → ∃ h : b p ∈ R, (⟨b p, h⟩ - (a p : R)) ∈ I) →
        ∃ D T : ℕ, 0 < D ∧ D < K ∧ 0 < T ∧ D ∣ T ∧
          ∃ (r : ℕ) (d : Fin r → ℕ) (u : Fin r → ℕ → ℤ),
          (∀ i, d i ∣ T) ∧
          (∀ i, ∃ g : CuspForm ((Gamma0 D).map (mapGL ℝ)) 2,
            ∀ n : ℕ, (qExpansion 1 g).coeff n = (u i n : ℂ)) ∧
          let c := fun n : ℕ => ∑ i, if d i ∣ n then (u i (n / d i) : ZMod 3) else 0
          c ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ T → ∀ n : ℕ,
            c (p*n) + (if p ∣ n then (p : ZMod 3) * c (n/p) else 0) = (a p : ZMod 3) * c n

/-- The integral Fourier lattice is finite and stable under the prime operators. -/
def H2 : Prop :=
  ∀ D : ℕ, 0 < D →
    ∃ (M : Submodule ℤ (ℕ → ℤ)) (_ : Module.Finite ℤ M),
      (∀ u : ℕ → ℤ, (∃ g : CuspForm ((Gamma0 D).map (mapGL ℝ)) 2,
        ∀ n : ℕ, (qExpansion 1 g).coeff n = (u n : ℂ)) → u ∈ M) ∧
      (∀ (r : ℕ) (u : Fin r → M) (w : Fin r → ℂ),
        ∃ g : CuspForm ((Gamma0 D).map (mapGL ℝ)) 2,
          ∀ n : ℕ, (qExpansion 1 g).coeff n = ∑ i, w i * ((u i).val n : ℂ)) ∧
      (∀ u : M, u.val 0 = 0) ∧
      ∀ p : ℕ, p.Prime → ∀ u : M,
        (fun n : ℕ => u.val (p*n) +
          (if p ∣ D then 0 else if p ∣ n then (p : ℤ) * u.val (n/p) else 0)) ∈ M

/-- The algebra of the prime operators and its complex characters. -/
def H3 : Prop :=
  ∀ (D : ℕ) (M : Submodule ℤ (ℕ → ℤ)) [Module.Finite ℤ M],
    (∀ u : M, u.val 0 = 0) →
    (∀ p : ℕ, p.Prime → ∀ u : M,
      (fun n : ℕ => u.val (p*n) +
        (if p ∣ D then 0 else if p ∣ n then (p : ℤ) * u.val (n/p) else 0)) ∈ M) →
    ∃ (B : Type) (_ : CommRing B) (_ : Module.Finite ℤ B)
      (ρ : B →+* Module.End ℤ M) (t : ℕ → B),
      (∀ z : ℤ, z ≠ 0 → (z : B) ∈ nonZeroDivisors B) ∧
      (∀ p : ℕ, p.Prime → ∀ (x : M) (n : ℕ),
        (ρ (t p) x).val n = x.val (p*n) +
          (if p ∣ D then 0 else if p ∣ n then (p : ℤ) * x.val (n/p) else 0)) ∧
      ∀ χ : B →+* ℂ, ∃ (r : ℕ) (u : Fin r → M) (w : Fin r → ℂ),
        let c := fun n : ℕ => ∑ i, w i * ((u i).val n : ℂ)
        c 1 = 1 ∧
        (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
          c (p*n) + (if p ∣ D then 0 else if p ∣ n then (p : ℂ) * c (n/p) else 0) = c p * c n) ∧
        ∀ p : ℕ, p.Prime → c p = χ (t p)

/-- Transfer a residual eigensystem through a sum of degeneracy maps. -/
def H4 : Prop :=
  ∀ (M : Submodule ℤ (ℕ → ℤ)) (B : Type) [CommRing B] [Module.Finite ℤ B]
    (ρ : B →+* Module.End ℤ M) (t : ℕ → B) (T : ℕ) (a : ℕ → ℤ),
    (∀ p : ℕ, p.Prime → ¬ p ∣ T → ∀ (x : M) (n : ℕ),
      (ρ (t p) x).val n = x.val (p*n) + (if p ∣ n then (p : ℤ) * x.val (n/p) else 0)) →
    ∀ (r : ℕ) (d : Fin r → ℕ) (u : Fin r → M), (∀ i, d i ∣ T) →
    let c := fun n : ℕ => ∑ i, if d i ∣ n then ((u i).val (n / d i) : ZMod 3) else 0
    c ≠ 0 →
    (∀ p : ℕ, p.Prime → ¬ p ∣ T → ∀ n : ℕ,
      c (p*n) + (if p ∣ n then (p : ZMod 3) * c (n/p) else 0) = (a p : ZMod 3) * c n) →
    ∃ J : Ideal B, J.IsMaximal ∧ (3 : B) ∈ J ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ T → t p - (a p : B) ∈ J

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro old lattice hecke transfer W hΔ hc hr N a K S hK hS hn f R I b h1 hf hI h3 hres
  obtain ⟨D,T,hD,hlt,hT,hDT,r,d,v,hd,hv,hne,hc'⟩ :=
    old W hΔ hc hr K S hK hS hn f R I h1 hf hI h3 hres
  obtain ⟨M,hfin,hin,hout,h0,hstab⟩ := lattice D hD
  obtain ⟨B,bR,bF,ρ,t,hreg,hρ,hspec⟩ := hecke D M h0 hstab
  let u : Fin r → M := fun i => ⟨v i, hin _ (hv i)⟩
  obtain ⟨J,hm,hj,ht⟩ := transfer M B ρ t T a (by
    intro p hp hpt x n
    rw [hρ p hp x n, if_neg (show ¬ p ∣ D from fun h => hpt (h.trans hDT))])
    r d u hd hne hc'
  refine ⟨D,T,hD,hlt,hT,B,bR,bF,J,t,hreg,hm,hj,ht,?_⟩
  intro χ
  obtain ⟨s,g,w,hfirst,hrec,hχ⟩ := hspec χ
  obtain ⟨G,hG⟩ := hout s g w
  refine ⟨G,?_⟩
  dsimp only
  simp only [hG]
  exact ⟨hfirst,hrec,fun p hp _ => hχ p hp⟩

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
