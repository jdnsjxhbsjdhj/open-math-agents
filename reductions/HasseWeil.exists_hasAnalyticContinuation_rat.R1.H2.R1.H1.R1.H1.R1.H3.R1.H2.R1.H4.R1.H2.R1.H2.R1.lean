import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# Recovering the omitted good Frobenius traces

Adjoin the missing integral eigenvalues and choose a prime above the
original residual ideal. Compare the two finite Galois actions in this
single residue field. Cyclic Frobenius density suffices because trace and
determinant determine the trace of every positive power in dimension two.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1

open Complex Real UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open NumberField Ideal
open scoped Classical

/-- Residual compatibility at good primes, independent of the exceptional set. -/
def H1 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∀ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x ≠ 0) →
    let N := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    let a := fun p : ℕ => (p : ℤ)+1-(Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)
    ∀ K : ℕ, 0 < K → K ∣ N → ∀ f : CuspForm ((Gamma0 K).map (mapGL ℝ)) 2,
      let b := fun n : ℕ => (qExpansion 1 f).coeff n
      b 1 = 1 →
      (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
        b (p*n) + (if p ∣ K then 0 else if p ∣ n then (p : ℂ) * b (n/p) else 0) = b p * b n) →
      (∀ p : ℕ, p.Prime → IsIntegral ℤ (b p)) ∧
      ∀ (R : Subring ℂ) (I : Ideal R), I.IsMaximal → (3 : R) ∈ I →
      ∀ hb : ∀ p : ℕ, p.Prime → b p ∈ R,
        ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
          (ρ τ : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) (R ⧸ I)),
        ∀ (p : ℕ) (hp : p.Prime), ¬ p ∣ 3*N →
          ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(p : ℤ)}))
            (_ : Finite (𝓞 L ⧸ Q)),
          let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
          (ρ g).trace = Ideal.Quotient.mk I ⟨b p, hb p hp⟩ ∧
          (τ g).trace = (a p : R ⧸ I) ∧ (ρ g).det = (τ g).det

/-- Extension of the residual ideal to all integral prime coefficients. -/
def H2 : Prop :=
  ∀ (b : ℕ → ℂ) (R : Subring ℂ) (I : Ideal R), I.IsMaximal → (3 : R) ∈ I →
    (∀ p : ℕ, p.Prime → IsIntegral ℤ (b p)) →
    ∃ (R' : Subring ℂ) (J : Ideal R'), J.IsMaximal ∧ (3 : R') ∈ J ∧
      (∀ p : ℕ, p.Prime → b p ∈ R') ∧ ∀ z : R, z ∈ I →
        ∃ h : (z : ℂ) ∈ R', (⟨(z : ℂ), h⟩ : R') ∈ J

/-- Cyclic density of Frobenius outside any prescribed finite set. -/
def H3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (σ : L ≃ₐ[ℚ] L) (S : Finset ℕ),
    ∃ p : ℕ, p.Prime ∧ p ∉ S ∧
      ∃ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(p : ℤ)}))
        (_ : Finite (𝓞 L ⧸ Q)), ∃ k : ℕ, k.Coprime (orderOf σ) ∧
          IsConj (σ ^ k) (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q)

/-- Recovery of a two-dimensional trace function from cyclic generators. -/
def H4 : Prop :=
  ∀ (G R : Type) [Group G] [Finite G] [CommRing R]
    (ρ τ : G →* Matrix (Fin 2) (Fin 2) R) (S : Set G),
    (∀ x : G, ∃ y ∈ S, ∃ k : ℕ, k.Coprime (orderOf x) ∧ IsConj (x ^ k) y) →
    (∀ y ∈ S, (ρ y).trace = (τ y).trace ∧ (ρ y).det = (τ y).det) →
    ∀ x : G, (ρ x).trace = (τ x).trace

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro compatible extend density recover W hΔ hcop hroot N a K S hK hS hk f R I b h1 hT hm h3 hres
  obtain ⟨hint, hgal⟩ := compatible W hΔ hcop hroot K hK hk f h1 hT
  obtain ⟨R', J, hj, h3j, hb, hmap⟩ := extend b R I hm h3 hint
  obtain ⟨L, fld, nf, gal, ρ, τ, frob⟩ := hgal R' J hj h3j hb
  let G := L ≃ₐ[ℚ] L
  let U : Set G := {y | (ρ y).trace = (τ y).trace ∧ (ρ y).det = (τ y).det}
  have hN : 0 < N := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hd (x : G) : ∃ y ∈ U, ∃ k : ℕ, k.Coprime (orderOf x) ∧ IsConj (x ^ k) y := by
    obtain ⟨p, hp, hout, Q, hQ, hq, hfin, k, hcoprime, he⟩ :=
      density L x (S*(3*N)).primeFactors
    have hn : ¬ p ∣ S*(3*N) :=
      fun h => hout (Nat.mem_primeFactors.mpr ⟨hp, h, by positivity⟩)
    have hgood : ¬ p ∣ 3*N := fun h => hn (dvd_mul_of_dvd_right h S)
    have hs : ¬ p ∣ S := fun h => hn (dvd_mul_of_dvd_left h (3*N))
    refine ⟨arithFrobAt ℤ G Q, ?_, k, hcoprime, he⟩
    obtain ⟨hρ, hτ, hdet⟩ := frob p hp hgood Q hQ hq hfin
    refine ⟨hρ.trans (Eq.trans ?_ hτ.symm), hdet⟩
    obtain ⟨h, hdiff⟩ := hres p hp hs
    obtain ⟨hx, hxj⟩ := hmap _ hdiff
    rw [← map_intCast (Ideal.Quotient.mk J), Ideal.Quotient.eq]
    convert hxj using 1
    apply Subtype.ext
    simp [a, b]
  have hall := recover G (R' ⧸ J) ρ τ U hd (fun _ h => h)
  refine ⟨R', J, hj, h3j, fun p hp hgood => ⟨hb p hp, ?_⟩⟩
  let P := Ideal.span ({(p : ℤ)} : Set ℤ)
  haveI : P.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  obtain ⟨⟨Q, hQ, hq⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) P
  have hn : P ≠ ⊥ := by
    rw [show P = Ideal.span {(p : ℤ)} from rfl, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  haveI hfin : Finite (𝓞 L ⧸ Q) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ideal.ne_bot_of_liesOver_of_ne_bot hn Q)
  obtain ⟨hρ, hτ, _⟩ := frob p hp hgood Q hQ hq hfin
  apply Ideal.Quotient.eq.mp
  rw [map_intCast, ← hρ, ← hτ]
  exact hall _

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
