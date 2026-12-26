import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# From periods of holomorphic differentials to a residual plane

The matrices are defined on generators of the free part of the abelianisation
of the congruence subgroup. Their Galois action and the Eichler–Shimura
relation are the geometric input. A simultaneous eigenvector modulo the prime
gives a scalar Frobenius relation on its eigenspace. Cyclic density and
complex conjugation then produce a plane over the prime field.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open IsDedekindDomain NumberField Ideal
open scoped MatrixGroups

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (n : ℕ) (A : Gamma0 m → Fin n → ℤ) (γ : Fin n → Gamma0 m),
    ((∀ a b, A (a*b) = A a + A b) ∧
    (∀ i j, A (γ i) j = if i = j then 1 else 0) ∧
    (∀ u : Gamma0 m → ℂ, (∀ a b, u (a*b) = u a + u b) →
      ∀ a, u a = ∑ j, (A a j : ℂ) * u (γ j))) →
    ∀ T : ℕ → Matrix (Fin n) (Fin n) ℤ,
    (∀ q : ℕ, q.Prime → ¬ q ∣ m → ∀ i,
      let α := fun (j : Fin (q+1)) (z : ℍ) => if j.val = q then
        ofComplex ((q : ℂ) * (z : ℂ)) else ofComplex (((z : ℂ) + (j.val : ℂ)) / (q : ℂ))
      ∃ (σ : Equiv.Perm (Fin (q+1))) (δ : Fin (q+1) → Gamma0 m),
      (∀ j z, α j ((γ i : SL(2, ℤ)) • z) = (δ j : SL(2, ℤ)) • α (σ j) z) ∧
        ∀ k, T q i k = ∑ j, A (δ j) k) →
    ∀ v : HeightOneSpectrum (𝓞 ℚ),
      let p := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
      ¬ p ∣ m → ∃ c : ℕ, ∀ (l : ℕ) [Fact l.Prime], c < l →
      ∀ (D : Type) [Field D] [NumberField D],
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (_ : Algebra D L)
        (ρ : (L ≃ₐ[ℚ] L) →* Matrix (Fin n) (Fin n) (ZMod l)),
        let U := fun q => (T q).map (Int.castRingHom (ZMod l))
        (∃ ζ : L, IsPrimitiveRoot ζ l) ∧
        (∀ q : ℕ, q.Prime → ¬ q ∣ m → ∀ g, Commute (U q) (ρ g)) ∧
        (∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver v.asIdeal),
          ∀ i ∈ Q.inertia (L ≃ₐ[ℚ] L), ρ i = 1) ∧
        ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q →
          ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
            (_ : Finite (𝓞 L ⧸ Q)),
          let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
          ρ g + (q : ZMod l) • ρ g⁻¹ = U q

def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ (n : ℕ) (A : Gamma0 m → Fin n → ℤ) (γ : Fin n → Gamma0 m) (T : ℕ → Matrix (Fin n) (Fin n) ℤ),
    ((∀ a b, A (a*b) = A a + A b) ∧
    (∀ i j, A (γ i) j = if i = j then 1 else 0) ∧
    (∀ u : Gamma0 m → ℂ, (∀ a b, u (a*b) = u a + u b) →
      ∀ a, u a = ∑ j, (A a j : ℂ) * u (γ j))) ∧
    (∀ q : ℕ, q.Prime → ¬ q ∣ m → ∀ i,
      let α := fun (j : Fin (q+1)) (z : ℍ) => if j.val = q then
        ofComplex ((q : ℂ) * (z : ℂ)) else ofComplex (((z : ℂ) + (j.val : ℂ)) / (q : ℂ))
      ∃ (σ : Equiv.Perm (Fin (q+1))) (δ : Fin (q+1) → Gamma0 m),
      (∀ j z, α j ((γ i : SL(2, ℤ)) • z) = (δ j : SL(2, ℤ)) • α (σ j) z) ∧
        ∀ k, T q i k = ∑ j, A (δ j) k) ∧
    (∀ S : ℕ, 0 < S → m ∣ S → ∀ a : ℕ → ℤ,
      ∀ f : CuspForm ((Gamma0 m).map (mapGL ℝ)) 2, f ≠ 0 →
      (∀ q : ℕ, q.Prime → ¬ q ∣ S → ∀ z : ℍ,
        (q : ℂ) * f (ofComplex ((q : ℂ) * (z : ℂ))) +
          (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f (ofComplex (((z : ℂ) + (j : ℂ)) / (q : ℂ))) =
          (a q : ℂ) * f z) →
      ∀ (l : ℕ) [Fact l.Prime], ∃ x : Fin n → ZMod l, x ≠ 0 ∧ ∀ q : ℕ, q.Prime → ¬ q ∣ S →
        ((T q).map (Int.castRingHom (ZMod l))).mulVec x = (a q : ZMod l) • x)

def H3 : Prop :=
  ∀ (G K : Type) [Group G] [Field K] (n : ℕ)
    (T : ℕ → Matrix (Fin n) (Fin n) K) (a : ℕ → K) (S : Set ℕ)
    (x : Fin n → K), x ≠ 0 → (∀ q ∈ S, (T q).mulVec x = a q • x) →
    ∀ ρ : G →* Matrix (Fin n) (Fin n) K, (∀ q ∈ S, ∀ g, Commute (T q) (ρ g)) →
    ∃ (A : Type) (_ : Ring A) (_ : Nontrivial A) (_ : Algebra K A) (τ : G →* A),
      (∀ i, ρ i = 1 → τ i = 1) ∧ ∀ q ∈ S, ∀ g,
        ρ g + (q : K) • ρ g⁻¹ = T q → τ g + (q : K) • τ g⁻¹ = algebraMap K A (a q)

def H4 : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], 2 < l →
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ζ : L), IsPrimitiveRoot ζ l →
    ∀ (A : Type) [Ring A] [Nontrivial A] [Algebra (ZMod l) A]
      (ρ : (L ≃ₐ[ℚ] L) →* A) (a : ℕ → ℤ) (B : ℕ),
    (∀ q : ℕ, q.Prime → B < q →
      ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
        (_ : Finite (𝓞 L ⧸ Q)),
      let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
      ρ g + (q : ZMod l) • ρ g⁻¹ = algebraMap (ZMod l) A (a q : ZMod l)) →
    ∃ τ : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) (ZMod l),
      (∀ v : HeightOneSpectrum (𝓞 ℚ),
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) < l →
        ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver v.asIdeal),
          ∀ i ∈ Q.inertia (L ≃ₐ[ℚ] L), ρ i = 1 → τ i = 1) ∧
      ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q →
        ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
          (_ : Finite (𝓞 L ⧸ Q)),
        let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
        (τ g).trace = (a q : ZMod l) ∧ (τ g).det = (q : ZMod l)

set_option maxHeartbeats 1150000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro geometry integrate restrict realise m S hm hS hd a f hf he v p hp
  obtain ⟨n,A₀,γ,T,hA,hcycle,analytic⟩ := integrate m hm
  let U : Set ℕ := {q | q.Prime ∧ ¬ q ∣ S}
  obtain ⟨c,hc⟩ := geometry m hm n A₀ γ hA T hcycle v hp
  refine ⟨max c (max p 2),?_⟩
  intro l _ hl D _ _
  obtain ⟨L,fL,nL,gL,alg,ρ,⟨ζ,hζ⟩,hcom,hu,B,hρ⟩ := hc l (by omega) D
  obtain ⟨y,hy,hT'⟩ := analytic S hS hd a f hf he l
  let V := fun q => (T q).map (Int.castRingHom (ZMod l))
  obtain ⟨A,rA,nt,ak,σ,hu',heq⟩ := restrict (L ≃ₐ[ℚ] L) (ZMod l) n V
    (fun q => (a q : ZMod l)) U y hy (fun q hq => hT' q hq.1 hq.2) ρ
    (fun q hq => hcom q hq.1 (fun h => hq.2 (h.trans hd)))
  obtain ⟨τ,hi,good⟩ := realise l (by omega) L ζ hζ A σ a (max S B) (by
    intro q hq hb Q hQ hov fin g
    have hmem : q ∈ U := ⟨hq, Nat.not_dvd_of_pos_of_lt hS (by omega)⟩
    exact heq q hmem g (hρ q hq (by omega) Q hQ hov fin))
  refine ⟨L,fL,nL,gL,alg,τ,?_,good⟩
  intro Q hQ hv i h
  exact hi v (show p < l by omega) Q hQ hv i h (hu' i (hu Q hQ hv i h))

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
