import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @drdedge

-- Source: https://github.com/drdedge/open-math-agents/blob/d93bf9dc745cac963b5f3ba2ebe57868b9ef2e7c/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H2.R1.H3.R1.H3.R1.H4.R1.lean

/-!
# The conductor bound from a unipotent action on modular cycles

Use the action on integral cycles before choosing the eigenform. Fourier
averaging and integration supply the common eigenvector. The prime power
condition on the inertia action survives restriction to its eigenspace
and passage to a residual plane.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open NumberField IsDedekindDomain Ideal
open scoped Classical ModularForm MatrixGroups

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
    ∀ (p : ℕ) [Fact p.Prime], ¬ p^2 ∣ m →
    ∀ (l : ℕ) [Fact l.Prime], l = 5 ∨ l = 7 → p ≠ l →
      ∀ (D : Type) [Field D] [NumberField D],
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (_ : Algebra D L)
        (ρ : (L ≃ₐ[ℚ] L) →* Matrix (Fin n) (Fin n) (ZMod l))
        (w : HeightOneSpectrum (𝓞 L)) (_ : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})),
        let U := fun q => (T q).map (Int.castRingHom (ZMod l))
        (∃ ζ : L, IsPrimitiveRoot ζ l) ∧
        (∀ q : ℕ, q.Prime → ¬ q ∣ m → ∀ g, Commute (U q) (ρ g)) ∧
        (∀ i ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L), ρ (i^l) = 1) ∧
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
  ∀ (l : ℕ) [Fact l.Prime], 2 < l →
    ∀ (n S : ℕ), 0 < S → ∀ (T : ℕ → Matrix (Fin n) (Fin n) (ZMod l))
      (a : ℕ → ℤ) (x : Fin n → ZMod l), x ≠ 0 →
    (∀ q : ℕ, q.Prime → ¬ q ∣ S → (T q).mulVec x = (a q : ZMod l) • x) →
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], (∃ ζ : L, IsPrimitiveRoot ζ l) →
    ∀ (ρ : (L ≃ₐ[ℚ] L) →* Matrix (Fin n) (Fin n) (ZMod l)),
    (∀ q : ℕ, q.Prime → ¬ q ∣ S → ∀ g, Commute (T q) (ρ g)) →
    ∀ (p : ℕ) [Fact p.Prime], p ≠ l →
    ∀ (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})],
    (∀ i ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L), ρ (i^l) = 1) →
    ∀ B : ℕ, (∀ q : ℕ, q.Prime → B < q →
      ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
        (_ : Finite (𝓞 L ⧸ Q)),
      let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
      ρ g + (q : ZMod l) • ρ g⁻¹ = T q) →
    ∃ τ : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) (ZMod l),
      (∀ i ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L), (τ i).trace = 2 ∧ (τ i).det = 1) ∧
      ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q →
        ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
          (_ : Finite (𝓞 L ⧸ Q)),
        let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
        (τ g).trace = (a q : ZMod l) ∧ (τ g).det = (q : ZMod l)

def H4 : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ f : CuspForm ((Gamma0 m).map (mapGL ℝ)) 2,
    let b := fun n : ℕ => (qExpansion 1 f).coeff n
    b 1 = 1 →
    (∀ q : ℕ, q.Prime → ∀ n : ℕ, 0 < n →
      b (q*n) + (if q ∣ m then 0 else if q ∣ n then (q : ℂ) * b (n/q) else 0) =
        b q * b n) →
    f ≠ 0 ∧ ∀ q : ℕ, q.Prime → ∀ z : ℍ,
      (if q ∣ m then 0 else (q : ℂ) * f (ofComplex ((q : ℂ) * (z : ℂ)))) +
      (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f (ofComplex (((z : ℂ) + (j : ℂ)) / (q : ℂ))) =
      b q * f z

set_option maxHeartbeats 1550000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro cycles integrate extract fourier m hm f b h1 he a ha p hp hpm l hl h57 hpl D _ _
  obtain ⟨S,hS,hb⟩ := ha
  obtain ⟨hf,hfT⟩ := fourier m hm f h1 he
  obtain ⟨n,A,γ,T,hA,hT,reduce⟩ := integrate m hm
  obtain ⟨L,fL,nL,gL,alg,ρ,w,hw,hζ,hc,hu,B,hes⟩ :=
    cycles m hm n A γ hA T hT p hpm l h57 hpl D
  have hgood (q : ℕ) (hq : ¬q ∣ m*S) : ¬q ∣ m ∧ ¬q ∣ S :=
    ⟨fun h => hq (dvd_mul_of_dvd_left h _),fun h => hq (dvd_mul_of_dvd_right h _)⟩
  have hpos := Nat.mul_pos hm hS
  obtain ⟨x,hx,hxT⟩ := reduce (m*S) hpos (dvd_mul_right _ _) a f hf (by
    intro q hq hout z
    obtain ⟨hqm,hqS⟩ := hgood q hout
    have t := hfT q hq z
    rw [if_neg hqm] at t
    exact t.trans (congrArg (fun c : ℂ => c * f z) (hb q hq hqS))) l
  obtain ⟨τ,hτ,hfrob⟩ := extract l (by omega) n (m*S) hpos
    (fun q => (T q).map (Int.castRingHom (ZMod l))) a x hx hxT L hζ ρ
    (fun q hq hout => hc q hq (hgood q hout).1) p hpl w hu B hes
  exact ⟨L,fL,nL,gL,alg,τ,w,hw,hτ,hfrob⟩

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
