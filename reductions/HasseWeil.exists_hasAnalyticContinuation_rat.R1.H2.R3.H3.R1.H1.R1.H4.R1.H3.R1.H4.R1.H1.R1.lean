import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @drdedge

-- Source: https://github.com/drdedge/open-math-agents/blob/458d91e256690d58a07f40b8974b8a0bcdd0f0b8/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H2.R1.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/719af3b88c634680971284cad71a44e13c7aecb7/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H4.R1.lean

/-!
# Detecting the sign on a simultaneous Hecke eigenspace

Unless a lower-level system exists, both degeneracy traces vanish.
The two components for the involution then have opposite prime-operator
eigenvalues. Multiplying the scalar Frobenius relation by an eigenvector
in a possibly noncommutative algebra determines the trace. This excludes
two nonzero components without any multiplicity-one assumption.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup NumberField IsDedekindDomain Ideal
open scoped Classical MatrixGroups

private lemma residueField_card_eq_prime (v : HeightOneSpectrum (RingOfIntegers ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

private lemma signs {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (a e : ℤ)
    (ha : a = 1 ∨ a = -1) (he : e = 1 ∨ e = -1) (h : (a : K) = (e : K)) : a = e := by
  rcases ha with rfl | rfl <;> rcases he with rfl | rfl <;> try rfl
  all_goals
    norm_num at h
    exfalso
    apply h2
    first | linear_combination h | linear_combination -h

private lemma scalar_trace {K A : Type} [Field K] [Ring A] [Algebra K A]
    (p e t : K) (r s X : A) (he : e = 1 ∨ e = -1)
    (hinv : s*r = 1) (hs : r + p • s = algebraMap K A t)
    (hx : X ≠ 0) (hr : r * X = (e*p) • X) : t = e * (p+1) := by
  have hin : X = (e*p) • (s*X) := by
    rw [← mul_smul_comm, ← hr, ← mul_assoc, hinv, one_mul]
  have hps : p • (s*X) = e • X := by
    calc
      _ = (e * (e*p)) • (s*X) := by rcases he with rfl | rfl <;> simp
      _ = e • X := by rw [← smul_smul, ← hin]
  apply smul_left_injective K hx
  calc
    t • X = (r + p • s)*X := by rw [hs, Algebra.smul_def]
    _ = (e*p) • X + e • X := by rw [add_mul, hr, smul_mul_assoc, hps]
    _ = _ := by rw [← add_smul, mul_add, mul_one]

def H1 : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 ℚ),
    let p := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
    ∀ M : ℕ, 0 < M → ¬ p ∣ M → ∀ a : ℕ → ℤ,
    ∀ x y : ℤ, (p : ℤ)*x - (M : ℤ)*y = 1 →
    let N := p * M
    let U := fun (q : ℕ) (f : ℍ → ℂ) (z : ℍ) =>
      (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f (ofComplex (((z : ℂ) + j) / q))
    let E := fun f : ℍ → ℂ => ∀ q : ℕ, q.Prime → ¬ q ∣ N → ∀ z : ℍ,
      (q : ℂ) * f (ofComplex ((q : ℂ) * (z : ℂ))) + U q f z = (a q : ℂ) * f z
    let old := ∃ f : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2, f ≠ 0 ∧ E f
    let W := fun (f : ℍ → ℂ) (z : ℍ) =>
      (p : ℂ) * (((N : ℂ) * (z : ℂ) + p)^2)⁻¹ *
        f (ofComplex (((p * (x : ℂ)) * (z : ℂ) + y) / ((N : ℂ) * (z : ℂ) + p)))
    let P := fun e : ℤ => (e = 0 ∧ old) ∨ ((e = 1 ∨ e = -1) ∧ ¬old ∧
      ∃ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2, f ≠ 0 ∧ E f ∧
        ∀ z : ℍ, U p f z = (e : ℂ)*f z ∧ W f z = -(e : ℂ)*f z)
    (∃ e, P e) →
    ∃ c : ℕ, ∀ (l : ℕ) [Fact l.Prime], c < l →
    ∀ (D : Type) [Field D] [NumberField D],
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (_ : Algebra D L),
      let G := L ≃ₐ[ℚ] L
      (∃ ζ : L, IsPrimitiveRoot ζ l) ∧
      ∃ (A : Type) (_ : Ring A) (_ : Nontrivial A) (_ : Algebra (ZMod l) A)
        (ρ : G →* A),
        (∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q →
          ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
            (_ : Finite (𝓞 L ⧸ Q)), let g := arithFrobAt ℤ G Q
          ρ g + (q : ZMod l) • ρ g⁻¹ = algebraMap (ZMod l) A (a q : ZMod l)) ∧
        ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver v.asIdeal) (_ : Finite (𝓞 L ⧸ Q)),
          ∀ e : ℤ, P e →
          (e = 0 → ∀ i ∈ Q.inertia G, ρ i = 1) ∧
          (e ≠ 0 → ∃ X : A, X ≠ 0 ∧ ρ (arithFrobAt ℤ G Q) * X = ((e : ZMod l) * p) • X)

def H2 : Prop :=
  ∀ p M : ℕ, p.Prime → 0 < M → ¬ p ∣ M →
    ∀ x y : ℤ, (p : ℤ) * x - (M : ℤ) * y = 1 →
    let N := p * M
    let W := fun (f : ℍ → ℂ) (z : ℍ) =>
      (p : ℂ) * (((N : ℂ) * (z : ℂ) + p)^2)⁻¹ *
        f (ofComplex (((p * (x : ℂ)) * (z : ℂ) + y) / ((N : ℂ) * (z : ℂ) + p)))
    let U := fun (q : ℕ) (f : ℍ → ℂ) (z : ℍ) =>
      (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f (ofComplex (((z : ℂ) + j) / q))
    let T := fun (q : ℕ) (f : ℍ → ℂ) (z : ℍ) =>
      (q : ℂ) * f (ofComplex ((q : ℂ) * (z : ℂ))) + U q f z
    ∀ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
    ∃ g : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
      (∀ z, g z = W f z) ∧ (∀ z, W g z = f z) ∧
      ∀ q : ℕ, q.Prime → ¬ q ∣ N → ∀ z, W (T q f) z = T q g z

def H3 : Prop :=
  ∀ p M : ℕ, p.Prime → 0 < M → ¬ p ∣ M →
    ∀ x y : ℤ, (p : ℤ) * x - (M : ℤ) * y = 1 →
    let N := p * M
    let W := fun (f : ℍ → ℂ) (z : ℍ) =>
      (p : ℂ) * (((N : ℂ) * (z : ℂ) + p)^2)⁻¹ *
        f (ofComplex (((p * (x : ℂ)) * (z : ℂ) + y) / ((N : ℂ) * (z : ℂ) + p)))
    let U := fun (q : ℕ) (f : ℍ → ℂ) (z : ℍ) =>
      (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f (ofComplex (((z : ℂ) + j) / q))
    let T := fun (q : ℕ) (f : ℍ → ℂ) (z : ℍ) =>
      (q : ℂ) * f (ofComplex ((q : ℂ) * (z : ℂ))) + U q f z
    ∀ f g : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2, (∀ z, g z = W f z) →
    ∃ h : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2,
      (∀ z, h z = g z + U p f z) ∧
      ∀ q : ℕ, q.Prime → ¬ q ∣ N → ∀ z, T q h z = T q g z + U p (T q f) z

def H4 : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], 2 < l →
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ζ : L), IsPrimitiveRoot ζ l →
  ∀ (A : Type) [Ring A] [Nontrivial A] [Algebra (ZMod l) A]
    (ρ : (L ≃ₐ[ℚ] L) →* A) (a : ℕ → ℤ) (B : ℕ),
  (∀ q : ℕ, q.Prime → B < q →
    ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
      (_ : Finite (𝓞 L ⧸ Q)), let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
    ρ g + (q : ZMod l) • ρ g⁻¹ = algebraMap (ZMod l) A (a q : ZMod l)) →
  ∃ τ : (L ≃ₐ[ℚ] L) →* Matrix (Fin 2) (Fin 2) (ZMod l),
    (∃ b : ℕ, ∀ q : ℕ, q.Prime → b < q →
      ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
        (_ : Finite (𝓞 L ⧸ Q)), let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
      (τ g).trace = (a q : ZMod l) ∧ (τ g).det = (q : ZMod l)) ∧
    ∀ v : HeightOneSpectrum (𝓞 ℚ),
      let p := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
      p < l → ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver v.asIdeal)
        (_ : Finite (𝓞 L ⧸ Q)), let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
        (∀ i ∈ Q.inertia (L ≃ₐ[ℚ] L), ρ i = 1 → τ i = 1) ∧
        ρ g + (p : ZMod l) • ρ g⁻¹ = algebraMap (ZMod l) A (τ g).trace

set_option maxHeartbeats 2850000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
  intro arithmetic involution trace realise N hN a f hf he v p hpN hsq x y hxy
  have hp : p.Prime := by
    unfold p
    rw [residueField_card_eq_prime v]
    exact (Rat.HeightOneSpectrum.primesEquiv v).2
  obtain ⟨M, hM⟩ := hpN
  subst N
  rw [Nat.mul_div_cancel_left _ hp.pos] at hxy
  have hm : 0 < M := Nat.pos_of_dvd_of_pos (dvd_mul_left _ p) hN
  have hpm : ¬p ∣ M := by
    rw [pow_two] at hsq
    exact fun hh => hsq (mul_dvd_mul_left p hh)
  let N := p * M
  let U := fun (q : ℕ) (f : ℍ → ℂ) (z : ℍ) =>
    (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f (ofComplex (((z : ℂ) + j) / q))
  let E := fun f : ℍ → ℂ => ∀ q : ℕ, q.Prime → ¬ q ∣ N → ∀ z : ℍ,
    (q : ℂ) * f (ofComplex ((q : ℂ) * (z : ℂ))) + U q f z = (a q : ℂ) * f z
  let old := ∃ f : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2, f ≠ 0 ∧ E f
  let W := fun (f : ℍ → ℂ) (z : ℍ) =>
    (p : ℂ) * (((N : ℂ) * (z : ℂ) + p)^2)⁻¹ *
      f (ofComplex (((p * (x : ℂ)) * (z : ℂ) + y) / ((N : ℂ) * (z : ℂ) + p)))
  let P := fun e : ℤ => (e = 0 ∧ old) ∨ ((e = 1 ∨ e = -1) ∧ ¬old ∧
    ∃ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2, f ≠ 0 ∧ E f ∧
      ∀ z : ℍ, U p f z = (e : ℂ)*f z ∧ W f z = -(e : ℂ)*f z)
  let T := fun (q : ℕ) (u : ℍ → ℂ) (z : ℍ) =>
    (q : ℂ) * u (ofComplex ((q : ℂ) * (z : ℂ))) + U q u z
  have hfE : E f := he
  have casesP : (∃ e, P e) ∧
      ∀ e, P e → e ≠ 0 → (P (-e) ∨ ∀ z, W f z = -(e : ℂ) * f z) := by
    by_cases ho : old
    · refine ⟨⟨0, Or.inl ⟨rfl,ho⟩⟩, ?_⟩
      intro e h e0
      rcases h with h | h
      · exact (e0 h.1).elim
      · exact (h.2.1 ho).elim
    obtain ⟨g,hg,hinv,hcomm⟩ := involution p M hp hm hpm x y hxy f
    have hgW : ∀ z, g z = W f z := hg
    have hfW : ∀ z, f z = W g z := fun z => (hinv z).symm
    have hgE : E g := by
      intro q hq hqn z
      change T q g z = (a q : ℂ) * g z
      have hh : W (T q f) z = T q g z := hcomm q hq hqn z
      have hhf : T q f = fun z => (a q : ℂ) * f z := funext (hfE q hq hqn)
      rw [← hh, hhf, hgW]
      simp only [W]
      ring
    have vanishes (u w : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
        (huw : ∀ z, w z = W u z) (hu : E u) (hw : E w) :
        ∀ z, U p u z = -w z := by
      obtain ⟨b,hb,hbT⟩ := trace p M hp hm hpm x y hxy u w huw
      have hbE : E b := by
        intro q hq hqn z
        have hh : T q b z = T q w z + U p (T q u) z := hbT q hq hqn z
        have hhf : T q u = fun z => (a q : ℂ) * u z := funext (hu q hq hqn)
        have hhw : T q w z = (a q : ℂ) * w z := hw q hq hqn z
        change T q b z = (a q : ℂ) * b z
        rw [hh, hhf, hhw, hb]
        simp only [U, ← Finset.mul_sum]
        ring
      have hz : b = 0 := by
        by_contra hn
        exact ho ⟨b,hn,hbE⟩
      intro z
      have hh : b z = w z + U p u z := hb z
      rw [hz] at hh
      change (0 : ℂ) = _ at hh
      linear_combination -hh
    have huf := vanishes f g hgW hfE hgE
    have hug := vanishes g f hfW hgE hfE
    have plus (hn : f - g ≠ 0) : P 1 := by
      refine Or.inr ⟨by simp, ho, f - g, hn, ?_, ?_⟩
      · intro q hq hqn z
        have hsum : U q ⇑(f - g) z = U q f z - U q g z := by
          simp only [U, IsSubApply.sub_apply, Finset.sum_sub_distrib, mul_sub]
        rw [hsum, IsSubApply.sub_apply, IsSubApply.sub_apply]
        linear_combination (hfE q hq hqn z) - (hgE q hq hqn z)
      · intro z
        constructor
        · have hsum : U p ⇑(f - g) z = U p f z - U p g z := by
            simp only [U, IsSubApply.sub_apply, Finset.sum_sub_distrib, mul_sub]
          rw [hsum, huf, hug, IsSubApply.sub_apply]
          push_cast
          ring
        · have hsum : W ⇑(f - g) z = W f z - W g z := by
            simp only [W, IsSubApply.sub_apply, mul_sub]
          rw [hsum, ← hgW, ← hfW, IsSubApply.sub_apply]
          push_cast
          ring
    have minus (hn : f + g ≠ 0) : P (-1) := by
      refine Or.inr ⟨by simp, ho, f + g, hn, ?_, ?_⟩
      · intro q hq hqn z
        have hsum : U q ⇑(f + g) z = U q f z + U q g z := by
          simp only [U, IsAddApply.add_apply, Finset.sum_add_distrib, mul_add]
        rw [hsum, IsAddApply.add_apply, IsAddApply.add_apply]
        linear_combination (hfE q hq hqn z) + (hgE q hq hqn z)
      · intro z
        constructor
        · have hsum : U p ⇑(f + g) z = U p f z + U p g z := by
            simp only [U, IsAddApply.add_apply, Finset.sum_add_distrib, mul_add]
          rw [hsum, huf, hug, IsAddApply.add_apply]
          push_cast
          ring
        · have hsum : W ⇑(f + g) z = W f z + W g z := by
            simp only [W, IsAddApply.add_apply, mul_add]
          rw [hsum, ← hgW, ← hfW, IsAddApply.add_apply]
          push_cast
          ring

    constructor
    · by_cases hp0 : f - g = 0
      · refine ⟨-1, minus ?_⟩
        intro hm0
        apply hf
        apply CuspForm.ext
        intro z
        have h1 : f z - g z = 0 := congrArg (fun u : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2 => u z) hp0
        have h2 : f z + g z = 0 := congrArg (fun u : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2 => u z) hm0
        change f z = 0
        linear_combination h1/2 + h2/2
      · exact ⟨1, plus hp0⟩
    intro e pe ene
    apply or_iff_not_imp_left.mpr
    intro hneg z
    rw [← hgW]
    rcases pe with pe | pe
    · exact (ene pe.1).elim
    rcases pe.1 with rfl | rfl
    · have hh : f + g = 0 := by
        by_contra hn
        exact hneg (minus hn)
      have h1 : f z + g z = 0 := congrArg (fun u : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2 => u z) hh
      push_cast
      linear_combination h1
    · have hh : f - g = 0 := by
        by_contra hn
        exact hneg (by simpa using plus hn)
      have h1 : f z - g z = 0 := congrArg (fun u : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2 => u z) hh
      push_cast
      linear_combination -h1
  obtain ⟨c,hc⟩ := arithmetic v M hm hpm a x y hxy casesP.1
  refine ⟨max c (p+2), ?_⟩
  intro l hl hlc D _ _
  obtain ⟨L,fL,nL,gL,alg,⟨ζ,hζ⟩,A,rA,nA,kA,ρ,⟨b,hb⟩,hlocal⟩ := hc l (by omega) D
  obtain ⟨τ,good,localId⟩ := realise l (by omega) L ζ hζ A ρ a b hb
  refine ⟨L,fL,nL,gL,alg,τ,good,?_⟩
  intro Q hQ hov hfin
  obtain ⟨hker,hscalar⟩ := localId v (by change p < l; omega) Q hQ hov hfin
  obtain ⟨e, pe⟩ := casesP.1
  by_cases he0 : e = 0
  · exact Or.inl (fun i hi => hker i hi ((hlocal Q hQ hov hfin e pe).1 he0 i hi))
  right
  let g := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
  have value (d : ℤ) (hd : P d) (hd0 : d ≠ 0) :
      (d = 1 ∨ d = -1) ∧ (τ g).trace = (d : ZMod l) * ((p : ZMod l)+1) := by
    have hs : d = 1 ∨ d = -1 := hd.elim (fun h => (hd0 h.1).elim) (fun h => h.1)
    obtain ⟨X,hX,hXe⟩ := (hlocal Q hQ hov hfin d hd).2 hd0
    refine ⟨hs,scalar_trace (p : ZMod l) d (τ g).trace (ρ g) (ρ g⁻¹) X ?_ ?_ hscalar hX hXe⟩
    · rcases hs with rfl | rfl <;> simp
    · rw [← map_mul, inv_mul_cancel, map_one]
  obtain ⟨hs,ht⟩ := value e pe he0
  refine ⟨e,hs,ht,?_⟩
  rcases casesP.2 e pe he0 with hpneg | hw
  · obtain ⟨hs',ht'⟩ := value (-e) hpneg (neg_ne_zero.mpr he0)
    have pn (n : ℕ) (hn : 0 < n) (hnl : n < l) : (n : ZMod l) ≠ 0 :=
      fun h => Nat.not_dvd_of_pos_of_lt hn hnl ((ZMod.natCast_eq_zero_iff n l).mp h)
    have h2 : (2 : ZMod l) ≠ 0 := by simpa using pn 2 (by decide) (by omega)
    have hp1 : (p : ZMod l) + 1 ≠ 0 := by simpa using pn (p+1) (by omega) (by omega)
    have h := signs h2 e (-e) hs hs' (mul_right_cancel₀ hp1 (ht.symm.trans ht'))
    omega
  · exact hw

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
