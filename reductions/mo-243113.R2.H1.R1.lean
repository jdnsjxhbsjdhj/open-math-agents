import OMAReductions.R_mo_243113_R2
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPolynomial.Homogeneous

-- Reduction mo-243113.R2.H1.R1 of step mo-243113.R2.H1
-- Credit: @justinehler

/-!
# Completion-tower and faithfully flat descent reduction for mo-243113.R2.H1

We pass from an unbounded surjective inverse system `(R_i, φ_i)` of Noetherian
regular local rings to the completed inverse system `(R̂_i, φ̂_i)` of
`m_i`-adically complete regular local rings:

1. `isNoetherianRing_adicCompletion`: For any ideal `I` of a Noetherian ring `R`,
   `AdicCompletion I R` is Noetherian (via a surjection from multivariate power
   series in generators of `I`).
2. `isRegularLocalRing_adicCompletion` and `ringKrullDim_adicCompletion_eq`:
   The `m`-adic completion of a regular local ring is a complete regular local
   ring of the same Krull dimension (via faithful flatness, Going-Down, and
   preservation of `spanFinrank (maximalIdeal _)`).
3. `exists_completion_hom`: Every surjection `φ : S ↠ R` of Noetherian local
   rings induces a surjective homomorphism on maximal-adic completions.
4. `isRegularLocalRing_of_faithfullyFlat`: Faithfully flat descent of
   Noetherianity and regularity for local homomorphisms (Serre / Matsumura
   Theorem 23.7), proved via finite free resolutions and `OMA.AuslanderBuchsbaum`.

This splits `mo-243113.R2.H1` cleanly into `H1` (regularity at finite-height
primes for complete regular local ring towers) and `H2` (existence of a
finite-height prime in the completed tower over `Q` with flat localization map).
-/

namespace OMA.R_mo_243113_R2_H1_R1

open OMA.S_mo_243113 OMA.AuslanderBuchsbaum Tower243113 IsLocalRing
open CategoryTheory Abelian
open scoped TensorProduct

/-- Complete regular local ring tower case: in any unbounded surjective inverse
system of complete regular local rings, the localization at any prime ideal of
finite height greater than 1 is a regular local ring. -/
def H1 : Prop :=
  ∀ (S : ℕ → Type) [∀ i, CommRing (S i)] [∀ i, IsRegularLocalRing (S i)]
    [∀ i, IsAdicComplete (maximalIdeal (S i)) (S i)]
    (ψ : ∀ i : ℕ, S (i + 1) →+* S i), (∀ i, Function.Surjective (ψ i)) →
    (∀ d : ℕ, ∃ i, (d : WithBot ℕ∞) < ringKrullDim (S i)) →
    ∀ (Q : Ideal (projLimRing S ψ)) [Q.IsPrime], 1 < Q.height → Q.height < ⊤ →
      IsRegularLocalRing (Localization.AtPrime Q)

/-- Flat completion-tower lift at a quadratic finite-height prime: given an
unbounded surjective tower of regular local rings, its canonical surjective
completed tower, and a prime Q of finite height greater than 1 whose
projections lie in the squares of the stage maximal ideals (with regularity
and localized finite generation strictly below Q), there is a finite-height
prime Q' of the completed tower lying over Q such that the induced local
homomorphism on localizations is flat. -/
def H2 : Prop :=
  ∀ (R : ℕ → Type) [∀ i, CommRing (R i)] [∀ i, IsRegularLocalRing (R i)]
    (φ : ∀ i : ℕ, R (i + 1) →+* R i), (∀ i, Function.Surjective (φ i)) →
    (∀ d : ℕ, ∃ i, (d : WithBot ℕ∞) < ringKrullDim (R i)) →
    ∀ (ψ : ∀ i : ℕ,
        AdicCompletion (maximalIdeal (R (i + 1))) (R (i + 1)) →+*
        AdicCompletion (maximalIdeal (R i)) (R i)),
      (∀ i, Function.Surjective (ψ i)) →
      (∀ i n x (r : R (i + 1)),
        AdicCompletion.evalₐ (maximalIdeal (R (i + 1))) n x =
          Ideal.Quotient.mk ((maximalIdeal (R (i + 1))) ^ n) r →
        AdicCompletion.evalₐ (maximalIdeal (R i)) n (ψ i x) =
          Ideal.Quotient.mk ((maximalIdeal (R i)) ^ n) (φ i r)) →
      ∀ (Q : Ideal (projLimRing R φ)) [Q.IsPrime], 1 < Q.height → Q.height < ⊤ →
        (∀ x ∈ Q, ∀ i, x.val i ∈ (maximalIdeal (R i)) ^ 2) →
        (∀ (P : Ideal (projLimRing R φ)) [P.IsPrime], P < Q →
          IsRegularLocalRing (Localization.AtPrime P)) →
        (∀ (P : Ideal (projLimRing R φ)) [P.IsPrime], P < Q →
          (P.map (algebraMap (projLimRing R φ) (Localization.AtPrime Q))).FG) →
        ∃ (Q' : Ideal (projLimRing (fun i => AdicCompletion (maximalIdeal (R i)) (R i)) ψ))
          (_ : Q'.IsPrime),
          Q'.height < ⊤ ∧
          ∃ (f : projLimRing R φ →+*
              projLimRing (fun i => AdicCompletion (maximalIdeal (R i)) (R i)) ψ)
            (hf : Q = Q'.comap f),
            (∀ x i, (f x).val i = algebraMap (R i) _ (x.val i)) ∧
            (Localization.localRingHom Q Q' f hf).Flat

/-! ### Section 1: Adic completion of a Noetherian ring is Noetherian -/

lemma factorPow_evalₐ {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ} (hmn : m ≤ n)
    (y : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hmn (AdicCompletion.evalₐ I n y) = AdicCompletion.evalₐ I m y := by
  obtain ⟨cs, rfl⟩ := AdicCompletion.mk_surjective I R y
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factorPow,
    Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
  have h : cs.val m - cs.val n ∈ I ^ m • (⊤ : Ideal R) := SModEq.sub_mem.mp (cs.property hmn)
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at h
  have hneg : cs.val n - cs.val m = -(cs.val m - cs.val n) := by ring
  rw [hneg]
  exact neg_mem h

lemma exists_homogeneous_aeval_eq {R : Type*} [CommRing R] {m : ℕ} (a : Fin m → R)
    (I : Ideal R) (hI : Ideal.span (Set.range a) = I) :
    ∀ k : ℕ, ∀ x ∈ I ^ k,
      ∃ p : MvPolynomial (Fin m) R, p.IsHomogeneous k ∧ MvPolynomial.aeval a p = x
  | 0, x, _ =>
    ⟨MvPolynomial.C x, MvPolynomial.isHomogeneous_C (Fin m) x,
      by simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]⟩
  | k + 1, x, hx => by
    rw [pow_succ, ← Ideal.smul_eq_mul] at hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro u hu v hv
      obtain ⟨p, hp, rfl⟩ := exists_homogeneous_aeval_eq a I hI k u hu
      rw [← hI] at hv
      induction hv using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        exact ⟨p * MvPolynomial.X j, hp.mul (MvPolynomial.isHomogeneous_X R j),
          by simp only [map_mul, MvPolynomial.aeval_X, smul_eq_mul]⟩
      | zero =>
        exact ⟨0, MvPolynomial.isHomogeneous_zero (Fin m) R (k + 1),
          by simp only [map_zero, smul_zero]⟩
      | add _ _ _ _ ihy ihz =>
        obtain ⟨q₁, hq₁, e₁⟩ := ihy
        obtain ⟨q₂, hq₂, e₂⟩ := ihz
        exact ⟨q₁ + q₂, hq₁.add hq₂, by simp only [map_add, e₁, e₂, smul_add]⟩
      | smul r _ _ ihy =>
        obtain ⟨q, hq, e⟩ := ihy
        refine ⟨MvPolynomial.C r * q, hq.C_mul r, ?_⟩
        simp only [map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, e,
          smul_eq_mul]
        ring
    · intro _ _ hx' hy'
      obtain ⟨p₁, hp₁, e₁⟩ := hx'
      obtain ⟨p₂, hp₂, e₂⟩ := hy'
      exact ⟨p₁ + p₂, hp₁.add hp₂, by simp only [map_add, e₁, e₂]⟩

lemma isNoetherianRing_adicCompletion {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) : IsNoetherianRing (AdicCompletion I R) := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  let m := Fintype.card s
  let e : s ≃ Fin m := Fintype.equivFin s
  let a : Fin m → R := fun j => (e.symm j).1
  have hrange : Set.range a = (s : Set R) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact (e.symm j).2
    · intro hx
      refine ⟨e ⟨x, hx⟩, ?_⟩
      simp only [a, Equiv.symm_apply_apply]
  have hI : Ideal.span (Set.range a) = I := by rw [hrange]; exact hs
  let evalA : MvPolynomial (Fin m) R →+* R := (MvPolynomial.aeval a).toRingHom
  have hle1 : (MvPolynomial.idealOfVars (Fin m) R).map evalA ≤ I := by
    rw [MvPolynomial.idealOfVars, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    rw [← hI]
    exact Ideal.subset_span ⟨j, by
      change a j = MvPolynomial.aeval a (MvPolynomial.X j)
      rw [MvPolynomial.aeval_X]⟩
  have hker (n : ℕ) : MvPolynomial.idealOfVars (Fin m) R ^ n ≤ (I ^ n).comap evalA := by
    rw [← Ideal.map_le_iff_le_comap]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, Ideal.map_mul]
      exact Ideal.mul_mono ih hle1
  let f (n : ℕ) : MvPowerSeries (Fin m) R →+* R ⧸ I ^ n :=
    (Ideal.quotientMap (I ^ n) evalA (hker n)).comp
      (MvPowerSeries.truncTotalAlgHom (Fin m) R n).toRingHom
  have hf : ∀ {k n : ℕ} (hle : k ≤ n), (Ideal.Quotient.factorPow I hle).comp (f n) = f k := by
    intro k n hle
    ext F
    change Ideal.Quotient.mk (I ^ k) (evalA (F.truncTotal n)) =
      Ideal.Quotient.mk (I ^ k) (evalA (F.truncTotal k))
    rw [Ideal.Quotient.eq, ← map_sub]
    exact hker k (MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars hle le_rfl F)
  let Φ : MvPowerSeries (Fin m) R →+* AdicCompletion I R := AdicCompletion.liftRingHom I f hf
  have hΦ : Function.Surjective Φ := by
    intro y
    let s₀ : ℕ → R := fun n =>
      if n = 0 then 0 else (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n y)).choose
    have hs₀ : ∀ n, Ideal.Quotient.mk (I ^ n) (s₀ n) = AdicCompletion.evalₐ I n y := by
      intro n
      by_cases hn : n = 0
      · subst hn
        have : Subsingleton (R ⧸ I ^ 0) :=
          Ideal.Quotient.subsingleton_iff.mpr (by simp)
        exact Subsingleton.elim _ _
      · simp only [s₀, if_neg hn]
        exact (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n y)).choose_spec
    have hdiff (k : ℕ) : s₀ (k + 1) - s₀ k ∈ I ^ k := by
      rw [← Ideal.Quotient.eq]
      have hfac := factorPow_evalₐ I (Nat.le_succ k) y
      rw [← hs₀ (k + 1), ← hs₀ k] at hfac
      simpa only [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk] using hfac
    choose p hp_hom hp_eval using fun k => exists_homogeneous_aeval_eq a I hI k _ (hdiff k)
    let F : MvPowerSeries (Fin m) R := fun d => (p d.degree).coeff d
    have htrunc (n : ℕ) : F.truncTotal n = ∑ k ∈ Finset.range n, p k := by
      ext d
      rw [MvPowerSeries.coeff_truncTotal_eq_ite, MvPolynomial.coeff_sum]
      by_cases hd : d.degree < n
      · rw [if_pos hd, Finset.sum_eq_single d.degree]
        · rfl
        · intro k _ hkd
          exact (hp_hom k).coeff_eq_zero (Ne.symm hkd)
        · intro hnot
          exact (hnot (Finset.mem_range.mpr hd)).elim
      · rw [if_neg hd, Eq.comm]
        refine Finset.sum_eq_zero fun k hk => (hp_hom k).coeff_eq_zero ?_
        have hklt : k < n := Finset.mem_range.mp hk
        omega
    refine ⟨F, AdicCompletion.ext_evalₐ fun n => ?_⟩
    rw [AdicCompletion.evalₐ_liftRingHom]
    change Ideal.Quotient.mk (I ^ n) (evalA (F.truncTotal n)) = AdicCompletion.evalₐ I n y
    rw [htrunc n, map_sum]
    have hsum : ∑ k ∈ Finset.range n, evalA (p k) = s₀ n := by
      induction n with
      | zero => simp [s₀]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, show evalA (p k) = s₀ (k + 1) - s₀ k from hp_eval k]
        ring
    rw [hsum, hs₀ n]
  exact isNoetherianRing_of_surjective (MvPowerSeries (Fin m) R) (AdicCompletion I R) Φ hΦ

/-! ### Section 2: Completion of a regular local ring is a regular local ring of equal dimension -/

lemma ringKrullDim_le_of_faithfullyFlat {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] :
    ringKrullDim R ≤ ringKrullDim S := by
  have : Algebra.HasGoingDown R S := Algebra.HasGoingDown.of_flat
  unfold ringKrullDim Order.krullDim
  refine iSup_le fun l => ?_
  obtain ⟨P, _, _⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := S) l.last.asIdeal
  obtain ⟨L, hlen, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingDown l P
  rw [← hlen]
  exact le_iSup (fun p : LTSeries (PrimeSpectrum S) => (p.length : WithBot ℕ∞)) L

lemma isRegularLocalRing_adicCompletion (R : Type*) [CommRing R] [IsRegularLocalRing R] :
    IsRegularLocalRing (AdicCompletion (maximalIdeal R) R) := by
  have : IsNoetherianRing (AdicCompletion (maximalIdeal R) R) :=
    isNoetherianRing_adicCompletion (maximalIdeal R)
  have : Module.FaithfullyFlat R (AdicCompletion (maximalIdeal R) R) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [AdicCompletion.spanFinrank_maximalIdeal_eq, IsRegularLocalRing.spanFinrank_maximalIdeal]
  exact ringKrullDim_le_of_faithfullyFlat

lemma ringKrullDim_adicCompletion_eq (R : Type*) [CommRing R] [IsRegularLocalRing R] :
    ringKrullDim (AdicCompletion (maximalIdeal R) R) = ringKrullDim R := by
  have : IsRegularLocalRing (AdicCompletion (maximalIdeal R) R) :=
    isRegularLocalRing_adicCompletion R
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := AdicCompletion (maximalIdeal R) R),
    AdicCompletion.spanFinrank_maximalIdeal_eq, IsRegularLocalRing.spanFinrank_maximalIdeal]

/-! ### Section 3: Surjective transition maps on maximal-adic completions -/

lemma exists_completion_hom {S R : Type*} [CommRing S] [CommRing R]
    [IsNoetherianRing S] [IsNoetherianRing R] [IsLocalRing S] [IsLocalRing R]
    (φ : S →+* R) (hφ : Function.Surjective φ) :
    ∃ ψ : AdicCompletion (maximalIdeal S) S →+* AdicCompletion (maximalIdeal R) R,
      Function.Surjective ψ ∧
      ∀ n x (r : S),
        AdicCompletion.evalₐ (maximalIdeal S) n x =
          Ideal.Quotient.mk ((maximalIdeal S) ^ n) r →
        AdicCompletion.evalₐ (maximalIdeal R) n (ψ x) =
          Ideal.Quotient.mk ((maximalIdeal R) ^ n) (φ r) := by
  classical
  have hmap (n : ℕ) : ((maximalIdeal S) ^ n).map φ = (maximalIdeal R) ^ n := by
    rw [Ideal.map_pow, IsLocalRing.map_maximalIdeal_of_surjective φ hφ]
  have hle (n : ℕ) : (maximalIdeal S) ^ n ≤ ((maximalIdeal R) ^ n).comap φ :=
    Ideal.map_le_iff_le_comap.mp (hmap n).le
  let f (n : ℕ) : AdicCompletion (maximalIdeal S) S →+* R ⧸ (maximalIdeal R) ^ n :=
    (Ideal.quotientMap ((maximalIdeal R) ^ n) φ (hle n)).comp
      (AdicCompletion.evalₐ (maximalIdeal S) n).toRingHom
  have hf : ∀ {m n : ℕ} (hmn : m ≤ n),
      (Ideal.Quotient.factorPow (maximalIdeal R) hmn).comp (f n) = f m := by
    intro m n hmn
    ext x
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal S) n x)
    have hrm : AdicCompletion.evalₐ (maximalIdeal S) m x =
        Ideal.Quotient.mk ((maximalIdeal S) ^ m) r := by
      rw [← factorPow_evalₐ (maximalIdeal S) hmn x, ← hr, Ideal.Quotient.factorPow,
        Ideal.Quotient.factor_mk]
    change Ideal.Quotient.factorPow (maximalIdeal R) hmn
        (Ideal.quotientMap ((maximalIdeal R) ^ n) φ (hle n)
          (AdicCompletion.evalₐ (maximalIdeal S) n x)) =
      Ideal.quotientMap ((maximalIdeal R) ^ m) φ (hle m)
        (AdicCompletion.evalₐ (maximalIdeal S) m x)
    rw [← hr, hrm, Ideal.quotientMap_mk, Ideal.quotientMap_mk,
      Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]
  let ψ : AdicCompletion (maximalIdeal S) S →+* AdicCompletion (maximalIdeal R) R :=
    AdicCompletion.liftRingHom (maximalIdeal R) f hf
  have heval : ∀ n x (r : S),
      AdicCompletion.evalₐ (maximalIdeal S) n x =
        Ideal.Quotient.mk ((maximalIdeal S) ^ n) r →
      AdicCompletion.evalₐ (maximalIdeal R) n (ψ x) =
        Ideal.Quotient.mk ((maximalIdeal R) ^ n) (φ r) := by
    intro n x r hr
    rw [AdicCompletion.evalₐ_liftRingHom]
    change Ideal.quotientMap ((maximalIdeal R) ^ n) φ (hle n)
        (AdicCompletion.evalₐ (maximalIdeal S) n x) =
      Ideal.Quotient.mk ((maximalIdeal R) ^ n) (φ r)
    rw [hr, Ideal.quotientMap_mk]
  refine ⟨ψ, ?_, heval⟩
  intro y
  let b : ℕ → R := fun n =>
    (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) n y)).choose
  have hb (n : ℕ) :
      Ideal.Quotient.mk ((maximalIdeal R) ^ n) (b n) =
        AdicCompletion.evalₐ (maximalIdeal R) n y :=
    (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) n y)).choose_spec
  have hbdiff (n : ℕ) : b (n + 1) - b n ∈ (maximalIdeal R) ^ n := by
    rw [← Ideal.Quotient.eq]
    have hfac := factorPow_evalₐ (maximalIdeal R) (Nat.le_succ n) y
    rw [← hb (n + 1), ← hb n] at hfac
    simpa only [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk] using hfac
  have step (n : ℕ) (s : S) (hs : φ s = b n) :
      ∃ s' : S, φ s' = b (n + 1) ∧ s' - s ∈ (maximalIdeal S) ^ n := by
    have hmem : b (n + 1) - φ s ∈ ((maximalIdeal S) ^ n).map φ := by
      rw [hmap n, hs]
      exact hbdiff n
    obtain ⟨d, hd, hφd⟩ := (Ideal.mem_map_iff_of_surjective φ hφ).mp hmem
    refine ⟨s + d, ?_, by convert hd using 1; ring⟩
    rw [map_add, hφd]
    ring
  let seq : ∀ n : ℕ, {s : S // φ s = b n} := Nat.rec
    (motive := fun n => {s : S // φ s = b n})
    ⟨(hφ (b 0)).choose, (hφ (b 0)).choose_spec⟩
    (fun n prev =>
      ⟨(step n prev.1 prev.2).choose, (step n prev.1 prev.2).choose_spec.1⟩)
  have hseq_diff (n : ℕ) : (seq (n + 1)).1 - (seq n).1 ∈ (maximalIdeal S) ^ n :=
    (step n (seq n).1 (seq n).2).choose_spec.2
  let cs : AdicCompletion.AdicCauchySequence (maximalIdeal S) S :=
    AdicCompletion.AdicCauchySequence.mk (maximalIdeal S) S (fun n => (seq n).1) fun n => by
      rw [SModEq.sub_mem]
      change (seq n).1 - (seq (n + 1)).1 ∈ (maximalIdeal S) ^ n • (⊤ : Ideal S)
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
      have hneg : (seq n).1 - (seq (n + 1)).1 = -((seq (n + 1)).1 - (seq n).1) := by ring
      rw [hneg]
      exact neg_mem (hseq_diff n)
  refine ⟨AdicCompletion.mk (maximalIdeal S) S cs, AdicCompletion.ext_evalₐ fun n => ?_⟩
  rw [heval n _ (seq n).1 (AdicCompletion.evalₐ_mk (maximalIdeal S) n cs), (seq n).2, hb n]

/-! ### Section 4: Faithfully flat descent of Noetherianity and regularity -/

lemma isNoetherianRing_of_faithfullyFlat {B C : Type*} [CommRing B] [CommRing C]
    [Algebra B C] [Module.FaithfullyFlat B C] [IsNoetherianRing C] :
    IsNoetherianRing B := by
  let emb : Ideal B ↪o Ideal C := {
    toFun := Ideal.map (algebraMap B C)
    inj' := Ideal.map_injective_of_faithfullyFlat
    map_rel_iff' := by
      intro I J
      refine ⟨fun h => ?_, fun h => Ideal.map_mono h⟩
      have h' : (I.map (algebraMap B C)).comap (algebraMap B C) ≤
          (J.map (algebraMap B C)).comap (algebraMap B C) :=
        Ideal.comap_mono h
      rwa [Ideal.comap_map_eq_self_of_faithfullyFlat,
        Ideal.comap_map_eq_self_of_faithfullyFlat] at h'
  }
  exact isNoetherianRing_iff.mpr
    (isNoetherian_mk ⟨OrderEmbedding.wellFounded emb.dual
      (isNoetherianRing_iff.mp ‹IsNoetherianRing C›).wf⟩)

lemma hasProjectiveDimensionLE_of_faithfullyFlat
    {B C : Type} [CommRing B] [CommRing C] [IsLocalRing B] [IsNoetherianRing B]
    [Algebra B C] [Module.FaithfullyFlat B C] :
    ∀ (d : ℕ) (M : Type) [AddCommGroup M] [Module B M] [Module.Finite B M],
      HasProjectiveDimensionLE (ModuleCat.of C (C ⊗[B] M)) d →
      HasProjectiveDimensionLE (ModuleCat.of B M) d
  | 0, M, _, _, _, hM => by
    have : Projective (ModuleCat.of C (C ⊗[B] M)) :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mpr hM
    have : Module.Projective C (C ⊗[B] M) :=
      (IsProjective.iff_projective (R := C) (C ⊗[B] M)).mpr inferInstance
    have : Module.Flat C (C ⊗[B] M) := inferInstance
    have : Module.Flat B M := Module.Flat.of_flat_tensorProduct B M C
    have : Module.Free B M := Module.free_of_flat_of_isLocalRing
    have : Projective (ModuleCat.of B M) :=
      (IsProjective.iff_projective (R := B) M).mp inferInstance
    exact (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance
  | d + 1, M, _, _, _, hM => by
    obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin' B M
    let K := LinearMap.ker g
    have : Module.Finite B K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    let fC : (C ⊗[B] K) →ₗ[C] (C ⊗[B] (Fin k → B)) := K.subtype.baseChange C
    let gC : (C ⊗[B] (Fin k → B)) →ₗ[C] (C ⊗[B] M) := g.baseChange C
    have hcompC : gC.comp fC = 0 := by
      apply LinearMap.ext
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul c v =>
        change g.baseChange C (K.subtype.baseChange C (c ⊗ₜ[B] v)) = 0
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
        have hv : g (K.subtype v) = 0 := v.2
        rw [hv, TensorProduct.tmul_zero]
      | add _ _ hx hy => simp only [map_add, LinearMap.zero_apply, hx, hy, add_zero]
    have hfC : Function.Injective fC := by
      simpa only [fC, LinearMap.baseChange_eq_ltensor] using
        Module.Flat.lTensor_preserves_injective_linearMap K.subtype Subtype.val_injective
    have hgC : Function.Surjective gC := by
      simpa only [gC, LinearMap.baseChange_eq_ltensor] using
        LinearMap.lTensor_surjective C hg
    have hexC : Function.Exact fC gC := by
      simpa only [fC, gC, LinearMap.baseChange_eq_ltensor] using
        Module.Flat.lTensor_exact C (LinearMap.exact_subtype_ker_map g)
    let SC : ShortComplex (ModuleCat.{0} C) := ModuleCat.shortComplexOfCompEqZero fC gC hcompC
    have hSC : SC.ShortExact := {
      exact := (ShortComplex.moduleCat_exact_iff SC).mpr fun x hx => (hexC x).mp hx
      mono_f := (ModuleCat.mono_iff_injective _).mpr hfC
      epi_g := (ModuleCat.epi_iff_surjective _).mpr hgC
    }
    have : Module.Free C (C ⊗[B] (Fin k → B)) :=
      Module.Free.of_equiv (TensorProduct.piScalarRight B C C (Fin k)).symm
    have : Projective (ModuleCat.of C (C ⊗[B] (Fin k → B))) :=
      (IsProjective.iff_projective (R := C) (C ⊗[B] (Fin k → B))).mp inferInstance
    have hKC : HasProjectiveDimensionLE (ModuleCat.of C (C ⊗[B] K)) d :=
      (hSC.hasProjectiveDimensionLT_X₃_iff d inferInstance).mp hM
    have : HasProjectiveDimensionLE (ModuleCat.of B K) d :=
      hasProjectiveDimensionLE_of_faithfullyFlat d K hKC
    have : Projective (ModuleCat.of B (Fin k → B)) :=
      (IsProjective.iff_projective (R := B) (Fin k → B)).mp inferInstance
    have : HasProjectiveDimensionLE (ModuleCat.of B (Fin k → B)) 0 :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance
    have : HasProjectiveDimensionLE (ModuleCat.of B (Fin k → B)) (d + 1) :=
      hasProjectiveDimensionLT_of_ge _ 1 (d + 2) (by omega)
    exact hasProjectiveDimensionLE_of_shortExact K.subtype g Subtype.val_injective hg
      (Submodule.range_subtype K) d

lemma isRegularLocalRing_of_faithfullyFlat {B C : Type} [CommRing B] [CommRing C]
    [IsLocalRing B] [IsRegularLocalRing C] [Algebra B C]
    [IsLocalHom (algebraMap B C)] [Module.Flat B C] :
    IsRegularLocalRing B := by
  have : Module.FaithfullyFlat B C := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : IsNoetherianRing B := isNoetherianRing_of_faithfullyFlat (C := C)
  let qB : B →ₗ[B] (B ⧸ maximalIdeal B) := (Ideal.Quotient.mkₐ B (maximalIdeal B)).toLinearMap
  have hqB : Function.Surjective qB := Ideal.Quotient.mk_surjective
  have : Module.Finite B (B ⧸ maximalIdeal B) := Module.Finite.of_surjective qB hqB
  have hsurjC : Function.Surjective (qB.baseChange C) := by
    simpa only [LinearMap.baseChange_eq_ltensor] using
      LinearMap.lTensor_surjective C hqB
  have : Module.Finite C (C ⊗[B] (B ⧸ maximalIdeal B)) :=
    Module.Finite.of_surjective
      ((qB.baseChange C).comp (TensorProduct.AlgebraTensorModule.rid B C C).symm.toLinearMap)
      (hsurjC.comp (TensorProduct.AlgebraTensorModule.rid B C C).symm.surjective)
  have hpdC : HasProjectiveDimensionLE (ModuleCat.of C (C ⊗[B] (B ⧸ maximalIdeal B)))
      (maximalIdeal C).spanFinrank :=
    hasProjectiveDimensionLE_of_isRegularLocalRing (R := C) (C ⊗[B] (B ⧸ maximalIdeal B))
  have hpdB : HasProjectiveDimensionLE (ModuleCat.of B (B ⧸ maximalIdeal B))
      (maximalIdeal C).spanFinrank :=
    hasProjectiveDimensionLE_of_faithfullyFlat (C := C)
      (maximalIdeal C).spanFinrank (B ⧸ maximalIdeal B) hpdC
  obtain ⟨_, base, step⟩ := resolutionRules
  exact regOfPD base step (maximalIdeal B).spanFinrank B rfl ⟨_, hpdB⟩

/-! ### Section 5: Main reduction theorem -/

theorem main : H1 → H2 → OMA.R_mo_243113_R2.H1 := by
  intro h₁ h₂ R _ _ φ hφ hunb Q _ h1lt hltTop hsq hregP hfgP
  let S : ℕ → Type := fun i => AdicCompletion (maximalIdeal (R i)) (R i)
  have : ∀ i, IsRegularLocalRing (S i) := fun i => isRegularLocalRing_adicCompletion (R i)
  have : ∀ i, IsAdicComplete (maximalIdeal (S i)) (S i) := fun _ => inferInstance
  choose ψ hψ hψeval using fun i => exists_completion_hom (φ i) (hφ i)
  have hunbS : ∀ d : ℕ, ∃ i, (d : WithBot ℕ∞) < ringKrullDim (S i) := by
    intro d
    obtain ⟨i, hi⟩ := hunb d
    refine ⟨i, ?_⟩
    dsimp only [S]
    rwa [ringKrullDim_adicCompletion_eq (R i)]
  obtain ⟨Q', _, hQ'fin, f, hf, -, hflat⟩ :=
    h₂ R φ hφ hunb ψ hψ hψeval Q h1lt hltTop hsq hregP hfgP
  have : IsRegularLocalRing (Localization.AtPrime Q') := by
    by_cases hle : Q'.height ≤ 1
    · exact low hψ Q' hle
    · exact h₁ S ψ hψ hunbS Q' (lt_of_not_ge hle) hQ'fin
  let : Algebra (Localization.AtPrime Q) (Localization.AtPrime Q') :=
    (Localization.localRingHom Q Q' f hf).toAlgebra
  have : IsLocalHom (algebraMap (Localization.AtPrime Q) (Localization.AtPrime Q')) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact Localization.isLocalHom_localRingHom Q Q' f hf
  have : Module.Flat (Localization.AtPrime Q) (Localization.AtPrime Q') :=
    RingHom.flat_algebraMap_iff.mp (by rw [RingHom.algebraMap_toAlgebra]; exact hflat)
  have : IsRegularLocalRing (Localization.AtPrime Q) :=
    isRegularLocalRing_of_faithfullyFlat (C := Localization.AtPrime Q')
  refine ⟨IsNoetherian.noetherian _, ?_⟩
  have heq : ((maximalIdeal (Localization.AtPrime Q)).spanFinrank : WithBot ℕ∞) =
      (Q.height : WithBot ℕ∞) := by
    rw [IsRegularLocalRing.spanFinrank_maximalIdeal,
      IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q)]
  exact_mod_cast heq.le

end OMA.R_mo_243113_R2_H1_R1
