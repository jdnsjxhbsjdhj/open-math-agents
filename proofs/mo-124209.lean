import OMAStatements.S_mo_124209
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.KrullDimension
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

open CategoryTheory Opposite

open scoped TensorProduct

/-!
# Disproof of MathOverflow 124209: Regular subscheme of a projective limit of schemes

We construct an explicit cofiltered inverse system of separated, quasi-compact, regular,
excellent, 3-dimensional affine `ℚ`-schemes `S_n = Spec(ℚ[X, Y_n, Z][1 / ∏_{k < n} (X - k)])`
with affine dominant transition morphisms (`Y_n ↦ (∏_{n ≤ k < m} (X - (k + 1))) · Y_m`), limit
`S = Spec(ℚ[X, Y, Z][(X - k)⁻¹ : k ∈ ℕ])` (also separated, quasi-compact, regular, excellent,
of finite Krull dimension), and regular closed subscheme `Z = V(Z² - X · Y) ⊆ S` isomorphic to
`Spec(ℚ[X, Z][(X - k)⁻¹ : k ∈ ℕ])`. Full EGA IV excellence (Noetherianity, universal catenarity,
Grothendieck formal-fiber G-ring via Weierstrass preparation and the equicharacteristic-zero
Cohen structure theorem, and Jacobian J-2 openness of the regular locus) is proved from scratch
for every localization of `ℚ[X, Y, Z]`. At every finite stage `n`, any closed subscheme
`Z_n = V(I) ⊆ S_n` pulling back to `Z` has `I` extending to `(Z² - X · Y_0)` in `𝒪(S)`, forcing
every element of `I` into `𝔪²` at the uninverted point `(X - (n + 1), Y_n, Z)`, where the local
ring of `Z_n` has cotangent dimension `3 > dim(𝒪_{Z_n, 𝔪})` and is therefore singular.
-/

namespace Mo124209SecA

open OMA.S_mo_124209

/-! ### Krull dimension invariance along injective integral extensions -/

lemma ringKrullDim_eq_of_injective_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hinj : Function.Injective f) (hint : f.IsIntegral) :
    ringKrullDim S = ringKrullDim R := by
  let _ : Algebra R S := f.toAlgebra
  have _ : Algebra.IsIntegral R S := ⟨hint⟩
  by_cases hnt : Nontrivial R
  · have _ : Nontrivial S := ⟨⟨f 0, f 1, fun h => zero_ne_one (hinj h)⟩⟩
    refine le_antisymm ?_ ?_
    · refine iSup_le fun s : LTSeries (PrimeSpectrum S) => ?_
      let t : LTSeries (PrimeSpectrum R) :=
        { length := s.length
          toFun := fun k => PrimeSpectrum.comap f (s k)
          step := fun k => by
            have hk : (s k.castSucc).asIdeal < (s k.succ).asIdeal := s.step k
            refine lt_of_le_of_ne (Ideal.comap_mono hk.le) fun heq => hk.ne ?_
            have _ : (s k.castSucc).asIdeal.IsPrime := (s k.castSucc).isPrime
            have _ : (s k.succ).asIdeal.IsPrime := (s k.succ).isPrime
            let P₁ : Ideal S := (s k.castSucc).asIdeal
            let P₂ : Ideal S := (s k.succ).asIdeal
            have hk12 : P₁ ≤ P₂ := hk.le
            have heq12 : Ideal.comap f P₁ = Ideal.comap f P₂ := heq
            let p₀ : Ideal R := Ideal.comap f P₁
            have _ : p₀.IsPrime := (s k.castSucc).isPrime.comap f
            let gq : R ⧸ p₀ →+* S ⧸ P₁ := Ideal.Quotient.lift p₀
              ((Ideal.Quotient.mk P₁).comp f) (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)
            let _ : Algebra (R ⧸ p₀) (S ⧸ P₁) := gq.toAlgebra
            have _ : Algebra.IsIntegral (R ⧸ p₀) (S ⧸ P₁) := ⟨fun y => by
              obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
              obtain ⟨pol, hmon, hev⟩ := hint b
              refine ⟨pol.map (Ideal.Quotient.mk p₀), hmon.map _, ?_⟩
              rw [Polynomial.eval₂_map]
              have hc : gq.comp (Ideal.Quotient.mk p₀) = (Ideal.Quotient.mk P₁).comp f :=
                RingHom.ext fun _ => rfl
              change Polynomial.eval₂ (gq.comp (Ideal.Quotient.mk p₀)) _ pol = 0
              rw [hc, ← Polynomial.hom_eval₂, hev, map_zero]⟩
            let Q₂ : Ideal (S ⧸ P₁) := Ideal.map (Ideal.Quotient.mk P₁) P₂
            have _ : Q₂.IsPrime := P₂.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
              (by simpa [Ideal.mk_ker] using hk12)
            have _ : Q₂.LiesOver (⊥ : Ideal (R ⧸ p₀)) := ⟨by
              ext u; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective u
              simp only [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap]
              refine ⟨fun hr => ?_, fun hr => ?_⟩
              · change Ideal.Quotient.mk P₁ (f r) ∈ Q₂
                rw [show p₀ = Ideal.comap f P₂ from heq12] at hr
                exact Ideal.mem_map_of_mem _ hr
              · obtain ⟨w, hw, hwr⟩ :=
                  (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hr
                have hfw : f r ∈ P₂ := by
                  have := P₂.add_mem hw (hk.le (Ideal.Quotient.eq.mp hwr.symm))
                  rwa [add_sub_cancel] at this
                change r ∈ Ideal.comap f P₁; rw [heq12]; exact hfw⟩
            have hQbot : Q₂ = ⊥ := Ideal.eq_bot_of_liesOver_bot (R ⧸ p₀) Q₂
            exact le_antisymm hk.le fun w hw => by
              have hm : Ideal.Quotient.mk P₁ w ∈ Q₂ := Ideal.mem_map_of_mem _ hw
              rwa [hQbot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hm }
      exact le_iSup (fun u : LTSeries (PrimeSpectrum R) => (u.length : WithBot ℕ∞)) t
    · refine iSup_le fun t : LTSeries (PrimeSpectrum R) => ?_
      have hlift : ∀ (m : ℕ) (g : Fin (m + 1) → PrimeSpectrum R),
          (∀ k : Fin m, (g k.castSucc).asIdeal < (g k.succ).asIdeal) →
          ∃ h : Fin (m + 1) → PrimeSpectrum S,
            (∀ k : Fin (m + 1), Ideal.comap (algebraMap R S) (h k).asIdeal = (g k).asIdeal) ∧
            (∀ k : Fin m, (h k.castSucc).asIdeal < (h k.succ).asIdeal) := by
        intro m
        induction m with
        | zero =>
          intro g _
          have _ : (g 0).asIdeal.IsPrime := (g 0).isPrime
          have hbot_le : Ideal.comap (algebraMap R S) (⊥ : Ideal S) ≤ (g 0).asIdeal := fun x hx => by
            rw [Ideal.mem_comap, Ideal.mem_bot] at hx
            rw [hinj (hx.trans (map_zero f).symm)]
            exact (g 0).asIdeal.zero_mem
          obtain ⟨P, _, hPp, hPcom⟩ :=
            Ideal.exists_ideal_over_prime_of_isIntegral (g 0).asIdeal (⊥ : Ideal S) hbot_le
          exact ⟨fun _ => ⟨P, hPp⟩, fun k => by have : k = 0 := Fin.ext (by omega); subst this; exact hPcom, fun k => Fin.elim0 k⟩
        | succ m ih =>
          intro g hg
          obtain ⟨h₀, hcom, hlt⟩ := ih (fun k => g k.castSucc) (fun k => hg k.castSucc)
          have _ : (g (Fin.last (m + 1))).asIdeal.IsPrime := (g (Fin.last (m + 1))).isPrime
          have hstep : (g (Fin.last m).castSucc).asIdeal < (g (Fin.last (m + 1))).asIdeal :=
            hg (Fin.last m)
          have hle_c : Ideal.comap (algebraMap R S) (h₀ (Fin.last m)).asIdeal ≤
              (g (Fin.last (m + 1))).asIdeal := (hcom (Fin.last m)).le.trans hstep.le
          obtain ⟨Q, hQle, hQp, hQcom⟩ :=
            Ideal.exists_ideal_over_prime_of_isIntegral (g (Fin.last (m + 1))).asIdeal
              (h₀ (Fin.last m)).asIdeal hle_c
          let h : Fin (m + 2) → PrimeSpectrum S := Fin.snoc h₀ ⟨Q, hQp⟩
          refine ⟨h, fun k => ?_, fun k => ?_⟩
          · refine Fin.lastCases ?_ (fun j => ?_) k
            · simp only [h, Fin.snoc_last]; exact hQcom
            · simp only [h, Fin.snoc_castSucc]; exact hcom j
          · refine Fin.lastCases ?_ (fun j => ?_) k
            · simp only [h, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
              refine lt_of_le_of_ne hQle fun heq => hstep.ne ?_
              rw [← hcom (Fin.last m), heq, hQcom]
            · simp only [h, Fin.snoc_castSucc, ← Fin.castSucc_succ]
              exact hlt j
      obtain ⟨h, _, hlt⟩ := hlift t.length t (fun k => t.step k)
      let s : LTSeries (PrimeSpectrum S) := ⟨t.length, h, hlt⟩
      exact le_iSup (fun u : LTSeries (PrimeSpectrum S) => (u.length : WithBot ℕ∞)) s
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have _ : Subsingleton S :=
      subsingleton_of_zero_eq_one (by simpa using congrArg f (Subsingleton.elim (0 : R) 1))
    rw [ringKrullDim_eq_bot_of_subsingleton, ringKrullDim_eq_bot_of_subsingleton]

/-! ### Nagata weight substitution and Noether normalization over a field -/

private def nagataPartSum (B : ℕ) {n : ℕ} (d : Fin (n + 1) →₀ ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin (n + 1), if (i : ℕ) < k then d i * B ^ (i : ℕ) else 0

private lemma nagataPartSum_succ (B : ℕ) {n : ℕ} (d : Fin (n + 1) →₀ ℕ) {k : ℕ}
    (hk : k < n + 1) :
    nagataPartSum B d (k + 1) = nagataPartSum B d k + d ⟨k, hk⟩ * B ^ k := by
  let ik : Fin (n + 1) := ⟨k, hk⟩
  unfold nagataPartSum
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ ik),
      ← Finset.sum_erase_add Finset.univ
        (fun i : Fin (n + 1) => if (i : ℕ) < k then d i * B ^ (i : ℕ) else 0)
        (Finset.mem_univ ik)]
  have h1 : (if (ik : ℕ) < k + 1 then d ik * B ^ (ik : ℕ) else 0) = d ik * B ^ k :=
    if_pos (Nat.lt_succ_self k)
  have h2 : (if (ik : ℕ) < k then d ik * B ^ (ik : ℕ) else 0) = 0 :=
    if_neg (Nat.lt_irrefl k)
  rw [h1, h2, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hne : (i : ℕ) ≠ k := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
  by_cases hlt : (i : ℕ) < k
  · rw [if_pos (Nat.lt_succ_of_lt hlt), if_pos hlt]
  · rw [if_neg (by omega), if_neg hlt]

private lemma nagataPartSum_lt (B : ℕ) {n : ℕ} (d : Fin (n + 1) →₀ ℕ) (hd : ∀ i, d i < B)
    (k : ℕ) (hk : k ≤ n + 1) : nagataPartSum B d k < B ^ k := by
  induction k with
  | zero => simp [nagataPartSum]
  | succ m ih =>
    rw [nagataPartSum_succ B d hk]
    have hprev := ih (Nat.le_of_succ_le hk)
    have hdm : d ⟨m, hk⟩ + 1 ≤ B := hd ⟨m, hk⟩
    calc nagataPartSum B d m + d ⟨m, hk⟩ * B ^ m
        < B ^ m + d ⟨m, hk⟩ * B ^ m := Nat.add_lt_add_right hprev _
      _ = (d ⟨m, hk⟩ + 1) * B ^ m := by ring
      _ ≤ B * B ^ m := Nat.mul_le_mul_right _ hdm
      _ = B ^ (m + 1) := (pow_succ' B m).symm

private def nagataWeight (B : ℕ) {n : ℕ} (d : Fin (n + 1) →₀ ℕ) : ℕ :=
  ∑ i : Fin (n + 1), d i * B ^ (i : ℕ)

private lemma nagataWeight_inj {B n : ℕ} {d₁ d₂ : Fin (n + 1) →₀ ℕ}
    (h₁ : ∀ i, d₁ i < B) (h₂ : ∀ i, d₂ i < B)
    (heq : nagataWeight B d₁ = nagataWeight B d₂) : d₁ = d₂ := by
  have haux : ∀ k : ℕ, k ≤ n + 1 →
      nagataPartSum B d₁ k = nagataPartSum B d₂ k →
      ∀ i : Fin (n + 1), (i : ℕ) < k → d₁ i = d₂ i := by
    intro k
    induction k with
    | zero => intro _ _ i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
      intro hm hsum
      rw [nagataPartSum_succ B d₁ hm, nagataPartSum_succ B d₂ hm] at hsum
      have hb₁ := nagataPartSum_lt B d₁ h₁ m (Nat.le_of_succ_le hm)
      have hb₂ := nagataPartSum_lt B d₂ h₂ m (Nat.le_of_succ_le hm)
      have hdm : d₁ ⟨m, hm⟩ = d₂ ⟨m, hm⟩ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (d₁ ⟨m, hm⟩ + 1) * B ^ m ≤ d₂ ⟨m, hm⟩ * B ^ m :=
            Nat.mul_le_mul_right _ hlt
          have : nagataPartSum B d₁ m + d₁ ⟨m, hm⟩ * B ^ m < d₂ ⟨m, hm⟩ * B ^ m :=
            lt_of_lt_of_le (by
              calc nagataPartSum B d₁ m + d₁ ⟨m, hm⟩ * B ^ m
                  < B ^ m + d₁ ⟨m, hm⟩ * B ^ m := Nat.add_lt_add_right hb₁ _
                _ = (d₁ ⟨m, hm⟩ + 1) * B ^ m := by ring) hle
          omega
        · have hle : (d₂ ⟨m, hm⟩ + 1) * B ^ m ≤ d₁ ⟨m, hm⟩ * B ^ m :=
            Nat.mul_le_mul_right _ hgt
          have : nagataPartSum B d₂ m + d₂ ⟨m, hm⟩ * B ^ m < d₁ ⟨m, hm⟩ * B ^ m :=
            lt_of_lt_of_le (by
              calc nagataPartSum B d₂ m + d₂ ⟨m, hm⟩ * B ^ m
                  < B ^ m + d₂ ⟨m, hm⟩ * B ^ m := Nat.add_lt_add_right hb₂ _
                _ = (d₂ ⟨m, hm⟩ + 1) * B ^ m := by ring) hle
          omega
      have hsum' : nagataPartSum B d₁ m = nagataPartSum B d₂ m := by
        rw [hdm] at hsum; omega
      intro i hi
      by_cases him : (i : ℕ) = m
      · have : i = ⟨m, hm⟩ := Fin.ext him
        rw [this]; exact hdm
      · exact ih (Nat.le_of_succ_le hm) hsum' i (by omega)
  have hfull : ∀ d : Fin (n + 1) →₀ ℕ, nagataPartSum B d (n + 1) = nagataWeight B d := fun d =>
    Finset.sum_congr rfl fun i _ => if_pos i.isLt
  ext i
  exact haux (n + 1) le_rfl (by rw [hfull, hfull, heq]) i i.isLt

private lemma poly_top_mul {R : Type*} [CommSemiring R] (p₁ p₂ : Polynomial R) (m₁ m₂ : ℕ)
    (c₁ : p₁.coeff m₁ = 1) (z₁ : ∀ k > m₁, p₁.coeff k = 0)
    (c₂ : p₂.coeff m₂ = 1) (z₂ : ∀ k > m₂, p₂.coeff k = 0) :
    (p₁ * p₂).coeff (m₁ + m₂) = 1 ∧ ∀ k > m₁ + m₂, (p₁ * p₂).coeff k = 0 := by
  constructor
  · rw [Polynomial.coeff_mul, Finset.sum_eq_single (m₁, m₂)]
    · rw [c₁, c₂, mul_one]
    · rintro ⟨u, v⟩ huv hne
      rw [Finset.mem_antidiagonal] at huv
      by_cases hu : m₁ < u
      · rw [z₁ u hu, zero_mul]
      · have hv : m₂ < v := by
          by_contra hnv; exact hne (Prod.ext (by omega) (by omega))
        rw [z₂ v hv, mul_zero]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : m₁ + m₂ = m₁ + m₂)) h
  · intro k hk
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ⟨u, v⟩ huv => ?_
    rw [Finset.mem_antidiagonal] at huv
    by_cases hu : m₁ < u
    · rw [z₁ u hu, zero_mul]
    · rw [z₂ v (by omega), mul_zero]

private lemma poly_top_C_add_X_pow {R : Type*} [CommSemiring R] (a : R) (r t : ℕ) (hr : 0 < r) :
    ((Polynomial.C a + Polynomial.X ^ r) ^ t).coeff (t * r) = 1 ∧
    ∀ k > t * r, ((Polynomial.C a + Polynomial.X ^ r) ^ t).coeff k = 0 := by
  have hbase : (Polynomial.C a + Polynomial.X ^ r).coeff r = 1 ∧
      ∀ k > r, (Polynomial.C a + Polynomial.X ^ r).coeff k = 0 := by
    constructor
    · rw [Polynomial.coeff_add, Polynomial.coeff_C, if_neg (Nat.ne_of_gt hr),
        Polynomial.coeff_X_pow, if_pos rfl, zero_add]
    · intro k hk
      rw [Polynomial.coeff_add, Polynomial.coeff_C, if_neg (Nat.ne_of_gt (lt_trans hr hk)),
        Polynomial.coeff_X_pow, if_neg (Nat.ne_of_gt hk), zero_add]
  induction t with
  | zero =>
    refine ⟨by simp, fun k hk => ?_⟩
    rw [zero_mul] at hk
    rw [pow_zero, Polynomial.coeff_one, if_neg (Nat.ne_of_gt hk)]
  | succ t ih =>
    rw [pow_succ, Nat.succ_mul]
    exact poly_top_mul _ _ (t * r) r ih.1 ih.2 hbase.1 hbase.2

private lemma nagata_monic_aut {K : Type*} [Field K] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K) (hf : f ≠ 0) :
    ∃ (σ : MvPolynomial (Fin (n + 1)) K ≃ₐ[K] MvPolynomial (Fin (n + 1)) K)
      (c : K) (m : ℕ),
      c ≠ 0 ∧
      ((MvPolynomial.finSuccEquiv K n) (σ f)).coeff m = MvPolynomial.C c ∧
      (∀ k > m, ((MvPolynomial.finSuccEquiv K n) (σ f)).coeff k = 0) ∧
      (f.totalDegree ≠ 0 → 0 < m) := by
  let B : ℕ := f.totalDegree + 1
  have hB : ∀ d ∈ f.support, ∀ i : Fin (n + 1), d i < B := by
    intro d hd i
    have hsum : d.sum (fun _ e => e) = ∑ j : Fin (n + 1), d j :=
      Finset.sum_subset (Finset.subset_univ d.support)
        (fun j _ hj => Finsupp.notMem_support_iff.mp hj)
    have hle : d i ≤ f.totalDegree :=
      le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
        (hsum ▸ Finset.le_sup (f := fun s : Fin (n + 1) →₀ ℕ => s.sum fun _ e => e) hd)
    exact Nat.lt_succ_of_le hle
  let φ : MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin (n + 1)) K :=
    MvPolynomial.aeval (fun i : Fin (n + 1) =>
      Fin.cases (MvPolynomial.X (0 : Fin (n + 1)))
        (fun j : Fin n => MvPolynomial.X j.succ + MvPolynomial.X 0 ^ (B ^ (j.succ : ℕ))) i)
  let ψ : MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin (n + 1)) K :=
    MvPolynomial.aeval (fun i : Fin (n + 1) =>
      Fin.cases (MvPolynomial.X (0 : Fin (n + 1)))
        (fun j : Fin n => MvPolynomial.X j.succ - MvPolynomial.X 0 ^ (B ^ (j.succ : ℕ))) i)
  have hφψ : φ.comp ψ = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext; intro i; refine Fin.cases ?_ ?_ i <;> simp [φ, ψ]
  have hψφ : ψ.comp φ = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext; intro i; refine Fin.cases ?_ ?_ i <;> simp [φ, ψ]
  let σ : MvPolynomial (Fin (n + 1)) K ≃ₐ[K] MvPolynomial (Fin (n + 1)) K :=
    AlgEquiv.ofAlgHom φ ψ hφψ hψφ
  let e := MvPolynomial.finSuccEquiv K n
  obtain ⟨d₀, hd₀, hmax⟩ :=
    f.support.exists_max_image (nagataWeight B) (MvPolynomial.support_nonempty.mpr hf)
  let m := nagataWeight B d₀
  have hmon : ∀ d : Fin (n + 1) →₀ ℕ,
      (e (σ (MvPolynomial.monomial d 1))).coeff (nagataWeight B d) = 1 ∧
      ∀ k > nagataWeight B d, (e (σ (MvPolynomial.monomial d 1))).coeff k = 0 := by
    intro d
    have hexpand : e (σ (MvPolynomial.monomial d 1)) =
        Polynomial.X ^ (d 0) *
          ∏ j : Fin n, (Polynomial.C (MvPolynomial.X j) +
            Polynomial.X ^ (B ^ (j.succ : ℕ))) ^ (d j.succ) := by
      have h1 : σ (MvPolynomial.monomial d 1) =
          ∏ i : Fin (n + 1),
            (Fin.cases (MvPolynomial.X (0 : Fin (n + 1)))
              (fun j : Fin n => MvPolynomial.X j.succ +
                MvPolynomial.X 0 ^ (B ^ (j.succ : ℕ))) i) ^ (d i) := by
        change φ (MvPolynomial.monomial d 1) = _
        rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
        exact Finset.prod_subset (Finset.subset_univ d.support)
          (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, pow_zero])
      rw [h1, map_prod, Fin.prod_univ_succ]
      congr 1
      · simp [e, MvPolynomial.finSuccEquiv_X_zero]
      · refine Finset.prod_congr rfl fun j _ => ?_
        simp [e, MvPolynomial.finSuccEquiv_X_succ, MvPolynomial.finSuccEquiv_X_zero]
    have hw : nagataWeight B d = d 0 + ∑ j : Fin n, d j.succ * B ^ (j.succ : ℕ) := by
      simp [nagataWeight, Fin.sum_univ_succ]
    have hprod : ∀ s : Finset (Fin n),
        (∏ j ∈ s, (Polynomial.C (MvPolynomial.X j : MvPolynomial (Fin n) K) +
          Polynomial.X ^ (B ^ (j.succ : ℕ))) ^ (d j.succ)).coeff
            (∑ j ∈ s, d j.succ * B ^ (j.succ : ℕ)) = 1 ∧
        ∀ k > (∑ j ∈ s, d j.succ * B ^ (j.succ : ℕ)),
          (∏ j ∈ s, (Polynomial.C (MvPolynomial.X j : MvPolynomial (Fin n) K) +
            Polynomial.X ^ (B ^ (j.succ : ℕ))) ^ (d j.succ)).coeff k = 0 := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        refine ⟨by simp, fun k hk => ?_⟩
        simp only [Finset.prod_empty]
        simp only [Finset.sum_empty] at hk
        rw [Polynomial.coeff_one, if_neg (Nat.ne_of_gt hk)]
      | cons j s hjs ihs =>
        rw [Finset.prod_cons, Finset.sum_cons]
        have hj := poly_top_C_add_X_pow (MvPolynomial.X j : MvPolynomial (Fin n) K)
          (B ^ (j.succ : ℕ)) (d j.succ) (pow_pos (Nat.succ_pos _) _)
        exact poly_top_mul _ _ _ _ hj.1 hj.2 ihs.1 ihs.2
    have hX : (Polynomial.X ^ (d 0) : Polynomial (MvPolynomial (Fin n) K)).coeff (d 0) = 1 ∧
        ∀ k > d 0, (Polynomial.X ^ (d 0) : Polynomial (MvPolynomial (Fin n) K)).coeff k = 0 :=
      ⟨by rw [Polynomial.coeff_X_pow, if_pos rfl],
       fun k hk => by rw [Polynomial.coeff_X_pow, if_neg (Nat.ne_of_gt hk)]⟩
    rw [hexpand, hw]
    exact poly_top_mul _ _ _ _ hX.1 hX.2 (hprod Finset.univ).1 (hprod Finset.univ).2
  refine ⟨σ, MvPolynomial.coeff d₀ f, m, MvPolynomial.mem_support_iff.mp hd₀, ?_, ?_, ?_⟩
  · conv_lhs => rw [f.as_sum]
    simp only [map_sum, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single d₀]
    · have hsmul : MvPolynomial.monomial d₀ (MvPolynomial.coeff d₀ f) =
          MvPolynomial.coeff d₀ f • MvPolynomial.monomial d₀ 1 := by
        simp [MvPolynomial.smul_monomial]
      rw [hsmul, map_smul, map_smul, Polynomial.coeff_smul, (hmon d₀).1,
        Algebra.smul_def, mul_one]
      rfl
    · intro d hd hne
      have hsmul : MvPolynomial.monomial d (MvPolynomial.coeff d f) =
          MvPolynomial.coeff d f • MvPolynomial.monomial d 1 := by
        simp [MvPolynomial.smul_monomial]
      rw [hsmul, map_smul, map_smul, Polynomial.coeff_smul]
      have hlt : nagataWeight B d < m := lt_of_le_of_ne (hmax d hd) fun heq =>
        hne (nagataWeight_inj (hB d hd) (hB d₀ hd₀) heq)
      rw [(hmon d).2 m hlt, smul_zero]
    · intro h; exact absurd hd₀ h
  · intro k hk
    conv_lhs => rw [f.as_sum]
    simp only [map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hsmul : MvPolynomial.monomial d (MvPolynomial.coeff d f) =
        MvPolynomial.coeff d f • MvPolynomial.monomial d 1 := by
      simp [MvPolynomial.smul_monomial]
    rw [hsmul, map_smul, map_smul, Polynomial.coeff_smul,
      (hmon d).2 k (lt_of_le_of_lt (hmax d hd) hk), smul_zero]
  · intro htd
    have ⟨d, hd, hdnz⟩ : ∃ d ∈ f.support, d ≠ 0 := by
      by_contra hall
      apply htd
      rw [MvPolynomial.totalDegree]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd => ?_)
      have hd0 : d = 0 := by by_contra h; exact hall ⟨d, hd, h⟩
      rw [hd0]; simp
    obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), 0 < d i := by
      by_contra h
      refine hdnz (Finsupp.ext fun i => Nat.eq_zero_of_le_zero ?_)
      by_contra hpos; exact h ⟨i, Nat.lt_of_not_ge hpos⟩
    have hpos : 0 < nagataWeight B d :=
      lt_of_lt_of_le (Nat.mul_pos hi (pow_pos (Nat.succ_pos f.totalDegree) (i : ℕ)))
        (Finset.single_le_sum (f := fun j : Fin (n + 1) => d j * B ^ (j : ℕ))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    exact lt_of_lt_of_le hpos (hmax d hd)

private lemma poly_monic_of_top {R : Type*} [CommRing R] [Nontrivial R]
    (q : Polynomial R) (u : R) (m : ℕ) (hlead : q.coeff m * u = 1)
    (hhigh : ∀ k > m, q.coeff k = 0) :
    (Polynomial.C u * q).Monic ∧ (Polynomial.C u * q).natDegree = m := by
  let p := Polynomial.C u * q
  have hdeg_le : p.natDegree ≤ m := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
    rw [Polynomial.coeff_C_mul, hhigh k hk, mul_zero]
  have hpm : p.coeff m = 1 := by rw [Polynomial.coeff_C_mul, mul_comm, hlead]
  have hdeg : p.natDegree = m :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hpm]; exact one_ne_zero))
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hpm], hdeg⟩

private lemma eval₂_finSuccEquiv {K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A]
    {n : ℕ} (φ' : MvPolynomial (Fin (n + 1)) K →ₐ[K] A) (q : MvPolynomial (Fin (n + 1)) K) :
    Polynomial.eval₂ (φ'.comp (MvPolynomial.rename Fin.succ)).toRingHom
      (φ' (MvPolynomial.X 0)) (MvPolynomial.finSuccEquiv K n q) = φ' q := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    have hc : MvPolynomial.finSuccEquiv K n (MvPolynomial.C a) =
        Polynomial.C (MvPolynomial.C a) := by
      change MvPolynomial.finSuccEquiv K n (algebraMap K _ a) = _
      rw [AlgEquiv.commutes]; rfl
    rw [hc, Polynomial.eval₂_C]
    change (φ'.comp (MvPolynomial.rename Fin.succ)) (algebraMap K _ a) = φ' (algebraMap K _ a)
    rw [AlgHom.commutes, AlgHom.commutes]
  | add q₁ q₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.eval₂_add, ih₁, ih₂, map_add]
  | mul_X q i ih =>
    rw [map_mul, Polynomial.eval₂_mul, ih, map_mul]
    congr 1
    refine Fin.cases ?_ ?_ i
    · rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.eval₂_X]
    · intro j
      rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.eval₂_C]
      simp

private lemma noether_step {K A : Type*} [Field K] [CommRing A] [Nontrivial A] [Algebra K A]
    {n : ℕ} (φ : MvPolynomial (Fin (n + 1)) K →ₐ[K] A) (hsurj : Function.Surjective φ)
    (f : MvPolynomial (Fin (n + 1)) K) (hf : f ≠ 0) (hk : φ f = 0) :
    ∃ ψ : MvPolynomial (Fin n) K →ₐ[K] A, RingHom.IsIntegral ψ.toRingHom := by
  obtain ⟨σ, c, m, hc, hlead, hhigh, _⟩ := nagata_monic_aut f hf
  let φ' : MvPolynomial (Fin (n + 1)) K →ₐ[K] A := φ.comp σ.symm.toAlgHom
  let ψ : MvPolynomial (Fin n) K →ₐ[K] A := φ'.comp (MvPolynomial.rename Fin.succ)
  refine ⟨ψ, ?_⟩
  have hmc : ((MvPolynomial.finSuccEquiv K n) (σ f)).coeff m * MvPolynomial.C c⁻¹ = 1 := by
    rw [hlead, ← map_mul, mul_inv_cancel₀ hc, map_one]
  obtain ⟨hpmon, _⟩ := poly_monic_of_top _ _ m hmc hhigh
  have hx₀ : RingHom.IsIntegralElem ψ.toRingHom (φ' (MvPolynomial.X 0)) := by
    refine ⟨Polynomial.C (MvPolynomial.C c⁻¹) * MvPolynomial.finSuccEquiv K n (σ f), hpmon, ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, eval₂_finSuccEquiv]
    have h0 : φ' (σ f) = 0 := by simp [φ', hk]
    rw [h0, mul_zero]
  intro a
  obtain ⟨q, rfl⟩ := (hsurj.comp σ.symm.surjective) a
  change RingHom.IsIntegralElem ψ.toRingHom (φ' q)
  induction q using MvPolynomial.induction_on with
  | C r =>
    have : φ' (MvPolynomial.C r) = ψ (MvPolynomial.C r) :=
      (φ'.commutes r).trans (ψ.commutes r).symm
    rw [this]; exact RingHom.isIntegralElem_map ψ.toRingHom (x := MvPolynomial.C r)
  | add q₁ q₂ ih₁ ih₂ => rw [map_add φ']; exact RingHom.IsIntegralElem.add _ ih₁ ih₂
  | mul_X q i ih =>
    rw [map_mul φ']
    refine RingHom.IsIntegralElem.mul _ ih (Fin.cases hx₀ (fun j => ?_) i)
    have : φ' (MvPolynomial.X j.succ) = ψ (MvPolynomial.X j) := by simp [ψ]
    rw [this]; exact RingHom.isIntegralElem_map ψ.toRingHom (x := MvPolynomial.X j)

/-- Noether normalization over any field `K`. -/
theorem noether_normalization {K A : Type*} [Field K] [CommRing A] [Nontrivial A] [Algebra K A]
    (hft : Algebra.FiniteType K A) :
    ∃ (d : ℕ) (ι : MvPolynomial (Fin d) K →ₐ[K] A),
      Function.Injective ι ∧ RingHom.IsIntegral ι.toRingHom := by
  obtain ⟨n₀, φ₀, hsurj₀⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
  have hrec : ∀ (n : ℕ) (ψ : MvPolynomial (Fin n) K →ₐ[K] A),
      RingHom.IsIntegral ψ.toRingHom →
      ∃ (d : ℕ) (ι : MvPolynomial (Fin d) K →ₐ[K] A),
        Function.Injective ι ∧ RingHom.IsIntegral ι.toRingHom := by
    intro n
    induction n with
    | zero =>
      intro ψ hint
      refine ⟨0, ψ, ?_, hint⟩
      intro p q hpq
      rw [MvPolynomial.eq_C_of_isEmpty p, MvPolynomial.eq_C_of_isEmpty q] at hpq ⊢
      have hpq' : algebraMap K A (MvPolynomial.coeff 0 p) =
          algebraMap K A (MvPolynomial.coeff 0 q) :=
        (ψ.commutes _).symm.trans (hpq.trans (ψ.commutes _))
      rw [(algebraMap K A).injective hpq']
    | succ m ih =>
      intro ψ hint
      by_cases hinj : Function.Injective ψ
      · exact ⟨m + 1, ψ, hinj, hint⟩
      · have ⟨f, hf, hkf⟩ : ∃ f : MvPolynomial (Fin (m + 1)) K, f ≠ 0 ∧ ψ f = 0 := by
          by_contra hall
          refine hinj ((injective_iff_map_eq_zero ψ).mpr fun f hkf => ?_)
          by_contra hf; exact hall ⟨f, hf, hkf⟩
        let B := ψ.range
        let ψB : MvPolynomial (Fin (m + 1)) K →ₐ[K] B := ψ.rangeRestrict
        obtain ⟨θB, hintB⟩ :=
          noether_step ψB ψ.rangeRestrict_surjective f hf (Subtype.ext hkf)
        let θ : MvPolynomial (Fin m) K →ₐ[K] A := B.val.comp θB
        have hint_val : RingHom.IsIntegral B.val.toRingHom := fun a => by
          obtain ⟨p, hp, hev⟩ := hint a
          refine ⟨p.map ψB.toRingHom, hp.map _, ?_⟩
          rw [Polynomial.eval₂_map]; exact hev
        exact ih θ (RingHom.IsIntegral.trans _ _ hintB hint_val)
  exact hrec n₀ φ₀ (fun a => by
    obtain ⟨p, rfl⟩ := hsurj₀ a
    exact RingHom.isIntegralElem_map φ₀.toRingHom (x := p))

lemma ringKrullDim_eq_of_noether {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {d : ℕ} (ι : MvPolynomial (Fin d) K →ₐ[K] A)
    (hinj : Function.Injective ι) (hint : RingHom.IsIntegral ι.toRingHom) :
    ringKrullDim A = (d : WithBot ℕ∞) := by
  rw [ringKrullDim_eq_of_injective_isIntegral ι.toRingHom hinj hint,
    MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field K,
    Nat.card_fin, zero_add]

lemma ringKrullDim_mvPoly_quot_singleton {K : Type*} [Field K] {d : ℕ}
    (f : MvPolynomial (Fin (d + 1)) K) (hf : f ≠ 0) (hnu : ¬ IsUnit f) :
    ringKrullDim (MvPolynomial (Fin (d + 1)) K ⧸ Ideal.span {f}) = (d : WithBot ℕ∞) := by
  have htd : f.totalDegree ≠ 0 := fun h0 => by
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
    have hc : MvPolynomial.coeff 0 f ≠ 0 := fun hc0 => hf (by rw [h0, hc0, map_zero])
    exact hnu (by rw [h0]; exact (IsUnit.mk0 _ hc).map MvPolynomial.C)
  obtain ⟨σ, c, m, hc, hlead, hhigh, hmpos⟩ := nagata_monic_aut f hf
  have hm : 0 < m := hmpos htd
  let Q := MvPolynomial (Fin (d + 1)) K ⧸ Ideal.span {f}
  have hntQ : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr
    (fun htop => hnu (Ideal.span_singleton_eq_top.mp htop))
  let e := MvPolynomial.finSuccEquiv K d
  let mkQ : MvPolynomial (Fin (d + 1)) K →ₐ[K] Q := Ideal.Quotient.mkₐ K (Ideal.span {f})
  let mk' : MvPolynomial (Fin (d + 1)) K →ₐ[K] Q := mkQ.comp σ.symm.toAlgHom
  let ι : MvPolynomial (Fin d) K →ₐ[K] Q := mk'.comp (MvPolynomial.rename Fin.succ)
  have hmc : (e (σ f)).coeff m * MvPolynomial.C c⁻¹ = 1 := by
    rw [hlead, ← map_mul, mul_inv_cancel₀ hc, map_one]
  obtain ⟨hpmonic, hdeg⟩ := poly_monic_of_top (e (σ f)) (MvPolynomial.C c⁻¹) m hmc hhigh
  let p : Polynomial (MvPolynomial (Fin d) K) := Polynomial.C (MvPolynomial.C c⁻¹) * e (σ f)
  have hinj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hr)
    have hg' : MvPolynomial.rename Fin.succ r = σ f * σ g := by
      have := congrArg σ hg; simpa [map_mul] using this
    have hlhs : ∀ s : MvPolynomial (Fin d) K, e (MvPolynomial.rename Fin.succ s) = Polynomial.C s :=
      fun s => by
        induction s using MvPolynomial.induction_on with
        | C a =>
          rw [MvPolynomial.rename_C]
          change MvPolynomial.finSuccEquiv K d (algebraMap K _ a) = _
          rw [AlgEquiv.commutes]; rfl
        | add r₁ r₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add]
        | mul_X s j ih =>
          rw [map_mul, map_mul, ih, MvPolynomial.rename_X, MvPolynomial.finSuccEquiv_X_succ,
            map_mul]
    set q₂ : Polynomial (MvPolynomial (Fin d) K) := Polynomial.C (MvPolynomial.C c) * e (σ g)
    have hg'' : Polynomial.C r = p * q₂ := by
      have := congrArg e hg'
      rw [hlhs r, map_mul] at this
      rw [this]
      have hcc : Polynomial.C (MvPolynomial.C c⁻¹) * Polynomial.C (MvPolynomial.C c) =
          (1 : Polynomial (MvPolynomial (Fin d) K)) := by
        rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, map_one]
      calc e (σ f) * e (σ g)
          = (Polynomial.C (MvPolynomial.C c⁻¹) * Polynomial.C (MvPolynomial.C c)) *
              (e (σ f) * e (σ g)) := by rw [hcc, one_mul]
        _ = p * q₂ := by simp only [p, q₂]; ring
    by_contra hr0
    have hq₂ : q₂ ≠ 0 := fun h0 => hr0 (Polynomial.C_eq_zero.mp (by rw [hg'', h0, mul_zero]))
    have hd1 : (Polynomial.C r).natDegree = p.natDegree + q₂.natDegree := by
      rw [hg'']; exact hpmonic.natDegree_mul' hq₂
    rw [Polynomial.natDegree_C, hdeg] at hd1
    omega
  have hint : RingHom.IsIntegral ι.toRingHom := by
    have hx₀ : RingHom.IsIntegralElem ι.toRingHom (mk' (MvPolynomial.X 0)) := by
      refine ⟨p, hpmonic, ?_⟩
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, eval₂_finSuccEquiv]
      have hz : mk' (σ f) = 0 := by
        change Ideal.Quotient.mk (Ideal.span {f}) (σ.symm (σ f)) = 0
        rw [AlgEquiv.symm_apply_apply]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [hz, mul_zero]
    intro a
    obtain ⟨q, rfl⟩ := (Ideal.Quotient.mk_surjective.comp σ.symm.surjective) a
    change RingHom.IsIntegralElem ι.toRingHom (mk' q)
    induction q using MvPolynomial.induction_on with
    | C r =>
      have : mk' (MvPolynomial.C r) = ι (MvPolynomial.C r) :=
        (mk'.commutes r).trans (ι.commutes r).symm
      rw [this]; exact RingHom.isIntegralElem_map ι.toRingHom (x := MvPolynomial.C r)
    | add q₁ q₂ ih₁ ih₂ => rw [map_add mk']; exact RingHom.IsIntegralElem.add _ ih₁ ih₂
    | mul_X q i ih =>
      rw [map_mul mk']
      exact RingHom.IsIntegralElem.mul _ ih (Fin.cases hx₀
        (fun j => by
          have h : mk' (MvPolynomial.X j.succ) = ι (MvPolynomial.X j) := by simp [ι]
          rw [h]; exact RingHom.isIntegralElem_map ι.toRingHom (x := MvPolynomial.X j)) i)
  exact ringKrullDim_eq_of_noether ι hinj hint

lemma ringKrullDim_quot_of_saturated_bot {K D : Type*} [Field K] [CommRing D] [IsDomain D]
    [Algebra K D] (hft : Algebra.FiniteType K D) {d : ℕ}
    (hdim : ringKrullDim D = (d : WithBot ℕ∞))
    (q : Ideal D) [hq : q.IsPrime] (hbot : (⊥ : Ideal D) < q)
    (hsat : ¬ ∃ r : Ideal D, r.IsPrime ∧ (⊥ : Ideal D) < r ∧ r < q) :
    1 ≤ d ∧ ringKrullDim (D ⧸ q) = ((d - 1 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨d', ι, hinj, hint⟩ := noether_normalization hft
  have hdd' : d' = d := by
    have h1 := ringKrullDim_eq_of_noether ι hinj hint
    rw [hdim] at h1
    exact_mod_cast h1.symm
  subst hdd'
  let P := MvPolynomial (Fin d') K
  let algPD : Algebra P D := ι.toRingHom.toAlgebra
  let _ : Algebra P D := algPD
  have hIPD : Algebra.IsIntegral P D := ⟨hint⟩
  have hFPD : FaithfulSMul P D := (faithfulSMul_iff_algebraMap_injective P D).mpr hinj
  let q₀ : Ideal P := Ideal.comap (algebraMap P D) q
  have hq₀p : q₀.IsPrime := hq.comap _
  have hq₀_ne : q₀ ≠ ⊥ := fun h0 => by
    have hlo : q.LiesOver (⊥ : Ideal P) := ⟨h0.symm⟩
    exact hbot.ne (Ideal.eq_bot_of_liesOver_bot P q).symm
  have hd'_pos : 1 ≤ d' := by
    rcases d' with _ | m
    · exfalso
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq₀_ne
      rw [MvPolynomial.eq_C_of_isEmpty x] at hx hx0
      have hc : MvPolynomial.coeff 0 x ≠ 0 := fun h => hx0 (by rw [h, map_zero])
      exact hq₀p.ne_top (Ideal.eq_top_of_isUnit_mem q₀ hx
        ((IsUnit.mk0 _ hc).map MvPolynomial.C))
    · exact Nat.succ_le_succ (Nat.zero_le m)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d' = m + 1 := ⟨d' - 1, (Nat.sub_add_cancel hd'_pos).symm⟩
  refine ⟨hd'_pos, ?_⟩
  simp only [Nat.add_sub_cancel]
  obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq₀_ne
  obtain ⟨p₀, hp₀prime, hp₀mem⟩ : ∃ p₀ : P, Prime p₀ ∧ p₀ ∈ q₀ := by
    obtain ⟨factors, hprod⟩ := WfDvdMonoid.exists_factors g hg0
    have hmem_prod : factors.prod ∈ q₀ := by
      obtain ⟨u, hu⟩ := hprod.2
      have hfac : factors.prod = g * (↑u⁻¹ : P) := by
        rw [← hu, mul_assoc, Units.mul_inv, mul_one]
      rw [hfac]; exact q₀.mul_mem_right _ hg
    obtain ⟨p₀, hp₀f, hp₀q⟩ := (hq₀p.multiset_prod_mem_iff_exists_mem factors).mp hmem_prod
    exact ⟨p₀, UniqueFactorizationMonoid.irreducible_iff_prime.mp (hprod.1 p₀ hp₀f), hp₀q⟩
  have hp₀I : (Ideal.span ({p₀} : Set P)).IsPrime :=
    (Ideal.span_singleton_prime hp₀prime.ne_zero).mpr hp₀prime
  have hspan_eq : Ideal.span ({p₀} : Set P) = q₀ := by
    have hle : Ideal.span ({p₀} : Set P) ≤ q₀ := (Ideal.span_singleton_le_iff_mem q₀).mpr hp₀mem
    by_contra hne
    have hlt : Ideal.span ({p₀} : Set P) < q₀ := lt_of_le_of_ne hle hne
    have hlo : q.LiesOver q₀ := ⟨rfl⟩
    obtain ⟨r, hrlt, hrp, hrover⟩ := Ideal.exists_ideal_lt_liesOver_of_lt q hlt
    have hrlies : Ideal.comap (algebraMap P D) r = Ideal.span ({p₀} : Set P) := hrover.over.symm
    have hrbot : (⊥ : Ideal D) < r := lt_of_le_of_ne bot_le fun h => by
      rw [← h] at hrlies
      have hmem : p₀ ∈ Ideal.comap (algebraMap P D) (⊥ : Ideal D) := by
        rw [hrlies]; exact Ideal.subset_span rfl
      rw [Ideal.mem_comap, Ideal.mem_bot] at hmem
      exact hp₀prime.ne_zero (hinj (hmem.trans (map_zero _).symm))
    exact hsat ⟨r, hrp, hrbot, hrlt⟩
  let j : P ⧸ q₀ →+* D ⧸ q :=
    Ideal.Quotient.lift q₀ ((Ideal.Quotient.mk q).comp (algebraMap P D))
      (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  have hj_inj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hqa : algebraMap P D a ∈ q := Ideal.Quotient.eq_zero_iff_mem.mp hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hqa
  have hj_int : j.IsIntegral := fun y => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨pol, hmon, hev⟩ := hint b
    refine ⟨pol.map (Ideal.Quotient.mk q₀), hmon.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : j.comp (Ideal.Quotient.mk q₀) = (Ideal.Quotient.mk q).comp (algebraMap P D) :=
      RingHom.ext fun _ => rfl
    rw [hcomp, ← Polynomial.hom_eval₂]
    change Ideal.Quotient.mk q (Polynomial.eval₂ ι.toRingHom b pol) = 0
    rw [hev, map_zero]
  rw [ringKrullDim_eq_of_injective_isIntegral j hj_inj hj_int, ← hspan_eq]
  exact ringKrullDim_mvPoly_quot_singleton p₀ hp₀prime.ne_zero hp₀prime.not_isUnit

/-- Every finitely generated algebra over a field `K` is catenary. -/
theorem isCatenaryRing_of_finiteType_field {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [hft : Algebra.FiniteType K A] : IsCatenaryRing A := by
  have _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have hdim_quot : ∀ p : PrimeSpectrum A, ∃ d : ℕ,
      ringKrullDim (A ⧸ p.asIdeal) = (d : WithBot ℕ∞) := fun p => by
    have hp : p.asIdeal.IsPrime := p.isPrime
    have hft_p : Algebra.FiniteType K (A ⧸ p.asIdeal) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K p.asIdeal)
        Ideal.Quotient.mk_surjective
    obtain ⟨d, ι, hinj, hint⟩ := noether_normalization hft_p
    exact ⟨d, ringKrullDim_eq_of_noether ι hinj hint⟩
  have hstep_lt : ∀ p q : PrimeSpectrum A, p.asIdeal < q.asIdeal →
      ∀ dp dq : ℕ, ringKrullDim (A ⧸ p.asIdeal) = (dp : WithBot ℕ∞) →
        ringKrullDim (A ⧸ q.asIdeal) = (dq : WithBot ℕ∞) → dq < dp := by
    intro p q hlt dp dq hdp hdq
    have hp : p.asIdeal.IsPrime := p.isPrime
    have hq : q.asIdeal.IsPrime := q.isPrime
    let qp : Ideal (A ⧸ p.asIdeal) := Ideal.map (Ideal.Quotient.mk p.asIdeal) q.asIdeal
    have hqpp : qp.IsPrime :=
      q.asIdeal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by simpa [Ideal.mk_ker] using hlt.le)
    have hqp_ne : qp ≠ ⊥ := fun h0 => by
      obtain ⟨x, hxq, hxp⟩ := SetLike.exists_of_lt hlt
      have hmem : Ideal.Quotient.mk p.asIdeal x ∈ qp := Ideal.mem_map_of_mem _ hxq
      rw [h0, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem
      exact hxp hmem
    obtain ⟨x, hxq, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hqp_ne
    have hdom : IsDomain (A ⧸ p.asIdeal) := Ideal.Quotient.isDomain p.asIdeal
    have hle1 : ringKrullDim ((A ⧸ p.asIdeal) ⧸ qp) + 1 ≤ ringKrullDim (A ⧸ p.asIdeal) := by
      exact (add_le_add_left (ringKrullDim_le_of_surjective _
        (Ideal.Quotient.factor_surjective ((Ideal.span_singleton_le_iff_mem qp).mpr hxq))) 1).trans
        (ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hx0))
    rw [ringKrullDim_eq_of_ringEquiv
      (DoubleQuot.quotQuotEquivQuotOfLE hlt.le), hdq, hdp] at hle1
    have hle2 : dq + 1 ≤ dp := by exact_mod_cast hle1
    omega
  have hstep_sat : ∀ p q : PrimeSpectrum A, p.asIdeal < q.asIdeal →
      (¬ ∃ r : PrimeSpectrum A, p.asIdeal < r.asIdeal ∧ r.asIdeal < q.asIdeal) →
      ∀ dp dq : ℕ, ringKrullDim (A ⧸ p.asIdeal) = (dp : WithBot ℕ∞) →
        ringKrullDim (A ⧸ q.asIdeal) = (dq : WithBot ℕ∞) → dp = dq + 1 := by
    intro p q hlt hsat dp dq hdp hdq
    have hp : p.asIdeal.IsPrime := p.isPrime
    have hq : q.asIdeal.IsPrime := q.isPrime
    have hft_p : Algebra.FiniteType K (A ⧸ p.asIdeal) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K p.asIdeal)
        Ideal.Quotient.mk_surjective
    let mkp := Ideal.Quotient.mk p.asIdeal
    let qp : Ideal (A ⧸ p.asIdeal) := Ideal.map mkp q.asIdeal
    have hqpp : qp.IsPrime :=
      q.asIdeal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by simpa [Ideal.mk_ker] using hlt.le)
    have hqp_comap : Ideal.comap mkp qp = q.asIdeal := by
      ext x
      simp only [Ideal.mem_comap, qp]
      refine ⟨fun hx => ?_, Ideal.mem_map_of_mem mkp⟩
      obtain ⟨y, hy, hyx⟩ :=
        (Ideal.mem_map_iff_of_surjective mkp Ideal.Quotient.mk_surjective).mp hx
      have hsub : x - y ∈ p.asIdeal := Ideal.Quotient.eq.mp hyx.symm
      have := q.asIdeal.add_mem hy (hlt.le hsub)
      rwa [add_sub_cancel] at this
    have hbot : (⊥ : Ideal (A ⧸ p.asIdeal)) < qp := lt_of_le_of_ne bot_le fun h => by
      obtain ⟨x, hxq, hxp⟩ := SetLike.exists_of_lt hlt
      have hmem : mkp x ∈ qp := Ideal.mem_map_of_mem mkp hxq
      rw [← h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem
      exact hxp hmem
    have hsat' : ¬ ∃ r : Ideal (A ⧸ p.asIdeal), r.IsPrime ∧ ⊥ < r ∧ r < qp := by
      rintro ⟨r, hrp, hr1, hr2⟩
      let r₀ : Ideal A := Ideal.comap mkp r
      have hr₀p : r₀.IsPrime := hrp.comap mkp
      refine hsat ⟨⟨r₀, hr₀p⟩, ?_, ?_⟩
      · refine lt_of_le_of_ne (fun x hx => by
          change mkp x ∈ r
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact r.zero_mem) fun heq => ?_
        obtain ⟨y, hyr, hy0⟩ := SetLike.exists_of_lt hr1
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hxr₀ : x ∈ p.asIdeal := heq ▸ hyr
        exact hy0 (Ideal.Quotient.eq_zero_iff_mem.mpr hxr₀)
      · refine lt_of_le_of_ne (fun x hx => by rw [← hqp_comap]; exact hr2.le hx) fun heq => ?_
        obtain ⟨y, hyq, hyr⟩ := SetLike.exists_of_lt hr2
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hxq : x ∈ Ideal.comap mkp r := by
          have heq' : Ideal.comap mkp r = q.asIdeal := heq
          rw [heq']; exact hqp_comap ▸ hyq
        exact hyr hxq
    have hdom : IsDomain (A ⧸ p.asIdeal) := Ideal.Quotient.isDomain p.asIdeal
    obtain ⟨h1, h2⟩ := ringKrullDim_quot_of_saturated_bot hft_p hdp qp hbot hsat'
    rw [ringKrullDim_eq_of_ringEquiv
      (DoubleQuot.quotQuotEquivQuotOfLE hlt.le), hdq] at h2
    have h3 : dq = dp - 1 := by exact_mod_cast h2
    omega
  intro p q hpq
  obtain ⟨dp, hdp⟩ := hdim_quot p
  obtain ⟨dq, hdq⟩ := hdim_quot q
  refine ⟨dp - dq, ?_, ?_⟩
  · intro m c hc0 hcm hinc
    have hchain : ∀ k : Fin (m + 1), ∀ dk : ℕ,
        ringKrullDim (A ⧸ (c k).asIdeal) = (dk : WithBot ℕ∞) → dk + (k : ℕ) ≤ dp := by
      intro k
      refine Fin.induction ?_ ?_ k
      · intro d0 hd0
        rw [hc0, hdp] at hd0
        have : dp = d0 := by exact_mod_cast hd0
        simp [this]
      · intro j ih dj hdj
        obtain ⟨dj', hdj'⟩ := hdim_quot (c j.castSucc)
        have hprev := ih dj' hdj'
        have hlt := hstep_lt (c j.castSucc) (c j.succ) (hinc j) dj' dj hdj' hdj
        simp only [Fin.val_succ, Fin.val_castSucc] at hprev ⊢
        omega
    have hlast := hchain (Fin.last m) dq (by rw [hcm]; exact hdq)
    simp only [Fin.val_last] at hlast
    omega
  · intro m c hc0 hcm hinc hsat
    have hchain : ∀ k : Fin (m + 1), ∀ dk : ℕ,
        ringKrullDim (A ⧸ (c k).asIdeal) = (dk : WithBot ℕ∞) → dk + (k : ℕ) = dp := by
      intro k
      refine Fin.induction ?_ ?_ k
      · intro d0 hd0
        rw [hc0, hdp] at hd0
        have : dp = d0 := by exact_mod_cast hd0
        simp [this]
      · intro j ih dj hdj
        obtain ⟨dj', hdj'⟩ := hdim_quot (c j.castSucc)
        have hprev := ih dj' hdj'
        have heq := hstep_sat (c j.castSucc) (c j.succ) (hinc j) (hsat j) dj' dj hdj' hdj
        simp only [Fin.val_succ, Fin.val_castSucc] at hprev ⊢
        omega
    have hlast := hchain (Fin.last m) dq (by rw [hcm]; exact hdq)
    simp only [Fin.val_last] at hlast
    omega

/-- Catenarity of `Q = MvPolynomial (Fin m) K`: for every prime `p`, `dim Q_p + dim (Q ⧸ p) = m`. -/
theorem mvPoly_height_add_dim_quot {K : Type*} [Field K] {m : ℕ}
    (p : Ideal (MvPolynomial (Fin m) K)) [hp : p.IsPrime] {t : ℕ}
    (ht : ringKrullDim (MvPolynomial (Fin m) K ⧸ p) = (t : WithBot ℕ∞)) :
    ringKrullDim (Localization.AtPrime p) + (t : WithBot ℕ∞) = (m : WithBot ℕ∞) := by
  let Q := MvPolynomial (Fin m) K
  have hcat : IsCatenaryRing Q := isCatenaryRing_of_finiteType_field (K := K) (A := Q)
  -- `dim (Q ⧸ p) = t`, `dim (Q ⧸ ⊥) = m`, so the catenary distance from `⊥` to `p` is `m - t`!
  let pBot : PrimeSpectrum Q := ⟨⊥, Ideal.isPrime_bot⟩
  let pSpec : PrimeSpectrum Q := ⟨p, hp⟩
  obtain ⟨n, hle, hsat⟩ := hcat pBot pSpec bot_le
  have hinsert : ∀ {k : ℕ} (c : Fin (k + 1) → PrimeSpectrum Q),
      c 0 = pBot → c (Fin.last k) = pSpec →
      (∀ a : Fin k, (c a.castSucc).asIdeal < (c a.succ).asIdeal) →
      ∀ (i : Fin k) (r : PrimeSpectrum Q),
        (c i.castSucc).asIdeal < r.asIdeal → r.asIdeal < (c i.succ).asIdeal →
      ∃ c' : Fin (k + 2) → PrimeSpectrum Q,
        c' 0 = pBot ∧ c' (Fin.last (k + 1)) = pSpec ∧
        ∀ j : Fin (k + 1), (c' j.castSucc).asIdeal < (c' j.succ).asIdeal := by
    intro k c hc0 hck hinc i r hr1 hr2
    have hi := i.isLt
    let c' : Fin (k + 2) → PrimeSpectrum Q := fun j =>
      if h1 : (j : ℕ) ≤ (i : ℕ) then c ⟨j, by omega⟩
      else if (j : ℕ) = (i : ℕ) + 1 then r
      else c ⟨(j : ℕ) - 1, by omega⟩
    refine ⟨c', ?_, ?_, fun j => ?_⟩
    · simp only [c', Fin.val_zero, Nat.zero_le, ↓reduceDIte]; exact hc0
    · have h1 : ¬ k + 1 ≤ (i : ℕ) := by omega
      have h2 : ¬ k + 1 = (i : ℕ) + 1 := by omega
      simp only [c', Fin.val_last, h1, ↓reduceDIte, h2, Nat.add_sub_cancel]; exact hck
    · by_cases hj1 : (j : ℕ) < (i : ℕ)
      · have ha : (j : ℕ) ≤ (i : ℕ) := by omega
        have hb : (j : ℕ) + 1 ≤ (i : ℕ) := by omega
        simp only [c', Fin.val_castSucc, Fin.val_succ, ha, hb, ↓reduceDIte]
        exact hinc ⟨j, by omega⟩
      · by_cases hj2 : (j : ℕ) = (i : ℕ)
        · have h1 : c' j.castSucc = c i.castSucc := by
            simp only [c', Fin.val_castSucc, hj2, le_rfl, ↓reduceDIte]; rfl
          have h2 : c' j.succ = r := by
            have hb : ¬ (i : ℕ) + 1 ≤ (i : ℕ) := by omega
            simp only [c', Fin.val_succ, hj2, hb, ↓reduceDIte, ↓reduceIte]
          rw [h1, h2]; exact hr1
        · by_cases hj3 : (j : ℕ) = (i : ℕ) + 1
          · have h1 : c' j.castSucc = r := by
              have ha : ¬ (i : ℕ) + 1 ≤ (i : ℕ) := by omega
              simp only [c', Fin.val_castSucc, hj3, ha, ↓reduceDIte, ↓reduceIte]
            have h2 : c' j.succ = c i.succ := by
              have hb : ¬ (i : ℕ) + 1 + 1 ≤ (i : ℕ) := by omega
              have hc : ¬ (i : ℕ) + 1 + 1 = (i : ℕ) + 1 := by omega
              simp only [c', Fin.val_succ, hj3, hb, hc, ↓reduceDIte, ↓reduceIte]
              congr 1
            rw [h1, h2]; exact hr2
          · have ha : ¬ (j : ℕ) ≤ (i : ℕ) := by omega
            have ha' : ¬ (j : ℕ) = (i : ℕ) + 1 := by omega
            have hb : ¬ (j : ℕ) + 1 ≤ (i : ℕ) := by omega
            have hb' : ¬ (j : ℕ) + 1 = (i : ℕ) + 1 := by omega
            simp only [c', Fin.val_castSucc, Fin.val_succ, ha, ha', hb, hb', ↓reduceDIte,
              Nat.add_sub_cancel]
            have h1 : (⟨(j : ℕ) - 1, by omega⟩ : Fin (k + 1)) =
                (⟨(j : ℕ) - 1, by omega⟩ : Fin k).castSucc := rfl
            have h2 : (⟨(j : ℕ), by omega⟩ : Fin (k + 1)) =
                (⟨(j : ℕ) - 1, by omega⟩ : Fin k).succ := Fin.ext (by simp; omega)
            rw [h1, h2]; exact hinc ⟨(j : ℕ) - 1, by omega⟩
  have hex_sat : ∃ (k : ℕ) (c : Fin (k + 1) → PrimeSpectrum Q),
      c 0 = pBot ∧ c (Fin.last k) = pSpec ∧
      (∀ i : Fin k, (c i.castSucc).asIdeal < (c i.succ).asIdeal) ∧
      (∀ i : Fin k, ¬ ∃ r : PrimeSpectrum Q,
        (c i.castSucc).asIdeal < r.asIdeal ∧ r.asIdeal < (c i.succ).asIdeal) := by
    suffices hrec : ∀ bound : ℕ, ∀ (k : ℕ) (c : Fin (k + 1) → PrimeSpectrum Q),
        c 0 = pBot → c (Fin.last k) = pSpec →
        (∀ i : Fin k, (c i.castSucc).asIdeal < (c i.succ).asIdeal) →
        n - k ≤ bound →
        ∃ (k' : ℕ) (c' : Fin (k' + 1) → PrimeSpectrum Q),
          c' 0 = pBot ∧ c' (Fin.last k') = pSpec ∧
          (∀ i : Fin k', (c' i.castSucc).asIdeal < (c' i.succ).asIdeal) ∧
          (∀ i : Fin k', ¬ ∃ r : PrimeSpectrum Q,
            (c' i.castSucc).asIdeal < r.asIdeal ∧ r.asIdeal < (c' i.succ).asIdeal) by
      by_cases hbp : pBot = pSpec
      · exact ⟨0, fun _ => pBot, rfl, hbp, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      · have hlt : pBot.asIdeal < pSpec.asIdeal :=
          lt_of_le_of_ne bot_le fun h => hbp (PrimeSpectrum.ext h)
        exact hrec n 1 (Fin.cases pBot (fun _ => pSpec)) rfl rfl
          (fun i => by have : i = 0 := Subsingleton.elim _ _; subst this; exact hlt) (by omega)
    intro bound
    induction bound with
    | zero =>
      intro k c hc0 hck hinc hbd
      refine ⟨k, c, hc0, hck, hinc, fun i ⟨r, hr1, hr2⟩ => ?_⟩
      obtain ⟨c', hc'0, hc'l, hc'i⟩ := hinsert c hc0 hck hinc i r hr1 hr2
      have := hle (k + 1) c' hc'0 hc'l hc'i
      omega
    | succ b ih =>
      intro k c hc0 hck hinc hbd
      by_cases hall : ∀ i : Fin k, ¬ ∃ r : PrimeSpectrum Q,
          (c i.castSucc).asIdeal < r.asIdeal ∧ r.asIdeal < (c i.succ).asIdeal
      · exact ⟨k, c, hc0, hck, hinc, hall⟩
      · have ⟨i, r, hr1, hr2⟩ : ∃ i : Fin k, ∃ r : PrimeSpectrum Q,
            (c i.castSucc).asIdeal < r.asIdeal ∧ r.asIdeal < (c i.succ).asIdeal := by
          by_contra h; exact hall fun i hi => h ⟨i, hi⟩
        obtain ⟨c', hc'0, hc'l, hc'i⟩ := hinsert c hc0 hck hinc i r hr1 hr2
        have := hle (k + 1) c' hc'0 hc'l hc'i
        exact ih (k + 1) c' hc'0 hc'l hc'i (by omega)
  obtain ⟨k, c, hc0, hck, hinc, hcsat⟩ := hex_sat
  have hkn : k = n := hsat k c hc0 hck hinc hcsat
  -- Compute `n + t = m` by walking along the saturated chain `c`!
  have hwalk : ∀ j : Fin (k + 1), ∃ dj : ℕ,
      ringKrullDim (Q ⧸ (c j).asIdeal) = (dj : WithBot ℕ∞) ∧ dj + (j : ℕ) = m := by
    intro j
    refine Fin.induction ?_ ?_ j
    · refine ⟨m, ?_, by simp⟩
      rw [hc0, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot Q),
        MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field K,
        Nat.card_fin, zero_add]
    · intro i ih
      obtain ⟨di, hdi, hsum⟩ := ih
      have hpi : (c i.castSucc).asIdeal.IsPrime := (c i.castSucc).isPrime
      have hpj : (c i.succ).asIdeal.IsPrime := (c i.succ).isPrime
      have hft_i : Algebra.FiniteType K (Q ⧸ (c i.castSucc).asIdeal) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K (c i.castSucc).asIdeal)
          Ideal.Quotient.mk_surjective
      let mki := Ideal.Quotient.mk (c i.castSucc).asIdeal
      let qi : Ideal (Q ⧸ (c i.castSucc).asIdeal) := Ideal.map mki (c i.succ).asIdeal
      have hqip : qi.IsPrime := (c i.succ).asIdeal.map_isPrime_of_surjective
        Ideal.Quotient.mk_surjective (by simpa [Ideal.mk_ker] using (hinc i).le)
      have hqi_comap : Ideal.comap mki qi = (c i.succ).asIdeal := by
        ext x; refine ⟨fun hx => ?_, Ideal.mem_map_of_mem mki⟩
        obtain ⟨y, hy, hyx⟩ :=
          (Ideal.mem_map_iff_of_surjective mki Ideal.Quotient.mk_surjective).mp hx
        have := (c i.succ).asIdeal.add_mem hy ((hinc i).le (Ideal.Quotient.eq.mp hyx.symm))
        rwa [add_sub_cancel] at this
      have hbot : (⊥ : Ideal _) < qi := lt_of_le_of_ne bot_le fun h => by
        obtain ⟨x, hx2, hx1⟩ := SetLike.exists_of_lt (hinc i)
        have hmem : mki x ∈ qi := Ideal.mem_map_of_mem mki hx2
        rw [← h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem
        exact hx1 hmem
      have hsat_i : ¬ ∃ r : Ideal _, r.IsPrime ∧ ⊥ < r ∧ r < qi := by
        rintro ⟨r, hrp, hr1, hr2⟩
        refine hcsat i ⟨⟨Ideal.comap mki r, hrp.comap mki⟩, ?_, ?_⟩
        · refine lt_of_le_of_ne (fun x hx => by
            change mki x ∈ r
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact r.zero_mem) fun heq => ?_
          obtain ⟨y, hyr, hy0⟩ := SetLike.exists_of_lt hr1
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
          exact hy0 (Ideal.Quotient.eq_zero_iff_mem.mpr (heq ▸ hyr))
        · refine lt_of_le_of_ne (fun x hx => by rw [← hqi_comap]; exact hr2.le hx) fun heq => ?_
          obtain ⟨y, hyq, hyr⟩ := SetLike.exists_of_lt hr2
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
          have hxq : x ∈ Ideal.comap mki r := by
            have heq' : Ideal.comap mki r = (c i.succ).asIdeal := heq
            rw [heq']; exact hqi_comap ▸ hyq
          exact hyr hxq
      have hdom : IsDomain (Q ⧸ (c i.castSucc).asIdeal) := Ideal.Quotient.isDomain _
      obtain ⟨hpos, hdim_q⟩ := ringKrullDim_quot_of_saturated_bot hft_i hdi qi hbot hsat_i
      rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE (hinc i).le)]
        at hdim_q
      exact ⟨di - 1, hdim_q, by simp only [Fin.val_succ, Fin.val_castSucc] at hsum ⊢; omega⟩
  obtain ⟨dk, hdk, hsum⟩ := hwalk (Fin.last k)
  rw [hck, ht] at hdk
  have hdt : t = dk := by exact_mod_cast hdk
  simp only [Fin.val_last] at hsum
  -- Finally show `ringKrullDim (Localization.AtPrime p) = k` (= `n`)!
  have hdim_loc : ringKrullDim (Localization.AtPrime p) = (n : WithBot ℕ∞) := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun s : LTSeries (PrimeSpectrum (Localization.AtPrime p)) => ?_
      -- Comap to a chain in `Q` inside `[⊥, p]`, extend endpoints if needed, bound length by `n`!
      let g : Fin (s.length + 1) → PrimeSpectrum Q :=
        fun i => PrimeSpectrum.comap (algebraMap Q (Localization.AtPrime p)) (s i)
      have hg_inc : ∀ i : Fin s.length, (g i.castSucc).asIdeal < (g i.succ).asIdeal := fun i => by
        have hi : (s i.castSucc).asIdeal < (s i.succ).asIdeal := s.step i
        refine lt_of_le_of_ne (Ideal.comap_mono hi.le) fun heq => hi.ne ?_
        have h1 := IsLocalization.map_under p.primeCompl (Localization.AtPrime p) (s i.castSucc).asIdeal
        have h2 := IsLocalization.map_under p.primeCompl (Localization.AtPrime p) (s i.succ).asIdeal
        exact h1.symm.trans ((congrArg (Ideal.map _) heq).trans h2)
      have hgp : (g (Fin.last s.length)).asIdeal ≤ p := fun x hx => by
        by_contra hxp
        have hmem : x ∈ p.primeCompl := hxp
        exact (s (Fin.last s.length)).isPrime.ne_top
          (Ideal.eq_top_of_isUnit_mem _ hx
            (IsLocalization.map_units (Localization.AtPrime p) ⟨x, hmem⟩))
      -- Bound `s.length ≤ n` using `hle` (attaching `pBot` at bottom and `pSpec` at top if strict)
      have hsn : s.length ≤ n := by
        by_cases h0 : g 0 = pBot
        · by_cases hl : g (Fin.last s.length) = pSpec
          · exact hle s.length g h0 hl hg_inc
          · have hlt_l : (g (Fin.last s.length)).asIdeal < p :=
              lt_of_le_of_ne hgp fun h => hl (PrimeSpectrum.ext h)
            let g' : Fin (s.length + 2) → PrimeSpectrum Q := Fin.snoc g pSpec
            refine Nat.le_of_succ_le (hle (s.length + 1) g'
              (by simp [g', h0]) (by simp [g']) (fun i => ?_))
            refine Fin.lastCases
              (by simp only [g', Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]; exact hlt_l)
              (fun j => by simp [g', ← Fin.castSucc_succ, hg_inc j]) i
        · have hlt_0 : pBot.asIdeal < (g 0).asIdeal :=
            lt_of_le_of_ne bot_le fun h => h0 (PrimeSpectrum.ext h.symm)
          let g₁ : Fin (s.length + 2) → PrimeSpectrum Q := Fin.cons pBot g
          have hg₁_inc : ∀ i : Fin (s.length + 1),
              (g₁ i.castSucc).asIdeal < (g₁ i.succ).asIdeal :=
            Fin.cases (by simp [g₁, hlt_0]) (fun j => by simp [g₁, hg_inc j])
          by_cases hl : g (Fin.last s.length) = pSpec
          · exact Nat.le_of_succ_le (hle (s.length + 1) g₁ rfl (by simp [g₁, hl]) hg₁_inc)
          · have hlt_l : (g₁ (Fin.last (s.length + 1))).asIdeal < p := by
              simp only [g₁, Fin.cons_last]
              exact lt_of_le_of_ne hgp fun h => hl (PrimeSpectrum.ext h)
            let g₂ : Fin (s.length + 3) → PrimeSpectrum Q := Fin.snoc g₁ pSpec
            refine le_trans (by omega : s.length ≤ s.length + 2)
              (hle (s.length + 2) g₂ (by simp [g₂, g₁]) (by simp [g₂]) fun i => ?_)
            refine Fin.lastCases
              (by simp only [g₂, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]; exact hlt_l)
              (fun j => by simp [g₂, ← Fin.castSucc_succ, hg₁_inc j]) i
      exact_mod_cast hsn
    · -- Lift `c` to an `LTSeries` in `Localization.AtPrime p` of length `k = n`!
      have hc_le : ∀ j : Fin (k + 1), (c j).asIdeal ≤ p := by
        intro j
        have hmono : ∀ a b : Fin (k + 1), a ≤ b → (c a).asIdeal ≤ (c b).asIdeal := by
          intro a b hab
          obtain ⟨d, hd⟩ : ∃ d : ℕ, (b : ℕ) = (a : ℕ) + d := ⟨b - a, (Nat.add_sub_cancel' hab).symm⟩
          induction d generalizing b with
          | zero =>
            have : a = b := Fin.ext (by omega)
            rw [this]
          | succ d ih =>
            let b' : Fin (k + 1) := ⟨(a : ℕ) + d, by omega⟩
            have h1 := ih b' (Fin.le_def.mpr (by simp [b'])) rfl
            have h2 := (hinc ⟨(a : ℕ) + d, by omega⟩).le
            have hb : b = (⟨(a : ℕ) + d, by omega⟩ : Fin k).succ := Fin.ext (by simp [hd]; omega)
            rw [hb]; exact h1.trans h2
        have := hmono j (Fin.last k) (Fin.le_last j)
        rwa [hck] at this
      have hc_disj : ∀ j : Fin (k + 1),
          Disjoint (p.primeCompl : Set Q) ((c j).asIdeal : Set Q) := fun j =>
        Set.disjoint_left.mpr fun _ hxp hxc => hxp (hc_le j hxc)
      let s : LTSeries (PrimeSpectrum (Localization.AtPrime p)) :=
        { length := k
          toFun := fun j =>
            ⟨Ideal.map (algebraMap Q (Localization.AtPrime p)) (c j).asIdeal,
              IsLocalization.isPrime_of_isPrime_disjoint p.primeCompl _ _
                (c j).isPrime (hc_disj j)⟩
          step := fun j => by
            change Ideal.map _ (c j.castSucc).asIdeal < Ideal.map _ (c j.succ).asIdeal
            refine lt_of_le_of_ne (Ideal.map_mono (hinc j).le) fun heq => (hinc j).ne ?_
            have h1 := IsLocalization.under_map_of_isPrime_disjoint p.primeCompl
              (Localization.AtPrime p) (c j.castSucc).isPrime (hc_disj j.castSucc)
            have h2 := IsLocalization.under_map_of_isPrime_disjoint p.primeCompl
              (Localization.AtPrime p) (c j.succ).isPrime (hc_disj j.succ)
            exact h1.symm.trans ((congrArg (Ideal.comap _) heq).trans h2) }
      rw [← hkn]
      exact le_iSup (fun u : LTSeries (PrimeSpectrum (Localization.AtPrime p)) =>
        (u.length : WithBot ℕ∞)) s
  rw [hdim_loc]
  exact_mod_cast (show n + t = m by omega)

lemma isCatenaryRing_of_isLocalization {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] (hR : IsCatenaryRing R) : IsCatenaryRing S := by
  let f : PrimeSpectrum S → PrimeSpectrum R := PrimeSpectrum.comap (algebraMap R S)
  have hord : ∀ a b : PrimeSpectrum S, a.asIdeal < b.asIdeal ↔ (f a).asIdeal < (f b).asIdeal := by
    intro a b
    refine ⟨fun h => lt_of_le_of_ne (Ideal.comap_mono h.le) fun heq => h.ne ?_,
            fun h => lt_of_le_of_ne (fun x hx => ?_) fun heq => h.ne (by simp [f, heq])⟩
    · have h1 := IsLocalization.map_under M S a.asIdeal
      have h2 := IsLocalization.map_under M S b.asIdeal
      exact h1.symm.trans ((congrArg (Ideal.map (algebraMap R S)) heq).trans h2)
    · have h1 := IsLocalization.map_under M S a.asIdeal
      have h2 := IsLocalization.map_under M S b.asIdeal
      rw [← h2]; rw [← h1] at hx
      exact Ideal.map_mono h.le hx
  intro p q hpq
  obtain ⟨n, hle, hsat⟩ := hR (f p) (f q) (Ideal.comap_mono hpq)
  refine ⟨n, ?_, ?_⟩
  · intro m c hc0 hcm hinc
    exact hle m (f ∘ c) (by simp [hc0]) (by simp [hcm]) (fun k => (hord _ _).mp (hinc k))
  · intro m c hc0 hcm hinc hcsat
    refine hsat m (f ∘ c) (by simp [hc0]) (by simp [hcm]) (fun k => (hord _ _).mp (hinc k)) ?_
    intro k ⟨r, hr1, hr2⟩
    have hdisj : Disjoint (M : Set R) (r.asIdeal : Set R) :=
      Set.disjoint_of_subset_right hr2.le
        ((IsLocalization.isPrime_iff_isPrime_disjoint M S (c k.succ).asIdeal).mp
          (c k.succ).isPrime).2
    let rS : PrimeSpectrum S :=
      ⟨Ideal.map (algebraMap R S) r.asIdeal,
        IsLocalization.isPrime_of_isPrime_disjoint M S r.asIdeal r.isPrime hdisj⟩
    have hfrS : f rS = r :=
      PrimeSpectrum.ext (IsLocalization.under_map_of_isPrime_disjoint M S r.isPrime hdisj)
    exact hcsat k ⟨rS, (hord _ _).mpr (by simpa [hfrS] using hr1),
      (hord _ _).mpr (by simpa [hfrS] using hr2)⟩

/-- Denominator clearing: any finitely generated algebra over `Localization M` is isomorphic to a
localization of a finitely generated `R`-algebra. -/
theorem finiteType_over_localization_as_localization {R A : Type} [CommRing R]
    (M : Submonoid R) [CommRing A] [Algebra (Localization M) A]
    (hft : Algebra.FiniteType (Localization M) A) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (N : Submonoid B) (_ : Algebra B A),
      Algebra.FiniteType R B ∧ IsLocalization N A := by
  obtain ⟨m, φ, hsurj⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
  let P := MvPolynomial (Fin m) R
  let j : P →+* MvPolynomial (Fin m) (Localization M) :=
    MvPolynomial.map (algebraMap R (Localization M))
  let MP : Submonoid P := M.map MvPolynomial.C
  let θ : P →+* A := φ.toRingHom.comp j
  let J : Ideal P := RingHom.ker θ
  let B := P ⧸ J
  let mkB : P →ₐ[R] B := Ideal.Quotient.mkₐ R J
  let N : Submonoid B := MP.map mkB.toRingHom
  let α : B →+* A := Ideal.Quotient.lift J θ (fun _ hx => hx)
  let algBA : Algebra B A := α.toAlgebra
  refine ⟨B, inferInstance, inferInstance, N, algBA,
    Algebra.FiniteType.of_surjective mkB Ideal.Quotient.mk_surjective, ?_⟩
  let _ : Algebra B A := algBA
  have hclear : ∀ q : MvPolynomial (Fin m) (Localization M),
      ∃ t : M, ∃ p : P, j p = MvPolynomial.C (algebraMap R (Localization M) (t : R)) * q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C z =>
      obtain ⟨⟨r, t⟩, hrt⟩ := IsLocalization.surj M z
      refine ⟨t, MvPolynomial.C r, ?_⟩
      change MvPolynomial.map _ (MvPolynomial.C r) = _
      rw [MvPolynomial.map_C, ← map_mul, ← hrt, mul_comm]
    | add q₁ q₂ ih₁ ih₂ =>
      obtain ⟨t₁, p₁, hp₁⟩ := ih₁
      obtain ⟨t₂, p₂, hp₂⟩ := ih₂
      refine ⟨t₁ * t₂, MvPolynomial.C (t₂ : R) * p₁ + MvPolynomial.C (t₁ : R) * p₂, ?_⟩
      simp only [j, map_add, map_mul] at hp₁ hp₂ ⊢
      rw [MvPolynomial.map_C, MvPolynomial.map_C, hp₁, hp₂, Submonoid.coe_mul, map_mul, map_mul]
      ring
    | mul_X q i ih =>
      obtain ⟨t, p, hp⟩ := ih
      refine ⟨t, p * MvPolynomial.X i, ?_⟩
      simp only [j, map_mul] at hp ⊢
      rw [MvPolynomial.map_X, hp, mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, p, ⟨t, ht, rfl⟩, rfl⟩
    change IsUnit (α (mkB (MvPolynomial.C t)))
    have hval : α (mkB (MvPolynomial.C t)) =
        algebraMap (Localization M) A (algebraMap R (Localization M) t) := by
      change φ (MvPolynomial.map _ (MvPolynomial.C t)) = _
      rw [MvPolynomial.map_C]; exact φ.commutes _
    rw [hval]
    exact (IsLocalization.map_units (Localization M) ⟨t, ht⟩).map _
  · intro a
    obtain ⟨q, rfl⟩ := hsurj a
    obtain ⟨t, p, hp⟩ := hclear q
    refine ⟨(mkB p, ⟨mkB (MvPolynomial.C (t : R)),
      ⟨MvPolynomial.C (t : R), ⟨(t : R), t.2, rfl⟩, rfl⟩⟩), ?_⟩
    change φ q * φ (j (MvPolynomial.C (t : R))) = φ (j p)
    have hjC : j (MvPolynomial.C (t : R)) =
        MvPolynomial.C (algebraMap R (Localization M) (t : R)) := MvPolynomial.map_C _ _
    rw [mul_comm, ← map_mul, hjC, ← hp]
  · intro b₁ b₂ heq
    obtain ⟨p₁, rfl⟩ := Ideal.Quotient.mk_surjective b₁
    obtain ⟨p₂, rfl⟩ := Ideal.Quotient.mk_surjective b₂
    exact ⟨1, by
      simp only [OneMemClass.coe_one, one_mul]
      exact Ideal.Quotient.eq.mpr (show θ (p₁ - p₂) = 0 by rw [map_sub, sub_eq_zero]; exact heq)⟩

/-- Every localization of a finitely generated algebra over a field `K` is universally catenary. -/
theorem isUniversallyCatenaryRing_localization_of_field {K R : Type} [Field K] [CommRing R]
    [Algebra K R] [hft : Algebra.FiniteType K R] (M : Submonoid R) :
    IsUniversallyCatenaryRing (Localization M) := by
  intro A _ _ hftA
  obtain ⟨B, cB, algRB, N, algBA, hftB, hloc⟩ :=
    finiteType_over_localization_as_localization M hftA
  let _ := cB; let _ := algRB; let _ := algBA
  let algKB : Algebra K B := ((algebraMap R B).comp (algebraMap K R)).toAlgebra
  let _ := algKB
  have hst : IsScalarTower K R B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hftKB : Algebra.FiniteType K B := Algebra.FiniteType.trans hft hftB
  exact isCatenaryRing_of_isLocalization N (isCatenaryRing_of_finiteType_field (K := K) (A := B))

end Mo124209SecA

namespace Mo124209SecB

open IsLocalRing

open OMA.S_mo_124209

/-! ### B1: Cotangent spaces of quotients and `IsRegularLocalRing → IsDomain` -/

lemma isLocalRing_quotient_of_le {R : Type*} [CommRing R] [IsLocalRing R]
    {I : Ideal R} (hI : I ≤ maximalIdeal R) : IsLocalRing (R ⧸ I) := by
  have hnt : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_of_lt (lt_of_le_of_lt hI (maximalIdeal.isMaximal R).lt_top))
  exact IsLocalRing.of_nonunits_add fun a b ha hb => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hx : x ∈ maximalIdeal R :=
      mem_nonunits_iff.mpr fun hu => ha (hu.map (Ideal.Quotient.mk I))
    have hy : y ∈ maximalIdeal R :=
      mem_nonunits_iff.mpr fun hu => hb (hu.map (Ideal.Quotient.mk I))
    intro ⟨u, hu'⟩
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (R ⧸ I)ˣ).val
    have h1 : Ideal.Quotient.mk I ((x + y) * z) = 1 := by
      rw [map_mul, map_add, ← hu', hz, Units.mul_inv]
    have hmem : 1 - (x + y) * z ∈ I := Ideal.Quotient.eq.mp h1.symm
    have h1m : (1 : R) ∈ maximalIdeal R := by
      have := (maximalIdeal R).add_mem (hI hmem)
        ((maximalIdeal R).mul_mem_right z ((maximalIdeal R).add_mem hx hy))
      rwa [sub_add_cancel] at this
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h1m)

lemma maximalIdeal_quotient_of_le {R : Type*} [CommRing R] [IsLocalRing R]
    {I : Ideal R} (hI : I ≤ maximalIdeal R) :
    let _ := isLocalRing_quotient_of_le hI
    maximalIdeal (R ⧸ I) = Ideal.map (Ideal.Quotient.mk I) (maximalIdeal R) := by
  let _ := isLocalRing_quotient_of_le hI
  ext a
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨fun ha => Ideal.mem_map_of_mem _
    (mem_nonunits_iff.mpr fun hu => mem_nonunits_iff.mp ha (hu.map _)), fun ha => ?_⟩
  obtain ⟨y, hy, hyx⟩ :=
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp ha
  have hx : x ∈ maximalIdeal R := by
    have := (maximalIdeal R).add_mem hy (hI (Ideal.Quotient.eq.mp hyx.symm))
    rwa [add_sub_cancel] at this
  refine mem_nonunits_iff.mpr fun ⟨u, hu⟩ => ?_
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (R ⧸ I)ˣ).val
  have hmem : 1 - x * z ∈ I :=
    Ideal.Quotient.eq.mp (by rw [map_one, map_mul, ← hu, hz, Units.mul_inv])
  have h1m : (1 : R) ∈ maximalIdeal R := by
    have := (maximalIdeal R).add_mem (hI hmem) ((maximalIdeal R).mul_mem_right z hx)
    rwa [sub_add_cancel] at this
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h1m)

/-- Submodule of `CotangentSpace R` spanned by the image of an ideal `I`. -/
noncomputable def cotangentSubmodule {R : Type*} [CommRing R] [IsLocalRing R] (I : Ideal R) :
    Submodule (ResidueField R) (CotangentSpace R) :=
  Submodule.span (ResidueField R)
    {v | ∃ x : maximalIdeal R, (x : R) ∈ I ∧ (maximalIdeal R).toCotangent x = v}

lemma finrank_cotangent_quot_eq {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I : Ideal R) (hI : I ≤ maximalIdeal R) :
    let _ := isLocalRing_quotient_of_le hI
    Module.finrank (ResidueField (R ⧸ I)) (CotangentSpace (R ⧸ I)) +
      Module.finrank (ResidueField R) (cotangentSubmodule I) =
    Module.finrank (ResidueField R) (CotangentSpace R) := by
  let _ := isLocalRing_quotient_of_le hI
  have hlh : IsLocalHom (Ideal.Quotient.mk I) := ⟨fun x hx => by
    by_contra hnx
    have hmem : Ideal.Quotient.mk I x ∈ maximalIdeal (R ⧸ I) := by
      rw [maximalIdeal_quotient_of_le hI]; exact Ideal.mem_map_of_mem _ (mem_nonunits_iff.mpr hnx)
    exact mem_nonunits_iff.mp hmem hx⟩
  let fK : ResidueField R →+* ResidueField (R ⧸ I) := ResidueField.map (Ideal.Quotient.mk I)
  have hfK_surj : Function.Surjective fK := fun y => by
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨residue R r, ResidueField.map_residue (Ideal.Quotient.mk I) r⟩
  let eK : ResidueField R ≃+* ResidueField (R ⧸ I) :=
    RingEquiv.ofBijective fK ⟨fK.injective, hfK_surj⟩
  have hW_mem : ∀ x : maximalIdeal R,
      (maximalIdeal R).toCotangent x ∈ cotangentSubmodule I ↔
        (x : R) ∈ I ⊔ maximalIdeal R ^ 2 := by
    intro x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · let W' : Submodule (ResidueField R) (CotangentSpace R) :=
        { carrier := {v | ∀ z : maximalIdeal R,
            (maximalIdeal R).toCotangent z = v → (z : R) ∈ I ⊔ maximalIdeal R ^ 2}
          zero_mem' := fun z hz => Submodule.mem_sup_right
            (by simpa [pow_two] using ((maximalIdeal R).toCotangent_eq_zero _).mp hz)
          add_mem' := fun {v₁ v₂} hv₁ hv₂ z hz => by
            obtain ⟨z₁, rfl⟩ := Ideal.toCotangent_surjective _ v₁
            obtain ⟨z₂, rfl⟩ := Ideal.toCotangent_surjective _ v₂
            have hdiff : (z : R) - ((z₁ : R) + (z₂ : R)) ∈ maximalIdeal R ^ 2 := by
              have h0 : (maximalIdeal R).toCotangent (z - (z₁ + z₂)) = 0 := by
                rw [map_sub, map_add, hz, sub_self]
              exact ((maximalIdeal R).toCotangent_eq_zero _).mp h0
            have heq : (z : R) = ((z₁ : R) + (z₂ : R)) + ((z : R) - ((z₁ : R) + (z₂ : R))) := by
              ring
            rw [heq]
            exact Submodule.add_mem _ (Submodule.add_mem _ (hv₁ z₁ rfl) (hv₂ z₂ rfl))
              (Submodule.mem_sup_right hdiff)
          smul_mem' := fun c {v} hv z hz => by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
            obtain ⟨z₁, rfl⟩ := Ideal.toCotangent_surjective _ v
            have hdiff : (z : R) - r * (z₁ : R) ∈ maximalIdeal R ^ 2 := by
              have h0 : (maximalIdeal R).toCotangent (z - r • z₁) = 0 := by
                rw [map_sub, hz]; exact sub_self _
              exact ((maximalIdeal R).toCotangent_eq_zero _).mp h0
            have heq : (z : R) = r * (z₁ : R) + ((z : R) - r * (z₁ : R)) := by ring
            rw [heq]
            exact Submodule.add_mem _ ((I ⊔ maximalIdeal R ^ 2).mul_mem_left r (hv z₁ rfl))
              (Submodule.mem_sup_right hdiff) }
      have hle : cotangentSubmodule I ≤ W' := Submodule.span_le.mpr fun _ ⟨y, hyI, hyeq⟩ z hz => by
        have hsub : (z : R) - (y : R) ∈ maximalIdeal R ^ 2 :=
          ((maximalIdeal R).toCotangent_eq_zero (z - y)).mp
            (by rw [← hyeq] at hz; rw [map_sub, hz, sub_self])
        have heq : (z : R) = (y : R) + ((z : R) - (y : R)) := by ring
        rw [heq]; exact Submodule.add_mem_sup hyI hsub
      exact hle hx x rfl
    · obtain ⟨a, haI, b, hb2, hab⟩ := Submodule.mem_sup.mp hx
      have haM : a ∈ maximalIdeal R := hI haI
      have hbM : b ∈ maximalIdeal R := Ideal.pow_le_self (by omega) hb2
      have hxeq : x = (⟨a, haM⟩ : maximalIdeal R) + ⟨b, hbM⟩ := Subtype.ext hab.symm
      rw [hxeq, map_add, ((maximalIdeal R).toCotangent_eq_zero ⟨b, hbM⟩).mpr hb2, add_zero]
      exact Submodule.subset_span ⟨⟨a, haM⟩, haI, rfl⟩
  -- Explicit `eK`-semilinear surjection `π : CotangentSpace R →ₛₗ[eK] CotangentSpace (R ⧸ I)`
  let mkQ : maximalIdeal R → maximalIdeal (R ⧸ I) := fun x =>
    ⟨Ideal.Quotient.mk I (x : R), by
      rw [maximalIdeal_quotient_of_le hI]; exact Ideal.mem_map_of_mem _ x.2⟩
  have hmkQ_sq : ∀ x : maximalIdeal R, (x : R) ∈ maximalIdeal R ^ 2 →
      (maximalIdeal (R ⧸ I)).toCotangent (mkQ x) = 0 := fun x hx =>
    ((maximalIdeal (R ⧸ I)).toCotangent_eq_zero (mkQ x)).mpr (by
      change Ideal.Quotient.mk I (x : R) ∈ maximalIdeal (R ⧸ I) ^ 2
      have hm : maximalIdeal (R ⧸ I) = Ideal.map (Ideal.Quotient.mk I) (maximalIdeal R) :=
        maximalIdeal_quotient_of_le hI
      rw [hm, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hx)
  let surjC := Ideal.toCotangent_surjective (maximalIdeal R)
  let π : CotangentSpace R →ₛₗ[eK.toRingHom] CotangentSpace (R ⧸ I) :=
    { toFun := fun v => (maximalIdeal (R ⧸ I)).toCotangent (mkQ (Function.surjInv surjC v))
      map_add' := fun v₁ v₂ => by
        set x₁ := Function.surjInv surjC v₁
        set x₂ := Function.surjInv surjC v₂
        set x₃ := Function.surjInv surjC (v₁ + v₂)
        have h0 : (maximalIdeal R).toCotangent (x₃ - (x₁ + x₂)) = 0 := by
          simp only [map_sub, map_add, x₁, x₂, x₃, Function.surjInv_eq surjC, sub_self]
        have hq0 := hmkQ_sq _ (((maximalIdeal R).toCotangent_eq_zero _).mp h0)
        have hsub : mkQ (x₃ - (x₁ + x₂)) = mkQ x₃ - (mkQ x₁ + mkQ x₂) := by
          ext; simp [mkQ, map_sub, map_add]
        rw [hsub, map_sub, map_add, sub_eq_zero] at hq0
        exact hq0
      map_smul' := fun c v => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        set x := Function.surjInv surjC v
        set y := Function.surjInv surjC (Ideal.Quotient.mk (maximalIdeal R) r • v)
        have h0 : (maximalIdeal R).toCotangent (y - r • x) = 0 := by
          rw [map_sub, Function.surjInv_eq surjC]
          have hx : v = (maximalIdeal R).toCotangent x := (Function.surjInv_eq surjC v).symm
          conv_lhs => rw [hx]
          exact sub_self _
        have hq0 := hmkQ_sq _ (((maximalIdeal R).toCotangent_eq_zero _).mp h0)
        have hsub : mkQ (y - r • x) = mkQ y - Ideal.Quotient.mk I r • mkQ x := by
          ext; simp [mkQ, map_sub, map_mul]
        rw [hsub, map_sub, sub_eq_zero] at hq0
        exact hq0 }
  have hπ_apply : ∀ x : maximalIdeal R,
      π ((maximalIdeal R).toCotangent x) = (maximalIdeal (R ⧸ I)).toCotangent (mkQ x) := fun x => by
    set y := Function.surjInv surjC ((maximalIdeal R).toCotangent x)
    have h0 : (maximalIdeal R).toCotangent (y - x) = 0 := by
      rw [map_sub, Function.surjInv_eq surjC, sub_self]
    have hq0 := hmkQ_sq _ (((maximalIdeal R).toCotangent_eq_zero _).mp h0)
    have hsub : mkQ (y - x) = mkQ y - mkQ x := by ext; simp [mkQ, map_sub]
    rw [hsub, map_sub, sub_eq_zero] at hq0
    exact hq0
  have hπ_surj : Function.Surjective π := fun w => by
    obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ w
    have hyM : (y : R ⧸ I) ∈ Ideal.map (Ideal.Quotient.mk I) (maximalIdeal R) := by
      have hm := maximalIdeal_quotient_of_le hI; exact hm ▸ y.2
    obtain ⟨x, hxM, hxy⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hyM
    refine ⟨(maximalIdeal R).toCotangent ⟨x, hxM⟩, ?_⟩
    rw [hπ_apply]; congr 1; exact Subtype.ext hxy
  have hπ_ker : LinearMap.ker π = cotangentSubmodule I := by
    ext v
    obtain ⟨x, rfl⟩ := surjC v
    rw [LinearMap.mem_ker, hπ_apply, (maximalIdeal (R ⧸ I)).toCotangent_eq_zero _, hW_mem]
    change Ideal.Quotient.mk I (x : R) ∈ maximalIdeal (R ⧸ I) ^ 2 ↔ _
    have hm : maximalIdeal (R ⧸ I) = Ideal.map (Ideal.Quotient.mk I) (maximalIdeal R) :=
      maximalIdeal_quotient_of_le hI
    rw [hm, ← Ideal.map_pow]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨b, hb2, hbx⟩ :=
        (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h
      have heq : (x : R) = ((x : R) - b) + b := by ring
      rw [heq]; exact Submodule.add_mem_sup (Ideal.Quotient.eq.mp hbx.symm) hb2
    · obtain ⟨a, haI, b, hb2, hab⟩ := Submodule.mem_sup.mp h
      rw [← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr haI, zero_add]
      exact Ideal.mem_map_of_mem _ hb2
  let W := cotangentSubmodule I
  let qMap : (CotangentSpace R ⧸ W) →ₛₗ[eK.toRingHom] CotangentSpace (R ⧸ I) :=
    W.liftQ π (le_of_eq hπ_ker.symm)
  have hq_inj : Function.Injective qMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hπ_ker, Submodule.mkQ_map_self]
  have hq_surj : Function.Surjective qMap := fun y => by
    obtain ⟨x, rfl⟩ := hπ_surj y; exact ⟨Submodule.Quotient.mk x, rfl⟩
  let b := Module.finBasis (ResidueField R) (CotangentSpace R ⧸ W)
  have hli : LinearIndependent (ResidueField (R ⧸ I)) (fun i => qMap (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : qMap (∑ j, eK.symm (c j) • b j) = 0 := by
      rw [map_sum, ← hc]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [qMap.map_smulₛₗ]; change eK (eK.symm (c j)) • _ = _; rw [eK.apply_symm_apply]
    have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent _
      (hq_inj (hsum.trans (map_zero qMap).symm)) i
    exact eK.symm.injective (h0.trans (map_zero _).symm)
  have hsp : ⊤ ≤ Submodule.span (ResidueField (R ⧸ I)) (Set.range fun i => qMap (b i)) := by
    intro y _
    obtain ⟨x, rfl⟩ := hq_surj y
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [qMap.map_smulₛₗ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  change Module.finrank (ResidueField (R ⧸ I)) (CotangentSpace (R ⧸ I)) +
    Module.finrank (ResidueField R) W = Module.finrank (ResidueField R) (CotangentSpace R)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), ← Module.finrank_eq_card_basis b,
    Submodule.finrank_quotient_add_finrank W]

lemma krullDim_le_quot_add_card {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (T : Finset R) (hT : (T : Set R) ⊆ maximalIdeal R) :
    ringKrullDim R ≤ ringKrullDim (R ⧸ Ideal.span (T : Set R)) + (T.card : WithBot ℕ∞) :=
  by
    refine ringKrullDim_le_ringKrullDim_quotient_add_card T fun x hx => ?_
    exact (le_sInf fun (m : Ideal R) (hm : IsCoatom m) =>
      le_of_eq (eq_maximalIdeal ⟨hm⟩).symm) (hT hx)

lemma ringKrullDim_le_finrank_cotangent {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    ringKrullDim R ≤ ((Module.finrank (ResidueField R) (CotangentSpace R) : ℕ) : WithBot ℕ∞) := by
  let b := Module.finBasis (ResidueField R) (CotangentSpace R)
  choose lift hlift using fun i => Ideal.toCotangent_surjective (maximalIdeal R) (b i)
  let N : Submodule R R := Ideal.span (Set.range fun i => (lift i : R))
  have hNle : N ≤ maximalIdeal R := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (lift i).2)
  -- By Nakayama, `N = maximalIdeal R`!
  have hsup : maximalIdeal R ≤ N ⊔ maximalIdeal R • maximalIdeal R := by
    intro x hx
    let v := (maximalIdeal R).toCotangent ⟨x, hx⟩
    have hv := b.sum_repr v
    choose cr hcr using fun i => Ideal.Quotient.mk_surjective (b.repr v i)
    let y : maximalIdeal R := ∑ i, cr i • lift i
    have hyN : (y : R) ∈ N := by
      change (↑(∑ i, cr i • lift i) : R) ∈ N
      rw [AddSubmonoidClass.coe_finsetSum]
      exact Submodule.sum_mem N fun i _ =>
        Ideal.mul_mem_left N (cr i) (Ideal.subset_span ⟨i, rfl⟩)
    have hdiff : x - (y : R) ∈ maximalIdeal R ^ 2 := by
      refine ((maximalIdeal R).toCotangent_eq_zero (⟨x, hx⟩ - y)).mp ?_
      rw [map_sub, sub_eq_zero]
      change v = (maximalIdeal R).toCotangent (∑ i, cr i • lift i)
      rw [← hv, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hlift i, ← hcr i]; rfl
    have heq : x = (y : R) + (x - (y : R)) := by ring
    rw [heq]
    exact Submodule.add_mem_sup hyN (by rwa [smul_eq_mul, ← pow_two])
  have hNeq : N = maximalIdeal R := le_antisymm hNle
    (Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (maximalIdeal_le_jacobson _) hsup)
  classical
  let S : Finset R := Finset.univ.image (fun i => (lift i : R))
  have hS : Ideal.span (S : Set R) = maximalIdeal R := by
    rw [← hNeq]; congr 1; ext z; simp [S]
  have hSM : (S : Set R) ⊆ maximalIdeal R := fun x hx => hS ▸ Ideal.subset_span hx
  have hkd := krullDim_le_quot_add_card S hSM
  have hkd0 : ringKrullDim (R ⧸ maximalIdeal R) = 0 :=
    ringKrullDim_eq_zero_of_isField (Ideal.Quotient.maximal_ideal_iff_isField_quotient _ |>.mp
      (maximalIdeal.isMaximal R))
  rw [hS, hkd0, zero_add] at hkd
  have h2 : S.card ≤ Module.finrank (ResidueField R) (CotangentSpace R) :=
    Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
  exact hkd.trans (WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr h2))

theorem isRegularLocalRing_quot_of_linearIndependent {R : Type*} [CommRing R]
    [IsRegularLocalRing R] {r : ℕ} (g : Fin r → maximalIdeal R)
    (hli : LinearIndependent (ResidueField R) (fun i => (maximalIdeal R).toCotangent (g i))) :
    let I := Ideal.span (Set.range fun i => (g i : R))
    let _ := isLocalRing_quotient_of_le
      (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (g i).2) : I ≤ maximalIdeal R)
    IsRegularLocalRing (R ⧸ I) ∧
      ringKrullDim (R ⧸ I) + (r : WithBot ℕ∞) = ringKrullDim R := by
  classical
  let I : Ideal R := Ideal.span (Set.range fun i => (g i : R))
  have hI : I ≤ maximalIdeal R := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (g i).2)
  let _ := isLocalRing_quotient_of_le hI
  let d : ℕ := Module.finrank (ResidueField R) (CotangentSpace R)
  have hdimR : ringKrullDim R = (d : WithBot ℕ∞) :=
    ((IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance).symm
  have hfr : Module.finrank (ResidueField (R ⧸ I)) (CotangentSpace (R ⧸ I)) +
      Module.finrank (ResidueField R) (cotangentSubmodule I) = d :=
    finrank_cotangent_quot_eq I hI
  have hrW : r ≤ Module.finrank (ResidueField R) (cotangentSubmodule I) := by
    let v : Fin r → cotangentSubmodule I := fun i =>
      ⟨(maximalIdeal R).toCotangent (g i),
        Submodule.subset_span ⟨g i, Ideal.subset_span ⟨i, rfl⟩, rfl⟩⟩
    have hv : LinearIndependent (ResidueField R) v :=
      LinearIndependent.of_comp (cotangentSubmodule I).subtype hli
    have hle := hv.fintype_card_le_finrank
    rwa [Fintype.card_fin] at hle
  have hrd : r ≤ d := by omega
  let qfr : ℕ := Module.finrank (ResidueField (R ⧸ I)) (CotangentSpace (R ⧸ I))
  have hqfr_le : qfr ≤ d - r := by change qfr + _ = d at hfr; omega
  have hkrull : ringKrullDim R ≤ ringKrullDim (R ⧸ I) + (r : WithBot ℕ∞) := by
    let S : Finset R := Finset.univ.image (fun i : Fin r => (g i : R))
    have hspan : Ideal.span (S : Set R) = I := by congr 1; ext z; simp [S]
    have h1 := krullDim_le_quot_add_card S (fun x hx => hI (hspan ▸ Ideal.subset_span hx))
    rw [hspan] at h1
    have hc : S.card ≤ r := Finset.card_image_le.trans (by simp)
    exact h1.trans (add_le_add_right (WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr hc)) _)
  have hupper : ringKrullDim (R ⧸ I) ≤ (qfr : WithBot ℕ∞) := ringKrullDim_le_finrank_cotangent
  have hdimQ : ringKrullDim (R ⧸ I) = ((d - r : ℕ) : WithBot ℕ∞) := by
    refine le_antisymm (hupper.trans (by exact_mod_cast hqfr_le)) ?_
    rw [hdimR] at hkrull
    have hnn : (0 : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) := ringKrullDim_nonneg_of_nontrivial
    have hlt_top : ringKrullDim (R ⧸ I) < ⊤ :=
      lt_of_le_of_lt hupper (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top qfr))
    lift ringKrullDim (R ⧸ I) to ℕ∞ using (fun h => by rw [h] at hnn; exact absurd hnn (by simp))
      with k hk
    lift k to ℕ using (fun h => by rw [h] at hlt_top; exact lt_irrefl _ hlt_top) with k₀
    have hk₀ : d ≤ k₀ + r := by exact_mod_cast hkrull
    exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (by omega))
  have hqfr_eq : qfr = d - r := by
    have hge : d - r ≤ qfr := by rw [hdimQ] at hupper; exact_mod_cast hupper
    omega
  refine ⟨(IsRegularLocalRing.iff_finrank_cotangentSpace (R ⧸ I)).mpr ?_, ?_⟩
  · rw [hdimQ]; exact_mod_cast hqfr_eq
  · rw [hdimQ, hdimR]; exact_mod_cast Nat.sub_add_cancel hrd

private lemma exists_notMem_ideal_and_primes {R : Type*} [CommRing R] (I J : Ideal R)
    (s : Finset (Ideal R)) (hs : ∀ p ∈ s, p.IsPrime)
    (hJ : ¬ I ≤ J) (hp : ∀ p ∈ s, ¬ I ≤ p) :
    ∃ x ∈ I, x ∉ J ∧ ∀ p ∈ s, x ∉ p := by
  classical
  let t : Finset (Ideal R) := insert J s
  have hnot : ¬ (I : Set R) ⊆ ⋃ K ∈ (t : Set (Ideal R)), (K : Set R) := fun hsub => by
    have hprime : ∀ K ∈ (t : Set (Ideal R)), K ≠ J → K ≠ J → K.IsPrime := fun K hK hne _ => by
      simp only [t, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hK
      exact hs K (hK.resolve_left hne)
    obtain ⟨K, hKt, hIK⟩ := (Ideal.subset_union_prime (s := t) J J hprime).mp hsub
    rcases Finset.mem_insert.mp hKt with rfl | hKs
    · exact hJ hIK
    · exact hp K hKs hIK
  obtain ⟨x, hxI, hxnot⟩ := Set.not_subset.mp hnot
  simp only [Set.mem_iUnion, not_exists, t, Finset.coe_insert, Set.mem_insert_iff,
    Finset.mem_coe] at hxnot
  exact ⟨x, hxI, hxnot J (Or.inl rfl), fun p hps => hxnot p (Or.inr hps)⟩

/-- Every regular local ring is an integral domain (Auslander-Buchsbaum / Matsumura Thm 14.3). -/
theorem isDomain_of_isRegularLocalRing.{u} (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    IsDomain R := by
  suffices h : ∀ (d : ℕ) (S : Type u) [CommRing S] [IsRegularLocalRing S],
      Module.finrank (ResidueField S) (CotangentSpace S) = d → IsDomain S from
    h _ R rfl
  intro d
  induction d with
  | zero =>
    intro S _ _ h0
    have hmbot : maximalIdeal S = ⊥ := by
      have hle : maximalIdeal S ≤ maximalIdeal S • maximalIdeal S := fun x hx => by
        rw [smul_eq_mul, ← pow_two]
        refine ((maximalIdeal S).toCotangent_eq_zero ⟨x, hx⟩).mp ?_
        have hss : Subsingleton (CotangentSpace S) := Module.finrank_zero_iff.mp h0
        exact Subsingleton.elim _ _
      exact Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _
        (IsNoetherian.noetherian _) hle (maximalIdeal_le_jacobson _)
    have hbotp : (⊥ : Ideal S).IsPrime := hmbot ▸ (maximalIdeal.isMaximal S).isPrime
    have hdomQ : IsDomain (S ⧸ (⊥ : Ideal S)) := Ideal.Quotient.isDomain ⊥
    exact (RingEquiv.quotientBot S).symm.toMulEquiv.isDomain (S ⧸ (⊥ : Ideal S))
  | succ n ih =>
    intro S _ _ hsucc
    have hdimS : ringKrullDim S = ((n + 1 : ℕ) : WithBot ℕ∞) := by
      rw [← (IsRegularLocalRing.iff_finrank_cotangentSpace S).mp inferInstance, hsucc]
    have hnot_sq : ¬ maximalIdeal S ≤ maximalIdeal S ^ 2 := fun hle => by
      have hmbot : maximalIdeal S = ⊥ :=
        Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ (IsNoetherian.noetherian _)
          (by rwa [smul_eq_mul, ← pow_two]) (maximalIdeal_le_jacobson _)
      have hdim0 : ringKrullDim S ≤ 0 := iSup_le fun s : LTSeries (PrimeSpectrum S) => by
        have hl0 : s.length = 0 := by
          by_contra hnz
          have hpos : 0 < s.length := Nat.pos_of_ne_zero hnz
          have hlt : (s ⟨0, Nat.zero_lt_succ _⟩).asIdeal <
              (s ⟨1, Nat.succ_lt_succ hpos⟩).asIdeal := s.step ⟨0, hpos⟩
          have hle1 : (s ⟨1, Nat.succ_lt_succ hpos⟩).asIdeal ≤ ⊥ :=
            hmbot ▸ le_maximalIdeal (s _).isPrime.ne_top
          exact hlt.not_ge (hle1.trans bot_le)
        simp [hl0]
      rw [hdimS] at hdim0
      have : n + 1 ≤ 0 := by exact_mod_cast hdim0
      omega
    have hfin : (minimalPrimes S).Finite := minimalPrimes.finite_of_isNoetherianRing S
    have hnot_min : ∀ p ∈ hfin.toFinset, ¬ maximalIdeal S ≤ p := fun p hp hle => by
      have hpmin : p ∈ minimalPrimes S := hfin.mem_toFinset.mp hp
      have heq : p = maximalIdeal S := le_antisymm (le_maximalIdeal hpmin.1.1.ne_top) hle
      have hdim0 : ringKrullDim S ≤ 0 := iSup_le fun s : LTSeries (PrimeSpectrum S) => by
        have hlen0 : s.length = 0 := by
          by_contra hnz
          have hpos : 0 < s.length := Nat.pos_of_ne_zero hnz
          have hlt : (s ⟨0, Nat.zero_lt_succ _⟩).asIdeal <
              (s ⟨1, Nat.succ_lt_succ hpos⟩).asIdeal := s.step ⟨0, hpos⟩
          obtain ⟨r, hrmin, hrle⟩ :=
            Ideal.exists_minimalPrimes_le (J := (s ⟨0, Nat.zero_lt_succ _⟩).asIdeal) bot_le
          have hrp : r ≤ p := heq ▸ hrle.trans (le_maximalIdeal (s _).isPrime.ne_top)
          have hrm : r = maximalIdeal S :=
            (le_antisymm hrp (hpmin.2 ⟨hrmin.1.1, bot_le⟩ hrp)).trans heq
          exact hlt.not_ge ((le_maximalIdeal (s _).isPrime.ne_top).trans (hrm ▸ hrle))
        simp [hlen0]
      rw [hdimS] at hdim0
      have : n + 1 ≤ 0 := by exact_mod_cast hdim0
      omega
    obtain ⟨x, hxM, hxsq, hxmin⟩ := exists_notMem_ideal_and_primes
      (maximalIdeal S) (maximalIdeal S ^ 2) hfin.toFinset
      (fun p hp => (hfin.mem_toFinset.mp hp).1.1) hnot_sq hnot_min
    have hnz : (maximalIdeal S).toCotangent ⟨x, hxM⟩ ≠ 0 := fun h =>
      hxsq (((maximalIdeal S).toCotangent_eq_zero _).mp h)
    let g : Fin 1 → maximalIdeal S := fun _ => ⟨x, hxM⟩
    have hli : LinearIndependent (ResidueField S) (fun i => (maximalIdeal S).toCotangent (g i)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, g] at hc
      by_contra hc0
      have hmul := congrArg ((c 0)⁻¹ • ·) hc
      rw [smul_smul, inv_mul_cancel₀ hc0, one_smul, smul_zero] at hmul
      exact hnz hmul
    have hspan_eq : Ideal.span (Set.range fun i => (g i : S)) = Ideal.span ({x} : Set S) := by
      congr 1; ext y; simp [g, eq_comm]
    obtain ⟨hregQ, hdimQ⟩ := isRegularLocalRing_quot_of_linearIndependent g hli
    let Q := S ⧸ Ideal.span (Set.range fun i => (g i : S))
    let _ : IsLocalRing Q := isLocalRing_quotient_of_le
      (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (g i).2))
    have hfrQ : Module.finrank (ResidueField Q) (CotangentSpace Q) = n := by
      have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace Q).mp hregQ
      rw [← h1, hdimS] at hdimQ
      have : Module.finrank (ResidueField Q) (CotangentSpace Q) + 1 = n + 1 := by
        exact_mod_cast hdimQ
      omega
    have hdomQ : IsDomain Q := @ih Q _ hregQ hfrQ
    have hxp : (Ideal.span ({x} : Set S)).IsPrime := by
      rw [← hspan_eq]
      exact (Ideal.Quotient.isDomain_iff_prime _).mp hdomQ
    obtain ⟨p, hpmin, hple⟩ :=
      Ideal.exists_minimalPrimes_le (J := Ideal.span ({x} : Set S)) bot_le
    have hpp : p.IsPrime := hpmin.1.1
    have hxnp : x ∉ p := hxmin p (hfin.mem_toFinset.mpr hpmin)
    have hpsmul : p ≤ maximalIdeal S • p := fun y hy => by
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp (hple hy)
      exact Submodule.smul_mem_smul hxM ((hpp.mul_mem_iff_mem_or_mem.mp hy).resolve_left hxnp)
    have hpbot : p = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _
      (IsNoetherian.noetherian p) hpsmul (maximalIdeal_le_jacobson _)
    have hbotp : (⊥ : Ideal S).IsPrime := hpbot ▸ hpp
    have hdomB : IsDomain (S ⧸ (⊥ : Ideal S)) := Ideal.Quotient.isDomain ⊥
    exact (RingEquiv.quotientBot S).symm.toMulEquiv.isDomain (S ⧸ (⊥ : Ideal S))

/-! ### B2: Matsumura derivation criterion for regular quotients -/

structure RingDeriv (S : Type*) [CommRing S] where
  toFun : S → S
  map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_mul' : ∀ x y, toFun (x * y) = x * toFun y + y * toFun x

lemma RingDeriv.map_zero {S : Type*} [CommRing S] (D : RingDeriv S) : D.toFun 0 = 0 := by
  simpa using D.map_add' 0 0

lemma RingDeriv.map_sum {S ι : Type*} [CommRing S] (D : RingDeriv S) (s : Finset ι) (f : ι → S) :
    D.toFun (∑ i ∈ s, f i) = ∑ i ∈ s, D.toFun (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D.map_zero]
  | insert a s has ih => rw [Finset.sum_insert has, D.map_add', ih, Finset.sum_insert has]

lemma RingDeriv.map_mem_sq {S : Type*} [CommRing S] (D : RingDeriv S) (I : Ideal S)
    {x : S} (hx : x ∈ I ^ 2) : D.toFun x ∈ I := by
  rw [pow_two] at hx
  refine Submodule.mul_induction_on hx
    (fun a ha b hb => by rw [D.map_mul']; exact I.add_mem (I.mul_mem_right _ ha) (I.mul_mem_right _ hb))
    (fun a b ha hb => by rw [D.map_add']; exact I.add_mem ha hb)

private lemma deriv_quot_well {S T : Type*} [CommRing S] [CommRing T] [Algebra S T]
    (M : Submonoid S) [IsLocalization M T] (D : RingDeriv S)
    (p a : S) (m s : M) (heq_mk : IsLocalization.mk' T p m = IsLocalization.mk' T a s) :
    IsLocalization.mk' T ((m : S) * D.toFun p - p * D.toFun (m : S)) (m * m) =
    IsLocalization.mk' T ((s : S) * D.toFun a - a * D.toFun (s : S)) (s * s) := by
  obtain ⟨c, hc⟩ := IsLocalization.eq.mp heq_mk
  have heq : (c : S) * (p * (s : S)) = (c : S) * (a * (m : S)) := by linear_combination hc
  rw [IsLocalization.eq]
  refine ⟨c * c, ?_⟩
  have hD := congrArg D.toFun heq
  simp only [D.map_mul'] at hD
  show ↑(c * c) * (↑(s * s) * ((m : S) * D.toFun p - p * D.toFun (m : S))) =
    ↑(c * c) * (↑(m * m) * ((s : S) * D.toFun a - a * D.toFun (s : S)))
  have h1 : ↑(c * c) * (↑(s * s) * ((m : S) * D.toFun p - p * D.toFun (m : S))) -
      ↑(c * c) * (↑(m * m) * ((s : S) * D.toFun a - a * D.toFun (s : S))) =
      (c : S) * (m : S) * (s : S) *
        ((c : S) * (p * D.toFun (s : S) + (s : S) * D.toFun p) +
          p * (s : S) * D.toFun (c : S) -
         ((c : S) * (a * D.toFun (m : S) + (m : S) * D.toFun a) +
          a * (m : S) * D.toFun (c : S))) +
      ((c : S) * (a * (m : S)) - (c : S) * (p * (s : S))) *
        ((m : S) * (s : S) * D.toFun (c : S) +
         (c : S) * (s : S) * D.toFun (m : S) +
         (c : S) * (m : S) * D.toFun (s : S)) := by
    simp only [Submonoid.coe_mul]; ring
  exact sub_eq_zero.mp (by rw [h1, sub_eq_zero.mpr hD, heq, sub_self, mul_zero, zero_mul, add_zero])

noncomputable def RingDeriv.localize {S T : Type*} [CommRing S] [CommRing T] [Algebra S T]
    (M : Submonoid S) [IsLocalization M T] (D : RingDeriv S) : RingDeriv T where
  toFun t :=
    let pm := IsLocalization.sec M t
    IsLocalization.mk' T ((pm.2 : S) * D.toFun pm.1 - pm.1 * D.toFun (pm.2 : S)) (pm.2 * pm.2)
  map_add' x y := by
    have hsec : ∀ t : T, IsLocalization.mk' T (IsLocalization.sec M t).1
        (IsLocalization.sec M t).2 = t := fun t => IsLocalization.mk'_sec _ t
    obtain ⟨a, s, hx⟩ := IsLocalization.exists_mk'_eq M x; rw [← hx]
    obtain ⟨b, u, hy⟩ := IsLocalization.exists_mk'_eq M y; rw [← hy]
    rw [deriv_quot_well M D _ a _ s (hsec _), deriv_quot_well M D _ b _ u (hsec _),
      deriv_quot_well M D _ (a * (u : S) + b * (s : S)) _ (s * u)
        ((hsec _).trans (IsLocalization.mk'_add a b s u).symm),
      ← IsLocalization.mk'_add, IsLocalization.eq]
    exact ⟨1, by simp only [Submonoid.coe_mul, OneMemClass.coe_one, D.map_add', D.map_mul']; ring⟩
  map_mul' x y := by
    have hsec : ∀ t : T, IsLocalization.mk' T (IsLocalization.sec M t).1
        (IsLocalization.sec M t).2 = t := fun t => IsLocalization.mk'_sec _ t
    obtain ⟨a, s, hx⟩ := IsLocalization.exists_mk'_eq M x; rw [← hx]
    obtain ⟨b, u, hy⟩ := IsLocalization.exists_mk'_eq M y; rw [← hy]
    rw [deriv_quot_well M D _ a _ s (hsec _), deriv_quot_well M D _ b _ u (hsec _),
      deriv_quot_well M D _ (a * b) _ (s * u)
        ((hsec _).trans (IsLocalization.mk'_mul T a b s u).symm),
      ← IsLocalization.mk'_mul, ← IsLocalization.mk'_mul,
      ← IsLocalization.mk'_add, IsLocalization.eq]
    exact ⟨1, by simp only [Submonoid.coe_mul, OneMemClass.coe_one, D.map_mul']; ring⟩

lemma RingDeriv.localize_algebraMap {S T : Type*} [CommRing S] [CommRing T] [Algebra S T]
    (M : Submonoid S) [IsLocalization M T] (D : RingDeriv S) (a : S) :
    (D.localize M).toFun (algebraMap S T a) = algebraMap S T (D.toFun a) := by
  have h1 : D.toFun 1 = 0 := by simpa using D.map_mul' 1 1
  change IsLocalization.mk' T _ _ = _
  rw [deriv_quot_well M D _ a _ 1
    ((IsLocalization.mk'_sec _ _).trans (IsLocalization.mk'_one T a).symm)]
  simp [h1, IsLocalization.mk'_one]

theorem isRegularLocalRing_of_deriv_det_isUnit {S : Type*} [CommRing S] [IsRegularLocalRing S]
    {r : ℕ} (g : Fin r → S) (hg : ∀ a, g a ∈ maximalIdeal S) (D : Fin r → RingDeriv S)
    (hdet : IsUnit (Matrix.of fun a b : Fin r => (D b).toFun (g a)).det) :
    let I := Ideal.span (Set.range g)
    let _ := isLocalRing_quotient_of_le
      (Ideal.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact hg a) : I ≤ maximalIdeal S)
    IsRegularLocalRing (S ⧸ I) ∧ ringKrullDim (S ⧸ I) + (r : WithBot ℕ∞) = ringKrullDim S := by
  have hli : LinearIndependent (ResidueField S)
      (fun a : Fin r => (maximalIdeal S).toCotangent ⟨g a, hg a⟩) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    choose r_lift hr_lift using fun a : Fin r => Ideal.Quotient.mk_surjective (c a)
    have hmem : ∑ a : Fin r, r_lift a * g a ∈ maximalIdeal S ^ 2 := by
      let z0 : maximalIdeal S := ⟨∑ a : Fin r, r_lift a * g a,
        (maximalIdeal S).sum_mem fun a _ => (maximalIdeal S).mul_mem_left _ (hg a)⟩
      refine ((maximalIdeal S).toCotangent_eq_zero z0).mp ?_
      have hsum : z0 = ∑ a : Fin r, r_lift a • ⟨g a, hg a⟩ := by ext; simp [z0]
      rw [hsum, map_sum, ← hc]
      refine Finset.sum_congr rfl fun a _ => by rw [← hr_lift a]; rfl
    let M : Matrix (Fin r) (Fin r) (ResidueField S) :=
      Matrix.of fun b a => residue S ((D b).toFun (g a))
    have hMvec : M.mulVec c = 0 := by
      ext b
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
      have hDb : (D b).toFun (∑ a : Fin r, r_lift a * g a) ∈ maximalIdeal S :=
        (D b).map_mem_sq (maximalIdeal S) hmem
      rw [(D b).map_sum] at hDb
      have hdiff : (∑ a : Fin r, r_lift a * (D b).toFun (g a)) -
          (∑ a : Fin r, (D b).toFun (r_lift a * g a)) ∈ maximalIdeal S := by
        rw [← Finset.sum_sub_distrib]
        refine (maximalIdeal S).sum_mem fun a _ => ?_
        rw [(D b).map_mul']
        have hid : r_lift a * (D b).toFun (g a) -
            (r_lift a * (D b).toFun (g a) + g a * (D b).toFun (r_lift a)) =
            -(g a * (D b).toFun (r_lift a)) := by ring
        rw [hid]
        exact (maximalIdeal S).neg_mem ((maximalIdeal S).mul_mem_right _ (hg a))
      have hsum_m : ∑ a : Fin r, r_lift a * (D b).toFun (g a) ∈ maximalIdeal S := by
        have := (maximalIdeal S).add_mem hdiff hDb
        rwa [sub_add_cancel] at this
      have hres : residue S (∑ a : Fin r, r_lift a * (D b).toFun (g a)) = 0 :=
        (residue_eq_zero_iff _).mpr hsum_m
      rw [← hres, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, mul_comm]; congr 1; exact (hr_lift a).symm
    have hMdet : IsUnit M.det := by
      have hMt : M = ((residue S).mapMatrix (Matrix.of fun a b : Fin r => (D b).toFun (g a))).transpose :=
        by ext b a; rfl
      rw [hMt, Matrix.det_transpose, ← (residue S).map_det]
      exact hdet.map (residue S)
    have hc0 : c = 0 := by
      classical
      have := congrArg M.adjugate.mulVec hMvec
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact (smul_eq_zero.mp this).resolve_left hMdet.ne_zero
    exact fun a => congrFun hc0 a
  exact isRegularLocalRing_quot_of_linearIndependent (fun a => ⟨g a, hg a⟩) hli

/-! ### B3: Jacobian minor existence on `MvPolynomial (Fin m) K` -/

private lemma jacobian_diag_and_dim {K : Type} [Field K] [CharZero K] {m : ℕ}
    (p : Ideal (MvPolynomial (Fin m) K)) [hp : p.IsPrime]
    (hdim_int : ∀ {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] (f : R₁ →+* R₂),
      Function.Injective f → f.IsIntegral → ringKrullDim R₂ = ringKrullDim R₁)
    (Tf : Finset (Fin m))
    (hTind : AlgebraicIndependent K (fun t : Tf =>
      algebraMap (MvPolynomial (Fin m) K ⧸ p) (FractionRing (MvPolynomial (Fin m) K ⧸ p))
        (Ideal.Quotient.mk p (MvPolynomial.X t.1))))
    (ιT : MvPolynomial Tf K →+* (MvPolynomial (Fin m) K ⧸ p))
    (hιTF_eq : (algebraMap (MvPolynomial (Fin m) K ⧸ p)
        (FractionRing (MvPolynomial (Fin m) K ⧸ p))).comp ιT =
      (MvPolynomial.aeval (fun t : Tf =>
        algebraMap (MvPolynomial (Fin m) K ⧸ p) (FractionRing (MvPolynomial (Fin m) K ⧸ p))
          (Ideal.Quotient.mk p (MvPolynomial.X t.1)))).toRingHom)
    (hιT_inj : Function.Injective ιT)
    (halg : ∀ i : Fin m, ∃ P_i : Polynomial (MvPolynomial Tf K), P_i ≠ 0 ∧
      Polynomial.eval₂ ιT (Ideal.Quotient.mk p (MvPolynomial.X i)) P_i = 0) :
    (Tf.card : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin m) K ⧸ p) ∧
    (∀ k : Fin m, k ∉ Tf →
      ∃ hk : MvPolynomial (Fin m) K, hk ∈ p ∧ MvPolynomial.pderiv k hk ∉ p ∧
        ∀ ℓ : Fin m, ℓ ∉ Tf → ℓ ≠ k → MvPolynomial.pderiv ℓ hk = 0) := by
  classical
  let Q := MvPolynomial (Fin m) K
  let D₀ := Q ⧸ p
  let F := FractionRing D₀
  let xF : Fin m → F := fun i => algebraMap D₀ F (Ideal.Quotient.mk p (MvPolynomial.X i))
  let PT := MvPolynomial Tf K
  -- Lower bound `Tf.card ≤ ringKrullDim D₀`!
  have hTf_le_dim : (Tf.card : WithBot ℕ∞) ≤ ringKrullDim D₀ := by
    choose P_i hPi_ne hPi_ev using halg
    let s₀ : PT := ∏ i : Fin m, (P_i i).leadingCoeff
    have hs₀_ne : s₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
      Polynomial.leadingCoeff_ne_zero.mpr (hPi_ne i)
    let PTs := Localization.Away s₀
    let D₀s := Localization.Away (ιT s₀)
    have _ : IsDomain PTs := IsLocalization.isDomain_localization (by
      intro _ h; rcases h with ⟨ℓ, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero ℓ hs₀_ne))
    have hιs_ne : ιT s₀ ≠ 0 := fun h => hs₀_ne (hιT_inj (h.trans (map_zero _).symm))
    let j : PTs →+* D₀s := IsLocalization.lift (M := Submonoid.powers s₀)
      (g := (algebraMap D₀ D₀s).comp ιT) (by
        rintro ⟨_, k, rfl⟩
        simp only [RingHom.comp_apply, map_pow]
        exact (IsLocalization.map_units D₀s (⟨ιT s₀, 1, pow_one _⟩ : Submonoid.powers (ιT s₀))).pow k)
    have hj_comp : j.comp (algebraMap PT PTs) = (algebraMap D₀ D₀s).comp ιT :=
      RingHom.ext fun x => IsLocalization.lift_eq _ x
    have hj_inj : Function.Injective j := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨a, ⟨_, k, rfl⟩, hz'⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers s₀) z
      rw [← hz'] at hz ⊢
      have hmul : j (IsLocalization.mk' PTs a (⟨s₀ ^ k, k, rfl⟩ : Submonoid.powers s₀)) *
          algebraMap D₀ D₀s (ιT (s₀ ^ k)) = algebraMap D₀ D₀s (ιT a) := by
        have hmap : algebraMap D₀ D₀s (ιT (s₀ ^ k)) = j (algebraMap PT PTs (s₀ ^ k)) :=
          (RingHom.congr_fun hj_comp (s₀ ^ k)).symm
        rw [hmap, ← map_mul, IsLocalization.mk'_spec]
        exact RingHom.congr_fun hj_comp a
      rw [hz, zero_mul] at hmul
      have hsub_nzd : Submonoid.powers (ιT s₀) ≤ nonZeroDivisors D₀ := by
        rintro _ ⟨ℓ, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero ℓ hιs_ne)
      have ha_zero : ιT a = 0 :=
        IsLocalization.injective D₀s hsub_nzd (hmul.symm.trans (map_zero _).symm)
      rw [hιT_inj (ha_zero.trans (map_zero _).symm), IsLocalization.mk'_zero]
    have hj_int : j.IsIntegral := by
      have hX_int : ∀ i : Fin m,
          RingHom.IsIntegralElem j (algebraMap D₀ D₀s (Ideal.Quotient.mk p (MvPolynomial.X i))) :=
        fun i => by
          have hs₀_unit : IsUnit (algebraMap PT PTs s₀) :=
            IsLocalization.map_units PTs (⟨s₀, 1, pow_one s₀⟩ : Submonoid.powers s₀)
          have hlc_unit : IsUnit (algebraMap PT PTs (P_i i).leadingCoeff) :=
            isUnit_of_dvd_unit (map_dvd (algebraMap PT PTs)
              (Finset.dvd_prod_of_mem (fun k : Fin m => (P_i k).leadingCoeff) (Finset.mem_univ i)))
              hs₀_unit
          let u := hlc_unit.unit
          let q : Polynomial PTs := Polynomial.C (↑u⁻¹ : PTs) * (P_i i).map (algebraMap PT PTs)
          have hdeg : q.natDegree = (P_i i).natDegree := le_antisymm
            ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_map_le)
            (Polynomial.le_natDegree_of_ne_zero (by
              rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, ← Polynomial.leadingCoeff,
                show (↑u⁻¹ : PTs) * algebraMap PT PTs (P_i i).leadingCoeff = 1 from u.inv_val]
              exact one_ne_zero))
          have hq_mon : q.Monic := by
            rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, Polynomial.coeff_C_mul,
              Polynomial.coeff_map, ← Polynomial.leadingCoeff, show (↑u⁻¹ : PTs) * algebraMap PT PTs (P_i i).leadingCoeff = 1 from u.inv_val]
          refine ⟨q, hq_mon, ?_⟩
          rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_map, hj_comp,
            ← Polynomial.hom_eval₂, hPi_ev i, map_zero, mul_zero]
      have hD₀_int : ∀ d : D₀, RingHom.IsIntegralElem j (algebraMap D₀ D₀s d) := fun d => by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective d
        induction f using MvPolynomial.induction_on with
        | C a =>
          have heq : algebraMap D₀ D₀s (Ideal.Quotient.mk p (MvPolynomial.C a)) =
              j (algebraMap PT PTs (MvPolynomial.C a)) := by
            have h1 := (RingHom.congr_fun hj_comp (MvPolynomial.C a)).symm
            have h2 : algebraMap D₀ F (ιT (MvPolynomial.C a)) =
                algebraMap D₀ F (Ideal.Quotient.mk p (MvPolynomial.C a)) := by
              change ((algebraMap D₀ F).comp ιT) (MvPolynomial.C a) = _
              rw [hιTF_eq]; change MvPolynomial.aeval _ (algebraMap K PT a) = _
              rw [AlgHom.commutes]; rfl
            have h2' : ιT (MvPolynomial.C a) = Ideal.Quotient.mk p (MvPolynomial.C a) :=
              IsFractionRing.injective D₀ F h2
            exact h2' ▸ h1
          rw [heq]; exact RingHom.isIntegralElem_map j
        | add f₁ f₂ ih₁ ih₂ =>
          simp only [map_add]; exact RingHom.IsIntegralElem.add _ ih₁ ih₂
        | mul_X f i ih =>
          simp only [map_mul]; exact RingHom.IsIntegralElem.mul _ ih (hX_int i)
      intro z
      obtain ⟨d, ⟨_, k, rfl⟩, hz'⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (ιT s₀)) z
      rw [← hz']
      let us := (IsLocalization.map_units PTs (⟨s₀ ^ k, k, rfl⟩ : Submonoid.powers s₀)).unit
      have hfac : IsLocalization.mk' D₀s d (⟨ιT s₀ ^ k, k, rfl⟩ : Submonoid.powers (ιT s₀)) =
          algebraMap D₀ D₀s d * j (↑us⁻¹ : PTs) := by
        apply (IsLocalization.map_units D₀s (⟨ιT s₀ ^ k, k, rfl⟩ : Submonoid.powers (ιT s₀))).mul_left_inj.mp
        have hlhs : algebraMap D₀ D₀s (ιT s₀ ^ k) *
            IsLocalization.mk' D₀s d (⟨ιT s₀ ^ k, k, rfl⟩ : Submonoid.powers (ιT s₀)) =
            algebraMap D₀ D₀s d :=
          IsLocalization.mk'_spec' D₀s d (⟨ιT s₀ ^ k, k, rfl⟩ : Submonoid.powers (ιT s₀))
        have h1 : algebraMap D₀ D₀s (ιT s₀ ^ k) * j (↑us⁻¹ : PTs) = 1 := by
          rw [← map_pow ιT, show algebraMap D₀ D₀s (ιT (s₀ ^ k)) =
            j (algebraMap PT PTs (s₀ ^ k)) from (RingHom.congr_fun hj_comp _).symm,
            ← map_mul, show algebraMap PT PTs (s₀ ^ k) * (↑us⁻¹ : PTs) = 1 from us.val_inv,
            map_one]
        change _ * algebraMap D₀ D₀s (ιT s₀ ^ k) = _ * algebraMap D₀ D₀s (ιT s₀ ^ k)
        rw [mul_comm _ (algebraMap D₀ D₀s (ιT s₀ ^ k)), hlhs,
          show algebraMap D₀ D₀s d * j (↑us⁻¹ : PTs) * algebraMap D₀ D₀s (ιT s₀ ^ k) =
            algebraMap D₀ D₀s d * (algebraMap D₀ D₀s (ιT s₀ ^ k) * j (↑us⁻¹ : PTs)) by ring,
          h1, mul_one]
      rw [hfac]
      exact RingHom.IsIntegralElem.mul _ (hD₀_int d) (RingHom.isIntegralElem_map j)
    -- `ringKrullDim PTs ≥ Tf.card` via evaluation at a non-root `a : Tf → K` of `s₀`!
    have ⟨a, ha⟩ : ∃ a : Tf → K, MvPolynomial.eval a s₀ ≠ 0 := by
      by_contra hall
      exact hs₀_ne (MvPolynomial.funext fun a => by
        rw [map_zero]; exact Classical.not_not.mp fun h => hall ⟨a, h⟩)
    let eT : Fin Tf.card ≃ Tf := (Fintype.equivFinOfCardEq (Fintype.card_coe Tf)).symm
    let πk : Fin (Tf.card + 1) → (PT →ₐ[K] PT) := fun k =>
      MvPolynomial.aeval (fun t : Tf =>
        if (eT.symm t : ℕ) < (k : ℕ) then MvPolynomial.C (a t) else MvPolynomial.X t)
    let pChain : Fin (Tf.card + 1) → Ideal PT := fun k => RingHom.ker (πk k).toRingHom
    have hpChain_prime : ∀ k, (pChain k).IsPrime := fun k => RingHom.ker_isPrime _
    have hpChain_disj : ∀ k, Disjoint (Submonoid.powers s₀ : Set PT) (pChain k : Set PT) :=
      fun k => Set.disjoint_left.mpr fun w hw hmem => by
        rcases hw with ⟨ℓ, rfl⟩
        have hcomp : (MvPolynomial.eval a).comp (πk k).toRingHom = MvPolynomial.eval a := by
          apply MvPolynomial.ringHom_ext
          · intro c
            change MvPolynomial.eval a ((πk k) (algebraMap K PT c)) = _
            rw [AlgHom.commutes]; rfl
          · intro t
            change MvPolynomial.eval a ((πk k) (MvPolynomial.X t)) = MvPolynomial.eval a (MvPolynomial.X t)
            rw [MvPolynomial.aeval_X]; split_ifs <;> simp
        have h0 : MvPolynomial.eval a (s₀ ^ ℓ) = 0 := by
          rw [← hcomp, RingHom.comp_apply]
          change MvPolynomial.eval a (πk k (s₀ ^ ℓ)) = 0
          have hm : πk k (s₀ ^ ℓ) = 0 := hmem
          rw [hm, map_zero]
        rw [map_pow] at h0
        exact pow_ne_zero ℓ ha h0
    have hpChain_lt : ∀ k : Fin Tf.card, pChain k.castSucc < pChain k.succ := fun k => by
      have hcomp : (πk k.succ).comp (πk k.castSucc) = πk k.succ := by
        apply MvPolynomial.algHom_ext; intro t
        simp only [AlgHom.comp_apply, πk, MvPolynomial.aeval_X, Fin.val_castSucc, Fin.val_succ]
        by_cases h1 : (eT.symm t : ℕ) < (k : ℕ)
        · have h2 : (eT.symm t : ℕ) < (k : ℕ) + 1 := Nat.lt_succ_of_lt h1
          rw [if_pos h1, if_pos h2]
          exact (πk k.succ).commutes (a t)
        · rw [if_neg h1, MvPolynomial.aeval_X]
      refine lt_of_le_of_ne (fun f hf => by
        change πk k.succ f = 0
        rw [← hcomp, AlgHom.comp_apply]
        have hf0 : πk k.castSucc f = 0 := hf
        rw [hf0, map_zero]) fun heq => ?_
      let g₀ : PT := MvPolynomial.X (eT k) - MvPolynomial.C (a (eT k))
      have hg_in : g₀ ∈ pChain k.succ := by
        show (πk k.succ) (MvPolynomial.X (eT k) - MvPolynomial.C (a (eT k))) = 0
        rw [map_sub, MvPolynomial.aeval_X, Equiv.symm_apply_apply,
          if_pos (show (k : ℕ) < (k.succ : ℕ) from Nat.lt_succ_self _), show (πk k.succ) (MvPolynomial.C (a (eT k))) = MvPolynomial.C (a (eT k)) from (πk k.succ).commutes _]; exact sub_self _
      have hg_out : g₀ ∉ pChain k.castSucc := by
        show (πk k.castSucc) (MvPolynomial.X (eT k) - MvPolynomial.C (a (eT k))) ≠ 0
        rw [map_sub, MvPolynomial.aeval_X, Equiv.symm_apply_apply,
          if_neg (show ¬ (k : ℕ) < (k.castSucc : ℕ) from lt_irrefl _), show (πk k.castSucc) (MvPolynomial.C (a (eT k))) = MvPolynomial.C (a (eT k)) from (πk k.castSucc).commutes _]
        intro h0
        have h1 := congrArg (MvPolynomial.eval (fun t => a t + 1)) h0
        rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, map_zero] at h1
        exact one_ne_zero (by linear_combination h1)
      exact hg_out (heq ▸ hg_in)
    let sChain : LTSeries (PrimeSpectrum PTs) :=
      { length := Tf.card
        toFun := fun k => ⟨Ideal.map (algebraMap PT PTs) (pChain k),
          IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers s₀) PTs _
            (hpChain_prime k) (hpChain_disj k)⟩
        step := fun k => by
          change Ideal.map _ (pChain k.castSucc) < Ideal.map _ (pChain k.succ)
          refine lt_of_le_of_ne (Ideal.map_mono (hpChain_lt k).le) fun heq =>
            (hpChain_lt k).ne ?_
          have h1 := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers s₀) PTs
            (hpChain_prime k.castSucc) (hpChain_disj k.castSucc)
          have h2 := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers s₀) PTs
            (hpChain_prime k.succ) (hpChain_disj k.succ)
          exact h1.symm.trans ((congrArg (Ideal.comap _) heq).trans h2) }
    have hPTs : (Tf.card : WithBot ℕ∞) ≤ ringKrullDim PTs :=
      le_iSup (fun u : LTSeries (PrimeSpectrum PTs) => (u.length : WithBot ℕ∞)) sChain
    have hD₀s_le : ringKrullDim D₀s ≤ ringKrullDim D₀ :=
      iSup_le fun s : LTSeries (PrimeSpectrum D₀s) => by
        let s' : LTSeries (PrimeSpectrum D₀) :=
          { length := s.length
            toFun := fun k => PrimeSpectrum.comap (algebraMap D₀ D₀s) (s k)
            step := fun k => by
              have hk : (s k.castSucc).asIdeal < (s k.succ).asIdeal := s.step k
              refine lt_of_le_of_ne (Ideal.comap_mono hk.le) fun heq => hk.ne ?_
              have h1 := IsLocalization.map_under (Submonoid.powers (ιT s₀)) D₀s (s k.castSucc).asIdeal
              have h2 := IsLocalization.map_under (Submonoid.powers (ιT s₀)) D₀s (s k.succ).asIdeal
              exact h1.symm.trans ((congrArg (Ideal.map _) heq).trans h2) }
        exact le_iSup (fun u : LTSeries (PrimeSpectrum D₀) => (u.length : WithBot ℕ∞)) s'
    exact hPTs.trans ((hdim_int j hj_inj hj_int).symm.le.trans hD₀s_le)
  refine ⟨hTf_le_dim, ?_⟩
  clear hTf_le_dim
  -- For each `k ∉ Tf`, build `hk ∈ p` using only `Tf ∪ {k}` with `pderiv k hk ∉ p`!
  intro k hknT
  obtain ⟨Pk, hPk_ne, hPk_ev⟩ := halg k
  let ιTF : PT →ₐ[K] F := MvPolynomial.aeval (fun t : Tf => xF t.1)
  have hιTF_inj : Function.Injective ιTF :=
    algebraicIndependent_iff_injective_aeval.mp hTind
  let KT := FractionRing PT
  let jKT : KT →+* F := IsFractionRing.lift hιTF_inj
  let _ : Algebra KT F := jKT.toAlgebra
  have halg_k : IsAlgebraic KT (xF k) := by
    refine ⟨Pk.map (algebraMap PT KT), fun h0 => hPk_ne ?_, ?_⟩
    · refine Polynomial.ext fun n => ?_
      rw [Polynomial.coeff_zero]
      have hcn := congrArg (fun q : Polynomial KT => q.coeff n) h0
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hcn
      rw [← map_zero (algebraMap PT KT)] at hcn
      exact IsFractionRing.injective PT KT hcn
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : jKT.comp (algebraMap PT KT) = (algebraMap D₀ F).comp ιT := by
        rw [hιTF_eq]; apply MvPolynomial.ringHom_ext
        · intro a
          change jKT (algebraMap PT KT (MvPolynomial.C a)) =
            (MvPolynomial.aeval (fun t : Tf => xF t.1)) (MvPolynomial.C a)
          exact IsFractionRing.lift_algebraMap hιTF_inj _
        · intro t
          change jKT (algebraMap PT KT (MvPolynomial.X t)) =
            (MvPolynomial.aeval (fun t : Tf => xF t.1)) (MvPolynomial.X t)
          exact IsFractionRing.lift_algebraMap hιTF_inj _
      change Polynomial.eval₂ (jKT.comp (algebraMap PT KT)) (xF k) Pk = 0
      rw [hcomp, ← Polynomial.hom_eval₂, hPk_ev, map_zero]
  have hint_k : IsIntegral KT (xF k) := halg_k.isIntegral
  let μ : Polynomial KT := minpoly KT (xF k)
  have hczPT : CharZero PT := ⟨fun a b h => Nat.cast_injective (R := K)
    (MvPolynomial.C_injective Tf K (by simpa only [map_natCast] using h))⟩
  have hczKT : CharZero KT := ⟨fun a b h => Nat.cast_injective (R := PT)
    (IsFractionRing.injective PT KT (by simpa only [map_natCast] using h))⟩
  have hμ'_ne : Polynomial.aeval (xF k) μ.derivative ≠ 0 := fun h0 => by
    have hdvd : μ ∣ μ.derivative := minpoly.dvd KT (xF k) h0
    have hpos : 0 < μ.natDegree := minpoly.natDegree_pos hint_k
    have hd_ne : μ.derivative ≠ 0 := fun hd0 =>
      (Nat.ne_of_gt hpos) (Polynomial.derivative_eq_zero.mp hd0)
    exact (not_le_of_gt (Polynomial.natDegree_derivative_lt (Nat.ne_of_gt hpos)))
      (Polynomial.natDegree_le_of_dvd hdvd hd_ne)
  have hsurj_μ : ∀ n : ℕ, ∃ a : PT, ∃ s : nonZeroDivisors PT,
      IsLocalization.mk' KT a s = μ.coeff n := fun n => by
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (nonZeroDivisors PT) (μ.coeff n)
    exact ⟨a, s, (IsLocalization.mk'_eq_iff_eq_mul.mpr h.symm)⟩
  choose num den hnd using hsurj_μ
  let d : PT := ∏ n ∈ μ.support, (den n : PT)
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n _ =>
    mem_nonZeroDivisors_iff_ne_zero.mp (den n).2
  let Pμ : Polynomial PT := ∑ n ∈ μ.support,
    Polynomial.monomial n (num n * ∏ i ∈ μ.support.erase n, (den i : PT))
  have hPμ : Pμ.map (algebraMap PT KT) = Polynomial.C (algebraMap PT KT d) * μ := by
    ext n
    simp only [Pμ, Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Finset.sum_ite_eq', Polynomial.coeff_C_mul]
    split_ifs with hn
    · have hdf : d = (den n : PT) * ∏ i ∈ μ.support.erase n, (den i : PT) :=
        (Finset.mul_prod_erase μ.support (fun i => (den i : PT)) hn).symm
      have hkn : algebraMap PT KT (num n) = μ.coeff n * algebraMap PT KT (den n : PT) := by
        rw [← hnd n, IsLocalization.mk'_spec]
      rw [map_mul, hkn, hdf, map_mul]; ring
    · rw [map_zero, Polynomial.notMem_support_iff.mp hn, mul_zero]
  let embT : PT →ₐ[K] Q := MvPolynomial.rename Subtype.val
  let hk : Q := Polynomial.eval₂ embT.toRingHom (MvPolynomial.X k) Pμ
  have hquot_F : ∀ f : Q,
      algebraMap D₀ F (Ideal.Quotient.mk p f) = MvPolynomial.aeval xF f := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a =>
      change algebraMap D₀ F (algebraMap K D₀ a) = (MvPolynomial.aeval xF) (algebraMap K Q a)
      rw [AlgHom.commutes]; rfl
    | add a b iha ihb => simp [map_add, iha, ihb]
    | mul_X a i iha => simp [map_mul, iha, xF]
  have hcomp_emb : (MvPolynomial.aeval xF).toRingHom.comp embT.toRingHom =
      jKT.comp (algebraMap PT KT) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change (MvPolynomial.aeval xF) (embT (algebraMap K PT a)) =
        jKT (algebraMap PT KT (MvPolynomial.C a))
      rw [IsFractionRing.lift_algebraMap, AlgHom.commutes, AlgHom.commutes]
      exact (ιTF.commutes a).symm
    · intro t
      change (MvPolynomial.aeval xF) (MvPolynomial.rename Subtype.val (MvPolynomial.X t)) =
        jKT (algebraMap PT KT (MvPolynomial.X t))
      rw [IsFractionRing.lift_algebraMap, MvPolynomial.rename_X, MvPolynomial.aeval_X]
      change xF t.1 = (MvPolynomial.aeval (fun s : Tf => xF s.1)) (MvPolynomial.X t)
      rw [MvPolynomial.aeval_X]
  have hhk_mem : hk ∈ p := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply IsFractionRing.injective D₀ F
    rw [map_zero, hquot_F]
    change (MvPolynomial.aeval xF).toRingHom (Polynomial.eval₂ embT.toRingHom (MvPolynomial.X k) Pμ) = 0
    rw [Polynomial.hom_eval₂, hcomp_emb, show (MvPolynomial.aeval xF).toRingHom (MvPolynomial.X k) = xF k from MvPolynomial.aeval_X xF k,
      ← Polynomial.eval₂_map, hPμ, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    change jKT (algebraMap PT KT d) * Polynomial.aeval (xF k) μ = 0
    rw [minpoly.aeval, mul_zero]
  have hpderiv_emb : ∀ ℓ : Fin m, ℓ ∉ Tf → ∀ w : PT, MvPolynomial.pderiv ℓ (embT w) = 0 :=
    fun ℓ hℓ w => by
      induction w using MvPolynomial.induction_on with
      | C a =>
        change (MvPolynomial.pderiv ℓ) (embT (algebraMap K PT a)) = 0
        rw [AlgHom.commutes]; exact MvPolynomial.pderiv_C
      | add a b iha ihb => simp [map_add, iha, ihb]
      | mul_X a t iha =>
        have hne : t.1 ≠ ℓ := fun h => hℓ (h ▸ t.2)
        rw [map_mul, Derivation.leibniz, iha, smul_zero, add_zero, show embT (MvPolynomial.X t) = MvPolynomial.X t.1 from MvPolynomial.rename_X _ _, MvPolynomial.pderiv_X]; simp [hne]
  have hpderiv_poly : ∀ P : Polynomial PT,
      MvPolynomial.pderiv k (Polynomial.eval₂ embT.toRingHom (MvPolynomial.X k) P) =
      Polynomial.eval₂ embT.toRingHom (MvPolynomial.X k) P.derivative := fun P => by
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ =>
      rw [Polynomial.eval₂_add, map_add, ih₁, ih₂, Polynomial.derivative_add, Polynomial.eval₂_add]
    | monomial e a =>
      rw [Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Polynomial.eval₂_monomial,
        Derivation.leibniz, show (MvPolynomial.pderiv k) (embT.toRingHom a) = 0 from hpderiv_emb k hknT a, smul_zero, add_zero, smul_eq_mul, map_mul,
        map_natCast]
      cases e with
      | zero => simp
      | succ e' =>
        rw [Derivation.leibniz_pow, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one]
        simp [mul_assoc]
  have hhk_dk : MvPolynomial.pderiv k hk ∉ p := fun hmem => by
    have h0 : algebraMap D₀ F (Ideal.Quotient.mk p (MvPolynomial.pderiv k hk)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    rw [hquot_F, hpderiv_poly] at h0
    change (MvPolynomial.aeval xF).toRingHom
      (Polynomial.eval₂ embT.toRingHom (MvPolynomial.X k) Pμ.derivative) = 0 at h0
    rw [Polynomial.hom_eval₂, hcomp_emb,
      show (MvPolynomial.aeval xF).toRingHom (MvPolynomial.X k) = xF k from
        MvPolynomial.aeval_X xF k,
      ← Polynomial.eval₂_map, ← Polynomial.derivative_map, hPμ,
      Polynomial.derivative_C_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h0
    have hd_ne_F : jKT (algebraMap PT KT d) ≠ 0 := by
      rw [IsFractionRing.lift_algebraMap]
      exact fun h => hd0 (hιTF_inj (h.trans (map_zero _).symm))
    exact hμ'_ne ((mul_eq_zero.mp h0).resolve_left hd_ne_F)
  have hhk_dℓ : ∀ ℓ : Fin m, ℓ ∉ Tf → ℓ ≠ k → MvPolynomial.pderiv ℓ hk = 0 :=
    fun ℓ hℓ hne => by
      show MvPolynomial.pderiv ℓ (Polynomial.eval₂ embT.toRingHom (MvPolynomial.X k) Pμ) = 0
      induction Pμ using Polynomial.induction_on' with
      | add P₁ P₂ ih₁ ih₂ => rw [Polynomial.eval₂_add, map_add, ih₁, ih₂, add_zero]
      | monomial e a =>
        rw [Polynomial.eval₂_monomial, Derivation.leibniz, show (MvPolynomial.pderiv ℓ) (embT.toRingHom a) = 0 from hpderiv_emb ℓ hℓ a, smul_zero, add_zero]
        cases e with
        | zero => simp
        | succ e' =>
          have hX0 : MvPolynomial.pderiv ℓ (MvPolynomial.X k : Q) = 0 := by
            simp [MvPolynomial.pderiv_X, hne.symm]
          rw [Derivation.leibniz_pow, hX0]; simp
  exact ⟨hk, hhk_mem, hhk_dk, hhk_dℓ⟩

private lemma exists_det_ne_zero_cols {F : Type*} [Field F] {r m : ℕ}
    (w : Fin r → (Fin m → F)) (hw_li : LinearIndependent F w) :
    ∃ idx : Fin r → Fin m, (Matrix.of fun a b : Fin r => w a (idx b)).det ≠ 0 := by
  classical
  let col : Fin m → (Fin r → F) := fun j a => w a j
  have hcol_top : ⊤ ≤ Submodule.span F (Set.range col) := by
    by_contra hntop
    let U := Submodule.span F (Set.range col)
    have hne : U ≠ ⊤ := fun h => hntop (h ▸ le_rfl)
    have _ : Nontrivial ((Fin r → F) ⧸ U) := Submodule.Quotient.nontrivial_iff.mpr hne
    obtain ⟨q, hq⟩ := exists_ne (0 : (Fin r → F) ⧸ U)
    let bQ := Module.finBasis F ((Fin r → F) ⧸ U)
    have hne_r : bQ.repr q ≠ 0 := fun h => hq (bQ.repr.injective (h.trans (map_zero _).symm))
    have ⟨iq, hiq⟩ : ∃ iq, bQ.repr q iq ≠ 0 := by
      by_contra hall
      exact hne_r (Finsupp.ext fun i => Classical.not_not.mp fun h => hall ⟨i, h⟩)
    let φ : (Fin r → F) →ₗ[F] F := (bQ.coord iq).comp U.mkQ
    let c : Fin r → F := fun a => φ (Pi.single a 1)
    have hcsum : ∑ a : Fin r, c a • w a = 0 := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have h0 : φ (col j) = 0 := by
        have hm : U.mkQ (col j) = 0 :=
          (Submodule.Quotient.mk_eq_zero U).mpr (Submodule.subset_span ⟨j, rfl⟩)
        change bQ.coord iq (U.mkQ (col j)) = 0; rw [hm, map_zero]
      have hexp : col j = ∑ a : Fin r, w a j • Pi.single a (1 : F) := by
        ext a; simp [col, Pi.single_apply]
      rw [hexp, map_sum] at h0
      simp only [map_smul, smul_eq_mul] at h0
      simpa only [c, mul_comm] using h0
    have hc0 : ∀ a, c a = 0 := Fintype.linearIndependent_iff.mp hw_li c hcsum
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective U q
    refine hiq ?_
    change φ v = 0
    have hv : v = ∑ a : Fin r, v a • Pi.single a (1 : F) := by
      ext a; simp [Pi.single_apply]
    rw [hv, map_sum]; simp [c, hc0]
  obtain ⟨B, hBsub, hBspan, hBli⟩ := exists_linearIndependent F (Set.range col)
  have hBtop : ⊤ ≤ Submodule.span F B := hcol_top.trans (le_of_eq hBspan.symm)
  let bB : Module.Basis B F (Fin r → F) := Module.Basis.mk hBli (by simpa using hBtop)
  have hBfin : B.Finite := hBli.setFinite
  let _ : Fintype B := hBfin.fintype
  have hcardB : Fintype.card B = r := by
    have hfr := Module.finrank_eq_card_basis bB
    rw [Module.finrank_fin_fun] at hfr; exact hfr.symm
  let eB : Fin r ≃ B := (Fintype.equivFinOfCardEq hcardB).symm
  choose idx hidx using fun b : Fin r =>
    show ∃ j : Fin m, col j = (eB b : Fin r → F) from hBsub (eB b).2
  refine ⟨idx, fun hdet0 => ?_⟩
  let M : Matrix (Fin r) (Fin r) F := Matrix.of fun a b => w a (idx b)
  have hcols_li : LinearIndependent F M.col := by
    have heq : M.col = fun b : Fin r => bB (eB b) := by
      ext b a; change col (idx b) a = _; rw [hidx b]; simp [bB]
    rw [heq]; exact bB.linearIndependent.comp eB eB.injective
  have hdet_ne : M.det ≠ 0 := by
    let fL : (Fin r → F) →ₗ[F] (Fin r → F) := Matrix.mulVecLin M
    have hinj : Function.Injective fL := fun v₁ v₂ h => by
      have hv0 : M.mulVec (v₁ - v₂) = 0 := by
        change fL (v₁ - v₂) = 0; rw [map_sub, h, sub_self]
      have hsum : ∑ b : Fin r, (v₁ - v₂) b • M.col b = 0 := by
        ext a; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hv0 a
      exact sub_eq_zero.mp (funext fun b =>
        Fintype.linearIndependent_iff.mp hcols_li (v₁ - v₂) hsum b)
    let eL : (Fin r → F) ≃ₗ[F] (Fin r → F) :=
      LinearEquiv.ofBijective fL ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let Minv : Matrix (Fin r) (Fin r) F := LinearMap.toMatrix' eL.symm.toLinearMap
    have hmul : M * Minv = 1 := by
      have hc : fL.comp eL.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x => eL.apply_symm_apply x
      have hm := congrArg LinearMap.toMatrix' hc
      rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at hm
      have hfl : LinearMap.toMatrix' fL = M := by ext a b; simp [fL, LinearMap.toMatrix'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
      rwa [hfl] at hm
    exact left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hmul, Matrix.det_one])
  exact hdet_ne hdet0

theorem exists_jacobian_minor_notMem {K : Type} [Field K] [CharZero K] {m : ℕ}
    (p : Ideal (MvPolynomial (Fin m) K)) [hp : p.IsPrime]
    (hcat : ∀ t : ℕ, ringKrullDim (MvPolynomial (Fin m) K ⧸ p) = (t : WithBot ℕ∞) →
      ringKrullDim (Localization.AtPrime p) + (t : WithBot ℕ∞) = (m : WithBot ℕ∞))
    (hdim_int : ∀ {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] (f : R₁ →+* R₂),
      Function.Injective f → f.IsIntegral → ringKrullDim R₂ = ringKrullDim R₁)
    {r : ℕ} (g : Fin r → MvPolynomial (Fin m) K) (hg : ∀ a, g a ∈ p)
    (hli : LinearIndependent (ResidueField (Localization.AtPrime p))
      (fun a : Fin r => (maximalIdeal (Localization.AtPrime p)).toCotangent
        ⟨algebraMap _ (Localization.AtPrime p) (g a),
          (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p _).mpr
            (hg a)⟩)) :
    ∃ idx : Fin r → Fin m,
      (Matrix.of fun a b : Fin r => MvPolynomial.pderiv (idx b) (g a)).det ∉ p := by
  classical
  let Q := MvPolynomial (Fin m) K
  let S := Localization.AtPrime p
  let D : Fin m → RingDeriv S := fun j =>
    RingDeriv.localize p.primeCompl
      ⟨MvPolynomial.pderiv j, map_add _, fun a b => by
        simpa only [smul_eq_mul] using (MvPolynomial.pderiv j).leibniz a b⟩
  have hregS : IsRegularLocalRing S := isRegularRing_iff.mp inferInstance p
  let Jraw : maximalIdeal S → (Fin m → ResidueField S) :=
    fun x j => residue S ((D j).toFun (x : S))
  have hJadd : ∀ x y : maximalIdeal S, Jraw (x + y) = Jraw x + Jraw y := fun x y => by
    ext j; simp [Jraw, (D j).map_add', map_add]
  have hJsub : ∀ x y : maximalIdeal S, Jraw (x - y) = Jraw x - Jraw y := fun x y => by
    have h1 : x - y + y = x := sub_add_cancel x y
    have := h1 ▸ hJadd (x - y) y
    ext j; have hj := congrFun this j
    simp only [Pi.add_apply, Pi.sub_apply] at hj ⊢; exact eq_sub_of_add_eq hj.symm
  have hJsmul : ∀ (s : S) (x : maximalIdeal S), Jraw (s • x) = residue S s • Jraw x :=
    fun s x => by
      ext j
      change residue S ((D j).toFun (s * (x : S))) = residue S s * residue S ((D j).toFun (x : S))
      rw [(D j).map_mul', map_add, map_mul, map_mul,
        (residue_eq_zero_iff _).mpr x.2, zero_mul, add_zero]
  have hJker : ∀ x : maximalIdeal S, (x : S) ∈ maximalIdeal S ^ 2 → Jraw x = 0 := fun x hx => by
    ext j; exact (residue_eq_zero_iff _).mpr ((D j).map_mem_sq (maximalIdeal S) hx)
  let surjC := Ideal.toCotangent_surjective (maximalIdeal S)
  let J : CotangentSpace S →ₗ[ResidueField S] (Fin m → ResidueField S) :=
    { toFun := fun v => Jraw (Function.surjInv surjC v)
      map_add' := fun v₁ v₂ => by
        set x₁ := Function.surjInv surjC v₁
        set x₂ := Function.surjInv surjC v₂
        set x₃ := Function.surjInv surjC (v₁ + v₂)
        have h0 : (maximalIdeal S).toCotangent (x₃ - (x₁ + x₂)) = 0 := by
          simp only [map_sub, map_add, x₁, x₂, x₃, Function.surjInv_eq surjC, sub_self]
        have hk := hJker _ (((maximalIdeal S).toCotangent_eq_zero _).mp h0)
        rw [hJsub, hJadd, sub_eq_zero] at hk; exact hk
      map_smul' := fun c v => by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective c
        set x := Function.surjInv surjC v
        set y := Function.surjInv surjC (Ideal.Quotient.mk (maximalIdeal S) s • v)
        have h0 : (maximalIdeal S).toCotangent (y - s • x) = 0 := by
          rw [map_sub, Function.surjInv_eq surjC]
          have hx : v = (maximalIdeal S).toCotangent x := (Function.surjInv_eq surjC v).symm
          conv_lhs => rw [hx]
          exact sub_self _
        have hk := hJker _ (((maximalIdeal S).toCotangent_eq_zero _).mp h0)
        rw [hJsub, hJsmul, sub_eq_zero] at hk; exact hk }
  have hJ_apply : ∀ f : Q, ∀ hf : f ∈ p,
      J ((maximalIdeal S).toCotangent
        ⟨algebraMap Q S f, (IsLocalization.AtPrime.to_map_mem_maximal_iff S p f).mpr hf⟩) =
      fun j => residue S (algebraMap Q S (MvPolynomial.pderiv j f)) := fun f hf => by
    let x : maximalIdeal S :=
      ⟨algebraMap Q S f, (IsLocalization.AtPrime.to_map_mem_maximal_iff S p f).mpr hf⟩
    set y := Function.surjInv surjC ((maximalIdeal S).toCotangent x)
    have h0 : (maximalIdeal S).toCotangent (y - x) = 0 := by
      rw [map_sub, Function.surjInv_eq surjC, sub_self]
    have hk := hJker _ (((maximalIdeal S).toCotangent_eq_zero _).mp h0)
    rw [hJsub, sub_eq_zero] at hk
    change Jraw y = _; rw [hk]
    ext j; change residue S ((D j).toFun (algebraMap Q S f)) = _
    rw [RingDeriv.localize_algebraMap]
  -- Pick a maximal `K`-algebraically independent subset `T ⊆ Fin m` of `xF i = (X i mod p) ∈ Frac(Q ⧸ p)`
  let D₀ := Q ⧸ p
  have hdomD₀ : IsDomain D₀ := Ideal.Quotient.isDomain p
  let F := FractionRing D₀
  let xF : Fin m → F := fun i => algebraMap D₀ F (Ideal.Quotient.mk p (MvPolynomial.X i))
  -- Build a maximal `Tf : Finset (Fin m)` such that `fun t : Tf => xF t.1` is `AlgebraicIndependent K`!
  have hex_max : ∃ Tf : Finset (Fin m),
      AlgebraicIndependent K (fun t : Tf => xF t.1) ∧
      ∀ k : Fin m, k ∉ Tf →
        ¬ AlgebraicIndependent K (fun t : (insert k Tf : Finset (Fin m)) => xF t.1) := by
    let good : Finset (Finset (Fin m)) :=
      Finset.univ.filter fun s : Finset (Fin m) => AlgebraicIndependent K (fun t : s => xF t.1)
    have hne : good.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      algebraicIndependent_empty_type⟩⟩
    obtain ⟨Tf, hTf, hmax⟩ := good.exists_max_image Finset.card hne
    refine ⟨Tf, (Finset.mem_filter.mp hTf).2, fun k hnk hind => ?_⟩
    have hle := hmax (insert k Tf) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind⟩)
    rw [Finset.card_insert_of_notMem hnk] at hle
    omega
  obtain ⟨Tf, hTind, hTmax⟩ := hex_max
  let PT := MvPolynomial Tf K
  let ιT : PT →+* D₀ := MvPolynomial.eval₂Hom (algebraMap K D₀)
    (fun t : Tf => Ideal.Quotient.mk p (MvPolynomial.X t.1))
  have hιTF_eq : (algebraMap D₀ F).comp ιT = (MvPolynomial.aeval (fun t : Tf => xF t.1)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [ιT, Algebra.algebraMap_eq_smul_one]
    · intro t; simp [ιT, xF]
  have hιT_inj : Function.Injective ιT := by
    rw [injective_iff_map_eq_zero]
    intro q hq

    have h0' : (MvPolynomial.aeval (fun t : Tf => xF t.1)) q = 0 := by
      have := RingHom.congr_fun hιTF_eq.symm q
      exact this.trans (by simp [hq])
    exact (algebraicIndependent_iff_injective_aeval.mp hTind) (h0'.trans (map_zero _).symm)
  -- For every `i : Fin m`, there is a nonzero `P_i : Polynomial PT` killing `X i mod p` in `D₀`!
  have halg : ∀ i : Fin m, ∃ P_i : Polynomial PT, P_i ≠ 0 ∧
      Polynomial.eval₂ ιT (Ideal.Quotient.mk p (MvPolynomial.X i)) P_i = 0 := by
    intro i
    by_cases hi : i ∈ Tf
    · refine ⟨Polynomial.X - Polynomial.C (MvPolynomial.X ⟨i, hi⟩), ?_, ?_⟩
      · intro h0
        have := congrArg (fun q : Polynomial PT => q.coeff 1) h0
        simp at this
      · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
        change Ideal.Quotient.mk p (MvPolynomial.X i) - ιT (MvPolynomial.X ⟨i, hi⟩) = 0
        rw [show ιT (MvPolynomial.X ⟨i, hi⟩) = Ideal.Quotient.mk p (MvPolynomial.X i) from MvPolynomial.eval₂Hom_X' _ _ _, sub_self]
    · have hdep := hTmax i hi
      rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at hdep
      have ⟨f, hfev, hf0⟩ : ∃ f : MvPolynomial (insert i Tf : Finset (Fin m)) K,
          MvPolynomial.aeval (fun t : (insert i Tf : Finset (Fin m)) => xF t.1) f = 0 ∧ f ≠ 0 := by
        by_contra h; exact hdep fun f hfev => by by_contra hf0; exact h ⟨f, hfev, hf0⟩
      -- Map `MvPolynomial (insert i Tf) K ≃ₐ[K] Polynomial PT` via `optionEquivLeft`!
      let eOpt : Option Tf ≃ (insert i Tf : Finset (Fin m)) :=
        { toFun := fun o => Option.casesOn o ⟨i, Finset.mem_insert_self i Tf⟩
            (fun t => ⟨t.1, Finset.mem_insert_of_mem t.2⟩)
          invFun := fun s => if h : s.1 = i then none
            else some ⟨s.1, (Finset.mem_insert.mp s.2).resolve_left h⟩
          left_inv := fun o => by
            cases o with
            | none => simp
            | some t =>
              have hne : t.1 ≠ i := fun h => hi (h ▸ t.2)
              simp [hne]
          right_inv := fun s => by
            by_cases h : s.1 = i
            · simp [h]; exact Subtype.ext h.symm
            · simp [h] }
      let eAlg : MvPolynomial (insert i Tf : Finset (Fin m)) K ≃ₐ[K] Polynomial PT :=
        (MvPolynomial.renameEquiv K eOpt.symm).trans (MvPolynomial.optionEquivLeft K Tf)
      refine ⟨eAlg f, fun h0 => hf0 (eAlg.injective (h0.trans (map_zero _).symm)), ?_⟩
      apply IsFractionRing.injective D₀ F
      rw [map_zero, Polynomial.hom_eval₂, hιTF_eq]
      have heval_eq : ∀ q : MvPolynomial (insert i Tf : Finset (Fin m)) K,
          Polynomial.eval₂ (MvPolynomial.aeval (fun t : Tf => xF t.1)).toRingHom (xF i) (eAlg q) =
          MvPolynomial.aeval (fun t : (insert i Tf : Finset (Fin m)) => xF t.1) q := fun q => by
        induction q using MvPolynomial.induction_on with
        | C a =>
          change Polynomial.eval₂ _ _ (eAlg (algebraMap K _ a)) =
            (MvPolynomial.aeval _) (algebraMap K _ a)
          rw [AlgEquiv.commutes, AlgHom.commutes]
          change Polynomial.eval₂ _ _ (Polynomial.C (algebraMap K PT a)) = _
          rw [Polynomial.eval₂_C]; exact AlgHom.commutes _ a
        | add a b iha ihb => rw [map_add, Polynomial.eval₂_add, map_add, iha, ihb]
        | mul_X a s iha =>
          rw [map_mul, Polynomial.eval₂_mul, map_mul, iha, MvPolynomial.aeval_X]
          congr 1
          by_cases hs : s.1 = i
          · have hsym : eOpt.symm s = none := by change (if h : s.1 = i then none else _) = none; simp [hs]
            change Polynomial.eval₂ _ (xF i)
              ((MvPolynomial.optionEquivLeft K Tf) (MvPolynomial.rename eOpt.symm (MvPolynomial.X s))) = _
            rw [MvPolynomial.rename_X, hsym, MvPolynomial.optionEquivLeft_X_none,
              Polynomial.eval₂_X, hs]
          · have hmem : s.1 ∈ Tf := (Finset.mem_insert.mp s.2).resolve_left hs
            have hsym : eOpt.symm s = some ⟨s.1, hmem⟩ := by
              change (if h : s.1 = i then none else _) = _; simp [hs]
            change Polynomial.eval₂ _ (xF i)
              ((MvPolynomial.optionEquivLeft K Tf) (MvPolynomial.rename eOpt.symm (MvPolynomial.X s))) = _
            rw [MvPolynomial.rename_X, hsym, MvPolynomial.optionEquivLeft_X_some,
              Polynomial.eval₂_C]
            exact MvPolynomial.aeval_X (R := K) (fun t : Tf => xF t.1) ⟨s.1, hmem⟩
      rw [heval_eq, hfev]
  obtain ⟨hTf_le_dim, hdiag⟩ :=
    jacobian_diag_and_dim p hdim_int Tf hTind ιT hιTF_eq hιT_inj halg
  let Tc : Finset (Fin m) := Tfᶜ
  have hcard_Tc : Tc.card + Tf.card = m := by simp [Tc]
  choose hk hhk_p hhk_dk hhk_dℓ using fun k : Tc => hdiag k.1 (Finset.mem_compl.mp k.2)
  have hli_range : LinearIndependent (ResidueField S)
      (fun k : Tc => (⟨J ((maximalIdeal S).toCotangent
        ⟨algebraMap Q S (hk k),
          (IsLocalization.AtPrime.to_map_mem_maximal_iff S p _).mpr (hhk_p k)⟩),
        ⟨_, rfl⟩⟩ : LinearMap.range J)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hck := congrFun (congrArg Subtype.val hc) k.1
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at hck
    rw [Finset.sum_eq_single k] at hck
    · rw [hJ_apply (hk k) (hhk_p k)] at hck; dsimp only at hck
      have hnz : residue S (algebraMap Q S (MvPolynomial.pderiv k.1 (hk k))) ≠ 0 := fun h0 =>
        hhk_dk k ((IsLocalization.AtPrime.to_map_mem_maximal_iff S p _).mp
          ((residue_eq_zero_iff _).mp h0))
      exact (mul_eq_zero.mp hck).resolve_right hnz
    · intro k' _ hne
      rw [hJ_apply (hk k') (hhk_p k')]; dsimp only
      rw [hhk_dℓ k' k.1 (Finset.mem_compl.mp k.2) (fun h => hne (Subtype.ext h.symm)),
        map_zero, map_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hrange_ge : Tc.card ≤ Module.finrank (ResidueField S) (LinearMap.range J) := by
    have := hli_range.fintype_card_le_finrank; rwa [Fintype.card_coe] at this
  have hdimD₀_fin : ∃ t : ℕ, ringKrullDim D₀ = (t : WithBot ℕ∞) := by
    have hle : ringKrullDim D₀ ≤ (m : WithBot ℕ∞) :=
      (ringKrullDim_le_of_surjective _ Ideal.Quotient.mk_surjective).trans (by
        rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field K,
          Nat.card_fin, zero_add])
    have hge : (0 : WithBot ℕ∞) ≤ ringKrullDim D₀ := ringKrullDim_nonneg_of_nontrivial
    lift ringKrullDim D₀ to ℕ∞ using (fun h => by rw [h] at hge; exact absurd hge (by simp)) with z
    lift z to ℕ using (fun h => by rw [h] at hle; exact (not_le_of_gt (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top m))) hle) with t
    exact ⟨t, rfl⟩
  obtain ⟨t, ht⟩ := hdimD₀_fin
  have hTf_t : Tf.card ≤ t := by rw [ht] at hTf_le_dim; exact_mod_cast hTf_le_dim
  have hdimS : Module.finrank (ResidueField S) (CotangentSpace S) ≤ Tc.card := by
    have h1 := hcat t ht
    rw [← (IsRegularLocalRing.iff_finrank_cotangentSpace S).mp hregS] at h1
    have h3 : Module.finrank (ResidueField S) (CotangentSpace S) + t = m := by exact_mod_cast h1
    omega
  have hJ_inj : Function.Injective J := by
    have hrn := LinearMap.finrank_range_add_finrank_ker J
    rw [← LinearMap.ker_eq_bot]
    exact (Submodule.finrank_eq_zero).mp (by omega)
  let w : Fin r → (Fin m → ResidueField S) := fun a j =>
    residue S (algebraMap Q S (MvPolynomial.pderiv j (g a)))
  have hw_li : LinearIndependent (ResidueField S) w := by
    have heq : w = J ∘ (fun a : Fin r => (maximalIdeal S).toCotangent
        ⟨algebraMap Q S (g a), (IsLocalization.AtPrime.to_map_mem_maximal_iff S p _).mpr (hg a)⟩) :=
      funext fun a => (hJ_apply (g a) (hg a)).symm
    rw [heq]; exact hli.map' J (LinearMap.ker_eq_bot.mpr hJ_inj)
  obtain ⟨idx, hdet_ne⟩ := exists_det_ne_zero_cols w hw_li
  refine ⟨idx, fun hmem => hdet_ne ?_⟩
  let fRS : Q →+* ResidueField S := (residue S).comp (algebraMap Q S)
  have hmap : (Matrix.of fun a b : Fin r => w a (idx b)) =
      fRS.mapMatrix (Matrix.of fun a b : Fin r => MvPolynomial.pderiv (idx b) (g a)) := by
    ext a b; rfl
  rw [hmap, ← fRS.map_det]
  exact (residue_eq_zero_iff _).mpr
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff S p _).mpr hmem)

/-! ### B4: Local quotient localization isomorphism and `IsJ2Ring` over `CharZero` fields -/

/-- For an ideal `I ≤ p` (`p` prime) in a commutative ring `Q`, the localization `(Q ⧸ I)_{p/I}` is
canonically ring-isomorphic to `Q_p ⧸ I Q_p`. -/
noncomputable def quotientLocalizationEquiv {Q : Type*} [CommRing Q] (I p : Ideal Q)
    [hp : p.IsPrime] (hIp : I ≤ p) :
    let pQ : Ideal (Q ⧸ I) := Ideal.map (Ideal.Quotient.mk I) p
    have : pQ.IsPrime := p.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rwa [Ideal.mk_ker])
    (Localization.AtPrime p ⧸ Ideal.map (algebraMap Q (Localization.AtPrime p)) I) ≃+*
      Localization.AtPrime pQ := by
  intro pQ hpQ
  let S := Localization.AtPrime p
  let IS : Ideal S := Ideal.map (algebraMap Q S) I
  let mkI := Ideal.Quotient.mk I
  let toT : Q →+* Localization.AtPrime pQ :=
    (algebraMap (Q ⧸ I) (Localization.AtPrime pQ)).comp mkI
  let fwdS : S →+* Localization.AtPrime pQ :=
    IsLocalization.lift (M := p.primeCompl) (g := toT) (by
      rintro ⟨s, hs⟩
      refine IsLocalization.map_units (Localization.AtPrime pQ) (⟨mkI s, fun hmem => hs ?_⟩ : pQ.primeCompl)
      obtain ⟨t, ht, hts⟩ :=
        (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hmem
      have := p.add_mem ht (hIp (Ideal.Quotient.eq.mp hts.symm))
      rwa [add_sub_cancel] at this)
  have hker : IS ≤ RingHom.ker fwdS := Ideal.map_le_iff_le_comap.mpr fun a ha => by
    change fwdS (algebraMap Q S a) = 0
    simp [fwdS, toT, mkI, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  let fwd : (S ⧸ IS) →+* Localization.AtPrime pQ := Ideal.Quotient.lift IS fwdS hker
  let bwdQ : (Q ⧸ I) →+* (S ⧸ IS) :=
    Ideal.Quotient.lift I ((Ideal.Quotient.mk IS).comp (algebraMap Q S))
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))
  let bwd : Localization.AtPrime pQ →+* (S ⧸ IS) :=
    IsLocalization.lift (M := pQ.primeCompl) (g := bwdQ) (by
      rintro ⟨q, hq⟩
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact (IsLocalization.map_units S (⟨s, fun hsp => hq (Ideal.mem_map_of_mem _ hsp)⟩ : p.primeCompl)).map (Ideal.Quotient.mk IS))
  have hli : Function.LeftInverse bwd fwd := fun x => by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    change (bwd.comp fwdS) z = Ideal.Quotient.mk IS z
    refine RingHom.congr_fun ?_ z
    apply IsLocalization.ringHom_ext p.primeCompl
    ext a; simp [fwdS, toT, bwd, bwdQ, mkI]
  have hri : Function.RightInverse bwd fwd := fun y => by
    change (fwd.comp bwd) y = RingHom.id _ y
    refine RingHom.congr_fun ?_ y
    apply IsLocalization.ringHom_ext pQ.primeCompl
    refine RingHom.ext fun q => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    change fwd (bwd (algebraMap (Q ⧸ I) _ (mkI a))) = algebraMap (Q ⧸ I) _ (mkI a)
    simp only [bwd, IsLocalization.lift_eq]
    change fwdS (algebraMap Q S a) = _
    simp [fwdS, toT, mkI]
  exact { fwd with invFun := bwd, left_inv := hli, right_inv := hri }

private lemma ideal_eq_span_of_regular_quot {S : Type*} [CommRing S] [IsRegularLocalRing S]
    (IS : Ideal S) (hIS_le : IS ≤ maximalIdeal S)
    (hreg_quot : let _ := isLocalRing_quotient_of_le hIS_le; IsRegularLocalRing (S ⧸ IS))
    {r : ℕ} (h : Fin r → S) (hh : ∀ a, h a ∈ IS)
    (hr_eq : Module.finrank (ResidueField S) (cotangentSubmodule IS) = r)
    (hh_li : LinearIndependent (ResidueField S)
      (fun a : Fin r => (maximalIdeal S).toCotangent ⟨h a, hIS_le (hh a)⟩)) :
    Ideal.span (Set.range h) = IS := by
  let _ : IsLocalRing (S ⧸ IS) := isLocalRing_quotient_of_le hIS_le
  let GS : Ideal S := Ideal.span (Set.range h)
  have hGS_le_IS : GS ≤ IS := Ideal.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact hh a)
  obtain ⟨hregGS, hdimGS⟩ := isRegularLocalRing_quot_of_linearIndependent
    (fun a => ⟨h a, hIS_le (hh a)⟩) hh_li
  have _ : IsDomain (S ⧸ GS) := @isDomain_of_isRegularLocalRing (S ⧸ GS) _ hregGS
  have hdimIS : ringKrullDim (S ⧸ IS) + (r : WithBot ℕ∞) = ringKrullDim S := by
    have hfr := finrank_cotangent_quot_eq IS hIS_le
    rw [hr_eq] at hfr
    rw [← (IsRegularLocalRing.iff_finrank_cotangentSpace (S ⧸ IS)).mp hreg_quot,
        ← (IsRegularLocalRing.iff_finrank_cotangentSpace S).mp inferInstance]
    exact_mod_cast hfr
  by_contra hne
  obtain ⟨y, hyIS, hyGS⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hGS_le_IS hne)
  let ybar : S ⧸ GS := Ideal.Quotient.mk GS y
  have hybar_ne : ybar ≠ 0 := fun h0 => hyGS (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hsp_le : GS ⊔ Ideal.span ({y} : Set S) ≤ IS :=
    sup_le hGS_le_IS ((Ideal.span_singleton_le_iff_mem IS).mpr hyIS)
  have hmap_y : Ideal.map (Ideal.Quotient.mk GS) (Ideal.span ({y} : Set S)) =
      Ideal.span ({ybar} : Set (S ⧸ GS)) := by rw [Ideal.map_span, Set.image_singleton]
  let eDQ : ((S ⧸ GS) ⧸ Ideal.span ({ybar} : Set (S ⧸ GS))) ≃+*
      (S ⧸ (GS ⊔ Ideal.span ({y} : Set S))) :=
    (Ideal.quotEquivOfEq hmap_y.symm).trans (DoubleQuot.quotQuotEquivQuotSup GS _)
  have hfac_s : Function.Surjective ((Ideal.Quotient.factor hsp_le).comp eDQ.toRingHom) :=
    (Ideal.Quotient.factor_surjective hsp_le).comp eDQ.surjective
  have hdrop : ringKrullDim (S ⧸ IS) + 1 ≤ ringKrullDim (S ⧸ GS) :=
    (add_le_add_left (ringKrullDim_le_of_surjective _ hfac_s) 1).trans
      (ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hybar_ne))
  have hfinS := ((IsRegularLocalRing.iff_finrank_cotangentSpace S).mp inferInstance).symm
  have hfinIS := ((IsRegularLocalRing.iff_finrank_cotangentSpace (S ⧸ IS)).mp hreg_quot).symm
  let dS := Module.finrank (ResidueField S) (CotangentSpace S)
  let dIS := Module.finrank (ResidueField (S ⧸ IS)) (CotangentSpace (S ⧸ IS))
  have h1 : dIS + r = dS := by rw [hfinIS, hfinS] at hdimIS; exact_mod_cast hdimIS
  have h2 : (dIS + 1 + r : ℕ) ≤ dS := by
    have hle : ringKrullDim (S ⧸ IS) + 1 + (r : WithBot ℕ∞) ≤ ringKrullDim S :=
      hdimGS ▸ add_le_add_left hdrop _
    rw [hfinIS, hfinS] at hle; exact_mod_cast hle
  omega

private lemma isRegularLocalRing_on_basicOpen {K : Type} [Field K] {m r : ℕ}
    {I : Ideal (MvPolynomial (Fin m) K)}
    (g : Fin r → MvPolynomial (Fin m) K) (hgI : ∀ a, g a ∈ I)
    (u₀ : MvPolynomial (Fin m) K)
    (hu₀_I : ∀ f ∈ I, u₀ * f ∈ Ideal.span (Set.range g))
    (idx : Fin r → Fin m)
    (y : PrimeSpectrum (MvPolynomial (Fin m) K ⧸ I))
    (hy : y ∈ PrimeSpectrum.basicOpen (Ideal.Quotient.mk I
      (u₀ * (Matrix.of fun a b : Fin r => MvPolynomial.pderiv (idx b) (g a)).det))) :
    IsRegularLocalRing (Localization.AtPrime y.asIdeal) := by
  let Q := MvPolynomial (Fin m) K
  let Δ : Q := (Matrix.of fun a b : Fin r => MvPolynomial.pderiv (idx b) (g a)).det
  have hnot : u₀ * Δ ∉ Ideal.comap (Ideal.Quotient.mk I) y.asIdeal := hy
  let q : Ideal Q := Ideal.comap (Ideal.Quotient.mk I) y.asIdeal
  have _ : q.IsPrime := y.isPrime.comap _
  have hIq : I ≤ q := fun a ha => by
    change Ideal.Quotient.mk I a ∈ y.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact y.asIdeal.zero_mem
  have hu₀_q : u₀ ∉ q := fun hm => hnot (q.mul_mem_right Δ hm)
  have hΔ_q : Δ ∉ q := fun hm => hnot (q.mul_mem_left u₀ hm)
  let T := Localization.AtPrime q
  have _ : IsRegularLocalRing T := isRegularRing_iff.mp inferInstance q
  let IT : Ideal T := Ideal.map (algebraMap Q T) I
  have hIT_eq : IT = Ideal.span (Set.range fun a : Fin r => algebraMap Q T (g a)) := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun f hf => ?_)
      (Ideal.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact Ideal.mem_map_of_mem _ (hgI a)))
    have huT : IsUnit (algebraMap Q T u₀) := IsLocalization.map_units T (⟨u₀, hu₀_q⟩ : q.primeCompl)
    have hprod : algebraMap Q T (u₀ * f) ∈
        Ideal.span (Set.range fun a : Fin r => algebraMap Q T (g a)) := by
      have hmap : Ideal.map (algebraMap Q T) (Ideal.span (Set.range g)) =
          Ideal.span (Set.range fun a : Fin r => algebraMap Q T (g a)) := by
        rw [Ideal.map_span]; congr 1; ext z; simp
      rw [← hmap]; exact Ideal.mem_map_of_mem _ (hu₀_I f hf)
    have hfac : algebraMap Q T f = (↑huT.unit⁻¹ : T) * algebraMap Q T (u₀ * f) := by
      rw [map_mul, ← mul_assoc, show (↑huT.unit⁻¹ : T) * algebraMap Q T u₀ = 1 from
        huT.unit.inv_val, one_mul]
    rw [Ideal.mem_comap, hfac]; exact Ideal.mul_mem_left _ _ hprod
  let DT : Fin r → RingDeriv T := fun b =>
    RingDeriv.localize q.primeCompl
      ⟨MvPolynomial.pderiv (idx b), map_add _, fun a₁ a₂ => by
        simpa only [smul_eq_mul] using (MvPolynomial.pderiv (idx b)).leibniz a₁ a₂⟩
  have hdetT : IsUnit (Matrix.of fun a b : Fin r =>
      (DT b).toFun (algebraMap Q T (g a))).det := by
    have hmat : (Matrix.of fun a b : Fin r => (DT b).toFun (algebraMap Q T (g a))) =
        (algebraMap Q T).mapMatrix
          (Matrix.of fun a b : Fin r => MvPolynomial.pderiv (idx b) (g a)) := by
      ext a b; exact RingDeriv.localize_algebraMap q.primeCompl _ (g a)
    rw [hmat, ← (algebraMap Q T).map_det]
    exact IsLocalization.map_units T (⟨Δ, hΔ_q⟩ : q.primeCompl)
  have hregQT : IsRegularLocalRing (T ⧸ IT) := by
    rw [hIT_eq]
    exact (isRegularLocalRing_of_deriv_det_isUnit
      (fun a => algebraMap Q T (g a))
      (fun a => (IsLocalization.AtPrime.to_map_mem_maximal_iff T q _).mpr (hIq (hgI a)))
      DT hdetT).1
  have hqQ : Ideal.map (Ideal.Quotient.mk I) q = y.asIdeal :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective y.asIdeal
  have _ : (Ideal.map (Ideal.Quotient.mk I) q).IsPrime := hqQ.symm ▸ y.isPrime
  let e1 := quotientLocalizationEquiv I q hIq
  let e2 : Localization.AtPrime (Ideal.map (Ideal.Quotient.mk I) q) ≃+*
      Localization.AtPrime y.asIdeal :=
    IsLocalization.ringEquivOfRingEquiv (M := (Ideal.map (Ideal.Quotient.mk I) q).primeCompl)
      (T := y.asIdeal.primeCompl) (Localization.AtPrime (Ideal.map (Ideal.Quotient.mk I) q))
      (Localization.AtPrime y.asIdeal) (RingEquiv.refl (Q ⧸ I))
      (Submonoid.ext fun z => by
        rw [Submonoid.mem_map]; constructor
        · rintro ⟨w, hw, rfl⟩; show w ∉ y.asIdeal; rwa [← hqQ]
        · intro hz; exact ⟨z, show z ∉ Ideal.map (Ideal.Quotient.mk I) q by rwa [hqQ], rfl⟩)
  exact @IsRegularLocalRing.of_ringEquiv _ _ hregQT _ _ (e1.trans e2)

private lemma exists_mul_ideal_le_span {Q : Type*} [CommRing Q] [IsNoetherianRing Q]
    (I p GQ : Ideal Q) [p.IsPrime]
    (heq : Ideal.map (algebraMap Q (Localization.AtPrime p)) GQ =
      Ideal.map (algebraMap Q (Localization.AtPrime p)) I) :
    ∃ u₀ : p.primeCompl, ∀ f ∈ I, (u₀ : Q) * f ∈ GQ := by
  classical
  let S := Localization.AtPrime p
  obtain ⟨Igen, hIgen⟩ := (IsNoetherian.noetherian I : I.FG)
  have hu_each : ∀ f ∈ Igen, ∃ u : p.primeCompl, (u : Q) * f ∈ GQ := fun f hf => by
    have hfGS : algebraMap Q S f ∈ Ideal.map (algebraMap Q S) GQ := by
      rw [heq]; exact Ideal.mem_map_of_mem _ (hIgen ▸ Ideal.subset_span hf)
    rw [IsLocalization.mem_map_algebraMap_iff p.primeCompl S] at hfGS
    obtain ⟨⟨⟨a, ha⟩, u⟩, huf⟩ := hfGS
    have huf' : algebraMap Q S a = algebraMap Q S ((u : Q) * f) := by
      rw [map_mul]; linear_combination huf.symm
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists p.primeCompl S).mp huf'
    exact ⟨c * u, by
      have hcf : (↑(c * u) : Q) * f = (c : Q) * a := by
        simp only [Submonoid.coe_mul]; linear_combination -hc
      rw [hcf]; exact GQ.mul_mem_left _ ha⟩
  choose uf huf using fun f : Igen => hu_each f.1 f.2
  let u₀ : p.primeCompl := ∏ f : Igen, uf f
  refine ⟨u₀, fun f hf => ?_⟩
  rw [← hIgen] at hf
  refine Submodule.span_induction
    (p := fun f _ => (u₀ : Q) * f ∈ GQ)
    (fun f hf => by
      have hdvd : (uf ⟨f, hf⟩ : Q) ∣ (u₀ : Q) := by
        change (uf ⟨f, hf⟩ : Q) ∣ ↑(∏ i : Igen, uf i)
        rw [Submonoid.coe_finsetProd]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨f, hf⟩ : Igen))
      obtain ⟨w, hw⟩ := hdvd
      rw [hw, show (uf ⟨f, hf⟩ : Q) * w * f = w * ((uf ⟨f, hf⟩ : Q) * f) by ring]
      exact GQ.mul_mem_left w (huf ⟨f, hf⟩))
    (by simp)
    (fun a b _ _ ha hb => by rw [mul_add]; exact GQ.add_mem ha hb)
    (fun c a _ ha => by rw [smul_eq_mul, mul_left_comm]; exact GQ.mul_mem_left c ha) hf

/-- Every finitely generated algebra over a characteristic-zero field has open regular locus. -/
theorem isOpen_regularLocus_of_finiteType_charZero {K : Type} [Field K] [CharZero K]
    (hcat : ∀ (m : ℕ) (p : Ideal (MvPolynomial (Fin m) K)) [p.IsPrime] (t : ℕ),
      ringKrullDim (MvPolynomial (Fin m) K ⧸ p) = (t : WithBot ℕ∞) →
      ringKrullDim (Localization.AtPrime p) + (t : WithBot ℕ∞) = (m : WithBot ℕ∞))
    (hdim_int : ∀ {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] (f : R₁ →+* R₂),
      Function.Injective f → f.IsIntegral → ringKrullDim R₂ = ringKrullDim R₁)
    (A : Type) [CommRing A] [Algebra K A] (hft : Algebra.FiniteType K A) :
    IsOpen (RegularLocus A) := by
  classical
  obtain ⟨m, φ, hsurj⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
  let Q := MvPolynomial (Fin m) K
  let I : Ideal Q := RingHom.ker φ.toRingHom
  let eA : (Q ⧸ I) ≃+* A := Ideal.quotientKerAlgEquivOfSurjective hsurj |>.toRingEquiv
  -- Reduce from `A` to `Q ⧸ I` via the homeomorphism `PrimeSpectrum.comap eA.toRingHom`
  suffices hQI : IsOpen (RegularLocus (Q ⧸ I)) by
    have heq : RegularLocus A =
        (PrimeSpectrum.comap eA.toRingHom) ⁻¹' RegularLocus (Q ⧸ I) := by
      ext x
      let pQI : Ideal (Q ⧸ I) := Ideal.comap eA.toRingHom x.asIdeal
      have _ : pQI.IsPrime := x.isPrime.comap eA.toRingHom
      change IsRegularLocalRing (Localization.AtPrime x.asIdeal) ↔
        IsRegularLocalRing (Localization.AtPrime pQI)
      let eLoc : Localization.AtPrime pQI ≃+* Localization.AtPrime x.asIdeal :=
        IsLocalization.ringEquivOfRingEquiv (M := pQI.primeCompl) (T := x.asIdeal.primeCompl)
          (Localization.AtPrime pQI) (Localization.AtPrime x.asIdeal) eA (Submonoid.ext fun y => by
            rw [Submonoid.mem_map]
            refine ⟨?_, fun hy => ⟨eA.symm y, fun h => hy ?_, eA.apply_symm_apply y⟩⟩
            · rintro ⟨z, hz, rfl⟩; exact hz
            · change eA (eA.symm y) ∈ x.asIdeal at h; rwa [eA.apply_symm_apply] at h)
      exact ⟨fun h => @IsRegularLocalRing.of_ringEquiv _ _ h _ _ eLoc.symm,
             fun h => @IsRegularLocalRing.of_ringEquiv _ _ h _ _ eLoc⟩
    rw [heq]
    exact hQI.preimage (PrimeSpectrum.continuous_comap eA.toRingHom)
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have hreg_x : IsRegularLocalRing (Localization.AtPrime x.asIdeal) := hx
  let p : Ideal Q := Ideal.comap (Ideal.Quotient.mk I) x.asIdeal
  have hp : p.IsPrime := x.isPrime.comap _
  have hIp : I ≤ p := fun a ha => by
    change Ideal.Quotient.mk I a ∈ x.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact x.asIdeal.zero_mem
  have hpQ : Ideal.map (Ideal.Quotient.mk I) p = x.asIdeal :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective x.asIdeal
  let S := Localization.AtPrime p
  have hregS : IsRegularLocalRing S := isRegularRing_iff.mp inferInstance p
  let IS : Ideal S := Ideal.map (algebraMap Q S) I
  have hIS_le : IS ≤ maximalIdeal S := Ideal.map_le_iff_le_comap.mpr fun a ha =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff S p a).mpr (hIp ha)
  let _ : IsLocalRing (S ⧸ IS) := isLocalRing_quotient_of_le hIS_le
  have hreg_quot : IsRegularLocalRing (S ⧸ IS) := by
    have _ : (Ideal.map (Ideal.Quotient.mk I) p).IsPrime := hpQ.symm ▸ x.isPrime
    let e1 := quotientLocalizationEquiv I p hIp
    let e2 : Localization.AtPrime (Ideal.map (Ideal.Quotient.mk I) p) ≃+*
        Localization.AtPrime x.asIdeal :=
      IsLocalization.ringEquivOfRingEquiv (M := (Ideal.map (Ideal.Quotient.mk I) p).primeCompl)
        (T := x.asIdeal.primeCompl) (Localization.AtPrime (Ideal.map (Ideal.Quotient.mk I) p))
        (Localization.AtPrime x.asIdeal) (RingEquiv.refl (Q ⧸ I))
        (Submonoid.ext fun z => by
          rw [Submonoid.mem_map]
          constructor
          · rintro ⟨w, hw, rfl⟩; show w ∉ x.asIdeal; rwa [← hpQ]
          · intro hz; exact ⟨z, show z ∉ Ideal.map (Ideal.Quotient.mk I) p by rwa [hpQ], rfl⟩)
    exact @IsRegularLocalRing.of_ringEquiv _ _ hreg_x _ _ (e1.trans e2).symm
  -- Choose `g : Fin r → Q` with `g a ∈ I` whose cotangent images form a basis of `cotangentSubmodule IS`!
  let genSet : Set (CotangentSpace S) :=
    {v | ∃ (a : Q) (ha : a ∈ I),
      (maximalIdeal S).toCotangent
        ⟨algebraMap Q S a,
          (IsLocalization.AtPrime.to_map_mem_maximal_iff S p a).mpr (hIp ha)⟩ = v}
  have hspan_eq : Submodule.span (ResidueField S) genSet = cotangentSubmodule IS := by
    refine le_antisymm (Submodule.span_mono fun _ ⟨a, ha, hv⟩ =>
      ⟨_, Ideal.mem_map_of_mem _ ha, hv⟩) (Submodule.span_le.mpr ?_)
    rintro _ ⟨y, hyIS, rfl⟩
    have hmem : ∀ (z : S) (hz : z ∈ IS), (maximalIdeal S).toCotangent ⟨z, hIS_le hz⟩ ∈
        Submodule.span (ResidueField S) genSet := fun z hz => by
      refine Submodule.span_induction
        (p := fun z (hz : z ∈ IS) =>
          (maximalIdeal S).toCotangent ⟨z, hIS_le hz⟩ ∈ Submodule.span (ResidueField S) genSet)
        (fun w hw => by
          rcases hw with ⟨a, haI, rfl⟩
          have hg0 : (maximalIdeal S).toCotangent
              ⟨algebraMap Q S a, (IsLocalization.AtPrime.to_map_mem_maximal_iff S p a).mpr (hIp haI)⟩ ∈
              genSet := ⟨a, haI, rfl⟩
          exact Submodule.subset_span hg0)
        (by
          have : (⟨(0 : S), hIS_le IS.zero_mem⟩ : maximalIdeal S) = 0 := rfl
          rw [this, map_zero]; exact Submodule.zero_mem _)
        (fun u v hu hv ihu ihv => by
          have : (⟨u + v, hIS_le (IS.add_mem hu hv)⟩ : maximalIdeal S) =
            ⟨u, hIS_le hu⟩ + ⟨v, hIS_le hv⟩ := rfl
          rw [this, map_add]; exact Submodule.add_mem _ ihu ihv)
        (fun s u hu ihu => by
          have hsm : (maximalIdeal S).toCotangent ⟨s • u, hIS_le (IS.mul_mem_left s hu)⟩ =
              residue S s • (maximalIdeal S).toCotangent ⟨u, hIS_le hu⟩ := rfl
          rw [hsm]
          exact Submodule.smul_mem _ _ ihu) hz
    exact hmem (y : S) hyIS
  obtain ⟨B, hBsub, hBspan, hBli⟩ := exists_linearIndependent (ResidueField S) genSet
  have hBspan' : Submodule.span (ResidueField S) B = cotangentSubmodule IS :=
    hBspan.trans hspan_eq
  have hBfin : B.Finite := hBli.setFinite
  let fB : Fintype B := hBfin.fintype
  let r := @Fintype.card B fB
  let eB : Fin r ≃ B := (@Fintype.equivFin B fB).symm
  have hr_eq : Module.finrank (ResidueField S) (cotangentSubmodule IS) = r := by
    let v : Fin r → cotangentSubmodule IS := fun a =>
      ⟨(eB a : CotangentSpace S), hBspan' ▸ Submodule.subset_span (eB a).2⟩
    have hv_li : LinearIndependent (ResidueField S) v :=
      LinearIndependent.of_comp (cotangentSubmodule IS).subtype (hBli.comp eB eB.injective)
    have hv_sp : ⊤ ≤ Submodule.span (ResidueField S) (Set.range v) := fun ⟨w, hw⟩ _ => by
      rw [← hBspan'] at hw
      have hsub : B ⊆ Subtype.val '' (Set.range v) := fun b hb =>
        ⟨⟨b, hBspan' ▸ Submodule.subset_span hb⟩, ⟨eB.symm ⟨b, hb⟩, by simp [v]⟩, rfl⟩
      have hw' : w ∈ Submodule.span (ResidueField S)
          ((cotangentSubmodule IS).subtype '' Set.range v) := Submodule.span_mono hsub hw
      rw [← Submodule.map_span] at hw'
      obtain ⟨u, hu, huw⟩ := hw'
      have : u = ⟨w, hBspan' ▸ hw⟩ := Subtype.ext huw
      rwa [← this]
    simpa using Module.finrank_eq_card_basis (Module.Basis.mk hv_li hv_sp)
  choose g hgI hgv using fun a : Fin r => hBsub (eB a).2
  have hg_li : LinearIndependent (ResidueField S)
      (fun a : Fin r => (maximalIdeal S).toCotangent
        ⟨algebraMap Q S (g a),
          (IsLocalization.AtPrime.to_map_mem_maximal_iff S p _).mpr (hIp (hgI a))⟩) := by
    have heq : (fun a : Fin r => (maximalIdeal S).toCotangent
        ⟨algebraMap Q S (g a),
          (IsLocalization.AtPrime.to_map_mem_maximal_iff S p _).mpr (hIp (hgI a))⟩) =
        fun a => (eB a : CotangentSpace S) := funext hgv
    rw [heq]; exact hBli.comp eB eB.injective
  -- Show `IS = Ideal.span (range (algebraMap Q S ∘ g))` using `isDomain_of_isRegularLocalRing`!
  let GS : Ideal S := Ideal.span (Set.range fun a : Fin r => algebraMap Q S (g a))
  have hGS_le_IS : GS ≤ IS := Ideal.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact Ideal.mem_map_of_mem _ (hgI a))
  have hGS_eq_IS : GS = IS :=
    ideal_eq_span_of_regular_quot IS hIS_le hreg_quot (fun a => algebraMap Q S (g a))
      (fun a => Ideal.mem_map_of_mem _ (hgI a)) hr_eq hg_li
  obtain ⟨u₀, hu₀_I⟩ := exists_mul_ideal_le_span I p (Ideal.span (Set.range g))
    (by
      have hmapG : Ideal.map (algebraMap Q S) (Ideal.span (Set.range g)) = GS := by
        rw [Ideal.map_span]; congr 1; ext z; simp
      rw [hmapG, hGS_eq_IS])
  -- Apply `exists_jacobian_minor_notMem` to get `idx : Fin r → Fin m` with `Δ ∉ p`!
  obtain ⟨idx, hΔ⟩ := exists_jacobian_minor_notMem p (fun t ht => hcat m p t ht) hdim_int
    g (fun a => hIp (hgI a)) hg_li
  let Δ : Q := (Matrix.of fun a b : Fin r => MvPolynomial.pderiv (idx b) (g a)).det
  let h : Q ⧸ I := Ideal.Quotient.mk I ((u₀ : Q) * Δ)
  refine ⟨PrimeSpectrum.basicOpen h,
    fun y hy => isRegularLocalRing_on_basicOpen g hgI (u₀ : Q) hu₀_I idx y hy,
    (PrimeSpectrum.basicOpen h).isOpen, ?_⟩
  · show h ∉ x.asIdeal
    exact p.primeCompl.mul_mem u₀.2 hΔ

/-- Openness of `RegularLocus` is preserved under arbitrary multiplicative localization. -/
lemma isOpen_regularLocus_of_isLocalization {B A : Type} [CommRing B] [CommRing A] [Algebra B A]
    (N : Submonoid B) [IsLocalization N A] (hB : IsOpen (RegularLocus B)) :
    IsOpen (RegularLocus A) := by
  have heq : RegularLocus A = (PrimeSpectrum.comap (algebraMap B A)) ⁻¹' RegularLocus B := by
    ext p
    let p₀ : Ideal B := Ideal.comap (algebraMap B A) p.asIdeal
    have hp : p.asIdeal.IsPrime := p.isPrime
    have hp₀ : p₀.IsPrime := hp.comap _
    have hle : N ≤ p₀.primeCompl := fun n hn hnp =>
      hp.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hnp (IsLocalization.map_units A ⟨n, hn⟩))
    let algBL : Algebra B (Localization.AtPrime p.asIdeal) :=
      ((algebraMap A (Localization.AtPrime p.asIdeal)).comp (algebraMap B A)).toAlgebra
    let _ : Algebra B (Localization.AtPrime p.asIdeal) := algBL
    have hloc : @IsLocalization B _ p₀.primeCompl (Localization.AtPrime p.asIdeal) _ algBL :=
      { map_units := fun ⟨s, hs⟩ => IsLocalization.map_units (Localization.AtPrime p.asIdeal)
          (⟨algebraMap B A s, hs⟩ : p.asIdeal.primeCompl)
        surj := fun z => by
          obtain ⟨⟨w, u, hu⟩, hzu⟩ := IsLocalization.surj p.asIdeal.primeCompl z
          obtain ⟨⟨a, m₁⟩, hwm⟩ := IsLocalization.surj N w
          obtain ⟨⟨b, m₂⟩, hum⟩ := IsLocalization.surj N u
          have hbp : b ∈ p₀.primeCompl := fun hbp => by
            have hbm : u * algebraMap B A (m₂ : B) ∈ p.asIdeal := hum.symm ▸ hbp
            exact (hp.mul_mem_iff_mem_or_mem.mp hbm).elim hu fun hm₂ => hle m₂.2 hm₂
          refine ⟨(a * (m₂ : B), ⟨b * (m₁ : B), p₀.primeCompl.mul_mem hbp (hle m₁.2)⟩), ?_⟩
          change z * algebraMap A _ (algebraMap B A (b * (m₁ : B))) =
            algebraMap A _ (algebraMap B A (a * (m₂ : B)))
          rw [map_mul, ← hum, show z * algebraMap A _ (u * algebraMap B A (m₂ : B) *
              algebraMap B A (m₁ : B)) = (z * algebraMap A _ u) *
              algebraMap A _ (algebraMap B A (m₁ : B)) *
              algebraMap A _ (algebraMap B A (m₂ : B)) by simp only [map_mul]; ring,
            hzu, ← map_mul, hwm, map_mul, map_mul]
        exists_of_eq := fun {a₁ a₂} h => by
          obtain ⟨⟨u, hu⟩, hu_eq⟩ :=
            (IsLocalization.eq_iff_exists p.asIdeal.primeCompl _).mp h
          obtain ⟨⟨b, m⟩, hum⟩ := IsLocalization.surj N u
          have hbp : b ∈ p₀.primeCompl := fun hbp =>
            (hp.mul_mem_iff_mem_or_mem.mp (hum.symm ▸ hbp)).elim hu (hle m.2)
          have hA : algebraMap B A (b * a₁) = algebraMap B A (b * a₂) := by
            have hu1 : u * algebraMap B A a₁ = u * algebraMap B A a₂ := hu_eq
            have hum1 : u * algebraMap B A (m : B) = algebraMap B A b := hum
            simp only [map_mul, ← hum1]
            linear_combination algebraMap B A (m : B) * hu1
          obtain ⟨n, hn⟩ := (IsLocalization.eq_iff_exists N A).mp hA
          exact ⟨⟨(n : B) * b, p₀.primeCompl.mul_mem (hle n.2) hbp⟩,
            by change ((n : B) * b) * a₁ = ((n : B) * b) * a₂; linear_combination hn⟩ }
    let e : Localization.AtPrime p₀ ≃+* Localization.AtPrime p.asIdeal :=
      (@IsLocalization.algEquiv B _ p₀.primeCompl (Localization.AtPrime p₀) _ _ _
        (Localization.AtPrime p.asIdeal) _ algBL hloc).toRingEquiv
    exact ⟨fun h => @IsRegularLocalRing.of_ringEquiv _ _ h _ _ e.symm,
           fun h => @IsRegularLocalRing.of_ringEquiv _ _ h _ _ e⟩
  rw [heq]
  exact IsOpen.preimage (PrimeSpectrum.continuous_comap (algebraMap B A)) hB

end Mo124209SecB

namespace Mo124209SecC1

open IsLocalRing

/-! ### C1.1: Serre quotient regularity transfer -/

private noncomputable def mapCotangentLocal {X Y : Type*} [CommRing X] [CommRing Y]
    [IsLocalRing X] [IsLocalRing Y] (g : X →+* Y) [hl : IsLocalHom g] :
    CotangentSpace X →ₛₗ[ResidueField.map g] CotangentSpace Y :=
  have hgm : ∀ x ∈ maximalIdeal X, g x ∈ maximalIdeal Y := fun x hx =>
    mem_nonunits_iff.mpr fun hu => mem_nonunits_iff.mp hx (hl.map_nonunit x hu)
  { toFun := fun v => Quotient.liftOn' v
      (fun x => (maximalIdeal Y).toCotangent ⟨g x.1, hgm x.1 x.2⟩)
      (fun x y hxy => by
        have hsub : x.1 - y.1 ∈ maximalIdeal X ^ 2 :=
          ((maximalIdeal X).toCotangent_eq_zero (x - y)).mp
            ((Submodule.Quotient.mk_eq_zero _).mpr ((Submodule.quotientRel_def _).mp hxy))
        refine (Submodule.Quotient.eq _).mpr ?_
        have hgsub : g x.1 - g y.1 ∈ maximalIdeal Y ^ 2 := by
          rw [← map_sub]; rw [pow_two] at hsub ⊢
          exact Submodule.mul_induction_on hsub
            (fun a ha b hb => by rw [map_mul]; exact Submodule.mul_mem_mul (hgm a ha) (hgm b hb))
            (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
        exact (Submodule.Quotient.mk_eq_zero _).mp
          (((maximalIdeal Y).toCotangent_eq_zero
            (⟨g x.1, hgm x.1 x.2⟩ - ⟨g y.1, hgm y.1 y.2⟩)).mpr hgsub))
    map_add' := fun u v => by
      obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ u
      obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ v
      rw [← map_add]
      change (maximalIdeal Y).toCotangent ⟨g (x.1 + y.1), _⟩ =
        (maximalIdeal Y).toCotangent ⟨g x.1, _⟩ + (maximalIdeal Y).toCotangent ⟨g y.1, _⟩
      rw [← map_add]; congr 1; exact Subtype.ext (map_add g x.1 y.1)
    map_smul' := fun r v => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
      obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ v
      change (maximalIdeal Y).toCotangent ⟨g (a * x.1), _⟩ =
        (maximalIdeal Y).toCotangent ⟨g a * g x.1, _⟩
      congr 1; exact Subtype.ext (map_mul g a x.1) }

private lemma finrank_cotangent_eq_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    (e : A ≃+* B) :
    Module.finrank (ResidueField A) (CotangentSpace A) =
      Module.finrank (ResidueField B) (CotangentSpace B) := by
  have _ : IsLocalHom e.toRingHom := ⟨fun x hx => by
    obtain ⟨u, hu⟩ := hx
    exact ⟨⟨e.symm u.val, e.symm u.inv,
      by rw [← map_mul, u.val_inv, map_one],
      by rw [← map_mul, u.inv_val, map_one]⟩,
      by change e.symm u.val = x; change u.val = e x at hu; rw [hu, e.symm_apply_apply]⟩⟩
  have _ : IsLocalHom e.symm.toRingHom := ⟨fun y hy => by
    obtain ⟨u, hu⟩ := hy
    exact ⟨⟨e u.val, e u.inv,
      by rw [← map_mul, u.val_inv, map_one],
      by rw [← map_mul, u.inv_val, map_one]⟩,
      by change e u.val = y; change u.val = e.symm y at hu; rw [hu, e.apply_symm_apply]⟩⟩
  let fK : ResidueField A →+* ResidueField B := ResidueField.map e.toRingHom
  have hfK_bij : Function.Bijective fK := ⟨fK.injective, fun y => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨residue A (e.symm b), by
      change ResidueField.map e.toRingHom (residue A (e.symm b)) = residue B b
      rw [ResidueField.map_residue]; exact congrArg (residue B) (e.apply_symm_apply b)⟩⟩
  let eK : ResidueField A ≃+* ResidueField B := RingEquiv.ofBijective fK hfK_bij
  let π := mapCotangentLocal e.toRingHom
  let π' := mapCotangentLocal e.symm.toRingHom
  have hli_map : ∀ v : CotangentSpace A, π' (π v) = v := fun v => by
    obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ v
    change (maximalIdeal A).toCotangent ⟨e.symm (e (x : A)), _⟩ = _
    congr 1; exact Subtype.ext (e.symm_apply_apply _)
  have hri_map : ∀ w : CotangentSpace B, π (π' w) = w := fun w => by
    obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ w
    change (maximalIdeal B).toCotangent ⟨e (e.symm (y : B)), _⟩ = _
    congr 1; exact Subtype.ext (e.apply_symm_apply _)
  let b := Module.finBasis (ResidueField A) (CotangentSpace A)
  have hli : LinearIndependent (ResidueField B) (fun i => π (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : π (∑ j, eK.symm (c j) • b j) = 0 := by
      rw [map_sum, ← hc]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [π.map_smulₛₗ]; change eK (eK.symm (c j)) • _ = _; rw [eK.apply_symm_apply]
    have h0 : ∑ j, eK.symm (c j) • b j = 0 := by
      rw [← hli_map (∑ j, _), hsum, map_zero]
    exact eK.symm.injective
      ((Fintype.linearIndependent_iff.mp b.linearIndependent _ h0 i).trans (map_zero _).symm)
  have hsp : ⊤ ≤ Submodule.span (ResidueField B) (Set.range fun i => π (b i)) := fun w _ => by
    rw [← hri_map w, ← b.sum_repr (π' w), map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [π.map_smulₛₗ]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis (Module.Basis.mk hli hsp)]

private lemma finrank_span_singleton_eq {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (v : V) [Decidable (v = 0)] :
    Module.finrank F (Submodule.span F ({v} : Set V)) = if v = 0 then 0 else 1 := by
  split_ifs with hv
  · rw [hv, Submodule.span_zero_singleton]; exact finrank_bot F V
  · exact finrank_span_singleton hv

/-- Unconditional Serre regularity transfer: if `φ : T₀ →+* T` is a local homomorphism between
Noetherian local domains with `T₀` regular, `0 ≠ w ∈ maximalIdeal T₀`, `φ w ≠ 0`, and
`T₀ ⧸ (w) ≃+* T ⧸ (φ w)`, then `T` is a regular local ring. -/
theorem isRegularLocalRing_of_quot_equiv {T₀ T : Type u} [CommRing T₀] [CommRing T]
    [IsRegularLocalRing T₀] [IsDomain T₀] [IsLocalRing T] [IsNoetherianRing T] [IsDomain T]
    (hfr_quot : ∀ {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
      (a : A) (ha : a ∈ maximalIdeal A) [IsLocalRing (A ⧸ Ideal.span ({a} : Set A))],
      Module.finrank (ResidueField (A ⧸ Ideal.span ({a} : Set A)))
        (CotangentSpace (A ⧸ Ideal.span ({a} : Set A))) +
      Module.finrank (ResidueField A)
        (Submodule.span (ResidueField A) {(maximalIdeal A).toCotangent ⟨a, ha⟩}) =
      Module.finrank (ResidueField A) (CotangentSpace A))
    (hkd_le : ∀ {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
      ringKrullDim A ≤ ((Module.finrank (ResidueField A) (CotangentSpace A) : ℕ) : WithBot ℕ∞))
    (φ : T₀ →+* T) (hlh : IsLocalHom φ) (w : T₀) (hw0 : w ≠ 0) (hwm : w ∈ maximalIdeal T₀)
    (hφw0 : φ w ≠ 0) [IsLocalRing (T₀ ⧸ Ideal.span ({w} : Set T₀))]
    [IsLocalRing (T ⧸ Ideal.span ({φ w} : Set T))]
    (e : (T₀ ⧸ Ideal.span ({w} : Set T₀)) ≃+* (T ⧸ Ideal.span ({φ w} : Set T))) :
    IsRegularLocalRing T := by
  classical
  have hφwm : φ w ∈ maximalIdeal T :=
    mem_nonunits_iff.mpr fun hu => mem_nonunits_iff.mp hwm (hlh.map_nonunit w hu)
  have hd0 := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hw0) hwm
  have hd1 := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hφw0) hφwm
  have hdim_eq : ringKrullDim T = ringKrullDim T₀ := by
    rw [← hd1, ← hd0, ringKrullDim_eq_of_ringEquiv e]
  let fr0 := Module.finrank (ResidueField T₀) (CotangentSpace T₀)
  let fr1 := Module.finrank (ResidueField T) (CotangentSpace T)
  have hdimT0 : ringKrullDim T₀ = (fr0 : WithBot ℕ∞) :=
    ((IsRegularLocalRing.iff_finrank_cotangentSpace T₀).mp inferInstance).symm
  have hq0 := hfr_quot w hwm
  have hq1 := hfr_quot (φ w) hφwm
  have hqeq := finrank_cotangent_eq_of_ringEquiv e
  rw [finrank_span_singleton_eq, (maximalIdeal T₀).toCotangent_eq_zero] at hq0
  rw [finrank_span_singleton_eq, (maximalIdeal T).toCotangent_eq_zero] at hq1
  have hsq : w ∈ maximalIdeal T₀ ^ 2 → φ w ∈ maximalIdeal T ^ 2 := fun h => by
    rw [pow_two] at h ⊢
    refine Submodule.mul_induction_on h
      (fun a ha b hb => by
        rw [map_mul]
        exact Submodule.mul_mem_mul
          (mem_nonunits_iff.mpr fun hu => mem_nonunits_iff.mp ha (hlh.map_nonunit a hu))
          (mem_nonunits_iff.mpr fun hu => mem_nonunits_iff.mp hb (hlh.map_nonunit b hu)))
      (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
  have heps : (if φ w ∈ maximalIdeal T ^ 2 then 0 else 1) ≤
      (if w ∈ maximalIdeal T₀ ^ 2 then 0 else 1) := by
    by_cases h2 : w ∈ maximalIdeal T₀ ^ 2
    · rw [if_pos h2, if_pos (hsq h2)]
    · rw [if_neg h2]; split_ifs <;> omega
  have hfr_le : fr1 ≤ fr0 := by
    have e0 : Module.finrank (ResidueField (T₀ ⧸ Ideal.span ({w} : Set T₀)))
        (CotangentSpace (T₀ ⧸ Ideal.span ({w} : Set T₀))) +
        (if w ∈ maximalIdeal T₀ ^ 2 then 0 else 1) = fr0 := hq0
    have e1 : Module.finrank (ResidueField (T ⧸ Ideal.span ({φ w} : Set T)))
        (CotangentSpace (T ⧸ Ideal.span ({φ w} : Set T))) +
        (if φ w ∈ maximalIdeal T ^ 2 then 0 else 1) = fr1 := hq1
    omega
  have hfr_ge : fr0 ≤ fr1 := by
    have hle : (fr0 : WithBot ℕ∞) ≤ (fr1 : WithBot ℕ∞) := by
      rw [← hdimT0, ← hdim_eq]; exact hkd_le
    exact_mod_cast hle
  refine (IsRegularLocalRing.iff_finrank_cotangentSpace T).mpr ?_
  rw [hdim_eq, hdimT0]; exact_mod_cast (show fr1 = fr0 by omega)

/-! ### C1.2: Complete regular local rings `IterPS F h = F⟦X_0⟧⋯⟦X_{h-1}⟧` -/

/-- Iterated univariate formal power series ring over `F` in `h` variables. -/
def IterPS (F : Type) : ℕ → Type
  | 0 => F
  | h + 1 => PowerSeries (IterPS F h)

noncomputable instance instCommRingIterPS (F : Type) [Field F] : ∀ h, CommRing (IterPS F h)
  | 0 => inferInstanceAs (CommRing F)
  | h + 1 =>
    letI := instCommRingIterPS F h
    inferInstanceAs (CommRing (PowerSeries (IterPS F h)))

instance instIsDomainIterPS (F : Type) [Field F] : ∀ h, IsDomain (IterPS F h)
  | 0 => inferInstanceAs (IsDomain F)
  | h + 1 =>
    let _ := instIsDomainIterPS F h
    inferInstanceAs (IsDomain (PowerSeries (IterPS F h)))

instance instIsNoetherianIterPS (F : Type) [Field F] : ∀ h, IsNoetherianRing (IterPS F h)
  | 0 => inferInstanceAs (IsNoetherianRing F)
  | h + 1 =>
    let _ := instIsNoetherianIterPS F h
    inferInstanceAs (IsNoetherianRing (PowerSeries (IterPS F h)))

local instance isLocalRing_powerSeries {A : Type*} [CommRing A] [IsLocalRing A] :
    IsLocalRing (PowerSeries A) :=
  IsLocalRing.of_nonunits_add fun f g hf hg hu => by
    have hfc : PowerSeries.constantCoeff f ∈ maximalIdeal A :=
      mem_nonunits_iff.mpr fun h => hf (PowerSeries.isUnit_iff_constantCoeff.mpr h)
    have hgc : PowerSeries.constantCoeff g ∈ maximalIdeal A :=
      mem_nonunits_iff.mpr fun h => hg (PowerSeries.isUnit_iff_constantCoeff.mpr h)
    have hsum := (maximalIdeal A).add_mem hfc hgc
    rw [← map_add] at hsum
    exact mem_nonunits_iff.mp hsum (PowerSeries.isUnit_iff_constantCoeff.mp hu)

lemma mem_maximalIdeal_powerSeries {A : Type*} [CommRing A] [IsLocalRing A]
    (f : PowerSeries A) :
    f ∈ maximalIdeal (PowerSeries A) ↔ PowerSeries.constantCoeff f ∈ maximalIdeal A := by
  rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
    PowerSeries.isUnit_iff_constantCoeff]

instance instIsLocalRingIterPS (F : Type) [Field F] : ∀ h, IsLocalRing (IterPS F h)
  | 0 => inferInstanceAs (IsLocalRing F)
  | h + 1 =>
    let _ := instIsLocalRingIterPS F h
    isLocalRing_powerSeries (A := IterPS F h)

private lemma coeff_mem_pow_of_mem_maximalIdeal_pow {A : Type*} [CommRing A] [IsLocalRing A] :
    ∀ (k : ℕ) {f : PowerSeries A}, f ∈ maximalIdeal (PowerSeries A) ^ k →
      ∀ i < k, PowerSeries.coeff i f ∈ maximalIdeal A ^ (k - i) := by
  intro k
  induction k with
  | zero => intro _ _ i hi; omega
  | succ k ih =>
    intro f hf
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro a ha b hb i hi
      have hac : PowerSeries.coeff 0 a ∈ maximalIdeal A := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff]
        exact (mem_maximalIdeal_powerSeries a).mp ha
      rw [PowerSeries.coeff_mul]
      refine Submodule.sum_mem _ fun ⟨u, v⟩ huv => ?_
      rw [Finset.mem_antidiagonal] at huv
      by_cases hu : u = 0
      · subst hu
        have hv : v = i := by omega
        subst hv
        have hvk : v ≤ k := Nat.lt_succ_iff.mp hi
        have hsub : k + 1 - v = 1 + (k - v) := by omega
        rw [hsub, pow_add, pow_one]
        exact Submodule.mul_mem_mul hac (by
          by_cases hlt : v < k
          · exact ih hb v hlt
          · have : k - v = 0 := by omega
            rw [this, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
      · have hvk : v < k := by omega
        have hle : k + 1 - i ≤ k - v := by omega
        exact (maximalIdeal A ^ (k + 1 - i)).mul_mem_left _
          (Ideal.pow_le_pow_right hle (ih hb v hvk))
    · intro a b ha hb i hi
      rw [map_add]; exact Submodule.add_mem _ (ha i hi) (hb i hi)

private lemma mem_maximalIdeal_pow_powerSeries {A : Type*} [CommRing A] [IsLocalRing A]
    (k : ℕ) (f : PowerSeries A)
    (h : ∀ i < k, PowerSeries.coeff i f ∈ maximalIdeal A ^ (k - i)) :
    f ∈ maximalIdeal (PowerSeries A) ^ k := by
  have hX : (PowerSeries.X : PowerSeries A) ∈ maximalIdeal (PowerSeries A) := by
    rw [mem_maximalIdeal_powerSeries]; simp
  have hC : ∀ a ∈ maximalIdeal A, (PowerSeries.C a : PowerSeries A) ∈ maximalIdeal (PowerSeries A) :=
    fun a ha => by rwa [mem_maximalIdeal_powerSeries, PowerSeries.constantCoeff_C]
  have hCpow : ∀ (m : ℕ) {a : A}, a ∈ maximalIdeal A ^ m →
      (PowerSeries.C a : PowerSeries A) ∈ maximalIdeal (PowerSeries A) ^ m := by
    intro m
    induction m with
    | zero => intro a _; simp
    | succ m ih =>
      intro a ha; rw [pow_succ'] at ha ⊢
      refine Submodule.mul_induction_on ha
        (fun u hu v hv => by rw [map_mul]; exact Submodule.mul_mem_mul (hC u hu) (ih hv))
        (fun u v hu hv => by rw [map_add]; exact Submodule.add_mem _ hu hv)
  let tail : PowerSeries A := PowerSeries.mk fun j => PowerSeries.coeff (j + k) f
  have hsplit : f = (∑ i ∈ Finset.range k, PowerSeries.C (PowerSeries.coeff i f) *
      PowerSeries.X ^ i) + PowerSeries.X ^ k * tail := by
    ext n
    simp only [map_add, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      mul_boole, PowerSeries.coeff_X_pow_mul']
    by_cases hn : n < k
    · rw [Finset.sum_eq_single n
        (fun i _ hne => if_neg hne.symm)
        (fun habs => (habs (Finset.mem_range.mpr hn)).elim),
        if_pos rfl, if_neg (by omega), add_zero]
    · rw [Finset.sum_eq_zero (fun i hi => if_neg (by have := Finset.mem_range.mp hi; omega)),
        zero_add, if_pos (by omega), PowerSeries.coeff_mk, Nat.sub_add_cancel (by omega)]
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i hi => ?_)
    ((maximalIdeal (PowerSeries A) ^ k).mul_mem_right tail (Ideal.pow_mem_pow hX k))
  have hik : i < k := Finset.mem_range.mp hi
  have hmem : PowerSeries.C (PowerSeries.coeff i f) * PowerSeries.X ^ i ∈
      maximalIdeal (PowerSeries A) ^ ((k - i) + i) := by
    rw [pow_add]
    exact Submodule.mul_mem_mul (hCpow (k - i) (h i hik)) (Ideal.pow_mem_pow hX i)
  rwa [Nat.sub_add_cancel hik.le] at hmem

lemma isAdicComplete_powerSeries {A : Type*} [CommRing A] [IsLocalRing A]
    [hA : IsAdicComplete (maximalIdeal A) A] :
    IsAdicComplete (maximalIdeal (PowerSeries A)) (PowerSeries A) := by
  have _ : IsHausdorff (maximalIdeal (PowerSeries A)) (PowerSeries A) := ⟨fun f hf => by
    ext i
    rw [map_zero]
    refine hA.toIsHausdorff.haus' (PowerSeries.coeff i f) fun n => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    have hm : f ∈ maximalIdeal (PowerSeries A) ^ (n + i + 1) := by
      simpa [SModEq.zero] using hf (n + i + 1)
    have hc := coeff_mem_pow_of_mem_maximalIdeal_pow (n + i + 1) hm i (by omega)
    exact Ideal.pow_le_pow_right (show n ≤ n + i + 1 - i by omega) hc⟩
  have _ : IsPrecomplete (maximalIdeal (PowerSeries A)) (PowerSeries A) := ⟨fun u hu => by
    have hcauchy : ∀ i : ℕ, ∀ {m n : ℕ}, m ≤ n →
        PowerSeries.coeff i (u (m + i)) ≡ PowerSeries.coeff i (u (n + i))
          [SMOD (maximalIdeal A ^ m • (⊤ : Submodule A A))] := by
      intro i m n hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      have hdiff : u (m + i) - u (n + i) ∈ maximalIdeal (PowerSeries A) ^ (m + i) := by
        have h1 := hu (show m + i ≤ n + i by omega)
        rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h1
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hc := coeff_mem_pow_of_mem_maximalIdeal_pow (m + i) hdiff i (by omega)
        rwa [map_sub, Nat.add_sub_cancel] at hc
    have hprec : ∀ i : ℕ, ∃ a : A, ∀ m : ℕ,
        PowerSeries.coeff i (u (m + i)) ≡ a
          [SMOD (maximalIdeal A ^ m • (⊤ : Submodule A A))] := fun i =>
      IsPrecomplete.prec hA.toIsPrecomplete (f := fun m => PowerSeries.coeff i (u (m + i)))
        (fun hmn => hcauchy i hmn)
    choose a ha using hprec
    refine ⟨PowerSeries.mk a, fun k => ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    refine mem_maximalIdeal_pow_powerSeries k _ fun i hik => ?_
    rw [map_sub, PowerSeries.coeff_mk]
    have h1 := ha i (k - i)
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Nat.sub_add_cancel hik.le] at h1
    have h2 := (maximalIdeal A ^ (k - i)).neg_mem h1
    rwa [neg_sub] at h2⟩
  exact ⟨⟩

instance instIsAdicCompleteIterPS (F : Type) [Field F] :
    ∀ h, IsAdicComplete (maximalIdeal (IterPS F h)) (IterPS F h)
  | 0 => by
    change IsAdicComplete (maximalIdeal F) F
    have hm : maximalIdeal F = ⊥ := eq_bot_iff.mpr fun x hx =>
      Classical.not_not.mp fun h0 => mem_nonunits_iff.mp hx (IsUnit.mk0 x h0)
    have _ : IsHausdorff (maximalIdeal F) F := ⟨fun x hx => by
      have h1 := hx 1
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, pow_one, hm, Ideal.mem_bot] at h1
      exact h1⟩
    have _ : IsPrecomplete (maximalIdeal F) F := ⟨fun u hu => ⟨u 1, fun k => by
      rcases k with _ | k
      · simp [SModEq.sub_mem]
      · have h1 := hu (show 1 ≤ k + 1 by omega)
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, pow_one, hm, Ideal.mem_bot,
          sub_eq_zero] at h1
        rw [h1]; exact SModEq.rfl⟩⟩
    exact ⟨⟩
  | h + 1 =>
    let _ := instIsAdicCompleteIterPS F h
    isAdicComplete_powerSeries (A := IterPS F h)

/-- Canonical `F`-embedding and coordinate variables `varPS F h i : IterPS F h` (`i : Fin h`). -/
noncomputable def constPS (F : Type) [Field F] : ∀ h, F →+* IterPS F h
  | 0 => RingHom.id F
  | h + 1 => PowerSeries.C.comp (constPS F h)

noncomputable def varPS (F : Type) [Field F] : ∀ (h : ℕ), Fin h → IterPS F h
  | 0 => Fin.elim0
  | h + 1 => fun i =>
    if hi : i = Fin.last h then (PowerSeries.X : PowerSeries (IterPS F h))
    else (PowerSeries.C (varPS F h (i.castPred hi)) : PowerSeries (IterPS F h))

lemma varPS_last (F : Type) [Field F] (h : ℕ) :
    varPS F (h + 1) (Fin.last h) = (PowerSeries.X : PowerSeries (IterPS F h)) := dif_pos rfl

lemma varPS_castSucc (F : Type) [Field F] (h : ℕ) (j : Fin h) :
    varPS F (h + 1) j.castSucc =
      (PowerSeries.C (varPS F h j) : PowerSeries (IterPS F h)) := by
  change (if hi : j.castSucc = Fin.last h then (PowerSeries.X : PowerSeries (IterPS F h))
    else (PowerSeries.C (varPS F h (j.castSucc.castPred hi)) : PowerSeries (IterPS F h))) = _
  rw [dif_neg (Fin.castSucc_ne_last j)]
  exact congrArg (fun k => (PowerSeries.C (varPS F h k) : PowerSeries (IterPS F h)))
    Fin.castPred_castSucc

lemma varPS_mem_maximalIdeal (F : Type) [Field F] :
    ∀ (h : ℕ) (i : Fin h), varPS F h i ∈ maximalIdeal (IterPS F h)
  | 0, i => Fin.elim0 i
  | h + 1, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [varPS_last]
      exact (mem_maximalIdeal_powerSeries PowerSeries.X).mpr (by simp)
    · rw [varPS_castSucc]
      exact (mem_maximalIdeal_powerSeries _).mpr
        (by rw [PowerSeries.constantCoeff_C]; exact varPS_mem_maximalIdeal F h j)

lemma maximalIdeal_iterPS_eq_span (F : Type) [Field F] :
    ∀ h : ℕ, maximalIdeal (IterPS F h) = Ideal.span (Set.range (varPS F h))
  | 0 => by
    change maximalIdeal F = _
    simp only [Set.range_eq_empty, Ideal.span_empty]
    exact eq_bot_iff.mpr fun x hx =>
      Classical.not_not.mp fun h0 => mem_nonunits_iff.mp hx (IsUnit.mk0 x h0)
  | h + 1 => by
    let J : Ideal (PowerSeries (IterPS F h)) :=
      Ideal.span (Set.range (varPS F (h + 1) : Fin (h + 1) → PowerSeries (IterPS F h)))
    change maximalIdeal (PowerSeries (IterPS F h)) = J
    refine le_antisymm (fun (f : PowerSeries (IterPS F h)) hf => ?_)
      (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact varPS_mem_maximalIdeal F (h + 1) i))
    have hfc : PowerSeries.constantCoeff f ∈ maximalIdeal (IterPS F h) :=
      (mem_maximalIdeal_powerSeries f).mp hf
    rw [maximalIdeal_iterPS_eq_span F h] at hfc
    have htail : f - PowerSeries.C (PowerSeries.constantCoeff f) ∈ J := by
      have hdvd : (PowerSeries.X : PowerSeries (IterPS F h)) ∣
          f - PowerSeries.C (PowerSeries.constantCoeff f) := by
        rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
      obtain ⟨q, hq⟩ := hdvd
      rw [hq]
      exact J.mul_mem_right q (Ideal.subset_span ⟨Fin.last h, varPS_last F h⟩)
    have hc_in : (PowerSeries.C (PowerSeries.constantCoeff f) : PowerSeries (IterPS F h)) ∈ J :=
      Submodule.span_induction (hx := hfc)
        (p := fun a _ => (PowerSeries.C a : PowerSeries (IterPS F h)) ∈ J)
        (by rintro _ ⟨j, rfl⟩; exact Ideal.subset_span ⟨j.castSucc, varPS_castSucc F h j⟩)
        (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun a b _ hb => by rw [smul_eq_mul, map_mul]; exact J.mul_mem_left _ hb)
    have := J.add_mem htail hc_in
    rwa [sub_add_cancel] at this

/-! ### C1.3: Truncated and complete evaluation of `IterPS F h` into any complete ring -/

private noncomputable def evalPS {A B : Type*} [CommRing A] [CommRing B] (N : ℕ)
    (prev : A →+* B) (y : B) (hy : y ^ N = 0) : PowerSeries A →+* B where
  toFun f := ∑ k ∈ Finset.range N, prev (PowerSeries.coeff k f) * y ^ k
  map_zero' := by simp only [map_zero, zero_mul, Finset.sum_const_zero]
  map_one' := by
    rcases N with _ | m
    · have h0 : (1 : B) = 0 := by rw [← pow_zero y, hy]
      exact (subsingleton_of_zero_eq_one h0.symm).elim _ _
    · rw [Finset.sum_eq_single 0]
      · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_one, map_one, pow_zero, mul_one]
      · intro k _ hk; rw [PowerSeries.coeff_one, if_neg hk, map_zero, zero_mul]
      · intro ha; exact (ha (Finset.mem_range.mpr (Nat.zero_lt_succ m))).elim
  map_add' f g := by simp only [map_add, add_mul, Finset.sum_add_distrib]
  map_mul' f g := by
    symm
    calc (∑ a ∈ Finset.range N, prev (PowerSeries.coeff a f) * y ^ a) *
            (∑ b ∈ Finset.range N, prev (PowerSeries.coeff b g) * y ^ b)
        = ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
            prev (PowerSeries.coeff a f * PowerSeries.coeff b g) * y ^ (a + b) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by rw [map_mul, pow_add]; ring
      _ = ∑ p ∈ Finset.range N ×ˢ Finset.range N,
            prev (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) * y ^ (p.1 + p.2) :=
          (Finset.sum_product (Finset.range N) (Finset.range N)
            (fun p => prev (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) *
              y ^ (p.1 + p.2))).symm
      _ = ∑ k ∈ Finset.range N, ∑ p ∈ Finset.antidiagonal k,
            prev (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) * y ^ (p.1 + p.2) := by
          rw [← Finset.sum_filter_add_sum_filter_not
              (Finset.range N ×ˢ Finset.range N) (fun p : ℕ × ℕ => p.1 + p.2 < N)]
          have hhigh : ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter
              (fun p : ℕ × ℕ => ¬ p.1 + p.2 < N),
              prev (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) * y ^ (p.1 + p.2) = 0 :=
            Finset.sum_eq_zero fun p hp => by
              have hge : N ≤ p.1 + p.2 := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
              rw [show p.1 + p.2 = N + (p.1 + p.2 - N) from (Nat.add_sub_cancel' hge).symm,
                pow_add, hy, zero_mul, mul_zero]
          rw [hhigh, add_zero]
          refine (Finset.sum_bij
            (fun p (hp : p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun q => q.1 + q.2 < N)) =>
              (⟨p.1 + p.2, p⟩ : (k : ℕ) × (ℕ × ℕ)))
            (fun p hp => Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr
              (Finset.mem_filter.mp hp).2, Finset.mem_antidiagonal.mpr rfl⟩)
            (fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)
            (fun ⟨k, p⟩ hkp => by
              have hk : k < N := Finset.mem_range.mp (Finset.mem_sigma.mp hkp).1
              have hp : p.1 + p.2 = k := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hkp).2
              exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
                by omega⟩, Sigma.ext hp HEq.rfl⟩)
            (fun _ _ => rfl)).trans
            (Finset.sum_sigma (Finset.range N) Finset.antidiagonal
              (fun x => prev (PowerSeries.coeff x.2.1 f * PowerSeries.coeff x.2.2 g) *
                y ^ (x.2.1 + x.2.2)))
      _ = ∑ k ∈ Finset.range N, prev (PowerSeries.coeff k (f * g)) * y ^ k :=
          Finset.sum_congr rfl fun k _ => by
            rw [PowerSeries.coeff_mul, map_sum, Finset.sum_mul]
            exact (Finset.sum_congr rfl fun p hp => by rw [Finset.mem_antidiagonal.mp hp]).symm

/-- Evaluate `IterPS F h` into any ring `B` given `φ : F →+* B`, `y : Fin h → B`, and a common
nilpotency exponent `N` with `∀ i, y i ^ N = 0`. -/
noncomputable def evalNilp (F : Type) [Field F] {B : Type*} [CommRing B] (N : ℕ)
    (φ : F →+* B) : ∀ (h : ℕ) (y : Fin h → B), (∀ i, y i ^ N = 0) → (IterPS F h →+* B)
  | 0, _, _ => φ
  | h + 1, y, hy =>
    evalPS N (evalNilp F N φ h (fun j => y j.castSucc) (fun j => hy j.castSucc))
      (y (Fin.last h)) (hy (Fin.last h))

lemma evalNilp_comp {F : Type} [Field F] {B C : Type*} [CommRing B] [CommRing C]
    {M N : ℕ} (hMN : M ≤ N) (ψ : B →+* C) (φ : F →+* B) :
    ∀ (h : ℕ) (y : Fin h → B) (hyN : ∀ i, y i ^ N = 0)
      (hyM : ∀ i, (ψ (y i)) ^ M = 0),
      ψ.comp (evalNilp F N φ h y hyN) = evalNilp F M (ψ.comp φ) h (ψ ∘ y) hyM
  | 0, _, _, _ => rfl
  | h + 1, y, hyN, hyM => by
    ext (f : PowerSeries (IterPS F h))
    let pN := evalNilp F N φ h (fun j => y j.castSucc) (fun j => hyN j.castSucc)
    let pM := evalNilp F M (ψ.comp φ) h (fun j => ψ (y j.castSucc)) (fun j => hyM j.castSucc)
    have ih : ψ.comp pN = pM := evalNilp_comp hMN ψ φ h (fun j => y j.castSucc)
      (fun j => hyN j.castSucc) (fun j => hyM j.castSucc)
    change ψ (∑ k ∈ Finset.range N, pN (PowerSeries.coeff k f) * y (Fin.last h) ^ k) =
      ∑ k ∈ Finset.range M, pM (PowerSeries.coeff k f) * ψ (y (Fin.last h)) ^ k
    simp only [map_sum, map_mul, map_pow]
    rw [← Finset.sum_range_add_sum_Ico _ hMN]
    have htail : ∑ k ∈ Finset.Ico M N,
        ψ (pN (PowerSeries.coeff k f)) * ψ (y (Fin.last h)) ^ k = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have hMk : M ≤ k := (Finset.mem_Ico.mp hk).1
        rw [show k = M + (k - M) from (Nat.add_sub_cancel' hMk).symm,
          pow_add, hyM (Fin.last h), zero_mul, mul_zero]
    rw [htail, add_zero]
    exact Finset.sum_congr rfl fun k _ => by
      congr 1; exact RingHom.congr_fun ih (PowerSeries.coeff k f)

lemma evalNilp_constPS {F : Type} [Field F] {B : Type*} [CommRing B] (N : ℕ) (hN : 1 ≤ N)
    (φ : F →+* B) :
    ∀ (h : ℕ) (y : Fin h → B) (hy : ∀ i, y i ^ N = 0) (c : F),
      evalNilp F N φ h y hy (constPS F h c) = φ c
  | 0, _, _, _ => rfl
  | h + 1, y, hy, c => by
    let prev := evalNilp F N φ h (fun j => y j.castSucc) (fun j => hy j.castSucc)
    change ∑ k ∈ Finset.range N,
      prev (PowerSeries.coeff k (PowerSeries.C (constPS F h c))) * y (Fin.last h) ^ k = φ c
    rw [Finset.sum_eq_single 0
      (fun k _ hk => by rw [PowerSeries.coeff_C, if_neg hk, map_zero, zero_mul])
      (fun ha => (ha (Finset.mem_range.mpr hN)).elim),
      PowerSeries.coeff_zero_C, pow_zero, mul_one]
    exact evalNilp_constPS N hN φ h _ _ c

lemma evalNilp_varPS {F : Type} [Field F] {B : Type*} [CommRing B] (N : ℕ) (hN : 2 ≤ N)
    (φ : F →+* B) :
    ∀ (h : ℕ) (y : Fin h → B) (hy : ∀ i, y i ^ N = 0) (i : Fin h),
      evalNilp F N φ h y hy (varPS F h i) = y i
  | 0, _, _, i => Fin.elim0 i
  | h + 1, y, hy, i => by
    let prev := evalNilp F N φ h (fun j => y j.castSucc) (fun j => hy j.castSucc)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [varPS_last]
      change ∑ k ∈ Finset.range N,
        prev (PowerSeries.coeff k (PowerSeries.X : PowerSeries (IterPS F h))) *
          y (Fin.last h) ^ k = y (Fin.last h)
      rw [Finset.sum_eq_single 1
        (fun k _ hk => by rw [PowerSeries.coeff_X, if_neg hk, map_zero, zero_mul])
        (fun ha => (ha (Finset.mem_range.mpr hN)).elim),
        PowerSeries.coeff_one_X, map_one, one_mul, pow_one]
    · rw [varPS_castSucc]
      change ∑ k ∈ Finset.range N,
        prev (PowerSeries.coeff k (PowerSeries.C (varPS F h j))) * y (Fin.last h) ^ k =
          y j.castSucc
      rw [Finset.sum_eq_single 0
        (fun k _ hk => by rw [PowerSeries.coeff_C, if_neg hk, map_zero, zero_mul])
        (fun ha => (ha (Finset.mem_range.mpr (by omega))).elim),
        PowerSeries.coeff_zero_C, pow_zero, mul_one]
      exact evalNilp_varPS N hN φ h _ _ j

lemma evalNilp_mem_maximalIdeal_pow {F : Type} [Field F] {B : Type*} [CommRing B]
    (I : Ideal B) (N : ℕ) (φ : F →+* B) :
    ∀ (h : ℕ) (y : Fin h → B) (hy : ∀ i, y i ^ N = 0) (_hyI : ∀ i, y i ∈ I)
      (k : ℕ) {f : IterPS F h}, f ∈ maximalIdeal (IterPS F h) ^ k →
      evalNilp F N φ h y hy f ∈ I ^ k
  | 0, _, _, _, k, f, hf => by
    let f₀ : F := f
    rcases k with _ | k
    · simp
    · have hm : maximalIdeal F = ⊥ := eq_bot_iff.mpr fun x hx =>
        Classical.not_not.mp fun h0 => mem_nonunits_iff.mp hx (IsUnit.mk0 x h0)
      have hf₀ : f₀ ∈ maximalIdeal F ^ (k + 1) := hf
      rw [hm, Ideal.bot_pow (Nat.succ_ne_zero k), Ideal.mem_bot] at hf₀
      change φ f₀ ∈ I ^ (k + 1)
      rw [hf₀, map_zero]; exact Submodule.zero_mem _
  | h + 1, y, hy, hyI, k, f, hf => by
    let f₁ : PowerSeries (IterPS F h) := f
    have hf₁ : f₁ ∈ maximalIdeal (PowerSeries (IterPS F h)) ^ k := hf
    let prev := evalNilp F N φ h (fun i => y i.castSucc) (fun i => hy i.castSucc)
    change ∑ j ∈ Finset.range N, prev (PowerSeries.coeff j f₁) * y (Fin.last h) ^ j ∈ I ^ k
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hjk : j < k
    · have hc := coeff_mem_pow_of_mem_maximalIdeal_pow k hf₁ j hjk
      have hih : prev (PowerSeries.coeff j f₁) ∈ I ^ (k - j) :=
        evalNilp_mem_maximalIdeal_pow I N φ h (fun i => y i.castSucc)
          (fun i => hy i.castSucc) (fun i => hyI i.castSucc) (k - j) hc
      rw [show k = (k - j) + j from (Nat.sub_add_cancel hjk.le).symm, pow_add]
      exact Submodule.mul_mem_mul hih (Ideal.pow_mem_pow (hyI (Fin.last h)) j)
    · exact (I ^ k).mul_mem_left _
        (Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow (hyI (Fin.last h)) j))

/-- Evaluate `IterPS F h` into any `I`-adically complete commutative ring `R`. -/
noncomputable def evalComplete (F : Type) [Field F] {R : Type*} [CommRing R]
    (I : Ideal R) [IsAdicComplete I R] (φ : F →+* R) (h : ℕ)
    (y : Fin h → R) (hy : ∀ i, y i ∈ I) : IterPS F h →+* R :=
  IsAdicComplete.liftRingHom I
    (fun n => evalNilp F n ((Ideal.Quotient.mk (I ^ n)).comp φ) h
      (fun i => Ideal.Quotient.mk (I ^ n) (y i))
      (fun i => by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.pow_mem_pow (hy i) n))
    (fun {m n} hle => evalNilp_comp hle (Ideal.Quotient.factorPow I hle) _ h _ _ _)

lemma mk_evalComplete {F : Type} [Field F] {R : Type*} [CommRing R]
    (I : Ideal R) [IsAdicComplete I R] (φ : F →+* R) (h : ℕ)
    (y : Fin h → R) (hy : ∀ i, y i ∈ I) (n : ℕ) (f : IterPS F h) :
    Ideal.Quotient.mk (I ^ n) (evalComplete F I φ h y hy f) =
      evalNilp F n ((Ideal.Quotient.mk (I ^ n)).comp φ) h
        (fun i => Ideal.Quotient.mk (I ^ n) (y i))
        (fun i => by
          rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.pow_mem_pow (hy i) n) f :=
  IsAdicComplete.mk_liftRingHom I
    (fun m => evalNilp F m ((Ideal.Quotient.mk (I ^ m)).comp φ) h
      (fun i => Ideal.Quotient.mk (I ^ m) (y i))
      (fun i => by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.pow_mem_pow (hy i) m))
    (fun {a b} hle => evalNilp_comp hle (Ideal.Quotient.factorPow I hle) _ h _ _ _) n f

lemma evalComplete_mem_maximalIdeal {F : Type} [Field F] {R : Type*} [CommRing R]
    (I : Ideal R) [IsAdicComplete I R] (φ : F →+* R) (h : ℕ)
    (y : Fin h → R) (hy : ∀ i, y i ∈ I) {f : IterPS F h}
    (hf : f ∈ maximalIdeal (IterPS F h)) :
    evalComplete F I φ h y hy f ∈ I := by
  have hpf : ∀ i : Fin h, Ideal.Quotient.mk (I ^ 1) (y i) ^ 1 = 0 := fun i => by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.pow_mem_pow (hy i) 1
  have h1 : Ideal.Quotient.mk (I ^ 1) (evalComplete F I φ h y hy f) =
      evalNilp F 1 ((Ideal.Quotient.mk (I ^ 1)).comp φ) h
        (fun i => Ideal.Quotient.mk (I ^ 1) (y i)) hpf f :=
    mk_evalComplete I φ h y hy 1 f
  have h2 : evalNilp F 1 ((Ideal.Quotient.mk (I ^ 1)).comp φ) h
      (fun i => Ideal.Quotient.mk (I ^ 1) (y i)) hpf f ∈ (⊥ : Ideal (R ⧸ I ^ 1)) := by
    have := evalNilp_mem_maximalIdeal_pow (⊥ : Ideal (R ⧸ I ^ 1)) 1
      ((Ideal.Quotient.mk (I ^ 1)).comp φ) h (fun i => Ideal.Quotient.mk (I ^ 1) (y i)) hpf
      (fun i => by rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, pow_one]; exact hy i)
      1 (f := f) (by rwa [pow_one])
    exact (pow_one (⊥ : Ideal (R ⧸ I ^ 1))) ▸ this
  rw [Ideal.mem_bot] at h2
  have h3 := Ideal.Quotient.eq_zero_iff_mem.mp (h1.trans h2)
  rwa [pow_one] at h3

lemma evalComplete_constPS {F : Type} [Field F] {R : Type*} [CommRing R]
    (I : Ideal R) [hR : IsAdicComplete I R] (φ : F →+* R) (h : ℕ)
    (y : Fin h → R) (hy : ∀ i, y i ∈ I) (c : F) :
    evalComplete F I φ h y hy (constPS F h c) = φ c := by
  refine sub_eq_zero.mp (hR.toIsHausdorff.haus' _ fun n => ?_)
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  rcases n with _ | n
  · simp
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, mk_evalComplete,
      evalNilp_constPS (n + 1) (by omega), RingHom.comp_apply, sub_self]

lemma evalComplete_varPS {F : Type} [Field F] {R : Type*} [CommRing R]
    (I : Ideal R) [hR : IsAdicComplete I R] (φ : F →+* R) (h : ℕ)
    (y : Fin h → R) (hy : ∀ i, y i ∈ I) (i : Fin h) :
    evalComplete F I φ h y hy (varPS F h i) = y i := by
  refine sub_eq_zero.mp (hR.toIsHausdorff.haus' _ fun n => ?_)
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  have hm : evalComplete F I φ h y hy (varPS F h i) - y i ∈ I ^ (n + 2) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, mk_evalComplete,
      evalNilp_varPS (n + 2) (by omega), sub_self]
  exact Ideal.pow_le_pow_right (by omega) hm

/-- Uniqueness: any two ring homs `α, β : IterPS F h →+* R` into an `I`-adically Hausdorff ring `R`
sending `maximalIdeal (IterPS F h)` into `I` and agreeing on `constPS` and `varPS` are equal. -/
lemma iterPS_ringHom_ext {F : Type} [Field F] {R : Type u} [CommRing R]
    (I : Ideal R) [hH : IsHausdorff I R] :
    ∀ (h : ℕ) (α β : IterPS F h →+* R),
      (∀ f ∈ maximalIdeal (IterPS F h), α f ∈ I) →
      (∀ f ∈ maximalIdeal (IterPS F h), β f ∈ I) →
      (∀ c : F, α (constPS F h c) = β (constPS F h c)) →
      (∀ i : Fin h, α (varPS F h i) = β (varPS F h i)) →
      α = β := by
  have hmod : ∀ (N h : ℕ) {B : Type u} [CommRing B] (J : Ideal B)
      (hJN : J ^ N = ⊥) (α β : IterPS F h →+* B),
      (∀ f ∈ maximalIdeal (IterPS F h), α f ∈ J) →
      (∀ f ∈ maximalIdeal (IterPS F h), β f ∈ J) →
      (∀ c : F, α (constPS F h c) = β (constPS F h c)) →
      (∀ i : Fin h, α (varPS F h i) = β (varPS F h i)) →
      α = β := by
    intro N h
    induction h with
    | zero => intro B _ _ _ α β _ _ hc _; ext c; exact hc c
    | succ h ih =>
      intro B _ J hJN α β hα hβ hc hv
      let α' : PowerSeries (IterPS F h) →+* B := α
      let β' : PowerSeries (IterPS F h) →+* B := β
      have hC : α'.comp PowerSeries.C = β'.comp PowerSeries.C :=
        ih J hJN (α'.comp PowerSeries.C) (β'.comp PowerSeries.C)
          (fun a ha => hα (PowerSeries.C a) ((mem_maximalIdeal_powerSeries (PowerSeries.C a)).mpr
            (by rwa [PowerSeries.constantCoeff_C])))
          (fun a ha => hβ (PowerSeries.C a) ((mem_maximalIdeal_powerSeries (PowerSeries.C a)).mpr
            (by rwa [PowerSeries.constantCoeff_C])))
          hc (fun j => by
            have := hv j.castSucc; rw [varPS_castSucc] at this; exact this)
      have hX : α' PowerSeries.X = β' PowerSeries.X := by
        have := hv (Fin.last h); rw [varPS_last] at this; exact this
      have hXmem : ∀ g : PowerSeries (IterPS F h), α' (PowerSeries.X ^ N * g) = 0 ∧
          β' (PowerSeries.X ^ N * g) = 0 := fun g => by
        have hx : (PowerSeries.X : PowerSeries (IterPS F h)) ∈
            maximalIdeal (PowerSeries (IterPS F h)) := by
          rw [mem_maximalIdeal_powerSeries]; simp
        have h1 : α' PowerSeries.X ^ N = 0 :=
          Ideal.mem_bot.mp (hJN ▸ Ideal.pow_mem_pow (hα PowerSeries.X hx) N)
        have h2 : β' PowerSeries.X ^ N = 0 :=
          Ideal.mem_bot.mp (hJN ▸ Ideal.pow_mem_pow (hβ PowerSeries.X hx) N)
        exact ⟨by rw [map_mul, map_pow, h1, zero_mul], by rw [map_mul, map_pow, h2, zero_mul]⟩
      ext (f : PowerSeries (IterPS F h))
      change α' f = β' f
      let tail : PowerSeries (IterPS F h) := PowerSeries.mk fun j => PowerSeries.coeff (j + N) f
      have hsplit : f = (∑ k ∈ Finset.range N, PowerSeries.C (PowerSeries.coeff k f) *
          PowerSeries.X ^ k) + PowerSeries.X ^ N * tail := by
        ext n
        simp only [map_add, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
          mul_boole, PowerSeries.coeff_X_pow_mul']
        by_cases hn : n < N
        · rw [Finset.sum_eq_single n (fun i _ hne => if_neg hne.symm)
            (fun ha => (ha (Finset.mem_range.mpr hn)).elim),
            if_pos rfl, if_neg (by omega), add_zero]
        · rw [Finset.sum_eq_zero (fun i hi => if_neg (by have := Finset.mem_range.mp hi; omega)),
            zero_add, if_pos (by omega), PowerSeries.coeff_mk, Nat.sub_add_cancel (by omega)]
      rw [hsplit, map_add, map_add, (hXmem tail).1, (hXmem tail).2, add_zero, add_zero,
        map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow, hX]
      congr 1; exact RingHom.congr_fun hC (PowerSeries.coeff k f)
  intro h α β hα hβ hc hv
  ext f
  refine sub_eq_zero.mp (hH.haus' _ fun N => ?_)
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
    sub_eq_zero]
  let mkN := Ideal.Quotient.mk (I ^ N)
  let J : Ideal (R ⧸ I ^ N) := Ideal.map mkN I
  have hJN : J ^ N = ⊥ := by
    rw [← Ideal.map_pow, eq_bot_iff, Ideal.map_le_iff_le_comap]
    intro x hx; rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]; exact hx
  exact RingHom.congr_fun (hmod N h J hJN (mkN.comp α) (mkN.comp β)
    (fun g hg => Ideal.mem_map_of_mem _ (hα g hg))
    (fun g hg => Ideal.mem_map_of_mem _ (hβ g hg))
    (fun c => congrArg mkN (hc c))
    (fun i => congrArg mkN (hv i))) f

/-! ### C1.4: Nagata shear automorphism and `IsRegularRing (IterPS F h)` -/

/-- Multi-index coefficient `multiCoeff F h f e : F` for `f : IterPS F h` and `e : Fin h → ℕ`. -/
noncomputable def multiCoeff (F : Type) [Field F] : ∀ h, IterPS F h → (Fin h → ℕ) → F
  | 0, f, _ => f
  | h + 1, f, e => multiCoeff F h (PowerSeries.coeff (e (Fin.last h)) f) (fun j => e j.castSucc)

/-- Every nonzero `f : IterPS F h` has a reverse-lex-minimal nonzero exponent `e`. -/
lemma exists_revlex_min_multiCoeff {F : Type} [Field F] :
    ∀ (h : ℕ) (f : IterPS F h), f ≠ 0 →
      ∃ e : Fin h → ℕ, multiCoeff F h f e ≠ 0 ∧
        ∀ e' : Fin h → ℕ, multiCoeff F h f e' ≠ 0 → e' ≠ e →
          ∃ i : Fin h, e i < e' i ∧ ∀ j : Fin h, i < j → e' j = e j
  | 0, f, hf => ⟨Fin.elim0, hf, fun e' _ hne => (hne (Subsingleton.elim _ _)).elim⟩
  | h + 1, f, hf => by
    classical
    have hex : ∃ k : ℕ, PowerSeries.coeff k f ≠ 0 := by
      by_contra hall
      exact hf (PowerSeries.ext fun k => Classical.not_not.mp fun hk => hall ⟨k, hk⟩)
    let k₀ := Nat.find hex
    have hk₀ : PowerSeries.coeff k₀ f ≠ 0 := Nat.find_spec hex
    have hk₀_min : ∀ k < k₀, PowerSeries.coeff k f = 0 := fun k hk =>
      Classical.not_not.mp (Nat.find_min hex hk)
    obtain ⟨e₀, he₀, hmin₀⟩ := exists_revlex_min_multiCoeff h (PowerSeries.coeff k₀ f) hk₀
    let e : Fin (h + 1) → ℕ := Fin.lastCases k₀ e₀
    have hmc : multiCoeff F (h + 1) f e ≠ 0 := by
      simpa only [multiCoeff, e, Fin.lastCases_last, Fin.lastCases_castSucc] using he₀
    refine ⟨e, hmc, fun e' he' hne => ?_⟩
    by_cases hlast : e' (Fin.last h) = k₀
    · have hne₀ : (fun j : Fin h => e' j.castSucc) ≠ e₀ := fun heq => hne (funext fun i =>
        Fin.lastCases (by simp [e, hlast]) (fun j => by simpa [e] using congrFun heq j) i)
      have he'₀ : multiCoeff F h (PowerSeries.coeff k₀ f) (fun j => e' j.castSucc) ≠ 0 := by
        rw [← hlast]; exact he'
      obtain ⟨j₀, hlt, heq_hi⟩ := hmin₀ _ he'₀ hne₀
      refine ⟨j₀.castSucc, by simpa [e] using hlt, fun j => ?_⟩
      refine Fin.lastCases (fun _ => by simp [e, hlast]) (fun j' hj' => ?_) j
      simpa [e] using heq_hi j' (Fin.castSucc_lt_castSucc_iff.mp hj')
    · have hmc_zero : ∀ (m : ℕ) (d : Fin m → ℕ), multiCoeff F m 0 d = 0 := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ihm =>
          intro d
          change multiCoeff F m (PowerSeries.coeff (d (Fin.last m)) (0 : PowerSeries (IterPS F m)))
            (fun j => d j.castSucc) = 0
          rw [map_zero]; exact ihm _
      have hklt : k₀ < e' (Fin.last h) := Nat.lt_of_le_of_ne
        (Nat.le_of_not_lt fun hlt => he' (by
          simp only [multiCoeff, hk₀_min _ hlt]; exact hmc_zero h _))
        (Ne.symm hlast)
      exact ⟨Fin.last h, by simpa [e] using hklt, fun j hj => (not_lt_of_ge (Fin.le_last j) hj).elim⟩

private lemma evalNilp_eq_sum_multiCoeff {F : Type} [Field F] {B : Type*} [CommRing B]
    (N : ℕ) (φ : F →+* B) :
    ∀ (h : ℕ) (y : Fin h → B) (hy : ∀ i, y i ^ N = 0) (f : IterPS F h),
      evalNilp F N φ h y hy f =
        ∑ e : Fin h → Fin N, φ (multiCoeff F h f (fun i => (e i : ℕ))) *
          ∏ i : Fin h, y i ^ (e i : ℕ)
  | 0, _, _, f => by simp [evalNilp, multiCoeff]; rfl
  | h + 1, y, hy, f => by
    let f₁ : PowerSeries (IterPS F h) := f
    change ∑ k ∈ Finset.range N,
      evalNilp F N φ h (fun j => y j.castSucc) (fun j => hy j.castSucc)
        (PowerSeries.coeff k f₁) * y (Fin.last h) ^ k = _
    have hrange : ∑ k ∈ Finset.range N,
        evalNilp F N φ h (fun j => y j.castSucc) (fun j => hy j.castSucc)
          (PowerSeries.coeff k f₁) * y (Fin.last h) ^ k =
        ∑ k : Fin N, (∑ e₀ : Fin h → Fin N,
          φ (multiCoeff F h (PowerSeries.coeff (k : ℕ) f₁) (fun j => (e₀ j : ℕ))) *
            ∏ j : Fin h, y j.castSucc ^ (e₀ j : ℕ)) * y (Fin.last h) ^ (k : ℕ) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ => by rw [evalNilp_eq_sum_multiCoeff N φ h]
    rw [hrange]
    simp_rw [Finset.sum_mul, mul_assoc]
    let eqv : (Fin N × (Fin h → Fin N)) ≃ (Fin (h + 1) → Fin N) :=
      { toFun := fun p => Fin.lastCases p.1 p.2
        invFun := fun e => (e (Fin.last h), fun j => e j.castSucc)
        left_inv := fun p => by ext <;> simp
        right_inv := fun e => by ext i; refine Fin.lastCases (by simp) (fun j => by simp) i }
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eqv]
    refine Finset.sum_congr rfl fun ⟨k, e₀⟩ _ => ?_
    simp only [eqv, Equiv.coe_fn_mk, multiCoeff, Fin.lastCases_last, Fin.lastCases_castSucc,
      Fin.prod_univ_castSucc]
    rfl

private lemma revlex_weight_lt {n B : ℕ} {e₀ e' : Fin n → ℕ}
    (he₀ : ∀ i, e₀ i < B) {i₀ : Fin n} (hlt : e₀ i₀ < e' i₀)
    (hhi : ∀ j, i₀ < j → e' j = e₀ j) :
    ∑ i : Fin n, e₀ i * B ^ (i : ℕ) < ∑ i : Fin n, e' i * B ^ (i : ℕ) := by
  have hgeom : ∀ m : ℕ, m ≤ n →
      (∑ k ∈ Finset.range m, if hk : k < n then e₀ ⟨k, hk⟩ * B ^ k else 0) < B ^ m := by
    intro m; induction m with
    | zero => intros; simp
    | succ m ihm =>
      intro hm
      rw [Finset.sum_range_succ, dif_pos (by omega)]
      have hprev := ihm (by omega)
      have hmul : (e₀ ⟨m, by omega⟩ + 1) * B ^ m ≤ B ^ (m + 1) := by
        rw [pow_succ']; exact Nat.mul_le_mul_right _ (he₀ ⟨m, by omega⟩)
      calc (∑ k ∈ Finset.range m, if hk : k < n then e₀ ⟨k, hk⟩ * B ^ k else 0) +
              e₀ ⟨m, by omega⟩ * B ^ m
          < B ^ m + e₀ ⟨m, by omega⟩ * B ^ m := Nat.add_lt_add_right hprev _
        _ = (e₀ ⟨m, by omega⟩ + 1) * B ^ m := by ring
        _ ≤ B ^ (m + 1) := hmul
  have hlow : ∑ i ∈ Finset.univ.filter (· < i₀), e₀ i * B ^ (i : ℕ) < B ^ (i₀ : ℕ) := by
    rw [show ∑ i ∈ Finset.univ.filter (· < i₀), e₀ i * B ^ (i : ℕ) =
      ∑ k ∈ Finset.range (i₀ : ℕ), if hk : k < n then e₀ ⟨k, hk⟩ * B ^ k else 0 from
      Finset.sum_bij (fun i _ => (i : ℕ))
        (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, lt_trans (Finset.mem_range.mp hk) i₀.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
        (fun i _ => by rw [dif_pos i.isLt])]
    exact hgeom (i₀ : ℕ) i₀.isLt.le
  have hsplit : ∀ f : Fin n → ℕ, ∑ i : Fin n, f i =
      (∑ i ∈ Finset.univ.filter (· < i₀), f i) + f i₀ +
      (∑ i ∈ Finset.univ.filter (i₀ < ·), f i) := fun f => by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i₀)]
    have hcomp : Finset.univ.filter (fun i : Fin n => ¬ i < i₀) =
        insert i₀ (Finset.univ.filter (i₀ < ·)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h => Or.imp Eq.symm id (eq_or_lt_of_le (le_of_not_gt h)),
        fun h => h.elim (fun hi => hi ▸ lt_irrefl _) (fun hi => not_lt.mpr hi.le)⟩
    rw [hcomp, Finset.sum_insert (by simp), ← add_assoc]
  rw [hsplit (fun i => e₀ i * B ^ (i : ℕ)), hsplit (fun i => e' i * B ^ (i : ℕ)),
    show ∑ i ∈ Finset.univ.filter (i₀ < ·), e' i * B ^ (i : ℕ) =
      ∑ i ∈ Finset.univ.filter (i₀ < ·), e₀ i * B ^ (i : ℕ) from
      Finset.sum_congr rfl fun i hi => by rw [hhi i (Finset.mem_filter.mp hi).2]]
  have hmid : e₀ i₀ * B ^ (i₀ : ℕ) + B ^ (i₀ : ℕ) ≤ e' i₀ * B ^ (i₀ : ℕ) := by
    have := Nat.mul_le_mul_right (B ^ (i₀ : ℕ)) (show e₀ i₀ + 1 ≤ e' i₀ from hlt)
    rwa [add_mul, one_mul] at this
  omega

private noncomputable def permAut (F : Type) [Field F] (n : ℕ) (σ : Fin n ≃ Fin n) :
    { e : IterPS F n ≃+* IterPS F n //
      (∀ f ∈ maximalIdeal (IterPS F n), e f ∈ maximalIdeal (IterPS F n)) ∧
      (∀ c : F, e (constPS F n c) = constPS F n c) ∧
      (∀ i : Fin n, e (varPS F n i) = varPS F n (σ i)) } := by
  let hm (τ : Fin n ≃ Fin n) : ∀ i, varPS F n (τ i) ∈ maximalIdeal (IterPS F n) :=
    fun i => varPS_mem_maximalIdeal F n (τ i)
  let hom (τ : Fin n ≃ Fin n) : IterPS F n →+* IterPS F n :=
    evalComplete F (maximalIdeal (IterPS F n)) (constPS F n) n (fun i => varPS F n (τ i)) (hm τ)
  have hcomp : ∀ τ : Fin n ≃ Fin n, (hom τ.symm).comp (hom τ) = RingHom.id _ := fun τ =>
    iterPS_ringHom_ext (maximalIdeal (IterPS F n)) n _ _
      (fun _ hf => evalComplete_mem_maximalIdeal _ _ _ _ (hm τ.symm)
        (evalComplete_mem_maximalIdeal _ _ _ _ (hm τ) hf)) (fun _ hf => hf)
      (fun c => by
        change hom τ.symm (hom τ (constPS F n c)) = constPS F n c
        rw [evalComplete_constPS, evalComplete_constPS])
      (fun i => by
        change hom τ.symm (hom τ (varPS F n i)) = varPS F n i
        rw [evalComplete_varPS, evalComplete_varPS, Equiv.symm_apply_apply])
  exact ⟨{ hom σ with
      invFun := hom σ.symm
      left_inv := RingHom.congr_fun (hcomp σ)
      right_inv := RingHom.congr_fun (hcomp σ.symm) },
    fun _ hf => evalComplete_mem_maximalIdeal _ _ _ _ (hm σ) hf,
    fun c => evalComplete_constPS _ _ _ _ (hm σ) c,
    fun i => evalComplete_varPS _ _ _ _ (hm σ) i⟩

private noncomputable def shCoord (F : Type) [Field F] (h B : ℕ) (neg : Bool) :
    Fin (h + 1) → IterPS F (h + 1) := fun i =>
  let x := varPS F (h + 1) (Fin.last h)
  if i = Fin.last h then x
  else if neg then varPS F (h + 1) i - x ^ (B ^ ((i : ℕ) + 1))
  else varPS F (h + 1) i + x ^ (B ^ ((i : ℕ) + 1))

private lemma shCoord_mem (F : Type) [Field F] (h B : ℕ) (hB1 : 1 ≤ B) (neg : Bool)
    (i : Fin (h + 1)) : shCoord F h B neg i ∈ maximalIdeal (IterPS F (h + 1)) := by
  have hx := varPS_mem_maximalIdeal F (h + 1) (Fin.last h)
  have hpos : B ^ ((i : ℕ) + 1) ≠ 0 := Nat.ne_of_gt (Nat.one_le_pow ((i : ℕ) + 1) B hB1)
  have hxp : varPS F (h + 1) (Fin.last h) ^ (B ^ ((i : ℕ) + 1)) ∈
      maximalIdeal (IterPS F (h + 1)) := Ideal.pow_le_self hpos (Ideal.pow_mem_pow hx _)
  dsimp only [shCoord]
  split_ifs
  · exact hx
  · exact Submodule.sub_mem _ (varPS_mem_maximalIdeal F (h + 1) i) hxp
  · exact Submodule.add_mem _ (varPS_mem_maximalIdeal F (h + 1) i) hxp

private noncomputable def shEnd (F : Type) [Field F] (h B : ℕ) (hB1 : 1 ≤ B) (neg : Bool) :
    IterPS F (h + 1) →+* IterPS F (h + 1) :=
  evalComplete F (maximalIdeal (IterPS F (h + 1))) (constPS F (h + 1)) (h + 1)
    (shCoord F h B neg) (shCoord_mem F h B hB1 neg)

private lemma shEnd_comp (F : Type) [Field F] (h B : ℕ) (hB1 : 1 ≤ B) (b : Bool) :
    (shEnd F h B hB1 (!b)).comp (shEnd F h B hB1 b) = RingHom.id (IterPS F (h + 1)) := by
  have hM : ∀ (u : Bool) {f : IterPS F (h + 1)},
      f ∈ maximalIdeal (IterPS F (h + 1)) →
      shEnd F h B hB1 u f ∈ maximalIdeal (IterPS F (h + 1)) :=
    fun u _ hf => evalComplete_mem_maximalIdeal _ _ _ _ (shCoord_mem F h B hB1 u) hf
  have hC : ∀ (u : Bool) (c : F),
      shEnd F h B hB1 u (constPS F (h + 1) c) = constPS F (h + 1) c :=
    fun u c => evalComplete_constPS _ _ _ _ (shCoord_mem F h B hB1 u) c
  have hV : ∀ (u : Bool) (i : Fin (h + 1)),
      shEnd F h B hB1 u (varPS F (h + 1) i) = shCoord F h B u i :=
    fun u i => evalComplete_varPS _ _ _ _ (shCoord_mem F h B hB1 u) i
  have hL : ∀ u : Bool, shEnd F h B hB1 u (varPS F (h + 1) (Fin.last h)) =
      varPS F (h + 1) (Fin.last h) := fun u => (hV u (Fin.last h)).trans (if_pos rfl)
  refine iterPS_ringHom_ext (maximalIdeal (IterPS F (h + 1))) (h + 1) _ _
    (fun _ hf => hM (!b) (hM b hf)) (fun _ hf => hf)
    (fun c => by rw [RingHom.comp_apply, RingHom.id_apply, hC, hC])
    (fun i => ?_)
  rw [RingHom.comp_apply, RingHom.id_apply, hV]
  by_cases hl : i = Fin.last h
  · change shEnd F h B hB1 (!b) (if i = Fin.last h then _ else _) = _
    rw [if_pos hl, hL, hl]
  · change shEnd F h B hB1 (!b) (if i = Fin.last h then _ else _) = _
    rw [if_neg hl]
    cases b
    · rw [if_neg Bool.false_ne_true, map_add, map_pow, hV, hL]
      change (if i = Fin.last h then _ else _) + _ = _
      rw [if_neg hl, Bool.not_false, if_pos rfl, sub_add_cancel]
    · rw [if_pos rfl, map_sub, map_pow, hV, hL]
      change (if i = Fin.last h then _ else _) - _ = _
      rw [if_neg hl, Bool.not_true, if_neg Bool.false_ne_true, add_sub_cancel_right]

private noncomputable def shearCycAut (F : Type) [Field F] (h B : ℕ) (hB1 : 1 ≤ B) :
    { τ : IterPS F (h + 1) ≃+* IterPS F (h + 1) //
      (∀ f ∈ maximalIdeal (IterPS F (h + 1)), τ f ∈ maximalIdeal (IterPS F (h + 1))) ∧
      (∀ c : F, τ (constPS F (h + 1) c) = constPS F (h + 1) c) ∧
      τ (varPS F (h + 1) 0) = varPS F (h + 1) (Fin.last h) ∧
      (∀ j : Fin h, τ (varPS F (h + 1) j.succ) =
        varPS F (h + 1) j.castSucc +
          varPS F (h + 1) (Fin.last h) ^ (B ^ ((j : ℕ) + 1))) } := by
  let cycIdx : Fin (h + 1) ≃ Fin (h + 1) :=
    { toFun := Fin.cases (Fin.last h) Fin.castSucc
      invFun := Fin.lastCases 0 Fin.succ
      left_inv := fun i => Fin.cases (by simp) (fun j => by simp) i
      right_inv := fun i => Fin.lastCases (by simp) (fun j => by simp) i }
  obtain ⟨cE, hcM, hcC, hcV⟩ := permAut F (h + 1) cycIdx
  let sE : IterPS F (h + 1) ≃+* IterPS F (h + 1) :=
    { shEnd F h B hB1 false with
      invFun := shEnd F h B hB1 true
      left_inv := RingHom.congr_fun (shEnd_comp F h B hB1 false)
      right_inv := RingHom.congr_fun (shEnd_comp F h B hB1 true) }
  exact ⟨cE.trans sE,
    fun f hf => evalComplete_mem_maximalIdeal _ _ _ _ (shCoord_mem F h B hB1 false) (hcM f hf),
    fun c => by
      change shEnd F h B hB1 false (cE _) = _; rw [hcC]
      exact evalComplete_constPS _ _ _ _ (shCoord_mem F h B hB1 false) c,
    by
      change shEnd F h B hB1 false (cE _) = _; rw [hcV 0]
      exact (evalComplete_varPS _ _ _ _ (shCoord_mem F h B hB1 false) (Fin.last h)).trans
        (if_pos rfl),
    fun j => by
      change shEnd F h B hB1 false (cE _) = _; rw [hcV j.succ]
      exact (evalComplete_varPS _ _ _ _ (shCoord_mem F h B hB1 false) j.castSucc).trans (by
        dsimp only [shCoord]
        rw [if_neg (Fin.castSucc_ne_last j), if_neg Bool.false_ne_true]; rfl)⟩

/-- For every nonzero `g : IterPS F (h + 1)`, there is a ring automorphism `τ` of
`IterPS F (h + 1)` such that `(τ g).map (residue (IterPS F h)) ≠ 0`. -/
theorem exists_shear_aut_map_residue_ne_zero {F : Type} [Field F] (h : ℕ)
    (g : IterPS F (h + 1)) (hg : g ≠ 0) :
    ∃ τ : IterPS F (h + 1) ≃+* IterPS F (h + 1),
      PowerSeries.map (residue (IterPS F h)) (τ g) ≠ 0 := by
  let A := IterPS F h
  let S := IterPS F (h + 1)
  obtain ⟨e₀, he₀, hmin⟩ := exists_revlex_min_multiCoeff (h + 1) g hg
  let B : ℕ := 1 + ∑ i : Fin (h + 1), e₀ i
  have hB1 : 1 ≤ B := Nat.le_add_right 1 _
  have he₀_lt : ∀ i : Fin (h + 1), e₀ i < B := fun i => by
    have hle : e₀ i ≤ ∑ j : Fin (h + 1), e₀ j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    dsimp only [B]; omega
  let wt : Fin (h + 1) → ℕ := fun i => B ^ (i : ℕ)
  have hwt_pos : ∀ i : Fin (h + 1), 1 ≤ wt i := fun i => Nat.one_le_pow _ _ hB1
  have hwt_min : ∀ e' : Fin (h + 1) → ℕ, multiCoeff F (h + 1) g e' ≠ 0 → e' ≠ e₀ →
      ∑ i : Fin (h + 1), e₀ i * wt i < ∑ i : Fin (h + 1), e' i * wt i := fun e' he' hne => by
    obtain ⟨i₀, hlt, hhi⟩ := hmin e' he' hne
    exact revlex_weight_lt he₀_lt hlt hhi
  obtain ⟨τ, hτ_m, hτ_c, hτ_0, hτ_s⟩ := shearCycAut F h B hB1
  refine ⟨τ, fun h0 => ?_⟩
  -- Under `(PowerSeries.map (residue A)).comp τ`, `var i ↦ X ^ (wt i)` (`wt i = B ^ i`)!
  let K := ResidueField A
  have _ : IsAdicComplete (maximalIdeal (PowerSeries K)) (PowerSeries K) :=
    instIsAdicCompleteIterPS K 1
  let π : S →+* PowerSeries K := (PowerSeries.map (residue A)).comp τ.toRingHom
  let φK : F →+* K := (residue A).comp (constPS F h)
  have hφK_inj : Function.Injective φK := φK.injective
  have hXwtM : ∀ i : Fin (h + 1),
      (PowerSeries.X : PowerSeries K) ^ wt i ∈ maximalIdeal (PowerSeries K) := fun i => by
    rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton]
    exact dvd_pow_self _ (Nat.ne_of_gt (hwt_pos i))
  have hπ_eq : π = evalComplete F (maximalIdeal (PowerSeries K))
      (PowerSeries.C.comp φK) (h + 1)
      (fun i => (PowerSeries.X : PowerSeries K) ^ wt i) hXwtM := by
    have hmap_m : ∀ (f : PowerSeries A), f ∈ maximalIdeal (PowerSeries A) →
        PowerSeries.map (residue A) f ∈ maximalIdeal (PowerSeries K) := fun f hf => by
      rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff, residue_eq_zero_iff]
      exact (mem_maximalIdeal_powerSeries f).mp hf
    refine iterPS_ringHom_ext (maximalIdeal (PowerSeries K)) (h + 1) _ _
      (fun f hf => hmap_m _ (hτ_m f hf))
      (fun _ hf => evalComplete_mem_maximalIdeal _ _ _ _ hXwtM hf)
      (fun c => by
        rw [evalComplete_constPS]
        change PowerSeries.map (residue A) (τ (constPS F (h + 1) c)) = _
        rw [hτ_c]; exact PowerSeries.map_C (residue A) (constPS F h c))
      (fun i => by
        rw [evalComplete_varPS]
        change PowerSeries.map (residue A) (τ (varPS F (h + 1) i)) = _
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [hτ_0, varPS_last]; change PowerSeries.map (residue A) PowerSeries.X = _
          rw [PowerSeries.map_X]; simp [wt]
        · rw [hτ_s j, varPS_castSucc, varPS_last]
          let p₁ : PowerSeries A := PowerSeries.C (varPS F h j)
          let p₂ : PowerSeries A := PowerSeries.X
          change PowerSeries.map (residue A) (p₁ + p₂ ^ (B ^ ((j : ℕ) + 1))) = _
          rw [map_add, map_pow, PowerSeries.map_X, PowerSeries.map_C,
            (residue_eq_zero_iff _).mpr (varPS_mem_maximalIdeal F h j),
            map_zero, zero_add]; rfl)
  -- Extract coefficient of `X ^ W₀` where `W₀ = ∑ i, e₀ i * wt i`: it equals `φK (multiCoeff g e₀) ≠ 0`!
  let W₀ : ℕ := ∑ i : Fin (h + 1), e₀ i * wt i
  let N : ℕ := W₀ + 1
  have hπg : π g = 0 := h0
  have hmk := mk_evalComplete (maximalIdeal (PowerSeries K)) (PowerSeries.C.comp φK) (h + 1)
    (fun i => (PowerSeries.X : PowerSeries K) ^ wt i) hXwtM N g
  rw [← hπ_eq, hπg, map_zero, evalNilp_eq_sum_multiCoeff] at hmk
  simp only [← map_pow, ← map_prod, ← pow_mul, RingHom.comp_apply, ← map_mul, ← map_sum] at hmk
  have hmem : (∑ e : Fin (h + 1) → Fin N,
      PowerSeries.C (φK (multiCoeff F (h + 1) g (fun i => (e i : ℕ)))) *
        (PowerSeries.X : PowerSeries K) ^ (∑ i : Fin (h + 1), (e i : ℕ) * wt i)) ∈
      maximalIdeal (PowerSeries K) ^ N := by
    have hmem0 := Ideal.Quotient.eq_zero_iff_mem.mp hmk.symm
    have hsum_eq : (∑ e : Fin (h + 1) → Fin N,
        PowerSeries.C (φK (multiCoeff F (h + 1) g (fun i => (e i : ℕ)))) *
          (PowerSeries.X : PowerSeries K) ^ (∑ i : Fin (h + 1), (e i : ℕ) * wt i)) =
        ∑ e : Fin (h + 1) → Fin N,
          PowerSeries.C (φK (multiCoeff F (h + 1) g (fun i => (e i : ℕ)))) *
            ∏ i : Fin (h + 1), (PowerSeries.X : PowerSeries K) ^ (wt i * (e i : ℕ)) :=
      Finset.sum_congr rfl fun e _ => congrArg (_ * ·)
        ((Finset.prod_pow_eq_pow_sum _ _ _).symm.trans
          (Finset.prod_congr rfl fun i _ => by rw [mul_comm]))
    rwa [hsum_eq]
  rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hmem
  have hcW := hmem W₀ (Nat.lt_succ_self W₀)
  simp only [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_boole] at hcW
  have he₀_N : ∀ i, e₀ i < N := fun i =>
    Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right _ (hwt_pos i)).trans
      (Finset.single_le_sum (f := fun j : Fin (h + 1) => e₀ j * wt j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
  let eF : Fin (h + 1) → Fin N := fun i => ⟨e₀ i, he₀_N i⟩
  rw [Finset.sum_eq_single eF] at hcW
  · simp only [eF, show (∑ i : Fin (h + 1), e₀ i * wt i) = W₀ from rfl, ↓reduceIte] at hcW
    exact he₀ (hφK_inj (hcW.trans (map_zero φK).symm))
  · intro e _ hne
    by_cases hmc : multiCoeff F (h + 1) g (fun i => (e i : ℕ)) = 0
    · simp [hmc]
    · have hne' : (fun i => (e i : ℕ)) ≠ e₀ := fun heq =>
        hne (funext fun i => Fin.ext (congrFun heq i))
      exact if_neg (Nat.ne_of_lt (hwt_min _ hmc hne'))
  · intro ha; exact (ha (Finset.mem_univ eF)).elim

/-- `IterPS F h` is a regular Noetherian ring for every field `F` and every `h : ℕ`. -/
theorem isRegularRing_iterPS (F : Type) [Field F]
    (hfr_quot : ∀ {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
      (a : A) (ha : a ∈ maximalIdeal A) [IsLocalRing (A ⧸ Ideal.span ({a} : Set A))],
      Module.finrank (ResidueField (A ⧸ Ideal.span ({a} : Set A)))
        (CotangentSpace (A ⧸ Ideal.span ({a} : Set A))) +
      Module.finrank (ResidueField A)
        (Submodule.span (ResidueField A) {(maximalIdeal A).toCotangent ⟨a, ha⟩}) =
      Module.finrank (ResidueField A) (CotangentSpace A))
    (hkd_le : ∀ {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
      ringKrullDim A ≤ ((Module.finrank (ResidueField A) (CotangentSpace A) : ℕ) : WithBot ℕ∞))
    (hqloc : ∀ {Q : Type} [CommRing Q] (I p : Ideal Q) [p.IsPrime] (hIp : I ≤ p),
      let pQ := Ideal.map (Ideal.Quotient.mk I) p
      have : pQ.IsPrime := p.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rwa [Ideal.mk_ker])
      (Localization.AtPrime p ⧸ Ideal.map (algebraMap Q (Localization.AtPrime p)) I) ≃+*
        Localization.AtPrime pQ)
    (h : ℕ) : IsRegularRing (IterPS F h) := by
  induction h with
  | zero => exact inferInstanceAs (IsRegularRing F)
  | succ h ih =>
    let A := IterPS F h
    let S := IterPS F (h + 1)
    have _ : IsRegularRing A := ih
    have _ : IsRegularRing (Polynomial A) := inferInstance
    rw [isRegularRing_iff]
    intro P hP
    by_cases hPbot : P = ⊥
    · -- `S_⊥` is a field, hence regular local of dimension 0!
      have hisf : IsField (Localization.AtPrime P) := by
        refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {z} hz => ?_⟩
        obtain ⟨a, s, hzs⟩ := IsLocalization.exists_mk'_eq P.primeCompl z
        rw [← hzs] at hz ⊢
        have ha0 : a ≠ 0 := fun h => hz (by rw [h, IsLocalization.mk'_zero])
        have haP : a ∈ P.primeCompl := fun hm => ha0 (Ideal.mem_bot.mp (hPbot ▸ hm))
        refine ⟨IsLocalization.mk' _ (s : S) ⟨a, haP⟩, ?_⟩
        exact (IsLocalization.mk'_mul _ a (s : S) s ⟨a, haP⟩).symm.trans
          ((IsLocalization.mk'_eq_iff_eq_mul.mpr (by rw [one_mul, mul_comm]; rfl)))
      let _ : Field (Localization.AtPrime P) := hisf.toField
      refine (IsRegularLocalRing.iff_finrank_cotangentSpace _).mpr ?_
      have hkd0 : ringKrullDim (Localization.AtPrime P) = 0 :=
        ringKrullDim_eq_zero_of_isField hisf
      have hm0 : maximalIdeal (Localization.AtPrime P) = ⊥ :=
        eq_bot_iff.mpr fun x hx => Classical.not_not.mp fun h0 =>
          let ⟨y, hy⟩ := hisf.mul_inv_cancel h0
          mem_nonunits_iff.mp hx ⟨⟨x, y, hy, mul_comm x y ▸ hy⟩, rfl⟩
      have hss : Subsingleton (CotangentSpace (Localization.AtPrime P)) := ⟨fun u v => by
        obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ u
        obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ v
        have hx0 := ((maximalIdeal _).toCotangent_eq_zero x).mpr
          (by rw [Ideal.mem_bot.mp (hm0.le x.2)]; exact Submodule.zero_mem _)
        have hy0 := ((maximalIdeal _).toCotangent_eq_zero y).mpr
          (by rw [Ideal.mem_bot.mp (hm0.le y.2)]; exact Submodule.zero_mem _)
        rw [hx0, hy0]⟩
      rw [hkd0, Module.finrank_zero_iff.mpr hss]; rfl
    · obtain ⟨g, hgP, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hPbot
      obtain ⟨τ, hτg⟩ := exists_shear_aut_map_residue_ne_zero h g hg0
      let Q : Ideal S := Ideal.map τ.toRingHom P
      have hQp : Q.IsPrime := P.map_isPrime_of_equiv τ
      have hePQ : Localization.AtPrime P ≃+* Localization.AtPrime Q :=
        IsLocalization.ringEquivOfRingEquiv (M := P.primeCompl) (T := Q.primeCompl)
          (Localization.AtPrime P) (Localization.AtPrime Q) τ
          (Submonoid.ext fun y => by
            rw [Submonoid.mem_map]
            refine ⟨?_, fun hy => ⟨τ.symm y, fun hm => hy ?_, τ.apply_symm_apply y⟩⟩
            · rintro ⟨x, hx, rfl⟩ hm
              obtain ⟨z, hz, hzx⟩ := (Ideal.mem_map_iff_of_surjective _ τ.surjective).mp hm
              exact hx (τ.injective hzx ▸ hz)
            · exact τ.apply_symm_apply y ▸ Ideal.mem_map_of_mem τ.toRingHom hm)
      suffices hregQ : IsRegularLocalRing (Localization.AtPrime Q) from
        @IsRegularLocalRing.of_ringEquiv _ _ hregQ _ _ hePQ.symm
      let τg : PowerSeries A := τ g
      obtain ⟨W, u, hdist, hu, heq⟩ :=
        PowerSeries.exists_isWeierstrassFactorization (g := τg) hτg
      let ι : Polynomial A →+* S := Polynomial.coeToPowerSeries.ringHom
      have hWQ : ι W ∈ Q := by
        obtain ⟨u₀, hu₀⟩ := hu
        let uInv : S := (↑u₀⁻¹ : PowerSeries A)
        have hfac : ι W = τ g * uInv := by
          have : (W : PowerSeries A) = τg * (↑u₀⁻¹ : PowerSeries A) := by
            rw [heq, ← hu₀, mul_assoc, u₀.mul_inv, mul_one]
          exact this
        rw [hfac]; exact Q.mul_mem_right uInv (Ideal.mem_map_of_mem τ.toRingHom hgP)
      have hW_ne : W ≠ 0 := hdist.monic.ne_zero
      have hιW_ne : ι W ≠ 0 := fun h0 => hτg (by
        change PowerSeries.map (residue A) τg = 0
        rw [heq, show (W : PowerSeries A) = 0 from h0, zero_mul, map_zero])
      let Q₀ : Ideal (Polynomial A) := Ideal.comap ι Q
      have hQ₀p : Q₀.IsPrime := hQp.comap ι
      have hWQ₀ : W ∈ Q₀ := hWQ
      let T₀ := Localization.AtPrime Q₀
      let T := Localization.AtPrime Q
      have _ : IsRegularLocalRing T₀ := isRegularRing_iff.mp inferInstance Q₀
      have _ : IsDomain T₀ := IsLocalization.isDomain_localization Q₀.primeCompl_le_nonZeroDivisors
      have _ : IsDomain T := IsLocalization.isDomain_localization Q.primeCompl_le_nonZeroDivisors
      let φ : T₀ →+* T := IsLocalization.lift (M := Q₀.primeCompl)
        (g := (algebraMap S T).comp ι)
        (fun s => IsLocalization.map_units T (⟨ι s.1, s.2⟩ : Q.primeCompl))
      have hlh : IsLocalHom φ := ⟨fun z hz => by
        obtain ⟨a, s, hzs⟩ := IsLocalization.exists_mk'_eq Q₀.primeCompl z
        rw [← hzs] at hz ⊢
        have ha : a ∈ Q₀.primeCompl := fun haQ => by
          have hφa : φ (algebraMap _ T₀ a) ∈ maximalIdeal T := by
            have : φ (algebraMap (Polynomial A) T₀ a) = algebraMap S T (ι a) :=
              IsLocalization.lift_eq _ a
            rw [this]
            exact (IsLocalization.AtPrime.to_map_mem_maximal_iff T Q _).mpr haQ
          have hmul : φ (IsLocalization.mk' T₀ a s) * φ (algebraMap _ T₀ (s : Polynomial A)) =
              φ (algebraMap _ T₀ a) := by rw [← map_mul, IsLocalization.mk'_spec]
          exact mem_nonunits_iff.mp hφa
            (hmul ▸ hz.mul ((IsLocalization.map_units T₀ s).map φ))
        exact IsUnit.of_mul_eq_one (IsLocalization.mk' T₀ (s : Polynomial A) ⟨a, ha⟩)
          ((IsLocalization.mk'_mul T₀ a (s : Polynomial A) s ⟨a, ha⟩).symm.trans
            (IsLocalization.mk'_eq_iff_eq_mul.mpr (by rw [one_mul, mul_comm]; rfl)))⟩
      let w : T₀ := algebraMap (Polynomial A) T₀ W
      have hw0 : w ≠ 0 := fun h0 =>
        hW_ne (IsLocalization.injective T₀ Q₀.primeCompl_le_nonZeroDivisors
          (h0.trans (map_zero _).symm))
      have hwm : w ∈ maximalIdeal T₀ :=
        (IsLocalization.AtPrime.to_map_mem_maximal_iff T₀ Q₀ W).mpr hWQ₀
      have hφw : φ w = algebraMap S T (ι W) := IsLocalization.lift_eq _ W
      have hφw0 : φ w ≠ 0 := fun h0 =>
        hιW_ne (IsLocalization.injective T Q.primeCompl_le_nonZeroDivisors
          ((hφw.symm.trans h0).trans (map_zero _).symm))
      -- Weierstrass quotient isomorphism `A[X] ⧸ (W) ≃+* S ⧸ (ι W)` localized at `Q₀/(W) ↔ Q/(ι W)`!
      let eW : (Polynomial A ⧸ Ideal.span ({W} : Set (Polynomial A))) ≃+*
          (S ⧸ Ideal.span ({ι W} : Set S)) :=
        hdist.algEquivQuotient.toRingEquiv
      let p0Q := Ideal.map (Ideal.Quotient.mk (Ideal.span ({W} : Set (Polynomial A)))) Q₀
      let p1Q := Ideal.map (Ideal.Quotient.mk (Ideal.span ({ι W} : Set S))) Q
      have _ : p0Q.IsPrime := Q₀.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]; exact hWQ₀)
      have _ : p1Q.IsPrime := Q.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]; exact hWQ)
      have heW_sub : p0Q.primeCompl.map eW.toMonoidHom = p1Q.primeCompl := Submonoid.ext fun y => by
        rw [Submonoid.mem_map]
        have hiff : ∀ q : Polynomial A ⧸ Ideal.span ({W} : Set (Polynomial A)),
            q ∈ p0Q ↔ eW q ∈ p1Q := fun q => by
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
          have heWp : eW (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (ι p) := rfl
          rw [heWp]
          refine ⟨fun h => ?_, fun h => ?_⟩
          · obtain ⟨p', hp', hpp'⟩ :=
              (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h
            have hmem : p ∈ Q₀ := by
              have := Q₀.add_mem hp' ((Ideal.span_singleton_le_iff_mem Q₀).mpr hWQ₀
                (Ideal.Quotient.eq.mp hpp'.symm))
              rwa [add_sub_cancel] at this
            exact Ideal.mem_map_of_mem _ hmem
          · obtain ⟨s, hs, hsp⟩ :=
              (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h
            have hmem : ι p ∈ Q := by
              have := Q.add_mem hs ((Ideal.span_singleton_le_iff_mem Q).mpr hWQ
                (Ideal.Quotient.eq.mp hsp.symm))
              rwa [add_sub_cancel] at this
            exact Ideal.mem_map_of_mem _ hmem
        constructor
        · rintro ⟨q, hq, rfl⟩ hm; exact hq ((hiff q).mpr hm)
        · intro hy; refine ⟨eW.symm y, fun hq => hy ?_, eW.apply_symm_apply y⟩
          have := (hiff (eW.symm y)).mp hq; rwa [eW.apply_symm_apply] at this
      let eLoc : Localization.AtPrime p0Q ≃+* Localization.AtPrime p1Q :=
        IsLocalization.ringEquivOfRingEquiv (M := p0Q.primeCompl) (T := p1Q.primeCompl)
          (Localization.AtPrime p0Q) (Localization.AtPrime p1Q) eW heW_sub
      have hsp0 : Ideal.map (algebraMap (Polynomial A) T₀) (Ideal.span ({W} : Set (Polynomial A))) =
          Ideal.span ({w} : Set T₀) := by rw [Ideal.map_span, Set.image_singleton]
      have hsp1 : Ideal.map (algebraMap S T) (Ideal.span ({ι W} : Set S)) =
          Ideal.span ({φ w} : Set T) := by rw [Ideal.map_span, Set.image_singleton, hφw]
      let e0 := (Ideal.quotEquivOfEq hsp0.symm).trans
        (hqloc (Ideal.span ({W} : Set (Polynomial A))) Q₀
          ((Ideal.span_singleton_le_iff_mem Q₀).mpr hWQ₀))
      let e1 := (Ideal.quotEquivOfEq hsp1.symm).trans
        (hqloc (Ideal.span ({ι W} : Set S)) Q
          ((Ideal.span_singleton_le_iff_mem Q).mpr hWQ))
      let eTot := (e0.trans eLoc).trans e1.symm
      have _ : Nontrivial (T₀ ⧸ Ideal.span ({w} : Set T₀)) :=
        Ideal.Quotient.nontrivial_iff.mpr fun htop =>
          (maximalIdeal.isMaximal T₀).ne_top
            (top_unique (htop ▸ (Ideal.span_singleton_le_iff_mem _).mpr hwm))
      have _ : Nontrivial (T ⧸ Ideal.span ({φ w} : Set T)) :=
        Ideal.Quotient.nontrivial_iff.mpr fun htop =>
          (maximalIdeal.isMaximal T).ne_top
            (top_unique (htop ▸ (Ideal.span_singleton_le_iff_mem _).mpr
              (mem_nonunits_iff.mpr fun hu => mem_nonunits_iff.mp hwm (hlh.map_nonunit w hu))))
      let _ : IsLocalRing (T₀ ⧸ Ideal.span ({w} : Set T₀)) :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
      let _ : IsLocalRing (T ⧸ Ideal.span ({φ w} : Set T)) :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
      exact isRegularLocalRing_of_quot_equiv hfr_quot hkd_le φ hlh w hw0 hwm hφw0 eTot

/-! ### C1.5: Cohen structure isomorphism `IterPS F h ≃+* R̂` for equicharacteristic-0 regular `R` -/

lemma ringKrullDim_iterPS (F : Type) [Field F]
    (hkd_card : ∀ {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
      (T : Finset A), (T : Set A) ⊆ maximalIdeal A →
      ringKrullDim A ≤ ringKrullDim (A ⧸ Ideal.span (T : Set A)) + (T.card : WithBot ℕ∞))
    (h : ℕ) : ringKrullDim (IterPS F h) = (h : WithBot ℕ∞) := by
  classical
  refine le_antisymm ?_ ?_
  · let T : Finset (IterPS F h) := Finset.univ.image (varPS F h)
    have hspan : Ideal.span (T : Set (IterPS F h)) = maximalIdeal (IterPS F h) := by
      rw [maximalIdeal_iterPS_eq_span]; congr 1; ext z; simp [T]
    have h1 := hkd_card T (fun x hx => hspan ▸ Ideal.subset_span hx)
    have h0 : ringKrullDim (IterPS F h ⧸ maximalIdeal (IterPS F h)) = 0 :=
      ringKrullDim_eq_zero_of_isField
        ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp (maximalIdeal.isMaximal _))
    rw [hspan, h0, zero_add] at h1
    have hc : T.card ≤ h := Finset.card_image_le.trans (by simp)
    exact h1.trans (WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr hc))
  · induction h with
    | zero =>
      change (0 : WithBot ℕ∞) ≤ ringKrullDim F
      rw [ringKrullDim_eq_zero_of_field]
    | succ m ihm =>
      let Xm : PowerSeries (IterPS F m) := PowerSeries.X
      have hX : Xm ∈ maximalIdeal (PowerSeries (IterPS F m)) := by
        rw [mem_maximalIdeal_powerSeries]; simp [Xm]
      have hX0 : Xm ≠ 0 := PowerSeries.X_ne_zero
      have hdrop := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hX0) hX
      have heqQ : (PowerSeries (IterPS F m) ⧸ Ideal.span ({Xm} : Set _)) ≃+* IterPS F m := by
        have hker : RingHom.ker (PowerSeries.constantCoeff (R := IterPS F m)) =
            Ideal.span ({Xm} : Set _) := by
          ext f; simp [Xm, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
        exact (Ideal.quotEquivOfEq hker.symm).trans
          (RingHom.quotientKerEquivOfSurjective fun a =>
            ⟨PowerSeries.C a, PowerSeries.constantCoeff_C a⟩)
      change ((m + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (PowerSeries (IterPS F m))
      rw [← hdrop, ringKrullDim_eq_of_ringEquiv heqQ]
      exact (add_le_add_left ihm 1).trans (by norm_cast)

/-- Equicharacteristic-0 Cohen structure theorem for regular local rings: if `R` is a regular local
`ℚ`-algebra, then `AdicCompletion (maximalIdeal R) R` is isomorphic to `IterPS (ResidueField R) h`
where `h = finrank (ResidueField R) (CotangentSpace R)`. -/
noncomputable def adicCompletionEquivIterPS (R : Type) [CommRing R] [IsRegularLocalRing R]
    [Algebra ℚ R] [Algebra.EssFiniteType ℚ R]
    (hkd_card : ∀ {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
      (T : Finset A), (T : Set A) ⊆ maximalIdeal A →
      ringKrullDim A ≤ ringKrullDim (A ⧸ Ideal.span (T : Set A)) + (T.card : WithBot ℕ∞)) :
    IterPS (ResidueField R) (Module.finrank (ResidueField R) (CotangentSpace R)) ≃+*
      AdicCompletion (maximalIdeal R) R := by
  classical
  let m := maximalIdeal R
  let F := ResidueField R
  let h := Module.finrank F (CotangentSpace R)
  let Rhat := AdicCompletion m R
  let _ : Algebra ℚ (R ⧸ m) := Ideal.Quotient.algebra ℚ
  let _ : Algebra ℚ F := Ideal.Quotient.algebra ℚ
  have _ : IsScalarTower ℚ R F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : Algebra.EssFiniteType ℚ F :=
    Algebra.EssFiniteType.of_surjective (IsScalarTower.toAlgHom ℚ R F) Ideal.Quotient.mk_surjective
  have _ : Algebra.FormallySmooth ℚ F := Algebra.FormallySmooth.of_perfectField
  -- Step 1: Coherent coefficient-field lifts `σ_n : F →ₐ[ℚ] R ⧸ m^n`!
  have hstep : ∀ (n : ℕ) (g : F →ₐ[ℚ] R ⧸ m ^ (n + 1)),
      ∃ g' : F →ₐ[ℚ] R ⧸ m ^ (n + 2),
        (Ideal.Quotient.factorₐ ℚ (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))).comp g' = g := by
    intro n g
    let fac : (R ⧸ m ^ (n + 2)) →ₐ[ℚ] (R ⧸ m ^ (n + 1)) :=
      Ideal.Quotient.factorₐ ℚ (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))
    let K : Ideal (R ⧸ m ^ (n + 2)) := RingHom.ker fac.toRingHom
    have hKnil : IsNilpotent K := ⟨2, eq_bot_iff.mpr (fun z hz => by
      rw [pow_two] at hz
      refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) (fun a b ha hb => by
        rw [Ideal.mem_bot] at ha hb ⊢; rw [ha, hb, add_zero])
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
      have hx : x ∈ m ^ (n + 1) := Ideal.Quotient.eq_zero_iff_mem.mp ha
      have hy : y ∈ m ^ (n + 1) := Ideal.Quotient.eq_zero_iff_mem.mp hb
      rw [Ideal.mem_bot, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_le_pow_right (show n + 2 ≤ (n + 1) + (n + 1) by omega)
        (pow_add m (n + 1) (n + 1) ▸ Ideal.mul_mem_mul hx hy))⟩
    let eK : ((R ⧸ m ^ (n + 2)) ⧸ K) ≃ₐ[ℚ] (R ⧸ m ^ (n + 1)) :=
      Ideal.quotientKerAlgEquivOfSurjective (f := fac)
        (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))))
    obtain ⟨g', hg'⟩ := Algebra.FormallySmooth.exists_lift K hKnil (eK.symm.toAlgHom.comp g)
    refine ⟨g', AlgHom.ext fun c => ?_⟩
    have h1 := congrArg eK (AlgHom.congr_fun hg' c)
    change fac (g' c) = eK (eK.symm (g c)) at h1
    rw [eK.apply_symm_apply] at h1
    exact h1
  let σ0 : F →ₐ[ℚ] R ⧸ m ^ 1 := (Ideal.quotientEquivAlgOfEq ℚ (pow_one m).symm).toAlgHom
  let σPos : ∀ k : ℕ, F →ₐ[ℚ] R ⧸ m ^ (k + 1) :=
    Nat.rec σ0 (fun k gk => (hstep k gk).choose)
  have hσPos_succ : ∀ k : ℕ,
      (Ideal.Quotient.factorₐ ℚ (Ideal.pow_le_pow_right (Nat.le_succ (k + 1)))).comp
        (σPos (k + 1)) = σPos k := fun k => (hstep k (σPos k)).choose_spec
  have hss0 : Subsingleton (R ⧸ m ^ 0) :=
    Ideal.Quotient.subsingleton_iff.mpr (by rw [pow_zero, Ideal.one_eq_top])
  let σSeq : ∀ n : ℕ, F →ₐ[ℚ] R ⧸ m ^ n
    | 0 =>
      { toFun := fun _ => 0
        map_one' := hss0.elim _ _
        map_mul' := fun _ _ => hss0.elim _ _
        map_zero' := rfl
        map_add' := fun _ _ => hss0.elim _ _
        commutes' := fun _ => hss0.elim _ _ }
    | k + 1 => σPos k
  have hσ_compat : ∀ {a b : ℕ} (hle : a ≤ b),
      (Ideal.Quotient.factorₐ ℚ (Ideal.pow_le_pow_right hle)).comp (σSeq b) = σSeq a := by
    intro a b hle
    rcases a with _ | a
    · ext c; exact hss0.elim _ _
    · obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - (a + 1), (Nat.add_sub_cancel' hle).symm⟩
      induction d with
      | zero =>
        ext c; simp only [σSeq, Nat.add_zero, AlgHom.comp_apply]
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (σPos a c)
        rw [← hr]; rfl
      | succ d ihd =>
        ext c
        have hi := AlgHom.congr_fun (ihd (by omega)) c
        have hstep_fac : ∀ (u v : ℕ) (huv : u = v + 1) (hu : v + 1 ≤ u + 1),
            Ideal.Quotient.factor (Ideal.pow_le_pow_right hu) (σSeq (u + 1) c) =
              σSeq (v + 1) c := by
          intro u v huv _; subst huv
          exact AlgHom.congr_fun (hσPos_succ v) c
        have hfac : ∀ {u v w : ℕ} (h1 : u ≤ v) (h2 : v ≤ w) (q : R ⧸ m ^ w),
            Ideal.Quotient.factor (Ideal.pow_le_pow_right (h1.trans h2)) q =
              Ideal.Quotient.factor (Ideal.pow_le_pow_right h1)
                (Ideal.Quotient.factor (Ideal.pow_le_pow_right h2) q) := by
          intro u v w _ _ q; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q; rfl
        have hseq_eq : ∀ {u v : ℕ} (huv : u = v) (h1 : v ≤ u),
            Ideal.Quotient.factor (Ideal.pow_le_pow_right h1) (σSeq u c) = σSeq v c := by
          intro u v huv _; subst huv
          obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (σSeq u c); rw [← hr]; rfl
        change Ideal.Quotient.factor (Ideal.pow_le_pow_right hle) (σSeq ((a + 1 + d) + 1) c) =
          σPos a c
        rw [hfac (show a + 1 ≤ (a + d) + 1 by omega)
              (show (a + d) + 1 ≤ (a + 1 + d) + 1 by omega),
            hstep_fac (a + 1 + d) (a + d) (by omega) (by omega),
            hfac (show a + 1 ≤ a + 1 + d by omega) (show a + 1 + d ≤ (a + d) + 1 by omega),
            hseq_eq (show (a + d) + 1 = a + 1 + d by omega) (by omega)]
        exact hi
  let σ : F →+* Rhat := (AdicCompletion.liftAlgHom m σSeq (fun hle => hσ_compat hle)).toRingHom
  have hσ_res : ∀ c : F, AdicCompletion.evalₐ m 1 (σ c) = σ0 c := fun c =>
    AdicCompletion.evalₐ_liftAlgHom m σSeq (fun hle => hσ_compat hle) 1 c
  -- Step 2: Choose `h` generators `t : Fin h → m` of `m`, build `Φ : IterPS F h →+* Rhat`!
  let bC := Module.finBasis F (CotangentSpace R)
  choose t ht using fun i : Fin h => Ideal.toCotangent_surjective m (bC i)
  have ht_span : Ideal.span (Set.range fun i : Fin h => (t i : R)) = m := by
    let N : Ideal R := Ideal.span (Set.range fun i : Fin h => (t i : R))
    refine le_antisymm (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (t i).2))
      (Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian m)
        (maximalIdeal_le_jacobson _) fun x hx => ?_)
    choose cr hcr using fun i : Fin h =>
      Ideal.Quotient.mk_surjective (bC.repr (m.toCotangent ⟨x, hx⟩) i)
    let y : m := ∑ i : Fin h, cr i • t i
    have hyN : (y : R) ∈ N := by
      change (↑(∑ i, cr i • t i) : R) ∈ N; rw [AddSubmonoidClass.coe_finsetSum]
      exact Submodule.sum_mem N fun i _ => N.mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩)
    have hdiff : x - (y : R) ∈ m ^ 2 := (m.toCotangent_eq_zero (⟨x, hx⟩ - y)).mp (by
      rw [map_sub, sub_eq_zero, ← bC.sum_repr (m.toCotangent ⟨x, hx⟩), map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← ht i, ← hcr i]; rfl)
    rw [show x = (y : R) + (x - (y : R)) by ring]
    exact Submodule.add_mem_sup hyN (by rwa [smul_eq_mul, ← pow_two])
  let yHat : Fin h → Rhat := fun i => algebraMap R Rhat (t i : R)
  have hyHat : ∀ i, yHat i ∈ maximalIdeal Rhat := fun i => by
    rw [AdicCompletion.maximalIdeal_eq_map]; exact Ideal.mem_map_of_mem _ (t i).2
  let Φ : IterPS F h →+* Rhat := evalComplete F (maximalIdeal Rhat) σ h yHat hyHat
  -- Step 3: `Φ` is surjective!
  have hΦ_surj : Function.Surjective Φ := by
    let Mhat := maximalIdeal Rhat
    have hhomog : ∀ (d : ℕ) {z : Rhat}, z ∈ Mhat ^ d →
        ∃ p : IterPS F h, p ∈ maximalIdeal (IterPS F h) ^ d ∧ z - Φ p ∈ Mhat ^ (d + 1) := by
      have hM_eq : Mhat = Ideal.span (Set.range yHat) := by
        have h1 : Mhat = Ideal.map (algebraMap R Rhat) m := AdicCompletion.maximalIdeal_eq_map
        have h2 : Ideal.map (algebraMap R Rhat) m =
            Ideal.map (algebraMap R Rhat) (Ideal.span (Set.range fun i : Fin h => (t i : R))) :=
          congrArg (Ideal.map (algebraMap R Rhat)) ht_span.symm
        rw [h1, h2, Ideal.map_span]
        congr 1; ext z; simp [yHat]
      have hbase : ∀ z : Rhat, ∃ c : F, z - σ c ∈ Mhat := fun z => by
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ m 1 z)
        refine ⟨residue R r, ?_⟩
        refine (AdicCompletion.mem_maximalIdeal_iff_eval_one_eq_zero _).mpr ?_
        have hev : AdicCompletion.evalₐ m 1 (z - σ (residue R r)) = 0 := by
          rw [map_sub, ← hr, hσ_res]
          have : σ0 (residue R r) = Ideal.Quotient.mk (m ^ 1) r := rfl
          rw [this, sub_self]
        have hfe := AdicCompletion.factor_evalₐ_eq_eval (I := m) (z - σ (residue R r))
          (show m ^ 1 ≤ m ^ 1 • (⊤ : Submodule R R) by rw [smul_eq_mul, Ideal.mul_top])
        rw [hev, map_zero] at hfe
        exact hfe.symm
      intro d
      induction d with
      | zero =>
        intro z _
        obtain ⟨c, hc⟩ := hbase z
        refine ⟨constPS F h c, by simp, ?_⟩
        rw [zero_add, pow_one, show Φ (constPS F h c) = σ c from evalComplete_constPS _ _ _ _ _ c]
        exact hc
      | succ d ihd =>
        intro z hz
        rw [pow_succ'] at hz
        refine Submodule.mul_induction_on hz ?_ ?_
        · intro a ha b hb
          rw [hM_eq] at ha
          refine Submodule.span_induction (hx := ha)
            (p := fun a _ => ∃ p ∈ maximalIdeal (IterPS F h) ^ (d + 1),
              a * b - Φ p ∈ Mhat ^ (d + 2))
            (by
              rintro _ ⟨i, rfl⟩
              obtain ⟨q, hq, hbq⟩ := ihd hb
              refine ⟨varPS F h i * q, by
                rw [pow_succ']
                exact Submodule.mul_mem_mul (varPS_mem_maximalIdeal F h i) hq, ?_⟩
              have hvi : Φ (varPS F h i) = yHat i := evalComplete_varPS _ _ _ _ _ i
              rw [map_mul, hvi, ← mul_sub, pow_succ']
              exact Submodule.mul_mem_mul (hyHat i) hbq)
            (by exact ⟨0, Submodule.zero_mem _, by
              rw [zero_mul, map_zero, sub_zero]; exact Submodule.zero_mem _⟩)
            (fun u v _ _ ⟨pu, hpu, hu⟩ ⟨pv, hpv, hv⟩ =>
              ⟨pu + pv, Submodule.add_mem _ hpu hpv, by
                rw [add_mul, map_add, show u * b + v * b - (Φ pu + Φ pv) =
                  (u * b - Φ pu) + (v * b - Φ pv) by ring]
                exact Submodule.add_mem _ hu hv⟩)
            (fun s u _ ⟨pu, hpu, hu⟩ => by
              obtain ⟨c, hc⟩ := hbase s
              refine ⟨constPS F h c * pu, Ideal.mul_mem_left _ _ hpu, ?_⟩
              have hsc : Φ (constPS F h c) = σ c := evalComplete_constPS _ _ _ _ _ c
              have hΦpu : Φ pu ∈ Mhat ^ (d + 1) := by
                have hΦm : ∀ w ∈ maximalIdeal (IterPS F h), Φ w ∈ Mhat := fun _ hw =>
                  evalComplete_mem_maximalIdeal Mhat σ h yHat hyHat hw
                have hΦpow : ∀ (k : ℕ) {w : IterPS F h}, w ∈ maximalIdeal (IterPS F h) ^ k →
                    Φ w ∈ Mhat ^ k := by
                  intro k; induction k with
                  | zero => intros; simp
                  | succ k ihk =>
                    intro w hw; rw [pow_succ'] at hw ⊢
                    exact Submodule.mul_induction_on hw
                      (fun x hx y hy => by rw [map_mul]; exact Submodule.mul_mem_mul (hΦm x hx) (ihk hy))
                      (fun x y hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
                exact hΦpow (d + 1) hpu
              have hdecomp : (s • u) * b - Φ (constPS F h c * pu) =
                  s * (u * b - Φ pu) + (s - σ c) * Φ pu := by
                rw [smul_eq_mul, map_mul, hsc]; ring
              rw [hdecomp]
              refine Submodule.add_mem _ ((Mhat ^ (d + 2)).mul_mem_left s hu) ?_
              rw [pow_succ']; exact Submodule.mul_mem_mul hc hΦpu)
        · intro u v ⟨pu, hpu, hu⟩ ⟨pv, hpv, hv⟩
          exact ⟨pu + pv, Submodule.add_mem _ hpu hpv, by
            rw [map_add, show u + v - (Φ pu + Φ pv) = (u - Φ pu) + (v - Φ pv) by ring]
            exact Submodule.add_mem _ hu hv⟩
    intro z
    -- Build sequence `p_n ∈ (max IterPS)^n` with `z - Φ (∑_{k<n} p_k) ∈ Mhat^n`!
    let step : ∀ n : ℕ, {s : IterPS F h // z - Φ s ∈ Mhat ^ n} :=
      Nat.rec ⟨0, by simp⟩ fun n ⟨s, hs⟩ =>
        let ch := hhomog n hs
        ⟨s + ch.choose, by
          have h1 := ch.choose_spec.2
          rwa [map_add, show z - (Φ s + Φ ch.choose) = (z - Φ s) - Φ ch.choose by ring]⟩
    have hstep_diff : ∀ n : ℕ, (step n).1 - (step (n + 1)).1 ∈
        maximalIdeal (IterPS F h) ^ n := fun n => by
      have hp : (hhomog n (step n).2).choose ∈ maximalIdeal (IterPS F h) ^ n :=
        (hhomog n (step n).2).choose_spec.1
      change (step n).1 - ((step n).1 + (hhomog n (step n).2).choose) ∈ _
      rw [sub_add_cancel_left]; exact Submodule.neg_mem _ hp
    have hcau : ∀ {a b : ℕ}, a ≤ b → (step a).1 ≡ (step b).1
        [SMOD (maximalIdeal (IterPS F h) ^ a • (⊤ : Submodule (IterPS F h) (IterPS F h)))] := by
      intro a b hab
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, (Nat.add_sub_cancel' hab).symm⟩
      induction d with
      | zero => rw [Nat.add_zero, sub_self]; exact Submodule.zero_mem _
      | succ d ihd =>
        rw [show a + (d + 1) = a + d + 1 by omega,
          show (step a).1 - (step (a + d + 1)).1 =
            ((step a).1 - (step (a + d)).1) + ((step (a + d)).1 - (step (a + d + 1)).1) by ring]
        exact Submodule.add_mem _ (ihd (by omega))
          (Ideal.pow_le_pow_right (by omega) (hstep_diff (a + d)))
    obtain ⟨p, hp⟩ := IsPrecomplete.prec (instIsAdicCompleteIterPS F h).toIsPrecomplete
      (f := fun n => (step n).1) (fun hab => hcau hab)
    refine ⟨p, eq_comm.mp (sub_eq_zero.mp ?_)⟩
    have hΦm : ∀ w ∈ maximalIdeal (IterPS F h), Φ w ∈ Mhat := fun _ hw =>
      evalComplete_mem_maximalIdeal Mhat σ h yHat hyHat hw
    have hΦpow : ∀ (k : ℕ) {w : IterPS F h}, w ∈ maximalIdeal (IterPS F h) ^ k →
        Φ w ∈ Mhat ^ k := by
      intro k; induction k with
      | zero => intros; simp
      | succ k ihk =>
        intro w hw; rw [pow_succ'] at hw ⊢
        exact Submodule.mul_induction_on hw
          (fun x hx y hy => by rw [map_mul]; exact Submodule.mul_mem_mul (hΦm x hx) (ihk hy))
          (fun x y hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
    have hH : IsHausdorff Mhat Rhat := by
      have h1 : Mhat = Ideal.map (algebraMap R Rhat) m := AdicCompletion.maximalIdeal_eq_map
      rw [h1]; exact (IsHausdorff.map_algebraMap_iff (I := m) (S := Rhat) (M := Rhat)).mpr
        inferInstance
    refine hH.haus' (z - Φ p) fun n => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    have hpn : (step n).1 - p ∈ maximalIdeal (IterPS F h) ^ n := by
      have := hp n; rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
    rw [show z - Φ p = (z - Φ (step n).1) + Φ ((step n).1 - p) by rw [map_sub]; ring]
    exact Submodule.add_mem _ (step n).2 (hΦpow n hpn)
  -- Step 4: `Φ` is injective by flat going-down (`h = dim R ≤ dim Rhat ≤ dim (IterPS F h) = h`)!
  have hdim_ge : (h : WithBot ℕ∞) ≤ ringKrullDim Rhat := by
    have hflat : Module.Flat R Rhat := AdicCompletion.flat_of_isNoetherian m
    have hgd : Algebra.HasGoingDown R Rhat := Algebra.HasGoingDown.of_flat
    have hM_over : (maximalIdeal Rhat).LiesOver m := ⟨by
      symm; refine le_antisymm (fun r hr => ?_) (fun r hr => ?_)
      · by_contra hnr
        have hu : IsUnit (algebraMap R Rhat r) :=
          (notMem_maximalIdeal.mp hnr).map (algebraMap R Rhat)
        exact (maximalIdeal.isMaximal Rhat).ne_top (Ideal.eq_top_of_isUnit_mem _ hr hu)
      · change algebraMap R Rhat r ∈ maximalIdeal Rhat
        rw [AdicCompletion.maximalIdeal_eq_map]; exact Ideal.mem_map_of_mem _ hr⟩
    have hlift_down : ∀ (k : ℕ) (c : Fin (k + 1) → PrimeSpectrum R),
        (∀ i : Fin k, (c i.castSucc).asIdeal < (c i.succ).asIdeal) →
        ∀ (Q : PrimeSpectrum Rhat), Q.asIdeal.LiesOver (c (Fin.last k)).asIdeal →
        ∃ d : Fin (k + 1) → PrimeSpectrum Rhat, d (Fin.last k) = Q ∧
          (∀ i : Fin k, (d i.castSucc).asIdeal < (d i.succ).asIdeal) := by
      intro k
      induction k with
      | zero => intro _ _ Q _; exact ⟨fun _ => Q, rfl, fun i => Fin.elim0 i⟩
      | succ k ihk =>
        intro c hc Q hQ
        have _ : Q.asIdeal.IsPrime := Q.isPrime
        have _ : (c (Fin.last k).castSucc).asIdeal.IsPrime := (c _).isPrime
        have _ : (c (Fin.last k).succ).asIdeal.IsPrime := (c _).isPrime
        have _ : Q.asIdeal.LiesOver (c (Fin.last k).succ).asIdeal := by rwa [Fin.succ_last]
        obtain ⟨Q', hQ'lt, hQ'p, hQ'o⟩ :=
          Ideal.exists_ideal_lt_liesOver_of_lt Q.asIdeal (hc (Fin.last k))
        obtain ⟨d₀, hd₀l, hd₀⟩ :=
          ihk (fun j => c j.castSucc) (fun j => hc j.castSucc) ⟨Q', hQ'p⟩ hQ'o
        refine ⟨Fin.snoc d₀ Q, by simp, fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
        · simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hd₀l]; exact hQ'lt
        · simp only [Fin.snoc_castSucc, ← Fin.castSucc_succ]; exact hd₀ j
    have hR_le : ringKrullDim R ≤ ringKrullDim Rhat :=
      iSup_le fun s : LTSeries (PrimeSpectrum R) => by
        let Qmax : PrimeSpectrum Rhat := ⟨maximalIdeal Rhat, (maximalIdeal.isMaximal Rhat).isPrime⟩
        by_cases hlast : (s (Fin.last s.length)).asIdeal = m
        · have ho : Qmax.asIdeal.LiesOver (s (Fin.last s.length)).asIdeal := by
            rw [hlast]; exact hM_over
          obtain ⟨d, _, hd⟩ := hlift_down s.length s s.step Qmax ho
          exact le_iSup (fun u : LTSeries (PrimeSpectrum Rhat) => (u.length : WithBot ℕ∞))
            ⟨s.length, d, hd⟩
        · have hlt_m : (s (Fin.last s.length)).asIdeal < m :=
            lt_of_le_of_ne (le_maximalIdeal (s _).isPrime.ne_top) hlast
          let c' : Fin (s.length + 2) → PrimeSpectrum R :=
            Fin.snoc s ⟨m, (maximalIdeal.isMaximal R).isPrime⟩
          have hc' : ∀ i : Fin (s.length + 1), (c' i.castSucc).asIdeal < (c' i.succ).asIdeal :=
            fun i => Fin.lastCases
              (by simp only [c', Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]; exact hlt_m)
              (fun j => by simp only [c', Fin.snoc_castSucc, ← Fin.castSucc_succ]; exact s.step j) i
          have ho : Qmax.asIdeal.LiesOver (c' (Fin.last (s.length + 1))).asIdeal := by
            simp only [c', Fin.snoc_last]; exact hM_over
          obtain ⟨d, _, hd⟩ := hlift_down (s.length + 1) c' hc' Qmax ho
          exact (show (s.length : WithBot ℕ∞) ≤ ((s.length + 1 : ℕ) : WithBot ℕ∞) by
            exact_mod_cast Nat.le_succ _).trans
            (le_iSup (fun u : LTSeries (PrimeSpectrum Rhat) => (u.length : WithBot ℕ∞))
              ⟨s.length + 1, d, hd⟩)
    rwa [← (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance] at hR_le
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    by_contra hg0
    have hgK : g ∈ RingHom.ker Φ := hg
    let eQ : (IterPS F h ⧸ RingHom.ker Φ) ≃+* Rhat := RingHom.quotientKerEquivOfSurjective hΦ_surj
    have hdrop : ringKrullDim Rhat + 1 ≤ (h : WithBot ℕ∞) := by
      rw [← ringKrullDim_eq_of_ringEquiv eQ, ← ringKrullDim_iterPS F hkd_card h]
      exact (add_le_add_left (ringKrullDim_le_of_surjective _
        (Ideal.Quotient.factor_surjective ((Ideal.span_singleton_le_iff_mem _).mpr hgK))) 1).trans
        (ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hg0))
    have : h + 1 ≤ h := by
      exact_mod_cast (add_le_add_left hdim_ge 1).trans hdrop
    omega
  exact RingEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩

end Mo124209SecC1

namespace Mo124209SecC2

open IsLocalRing

open OMA.S_mo_124209

structure RingDeriv (S : Type*) [CommRing S] where
  toFun : S → S
  map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_mul' : ∀ x y, toFun (x * y) = x * toFun y + y * toFun x

/-! ### C2.1: Continuous extension of derivations to `AdicCompletion` and `Polynomial` -/

lemma RingDeriv.map_mem_pow {S : Type*} [CommRing S] (D : RingDeriv S) (I : Ideal S) :
    ∀ (n : ℕ) {x : S}, x ∈ I ^ (n + 1) → D.toFun x ∈ I ^ n
  | 0, _, _ => by simp
  | n + 1, x, hx => by
    rw [pow_succ'] at hx
    refine Submodule.mul_induction_on hx
      (fun a ha b hb => by
        rw [D.map_mul']
        refine Submodule.add_mem _ ?_
          (Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (by omega) hb))
        rw [pow_succ']
        exact Submodule.mul_mem_mul ha (D.map_mem_pow I n hb))
      (fun a b ha hb => by rw [D.map_add']; exact Submodule.add_mem _ ha hb)

lemma RingDeriv.map_sub' {S : Type*} [CommRing S] (D : RingDeriv S) (x y : S) :
    D.toFun (x - y) = D.toFun x - D.toFun y := by
  have h := D.map_add' (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- Extend any derivation `D : RingDeriv R` continuously to `AdicCompletion I R`. -/
noncomputable def RingDeriv.adicCompletion {R : Type*} [CommRing R] (I : Ideal R)
    (D : RingDeriv R) : RingDeriv (AdicCompletion I R) := by
  let step : ∀ (n : ℕ), AdicCompletion I R → R ⧸ I ^ n := fun n z =>
    Quotient.liftOn' (AdicCompletion.evalₐ I (n + 1) z)
      (fun r => Ideal.Quotient.mk (I ^ n) (D.toFun r))
      (fun a b hab => Ideal.Quotient.eq.mpr (by
        have hsub : a - b ∈ I ^ (n + 1) := Ideal.Quotient.eq.mp (Quotient.eq''.mpr hab)
        rw [← D.map_sub']; exact D.map_mem_pow I n hsub))
  have hstep_mk : ∀ (n : ℕ) (z : AdicCompletion I R) (r : R),
      AdicCompletion.evalₐ I (n + 1) z = Ideal.Quotient.mk (I ^ (n + 1)) r →
      step n z = Ideal.Quotient.mk (I ^ n) (D.toFun r) := fun n z r hr => by
    change Quotient.liftOn' (AdicCompletion.evalₐ I (n + 1) z) _ _ = _
    rw [hr]; rfl
  have hfac_eval : ∀ {a b : ℕ} (hab : a ≤ b) (z : AdicCompletion I R),
      Ideal.Quotient.factorPow I hab (AdicCompletion.evalₐ I b z) =
        AdicCompletion.evalₐ I a z := fun {a b} hab z => by
    have htr := z.2 hab
    obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (z.1 b)
    have hzb : AdicCompletion.evalₐ I b z = Ideal.Quotient.mk (I ^ b) r := by
      change (Ideal.quotientEquivAlgOfEq R (by rw [smul_eq_mul, Ideal.mul_top])) (z.1 b) = _
      rw [← hr]; rfl
    have hza : AdicCompletion.evalₐ I a z = Ideal.Quotient.mk (I ^ a) r := by
      change (Ideal.quotientEquivAlgOfEq R (by rw [smul_eq_mul, Ideal.mul_top])) (z.1 a) = _
      rw [← htr, ← hr]; rfl
    rw [hzb, hza]; rfl
  have hcompat : ∀ (z : AdicCompletion I R) {a b : ℕ} (hab : a ≤ b),
      Ideal.Quotient.factorPow I hab (step b z) = step a z := fun z a b hab => by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (b + 1) z)
    have hra : AdicCompletion.evalₐ I (a + 1) z = Ideal.Quotient.mk (I ^ (a + 1)) r := by
      rw [← hfac_eval (show a + 1 ≤ b + 1 by omega) z, ← hr]; rfl
    rw [hstep_mk b z r hr.symm, hstep_mk a z r hra]; rfl
  let f : AdicCompletion I R → AdicCompletion I R := fun z =>
    ⟨fun n => Submodule.factor (le_of_eq (Ideal.mul_top (I ^ n)).symm) (step n z),
     fun {a b} hab => by
       have hc := hcompat z hab
       obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (step b z)
       change AdicCompletion.transitionMap I R hab (Submodule.factor _ (step b z)) =
         Submodule.factor _ (step a z)
       rw [← hr] at hc ⊢; rw [← hc]; rfl⟩
  have heval_f : ∀ (n : ℕ) (z : AdicCompletion I R),
      AdicCompletion.evalₐ I n (f z) = step n z := fun n z => by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (step n z)
    have h1 : AdicCompletion.evalₐ I n (f z) =
      (Ideal.quotientEquivAlgOfEq R (Ideal.mul_top (I ^ n)))
        (Submodule.factor (le_of_eq (Ideal.mul_top (I ^ n)).symm) (step n z)) := rfl
    rw [h1, ← hr]; rfl
  refine ⟨f, fun x y => AdicCompletion.ext_evalₐ fun n => ?_,
             fun x y => AdicCompletion.ext_evalₐ fun n => ?_⟩
  · obtain ⟨rx, hrx⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (n + 1) x)
    obtain ⟨ry, hry⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (n + 1) y)
    have hxy : AdicCompletion.evalₐ I (n + 1) (x + y) =
        Ideal.Quotient.mk (I ^ (n + 1)) (rx + ry) := by rw [map_add, ← hrx, ← hry, ← map_add]
    rw [map_add, heval_f, heval_f, heval_f, hstep_mk n x rx hrx.symm, hstep_mk n y ry hry.symm,
      hstep_mk n (x + y) (rx + ry) hxy, D.map_add', map_add]
  · obtain ⟨rx, hrx⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (n + 1) x)
    obtain ⟨ry, hry⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (n + 1) y)
    have hxy : AdicCompletion.evalₐ I (n + 1) (x * y) =
        Ideal.Quotient.mk (I ^ (n + 1)) (rx * ry) := by rw [map_mul, ← hrx, ← hry, ← map_mul]
    have hrx' : AdicCompletion.evalₐ I n x = Ideal.Quotient.mk (I ^ n) rx := by
      rw [← hfac_eval (show n ≤ n + 1 by omega) x, ← hrx]; rfl
    have hry' : AdicCompletion.evalₐ I n y = Ideal.Quotient.mk (I ^ n) ry := by
      rw [← hfac_eval (show n ≤ n + 1 by omega) y, ← hry]; rfl
    rw [heval_f, hstep_mk n (x * y) (rx * ry) hxy, D.map_mul', map_add, map_mul,
      map_mul, map_add, map_mul, map_mul, heval_f, heval_f, hrx', hry',
      hstep_mk n x rx hrx.symm, hstep_mk n y ry hry.symm]

lemma RingDeriv.adicCompletion_algebraMap {R : Type*} [CommRing R] (I : Ideal R)
    (D : RingDeriv R) (r : R) :
    (D.adicCompletion I).toFun (algebraMap R (AdicCompletion I R) r) =
      algebraMap R (AdicCompletion I R) (D.toFun r) :=
  AdicCompletion.ext_evalₐ fun n => by
    have h1 : AdicCompletion.evalₐ I (n + 1) (AdicCompletion.of I R r) =
      Ideal.Quotient.mk (I ^ (n + 1)) r := AdicCompletion.evalₐ_of I (n + 1) r
    have h2 : AdicCompletion.evalₐ I n (AdicCompletion.of I R (D.toFun r)) =
      Ideal.Quotient.mk (I ^ n) (D.toFun r) := AdicCompletion.evalₐ_of I n (D.toFun r)
    have hev : AdicCompletion.evalₐ I n
        ((D.adicCompletion I).toFun (AdicCompletion.of I R r)) =
      (Ideal.quotientEquivAlgOfEq R (Ideal.mul_top (I ^ n)))
        (Submodule.factor (le_of_eq (Ideal.mul_top (I ^ n)).symm)
          (Quotient.liftOn' (AdicCompletion.evalₐ I (n + 1) (AdicCompletion.of I R r))
            (fun a => Ideal.Quotient.mk (I ^ n) (D.toFun a))
            (fun a b hab => Ideal.Quotient.eq.mpr (by
              have hsub : a - b ∈ I ^ (n + 1) := Ideal.Quotient.eq.mp (Quotient.eq''.mpr hab)
              rw [← D.map_sub']; exact D.map_mem_pow I n hsub)))) := rfl
    change AdicCompletion.evalₐ I n ((D.adicCompletion I).toFun (AdicCompletion.of I R r)) =
      AdicCompletion.evalₐ I n (AdicCompletion.of I R (D.toFun r))
    rw [hev, h1, h2]; rfl

/-- Extend `D : RingDeriv S` coefficientwise to `Polynomial S` (killing `X`). -/
noncomputable def RingDeriv.mapCoeffs {S : Type*} [CommRing S] (D : RingDeriv S) :
    RingDeriv (Polynomial S) where
  toFun p := ∑ n ∈ p.support, Polynomial.monomial n (D.toFun (p.coeff n))
  map_add' p q := by
    have h0 : D.toFun 0 = 0 := by simpa using D.map_add' 0 0
    ext k
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
      Polynomial.coeff_add]
    have hval : ∀ r : Polynomial S,
        (if k ∈ r.support then D.toFun (r.coeff k) else 0) = D.toFun (r.coeff k) := fun r => by
      split_ifs with h
      · rfl
      · rw [Polynomial.notMem_support_iff.mp h, h0]
    have h1 := hval (p + q)
    rw [Polynomial.coeff_add] at h1
    rw [h1, hval p, hval q, D.map_add']
  map_mul' p q := by
    have h0 : D.toFun 0 = 0 := by simpa using D.map_add' 0 0
    have hsum : ∀ (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → S),
        D.toFun (∑ i ∈ s, f i) = ∑ i ∈ s, D.toFun (f i) := by
      intro s f; classical
      induction s using Finset.induction_on with
      | empty => simp [h0]
      | insert a s has ih => rw [Finset.sum_insert has, D.map_add', ih, Finset.sum_insert has]
    have hcoeff : ∀ (r : Polynomial S) (k : ℕ),
        (∑ n ∈ r.support, Polynomial.monomial n (D.toFun (r.coeff n))).coeff k =
          D.toFun (r.coeff k) := fun r k => by
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · rw [Polynomial.notMem_support_iff.mp h, h0]
    ext k
    rw [hcoeff (p * q) k, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
      Polynomial.coeff_mul, hsum]
    simp_rw [D.map_mul', hcoeff]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun ⟨_, _⟩ _ => rfl

lemma RingDeriv.mapCoeffs_C {S : Type*} [CommRing S] (D : RingDeriv S) (a : S) :
    D.mapCoeffs.toFun (Polynomial.C a) = Polynomial.C (D.toFun a) := by
  have h0 : D.toFun 0 = 0 := by simpa using D.map_add' 0 0
  ext k
  change (∑ n ∈ (Polynomial.C a).support,
    Polynomial.monomial n (D.toFun ((Polynomial.C a).coeff n))).coeff k =
    (Polynomial.C (D.toFun a)).coeff k
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
  by_cases h1 : k ∈ (Polynomial.C a).support
  · rw [if_pos h1, Polynomial.coeff_C, Polynomial.coeff_C]
    have hk0 : k = 0 := Classical.not_not.mp fun hk =>
      (Polynomial.mem_support_iff.mp h1) (by rw [Polynomial.coeff_C, if_neg hk])
    rw [if_pos hk0, if_pos hk0]
  · rw [if_neg h1, Polynomial.coeff_C]
    by_cases hk0 : k = 0
    · rw [if_pos hk0]
      have ha0 : a = 0 := by
        simpa [hk0, Polynomial.coeff_C] using Polynomial.notMem_support_iff.mp h1
      rw [ha0, h0]
    · rw [if_neg hk0]

/-- Standard polynomial derivation `d/dX` as a `RingDeriv (Polynomial S)`. -/
noncomputable def polyDeriv (S : Type*) [CommRing S] : RingDeriv (Polynomial S) where
  toFun := Polynomial.derivative
  map_add' p q := map_add Polynomial.derivative p q
  map_mul' p q := by rw [Polynomial.derivative_mul]; ring

/-! ### C2.2: Explicit fiber description and `IsGRing (MvPolynomial (Fin 3) ℚ)` -/

/-- Determinant of an `(r + 1) × (r + 1)` matrix whose last column vanishes on `castSucc` rows. -/
private lemma det_lastCol_zero {S : Type*} [CommRing S] {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) S)
    (hz : ∀ a : Fin r, M a.castSucc (Fin.last r) = 0) :
    M.det = (Matrix.of fun a b : Fin r => M a.castSucc b.castSucc).det *
      M (Fin.last r) (Fin.last r) := by
  rw [Matrix.det_succ_column M (Fin.last r), Fin.sum_univ_castSucc,
    Finset.sum_eq_zero (fun a _ => by rw [hz a, mul_zero, zero_mul]),
    zero_add, Fin.val_last, show (-1 : S) ^ (r + r) = 1 by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow], one_mul, mul_comm]
  congr 2; ext a b
  simp [Matrix.submatrix_apply, Fin.succAbove_last]

/-- Given a commutative `R`-algebra `S`, a prime `q` of `R`, and a finite separable monogenic
extension `L` of `κ = q.ResidueField` with `eL : (Polynomial κ ⧸ (μ)) ≃ₐ[κ] L` (`μ` monic), plus
a monic lift `μ₀ : Polynomial (Localization.AtPrime q)` of `μ`, the fiber `L ⊗[κ] (κ ⊗[R] S)` is
ring-isomorphic to `Polynomial (Localization MqS) ⧸ J` where `MqS = q.primeCompl.map (algebraMap R S)`
and `J` is generated by `C '' (q · Localization MqS)` and `μ̂`. -/
private noncomputable def fiberPolyQuotEquiv {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (q : Ideal R) [hq : q.IsPrime] {L : Type} [Field L] [Algebra q.ResidueField L]
    (μ : Polynomial q.ResidueField)
    (eL : (Polynomial q.ResidueField ⧸ Ideal.span ({μ} : Set _)) ≃ₐ[q.ResidueField] L)
    (μ₀ : Polynomial (Localization.AtPrime q))
    (hμ₀ : μ₀.map (residue (Localization.AtPrime q)) = μ) :
    let MqS : Submonoid S := q.primeCompl.map (algebraMap R S)
    let T₀ : Type := Localization MqS
    let jRT : R →+* T₀ := (algebraMap S T₀).comp (algebraMap R S)
    let jLoc : Localization.AtPrime q →+* T₀ :=
      IsLocalization.lift (M := q.primeCompl) (g := jRT) (fun s =>
        IsLocalization.map_units T₀ (⟨algebraMap R S s.1, Submonoid.mem_map_of_mem _ s.2⟩ : MqS))
    let J : Ideal (Polynomial T₀) :=
      Ideal.map Polynomial.C (Ideal.map jRT q) ⊔ Ideal.span ({μ₀.map jLoc} : Set (Polynomial T₀))
    (L ⊗[q.ResidueField] (q.ResidueField ⊗[R] S)) ≃+* (Polynomial T₀ ⧸ J) := by
  intro MqS T₀ jRT jLoc J
  let κ := q.ResidueField
  let F := L ⊗[κ] (κ ⊗[R] S)
  let Q := Polynomial T₀ ⧸ J
  -- Note `κ = ResidueField (Localization.AtPrime q)` definitionally!
  let toκ : Localization.AtPrime q →+* κ := residue (Localization.AtPrime q)
  -- Backward map `Q →+* F`:
  let sToF : S →+* F :=
    Algebra.TensorProduct.includeRight.toRingHom.comp
      Algebra.TensorProduct.includeRight.toRingHom
  have hsUnit : ∀ m : MqS, IsUnit (sToF m.1) := by
    rintro ⟨_, r, hr, rfl⟩
    have hcomm : sToF (algebraMap R S r) =
        (1 : L) ⊗ₜ[κ] (algebraMap R κ r ⊗ₜ[R] (1 : S)) := by
      change (1 : L) ⊗ₜ[κ] ((1 : κ) ⊗ₜ[R] algebraMap R S r) = _
      have hr1 : (1 : κ) ⊗ₜ[R] algebraMap R S r = algebraMap R κ r ⊗ₜ[R] (1 : S) := by
        rw [Algebra.algebraMap_eq_smul_one r, ← TensorProduct.smul_tmul,
          Algebra.smul_def, mul_one]
      rw [hr1]
    have hκu : IsUnit (algebraMap R κ r) :=
      (IsLocalization.map_units (Localization.AtPrime q) ⟨r, hr⟩).map toκ
    rw [hcomm]
    refine IsUnit.of_mul_eq_one ((1 : L) ⊗ₜ[κ] ((↑hκu.unit⁻¹ : κ) ⊗ₜ[R] (1 : S))) ?_
    have hmul : ((1 : L) ⊗ₜ[κ] (algebraMap R κ r ⊗ₜ[R] (1 : S))) *
        ((1 : L) ⊗ₜ[κ] ((↑hκu.unit⁻¹ : κ) ⊗ₜ[R] (1 : S))) =
        ((1 : L) * 1) ⊗ₜ[κ] ((algebraMap R κ r * ↑hκu.unit⁻¹) ⊗ₜ[R] ((1 : S) * 1)) :=
      (Algebra.TensorProduct.tmul_mul_tmul ..).trans
        (congrArg ((1 * 1 : L) ⊗ₜ[κ] ·) (Algebra.TensorProduct.tmul_mul_tmul ..))
    rw [hmul, one_mul, one_mul, hκu.mul_val_inv]; rfl
  let t0ToF : T₀ →+* F := IsLocalization.lift (M := MqS) (g := sToF) hsUnit
  let α : L := eL (Ideal.Quotient.mk _ Polynomial.X)
  let polyToF : Polynomial T₀ →+* F := Polynomial.eval₂RingHom t0ToF (α ⊗ₜ[κ] 1)
  let incL : L →+* F := Algebra.TensorProduct.includeLeftRingHom
  have ht0_jLoc : ∀ z : Localization.AtPrime q,
      t0ToF (jLoc z) = (algebraMap κ L (toκ z)) ⊗ₜ[κ] (1 : κ ⊗[R] S) := fun z => by
    refine RingHom.congr_fun
      (show t0ToF.comp jLoc = incL.comp ((algebraMap κ L).comp toκ) from ?_) z
    apply IsLocalization.ringHom_ext q.primeCompl
    ext r
    have hloc_r : (t0ToF.comp jLoc) (algebraMap R (Localization.AtPrime q) r) =
        sToF (algebraMap R S r) := by
      change t0ToF (jLoc (algebraMap R (Localization.AtPrime q) r)) = _
      rw [show jLoc (algebraMap R (Localization.AtPrime q) r) =
        algebraMap S T₀ (algebraMap R S r) from IsLocalization.lift_eq _ r]
      exact IsLocalization.lift_eq _ _
    rw [RingHom.comp_apply, hloc_r]
    change (1 : L) ⊗ₜ[κ] ((1 : κ) ⊗ₜ[R] algebraMap R S r) =
      algebraMap κ L (algebraMap R κ r) ⊗ₜ[κ] (1 : κ ⊗[R] S)
    have hr1 : (1 : κ) ⊗ₜ[R] algebraMap R S r = algebraMap R κ r ⊗ₜ[R] (1 : S) := by
      rw [Algebra.algebraMap_eq_smul_one r, ← TensorProduct.smul_tmul,
        Algebra.smul_def, mul_one]
    have hr2 : (1 : L) ⊗ₜ[κ] (algebraMap R κ r • (1 : κ ⊗[R] S)) =
        (algebraMap R κ r • (1 : L)) ⊗ₜ[κ] (1 : κ ⊗[R] S) :=
      TensorProduct.tmul_smul (algebraMap R κ r) (1 : L) (1 : κ ⊗[R] S)
    have hsm1 : algebraMap R κ r ⊗ₜ[R] (1 : S) = algebraMap R κ r • (1 : κ ⊗[R] S) := by
      change _ = (algebraMap R κ r • (1 : κ)) ⊗ₜ[R] (1 : S)
      rw [smul_eq_mul, mul_one]
    rw [hr1, hsm1, hr2, Algebra.smul_def, mul_one]
  have hJ_ker : J ≤ RingHom.ker polyToF := by
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro r hr
      have hjr : jLoc (algebraMap R (Localization.AtPrime q) r) = jRT r :=
        IsLocalization.lift_eq _ r
      change Polynomial.eval₂ t0ToF (α ⊗ₜ[κ] 1) (Polynomial.C (jRT r)) = 0
      rw [← hjr, Polynomial.eval₂_C, ht0_jLoc]
      have h0 : toκ (algebraMap R (Localization.AtPrime q) r) = 0 :=
        (residue_eq_zero_iff _).mpr
          ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ q r).mpr hr)
      rw [h0, map_zero, TensorProduct.zero_tmul]
    · rw [Ideal.span_le]; rintro _ rfl
      change Polynomial.eval₂ t0ToF (α ⊗ₜ[κ] 1) (μ₀.map jLoc) = 0
      have hcomp : t0ToF.comp jLoc = (incL.comp (algebraMap κ L)).comp toκ :=
        RingHom.ext ht0_jLoc
      rw [Polynomial.eval₂_map, hcomp, ← Polynomial.eval₂_map, hμ₀]
      have hev : Polynomial.eval₂ (incL.comp (algebraMap κ L)) (incL α) μ =
          incL (Polynomial.eval₂ (algebraMap κ L) α μ) := (Polynomial.hom_eval₂ μ _ incL α).symm
      change Polynomial.eval₂ (incL.comp (algebraMap κ L)) (incL α) μ = 0
      rw [hev]
      have hμα : Polynomial.eval₂ (algebraMap κ L) α μ = 0 := by
        have : Polynomial.eval₂ (algebraMap κ L) α μ =
            eL (Ideal.Quotient.mk (Ideal.span ({μ} : Set _)) μ) := by
          change Polynomial.aeval α μ = _
          have hae : (Polynomial.aeval α : Polynomial κ →ₐ[κ] L) =
              eL.toAlgHom.comp (Ideal.Quotient.mkₐ κ (Ideal.span ({μ} : Set _))) :=
            Polynomial.algHom_ext (by rw [Polynomial.aeval_X]; rfl)
          exact AlgHom.congr_fun hae μ
        rw [this, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self μ), map_zero]
      rw [hμα, map_zero]
  let bwd : Q →+* F := Ideal.Quotient.lift J polyToF hJ_ker
  -- Forward map `F →+* Q`:
  let mkQ := Ideal.Quotient.mk J
  let κToQ : κ →+* Q := Ideal.Quotient.lift (maximalIdeal (Localization.AtPrime q))
    (mkQ.comp (Polynomial.C.comp jLoc)) (fun z hz => by
      obtain ⟨r, s, hzs⟩ := IsLocalization.exists_mk'_eq q.primeCompl z
      rw [← hzs] at hz ⊢
      have hrq : r ∈ q := by
        have hmul : algebraMap R (Localization.AtPrime q) r ∈
            maximalIdeal (Localization.AtPrime q) := by
          rw [← IsLocalization.mk'_spec' (Localization.AtPrime q) r s]
          exact Ideal.mul_mem_left _ _ hz
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q r).mp hmul
      have hu := IsLocalization.map_units (Localization.AtPrime q) s
      have hz_eq : IsLocalization.mk' (Localization.AtPrime q) r s =
          (↑hu.unit⁻¹ : _) * algebraMap R (Localization.AtPrime q) r := by
        apply hu.mul_right_inj.mp
        have h1 : algebraMap R (Localization.AtPrime q) (s : R) *
            IsLocalization.mk' (Localization.AtPrime q) r s =
            algebraMap R (Localization.AtPrime q) r :=
          IsLocalization.mk'_spec' (Localization.AtPrime q) r s
        have h2 : algebraMap R (Localization.AtPrime q) (s : R) *
            ((↑hu.unit⁻¹ : _) * algebraMap R (Localization.AtPrime q) r) =
            algebraMap R (Localization.AtPrime q) r := by
          rw [← mul_assoc, hu.mul_val_inv, one_mul]
        exact h1.trans h2.symm
      simp only [RingHom.comp_apply, hz_eq, map_mul]
      have h0 : mkQ (Polynomial.C (jLoc (algebraMap R (Localization.AtPrime q) r))) = 0 := by
        rw [show jLoc (algebraMap R (Localization.AtPrime q) r) = jRT r from
          IsLocalization.lift_eq _ r]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_left
          (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem jRT hrq)))
      rw [h0, mul_zero])
  let _ : Algebra κ Q := @RingHom.toAlgebra κ Q _ (Ideal.Quotient.commSemiring J) κToQ
  have halgRQ : ∀ r : R, algebraMap R Q r = κToQ (algebraMap R κ r) := fun r => by
    change mkQ (Polynomial.C (jRT r)) =
      mkQ (Polynomial.C (jLoc (algebraMap R (Localization.AtPrime q) r)))
    rw [IsLocalization.lift_eq]
  have _ : IsScalarTower R κ Q := ⟨fun r c x => by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
      map_mul, halgRQ, mul_assoc]; rfl⟩
  let sAlgQ : S →ₐ[R] Q :=
    { toRingHom := mkQ.comp (Polynomial.C.comp (algebraMap S T₀))
      commutes' := fun _ => rfl }
  let κsAlgQ : (κ ⊗[R] S) →ₐ[κ] Q :=
    Algebra.TensorProduct.lift (Algebra.ofId κ Q) sAlgQ
      (fun a b => Commute.all (κToQ a) (sAlgQ b))
  let polyκToQ : Polynomial κ →ₐ[κ] Q := Polynomial.aeval (mkQ Polynomial.X)
  have hμ_ker : Ideal.span ({μ} : Set (Polynomial κ)) ≤ RingHom.ker polyκToQ.toRingHom := by
    rw [Ideal.span_le]; intro _ hμx; rw [Set.mem_singleton_iff.mp hμx]
    change Polynomial.eval₂ κToQ (mkQ Polynomial.X) μ = 0
    rw [← hμ₀, Polynomial.eval₂_map]
    have hc : κToQ.comp toκ = mkQ.comp (Polynomial.C.comp jLoc) := RingHom.ext fun _ => rfl
    rw [hc]
    have hev : Polynomial.eval₂ (mkQ.comp (Polynomial.C.comp jLoc)) (mkQ Polynomial.X) μ₀ =
        mkQ (μ₀.map jLoc) := by
      rw [show mkQ.comp (Polynomial.C.comp jLoc) = (mkQ.comp Polynomial.C).comp jLoc from rfl,
        ← Polynomial.eval₂_map, ← Polynomial.hom_eval₂, Polynomial.eval₂_C_X]
    rw [hev]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_right (Ideal.subset_span rfl))
  let qκToQ : (Polynomial κ ⧸ Ideal.span ({μ} : Set _)) →ₐ[κ] Q :=
    Ideal.Quotient.liftₐ (Ideal.span ({μ} : Set _)) polyκToQ (fun _ hx => hμ_ker hx)
  let lAlgQ : L →ₐ[κ] Q := qκToQ.comp eL.symm.toAlgHom
  let fwd : F →+* Q :=
    (Algebra.TensorProduct.lift lAlgQ κsAlgQ
      (fun a b => Commute.all (lAlgQ a) (κsAlgQ b))).toRingHom
  -- Check `bwd` and `fwd` are mutual inverses!
  have hri : Function.RightInverse bwd fwd := fun y => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    change (fwd.comp polyToF) p = mkQ p
    refine RingHom.congr_fun ?_ p
    apply Polynomial.ringHom_ext'
    · apply IsLocalization.ringHom_ext MqS
      ext s
      change fwd (Polynomial.eval₂ t0ToF (α ⊗ₜ[κ] 1) (Polynomial.C (algebraMap S T₀ s))) =
        mkQ (Polynomial.C (algebraMap S T₀ s))
      rw [Polynomial.eval₂_C]
      have ht : t0ToF (algebraMap S T₀ s) = (1 : L) ⊗ₜ[κ] ((1 : κ) ⊗ₜ[R] s) :=
        IsLocalization.lift_eq _ s
      rw [ht]
      change lAlgQ 1 * (κToQ 1 * mkQ (Polynomial.C (algebraMap S T₀ s))) = _
      rw [map_one, map_one, one_mul, one_mul]
    · change fwd (Polynomial.eval₂ t0ToF (α ⊗ₜ[κ] 1) Polynomial.X) = mkQ Polynomial.X
      rw [Polynomial.eval₂_X]
      change lAlgQ α * κsAlgQ 1 = mkQ Polynomial.X
      rw [map_one, mul_one]
      have hs : eL.symm α = Ideal.Quotient.mk _ Polynomial.X := eL.symm_apply_apply _
      change qκToQ (eL.symm α) = _; rw [hs]
      exact Polynomial.aeval_X (mkQ Polynomial.X)
  have hli : Function.LeftInverse bwd fwd := fun z => by
    change (bwd.comp fwd) z = z
    have hκ_id : ∀ c : κ, bwd (κToQ c) = (algebraMap κ L c) ⊗ₜ[κ] (1 : κ ⊗[R] S) := fun c => by
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective c
      change Polynomial.eval₂ t0ToF (α ⊗ₜ[κ] 1) (Polynomial.C (jLoc u)) = _
      rw [Polynomial.eval₂_C]; exact ht0_jLoc u
    have hL_id : ∀ l : L, bwd (lAlgQ l) = l ⊗ₜ[κ] (1 : κ ⊗[R] S) := fun l => by
      obtain ⟨q₀, rfl⟩ := eL.surjective l
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q₀
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        rw [map_add (Ideal.Quotient.mk _), map_add eL, map_add lAlgQ, map_add bwd,
          ih₁, ih₂, TensorProduct.add_tmul]
      | monomial n c =>
        have h1 : lAlgQ (eL (Ideal.Quotient.mk _ (Polynomial.monomial n c))) =
            κToQ c * (mkQ Polynomial.X) ^ n := by
          have hs : eL.symm (eL (Ideal.Quotient.mk _ (Polynomial.monomial n c))) =
              Ideal.Quotient.mk _ (Polynomial.monomial n c) := eL.symm_apply_apply _
          change qκToQ (eL.symm (eL (Ideal.Quotient.mk _ (Polynomial.monomial n c)))) = _
          rw [hs]; change polyκToQ (Polynomial.monomial n c) = _
          rw [Polynomial.aeval_monomial]; rfl
        have h2 : eL (Ideal.Quotient.mk _ (Polynomial.monomial n c)) =
            algebraMap κ L c * α ^ n := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
          congr 1
          change eL (algebraMap κ _ c) = algebraMap κ L c
          exact eL.commutes c
        rw [h1, h2, map_mul, map_pow, hκ_id]
        have hbX : bwd (mkQ Polynomial.X) = α ⊗ₜ[κ] (1 : κ ⊗[R] S) := by
          change Polynomial.eval₂ t0ToF (α ⊗ₜ[κ] 1) Polynomial.X = _
          rw [Polynomial.eval₂_X]
        rw [hbX]
        have hpow : ∀ k : ℕ, (α ⊗ₜ[κ] (1 : κ ⊗[R] S)) ^ k = (α ^ k) ⊗ₜ[κ] (1 : κ ⊗[R] S) :=
          fun k => by
            induction k with
            | zero => simp only [pow_zero]; exact Algebra.TensorProduct.one_def
            | succ k ih =>
              rw [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← pow_succ]
        rw [hpow, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    refine z.induction_on (by rw [map_zero]) (fun l w => ?_)
      (fun a b ha hb => by rw [map_add, ha, hb])
    refine w.induction_on (by rw [TensorProduct.tmul_zero, map_zero])
      (fun c s => ?_) (fun a b ha hb => by
        rw [TensorProduct.tmul_add, map_add, ha, hb])
    change bwd (lAlgQ l * (κToQ c * mkQ (Polynomial.C (algebraMap S T₀ s)))) = l ⊗ₜ[κ] (c ⊗ₜ[R] s)
    rw [map_mul, map_mul, hL_id l, hκ_id c]
    have hs : bwd (mkQ (Polynomial.C (algebraMap S T₀ s))) = (1 : L) ⊗ₜ[κ] ((1 : κ) ⊗ₜ[R] s) := by
      change Polynomial.eval₂ t0ToF (α ⊗ₜ[κ] 1) (Polynomial.C (algebraMap S T₀ s)) = _
      rw [Polynomial.eval₂_C]; exact IsLocalization.lift_eq _ s
    rw [hs, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul, one_mul]
    have hcs : c ⊗ₜ[R] s = c • ((1 : κ) ⊗ₜ[R] s) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hcs, ← TensorProduct.smul_tmul c l ((1 : κ) ⊗ₜ[R] s),
      Algebra.smul_def, mul_comm (algebraMap κ L c) l]
  exact { fwd with invFun := bwd, left_inv := hli, right_inv := hri }

/-- `MvPolynomial (Fin 3) ℚ` is a G-ring. -/
theorem isGRing_mvPoly_rat
    (hcompl_reg : ∀ (p : Ideal (MvPolynomial (Fin 3) ℚ)) [p.IsPrime],
      IsRegularRing (AdicCompletion (maximalIdeal (Localization.AtPrime p))
        (Localization.AtPrime p)))
    (hloc_reg : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
      (M : Submonoid A) [IsLocalization M B] [IsRegularRing A], IsRegularRing B)
    (heq_reg : ∀ {A B : Type} [CommRing A] [CommRing B] [IsRegularRing A],
      (A ≃+* B) → IsRegularRing B)
    (hqloc : ∀ {Q : Type} [CommRing Q] (I p : Ideal Q) [p.IsPrime] (hIp : I ≤ p),
      let pQ := Ideal.map (Ideal.Quotient.mk I) p
      have : pQ.IsPrime := p.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rwa [Ideal.mk_ker])
      (Localization.AtPrime p ⧸ Ideal.map (algebraMap Q (Localization.AtPrime p)) I) ≃+*
        Localization.AtPrime pQ)
    (hloc_deriv : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
      (M : Submonoid A) [IsLocalization M B] (D : RingDeriv A),
      ∃ D' : RingDeriv B, ∀ a : A, D'.toFun (algebraMap A B a) = algebraMap A B (D.toFun a))
    (hderiv_crit : ∀ {S : Type} [CommRing S] [IsRegularLocalRing S] {r : ℕ}
      (g : Fin r → S), (∀ a, g a ∈ maximalIdeal S) → ∀ (D : Fin r → RingDeriv S),
      IsUnit (Matrix.of fun a b : Fin r => (D b).toFun (g a)).det →
      IsRegularLocalRing (S ⧸ Ideal.span (Set.range g)))
    (hjac_gen : ∀ (q₀ : Ideal (MvPolynomial (Fin 3) ℚ)) [q₀.IsPrime],
      ∃ (r : ℕ) (g : Fin r → MvPolynomial (Fin 3) ℚ) (idx : Fin r → Fin 3),
        (∀ a, g a ∈ q₀) ∧
        Ideal.map (algebraMap (MvPolynomial (Fin 3) ℚ) (Localization.AtPrime q₀)) q₀ =
          Ideal.span (Set.range fun a =>
            algebraMap (MvPolynomial (Fin 3) ℚ) (Localization.AtPrime q₀) (g a)) ∧
        (Matrix.of fun a b : Fin r => MvPolynomial.pderiv (idx b) (g a)).det ∉ q₀) :
    IsGRing (MvPolynomial (Fin 3) ℚ) := by
  let P := MvPolynomial (Fin 3) ℚ
  have hQnoeth : IsNoetherianRing ℚ := (isNoetherianRing_iff_ideal_fg ℚ).mpr fun I => by
    by_cases hI : I = ⊥
    · exact hI ▸ ⟨∅, by simp⟩
    · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      exact ⟨{1}, by simp [Ideal.eq_top_of_isUnit_mem I hx (IsUnit.mk0 x hx0)]⟩
  have hPnoeth : IsNoetherianRing P :=
    @MvPolynomial.isNoetherianRing ℚ (Fin 3) _ inferInstance hQnoeth
  refine ⟨hPnoeth, fun p hp => ?_⟩
  let R := Localization.AtPrime p
  have _ : IsNoetherianRing R := IsLocalization.isNoetherianRing p.primeCompl R hPnoeth
  let m := maximalIdeal R
  let Rhat := AdicCompletion m R
  have _ : IsRegularRing Rhat := hcompl_reg p
  refine ⟨AdicCompletion.flat_of_isNoetherian m, fun q hq L _ _ hfinL => ?_⟩
  let κ := q.ResidueField
  let q₀ : Ideal P := Ideal.comap (algebraMap P R) q
  have _ : q₀.IsPrime := hq.comap _
  have _ : CharZero κ := ⟨fun a b h => by
    let φQ : ℚ →+* κ := (algebraMap R κ).comp ((algebraMap P R).comp (algebraMap ℚ P))
    exact Nat.cast_injective (R := ℚ) (φQ.injective (by rw [map_natCast, map_natCast]; exact h))⟩
  have _ : FiniteDimensional κ L := hfinL
  obtain ⟨α, hα⟩ := Field.exists_primitive_element κ L
  have hint_α : IsIntegral κ α := Algebra.IsIntegral.isIntegral α
  let μ : Polynomial κ := minpoly κ α
  have hμ_mon : μ.Monic := minpoly.monic hint_α
  have hμ_irr : Irreducible μ := minpoly.irreducible hint_α
  have hμ_cop : IsCoprime μ μ.derivative :=
    hμ_irr.coprime_iff_not_dvd.mpr fun hdvd => by
      have hpos : 0 < μ.natDegree := minpoly.natDegree_pos hint_α
      have hd_ne : μ.derivative ≠ 0 := fun h0 => by
        have hc := congrArg (fun p : Polynomial κ => p.coeff (μ.natDegree - 1)) h0
        rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
          Nat.sub_add_cancel hpos, show μ.coeff μ.natDegree = μ.leadingCoeff from rfl,
          hμ_mon.leadingCoeff, one_mul,
          show ((μ.natDegree - 1 : ℕ) : κ) + 1 = (μ.natDegree : κ) by
            exact_mod_cast Nat.sub_add_cancel hpos] at hc
        exact (Nat.ne_of_gt hpos) (Nat.cast_eq_zero.mp hc)
      exact (not_le_of_gt (Polynomial.natDegree_derivative_lt (Nat.ne_of_gt hpos)))
        (Polynomial.natDegree_le_of_dvd hdvd hd_ne)
  have haev_surj : Function.Surjective (Polynomial.aeval α : Polynomial κ →ₐ[κ] L) := fun l => by
    let rng := (Polynomial.aeval α : Polynomial κ →ₐ[κ] L).range
    let rngIF : IntermediateField κ L :=
      { rng with
        inv_mem' := fun x hx => by
          by_cases hx0 : x = 0
          · rw [hx0, inv_zero]; exact rng.zero_mem
          · obtain ⟨f, rfl⟩ := hx
            have hμα0 : (Polynomial.aeval α) μ = 0 := minpoly.aeval κ α
            have hndvd : ¬ μ ∣ f := fun ⟨w, hw⟩ => hx0 (by
              change (Polynomial.aeval α) f = 0; rw [hw, map_mul, hμα0, zero_mul])
            obtain ⟨u, v, huv⟩ := hμ_irr.coprime_iff_not_dvd.mpr hndvd
            refine ⟨v, ?_⟩
            have hev := congrArg (Polynomial.aeval α) huv
            rw [map_add, map_mul, map_mul, hμα0, mul_zero, zero_add, map_one] at hev
            exact eq_inv_of_mul_eq_one_left hev }
    have hα_in : ({α} : Set L) ⊆ (rngIF : Set L) := fun _ h => by
      rw [Set.mem_singleton_iff.mp h]; exact ⟨Polynomial.X, Polynomial.aeval_X α⟩
    have hmem : l ∈ IntermediateField.adjoin κ ({α} : Set L) := by
      rw [hα]; exact IntermediateField.mem_top
    exact (IntermediateField.adjoin_le_iff.mpr hα_in) hmem
  have hker_μ : RingHom.ker (Polynomial.aeval α : Polynomial κ →ₐ[κ] L).toRingHom =
      Ideal.span ({μ} : Set (Polynomial κ)) := by
    ext f; rw [Ideal.mem_span_singleton]
    exact ⟨minpoly.dvd κ α, fun ⟨w, hw⟩ => by
      change (Polynomial.aeval α) f = 0
      rw [hw, map_mul, show (Polynomial.aeval α) μ = 0 from minpoly.aeval κ α, zero_mul]⟩
  let eL : (Polynomial κ ⧸ Ideal.span ({μ} : Set (Polynomial κ))) ≃ₐ[κ] L :=
    (Ideal.quotientEquivAlgOfEq κ hker_μ.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective haev_surj)
  let dμ := μ.natDegree
  choose cLift hcLift using fun k : ℕ =>
    (Ideal.Quotient.mk_surjective (μ.coeff k) :
      ∃ c : Localization.AtPrime q, residue (Localization.AtPrime q) c = μ.coeff k)
  let μ₀ : Polynomial (Localization.AtPrime q) :=
    Polynomial.X ^ dμ + ∑ k ∈ Finset.range dμ, Polynomial.monomial k (cLift k)
  have hμ₀ : μ₀.map (residue (Localization.AtPrime q)) = μ := by
    ext k
    simp only [μ₀, Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
      Finset.mem_range]
    by_cases hk1 : k < dμ
    · rw [if_neg (Nat.ne_of_lt hk1), zero_add, if_pos hk1]; exact hcLift k
    · by_cases hk2 : k = dμ
      · subst hk2; rw [if_pos rfl, if_neg (lt_irrefl _), add_zero, map_one,
          show μ.coeff dμ = μ.leadingCoeff from rfl, hμ_mon.leadingCoeff]
      · rw [if_neg (by omega), if_neg hk1, add_zero, map_zero,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  let MqS : Submonoid Rhat := q.primeCompl.map (algebraMap R Rhat)
  let T₀ := Localization MqS
  have hT0r : IsRegularRing T₀ := hloc_reg MqS
  have _ : IsRegularRing (Polynomial T₀) :=
    @Polynomial.isRegularRing_of_isRegularRing T₀ _ hT0r
  let jRT : R →+* T₀ := (algebraMap Rhat T₀).comp (algebraMap R Rhat)
  let jLoc : Localization.AtPrime q →+* T₀ :=
    IsLocalization.lift (M := q.primeCompl) (g := jRT) (fun s =>
      IsLocalization.map_units T₀
        (⟨algebraMap R Rhat s.1, Submonoid.mem_map_of_mem _ s.2⟩ : MqS))
  let μhat : Polynomial T₀ := μ₀.map jLoc
  let J : Ideal (Polynomial T₀) :=
    Ideal.map Polynomial.C (Ideal.map jRT q) ⊔ Ideal.span ({μhat} : Set (Polynomial T₀))
  suffices hregQ : IsRegularRing (Polynomial T₀ ⧸ J) from
    @heq_reg _ _ _ _ hregQ (fiberPolyQuotEquiv (S := Rhat) q μ eL μ₀ hμ₀).symm
  have _ : IsNoetherianRing (Polynomial T₀ ⧸ J) := Ideal.Quotient.isNoetherianRing J
  obtain ⟨r, g, idx, hgq₀, hq₀_span, hΔ⟩ := hjac_gen q₀
  let jPT : P →+* T₀ := jRT.comp (algebraMap P R)
  have hq0_unit : ∀ s : q₀.primeCompl, IsUnit (jPT s.1) := fun s =>
    IsLocalization.map_units T₀
      (⟨algebraMap R Rhat (algebraMap P R s.1), Submonoid.mem_map_of_mem _ s.2⟩ : MqS)
  let jPq₀ : Localization.AtPrime q₀ →+* T₀ :=
    IsLocalization.lift (M := q₀.primeCompl) (g := jPT) hq0_unit
  let gen : Fin (r + 1) → Polynomial T₀ :=
    Fin.lastCases μhat (fun a => Polynomial.C (jPT (g a)))
  have hJ_eq : J = Ideal.span (Set.range gen) := by
    have hq_eq : Ideal.map jRT q = Ideal.span (Set.range fun a : Fin r => jPT (g a)) := by
      refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun z hz => ?_)
        (Ideal.span_le.mpr (by
          rintro _ ⟨a, rfl⟩; exact Ideal.mem_map_of_mem jRT (hgq₀ a)))
      obtain ⟨x, s, hzs⟩ := IsLocalization.exists_mk'_eq p.primeCompl z
      rw [← hzs] at hz ⊢
      have hxq₀ : x ∈ q₀ := by
        have : algebraMap P R x ∈ q := by
          rw [← IsLocalization.mk'_spec' R x s]; exact q.mul_mem_left _ hz
        exact this
      have hmem : algebraMap P (Localization.AtPrime q₀) x ∈
          Ideal.span (Set.range fun a : Fin r => algebraMap P (Localization.AtPrime q₀) (g a)) := by
        rw [← hq₀_span]; exact Ideal.mem_map_of_mem _ hxq₀
      have hjx : jPT x ∈ Ideal.span (Set.range fun a : Fin r => jPT (g a)) := by
        have := Ideal.mem_map_of_mem jPq₀ hmem
        rw [Ideal.map_span] at this
        have hset : jPq₀ '' Set.range (fun a : Fin r =>
            algebraMap P (Localization.AtPrime q₀) (g a)) =
            Set.range (fun a : Fin r => jPT (g a)) := by
          ext w; simp [jPq₀]
        rw [hset] at this
        simpa [jPq₀] using this
      have hu : IsUnit (jRT (algebraMap P R s.1)) :=
        (IsLocalization.map_units R s).map jRT
      have hfac : jRT (IsLocalization.mk' R x s) = (↑hu.unit⁻¹ : T₀) * jPT x := by
        apply hu.mul_right_inj.mp
        rw [← map_mul, IsLocalization.mk'_spec', ← mul_assoc, hu.mul_val_inv, one_mul]; rfl
      rw [Ideal.mem_comap, hfac]
      exact Ideal.mul_mem_left _ _ hjx
    change Ideal.map Polynomial.C (Ideal.map jRT q) ⊔ Ideal.span ({μhat} : Set _) = _
    rw [hq_eq, Ideal.map_span]
    refine le_antisymm (sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_))
      (Ideal.span_le.mpr ?_)
    · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact Ideal.subset_span ⟨a.castSucc, by simp [gen]⟩
    · rintro _ rfl; exact Ideal.subset_span ⟨Fin.last r, by simp [gen]⟩
    · rintro _ ⟨i, rfl⟩
      refine Fin.lastCases (motive := fun k => gen k ∈ _)
        (by simp only [gen, Fin.lastCases_last]
            exact Submodule.mem_sup_right (Ideal.subset_span rfl))
        (fun a => by
          simp only [gen, Fin.lastCases_castSucc]
          exact Submodule.mem_sup_left (Ideal.subset_span ⟨jPT (g a), ⟨a, rfl⟩, rfl⟩)) i
  -- Build the `r + 1` derivations on `Polynomial T₀`!
  have hD_T0 : ∀ b : Fin r, ∃ D : RingDeriv T₀,
      ∀ f : P, D.toFun (jPT f) = jPT (MvPolynomial.pderiv (idx b) f) := fun b => by
    let DP : RingDeriv P := ⟨MvPolynomial.pderiv (idx b), map_add _,
      fun u v => by simpa only [smul_eq_mul] using (MvPolynomial.pderiv (idx b)).leibniz u v⟩
    obtain ⟨DR, hDR⟩ := hloc_deriv (B := R) p.primeCompl DP
    let DRh : RingDeriv Rhat := DR.adicCompletion m
    obtain ⟨DT, hDT⟩ := hloc_deriv (B := T₀) MqS DRh
    refine ⟨DT, fun f => ?_⟩
    change DT.toFun (algebraMap Rhat T₀ (algebraMap R Rhat (algebraMap P R f))) = _
    rw [hDT, RingDeriv.adicCompletion_algebraMap, hDR]; rfl
  choose DT0 hDT0 using hD_T0
  let Dpoly : Fin (r + 1) → RingDeriv (Polynomial T₀) :=
    Fin.lastCases (polyDeriv T₀) (fun b => (DT0 b).mapCoeffs)
  -- Show `det ((Dpoly b) (gen a))` is a unit modulo `J`!
  have hdet_eq : (Matrix.of fun a b : Fin (r + 1) => (Dpoly b).toFun (gen a)).det =
      Polynomial.C (jPT (Matrix.of fun a b : Fin r => MvPolynomial.pderiv (idx b) (g a)).det) *
        μhat.derivative := by
    rw [det_lastCol_zero _ (fun a => by
      simp [Dpoly, gen, polyDeriv, Polynomial.derivative_C])]
    congr 1
    · change _ = (Polynomial.C.comp jPT) _
      rw [RingHom.map_det]
      congr 1; ext a b
      simp only [Matrix.of_apply, Dpoly, gen, Fin.lastCases_castSucc, RingDeriv.mapCoeffs_C,
        hDT0, RingHom.mapMatrix_apply, Matrix.map_apply, RingHom.comp_apply]
    · simp [Dpoly, gen, polyDeriv]
  have hμ'_unit_mod_J : ∃ v : Polynomial T₀, v * μhat.derivative - 1 ∈ J := by
    obtain ⟨uκ, vκ, huv⟩ := hμ_cop
    -- Lift `uκ, vκ : Polynomial κ` to `u₀, v₀ : Polynomial (Localization.AtPrime q)`!
    have hlift_poly : ∀ w : Polynomial κ, ∃ w₀ : Polynomial (Localization.AtPrime q),
        w₀.map (residue (Localization.AtPrime q)) = w := fun w => by
      choose cl hcl using fun n : ℕ => Ideal.Quotient.mk_surjective (w.coeff n)
      refine ⟨∑ n ∈ w.support, Polynomial.monomial n (cl n), ?_⟩
      ext n
      simp only [Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
        Finset.sum_ite_eq']
      split_ifs with hn
      · exact hcl n
      · rw [map_zero, Polynomial.notMem_support_iff.mp hn]
    obtain ⟨u₀, hu₀⟩ := hlift_poly uκ
    obtain ⟨v₀, hv₀⟩ := hlift_poly vκ
    let rem : Polynomial (Localization.AtPrime q) := u₀ * μ₀ + v₀ * μ₀.derivative - 1
    have hrem_map : rem.map (residue (Localization.AtPrime q)) = 0 := by
      simp only [rem, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_one, hu₀, hv₀, ← Polynomial.derivative_map, hμ₀, huv, sub_self]
    refine ⟨v₀.map jLoc, ?_⟩
    have hrem_J : rem.map jLoc ∈ J := by
      rw [Polynomial.as_sum_support (rem.map jLoc)]
      refine Submodule.sum_mem J fun k _ => ?_
      rw [Polynomial.coeff_map]
      have hcm : rem.coeff k ∈ maximalIdeal (Localization.AtPrime q) := by
        rw [← residue_eq_zero_iff, ← Polynomial.coeff_map, hrem_map, Polynomial.coeff_zero]
      obtain ⟨a, s, has⟩ := IsLocalization.exists_mk'_eq q.primeCompl (rem.coeff k)
      have haq : a ∈ q := by
        rw [← has] at hcm
        have : algebraMap R (Localization.AtPrime q) a ∈ maximalIdeal (Localization.AtPrime q) := by
          rw [← IsLocalization.mk'_spec' _ a s]; exact Ideal.mul_mem_left _ _ hcm
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q a).mp this
      have hu := IsLocalization.map_units (Localization.AtPrime q) s
      have hfac : jLoc (rem.coeff k) = jLoc (↑hu.unit⁻¹ : _) * jRT a := by
        have h1 : rem.coeff k = (↑hu.unit⁻¹ : _) * algebraMap R _ a :=
          hu.mul_right_inj.mp (by
            rw [← has, IsLocalization.mk'_spec', ← mul_assoc, hu.mul_val_inv, one_mul])
        rw [h1, map_mul, IsLocalization.lift_eq]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, hfac, map_mul]
      exact J.mul_mem_right _ (J.mul_mem_left _
        (Submodule.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem jRT haq))))
    have hμhat_d : (μ₀.derivative).map jLoc = μhat.derivative := by
      simp [μhat, Polynomial.derivative_map]
    have hsub : v₀.map jLoc * μhat.derivative - 1 = rem.map jLoc - u₀.map jLoc * μhat := by
      simp only [rem, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_one, hμhat_d, μhat]; ring
    rw [hsub]
    exact J.sub_mem hrem_J (J.mul_mem_left _ (Submodule.mem_sup_right (Ideal.subset_span rfl)))
  -- Apply `hderiv_crit` at every prime of `Polynomial T₀ ⧸ J`!
  refine (isRegularRing_iff (R := Polynomial T₀ ⧸ J)).mpr fun Pq hPq => ?_
  let Qp : Ideal (Polynomial T₀) := Ideal.comap (Ideal.Quotient.mk J) Pq
  have _ : Qp.IsPrime := hPq.comap _
  have hJQp : J ≤ Qp := fun x hx => by
    change Ideal.Quotient.mk J x ∈ Pq
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact Pq.zero_mem
  have _ : IsRegularLocalRing (Localization.AtPrime Qp) := isRegularRing_iff.mp inferInstance Qp
  choose DS hDS using fun b => hloc_deriv (B := Localization.AtPrime Qp) Qp.primeCompl (Dpoly b)
  have hdet_S : IsUnit (Matrix.of fun a b : Fin (r + 1) =>
      (DS b).toFun (algebraMap (Polynomial T₀) (Localization.AtPrime Qp) (gen a))).det := by
    have hmat : (Matrix.of fun a b : Fin (r + 1) =>
        (DS b).toFun (algebraMap (Polynomial T₀) (Localization.AtPrime Qp) (gen a))).det =
        algebraMap (Polynomial T₀) (Localization.AtPrime Qp)
          (Matrix.of fun a b : Fin (r + 1) => (Dpoly b).toFun (gen a)).det := by
      simp only [Matrix.det_apply', map_sum, map_mul, map_intCast, map_prod, Matrix.of_apply]
      exact Finset.sum_congr rfl fun σ _ => congrArg (_ * ·)
        (Finset.prod_congr rfl fun i _ => hDS i (gen (σ i)))
    rw [hmat, hdet_eq, map_mul]
    refine IsUnit.mul ?_ ?_
    · exact ((hq0_unit ⟨_, hΔ⟩).map Polynomial.C).map (algebraMap _ (Localization.AtPrime Qp))
    · refine IsLocalization.map_units (Localization.AtPrime Qp)
        (⟨μhat.derivative, fun hmem => ?_⟩ : Qp.primeCompl)
      obtain ⟨v, hv⟩ := hμ'_unit_mod_J
      have h1 : (1 : Polynomial T₀) ∈ Qp := by
        have := Qp.sub_mem (Qp.mul_mem_left v hmem) (hJQp hv)
        rwa [show v * μhat.derivative - (v * μhat.derivative - 1) = 1 by ring] at this
      exact ‹Qp.IsPrime›.ne_top ((Ideal.eq_top_iff_one Qp).mpr h1)
  let JS : Ideal (Localization.AtPrime Qp) :=
    Ideal.map (algebraMap (Polynomial T₀) (Localization.AtPrime Qp)) J
  have hsp : JS =
      Ideal.span (Set.range fun a : Fin (r + 1) =>
        algebraMap (Polynomial T₀) (Localization.AtPrime Qp) (gen a)) := by
    change Ideal.map _ J = _
    rw [hJ_eq, Ideal.map_span]; congr 1; ext z; simp
  have hreg_sp := hderiv_crit (S := Localization.AtPrime Qp)
    (fun a => algebraMap (Polynomial T₀) (Localization.AtPrime Qp) (gen a))
    (fun a => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ Qp _).mpr
      (hJQp (hJ_eq ▸ Ideal.subset_span ⟨a, rfl⟩))) DS hdet_S
  have hQp_map : Ideal.map (Ideal.Quotient.mk J) Qp = Pq :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Pq
  have _ : (Ideal.map (Ideal.Quotient.mk J) Qp).IsPrime := hQp_map.symm ▸ hPq
  have h2s1 : (Ideal.span (Set.range fun a : Fin (r + 1) =>
      algebraMap (Polynomial T₀) (Localization.AtPrime Qp) (gen a))).IsTwoSided :=
    ⟨fun {_ _} ha => Ideal.mul_mem_right _ _ ha⟩
  have h2s2 : JS.IsTwoSided := ⟨fun {_ _} ha => Ideal.mul_mem_right _ _ ha⟩
  let e0 := @Ideal.quotEquivOfEq (Localization.AtPrime Qp) CommRing.toRing _ _ h2s1 h2s2 hsp.symm
  let e1 := hqloc J Qp hJQp
  let e2 : Localization.AtPrime (Ideal.map (Ideal.Quotient.mk J) Qp) ≃+*
      Localization.AtPrime Pq :=
    IsLocalization.ringEquivOfRingEquiv
      (M := (Ideal.map (Ideal.Quotient.mk J) Qp).primeCompl) (T := Pq.primeCompl)
      (Localization.AtPrime (Ideal.map (Ideal.Quotient.mk J) Qp)) (Localization.AtPrime Pq)
      (RingEquiv.refl _) (Submonoid.ext fun z => by
        rw [Submonoid.mem_map]; constructor
        · rintro ⟨w, hw, rfl⟩; show w ∉ Pq; rwa [← hQp_map]
        · intro hz; exact ⟨z, show z ∉ Ideal.map (Ideal.Quotient.mk J) Qp by rwa [hQp_map], rfl⟩)
  exact @IsRegularLocalRing.of_ringEquiv _ _ hreg_sp _ _ (e0.trans (e1.trans e2))

/-! ### C2.3: Transfer of `IsRegularAlgebra` and `IsGRing` under ring equiv & localization -/

lemma adicCompletion_ringEquiv_of_ringEquiv {A B : Type} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) :
    ∃ eHat : AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal B) B,
      eHat.toRingHom.comp (algebraMap A (AdicCompletion (maximalIdeal A) A)) =
        (algebraMap B (AdicCompletion (maximalIdeal B) B)).comp e.toRingHom := by
  have hm_le {X Y : Type} [CommRing X] [CommRing Y] [IsLocalRing X] [IsLocalRing Y]
      (f : X ≃+* Y) (n : ℕ) :
      maximalIdeal X ^ n ≤ Ideal.comap f.toRingHom (maximalIdeal Y ^ n) := by
    have h1 : maximalIdeal X ≤ Ideal.comap f.toRingHom (maximalIdeal Y) := fun x hx =>
      mem_nonunits_iff.mpr fun ⟨u, hu⟩ => mem_nonunits_iff.mp hx
        ⟨⟨f.symm u.val, f.symm u.inv, by rw [← map_mul, u.val_inv, map_one],
          by rw [← map_mul, u.inv_val, map_one]⟩,
          by change f.symm u.val = x; change u.val = f x at hu; rw [hu, f.symm_apply_apply]⟩
    induction n with
    | zero => simp
    | succ n ih =>
      intro z hz; rw [pow_succ'] at hz
      refine Submodule.mul_induction_on hz
        (fun a ha b hb => by
          rw [Ideal.mem_comap, map_mul, pow_succ']; exact Submodule.mul_mem_mul (h1 ha) (ih hb))
        (fun a b ha hb => by rw [Ideal.mem_comap, map_add]; exact Submodule.add_mem _ ha hb)
  let mkHom {X Y : Type} [CommRing X] [CommRing Y] [IsLocalRing X] [IsLocalRing Y]
      (f : X ≃+* Y) :
      AdicCompletion (maximalIdeal X) X →+* AdicCompletion (maximalIdeal Y) Y :=
    AdicCompletion.liftRingHom (maximalIdeal Y)
      (fun n => (Ideal.Quotient.lift (maximalIdeal X ^ n)
        ((Ideal.Quotient.mk (maximalIdeal Y ^ n)).comp f.toRingHom)
        (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hm_le f n hx))).comp
          (AdicCompletion.evalₐ (maximalIdeal X) n).toRingHom)
      (fun {a b} hab => by
        ext z
        obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (z.1 b)
        have htr := z.2 hab
        have hzb : AdicCompletion.evalₐ (maximalIdeal X) b z =
            Ideal.Quotient.mk (maximalIdeal X ^ b) r := by
          change (Ideal.quotientEquivAlgOfEq X (Ideal.mul_top _)) (z.1 b) = _; rw [← hr]; rfl
        have hza : AdicCompletion.evalₐ (maximalIdeal X) a z =
            Ideal.Quotient.mk (maximalIdeal X ^ a) r := by
          change (Ideal.quotientEquivAlgOfEq X (Ideal.mul_top _)) (z.1 a) = _
          rw [← htr, ← hr]; rfl
        change Ideal.Quotient.factorPow (maximalIdeal Y) hab
          ((Ideal.Quotient.lift (maximalIdeal X ^ b)
            ((Ideal.Quotient.mk (maximalIdeal Y ^ b)).comp f.toRingHom)
            (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hm_le f b hx)))
            (AdicCompletion.evalₐ (maximalIdeal X) b z)) =
          (Ideal.Quotient.lift (maximalIdeal X ^ a)
            ((Ideal.Quotient.mk (maximalIdeal Y ^ a)).comp f.toRingHom)
            (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hm_le f a hx)))
            (AdicCompletion.evalₐ (maximalIdeal X) a z)
        rw [hzb, hza]; rfl)
  have hmk : ∀ {U V : Type} [CommRing U] [CommRing V] [IsLocalRing U] [IsLocalRing V]
      (g : U ≃+* V) (n : ℕ) (w : AdicCompletion (maximalIdeal U) U),
      AdicCompletion.evalₐ (maximalIdeal V) n (mkHom g w) =
        Ideal.Quotient.lift (maximalIdeal U ^ n)
          ((Ideal.Quotient.mk (maximalIdeal V ^ n)).comp g.toRingHom)
          (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hm_le g n hx))
          (AdicCompletion.evalₐ (maximalIdeal U) n w) := fun g n w =>
    AdicCompletion.evalₐ_liftRingHom (maximalIdeal _) _ _ n w
  have hcomp {X Y : Type} [CommRing X] [CommRing Y] [IsLocalRing X] [IsLocalRing Y]
      (f : X ≃+* Y) (z : AdicCompletion (maximalIdeal X) X) :
      mkHom f.symm (mkHom f z) = z :=
    AdicCompletion.ext_evalₐ fun n => by
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ n z)
      rw [hmk f.symm n, hmk f n, ← hx]
      exact congrArg (Ideal.Quotient.mk _) (f.symm_apply_apply x)
  refine ⟨{ mkHom e with invFun := mkHom e.symm, left_inv := hcomp e, right_inv := hcomp e.symm },
    RingHom.ext fun a => AdicCompletion.ext_evalₐ fun n => ?_⟩
  change AdicCompletion.evalₐ (maximalIdeal B) n (mkHom e (AdicCompletion.of _ A a)) =
    AdicCompletion.evalₐ (maximalIdeal B) n (AdicCompletion.of _ B (e a))
  rw [hmk e n, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of]; rfl

private noncomputable def tensorRingEquiv {K₁ K₂ A₁ A₂ B₁ B₂ : Type}
    [CommRing K₁] [CommRing K₂] [CommRing A₁] [CommRing A₂] [CommRing B₁] [CommRing B₂]
    [Algebra K₁ A₁] [Algebra K₂ A₂] [Algebra K₁ B₁] [Algebra K₂ B₂]
    (eK : K₁ ≃+* K₂) (eA : A₁ ≃+* A₂) (eB : B₁ ≃+* B₂)
    (hA : ∀ k : K₁, eA (algebraMap K₁ A₁ k) = algebraMap K₂ A₂ (eK k))
    (hB : ∀ k : K₁, eB (algebraMap K₁ B₁ k) = algebraMap K₂ B₂ (eK k)) :
    (A₁ ⊗[K₁] B₁) ≃+* (A₂ ⊗[K₂] B₂) := by
  let mkMap {U₁ U₂ V₁ V₂ W₁ W₂ : Type}
      [CommRing U₁] [CommRing U₂] [CommRing V₁] [CommRing V₂] [CommRing W₁] [CommRing W₂]
      [Algebra U₁ V₁] [Algebra U₂ V₂] [Algebra U₁ W₁] [Algebra U₂ W₂]
      (fU : U₁ →+* U₂) (fV : V₁ →+* V₂) (fW : W₁ →+* W₂)
      (hfV : ∀ u, fV (algebraMap U₁ V₁ u) = algebraMap U₂ V₂ (fU u))
      (hfW : ∀ u, fW (algebraMap U₁ W₁ u) = algebraMap U₂ W₂ (fU u)) :
      (V₁ ⊗[U₁] W₁) →+* (V₂ ⊗[U₂] W₂) := by
    let _ : Algebra U₁ (V₂ ⊗[U₂] W₂) :=
      RingHom.toAlgebra ((algebraMap U₂ (V₂ ⊗[U₂] W₂)).comp fU)
    exact (Algebra.TensorProduct.lift
      { toRingHom := Algebra.TensorProduct.includeLeftRingHom.comp fV
        commutes' := fun u => congrArg (· ⊗ₜ[U₂] (1 : W₂)) (hfV u) }
      { toRingHom := Algebra.TensorProduct.includeRight.toRingHom.comp fW
        commutes' := fun u => by
          change (1 : V₂) ⊗ₜ[U₂] fW (algebraMap U₁ W₁ u) = algebraMap U₂ V₂ (fU u) ⊗ₜ[U₂] (1 : W₂)
          rw [hfW u, Algebra.algebraMap_eq_smul_one (fU u), ← TensorProduct.smul_tmul,
            Algebra.smul_def, mul_one] }
      (fun _ _ => mul_comm _ _)).toRingHom
  have hmk_tmul {U₁ U₂ V₁ V₂ W₁ W₂ : Type}
      [CommRing U₁] [CommRing U₂] [CommRing V₁] [CommRing V₂] [CommRing W₁] [CommRing W₂]
      [Algebra U₁ V₁] [Algebra U₂ V₂] [Algebra U₁ W₁] [Algebra U₂ W₂]
      (fU : U₁ →+* U₂) (fV : V₁ →+* V₂) (fW : W₁ →+* W₂)
      (hfV : ∀ u, fV (algebraMap U₁ V₁ u) = algebraMap U₂ V₂ (fU u))
      (hfW : ∀ u, fW (algebraMap U₁ W₁ u) = algebraMap U₂ W₂ (fU u))
      (v : V₁) (w : W₁) :
      mkMap fU fV fW hfV hfW (v ⊗ₜ[U₁] w) = fV v ⊗ₜ[U₂] fW w := by
    change (fV v ⊗ₜ[U₂] (1 : W₂)) * ((1 : V₂) ⊗ₜ[U₂] fW w) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hA' : ∀ k₂, eA.symm (algebraMap K₂ A₂ k₂) = algebraMap K₁ A₁ (eK.symm k₂) := fun k₂ =>
    eA.injective ((eA.apply_symm_apply _).trans
      ((hA (eK.symm k₂)).trans (congrArg (algebraMap K₂ A₂) (eK.apply_symm_apply k₂))).symm)
  have hB' : ∀ k₂, eB.symm (algebraMap K₂ B₂ k₂) = algebraMap K₁ B₁ (eK.symm k₂) := fun k₂ =>
    eB.injective ((eB.apply_symm_apply _).trans
      ((hB (eK.symm k₂)).trans (congrArg (algebraMap K₂ B₂) (eK.apply_symm_apply k₂))).symm)
  let fwd := mkMap eK.toRingHom eA.toRingHom eB.toRingHom hA hB
  let bwd := mkMap eK.symm.toRingHom eA.symm.toRingHom eB.symm.toRingHom hA' hB'
  exact { fwd with
    invFun := bwd
    left_inv := fun z => z.induction_on
      (by change bwd (fwd 0) = 0; rw [map_zero, map_zero])
      (fun a b => by
        change bwd (fwd (a ⊗ₜ[K₁] b)) = _
        rw [hmk_tmul _ _ _ hA hB, hmk_tmul _ _ _ hA' hB']
        exact congrArg₂ _ (eA.symm_apply_apply a) (eB.symm_apply_apply b))
      (fun x y hx hy => by
        change bwd (fwd (x + y)) = _; rw [map_add, map_add]; exact congrArg₂ (· + ·) hx hy)
    right_inv := fun z => z.induction_on
      (by change fwd (bwd 0) = 0; rw [map_zero, map_zero])
      (fun a b => by
        change fwd (bwd (a ⊗ₜ[K₂] b)) = _
        rw [hmk_tmul _ _ _ hA' hB', hmk_tmul _ _ _ hA hB]
        exact congrArg₂ _ (eA.apply_symm_apply a) (eB.apply_symm_apply b))
      (fun x y hx hy => by
        change fwd (bwd (x + y)) = _; rw [map_add, map_add]; exact congrArg₂ (· + ·) hx hy) }

lemma isRegularAlgebra_of_ringEquiv {R₁ S₁ R₂ S₂ : Type} [CommRing R₁] [CommRing S₁]
    [CommRing R₂] [CommRing S₂] [Algebra R₁ S₁] [Algebra R₂ S₂]
    (heq_reg : ∀ {A B : Type} [CommRing A] [CommRing B] [IsRegularRing A],
      (A ≃+* B) → IsRegularRing B)
    (eR : R₁ ≃+* R₂) (eS : S₁ ≃+* S₂)
    (hcomm : eS.toRingHom.comp (algebraMap R₁ S₁) = (algebraMap R₂ S₂).comp eR.toRingHom)
    (h1 : IsRegularAlgebra R₁ S₁) : IsRegularAlgebra R₂ S₂ := by
  refine ⟨?_, fun p₂ hp₂ L _ _ hfinL => ?_⟩
  · -- Flatness transfers along `(eR, eS)` via `Module.Flat.iff_rTensor_injective'` or equiv!
    let _ : Algebra R₁ R₂ := eR.toRingHom.toAlgebra
    let _ : Algebra R₁ S₂ := ((algebraMap R₂ S₂).comp eR.toRingHom).toAlgebra
    have _ : IsScalarTower R₁ R₂ S₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have heS_lin : S₁ ≃ₗ[R₁] S₂ :=
      { eS.toAddEquiv with
        map_smul' := fun r s => by
          have hr : eS (algebraMap R₁ S₁ r) = algebraMap R₂ S₂ (eR r) :=
            RingHom.congr_fun hcomm r
          have h1 : eS.toAddEquiv.toFun (r • s) = eS (algebraMap R₁ S₁ r) * eS s := by
            change eS (r • s) = _; rw [Algebra.smul_def, map_mul]
          rw [h1, hr]; rfl }
    have _ : Module.Flat R₁ S₁ := h1.1
    have hflat1 : Module.Flat R₁ S₂ := Module.Flat.of_linearEquiv heS_lin.symm
    refine Module.Flat.iff_lTensor_injective'.mpr fun I₂ => ?_
    let I₁ : Ideal R₁ := Ideal.comap eR.toRingHom I₂
    have hinj1 := Module.Flat.lTensor_preserves_injective_linearMap (M := S₂) I₁.subtype
      Subtype.val_injective
    let eI : I₁ ≃ₗ[R₁] I₂ :=
      { toFun := fun x => ⟨eR x.1, x.2⟩
        invFun := fun y => ⟨eR.symm y.1, by
          change eR (eR.symm y.1) ∈ I₂; rw [eR.apply_symm_apply]; exact y.2⟩
        left_inv := fun x => Subtype.ext (eR.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (eR.apply_symm_apply y.1)
        map_add' := fun x y => Subtype.ext (map_add eR x.1 y.1)
        map_smul' := fun r x => Subtype.ext (map_mul eR r x.1) }
    let bI : S₂ →+ I₁ →+ (S₂ ⊗[R₂] I₂) :=
      { toFun := fun s =>
          { toFun := fun x => s ⊗ₜ[R₂] eI x
            map_zero' := by rw [map_zero, TensorProduct.tmul_zero]
            map_add' := fun x y => by rw [map_add, TensorProduct.tmul_add] }
        map_zero' := AddMonoidHom.ext fun x => TensorProduct.zero_tmul _ _
        map_add' := fun s t => AddMonoidHom.ext fun x => TensorProduct.add_tmul s t (eI x) }
    have hr1_smul : ∀ (r : R₁) (s : S₂), r • s = eR r • s := fun r s => by
      rw [Algebra.smul_def, Algebra.smul_def]; rfl
    have hr2_smul : ∀ (r₂ : R₂) (s : S₂), r₂ • s = eR.symm r₂ • s := fun r₂ s => by
      rw [hr1_smul, eR.apply_symm_apply]
    let tI : (S₂ ⊗[R₁] I₁) →+ (S₂ ⊗[R₂] I₂) :=
      TensorProduct.liftAddHom bI (fun r s x => by
        change (r • s) ⊗ₜ[R₂] eI x = s ⊗ₜ[R₂] eI (r • x)
        have he : eI (r • x) = eR r • eI x := Subtype.ext (map_mul eR r x.1)
        rw [hr1_smul, he, TensorProduct.smul_tmul])
    let bI_inv : S₂ →+ I₂ →+ (S₂ ⊗[R₁] I₁) :=
      { toFun := fun s =>
          { toFun := fun y => s ⊗ₜ[R₁] eI.symm y
            map_zero' := by rw [map_zero, TensorProduct.tmul_zero]
            map_add' := fun x y => by rw [map_add, TensorProduct.tmul_add] }
        map_zero' := AddMonoidHom.ext fun y => TensorProduct.zero_tmul _ _
        map_add' := fun s t => AddMonoidHom.ext fun y => TensorProduct.add_tmul s t _ }
    let tI_inv : (S₂ ⊗[R₂] I₂) →+ (S₂ ⊗[R₁] I₁) :=
      TensorProduct.liftAddHom bI_inv (fun r₂ s y => by
        change (r₂ • s) ⊗ₜ[R₁] eI.symm y = s ⊗ₜ[R₁] eI.symm (r₂ • y)
        have hsm : eI.symm (r₂ • y) = eR.symm r₂ • eI.symm y :=
          Subtype.ext (map_mul eR.symm r₂ y.1)
        rw [hsm, hr2_smul, TensorProduct.smul_tmul])
    have htI_inv : ∀ u, tI (tI_inv u) = u := fun u =>
      u.induction_on (by simp) (fun s y => by change s ⊗ₜ[R₂] eI (eI.symm y) = _; simp)
        (fun a b ha hb => by rw [map_add, map_add, ha, hb])
    let bR_inv : S₂ →+ R₂ →+ (S₂ ⊗[R₁] R₁) :=
      { toFun := fun s =>
          { toFun := fun r₂ => s ⊗ₜ[R₁] eR.symm r₂
            map_zero' := by rw [map_zero, TensorProduct.tmul_zero]
            map_add' := fun x y => by rw [map_add, TensorProduct.tmul_add] }
        map_zero' := AddMonoidHom.ext fun _ => TensorProduct.zero_tmul _ _
        map_add' := fun s t => AddMonoidHom.ext fun _ => TensorProduct.add_tmul s t _ }
    let tR_inv : (S₂ ⊗[R₂] R₂) →+ (S₂ ⊗[R₁] R₁) :=
      TensorProduct.liftAddHom bR_inv (fun r₂ s y => by
        change (r₂ • s) ⊗ₜ[R₁] eR.symm y = s ⊗ₜ[R₁] eR.symm (r₂ • y)
        rw [smul_eq_mul, map_mul, ← smul_eq_mul, hr2_smul, TensorProduct.smul_tmul])
    have hsq : ∀ u : S₂ ⊗[R₂] I₂,
        (I₁.subtype.lTensor S₂) (tI_inv u) = tR_inv ((I₂.subtype.lTensor S₂) u) := fun u =>
      u.induction_on (by simp) (fun s y => rfl)
        (fun a b ha hb => by simp only [map_add, ha, hb])
    intro u₁ u₂ hu
    have h12 : tI_inv u₁ = tI_inv u₂ := hinj1 (by rw [hsq, hsq, hu])
    rw [← htI_inv u₁, ← htI_inv u₂, h12]
  · let p₁ : Ideal R₁ := Ideal.comap eR.toRingHom p₂
    have _ : p₁.IsPrime := hp₂.comap _
    let eLocP : Localization.AtPrime p₁ ≃+* Localization.AtPrime p₂ :=
      IsLocalization.ringEquivOfRingEquiv (M := p₁.primeCompl) (T := p₂.primeCompl)
        (Localization.AtPrime p₁) (Localization.AtPrime p₂) eR
        (Submonoid.ext fun y => by
          rw [Submonoid.mem_map]
          exact ⟨fun ⟨x, hx, hxy⟩ hm => hx (show eR x ∈ p₂ by rwa [show eR x = y from hxy]),
            fun hy => ⟨eR.symm y, fun hm => hy (by
              change eR (eR.symm y) ∈ p₂ at hm; rwa [eR.apply_symm_apply] at hm),
              eR.apply_symm_apply y⟩⟩)
    let eκ : p₁.ResidueField ≃+* p₂.ResidueField := by
      have hm_eq : ∀ {X Y : Type} [CommRing X] [CommRing Y] [IsLocalRing X] [IsLocalRing Y]
          (f : X ≃+* Y) (x : X), x ∈ maximalIdeal X → f x ∈ maximalIdeal Y := fun f x hx =>
        mem_nonunits_iff.mpr fun ⟨u, hu⟩ => mem_nonunits_iff.mp hx
          ⟨⟨f.symm u.val, f.symm u.inv, by rw [← map_mul, u.val_inv, map_one],
            by rw [← map_mul, u.inv_val, map_one]⟩,
            by change f.symm u.val = x; change u.val = f x at hu; rw [hu, f.symm_apply_apply]⟩
      let fw : p₁.ResidueField →+* p₂.ResidueField :=
        Ideal.Quotient.lift _ ((residue _).comp eLocP.toRingHom)
          (fun x hx => (residue_eq_zero_iff _).mpr (hm_eq eLocP x hx))
      let bw : p₂.ResidueField →+* p₁.ResidueField :=
        Ideal.Quotient.lift _ ((residue _).comp eLocP.symm.toRingHom)
          (fun y hy => (residue_eq_zero_iff _).mpr (hm_eq eLocP.symm y hy))
      exact { fw with
        invFun := bw
        left_inv := fun q => by
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
          exact congrArg (residue _) (eLocP.symm_apply_apply x)
        right_inv := fun q => by
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
          exact congrArg (residue _) (eLocP.apply_symm_apply y) }
    let algL2 : Algebra p₂.ResidueField L := ‹_›
    let algL1 : Algebra p₁.ResidueField L :=
      RingHom.toAlgebra ((@algebraMap p₂.ResidueField L _ _ algL2).comp eκ.toRingHom)
    obtain ⟨s, hs⟩ := hfinL.fg_top
    have hfin1 : @Module.Finite p₁.ResidueField L _ _ algL1.toModule := by
      let sp1 : @Submodule p₁.ResidueField L _ _ algL1.toModule :=
        @Submodule.span p₁.ResidueField L _ _ algL1.toModule (s : Set L)
      refine @id (@Module.Finite p₁.ResidueField L _ _ algL1.toModule)
        ⟨⟨s, top_unique fun l _ => ?_⟩⟩
      have hl : l ∈ Submodule.span p₂.ResidueField (s : Set L) := hs ▸ Submodule.mem_top
      refine Submodule.span_induction (hx := hl)
        (p := fun y _ => y ∈ (sp1 : Set L))
        (fun x hx => @Submodule.subset_span p₁.ResidueField L _ _ algL1.toModule (s : Set L) x hx)
        sp1.zero_mem
        (fun _ _ _ _ ha hb => sp1.add_mem ha hb)
        (fun c x _ hx => ?_)
      have hmem : (@algebraMap p₂.ResidueField L _ _ algL2) (eκ (eκ.symm c)) * x ∈
          (sp1 : Set L) := sp1.smul_mem (eκ.symm c) hx
      rw [eκ.apply_symm_apply, ← @Algebra.smul_def _ _ _ _ algL2 c x] at hmem
      exact hmem
    let _ : Algebra p₁.ResidueField L := algL1
    have _ : IsRegularRing (L ⊗[p₁.ResidueField] (p₁.ResidueField ⊗[R₁] S₁)) :=
      h1.2 p₁ L hfin1
    have heκ_alg : ∀ r : R₁, eκ (algebraMap R₁ p₁.ResidueField r) =
        algebraMap R₂ p₂.ResidueField (eR r) := fun r => by
      change residue _ (eLocP (algebraMap R₁ _ r)) = _
      rw [IsLocalization.ringEquivOfRingEquiv_eq]; rfl
    let eB := tensorRingEquiv eR eκ eS heκ_alg (fun r => RingHom.congr_fun hcomm r)
    let eF := @tensorRingEquiv p₁.ResidueField p₂.ResidueField L L _ _ _ _ _ _ _ _
      algL1 algL2 _ _ eκ (RingEquiv.refl L) eB (fun _ => rfl)
      (fun c => by
        change eB (c ⊗ₜ[R₁] (1 : S₁)) = eκ c ⊗ₜ[R₂] (1 : S₂)
        change (eκ c ⊗ₜ[R₂] (1 : S₂)) * ((1 : p₂.ResidueField) ⊗ₜ[R₂] eS 1) = _
        rw [map_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])
    exact heq_reg eF

/-- `IsGRing` is preserved under arbitrary multiplicative localization. -/
theorem isGRing_of_isLocalization {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S]
    (heq_reg : ∀ {A B : Type} [CommRing A] [CommRing B] [IsRegularRing A],
      (A ≃+* B) → IsRegularRing B)
    (hR : IsGRing R) : IsGRing S := by
  have _ : IsNoetherianRing R := hR.1
  refine ⟨IsLocalization.isNoetherianRing M S inferInstance, fun p hp => ?_⟩
  let p₀ : Ideal R := Ideal.comap (algebraMap R S) p
  have _ : p₀.IsPrime := hp.comap _
  have hle : M ≤ p₀.primeCompl := fun m hm hmp =>
    hp.ne_top (Ideal.eq_top_of_isUnit_mem p hmp (IsLocalization.map_units S ⟨m, hm⟩))
  let algRL : Algebra R (Localization.AtPrime p) :=
    ((algebraMap S (Localization.AtPrime p)).comp (algebraMap R S)).toAlgebra
  let _ : Algebra R (Localization.AtPrime p) := algRL
  have hloc : @IsLocalization R _ p₀.primeCompl (Localization.AtPrime p) _ algRL :=
    { map_units := fun ⟨s, hs⟩ => IsLocalization.map_units (Localization.AtPrime p)
        (⟨algebraMap R S s, hs⟩ : p.primeCompl)
      surj := fun z => by
        obtain ⟨⟨w, u, hu⟩, hzu⟩ := IsLocalization.surj p.primeCompl z
        obtain ⟨⟨a, m₁⟩, hwm⟩ := IsLocalization.surj M w
        obtain ⟨⟨b, m₂⟩, hum⟩ := IsLocalization.surj M u
        have hbp : b ∈ p₀.primeCompl := fun hbp =>
          (hp.mul_mem_iff_mem_or_mem.mp (hum.symm ▸ hbp)).elim hu (hle m₂.2)
        refine ⟨(a * (m₂ : R), ⟨b * (m₁ : R), p₀.primeCompl.mul_mem hbp (hle m₁.2)⟩), ?_⟩
        change z * algebraMap S _ (algebraMap R S (b * (m₁ : R))) =
          algebraMap S _ (algebraMap R S (a * (m₂ : R)))
        rw [map_mul, ← hum, show z * algebraMap S _ (u * algebraMap R S (m₂ : R) *
            algebraMap R S (m₁ : R)) = (z * algebraMap S _ u) *
            algebraMap S _ (algebraMap R S (m₁ : R)) *
            algebraMap S _ (algebraMap R S (m₂ : R)) by simp only [map_mul]; ring,
          hzu, ← map_mul, hwm, map_mul, map_mul]
      exists_of_eq := fun {a₁ a₂} h => by
        obtain ⟨⟨u, hu⟩, hu_eq⟩ := (IsLocalization.eq_iff_exists p.primeCompl _).mp h
        obtain ⟨⟨b, m⟩, hum⟩ := IsLocalization.surj M u
        have hbp : b ∈ p₀.primeCompl := fun hbp =>
          (hp.mul_mem_iff_mem_or_mem.mp (hum.symm ▸ hbp)).elim hu (hle m.2)
        have hS : algebraMap R S (b * a₁) = algebraMap R S (b * a₂) := by
          have hu1 : u * algebraMap R S a₁ = u * algebraMap R S a₂ := hu_eq
          have hum1 : u * algebraMap R S (m : R) = algebraMap R S b := hum
          simp only [map_mul, ← hum1]
          linear_combination algebraMap R S (m : R) * hu1
        obtain ⟨n, hn⟩ := (IsLocalization.eq_iff_exists M S).mp hS
        exact ⟨⟨(n : R) * b, p₀.primeCompl.mul_mem (hle n.2) hbp⟩,
          by change ((n : R) * b) * a₁ = ((n : R) * b) * a₂; linear_combination hn⟩ }
  let eR : Localization.AtPrime p₀ ≃+* Localization.AtPrime p :=
    (@IsLocalization.algEquiv R _ p₀.primeCompl (Localization.AtPrime p₀) _ _ _
      (Localization.AtPrime p) _ algRL hloc).toRingEquiv
  obtain ⟨eHat, hcomm⟩ := adicCompletion_ringEquiv_of_ringEquiv eR
  exact isRegularAlgebra_of_ringEquiv heq_reg eR eHat hcomm (hR.2 p₀)

end Mo124209SecC2

namespace Mo124209SecD

/-! ### D1: The explicit characteristic-zero polynomial localization system `(A_n, φ_n, A_∞)` -/

abbrev P3 : Type := MvPolynomial (Fin 3) ℚ
abbrev P2 : Type := MvPolynomial (Fin 2) ℚ

noncomputable def xP : P3 := MvPolynomial.X 0
noncomputable def yP : P3 := MvPolynomial.X 1
noncomputable def zP : P3 := MvPolynomial.X 2

/-- `dPoly n = ∏_{k=0}^{n-1} (x - k)`. -/
noncomputable def dPoly (n : ℕ) : P3 :=
  ∏ k ∈ Finset.range n, (xP - MvPolynomial.C (k : ℚ))

/-- `sPoly n = ∏_{k=1}^{n} (x - k) = ∏_{j=0}^{n-1} (x - (j + 1))`. -/
noncomputable def sPoly (n : ℕ) : P3 :=
  ∏ j ∈ Finset.range n, (xP - MvPolynomial.C ((j + 1 : ℕ) : ℚ))

lemma dPoly_succ (n : ℕ) :
    dPoly (n + 1) = dPoly n * (xP - MvPolynomial.C (n : ℚ)) := by
  simp [dPoly, Finset.prod_range_succ]

lemma sPoly_succ (n : ℕ) :
    sPoly (n + 1) = sPoly n * (xP - MvPolynomial.C ((n + 1 : ℕ) : ℚ)) := by
  simp [sPoly, Finset.prod_range_succ]

lemma xP_mul_sPoly (n : ℕ) : xP * sPoly n = dPoly (n + 1) := by
  induction n with
  | zero => simp [sPoly, dPoly]
  | succ m ih =>
    rw [sPoly_succ, ← mul_assoc, ih, ← dPoly_succ]

lemma dPoly_dvd_of_le {n m : ℕ} (h : n ≤ m) : dPoly n ∣ dPoly m := by
  refine ⟨∏ k ∈ Finset.Ico n m, (xP - MvPolynomial.C (k : ℚ)), ?_⟩
  simp [dPoly, Finset.prod_range_mul_prod_Ico _ h]

lemma eval_x_sub_ne_zero (k n : ℕ) (h : k < n) :
    MvPolynomial.eval (![(n : ℚ), 0, 0]) (xP - MvPolynomial.C (k : ℚ)) ≠ 0 := by
  simp only [xP, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.cons_val_zero]
  exact sub_ne_zero.mpr (by exact_mod_cast (Nat.ne_of_gt h))

lemma eval_dPoly_at_self_ne_zero (n : ℕ) :
    MvPolynomial.eval (![(n : ℚ), 0, 0]) (dPoly n) ≠ 0 := by
  rw [dPoly, map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun k hk =>
    eval_x_sub_ne_zero k n (Finset.mem_range.mp hk)

lemma dPoly_ne_zero (n : ℕ) : dPoly n ≠ 0 := fun h =>
  eval_dPoly_at_self_ne_zero n (by rw [h, map_zero])

/-- Stage ring `A_n = ℚ[x, y_n, z][dPoly(n)⁻¹]`. -/
abbrev StageRing (n : ℕ) : Type := Localization (Submonoid.powers (dPoly n))

/-- Multiplicative set `M ⊆ ℚ[x, y, z]` generated by `{x - k : k ∈ ℕ}`. -/
noncomputable def limitSubmonoid : Submonoid P3 :=
  Submonoid.closure {p : P3 | ∃ k : ℕ, p = xP - MvPolynomial.C (k : ℚ)}

/-- Limit ring `A_∞ = M⁻¹ ℚ[x, y_0, z]`. -/
abbrev LimitRing : Type := Localization limitSubmonoid

lemma x_sub_mem_limitSubmonoid (k : ℕ) :
    xP - MvPolynomial.C (k : ℚ) ∈ limitSubmonoid :=
  Submonoid.subset_closure ⟨k, rfl⟩

lemma dPoly_mem_limitSubmonoid (n : ℕ) : dPoly n ∈ limitSubmonoid := by
  rw [dPoly]
  exact limitSubmonoid.prod_mem fun k _ => x_sub_mem_limitSubmonoid k

lemma sPoly_mem_limitSubmonoid (n : ℕ) : sPoly n ∈ limitSubmonoid := by
  rw [sPoly]
  exact limitSubmonoid.prod_mem fun j _ => x_sub_mem_limitSubmonoid (j + 1)

lemma xP_mem_limitSubmonoid : xP ∈ limitSubmonoid := by
  simpa using x_sub_mem_limitSubmonoid 0

lemma limitSubmonoid_le_nonZeroDivisors : limitSubmonoid ≤ nonZeroDivisors P3 := by
  unfold limitSubmonoid; rw [Submonoid.closure_le]
  rintro _ ⟨k, rfl⟩
  refine mem_nonZeroDivisors_of_ne_zero fun h => ?_
  exact eval_x_sub_ne_zero k (k + 1) (Nat.lt_succ_self k) (by rw [h, map_zero])

instance instIsDomainStageRing (n : ℕ) : IsDomain (StageRing n) :=
  IsLocalization.isDomain_localization (by
    intro _ h; rcases h with ⟨r, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero r (dPoly_ne_zero n)))

instance instIsDomainLimitRing : IsDomain LimitRing :=
  IsLocalization.isDomain_localization limitSubmonoid_le_nonZeroDivisors

/-- Factor `∏_{j=n}^{m-1} (x - (j + 1))` connecting `y_n` to `y_m` for `n ≤ m`. -/
noncomputable def transFactor (n m : ℕ) : P3 :=
  ∏ j ∈ Finset.Ico n m, (xP - MvPolynomial.C ((j + 1 : ℕ) : ℚ))

lemma sPoly_mul_transFactor {n m : ℕ} (h : n ≤ m) :
    sPoly n * transFactor n m = sPoly m := by
  simp [sPoly, transFactor, Finset.prod_range_mul_prod_Ico _ h]

lemma transFactor_self (n : ℕ) : transFactor n n = 1 := by simp [transFactor]

lemma transFactor_mul {n m k : ℕ} (h1 : n ≤ m) (h2 : m ≤ k) :
    transFactor n m * transFactor m k = transFactor n k := by
  simp [transFactor, Finset.prod_Ico_consecutive _ h1 h2]

/-- Raw polynomial map `P3 →+* P3` for `n ≤ m`: `x ↦ x`, `y ↦ transFactor n m * y`, `z ↦ z`. -/
noncomputable def rawTrans (n m : ℕ) : P3 →+* P3 :=
  (MvPolynomial.aeval (![xP, transFactor n m * yP, zP]) : P3 →ₐ[ℚ] P3).toRingHom

lemma rawTrans_dPoly (n m k : ℕ) : rawTrans n m (dPoly k) = dPoly k := by
  simp [dPoly, rawTrans, xP]

lemma rawTrans_xP (n m : ℕ) : rawTrans n m xP = xP := by
  simp [rawTrans, xP]

lemma rawTrans_yP (n m : ℕ) : rawTrans n m yP = transFactor n m * yP := by
  simp [rawTrans, yP]

lemma rawTrans_zP (n m : ℕ) : rawTrans n m zP = zP := by
  simp [rawTrans, zP]

lemma rawTrans_transFactor (a b n m : ℕ) :
    rawTrans a b (transFactor n m) = transFactor n m := by
  simp [transFactor, rawTrans, xP]

/-- Transition ring homomorphism `transHom h : StageRing n →+* StageRing m` for `n ≤ m`. -/
noncomputable def transHom {n m : ℕ} (h : n ≤ m) : StageRing n →+* StageRing m :=
  IsLocalization.lift (M := Submonoid.powers (dPoly n))
    (g := (algebraMap P3 (StageRing m)).comp (rawTrans n m)) (by
      rintro ⟨_, ⟨r, rfl⟩⟩
      simp only [RingHom.comp_apply, map_pow, rawTrans_dPoly]
      refine IsUnit.pow r ?_
      exact isUnit_of_dvd_unit (map_dvd _ (dPoly_dvd_of_le h))
        (IsLocalization.map_units (StageRing m) (⟨dPoly m, 1, pow_one _⟩ : Submonoid.powers (dPoly m))))

lemma transHom_id (n : ℕ) : transHom (le_refl n) = RingHom.id (StageRing n) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (dPoly n))
  apply MvPolynomial.ringHom_ext
  · intro q; simp [transHom, rawTrans]
  · intro i
    fin_cases i <;> simp [transHom, rawTrans, xP, yP, zP, transFactor_self]

lemma transHom_comp {n m k : ℕ} (h1 : n ≤ m) (h2 : m ≤ k) :
    (transHom h2).comp (transHom h1) = transHom (le_trans h1 h2) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (dPoly n))
  apply MvPolynomial.ringHom_ext
  · intro q; simp [transHom, rawTrans]
  · intro i
    fin_cases i
    · simp [transHom, rawTrans, xP]
    · change transHom h2 (transHom h1 (algebraMap P3 (StageRing n) yP)) =
        transHom (le_trans h1 h2) (algebraMap P3 (StageRing n) yP)
      have h1y : transHom h1 (algebraMap P3 (StageRing n) yP) =
          algebraMap P3 (StageRing m) (transFactor n m * yP) := by simp [transHom, rawTrans_yP]
      have h2t : transHom h2 (algebraMap P3 (StageRing m) (transFactor n m)) =
          algebraMap P3 (StageRing k) (transFactor n m) := by simp [transHom, rawTrans_transFactor]
      have h2y : transHom h2 (algebraMap P3 (StageRing m) yP) =
          algebraMap P3 (StageRing k) (transFactor m k * yP) := by simp [transHom, rawTrans_yP]
      have h3y : transHom (le_trans h1 h2) (algebraMap P3 (StageRing n) yP) =
          algebraMap P3 (StageRing k) (transFactor n k * yP) := by simp [transHom, rawTrans_yP]
      rw [h1y, map_mul, map_mul, h2t, h2y, h3y, ← map_mul, ← mul_assoc, transFactor_mul h1 h2]
    · simp [transHom, rawTrans, zP]

/-- Canonical cocone leg `toLimit n : StageRing n →+* LimitRing` sending `y_n ↦ y_0 / sPoly n`. -/
noncomputable def rawToLimit (n : ℕ) : P3 →+* LimitRing :=
  (MvPolynomial.aeval
    (![algebraMap P3 LimitRing xP,
       IsLocalization.mk' LimitRing yP ⟨sPoly n, sPoly_mem_limitSubmonoid n⟩,
       algebraMap P3 LimitRing zP]) : P3 →ₐ[ℚ] LimitRing).toRingHom

noncomputable def toLimit (n : ℕ) : StageRing n →+* LimitRing :=
  IsLocalization.lift (M := Submonoid.powers (dPoly n)) (g := rawToLimit n) (by
    rintro ⟨_, ⟨r, rfl⟩⟩
    have hd : rawToLimit n (dPoly n) = algebraMap P3 LimitRing (dPoly n) := by
      simp [rawToLimit, dPoly, xP]
    rw [map_pow, hd]
    exact (IsLocalization.map_units LimitRing ⟨dPoly n, dPoly_mem_limitSubmonoid n⟩).pow r)

lemma toLimit_comp_transHom {n m : ℕ} (h : n ≤ m) :
    (toLimit m).comp (transHom h) = toLimit n := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (dPoly n))
  apply MvPolynomial.ringHom_ext
  · intro q; simp [toLimit, transHom, rawToLimit, rawTrans]
  · intro i
    fin_cases i
    · simp [toLimit, transHom, rawToLimit, rawTrans, xP]
    · change toLimit m (transHom h (algebraMap P3 (StageRing n) yP)) =
        toLimit n (algebraMap P3 (StageRing n) yP)
      simp only [transHom, toLimit, IsLocalization.lift_eq, RingHom.comp_apply, rawTrans_yP,
        map_mul]
      have htf : rawToLimit m (transFactor n m) = algebraMap P3 LimitRing (transFactor n m) := by
        simp [rawToLimit, transFactor, xP]
      have hy : ∀ k, rawToLimit k yP =
          IsLocalization.mk' LimitRing yP ⟨sPoly k, sPoly_mem_limitSubmonoid k⟩ := fun k => by
        simp [rawToLimit, yP]
      rw [htf, hy m, hy n, ← IsLocalization.mk'_one (M := limitSubmonoid) LimitRing (transFactor n m), ← IsLocalization.mk'_mul, IsLocalization.eq]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, ← sPoly_mul_transFactor h]
      ring
    · simp [toLimit, transHom, rawToLimit, rawTrans, zP]

lemma toLimit_injective (n : ℕ) : Function.Injective (toLimit n) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  obtain ⟨f, ⟨_, r, rfl⟩, hw_eq⟩ :=
    IsLocalization.exists_mk'_eq (Submonoid.powers (dPoly n)) w
  rw [← hw_eq] at hw ⊢
  have hu : IsUnit (toLimit n (algebraMap P3 (StageRing n) (dPoly n ^ r))) :=
    (IsLocalization.map_units (StageRing n) (⟨dPoly n ^ r, r, rfl⟩ : Submonoid.powers (dPoly n))).map (toLimit n)
  have hf0 : rawToLimit n f = 0 := by
    have hmul : toLimit n (IsLocalization.mk' (StageRing n) f (⟨dPoly n ^ r, r, rfl⟩ : Submonoid.powers (dPoly n))) *
        toLimit n (algebraMap P3 (StageRing n) (dPoly n ^ r)) = rawToLimit n f := by
      rw [← map_mul, IsLocalization.mk'_spec, toLimit, IsLocalization.lift_eq]
    rw [hw, zero_mul] at hmul
    exact hmul.symm
  -- Homogenize by multiplying `rawToLimit n f` by `(sPoly n)^(totalDegree f)`:
  let D := f.totalDegree
  have hhom : algebraMap P3 LimitRing
      ((MvPolynomial.aeval (![xP, yP, zP]) : P3 →ₐ[ℚ] P3)
        (∑ d ∈ f.support, MvPolynomial.monomial d (MvPolynomial.coeff d f) *
          sPoly n ^ (D - d 1))) = 0 := by
    have hval : algebraMap P3 LimitRing (sPoly n ^ D) * rawToLimit n f =
        algebraMap P3 LimitRing
          (∑ d ∈ f.support, MvPolynomial.monomial d (MvPolynomial.coeff d f) *
            sPoly n ^ (D - d 1)) := by
      conv_lhs => rw [f.as_sum]
      rw [map_sum, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 : d 1 ≤ D := by
        have h1 : d 1 ≤ d.sum (fun _ e => e) :=
          (Finset.single_le_sum (f := fun i : Fin 3 => d i) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ 1)).trans (le_of_eq (Finset.sum_subset (Finset.subset_univ d.support)
              (fun i _ hi => Finsupp.notMem_support_iff.mp hi)).symm)
        exact h1.trans (Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ e => e) hd)
      have hsplit : sPoly n ^ D = sPoly n ^ (D - d 1) * sPoly n ^ d 1 := by
        rw [← pow_add, Nat.sub_add_cancel hd1]
      have hmon : MvPolynomial.monomial d (MvPolynomial.coeff d f) =
          MvPolynomial.C (MvPolynomial.coeff d f) *
            xP ^ d 0 * yP ^ d 1 * zP ^ d 2 := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod]
        have hsub : d.support ⊆ Finset.univ := Finset.subset_univ _
        rw [Finset.prod_subset hsub (fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi]),
          Fin.prod_univ_three]
        simp [xP, yP, zP, mul_assoc]
      have hrx : rawToLimit n xP = algebraMap P3 LimitRing xP := by simp [rawToLimit, xP]
      have hrz : rawToLimit n zP = algebraMap P3 LimitRing zP := by simp [rawToLimit, zP]
      have hry : rawToLimit n yP =
          IsLocalization.mk' LimitRing yP ⟨sPoly n, sPoly_mem_limitSubmonoid n⟩ := by
        simp [rawToLimit, yP]
      have hrc : rawToLimit n (MvPolynomial.C (MvPolynomial.coeff d f)) =
          algebraMap P3 LimitRing (MvPolynomial.C (MvPolynomial.coeff d f)) := by
        change (MvPolynomial.aeval _ : P3 →ₐ[ℚ] LimitRing) (algebraMap ℚ P3 _) =
          algebraMap ℚ LimitRing _
        exact AlgHom.commutes _ _
      have hcancel : algebraMap P3 LimitRing (sPoly n) ^ d 1 * (rawToLimit n yP) ^ d 1 =
          algebraMap P3 LimitRing yP ^ d 1 := by
        rw [hry, ← mul_pow, mul_comm, IsLocalization.mk'_spec]
      rw [hmon, hsplit]
      simp only [map_mul, map_pow, hrc, hrx, hrz]
      linear_combination (algebraMap P3 LimitRing (sPoly n) ^ (D - d 1) *
        algebraMap P3 LimitRing (MvPolynomial.C (MvPolynomial.coeff d f)) *
        algebraMap P3 LimitRing xP ^ d 0 *
        algebraMap P3 LimitRing zP ^ d 2) * hcancel
    simp only [map_sum, map_mul]
    have hid : (MvPolynomial.aeval (![xP, yP, zP]) : P3 →ₐ[ℚ] P3) = AlgHom.id ℚ P3 := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [xP, yP, zP]
    simp only [hid, AlgHom.id_apply, ← map_mul, ← map_sum, ← hval, hf0, mul_zero]
  have hinj_lim : Function.Injective (algebraMap P3 LimitRing) :=
    IsLocalization.injective LimitRing limitSubmonoid_le_nonZeroDivisors
  simp only [show (MvPolynomial.aeval (![xP, yP, zP]) : P3 →ₐ[ℚ] P3) = AlgHom.id ℚ P3 from by
    apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [xP, yP, zP],
    AlgHom.id_apply] at hhom
  have hpoly0 := hinj_lim (hhom.trans (map_zero _).symm)
  -- Separate by `(d 1, d 2)`: `sPoly n` depends only on `X 0`!
  have hf_eq0 : f = 0 := by
    by_contra hne
    -- Interpret in `ℚ[x][y, z]`: for each `(e₁, e₂)`, sum over `e₀` of `coeff (e₀,e₁,e₂) f * x^e₀ * sPoly n^(D - e₁) = 0`,
    -- and since `sPoly n ≠ 0` in the domain `P3`, divide out `sPoly n^(D - e₁)`!
    obtain ⟨d₀, hd₀⟩ := MvPolynomial.support_nonempty.mpr hne
    have hs_ne : sPoly n ≠ 0 := by
      intro hs
      have := xP_mul_sPoly n; rw [hs, mul_zero] at this
      exact dPoly_ne_zero (n + 1) this.symm
    let slice : P3 := ∑ d ∈ f.support.filter (fun d => d 1 = d₀ 1 ∧ d 2 = d₀ 2),
      MvPolynomial.monomial d (MvPolynomial.coeff d f)
    have hslice_mul : slice * sPoly n ^ (D - d₀ 1) = 0 := by
      -- Every monomial in `sPoly n ^ k` has `deg_1 = 0` and `deg_2 = 0`!
      have hs_supp : ∀ (k : ℕ) (e : Fin 3 →₀ ℕ),
          e ∈ (sPoly n ^ k).support → e 1 = 0 ∧ e 2 = 0 := by
        have hlin : ∀ (m : ℕ) (p : P3), (∀ e ∈ p.support, e 1 = 0 ∧ e 2 = 0) →
            ∀ q : P3, (∀ e ∈ q.support, e 1 = 0 ∧ e 2 = 0) →
            ∀ e ∈ (p * q).support, e 1 = 0 ∧ e 2 = 0 := by
          intro _ p hp q hq e he
          obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q he)
          exact ⟨by simp [(hp e₁ he₁).1, (hq e₂ he₂).1],
                 by simp [(hp e₁ he₁).2, (hq e₂ he₂).2]⟩
        have h1 : ∀ e ∈ (sPoly n).support, e 1 = 0 ∧ e 2 = 0 := by
          rw [sPoly]
          generalize Finset.range n = S
          induction S using Finset.induction_on with
          | empty =>
            intro e he; simp only [Finset.prod_empty] at he
            have : e = 0 := MvPolynomial.mem_support_iff.mp he |> fun h => by
              by_contra h0; exact h (by rw [MvPolynomial.coeff_one, if_neg (Ne.symm h0)])
            simp [this]
          | insert j S hj ih =>
            rw [Finset.prod_insert hj]
            refine hlin 0 _ ?_ _ ih
            intro e he
            rcases Finset.mem_union.mp ((by rw [sub_eq_add_neg] at he; simpa only [MvPolynomial.support_neg] using MvPolynomial.support_add he)) with hx | hc
            · have : e = Finsupp.single 0 1 := by
                have hne' := MvPolynomial.mem_support_iff.mp hx
                rw [xP, MvPolynomial.X, MvPolynomial.coeff_monomial] at hne'
                exact (Classical.not_not.mp fun h => hne' (if_neg h)).symm
              simp [this]
            · have : e = 0 := by
                have hne' := MvPolynomial.mem_support_iff.mp hc
                simp only [MvPolynomial.coeff_C] at hne'
                exact (Classical.not_not.mp fun h => hne' (if_neg h)).symm
              simp [this]
        intro k
        induction k with
        | zero =>
          intro e he
          have : e = 0 := by
            have hne' := MvPolynomial.mem_support_iff.mp he
            simp only [pow_zero, MvPolynomial.coeff_one] at hne'
            exact (Classical.not_not.mp fun h => hne' (if_neg h)).symm
          simp [this]
        | succ k ih =>
          intro e he; rw [pow_succ] at he; exact hlin 0 _ ih _ h1 e he
      ext e
      rw [MvPolynomial.coeff_zero]
      by_cases he : e 1 = d₀ 1 ∧ e 2 = d₀ 2
      · have hce := congrArg (MvPolynomial.coeff e) hpoly0
        rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hce
        rw [← hce, Finset.sum_mul, MvPolynomial.coeff_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d hd => ?_
        split_ifs with hd'
        · rw [hd'.1]
        · rw [MvPolynomial.coeff_mul]
          symm
          refine Finset.sum_eq_zero fun ⟨u, v⟩ huv => ?_
          rw [Finset.mem_antidiagonal] at huv
          by_cases hu : u = d
          · rw [hu] at huv ⊢
            by_cases hv : v ∈ (sPoly n ^ (D - d 1)).support
            · obtain ⟨hv1, hv2⟩ := hs_supp _ v hv
              exfalso; apply hd'
              have h1 := congrArg (fun s : Fin 3 →₀ ℕ => s 1) huv
              have h2 := congrArg (fun s : Fin 3 →₀ ℕ => s 2) huv
              simp only [Finsupp.add_apply, hv1, hv2, add_zero] at h1 h2
              exact ⟨h1.trans he.1, h2.trans he.2⟩
            · rw [MvPolynomial.notMem_support_iff.mp hv, mul_zero]
          · rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hu), zero_mul]
      · rw [Finset.sum_mul, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun d hd => ?_
        have hd' := (Finset.mem_filter.mp hd).2
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ⟨u, v⟩ huv => ?_
        rw [Finset.mem_antidiagonal] at huv
        by_cases hu : u = d
        · rw [hu] at huv ⊢
          by_cases hv : v ∈ (sPoly n ^ (D - d₀ 1)).support
          · obtain ⟨hv1, hv2⟩ := hs_supp _ v hv
            exfalso; apply he
            have h1 := congrArg (fun s : Fin 3 →₀ ℕ => s 1) huv
            have h2 := congrArg (fun s : Fin 3 →₀ ℕ => s 2) huv
            simp only [Finsupp.add_apply, hv1, hv2, add_zero] at h1 h2
            exact ⟨h1.symm.trans hd'.1, h2.symm.trans hd'.2⟩
          · rw [MvPolynomial.notMem_support_iff.mp hv, mul_zero]
        · rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hu), zero_mul]
    have hslice0 : slice = 0 :=
      (mul_eq_zero.mp hslice_mul).resolve_right (pow_ne_zero _ hs_ne)
    have hc0 := congrArg (MvPolynomial.coeff d₀) hslice0
    simp only [slice, MvPolynomial.coeff_zero, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_filter, hd₀, and_self,
      ↓reduceIte] at hc0
    exact MvPolynomial.mem_support_iff.mp hd₀ hc0
  rw [hf_eq0, IsLocalization.mk'_zero]

lemma transHom_injective {n m : ℕ} (h : n ≤ m) : Function.Injective (transHom h) :=
  Function.Injective.of_comp (f := toLimit m) (by
    change Function.Injective ((toLimit m).comp (transHom h))
    rw [toLimit_comp_transHom h]
    exact toLimit_injective n)

/-- Every element of `LimitRing` lies in the range of `toLimit n` for some `n : ℕ`. -/
lemma limitSubmonoid_dvd_dPoly_pow (m : limitSubmonoid) :
    ∃ n r : ℕ, (m : P3) ∣ dPoly n ^ r := by
  refine Submonoid.closure_induction ?_ ?_ ?_ m.2
  · rintro _ ⟨k, rfl⟩
    refine ⟨k + 1, 1, ?_⟩
    rw [pow_one, dPoly_succ]
    exact dvd_mul_left _ _
  · exact ⟨0, 0, by simp⟩
  · rintro a b _ _ ⟨n₁, r₁, h₁⟩ ⟨n₂, r₂, h₂⟩
    refine ⟨max n₁ n₂, r₁ + r₂, ?_⟩
    rw [pow_add]
    exact mul_dvd_mul
      (h₁.trans (pow_dvd_pow_of_dvd (dPoly_dvd_of_le (le_max_left _ _)) r₁))
      (h₂.trans (pow_dvd_pow_of_dvd (dPoly_dvd_of_le (le_max_right _ _)) r₂))

lemma toLimit_jointly_surjective (z : LimitRing) :
    ∃ (n : ℕ) (w : StageRing n), toLimit n w = z := by
  obtain ⟨f, m, hz_eq⟩ := IsLocalization.exists_mk'_eq limitSubmonoid z
  rw [← hz_eq]
  obtain ⟨n, r, c, hc⟩ := limitSubmonoid_dvd_dPoly_pow m
  let liftP : P3 →+* P3 :=
    (MvPolynomial.aeval (![xP, sPoly n * yP, zP]) : P3 →ₐ[ℚ] P3).toRingHom
  have hcomp : (rawToLimit n).comp liftP = algebraMap P3 LimitRing := by
    apply MvPolynomial.ringHom_ext
    · intro q
      have h1 : liftP (MvPolynomial.C q) = MvPolynomial.C q := AlgHom.commutes _ q
      change rawToLimit n (liftP (MvPolynomial.C q)) = algebraMap ℚ LimitRing q
      rw [h1]; exact AlgHom.commutes _ q
    · intro i
      fin_cases i
      · simp [rawToLimit, liftP, xP]
      · change rawToLimit n (liftP yP) = algebraMap P3 LimitRing yP
        have hl : liftP yP = sPoly n * yP := by simp [liftP, yP]
        have hs : rawToLimit n (sPoly n) = algebraMap P3 LimitRing (sPoly n) := by
          simp [rawToLimit, sPoly, xP]
        have hy : rawToLimit n yP =
            IsLocalization.mk' LimitRing yP ⟨sPoly n, sPoly_mem_limitSubmonoid n⟩ := by
          simp [rawToLimit, yP]
        rw [hl, map_mul, hs, hy, mul_comm, IsLocalization.mk'_spec]
      · simp [rawToLimit, liftP, zP]
  have hlift : rawToLimit n (liftP f) = algebraMap P3 LimitRing f := RingHom.congr_fun hcomp f
  have hlift_c : rawToLimit n (liftP c) = algebraMap P3 LimitRing c := RingHom.congr_fun hcomp c
  refine ⟨n, IsLocalization.mk' (StageRing n) (liftP (f * c)) (⟨dPoly n ^ r, r, rfl⟩ : Submonoid.powers (dPoly n)), ?_⟩
  have hd : rawToLimit n (dPoly n ^ r) = algebraMap P3 LimitRing (dPoly n ^ r) := by
    simp [rawToLimit, dPoly, xP]
  apply (IsLocalization.map_units LimitRing
    ⟨dPoly n ^ r, limitSubmonoid.pow_mem (dPoly_mem_limitSubmonoid n) r⟩).mul_left_inj.mp
  show toLimit n (IsLocalization.mk' (StageRing n) (liftP (f * c))
      (⟨dPoly n ^ r, r, rfl⟩ : Submonoid.powers (dPoly n))) *
      algebraMap P3 LimitRing (dPoly n ^ r) =
    IsLocalization.mk' LimitRing f m * algebraMap P3 LimitRing (dPoly n ^ r)
  have hlhs : toLimit n (IsLocalization.mk' (StageRing n) (liftP (f * c))
      (⟨dPoly n ^ r, r, rfl⟩ : Submonoid.powers (dPoly n))) *
      algebraMap P3 LimitRing (dPoly n ^ r) =
      algebraMap P3 LimitRing f * algebraMap P3 LimitRing c := by
    rw [← hd, show rawToLimit n (dPoly n ^ r) =
        toLimit n (algebraMap P3 (StageRing n) (dPoly n ^ r)) from
        (IsLocalization.lift_eq _ _).symm,
      ← map_mul, IsLocalization.mk'_spec, toLimit, IsLocalization.lift_eq,
      map_mul liftP, map_mul (rawToLimit n), hlift, hlift_c]
  have hrhs : IsLocalization.mk' LimitRing f m * algebraMap P3 LimitRing (dPoly n ^ r) =
      algebraMap P3 LimitRing f * algebraMap P3 LimitRing c := by
    rw [hc, map_mul, ← mul_assoc, IsLocalization.mk'_spec]
  exact hlhs.trans hrhs.symm

/-! ### D2: Colimit in `CommRingCat` and cofiltered limit in `Scheme` -/

noncomputable def ringDiagram : ℕ ⥤ CommRingCat.{0} where
  obj n := CommRingCat.of (StageRing n)
  map f := CommRingCat.ofHom (transHom (leOfHom f))
  map_id n := by ext x; simp [transHom_id]
  map_comp f g := by
    ext x
    change (transHom (leOfHom (f ≫ g))) x = ((transHom (leOfHom g)).comp (transHom (leOfHom f))) x
    rw [transHom_comp]

noncomputable def ringCocone : Limits.Cocone ringDiagram where
  pt := CommRingCat.of LimitRing
  ι :=
    { app := fun n => CommRingCat.ofHom (toLimit n)
      naturality := fun n m f => by
        ext x
        change ((toLimit m).comp (transHom (leOfHom f))) x = toLimit n x
        rw [toLimit_comp_transHom] }

private lemma ringCocone_well (s : Limits.Cocone ringDiagram)
    (z : LimitRing) (n : ℕ) (w : StageRing n) (hnw : toLimit n w = z) :
    s.ι.app (toLimit_jointly_surjective z).choose
      (toLimit_jointly_surjective z).choose_spec.choose = s.ι.app n w := by
  set n₀ := (toLimit_jointly_surjective z).choose
  set w₀ := (toLimit_jointly_surjective z).choose_spec.choose
  have h₀ : toLimit n₀ w₀ = z := (toLimit_jointly_surjective z).choose_spec.choose_spec
  let k := max n₀ n
  have heq : transHom (le_max_left n₀ n) w₀ = transHom (le_max_right n₀ n) w :=
    toLimit_injective k (by
      change ((toLimit k).comp (transHom _)) w₀ = ((toLimit k).comp (transHom _)) w
      rw [toLimit_comp_transHom, toLimit_comp_transHom, h₀, hnw])
  have hn0 : (s.ι.app k).hom (transHom (le_max_left n₀ n) w₀) = (s.ι.app n₀).hom w₀ := by
    have := congrArg CommRingCat.Hom.hom (s.ι.naturality (homOfLE (le_max_left n₀ n)))
    exact RingHom.congr_fun this w₀
  have hn1 : (s.ι.app k).hom (transHom (le_max_right n₀ n) w) = (s.ι.app n).hom w := by
    have := congrArg CommRingCat.Hom.hom (s.ι.naturality (homOfLE (le_max_right n₀ n)))
    exact RingHom.congr_fun this w
  exact hn0.symm.trans ((congrArg (s.ι.app k).hom heq).trans hn1)

noncomputable def ringCoconeIsColimit : Limits.IsColimit ringCocone where
  desc s := CommRingCat.ofHom
    { toFun := fun z =>
        s.ι.app (toLimit_jointly_surjective z).choose
          (toLimit_jointly_surjective z).choose_spec.choose
      map_one' := (ringCocone_well s 1 0 1 (map_one _)).trans (map_one (s.ι.app 0).hom)
      map_zero' := (ringCocone_well s 0 0 0 (map_zero _)).trans (map_zero (s.ι.app 0).hom)
      map_add' := fun x y => by
        obtain ⟨nx, wx, rfl⟩ := toLimit_jointly_surjective x
        obtain ⟨ny, wy, rfl⟩ := toLimit_jointly_surjective y
        let k := max nx ny
        let wx' := transHom (le_max_left nx ny) wx
        let wy' := transHom (le_max_right nx ny) wy
        have hx' : toLimit k wx' = toLimit nx wx :=
          RingHom.congr_fun (toLimit_comp_transHom (le_max_left nx ny)) wx
        have hy' : toLimit k wy' = toLimit ny wy :=
          RingHom.congr_fun (toLimit_comp_transHom (le_max_right nx ny)) wy
        rw [ringCocone_well s _ k wx' hx', ringCocone_well s _ k wy' hy',
          ringCocone_well s _ k (wx' + wy') (by rw [map_add, hx', hy'])]
        exact map_add (s.ι.app k).hom wx' wy'
      map_mul' := fun x y => by
        obtain ⟨nx, wx, rfl⟩ := toLimit_jointly_surjective x
        obtain ⟨ny, wy, rfl⟩ := toLimit_jointly_surjective y
        let k := max nx ny
        let wx' := transHom (le_max_left nx ny) wx
        let wy' := transHom (le_max_right nx ny) wy
        have hx' : toLimit k wx' = toLimit nx wx :=
          RingHom.congr_fun (toLimit_comp_transHom (le_max_left nx ny)) wx
        have hy' : toLimit k wy' = toLimit ny wy :=
          RingHom.congr_fun (toLimit_comp_transHom (le_max_right nx ny)) wy
        rw [ringCocone_well s _ k wx' hx', ringCocone_well s _ k wy' hy',
          ringCocone_well s _ k (wx' * wy') (by rw [map_mul, hx', hy'])]
        exact map_mul (s.ι.app k).hom wx' wy' }
  fac s n := by ext w; exact ringCocone_well s (toLimit n w) n w rfl
  uniq s m hm := by
    ext z
    obtain ⟨n, w, rfl⟩ := toLimit_jointly_surjective z
    have hmw : m.hom (toLimit n w) = (s.ι.app n).hom w :=
      RingHom.congr_fun (congrArg CommRingCat.Hom.hom (hm n)) w
    exact hmw.trans (ringCocone_well s _ n w rfl).symm

noncomputable def schemeDiagram : ℕᵒᵖ ⥤ AlgebraicGeometry.Scheme.{0} :=
  ringDiagram.op ⋙ AlgebraicGeometry.Scheme.Spec

noncomputable def schemeCone : Limits.Cone schemeDiagram :=
  AlgebraicGeometry.Scheme.Spec.mapCone ringCocone.op

/-- `Scheme.Spec` is a right adjoint (`ΓSpec.adjunction`), hence preserves all limits and carries
`ringCoconeIsColimit.op` to a limit cone in `Scheme.{0}`! -/
noncomputable def schemeConeIsLimit : Limits.IsLimit schemeCone :=
  Limits.isLimitOfPreserves AlgebraicGeometry.Scheme.Spec ringCoconeIsColimit.op

/-! ### D3: The regular closed subscheme `Z = V(z² - x y_0) ⊆ S` and its non-regularity on `S_n` -/

noncomputable def gElem : LimitRing :=
  algebraMap P3 LimitRing (zP ^ 2 - xP * yP)

noncomputable def zIdeal : Ideal LimitRing := Ideal.span {gElem}

abbrev ZRing : Type := LimitRing ⧸ zIdeal

noncomputable def limitSubmonoid2 : Submonoid P2 :=
  Submonoid.closure {p : P2 | ∃ k : ℕ, p = MvPolynomial.X 0 - MvPolynomial.C (k : ℚ)}

/-- `ZRing = A_∞ ⧸ (z² - x y_0)` is isomorphic to `M₂⁻¹ ℚ[x, z]`, hence is a regular ring! -/
noncomputable def zRingEquiv : ZRing ≃+* Localization limitSubmonoid2 := by
  let S2 := Localization limitSubmonoid2
  have hx2_mem : (MvPolynomial.X 0 : P2) ∈ limitSubmonoid2 :=
    Submonoid.subset_closure ⟨0, by simp⟩
  let fwdP : P3 →+* S2 :=
    (MvPolynomial.aeval
      (![algebraMap P2 S2 (MvPolynomial.X 0),
         IsLocalization.mk' S2 (MvPolynomial.X 1 ^ 2) ⟨MvPolynomial.X 0, hx2_mem⟩,
         algebraMap P2 S2 (MvPolynomial.X 1)]) : P3 →ₐ[ℚ] S2).toRingHom
  let fwdL : LimitRing →+* S2 :=
    IsLocalization.lift (M := limitSubmonoid) (g := fwdP) (by
      intro m
      refine Submonoid.closure_induction ?_ ?_ ?_ m.2
      · rintro _ ⟨k, rfl⟩
        have : fwdP (xP - MvPolynomial.C (k : ℚ)) =
            algebraMap P2 S2 (MvPolynomial.X 0 - MvPolynomial.C (k : ℚ)) := by
          simp [fwdP, xP]
        rw [this]
        exact IsLocalization.map_units S2 (⟨_, Submonoid.subset_closure ⟨k, rfl⟩⟩ : limitSubmonoid2)
      · simp
      · intro a b _ _ ha hb; rw [map_mul]; exact ha.mul hb)
  have hfwd_ker : zIdeal ≤ RingHom.ker fwdL := by
    rw [zIdeal, Ideal.span_le]
    rintro _ rfl
    change fwdL gElem = 0
    simp only [gElem, fwdL, IsLocalization.lift_eq, map_sub, map_pow, map_mul]
    have hx : fwdP xP = algebraMap P2 S2 (MvPolynomial.X 0) := by simp [fwdP, xP]
    have hy : fwdP yP =
        IsLocalization.mk' S2 (MvPolynomial.X 1 ^ 2) ⟨MvPolynomial.X 0, hx2_mem⟩ := by
      simp [fwdP, yP]
    have hz : fwdP zP = algebraMap P2 S2 (MvPolynomial.X 1) := by simp [fwdP, zP]
    rw [hx, hy, hz, mul_comm (algebraMap P2 S2 _), IsLocalization.mk'_spec, ← map_pow, sub_self]
  let fwd : ZRing →+* S2 := Ideal.Quotient.lift zIdeal fwdL hfwd_ker
  let bwdP : P2 →+* ZRing :=
    (MvPolynomial.aeval
      (![Ideal.Quotient.mk zIdeal (algebraMap P3 LimitRing xP),
         Ideal.Quotient.mk zIdeal (algebraMap P3 LimitRing zP)]) : P2 →ₐ[ℚ] ZRing).toRingHom
  let bwd : S2 →+* ZRing :=
    IsLocalization.lift (M := limitSubmonoid2) (g := bwdP) (by
      intro m
      refine Submonoid.closure_induction ?_ ?_ ?_ m.2
      · rintro _ ⟨k, rfl⟩
        have hb : bwdP (MvPolynomial.X 0 - MvPolynomial.C (k : ℚ)) =
            Ideal.Quotient.mk zIdeal (algebraMap P3 LimitRing (xP - MvPolynomial.C (k : ℚ))) := by
          simp [bwdP, xP]
        show IsUnit (bwdP (MvPolynomial.X 0 - MvPolynomial.C (k : ℚ)))
        rw [hb]
        exact (IsLocalization.map_units LimitRing ⟨_, x_sub_mem_limitSubmonoid k⟩).map
          (Ideal.Quotient.mk zIdeal)
      · rw [map_one]; exact isUnit_one
      · intro a b _ _ ha hb; show IsUnit (bwdP (a * b)); rw [map_mul]; exact ha.mul hb)
  have hli : Function.LeftInverse bwd fwd := fun t => by
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective t
    change (bwd.comp fwdL) w = Ideal.Quotient.mk zIdeal w
    refine RingHom.congr_fun ?_ w
    apply IsLocalization.ringHom_ext limitSubmonoid
    apply MvPolynomial.ringHom_ext
    · intro q; exact RingHom.congr_fun (Subsingleton.elim ((bwd.comp fwdL).comp ((algebraMap P3 LimitRing).comp MvPolynomial.C)) ((Ideal.Quotient.mk zIdeal).comp ((algebraMap P3 LimitRing).comp MvPolynomial.C))) q
    · intro i
      fin_cases i
      · simp [fwdL, fwdP, bwd, bwdP, xP]
      · change bwd (fwdL (algebraMap P3 LimitRing yP)) =
          Ideal.Quotient.mk zIdeal (algebraMap P3 LimitRing yP)
        have hy : fwdL (algebraMap P3 LimitRing yP) =
            IsLocalization.mk' S2 (MvPolynomial.X 1 ^ 2) ⟨MvPolynomial.X 0, hx2_mem⟩ := by
          simp [fwdL, fwdP, yP]
        rw [hy]
        apply ((IsLocalization.map_units LimitRing ⟨xP, xP_mem_limitSubmonoid⟩).map
          (Ideal.Quotient.mk zIdeal)).mul_left_inj.mp
        have hbx : Ideal.Quotient.mk zIdeal (algebraMap P3 LimitRing xP) =
            bwd (algebraMap P2 S2 (MvPolynomial.X 0)) := by simp [bwd, bwdP]
        have hmulx : bwd (algebraMap P2 S2 (MvPolynomial.X 0)) *
            bwd (IsLocalization.mk' S2 (MvPolynomial.X 1 ^ 2) ⟨MvPolynomial.X 0, hx2_mem⟩) =
            bwdP (MvPolynomial.X 1 ^ 2) := by
          rw [← map_mul, mul_comm, IsLocalization.mk'_spec]; exact IsLocalization.lift_eq _ _
        change _ * Ideal.Quotient.mk zIdeal (algebraMap P3 LimitRing xP) = _
        rw [mul_comm (bwd _), hbx, hmulx]
        have hbz : bwdP (MvPolynomial.X 1 ^ 2) =
            Ideal.Quotient.mk zIdeal (algebraMap P3 LimitRing (zP ^ 2)) := by simp [bwdP, zP]
        rw [← hbx]
        rw [hbz, ← map_mul, ← map_mul, mul_comm yP xP]
        refine Ideal.Quotient.eq.mpr ?_
        rw [← map_sub]; exact Ideal.subset_span rfl
      · simp [fwdL, fwdP, bwd, bwdP, zP]
  have hri : Function.RightInverse bwd fwd := fun u => by
    change (fwd.comp bwd) u = RingHom.id S2 u
    refine RingHom.congr_fun ?_ u
    apply IsLocalization.ringHom_ext limitSubmonoid2
    apply MvPolynomial.ringHom_ext
    · intro q; exact RingHom.congr_fun (Subsingleton.elim ((fwd.comp bwd).comp ((algebraMap P2 S2).comp MvPolynomial.C)) ((algebraMap P2 S2).comp MvPolynomial.C)) q
    · intro i; fin_cases i
      · change fwd (bwd (algebraMap P2 S2 (MvPolynomial.X 0))) = _
        have h1 : bwd (algebraMap P2 S2 (MvPolynomial.X 0)) =
            Ideal.Quotient.mk zIdeal (algebraMap P3 LimitRing xP) := by simp [bwd, bwdP]
        rw [h1]; change fwdL (algebraMap P3 LimitRing xP) = _; simp [fwdL, fwdP, xP]
      · change fwd (bwd (algebraMap P2 S2 (MvPolynomial.X 1))) = _
        have h1 : bwd (algebraMap P2 S2 (MvPolynomial.X 1)) =
            Ideal.Quotient.mk zIdeal (algebraMap P3 LimitRing zP) := by simp [bwd, bwdP]
        rw [h1]; change fwdL (algebraMap P3 LimitRing zP) = _; simp [fwdL, fwdP, zP]
  exact { fwd with invFun := bwd, left_inv := hli, right_inv := hri }

lemma zRingEquiv_mk_xP :
    zRingEquiv (Ideal.Quotient.mk zIdeal (algebraMap P3 LimitRing xP)) =
      algebraMap P2 (Localization limitSubmonoid2) (MvPolynomial.X 0) := by
  rw [zRingEquiv]; dsimp only [RingEquiv.coe_mk, Equiv.coe_fn_mk]
  change (IsLocalization.lift (M := limitSubmonoid) _) (algebraMap P3 LimitRing xP) = _
  rw [IsLocalization.lift_eq]; simp [xP]

lemma zRingEquiv_mk_zP :
    zRingEquiv (Ideal.Quotient.mk zIdeal (algebraMap P3 LimitRing zP)) =
      algebraMap P2 (Localization limitSubmonoid2) (MvPolynomial.X 1) := by
  rw [zRingEquiv]; dsimp only [RingEquiv.coe_mk, Equiv.coe_fn_mk]
  change (IsLocalization.lift (M := limitSubmonoid) _) (algebraMap P3 LimitRing zP) = _
  rw [IsLocalization.lift_eq]; simp [zP]

lemma isRegularRing_of_isLocalization {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] [IsRegularRing R] : IsRegularRing S := by
  have _ : IsNoetherianRing S := IsLocalization.isNoetherianRing M S inferInstance
  rw [isRegularRing_iff]
  intro p hp
  let p₀ : Ideal R := Ideal.comap (algebraMap R S) p
  have _ : p₀.IsPrime := hp.comap _
  have hle : M ≤ p₀.primeCompl := fun m hm hmp =>
    hp.ne_top (Ideal.eq_top_of_isUnit_mem p hmp (IsLocalization.map_units S ⟨m, hm⟩))
  let algRL : Algebra R (Localization.AtPrime p) :=
    ((algebraMap S (Localization.AtPrime p)).comp (algebraMap R S)).toAlgebra
  let _ : Algebra R (Localization.AtPrime p) := algRL
  have hloc : @IsLocalization R _ p₀.primeCompl (Localization.AtPrime p) _ algRL :=
    { map_units := fun ⟨s, hs⟩ => IsLocalization.map_units (Localization.AtPrime p)
        (⟨algebraMap R S s, hs⟩ : p.primeCompl)
      surj := fun z => by
        obtain ⟨⟨w, u, hu⟩, hzu⟩ := IsLocalization.surj p.primeCompl z
        obtain ⟨⟨a, m₁⟩, hwm⟩ := IsLocalization.surj M w
        obtain ⟨⟨b, m₂⟩, hum⟩ := IsLocalization.surj M u
        have hbp : b ∈ p₀.primeCompl := fun hbp =>
          (hp.mul_mem_iff_mem_or_mem.mp (hum.symm ▸ hbp)).elim hu (hle m₂.2)
        refine ⟨(a * (m₂ : R), ⟨b * (m₁ : R), p₀.primeCompl.mul_mem hbp (hle m₁.2)⟩), ?_⟩
        change z * algebraMap S _ (algebraMap R S (b * (m₁ : R))) =
          algebraMap S _ (algebraMap R S (a * (m₂ : R)))
        rw [map_mul, ← hum, show z * algebraMap S _ (u * algebraMap R S (m₂ : R) *
            algebraMap R S (m₁ : R)) = (z * algebraMap S _ u) *
            algebraMap S _ (algebraMap R S (m₁ : R)) *
            algebraMap S _ (algebraMap R S (m₂ : R)) by simp only [map_mul]; ring,
          hzu, ← map_mul, hwm, map_mul, map_mul]
      exists_of_eq := fun {a₁ a₂} h => by
        obtain ⟨⟨u, hu⟩, hu_eq⟩ := (IsLocalization.eq_iff_exists p.primeCompl _).mp h
        obtain ⟨⟨b, m⟩, hum⟩ := IsLocalization.surj M u
        have hbp : b ∈ p₀.primeCompl := fun hbp =>
          (hp.mul_mem_iff_mem_or_mem.mp (hum.symm ▸ hbp)).elim hu (hle m.2)
        have hS : algebraMap R S (b * a₁) = algebraMap R S (b * a₂) := by
          simp only [map_mul, ← hum]
          linear_combination congrArg (· * algebraMap R S (m : R)) hu_eq
        obtain ⟨n, hn⟩ := (IsLocalization.eq_iff_exists M S).mp hS
        exact ⟨⟨(n : R) * b, p₀.primeCompl.mul_mem (hle n.2) hbp⟩,
          by change ((n : R) * b) * a₁ = ((n : R) * b) * a₂; linear_combination hn⟩ }
  let e : Localization.AtPrime p₀ ≃+* Localization.AtPrime p :=
    (@IsLocalization.algEquiv R _ p₀.primeCompl (Localization.AtPrime p₀) _ _ _
      (Localization.AtPrime p) _ algRL hloc).toRingEquiv
  have _ : IsRegularLocalRing (Localization.AtPrime p₀) := isRegularRing_iff.mp inferInstance p₀
  exact IsRegularLocalRing.of_ringEquiv e

lemma isRegularRing_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsRegularRing R] (e : R ≃+* S) : IsRegularRing S := by
  have _ : IsNoetherianRing S := isNoetherianRing_of_ringEquiv R e
  rw [isRegularRing_iff]
  intro p hp
  let p₀ : Ideal R := Ideal.comap e.toRingHom p
  have _ : p₀.IsPrime := hp.comap _
  have _ : IsRegularLocalRing (Localization.AtPrime p₀) := isRegularRing_iff.mp inferInstance p₀
  let eL : Localization.AtPrime p₀ ≃+* Localization.AtPrime p :=
    IsLocalization.ringEquivOfRingEquiv (M := p₀.primeCompl) (T := p.primeCompl) (Localization.AtPrime p₀) (Localization.AtPrime p) e
      (Submonoid.ext fun y => by
        rw [Submonoid.mem_map]
        constructor
        · rintro ⟨x, hx, rfl⟩ hyp; exact hx hyp
        · intro hy; refine ⟨e.symm y, fun h => hy ?_, e.apply_symm_apply y⟩
          change e (e.symm y) ∈ p at h; rwa [e.apply_symm_apply] at h)
  exact IsRegularLocalRing.of_ringEquiv eL

instance instIsRegularRingZRing : IsRegularRing ZRing := by
  have _ : IsRegularRing P2 := inferInstance
  have _ : IsRegularRing (Localization limitSubmonoid2) :=
    isRegularRing_of_isLocalization limitSubmonoid2
  exact isRegularRing_of_ringEquiv zRingEquiv.symm

/-- Key singularity theorem: for EVERY `n : ℕ` and EVERY ideal `I` of `StageRing n` satisfying
`Ideal.map (toLimit n) I = zIdeal`, the quotient `StageRing n ⧸ I` is NOT a regular ring! -/
theorem not_isRegularRing_stage_quot (n : ℕ)
    (hqloc : ∀ (I p : Ideal (StageRing n)) [p.IsPrime] (hIp : I ≤ p),
      let pQ : Ideal (StageRing n ⧸ I) := Ideal.map (Ideal.Quotient.mk I) p
      have : pQ.IsPrime := p.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rwa [Ideal.mk_ker])
      (Localization.AtPrime p ⧸ Ideal.map (algebraMap (StageRing n) (Localization.AtPrime p)) I) ≃+*
        Localization.AtPrime pQ)
    (hfr_sq : ∀ {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
      (J : Ideal A), J ≤ IsLocalRing.maximalIdeal A ^ 2 → [IsLocalRing (A ⧸ J)] →
      Module.finrank (IsLocalRing.ResidueField (A ⧸ J)) (IsLocalRing.CotangentSpace (A ⧸ J)) =
        Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace A))
    (I : Ideal (StageRing n))
    (hmap : Ideal.map (toLimit n) I = zIdeal) :
    ¬ IsRegularRing (StageRing n ⧸ I) := by
  intro hreg
  -- Step 1: `I ≠ ⊥` because `zIdeal ≠ ⊥`
  have hI_ne : I ≠ ⊥ := by
    intro h0
    rw [h0, Ideal.map_bot] at hmap
    have hg0 : gElem = 0 := by
      have : gElem ∈ (⊥ : Ideal LimitRing) := by rw [hmap]; exact Ideal.subset_span rfl
      simpa using this
    have hp0 : zP ^ 2 - xP * yP = 0 :=
      IsLocalization.injective LimitRing limitSubmonoid_le_nonZeroDivisors
        (hg0.trans (map_zero _).symm)
    have hev := congrArg (MvPolynomial.eval (![(0 : ℚ), 0, 1])) hp0
    simp [xP, yP, zP] at hev
  -- Step 2: Maximal ideal `𝔪_n = ker(eval (n, 0, 0))` of `StageRing n`, and `I ≤ 𝔪_n ^ 2`!
  let evP : P3 →+* ℚ := MvPolynomial.eval (![(n : ℚ), 0, 0])
  let ev : StageRing n →+* ℚ :=
    IsLocalization.lift (M := Submonoid.powers (dPoly n)) (g := evP) (by
      rintro ⟨_, ⟨r, rfl⟩⟩
      rw [map_pow]
      exact (IsUnit.mk0 _ (eval_dPoly_at_self_ne_zero n)).pow r)
  have hev_surj : Function.Surjective ev := fun q =>
    ⟨algebraMap P3 (StageRing n) (MvPolynomial.C q), by simp [ev, evP]⟩
  let mn : Ideal (StageRing n) := RingHom.ker ev
  have _ : mn.IsMaximal := RingHom.ker_isMaximal_of_surjective ev hev_surj
  -- Show `I ≤ Ideal.span {h_n}` where `h_n = z² - dPoly (n + 1) * y`
  let hnP : P3 := zP ^ 2 - dPoly (n + 1) * yP
  have hhn_sq : algebraMap P3 (StageRing n) hnP ∈ mn ^ 2 := by
    have hz_m : algebraMap P3 (StageRing n) zP ∈ mn := by
      change ev _ = 0; simp [ev, evP, zP]
    have hx_m : algebraMap P3 (StageRing n) (xP - MvPolynomial.C (n : ℚ)) ∈ mn := by
      change ev _ = 0; simp [ev, evP, xP]
    have hy_m : algebraMap P3 (StageRing n) yP ∈ mn := by
      change ev _ = 0; simp [ev, evP, yP]
    have hhn_eq : hnP = zP * zP - dPoly n * ((xP - MvPolynomial.C (n : ℚ)) * yP) := by
      simp only [hnP, dPoly_succ]; ring
    rw [hhn_eq, pow_two, map_sub, map_mul, map_mul, map_mul]
    have hxy : algebraMap P3 (StageRing n) (xP - MvPolynomial.C (n : ℚ)) *
        algebraMap P3 (StageRing n) yP ∈ mn * mn := Submodule.mul_mem_mul hx_m hy_m
    exact (mn * mn).sub_mem (Submodule.mul_mem_mul hz_m hz_m) ((mn * mn).mul_mem_left _ hxy)
  have hI_le_sq : I ≤ mn ^ 2 := by
    intro w hw
    obtain ⟨f, ⟨_, r, rfl⟩, hw_eq⟩ :=
      IsLocalization.exists_mk'_eq (Submonoid.powers (dPoly n)) w
    -- Show `hnP ∣ f` in `P3`!
    rw [← hw_eq] at hw ⊢
    clear w hw_eq
    have hmemZ : toLimit n (IsLocalization.mk' (StageRing n) f (⟨dPoly n ^ r, r, rfl⟩ : Submonoid.powers (dPoly n))) ∈ zIdeal :=
      hmap ▸ Ideal.mem_map_of_mem (toLimit n) hw
    have hrawZ : rawToLimit n f ∈ zIdeal := by
      have : rawToLimit n f =
          toLimit n (IsLocalization.mk' (StageRing n) f (⟨dPoly n ^ r, r, rfl⟩ : Submonoid.powers (dPoly n))) *
            toLimit n (algebraMap P3 (StageRing n) (dPoly n ^ r)) := by
        rw [← map_mul, IsLocalization.mk'_spec, toLimit, IsLocalization.lift_eq]
      rw [this]; exact zIdeal.mul_mem_right _ hmemZ
    -- Divide `f` by `hnP = z² - dPoly(n+1) * y` as a monic polynomial in `z = X 2`!
    have hdiv : ∃ q r₁ r₀ : P3,
        f = q * hnP + r₁ * zP + r₀ ∧
        (∀ d ∈ r₁.support, d 2 = 0) ∧ (∀ d ∈ r₀.support, d 2 = 0) := by
      have hpow : ∀ k : ℕ, ∃ q r₁ r₀ : P3,
          zP ^ k = q * hnP + r₁ * zP + r₀ ∧
          (∀ d ∈ r₁.support, d 2 = 0) ∧ (∀ d ∈ r₀.support, d 2 = 0) := by
        have hdn1 : ∀ d ∈ (dPoly (n + 1) * yP).support, d 2 = 0 := by
          have hmul0 : ∀ a b : P3, (∀ d ∈ a.support, d 2 = 0) → (∀ d ∈ b.support, d 2 = 0) →
              ∀ d ∈ (a * b).support, d 2 = 0 := by
            intro a b ha hb d hd
            obtain ⟨d₁, h₁, d₂, h₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a b hd)
            simp [ha d₁ h₁, hb d₂ h₂]
          refine hmul0 _ _ ?_ (fun d hd => by
            have hne := MvPolynomial.mem_support_iff.mp hd
            rw [yP, MvPolynomial.X, MvPolynomial.coeff_monomial] at hne
            have hh := Classical.not_not.mp fun h => hne (if_neg h); simp [← hh])
          rw [dPoly]
          generalize Finset.range (n + 1) = S
          induction S using Finset.induction_on with
          | empty =>
            intro d hd
            have hne := MvPolynomial.mem_support_iff.mp hd
            simp only [Finset.prod_empty, MvPolynomial.coeff_one] at hne
            have hh := Classical.not_not.mp fun h => hne (if_neg h); simp [← hh]
          | insert k S hk ih =>
            rw [Finset.prod_insert hk]
            refine hmul0 _ _ (fun d hd => ?_) ih
            rcases Finset.mem_union.mp ((by rw [sub_eq_add_neg] at hd; simpa only [MvPolynomial.support_neg] using MvPolynomial.support_add hd)) with hx | hc
            · have hne := MvPolynomial.mem_support_iff.mp hx
              rw [xP, MvPolynomial.X, MvPolynomial.coeff_monomial] at hne
              have hh := Classical.not_not.mp fun h => hne (if_neg h); simp [← hh]
            · have hne := MvPolynomial.mem_support_iff.mp hc
              simp only [MvPolynomial.coeff_C] at hne
              have hh := Classical.not_not.mp fun h => hne (if_neg h); simp [← hh]
        intro k
        induction k with
        | zero =>
          refine ⟨0, 0, 1, by ring, by simp, fun d hd => ?_⟩
          have hne := MvPolynomial.mem_support_iff.mp hd
          simp only [MvPolynomial.coeff_one] at hne
          have hh := Classical.not_not.mp fun h => hne (if_neg h); simp [← hh]
        | succ k ih =>
          obtain ⟨q, r₁, r₀, heq, hr₁, hr₀⟩ := ih
          refine ⟨q * zP + r₁, r₀, r₁ * (dPoly (n + 1) * yP),
            by rw [pow_succ, heq]; simp only [hnP]; ring, hr₀, ?_⟩
          intro d hd
          obtain ⟨d₁, h₁, d₂, h₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd)
          simp [hr₁ d₁ h₁, hdn1 d₂ h₂]
      clear hrawZ hmemZ hw
      induction f using MvPolynomial.induction_on' with
      | monomial d c =>
        obtain ⟨q, r₁, r₀, heq, hr₁, hr₀⟩ := hpow (d 2)
        let u : P3 := MvPolynomial.C c * xP ^ d 0 * yP ^ d 1
        have hu : ∀ e ∈ u.support, e 2 = 0 := by
          intro e he
          have hmon : u = MvPolynomial.monomial (Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1)) c := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]; simp [u, xP, yP, mul_assoc]
          rw [hmon] at he
          have hne := MvPolynomial.mem_support_iff.mp he
          rw [MvPolynomial.coeff_monomial] at hne
          have hh := Classical.not_not.mp fun h => hne (if_neg h); simp [← hh]
        have hfac : MvPolynomial.monomial d c = u * zP ^ d 2 := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod]
          rw [Finset.prod_subset (Finset.subset_univ d.support)
            (fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi]), Fin.prod_univ_three]
          simp [u, xP, yP, zP, mul_assoc]
        refine ⟨u * q, u * r₁, u * r₀, by rw [hfac, heq]; ring, ?_, ?_⟩
        · intro e he
          obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ he)
          simp [hu e₁ h₁, hr₁ e₂ h₂]
        · intro e he
          obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ he)
          simp [hu e₁ h₁, hr₀ e₂ h₂]
      | add f₁ f₂ ih₁ ih₂ =>
        obtain ⟨q₁, a₁, b₁, h₁, ha₁, hb₁⟩ := ih₁
        obtain ⟨q₂, a₂, b₂, h₂, ha₂, hb₂⟩ := ih₂
        refine ⟨q₁ + q₂, a₁ + a₂, b₁ + b₂, by rw [h₁, h₂]; ring, ?_, ?_⟩
        · intro e he
          exact (Finset.mem_union.mp (MvPolynomial.support_add he)).elim (ha₁ e) (ha₂ e)
        · intro e he
          exact (Finset.mem_union.mp (MvPolynomial.support_add he)).elim (hb₁ e) (hb₂ e)
    obtain ⟨q, r₁, r₀, hf_eq, hr₁, hr₀⟩ := hdiv
    -- Apply `zRingEquiv ∘ Ideal.Quotient.mk zIdeal ∘ rawToLimit n` to kill `hnP` and conclude `r₁ = r₀ = 0`!
    have hhn_in_Z : rawToLimit n hnP = gElem := by
      simp only [hnP, gElem, map_sub, map_pow, map_mul]
      have hz : rawToLimit n zP = algebraMap P3 LimitRing zP := by simp [rawToLimit, zP]
      have hd : rawToLimit n (dPoly (n + 1)) = algebraMap P3 LimitRing (dPoly (n + 1)) := by
        simp [rawToLimit, dPoly, xP]
      have hy : rawToLimit n yP =
          IsLocalization.mk' LimitRing yP ⟨sPoly n, sPoly_mem_limitSubmonoid n⟩ := by
        simp [rawToLimit, yP]
      rw [hz, hd, hy, ← xP_mul_sPoly n, map_mul, mul_assoc,
        mul_comm (algebraMap P3 LimitRing (sPoly n)), IsLocalization.mk'_spec]
    have hremZ : rawToLimit n r₁ * algebraMap P3 LimitRing zP + rawToLimit n r₀ ∈ zIdeal := by
      have hz : rawToLimit n zP = algebraMap P3 LimitRing zP := by simp [rawToLimit, zP]
      rw [hf_eq, map_add, map_add, map_mul, map_mul, hhn_in_Z, hz] at hrawZ
      have hqZ : rawToLimit n q * gElem ∈ zIdeal :=
        zIdeal.mul_mem_left _ (Ideal.subset_span rfl)
      have := zIdeal.sub_mem hrawZ hqZ
      convert this using 1; ring
    -- Map via `zRingEquiv (mk zIdeal ·)` into `Localization limitSubmonoid2` (inside `P2`)!
    let ψ : LimitRing →+* Localization limitSubmonoid2 :=
      zRingEquiv.toRingHom.comp (Ideal.Quotient.mk zIdeal)
    have hψ_eq0 : ψ (rawToLimit n r₁) * algebraMap P2 (Localization limitSubmonoid2) (MvPolynomial.X 1) +
        ψ (rawToLimit n r₀) = 0 := by
      have h0 : ψ (rawToLimit n r₁ * algebraMap P3 LimitRing zP + rawToLimit n r₀) = 0 := by
        simp [ψ, Ideal.Quotient.eq_zero_iff_mem.mpr hremZ]
      rw [map_add, map_mul] at h0
      have hz : ψ (algebraMap P3 LimitRing zP) = algebraMap P2 _ (MvPolynomial.X 1) := zRingEquiv_mk_zP
      rwa [hz] at h0
    -- Every `rP` with `d 2 = 0` maps under `ψ ∘ rawToLimit n` to a combination of EVEN powers of `X 1`!
    have hlim2_nzd : limitSubmonoid2 ≤ nonZeroDivisors P2 := by
      unfold limitSubmonoid2; rw [Submonoid.closure_le]
      rintro _ ⟨k, rfl⟩
      refine mem_nonZeroDivisors_of_ne_zero fun h => ?_
      have := congrArg (MvPolynomial.eval (![((k + 1 : ℕ) : ℚ), 0])) h
      simp at this
    have heven_map : ∀ rP : P3, (∀ d ∈ rP.support, d 2 = 0) →
        let D := rP.totalDegree
        let d2 : P2 := ∏ k ∈ Finset.range (n + 1),
          (MvPolynomial.X 0 - MvPolynomial.C (k : ℚ))
        ∃ E : P2,
          algebraMap P2 (Localization limitSubmonoid2) (d2 ^ D) * ψ (rawToLimit n rP) =
            algebraMap P2 (Localization limitSubmonoid2) E ∧
          (∀ e ∈ E.support, Even (e 1)) ∧
          (E = 0 → rP = 0) := by
      intro rP hrP D d2
      have hd2_mem : d2 ∈ limitSubmonoid2 :=
        limitSubmonoid2.prod_mem fun k _ => Submonoid.subset_closure ⟨k, rfl⟩
      have hd2_eq : d2 = MvPolynomial.X 0 *
          ∏ j ∈ Finset.range n, (MvPolynomial.X 0 - MvPolynomial.C ((j + 1 : ℕ) : ℚ)) := by
        rw [show d2 = ∏ k ∈ Finset.range (n + 1), _ from rfl, Finset.prod_range_succ']
        simp [mul_comm]
      have hd2_ne : d2 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (hlim2_nzd hd2_mem)
      let E : P2 := ∑ d ∈ rP.support,
        MvPolynomial.C (MvPolynomial.coeff d rP) *
          (MvPolynomial.X 0 : P2) ^ d 0 *
          (MvPolynomial.X 1 : P2) ^ (2 * d 1) *
          d2 ^ (D - d 1)
      refine ⟨E, ?_, ?_, ?_⟩
      · have hψx : ψ (rawToLimit n xP) = algebraMap P2 _ (MvPolynomial.X 0) := by
          have hx : rawToLimit n xP = algebraMap P3 LimitRing xP := by simp [rawToLimit, xP]
          rw [hx]; exact zRingEquiv_mk_xP
        have hψy : algebraMap P2 _ d2 * ψ (rawToLimit n yP) =
            algebraMap P2 _ ((MvPolynomial.X 1 : P2) ^ 2) := by
          have hψq : ∀ q : ℚ, ψ (algebraMap P3 LimitRing (MvPolynomial.C q)) =
              algebraMap P2 _ (MvPolynomial.C q) := fun q => by
            have hrat : ∀ {A : Type} [CommRing A] [Algebra ℚ A] (f : ℚ →+* A) (r : ℚ),
                f r = algebraMap ℚ A r := fun f r => RingHom.congr_fun (Subsingleton.elim f _) r
            exact hrat (ψ.comp ((algebraMap P3 LimitRing).comp MvPolynomial.C)) q
          have hs : ψ (algebraMap P3 LimitRing (dPoly (n + 1))) = algebraMap P2 _ d2 := by
            simp only [dPoly, d2, map_prod, map_sub]
            refine Finset.prod_congr rfl fun k _ => ?_
            have hxx : ψ (algebraMap P3 LimitRing xP) = algebraMap P2 _ (MvPolynomial.X 0) := zRingEquiv_mk_xP
            rw [hxx, hψq]
          have hy : rawToLimit n yP =
              IsLocalization.mk' LimitRing yP ⟨sPoly n, sPoly_mem_limitSubmonoid n⟩ := by
            simp [rawToLimit, yP]
          have hprod : algebraMap P3 LimitRing (dPoly (n + 1)) * rawToLimit n yP =
              algebraMap P3 LimitRing (xP * yP) := by
            rw [← xP_mul_sPoly n, map_mul, mul_assoc, hy, mul_comm (algebraMap P3 LimitRing (sPoly n)), IsLocalization.mk'_spec, ← map_mul]
          rw [← hs, ← map_mul, hprod]
          have hgz : ψ (algebraMap P3 LimitRing (xP * yP)) =
              ψ (algebraMap P3 LimitRing (zP ^ 2)) := by
            have h0 : ψ gElem = 0 := by
              change zRingEquiv (Ideal.Quotient.mk zIdeal gElem) = 0
              have hm : gElem ∈ zIdeal := Ideal.subset_span rfl
              rw [Ideal.Quotient.eq_zero_iff_mem.mpr hm, map_zero]
            simp only [gElem, map_sub] at h0
            exact (sub_eq_zero.mp h0).symm
          rw [hgz, map_pow, map_pow]; have hzz : ψ (algebraMap P3 LimitRing zP) = algebraMap P2 _ (MvPolynomial.X 1) := zRingEquiv_mk_zP
          rw [hzz, map_pow]
        conv_lhs => rw [rP.as_sum]
        simp only [E, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd2z : d 2 = 0 := hrP d hd
        have hd1 : d 1 ≤ D :=
          (Finset.single_le_sum (f := fun i : Fin 3 => d i) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ 1)).trans ((le_of_eq (Finset.sum_subset (Finset.subset_univ d.support)
              (fun i _ hi => Finsupp.notMem_support_iff.mp hi)).symm).trans
              (Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ e => e) hd))
        have hmon : MvPolynomial.monomial d (MvPolynomial.coeff d rP) =
            MvPolynomial.C (MvPolynomial.coeff d rP) * xP ^ d 0 * yP ^ d 1 := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod,
            Finset.prod_subset (Finset.subset_univ d.support)
              (fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi]),
            Fin.prod_univ_three, hd2z, pow_zero, mul_one]
          simp [xP, yP, mul_assoc]
        have hsplit : d2 ^ D = d2 ^ (D - d 1) * d2 ^ d 1 := by
          rw [← pow_add, Nat.sub_add_cancel hd1]
        have hpow_y : algebraMap P2 _ (d2 ^ d 1) * ψ (rawToLimit n yP) ^ d 1 =
            algebraMap P2 _ ((MvPolynomial.X 1 : P2) ^ (2 * d 1)) := by
          rw [map_pow, ← mul_pow, hψy, ← map_pow, ← pow_mul]
        have hψc : ψ (rawToLimit n (MvPolynomial.C (MvPolynomial.coeff d rP))) =
            algebraMap P2 _ (MvPolynomial.C (MvPolynomial.coeff d rP)) := by
          have hrat : ∀ (f : ℚ →+* Localization limitSubmonoid2) (r : ℚ),
              f r = algebraMap ℚ _ r := fun f r => RingHom.congr_fun (Subsingleton.elim f _) r
          exact hrat (ψ.comp ((rawToLimit n).comp MvPolynomial.C)) _
        rw [hmon, hsplit]
        simp only [map_mul, map_pow, hψc, hψx]
        rw [← map_pow (algebraMap P2 _) d2 (d 1), ← map_pow (algebraMap P2 _) d2 (D - d 1),
          ← map_pow (algebraMap P2 _) (MvPolynomial.X 1) (2 * d 1),
          ← map_pow (algebraMap P2 _) (MvPolynomial.X 0) (d 0)]
        linear_combination (algebraMap P2 _ (d2 ^ (D - d 1)) *
          algebraMap P2 _ (MvPolynomial.C (MvPolynomial.coeff d rP)) *
          algebraMap P2 _ ((MvPolynomial.X 0 : P2) ^ d 0)) * hpow_y
      · have hd2_s : ∀ (k : ℕ) (e : Fin 2 →₀ ℕ), e ∈ (d2 ^ k).support → e 1 = 0 := by
          have hm0 : ∀ a b : P2, (∀ e ∈ a.support, e 1 = 0) → (∀ e ∈ b.support, e 1 = 0) →
              ∀ e ∈ (a * b).support, e 1 = 0 := by
            intro a b ha hb e he
            obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a b he)
            simp [ha e₁ h₁, hb e₂ h₂]
          have h1 : ∀ e ∈ d2.support, e 1 = 0 := by
            show ∀ e ∈ (∏ k ∈ Finset.range (n + 1), (MvPolynomial.X 0 - MvPolynomial.C (k : ℚ) : P2)).support, e 1 = 0
            generalize Finset.range (n + 1) = S
            induction S using Finset.induction_on with
            | empty =>
              intro e he; have hne := MvPolynomial.mem_support_iff.mp he
              simp only [Finset.prod_empty, MvPolynomial.coeff_one] at hne
              have hh := Classical.not_not.mp fun h => hne (if_neg h); simp [← hh]
            | insert k S hk ih =>
              rw [Finset.prod_insert hk]; refine hm0 _ _ (fun e he => ?_) ih
              rcases Finset.mem_union.mp ((by rw [sub_eq_add_neg] at he; simpa only [MvPolynomial.support_neg] using MvPolynomial.support_add he)) with hx | hc
              · have hne := MvPolynomial.mem_support_iff.mp hx
                rw [MvPolynomial.X, MvPolynomial.coeff_monomial] at hne; have hh := Classical.not_not.mp fun h => hne (if_neg h); simp [← hh]
              · have hne := MvPolynomial.mem_support_iff.mp hc
                simp only [MvPolynomial.coeff_C] at hne; have hh := Classical.not_not.mp fun h => hne (if_neg h); simp [← hh]
          intro k; induction k with
          | zero =>
            intro e he; have hne := MvPolynomial.mem_support_iff.mp he
            simp only [pow_zero, MvPolynomial.coeff_one] at hne; have hh := Classical.not_not.mp fun h => hne (if_neg h); simp [← hh]
          | succ k ih => intro e he; rw [pow_succ] at he; exact hm0 (d2 ^ k) d2 ih h1 e he
        intro e he
        obtain ⟨d, hd, hed⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
        obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hed)
        have hmon : MvPolynomial.C (MvPolynomial.coeff d rP) *
            (MvPolynomial.X 0 : P2) ^ d 0 * (MvPolynomial.X 1 : P2) ^ (2 * d 1) =
            MvPolynomial.monomial (Finsupp.single 0 (d 0) + Finsupp.single 1 (2 * d 1))
              (MvPolynomial.coeff d rP) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]; simp [mul_assoc]
        rw [hmon] at h₁
        have hne := MvPolynomial.mem_support_iff.mp h₁
        rw [MvPolynomial.coeff_monomial] at hne
        have hh := Classical.not_not.mp fun h => hne (if_neg h)
        simp [← hh, hd2_s _ e₂ h₂]
      · intro hE0
        by_contra hne
        obtain ⟨d₀, hd₀⟩ := MvPolynomial.support_nonempty.mpr hne
        have hd2_s : ∀ (k : ℕ) (e : Fin 2 →₀ ℕ), e ∈ (d2 ^ k).support → e 1 = 0 := by
          have hm0 : ∀ a b : P2, (∀ e ∈ a.support, e 1 = 0) → (∀ e ∈ b.support, e 1 = 0) →
              ∀ e ∈ (a * b).support, e 1 = 0 := by
            intro a b ha hb e he
            obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a b he)
            simp [ha e₁ h₁, hb e₂ h₂]
          have h1 : ∀ e ∈ d2.support, e 1 = 0 := by
            show ∀ e ∈ (∏ k ∈ Finset.range (n + 1), (MvPolynomial.X 0 - MvPolynomial.C (k : ℚ) : P2)).support, e 1 = 0
            generalize Finset.range (n + 1) = S
            induction S using Finset.induction_on with
            | empty =>
              intro e he; have hne := MvPolynomial.mem_support_iff.mp he
              simp only [Finset.prod_empty, MvPolynomial.coeff_one] at hne
              have hh := Classical.not_not.mp fun h => hne (if_neg h); simp [← hh]
            | insert k S hk ih =>
              rw [Finset.prod_insert hk]; refine hm0 _ _ (fun e he => ?_) ih
              rcases Finset.mem_union.mp ((by rw [sub_eq_add_neg] at he; simpa only [MvPolynomial.support_neg] using MvPolynomial.support_add he)) with hx | hc
              · have hne := MvPolynomial.mem_support_iff.mp hx
                rw [MvPolynomial.X, MvPolynomial.coeff_monomial] at hne; have hh := Classical.not_not.mp fun h => hne (if_neg h); simp [← hh]
              · have hne := MvPolynomial.mem_support_iff.mp hc
                simp only [MvPolynomial.coeff_C] at hne; have hh := Classical.not_not.mp fun h => hne (if_neg h); simp [← hh]
          intro k; induction k with
          | zero =>
            intro e he; have hne := MvPolynomial.mem_support_iff.mp he
            simp only [pow_zero, MvPolynomial.coeff_one] at hne; have hh := Classical.not_not.mp fun h => hne (if_neg h); simp [← hh]
          | succ k ih => intro e he; rw [pow_succ] at he; exact hm0 (d2 ^ k) d2 ih h1 e he
        let sl : P2 := ∑ d ∈ rP.support.filter (fun d => d 1 = d₀ 1),
          MvPolynomial.monomial (Finsupp.single 0 (d 0) + Finsupp.single 1 (2 * d₀ 1))
            (MvPolynomial.coeff d rP)
        have hsl_mul : sl * d2 ^ (D - d₀ 1) = 0 := by
          ext e
          rw [MvPolynomial.coeff_zero]
          have hmon : ∀ d : Fin 3 →₀ ℕ,
              MvPolynomial.C (MvPolynomial.coeff d rP) *
                (MvPolynomial.X 0 : P2) ^ d 0 * (MvPolynomial.X 1 : P2) ^ (2 * d 1) =
              MvPolynomial.monomial (Finsupp.single 0 (d 0) + Finsupp.single 1 (2 * d 1))
                (MvPolynomial.coeff d rP) := fun d => by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]; simp [mul_assoc]
          by_cases he : e 1 = 2 * d₀ 1
          · have hce := congrArg (MvPolynomial.coeff e) hE0
            simp only [E, MvPolynomial.coeff_zero, MvPolynomial.coeff_sum, hmon] at hce
            rw [← hce, Finset.sum_mul, MvPolynomial.coeff_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun d _ => ?_
            split_ifs with hd1
            · rw [hd1]
            · symm; rw [MvPolynomial.coeff_mul]
              refine Finset.sum_eq_zero fun ⟨u, v⟩ huv => ?_
              rw [Finset.mem_antidiagonal] at huv
              by_cases hu : u = Finsupp.single 0 (d 0) + Finsupp.single 1 (2 * d 1)
              · by_cases hv : v ∈ (d2 ^ (D - d 1)).support
                · have h1 := congrArg (fun s : Fin 2 →₀ ℕ => s 1) huv
                  simp [hu, hd2_s _ v hv, he] at h1
                  exact absurd h1 hd1
                · rw [MvPolynomial.notMem_support_iff.mp hv, mul_zero]
              · rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hu), zero_mul]
          · rw [Finset.sum_mul, MvPolynomial.coeff_sum]
            refine Finset.sum_eq_zero fun d hd => ?_
            rw [MvPolynomial.coeff_mul]
            refine Finset.sum_eq_zero fun ⟨u, v⟩ huv => ?_
            rw [Finset.mem_antidiagonal] at huv
            by_cases hu : u = Finsupp.single 0 (d 0) + Finsupp.single 1 (2 * d₀ 1)
            · by_cases hv : v ∈ (d2 ^ (D - d₀ 1)).support
              · have h1 := congrArg (fun s : Fin 2 →₀ ℕ => s 1) huv
                simp [hu, hd2_s _ v hv] at h1
                exact absurd h1.symm he
              · rw [MvPolynomial.notMem_support_iff.mp hv, mul_zero]
            · rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hu), zero_mul]
        have hsl0 : sl = 0 := (mul_eq_zero.mp hsl_mul).resolve_right (pow_ne_zero _ hd2_ne)
        have hc := congrArg
          (MvPolynomial.coeff (Finsupp.single 0 (d₀ 0) + Finsupp.single 1 (2 * d₀ 1))) hsl0
        rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum, Finset.sum_eq_single d₀] at hc
        · simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hc
          exact MvPolynomial.mem_support_iff.mp hd₀ hc
        · intro d hd hne
          rw [MvPolynomial.coeff_monomial, if_neg]
          intro heq
          apply hne; ext i; fin_cases i
          · simpa using congrArg (fun s : Fin 2 →₀ ℕ => s 0) heq
          · exact (Finset.mem_filter.mp hd).2
          · change d 2 = d₀ 2; rw [hrP d (Finset.mem_filter.mp hd).1, hrP d₀ hd₀]
        · intro h; exact (h (Finset.mem_filter.mpr ⟨hd₀, rfl⟩)).elim
    obtain ⟨E₁, hE₁, hev₁, hz₁⟩ := heven_map r₁ hr₁
    obtain ⟨E₀, hE₀, hev₀, hz₀⟩ := heven_map r₀ hr₀
    let d2 : P2 := ∏ k ∈ Finset.range (n + 1), (MvPolynomial.X 0 - MvPolynomial.C (k : ℚ))
    have hd2_ne : d2 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp
      (hlim2_nzd (limitSubmonoid2.prod_mem fun k _ => Submonoid.subset_closure ⟨k, rfl⟩))
    have hcomb : d2 ^ r₀.totalDegree * E₁ * MvPolynomial.X 1 +
        d2 ^ r₁.totalDegree * E₀ = 0 := by
      apply IsLocalization.injective (Localization limitSubmonoid2) hlim2_nzd
      rw [map_zero, map_add, map_mul, map_mul, map_mul, ← hE₁, ← hE₀]
      linear_combination (algebraMap P2 (Localization limitSubmonoid2) (d2 ^ r₀.totalDegree) *
        algebraMap P2 (Localization limitSubmonoid2) (d2 ^ r₁.totalDegree)) * hψ_eq0
    have hd2_s : ∀ (k : ℕ) (e : Fin 2 →₀ ℕ), e ∈ (d2 ^ k).support → e 1 = 0 := by
      have hm0 : ∀ a b : P2, (∀ e ∈ a.support, e 1 = 0) → (∀ e ∈ b.support, e 1 = 0) →
          ∀ e ∈ (a * b).support, e 1 = 0 := by
        intro a b ha hb e he
        obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a b he)
        simp [ha e₁ h₁, hb e₂ h₂]
      have h1 : ∀ e ∈ d2.support, e 1 = 0 := by
        show ∀ e ∈ (∏ k ∈ Finset.range (n + 1), (MvPolynomial.X 0 - MvPolynomial.C (k : ℚ) : P2)).support, e 1 = 0
        generalize Finset.range (n + 1) = S
        induction S using Finset.induction_on with
        | empty =>
          intro e he; have hne := MvPolynomial.mem_support_iff.mp he
          simp only [Finset.prod_empty, MvPolynomial.coeff_one] at hne
          have hh := Classical.not_not.mp fun h => hne (if_neg h); simp [← hh]
        | insert k S hk ih =>
          rw [Finset.prod_insert hk]; refine hm0 _ _ (fun e he => ?_) ih
          rcases Finset.mem_union.mp ((by rw [sub_eq_add_neg] at he; simpa only [MvPolynomial.support_neg] using MvPolynomial.support_add he)) with hx | hc
          · have hne := MvPolynomial.mem_support_iff.mp hx
            rw [MvPolynomial.X, MvPolynomial.coeff_monomial] at hne; have hh := Classical.not_not.mp fun h => hne (if_neg h); simp [← hh]
          · have hne := MvPolynomial.mem_support_iff.mp hc
            simp only [MvPolynomial.coeff_C] at hne; have hh := Classical.not_not.mp fun h => hne (if_neg h); simp [← hh]
      intro k; induction k with
      | zero =>
        intro e he; have hne := MvPolynomial.mem_support_iff.mp he
        simp only [pow_zero, MvPolynomial.coeff_one] at hne; have hh := Classical.not_not.mp fun h => hne (if_neg h); simp [← hh]
      | succ k ih => intro e he; rw [pow_succ] at he; exact hm0 (d2 ^ k) d2 ih h1 e he
    have hE₀_0 : d2 ^ r₁.totalDegree * E₀ = 0 := by
      ext e
      rw [MvPolynomial.coeff_zero]
      by_cases hmem : e ∈ (d2 ^ r₁.totalDegree * E₀).support
      · obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hmem)
        have he_ev : Even ((e₁ + e₂) 1) := by simp [hd2_s _ e₁ h₁, hev₀ e₂ h₂]
        have hodd0 : MvPolynomial.coeff (e₁ + e₂) (d2 ^ r₀.totalDegree * E₁ * MvPolynomial.X 1) = 0 := by
          by_contra hnz
          obtain ⟨u, hu, v, hv, huv⟩ := Finset.mem_add.mp
            (MvPolynomial.support_mul _ _ (MvPolynomial.mem_support_iff.mpr hnz))
          obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hu)
          have hv1 : v = Finsupp.single 1 1 := by
            have hne := MvPolynomial.mem_support_iff.mp hv
            rw [MvPolynomial.X, MvPolynomial.coeff_monomial] at hne; exact (Classical.not_not.mp fun h => hne (if_neg h)).symm
          have h1 : u₁ 1 + u₂ 1 + v 1 = (e₁ + e₂) 1 := by
            have := congrArg (fun s : Fin 2 →₀ ℕ => s 1) huv
            simpa only [Finsupp.add_apply] using this
          have hu₁0 : u₁ 1 = 0 := hd2_s _ u₁ hu₁
          have hv11 : v 1 = 1 := by rw [hv1]; exact Finsupp.single_eq_same
          obtain ⟨k₁, hk₁⟩ := hev₁ u₂ hu₂
          obtain ⟨k₂, hk₂⟩ := he_ev
          omega
        have hc := congrArg (MvPolynomial.coeff (e₁ + e₂)) hcomb
        simp only [MvPolynomial.coeff_add, hodd0, zero_add, MvPolynomial.coeff_zero] at hc
        exact hc
      · exact MvPolynomial.notMem_support_iff.mp hmem
    have hr₀0 : r₀ = 0 := hz₀ ((mul_eq_zero.mp hE₀_0).resolve_left (pow_ne_zero _ hd2_ne))
    rw [hE₀_0, add_zero] at hcomb
    have hX1_ne : (MvPolynomial.X 1 : P2) ≠ 0 := MvPolynomial.X_ne_zero 1
    have hr₁0 : r₁ = 0 := hz₁ (((mul_eq_zero.mp hcomb).resolve_right hX1_ne |>
      mul_eq_zero.mp).resolve_left (pow_ne_zero _ hd2_ne))
    rw [hr₁0, hr₀0, zero_mul, add_zero, add_zero] at hf_eq
    -- Finally `f = q * hnP`, so `mk' f (dPoly n ^ r) = mk' q (dPoly n ^ r) * algebraMap hnP ∈ mn^2`!
    have hq_fac : IsLocalization.mk' (StageRing n) f (⟨dPoly n ^ r, r, rfl⟩ : Submonoid.powers (dPoly n)) =
        IsLocalization.mk' (StageRing n) q (⟨dPoly n ^ r, r, rfl⟩ : Submonoid.powers (dPoly n)) *
          algebraMap P3 (StageRing n) hnP := by
      rw [hf_eq, IsLocalization.mk'_eq_mul_mk'_one, map_mul]
      conv_rhs => rw [IsLocalization.mk'_eq_mul_mk'_one]
      ring
    rw [hq_fac]; exact (mn ^ 2).mul_mem_left _ hhn_sq
  -- Step 3: Derive contradiction with `IsRegularRing (StageRing n ⧸ I)` at the maximal ideal `mn ⧸ I`!
  have hI_le_mn : I ≤ mn := hI_le_sq.trans (Ideal.pow_le_self (by omega))
  let mnQ : Ideal (StageRing n ⧸ I) := Ideal.map (Ideal.Quotient.mk I) mn
  have _ : mnQ.IsMaximal := Ideal.Quotient.maximal_of_isField _ (by
    let fQ : (StageRing n ⧸ I) →+* ℚ := Ideal.Quotient.lift I ev (fun a ha => hI_le_mn ha)
    have hker : RingHom.ker fQ = mnQ := by
      ext q; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      refine ⟨fun h => Ideal.mem_map_of_mem _ h, fun h => ?_⟩
      obtain ⟨b, hb, hba⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h
      have ha_eq : a = b + (a - b) := by ring
      have hab0 : ev (a - b) = 0 := hI_le_mn (Ideal.Quotient.eq.mp hba.symm)
      change ev a = 0; rw [ha_eq, map_add, hb, hab0, add_zero]
    let eQ : ((StageRing n ⧸ I) ⧸ mnQ) ≃+* ℚ :=
      (Ideal.quotEquivOfEq hker.symm).trans
        (RingHom.quotientKerEquivOfSurjective (f := fQ) fun r =>
          let ⟨a, ha⟩ := hev_surj r; ⟨Ideal.Quotient.mk I a, ha⟩)
    exact eQ.toMulEquiv.isField (Field.toIsField ℚ))
  have _ : IsRegularLocalRing (Localization.AtPrime mnQ) :=
    isRegularRing_iff.mp hreg mnQ
  -- Since `mn` is maximal, `(StageRing n ⧸ I)_{mnQ} ≃+* (StageRing n)_{mn} ⧸ I (StageRing n)_{mn}`!
  let R := Localization.AtPrime mn
  have _ : IsRegularRing P3 := inferInstance
  have _ : IsRegularRing (StageRing n) :=
    isRegularRing_of_isLocalization (Submonoid.powers (dPoly n))
  have _ : IsRegularLocalRing R := isRegularRing_iff.mp inferInstance mn
  let J : Ideal R := Ideal.map (algebraMap (StageRing n) R) I
  have hJ_le_sq : J ≤ IsLocalRing.maximalIdeal R ^ 2 := by
    rw [Ideal.map_le_iff_le_comap]
    refine hI_le_sq.trans fun a ha => ?_
    rw [pow_two] at ha ⊢
    refine Submodule.mul_induction_on ha (fun u hu v hv => by
      rw [Ideal.mem_comap, map_mul]
      exact Ideal.mul_mem_mul
        ((IsLocalization.AtPrime.to_map_mem_maximal_iff R mn u).mpr hu)
        ((IsLocalization.AtPrime.to_map_mem_maximal_iff R mn v).mpr hv))
      (fun u v hu hv => by
        rw [Ideal.mem_comap, map_add]; exact Submodule.add_mem _ hu hv)
  have hJ_le_m : J ≤ IsLocalRing.maximalIdeal R :=
    hJ_le_sq.trans (Ideal.pow_le_self (by omega))
  let eRJ : (R ⧸ J) ≃+* Localization.AtPrime mnQ := hqloc I mn hI_le_mn
  have _ : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr fun htop =>
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_unique (htop ▸ hJ_le_m))
  have _ : IsLocalRing (R ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have _ : IsRegularLocalRing (R ⧸ J) :=
    @IsRegularLocalRing.of_ringEquiv _ _ (isRegularRing_iff.mp hreg mnQ) _ _ eRJ.symm
  -- Since `J ≤ (maximalIdeal R)^2`, `spanFinrank (maximalIdeal (R ⧸ J)) = spanFinrank (maximalIdeal R)`!
  have hdim_eq : ringKrullDim (R ⧸ J) = ringKrullDim R := by
    rw [← (IsRegularLocalRing.iff_finrank_cotangentSpace (R ⧸ J)).mp inferInstance,
        ← (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance,
        hfr_sq J hJ_le_sq]
  -- Contradiction: `R` is a finite-dimensional Noetherian domain and `J ≠ ⊥`, so `dim (R ⧸ J) + 1 ≤ dim R`!
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_ne
  have haR_ne : algebraMap (StageRing n) R a ≠ 0 := fun h =>
    ha0 (IsLocalization.injective R (mn.primeCompl_le_nonZeroDivisors) (h.trans (map_zero _).symm))
  have _ : IsDomain R := IsLocalization.isDomain_localization mn.primeCompl_le_nonZeroDivisors
  have haR_mem : algebraMap (StageRing n) R a ∈ J := Ideal.mem_map_of_mem _ haI
  have hlt_dim : ringKrullDim (R ⧸ J) + 1 ≤ ringKrullDim R :=
    (add_le_add_left (ringKrullDim_le_of_surjective _
      (Ideal.Quotient.factor_surjective ((Ideal.span_singleton_le_iff_mem J).mpr haR_mem))) 1).trans
      (ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero haR_ne))
  have hfin : ringKrullDim R =
      ((Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) : ℕ) :
        WithBot ℕ∞) :=
    ((IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance).symm
  rw [hdim_eq, hfin] at hlt_dim
  have : Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) + 1 ≤
      Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) := by
    exact_mod_cast hlt_dim
  omega

end Mo124209SecD

/-! ### Section E: Excellence of `StageRing n` and `LimitRing`, and Scheme-level disproof -/

namespace Mo124209SecE

open CategoryTheory Opposite IsLocalRing
open OMA.S_mo_124209
open Mo124209SecD

private lemma mvPoly_cat_rat (m : ℕ) (p : Ideal (MvPolynomial (Fin m) ℚ)) [p.IsPrime]
    (t : ℕ) (ht : ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ p) = (t : WithBot ℕ∞)) :
    ringKrullDim (Localization.AtPrime p) + (t : WithBot ℕ∞) = (m : WithBot ℕ∞) :=
  Mo124209SecA.mvPoly_height_add_dim_quot p ht

private lemma jac_generators_of_prime (q₀ : Ideal P3) [hq₀ : q₀.IsPrime] :
    ∃ (r : ℕ) (g : Fin r → P3) (idx : Fin r → Fin 3),
      (∀ a, g a ∈ q₀) ∧
      Ideal.map (algebraMap P3 (Localization.AtPrime q₀)) q₀ =
        Ideal.span (Set.range fun a => algebraMap P3 (Localization.AtPrime q₀) (g a)) ∧
      (Matrix.of fun a b : Fin r => MvPolynomial.pderiv (idx b) (g a)).det ∉ q₀ := by
  classical
  let S := Localization.AtPrime q₀
  have _ : IsNoetherianRing S := IsLocalization.isNoetherianRing q₀.primeCompl S inferInstance
  let qS : Ideal S := Ideal.map (algebraMap P3 S) q₀
  have hqS_eq : qS = maximalIdeal S := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun a ha =>
      (IsLocalization.AtPrime.to_map_mem_maximal_iff S q₀ a).mpr ha) (fun z hz => ?_)
    obtain ⟨a, s, hzs⟩ := IsLocalization.exists_mk'_eq q₀.primeCompl z
    rw [← hzs] at hz ⊢
    have ha : a ∈ q₀ := (IsLocalization.AtPrime.to_map_mem_maximal_iff S q₀ a).mp
      (by rw [← IsLocalization.mk'_spec' S a s]; exact (maximalIdeal S).mul_mem_left _ hz)
    have hu := IsLocalization.map_units S s
    have hzeq : IsLocalization.mk' S a s = (↑hu.unit⁻¹ : S) * algebraMap P3 S a :=
      hu.mul_right_inj.mp ((IsLocalization.mk'_spec' S a s).trans
        (by rw [← mul_assoc, hu.mul_val_inv, one_mul]))
    rw [hzeq]; exact qS.mul_mem_left _ (Ideal.mem_map_of_mem _ ha)
  let r := Module.finrank (ResidueField S) (CotangentSpace S)
  let bV : Module.Basis (Fin r) (ResidueField S) (CotangentSpace S) :=
    Module.finBasis (ResidueField S) (CotangentSpace S)
  have hlift : ∀ a : Fin r, ∃ f : P3, ∃ hf : f ∈ q₀,
      ∃ c : (ResidueField S)ˣ, (c : ResidueField S) • bV a =
        (maximalIdeal S).toCotangent
          ⟨algebraMap P3 S f,
            (IsLocalization.AtPrime.to_map_mem_maximal_iff S q₀ f).mpr hf⟩ := fun a => by
    obtain ⟨x, hx⟩ := Ideal.toCotangent_surjective (maximalIdeal S) (bV a)
    obtain ⟨f, s, hfs⟩ := IsLocalization.exists_mk'_eq q₀.primeCompl x.1
    have hmul : algebraMap P3 S s.1 * x.1 = algebraMap P3 S f := by
      rw [← hfs, IsLocalization.mk'_spec']
    have hf : f ∈ q₀ := (IsLocalization.AtPrime.to_map_mem_maximal_iff S q₀ f).mp
      (by rw [← hmul]; exact (maximalIdeal S).mul_mem_left _ x.2)
    have hsu : IsUnit (residue S (algebraMap P3 S s.1)) :=
      (IsLocalization.map_units S s).map (residue S)
    refine ⟨f, hf, hsu.unit, ?_⟩
    rw [← hx]
    change (maximalIdeal S).toCotangent (algebraMap P3 S s.1 • x) = _
    congr 1; exact Subtype.ext hmul
  choose g hg hc_eq using hlift
  choose cu hcu using hc_eq
  let gS : Fin r → S := fun a => algebraMap P3 S (g a)
  have hgS : ∀ a, gS a ∈ maximalIdeal S := fun a =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff S q₀ (g a)).mpr (hg a)
  let v : Fin r → CotangentSpace S := fun a => (maximalIdeal S).toCotangent ⟨gS a, hgS a⟩
  have hli : LinearIndependent (ResidueField S) v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hb0 : ∑ a : Fin r, (c a * (cu a : ResidueField S)) • bV a = 0 := by
      rw [← hc]; exact Finset.sum_congr rfl fun a _ => by rw [mul_smul, hcu a]
    intro a
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp bV.linearIndependent _ hb0 a)).resolve_right
      (cu a).ne_zero
  obtain ⟨idx, hdet_not⟩ := Mo124209SecB.exists_jacobian_minor_notMem q₀
    (fun t ht => mvPoly_cat_rat 3 q₀ t ht)
    (fun f hi hint => Mo124209SecA.ringKrullDim_eq_of_injective_isIntegral f hi hint)
    g hg hli
  refine ⟨r, g, idx, hg, ?_, hdet_not⟩
  have hspV : Submodule.span (ResidueField S) (Set.range v) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli).trans (by simp [r]))
  let N : Ideal S := Ideal.span (Set.range gS)
  change qS = N
  rw [hqS_eq]
  refine le_antisymm (Submodule.le_of_le_smul_of_le_jacobson_bot
    (IsNoetherian.noetherian (maximalIdeal S)) (maximalIdeal_le_jacobson _) fun x hx => ?_)
    (Ideal.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact hgS a))
  have hmem : (maximalIdeal S).toCotangent ⟨x, hx⟩ ∈
      Submodule.span (ResidueField S) (Set.range v) := hspV.symm ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  choose cr hcr using fun a : Fin r =>
    (Ideal.Quotient.mk_surjective (c a) : ∃ s : S, residue S s = c a)
  let y : maximalIdeal S := ∑ a : Fin r, cr a • (⟨gS a, hgS a⟩ : maximalIdeal S)
  have hyN : (y : S) ∈ N := by
    change (↑(∑ a : Fin r, cr a • (⟨gS a, hgS a⟩ : maximalIdeal S)) : S) ∈ N
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Submodule.sum_mem N fun a _ => N.mul_mem_left _ (Ideal.subset_span ⟨a, rfl⟩)
  have hdiff : x - (y : S) ∈ maximalIdeal S ^ 2 :=
    ((maximalIdeal S).toCotangent_eq_zero (⟨x, hx⟩ - y)).mp (by
      rw [map_sub, sub_eq_zero, ← hc, map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [← hcr a]; rfl)
  rw [show x = (y : S) + (x - (y : S)) by ring]
  exact Submodule.add_mem_sup hyN (by rwa [smul_eq_mul, ← pow_two])

private lemma finrank_cotangent_quot_singleton {T : Type} [CommRing T] [IsLocalRing T]
    [IsNoetherianRing T] (a : T) (ha : a ∈ maximalIdeal T)
    [instL : IsLocalRing (T ⧸ Ideal.span ({a} : Set T))] :
    Module.finrank (ResidueField (T ⧸ Ideal.span ({a} : Set T)))
      (CotangentSpace (T ⧸ Ideal.span ({a} : Set T))) +
    Module.finrank (ResidueField T)
      (Submodule.span (ResidueField T) {(maximalIdeal T).toCotangent ⟨a, ha⟩}) =
    Module.finrank (ResidueField T) (CotangentSpace T) := by
  have hle : Ideal.span ({a} : Set T) ≤ maximalIdeal T :=
    (Ideal.span_singleton_le_iff_mem _).mpr ha
  cases Subsingleton.elim instL (Mo124209SecB.isLocalRing_quotient_of_le hle)
  have hcs : Mo124209SecB.cotangentSubmodule (Ideal.span ({a} : Set T)) =
      Submodule.span (ResidueField T) {(maximalIdeal T).toCotangent ⟨a, ha⟩} :=
    le_antisymm
      (Submodule.span_le.mpr (by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hx
        have hxr : (maximalIdeal T).toCotangent x =
            residue T r • (maximalIdeal T).toCotangent ⟨a, ha⟩ := by
          have hx' : x = r • (⟨a, ha⟩ : maximalIdeal T) := Subtype.ext (hr.trans (mul_comm a r))
          rw [hx']; rfl
        rw [hxr]
        exact Submodule.smul_mem _ (residue T r) (Submodule.subset_span rfl)))
      (Submodule.span_le.mpr (by
        rintro _ rfl
        exact Submodule.subset_span ⟨⟨a, ha⟩, Ideal.mem_span_singleton_self a, rfl⟩))
  rw [← hcs]
  exact Mo124209SecB.finrank_cotangent_quot_eq (Ideal.span ({a} : Set T)) hle

private lemma adicCompletion_regular_P3 (p : Ideal P3) [p.IsPrime] :
    IsRegularRing (AdicCompletion (maximalIdeal (Localization.AtPrime p))
      (Localization.AtPrime p)) := by
  have _ : IsNoetherianRing (Localization.AtPrime p) :=
    IsLocalization.isNoetherianRing p.primeCompl (Localization.AtPrime p) inferInstance
  have _ : IsRegularLocalRing (Localization.AtPrime p) := isRegularRing_iff.mp inferInstance p
  have _ : Algebra.EssFiniteType P3 (Localization.AtPrime p) :=
    Algebra.EssFiniteType.of_isLocalization (Localization.AtPrime p) p.primeCompl
  have _ : Algebra.EssFiniteType ℚ (Localization.AtPrime p) :=
    Algebra.EssFiniteType.comp ℚ P3 (Localization.AtPrime p)
  have hne : Nonempty
      (Mo124209SecC1.IterPS (ResidueField (Localization.AtPrime p))
        (Module.finrank (ResidueField (Localization.AtPrime p))
          (CotangentSpace (Localization.AtPrime p))) ≃+*
        AdicCompletion (maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p)) :=
    ⟨Mo124209SecC1.adicCompletionEquivIterPS (Localization.AtPrime p)
      (fun T hT => Mo124209SecB.krullDim_le_quot_add_card T hT)⟩
  obtain ⟨e⟩ := hne
  have hregPS : IsRegularRing
      (Mo124209SecC1.IterPS (ResidueField (Localization.AtPrime p))
        (Module.finrank (ResidueField (Localization.AtPrime p))
          (CotangentSpace (Localization.AtPrime p)))) :=
    Mo124209SecC1.isRegularRing_iterPS (ResidueField (Localization.AtPrime p))
      (fun a ha _ => finrank_cotangent_quot_singleton a ha)
      (fun {A} _ _ _ => Mo124209SecB.ringKrullDim_le_finrank_cotangent)
      (fun I q _ hIq => Mo124209SecB.quotientLocalizationEquiv I q hIq) _
  exact @isRegularRing_of_ringEquiv _ _ _ _ hregPS e

private lemma isGRing_P3 : IsGRing P3 :=
  Mo124209SecC2.isGRing_mvPoly_rat
    (fun p _ => adicCompletion_regular_P3 p)
    (fun M => isRegularRing_of_isLocalization M)
    (fun e => isRegularRing_of_ringEquiv e)
    (fun I p _ hIp => Mo124209SecB.quotientLocalizationEquiv I p hIp)
    (fun {A B} _ _ _ M _ D => by
      let D0 : Mo124209SecB.RingDeriv A := ⟨D.toFun, D.map_add', D.map_mul'⟩
      let D' : Mo124209SecB.RingDeriv B := D0.localize M
      exact ⟨⟨D'.toFun, D'.map_add', D'.map_mul'⟩, fun a =>
        Mo124209SecB.RingDeriv.localize_algebraMap (T := B) M D0 a⟩)
    (fun {S} _ _ {r} g hg D hu =>
      (Mo124209SecB.isRegularLocalRing_of_deriv_det_isUnit g hg
        (fun b => ⟨(D b).toFun, (D b).map_add', (D b).map_mul'⟩) hu).1)
    (fun q₀ _ => jac_generators_of_prime q₀)

private lemma isExcellentRing_localization_P3 (M : Submonoid P3) :
    IsExcellentRing (Localization M) :=
  ⟨IsLocalization.isNoetherianRing M _ inferInstance,
   Mo124209SecA.isUniversallyCatenaryRing_localization_of_field (K := ℚ) (R := P3) M,
   Mo124209SecC2.isGRing_of_isLocalization M (fun e => isRegularRing_of_ringEquiv e) isGRing_P3,
   fun A _ _ hft => by
     obtain ⟨B, _, _, N, _, hftB, _⟩ :=
       Mo124209SecA.finiteType_over_localization_as_localization M hft
     let _ : Algebra ℚ B := RingHom.toAlgebra ((algebraMap P3 B).comp (algebraMap ℚ P3))
     have _ : IsScalarTower ℚ P3 B := IsScalarTower.of_algebraMap_eq fun _ => rfl
     have hftQB : Algebra.FiniteType ℚ B := Algebra.FiniteType.trans inferInstance hftB
     exact Mo124209SecB.isOpen_regularLocus_of_isLocalization N
       (Mo124209SecB.isOpen_regularLocus_of_finiteType_charZero (K := ℚ)
         (fun m p _ t ht => mvPoly_cat_rat m p t ht)
         (fun f hi hint => Mo124209SecA.ringKrullDim_eq_of_injective_isIntegral f hi hint)
         B hftQB)⟩

private lemma finiteType_of_ringEquiv {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    [algS : Algebra S A] (e : R ≃+* S) (hft : @Algebra.FiniteType S A _ _ algS) :
    let algR : Algebra R A := RingHom.toAlgebra ((@algebraMap S A _ _ algS).comp e.toRingHom)
    @Algebra.FiniteType R A _ _ algR := by
  intro algR
  obtain ⟨s, hs⟩ := hft.out
  refine @Algebra.FiniteType.mk R A _ _ algR ⟨s, top_unique fun a _ => ?_⟩
  have ha : a ∈ @Algebra.adjoin S A _ _ algS (s : Set A) := hs ▸ Algebra.mem_top
  refine Algebra.adjoin_induction (hx := ha)
    (fun x hx => @Algebra.subset_adjoin R A _ _ algR _ _ hx)
    (fun t => by
      change (@algebraMap S A _ _ algS) t ∈ _
      rw [← e.apply_symm_apply t]
      exact @Subalgebra.algebraMap_mem R A _ _ algR _ (e.symm t))
    (fun _ _ _ _ hx hy => Subalgebra.add_mem _ hx hy)
    (fun _ _ _ _ hx hy => Subalgebra.mul_mem _ hx hy)

private lemma isExcellentRing_of_ringEquiv {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) (hR : IsExcellentRing R) : IsExcellentRing S := by
  have _ : IsNoetherianRing R := hR.1
  refine ⟨isNoetherianRing_of_ringEquiv R e,
    fun A _ algS hft => by
      let _ : Algebra R A := RingHom.toAlgebra ((algebraMap S A).comp e.toRingHom)
      exact hR.2.1 A (finiteType_of_ringEquiv e hft),
    ⟨isNoetherianRing_of_ringEquiv R e, fun p hp => by
      let p₀ : Ideal R := Ideal.comap e.toRingHom p
      have _ : p₀.IsPrime := hp.comap _
      let eLoc : Localization.AtPrime p₀ ≃+* Localization.AtPrime p :=
        IsLocalization.ringEquivOfRingEquiv (M := p₀.primeCompl) (T := p.primeCompl)
          (Localization.AtPrime p₀) (Localization.AtPrime p) e
          (Submonoid.ext fun y => by
            rw [Submonoid.mem_map]
            exact ⟨fun ⟨x, hx, hxy⟩ hm => hx (show e x ∈ p by rwa [show e x = y from hxy]),
              fun hy => ⟨e.symm y, fun hm => hy (by
                change e (e.symm y) ∈ p at hm; rwa [e.apply_symm_apply] at hm),
                e.apply_symm_apply y⟩⟩)
      obtain ⟨eHat, hcomm⟩ := Mo124209SecC2.adicCompletion_ringEquiv_of_ringEquiv eLoc
      exact Mo124209SecC2.isRegularAlgebra_of_ringEquiv
        (fun eqv => isRegularRing_of_ringEquiv eqv) eLoc eHat hcomm (hR.2.2.1.2 p₀)⟩,
    fun A _ algS hft => by
      let _ : Algebra R A := RingHom.toAlgebra ((algebraMap S A).comp e.toRingHom)
      exact hR.2.2.2 A (finiteType_of_ringEquiv e hft)⟩

lemma isRegularScheme_spec (R : Type) [CommRing R] [IsRegularRing R] :
    IsRegularScheme (AlgebraicGeometry.Spec (CommRingCat.of R)) :=
  ⟨inferInstance, fun x => by
    let p : PrimeSpectrum R := x
    have _ : p.asIdeal.IsPrime := p.isPrime
    let _ : Algebra R ((AlgebraicGeometry.Spec.structureSheaf R).presheaf.stalk p) :=
      AlgebraicGeometry.StructureSheaf.stalkAlgebra R p
    have _ : IsLocalization.AtPrime
        ((AlgebraicGeometry.Spec.structureSheaf R).presheaf.stalk p) p.asIdeal :=
      AlgebraicGeometry.StructureSheaf.IsLocalization.to_stalk R p
    exact @IsRegularLocalRing.of_ringEquiv _ _
      (isRegularRing_iff.mp inferInstance p.asIdeal) _ _
      (IsLocalization.algEquiv p.asIdeal.primeCompl
        (Localization.AtPrime p.asIdeal)
        ((AlgebraicGeometry.Spec.structureSheaf R).presheaf.stalk p)).toRingEquiv⟩

lemma spec_localization_props (M : Submonoid P3) :
    let X := AlgebraicGeometry.Spec (CommRingCat.of (Localization M))
    AlgebraicGeometry.Scheme.IsSeparated X ∧ CompactSpace X ∧
      IsRegularScheme X ∧ IsExcellentScheme X ∧ topologicalKrullDim X < ⊤ := by
  intro X
  have _ : IsRegularRing (Localization M) := isRegularRing_of_isLocalization M
  have _ : IsNoetherianRing (Localization M) := IsLocalization.isNoetherianRing M _ inferInstance
  refine ⟨inferInstance, inferInstance, isRegularScheme_spec (Localization M),
    ⟨inferInstance, fun _ => ⟨⊤, trivial, AlgebraicGeometry.isAffineOpen_top X,
      isExcellentRing_of_ringEquiv
        (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of (Localization M))).commRingCatIsoToRingEquiv.symm
        (isExcellentRing_localization_P3 M)⟩⟩, ?_⟩
  change topologicalKrullDim (PrimeSpectrum (Localization M)) < ⊤
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  have hle : ringKrullDim (Localization M) ≤ ringKrullDim P3 :=
    iSup_le fun s : LTSeries (PrimeSpectrum (Localization M)) =>
      le_iSup (fun t : LTSeries (PrimeSpectrum P3) => (t.length : WithBot ℕ∞))
        ⟨s.length, fun k => PrimeSpectrum.comap (algebraMap P3 (Localization M)) (s k),
          fun k => by
            change PrimeSpectrum.comap (algebraMap P3 (Localization M)) (s k.castSucc) <
              PrimeSpectrum.comap (algebraMap P3 (Localization M)) (s k.succ)
            have hlt_k : s k.castSucc < s k.succ := s.step k
            have hle_k : (s k.castSucc).asIdeal ≤ (s k.succ).asIdeal := hlt_k.le
            refine lt_of_le_of_ne (fun a ha => hle_k ha) fun heq => hlt_k.ne (PrimeSpectrum.ext
              ((IsLocalization.orderEmbedding M (Localization M)).injective
                (congrArg PrimeSpectrum.asIdeal heq)))⟩
  have hP3 : ringKrullDim P3 = (3 : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      Nat.card_eq_fintype_card, Fintype.card_fin, zero_add]; rfl
  exact lt_of_le_of_lt hle (by rw [hP3]; exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top 3))

lemma isDominant_spec_of_injective {A B : Type} [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] (f : A →+* B) (hf : Function.Injective f) :
    AlgebraicGeometry.IsDominant (AlgebraicGeometry.Spec.map (CommRingCat.ofHom f)) := by
  refine ⟨fun x => mem_closure_iff.mpr fun U hU hxU => ?_⟩
  obtain ⟨V, ⟨s, rfl⟩, hxV, hVU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hxU hU
  have hs0 : s ≠ 0 := fun h => hxV (h ▸ (x.asIdeal).zero_mem)
  let genB : PrimeSpectrum B := ⟨⊥, Ideal.isPrime_bot⟩
  have hcomap : PrimeSpectrum.comap f genB = ⟨⊥, Ideal.isPrime_bot⟩ :=
    PrimeSpectrum.ext (eq_bot_iff.mpr fun a ha =>
      hf ((Ideal.mem_bot.mp ha).trans (map_zero f).symm) ▸ Ideal.mem_bot.mpr rfl)
  refine ⟨PrimeSpectrum.comap f genB, hVU ?_, ⟨genB, rfl⟩⟩
  rw [hcomap]; exact fun hm => hs0 (Ideal.mem_bot.mp hm)

end Mo124209SecE

open IsLocalRing OMA.S_mo_124209 Mo124209SecD Mo124209SecE in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124209.main) := by
  intro hmain
  have hbase : ∃ K : CommRingCat.{0}, IsField (K : Type) ∧
      Nonempty (schemeDiagram ⟶ (Functor.const ℕᵒᵖ).obj (AlgebraicGeometry.Spec K)) :=
    ⟨CommRingCat.of ℚ, Field.toIsField ℚ,
      ⟨{ app := fun i => AlgebraicGeometry.Spec.map
           (show CommRingCat.of ℚ ⟶ ringDiagram.obj i.unop from
             CommRingCat.ofHom ((algebraMap P3 (StageRing i.unop)).comp (algebraMap ℚ P3)))
         naturality := fun i j f => by
           have hab : j.unop ≤ i.unop := leOfHom f.unop
           let gi : CommRingCat.of ℚ ⟶ CommRingCat.of (StageRing i.unop) :=
             CommRingCat.ofHom ((algebraMap P3 (StageRing i.unop)).comp (algebraMap ℚ P3))
           let gj : CommRingCat.of ℚ ⟶ CommRingCat.of (StageRing j.unop) :=
             CommRingCat.ofHom ((algebraMap P3 (StageRing j.unop)).comp (algebraMap ℚ P3))
           let tf : CommRingCat.of (StageRing j.unop) ⟶ CommRingCat.of (StageRing i.unop) :=
             CommRingCat.ofHom (transHom hab)
           have hcomp : gj ≫ tf = gi := by
             ext q
             change transHom hab (algebraMap P3 (StageRing j.unop) (algebraMap ℚ P3 q)) =
               algebraMap P3 (StageRing i.unop) (algebraMap ℚ P3 q)
             simp [transHom, rawTrans]
           change AlgebraicGeometry.Spec.map tf ≫ AlgebraicGeometry.Spec.map gj =
             AlgebraicGeometry.Spec.map gi ≫ 𝟙 _
           rw [Category.comp_id, ← AlgebraicGeometry.Spec.map_comp, hcomp] }⟩⟩
  have htrans : ∀ ⦃i j : ℕᵒᵖ⦄ (f : i ⟶ j),
      AlgebraicGeometry.IsAffineHom (schemeDiagram.map f) ∧
        AlgebraicGeometry.IsDominant (schemeDiagram.map f) := fun i j f => by
    have hab : j.unop ≤ i.unop := leOfHom f.unop
    change AlgebraicGeometry.IsAffineHom
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (transHom hab))) ∧
      AlgebraicGeometry.IsDominant
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (transHom hab)))
    exact ⟨inferInstance, isDominant_spec_of_injective (transHom hab) (transHom_injective hab)⟩
  let Z : AlgebraicGeometry.Scheme.{0} := AlgebraicGeometry.Spec (CommRingCat.of ZRing)
  have hz2s : zIdeal.IsTwoSided := ⟨fun {_ _} ha => Ideal.mul_mem_right _ _ ha⟩
  let mkZ : LimitRing →+* ZRing :=
    @Ideal.Quotient.mk LimitRing CommRing.toRing zIdeal hz2s
  let mkZH : CommRingCat.of LimitRing ⟶ CommRingCat.of ZRing := CommRingCat.ofHom mkZ
  let ι : Z ⟶ schemeCone.pt := AlgebraicGeometry.Spec.map mkZH
  have hι_cl : AlgebraicGeometry.IsClosedImmersion ι :=
    AlgebraicGeometry.IsClosedImmersion.spec_of_surjective mkZH
      (@Ideal.Quotient.mk_surjective LimitRing CommRing.toRing zIdeal hz2s)
  have hZ_reg : IsRegularScheme Z := isRegularScheme_spec ZRing
  obtain ⟨i, Zi, ιi, p, hcl_i, hreg_i, hpb⟩ :=
    hmain ℕᵒᵖ schemeDiagram schemeCone ⟨schemeConeIsLimit⟩
      (spec_localization_props limitSubmonoid)
      (fun k => spec_localization_props (Submonoid.powers (dPoly k.unop)))
      hbase htrans Z ι hι_cl hZ_reg
  let n : ℕ := i.unop
  let A := StageRing n
  have _ : AlgebraicGeometry.IsAffine (schemeDiagram.obj i) :=
    inferInstanceAs (AlgebraicGeometry.IsAffine (AlgebraicGeometry.Spec (CommRingCat.of A)))
  have ⟨haffZi, hsurj_app⟩ :=
    AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine ιi
  let B : CommRingCat.{0} := Zi.presheaf.obj (op ⊤)
  let SA : AlgebraicGeometry.Scheme.{0} := AlgebraicGeometry.Spec (CommRingCat.of A)
  let ιi' : Zi ⟶ SA := ιi
  let gA : CommRingCat.of A ≅ SA.presheaf.obj (op ⊤) :=
    (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of A)).symm
  let ψHom : CommRingCat.of A ⟶ B := gA.hom ≫ ιi'.appTop
  have hψ_surj : Function.Surjective ψHom.hom :=
    hsurj_app.comp gA.commRingCatIsoToRingEquiv.surjective
  let I : Ideal A := RingHom.ker ψHom.hom
  let eB : (A ⧸ I) ≃+* B := RingHom.quotientKerEquivOfSurjective hψ_surj
  have hregB : IsRegularRing B := by
    have _ : IsNoetherianRing A :=
      IsLocalization.isNoetherianRing (Submonoid.powers (dPoly n)) A inferInstance
    have _ : IsNoetherianRing B :=
      isNoetherianRing_of_ringEquiv (A ⧸ I) eB
    rw [isRegularRing_iff]
    intro q hq
    let x : AlgebraicGeometry.Spec B := ⟨q, hq⟩
    let px : PrimeSpectrum B := ⟨q, hq⟩
    let _ : Algebra B ((AlgebraicGeometry.Spec.structureSheaf B).presheaf.stalk px) :=
      AlgebraicGeometry.StructureSheaf.stalkAlgebra B px
    have _ : IsLocalization.AtPrime
        ((AlgebraicGeometry.Spec.structureSheaf B).presheaf.stalk px) q :=
      AlgebraicGeometry.StructureSheaf.IsLocalization.to_stalk B px
    let stalkEqv : Zi.presheaf.stalk (Zi.isoSpec.inv x) ≃+*
        (AlgebraicGeometry.Spec B).presheaf.stalk x :=
      (asIso (Zi.isoSpec.inv.stalkMap x)).commRingCatIsoToRingEquiv
    let locEqv : ((AlgebraicGeometry.Spec.structureSheaf B).presheaf.stalk px) ≃+*
        Localization.AtPrime q :=
      (IsLocalization.algEquiv q.primeCompl
        (Localization.AtPrime q)
        ((AlgebraicGeometry.Spec.structureSheaf B).presheaf.stalk px)).toRingEquiv.symm
    exact @IsRegularLocalRing.of_ringEquiv _ _ (hreg_i.2 (Zi.isoSpec.inv x)) _ _
      (stalkEqv.trans locEqv)
  have hregAI : IsRegularRing (A ⧸ I) :=
    @isRegularRing_of_ringEquiv _ _ _ _ hregB eB.symm
  -- Naturality helper for `(Spec.map f).appTop`:
  have hSpec_app : ∀ {R S : CommRingCat.{0}} (f : R ⟶ S),
      (AlgebraicGeometry.Scheme.ΓSpecIso R).inv ≫ (AlgebraicGeometry.Spec.map f).appTop =
        f ≫ (AlgebraicGeometry.Scheme.ΓSpecIso S).inv := fun f =>
    (AlgebraicGeometry.Scheme.ΓSpecIso_inv_naturality f).symm
  -- Step 1: `J := Ideal.map (toLimit n) I ≤ zIdeal` from `hpb.w`!
  let J : Ideal LimitRing := Ideal.map (toLimit n) I
  let toLimH : CommRingCat.of A ⟶ CommRingCat.of LimitRing := CommRingCat.ofHom (toLimit n)
  have hJ_le : J ≤ zIdeal := Ideal.map_le_iff_le_comap.mpr fun a ha => by
    have hw := congrArg AlgebraicGeometry.Scheme.Hom.appTop hpb.w
    let pZ : B ⟶ CommRingCat.of ZRing :=
      p.appTop ≫ (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of ZRing)).hom
    have h1 : ψHom ≫ pZ = toLimH ≫ mkZH := by
      let f1 := (AlgebraicGeometry.Spec.map toLimH).appTop
      let f2 := (AlgebraicGeometry.Spec.map mkZH).appTop
      let gZ := (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of ZRing)).hom
      have hcomp1 : ιi'.appTop ≫ p.appTop = f1 ≫ f2 :=
        ((AlgebraicGeometry.Scheme.Hom.comp_appTop p ιi).symm.trans hw).trans
          (AlgebraicGeometry.Scheme.Hom.comp_appTop ι (schemeCone.π.app i))
      have hs1 : ψHom ≫ pZ = gA.hom ≫ (ιi'.appTop ≫ p.appTop) ≫ gZ := by
        dsimp only [ψHom, pZ, gZ]; simp only [Category.assoc]
      have hs2 : gA.hom ≫ (f1 ≫ f2) ≫ gZ = toLimH ≫ mkZH := by
        have ha1 : gA.hom ≫ (f1 ≫ f2) ≫ gZ =
            ((AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f1) ≫ f2 ≫ gZ := by
          dsimp only [gA, Iso.symm_hom]; simp only [Category.assoc]
        rw [ha1, hSpec_app toLimH, Category.assoc toLimH,
          ← Category.assoc (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of LimitRing)).inv,
          hSpec_app mkZH, Category.assoc mkZH, Iso.inv_hom_id, Category.comp_id]
      exact (hs1.trans (congrArg (fun u => gA.hom ≫ u ≫ gZ) hcomp1)).trans hs2
    have hev : pZ.hom (ψHom.hom a) = mkZ (toLimit n a) := ConcreteCategory.congr_hom h1 a
    have ha0 : ψHom.hom a = 0 := ha
    rw [ha0, map_zero pZ.hom] at hev
    have hz_iff : ∀ u : LimitRing, mkZ u = 0 ↔ u ∈ zIdeal := fun _ =>
      Submodule.Quotient.mk_eq_zero zIdeal
    exact (hz_iff (toLimit n a)).mp hev.symm
  -- Step 2: `zIdeal ≤ J` from pullback universal property on `W = Spec (LimitRing ⧸ J)`!
  have hz_le : zIdeal ≤ J := by
    let QJ : Type := @HasQuotient.Quotient LimitRing (Ideal LimitRing)
      Submodule.hasQuotient J
    let _ : CommRing QJ := Ideal.Quotient.commRing J
    have hJ2s : J.IsTwoSided := ⟨fun {_ _} ha => Ideal.mul_mem_right _ _ ha⟩
    let mkJ : LimitRing →+* QJ :=
      @Ideal.Quotient.mk LimitRing CommRing.toRing J hJ2s
    have hJ_iff : ∀ u : LimitRing, mkJ u = 0 ↔ u ∈ J := fun _ =>
      Submodule.Quotient.mk_eq_zero J
    let mkJH : CommRingCat.of LimitRing ⟶ CommRingCat.of QJ := CommRingCat.ofHom mkJ
    let W := AlgebraicGeometry.Spec (CommRingCat.of QJ)
    let qAI : (A ⧸ I) →+* QJ :=
      Ideal.Quotient.lift I (mkJ.comp (toLimit n))
        (fun a ha => (hJ_iff (toLimit n a)).mpr (Ideal.mem_map_of_mem _ ha))
    let qB : B ⟶ CommRingCat.of QJ := CommRingCat.ofHom (qAI.comp eB.symm.toRingHom)
    have hψ_qB : ψHom ≫ qB = toLimH ≫ mkJH := by
      ext a
      change qAI (eB.symm (eB (Ideal.Quotient.mk I a))) = mkJ (toLimit n a)
      rw [eB.symm_apply_apply]; rfl
    let q₁ : W ⟶ Zi := AlgebraicGeometry.Spec.map qB ≫ Zi.isoSpec.inv
    let q₂ : W ⟶ schemeCone.pt := AlgebraicGeometry.Spec.map mkJH
    have hsq : q₁ ≫ ιi = q₂ ≫ schemeCone.π.app i := by
      have hnat : Zi.isoSpec.inv ≫ ιi' =
          AlgebraicGeometry.Spec.map ιi'.appTop ≫ SA.isoSpec.inv :=
        (AlgebraicGeometry.Scheme.isoSpec_inv_naturality ιi').symm
      have hisoA : SA.isoSpec.inv =
          AlgebraicGeometry.Spec.map
            (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of A)).inv := by
        rw [AlgebraicGeometry.Scheme.isoSpec_Spec]; rfl
      have hq1 : AlgebraicGeometry.Spec.map qB ≫ (Zi.isoSpec.inv ≫ ιi') =
          AlgebraicGeometry.Spec.map mkJH ≫ AlgebraicGeometry.Spec.map toLimH := by
        have hisoA' : SA.isoSpec.inv = AlgebraicGeometry.Spec.map gA.hom := hisoA
        have h1' : AlgebraicGeometry.Spec.map qB ≫ (Zi.isoSpec.inv ≫ ιi') =
            AlgebraicGeometry.Spec.map qB ≫
              (AlgebraicGeometry.Spec.map ιi'.appTop ≫ AlgebraicGeometry.Spec.map gA.hom) :=
          congrArg (AlgebraicGeometry.Spec.map qB ≫ ·) (hnat.trans (by rw [hisoA']))
        have h2' : AlgebraicGeometry.Spec.map ιi'.appTop ≫ AlgebraicGeometry.Spec.map gA.hom =
            AlgebraicGeometry.Spec.map (gA.hom ≫ ιi'.appTop) :=
          (AlgebraicGeometry.Spec.map_comp gA.hom ιi'.appTop).symm
        have h3' : AlgebraicGeometry.Spec.map qB ≫ AlgebraicGeometry.Spec.map ψHom =
            AlgebraicGeometry.Spec.map (ψHom ≫ qB) :=
          (AlgebraicGeometry.Spec.map_comp ψHom qB).symm
        exact ((h1'.trans (congrArg (AlgebraicGeometry.Spec.map qB ≫ ·) h2')).trans h3').trans
          (by rw [hψ_qB]; exact AlgebraicGeometry.Spec.map_comp toLimH mkJH)
      exact (Category.assoc (AlgebraicGeometry.Spec.map qB) Zi.isoSpec.inv ιi').trans hq1
    let lft : W ⟶ Z := hpb.lift q₁ q₂ hsq
    have hsnd := congrArg AlgebraicGeometry.Scheme.Hom.appTop (hpb.lift_snd q₁ q₂ hsq)
    let v : CommRingCat.of ZRing ⟶ CommRingCat.of QJ :=
      (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of ZRing)).inv ≫ lft.appTop ≫
        (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of QJ)).hom
    have hv : mkZH ≫ v = mkJH := by
      have hcl : (AlgebraicGeometry.Spec.map mkZH).appTop ≫ lft.appTop =
          (AlgebraicGeometry.Spec.map mkJH).appTop :=
        (AlgebraicGeometry.Scheme.Hom.comp_appTop lft ι).symm.trans hsnd
      have hv1 : mkZH ≫ v =
          (mkZH ≫ (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of ZRing)).inv) ≫
            lft.appTop ≫ (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of QJ)).hom :=
        (Category.assoc _ _ _).symm
      rw [hv1, ← hSpec_app mkZH, Category.assoc,
        ← Category.assoc (AlgebraicGeometry.Spec.map mkZH).appTop, hcl,
        ← Category.assoc, hSpec_app mkJH, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    intro x hx
    have hz_iff : ∀ u : LimitRing, mkZ u = 0 ↔ u ∈ zIdeal := fun _ =>
      Submodule.Quotient.mk_eq_zero zIdeal
    have hev : v.hom (mkZ x) = mkJ x := ConcreteCategory.congr_hom hv x
    rw [(hz_iff x).mpr hx, map_zero v.hom] at hev
    exact (hJ_iff x).mp hev.symm
  exact not_isRegularRing_stage_quot n
    (fun K q _ hKq => Mo124209SecB.quotientLocalizationEquiv K q hKq)
    (fun {T} _ _ _ K hK _ => by
      have h : Module.finrank (ResidueField (T ⧸ K)) (CotangentSpace (T ⧸ K)) +
          Module.finrank (ResidueField T) (Mo124209SecB.cotangentSubmodule K) =
          Module.finrank (ResidueField T) (CotangentSpace T) :=
        Mo124209SecB.finrank_cotangent_quot_eq K
          (hK.trans (Ideal.pow_le_self (by omega)))
      have hcs0 : Mo124209SecB.cotangentSubmodule K = ⊥ :=
        le_bot_iff.mp (Submodule.span_le.mpr (by
          rintro _ ⟨x, hx, rfl⟩
          exact ((maximalIdeal T).toCotangent_eq_zero x).mpr (hK hx)))
      rwa [hcs0, finrank_bot, add_zero] at h)
    I (le_antisymm hJ_le hz_le) hregAI
