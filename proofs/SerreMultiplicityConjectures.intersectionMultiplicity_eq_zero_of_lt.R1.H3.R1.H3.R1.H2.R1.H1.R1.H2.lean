import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Normalization of a one-dimensional complete Noetherian local domain `A`.

Let `B` be the integral closure of `A` in its fraction field and `x` a nonzero element of the
maximal ideal. The ideals `x ^ n B ∩ A` decrease to zero. By a Chevalley argument (completeness)
one of them lies in `x A`, and then `x ^ n B ⊆ A`. So `B` is finite over `A`. Idempotents lift
along `m B`, so the domain `B` is local. It is then a local Dedekind domain that is not a field.
-/

namespace OMA.P_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2

open IsLocalRing

lemma pi_mem {R : Type} [CommRing R] (I : Ideal R) {r : ℕ} (v : Fin r → R) :
    v ∈ (I • ⊤ : Submodule R (Fin r → R)) ↔ ∀ i, v i ∈ I := by
  constructor
  · intro h i
    have h1 : LinearMap.proj (R := R) (φ := fun _ : Fin r => R) i v ∈
        (I • ⊤ : Submodule R (Fin r → R)).map (LinearMap.proj i) := Submodule.mem_map_of_mem h
    rw [Submodule.map_smul''] at h1
    have h2 := Submodule.smul_mono (le_refl I) (le_top : Submodule.map (LinearMap.proj (R := R)
      (φ := fun _ : Fin r => R) i) ⊤ ≤ ⊤) h1
    simpa using h2
  · intro h
    have : v = ∑ i, v i • (Pi.single i (1 : R) : Fin r → R) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (h i) trivial

lemma precomplete_pi {R : Type} [CommRing R] (I : Ideal R) [IsPrecomplete I R] (r : ℕ) :
    IsPrecomplete I (Fin r → R) := by
  refine ⟨fun f hf => ?_⟩
  have key : ∀ i : Fin r, ∃ L : R, ∀ n, f n i ≡ L [SMOD (I ^ n • ⊤ : Submodule R R)] := by
    intro i
    refine IsPrecomplete.prec inferInstance (f := fun n => f n i) ?_
    intro m n hmn
    have h := hf hmn
    rw [SModEq.sub_mem, pi_mem] at h
    rw [SModEq.sub_mem]
    simpa using h i
  choose L hL using key
  refine ⟨L, fun n => ?_⟩
  rw [SModEq.sub_mem, pi_mem]
  intro i
  have h := hL i n
  rw [SModEq.sub_mem] at h
  simpa using h

lemma complete_of_finite {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (M : Type) [AddCommGroup M] [Module R M]
    [Module.Finite R M] : IsAdicComplete (maximalIdeal R) M := by
  obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' R M
  have : IsPrecomplete (maximalIdeal R) (Fin r → R) := precomplete_pi _ r
  have hp : IsPrecomplete (maximalIdeal R) M := by
    rw [← AdicCompletion.of_surjective_iff]
    intro z
    obtain ⟨w, hw⟩ := AdicCompletion.map_surjective (maximalIdeal R) hf z
    obtain ⟨v, rfl⟩ := AdicCompletion.of_surjective (maximalIdeal R) (Fin r → R) w
    exact ⟨f v, by rw [← hw, AdicCompletion.map_of]⟩
  exact { toIsHausdorff := inferInstance, toIsPrecomplete := hp }

lemma complete_algebra {R B : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] [CommRing B] [Algebra R B] [Module.Finite R B] :
    IsAdicComplete ((maximalIdeal R).map (algebraMap R B)) B := by
  have h : IsAdicComplete (maximalIdeal R) B := complete_of_finite B
  exact { toIsHausdorff := IsHausdorff.map_algebraMap_iff.mpr h.toIsHausdorff
          toIsPrecomplete := IsPrecomplete.map_algebraMap_iff.mpr h.toIsPrecomplete }

lemma artinian_quot {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (k : ℕ) :
    IsArtinianRing (A ⧸ maximalIdeal A ^ k) := by
  rw [isArtinianRing_iff_krullDimLE_zero]
  refine Ring.KrullDimLE.mk₀ fun Q hQ => ?_
  have hc : (Q.comap (Ideal.Quotient.mk (maximalIdeal A ^ k))).IsPrime := Ideal.comap_isPrime _ _
  have hle : maximalIdeal A ≤ Q.comap (Ideal.Quotient.mk (maximalIdeal A ^ k)) := by
    refine hc.le_of_pow_le (n := k) fun a ha => ?_
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact Q.zero_mem
  have hmax : (Q.comap (Ideal.Quotient.mk (maximalIdeal A ^ k))).IsMaximal := by
    rw [← (maximalIdeal.isMaximal A).eq_of_le hc.ne_top hle]
    exact maximalIdeal.isMaximal A
  exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := A) Q hmax

lemma stable {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : ℕ → Ideal A) (hI : Antitone I) (k : ℕ) :
    ∃ N, ∀ n, I N ≤ I n ⊔ maximalIdeal A ^ k := by
  have := artinian_quot (A := A) k
  let F : ℕ →o (Submodule (A ⧸ maximalIdeal A ^ k) (A ⧸ maximalIdeal A ^ k))ᵒᵈ :=
    ⟨fun n => OrderDual.toDual ((I n).map (Ideal.Quotient.mk (maximalIdeal A ^ k))),
      fun a b hab => Ideal.map_mono (hI hab)⟩
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes F
  refine ⟨N, fun n => ?_⟩
  rcases le_total n N with h | h
  · exact (hI h).trans le_sup_left
  · have h1 : (I N).map (Ideal.Quotient.mk (maximalIdeal A ^ k)) =
        (I n).map (Ideal.Quotient.mk (maximalIdeal A ^ k)) := hN n h
    have h2 : I N ≤ ((I n).map (Ideal.Quotient.mk (maximalIdeal A ^ k))).comap
        (Ideal.Quotient.mk (maximalIdeal A ^ k)) := by
      rw [← h1]; exact Ideal.le_comap_map
    rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker] at h2

lemma closed {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (I : Ideal A) (y : A)
    (j₀ : ℕ) (h : ∀ j, j₀ ≤ j → y ∈ I ⊔ maximalIdeal A ^ j) : y ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine IsHausdorff.haus (I := maximalIdeal A) (M := A ⧸ I) inferInstance _ fun n => ?_
  rw [SModEq.zero]
  obtain ⟨i, hi, z, hz, rfl⟩ := Submodule.mem_sup.mp (h (max j₀ n) (le_max_left _ _))
  have hz' : z ∈ maximalIdeal A ^ n := Ideal.pow_le_pow_right (le_max_right _ _) hz
  have : Ideal.Quotient.mk I (i + z) = z • (1 : A ⧸ I) := by
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hi, zero_add, Algebra.smul_def, mul_one]
    rfl
  rw [this]
  exact Submodule.smul_mem_smul hz' trivial

/-- Chevalley: a decreasing sequence of ideals with zero intersection is eventually inside every
power of the maximal ideal. -/
lemma chevalley {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] (I : ℕ → Ideal A) (hI : Antitone I)
    (h0 : ∀ a, (∀ n, a ∈ I n) → a = 0) (k₀ : ℕ) : ∃ N, I N ≤ maximalIdeal A ^ k₀ := by
  choose N hN using stable I hI
  let M : ℕ → ℕ := fun k => k + ∑ i ∈ Finset.range (k + 1), N i
  have hNM : ∀ k, N k ≤ M k := fun k =>
    (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (Nat.le_add_left _ _)
  have hstep : ∀ k, ∀ y : I (M k), ∃ z : I (M (k + 1)), (z : A) - y ∈ maximalIdeal A ^ k := by
    rintro k ⟨y, hy⟩
    obtain ⟨z, hz, w, hw, hzw⟩ := Submodule.mem_sup.mp (hN k (M (k + 1)) (hI (hNM k) hy))
    refine ⟨⟨z, hz⟩, ?_⟩
    have : z - y = -w := by rw [← hzw]; ring
    change z - y ∈ _
    rw [this]
    exact neg_mem hw
  choose g hg using hstep
  refine ⟨M k₀, fun y hy => ?_⟩
  let s : (j : ℕ) → I (M (k₀ + j)) := fun j => Nat.rec ⟨y, hy⟩ (fun j z => g (k₀ + j) z) j
  have hs : ∀ j, (s (j + 1)).1 - (s j).1 ∈ maximalIdeal A ^ (k₀ + j) := fun j => hg (k₀ + j) (s j)
  have hdiff : ∀ m d, (s (m + d)).1 - (s m).1 ∈ maximalIdeal A ^ (k₀ + m) := by
    intro m d
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := Ideal.pow_le_pow_right (I := maximalIdeal A)
        (show k₀ + m ≤ k₀ + (m + d) by omega) (hs (m + d))
      have := add_mem h1 ih
      rwa [sub_add_sub_cancel] at this
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := maximalIdeal A) (M := A) inferInstance
    (f := fun n => (s n).1) (by
      intro m n hmn
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      rw [SModEq.sub_mem]
      have := Ideal.pow_le_pow_right (I := maximalIdeal A) (show m ≤ k₀ + m by omega) (hdiff m d)
      have := neg_mem this
      rw [neg_sub] at this
      simpa using this)
  have hL' : ∀ n, (s n).1 - L ∈ maximalIdeal A ^ n := by
    intro n
    have := hL n
    rw [SModEq.sub_mem] at this
    simpa using this
  have hL0 : L = 0 := by
    refine h0 L fun n => closed (I n) L n fun j hj => ?_
    have h1 : (s j).1 ∈ I n := hI (show n ≤ M (k₀ + j) by simp only [M]; omega) (s j).2
    have : L = (s j).1 + -((s j).1 - L) := by ring
    rw [this]
    exact add_mem (Ideal.mem_sup_left h1) (Ideal.mem_sup_right (neg_mem (hL' j)))
  have h1 := hL' k₀
  rw [hL0, sub_zero] at h1
  have h2 := Ideal.pow_le_pow_right (I := maximalIdeal A) (show k₀ ≤ k₀ + 0 by omega) (hdiff 0 k₀)
  rw [zero_add] at h2
  have h3 := sub_mem h1 h2
  rw [sub_sub_cancel] at h3
  exact h3

lemma pow_le_span {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsDomain A]
    [Ring.DimensionLEOne A] (a : A) (ha : a ≠ 0) : ∃ k, maximalIdeal A ^ k ≤ Ideal.span {a} := by
  obtain ⟨k, hk⟩ := Ideal.exists_radical_pow_le_of_fg (Ideal.span {a}) (IsNoetherian.noetherian _)
  refine ⟨k, (Ideal.pow_right_mono ?_ k).trans hk⟩
  rw [Ideal.radical_eq_sInf]
  refine le_sInf ?_
  rintro Q ⟨hQ, hQp⟩
  have hQ0 : Q ≠ ⊥ := by
    rintro rfl
    exact ha (by simpa using hQ (Ideal.mem_span_singleton_self a))
  exact (eq_maximalIdeal (Ring.DimensionLEOne.maximalOfPrime hQ0 hQp)).ge

lemma conductor {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsDomain A]
    [Ring.DimensionLEOne A] [IsAdicComplete (maximalIdeal A) A] (x : A) (hx : x ≠ 0)
    (hxm : x ∈ maximalIdeal A) :
    ∃ n, ∀ b : integralClosure A (FractionRing A),
      ∃ a : A, algebraMap A (integralClosure A (FractionRing A)) a =
        algebraMap A (integralClosure A (FractionRing A)) x ^ n * b := by
  let B := integralClosure A (FractionRing A)
  let φ : A →+* B := algebraMap A B
  have hφ : Function.Injective φ := FaithfulSMul.algebraMap_injective A B
  have hφx : φ x ≠ 0 := fun h => hx (hφ (by rw [h, map_zero]))
  have hnu : ¬ IsUnit (φ x) := fun h =>
    (mem_maximalIdeal x).mp hxm (isUnit_of_map_unit φ x h)
  let I : ℕ → Ideal A := fun n => (Ideal.span {φ x ^ n}).comap φ
  have hI : Antitone I := fun m n hmn => Ideal.comap_mono
    (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ hmn))
  have h0 : ∀ a, (∀ n, a ∈ I n) → a = 0 := by
    intro a ha
    by_contra hne
    obtain ⟨k, hk⟩ := pow_le_span a hne
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hk (Ideal.pow_mem_pow hxm k))
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (Ideal.mem_comap.mp (ha (k + 1)))
    apply hnu
    refine IsUnit.of_mul_eq_one (φ c * b) ?_
    apply mul_left_cancel₀ (pow_ne_zero k hφx)
    calc φ x ^ k * (φ x * (φ c * b)) = φ c * (b * φ x ^ (k + 1)) := by ring
      _ = φ (c * a) := by rw [hb, map_mul]
      _ = φ x ^ k * 1 := by rw [hc, map_pow, mul_one]
  obtain ⟨k, hk⟩ := pow_le_span x hx
  obtain ⟨n, hn⟩ := chevalley I hI h0 k
  refine ⟨n, fun b => ?_⟩
  have hex : ∃ m, ∃ a : A, φ a = φ x ^ m * b := by
    obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (nonZeroDivisors A) (b : FractionRing A)
    obtain ⟨m, hm⟩ := pow_le_span (s : A) (nonZeroDivisors.coe_ne_zero s)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hm (Ideal.pow_mem_pow hxm m))
    have h1 : φ p = φ s * b := by
      apply Subtype.ext
      change algebraMap A (FractionRing A) p = algebraMap A (FractionRing A) s * b
      rw [← hps, mul_comm]
    refine ⟨m, c * p, ?_⟩
    rw [map_mul, h1, ← map_pow, ← hc, map_mul, mul_assoc]
  classical
  obtain ⟨a, ha⟩ := Nat.find_spec hex
  have hmn : Nat.find hex ≤ n := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
    rw [hm] at ha
    have haI : a ∈ I n := by
      refine hI (show n ≤ m + 1 by omega) ?_
      exact Ideal.mem_comap.mpr (Ideal.mem_span_singleton'.mpr ⟨b, by rw [ha, mul_comm]⟩)
    obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton'.mp (hk (hn haI))
    refine Nat.find_min hex (m := m) (by omega) ⟨a', ?_⟩
    apply mul_left_cancel₀ hφx
    rw [← mul_assoc, ← pow_succ', ← ha, ← ha', map_mul, mul_comm]
  refine ⟨x ^ (n - Nat.find hex) * a, ?_⟩
  change φ _ = φ x ^ n * b
  rw [map_mul, ha, map_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hmn]

lemma finite_closure {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsDomain A]
    (x : A) (hx : x ≠ 0) (n : ℕ)
    (h : ∀ b : integralClosure A (FractionRing A),
      ∃ a : A, algebraMap A (integralClosure A (FractionRing A)) a =
        algebraMap A (integralClosure A (FractionRing A)) x ^ n * b) :
    Module.Finite A (integralClosure A (FractionRing A)) := by
  let B := integralClosure A (FractionRing A)
  have hφ : Function.Injective (algebraMap A B) := FaithfulSMul.algebraMap_injective A B
  let ψ : B →ₗ[A] LinearMap.range (Algebra.linearMap A B) :=
    (LinearMap.mulLeft A (algebraMap A B x ^ n)).codRestrict _ (fun b => by
      obtain ⟨a, ha⟩ := h b
      exact ⟨a, ha⟩)
  have : IsNoetherian A (LinearMap.range (Algebra.linearMap A B)) :=
    isNoetherian_of_surjective (Algebra.linearMap A B).rangeRestrict
      (LinearMap.range_rangeRestrict _)
  refine Module.Finite.of_injective ψ ?_
  intro b c hbc
  have h1 : algebraMap A B x ^ n * b = algebraMap A B x ^ n * c := congrArg Subtype.val hbc
  exact mul_left_cancel₀ (pow_ne_zero n fun h0 => hx (hφ (by rw [h0, map_zero]))) h1

lemma local_of_finite {A B : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] [CommRing B] [IsDomain B] [Algebra A B]
    [Module.Finite A B] : IsLocalRing B := by
  let J : Ideal B := (maximalIdeal A).map (algebraMap A B)
  have hJc : IsAdicComplete J B := complete_algebra
  have hH : HenselianRing B J := inferInstance
  have hunit : ∀ u : B, IsUnit (Ideal.Quotient.mk J u) → IsUnit u := by
    intro u hu
    have := isLocalHom_of_le_jacobson_bot J hH.jac
    exact isUnit_of_map_unit (Ideal.Quotient.mk J) u hu
  have hNB : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  have hart : IsArtinianRing (B ⧸ J) := by
    rw [isArtinianRing_iff_krullDimLE_zero]
    refine Ring.KrullDimLE.mk₀ fun Q hQ => ?_
    have hQ1 : (Q.comap (Ideal.Quotient.mk J)).IsPrime := Ideal.comap_isPrime _ _
    have hQ2 : ((Q.comap (Ideal.Quotient.mk J)).comap (algebraMap A B)).IsPrime :=
      Ideal.comap_isPrime _ _
    have hle : maximalIdeal A ≤ (Q.comap (Ideal.Quotient.mk J)).comap (algebraMap A B) := by
      intro a ha
      rw [Ideal.mem_comap, Ideal.mem_comap,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem (algebraMap A B) ha)]
      exact Q.zero_mem
    have hm1 : ((Q.comap (Ideal.Quotient.mk J)).comap (algebraMap A B)).IsMaximal := by
      rw [← (maximalIdeal.isMaximal A).eq_of_le hQ2.ne_top hle]
      exact maximalIdeal.isMaximal A
    have hm2 : (Q.comap (Ideal.Quotient.mk J)).IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := A) _ hm1
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := B) Q hm2
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun b => ?_
  let β := Ideal.Quotient.mk J b
  obtain ⟨n, y, hy⟩ := IsArtinian.exists_pow_succ_smul_dvd (R := B ⧸ J) (M := B ⧸ J) β 1
  have hy1 : β ^ (n + 1) * y = β ^ n := by simpa using hy
  have hit : ∀ k, β ^ (n + k) * y ^ k = β ^ n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc β ^ (n + (k + 1)) * y ^ (k + 1) = (β ^ (n + 1) * y) * (β ^ k * y ^ k) := by ring
        _ = β ^ (n + k) * y ^ k := by rw [hy1]; ring
        _ = β ^ n := ih
  have h2 := hit (n + 1)
  let ε := β ^ (n + 1) * y ^ (n + 1)
  have hε1 : β ^ n * ε = β ^ n := by
    rw [← h2]
    change β ^ (n + (n + 1)) * y ^ (n + 1) * (β ^ (n + 1) * y ^ (n + 1)) = _
    calc _ = (β ^ (n + (n + 1)) * y ^ (n + 1)) * (β ^ (n + 1) * y ^ (n + 1)) := rfl
      _ = β ^ n * (β ^ (n + 1) * y ^ (n + 1)) := by rw [h2]
      _ = β ^ (n + (n + 1)) * y ^ (n + 1) := by ring
  have hε : ε * ε = ε := by
    calc ε * ε = (β ^ n * ε) * (β * y ^ (n + 1)) := by simp only [ε]; ring
      _ = ε := by rw [hε1]; simp only [ε]; ring
  obtain ⟨e, he⟩ := Ideal.Quotient.mk_surjective ε
  obtain ⟨r, hr, hre⟩ := hH.is_henselian (Polynomial.X ^ 2 - Polynomial.X)
    (Polynomial.monic_X_pow_sub (by simp)) e
    (by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, map_sub, map_pow, he]
      rw [pow_two, hε, sub_self])
    (by
      refine IsUnit.of_mul_eq_one (2 * ε - 1) ?_
      simp only [Polynomial.derivative_X_pow, Polynomial.derivative_X,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, map_sub, map_mul, map_pow, map_one, he, Polynomial.eval_C]
      have h2' : (Ideal.Quotient.mk J) ((2 : ℕ) : B) = 2 := by
        rw [Nat.cast_ofNat]; exact map_ofNat _ 2
      rw [h2']
      calc _ = 4 * (ε * ε) - 4 * ε + 1 := by ring
        _ = 1 := by rw [hε]; ring)
  have hr0 : r * (r - 1) = 0 := by
    have : r ^ 2 - r = 0 := by simpa [Polynomial.IsRoot] using hr
    linear_combination this
  have hrε : Ideal.Quotient.mk J r = ε := by
    rw [← he, Ideal.Quotient.eq]; exact hre
  rcases mul_eq_zero.mp hr0 with h | h
  · right
    apply hunit
    have hε0 : ε = 0 := by rw [← hrε, h, map_zero]
    have hβ : β ^ n = 0 := by rw [← hε1, hε0, mul_zero]
    rw [map_sub, map_one]
    exact IsNilpotent.isUnit_one_sub ⟨n, hβ⟩
  · left
    apply hunit
    have hε0 : ε = 1 := by rw [← hrε, sub_eq_zero.mp h, map_one]
    refine IsUnit.of_mul_eq_one (β ^ n * y ^ (n + 1)) ?_
    rw [← hε0]
    change β * (β ^ n * y ^ (n + 1)) = β ^ (n + 1) * y ^ (n + 1)
    ring

lemma normalization {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsDomain A]
    [Ring.DimensionLEOne A] [IsAdicComplete (maximalIdeal A) A] (hA : maximalIdeal A ≠ ⊥) :
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V)
      (_ : Algebra A V), Module.Finite A V ∧ Function.Injective (algebraMap A V) ∧
      ∃ k, ∀ s ∈ maximalIdeal A ^ k, ∀ v : V, ∃ a, algebraMap A V a = s • v := by
  obtain ⟨x, hxm, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
  obtain ⟨n, hn⟩ := conductor x hx hxm
  have hfin := finite_closure x hx n hn
  let B := integralClosure A (FractionRing A)
  have hφ : Function.Injective (algebraMap A B) := FaithfulSMul.algebraMap_injective A B
  have hloc : IsLocalRing B := local_of_finite (A := A)
  have hnoe : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  have hic : IsIntegrallyClosed B := integralClosure.isIntegrallyClosedOfFiniteExtension
    (FractionRing A)
  have hdim : Ring.DimensionLEOne B := Ring.DimensionLEOne.integralClosure A (FractionRing A)
  have hded : IsDedekindDomain B := { }
  have hnf : ¬ IsField B := by
    intro hf
    have h1 : algebraMap A B x ≠ 0 := fun h0 => hx (hφ (by rw [h0, map_zero]))
    obtain ⟨y, hy⟩ := hf.mul_inv_cancel h1
    exact (mem_maximalIdeal x).mp hxm
      (isUnit_of_map_unit (algebraMap A B) x (IsUnit.of_mul_eq_one y hy))
  have hdvr : IsDiscreteValuationRing B := ((IsDiscreteValuationRing.TFAE B hnf).out 0 2).mpr hded
  obtain ⟨k, hk⟩ := pow_le_span (x ^ n) (pow_ne_zero n hx)
  refine ⟨B, inferInstance, inferInstance, hdvr, inferInstance, hfin, hφ, k, ?_⟩
  intro s hs v
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hk hs)
  obtain ⟨a, ha⟩ := hn v
  refine ⟨c * a, ?_⟩
  rw [map_mul, ha, ← hc, Algebra.smul_def, map_mul, map_pow, mul_assoc]

lemma finiteLength_of_killed {S C : Type} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    [AddCommGroup C] [Module S C] [Module.Finite S C] (k : ℕ)
    (h : ∀ s ∈ maximalIdeal S ^ k, ∀ c : C, s • c = 0) : IsFiniteLength S C := by
  rw [OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H1_R1.isFiniteLength_iff_supportDim_le_zero]
  have hsub : Subsingleton (Module.support S C) := by
    have key : ∀ p : Module.support S C, p.1.asIdeal = maximalIdeal S := by
      rintro ⟨p, hp⟩
      rw [Module.mem_support_iff_of_finite] at hp
      have hle : maximalIdeal S ≤ p.asIdeal := p.2.le_of_pow_le (n := k) fun s hs =>
        hp (Module.mem_annihilator.mpr (h s hs))
      exact ((maximalIdeal.isMaximal S).eq_of_le p.2.ne_top hle).symm
    exact ⟨fun p q => Subtype.ext (PrimeSpectrum.ext ((key p).trans (key q).symm))⟩
  exact Order.krullDim_nonpos_of_subsingleton

theorem target : OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro S _ _ _ P hPp hP hdim
  have hsurj : Function.Surjective (Ideal.Quotient.mk P) := Ideal.Quotient.mk_surjective
  have hloc : IsLocalRing (S ⧸ P) := IsLocalRing.of_surjective' (Ideal.Quotient.mk P) hsurj
  have hmap : (maximalIdeal S).map (algebraMap S (S ⧸ P)) = maximalIdeal (S ⧸ P) :=
    map_maximalIdeal_of_surjective (Ideal.Quotient.mk P) hsurj
  have hcomp : IsAdicComplete (maximalIdeal (S ⧸ P)) (S ⧸ P) := by
    rw [← hmap]; exact complete_algebra
  have hk1 : Ring.KrullDimLE 1 (S ⧸ P) := (Ring.krullDimLE_iff (n := 1)).mpr (by exact_mod_cast hdim)
  have hd1 : Ring.DimensionLEOne (S ⧸ P) :=
    ⟨fun {Q} hQ hQp => Ideal.IsPrime.isMaximal_of_ne_bot hQp hQ⟩
  have hne : maximalIdeal (S ⧸ P) ≠ ⊥ := by
    intro h0
    apply hP
    refine le_antisymm (le_maximalIdeal hPp.ne_top) fun s hs => ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have : Ideal.Quotient.mk P s ∈ maximalIdeal (S ⧸ P) := by
      rw [← hmap]; exact Ideal.mem_map_of_mem _ hs
    rw [h0] at this
    simpa using this
  obtain ⟨V, _, _, _, _, hfin, hinj, k, hk⟩ := normalization hne
  let algS : Algebra S V := ((algebraMap (S ⧸ P) V).comp (Ideal.Quotient.mk P)).toAlgebra
  have htow : IsScalarTower S (S ⧸ P) V := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hfinS : Module.Finite S V := Module.Finite.trans (S ⧸ P) V
  let f : (S ⧸ P) →ₗ[S] V := (IsScalarTower.toAlgHom S (S ⧸ P) V).toLinearMap
  have hf : ∀ a, f a = algebraMap (S ⧸ P) V a := fun _ => rfl
  refine ⟨V, inferInstance, inferInstance, inferInstance, algS, hfinS, f, ?_, hinj, ?_⟩
  · ext s
    rw [RingHom.mem_ker]
    change algebraMap (S ⧸ P) V (Ideal.Quotient.mk P s) = 0 ↔ _
    rw [map_eq_zero_iff _ hinj, Ideal.Quotient.eq_zero_iff_mem]
  · refine finiteLength_of_killed k ?_
    intro s hs c
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    have hs' : Ideal.Quotient.mk P s ∈ maximalIdeal (S ⧸ P) ^ k := by
      rw [← hmap, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hs
    obtain ⟨a, ha⟩ := hk _ hs' v
    refine ⟨a, ?_⟩
    rw [hf, ha, Algebra.smul_def, Algebra.smul_def]
    rfl

end OMA.P_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 :=
  OMA.P_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2.target
