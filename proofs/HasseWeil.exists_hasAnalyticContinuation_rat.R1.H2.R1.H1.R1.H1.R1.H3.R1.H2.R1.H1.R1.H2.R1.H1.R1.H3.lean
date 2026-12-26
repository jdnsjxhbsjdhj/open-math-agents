import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! The absolute Frobenius gives the relative Frobenius in each quadratic splitting case. -/

-- Credit: @bigdegenenergy

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3

open NumberField OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
open scoped Classical Pointwise



private def FrobeniusAt {L : Subfield ℂ} (P : Ideal (𝓞 L))
    (g : L ≃ₐ[ℚ] L) (n : ℕ) : Prop :=
  ∀ x : 𝓞 L, ∃ y : 𝓞 L, (y : L) = g (x : L) ∧ y - x ^ n ∈ P

private noncomputable def primeBelow {F L : Subfield ℂ} (hFL : F ≤ L) (P : Ideal (𝓞 L)) : Ideal (𝓞 F) :=
  P.comap (RingOfIntegers.mapRingHom (Subfield.inclusion hFL))


private theorem absolute_frobenius_local (L : Subfield ℂ)
    [NumberField L] [IsGalois ℚ L] (p : ℕ) (hp : p.Prime)
    (hdisc : ¬ p ∣ (discr L).natAbs) (P : Ideal (𝓞 L)) (hP : P.IsMaximal)
    (hpP : (p : 𝓞 L) ∈ P) (g' : L ≃ₐ[ℚ] L) (hg' : FrobeniusAt P g' 1) :
    g' = 1 := by
  classical
  let G := (L ≃ₐ[ℚ] L)
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : Fact p.Prime := ⟨hp⟩
  have : I.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have : P.IsMaximal := hP
  have hPI : P.LiesOver I :=
    (Ideal.liesOver_span_iff hP.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr (by simpa using hpP)
  have hag (g : G) (x : 𝓞 L) : (↑(g • x) : L) = g (x : L) := rfl
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hP_unram : Algebra.IsUnramifiedAt ℤ P :=
    ((NumberField.not_dvd_discr_iff_isUnramifiedIn L (𝓞 L) hpZ).mp
      (fun h => hdisc (Int.ofNat_dvd_left.mp h))) P inferInstance hPI
  have hram : P.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  have hperf : PerfectField I.ResidueField := by
    let e := (Int.quotientSpanNatEquivZMod p)
    have : Finite (ℤ ⧸ I) := .of_injective e e.injective
    have : Finite I.ResidueField := .of_surjective _ I.bijective_algebraMap_quotient_residueField.2
    infer_instance
  have hnontriv : Nat.card (P.inertia G) = 1 := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn I P, Ideal.ramificationIdxIn_eq_ramificationIdx I P G, hram]
  have hs : Subsingleton (P.inertia G) := (Nat.card_eq_one_iff_unique.mp hnontriv).1
  have hmem : g' ∈ P.inertia G := by
    intro x
    obtain ⟨y, hy, hyP⟩ := hg' x
    have hy' : y = g' • x := Subtype.ext (hy.trans (hag g' x).symm)
    simpa [hy'] using hyP
  exact congrArg Subtype.val (hs.elim ⟨g', hmem⟩ 1)

private theorem quadratic_factorization (F : Subfield ℂ) [NumberField F]
    (hdeg : Module.finrank ℚ F = 2) (σ : F ≃ₐ[ℚ] F) (hσ : σ ≠ 1)
    (p : ℕ) (hp : p.Prime) (hdisc : ¬ p ∣ (discr F).natAbs)
    (Q : Ideal (𝓞 F)) (hQ : Q.IsMaximal) (hpQ : (p : 𝓞 F) ∈ Q) :
    let σO := RingOfIntegers.mapRingEquiv σ.toRingEquiv
    let J : Ideal (𝓞 F) := Ideal.span {(p : 𝓞 F)}
    (Q = J ∧ Ideal.absNorm Q = p ^ 2) ∨
      (Q ≠ Q.map σO ∧ J = Q * Q.map σO ∧ Ideal.absNorm Q = p ∧
        Ideal.absNorm (Q.map σO) = p) := by
  classical
  intro σO J
  let _ : Algebra.IsQuadraticExtension ℚ F := ⟨hdeg⟩
  let G := (F ≃ₐ[ℚ] F)
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : Fact p.Prime := ⟨hp⟩
  have : I.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have : Q.IsMaximal := hQ
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hQI : Q.LiesOver I := (Ideal.liesOver_span_iff hQ.ne_top hpZ).mpr (by simpa using hpQ)
  let _ : Q.LiesOver I := hQI
  have hI0 : I ≠ 0 := by simp [I, hp.ne_zero]
  have hG : Nat.card G = 2 := (IsGalois.card_aut_eq_finrank ℚ F).trans hdeg
  have hG_cases (g : G) : g = 1 ∨ g = σ := by
    by_cases h : g = 1
    · exact Or.inl h
    · obtain ⟨a, _, ha⟩ := (Nat.card_eq_two_iff' (1 : G)).mp hG
      exact Or.inr ((ha g h).trans (ha σ hσ).symm)
  have hunr : Algebra.IsUnramifiedIn (𝓞 F) I :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn F (𝓞 F) hpZ).mp
      (fun h => hdisc (Int.ofNat_dvd_left.mp h))
  have hram : Q.ramificationIdx ℤ = 1 := hunr.ramificationIdx_eq_one hQI
  have hS := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn I (𝓞 F) G
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx I Q G, hram, one_mul,
    Ideal.inertiaDegIn_eq_inertiaDeg I Q G, hG] at hS
  have hn := Ideal.pow_inertiaDeg p Q
  have hprod := Ideal.map_algebraMap_eq_finsetProd_pow (R := 𝓞 F) hI0
  have hJ : I.map (algebraMap ℤ (𝓞 F)) = J := by simp [I, J, Ideal.map_span]
  rw [hJ] at hprod
  have hprod' : J = ∏ R ∈ I.primesOver (𝓞 F), R := by
    rw [hprod]
    apply Finset.prod_congr rfl
    intro R hR
    have hR' : R ∈ I.primesOver (𝓞 F) := Set.mem_toFinset.mp hR
    obtain ⟨hRp, hlo⟩ := hR'
    let _ : R.IsPrime := hRp
    rw [hunr.ramificationIdx_eq_one hlo, pow_one]
  have hQmem : Q ∈ I.primesOver (𝓞 F) := ⟨inferInstance, hQI⟩
  have hqd : Q.inertiaDeg ℤ ∣ 2 := ⟨(I.primesOver (𝓞 F)).ncard, hS.symm.trans (Nat.mul_comm ..)⟩
  rcases (Nat.dvd_prime Nat.prime_two).mp hqd with h | h
  · right
    rw [h, mul_one] at hS
    have hset : I.primesOver (𝓞 F) = {Q, Q.map σO} := by
      ext R
      constructor
      · intro hR
        obtain ⟨hRp, hRI⟩ := hR
        let _ : R.IsPrime := hRp
        let _ : R.LiesOver I := hRI
        obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup I Q R G
        rcases hG_cases g with rfl | rfl
        · exact Or.inl (by simpa using hg.symm)
        · exact Or.inr hg.symm
      · intro hR
        rcases (show R = Q ∨ R = Q.map σO from hR) with rfl | rfl
        · exact hQmem
        · have hout : (σ • Q : Ideal (𝓞 F)) ∈ I.primesOver (𝓞 F) :=
            ⟨inferInstance, inferInstance⟩
          exact hout
    have hne : Q ≠ Q.map σO := by
      intro he
      simp [hset, ← he] at hS
    have hfin : (I.primesOver (𝓞 F)).toFinset = {Q, Q.map σO} := by
      ext R
      simp [hset]
    rw [hfin, Finset.prod_pair hne] at hprod'
    rw [h, pow_one] at hn
    refine ⟨hne, hprod', hn.symm, ?_⟩
    change Nat.card (𝓞 F ⧸ Q.map σO) = p
    rw [← Nat.card_congr (Ideal.quotientEquiv Q (Q.map σO) σO rfl).toEquiv]
    exact hn.symm
  · left
    rw [h] at hn hS
    have hcard : (I.primesOver (𝓞 F)).ncard = 1 := by omega
    obtain ⟨R, hR⟩ := Set.ncard_eq_one.mp hcard
    have heq : Q = R := Set.mem_singleton_iff.mp (hR ▸ hQmem)
    have hfin : (I.primesOver (𝓞 F)).toFinset = {R} := by
      ext S
      simp [hR]
    rw [hfin, Finset.prod_singleton] at hprod'
    exact ⟨heq.trans hprod'.symm, hn.symm⟩


private noncomputable def onIntegers {L : Subfield ℂ} (g : L ≃ₐ[ℚ] L) :
    (𝓞 L) ≃+* (𝓞 L) :=
  RingOfIntegers.mapRingEquiv g.toRingEquiv

private theorem frob_iff {L : Subfield ℂ} (P : Ideal (𝓞 L))
    (g : L ≃ₐ[ℚ] L) (n : ℕ) :
    FrobeniusAt P g n ↔ ∀ x, onIntegers g x - x ^ n ∈ P := by
  constructor
  · intro h x
    obtain ⟨y, hy, hyP⟩ := h x
    have he : y = onIntegers g x := Subtype.ext hy
    exact he ▸ hyP
  · exact fun h x => ⟨onIntegers g x, rfl, h x⟩

private theorem frob_square {L : Subfield ℂ} {P : Ideal (𝓞 L)}
    {g : L ≃ₐ[ℚ] L} {p : ℕ} (hg : FrobeniusAt P g p) :
    FrobeniusAt P (g * g) (p ^ 2) := by
  rw [frob_iff] at hg ⊢
  intro x
  have hq (y : 𝓞 L) : Ideal.Quotient.mk P (onIntegers g y) =
      (Ideal.Quotient.mk P y) ^ p := by
    rw [← map_pow, Ideal.Quotient.eq]
    exact hg y
  rw [← Ideal.Quotient.eq, map_pow]
  have he : onIntegers (g * g) x = onIntegers g (onIntegers g x) := rfl
  rw [he, hq, hq, sq p, pow_mul]

private theorem frob_comap {L : Subfield ℂ} {P : Ideal (𝓞 L)}
    {g : L ≃ₐ[ℚ] L} {p : ℕ} (hg : FrobeniusAt P g p) (τ : L ≃ₐ[ℚ] L) :
    FrobeniusAt (P.comap (onIntegers τ)) (τ⁻¹ * g * τ) p := by
  rw [frob_iff] at hg ⊢
  intro x
  change onIntegers τ (onIntegers (τ⁻¹ * g * τ) x - x ^ p) ∈ P
  have he : onIntegers τ (onIntegers (τ⁻¹ * g * τ) x) = onIntegers g (onIntegers τ x) := by
    apply Subtype.ext
    change τ ((τ⁻¹ * g * τ) (x : L)) = g (τ (x : L))
    simp [AlgEquiv.mul_apply]
  rw [map_sub, map_pow, he]
  exact hg (onIntegers τ x)

private theorem card_le_of_pow_eq {K : Type*} [Field K] [Fintype K]
    {p : ℕ} (hp : 1 < p) (h : ∀ a : K, a ^ p = a) : Fintype.card K ≤ p := by
  let poly : Polynomial K := Polynomial.X ^ p - Polynomial.X
  have hpoly : poly ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : Polynomial K => q.coeff p) h0
    simp [poly, Polynomial.coeff_X_of_ne_one hp.ne', Polynomial.coeff_sub] at hc
  have hall : ∀ a : K, a ∈ poly.roots.toFinset := by
    intro a
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly, Polynomial.IsRoot.def]
    simp [poly, h]
  calc
    Fintype.card K ≤ poly.roots.toFinset.card := Finset.card_le_card (fun a _ => hall a)
    _ ≤ poly.roots.card := Multiset.toFinset_card_le _
    _ ≤ poly.natDegree := Polynomial.card_roots' poly
    _ ≤ p := (Polynomial.natDegree_sub_le _ _).trans
      (by simpa [Polynomial.natDegree_X] using Nat.max_le.mpr ⟨le_rfl, Nat.le_of_lt hp⟩)

private theorem prime_map_ne_prime {F : Subfield ℂ} (Q R : Ideal (𝓞 F))
    (hQ : Q.IsMaximal) (hR : R.IsMaximal) (hQR : Q ≠ R) :
    ¬ (Q * R).IsPrime := by
  intro h
  rcases (h.mul_le.mp (show Q * R ≤ Q * R from le_rfl)) with hQ' | hR'
  · exact hQR (hQ.eq_of_le hR.ne_top (hQ'.trans Ideal.mul_le_right))
  · exact hQR (hR.eq_of_le hQ.ne_top (hR'.trans Ideal.mul_le_left)).symm

theorem quadratic_frobenius : H3 := by
  classical
  intro L _ _ A τ F _ hFL σ hA hτ hdeg hfix hσ hτ_action p hp hdisc P hP hpP g hg Q J
  change FrobeniusAt P g p at hg
  change
    (g ∈ A → ¬ J.IsPrime ∧ Ideal.absNorm Q = p ∧
      ∃ P' : Ideal (𝓞 L), P'.IsMaximal ∧ (p : 𝓞 L) ∈ P' ∧
        FrobeniusAt P' (τ⁻¹ * g * τ) p ∧
        Ideal.absNorm (primeBelow hFL P') = p ∧ J = Q * primeBelow hFL P') ∧
    (g ∉ A → J.IsPrime ∧ Q = J ∧ Ideal.absNorm Q = p ^ 2 ∧
      FrobeniusAt P (g * g) (p ^ 2))
  let inc := RingOfIntegers.mapRingHom (Subfield.inclusion hFL)
  let sO := onIntegers σ
  let _ : Algebra F L := (Subfield.inclusion hFL).toAlgebra
  have hQ : Q.IsMaximal := by
    have : P.IsMaximal := hP
    exact Ideal.IsMaximal.under (𝓞 F) P
  have hpQ : (p : 𝓞 F) ∈ Q := by
    change inc (p : 𝓞 F) ∈ P
    simpa using hpP
  have hτO (x : 𝓞 F) : onIntegers τ (inc x) = inc (sO x) := by
    apply Subtype.ext
    apply Subtype.ext
    exact (hτ_action (x : F)).symm
  have hA_act (a : L ≃ₐ[ℚ] L) (ha : a ∈ A) (x : 𝓞 F) :
      onIntegers a (inc x) = inc x := by
    apply Subtype.ext
    exact (hfix ((Subfield.inclusion hFL) (x : F))).mp (x : F).2 a ha
  have hg_in (hga : g ∈ A) : FrobeniusAt Q 1 p := by
    rw [frob_iff] at hg ⊢
    intro x
    change inc (onIntegers 1 x - x ^ p) ∈ P
    have h1x : onIntegers (1 : F ≃ₐ[ℚ] F) x = x := rfl
    rw [h1x, map_sub, map_pow]
    simpa only [hA_act g hga x] using hg (inc x)
  have hg_out (hga : g ∉ A) : FrobeniusAt Q σ p := by
    rw [frob_iff] at hg ⊢
    have hx : τ⁻¹ * g ∈ A := (Subgroup.mul_mem_iff_of_index_two hA).mpr
      (by simpa [inv_mem_iff] using iff_of_false hτ hga)
    have he : g = τ * (τ⁻¹ * g) := (mul_inv_cancel_left τ g).symm
    intro x
    change inc (onIntegers σ x - x ^ p) ∈ P
    have ha : onIntegers g (inc x) = inc (sO x) := by
      rw [he]
      change onIntegers τ (onIntegers (τ⁻¹ * g) (inc x)) = inc (sO x)
      rw [hA_act _ hx, hτO]
    rw [map_sub, map_pow, ← ha]
    exact hg (inc x)
  let _ : Algebra.IsQuadraticExtension ℚ F := ⟨hdeg⟩
  have hinertia : ∀ a, FrobeniusAt Q a 1 → a = 1 :=
    (absolute_frobenius_local F p hp hdisc Q hQ hpQ)
  have hsg : (σ * σ : F ≃ₐ[ℚ] F) = 1 := by
    have hc := IsGalois.card_aut_eq_finrank ℚ F
    rw [hdeg] at hc
    have he := pow_card_eq_one' (x := σ)
    rwa [hc, sq] at he
  have hsO (x : 𝓞 F) : sO (sO x) = x := by
    apply Subtype.ext
    exact DFunLike.congr_fun hsg (x : F)
  obtain ⟨hQJ, hn⟩ | ⟨hne, hJ, hn, hn'⟩ := quadratic_factorization F hdeg σ hσ p hp hdisc Q hQ hpQ
  · have hga : g ∉ A := by
      intro hga
      have hf := (frob_iff Q 1 p).mp (hg_in hga)
      have hcard : Nat.card (𝓞 F ⧸ Q) = p ^ 2 := hn
      let _ : Q.IsMaximal := hQ
      let _ : Field (𝓞 F ⧸ Q) := Ideal.Quotient.field Q
      have : Finite (𝓞 F ⧸ Q) := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero 2 hp.ne_zero)
      let _ := Fintype.ofFinite (𝓞 F ⧸ Q)
      have hl := card_le_of_pow_eq (K := 𝓞 F ⧸ Q) hp.one_lt (fun u => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
        rw [← map_pow, eq_comm, Ideal.Quotient.eq]
        exact hf x)
      rw [← Nat.card_eq_fintype_card, hcard] at hl
      nlinarith [hp.two_le]
    exact ⟨fun h => (hga h).elim, fun _ => ⟨(show J.IsPrime by change (Ideal.span {(p : 𝓞 F)}).IsPrime; rw [← hQJ]; exact hQ.isPrime), hQJ, hn, frob_square hg⟩⟩
  · have hga : g ∈ A := by
      by_contra hga
      have hf := (frob_iff Q σ p).mp (hg_out hga)
      have hcard : Nat.card (𝓞 F ⧸ Q) = p := hn
      let _ : Q.IsMaximal := hQ
      let _ : Field (𝓞 F ⧸ Q) := Ideal.Quotient.field Q
      have : Finite (𝓞 F ⧸ Q) := Nat.finite_of_card_ne_zero (hcard ▸ hp.ne_zero)
      let _ := Fintype.ofFinite (𝓞 F ⧸ Q)
      apply hσ (hinertia σ ((frob_iff Q σ 1).mpr ?_))
      intro x
      have hq := FiniteField.pow_card (Ideal.Quotient.mk Q x)
      rw [← Nat.card_eq_fintype_card, hcard, ← map_pow, Ideal.Quotient.eq] at hq
      simpa only [pow_one, sub_add_sub_cancel] using Q.add_mem (hf x) hq
    refine ⟨fun _ => ?_, fun h => (h hga).elim⟩
    let P' : Ideal (𝓞 L) := P.comap (onIntegers τ)
    have hP' : P'.IsMaximal := Ideal.comap_isMaximal_of_surjective _ (onIntegers τ).surjective
    have hpP' : (p : 𝓞 L) ∈ P' := by
      change onIntegers τ (p : 𝓞 L) ∈ P
      simpa [map_natCast] using hpP
    have hQ' : primeBelow hFL P' = Q.map sO := by
      rw [← Ideal.comap_symm]
      ext x
      change onIntegers τ (inc x) ∈ P ↔ sO.symm x ∈ Q
      have he : sO.symm x = sO x := by
        apply sO.injective
        rw [sO.apply_symm_apply, hsO]
      rw [hτO, he]
      rfl
    have hRQ : (Q.map sO).IsMaximal := Ideal.map_isMaximal_of_equiv sO
    refine ⟨?_, hn, P', hP', hpP', frob_comap hg τ, hQ' ▸ hn', ?_⟩
    · exact (show Q * Q.map sO = J from hJ.symm) ▸ prime_map_ne_prime Q (Q.map sO) hQ hRQ hne
    · rw [hQ']
      exact hJ

end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3

open OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3.quadratic_frobenius
