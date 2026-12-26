import OMAReductions.R_arxiv_2605_04792_R1

-- Credit: @dynamicwebpaige

namespace OMA.R_arxiv_2605_04792_R1_H1

open Set Filter
open scoped NumberField Topology Matrix

private abbrev Subfield := OMA.S_arxiv_2605_04792.Subfield
private abbrev NumberSubfield := OMA.S_arxiv_2605_04792.NumberSubfield
private abbrev AbelianStep := OMA.S_arxiv_2605_04792.AbelianStep
private abbrev HasAbelianTower := OMA.S_arxiv_2605_04792.HasAbelianTower
private abbrev genusDegrees := OMA.S_arxiv_2605_04792.genusDegrees
private abbrev HasGenus := OMA.S_arxiv_2605_04792.HasGenus
private abbrev family := OMA.S_arxiv_2605_04792.family

private lemma instIsGaloisSup (E F : Subfield) [hE : IsGalois ℚ E] [hF : IsGalois ℚ F] :
    IsGalois ℚ (E ⊔ F : Subfield) := by
  have _ : Normal ℚ (E ⊔ F : Subfield) :=
    @IntermediateField.normal_sup ℚ (AlgebraicClosure ℚ) _ _ _ E F hE.to_normal hF.to_normal
  have _ : Algebra.IsAlgebraic ℚ (E ⊔ F : Subfield) := Normal.toIsAlgebraic
  have _ : Algebra.IsSeparable ℚ (E ⊔ F : Subfield) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact ⟨⟩

private lemma tendsto_zero_of_empty_inter {G : Type} [Group G] (n t : ℕ)
    (h : ∀ X : ℝ, (family G n X) ∩ {K | HasGenus K t} = ∅) :
    Tendsto (fun X : ℝ =>
      (((family G n X) ∩ {K | HasGenus K t}).ncard : ℝ) /
        ((family G n X).ncard : ℝ)) atTop (𝓝 0) := by
  have hzero : (fun X : ℝ =>
      (((family G n X) ∩ {K | HasGenus K t}).ncard : ℝ) /
        ((family G n X).ncard : ℝ)) = fun _ => 0 := by
    ext X
    rw [h X, Set.ncard_empty, Nat.cast_zero, zero_div]
  rw [hzero]
  exact tendsto_const_nhds

private lemma tendsto_zero_of_empty_family {G : Type} [Group G] (n t : ℕ)
    (h : ∀ X : ℝ, family G n X = ∅) :
    Tendsto (fun X : ℝ =>
      (((family G n X) ∩ {K | HasGenus K t}).ncard : ℝ) /
        ((family G n X).ncard : ℝ)) atTop (𝓝 0) :=
  tendsto_zero_of_empty_inter n t fun X => by rw [h X, Set.empty_inter]

private def equalizerSubfield {L : Subfield} (f g : L →ₐ[ℚ] L) : Subfield where
  carrier := {x | ∃ hx : x ∈ L, f ⟨x, hx⟩ = g ⟨x, hx⟩}
  add_mem' := by
    rintro _ _ ⟨ha, hfa⟩ ⟨hb, hfb⟩
    refine ⟨L.add_mem ha hb, ?_⟩
    change f (⟨_, ha⟩ + ⟨_, hb⟩) = g (⟨_, ha⟩ + ⟨_, hb⟩)
    rw [map_add, map_add, hfa, hfb]
  zero_mem' := ⟨L.zero_mem, by change f 0 = g 0; rw [map_zero, map_zero]⟩
  mul_mem' := by
    rintro _ _ ⟨ha, hfa⟩ ⟨hb, hfb⟩
    refine ⟨L.mul_mem ha hb, ?_⟩
    change f (⟨_, ha⟩ * ⟨_, hb⟩) = g (⟨_, ha⟩ * ⟨_, hb⟩)
    rw [map_mul, map_mul, hfa, hfb]
  one_mem' := ⟨L.one_mem, by change f 1 = g 1; rw [map_one, map_one]⟩
  inv_mem' := by
    rintro _ ⟨ha, hfa⟩
    refine ⟨L.inv_mem ha, ?_⟩
    change f (⟨_, ha⟩⁻¹) = g (⟨_, ha⟩⁻¹)
    rw [map_inv₀, map_inv₀, hfa]
  algebraMap_mem' q := ⟨L.algebraMap_mem q, by
    change f (algebraMap ℚ L q) = g (algebraMap ℚ L q)
    rw [AlgHom.commutes, AlgHom.commutes]⟩

private lemma algHom_eq_of_le_equalizer {L : Subfield} {f g : L →ₐ[ℚ] L}
    (h : L ≤ equalizerSubfield f g) : f = g := by
  ext ⟨x, hx⟩
  obtain ⟨_, hfg⟩ := h hx
  exact congrArg Subtype.val hfg

private lemma le_equalizer_of_forall {L E : Subfield} (hEL : E ≤ L) {f g : L →ₐ[ℚ] L}
    (h : ∀ x : E, f ⟨x.1, hEL x.2⟩ = g ⟨x.1, hEL x.2⟩) : E ≤ equalizerSubfield f g :=
  fun x hx => ⟨hEL hx, h ⟨x, hx⟩⟩

private lemma chain_head_le_last : ∀ (fields : List Subfield) (A K : Subfield),
    fields.IsChain AbelianStep →
    fields.head? = some A →
    fields.getLast? = some K →
    A ≤ K
  | [], _, _, _, hhead, _ => by simp at hhead
  | [X], A, K, _, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst X; subst K; exact le_rfl
  | X :: Y :: rest, A, K, hchain, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst X
    rw [List.isChain_cons_cons] at hchain
    have hXY : A ≤ Y := hchain.1.1.le
    have hlast' : (Y :: rest).getLast? = some K := by simpa using hlast
    exact hXY.trans (chain_head_le_last (Y :: rest) Y K hchain.2 rfl hlast')

private lemma chain_head_lt_last_of_two_le : ∀ (fields : List Subfield) (A K : Subfield),
    2 ≤ fields.length →
    fields.IsChain AbelianStep →
    fields.head? = some A →
    fields.getLast? = some K →
    A < K
  | [], _, _, hlen, _, _, _ => by simp at hlen
  | [_], _, _, hlen, _, _, _ => by simp at hlen
  | X :: Y :: rest, A, K, _, hchain, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst X
    rw [List.isChain_cons_cons] at hchain
    have hXY : A < Y := hchain.1.1
    have hlast' : (Y :: rest).getLast? = some K := by simpa using hlast
    exact lt_of_lt_of_le hXY (chain_head_le_last (Y :: rest) Y K hchain.2 rfl hlast')

private lemma isSolvable_aut_of_abelian_chain :
    ∀ (fields : List Subfield) (A K : Subfield) [FiniteDimensional ℚ K] [IsGalois ℚ K],
      fields.IsChain AbelianStep →
      fields.head? = some A →
      fields.getLast? = some K →
      ∀ (hAK : A ≤ K),
        let _ : Algebra A K := (IntermediateField.inclusion hAK).toRingHom.toAlgebra
        Group.IsSolvable (K ≃ₐ[A] K)
  | [], _, _, _, _, _, hhead, _, _ => by simp at hhead
  | [X], A, K, _, _, _, hhead, hlast, hAK => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst X; subst K
    dsimp only
    let _ : Algebra A A := (IntermediateField.inclusion hAK).toRingHom.toAlgebra
    have _ : Subsingleton (A ≃ₐ[A] A) := by
      refine ⟨fun f g => AlgEquiv.ext fun x => ?_⟩
      have hf : f (algebraMap A A x) = algebraMap A A x := f.commutes x
      have hg : g (algebraMap A A x) = algebraMap A A x := g.commutes x
      exact hf.trans hg.symm
    exact Group.isSolvable_of_comm fun a b => Subsingleton.elim (a * b) (b * a)
  | X :: Y :: rest, A, K, hfinK, hgalK, hchain, hhead, hlast, hAK => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst X
    dsimp only
    rw [List.isChain_cons_cons] at hchain
    obtain ⟨hAB, hAbelian⟩ := hchain.1
    have hlast' : (Y :: rest).getLast? = some K := by simpa using hlast
    have hBK : Y ≤ K := chain_head_le_last (Y :: rest) Y K hchain.2 rfl hlast'
    let _ : Algebra A Y := (IntermediateField.inclusion hAB.le).toRingHom.toAlgebra
    let _ : Algebra Y K := (IntermediateField.inclusion hBK).toRingHom.toAlgebra
    let _ : Algebra A K := (IntermediateField.inclusion hAK).toRingHom.toAlgebra
    have _ : IsScalarTower A Y K := IsScalarTower.of_algebraMap_eq' (by ext ⟨x, hx⟩; rfl)
    have _ : IsAbelianGalois A Y := hAbelian
    have _ : Normal A Y := inferInstance
    have _ : IsMulCommutative (Y ≃ₐ[A] Y) := inferInstance
    have _ : Group.IsSolvable (Y ≃ₐ[A] Y) :=
      Group.isSolvable_of_comm (fun a b => IsMulCommutative.is_comm.comm a b)
    have _ : Group.IsSolvable (K ≃ₐ[Y] K) :=
      isSolvable_aut_of_abelian_chain (Y :: rest) Y K hchain.2 rfl hlast' hBK
    exact isSolvable_of_isScalarTower A Y K

private lemma isSolvable_of_mem_family {G : Type} [Group G] {n : ℕ} {X : ℝ} {K : NumberSubfield}
    (hK : K ∈ family G n X) : Group.IsSolvable G := by
  obtain ⟨_, hgal, ⟨e⟩, _, ⟨fields, _, hhead, hlast, hchain⟩⟩ := hK
  have _ : FiniteDimensional ℚ K.val := K.property
  have _ : IsGalois ℚ K.val := hgal
  have hbot : (⊥ : Subfield) ≤ K.val := bot_le
  let _ : Algebra (⊥ : Subfield) K.val := (IntermediateField.inclusion hbot).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ (⊥ : Subfield) K.val := IsScalarTower.of_algebraMap_eq' rfl
  have _ : Group.IsSolvable (K.val ≃ₐ[(⊥ : Subfield)] K.val) :=
    isSolvable_aut_of_abelian_chain fields ⊥ K.val hchain hhead hlast hbot
  let φ : (K.val ≃ₐ[(⊥ : Subfield)] K.val) →* (K.val ≃ₐ[ℚ] K.val) :=
    { toFun := fun σ => σ.restrictScalars ℚ
      map_one' := AlgEquiv.ext fun _ => rfl
      map_mul' := fun _ _ => AlgEquiv.ext fun _ => rfl }
  have hsurj : Function.Surjective φ := by
    intro τ
    refine ⟨{ τ with
      commutes' := fun ⟨x, hx⟩ => by
        rw [IntermediateField.mem_bot] at hx
        obtain ⟨q, rfl⟩ := hx
        change τ (algebraMap ℚ K.val q) = algebraMap ℚ K.val q
        exact τ.commutes q }, AlgEquiv.ext fun _ => rfl⟩
  have _ : Group.IsSolvable (K.val ≃ₐ[ℚ] K.val) := Group.isSolvable_of_surjective hsurj
  exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective

private lemma regime_not_solvable {G : Type} [Group G] (n t : ℕ)
    (hns : ¬ Group.IsSolvable G) :
    Tendsto (fun X : ℝ =>
      (((family G n X) ∩ {K | HasGenus K t}).ncard : ℝ) /
        ((family G n X).ncard : ℝ)) atTop (𝓝 0) :=
  tendsto_zero_of_empty_family n t fun _ =>
    Set.eq_empty_iff_forall_notMem.mpr fun _ hK => hns (isSolvable_of_mem_family hK)

private lemma regime_n_le_one {G : Type} [Group G] [Finite G] (n t : ℕ)
    (hn : Nat.card G = n) (hn1 : n ≤ 1) :
    Tendsto (fun X : ℝ =>
      (((family G n X) ∩ {K | HasGenus K t}).ncard : ℝ) /
        ((family G n X).ncard : ℝ)) atTop (𝓝 0) := by
  have hpos : 0 < n := hn ▸ Nat.card_pos
  have hn_eq : n = 1 := by omega
  subst hn_eq
  refine tendsto_zero_of_empty_family 1 t fun X => Set.eq_empty_iff_forall_notMem.mpr fun K hK => ?_
  obtain ⟨hfin, _, _, _, ⟨fields, hlen, hhead, hlast, hchain⟩⟩ := hK
  have hlt : (⊥ : Subfield) < K.val :=
    chain_head_lt_last_of_two_le fields ⊥ K.val hlen hchain hhead hlast
  have heq : K.val = ⊥ := (IntermediateField.finrank_eq_one_iff.mp hfin)
  exact hlt.ne heq.symm

private lemma exists_subgroup_index_prime.{u} {Γ : Type u} [Group Γ] [IsMulCommutative Γ] [Finite Γ]
    {q : ℕ} (hq : q.Prime) (hdvd : q ∣ Nat.card Γ) :
    ∃ H : Subgroup Γ, H.index = q := by
  suffices ∀ N : ℕ, ∀ (G : Type u) [Group G] [IsMulCommutative G] [Finite G],
      Nat.card G = N → q ∣ N → ∃ H : Subgroup G, H.index = q from
    this (Nat.card Γ) Γ rfl hdvd
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro G _ _ _ hcard hqN
    obtain ⟨m, hm⟩ := hqN
    have hm_pos : 0 < m := by
      have : 0 < N := hcard ▸ Nat.card_pos
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp at hm; omega
      · exact hm0
    by_cases hm1 : m = 1
    · refine ⟨⊥, ?_⟩
      rw [Subgroup.index_bot, hcard, hm, hm1, mul_one]
    · have hm_gt : 1 < m := by omega
      obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      have hrG : r ∣ Nat.card G := by
        rw [hcard, hm]
        exact dvd_mul_of_dvd_right hrm q
      have _ : Fact r.Prime := ⟨hr⟩
      obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' r hrG
      let Nsub : Subgroup G := Subgroup.zpowers g
      have _ : Nsub.Normal := ⟨fun x hx y => by
        rw [IsMulCommutative.is_comm.comm y x, mul_assoc, mul_inv_cancel, mul_one]
        exact hx⟩
      have _ : IsMulCommutative (G ⧸ Nsub) :=
        ⟨⟨fun a b => Quotient.inductionOn₂' a b fun x y => by
          change QuotientGroup.mk' Nsub (x * y) = QuotientGroup.mk' Nsub (y * x)
          rw [IsMulCommutative.is_comm.comm x y]⟩⟩
      have hcardN : Nat.card Nsub = r := by rw [Nat.card_zpowers, hg]
      have hmul : Nat.card (G ⧸ Nsub) * r = q * m := by
        rw [← hcardN, ← hm, ← hcard]
        exact Subgroup.card_eq_card_quotient_mul_card_subgroup Nsub |>.symm
      obtain ⟨m', hm'⟩ := hrm
      have hcardQ : Nat.card (G ⧸ Nsub) = q * m' := by
        have hr0 : 0 < r := hr.pos
        have : Nat.card (G ⧸ Nsub) * r = (q * m') * r := by
          rw [hmul, hm']; ring
        exact Nat.eq_of_mul_eq_mul_right hr0 this
      have hlt : Nat.card (G ⧸ Nsub) < N := by
        rw [hcardQ, hm, hm']
        have hm'_pos : 0 < m' := by
          rcases Nat.eq_zero_or_pos m' with rfl | h0
          · simp at hm'; omega
          · exact h0
        have hr1 : 1 < r := hr.one_lt
        nlinarith [hq.pos]
      obtain ⟨H', hH'⟩ :=
        ih (Nat.card (G ⧸ Nsub)) hlt (G ⧸ Nsub) rfl (hcardQ ▸ dvd_mul_right q m')
      refine ⟨H'.comap (QuotientGroup.mk' Nsub), ?_⟩
      rw [Subgroup.index_comap_of_surjective H' (QuotientGroup.mk'_surjective Nsub), hH']

private lemma finrank_sup_dvd_finrank_right (K A : NumberSubfield)
    [IsGalois ℚ K.val] [IsGalois ℚ A.val] :
    let _ : Algebra K.val (K.val ⊔ A.val : Subfield) :=
      (IntermediateField.inclusion (le_sup_left : K.val ≤ K.val ⊔ A.val)).toRingHom.toAlgebra
    Module.finrank K.val (K.val ⊔ A.val : Subfield) ∣ Module.finrank ℚ A.val := by
  dsimp only
  let L : Subfield := K.val ⊔ A.val
  let _ : Algebra K.val L := (IntermediateField.inclusion (le_sup_left : K.val ≤ L)).toRingHom.toAlgebra
  let _ : Algebra A.val L := (IntermediateField.inclusion (le_sup_right : A.val ≤ L)).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ K.val L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower ℚ A.val L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : FiniteDimensional ℚ K.val := K.property
  have _ : FiniteDimensional ℚ A.val := A.property
  have _ : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup K.val A.val
  have _ : FiniteDimensional K.val L := FiniteDimensional.right ℚ K.val L
  have _ : IsGalois ℚ L := instIsGaloisSup K.val A.val
  have _ : IsGalois K.val L := IsGalois.tower_top_of_isGalois ℚ K.val L
  let res : (L ≃ₐ[K.val] L) →* (A.val ≃ₐ[ℚ] A.val) :=
    (AlgEquiv.restrictNormalHom A.val).comp
      { toFun := fun σ => σ.restrictScalars ℚ
        map_one' := AlgEquiv.ext fun _ => rfl
        map_mul' := fun _ _ => AlgEquiv.ext fun _ => rfl }
  have hinj : Function.Injective res := by
    intro σ₁ σ₂ h12
    have hA : ∀ x : A.val, (σ₁.restrictScalars ℚ).toAlgHom ⟨x.1, (le_sup_right : A.val ≤ L) x.2⟩ =
        (σ₂.restrictScalars ℚ).toAlgHom ⟨x.1, (le_sup_right : A.val ≤ L) x.2⟩ := by
      intro x
      have h1 := AlgEquiv.restrictNormal_commutes (σ₁.restrictScalars ℚ) A.val x
      have h2 := AlgEquiv.restrictNormal_commutes (σ₂.restrictScalars ℚ) A.val x
      have h3 : (res σ₁) x = (res σ₂) x := congrArg (fun f => f x) h12
      change (σ₁.restrictScalars ℚ) (algebraMap A.val L x) =
        (σ₂.restrictScalars ℚ) (algebraMap A.val L x)
      rw [← h1, ← h2]
      exact congrArg (algebraMap A.val L) h3
    have hK : ∀ x : K.val, (σ₁.restrictScalars ℚ).toAlgHom ⟨x.1, (le_sup_left : K.val ≤ L) x.2⟩ =
        (σ₂.restrictScalars ℚ).toAlgHom ⟨x.1, (le_sup_left : K.val ≤ L) x.2⟩ := by
      intro x
      change σ₁ (algebraMap K.val L x) = σ₂ (algebraMap K.val L x)
      rw [σ₁.commutes, σ₂.commutes]
    have heq := algHom_eq_of_le_equalizer
      (sup_le (le_equalizer_of_forall (le_sup_left : K.val ≤ L) hK)
        (le_equalizer_of_forall (le_sup_right : A.val ≤ L) hA))
    exact AlgEquiv.ext fun x => congrArg (fun f => f x) heq
  change Module.finrank K.val L ∣ Module.finrank ℚ A.val
  rw [← IsGalois.card_aut_eq_finrank K.val L, ← IsGalois.card_aut_eq_finrank ℚ A.val]
  have hcard : Nat.card (L ≃ₐ[K.val] L) = Nat.card res.range :=
    Nat.card_congr (Equiv.ofInjective res hinj)
  rw [hcard]
  exact Subgroup.card_subgroup_dvd_card res.range

private lemma ramificationIdx_dvd_finrank_of_isGalois (K : Type*) [Field K] [NumberField K]
    [IsGalois ℚ K] (P : Ideal (𝓞 K)) [P.IsPrime] :
    P.ramificationIdx ℤ ∣ Module.finrank ℚ K := by
  let p : Ideal ℤ := P.under ℤ
  have _ : p.IsPrime := Ideal.IsPrime.under ℤ P
  have _ : P.LiesOver p := ⟨rfl⟩
  have hcard : Nat.card (K ≃ₐ[ℚ] K) = Module.finrank ℚ K := IsGalois.card_aut_eq_finrank ℚ K
  have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p (𝓞 K) (K ≃ₐ[ℚ] K)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p P (K ≃ₐ[ℚ] K), hcard] at hfund
  refine ⟨(p.primesOver (𝓞 K)).ncard * p.inertiaDegIn (𝓞 K), ?_⟩
  linarith [hfund]

private lemma not_hasGenus_of_prime_dvd_not_dvd {G : Type} [Group G] {n t q : ℕ} {X : ℝ}
    {K : NumberSubfield} (hK : K ∈ family G n X) (hq : q.Prime) (hqt : q ∣ t) (hqn : ¬ q ∣ n) :
    ¬ HasGenus K t := by
  intro hgen
  obtain ⟨A, hAbA, hUnr, hfinKL⟩ := hgen.1
  obtain ⟨hfinK, hgalK, _, _, _⟩ := hK
  let L : Subfield := K.val ⊔ A.val
  let _ : Algebra K.val L := (IntermediateField.inclusion (le_sup_left : K.val ≤ L)).toRingHom.toAlgebra
  let _ : Algebra A.val L := (IntermediateField.inclusion (le_sup_right : A.val ≤ L)).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ K.val L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower ℚ A.val L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : FiniteDimensional ℚ K.val := K.property
  have _ : FiniteDimensional ℚ A.val := A.property
  have _ : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup K.val A.val
  have _ : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have _ : IsGalois ℚ K.val := hgalK
  have _ : IsAbelianGalois ℚ A.val := hAbA
  have _ : IsGalois ℚ A.val := inferInstance
  have _ : IsMulCommutative (A.val ≃ₐ[ℚ] A.val) := inferInstance
  have hKL_dvd : Module.finrank K.val L ∣ Module.finrank ℚ A.val := finrank_sup_dvd_finrank_right K A
  have hqA : q ∣ Nat.card (A.val ≃ₐ[ℚ] A.val) := by
    rw [IsGalois.card_aut_eq_finrank ℚ A.val]
    exact hqt.trans (hfinKL ▸ hKL_dvd)
  obtain ⟨H, hH⟩ := exists_subgroup_index_prime hq hqA
  let F : IntermediateField ℚ A.val := IntermediateField.fixedField H
  have _ : FiniteDimensional ℚ F := inferInstance
  have _ : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have _ : IsAbelianGalois ℚ F := IsAbelianGalois.tower_bot ℚ F A.val
  have _ : IsGalois ℚ F := inferInstance
  have hfinF : Module.finrank ℚ F = q := by
    have htower := Module.finrank_mul_finrank ℚ F A.val
    rw [IntermediateField.finrank_fixedField_eq_card,
      ← IsGalois.card_aut_eq_finrank ℚ A.val] at htower
    have hmul : H.index * Nat.card H = Nat.card (A.val ≃ₐ[ℚ] A.val) := by
      rw [mul_comm]
      exact Subgroup.card_mul_index H
    have hpos : 0 < Nat.card H := Nat.card_pos
    have : Module.finrank ℚ F * Nat.card H = q * Nat.card H := by
      rw [htower, ← hmul, hH]
    exact Nat.eq_of_mul_eq_mul_right hpos this
  obtain ⟨p, hp, hram⟩ := NumberField.exists_not_isUnramifiedAt_int_of_isGalois (K := F) (𝒪 := 𝓞 F)
    (by rw [hfinF]; exact hq.one_lt)
  let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have _ : pI.IsPrime := (Ideal.span_singleton_prime hp_int.ne_zero).mpr hp_int
  obtain ⟨PF, hPF_prime, hPF_over⟩ := (inferInstance : Nonempty (pI.primesOver (𝓞 F)))
  have hmem_p : (p : 𝓞 F) ∈ PF := by
    have : (p : ℤ) ∈ PF.under ℤ := by
      rw [← PF.over_def pI]
      exact Ideal.mem_span_singleton_self (p : ℤ)
    simpa [Ideal.under] using this
  have hPF_not_unr : ¬ Algebra.IsUnramifiedAt ℤ PF := hram PF hPF_prime hmem_p
  have hPF_ne_one : PF.ramificationIdx ℤ ≠ 1 := fun h1 =>
    hPF_not_unr (Ideal.ramificationIdx_eq_one_iff.mp h1)
  have hPF_dvd_q : PF.ramificationIdx ℤ ∣ q := by
    rw [← hfinF]
    exact ramificationIdx_dvd_finrank_of_isGalois F PF
  have hPF_eq_q : PF.ramificationIdx ℤ = q :=
    (hq.eq_one_or_self_of_dvd _ hPF_dvd_q).resolve_left hPF_ne_one
  let _ : Algebra F L := ((algebraMap A.val L).comp (algebraMap F A.val)).toAlgebra
  have _ : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower ℤ (𝓞 F) (𝓞 L) := IsScalarTower.of_algebraMap_eq' (by ext x; simp)
  have _ : IsScalarTower ℤ (𝓞 K.val) (𝓞 L) := IsScalarTower.of_algebraMap_eq' (by ext x; simp)
  obtain ⟨PL, hPL_prime, hPL_over_PF⟩ := (inferInstance : Nonempty (PF.primesOver (𝓞 L)))
  have htower_FL : PL.ramificationIdx ℤ = PF.ramificationIdx ℤ * PL.ramificationIdx (𝓞 F) :=
    Ideal.ramificationIdx_tower PF PL
  let PK : Ideal (𝓞 K.val) := PL.under (𝓞 K.val)
  have _ : PK.IsPrime := Ideal.IsPrime.under (𝓞 K.val) PL
  have _ : PL.LiesOver PK := ⟨rfl⟩
  have htower_KL : PL.ramificationIdx ℤ = PK.ramificationIdx ℤ * PL.ramificationIdx (𝓞 K.val) :=
    Ideal.ramificationIdx_tower PK PL
  have _ : Algebra.Unramified (𝓞 K.val) (𝓞 L) := hUnr
  have _ : Algebra.IsUnramifiedAt (𝓞 K.val) PL :=
    (Algebra.unramified_iff_forall.mp hUnr) ⟨PL, hPL_prime⟩
  have hPL_K_one : PL.ramificationIdx (𝓞 K.val) = 1 := Ideal.ramificationIdx_eq_one PL (𝓞 K.val)
  have hq_dvd_PK : q ∣ PK.ramificationIdx ℤ := by
    refine ⟨PL.ramificationIdx (𝓞 F), ?_⟩
    rw [← hPF_eq_q, ← htower_FL, htower_KL, hPL_K_one, mul_one]
  have hPK_dvd_n : PK.ramificationIdx ℤ ∣ n := by
    rw [← hfinK]
    exact ramificationIdx_dvd_finrank_of_isGalois K.val PK
  exact hqn (hq_dvd_PK.trans hPK_dvd_n)

private lemma regime_prime_dvd_not_dvd {G : Type} [Group G] (n t q : ℕ)
    (hq : q.Prime) (hqt : q ∣ t) (hqn : ¬ q ∣ n) :
    Tendsto (fun X : ℝ =>
      (((family G n X) ∩ {K | HasGenus K t}).ncard : ℝ) /
        ((family G n X).ncard : ℝ)) atTop (𝓝 0) :=
  tendsto_zero_of_empty_inter n t fun _ =>
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hK, hgen⟩ =>
      not_hasGenus_of_prime_dvd_not_dvd hK hq hqt hqn hgen

private lemma exists_sq_eq_int (d : ℤ) :
    ∃ α : AlgebraicClosure ℚ, α ^ 2 = (d : AlgebraicClosure ℚ) := by
  let p : Polynomial (AlgebraicClosure ℚ) := Polynomial.X ^ 2 - Polynomial.C (d : AlgebraicClosure ℚ)
  have hdeg : p.degree ≠ 0 := by
    have : p.degree = 2 := Polynomial.degree_X_pow_sub_C (by norm_num) _
    rw [this]
    norm_num
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root p hdeg
  refine ⟨α, ?_⟩
  simp only [p, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hα
  exact hα

private noncomputable def sqrtInt (d : ℤ) : AlgebraicClosure ℚ :=
  Classical.choose (exists_sq_eq_int d)

private lemma sqrtInt_sq (d : ℤ) : (sqrtInt d) ^ 2 = (d : AlgebraicClosure ℚ) :=
  Classical.choose_spec (exists_sq_eq_int d)

private noncomputable def quadSubfield (d : ℤ) : Subfield :=
  IntermediateField.adjoin ℚ {sqrtInt d}

private lemma int_not_rat_sq_of_squarefree {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1) (q : ℚ) :
    q ^ 2 ≠ (d : ℚ) := by
  intro hq
  have hmul : (q.num : ℤ) ^ 2 = d * (q.den : ℤ) ^ 2 := by
    have hq' : ((q.num : ℚ) / (q.den : ℚ)) ^ 2 = (d : ℚ) := by
      rwa [Rat.num_div_den]
    have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hden0)] at hq'
    exact_mod_cast hq'
  have hden1 : q.den = 1 := by
    have h1 : q.den ∣ q.num.natAbs ^ 2 := by
      have : (q.den : ℤ) ∣ (q.num : ℤ) ^ 2 := ⟨d * q.den, by linarith [hmul]⟩
      rw [Int.natCast_dvd] at this
      simpa [Int.natAbs_pow] using this
    have hcop : Nat.Coprime q.den (q.num.natAbs ^ 2) := q.reduced.symm.pow_right 2
    exact Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa [mul_one] using h1))
  rw [hden1, Nat.cast_one, one_pow, mul_one] at hmul
  have hu : IsUnit q.num := hd q.num ⟨1, by linarith [hmul]⟩
  rcases Int.isUnit_iff.mp hu with h1 | hm1
  · rw [h1, one_pow] at hmul; exact hd1 hmul.symm
  · rw [hm1] at hmul; norm_num at hmul; exact hd1 hmul.symm

private lemma sqrtInt_notMem_bot {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1) :
    sqrtInt d ∉ (⊥ : Subfield) := by
  intro hmem
  rw [IntermediateField.mem_bot] at hmem
  obtain ⟨q, hq⟩ := hmem
  have hsq : (algebraMap ℚ (AlgebraicClosure ℚ)) (q ^ 2) =
      (algebraMap ℚ (AlgebraicClosure ℚ)) (d : ℚ) := by
    rw [map_pow, hq, sqrtInt_sq, map_intCast]
  exact int_not_rat_sq_of_squarefree hd hd1 q ((algebraMap ℚ (AlgebraicClosure ℚ)).injective hsq)

private lemma isIntegral_sqrtInt (d : ℤ) : IsIntegral ℚ (sqrtInt d) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (d : ℚ), Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sqrtInt_sq, map_intCast,
    sub_self]

private instance instFiniteDimensionalQuadSubfield (d : ℤ) :
    FiniteDimensional ℚ (quadSubfield d) :=
  IntermediateField.adjoin.finiteDimensional (isIntegral_sqrtInt d)

private instance instNumberFieldQuadSubfield (d : ℤ) :
    NumberField (quadSubfield d) where
  to_charZero := inferInstance
  to_finiteDimensional := instFiniteDimensionalQuadSubfield d

private lemma finiteDimensional_quadSubfield (d : ℤ) : FiniteDimensional ℚ (quadSubfield d) :=
  instFiniteDimensionalQuadSubfield d

private lemma finrank_quadSubfield {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1) :
    Module.finrank ℚ (quadSubfield d) = 2 := by
  have hint := isIntegral_sqrtInt d
  have hle : Module.finrank ℚ (quadSubfield d) ≤ 2 := by
    rw [quadSubfield, IntermediateField.adjoin.finrank hint]
    have hdvd : minpoly ℚ (sqrtInt d) ∣ Polynomial.X ^ 2 - Polynomial.C (d : ℚ) :=
      minpoly.dvd ℚ (sqrtInt d) (by
        rw [Polynomial.aeval_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, sqrtInt_sq,
          map_intCast, sub_self])
    have hne : (Polynomial.X ^ 2 - Polynomial.C (d : ℚ) : Polynomial ℚ) ≠ 0 :=
      (Polynomial.monic_X_pow_sub_C _ (by norm_num)).ne_zero
    calc (minpoly ℚ (sqrtInt d)).natDegree
        ≤ (Polynomial.X ^ 2 - Polynomial.C (d : ℚ) : Polynomial ℚ).natDegree :=
          Polynomial.natDegree_le_of_dvd hdvd hne
      _ = 2 := Polynomial.natDegree_X_pow_sub_C
  have hne1 : Module.finrank ℚ (quadSubfield d) ≠ 1 := by
    intro h1
    have hbot : quadSubfield d = ⊥ := IntermediateField.finrank_eq_one_iff.mp h1
    exact sqrtInt_notMem_bot hd hd1 (hbot ▸ IntermediateField.mem_adjoin_simple_self ℚ (sqrtInt d))
  have hpos : 0 < Module.finrank ℚ (quadSubfield d) := Module.finrank_pos
  omega

private noncomputable def quadNumberSubfield (d : ℤ) : NumberSubfield :=
  ⟨quadSubfield d, finiteDimensional_quadSubfield d⟩

private lemma isGalois_quadSubfield (d : ℤ) : IsGalois ℚ (quadSubfield d) := by
  let γ : quadSubfield d := ⟨sqrtInt d, IntermediateField.mem_adjoin_simple_self ℚ (sqrtInt d)⟩
  let p : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (d : ℚ)
  have hγ2 : γ ^ 2 = (d : quadSubfield d) := Subtype.ext (sqrtInt_sq d)
  have hfac : p.map (algebraMap ℚ (quadSubfield d)) =
      (Polynomial.X - Polynomial.C γ) * (Polynomial.X - Polynomial.C (-γ)) := by
    rw [show p = Polynomial.X ^ 2 - Polynomial.C (d : ℚ) from rfl,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_intCast]
    have h1 : (Polynomial.X - Polynomial.C γ) * (Polynomial.X - Polynomial.C (-γ)) =
        Polynomial.X ^ 2 - Polynomial.C (γ ^ 2) := by
      rw [Polynomial.C_neg, sub_neg_eq_add, show γ ^ 2 = γ * γ from sq γ, Polynomial.C_mul]
      ring
    rw [h1, hγ2]
  have hsplits : (p.map (algebraMap ℚ (quadSubfield d))).Splits := by
    rw [hfac]
    exact (Polynomial.Splits.X_sub_C γ).mul (Polynomial.Splits.X_sub_C (-γ))
  have hgen : Algebra.adjoin ℚ (p.rootSet (quadSubfield d)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x.1 ∈ IntermediateField.adjoin ℚ {sqrtInt d} := x.2
    have hγ_root : γ ∈ p.rootSet (quadSubfield d) := by
      rw [Polynomial.mem_rootSet_of_ne (Polynomial.monic_X_pow_sub_C _ (by norm_num)).ne_zero]
      rw [Polynomial.aeval_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, hγ2, map_intCast,
        sub_self]
    let S : IntermediateField ℚ (quadSubfield d) :=
      IntermediateField.adjoin ℚ (p.rootSet (quadSubfield d))
    have hsub : quadSubfield d ≤ S.map (quadSubfield d).val := by
      change IntermediateField.adjoin ℚ {sqrtInt d} ≤ S.map (quadSubfield d).val
      rw [IntermediateField.adjoin_simple_le_iff]
      exact ⟨γ, IntermediateField.subset_adjoin ℚ _ hγ_root, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hsub hx
    have : y = x := Subtype.ext hyx
    have hxS : x ∈ S.toSubalgebra := this ▸ hy
    rwa [IntermediateField.adjoin_toSubalgebra] at hxS
  have _ : Polynomial.IsSplittingField ℚ (quadSubfield d) p := ⟨hsplits, hgen⟩
  have _ : Normal ℚ (quadSubfield d) := Normal.of_isSplittingField p
  exact ⟨⟩

private lemma isAbelianGalois_quadSubfield {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1) :
    IsAbelianGalois ℚ (quadSubfield d) := by
  have _ : FiniteDimensional ℚ (quadSubfield d) := finiteDimensional_quadSubfield d
  have _ : IsGalois ℚ (quadSubfield d) := isGalois_quadSubfield d
  have hcard : Nat.card (quadSubfield d ≃ₐ[ℚ] quadSubfield d) = 2 := by
    rw [IsGalois.card_aut_eq_finrank ℚ (quadSubfield d), finrank_quadSubfield hd hd1]
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : IsCyclic (quadSubfield d ≃ₐ[ℚ] quadSubfield d) := isCyclic_of_prime_card hcard
  exact IsAbelianGalois.of_isCyclic ℚ (quadSubfield d)

private lemma hasAbelianTower_quadSubfield {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1) :
    HasAbelianTower (quadSubfield d) := by
  refine ⟨[⊥, quadSubfield d], by simp, rfl, rfl, ?_⟩
  rw [List.isChain_cons_cons]
  refine ⟨?_, List.isChain_singleton _⟩
  have hlt : (⊥ : Subfield) < quadSubfield d := by
    refine bot_lt_iff_ne_bot.mpr fun h => ?_
    have := finrank_quadSubfield hd hd1
    rw [h, IntermediateField.finrank_bot] at this
    omega
  refine ⟨hlt, ?_⟩
  let _ : Algebra (⊥ : Subfield) (quadSubfield d) :=
    (IntermediateField.inclusion hlt.le).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ (⊥ : Subfield) (quadSubfield d) := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsAbelianGalois ℚ (quadSubfield d) := isAbelianGalois_quadSubfield hd hd1
  exact IsAbelianGalois.tower_top ℚ (⊥ : Subfield) (quadSubfield d)

private lemma mulEquiv_of_card_eq_two {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hG : Nat.card G = 2) (hH : Nat.card H = 2) : Nonempty (G ≃* H) := by
  classical
  have _ : Fintype G := Fintype.ofFinite G
  have _ : Fintype H := Fintype.ofFinite H
  have hG' : Fintype.card G = 2 := by rwa [← Nat.card_eq_fintype_card]
  have hH' : Fintype.card H = 2 := by rwa [← Nat.card_eq_fintype_card]
  have hGnt : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hHnt : Nontrivial H := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨h, hh⟩ := exists_ne (1 : H)
  have hG_all : ∀ x : G, x = 1 ∨ x = g := by
    intro x
    by_contra hne
    push Not at hne
    have h3 : ({1, g, x} : Finset G).card ≤ Fintype.card G := Finset.card_le_univ _
    have hcard3 : ({1, g, x} : Finset G).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne.2.symm]
      · simp [hg.symm, hne.1.symm]
    omega
  have hH_all : ∀ y : H, y = 1 ∨ y = h := by
    intro y
    by_contra hne
    push Not at hne
    have h3 : ({1, h, y} : Finset H).card ≤ Fintype.card H := Finset.card_le_univ _
    have hcard3 : ({1, h, y} : Finset H).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne.2.symm]
      · simp [hh.symm, hne.1.symm]
    omega
  have hg2 : g * g = 1 := by
    rcases hG_all (g * g) with h1 | h2
    · exact h1
    · exfalso; exact hg (mul_left_cancel (h2.trans (mul_one g).symm))
  have hh2 : h * h = 1 := by
    rcases hH_all (h * h) with h1 | h2
    · exact h1
    · exfalso; exact hh (mul_left_cancel (h2.trans (mul_one h).symm))
  refine ⟨{
    toFun := fun x => if x = 1 then 1 else h
    invFun := fun y => if y = 1 then 1 else g
    left_inv := fun x => by rcases hG_all x with rfl | rfl <;> simp [hg, hh]
    right_inv := fun y => by rcases hH_all y with rfl | rfl <;> simp [hg, hh]
    map_mul' := fun x₁ x₂ => by
      rcases hG_all x₁ with rfl | rfl <;> rcases hG_all x₂ with rfl | rfl <;>
        simp [hg, hg2, hh2] }⟩

private lemma int_eq_squarefree_mul_sq (z : ℤ) (hz : z ≠ 0) :
    ∃ (d s : ℤ), Squarefree d ∧ s ≠ 0 ∧ z = d * s ^ 2 := by
  suffices ∀ n : ℕ, ∀ z : ℤ, z.natAbs = n → z ≠ 0 →
      ∃ (d s : ℤ), Squarefree d ∧ s ≠ 0 ∧ z = d * s ^ 2 from
    this z.natAbs z rfl hz
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hzn hz0
    by_cases hsq : Squarefree z
    · exact ⟨z, 1, hsq, one_ne_zero, by ring⟩
    · simp only [Squarefree, not_forall] at hsq
      obtain ⟨a, ⟨w, hw⟩, ha_nu⟩ := hsq
      have ha0 : a ≠ 0 := by intro h0; rw [h0] at hw; simp at hw; exact hz0 hw
      have hw0 : w ≠ 0 := by intro h0; rw [h0] at hw; simp at hw; exact hz0 hw
      have ha2 : 2 ≤ a.natAbs := by
        have h1 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha0
        have h2 : a.natAbs ≠ 1 := fun h => ha_nu (Int.isUnit_iff_natAbs_eq.mpr h)
        omega
      have hlt : w.natAbs < n := by
        rw [← hzn, hw, Int.natAbs_mul, Int.natAbs_mul]
        have hwpos : 0 < w.natAbs := Int.natAbs_pos.mpr hw0
        have ha4 : 4 ≤ a.natAbs * a.natAbs := by nlinarith
        nlinarith
      obtain ⟨d, s, hd, hs0, hwd⟩ := ih w.natAbs hlt w rfl hw0
      refine ⟨d, a * s, hd, mul_ne_zero ha0 hs0, ?_⟩
      rw [hw, hwd]; ring

private lemma exists_squarefree_eq_quadSubfield (K : NumberSubfield)
    (hfin : Module.finrank ℚ K.val = 2) :
    ∃ d : ℤ, Squarefree d ∧ d ≠ 1 ∧ K.val = quadSubfield d := by
  have _ : FiniteDimensional ℚ K.val := K.property
  have hne : K.val ≠ ⊥ := fun h => by rw [h, IntermediateField.finrank_bot] at hfin; omega
  have hex : ∃ x : K.val, x.1 ∉ (⊥ : Subfield) := by
    by_contra hall
    push Not at hall
    apply hne
    exact le_antisymm (fun x hx => hall ⟨x, hx⟩) bot_le
  obtain ⟨x, hx⟩ := hex
  have hint : IsIntegral ℚ x.1 := (Algebra.IsIntegral.isIntegral (R := ℚ) x).map K.val.val
  have hle_ad : IntermediateField.adjoin ℚ {x.1} ≤ K.val :=
    IntermediateField.adjoin_simple_le_iff.mpr x.2
  have hfin_ad : Module.finrank ℚ (IntermediateField.adjoin ℚ {x.1}) = 2 := by
    have hdvd : Module.finrank ℚ (IntermediateField.adjoin ℚ {x.1}) ∣ 2 := by
      rw [← hfin]
      let _ : Algebra (IntermediateField.adjoin ℚ {x.1}) K.val :=
        (IntermediateField.inclusion hle_ad).toRingHom.toAlgebra
      have _ : IsScalarTower ℚ (IntermediateField.adjoin ℚ {x.1}) K.val :=
        IsScalarTower.of_algebraMap_eq' rfl
      exact ⟨Module.finrank (IntermediateField.adjoin ℚ {x.1}) K.val,
        (Module.finrank_mul_finrank ℚ _ K.val).symm⟩
    have hne1 : Module.finrank ℚ (IntermediateField.adjoin ℚ {x.1}) ≠ 1 := fun h1 =>
      hx ((IntermediateField.finrank_eq_one_iff.mp h1) ▸
        IntermediateField.mem_adjoin_simple_self ℚ x.1)
    have hpos : 0 < Module.finrank ℚ (IntermediateField.adjoin ℚ {x.1}) := by
      have _ : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {x.1}) :=
        IntermediateField.adjoin.finiteDimensional hint
      exact Module.finrank_pos
    have hle2 : Module.finrank ℚ (IntermediateField.adjoin ℚ {x.1}) ≤ 2 :=
      Nat.le_of_dvd (by norm_num) hdvd
    omega
  set p := minpoly ℚ x.1
  have hp_deg : p.natDegree = 2 := by
    rwa [← IntermediateField.adjoin.finrank hint]
  have hp_monic : p.Monic := minpoly.monic hint
  have hp_eq : p = Polynomial.X ^ 2 + Polynomial.C (p.coeff 1) * Polynomial.X +
      Polynomial.C (p.coeff 0) := by
    ext k
    rcases k with _ | _ | _ | k
    · simp
    · simp
    · simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_true, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, mul_zero, add_zero, Polynomial.coeff_C, Nat.reduceEqDiff, ite_false]
      change p.coeff 2 = 1
      rw [← hp_deg]
      exact hp_monic.leadingCoeff
    · have hgt : p.natDegree < k + 3 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_X_pow]
  have hroot : x.1 ^ 2 + algebraMap ℚ (AlgebraicClosure ℚ) (p.coeff 1) * x.1 +
      algebraMap ℚ (AlgebraicClosure ℚ) (p.coeff 0) = 0 := by
    have h0 : Polynomial.aeval x.1 p = 0 := minpoly.aeval ℚ x.1
    rw [hp_eq] at h0
    simpa [map_add, map_mul, map_pow] using h0
  let b : ℚ := p.coeff 1
  let c : ℚ := p.coeff 0
  let y : AlgebraicClosure ℚ := x.1 + algebraMap ℚ (AlgebraicClosure ℚ) (b / 2)
  have hy_mem : y ∈ K.val := K.val.add_mem x.2 (K.val.algebraMap_mem (b / 2))
  have hy_not_bot : y ∉ (⊥ : Subfield) := by
    intro h
    apply hx
    have : x.1 = y - algebraMap ℚ (AlgebraicClosure ℚ) (b / 2) := by simp [y]
    rw [this]
    exact (⊥ : Subfield).sub_mem h ((⊥ : Subfield).algebraMap_mem (b / 2))
  let r : ℚ := b ^ 2 / 4 - c
  have hy_sq : y ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) r := by
    have h1 : y ^ 2 = x.1 ^ 2 + algebraMap ℚ (AlgebraicClosure ℚ) b * x.1 +
        algebraMap ℚ (AlgebraicClosure ℚ) (b ^ 2 / 4) := by
      simp only [y, map_div₀, map_pow, map_ofNat]
      ring
    have h2 : x.1 ^ 2 + algebraMap ℚ (AlgebraicClosure ℚ) b * x.1 =
        -algebraMap ℚ (AlgebraicClosure ℚ) c := eq_neg_of_add_eq_zero_left hroot
    rw [h1, h2]
    simp only [r, map_sub]
    ring
  have hr0 : r ≠ 0 := by
    intro hr
    rw [hr, map_zero, sq_eq_zero_iff] at hy_sq
    exact hy_not_bot (hy_sq ▸ (⊥ : Subfield).zero_mem)
  let z : ℤ := r.num * (r.den : ℤ)
  have hz0 : z ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr hr0) (Nat.cast_ne_zero.mpr r.den_nz)
  obtain ⟨d, s, hd, hs0, hzd⟩ := int_eq_squarefree_mul_sq z hz0
  let tq : ℚ := (r.den : ℚ) / (s : ℚ)
  have htq0 : tq ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr r.den_nz) (Int.cast_ne_zero.mpr hs0)
  let γ : AlgebraicClosure ℚ := y * algebraMap ℚ (AlgebraicClosure ℚ) tq
  have hγ_mem : γ ∈ K.val := K.val.mul_mem hy_mem (K.val.algebraMap_mem tq)
  have hγ_not_bot : γ ∉ (⊥ : Subfield) := by
    intro h
    apply hy_not_bot
    have : y = γ * algebraMap ℚ (AlgebraicClosure ℚ) tq⁻¹ := by
      simp only [γ, mul_assoc, ← map_mul, mul_inv_cancel₀ htq0, map_one, mul_one]
    rw [this]
    exact (⊥ : Subfield).mul_mem h ((⊥ : Subfield).algebraMap_mem tq⁻¹)
  have hγ_sq : γ ^ 2 = (d : AlgebraicClosure ℚ) := by
    have hrat : r * tq ^ 2 = (d : ℚ) := by
      have hs0' : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs0
      have hzd' : (r.num : ℚ) * (r.den : ℚ) = (d : ℚ) * (s : ℚ) ^ 2 := by exact_mod_cast hzd
      have h1 : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
      calc r * tq ^ 2 = (r * (r.den : ℚ)) * (r.den : ℚ) / (s : ℚ) ^ 2 := by
            simp only [tq, div_pow]; ring
        _ = ((r.num : ℚ) * (r.den : ℚ)) / (s : ℚ) ^ 2 := by rw [h1]
        _ = ((d : ℚ) * (s : ℚ) ^ 2) / (s : ℚ) ^ 2 := by rw [hzd']
        _ = (d : ℚ) := mul_div_cancel_right₀ _ (pow_ne_zero 2 hs0')
    calc γ ^ 2 = y ^ 2 * algebraMap ℚ (AlgebraicClosure ℚ) (tq ^ 2) := by
          simp only [γ, mul_pow, map_pow]
      _ = algebraMap ℚ (AlgebraicClosure ℚ) (r * tq ^ 2) := by rw [hy_sq, map_mul]
      _ = (d : AlgebraicClosure ℚ) := by rw [hrat, map_intCast]
  have hd1 : d ≠ 1 := by
    intro hd1
    rw [hd1, Int.cast_one, sq_eq_one_iff] at hγ_sq
    rcases hγ_sq with h1 | hm1
    · exact hγ_not_bot (h1 ▸ (⊥ : Subfield).one_mem)
    · exact hγ_not_bot (hm1 ▸ (⊥ : Subfield).neg_mem (⊥ : Subfield).one_mem)
  have hsqrt_mem : sqrtInt d ∈ K.val := by
    have hsq : (γ - sqrtInt d) * (γ + sqrtInt d) = 0 := by
      ring_nf; rw [hγ_sq, sqrtInt_sq, sub_self]
    rcases mul_eq_zero.mp hsq with h1 | h2
    · exact (sub_eq_zero.mp h1) ▸ hγ_mem
    · have : sqrtInt d = -γ := eq_neg_of_add_eq_zero_right h2
      exact this ▸ K.val.neg_mem hγ_mem
  have hle : quadSubfield d ≤ K.val := IntermediateField.adjoin_simple_le_iff.mpr hsqrt_mem
  have heq : quadSubfield d = K.val := by
    let _ : Algebra (quadSubfield d) K.val := (IntermediateField.inclusion hle).toRingHom.toAlgebra
    have _ : IsScalarTower ℚ (quadSubfield d) K.val := IsScalarTower.of_algebraMap_eq' rfl
    have _ : Module.Free (quadSubfield d) K.val := Module.Free.of_divisionRing (quadSubfield d) K.val
    have _ : FiniteDimensional (quadSubfield d) K.val := FiniteDimensional.right ℚ (quadSubfield d) K.val
    have htower := Module.finrank_mul_finrank ℚ (quadSubfield d) K.val
    rw [finrank_quadSubfield hd hd1, hfin] at htower
    have h1 : Module.finrank (quadSubfield d) K.val = 1 := by omega
    refine le_antisymm hle fun z hz => ?_
    have hsurj : Function.Surjective (algebraMap (quadSubfield d) K.val) :=
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h1).2
    obtain ⟨w, hw⟩ := hsurj ⟨z, hz⟩
    have : w.1 = z := congrArg Subtype.val hw
    exact this ▸ w.2
  exact ⟨d, hd, hd1, heq.symm⟩

private lemma quadSubfield_injective {d₁ d₂ : ℤ} (h1 : Squarefree d₁) (h1' : d₁ ≠ 1)
    (h2 : Squarefree d₂) (h2' : d₂ ≠ 1) (heq : quadSubfield d₁ = quadSubfield d₂) :
    d₁ = d₂ := by
  have _ : FiniteDimensional ℚ (quadSubfield d₁) := finiteDimensional_quadSubfield d₁
  let γ₁ : quadSubfield d₁ := ⟨sqrtInt d₁, IntermediateField.mem_adjoin_simple_self ℚ (sqrtInt d₁)⟩
  let γ₂ : quadSubfield d₁ :=
    ⟨sqrtInt d₂, heq ▸ IntermediateField.mem_adjoin_simple_self ℚ (sqrtInt d₂)⟩
  have hli : LinearIndependent ℚ ![1, γ₁] := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have h0 : algebraMap ℚ (quadSubfield d₁) (f 0) + algebraMap ℚ (quadSubfield d₁) (f 1) * γ₁ = 0 := by
      simpa [Fin.sum_univ_two, Algebra.smul_def] using hf
    by_cases hf1 : f 1 = 0
    · simp only [hf1, map_zero, zero_mul, add_zero] at h0
      have hf0 : f 0 = 0 := (algebraMap ℚ (quadSubfield d₁)).injective (by simpa using h0)
      intro i; fin_cases i <;> assumption
    · exfalso
      have hγ1_eq : γ₁ = algebraMap ℚ (quadSubfield d₁) (-f 0 / f 1) := by
        apply mul_left_cancel₀ (show algebraMap ℚ (quadSubfield d₁) (f 1) ≠ 0 by
          exact (map_ne_zero _).mpr hf1)
        rw [← map_mul, mul_div_cancel₀ _ hf1, map_neg]
        exact eq_neg_of_add_eq_zero_right h0
      have : sqrtInt d₁ = algebraMap ℚ (AlgebraicClosure ℚ) (-f 0 / f 1) :=
        congrArg Subtype.val hγ1_eq
      exact sqrtInt_notMem_bot h1 h1' (IntermediateField.mem_bot.mpr ⟨-f 0 / f 1, this.symm⟩)
  let b : Module.Basis (Fin 2) ℚ (quadSubfield d₁) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [finrank_quadSubfield h1 h1'])
  let a : ℚ := b.repr γ₂ 0
  let c : ℚ := b.repr γ₂ 1
  have hγ2_eq : γ₂ = algebraMap ℚ (quadSubfield d₁) a + algebraMap ℚ (quadSubfield d₁) c * γ₁ := by
    have hs := (b.sum_repr γ₂).symm
    simpa [Fin.sum_univ_two, b, a, c, Algebra.smul_def] using hs
  have hγ1_sq : γ₁ ^ 2 = (d₁ : quadSubfield d₁) := Subtype.ext (sqrtInt_sq d₁)
  have hγ2_sq : γ₂ ^ 2 = (d₂ : quadSubfield d₁) := Subtype.ext (sqrtInt_sq d₂)
  have hsq_eq : algebraMap ℚ (quadSubfield d₁) (a ^ 2 + c ^ 2 * d₁ - d₂) +
      algebraMap ℚ (quadSubfield d₁) (2 * a * c) * γ₁ = 0 := by
    have hcalc : γ₂ ^ 2 = algebraMap ℚ (quadSubfield d₁) (a ^ 2 + c ^ 2 * d₁) +
        algebraMap ℚ (quadSubfield d₁) (2 * a * c) * γ₁ := by
      rw [hγ2_eq]
      have : (algebraMap ℚ (quadSubfield d₁) a + algebraMap ℚ (quadSubfield d₁) c * γ₁) ^ 2 =
          (algebraMap ℚ (quadSubfield d₁) a) ^ 2 +
            (algebraMap ℚ (quadSubfield d₁) c) ^ 2 * γ₁ ^ 2 +
            2 * algebraMap ℚ (quadSubfield d₁) a * algebraMap ℚ (quadSubfield d₁) c * γ₁ := by ring
      rw [this, hγ1_sq]
      simp only [map_add, map_mul, map_pow, map_ofNat, map_intCast]
    have : algebraMap ℚ (quadSubfield d₁) (a ^ 2 + c ^ 2 * d₁) +
        algebraMap ℚ (quadSubfield d₁) (2 * a * c) * γ₁ = (d₂ : quadSubfield d₁) := by
      rw [← hcalc, hγ2_sq]
    simp only [map_sub, map_intCast]
    linear_combination this
  have hlin := (Fintype.linearIndependent_iff.mp hli) ![a ^ 2 + c ^ 2 * d₁ - d₂, 2 * a * c]
    (by simpa [Fin.sum_univ_two, Algebra.smul_def] using hsq_eq)
  have h2ac : 2 * a * c = 0 := hlin 1
  have hconst : a ^ 2 + c ^ 2 * d₁ - d₂ = 0 := hlin 0
  have hc0 : c ≠ 0 := by
    intro hc
    rw [hc, map_zero, zero_mul, add_zero] at hγ2_eq
    have : sqrtInt d₂ = algebraMap ℚ (AlgebraicClosure ℚ) a := congrArg Subtype.val hγ2_eq
    exact sqrtInt_notMem_bot h2 h2' (IntermediateField.mem_bot.mpr ⟨a, this.symm⟩)
  have ha0 : a = 0 := by
    have : 2 * a = 0 := (mul_eq_zero.mp h2ac).resolve_right hc0
    linarith
  rw [ha0, zero_pow (by norm_num), zero_add, sub_eq_zero] at hconst
  have hmul : (c.num : ℤ) ^ 2 * d₁ = (c.den : ℤ) ^ 2 * d₂ := by
    have hc' : ((c.num : ℚ) / (c.den : ℚ)) ^ 2 * (d₁ : ℚ) = (d₂ : ℚ) := by
      rwa [Rat.num_div_den]
    have hden0 : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
    rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hden0)] at hc'
    exact_mod_cast (by linarith [hc'] : ((c.num : ℚ) ^ 2 * (d₁ : ℚ)) = (c.den : ℚ) ^ 2 * (d₂ : ℚ))
  have hcop : Nat.Coprime (c.num.natAbs ^ 2) (c.den ^ 2) := (c.reduced.pow_left 2).pow_right 2
  have hnat : c.num.natAbs ^ 2 * d₁.natAbs = c.den ^ 2 * d₂.natAbs := by
    have := congrArg Int.natAbs hmul
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hnum_sq : c.num.natAbs ^ 2 ∣ d₂.natAbs := by
    have : c.num.natAbs ^ 2 ∣ c.den ^ 2 * d₂.natAbs := ⟨d₁.natAbs, hnat.symm⟩
    exact hcop.dvd_of_dvd_mul_left this
  have hden_sq : c.den ^ 2 ∣ d₁.natAbs := by
    have : c.den ^ 2 ∣ c.num.natAbs ^ 2 * d₁.natAbs := ⟨d₂.natAbs, hnat⟩
    exact hcop.symm.dvd_of_dvd_mul_left this
  have hnum1 : c.num.natAbs = 1 := by
    have hsq2 : Squarefree d₂.natAbs := Int.squarefree_natAbs.mpr h2
    have hu : IsUnit c.num.natAbs := hsq2 c.num.natAbs (by simpa [sq] using hnum_sq)
    exact Nat.isUnit_iff.mp hu
  have hden1 : c.den = 1 := by
    have hsq1 : Squarefree d₁.natAbs := Int.squarefree_natAbs.mpr h1
    have hu : IsUnit c.den := hsq1 c.den (by simpa [sq] using hden_sq)
    exact Nat.isUnit_iff.mp hu
  have hcn : (c.num : ℤ) ^ 2 = 1 := by
    have : ((c.num : ℤ) ^ 2).natAbs = 1 := by rw [Int.natAbs_pow, hnum1, one_pow]
    have hnn : 0 ≤ (c.num : ℤ) ^ 2 := sq_nonneg _
    omega
  rw [hcn, hden1, Nat.cast_one, one_pow, one_mul, one_mul] at hmul
  exact hmul

private lemma discr_dvd_discr_of_fin_ringOfIntegers {K : Type*} [Field K] [NumberField K]
    (b : Fin 2 → 𝓞 K) (hfin : Module.finrank ℚ K = 2) :
    NumberField.discr K ∣ Algebra.discr ℤ b := by
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank, hfin]
  let e : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin 2 :=
    Fintype.equivOfCardEq (by simp [hcard])
  let b₀ : Module.Basis (Fin 2) ℤ (𝓞 K) := (NumberField.RingOfIntegers.basis K).reindex e
  have hdiscr₀ : Algebra.discr ℤ b₀ = NumberField.discr K := NumberField.discr_eq_discr K b₀
  have hvec : b₀ ᵥ* (b₀.toMatrix b).map (algebraMap ℤ (𝓞 K)) = b := b₀.toMatrix_map_vecMul b
  have hrel := Algebra.discr_of_matrix_vecMul (A := ℤ) b₀ (b₀.toMatrix b)
  rw [hvec, hdiscr₀] at hrel
  exact ⟨(b₀.toMatrix b).det ^ 2, by linarith [hrel]⟩

private lemma coe_discr_ringOfIntegers {K : Type*} [Field K] [NumberField K] (b : Fin 2 → 𝓞 K) :
    (Algebra.discr ℤ b : ℚ) = Algebra.discr ℚ (fun i => (b i : K)) := by
  change algebraMap ℤ ℚ (Matrix.det (Algebra.traceMatrix ℤ b)) =
    Matrix.det (Algebra.traceMatrix ℚ (fun i => (b i : K)))
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
    Algebra.traceForm_apply]
  rw [← Algebra.trace_localization (Sₘ := K) ℤ (nonZeroDivisors ℤ) (b i * b j)]
  simp [map_mul]

private lemma quad_trace_basis {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1) :
    let γ : quadSubfield d := ⟨sqrtInt d, IntermediateField.mem_adjoin_simple_self ℚ (sqrtInt d)⟩
    Algebra.trace ℚ (quadSubfield d) 1 = 2 ∧
    Algebra.trace ℚ (quadSubfield d) γ = 0 ∧
    Algebra.trace ℚ (quadSubfield d) (γ * γ) = 2 * (d : ℚ) := by
  dsimp only
  let γ : quadSubfield d := ⟨sqrtInt d, IntermediateField.mem_adjoin_simple_self ℚ (sqrtInt d)⟩
  have hγ_sq : γ * γ = algebraMap ℚ (quadSubfield d) (d : ℚ) := by
    ext; change sqrtInt d * sqrtInt d = (d : AlgebraicClosure ℚ)
    rw [← sq, sqrtInt_sq]
  have hli : LinearIndependent ℚ ![1, γ] := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have h0 : algebraMap ℚ (quadSubfield d) (f 0) + algebraMap ℚ (quadSubfield d) (f 1) * γ = 0 := by
      simpa [Fin.sum_univ_two, Algebra.smul_def] using hf
    by_cases hf1 : f 1 = 0
    · simp only [hf1, map_zero, zero_mul, add_zero] at h0
      have hf0 : f 0 = 0 := (algebraMap ℚ (quadSubfield d)).injective (by simpa using h0)
      intro i; fin_cases i <;> assumption
    · exfalso
      have hγ_eq : γ = algebraMap ℚ (quadSubfield d) (-f 0 / f 1) := by
        apply mul_left_cancel₀ (show algebraMap ℚ (quadSubfield d) (f 1) ≠ 0 from
          (map_ne_zero _).mpr hf1)
        rw [← map_mul, mul_div_cancel₀ _ hf1, map_neg]
        exact eq_neg_of_add_eq_zero_right h0
      exact sqrtInt_notMem_bot hd hd1
        (IntermediateField.mem_bot.mpr ⟨-f 0 / f 1, (congrArg Subtype.val hγ_eq).symm⟩)
  let b : Module.Basis (Fin 2) ℚ (quadSubfield d) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [finrank_quadSubfield hd hd1])
  have hb0 : b 0 = 1 := by simp [b]
  have hb1 : b 1 = γ := by simp [b]
  have htr1 : Algebra.trace ℚ (quadSubfield d) 1 = 2 := by
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace_fin_two]
    simp only [map_one, Matrix.one_apply_eq]
    norm_num
  have htrγ : Algebra.trace ℚ (quadSubfield d) γ = 0 := by
    rw [Algebra.trace_eq_matrix_trace b, Algebra.leftMulMatrix_apply, Matrix.trace_fin_two,
      LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    have h00 : b.repr (γ * b 0) 0 = 0 := by
      rw [hb0, mul_one, ← hb1, b.repr_self]; simp
    have h11 : b.repr (γ * b 1) 1 = 0 := by
      rw [hb1, hγ_sq, ← mul_one (algebraMap ℚ (quadSubfield d) (d : ℚ)), ← Algebra.smul_def,
        ← hb0, map_smul, b.repr_self]; simp
    change b.repr (γ * b 0) 0 + b.repr (γ * b 1) 1 = 0
    rw [h00, h11]
    norm_num
  have htrγ2 : Algebra.trace ℚ (quadSubfield d) (γ * γ) = 2 * (d : ℚ) := by
    rw [hγ_sq, Algebra.trace_algebraMap, finrank_quadSubfield hd hd1]; norm_num
  exact ⟨htr1, htrγ, htrγ2⟩

private lemma discr_quadSubfield_dvd_four_mul {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1) :
    NumberField.discr (quadSubfield d) ∣ 4 * d := by
  let γ : quadSubfield d := ⟨sqrtInt d, IntermediateField.mem_adjoin_simple_self ℚ (sqrtInt d)⟩
  have hγ_int : IsIntegral ℤ γ := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C d, Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
    exact Subtype.ext (sqrtInt_sq d)
  let b : Fin 2 → 𝓞 (quadSubfield d) := ![1, ⟨γ, hγ_int⟩]
  have hdvd := discr_dvd_discr_of_fin_ringOfIntegers b (finrank_quadSubfield hd hd1)
  have hval : Algebra.discr ℤ b = 4 * d := by
    apply (Int.cast_injective (α := ℚ))
    rw [coe_discr_ringOfIntegers b]
    obtain ⟨ht1, htγ, htγ2⟩ := quad_trace_basis hd hd1
    change Algebra.trace ℚ (quadSubfield d) γ = 0 at htγ
    change Algebra.trace ℚ (quadSubfield d) (γ * γ) = 2 * (d : ℚ) at htγ2
    have hb0 : (b 0 : quadSubfield d) = 1 := rfl
    have hb1 : (b 1 : quadSubfield d) = γ := rfl
    rw [Algebra.discr_def, Matrix.det_fin_two]
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hb0, hb1,
      mul_one, one_mul, ht1, htγ, htγ2]
    push_cast; ring
  rwa [hval] at hdvd

private lemma discr_quadSubfield_dvd_of_mod_four {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1)
    (hmod : d % 4 = 1) :
    NumberField.discr (quadSubfield d) ∣ d := by
  let γ : quadSubfield d := ⟨sqrtInt d, IntermediateField.mem_adjoin_simple_self ℚ (sqrtInt d)⟩
  let ω : quadSubfield d := (1 + γ) / 2
  let k : ℤ := (1 - d) / 4
  have hk : 4 * k = 1 - d := by omega
  have hω_int : IsIntegral ℤ ω := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C k, ?_, ?_⟩
    · have : (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C k : Polynomial ℤ).Monic := by
        have h1 : (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℤ).Monic :=
          (Polynomial.monic_X_pow 2).sub_of_left (by simp)
        exact h1.add_of_left (by
          calc (Polynomial.C k : Polynomial ℤ).degree ≤ 0 := Polynomial.degree_C_le
            _ < 2 := by norm_num
            _ = (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℤ).degree := by
              rw [Polynomial.degree_sub_eq_left_of_degree_lt] <;> simp)
      exact this
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
      have hγ2 : γ ^ 2 = (d : quadSubfield d) := Subtype.ext (sqrtInt_sq d)
      have hk' : (4 : quadSubfield d) * (k : quadSubfield d) = 1 - (d : quadSubfield d) := by
        exact_mod_cast hk
      have h2 : (2 : quadSubfield d) ≠ 0 := by norm_num
      simp only [ω, eq_intCast]
      field_simp [h2]
      linear_combination hγ2 + hk'
  let b : Fin 2 → 𝓞 (quadSubfield d) := ![1, ⟨ω, hω_int⟩]
  have hdvd := discr_dvd_discr_of_fin_ringOfIntegers b (finrank_quadSubfield hd hd1)
  have hval : Algebra.discr ℤ b = d := by
    apply (Int.cast_injective (α := ℚ))
    rw [coe_discr_ringOfIntegers b]
    obtain ⟨ht1, htγ, htγ2⟩ := quad_trace_basis hd hd1
    have htrω : Algebra.trace ℚ (quadSubfield d) ω = 1 := by
      have hω' : ω = (1 / 2 : ℚ) • (1 : quadSubfield d) + (1 / 2 : ℚ) • γ := by
        simp only [ω, Algebra.smul_def, map_div₀, map_one, map_ofNat]
        ring
      rw [hω', map_add, map_smul, map_smul, ht1, htγ]
      norm_num
    have htrω2 : Algebra.trace ℚ (quadSubfield d) (ω * ω) = (1 + (d : ℚ)) / 2 := by
      have hω2 : ω * ω = (1 / 4 : ℚ) • (1 : quadSubfield d) +
          (1 / 2 : ℚ) • γ + (1 / 4 : ℚ) • (γ * γ) := by
        simp only [ω, Algebra.smul_def, map_div₀, map_one, map_ofNat]
        ring
      rw [hω2, map_add, map_add, map_smul, map_smul, map_smul, ht1, htγ, htγ2]
      ring
    have hb0 : (b 0 : quadSubfield d) = 1 := rfl
    have hb1 : (b 1 : quadSubfield d) = ω := rfl
    rw [Algebra.discr_def, Matrix.det_fin_two]
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hb0, hb1,
      mul_one, one_mul, ht1, htrω, htrω2]
    ring
  rwa [hval] at hdvd

private lemma prime_dvd_discr_quadSubfield {d : ℤ} (hd : Squarefree d)
    {p : ℕ} (hp : p.Prime) (hpd : p ∣ d.natAbs) :
    (p : ℤ) ∣ NumberField.discr (quadSubfield d) := by
  let K := quadSubfield d
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_dvd_d : (p : ℤ) ∣ d := Int.natCast_dvd.mpr hpd
  obtain ⟨m, hm⟩ := hp_dvd_d
  have hpm : ¬ (p : ℤ) ∣ m := by
    rintro ⟨k, hk⟩
    have : (p : ℤ) * (p : ℤ) ∣ d := ⟨k, by rw [hm, hk]; ring⟩
    exact hp_int.not_isUnit (hd (p : ℤ) this)
  let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
  have _ : pI.IsPrime := (Ideal.span_singleton_prime hp_int.ne_zero).mpr hp_int
  obtain ⟨P, hP_prime, hP_over⟩ := (inferInstance : Nonempty (pI.primesOver (𝓞 K)))
  have hp_mem_P : (p : 𝓞 K) ∈ P := by
    have : (p : ℤ) ∈ P.under ℤ := by
      rw [← P.over_def pI]; exact Ideal.mem_span_singleton_self (p : ℤ)
    simpa [Ideal.under] using this
  have hm_not_P : (m : 𝓞 K) ∉ P := by
    intro hmP
    have hm_under : m ∈ P.under ℤ := by simpa [Ideal.under] using hmP
    rw [← P.over_def pI, Ideal.mem_span_singleton] at hm_under
    exact hpm hm_under
  let γ : K := ⟨sqrtInt d, IntermediateField.mem_adjoin_simple_self ℚ (sqrtInt d)⟩
  have hγ_int : IsIntegral ℤ γ := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C d, Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
    exact Subtype.ext (sqrtInt_sq d)
  let γO : 𝓞 K := ⟨γ, hγ_int⟩
  have hγO_sq : γO ^ 2 = (d : 𝓞 K) := by
    apply NumberField.RingOfIntegers.ext
    change γ ^ 2 = (d : K)
    exact Subtype.ext (sqrtInt_sq d)
  have hγO_mem : γO ∈ P := by
    have hsq : γO * γO ∈ P := by
      rw [← sq, hγO_sq, hm, Int.cast_mul]
      exact P.mul_mem_right (m : 𝓞 K) hp_mem_P
    exact (hP_prime.mul_mem_iff_mem_or_mem.mp hsq).elim id id
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hp_mem_P
    exact hp.ne_zero (Nat.cast_eq_zero.mp (show ((p : ℕ) : 𝓞 K) = 0 by simpa using hp_mem_P))
  have hdvd_P2_d : P ^ 2 ∣ Ideal.span {(d : 𝓞 K)} := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, ← hγO_sq, sq]
    rw [sq]
    exact Ideal.mul_mem_mul hγO_mem hγO_mem
  have hspan_d : Ideal.span {(d : 𝓞 K)} = Ideal.span {(p : 𝓞 K)} * Ideal.span {(m : 𝓞 K)} := by
    rw [hm, Int.cast_mul, Int.cast_natCast, Ideal.span_singleton_mul_span_singleton]
  rw [hspan_d] at hdvd_P2_d
  have hP_not_dvd_m : ¬ P ∣ Ideal.span {(m : 𝓞 K)} := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hm_not_P
  have hdvd_P2_p : P ^ 2 ∣ Ideal.span {(p : 𝓞 K)} := by
    have hcop : IsCoprime (P ^ 2) (Ideal.span {(m : 𝓞 K)}) := by
      have hP_max : P.IsMaximal := hP_prime.isMaximal hP_ne_bot
      have h1 : IsCoprime P (Ideal.span {(m : 𝓞 K)}) := by
        rw [Ideal.isCoprime_iff_sup_eq]
        by_contra hne
        have hsup : P = P ⊔ Ideal.span {(m : 𝓞 K)} := hP_max.eq_of_le hne le_sup_left
        exact hP_not_dvd_m (Ideal.dvd_iff_le.mpr (le_sup_right.trans hsup.symm.le))
      exact h1.pow_left
    exact hcop.dvd_of_dvd_mul_right hdvd_P2_d
  have hp_map_ne : pI.map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by
    rw [Ideal.map_span, Set.image_singleton, ne_eq, Ideal.span_singleton_eq_bot]
    exact fun h => hp_int.ne_zero
      ((RingHom.injective_int (algebraMap ℤ (𝓞 K))) (h.trans (map_zero _).symm))
  have hram_ge : 2 ≤ P.ramificationIdx ℤ := by
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity pI P hp_map_ne]
    have hmap : pI.map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p : 𝓞 K)} := by
      rw [Ideal.map_span, Set.image_singleton]; simp
    rw [hmap]
    have hfinM : FiniteMultiplicity P (Ideal.span {(p : 𝓞 K)}) :=
      FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime hP_ne_bot hP_prime) (hmap ▸ hp_map_ne)
    exact hfinM.le_multiplicity_of_pow_dvd hdvd_P2_p
  have hnot_unr : ¬ Algebra.IsUnramifiedAt ℤ P := by
    intro hunr
    have h1 := Ideal.ramificationIdx_eq_one P ℤ
    omega
  by_contra hndvd
  exact hnot_unr ((NumberField.not_dvd_discr_iff_forall_mem K (𝓞 K) hp_int).mp hndvd P hP_prime
    (by simpa using hp_mem_P))

private lemma natAbs_le_natAbs_discr_quadSubfield {d : ℤ} (hd : Squarefree d) :
    d.natAbs ≤ (NumberField.discr (quadSubfield d)).natAbs := by
  have hdvd : d.natAbs ∣ (NumberField.discr (quadSubfield d)).natAbs := by
    have hsq : Squarefree d.natAbs := Int.squarefree_natAbs.mpr hd
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    refine Finset.prod_primes_dvd _ (fun p hp => (Nat.mem_primeFactors.mp hp).1.prime) fun p hp => ?_
    obtain ⟨hp_prime, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    have := prime_dvd_discr_quadSubfield hd hp_prime hpd
    exact Int.natCast_dvd.mp this
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero (quadSubfield d))) hdvd

private def signedPrime (p : ℕ) : ℤ :=
  if p % 4 = 1 then (p : ℤ) else -(p : ℤ)

private lemma signedPrime_mod_four {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    signedPrime p % 4 = 1 := by
  have hodd : p % 2 = 1 := Nat.Prime.eq_two_or_odd hp |>.resolve_left hp2
  unfold signedPrime
  split_ifs with h
  · omega
  · omega

private lemma signedPrime_natAbs (p : ℕ) : (signedPrime p).natAbs = p := by
  unfold signedPrime
  split_ifs <;> simp

private lemma signedPrime_squarefree {p : ℕ} (hp : p.Prime) : Squarefree (signedPrime p) := by
  rw [← Int.squarefree_natAbs, signedPrime_natAbs]
  exact hp.squarefree

private lemma signedPrime_ne_one {p : ℕ} (hp : p.Prime) : signedPrime p ≠ 1 := by
  intro h
  have := congrArg Int.natAbs h
  rw [signedPrime_natAbs] at this
  exact hp.ne_one this

private lemma natAbs_discr_quadPrime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (NumberField.discr (quadSubfield (signedPrime p))).natAbs = p := by
  have hsq := signedPrime_squarefree hp
  have hne1 := signedPrime_ne_one hp
  have hdvd : (NumberField.discr (quadSubfield (signedPrime p))).natAbs ∣ p := by
    have := discr_quadSubfield_dvd_of_mod_four hsq hne1 (signedPrime_mod_four hp hp2)
    rw [← Int.natAbs_dvd_natAbs, signedPrime_natAbs] at this
    exact this
  have hgt : 2 < |NumberField.discr (quadSubfield (signedPrime p))| :=
    NumberField.abs_discr_gt_two (by rw [finrank_quadSubfield hsq hne1]; norm_num)
  have hne1' : (NumberField.discr (quadSubfield (signedPrime p))).natAbs ≠ 1 := by
    have : (|NumberField.discr (quadSubfield (signedPrime p))| : ℤ) =
        ((NumberField.discr (quadSubfield (signedPrime p))).natAbs : ℤ) := Int.abs_eq_natAbs _
    omega
  exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1'

private lemma isUnramifiedAt_sup_of_isUnramifiedAt (K E : NumberSubfield)
    [IsGalois ℚ K.val] [IsGalois ℚ E.val]
    (Q : Ideal (𝓞 (K.val ⊔ E.val : Subfield))) [Q.IsPrime] :
    let M : Subfield := K.val ⊔ E.val
    let _ : Algebra K.val M := (IntermediateField.inclusion (le_sup_left : K.val ≤ M)).toRingHom.toAlgebra
    let _ : Algebra E.val M := (IntermediateField.inclusion (le_sup_right : E.val ≤ M)).toRingHom.toAlgebra
    Algebra.IsUnramifiedAt ℤ (Q.under (𝓞 E.val)) →
    Algebra.IsUnramifiedAt (𝓞 K.val) Q := by
  dsimp only
  intro hunrE
  let M : Subfield := K.val ⊔ E.val
  let _ : Algebra K.val M := (IntermediateField.inclusion (le_sup_left : K.val ≤ M)).toRingHom.toAlgebra
  let _ : Algebra E.val M := (IntermediateField.inclusion (le_sup_right : E.val ≤ M)).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ K.val M := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower ℚ E.val M := IsScalarTower.of_algebraMap_eq' rfl
  have _ : FiniteDimensional ℚ K.val := K.property
  have _ : FiniteDimensional ℚ E.val := E.property
  have _ : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup K.val E.val
  have _ : NumberField M := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have _ : IsGalois ℚ M := instIsGaloisSup K.val E.val
  have _ : IsGalois K.val M := IsGalois.tower_top_of_isGalois ℚ K.val M
  have _ : IsScalarTower ℤ (𝓞 E.val) (𝓞 M) := IsScalarTower.of_algebraMap_eq' (by ext x; simp)
  by_cases hQbot : Q = ⊥
  · subst hQbot; exact Algebra.isUnramifiedAt_bot
  let PK : Ideal (𝓞 K.val) := Q.under (𝓞 K.val)
  let PE : Ideal (𝓞 E.val) := Q.under (𝓞 E.val)
  have _ : PK.IsPrime := Ideal.IsPrime.under (𝓞 K.val) Q
  have _ : PE.IsPrime := Ideal.IsPrime.under (𝓞 E.val) Q
  have _ : Q.LiesOver PK := ⟨rfl⟩
  have _ : Q.LiesOver PE := ⟨rfl⟩
  rw [← Ideal.ramificationIdx_eq_one_iff]
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx PK Q (M ≃ₐ[K.val] M),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := (M ≃ₐ[K.val] M)) PK Q]
  have hiner_bot : Q.inertia (M ≃ₐ[K.val] M) = ⊥ := by
    rw [eq_bot_iff]
    intro σ hσ
    rw [Subgroup.mem_bot]
    let σE : E.val ≃ₐ[ℚ] E.val := AlgEquiv.restrictNormalHom E.val (σ.restrictScalars ℚ)
    have hσE_iner : σE ∈ PE.inertia (E.val ≃ₐ[ℚ] E.val) := by
      rw [AddSubgroup.mem_inertia]
      intro y
      have hmem := (AddSubgroup.mem_inertia.mp hσ) (algebraMap (𝓞 E.val) (𝓞 M) y)
      have heq : algebraMap (𝓞 E.val) (𝓞 M) (σE • y - y) =
          σ • (algebraMap (𝓞 E.val) (𝓞 M) y) - algebraMap (𝓞 E.val) (𝓞 M) y := by
        apply NumberField.RingOfIntegers.ext
        change algebraMap E.val M (σE (y : E.val) - (y : E.val)) =
          σ (algebraMap E.val M (y : E.val)) - algebraMap E.val M (y : E.val)
        rw [map_sub]
        congr 1
        exact AlgEquiv.restrictNormal_commutes (σ.restrictScalars ℚ) E.val (y : E.val)
      change algebraMap (𝓞 E.val) (𝓞 M) (σE • y - y) ∈ Q
      rw [heq]
      exact hmem
    let pZ : Ideal ℤ := PE.under ℤ
    have _ : pZ.IsPrime := Ideal.IsPrime.under ℤ PE
    have _ : PE.LiesOver pZ := ⟨rfl⟩
    have _ : Algebra.IsUnramifiedAt ℤ PE := hunrE
    have hPE_one : PE.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one PE ℤ
    have hcardE : Nat.card (PE.inertia (E.val ≃ₐ[ℚ] E.val)) = 1 := by
      rw [Ideal.card_inertia_eq_ramificationIdxIn pZ PE,
        Ideal.ramificationIdxIn_eq_ramificationIdx pZ PE (E.val ≃ₐ[ℚ] E.val), hPE_one]
    have hσE_one : σE = 1 := by
      have hsub : Subsingleton (PE.inertia (E.val ≃ₐ[ℚ] E.val)) :=
        (Nat.card_eq_one_iff_unique.mp hcardE).1
      exact congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨σE, hσE_iner⟩ 1)
    have hE_fix : ∀ y : E.val, (σ.restrictScalars ℚ).toAlgHom ⟨y.1, (le_sup_right : E.val ≤ M) y.2⟩ =
        (AlgHom.id ℚ M) ⟨y.1, (le_sup_right : E.val ≤ M) y.2⟩ := by
      intro y
      change (σ.restrictScalars ℚ) (algebraMap E.val M y) = algebraMap E.val M y
      rw [← AlgEquiv.restrictNormal_commutes (σ.restrictScalars ℚ) E.val y]
      change algebraMap E.val M (σE y) = algebraMap E.val M y
      rw [hσE_one]; rfl
    have hK_fix : ∀ x : K.val, (σ.restrictScalars ℚ).toAlgHom ⟨x.1, (le_sup_left : K.val ≤ M) x.2⟩ =
        (AlgHom.id ℚ M) ⟨x.1, (le_sup_left : K.val ≤ M) x.2⟩ := by
      intro x
      change σ (algebraMap K.val M x) = algebraMap K.val M x
      exact σ.commutes x
    have heq := algHom_eq_of_le_equalizer
      (sup_le (le_equalizer_of_forall (le_sup_left : K.val ≤ M) hK_fix)
        (le_equalizer_of_forall (le_sup_right : E.val ≤ M) hE_fix))
    exact AlgEquiv.ext fun x => congrArg (fun f => f x) heq
  rw [hiner_bot, Nat.card_eq_one_iff_unique]
  exact ⟨inferInstance, ⟨1⟩⟩

private lemma isUnramifiedAt_of_eq_left (K : NumberSubfield) (M : Subfield)
    [IsGalois ℚ K.val] [FiniteDimensional ℚ M] [IsGalois ℚ M]
    (hMK : M = K.val) (Q : Ideal (𝓞 M)) [Q.IsPrime] (hKM : K.val ≤ M) :
    let _ : Algebra K.val M := (IntermediateField.inclusion hKM).toRingHom.toAlgebra
    Algebra.IsUnramifiedAt (𝓞 K.val) Q := by
  dsimp only
  let _ : Algebra K.val M := (IntermediateField.inclusion hKM).toRingHom.toAlgebra
  have _ : FiniteDimensional ℚ K.val := K.property
  have _ : NumberField M := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have _ : IsScalarTower ℚ K.val M := IsScalarTower.of_algebraMap_eq' rfl
  have _ : Module.Free K.val M := Module.Free.of_divisionRing K.val M
  have _ : FiniteDimensional K.val M := FiniteDimensional.right ℚ K.val M
  have hfin1 : Module.finrank K.val M = 1 := by
    have hbij : Function.Bijective (algebraMap K.val M) :=
      ⟨(algebraMap K.val M).injective, fun ⟨x, hx⟩ => ⟨⟨x, hMK ▸ hx⟩, rfl⟩⟩
    exact Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr hbij
  have _ : IsGalois K.val M := IsGalois.tower_top_of_isGalois ℚ K.val M
  by_cases hQbot : Q = ⊥
  · subst hQbot; exact Algebra.isUnramifiedAt_bot
  let PK : Ideal (𝓞 K.val) := Q.under (𝓞 K.val)
  have _ : PK.IsPrime := Ideal.IsPrime.under (𝓞 K.val) Q
  have _ : Q.LiesOver PK := ⟨rfl⟩
  have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    PK (𝓞 M) (M ≃ₐ[K.val] M)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx PK Q (M ≃ₐ[K.val] M),
    IsGalois.card_aut_eq_finrank K.val M, hfin1] at hfund
  have hdvd1 : Q.ramificationIdx (𝓞 K.val) ∣ 1 :=
    ⟨(PK.primesOver (𝓞 M)).ncard * PK.inertiaDegIn (𝓞 M), by linarith [hfund]⟩
  exact Ideal.ramificationIdx_eq_one_iff.mp (Nat.eq_one_of_dvd_one hdvd1)

private lemma isUnramifiedAt_of_eq_sup (K E' : NumberSubfield) (M : Subfield)
    [IsGalois ℚ K.val] [IsGalois ℚ E'.val]
    (hM : M = K.val ⊔ E'.val)
    (Q : Ideal (𝓞 M)) [Q.IsPrime]
    (hKM : K.val ≤ M) :
    let _ : Algebra K.val M := (IntermediateField.inclusion hKM).toRingHom.toAlgebra
    (∀ (hE'M : E'.val ≤ M),
      let _ : Algebra E'.val M := (IntermediateField.inclusion hE'M).toRingHom.toAlgebra
      Algebra.IsUnramifiedAt ℤ (Q.under (𝓞 E'.val))) →
    Algebra.IsUnramifiedAt (𝓞 K.val) Q := by
  dsimp only
  subst hM
  intro hunr
  exact isUnramifiedAt_sup_of_isUnramifiedAt K E' Q (hunr le_sup_right)

private lemma quad_sup_eq_of_mul {d d1 d2 : ℤ} (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) (hmul : d = d1 * d2) :
    (quadSubfield d ⊔ quadSubfield d1 : Subfield) = quadSubfield d ⊔ quadSubfield d2 := by
  have hmem2 : sqrtInt d2 ∈ (quadSubfield d ⊔ quadSubfield d1 : Subfield) := by
    let w := sqrtInt d / sqrtInt d1
    have hw_mem : w ∈ (quadSubfield d ⊔ quadSubfield d1 : Subfield) :=
      (quadSubfield d ⊔ quadSubfield d1 : Subfield).div_mem
        ((le_sup_left : quadSubfield d ≤ _) (IntermediateField.mem_adjoin_simple_self ℚ (sqrtInt d)))
        ((le_sup_right : quadSubfield d1 ≤ _) (IntermediateField.mem_adjoin_simple_self ℚ (sqrtInt d1)))
    have hw_sq : w ^ 2 = (d2 : AlgebraicClosure ℚ) := by
      simp only [w, div_pow, sqrtInt_sq]
      rw [hmul, Int.cast_mul, mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr h1)]
    have hfac : (w - sqrtInt d2) * (w + sqrtInt d2) = 0 := by
      ring_nf; rw [hw_sq, sqrtInt_sq, sub_self]
    rcases mul_eq_zero.mp hfac with ha | hb
    · exact (sub_eq_zero.mp ha) ▸ hw_mem
    · exact (eq_neg_of_add_eq_zero_right hb) ▸
        (quadSubfield d ⊔ quadSubfield d1 : Subfield).neg_mem hw_mem
  have hmem1 : sqrtInt d1 ∈ (quadSubfield d ⊔ quadSubfield d2 : Subfield) := by
    let w := sqrtInt d / sqrtInt d2
    have hw_mem : w ∈ (quadSubfield d ⊔ quadSubfield d2 : Subfield) :=
      (quadSubfield d ⊔ quadSubfield d2 : Subfield).div_mem
        ((le_sup_left : quadSubfield d ≤ _) (IntermediateField.mem_adjoin_simple_self ℚ (sqrtInt d)))
        ((le_sup_right : quadSubfield d2 ≤ _) (IntermediateField.mem_adjoin_simple_self ℚ (sqrtInt d2)))
    have hw_sq : w ^ 2 = (d1 : AlgebraicClosure ℚ) := by
      simp only [w, div_pow, sqrtInt_sq]
      rw [hmul, Int.cast_mul, mul_div_cancel_right₀ _ (Int.cast_ne_zero.mpr h2)]
    have hfac : (w - sqrtInt d1) * (w + sqrtInt d1) = 0 := by
      ring_nf; rw [hw_sq, sqrtInt_sq, sub_self]
    rcases mul_eq_zero.mp hfac with ha | hb
    · exact (sub_eq_zero.mp ha) ▸ hw_mem
    · exact (eq_neg_of_add_eq_zero_right hb) ▸
        (quadSubfield d ⊔ quadSubfield d2 : Subfield).neg_mem hw_mem
  exact le_antisymm
    (sup_le le_sup_left (IntermediateField.adjoin_simple_le_iff.mpr hmem1))
    (sup_le le_sup_left (IntermediateField.adjoin_simple_le_iff.mpr hmem2))

private lemma unramified_quad_prime_step {d : ℤ} (hd : Squarefree d)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpd : p ∣ d.natAbs) :
    let K := quadNumberSubfield d
    let E := quadNumberSubfield (signedPrime p)
    let M : Subfield := K.val ⊔ E.val
    let _ : Algebra K.val M := (IntermediateField.inclusion (le_sup_left : K.val ≤ M)).toRingHom.toAlgebra
    Algebra.Unramified (𝓞 K.val) (𝓞 M) := by
  dsimp only
  let K := quadNumberSubfield d
  let E := quadNumberSubfield (signedPrime p)
  let M : Subfield := K.val ⊔ E.val
  have _ : FiniteDimensional ℚ K.val := K.property
  have _ : FiniteDimensional ℚ E.val := E.property
  have _ : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup K.val E.val
  have _ : NumberField M := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have _ : IsGalois ℚ K.val := isGalois_quadSubfield d
  have _ : IsGalois ℚ E.val := isGalois_quadSubfield (signedPrime p)
  have _ : IsGalois ℚ M := instIsGaloisSup K.val E.val
  let _ : Algebra K.val M := (IntermediateField.inclusion (le_sup_left : K.val ≤ M)).toRingHom.toAlgebra
  let _ : Algebra E.val M := (IntermediateField.inclusion (le_sup_right : E.val ≤ M)).toRingHom.toAlgebra
  rw [Algebra.unramified_iff_forall]
  intro ⟨Q, hQ_prime⟩
  by_cases hQbot : Q = ⊥
  · subst hQbot; exact Algebra.isUnramifiedAt_bot
  let qZ : Ideal ℤ := Q.under ℤ
  have _ : qZ.IsPrime := Ideal.IsPrime.under ℤ Q
  have hqZ_ne : qZ ≠ ⊥ := Ideal.under_ne_bot ℤ hQbot
  obtain ⟨q, hq_gen⟩ := IsPrincipalIdealRing.principal qZ
  change qZ = Ideal.span {q} at hq_gen
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, Ideal.span_singleton_zero] at hq_gen; exact hqZ_ne hq_gen
  have hq_prime_int : Prime q := by
    rw [← Ideal.span_singleton_prime hq0, ← hq_gen]; infer_instance
  let qN : ℕ := q.natAbs
  have hqN_prime : qN.Prime := Int.prime_iff_natAbs_prime.mp hq_prime_int
  have hq_mem_Q : (q : 𝓞 M) ∈ Q := by
    have : q ∈ qZ := by rw [hq_gen]; exact Ideal.mem_span_singleton_self q
    simpa [qZ, Ideal.under] using this
  by_cases hqp : qN = p
  · have hp_dvd_d : signedPrime p ∣ d := by
      rw [← Int.natAbs_dvd_natAbs, signedPrime_natAbs]; exact hpd
    obtain ⟨d', hd'⟩ := hp_dvd_d
    have hd'_sq : Squarefree d' := Squarefree.of_mul_right (hd' ▸ hd)
    have hpd' : ¬ p ∣ d'.natAbs := by
      intro h
      have h1 : (p : ℤ) * (p : ℤ) ∣ d := by
        rw [hd']
        have hsp : (p : ℤ) ∣ signedPrime p := by
          rw [← Int.natAbs_dvd_natAbs, signedPrime_natAbs]; simp
        exact mul_dvd_mul hsp (Int.natCast_dvd.mpr h)
      exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (hd (p : ℤ) h1)
    by_cases hd'1 : d' = 1
    · have hMK : M = K.val := by
        have hKE : E.val = K.val := by
          show quadSubfield (signedPrime p) = quadSubfield d
          rw [hd', hd'1, mul_one]
        simp [M, hKE]
      exact isUnramifiedAt_of_eq_left K M hMK Q le_sup_left
    · let E' := quadNumberSubfield d'
      have _ : IsGalois ℚ E'.val := isGalois_quadSubfield d'
      have hM_eq : M = K.val ⊔ E'.val :=
        quad_sup_eq_of_mul (signedPrime_squarefree hp).ne_zero hd'_sq.ne_zero hd'
      have hq_ndvd : ¬ q ∣ NumberField.discr E'.val := by
        intro hdvd
        have hdvd4 := hdvd.trans (discr_quadSubfield_dvd_four_mul hd'_sq hd'1)
        have hnat : qN ∣ 4 * d'.natAbs := by
          rw [← Int.natAbs_dvd_natAbs] at hdvd4
          simpa [qN, Int.natAbs_mul] using hdvd4
        rw [hqp] at hnat
        rcases hp.dvd_mul.mp hnat with hp4 | hpd'_dvd
        · have : p ∣ 2 * 2 := hp4
          rcases hp.dvd_mul.mp this with hp2' | hp2' <;>
            exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p hp2').resolve_left hp.ne_one)
        · exact hpd' hpd'_dvd
      refine isUnramifiedAt_of_eq_sup K E' M hM_eq Q le_sup_left fun hE'M => ?_
      let _ : Algebra E'.val M := (IntermediateField.inclusion hE'M).toRingHom.toAlgebra
      have hq_mem_PE' : (q : 𝓞 E'.val) ∈ Q.under (𝓞 E'.val) := by
        change algebraMap (𝓞 E'.val) (𝓞 M) (q : 𝓞 E'.val) ∈ Q
        rw [map_intCast]
        exact hq_mem_Q
      exact (NumberField.not_dvd_discr_iff_forall_mem E'.val (𝓞 E'.val) hq_prime_int).mp hq_ndvd
        (Q.under (𝓞 E'.val)) (Ideal.IsPrime.under (𝓞 E'.val) Q) hq_mem_PE'
  · have hq_ndvd : ¬ q ∣ NumberField.discr E.val := by
      intro hdvd
      rw [← Int.natAbs_dvd_natAbs] at hdvd
      change qN ∣ (NumberField.discr (quadSubfield (signedPrime p))).natAbs at hdvd
      rw [natAbs_discr_quadPrime hp hp2] at hdvd
      exact hqp ((hp.eq_one_or_self_of_dvd qN hdvd).resolve_left hqN_prime.ne_one)
    have hq_mem_PE : (q : 𝓞 E.val) ∈ Q.under (𝓞 E.val) := by
      change algebraMap (𝓞 E.val) (𝓞 M) (q : 𝓞 E.val) ∈ Q
      rw [map_intCast]
      exact hq_mem_Q
    have hunrE : Algebra.IsUnramifiedAt ℤ (Q.under (𝓞 E.val)) :=
      (NumberField.not_dvd_discr_iff_forall_mem E.val (𝓞 E.val) hq_prime_int).mp hq_ndvd
        (Q.under (𝓞 E.val)) (Ideal.IsPrime.under (𝓞 E.val) Q) hq_mem_PE
    exact isUnramifiedAt_sup_of_isUnramifiedAt K E Q hunrE

private lemma unramified_sup_of_unramified_pair (K A B : NumberSubfield)
    [IsGalois ℚ K.val] [IsGalois ℚ A.val] [IsGalois ℚ B.val] :
    let _ : Algebra K.val (K.val ⊔ A.val : Subfield) :=
      (IntermediateField.inclusion (le_sup_left : K.val ≤ K.val ⊔ A.val)).toRingHom.toAlgebra
    let _ : Algebra K.val (K.val ⊔ B.val : Subfield) :=
      (IntermediateField.inclusion (le_sup_left : K.val ≤ K.val ⊔ B.val)).toRingHom.toAlgebra
    let _ : Algebra K.val (K.val ⊔ (A.val ⊔ B.val) : Subfield) :=
      (IntermediateField.inclusion (le_sup_left : K.val ≤ K.val ⊔ (A.val ⊔ B.val))).toRingHom.toAlgebra
    Algebra.Unramified (𝓞 K.val) (𝓞 (K.val ⊔ A.val : Subfield)) →
    Algebra.Unramified (𝓞 K.val) (𝓞 (K.val ⊔ B.val : Subfield)) →
    Algebra.Unramified (𝓞 K.val) (𝓞 (K.val ⊔ (A.val ⊔ B.val) : Subfield)) := by
  dsimp only
  intro hunrA hunrB
  let M1 : Subfield := K.val ⊔ A.val
  let M2 : Subfield := K.val ⊔ B.val
  let L : Subfield := K.val ⊔ (A.val ⊔ B.val)
  have h1L : M1 ≤ L := sup_le le_sup_left (le_sup_left.trans le_sup_right)
  have h2L : M2 ≤ L := sup_le le_sup_left (le_sup_right.trans le_sup_right)
  let _ : Algebra K.val M1 := (IntermediateField.inclusion (le_sup_left : K.val ≤ M1)).toRingHom.toAlgebra
  let _ : Algebra K.val M2 := (IntermediateField.inclusion (le_sup_left : K.val ≤ M2)).toRingHom.toAlgebra
  let _ : Algebra K.val L := (IntermediateField.inclusion (le_sup_left : K.val ≤ L)).toRingHom.toAlgebra
  let _ : Algebra M1 L := (IntermediateField.inclusion h1L).toRingHom.toAlgebra
  let _ : Algebra M2 L := (IntermediateField.inclusion h2L).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ K.val M1 := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower ℚ K.val M2 := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower ℚ K.val L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower K.val M1 L := IsScalarTower.of_algebraMap_eq' (by ext ⟨x, hx⟩; rfl)
  have _ : IsScalarTower K.val M2 L := IsScalarTower.of_algebraMap_eq' (by ext ⟨x, hx⟩; rfl)
  have _ : FiniteDimensional ℚ K.val := K.property
  have _ : FiniteDimensional ℚ A.val := A.property
  have _ : FiniteDimensional ℚ B.val := B.property
  have _ : FiniteDimensional ℚ (A.val ⊔ B.val : Subfield) :=
    IntermediateField.finiteDimensional_sup A.val B.val
  have _ : FiniteDimensional ℚ M1 := IntermediateField.finiteDimensional_sup K.val A.val
  have _ : FiniteDimensional ℚ M2 := IntermediateField.finiteDimensional_sup K.val B.val
  have _ : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup K.val (A.val ⊔ B.val)
  have _ : NumberField M1 := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have _ : NumberField M2 := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have _ : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have _ : IsGalois ℚ (A.val ⊔ B.val : Subfield) := instIsGaloisSup A.val B.val
  have _ : IsGalois ℚ M1 := instIsGaloisSup K.val A.val
  have _ : IsGalois ℚ M2 := instIsGaloisSup K.val B.val
  have _ : IsGalois ℚ L := instIsGaloisSup K.val (A.val ⊔ B.val)
  have _ : IsGalois K.val M1 := IsGalois.tower_top_of_isGalois ℚ K.val M1
  have _ : IsGalois K.val M2 := IsGalois.tower_top_of_isGalois ℚ K.val M2
  have _ : IsGalois K.val L := IsGalois.tower_top_of_isGalois ℚ K.val L
  rw [Algebra.unramified_iff_forall]
  intro ⟨Q, hQ_prime⟩
  by_cases hQbot : Q = ⊥
  · subst hQbot; exact Algebra.isUnramifiedAt_bot
  let PK : Ideal (𝓞 K.val) := Q.under (𝓞 K.val)
  have _ : PK.IsPrime := Ideal.IsPrime.under (𝓞 K.val) Q
  have _ : Q.LiesOver PK := ⟨rfl⟩
  rw [← Ideal.ramificationIdx_eq_one_iff]
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx PK Q (L ≃ₐ[K.val] L),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := (L ≃ₐ[K.val] L)) PK Q]
  have hiner_bot : Q.inertia (L ≃ₐ[K.val] L) = ⊥ := by
    rw [eq_bot_iff]
    intro σ hσ
    rw [Subgroup.mem_bot]
    have hfix1 : ∀ x : M1, (σ.restrictScalars ℚ).toAlgHom ⟨x.1, h1L x.2⟩ =
        (AlgHom.id ℚ L) ⟨x.1, h1L x.2⟩ := by
      let σ1 : M1 ≃ₐ[K.val] M1 := AlgEquiv.restrictNormalHom M1 σ
      let Q1 : Ideal (𝓞 M1) := Q.under (𝓞 M1)
      have _ : Q1.IsPrime := Ideal.IsPrime.under (𝓞 M1) Q
      have _ : Q1.LiesOver PK := ⟨by
        ext x
        change algebraMap (𝓞 K.val) (𝓞 L) x ∈ Q ↔
          algebraMap (𝓞 M1) (𝓞 L) (algebraMap (𝓞 K.val) (𝓞 M1) x) ∈ Q
        have hcomp : algebraMap (𝓞 M1) (𝓞 L) (algebraMap (𝓞 K.val) (𝓞 M1) x) =
            algebraMap (𝓞 K.val) (𝓞 L) x := NumberField.RingOfIntegers.ext rfl
        rw [hcomp]⟩
      have hσ1_iner : σ1 ∈ Q1.inertia (M1 ≃ₐ[K.val] M1) := by
        rw [AddSubgroup.mem_inertia]
        intro y
        have hmem := (AddSubgroup.mem_inertia.mp hσ) (algebraMap (𝓞 M1) (𝓞 L) y)
        have heq : algebraMap (𝓞 M1) (𝓞 L) (σ1 • y - y) =
            σ • (algebraMap (𝓞 M1) (𝓞 L) y) - algebraMap (𝓞 M1) (𝓞 L) y := by
          apply NumberField.RingOfIntegers.ext
          change algebraMap M1 L (σ1 (y : M1) - (y : M1)) =
            σ (algebraMap M1 L (y : M1)) - algebraMap M1 L (y : M1)
          rw [map_sub]
          congr 1
          exact AlgEquiv.restrictNormal_commutes σ M1 (y : M1)
        change algebraMap (𝓞 M1) (𝓞 L) (σ1 • y - y) ∈ Q
        rw [heq]
        exact hmem
      have _ : Algebra.IsUnramifiedAt (𝓞 K.val) Q1 :=
        (Algebra.unramified_iff_forall.mp hunrA) ⟨Q1, inferInstance⟩
      have hcard1 : Nat.card (Q1.inertia (M1 ≃ₐ[K.val] M1)) = 1 := by
        rw [Ideal.card_inertia_eq_ramificationIdxIn PK Q1,
          Ideal.ramificationIdxIn_eq_ramificationIdx PK Q1 (M1 ≃ₐ[K.val] M1),
          Ideal.ramificationIdx_eq_one Q1 (𝓞 K.val)]
      have hσ1_one : σ1 = 1 := by
        have hsub : Subsingleton (Q1.inertia (M1 ≃ₐ[K.val] M1)) :=
          (Nat.card_eq_one_iff_unique.mp hcard1).1
        exact congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨σ1, hσ1_iner⟩ 1)
      intro x
      change σ (algebraMap M1 L x) = algebraMap M1 L x
      rw [← AlgEquiv.restrictNormal_commutes σ M1 x]
      change algebraMap M1 L (σ1 x) = algebraMap M1 L x
      rw [hσ1_one]; rfl
    have hfix2 : ∀ x : M2, (σ.restrictScalars ℚ).toAlgHom ⟨x.1, h2L x.2⟩ =
        (AlgHom.id ℚ L) ⟨x.1, h2L x.2⟩ := by
      let σ2 : M2 ≃ₐ[K.val] M2 := AlgEquiv.restrictNormalHom M2 σ
      let Q2 : Ideal (𝓞 M2) := Q.under (𝓞 M2)
      have _ : Q2.IsPrime := Ideal.IsPrime.under (𝓞 M2) Q
      have _ : Q2.LiesOver PK := ⟨by
        ext x
        change algebraMap (𝓞 K.val) (𝓞 L) x ∈ Q ↔
          algebraMap (𝓞 M2) (𝓞 L) (algebraMap (𝓞 K.val) (𝓞 M2) x) ∈ Q
        have hcomp : algebraMap (𝓞 M2) (𝓞 L) (algebraMap (𝓞 K.val) (𝓞 M2) x) =
            algebraMap (𝓞 K.val) (𝓞 L) x := NumberField.RingOfIntegers.ext rfl
        rw [hcomp]⟩
      have hσ2_iner : σ2 ∈ Q2.inertia (M2 ≃ₐ[K.val] M2) := by
        rw [AddSubgroup.mem_inertia]
        intro y
        have hmem := (AddSubgroup.mem_inertia.mp hσ) (algebraMap (𝓞 M2) (𝓞 L) y)
        have heq : algebraMap (𝓞 M2) (𝓞 L) (σ2 • y - y) =
            σ • (algebraMap (𝓞 M2) (𝓞 L) y) - algebraMap (𝓞 M2) (𝓞 L) y := by
          apply NumberField.RingOfIntegers.ext
          change algebraMap M2 L (σ2 (y : M2) - (y : M2)) =
            σ (algebraMap M2 L (y : M2)) - algebraMap M2 L (y : M2)
          rw [map_sub]
          congr 1
          exact AlgEquiv.restrictNormal_commutes σ M2 (y : M2)
        change algebraMap (𝓞 M2) (𝓞 L) (σ2 • y - y) ∈ Q
        rw [heq]
        exact hmem
      have _ : Algebra.IsUnramifiedAt (𝓞 K.val) Q2 :=
        (Algebra.unramified_iff_forall.mp hunrB) ⟨Q2, inferInstance⟩
      have hcard2 : Nat.card (Q2.inertia (M2 ≃ₐ[K.val] M2)) = 1 := by
        rw [Ideal.card_inertia_eq_ramificationIdxIn PK Q2,
          Ideal.ramificationIdxIn_eq_ramificationIdx PK Q2 (M2 ≃ₐ[K.val] M2),
          Ideal.ramificationIdx_eq_one Q2 (𝓞 K.val)]
      have hσ2_one : σ2 = 1 := by
        have hsub : Subsingleton (Q2.inertia (M2 ≃ₐ[K.val] M2)) :=
          (Nat.card_eq_one_iff_unique.mp hcard2).1
        exact congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨σ2, hσ2_iner⟩ 1)
      intro x
      change σ (algebraMap M2 L x) = algebraMap M2 L x
      rw [← AlgEquiv.restrictNormal_commutes σ M2 x]
      change algebraMap M2 L (σ2 x) = algebraMap M2 L x
      rw [hσ2_one]; rfl
    have hL_le : L ≤ equalizerSubfield (σ.restrictScalars ℚ).toAlgHom (AlgHom.id ℚ L) := by
      have hM1 : M1 ≤ equalizerSubfield (σ.restrictScalars ℚ).toAlgHom (AlgHom.id ℚ L) :=
        le_equalizer_of_forall h1L hfix1
      have hM2 : M2 ≤ equalizerSubfield (σ.restrictScalars ℚ).toAlgHom (AlgHom.id ℚ L) :=
        le_equalizer_of_forall h2L hfix2
      have hL_le_M : L ≤ M1 ⊔ M2 :=
        sup_le (le_sup_left.trans le_sup_left)
          (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
      exact hL_le_M.trans (sup_le hM1 hM2)
    exact AlgEquiv.ext fun x => congrArg (fun f => f x) (algHom_eq_of_le_equalizer hL_le)
  rw [hiner_bot, Nat.card_eq_one_iff_unique]
  exact ⟨inferInstance, ⟨1⟩⟩

private lemma isAbelianGalois_sup (A B : Subfield) [IsAbelianGalois ℚ A] [IsAbelianGalois ℚ B] :
    IsAbelianGalois ℚ (A ⊔ B : Subfield) := by
  let L : Subfield := A ⊔ B
  let _ : Algebra A L := (IntermediateField.inclusion (le_sup_left : A ≤ L)).toRingHom.toAlgebra
  let _ : Algebra B L := (IntermediateField.inclusion (le_sup_right : B ≤ L)).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ A L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower ℚ B L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsGalois ℚ L := instIsGaloisSup A B
  have _ : IsMulCommutative (A ≃ₐ[ℚ] A) := inferInstance
  have _ : IsMulCommutative (B ≃ₐ[ℚ] B) := inferInstance
  refine { is_comm := ⟨fun σ τ => ?_⟩ }
  have hA : ∀ x : A, (σ * τ).toAlgHom ⟨x.1, (le_sup_left : A ≤ L) x.2⟩ =
      (τ * σ).toAlgHom ⟨x.1, (le_sup_left : A ≤ L) x.2⟩ := by
    intro x
    change (σ * τ) (algebraMap A L x) = (τ * σ) (algebraMap A L x)
    rw [← AlgEquiv.restrictNormal_commutes (σ * τ) A x,
      ← AlgEquiv.restrictNormal_commutes (τ * σ) A x]
    congr 1
    have hmul : AlgEquiv.restrictNormalHom A (σ * τ) = AlgEquiv.restrictNormalHom A (τ * σ) := by
      rw [map_mul, map_mul, IsMulCommutative.is_comm.comm]
    exact congrArg (fun f => f x) hmul
  have hB : ∀ x : B, (σ * τ).toAlgHom ⟨x.1, (le_sup_right : B ≤ L) x.2⟩ =
      (τ * σ).toAlgHom ⟨x.1, (le_sup_right : B ≤ L) x.2⟩ := by
    intro x
    change (σ * τ) (algebraMap B L x) = (τ * σ) (algebraMap B L x)
    rw [← AlgEquiv.restrictNormal_commutes (σ * τ) B x,
      ← AlgEquiv.restrictNormal_commutes (τ * σ) B x]
    congr 1
    have hmul : AlgEquiv.restrictNormalHom B (σ * τ) = AlgEquiv.restrictNormalHom B (τ * σ) := by
      rw [map_mul, map_mul, IsMulCommutative.is_comm.comm]
    exact congrArg (fun f => f x) hmul
  have heq := algHom_eq_of_le_equalizer
    (sup_le (le_equalizer_of_forall (le_sup_left : A ≤ L) hA)
      (le_equalizer_of_forall (le_sup_right : B ≤ L) hB))
  exact AlgEquiv.ext fun x => congrArg (fun f => f x) heq

private lemma finrank_and_discr_sup_of_isCoprime (A B : NumberSubfield)
    [IsGalois ℚ A.val] [IsGalois ℚ B.val]
    (hcop : IsCoprime (NumberField.discr A.val) (NumberField.discr B.val)) :
    let _ : FiniteDimensional ℚ (A.val ⊔ B.val : Subfield) :=
      IntermediateField.finiteDimensional_sup A.val B.val
    let _ : NumberField (A.val ⊔ B.val : Subfield) :=
      { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
    Module.finrank ℚ (A.val ⊔ B.val : Subfield) =
        Module.finrank ℚ A.val * Module.finrank ℚ B.val ∧
    (NumberField.discr (A.val ⊔ B.val : Subfield)).natAbs =
        (NumberField.discr A.val).natAbs ^ Module.finrank ℚ B.val *
          (NumberField.discr B.val).natAbs ^ Module.finrank ℚ A.val := by
  dsimp only
  let L : Subfield := A.val ⊔ B.val
  have _ : FiniteDimensional ℚ A.val := A.property
  have _ : FiniteDimensional ℚ B.val := B.property
  have _ : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup A.val B.val
  have _ : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let K1 : IntermediateField ℚ L := (IntermediateField.inclusion (le_sup_left : A.val ≤ L)).fieldRange
  let K2 : IntermediateField ℚ L := (IntermediateField.inclusion (le_sup_right : B.val ≤ L)).fieldRange
  let e1 : A.val ≃ₐ[ℚ] K1 := (IntermediateField.inclusion (le_sup_left : A.val ≤ L)).equivFieldRange
  let e2 : B.val ≃ₐ[ℚ] K2 := (IntermediateField.inclusion (le_sup_right : B.val ≤ L)).equivFieldRange
  have _ : FiniteDimensional ℚ K1 := inferInstance
  have _ : FiniteDimensional ℚ K2 := inferInstance
  have _ : NumberField K1 := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have _ : NumberField K2 := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have _ : IsGalois ℚ K1 := IsGalois.of_algEquiv e1
  have hd1 : NumberField.discr K1 = NumberField.discr A.val :=
    (NumberField.discr_eq_discr_of_algEquiv A.val e1).symm
  have hd2 : NumberField.discr K2 = NumberField.discr B.val :=
    (NumberField.discr_eq_discr_of_algEquiv B.val e2).symm
  have hf1 : Module.finrank ℚ K1 = Module.finrank ℚ A.val := e1.toLinearEquiv.finrank_eq.symm
  have hf2 : Module.finrank ℚ K2 = Module.finrank ℚ B.val := e2.toLinearEquiv.finrank_eq.symm
  have hcopK : IsCoprime (NumberField.discr K1) (NumberField.discr K2) := by rwa [hd1, hd2]
  have hld : K1.LinearDisjoint K2 :=
    NumberField.linearDisjoint_of_isGalois_isCoprime_discr L K1 K2 hcopK
  have hsup : K1 ⊔ K2 = ⊤ := by
    let S : Subfield :=
      { carrier := {x | ∃ hx : x ∈ L, (⟨x, hx⟩ : L) ∈ K1 ⊔ K2}
        add_mem' := by
          rintro _ _ ⟨ha, h1⟩ ⟨hb, h2⟩
          exact ⟨L.add_mem ha hb, (K1 ⊔ K2).add_mem h1 h2⟩
        zero_mem' := ⟨L.zero_mem, (K1 ⊔ K2).zero_mem⟩
        mul_mem' := by
          rintro _ _ ⟨ha, h1⟩ ⟨hb, h2⟩
          exact ⟨L.mul_mem ha hb, (K1 ⊔ K2).mul_mem h1 h2⟩
        one_mem' := ⟨L.one_mem, (K1 ⊔ K2).one_mem⟩
        inv_mem' := by
          rintro _ ⟨ha, h1⟩
          exact ⟨L.inv_mem ha, (K1 ⊔ K2).inv_mem h1⟩
        algebraMap_mem' := fun q => ⟨L.algebraMap_mem q, (K1 ⊔ K2).algebraMap_mem q⟩ }
    have hA_le : A.val ≤ S := fun x hx =>
      ⟨(le_sup_left : A.val ≤ L) hx,
        (le_sup_left : K1 ≤ K1 ⊔ K2) (show (⟨x, _⟩ : L) ∈ K1 from ⟨⟨x, hx⟩, rfl⟩)⟩
    have hB_le : B.val ≤ S := fun x hx =>
      ⟨(le_sup_right : B.val ≤ L) hx,
        (le_sup_right : K2 ≤ K1 ⊔ K2) (show (⟨x, _⟩ : L) ∈ K2 from ⟨⟨x, hx⟩, rfl⟩)⟩
    have hL_le : L ≤ S := sup_le hA_le hB_le
    rw [eq_top_iff]
    intro ⟨x, hx⟩ _
    obtain ⟨_, hmem⟩ := hL_le hx
    exact hmem
  have hdiff := NumberField.isCoprime_differentIdeal_of_isCoprime_discr L hcopK
  have hdiscr := NumberField.natAbs_discr_eq_natAbs_discr_pow_mul_natAbs_discr_pow L K1 K2 hld hsup hdiff
  have hfin : Module.finrank ℚ L = Module.finrank ℚ A.val * Module.finrank ℚ B.val := by
    rw [← Module.finrank_mul_finrank ℚ K1 L, hld.finrank_left_eq_finrank hsup, hf1, hf2]
  refine ⟨hfin, ?_⟩
  rwa [hd1, hd2, hf1, hf2] at hdiscr

private lemma exists_unramified_abelian_compositum {d : ℤ} (hd : Squarefree d)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ∣ d.natAbs) :
    ∃ A : NumberSubfield,
      IsAbelianGalois ℚ A.val ∧
      Module.finrank ℚ A.val = 2 ^ S.card ∧
      (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr A.val → q ∈ S) ∧
      (let K := quadNumberSubfield d
       let L : Subfield := K.val ⊔ A.val
       let _ : Algebra K.val L :=
         (IntermediateField.inclusion (le_sup_left : K.val ≤ L)).toRingHom.toAlgebra
       Algebra.Unramified (𝓞 K.val) (𝓞 L)) := by
  classical
  induction S using Finset.induction with
  | empty =>
    have hbotG : IsGalois ℚ (⊥ : Subfield) :=
      IsGalois.of_algEquiv (IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ)).symm
    have hbotAb : IsAbelianGalois ℚ (⊥ : Subfield) := by
      have _ : IsGalois ℚ (⊥ : Subfield) := hbotG
      refine { is_comm := ⟨fun σ τ => AlgEquiv.ext fun ⟨x, hx⟩ => ?_⟩ }
      rw [IntermediateField.mem_bot] at hx
      obtain ⟨q, rfl⟩ := hx
      change (σ * τ) (algebraMap ℚ (⊥ : Subfield) q) = (τ * σ) (algebraMap ℚ (⊥ : Subfield) q)
      rw [AlgEquiv.commutes, AlgEquiv.commutes]
    refine ⟨⟨⊥, inferInstance⟩, hbotAb, by simp [IntermediateField.finrank_bot], ?_, ?_⟩
    · intro q hq hdvd
      have _ : NumberField (⊥ : Subfield) :=
        { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
      have hd1' : NumberField.discr (⊥ : Subfield) = 1 := by
        rw [NumberField.discr_eq_discr_of_algEquiv (⊥ : Subfield) (IntermediateField.botEquiv ℚ _)]
        exact NumberField.discr_rat
      change (q : ℤ) ∣ NumberField.discr (⊥ : Subfield) at hdvd
      rw [hd1'] at hdvd
      have hu : IsUnit (q : ℤ) := isUnit_of_dvd_one hdvd
      have : q = 1 := by
        have := Int.isUnit_iff_natAbs_eq.mp hu
        simpa using this
      exact False.elim (hq.ne_one this)
    · dsimp only
      let K := quadNumberSubfield d
      have _ : FiniteDimensional ℚ K.val := K.property
      have _ : IsGalois ℚ K.val := isGalois_quadSubfield d
      have _ : IsGalois ℚ (⊥ : Subfield) := hbotG
      let L : Subfield := K.val ⊔ ⊥
      have _ : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup K.val ⊥
      have _ : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
      have _ : IsGalois ℚ L := instIsGaloisSup K.val ⊥
      let _ : Algebra K.val L :=
        (IntermediateField.inclusion (le_sup_left : K.val ≤ L)).toRingHom.toAlgebra
      rw [Algebra.unramified_iff_forall]
      intro ⟨Q, _⟩
      exact isUnramifiedAt_of_eq_left K L (sup_bot_eq K.val) Q le_sup_left
  | @insert p s hp_not ih =>
    obtain ⟨hp, hp2, hpd⟩ := hS p (Finset.mem_insert_self p s)
    obtain ⟨A, hAbA, hfinA, hdiscrA, hunrA⟩ :=
      ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
    let E := quadNumberSubfield (signedPrime p)
    have _ : FiniteDimensional ℚ A.val := A.property
    have _ : FiniteDimensional ℚ E.val := E.property
    have _ : IsAbelianGalois ℚ A.val := hAbA
    have _ : IsAbelianGalois ℚ E.val :=
      isAbelianGalois_quadSubfield (signedPrime_squarefree hp) (signedPrime_ne_one hp)
    have hcop : IsCoprime (NumberField.discr A.val) (NumberField.discr E.val) := by
      have hEd : (NumberField.discr E.val).natAbs = p := natAbs_discr_quadPrime hp hp2
      have hp_ndvd : ¬ (p : ℤ) ∣ NumberField.discr A.val := fun h => hp_not (hdiscrA p hp h)
      have hcop_nat : Nat.Coprime (NumberField.discr A.val).natAbs (NumberField.discr E.val).natAbs := by
        rw [hEd]
        exact hp.coprime_iff_not_dvd.mpr (fun h => hp_ndvd (Int.natCast_dvd.mpr h)) |>.symm
      rwa [Int.isCoprime_iff_nat_coprime]
    obtain ⟨hfinAE, hdiscrAE⟩ := finrank_and_discr_sup_of_isCoprime A E hcop
    let AE : NumberSubfield := ⟨A.val ⊔ E.val, IntermediateField.finiteDimensional_sup A.val E.val⟩
    have _ : FiniteDimensional ℚ AE.val := AE.property
    have _ : NumberField AE.val := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
    refine ⟨AE, isAbelianGalois_sup A.val E.val, ?_, ?_, ?_⟩
    · have hfinE : Module.finrank ℚ E.val = 2 :=
        finrank_quadSubfield (signedPrime_squarefree hp) (signedPrime_ne_one hp)
      rw [hfinAE, hfinA, hfinE, Finset.card_insert_of_notMem hp_not, pow_succ]
    · intro q hq hqd
      have hq_nat : q ∣ (NumberField.discr AE.val).natAbs := Int.natCast_dvd.mp hqd
      rw [hdiscrAE] at hq_nat
      rcases hq.dvd_mul.mp hq_nat with h1 | h2
      · have hqA : q ∣ (NumberField.discr A.val).natAbs := hq.dvd_of_dvd_pow h1
        exact Finset.mem_insert_of_mem (hdiscrA q hq (Int.natCast_dvd.mpr hqA))
      · have hqE : q ∣ (NumberField.discr E.val).natAbs := hq.dvd_of_dvd_pow h2
        have hEd : (NumberField.discr E.val).natAbs = p := natAbs_discr_quadPrime hp hp2
        rw [hEd] at hqE
        have hqp : q = p := (hp.eq_one_or_self_of_dvd q hqE).resolve_left hq.ne_one
        exact hqp ▸ Finset.mem_insert_self p s
    · have _ : IsGalois ℚ (quadNumberSubfield d).val := isGalois_quadSubfield d
      have hunrE := unramified_quad_prime_step hd hp hp2 hpd
      exact unramified_sup_of_unramified_pair (quadNumberSubfield d) A E hunrA hunrE

private lemma odd_primeFactors_card_le_of_hasGenus {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1)
    {t : ℕ} (hgen : HasGenus (quadNumberSubfield d) t) :
    (d.natAbs.primeFactors.filter (· ≠ 2)).card ≤ Nat.log 2 t + 1 := by
  let S := d.natAbs.primeFactors.filter (· ≠ 2)
  change S.card ≤ Nat.log 2 t + 1
  have hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ∣ d.natAbs := by
    intro p hp
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
    exact ⟨hp.1.1, hp.2, hp.1.2.1⟩
  obtain ⟨A, hAbA, hfinA, _, hunr⟩ := exists_unramified_abelian_compositum hd S hS
  let K := quadNumberSubfield d
  let L : Subfield := K.val ⊔ A.val
  let _ : Algebra K.val L := (IntermediateField.inclusion (le_sup_left : K.val ≤ L)).toRingHom.toAlgebra
  let _ : Algebra A.val L := (IntermediateField.inclusion (le_sup_right : A.val ≤ L)).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ K.val L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower ℚ A.val L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : FiniteDimensional ℚ K.val := K.property
  have _ : FiniteDimensional ℚ A.val := A.property
  have _ : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup K.val A.val
  have _ : Module.Free A.val L := Module.Free.of_divisionRing A.val L
  have _ : FiniteDimensional A.val L := FiniteDimensional.right ℚ A.val L
  have hmem : Module.finrank K.val L ∈ genusDegrees K := ⟨A, hAbA, hunr, rfl⟩
  have hle_t : Module.finrank K.val L ≤ t := hgen.2 hmem
  have hfinL_ge : 2 ^ S.card ≤ Module.finrank ℚ L := by
    rw [← hfinA, ← Module.finrank_mul_finrank ℚ A.val L]
    have hpos : 0 < Module.finrank A.val L := Module.finrank_pos
    exact Nat.le_mul_of_pos_right _ hpos
  have hfinK : Module.finrank ℚ K.val = 2 := finrank_quadSubfield hd hd1
  have hfinL_eq : Module.finrank ℚ L = 2 * Module.finrank K.val L := by
    rw [← Module.finrank_mul_finrank ℚ K.val L, hfinK]
  by_cases hS0 : S.card = 0
  · omega
  · have hpow : 2 ^ (S.card - 1) ≤ t := by
      have : 2 * 2 ^ (S.card - 1) ≤ 2 * Module.finrank K.val L := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega), ← hfinL_eq]
        exact hfinL_ge
      omega
    have hlog : S.card - 1 ≤ Nat.log 2 t := Nat.le_log_of_pow_le (by norm_num) hpow
    omega

private lemma card_Icc_filter_dvd (Y k : ℕ) (hk : 0 < k) :
    ((Finset.Icc 1 Y).filter (k ∣ ·)).card = Y / k := by
  have hbij : (Finset.Icc 1 Y).filter (k ∣ ·) = (Finset.Icc 1 (Y / k)).image (k * ·) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hm1, hmY⟩, ⟨q, rfl⟩⟩
      refine ⟨q, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos q with rfl | hq0
        · simp at hm1
        · exact hq0
      · exact (Nat.le_div_iff_mul_le hk).mpr (by simpa [mul_comm] using hmY)
    · rintro ⟨q, ⟨hq1, hqY⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hk hq1, ?_⟩, ⟨q, rfl⟩⟩
      have := (Nat.le_div_iff_mul_le hk).mp hqY
      linarith
  rw [hbij, Finset.card_image_of_injective _ (mul_right_injective₀ hk.ne')]
  simp

private lemma sum_inv_sq_le_three_quarters (Y : ℕ) :
    ∑ k ∈ Finset.Icc 2 Y, (1 / ((k : ℝ) ^ 2)) ≤ 3 / 4 := by
  by_cases hY2 : Y < 2
  · have : Finset.Icc 2 Y = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; norm_num
  · by_cases hY3 : Y = 2
    · rw [hY3]; norm_num
    · have h3le : 3 ≤ Y := by omega
      have hsplit : Finset.Icc 2 Y = insert 2 (Finset.Icc 3 Y) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have htele : ∑ k ∈ Finset.Icc 3 Y, (1 / ((k : ℝ) ^ 2)) ≤
          ∑ k ∈ Finset.Icc 3 Y, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have hk0 : (0 : ℝ) < k := by linarith
        have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
        rw [div_sub_div _ _ hk1.ne' hk0.ne']
        have : (1 : ℝ) * k - (k - 1) * 1 = 1 := by ring
        rw [this]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have hsum_tele : ∑ k ∈ Finset.Icc 3 Y, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
          1 / 2 - 1 / (Y : ℝ) := by
        clear htele hsplit hY2 hY3
        induction Y, h3le using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          have hsub : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsub, Finset.sum_insert (by simp), ih]
          push_cast
          ring
      have hYpos : (0 : ℝ) ≤ 1 / (Y : ℝ) := by positivity
      linarith

private lemma card_squarefree_Icc_ge (Y : ℕ) :
    (Y : ℝ) / 4 - 1 ≤ (((Finset.Icc 2 Y).filter Squarefree).card : ℝ) := by
  by_cases hY2 : Y < 2
  · have : (Y : ℝ) ≤ 1 := by exact_mod_cast (show Y ≤ 1 by omega)
    have h0 : (0 : ℝ) ≤ (((Finset.Icc 2 Y).filter Squarefree).card : ℝ) := Nat.cast_nonneg _
    linarith
  · have hcov : (Finset.Icc 2 Y).filter (fun m => ¬ Squarefree m) ⊆
        (Finset.Icc 2 Y).biUnion (fun k => (Finset.Icc 1 Y).filter (k ^ 2 ∣ ·)) := by
      intro m hm
      rw [Finset.mem_filter] at hm
      obtain ⟨hmIcc, hnsq⟩ := hm
      rw [Finset.mem_Icc] at hmIcc
      rw [Finset.mem_biUnion]
      simp only [Squarefree, not_forall] at hnsq
      obtain ⟨k, hkm, hknu⟩ := hnsq
      have hk0 : k ≠ 0 := by
        intro h0; rw [h0, zero_mul, zero_dvd_iff] at hkm; omega
      have hk2 : 2 ≤ k := by
        have : k ≠ 1 := fun h1 => hknu (h1 ▸ isUnit_one)
        omega
      have hkY : k ≤ Y := by
        have hk2_le : k * k ≤ m := Nat.le_of_dvd (by omega) hkm
        nlinarith
      refine ⟨k, Finset.mem_Icc.mpr ⟨hk2, hkY⟩, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hmIcc.2⟩, ?_⟩⟩
      simpa [sq] using hkm
    have hcard_non : (((Finset.Icc 2 Y).filter (fun m => ¬ Squarefree m)).card : ℝ) ≤
        (3 / 4 : ℝ) * Y := by
      have h1 : ((Finset.Icc 2 Y).filter (fun m => ¬ Squarefree m)).card ≤
          ∑ k ∈ Finset.Icc 2 Y, ((Finset.Icc 1 Y).filter (k ^ 2 ∣ ·)).card :=
        (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      calc (((Finset.Icc 2 Y).filter (fun m => ¬ Squarefree m)).card : ℝ)
          ≤ ∑ k ∈ Finset.Icc 2 Y, (((Finset.Icc 1 Y).filter (k ^ 2 ∣ ·)).card : ℝ) := by
            exact_mod_cast h1
        _ = ∑ k ∈ Finset.Icc 2 Y, ((Y / k ^ 2 : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk0 : 0 < k ^ 2 := by
              have := (Finset.mem_Icc.mp hk).1; positivity
            rw [card_Icc_filter_dvd Y (k ^ 2) hk0]
        _ ≤ ∑ k ∈ Finset.Icc 2 Y, (Y : ℝ) / ((k : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact_mod_cast Nat.cast_div_le (m := Y) (n := k ^ 2)
        _ = (Y : ℝ) * ∑ k ∈ Finset.Icc 2 Y, (1 / ((k : ℝ) ^ 2)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ (Y : ℝ) * (3 / 4) := by
            exact mul_le_mul_of_nonneg_left (sum_inv_sq_le_three_quarters Y) (Nat.cast_nonneg Y)
        _ = (3 / 4 : ℝ) * Y := by ring
    have htot : ((Finset.Icc 2 Y).filter Squarefree).card +
        ((Finset.Icc 2 Y).filter (fun m => ¬ Squarefree m)).card = Y - 1 := by
      rw [Finset.card_filter_add_card_filter_not, Nat.card_Icc]
      omega
    have htotR : (((Finset.Icc 2 Y).filter Squarefree).card : ℝ) +
        (((Finset.Icc 2 Y).filter (fun m => ¬ Squarefree m)).card : ℝ) = (Y : ℝ) - 1 := by
      have h1Y : 1 ≤ Y := by omega
      have := congrArg (Nat.cast (R := ℝ)) htot
      simpa [Nat.cast_sub h1Y] using this
    linarith

private lemma finite_family_two {G : Type} [Group G] (X : ℝ) : (family G 2 X).Finite := by
  let B : ℤ := (Nat.floor X : ℤ)
  let T : Finset ℤ := Finset.Icc (-B) B
  refine (Set.Finite.image (fun d : ℤ => quadNumberSubfield d) T.finite_toSet).subset ?_
  intro K hK
  obtain ⟨hfin, _, _, hdiscr, _⟩ := hK
  obtain ⟨d, hd, hd1, hKd⟩ := exists_squarefree_eq_quadSubfield K hfin
  have hKeq : K = quadNumberSubfield d := Subtype.ext hKd
  refine ⟨d, ?_, hKeq.symm⟩
  rw [Finset.mem_coe, Finset.mem_Icc]
  have hd_le : (d.natAbs : ℝ) ≤ X := by
    have _ : FiniteDimensional ℚ (quadSubfield d) := finiteDimensional_quadSubfield d
    have h1 : d.natAbs ≤ (NumberField.discr (quadSubfield d)).natAbs :=
      natAbs_le_natAbs_discr_quadSubfield hd
    have h2 : (NumberField.discr (quadSubfield d)).natAbs = (NumberField.discr K.val).natAbs := by
      have heq : (quadSubfield d) ≃ₐ[ℚ] K.val :=
        { toFun := fun ⟨x, hx⟩ => ⟨x, hKd ▸ hx⟩
          invFun := fun ⟨x, hx⟩ => ⟨x, hKd.symm ▸ hx⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl
          map_add' := fun _ _ => rfl
          commutes' := fun _ => rfl }
      rw [NumberField.discr_eq_discr_of_algEquiv (quadSubfield d) heq]
    have h1' : (d.natAbs : ℝ) ≤ ((NumberField.discr K.val).natAbs : ℝ) := by
      exact_mod_cast (h2 ▸ h1)
    exact h1'.trans hdiscr
  have hd_floor : d.natAbs ≤ Nat.floor X := Nat.le_floor hd_le
  have hdn : (d.natAbs : ℤ) ≤ B := Int.ofNat_le.mpr hd_floor
  omega

private lemma family_two_ncard_ge {G : Type} [Group G] [Finite G] (hG : Nat.card G = 2)
    {X : ℝ} (hX : 100 ≤ X) :
    X / 32 ≤ ((family G 2 X).ncard : ℝ) := by
  let Y : ℕ := Nat.floor (X / 4)
  let sqSet : Finset ℕ := (Finset.Icc 2 Y).filter Squarefree
  let f : ℕ → NumberSubfield := fun m => quadNumberSubfield (m : ℤ)
  have hsub : f '' (sqSet : Set ℕ) ⊆ family G 2 X := by
    rintro _ ⟨m, hm, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨hm2, hmY⟩, hmsq⟩ := hm
    have hsqZ : Squarefree (m : ℤ) := Int.squarefree_natAbs.mp (by simpa using hmsq)
    have hne1 : (m : ℤ) ≠ 1 := by omega
    have _ : FiniteDimensional ℚ (quadSubfield (m : ℤ)) := finiteDimensional_quadSubfield (m : ℤ)
    have _ : IsGalois ℚ (quadSubfield (m : ℤ)) := isGalois_quadSubfield (m : ℤ)
    have hfin := finrank_quadSubfield hsqZ hne1
    have hcardAut : Nat.card (quadSubfield (m : ℤ) ≃ₐ[ℚ] quadSubfield (m : ℤ)) = 2 := by
      rw [IsGalois.card_aut_eq_finrank ℚ _, hfin]
    have hdiscr_le : ((NumberField.discr (quadSubfield (m : ℤ))).natAbs : ℝ) ≤ X := by
      have hdvd := discr_quadSubfield_dvd_four_mul hsqZ hne1
      have h4m : (NumberField.discr (quadSubfield (m : ℤ))).natAbs ≤ 4 * m := by
        have h1 : (NumberField.discr (quadSubfield (m : ℤ))).natAbs ∣ 4 * m := by
          rw [← Int.natAbs_dvd_natAbs] at hdvd
          simpa [Int.natAbs_mul] using hdvd
        exact Nat.le_of_dvd (by omega) h1
      have hm_le : (m : ℝ) ≤ X / 4 := (Nat.cast_le.mpr hmY).trans (Nat.floor_le (by linarith))
      have h4m' : ((NumberField.discr (quadSubfield (m : ℤ))).natAbs : ℝ) ≤ 4 * (m : ℝ) := by
        exact_mod_cast h4m
      linarith
    exact ⟨hfin, isGalois_quadSubfield (m : ℤ), mulEquiv_of_card_eq_two hcardAut hG, hdiscr_le,
      hasAbelianTower_quadSubfield hsqZ hne1⟩
  have hinj : Set.InjOn f (sqSet : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
    have h1 := Int.squarefree_natAbs.mp (show Squarefree (m₁ : ℤ).natAbs by simpa using hm₁.2)
    have h2 := Int.squarefree_natAbs.mp (show Squarefree (m₂ : ℤ).natAbs by simpa using hm₂.2)
    have hval : quadSubfield (m₁ : ℤ) = quadSubfield (m₂ : ℤ) := congrArg Subtype.val heq
    have hz := quadSubfield_injective h1 (by omega) h2 (by omega) hval
    exact_mod_cast hz
  have hncard_le : sqSet.card ≤ (family G 2 X).ncard := by
    have h1 : sqSet.card = (f '' (sqSet : Set ℕ)).ncard := by
      rw [hinj.ncard_image, Set.ncard_coe_finset]
    rw [h1]
    exact Set.ncard_le_ncard hsub (finite_family_two X)
  have hY : X / 4 - 1 < (Y : ℝ) := Nat.sub_one_lt_floor (X / 4)
  have hsq_ge : (Y : ℝ) / 4 - 1 ≤ (sqSet.card : ℝ) := card_squarefree_Icc_ge Y
  have hncard_ge : (sqSet.card : ℝ) ≤ ((family G 2 X).ncard : ℝ) := by exact_mod_cast hncard_le
  linarith

private lemma exists_odd_primes_sum_ge (L : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≠ 2) ∧ L ≤ ∑ p ∈ S, (1 / (p : ℝ)) := by
  suffices ∀ n : ℕ, ∃ (k : ℕ) (S : Finset ℕ),
      3 ≤ k ∧
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p < k) ∧
      (n : ℝ) / 2 ≤ ∑ p ∈ S, (1 / (p : ℝ)) by
    obtain ⟨k, S, _, hS, hsum⟩ := this (Nat.ceil (2 * max L 0))
    refine ⟨S, fun p hp => ⟨(hS p hp).1, (hS p hp).2.1⟩, ?_⟩
    have h1 : 2 * max L 0 ≤ (Nat.ceil (2 * max L 0) : ℝ) := Nat.le_ceil _
    linarith [le_max_left L 0]
  intro n
  induction n with
  | zero =>
    exact ⟨3, ∅, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
  | succ n ih =>
    obtain ⟨k, S, hk3, hS, hsum⟩ := ih
    let k' := (4 ^ (k.primesBelow.card + 1)).succ
    let B := k'.primesBelow \ k.primesBelow
    have hdisj : Disjoint S B := by
      rw [Finset.disjoint_left]
      intro p hpS hpB
      rw [Finset.mem_sdiff] at hpB
      have hp_prime : p.Prime := (hS p hpS).1
      have hp_lt : p < k := (hS p hpS).2.2
      exact hpB.2 (Nat.mem_primesBelow.mpr ⟨hp_lt, hp_prime⟩)
    have hB_half : (1 / 2 : ℝ) ≤ ∑ p ∈ B, (1 / (p : ℝ)) := one_half_le_sum_primes_ge_one_div k
    have hk_le_k' : k ≤ k' := by
      by_contra hlt
      push Not at hlt
      have hB_empty : B = ∅ := by
        rw [Finset.sdiff_eq_empty_iff_subset]
        intro p hp
        rw [Nat.mem_primesBelow] at hp ⊢
        exact ⟨hp.1.trans hlt, hp.2⟩
      rw [hB_empty, Finset.sum_empty] at hB_half
      norm_num at hB_half
    refine ⟨k', S ∪ B, hk3.trans hk_le_k', ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with hpS | hpB
      · exact ⟨(hS p hpS).1, (hS p hpS).2.1, lt_of_lt_of_le (hS p hpS).2.2 hk_le_k'⟩
      · rw [Finset.mem_sdiff] at hpB
        obtain ⟨hp_lt, hp_prime⟩ := Nat.mem_primesBelow.mp hpB.1
        have hp2 : p ≠ 2 := by
          intro h2; subst h2
          exact hpB.2 (Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩)
        exact ⟨hp_prime, hp2, hp_lt⟩
    · rw [Finset.sum_union hdisj, Nat.cast_add, Nat.cast_one, add_div]
      linarith

private lemma chebyshev_prime_divisors_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (B : ℕ) (Y : ℕ) (hM : (B : ℝ) < ∑ p ∈ S, (1 / (p : ℝ))) :
    let M : ℝ := ∑ p ∈ S, (1 / (p : ℝ))
    (((Finset.Icc 1 Y).filter (fun m => (S.filter (· ∣ m)).card ≤ B)).card : ℝ) * (M - B) ^ 2 ≤
      (Y : ℝ) * M + 2 * M * (S.card : ℝ) := by
  intro M
  let f : ℕ → ℕ := fun m => (S.filter (· ∣ m)).card
  have hcheb :
      (((Finset.Icc 1 Y).filter (fun m => f m ≤ B)).card : ℝ) * (M - B) ^ 2 ≤
      ∑ m ∈ Finset.Icc 1 Y, ((f m : ℝ) - M) ^ 2 := by
    calc (((Finset.Icc 1 Y).filter (fun m => f m ≤ B)).card : ℝ) * (M - B) ^ 2
        = ∑ _m ∈ (Finset.Icc 1 Y).filter (fun m => f m ≤ B), (M - B) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ (Finset.Icc 1 Y).filter (fun m => f m ≤ B), ((f m : ℝ) - M) ^ 2 := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hfm : (f m : ℝ) ≤ B := by exact_mod_cast (Finset.mem_filter.mp hm).2
          have h1 : 0 ≤ M - (B : ℝ) := by linarith
          have h2 : M - (B : ℝ) ≤ M - (f m : ℝ) := by linarith
          have hsq : (M - (B : ℝ)) ^ 2 ≤ (M - (f m : ℝ)) ^ 2 := pow_le_pow_left₀ h1 h2 2
          have hsym : ((f m : ℝ) - M) ^ 2 = (M - (f m : ℝ)) ^ 2 := by ring
          linarith
      _ ≤ ∑ m ∈ Finset.Icc 1 Y, ((f m : ℝ) - M) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hsum_f : ∑ m ∈ Finset.Icc 1 Y, (f m : ℝ) = ∑ p ∈ S, ((Y / p : ℕ) : ℝ) := by
    have h1 : ∀ m, (f m : ℝ) = ∑ p ∈ S, if p ∣ m then (1 : ℝ) else 0 := by
      intro m; simp [f]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_Icc_filter_dvd Y p (hS p hp).pos]
  have hsum_f_ge : (Y : ℝ) * M - (S.card : ℝ) ≤ ∑ m ∈ Finset.Icc 1 Y, (f m : ℝ) := by
    rw [hsum_f]
    calc (Y : ℝ) * M - (S.card : ℝ)
        = ∑ p ∈ S, ((Y : ℝ) / (p : ℝ) - 1) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 1
          simp only [M, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ ∑ p ∈ S, ((Y / p : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp0 : (0 : ℝ) < p := by exact_mod_cast (hS p hp).pos
          have hdiv : Y < (Y / p + 1) * p := by
            have h1 := Nat.div_add_mod Y p
            have h2 := Nat.mod_lt Y (hS p hp).pos
            rw [add_mul, one_mul, mul_comm (Y / p) p]
            omega
          have hdivR : (Y : ℝ) < ((Y / p : ℕ) + 1) * (p : ℝ) := by exact_mod_cast hdiv
          have : (Y : ℝ) / (p : ℝ) < (Y / p : ℕ) + 1 := (div_lt_iff₀ hp0).mpr hdivR
          linarith
  have hsum_f2_le : ∑ m ∈ Finset.Icc 1 Y, (f m : ℝ) ^ 2 ≤ (Y : ℝ) * M + (Y : ℝ) * M ^ 2 := by
    have h1 : ∀ m, (f m : ℝ) ^ 2 =
        ∑ p ∈ S, ∑ q ∈ S, if p ∣ m ∧ q ∣ m then (1 : ℝ) else 0 := by
      intro m
      have hm : (f m : ℝ) = ∑ p ∈ S, if p ∣ m then (1 : ℝ) else 0 := by simp [f]
      rw [hm, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hp : p ∣ m <;> by_cases hq : q ∣ m <;> simp [hp, hq]
    simp_rw [h1]
    rw [Finset.sum_comm]
    calc ∑ p ∈ S, ∑ m ∈ Finset.Icc 1 Y, ∑ q ∈ S, (if p ∣ m ∧ q ∣ m then (1 : ℝ) else 0)
        = ∑ p ∈ S, ∑ q ∈ S, ∑ m ∈ Finset.Icc 1 Y, (if p ∣ m ∧ q ∣ m then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ ≤ ∑ p ∈ S, ∑ q ∈ S, (if p = q then (Y : ℝ) / (p : ℝ) else (Y : ℝ) / ((p : ℝ) * (q : ℝ))) := by
          refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          split_ifs with hpq
          · subst hpq
            have heq : (Finset.Icc 1 Y).filter (fun m => p ∣ m ∧ p ∣ m) =
                (Finset.Icc 1 Y).filter (p ∣ ·) := by ext m; simp
            rw [heq, card_Icc_filter_dvd Y p (hS p hp).pos]
            exact_mod_cast Nat.cast_div_le (m := Y) (n := p)
          · have hcop : Nat.Coprime p q := (Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq
            have heq : (Finset.Icc 1 Y).filter (fun m => p ∣ m ∧ q ∣ m) =
                (Finset.Icc 1 Y).filter (p * q ∣ ·) := by
              ext m
              simp only [Finset.mem_filter, and_congr_right_iff]
              intro _
              exact ⟨fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2,
                fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩⟩
            rw [heq, card_Icc_filter_dvd Y (p * q) (mul_pos (hS p hp).pos (hS q hq).pos)]
            have := Nat.cast_div_le (α := ℝ) (m := Y) (n := p * q)
            simpa [Nat.cast_mul] using this
      _ ≤ ∑ p ∈ S, ((Y : ℝ) / (p : ℝ) + ∑ q ∈ S, (Y : ℝ) / ((p : ℝ) * (q : ℝ))) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hite : ∑ q ∈ S, (if p = q then (Y : ℝ) / (p : ℝ) else 0) = (Y : ℝ) / (p : ℝ) := by
            simp [Finset.sum_ite_eq, hp]
          rw [← hite, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun q _ => ?_
          split_ifs
          · linarith [show (0 : ℝ) ≤ (Y : ℝ) / ((p : ℝ) * (q : ℝ)) by positivity]
          · linarith
      _ = (Y : ℝ) * M + (Y : ℝ) * M ^ 2 := by
          rw [Finset.sum_add_distrib]
          congr 1
          · simp only [M, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
          · simp only [M, sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hexpand : ∑ m ∈ Finset.Icc 1 Y, ((f m : ℝ) - M) ^ 2 =
      ∑ m ∈ Finset.Icc 1 Y, (f m : ℝ) ^ 2 - 2 * M * ∑ m ∈ Finset.Icc 1 Y, (f m : ℝ) +
        (Y : ℝ) * M ^ 2 := by
    have h1 : ∀ m, ((f m : ℝ) - M) ^ 2 = (f m : ℝ) ^ 2 - 2 * M * (f m : ℝ) + M ^ 2 := by
      intro m; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun p _ => by positivity
  have h2M : 2 * M * ((Y : ℝ) * M - (S.card : ℝ)) ≤ 2 * M * ∑ m ∈ Finset.Icc 1 Y, (f m : ℝ) :=
    mul_le_mul_of_nonneg_left hsum_f_ge (by linarith)
  change (((Finset.Icc 1 Y).filter (fun m => f m ≤ B)).card : ℝ) * (M - B) ^ 2 ≤
    (Y : ℝ) * M + 2 * M * (S.card : ℝ)
  linarith

private lemma regime_quadratic {G : Type} [Group G] [Finite G] (t : ℕ)
    (hG : Nat.card G = 2) :
    Tendsto (fun X : ℝ =>
      (((family G 2 X) ∩ {K | HasGenus K t}).ncard : ℝ) /
        ((family G 2 X).ncard : ℝ)) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  let B : ℕ := Nat.log 2 t + 1
  obtain ⟨S, hS_odd, hM_ge⟩ := exists_odd_primes_sum_ge (2 * (B : ℝ) + 512 / ε + 1)
  let M : ℝ := ∑ p ∈ S, (1 / (p : ℝ))
  have hMB_pos : 0 < M - (B : ℝ) := by
    have : 0 < 512 / ε := div_pos (by norm_num) hε
    linarith
  have hM_pos : 0 < M := by linarith [show (0 : ℝ) ≤ B from Nat.cast_nonneg B]
  have hratio_lt : M / (M - (B : ℝ)) ^ 2 < ε / 128 := by
    have hhalf : M / 2 ≤ M - (B : ℝ) := by
      have : 0 < 512 / ε := div_pos (by norm_num) hε
      linarith
    have hsq : (M / 2) ^ 2 ≤ (M - (B : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hhalf 2
    have h1 : M / (M - (B : ℝ)) ^ 2 ≤ M / (M / 2) ^ 2 :=
      div_le_div_of_nonneg_left hM_pos.le (by positivity) hsq
    have h2 : M / (M / 2) ^ 2 = 4 / M := by field_simp [hM_pos.ne']; ring
    have h3 : 4 / M < ε / 128 := by
      rw [div_lt_div_iff₀ hM_pos (by norm_num)]
      have : 512 / ε < M := by linarith [show (0 : ℝ) ≤ B from Nat.cast_nonneg B]
      have := (div_lt_iff₀ hε).mp this
      linarith
    linarith
  let C : ℝ := 2 * M * (S.card : ℝ) / (M - (B : ℝ)) ^ 2
  have hC0 : 0 ≤ C := by positivity
  refine ⟨max 100 (128 * C / ε + 1), fun X hX => ?_⟩
  have hX100 : 100 ≤ X := le_trans (le_max_left _ _) hX
  have hXC : 128 * C / ε + 1 ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : 0 < X := by linarith
  have hden_ge : X / 32 ≤ ((family G 2 X).ncard : ℝ) := family_two_ncard_ge hG hX100
  have hden_pos : 0 < ((family G 2 X).ncard : ℝ) := by linarith
  let Y : ℕ := Nat.floor X
  let bad : Finset ℕ := (Finset.Icc 1 Y).filter (fun m => (S.filter (· ∣ m)).card ≤ B)
  have hnum_le : ((family G 2 X) ∩ {K | HasGenus K t}).ncard ≤ 2 * bad.card := by
    let g : NumberSubfield → ℕ × Bool := fun K =>
      if h : ∃ d : ℤ, Squarefree d ∧ d ≠ 1 ∧ K.val = quadSubfield d then
        (h.choose.natAbs, decide (h.choose < 0))
      else (0, false)
    let target : Finset (ℕ × Bool) := bad ×ˢ Finset.univ
    have hmap : g '' ((family G 2 X) ∩ {K | HasGenus K t}) ⊆ (target : Set (ℕ × Bool)) := by
      rintro _ ⟨K, ⟨hKfam, hKgen⟩, rfl⟩
      have hex : ∃ d : ℤ, Squarefree d ∧ d ≠ 1 ∧ K.val = quadSubfield d :=
        exists_squarefree_eq_quadSubfield K hKfam.1
      simp only [g, dif_pos hex]
      set d := hex.choose
      obtain ⟨hd, hd1, hKd⟩ := hex.choose_spec
      have hKeq : K = quadNumberSubfield d := Subtype.ext hKd
      rw [Finset.mem_coe, Finset.mem_product]
      refine ⟨?_, Finset.mem_univ _⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      have _ : FiniteDimensional ℚ (quadSubfield d) := finiteDimensional_quadSubfield d
      have hd_pos : 1 ≤ d.natAbs := Int.natAbs_pos.mpr hd.ne_zero
      have hd_le_Y : d.natAbs ≤ Y := by
        apply Nat.le_floor
        have h1 : d.natAbs ≤ (NumberField.discr (quadSubfield d)).natAbs :=
          natAbs_le_natAbs_discr_quadSubfield hd
        have h2 : (NumberField.discr (quadSubfield d)).natAbs = (NumberField.discr K.val).natAbs := by
          rw [hKeq]; rfl
        exact (Nat.cast_le.mpr (h2 ▸ h1)).trans hKfam.2.2.2.1
      have hcard_le : (S.filter (· ∣ d.natAbs)).card ≤ B := by
        have hsubS : S.filter (· ∣ d.natAbs) ⊆ d.natAbs.primeFactors.filter (· ≠ 2) := by
          intro p hp
          rw [Finset.mem_filter] at hp ⊢
          refine ⟨Nat.mem_primeFactors.mpr ⟨(hS_odd p hp.1).1, hp.2, (Int.natAbs_ne_zero.mpr hd.ne_zero)⟩,
            (hS_odd p hp.1).2⟩
        exact (Finset.card_le_card hsubS).trans
          (odd_primeFactors_card_le_of_hasGenus hd hd1 (hKeq ▸ hKgen))
      exact ⟨⟨hd_pos, hd_le_Y⟩, hcard_le⟩
    have hinj : Set.InjOn g ((family G 2 X) ∩ {K | HasGenus K t}) := by
      intro K₁ hK₁ K₂ hK₂ hg
      have hex₁ : ∃ d : ℤ, Squarefree d ∧ d ≠ 1 ∧ K₁.val = quadSubfield d :=
        exists_squarefree_eq_quadSubfield K₁ hK₁.1.1
      have hex₂ : ∃ d : ℤ, Squarefree d ∧ d ≠ 1 ∧ K₂.val = quadSubfield d :=
        exists_squarefree_eq_quadSubfield K₂ hK₂.1.1
      simp only [g, dif_pos hex₁, dif_pos hex₂, Prod.mk.injEq, decide_eq_decide] at hg
      have hd_eq : hex₁.choose = hex₂.choose := by omega
      exact Subtype.ext (hex₁.choose_spec.2.2.trans (hd_eq ▸ hex₂.choose_spec.2.2.symm))
    have hfin_inter : ((family G 2 X) ∩ {K | HasGenus K t}).Finite :=
      (finite_family_two X).subset Set.inter_subset_left
    calc ((family G 2 X) ∩ {K | HasGenus K t}).ncard
        = (g '' ((family G 2 X) ∩ {K | HasGenus K t})).ncard :=
          hinj.ncard_image.symm
      _ ≤ (target : Set (ℕ × Bool)).ncard := Set.ncard_le_ncard hmap target.finite_toSet
      _ = 2 * bad.card := by
          rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  have hbad_le : (bad.card : ℝ) ≤ (M / (M - (B : ℝ)) ^ 2) * X + C := by
    have hch := chebyshev_prime_divisors_le S (fun p hp => (hS_odd p hp).1) B Y (by linarith)
    have hsq_pos : 0 < (M - (B : ℝ)) ^ 2 := sq_pos_of_pos hMB_pos
    have hdiv : (bad.card : ℝ) ≤ ((Y : ℝ) * M + 2 * M * (S.card : ℝ)) / (M - (B : ℝ)) ^ 2 :=
      (le_div_iff₀ hsq_pos).mpr hch
    have hYX : (Y : ℝ) ≤ X := Nat.floor_le hXpos.le
    calc (bad.card : ℝ)
        ≤ (M / (M - (B : ℝ)) ^ 2) * (Y : ℝ) + C := by
          have : ((Y : ℝ) * M + 2 * M * (S.card : ℝ)) / (M - (B : ℝ)) ^ 2 =
              (M / (M - (B : ℝ)) ^ 2) * (Y : ℝ) + C := by simp only [C]; ring
          linarith
      _ ≤ (M / (M - (B : ℝ)) ^ 2) * X + C := by
          have hnonneg : 0 ≤ M / (M - (B : ℝ)) ^ 2 := by positivity
          exact add_le_add (mul_le_mul_of_nonneg_left hYX hnonneg) le_rfl
  have hnum_leR : (((family G 2 X) ∩ {K | HasGenus K t}).ncard : ℝ) ≤
      (ε / 64) * X + 2 * C := by
    have h1 : (((family G 2 X) ∩ {K | HasGenus K t}).ncard : ℝ) ≤ 2 * (bad.card : ℝ) := by
      exact_mod_cast hnum_le
    have h2 : (M / (M - (B : ℝ)) ^ 2) * X ≤ (ε / 128) * X :=
      mul_le_mul_of_nonneg_right hratio_lt.le hXpos.le
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  calc (((family G 2 X) ∩ {K | HasGenus K t}).ncard : ℝ) / ((family G 2 X).ncard : ℝ)
      ≤ ((ε / 64) * X + 2 * C) / (X / 32) := by
        exact div_le_div₀ (by positivity) hnum_leR (by linarith) hden_ge
    _ = ε / 2 + 64 * C / X := by field_simp [hXpos.ne']; ring
    _ < ε / 2 + ε / 2 := by
        have h1 : 64 * C / X < ε / 2 := by
          rw [div_lt_iff₀ hXpos]
          have : 128 * C < ε * X := by
            have := (div_le_iff₀ hε).mp (show 128 * C / ε ≤ X by linarith)
            have : 128 * C + ε ≤ ε * X := by
              have hle : (128 * C / ε + 1) * ε ≤ X * ε :=
                mul_le_mul_of_nonneg_right hXC hε.le
              have : (128 * C / ε + 1) * ε = 128 * C + ε := by field_simp [hε.ne']
              linarith
            linarith
          linarith
        linarith
    _ = ε := by ring

end OMA.R_arxiv_2605_04792_R1_H1

theorem OMA.solution : OMA.R_arxiv_2605_04792_R1.H1 := by
  intro G _ _ n t hn ht hP
  rcases hP with hns | hn2 | ⟨q, hq, hqt, hqn⟩
  · exact OMA.R_arxiv_2605_04792_R1_H1.regime_not_solvable n t hns
  · by_cases hn1 : n ≤ 1
    · exact OMA.R_arxiv_2605_04792_R1_H1.regime_n_le_one n t hn hn1
    · have hn_eq : n = 2 := by omega
      subst hn_eq
      exact OMA.R_arxiv_2605_04792_R1_H1.regime_quadratic t hn
  · exact OMA.R_arxiv_2605_04792_R1_H1.regime_prime_dvd_not_dvd n t q hq hqt hqn
