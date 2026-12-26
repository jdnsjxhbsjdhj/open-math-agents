import OMAStatements.S_mo_322937
import Mathlib

namespace OMA.P_mo_322937

open AlgebraicGeometry CategoryTheory OMA.S_mo_322937

private lemma countable_affPres (k : Type u) [CommRing k] [Countable k] :
    Countable (AffPres k) := by
  have : ∀ n : ℕ, Countable (MvPolynomial (Fin n) k) := fun n => by
    haveI : Countable (Fin n →₀ ℕ) := inferInstance
    letI : DecidableEq (Fin n →₀ ℕ) := Classical.decEq _
    letI : DecidableEq k := Classical.decEq _
    haveI : Countable ((Fin n →₀ ℕ) × k) := inferInstance
    haveI : Countable (Finset ((Fin n →₀ ℕ) × k)) := inferInstance
    let enc : MvPolynomial (Fin n) k → Finset ((Fin n →₀ ℕ) × k) := fun p =>
      p.support.image fun d => (d, MvPolynomial.coeff d p)
    have hinj : Function.Injective enc := by
      intro p q hpq
      ext d
      by_cases hdp : d ∈ p.support
      · have hmem : (d, MvPolynomial.coeff d p) ∈ enc q :=
          hpq ▸ Finset.mem_image_of_mem _ hdp
        obtain ⟨d', _, heq⟩ := Finset.mem_image.mp hmem
        have hd' : d' = d := congrArg Prod.fst heq
        have hs : MvPolynomial.coeff d' q = MvPolynomial.coeff d p := congrArg Prod.snd heq
        rw [hd'] at hs
        exact hs.symm
      · have hcp : MvPolynomial.coeff d p = 0 :=
          not_not.mp (mt MvPolynomial.mem_support_iff.mpr hdp)
        have hdq : d ∉ q.support := fun h => by
          have hmem : (d, MvPolynomial.coeff d q) ∈ enc p :=
            hpq.symm ▸ Finset.mem_image_of_mem _ h
          obtain ⟨d', hd', heq⟩ := Finset.mem_image.mp hmem
          have hd'eq : d' = d := congrArg Prod.fst heq
          exact hdp (hd'eq ▸ hd')
        have hcq : MvPolynomial.coeff d q = 0 :=
          not_not.mp (mt MvPolynomial.mem_support_iff.mpr hdq)
        rw [hcp, hcq]
    exact Function.Injective.countable hinj
  have : ∀ n : ℕ, Countable (Finset (MvPolynomial (Fin n) k)) := fun _ => inferInstance
  exact inferInstance

set_option maxHeartbeats 800000 in
private lemma exists_affPres_of_isAffineOpen {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f]
    (U : X.Opens) (hU : IsAffineOpen U) :
    ∃ (p : AffPres k) (hC : CompactSpace (Spec (CommRingCat.of (affAlg p))))
      (hL : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
        (algebraMap k (affAlg p)))))
      (e : (U : Scheme.{u}) ≅ Spec (CommRingCat.of (affAlg p))),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k (affAlg p))) = U.ι ≫ f := by
  have hcomp : LocallyOfFiniteType (U.ι ≫ f) := inferInstance
  have htop : LocallyOfFiniteType (hU.isoSpec.inv ≫ U.ι ≫ f) := inferInstance
  let g : CommRingCat.of k ⟶ Γ(X, U) :=
    (Scheme.Spec.preimage (hU.isoSpec.inv ≫ U.ι ≫ f)).unop
  have hmap : Spec.map g = hU.isoSpec.inv ≫ U.ι ≫ f :=
    Scheme.Spec.map_preimage (hU.isoSpec.inv ≫ U.ι ≫ f)
  have hfg : RingHom.FiniteType g.hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp (by rwa [hmap])
  letI : Algebra k Γ(X, U) := g.hom.toAlgebra
  have hft : Algebra.FiniteType k Γ(X, U) := hfg
  obtain ⟨S, hS⟩ := hft.out
  let n := Fintype.card S
  let b : Fin n ≃ S := (Fintype.equivFin S).symm
  let π : MvPolynomial (Fin n) k →ₐ[k] Γ(X, U) := MvPolynomial.aeval (fun i => (b i).1)
  have hsurj : Function.Surjective π := by
    rw [← AlgHom.range_eq_top]
    apply top_unique
    rw [← hS, Algebra.adjoin_le_iff]
    intro x hx
    refine ⟨MvPolynomial.X (b.symm ⟨x, hx⟩), ?_⟩
    simp [π]
  haveI : IsNoetherianRing (MvPolynomial (Fin n) k) := inferInstance
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian (RingHom.ker π.toRingHom))
  let p : AffPres k := ⟨n, T⟩
  let q : affAlg p ≃ₐ[k] Γ(X, U) :=
    (Ideal.quotientEquivAlgOfEq k (show Ideal.span (T : Set _) = RingHom.ker π from hT)).trans
      (Ideal.quotientKerAlgEquivOfSurjective hsurj)
  let qIso : CommRingCat.of (affAlg p) ≅ Γ(X, U) :=
    q.toRingEquiv.toCommRingCatIso
  have hq : CommRingCat.ofHom (algebraMap k (affAlg p)) ≫ qIso.hom = g := by
    apply CommRingCat.hom_ext
    ext r
    exact q.commutes r
  let e : (U : Scheme.{u}) ≅ Spec (CommRingCat.of (affAlg p)) :=
    hU.isoSpec ≪≫ Scheme.Spec.mapIso qIso.op
  have he : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k (affAlg p))) = U.ι ≫ f := by
    rw [show e.hom = hU.isoSpec.hom ≫ Spec.map qIso.hom from rfl,
      Category.assoc, ← Spec.map_comp, hq, hmap, Iso.hom_inv_id_assoc]
  have hft_p : RingHom.FiniteType (algebraMap k (affAlg p)) := by
    have hft_mv : RingHom.FiniteType (algebraMap k (MvPolynomial (Fin n) k)) :=
      RingHom.finiteType_algebraMap.mpr inferInstance
    exact (RingHom.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _).toRingHom
      Ideal.Quotient.mk_surjective).comp hft_mv
  have hL : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k (affAlg p)))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr hft_p
  exact ⟨p, inferInstance, hL, e, he⟩

private lemma cls_mem_closure_of_cover {k : Type u} [Field k]
    {G : Type v} [AddCommGroup G]
    (cls : ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
      CompactSpace X → LocallyOfFiniteType f → G)
    (hiso : ∀ (X₁ : Scheme.{u}) f₁ hX₁ hL₁ (X₂ : Scheme.{u}) f₂ hX₂ hL₂ (e : X₁ ≅ X₂),
      e.hom ≫ f₂ = f₁ → cls X₁ f₁ hX₁ hL₁ = cls X₂ f₂ hX₂ hL₂)
    (hempty : ∀ (X : Scheme.{u}) f hX hL, IsEmpty X → cls X f hX hL = 0)
    (hscissor : ∀ (X : Scheme.{u}) f hX hL (U : X.Opens) (hU : IsAffineOpen U) (Z : Scheme.{u}) (i : Z ⟶ X)
      (hi : IsClosedImmersion i), Set.range i = (U : Set X)ᶜ →
      ∀ (hZ : CompactSpace Z) (hZL : LocallyOfFiniteType (i ≫ f)),
      cls X f hX hL =
        cls U (U.ι ≫ f) (isCompact_iff_compactSpace.mp hU.isCompact) (by let := hL; infer_instance) +
        cls Z (i ≫ f) hZ hZL)
    (H : AddSubgroup G)
    (haff : ∀ (p : AffPres k) (hC : CompactSpace (Spec (CommRingCat.of (affAlg p))))
      (hL : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k (affAlg p))))),
      cls (Spec (CommRingCat.of (affAlg p)))
        (Spec.map (CommRingCat.ofHom (algebraMap k (affAlg p)))) hC hL ∈ H) :
    ∀ (m : ℕ) (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
      (hX : CompactSpace X) (hL : LocallyOfFiniteType f)
      (U : Fin m → X.Opens),
      (∀ i, IsAffineOpen (U i)) → (∀ x : X, ∃ i, x ∈ U i) →
      cls X f hX hL ∈ H := by
  intro m
  induction m with
  | zero =>
    intro X f hX hL U _ hcov
    have he : IsEmpty X := ⟨fun x => let ⟨i, _⟩ := hcov x; i.elim0⟩
    rw [hempty X f hX hL he]
    exact H.zero_mem
  | succ m ih =>
    intro X f hX hL U hUaff hcov
    let U₀ := U 0
    have hU₀ : IsAffineOpen U₀ := hUaff 0
    let I : X.IdealSheafData :=
      Scheme.IdealSheafData.vanishingIdeal ⟨(U₀ : Set X)ᶜ, U₀.isOpen.isClosed_compl⟩
    let Z : Scheme.{u} := I.subscheme
    let i : Z ⟶ X := I.subschemeι
    have hi : IsClosedImmersion i := inferInstance
    have hrange : Set.range i = (U₀ : Set X)ᶜ := by
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl
    have hZcomp : CompactSpace Z := by
      rw [← isCompact_univ_iff]
      have hcl : IsClosed ((U₀ : Set X)ᶜ) := U₀.isOpen.isClosed_compl
      have hcmp : IsCompact ((U₀ : Set X)ᶜ) := hcl.isCompact
      rw [← hrange] at hcmp
      have hEmb := hi.isClosedEmbedding.isEmbedding
      exact hEmb.isCompact_iff.mpr (by simpa using hcmp)
    have hZL : LocallyOfFiniteType (i ≫ f) := by
      let := hL; infer_instance
    rw [hscissor X f hX hL U₀ hU₀ Z i hi hrange hZcomp hZL]
    refine H.add_mem ?_ ?_
    · obtain ⟨p, hC, hLp, e, he⟩ := exists_affPres_of_isAffineOpen f U₀ hU₀
      have heq := hiso U₀ (U₀.ι ≫ f) (isCompact_iff_compactSpace.mp hU₀.isCompact)
        (by let := hL; infer_instance) _ _ hC hLp e he
      exact heq.symm ▸ haff p hC hLp
    · let V : Fin m → Z.Opens := fun j => i ⁻¹ᵁ U j.succ
      have hVaff : ∀ j, IsAffineOpen (V j) := fun j =>
        (hUaff j.succ).preimage i
      have hVcov : ∀ z : Z, ∃ j, z ∈ V j := by
        intro z
        have hnot : i z ∉ U₀ := by
          have : i z ∈ Set.range i := ⟨z, rfl⟩
          rwa [hrange] at this
        obtain ⟨idx, hidx⟩ := hcov (i z)
        cases idx using Fin.cases with
        | zero => exact absurd hidx hnot
        | succ j => exact ⟨j, hidx⟩
      exact ih Z (i ≫ f) hZcomp hZL V hVaff hVcov

private noncomputable def crVal : Option ℂ → Option ℂ → Option ℂ → Option ℂ → ℂ
  | some a, some b, some c, some d => (d - a) * (c - b) / ((d - b) * (c - a))
  | none, some b, some c, some d => (c - b) / (d - b)
  | some a, none, some c, some d => (d - a) / (c - a)
  | some a, some b, none, some d => (d - a) / (d - b)
  | some a, some b, some c, none => (c - b) / (c - a)
  | _, _, _, _ => 0

private lemma crVal_of_lin {a b c e lam : ℂ} (hdet : b * c - a * e ≠ 0)
    (rf rg r1 rl : Option ℂ)
    (hf : match rf with | some r => a + b * r = 0 | none => b = 0)
    (hg : match rg with | some r => c + e * r = 0 | none => e = 0)
    (h1 : match r1 with | some r => a + b * r = c + e * r | none => b = e)
    (hl : match rl with | some r => a + b * r = lam * (c + e * r) | none => b = lam * e)
    (hrfg : rf ≠ rg) (hrf1 : rf ≠ r1) (hrfl : rf ≠ rl)
    (hrg1 : rg ≠ r1) (hrgl : rg ≠ rl) (hr1l : r1 ≠ rl) :
    crVal rf rg r1 rl = lam := by
  cases rf with
  | none =>
    simp only at hf; subst hf
    cases rg with
    | none => exact absurd rfl hrfg
    | some β =>
      simp only at hg
      cases r1 with
      | none => exact absurd rfl hrf1
      | some γ =>
        simp only [zero_mul, add_zero] at h1
        cases rl with
        | none => exact absurd rfl hrfl
        | some δ =>
          simp only [zero_mul, add_zero] at hl
          have ha : a ≠ 0 := fun h => hdet (by simp [h])
          have he : e ≠ 0 := fun h => hdet (by simp [h])
          have hdb : δ - β ≠ 0 := sub_ne_zero.mpr fun h => hrgl (by rw [h])
          have hcb : γ - β ≠ 0 := sub_ne_zero.mpr fun h => hrg1 (by rw [h])
          have hc : c = -e * β := by linear_combination hg
          have ha_eq : a = e * (γ - β) := by linear_combination h1 + hc
          have hd_eq : a = lam * (e * (δ - β)) := by linear_combination hl + lam * hc
          dsimp [crVal]
          rw [div_eq_iff hdb]
          have : e * (γ - β) = lam * (e * (δ - β)) := by rw [← ha_eq, hd_eq]
          exact mul_left_cancel₀ he (by linear_combination this)
  | some α =>
    simp only at hf
    cases rg with
    | none =>
      simp only at hg; subst hg
      cases r1 with
      | none => exact absurd rfl hrg1
      | some γ =>
        simp only [zero_mul, add_zero] at h1
        cases rl with
        | none => exact absurd rfl hrgl
        | some δ =>
          simp only [zero_mul, add_zero] at hl
          have hb : b ≠ 0 := fun h => hdet (by simp [h])
          have hc : c ≠ 0 := fun h => hdet (by simp [h])
          have hca : γ - α ≠ 0 := sub_ne_zero.mpr fun h => hrf1 (by rw [h])
          have ha : a = -b * α := by linear_combination hf
          have hc_eq : c = b * (γ - α) := by linear_combination -h1 + hf
          have hd_eq : b * (δ - α) = lam * c := by linear_combination hl - hf
          dsimp [crVal]
          rw [div_eq_iff hca]
          have : b * (δ - α) = lam * (b * (γ - α)) := by rw [hd_eq, hc_eq]
          exact mul_left_cancel₀ hb (by linear_combination this)
    | some β =>
      simp only at hg
      cases r1 with
      | none =>
        simp only at h1; subst h1
        cases rl with
        | none => exact absurd rfl hr1l
        | some δ =>
          simp only at hl
          have hb : b ≠ 0 := fun h => by rw [h, zero_mul, add_zero] at hf; exact hdet (by simp [h, hf])
          have hdb : δ - β ≠ 0 := sub_ne_zero.mpr fun h => hrgl (by rw [h])
          have ha : a = -b * α := by linear_combination hf
          have hc : c = -b * β := by linear_combination hg
          dsimp [crVal]
          rw [div_eq_iff hdb]
          have : b * (δ - α) = lam * (b * (δ - β)) := by linear_combination hl - ha + lam * hc
          exact mul_left_cancel₀ hb (by linear_combination this)
      | some γ =>
        simp only at h1
        cases rl with
        | none =>
          simp only at hl
          have he : e ≠ 0 := fun h => hdet (by
            have hb0 : b = 0 := by rw [hl, h, mul_zero]
            simp [hb0, h])
          have hca : γ - α ≠ 0 := sub_ne_zero.mpr fun h => hrf1 (by rw [h])
          have ha : a = -b * α := by linear_combination hf
          have hc : c = -e * β := by linear_combination hg
          dsimp [crVal]
          rw [div_eq_iff hca]
          have : e * (γ - β) = lam * (e * (γ - α)) := by
            linear_combination -h1 + hf - hg + (γ - α) * hl
          exact mul_left_cancel₀ he (by linear_combination this)
        | some δ =>
          simp only at hl
          have hb : b ≠ 0 := fun h => by
            rw [h, zero_mul, add_zero] at hf
            exact hdet (by simp [h, hf])
          have he : e ≠ 0 := fun h => by
            rw [h, zero_mul, add_zero] at hg
            exact hdet (by simp [h, hg])
          have hdb : δ - β ≠ 0 := sub_ne_zero.mpr fun h => hrgl (by rw [h])
          have hca : γ - α ≠ 0 := sub_ne_zero.mpr fun h => hrf1 (by rw [h])
          have ha : a = -b * α := by linear_combination hf
          have hc : c = -e * β := by linear_combination hg
          have hbe : b * (γ - α) = e * (γ - β) := by linear_combination h1 - ha + hc
          have hbl : b * (δ - α) = lam * (e * (δ - β)) := by linear_combination hl - ha + lam * hc
          dsimp [crVal]
          rw [div_eq_iff (mul_ne_zero hdb hca)]
          have : b * e * ((δ - α) * (γ - β)) = b * e * (lam * ((δ - β) * (γ - α))) := by
            calc b * e * ((δ - α) * (γ - β))
                = (b * (δ - α)) * (e * (γ - β)) := by ring
              _ = (lam * (e * (δ - β))) * (b * (γ - α)) := by rw [hbl, hbe]
              _ = b * e * (lam * ((δ - β) * (γ - α))) := by ring
          exact mul_left_cancel₀ (mul_ne_zero hb he) this

private lemma poly_wronskian_dvd {p : Polynomial ℂ} (hp : p ≠ 0) {r : ℂ}
    (f g : Polynomial ℂ) (c : ℂ) (hpeq : p = f - Polynomial.C c * g) :
    (Polynomial.X - Polynomial.C r) ^ (p.rootMultiplicity r - 1) ∣
      f.derivative * g - f * g.derivative := by
  set m := p.rootMultiplicity r
  by_cases hm : m ≤ 1
  · have : m - 1 = 0 := by omega
    rw [this, pow_zero]; exact one_dvd _
  · have hW : f.derivative * g - f * g.derivative = p.derivative * g - p * g.derivative := by
      rw [hpeq]
      simp only [map_sub, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, add_zero]
      ring
    rw [hW]
    have hpdvd : (Polynomial.X - Polynomial.C r) ^ m ∣ p := Polynomial.pow_rootMultiplicity_dvd p r
    obtain ⟨q, hq⟩ := hpdvd
    have hder : (Polynomial.X - Polynomial.C r) ^ (m - 1) ∣ p.derivative := by
      rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
      have hsub : m = (m - 1) + 1 := by omega
      refine dvd_add ?_ ?_
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _
      · refine dvd_mul_of_dvd_left ?_ _
        rw [hsub, pow_succ]
        exact dvd_mul_right _ _
    have hp_dvd_sub : (Polynomial.X - Polynomial.C r) ^ (m - 1) ∣ p :=
      dvd_trans (pow_dvd_pow _ (by omega)) (Polynomial.pow_rootMultiplicity_dvd p r)
    exact dvd_sub (dvd_mul_of_dvd_left hder g) (dvd_mul_of_dvd_left hp_dvd_sub g.derivative)

private lemma natDegree_sub_card_roots_le_sum {p : Polynomial ℂ} (_hp : p ≠ 0) :
    p.natDegree - p.roots.toFinset.card ≤
      ∑ r ∈ p.roots.toFinset, (p.rootMultiplicity r - 1) := by
  have hsplit : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = p.natDegree := hsplit.natDegree_eq_card_roots.symm
  have hsum : ∑ r ∈ p.roots.toFinset, p.rootMultiplicity r = p.roots.card := by
    rw [← Multiset.toFinset_sum_count_eq]
    refine Finset.sum_congr rfl fun r _ => (Polynomial.count_roots p).symm
  have hge : ∀ r ∈ p.roots.toFinset, 1 ≤ p.rootMultiplicity r := fun r hr => by
    have hmem : r ∈ p.roots := Multiset.mem_toFinset.mp hr
    rw [← Polynomial.count_roots p]
    exact Multiset.count_pos.mpr hmem
  have hadd : ∑ r ∈ p.roots.toFinset, (p.rootMultiplicity r - 1) + p.roots.toFinset.card =
      ∑ r ∈ p.roots.toFinset, p.rootMultiplicity r := by
    calc ∑ r ∈ p.roots.toFinset, (p.rootMultiplicity r - 1) + p.roots.toFinset.card
        = ∑ r ∈ p.roots.toFinset, ((p.rootMultiplicity r - 1) + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ r ∈ p.roots.toFinset, p.rootMultiplicity r :=
          Finset.sum_congr rfl fun r hr => Nat.sub_add_cancel (hge r hr)
  omega

private lemma roots_subset_triple {p : Polynomial ℂ} {mu : ℂ}
    (hp : ∃ k : ℕ, p ∣ (Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C mu)) ^ k) :
    p.roots.toFinset ⊆ ({0, 1, mu} : Finset ℂ) := by
  obtain ⟨k, hdvd⟩ := hp
  intro r hr
  have hroot : p.IsRoot r := (Polynomial.mem_roots (by
    intro h0; subst h0
    have := zero_dvd_iff.mp hdvd
    have hne : (Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C mu) : Polynomial ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero ?_) ?_
      · exact fun h => by
          have := congrArg (Polynomial.eval 0) h; simp at this
      · exact fun h => by
          have := congrArg (Polynomial.eval (mu + 1)) h; simp at this
    exact pow_ne_zero k hne this)).mp (Multiset.mem_toFinset.mp hr)
  have hev : Polynomial.eval r ((Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C mu)) ^ k) = 0 := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, Polynomial.eval_mul, hroot.eq_zero, zero_mul]
  rw [Polynomial.eval_pow, pow_eq_zero_iff'] at hev
  have h0 := hev.1
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at h0
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases h0 with (rfl | rfl) | rfl <;> tauto

private lemma lin_root_spec {p : Polynomial ℂ} (hp : p ≠ 0) (hd : p.natDegree ≤ 1)
    {mu : ℂ} (hsub : p.roots.toFinset ⊆ ({0, 1, mu} : Finset ℂ)) :
    ∃ r : Option ℂ,
      (match r with | some x => x ∈ ({0, 1, mu} : Finset ℂ) | none => True) ∧
      (match r with
        | some x => p.coeff 0 + p.coeff 1 * x = 0 ∧ p.coeff 1 ≠ 0
        | none => p.coeff 1 = 0) := by
  by_cases h1 : p.coeff 1 = 0
  · exact ⟨none, trivial, h1⟩
  · have hdeg : p.natDegree = 1 := by
      refine le_antisymm hd ?_
      by_contra hlt
      have : p.natDegree = 0 := by omega
      exact h1 (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
    let r : ℂ := -(p.coeff 0) / p.coeff 1
    have hpeval : ∀ x : ℂ, p.eval x = p.coeff 0 + p.coeff 1 * x := fun x => by
      have hp_eq : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X := by
        ext n
        cases n with
        | zero => simp
        | succ n =>
          cases n with
          | zero => simp
          | succ n => simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < n + 2 by omega)]
      rw [hp_eq]; simp
    have hroot : p.IsRoot r := by
      change p.eval r = 0
      rw [hpeval]
      simp only [r]
      field_simp [h1]
      ring
    have hmem : r ∈ ({0, 1, mu} : Finset ℂ) :=
      hsub (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hroot))
    exact ⟨some r, hmem, by
      have := hroot.eq_zero; rwa [hpeval] at this, h1⟩

set_option maxHeartbeats 800000 in
private lemma finite_iso_punctP1 (mu : ℂ) (hmu0 : mu ≠ 0) (hmu1 : mu ≠ 1) :
    Set.Finite { lam : ℂ | lam ≠ 0 ∧ lam ≠ 1 ∧ Nonempty (punctP1 lam ≃ₐ[ℂ] punctP1 mu) } := by
  let S : Finset (Option ℂ) := {none, some 0, some 1, some mu}
  let orb : Finset ℂ := (S ×ˢ S ×ˢ S ×ˢ S).image fun t => crVal t.1 t.2.1 t.2.2.1 t.2.2.2
  refine orb.finite_toSet.subset ?_
  intro lam ⟨hlam0, hlam1, ⟨φ⟩⟩
  set P : Polynomial ℂ := Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C mu)
  have hPne : P ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero ?_) ?_
    · exact fun h => by have := congrArg (Polynomial.eval 0) h; simp at this
    · exact fun h => by have := congrArg (Polynomial.eval (mu + 1)) h; simp at this
  have halg_inj : Function.Injective (algebraMap (Polynomial ℂ) (punctP1 mu)) :=
    IsLocalization.injective (punctP1 mu) (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hPne))
  have halg_inj_l : Function.Injective (algebraMap (Polynomial ℂ) (punctP1 lam)) := by
    set Q : Polynomial ℂ := Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C lam)
    have hQne : Q ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero ?_) ?_
      · exact fun h => by have := congrArg (Polynomial.eval 0) h; simp at this
      · exact fun h => by have := congrArg (Polynomial.eval (lam + 1)) h; simp at this
    exact IsLocalization.injective (punctP1 lam) (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hQne))
  let u : punctP1 mu := φ (algebraMap (Polynomial ℂ) (punctP1 lam) Polynomial.X)
  obtain ⟨⟨f₀, ⟨g₀, hg₀mem⟩⟩, huf₀⟩ := IsLocalization.surj (Submonoid.powers P) u
  obtain ⟨k₀, hk₀⟩ := hg₀mem
  have hg₀ne : g₀ ≠ 0 := by rw [← hk₀]; exact pow_ne_zero k₀ hPne
  let d₀ := EuclideanDomain.gcd f₀ g₀
  have hd₀ne : d₀ ≠ 0 := fun h => hg₀ne (EuclideanDomain.gcd_eq_zero_iff.mp h).2
  let f : Polynomial ℂ := f₀ / d₀
  let g : Polynomial ℂ := g₀ / d₀
  have hf_eq : d₀ * f = f₀ := EuclideanDomain.mul_div_cancel' hd₀ne (EuclideanDomain.gcd_dvd_left f₀ g₀)
  have hg_eq : d₀ * g = g₀ := EuclideanDomain.mul_div_cancel' hd₀ne (EuclideanDomain.gcd_dvd_right f₀ g₀)
  have hgne : g ≠ 0 := fun h => hg₀ne (by rw [← hg_eq, h, mul_zero])
  have hcop : IsCoprime f g := by
    have hbez : f₀ * EuclideanDomain.gcdA f₀ g₀ + g₀ * EuclideanDomain.gcdB f₀ g₀ = d₀ :=
      (EuclideanDomain.gcd_eq_gcd_ab f₀ g₀).symm
    refine ⟨EuclideanDomain.gcdA f₀ g₀, EuclideanDomain.gcdB f₀ g₀, ?_⟩
    apply mul_left_cancel₀ hd₀ne
    calc d₀ * (EuclideanDomain.gcdA f₀ g₀ * f + EuclideanDomain.gcdB f₀ g₀ * g)
        = (d₀ * f) * EuclideanDomain.gcdA f₀ g₀ + (d₀ * g) * EuclideanDomain.gcdB f₀ g₀ := by ring
      _ = f₀ * EuclideanDomain.gcdA f₀ g₀ + g₀ * EuclideanDomain.gcdB f₀ g₀ := by rw [hf_eq, hg_eq]
      _ = d₀ * 1 := by rw [hbez, mul_one]
  have hu_eq : u * algebraMap (Polynomial ℂ) (punctP1 mu) g =
      algebraMap (Polynomial ℂ) (punctP1 mu) f := by
    have h1 : algebraMap (Polynomial ℂ) (punctP1 mu) d₀ *
        (u * algebraMap (Polynomial ℂ) (punctP1 mu) g) =
        algebraMap (Polynomial ℂ) (punctP1 mu) d₀ *
        algebraMap (Polynomial ℂ) (punctP1 mu) f := by
      calc algebraMap _ _ d₀ * (u * algebraMap _ _ g)
          = u * algebraMap _ _ (d₀ * g) := by rw [map_mul]; ring
        _ = u * algebraMap _ _ g₀ := by rw [hg_eq]
        _ = algebraMap _ _ f₀ := huf₀
        _ = algebraMap _ _ (d₀ * f) := by rw [hf_eq]
        _ = algebraMap _ _ d₀ * algebraMap _ _ f := by rw [map_mul]
    have hd_ne' : algebraMap (Polynomial ℂ) (punctP1 mu) d₀ ≠ 0 :=
      fun h => hd₀ne (halg_inj (by rwa [map_zero]))
    exact mul_left_cancel₀ hd_ne' h1
  have hunit_dvd : ∀ p : Polynomial ℂ, IsCoprime p g →
      IsUnit (u * algebraMap _ _ g - (algebraMap _ _ g * 0)) → True := fun _ _ _ => trivial
  have hdvd_of_unit : ∀ (c : ℂ), IsUnit (u - algebraMap (Polynomial ℂ) (punctP1 mu) (Polynomial.C c)) →
      ∃ k : ℕ, (f - Polynomial.C c * g) ∣ P ^ k := by
    intro c ⟨w, hw⟩
    obtain ⟨⟨q, ⟨h, hhmem⟩⟩, hwinv⟩ := IsLocalization.surj (Submonoid.powers P) ((w⁻¹ : (punctP1 mu)ˣ) : punctP1 mu)
    obtain ⟨k, hk⟩ := hhmem
    have hprod : (f - Polynomial.C c * g) * q = g * h := by
      apply halg_inj
      simp only [map_mul, map_sub]
      have h1 : (algebraMap (Polynomial ℂ) (punctP1 mu) f -
          algebraMap _ _ (Polynomial.C c) * algebraMap _ _ g) =
          (u - algebraMap _ _ (Polynomial.C c)) * algebraMap _ _ g := by
        rw [← hu_eq]; ring
      rw [h1, ← hw]
      calc (w : punctP1 mu) * algebraMap _ _ g * algebraMap _ _ q
          = algebraMap _ _ g * ((w : punctP1 mu) * algebraMap _ _ q) := by ring
        _ = algebraMap _ _ g * ((w : punctP1 mu) * (((w⁻¹ : (punctP1 mu)ˣ) : punctP1 mu) * algebraMap _ _ h)) := by
            rw [hwinv]
        _ = algebraMap _ _ g * algebraMap _ _ h := by
            rw [← mul_assoc (w : punctP1 mu), Units.mul_inv, one_mul]
    have hcop' : IsCoprime (f - Polynomial.C c * g) g := by
      obtain ⟨s, t, hst⟩ := hcop
      exact ⟨s, t + s * Polynomial.C c, by linear_combination hst⟩
    have hdvd : (f - Polynomial.C c * g) ∣ h :=
      hcop'.dvd_of_dvd_mul_left ⟨q, hprod.symm⟩
    exact ⟨k, by rwa [show P ^ k = h from hk]⟩
  have hQ_unit : ∀ c ∈ ({0, 1, lam} : Finset ℂ),
      IsUnit (algebraMap (Polynomial ℂ) (punctP1 lam) (Polynomial.X - Polynomial.C c)) := by
    intro c hc
    have hdiv : (Polynomial.X - Polynomial.C c) ∣
        (Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C lam)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by simp) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by simp) _) _
      · exact dvd_mul_left _ _
    obtain ⟨r, hr⟩ := hdiv
    have huQ : IsUnit (algebraMap (Polynomial ℂ) (punctP1 lam)
        (Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C lam))) :=
      IsLocalization.map_units (punctP1 lam) ⟨_, Submonoid.mem_powers _⟩
    have huQ' : IsUnit (algebraMap (Polynomial ℂ) (punctP1 lam) (Polynomial.X - Polynomial.C c) *
        algebraMap (Polynomial ℂ) (punctP1 lam) r) := by
      have hmul : algebraMap (Polynomial ℂ) (punctP1 lam) (Polynomial.X - Polynomial.C c) *
          algebraMap (Polynomial ℂ) (punctP1 lam) r =
          algebraMap (Polynomial ℂ) (punctP1 lam)
            (Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C lam)) := by
        rw [← map_mul, ← hr]
      rwa [hmul]
    exact isUnit_of_mul_isUnit_left huQ'
  have hfg_dvd : ∀ c ∈ ({0, 1, lam} : Finset ℂ), ∃ k : ℕ, (f - Polynomial.C c * g) ∣ P ^ k := by
    intro c hc
    refine hdvd_of_unit c ?_
    have hmap := (hQ_unit c hc).map φ.toRingHom
    have hcomm : φ (algebraMap (Polynomial ℂ) (punctP1 lam) (Polynomial.X - Polynomial.C c)) =
        u - algebraMap (Polynomial ℂ) (punctP1 mu) (Polynomial.C c) := by
      have h1 : algebraMap (Polynomial ℂ) (punctP1 lam) (Polynomial.X - Polynomial.C c) =
          algebraMap (Polynomial ℂ) (punctP1 lam) Polynomial.X -
          algebraMap (Polynomial ℂ) (punctP1 lam) (Polynomial.C c) := map_sub _ _ _
      rw [h1, map_sub]
      congr 1
      change φ (algebraMap ℂ (punctP1 lam) c) = algebraMap ℂ (punctP1 mu) c
      exact φ.commutes c
    change IsUnit (φ (algebraMap (Polynomial ℂ) (punctP1 lam) (Polynomial.X - Polynomial.C c))) at hmap
    rwa [hcomm] at hmap
  have hg_dvd : ∃ k : ℕ, g ∣ P ^ k := ⟨k₀, by rw [show P ^ k₀ = g₀ from hk₀, ← hg_eq]; exact dvd_mul_left g d₀⟩
  have hf_dvd : ∃ k : ℕ, f ∣ P ^ k := by simpa using hfg_dvd 0 (by simp)
  have hf1_dvd : ∃ k : ℕ, (f - g) ∣ P ^ k := by simpa using hfg_dvd 1 (by simp)
  have hfl_dvd : ∃ k : ℕ, (f - Polynomial.C lam * g) ∣ P ^ k := hfg_dvd lam (by simp)
  have hfne : f ≠ 0 := by
    obtain ⟨k, hd⟩ := hf_dvd
    intro h0; rw [h0] at hd; exact pow_ne_zero k hPne (zero_dvd_iff.mp hd)
  have hf1ne : f - g ≠ 0 := by
    obtain ⟨k, hd⟩ := hf1_dvd
    intro h0; rw [h0] at hd; exact pow_ne_zero k hPne (zero_dvd_iff.mp hd)
  have hflne : f - Polynomial.C lam * g ≠ 0 := by
    obtain ⟨k, hd⟩ := hfl_dvd
    intro h0; rw [h0] at hd; exact pow_ne_zero k hPne (zero_dvd_iff.mp hd)
  set W : Polynomial ℂ := f.derivative * g - f * g.derivative
  have hWne : W ≠ 0 := by
    intro hW0
    have heq : f.derivative * g = f * g.derivative := sub_eq_zero.mp hW0
    have hfd : f ∣ f.derivative := hcop.dvd_of_dvd_mul_right ⟨g.derivative, heq⟩
    have hfder0 : f.derivative = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hfd hne
      have hpos : f.natDegree ≠ 0 := fun h0 => hne (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0]; simp)
      have hlt := Polynomial.natDegree_derivative_lt hpos
      omega
    have hgd : g ∣ g.derivative := hcop.symm.dvd_of_dvd_mul_right ⟨f.derivative, by linear_combination -heq⟩
    have hgder0 : g.derivative = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hgd hne
      have hpos : g.natDegree ≠ 0 := fun h0 => hne (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0]; simp)
      have hlt := Polynomial.natDegree_derivative_lt hpos
      omega
    have hfdeg : f.natDegree = 0 := by
      by_contra hpos
      have hc := congrArg (fun p : Polynomial ℂ => p.coeff (f.natDegree - 1)) hfder0
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos)] at hc
      have hcast : ((f.natDegree - 1 : ℕ) : ℂ) + 1 = (f.natDegree : ℂ) := by
        exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos)
      rw [hcast] at hc
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hfne) (Nat.cast_ne_zero.mpr hpos) hc
    have hgdeg : g.natDegree = 0 := by
      by_contra hpos
      have hc := congrArg (fun p : Polynomial ℂ => p.coeff (g.natDegree - 1)) hgder0
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos)] at hc
      have hcast : ((g.natDegree - 1 : ℕ) : ℂ) + 1 = (g.natDegree : ℂ) := by
        exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos)
      rw [hcast] at hc
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hgne) (Nat.cast_ne_zero.mpr hpos) hc
    have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hfdeg
    have hgC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hgdeg
    let c : ℂ := f.coeff 0 / g.coeff 0
    have hgc : g.coeff 0 ≠ 0 := fun h => hgne (by rw [hgC, h, map_zero])
    have hfgc : f = Polynomial.C c * g := by
      rw [hfC, hgC, ← map_mul]; congr 1; simp [c, div_mul_cancel₀ _ hgc]
    have huc : u = algebraMap (Polynomial ℂ) (punctP1 mu) (Polynomial.C c) := by
      apply mul_right_cancel₀ (show algebraMap (Polynomial ℂ) (punctP1 mu) g ≠ 0 from
        fun h => hgne (halg_inj (by rwa [map_zero])))
      rw [hu_eq, hfgc, map_mul]
    have hXc : (Polynomial.X : Polynomial ℂ) = Polynomial.C c := by
      apply halg_inj_l
      apply φ.injective
      change u = φ (algebraMap ℂ (punctP1 lam) c)
      rw [φ.commutes c]; exact huc
    have := congrArg Polynomial.natDegree hXc
    simp at this
  let ps : Fin 4 → Polynomial ℂ := ![f, g, f - g, f - Polynomial.C lam * g]
  have hps_ne : ∀ i : Fin 4, ps i ≠ 0 := fun i => by
    fin_cases i <;> assumption
  have hps_sub : ∀ i : Fin 4, (ps i).roots.toFinset ⊆ ({0, 1, mu} : Finset ℂ) := fun i => by
    fin_cases i
    · exact roots_subset_triple hf_dvd
    · exact roots_subset_triple hg_dvd
    · exact roots_subset_triple hf1_dvd
    · exact roots_subset_triple hfl_dvd
  have hps_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (ps i).roots.toFinset (ps j).roots.toFinset := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro r hi hj
    have hri : (ps i).eval r = 0 := (Polynomial.mem_roots (hps_ne i)).mp (Multiset.mem_toFinset.mp hi)
    have hrj : (ps j).eval r = 0 := (Polynomial.mem_roots (hps_ne j)).mp (Multiset.mem_toFinset.mp hj)
    obtain ⟨s, t, hst⟩ := hcop
    have hev1 : s.eval r * f.eval r + t.eval r * g.eval r = 1 := by
      have := congrArg (Polynomial.eval r) hst; simpa using this
    have hfg_contra : f.eval r = 0 → g.eval r = 0 → False := fun h1 h2 => by
      simp [h1, h2] at hev1
    have hps_eq : ∀ x : Fin 4, (ps x).eval r = 0 →
        (x = 0 ∧ f.eval r = 0) ∨ (x = 1 ∧ g.eval r = 0) ∨
        (x = 2 ∧ f.eval r = g.eval r) ∨ (x = 3 ∧ f.eval r = lam * g.eval r) := by
      intro x hx
      fin_cases x
      · left; exact ⟨rfl, hx⟩
      · right; left; exact ⟨rfl, hx⟩
      · right; right; left
        exact ⟨rfl, sub_eq_zero.mp (by simpa [ps] using hx)⟩
      · right; right; right
        exact ⟨rfl, sub_eq_zero.mp (by simpa [ps] using hx)⟩
    rcases hps_eq i hri with ⟨rfl, hi'⟩ | ⟨rfl, hi'⟩ | ⟨rfl, hi'⟩ | ⟨rfl, hi'⟩ <;>
      rcases hps_eq j hrj with ⟨rfl, hj'⟩ | ⟨rfl, hj'⟩ | ⟨rfl, hj'⟩ | ⟨rfl, hj'⟩
    · exact absurd rfl hij
    · exact hfg_contra hi' hj'
    · exact hfg_contra hi' (by linear_combination hi' - hj')
    · exact hfg_contra hi' ((mul_eq_zero.mp (by linear_combination hi' - hj' : lam * g.eval r = 0)).resolve_left hlam0)
    · exact hfg_contra hj' hi'
    · exact absurd rfl hij
    · exact hfg_contra (by linear_combination hj' + hi') hi'
    · exact hfg_contra (by linear_combination hj' + lam * hi') hi'
    · exact hfg_contra hj' (by linear_combination hj' - hi')
    · exact hfg_contra (by linear_combination hi' + hj') hj'
    · exact absurd rfl hij
    · have hg0 : g.eval r = 0 := (mul_eq_zero.mp (by linear_combination hi' - hj' : (lam - 1) * g.eval r = 0)).resolve_left (sub_ne_zero.mpr hlam1)
      exact hfg_contra (by linear_combination hi' + hg0) hg0
    · exact hfg_contra hj' ((mul_eq_zero.mp (by linear_combination hj' - hi' : lam * g.eval r = 0)).resolve_left hlam0)
    · exact hfg_contra (by linear_combination hi' + lam * hj') hj'
    · have hg0 : g.eval r = 0 := (mul_eq_zero.mp (by linear_combination hj' - hi' : (lam - 1) * g.eval r = 0)).resolve_left (sub_ne_zero.mpr hlam1)
      exact hfg_contra (by linear_combination hj' + hg0) hg0
    · exact absurd rfl hij
  have hcard_sum : ∑ i : Fin 4, (ps i).roots.toFinset.card ≤ 3 := by
    have hunion : (Finset.univ.biUnion fun i : Fin 4 => (ps i).roots.toFinset) ⊆ ({0, 1, mu} : Finset ℂ) := by
      rw [Finset.biUnion_subset]; intro i _; exact hps_sub i
    have hcard_u : (Finset.univ.biUnion fun i : Fin 4 => (ps i).roots.toFinset).card =
        ∑ i : Fin 4, (ps i).roots.toFinset.card :=
      Finset.card_biUnion fun i _ j _ hij => hps_disj i j hij
    rw [← hcard_u]
    exact (Finset.card_le_card hunion).trans (by
      calc ({0, 1, mu} : Finset ℂ).card ≤ ({1, mu} : Finset ℂ).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({mu} : Finset ℂ).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 3 := by simp)
  have hdvd_W_i : ∀ i : Fin 4, ∀ r : ℂ,
      (Polynomial.X - Polynomial.C r) ^ ((ps i).rootMultiplicity r - 1) ∣ W := by
    intro i r
    fin_cases i
    · exact poly_wronskian_dvd hfne f g 0 (by simp)
    · have h := poly_wronskian_dvd (r := r) hgne g f 0 (by simp)
      have hneg : g.derivative * f - g * f.derivative = -W := by simp [W]; ring
      rw [hneg, dvd_neg] at h; exact h
    · exact poly_wronskian_dvd hf1ne f g 1 (by simp)
    · exact poly_wronskian_dvd hflne f g lam (by simp)
  have hprod_dvd : (∏ i : Fin 4, ∏ r ∈ (ps i).roots.toFinset,
      (Polynomial.X - Polynomial.C r) ^ ((ps i).rootMultiplicity r - 1)) ∣ W := by
    refine Finset.prod_dvd_of_coprime ?_ fun i _ => ?_
    · intro i _ j _ hij
      refine IsCoprime.prod_left fun r₁ hr₁ => IsCoprime.prod_right fun r₂ hr₂ => ?_
      have hne : r₁ ≠ r₂ := fun h => by
        subst h; exact Finset.disjoint_left.mp (hps_disj i j hij) hr₁ hr₂
      refine IsCoprime.pow ?_
      exact ⟨Polynomial.C (r₂ - r₁)⁻¹, -Polynomial.C (r₂ - r₁)⁻¹, by
        have hsub : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hne.symm
        calc Polynomial.C (r₂ - r₁)⁻¹ * (Polynomial.X - Polynomial.C r₁) +
              (-Polynomial.C (r₂ - r₁)⁻¹) * (Polynomial.X - Polynomial.C r₂)
            = Polynomial.C (r₂ - r₁)⁻¹ * Polynomial.C (r₂ - r₁) := by simp only [map_sub]; ring
          _ = Polynomial.C ((r₂ - r₁)⁻¹ * (r₂ - r₁)) := by rw [← map_mul]
          _ = 1 := by simp [hsub]⟩
    · refine Finset.prod_dvd_of_coprime ?_ fun r _ => hdvd_W_i i r
      intro r₁ _ r₂ _ hne
      refine IsCoprime.pow ?_
      exact ⟨Polynomial.C (r₂ - r₁)⁻¹, -Polynomial.C (r₂ - r₁)⁻¹, by
        have hsub : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hne.symm
        calc Polynomial.C (r₂ - r₁)⁻¹ * (Polynomial.X - Polynomial.C r₁) +
              (-Polynomial.C (r₂ - r₁)⁻¹) * (Polynomial.X - Polynomial.C r₂)
            = Polynomial.C (r₂ - r₁)⁻¹ * Polynomial.C (r₂ - r₁) := by simp only [map_sub]; ring
          _ = Polynomial.C ((r₂ - r₁)⁻¹ * (r₂ - r₁)) := by rw [← map_mul]
          _ = 1 := by simp [hsub]⟩
  have hdeg_ineq : ∑ i : Fin 4, ((ps i).natDegree - (ps i).roots.toFinset.card) ≤ W.natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hWne
    have hprod_deg : (∏ i : Fin 4, ∏ r ∈ (ps i).roots.toFinset,
        (Polynomial.X - Polynomial.C r) ^ ((ps i).rootMultiplicity r - 1)).natDegree =
        ∑ i : Fin 4, ∑ r ∈ (ps i).roots.toFinset, ((ps i).rootMultiplicity r - 1) := by
      rw [Polynomial.natDegree_prod _ _ (fun i _ => Finset.prod_ne_zero_iff.mpr fun r _ =>
        pow_ne_zero _ (Polynomial.X_sub_C_ne_zero r))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.natDegree_prod _ _ (fun r _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero r))]
      refine Finset.sum_congr rfl fun r _ => by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    rw [hprod_deg] at hle
    exact le_trans (Finset.sum_le_sum fun i _ => natDegree_sub_card_roots_le_sum (hps_ne i)) hle
  have hsum_deg_le : ∑ i : Fin 4, (ps i).natDegree ≤ W.natDegree + 3 := by
    have hsub : ∑ i : Fin 4, (ps i).natDegree - ∑ i : Fin 4, (ps i).roots.toFinset.card ≤
        ∑ i : Fin 4, ((ps i).natDegree - (ps i).roots.toFinset.card) := by
      apply Nat.sub_le_of_le_add
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by omega
    omega
  rw [Fin.sum_univ_four] at hsum_deg_le
  change f.natDegree + g.natDegree + (f - g).natDegree + (f - Polynomial.C lam * g).natDegree ≤
    W.natDegree + 3 at hsum_deg_le
  have hdeg_le_1 : f.natDegree ≤ 1 ∧ g.natDegree ≤ 1 := by
    rcases lt_trichotomy f.natDegree g.natDegree with hlt | heq | hgt
    · have h1 : (f - g).natDegree = g.natDegree := by
        rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_right_of_natDegree_lt (by simpa using hlt),
          Polynomial.natDegree_neg]
      have h2 : (f - Polynomial.C lam * g).natDegree = g.natDegree := by
        rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_right_of_natDegree_lt]
        · rw [Polynomial.natDegree_neg, Polynomial.natDegree_C_mul hlam0]
        · rw [Polynomial.natDegree_neg, Polynomial.natDegree_C_mul hlam0]; exact hlt
      have hWdeg : W.natDegree ≤ f.natDegree + g.natDegree - 1 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · by_cases hf0 : f.natDegree = 0
          · rw [Polynomial.derivative_eq_zero.mpr hf0, zero_mul, Polynomial.natDegree_zero]; omega
          · refine le_trans Polynomial.natDegree_mul_le ?_
            have := Polynomial.natDegree_derivative_le f; omega
        · refine le_trans Polynomial.natDegree_mul_le ?_
          have := Polynomial.natDegree_derivative_le g; omega
      omega
    · have hWdeg : W.natDegree ≤ 2 * f.natDegree - 2 := by
        by_cases h0 : f.natDegree = 0
        · exfalso
          have hfder : f.derivative = 0 := Polynomial.derivative_eq_zero.mpr h0
          have hgder : g.derivative = 0 := Polynomial.derivative_eq_zero.mpr (by omega)
          exact hWne (by simp [W, hfder, hgder])
        · have hle1 : W.natDegree ≤ 2 * f.natDegree - 1 := by
            refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
            · refine le_trans Polynomial.natDegree_mul_le ?_
              have := Polynomial.natDegree_derivative_le f; omega
            · refine le_trans Polynomial.natDegree_mul_le ?_
              have := Polynomial.natDegree_derivative_le g; omega
          have hcoeff0 : W.coeff (2 * f.natDegree - 1) = 0 := by
            change (f.derivative * g - f * g.derivative).coeff (2 * f.natDegree - 1) = 0
            rw [Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_mul]
            have hsum1 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (2 * f.natDegree - 1),
                f.derivative.coeff x.1 * g.coeff x.2 =
                f.derivative.coeff (f.natDegree - 1) * g.coeff f.natDegree := by
              rw [Finset.sum_eq_single (f.natDegree - 1, f.natDegree)]
              · intro ⟨a, b⟩ hab hne
                have hsum : a + b = 2 * f.natDegree - 1 :=
                  Finset.HasAntidiagonal.mem_antidiagonal.mp hab
                by_cases ha : f.natDegree - 1 < a
                · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
                    (lt_of_le_of_lt (Polynomial.natDegree_derivative_le f) ha), zero_mul]
                · have hb : g.natDegree < b := by
                    by_contra hle; push Not at hle
                    apply hne; exact Prod.ext (by omega) (by omega)
                  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hb, mul_zero]
              · intro hnot
                exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hnot
            have hsum2 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (2 * f.natDegree - 1),
                f.coeff x.1 * g.derivative.coeff x.2 =
                f.coeff f.natDegree * g.derivative.coeff (f.natDegree - 1) := by
              rw [Finset.sum_eq_single (f.natDegree, f.natDegree - 1)]
              · intro ⟨a, b⟩ hab hne
                have hsum : a + b = 2 * f.natDegree - 1 :=
                  Finset.HasAntidiagonal.mem_antidiagonal.mp hab
                by_cases hb : f.natDegree - 1 < b
                · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
                    (lt_of_le_of_lt (Polynomial.natDegree_derivative_le g) (by omega)), mul_zero]
                · have ha : f.natDegree < a := by
                    by_contra hle; push Not at hle
                    apply hne; exact Prod.ext (by omega) (by omega)
                  rw [Polynomial.coeff_eq_zero_of_natDegree_lt ha, zero_mul]
              · intro hnot
                exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hnot
            rw [hsum1, hsum2, Polynomial.coeff_derivative, Polynomial.coeff_derivative,
              show f.natDegree - 1 + 1 = f.natDegree by omega]
            ring
          have hlt_top : W.natDegree ≠ 2 * f.natDegree - 1 := fun h =>
            (Polynomial.leadingCoeff_ne_zero.mpr hWne) (by rw [Polynomial.leadingCoeff, h]; exact hcoeff0)
          omega
      have hor : (f - g).natDegree = f.natDegree ∨ (f - Polynomial.C lam * g).natDegree = f.natDegree := by
        by_contra h
        push Not at h
        have hc1 : (f - g).coeff f.natDegree = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne
            (le_trans (Polynomial.natDegree_sub_le _ _) (by omega)) h.1)
        have hc2 : (f - Polynomial.C lam * g).coeff f.natDegree = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne
            (le_trans (Polynomial.natDegree_sub_le _ _) (max_le le_rfl (by
              rw [Polynomial.natDegree_C_mul hlam0]; omega))) h.2)
        rw [Polynomial.coeff_sub, sub_eq_zero] at hc1
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, sub_eq_zero] at hc2
        have hglc : g.coeff f.natDegree ≠ 0 := by
          rw [heq]; exact Polynomial.leadingCoeff_ne_zero.mpr hgne
        have : (1 - lam) * g.coeff f.natDegree = 0 := by linear_combination hc2 - hc1
        exact (mul_eq_zero.mp this).elim (fun h1 => hlam1 (by linear_combination -h1)) hglc
      omega
    · have h1 : (f - g).natDegree = f.natDegree := by
        rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hgt)]
      have h2 : (f - Polynomial.C lam * g).natDegree = f.natDegree := by
        rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        rw [Polynomial.natDegree_neg, Polynomial.natDegree_C_mul hlam0]; exact hgt
      have hWdeg : W.natDegree ≤ f.natDegree + g.natDegree - 1 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · refine le_trans Polynomial.natDegree_mul_le ?_
          have := Polynomial.natDegree_derivative_le f; omega
        · by_cases hg0 : g.natDegree = 0
          · rw [Polynomial.derivative_eq_zero.mpr hg0, mul_zero, Polynomial.natDegree_zero]; omega
          · refine le_trans Polynomial.natDegree_mul_le ?_
            have := Polynomial.natDegree_derivative_le g; omega
      omega
  obtain ⟨rf, hrfm, hrf⟩ := lin_root_spec hfne hdeg_le_1.1 (hps_sub 0)
  obtain ⟨rg, hrgm, hrg⟩ := lin_root_spec hgne hdeg_le_1.2 (hps_sub 1)
  obtain ⟨r1, hr1m, hr1⟩ := lin_root_spec hf1ne (le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg_le_1.1 hdeg_le_1.2)) (hps_sub 2)
  obtain ⟨rl, hrlm, hrl⟩ := lin_root_spec hflne (le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg_le_1.1 (by rw [Polynomial.natDegree_C_mul hlam0]; exact hdeg_le_1.2))) (hps_sub 3)
  have hdet : f.coeff 1 * g.coeff 0 - f.coeff 0 * g.coeff 1 ≠ 0 := by
    intro h0
    have hf_eq' : f = Polynomial.C (f.coeff 0) + Polynomial.C (f.coeff 1) * Polynomial.X := by
      ext n; cases n with
      | zero => simp
      | succ n => cases n with
        | zero => simp
        | succ n => simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show f.natDegree < n + 2 by omega)]
    have hg_eq' : g = Polynomial.C (g.coeff 0) + Polynomial.C (g.coeff 1) * Polynomial.X := by
      ext n; cases n with
      | zero => simp
      | succ n => cases n with
        | zero => simp
        | succ n => simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show g.natDegree < n + 2 by omega)]
    apply hWne
    let a0 : ℂ := f.coeff 0
    let a1 : ℂ := f.coeff 1
    let b0 : ℂ := g.coeff 0
    let b1 : ℂ := g.coeff 1
    have hf_ab : f = Polynomial.C a0 + Polynomial.C a1 * Polynomial.X := hf_eq'
    have hg_ab : g = Polynomial.C b0 + Polynomial.C b1 * Polynomial.X := hg_eq'
    have hfd : f.derivative = Polynomial.C a1 := by
      rw [hf_ab]; simp [Polynomial.derivative_add, Polynomial.derivative_C,
        Polynomial.derivative_mul, Polynomial.derivative_X]
    have hgd : g.derivative = Polynomial.C b1 := by
      rw [hg_ab]; simp [Polynomial.derivative_add, Polynomial.derivative_C,
        Polynomial.derivative_mul, Polynomial.derivative_X]
    change f.derivative * g - f * g.derivative = 0
    rw [hfd, hgd, hf_ab, hg_ab]
    have : Polynomial.C a1 * (Polynomial.C b0 + Polynomial.C b1 * Polynomial.X) -
        (Polynomial.C a0 + Polynomial.C a1 * Polynomial.X) * Polynomial.C b1 =
        Polynomial.C (a1 * b0 - a0 * b1) := by
      simp only [map_sub, map_mul]; ring
    rw [this, show a1 * b0 - a0 * b1 = 0 from h0, map_zero]
  have hroot_mem : ∀ i : Fin 4, ∀ r : ℂ, (ps i).coeff 0 + (ps i).coeff 1 * r = 0 →
      (ps i).coeff 1 ≠ 0 → r ∈ (ps i).roots.toFinset := by
    intro i r hr h1
    have hd : (ps i).natDegree ≤ 1 := by
      fin_cases i
      · exact hdeg_le_1.1
      · exact hdeg_le_1.2
      · exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg_le_1.1 hdeg_le_1.2)
      · exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg_le_1.1 (by rw [Polynomial.natDegree_C_mul hlam0]; exact hdeg_le_1.2))
    have hpeq : ps i = Polynomial.C ((ps i).coeff 0) + Polynomial.C ((ps i).coeff 1) * Polynomial.X := by
      ext n; cases n with
      | zero => simp
      | succ n => cases n with
        | zero => simp
        | succ n => simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show (ps i).natDegree < n + 2 by omega)]
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hps_ne i)).mpr (by
      change (ps i).eval r = 0; rw [hpeq]; simpa using hr))
  have hdist : ∀ (i j : Fin 4) (ri rj : Option ℂ), i ≠ j →
      (match ri with | some x => (ps i).coeff 0 + (ps i).coeff 1 * x = 0 ∧ (ps i).coeff 1 ≠ 0 | none => (ps i).coeff 1 = 0) →
      (match rj with | some x => (ps j).coeff 0 + (ps j).coeff 1 * x = 0 ∧ (ps j).coeff 1 ≠ 0 | none => (ps j).coeff 1 = 0) →
      ri ≠ rj := by
    intro i j ri rj hij hi hj heq
    subst heq
    cases ri with
    | none =>
      simp only at hi hj
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change f.coeff 1 = 0 at hi; change g.coeff 1 = 0 at hj
        exact hdet (by rw [hi, hj]; ring)
      · change f.coeff 1 = 0 at hi; change (f - g).coeff 1 = 0 at hj
        rw [Polynomial.coeff_sub] at hj
        have hg1 : g.coeff 1 = 0 := by linear_combination hi - hj
        exact hdet (by rw [hi, hg1]; ring)
      · change f.coeff 1 = 0 at hi; change (f - Polynomial.C lam * g).coeff 1 = 0 at hj
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hj
        have hg1 : g.coeff 1 = 0 := (mul_eq_zero.mp (by linear_combination hi - hj)).resolve_left hlam0
        exact hdet (by rw [hi, hg1]; ring)
      · change g.coeff 1 = 0 at hi; change f.coeff 1 = 0 at hj
        exact hdet (by rw [hi, hj]; ring)
      · exact absurd rfl hij
      · change g.coeff 1 = 0 at hi; change (f - g).coeff 1 = 0 at hj
        rw [Polynomial.coeff_sub] at hj
        have hf1 : f.coeff 1 = 0 := by linear_combination hj + hi
        exact hdet (by rw [hi, hf1]; ring)
      · change g.coeff 1 = 0 at hi; change (f - Polynomial.C lam * g).coeff 1 = 0 at hj
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hj
        have hf1 : f.coeff 1 = 0 := by linear_combination hj + lam * hi
        exact hdet (by rw [hi, hf1]; ring)
      · change (f - g).coeff 1 = 0 at hi; change f.coeff 1 = 0 at hj
        rw [Polynomial.coeff_sub] at hi
        have hg1 : g.coeff 1 = 0 := by linear_combination hj - hi
        exact hdet (by rw [hj, hg1]; ring)
      · change (f - g).coeff 1 = 0 at hi; change g.coeff 1 = 0 at hj
        rw [Polynomial.coeff_sub] at hi
        have hf1 : f.coeff 1 = 0 := by linear_combination hi + hj
        exact hdet (by rw [hj, hf1]; ring)
      · exact absurd rfl hij
      · change (f - g).coeff 1 = 0 at hi; change (f - Polynomial.C lam * g).coeff 1 = 0 at hj
        rw [Polynomial.coeff_sub] at hi
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hj
        have hg1 : g.coeff 1 = 0 := (mul_eq_zero.mp (by linear_combination hi - hj)).resolve_left (sub_ne_zero.mpr hlam1)
        have hf1 : f.coeff 1 = 0 := by linear_combination hi + hg1
        exact hdet (by rw [hf1, hg1]; ring)
      · change (f - Polynomial.C lam * g).coeff 1 = 0 at hi; change f.coeff 1 = 0 at hj
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hi
        have hg1 : g.coeff 1 = 0 := (mul_eq_zero.mp (by linear_combination hj - hi)).resolve_left hlam0
        exact hdet (by rw [hj, hg1]; ring)
      · change (f - Polynomial.C lam * g).coeff 1 = 0 at hi; change g.coeff 1 = 0 at hj
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hi
        have hf1 : f.coeff 1 = 0 := by linear_combination hi + lam * hj
        exact hdet (by rw [hj, hf1]; ring)
      · change (f - Polynomial.C lam * g).coeff 1 = 0 at hi; change (f - g).coeff 1 = 0 at hj
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hi
        rw [Polynomial.coeff_sub] at hj
        have hg1 : g.coeff 1 = 0 := (mul_eq_zero.mp (by linear_combination hj - hi)).resolve_left (sub_ne_zero.mpr hlam1)
        have hf1 : f.coeff 1 = 0 := by linear_combination hj + hg1
        exact hdet (by rw [hf1, hg1]; ring)
      · exact absurd rfl hij
    | some x =>
      simp only at hi hj
      exact Finset.disjoint_left.mp (hps_disj i j hij) (hroot_mem i x hi.1 hi.2) (hroot_mem j x hj.1 hj.2)
  have hmemS : ∀ r : Option ℂ,
      (match r with | some x => x ∈ ({0, 1, mu} : Finset ℂ) | none => True) → r ∈ S := by
    intro r hr; cases r with
    | none => simp [S]
    | some x => simp only [Finset.mem_insert, Finset.mem_singleton] at hr; simp [S, hr]
  have hcr : crVal rf rg r1 rl = lam := by
    refine crVal_of_lin hdet rf rg r1 rl ?_ ?_ ?_ ?_
      (hdist 0 1 rf rg (by decide) hrf hrg)
      (hdist 0 2 rf r1 (by decide) hrf hr1)
      (hdist 0 3 rf rl (by decide) hrf hrl)
      (hdist 1 2 rg r1 (by decide) hrg hr1)
      (hdist 1 3 rg rl (by decide) hrg hrl)
      (hdist 2 3 r1 rl (by decide) hr1 hrl)
    · cases rf with | none => exact hrf | some x => exact hrf.1
    · cases rg with | none => exact hrg | some x => exact hrg.1
    · cases r1 with
      | none => simpa [ps, sub_eq_zero] using hr1
      | some x =>
        have := hr1.1; simp only [ps, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Polynomial.coeff_sub] at this; linear_combination this
    · cases rl with
      | none =>
        have := hrl; simp only [ps, Matrix.cons_val, Polynomial.coeff_sub,
          Polynomial.coeff_C_mul] at this; linear_combination this
      | some x =>
        have := hrl.1; simp only [ps, Matrix.cons_val, Polynomial.coeff_sub,
          Polynomial.coeff_C_mul] at this; linear_combination this
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨(rf, rg, r1, rl),
    Finset.mem_product.mpr ⟨hmemS rf hrfm, Finset.mem_product.mpr ⟨hmemS rg hrgm,
      Finset.mem_product.mpr ⟨hmemS r1 hr1m, hmemS rl hrlm⟩⟩⟩,
    hcr⟩

private lemma evalList_neg {A : Type*} [AddCommGroup A] {S : Set A}
    (xs : List (S ⊕ S)) :
    ((xs.map fun s => match s with | Sum.inl a => Sum.inr a | Sum.inr a => Sum.inl a).reverse.map
      fun s => match s with | Sum.inl x => (x.1 : A) | Sum.inr x => -x.1).sum =
      -(xs.map fun s => match s with | Sum.inl x => (x.1 : A) | Sum.inr x => -x.1).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.reverse_cons, List.map_append, List.sum_append,
      List.sum_cons, List.map_nil, List.sum_nil, add_zero]
    rw [ih]
    cases a with
    | inl x => simp only [neg_add_rev, add_comm]
    | inr x => simp only [neg_add_rev, add_comm, neg_neg]

end OMA.P_mo_322937

theorem OMA.solution : type_of% @OMA.S_mo_322937.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ _ G _ cls hiso hempty hscissor hgen
    have : Countable (OMA.S_mo_322937.AffPres k) := OMA.P_mo_322937.countable_affPres k
    let Sgen : Set G := { g | ∃ (p : OMA.S_mo_322937.AffPres k)
      (hC : CompactSpace (AlgebraicGeometry.Spec (CommRingCat.of (OMA.S_mo_322937.affAlg p))))
      (hL : AlgebraicGeometry.LocallyOfFiniteType
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k (OMA.S_mo_322937.affAlg p))))),
      cls _ _ hC hL = g }
    have hSgen_ct : Sgen.Countable := by
      let f : OMA.S_mo_322937.AffPres k → G := fun p =>
        cls _ _ inferInstance
          ((AlgebraicGeometry.HasRingHomProperty.Spec_iff
            (P := @AlgebraicGeometry.LocallyOfFiniteType)
            (φ := CommRingCat.ofHom (algebraMap k (OMA.S_mo_322937.affAlg p)))).mpr
            (RingHom.finiteType_algebraMap.mpr (by
              haveI : Algebra.FiniteType k (MvPolynomial (Fin p.1) k) := inferInstance
              exact Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _)
                Ideal.Quotient.mk_surjective)))
      refine (Set.countable_range f).mono ?_
      rintro g ⟨p, hC, hL, rfl⟩
      exact ⟨p, rfl⟩
    let H : AddSubgroup G := AddSubgroup.closure Sgen
    have hH_top : H = ⊤ := by
      apply top_unique
      rw [← hgen, AddSubgroup.closure_le]
      rintro g ⟨X, f, hX, hL, rfl⟩
      have hcov : ∃ (m : ℕ) (U : Fin m → X.Opens),
          (∀ i, AlgebraicGeometry.IsAffineOpen (U i)) ∧ (∀ x : X, ∃ i, x ∈ U i) := by
        have hcov_pt : ∀ x : X, ∃ U : X.Opens, AlgebraicGeometry.IsAffineOpen U ∧ x ∈ U := fun x => by
          obtain ⟨_, ⟨U, hUaff, rfl⟩, hxU, _⟩ := X.isBasis_affineOpens.mem_nhds_iff.mp
            (Filter.univ_mem : Set.univ ∈ nhds x)
          exact ⟨U, hUaff, hxU⟩
        let Uall : X → X.Opens := fun x => (hcov_pt x).choose
        have hUall : ∀ x, AlgebraicGeometry.IsAffineOpen (Uall x) := fun x => (hcov_pt x).choose_spec.1
        obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (Uall x : Set X))
          (fun x => (Uall x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, (hcov_pt x).choose_spec.2⟩)
        let e : Fin t.card ≃ t := (Finset.equivFin t).symm
        refine ⟨t.card, fun i => Uall (e i).1, fun i => hUall (e i).1, fun x => ?_⟩
        have hx := ht (Set.mem_univ x)
        simp only [Set.mem_iUnion] at hx
        obtain ⟨y, hyt, hxy⟩ := hx
        exact ⟨e.symm ⟨y, hyt⟩, by simpa using hxy⟩
      obtain ⟨m, U, hUaff, hUcov⟩ := hcov
      exact OMA.P_mo_322937.cls_mem_closure_of_cover cls hiso hempty hscissor H
        (fun p hC hLp => AddSubgroup.subset_closure ⟨p, hC, hLp, rfl⟩)
        m X f hX hL U hUaff hUcov
    have hH_ct : Countable H := by
      have : Countable Sgen := hSgen_ct.to_subtype
      let evalList : List (Sgen ⊕ Sgen) → H := fun l =>
        (l.map fun s => match s with
          | Sum.inl x => (⟨x.1, AddSubgroup.subset_closure x.2⟩ : H)
          | Sum.inr x => -⟨x.1, AddSubgroup.subset_closure x.2⟩).sum
      have hsurj : Function.Surjective evalList := by
        intro ⟨g, hg⟩
        refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hg
        · intro x hx
          exact ⟨[Sum.inl ⟨x, hx⟩], by simp [evalList]⟩
        · exact ⟨[], rfl⟩
        · intro x y _ _ ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩
          exact ⟨l₁ ++ l₂, by
            dsimp only [evalList]
            rw [List.map_append, List.sum_append]
            rw [show (l₁.map _).sum = evalList l₁ from rfl,
              show (l₂.map _).sum = evalList l₂ from rfl, hl₁, hl₂]; rfl⟩
        · intro x _ ⟨l, hl⟩
          refine ⟨(l.map fun s => match s with | Sum.inl a => Sum.inr a | Sum.inr a => Sum.inl a).reverse, ?_⟩
          apply Subtype.ext
          have hval : ∀ ys : List (Sgen ⊕ Sgen), (evalList ys).1 =
              (ys.map fun s => match s with | Sum.inl y => y.1 | Sum.inr y => -y.1).sum := by
            intro ys; induction ys with
            | nil => rfl
            | cons a ys ih =>
              simp only [evalList, List.map_cons, List.sum_cons, AddSubgroup.coe_add]
              rw [show (ys.map _).sum = evalList ys from rfl, ih]
              cases a <;> rfl
          rw [hval, OMA.P_mo_322937.evalList_neg l, ← hval, hl]
      exact hsurj.countable
    let heq : G ≃ H :=
      { toFun := fun g => ⟨g, hH_top.symm ▸ AddSubgroup.mem_top g⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Function.Injective.countable heq.injective
  · exact OMA.P_mo_322937.finite_iso_punctP1
  · intro k _ _ φ
    by_contra hall
    push Not at hall
    let := φ.toAlgebra
    have : Countable (OMA.S_mo_322937.AffPres k) := OMA.P_mo_322937.countable_affPres k
    let S : Set ℂ := { lam : ℂ | lam ≠ 0 ∧ lam ≠ 1 }
    have hcov : S ⊆ ⋃ p : OMA.S_mo_322937.AffPres k,
        { lam : ℂ | lam ≠ 0 ∧ lam ≠ 1 ∧
          Nonempty (OMA.S_mo_322937.punctP1 lam ≃ₐ[ℂ]
            TensorProduct k ℂ (OMA.S_mo_322937.affAlg p)) } := by
      intro lam ⟨h0, h1⟩
      obtain ⟨p, hp⟩ := hall lam h0 h1
      exact Set.mem_iUnion.mpr ⟨p, h0, h1, hp⟩
    have hfib_fin : ∀ p : OMA.S_mo_322937.AffPres k,
        Set.Finite { lam : ℂ | lam ≠ 0 ∧ lam ≠ 1 ∧
          Nonempty (OMA.S_mo_322937.punctP1 lam ≃ₐ[ℂ]
            TensorProduct k ℂ (OMA.S_mo_322937.affAlg p)) } := by
      intro p
      by_cases hne : { lam : ℂ | lam ≠ 0 ∧ lam ≠ 1 ∧
          Nonempty (OMA.S_mo_322937.punctP1 lam ≃ₐ[ℂ]
            TensorProduct k ℂ (OMA.S_mo_322937.affAlg p)) }.Nonempty
      · obtain ⟨mu, hmu0, hmu1, ⟨e⟩⟩ := hne
        refine (OMA.P_mo_322937.finite_iso_punctP1 mu hmu0 hmu1).subset ?_
        rintro lam ⟨h0, h1, ⟨e'⟩⟩
        exact ⟨h0, h1, ⟨e'.trans e.symm⟩⟩
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]
        exact Set.finite_empty
    have hS_ct : S.Countable := (Set.countable_iUnion fun p => (hfib_fin p).countable).mono hcov
    have hC_ct : (Set.univ : Set ℂ).Countable := by
      have hsub : (Set.univ : Set ℂ) ⊆ S ∪ ({0, 1} : Set ℂ) := by
        intro z _
        by_cases h0 : z = 0
        · exact Or.inr (by simp [h0])
        · by_cases h1 : z = 1
          · exact Or.inr (by simp [h1])
          · exact Or.inl ⟨h0, h1⟩
      exact (hS_ct.union (Set.finite_insert.mpr (Set.finite_singleton 1)).countable).mono hsub
    have : Countable ℂ := Set.countable_univ_iff.mp hC_ct
    exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr
      (Function.Injective.countable Complex.ofReal_injective))
