import OMAStatements.S_mo_123127
import Mathlib

open OMA.S_mo_123127
open scoped TensorProduct

namespace OMAMo123127Proof

private lemma insepPoly_monic (p : ℕ) [Fact (Nat.Prime p)] {k : Type} [Field k] (a : k) :
    (insepPoly p a).Monic := by
  exact Polynomial.monic_X_pow_sub_C a (Fact.out : Nat.Prime p).ne_zero

private lemma insepPoly_natDegree (p : ℕ) [Fact (Nat.Prime p)] {k : Type} [Field k] (a : k) :
    (insepPoly p a).natDegree = p := by
  exact Polynomial.natDegree_X_pow_sub_C

private lemma insepPoly_irreducible (p : ℕ) [Fact (Nat.Prime p)] {k : Type} [Field k] [CharP k p]
    (a : k) (ha : ¬ ∃ b : k, b ^ p = a) : Irreducible (insepPoly p a) := by
  have hp : Nat.Prime p := Fact.out
  have hne0 : a ≠ 0 := fun h => ha ⟨0, by rw [zero_pow hp.ne_zero, h]⟩
  have hmon : (insepPoly p a).Monic := insepPoly_monic p a
  have hdeg : (insepPoly p a).natDegree = p := insepPoly_natDegree p a
  refine ⟨fun h => by
    rw [Polynomial.isUnit_iff_degree_eq_zero] at h
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg] at h
    exact hp.ne_zero (by exact_mod_cast h), ?_⟩
  intro f1 f2 hfac12
  have hf1_ne : f1 ≠ 0 := fun h => hmon.ne_zero (by rw [hfac12, h, zero_mul])
  have hf2_ne : f2 ≠ 0 := fun h => hmon.ne_zero (by rw [hfac12, h, mul_zero])
  let g : Polynomial k := Polynomial.C f1.leadingCoeff⁻¹ * f1
  have hgmon : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf1_ne)]
  have hgdvd : g ∣ insepPoly p a := ⟨Polynomial.C f1.leadingCoeff * f2, by
    rw [hfac12]; dsimp [g]
    calc f1 * f2 = (Polynomial.C f1.leadingCoeff⁻¹ * Polynomial.C f1.leadingCoeff) * (f1 * f2) := by
          rw [← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf1_ne), map_one, one_mul]
      _ = (Polynomial.C f1.leadingCoeff⁻¹ * f1) * (Polynomial.C f1.leadingCoeff * f2) := by ring⟩
  have hnot_proper : ¬ (0 < g.natDegree ∧ g.natDegree < p) := by
    rintro ⟨hdeg_pos, hdeg_lt⟩
    -- Work inside the splitting field K of X^p - a
    let K := (insepPoly p a).SplittingField
    letI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    have hsplits : ((insepPoly p a).map (algebraMap k K)).Splits :=
      Polynomial.SplittingField.splits (insepPoly p a)
    obtain ⟨α, hα⟩ : ∃ α : K, α ^ p = algebraMap k K a := by
      have hroots : ((insepPoly p a).map (algebraMap k K)).roots ≠ 0 := by
        intro h0
        have hc := hsplits.natDegree_eq_card_roots
        rw [h0, Multiset.card_zero, Polynomial.natDegree_map, hdeg] at hc
        exact hp.ne_zero hc
      obtain ⟨α, hmem⟩ := Multiset.exists_mem_of_ne_zero hroots
      have hroot : Polynomial.eval α ((insepPoly p a).map (algebraMap k K)) = 0 :=
        (Polynomial.mem_roots (Polynomial.map_ne_zero hmon.ne_zero)).mp hmem
      simp only [insepPoly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hroot
      exact ⟨α, sub_eq_zero.mp hroot⟩
    have hα_ne : α ≠ 0 := fun h => hne0 ((algebraMap k K).injective (by rw [← hα, h, zero_pow hp.ne_zero, map_zero]))
    have hfac : (insepPoly p a).map (algebraMap k K) = (Polynomial.X - Polynomial.C α) ^ p := by
      have hsub : ((Polynomial.X - Polynomial.C α : Polynomial K) ^ p) = Polynomial.X ^ p - Polynomial.C α ^ p :=
        sub_pow_char (Polynomial.X : Polynomial K) (Polynomial.C α)
      rw [hsub, ← Polynomial.C_pow, hα]
      simp [insepPoly]
    have hgK_dvd : g.map (algebraMap k K) ∣ (Polynomial.X - Polynomial.C α) ^ p := by
      rw [← hfac]; exact Polynomial.map_dvd (algebraMap k K) hgdvd
    have hlin_irr : Irreducible (Polynomial.X - Polynomial.C α : Polynomial K) :=
      Polynomial.irreducible_X_sub_C α
    obtain ⟨m, _, hassoc⟩ := (dvd_prime_pow hlin_irr.prime p).mp hgK_dvd
    have hpow_mon : ((Polynomial.X - Polynomial.C α : Polynomial K) ^ m).Monic :=
      (Polynomial.monic_X_sub_C α).pow m
    have hgK_mon : (g.map (algebraMap k K)).Monic := hgmon.map _
    have hgK_eq : g.map (algebraMap k K) = (Polynomial.X - Polynomial.C α) ^ m :=
      Polynomial.eq_of_monic_of_associated hgK_mon hpow_mon hassoc
    have hm_eq : m = g.natDegree := by
      have := congr_arg Polynomial.natDegree hgK_eq
      rw [Polynomial.natDegree_map, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at this
      exact this.symm
    subst hm_eq
    have hcoeff0 : algebraMap k K (g.coeff 0) = (-α) ^ g.natDegree := by
      have := congr_arg (fun f : Polynomial K => f.coeff 0) hgK_eq
      rw [Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero] at this
      simpa [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.coeff_zero_eq_eval_zero] using this
    have hαd_mem : α ^ g.natDegree ∈ Set.range (algebraMap k K) := by
      refine ⟨(-1 : k) ^ g.natDegree * g.coeff 0, ?_⟩
      rw [map_mul, map_pow, map_neg, map_one, hcoeff0]
      rw [show (-α) ^ g.natDegree = (-1 : K) ^ g.natDegree * α ^ g.natDegree by
        rw [← mul_pow, neg_one_mul]]
      rw [← mul_assoc, ← mul_pow, show (-1 : K) * (-1) = 1 by norm_num, one_pow, one_mul]
    have hcop : Nat.Coprime g.natDegree p :=
      (Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr fun hd =>
        absurd (Nat.le_of_dvd hdeg_pos hd) (not_le_of_gt hdeg_lt)))
    let u : ℤ := Nat.gcdA g.natDegree p
    let v : ℤ := Nat.gcdB g.natDegree p
    have hbez : (g.natDegree : ℤ) * u + (p : ℤ) * v = 1 := by
      have h := Nat.gcd_eq_gcd_ab g.natDegree p
      rw [hcop.gcd_eq_one, Nat.cast_one] at h; exact h.symm
    obtain ⟨c1, hc1⟩ := hαd_mem
    refine ha ⟨c1 ^ u * a ^ v, ?_⟩
    apply (algebraMap k K).injective
    rw [map_pow, map_mul, map_zpow₀, map_zpow₀, hc1, ← hα]
    rw [← zpow_natCast α g.natDegree, ← zpow_natCast α p, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hα_ne,
      hbez, zpow_one, zpow_natCast]
  have hd_le : f1.natDegree ≤ p := by
    rw [← hdeg]; exact Polynomial.natDegree_le_of_dvd ⟨f2, hfac12⟩ hmon.ne_zero
  have hg_deg : g.natDegree = f1.natDegree := by
    dsimp [g]; rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf1_ne))]
  by_cases h0 : f1.natDegree = 0
  · left; exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hf1_ne, h0]; rfl)
  · right
    have heq : f1.natDegree = p := by omega
    have hf2_deg : f2.natDegree = 0 := by
      have := congr_arg Polynomial.natDegree hfac12
      rw [hdeg, Polynomial.natDegree_mul hf1_ne hf2_ne, heq] at this; omega
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hf2_ne, hf2_deg]; rfl)

private lemma trunc_mk_X_pow (p : ℕ) (L : Type) [CommRing L] :
    (Ideal.Quotient.mk (Ideal.span { Polynomial.X ^ p } : Ideal (Polynomial L)) Polynomial.X) ^ p = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

private lemma main_p (p : ℕ) [Fact (Nat.Prime p)] (k : Type) [Field k] [CharP k p]
    (a : k) (ha : ¬ ∃ b : k, b ^ p = a) :
    Irreducible (insepPoly p a) ∧
    (let L := AdjoinRoot (insepPoly p a)
     Module.finrank k L = p ∧
     (∀ x : L, x ^ p ∈ Set.range (algebraMap k L)) ∧
     (∀ u : Lˣ, u ^ p = 1 → u = 1) ∧
     (∃ x : Lˣ, (x : L) ∉ Set.range (algebraMap k L) ∧ ((x ^ p : Lˣ) : L) ∈ Set.range (algebraMap k L)) ∧
     (∃ e : TensorProduct k L L ≃ₐ[L] TruncPoly p L,
       (∀ x : L, e (TensorProduct.tmul k x 1) = algebraMap L (TruncPoly p L) x) ∧
       e (TensorProduct.tmul k 1 (AdjoinRoot.root (insepPoly p a))) =
         algebraMap L (TruncPoly p L) (AdjoinRoot.root (insepPoly p a)) +
           Ideal.Quotient.mk (Ideal.span { Polynomial.X ^ p } : Ideal (Polynomial L)) Polynomial.X ∧
       (∃ aug : (TruncPoly p L)ˣ →* Lˣ,
         (∀ l : Lˣ, aug (Units.map (algebraMap L (TruncPoly p L)).toMonoidHom l) = l) ∧
         (∀ u : (TruncPoly p L)ˣ, u ∈ aug.ker → (u.val - 1) ^ p = 0) ∧
         (∃ u : (TruncPoly p L)ˣ, u ∈ aug.ker ∧ u ≠ 1) ∧
         (∀ x : Lˣ, Units.map e.toRingHom.toMonoidHom
           (Units.map (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := L)).toRingHom.toMonoidHom x) ∈ aug.ker →
             x = 1)))) := by
  have hp : Nat.Prime p := Fact.out
  have hirr : Irreducible (insepPoly p a) := insepPoly_irreducible p a ha
  refine ⟨hirr, ?_⟩
  haveI : Fact (Irreducible (insepPoly p a)) := ⟨hirr⟩
  let L := AdjoinRoot (insepPoly p a)
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  let α : L := AdjoinRoot.root (insepPoly p a)
  have hαp : α ^ p = algebraMap k L a := by
    have h := AdjoinRoot.eval₂_root (insepPoly p a)
    change (insepPoly p a).eval₂ (algebraMap k L) α = 0 at h
    simp only [insepPoly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
    exact sub_eq_zero.mp h
  have hmon : (insepPoly p a).Monic := insepPoly_monic p a
  have hdeg : (insepPoly p a).natDegree = p := insepPoly_natDegree p a
  have hfinrank : Module.finrank k L = p := by
    let pb := AdjoinRoot.powerBasis hmon.ne_zero
    have := pb.finrank
    rw [show pb.dim = (insepPoly p a).natDegree from AdjoinRoot.powerBasis_dim hmon.ne_zero, hdeg] at this
    exact this
  have hpure : ∀ x : L, x ^ p ∈ Set.range (algebraMap k L) := by
    intro x
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
    induction f using Polynomial.induction_on' with
    | add g h ihg ihh =>
      rw [map_add, add_pow_char]
      obtain ⟨c1, hc1⟩ := ihg; obtain ⟨c2, hc2⟩ := ihh
      exact ⟨c1 + c2, by rw [map_add, hc1, hc2]⟩
    | monomial d r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      rw [mul_pow, ← pow_mul, mul_comm d p, pow_mul, hαp, ← map_pow, ← AdjoinRoot.algebraMap_eq, ← map_pow, ← map_mul]
      exact ⟨r ^ p * a ^ d, rfl⟩
  have htors : ∀ u : Lˣ, u ^ p = 1 → u = 1 := by
    intro u hu
    apply Units.ext
    have h0 : ((u : L) - 1) ^ p = 0 := by
      rw [sub_pow_char, show (u : L) ^ p = 1 from congr_arg Units.val hu, one_pow, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)
  have hα_nmem : α ∉ Set.range (algebraMap k L) := by
    rintro ⟨b, hb⟩
    exact ha ⟨b, (algebraMap k L).injective (by rw [map_pow, hb, hαp])⟩
  have hα_ne : α ≠ 0 := fun h => hα_nmem ⟨0, by rw [map_zero, h]⟩
  have hex_x : ∃ x : Lˣ, (x : L) ∉ Set.range (algebraMap k L) ∧ ((x ^ p : Lˣ) : L) ∈ Set.range (algebraMap k L) :=
    ⟨Units.mk0 α hα_ne, hα_nmem, ⟨a, hαp.symm⟩⟩
  -- Build e : L ⊗[k] L ≃ₐ[L] L[ε]/(ε^p)
  let I : Ideal (Polynomial L) := Ideal.span { Polynomial.X ^ p }
  let ε : TruncPoly p L := Ideal.Quotient.mk I Polynomial.X
  have hεp : ε ^ p = 0 := trunc_mk_X_pow p L
  have hI_ne : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : Polynomial L) ∈ I := htop.symm ▸ Submodule.mem_top
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h1
    have hqne : q ≠ 0 := fun hq0 => by rw [hq0, mul_zero] at hq; exact one_ne_zero hq
    have hd := congr_arg Polynomial.natDegree hq
    rw [Polynomial.natDegree_one, Polynomial.natDegree_mul (pow_ne_zero p Polynomial.X_ne_zero) hqne,
      Polynomial.natDegree_X_pow] at hd
    have := hp.two_le; omega
  have htrunc_inj : Function.Injective (algebraMap L (TruncPoly p L)) := by
    intro x y hxy
    have hmem : Polynomial.C (x - y) ∈ I := by
      have h0 : Ideal.Quotient.mk I (Polynomial.C (x - y)) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr hxy
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    by_contra hne
    have hqne : q ≠ 0 := fun hq0 => by
      rw [hq0, mul_zero] at hq; exact sub_ne_zero.mpr hne (Polynomial.C_eq_zero.mp hq)
    have hd := congr_arg Polynomial.natDegree hq
    rw [Polynomial.natDegree_C, Polynomial.natDegree_mul (pow_ne_zero p Polynomial.X_ne_zero) hqne,
      Polynomial.natDegree_X_pow] at hd
    have := hp.two_le; omega
  haveI : CharP (TruncPoly p L) p := charP_of_injective_algebraMap htrunc_inj p
  let φ_right_k : L →ₐ[k] TruncPoly p L :=
    AdjoinRoot.liftAlgHom (insepPoly p a)
      (Algebra.ofId k (TruncPoly p L))
      (algebraMap L (TruncPoly p L) α + ε)
      (by
        simp only [insepPoly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
        rw [add_pow_char, ← map_pow, hεp, add_zero, hαp, sub_eq_zero]
        rfl)
  let eHom : L ⊗[k] L →ₐ[L] TruncPoly p L :=
    { toRingHom := (Algebra.TensorProduct.lift
        (IsScalarTower.toAlgHom k L (TruncPoly p L)) φ_right_k
        (fun _ _ => Commute.all _ _)).toRingHom
      commutes' := fun x => by
        change Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k L (TruncPoly p L)) φ_right_k _ (x ⊗ₜ[k] 1) = algebraMap L (TruncPoly p L) x
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl }
  let δ : L ⊗[k] L := (1 : L) ⊗ₜ[k] α - α ⊗ₜ[k] (1 : L)
  have hδp : δ ^ p = 0 := by
    haveI : CharP (L ⊗[k] L) p :=
      charP_of_injective_ringHom (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := L) (B := L)).toRingHom.injective p
    change ((1 : L) ⊗ₜ[k] α - α ⊗ₜ[k] (1 : L)) ^ p = 0
    rw [sub_pow_char, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, hαp]
    rw [show (1 : L) ⊗ₜ[k] algebraMap k L a = a • ((1 : L) ⊗ₜ[k] (1 : L)) by
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul],
      show algebraMap k L a ⊗ₜ[k] (1 : L) = a • ((1 : L) ⊗ₜ[k] (1 : L)) by
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul'], sub_self]
  let gHom : TruncPoly p L →ₐ[L] L ⊗[k] L :=
    Ideal.Quotient.liftₐ I (Polynomial.aeval δ) (fun f hf => by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
      simp [map_mul, map_pow, hδp])
  have he_left : ∀ x : L, eHom (x ⊗ₜ[k] 1) = algebraMap L (TruncPoly p L) x := fun x =>
    eHom.commutes x
  have he_right_α : eHom ((1 : L) ⊗ₜ[k] α) = algebraMap L (TruncPoly p L) α + ε := by
    change Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k L (TruncPoly p L)) φ_right_k (fun _ _ => Commute.all _ _) ((1 : L) ⊗ₜ[k] α) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    change AdjoinRoot.lift (Algebra.ofId k (TruncPoly p L)).toRingHom (algebraMap L (TruncPoly p L) α + ε) (by
      simp only [insepPoly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      rw [add_pow_char, ← map_pow, hεp, add_zero, hαp, sub_eq_zero]; rfl) (AdjoinRoot.root (insepPoly p a)) = _
    exact AdjoinRoot.lift_root _
  have hg_ε : gHom ε = δ := by
    change Polynomial.aeval δ Polynomial.X = δ; exact Polynomial.aeval_X δ
  have hg_alg : ∀ x : L, gHom (algebraMap L (TruncPoly p L) x) = x ⊗ₜ[k] 1 := fun x =>
    gHom.commutes x
  have he_comp_g : eHom.comp gHom = AlgHom.id L (TruncPoly p L) := by
    apply Ideal.Quotient.algHom_ext
    apply Polynomial.algHom_ext
    change eHom (gHom ε) = ε
    rw [hg_ε, map_sub, he_right_α, he_left, add_sub_cancel_left]
  have hg_comp_e : gHom.comp eHom = AlgHom.id L (L ⊗[k] L) := by
    have hL : ∀ x : L, gHom (eHom (x ⊗ₜ[k] 1)) = x ⊗ₜ[k] 1 := fun x => by rw [he_left, hg_alg]
    have hR : ∀ y : L, gHom (eHom ((1 : L) ⊗ₜ[k] y)) = (1 : L) ⊗ₜ[k] y := by
      have hhom : ((gHom.comp eHom).restrictScalars k).comp
          (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := L)) =
          Algebra.TensorProduct.includeRight (R := k) (A := L) (B := L) := by
        apply AdjoinRoot.algHom_ext
        change gHom (eHom ((1 : L) ⊗ₜ[k] α)) = (1 : L) ⊗ₜ[k] α
        rw [he_right_α, map_add, hg_alg, hg_ε]; dsimp [δ]; abel
      exact fun y => AlgHom.congr_fun hhom y
    apply AlgHom.ext; intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      have : x ⊗ₜ[k] y = (x ⊗ₜ[k] (1 : L)) * ((1 : L) ⊗ₜ[k] y) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [this, map_mul, map_mul, AlgHom.comp_apply, AlgHom.comp_apply, hL x, hR y]; rfl
    | add x y ihx ihy => rw [map_add, ihx, ihy, map_add]
  let e : L ⊗[k] L ≃ₐ[L] TruncPoly p L :=
    AlgEquiv.ofAlgHom eHom gHom he_comp_g hg_comp_e
  -- Augmentation π : L[ε]/(ε^p) →ₐ[L] L, ε ↦ 0
  let π : TruncPoly p L →ₐ[L] L :=
    Ideal.Quotient.liftₐ I (Polynomial.aeval (0 : L)) (fun f hf => by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
      simp [map_mul, zero_pow hp.ne_zero])
  let aug : (TruncPoly p L)ˣ →* Lˣ := Units.map π.toRingHom.toMonoidHom
  have hπ_ε : π ε = 0 := Polynomial.aeval_X 0
  have hπ_ker_nilp : ∀ z : TruncPoly p L, π z = 0 → z ^ p = 0 := by
    intro z hz
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hf0 : f.coeff 0 = 0 := by
      have : Polynomial.eval 0 f = 0 := hz
      rwa [Polynomial.coeff_zero_eq_eval_zero]
    have hXdvd : Polynomial.X ∣ f := Polynomial.X_dvd_iff.mpr hf0
    obtain ⟨q, hq⟩ := hXdvd
    rw [hq, map_mul, mul_pow, show (Ideal.Quotient.mk I Polynomial.X) ^ p = 0 from hεp, zero_mul]
  have hu_ex : ∃ u : (TruncPoly p L)ˣ, u ∈ aug.ker ∧ u ≠ 1 := by
    let s : TruncPoly p L := ∑ i ∈ Finset.range p, (-ε) ^ i
    have hmul : (1 + ε) * s = 1 := by
      have hgeom : (1 - (-ε)) * (∑ i ∈ Finset.range p, (-ε) ^ i) = 1 - (-ε) ^ p :=
        mul_neg_geom_sum (-ε) p
      rw [sub_neg_eq_add] at hgeom
      rw [show (-ε) ^ p = 0 by
        rw [show (-ε) = (-1 : TruncPoly p L) * ε by ring, mul_pow, hεp, mul_zero], sub_zero] at hgeom
      exact hgeom
    let u0 : (TruncPoly p L)ˣ := ⟨1 + ε, s, hmul, by rw [mul_comm, hmul]⟩
    refine ⟨u0, ?_, ?_⟩
    · apply Units.ext; change π (1 + ε) = 1; rw [map_add, map_one, hπ_ε, add_zero]
    · intro h
      have hε0 : ε = 0 := by
        have := congr_arg Units.val h; change 1 + ε = 1 at this
        exact add_left_cancel (this.trans (add_zero 1).symm)
      have hmem : (Polynomial.X : Polynomial L) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hε0
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
      have hqne : q ≠ 0 := fun hq0 => by
        rw [hq0, mul_zero] at hq; exact Polynomial.X_ne_zero hq
      have hd := congr_arg Polynomial.natDegree hq
      rw [Polynomial.natDegree_X, Polynomial.natDegree_mul (pow_ne_zero p Polynomial.X_ne_zero) hqne,
        Polynomial.natDegree_X_pow] at hd
      have := hp.two_le; omega
  have haug_k : ∀ x : Lˣ, Units.map e.toRingHom.toMonoidHom
      (Units.map (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := L)).toRingHom.toMonoidHom x) ∈ aug.ker →
      x = 1 := by
    intro x hx
    have hcomp : (π.restrictScalars k).comp ((eHom.restrictScalars k).comp
        (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := L))) = AlgHom.id k L := by
      apply AdjoinRoot.algHom_ext
      change π (eHom ((1 : L) ⊗ₜ[k] α)) = α
      rw [he_right_α, map_add, π.commutes, hπ_ε, add_zero]; rfl
    apply Units.ext
    have h1 : π (eHom ((1 : L) ⊗ₜ[k] (x : L))) = 1 := congr_arg Units.val hx
    have h2 : π (eHom ((1 : L) ⊗ₜ[k] (x : L))) = (x : L) := AlgHom.congr_fun hcomp (x : L)
    exact h2.symm.trans h1
  refine ⟨hfinrank, hpure, htors, hex_x, e, he_left, he_right_α, aug, ?_, ?_, hu_ex, haug_k⟩
  · intro l; apply Units.ext; exact π.commutes (l : L)
  · intro u hu
    apply hπ_ker_nilp
    rw [map_sub, map_one, show π u.val = 1 from congr_arg Units.val hu, sub_self]

private lemma dim2_split (k : Type) [Field k] [CharP k 2] (a : k) (ha : ¬ ∃ b : k, b ^ 2 = a) :
    Module.finrank k (AdjoinRoot (insepPoly 2 a)) = 2 ∧
    Nonempty ((TruncPoly 2 (AdjoinRoot (insepPoly 2 a)))ˣ ≃*
      (AdjoinRoot (insepPoly 2 a))ˣ × Multiplicative (AdjoinRoot (insepPoly 2 a))) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmp := main_p 2 k a ha
  haveI : Fact (Irreducible (insepPoly 2 a)) := ⟨hmp.1⟩
  refine ⟨hmp.2.1, ?_⟩
  let L := AdjoinRoot (insepPoly 2 a)
  haveI : CharP L 2 := charP_of_injective_algebraMap (algebraMap k L).injective 2
  let I : Ideal (Polynomial L) := Ideal.span { Polynomial.X ^ 2 }
  let ε : TruncPoly 2 L := Ideal.Quotient.mk I Polynomial.X
  have hε2 : ε ^ 2 = 0 := trunc_mk_X_pow 2 L
  let π : TruncPoly 2 L →ₐ[L] L :=
    Ideal.Quotient.liftₐ I (Polynomial.aeval (0 : L)) (fun f hf => by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
      simp [map_mul])
  let c1 : TruncPoly 2 L →ₗ[L] L :=
    Submodule.liftQ (I.restrictScalars L)
      { toFun := fun f : Polynomial L => f.coeff 1
        map_add' := fun f g => Polynomial.coeff_add f g 1
        map_smul' := fun r f => Polynomial.coeff_smul r f 1 }
      (fun f hf => by
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hf
        show f.coeff 1 = 0
        rw [hq, Polynomial.coeff_X_pow_mul']
        simp)
  have hc1_mk : ∀ f : Polynomial L, c1 (Ideal.Quotient.mk I f) = f.coeff 1 := fun _ => rfl
  have hπ_mk : ∀ f : Polynomial L, π (Ideal.Quotient.mk I f) = f.coeff 0 := fun f =>
    (Polynomial.coeff_zero_eq_eval_zero f).symm
  have hdecomp : ∀ z : TruncPoly 2 L,
      z = algebraMap L (TruncPoly 2 L) (π z) + algebraMap L (TruncPoly 2 L) (c1 z) * ε := by
    intro z
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [hπ_mk, hc1_mk]
    apply Ideal.Quotient.eq.mpr
    show f - (Polynomial.C (f.coeff 0) + Polynomial.C (f.coeff 1) * Polynomial.X) ∈ I
    rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
    intro d hd
    interval_cases d
    · simp [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C]
    · simp [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C]
  have hlin_inj : ∀ a b : L,
      algebraMap L (TruncPoly 2 L) a + algebraMap L (TruncPoly 2 L) b * ε = 0 → a = 0 ∧ b = 0 := by
    intro a b h
    have ha : a = 0 := by
      have := congr_arg π h
      simp only [map_add, map_mul, π.commutes, map_zero] at this
      have hε0 : π ε = 0 := Polynomial.aeval_X 0
      simpa [hε0] using this
    have hb : b = 0 := by
      have := congr_arg c1 h
      have hc0 : c1 (algebraMap L (TruncPoly 2 L) a) = 0 := by
        show (Polynomial.C a).coeff 1 = 0; simp
      have hcε : c1 (algebraMap L (TruncPoly 2 L) b * ε) = b := by
        show (Polynomial.C b * Polynomial.X).coeff 1 = b; simp
      rw [map_add, hc0, hcε, zero_add] at this; exact this
    exact ⟨ha, hb⟩
  have hmul_ε : ∀ x y : L,
      (algebraMap L (TruncPoly 2 L) x * ε) * (algebraMap L (TruncPoly 2 L) y * ε) = 0 := by
    intro x y
    calc (algebraMap L (TruncPoly 2 L) x * ε) * (algebraMap L (TruncPoly 2 L) y * ε)
        = (algebraMap L (TruncPoly 2 L) x * algebraMap L (TruncPoly 2 L) y) * (ε * ε) := by ring
      _ = (algebraMap L (TruncPoly 2 L) x * algebraMap L (TruncPoly 2 L) y) * (ε ^ 2) := by rw [← sq]
      _ = 0 := by rw [hε2, mul_zero]
  let toU : Lˣ × Multiplicative L → (TruncPoly 2 L)ˣ := fun ⟨u, t⟩ =>
    let tv : L := Multiplicative.toAdd t
    let mk (v : Lˣ) (w : L) : TruncPoly 2 L :=
      algebraMap L (TruncPoly 2 L) (v : L) * (1 + algebraMap L (TruncPoly 2 L) w * ε)
    ⟨mk u tv, mk u⁻¹ (-tv), by
      dsimp only [mk]
      rw [show (algebraMap L _ (u : L) * (1 + algebraMap L _ tv * ε)) *
          (algebraMap L _ ((u⁻¹ : Lˣ) : L) * (1 + algebraMap L _ (-tv) * ε)) =
          algebraMap L _ ((u : L) * ((u⁻¹ : Lˣ) : L)) *
            ((1 + algebraMap L _ tv * ε) * (1 + algebraMap L _ (-tv) * ε)) by
            rw [map_mul]; ring]
      rw [show (u : L) * ((u⁻¹ : Lˣ) : L) = 1 by rw [← Units.val_mul, mul_inv_cancel, Units.val_one],
        map_one, one_mul, mul_add, add_mul, add_mul, one_mul, mul_one, hmul_ε, add_zero,
        one_mul, add_assoc, ← add_mul, ← map_add, add_neg_cancel, map_zero, zero_mul, add_zero],
    by
      dsimp only [mk]
      rw [show (algebraMap L _ ((u⁻¹ : Lˣ) : L) * (1 + algebraMap L _ (-tv) * ε)) *
          (algebraMap L _ (u : L) * (1 + algebraMap L _ tv * ε)) =
          algebraMap L _ (((u⁻¹ : Lˣ) : L) * (u : L)) *
            ((1 + algebraMap L _ (-tv) * ε) * (1 + algebraMap L _ tv * ε)) by
            rw [map_mul]; ring]
      rw [show ((u⁻¹ : Lˣ) : L) * (u : L) = 1 by rw [← Units.val_mul, inv_mul_cancel, Units.val_one],
        map_one, one_mul, mul_add, add_mul, add_mul, one_mul, mul_one, hmul_ε, add_zero,
        one_mul, add_assoc, ← add_mul, ← map_add, neg_add_cancel, map_zero, zero_mul, add_zero]⟩
  let toUHom : Lˣ × Multiplicative L →* (TruncPoly 2 L)ˣ :=
    { toFun := toU
      map_one' := by apply Units.ext; change algebraMap L _ 1 * (1 + algebraMap L _ 0 * ε) = 1; simp
      map_mul' := fun ⟨u1, t1⟩ ⟨u2, t2⟩ => by
        apply Units.ext
        change algebraMap L _ ((u1 * u2 : Lˣ) : L) * (1 + algebraMap L _ (Multiplicative.toAdd t1 + Multiplicative.toAdd t2) * ε) =
          (algebraMap L _ (u1 : L) * (1 + algebraMap L _ (Multiplicative.toAdd t1) * ε)) *
          (algebraMap L _ (u2 : L) * (1 + algebraMap L _ (Multiplicative.toAdd t2) * ε))
        rw [Units.val_mul, map_mul, map_add]
        rw [show (algebraMap L _ (u1 : L) * (1 + algebraMap L _ (Multiplicative.toAdd t1) * ε)) *
            (algebraMap L _ (u2 : L) * (1 + algebraMap L _ (Multiplicative.toAdd t2) * ε)) =
            (algebraMap L _ (u1 : L) * algebraMap L _ (u2 : L)) *
            ((1 + algebraMap L _ (Multiplicative.toAdd t1) * ε) *
             (1 + algebraMap L _ (Multiplicative.toAdd t2) * ε)) by ring]
        congr 1
        calc 1 + (algebraMap L (TruncPoly 2 L) (Multiplicative.toAdd t1) +
                  algebraMap L (TruncPoly 2 L) (Multiplicative.toAdd t2)) * ε
            = 1 + algebraMap L (TruncPoly 2 L) (Multiplicative.toAdd t1) * ε +
              algebraMap L (TruncPoly 2 L) (Multiplicative.toAdd t2) * ε +
              (algebraMap L (TruncPoly 2 L) (Multiplicative.toAdd t1) * ε *
               (algebraMap L (TruncPoly 2 L) (Multiplicative.toAdd t2) * ε)) := by rw [hmul_ε]; ring
          _ = (1 + algebraMap L (TruncPoly 2 L) (Multiplicative.toAdd t1) * ε) *
              (1 + algebraMap L (TruncPoly 2 L) (Multiplicative.toAdd t2) * ε) := by ring }
  let φ : Lˣ × Multiplicative L ≃* (TruncPoly 2 L)ˣ :=
    MulEquiv.ofBijective toUHom
      ⟨by
        rintro ⟨u1, t1⟩ ⟨u2, t2⟩ h
        have hv : algebraMap L (TruncPoly 2 L) (u1 : L) + algebraMap L (TruncPoly 2 L) ((u1 : L) * Multiplicative.toAdd t1) * ε =
            algebraMap L (TruncPoly 2 L) (u2 : L) + algebraMap L (TruncPoly 2 L) ((u2 : L) * Multiplicative.toAdd t2) * ε := by
          have := congr_arg Units.val h
          change (algebraMap L _ (u1 : L) * (1 + algebraMap L _ (Multiplicative.toAdd t1) * ε)) = (algebraMap L _ (u2 : L) * (1 + algebraMap L _ (Multiplicative.toAdd t2) * ε)) at this
          simpa [mul_add, map_mul, mul_assoc] using this
        have hsub : algebraMap L (TruncPoly 2 L) ((u1 : L) - (u2 : L)) +
            algebraMap L (TruncPoly 2 L) ((u1 : L) * Multiplicative.toAdd t1 - (u2 : L) * Multiplicative.toAdd t2) * ε = 0 := by
          rw [map_sub, map_sub, sub_mul]; linear_combination hv
        obtain ⟨h1, h2⟩ := hlin_inj _ _ hsub
        have hu : u1 = u2 := Units.ext (sub_eq_zero.mp h1)
        subst hu
        have ht : Multiplicative.toAdd t1 = Multiplicative.toAdd t2 :=
          mul_left_cancel₀ u1.ne_zero (sub_eq_zero.mp h2)
        exact Prod.ext rfl (Multiplicative.toAdd.injective ht),
       by
        intro z
        let u : Lˣ := Units.map π.toRingHom.toMonoidHom z
        let tv : L := (u : L)⁻¹ * c1 z.val
        refine ⟨(u, Multiplicative.ofAdd tv), ?_⟩
        apply Units.ext
        change algebraMap L (TruncPoly 2 L) (u : L) * (1 + algebraMap L (TruncPoly 2 L) tv * ε) = z.val
        rw [show (u : L) = π z.val from rfl, mul_add, mul_one, ← mul_assoc, ← map_mul]
        rw [show π z.val * tv = c1 z.val by
          dsimp [tv]; change (u : L) * ((u : L)⁻¹ * c1 z.val) = c1 z.val
          rw [← mul_assoc, mul_inv_cancel₀ u.ne_zero, one_mul]]
        exact (hdecomp z.val).symm⟩
  exact ⟨φ.symm⟩

private lemma ratfunc_witness : ∃ a : RatFunc (ZMod 2), ¬ ∃ b : RatFunc (ZMod 2), b ^ 2 = a := by
  refine ⟨RatFunc.X, ?_⟩
  rintro ⟨b, hb⟩
  have hq : b.denom ≠ 0 := b.denom_ne_zero
  have hfrac : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) b.num /
      algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) b.denom = b := RatFunc.num_div_denom b
  rw [← hfrac, div_pow] at hb
  have hqd_ne : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) b.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hq
  have hmul : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (b.num ^ 2) =
      algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (Polynomial.X * b.denom ^ 2) := by
    rw [map_pow, map_mul, map_pow, show algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) Polynomial.X = RatFunc.X from rfl]
    field_simp [hqd_ne] at hb; linear_combination hb
  have hpoly : b.num ^ 2 = Polynomial.X * b.denom ^ 2 :=
    IsFractionRing.injective (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) hmul
  have hp_ne : b.num ≠ 0 := fun h => by
    rw [h, zero_pow (by norm_num)] at hpoly
    exact mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 hq) hpoly.symm
  have hd := congr_arg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hq),
    Polynomial.natDegree_X, Polynomial.natDegree_pow] at hd
  omega

end OMAMo123127Proof

theorem OMA.solution : type_of% @OMA.S_mo_123127.main :=
  ⟨fun p _ k _ _ a ha => OMAMo123127Proof.main_p p k a ha,
   fun k _ _ a ha => OMAMo123127Proof.dim2_split k a ha,
   OMAMo123127Proof.ratfunc_witness⟩
