import OMAStatements.S_mo_372305
import Mathlib

open OMA.S_mo_372305

private noncomputable def quotXpowEquiv (k : Type*) [Field k] (r : ℕ) :
    (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ r}) ≃ₗ[k] (Fin r → k) := by
  let I : Ideal (Polynomial k) := Ideal.span {(Polynomial.X : Polynomial k) ^ r}
  let L : Polynomial k →ₗ[k] (Fin r → k) :=
    { toFun := fun p i => p.coeff i.1
      map_add' := fun p q => by funext i; simp
      map_smul' := fun c p => by funext i; simp }
  have hker : ∀ p : Polynomial k, p ∈ I ↔ L p = 0 := by
    intro p
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨q, rfl⟩
      funext i
      change (Polynomial.X ^ r * q).coeff i.1 = 0
      rw [Polynomial.coeff_X_pow_mul']
      simp [Nat.not_le.mpr i.2]
    · intro hp
      have hcoeff : ∀ n < r, p.coeff n = 0 := fun n hn =>
        congrFun hp ⟨n, hn⟩
      refine ⟨∑ n ∈ p.support, Polynomial.C (p.coeff n) * Polynomial.X ^ (n - r), ?_⟩
      rw [Finset.mul_sum]
      conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
      apply Finset.sum_congr rfl
      intro n hn
      have hge : r ≤ n := by
        by_contra hlt
        exact (Polynomial.mem_support_iff.mp hn) (hcoeff n (by omega))
      calc Polynomial.C (p.coeff n) * Polynomial.X ^ n
          = Polynomial.C (p.coeff n) * (Polynomial.X ^ r * Polynomial.X ^ (n - r)) := by
            rw [← pow_add, Nat.add_sub_cancel' hge]
        _ = Polynomial.X ^ r * (Polynomial.C (p.coeff n) * Polynomial.X ^ (n - r)) := by ring
  have hle : I.restrictScalars k ≤ LinearMap.ker L := fun p hp => (hker p).mp hp
  let φ : (Polynomial k ⧸ I) →ₗ[k] (Fin r → k) := Submodule.liftQ (I.restrictScalars k) L hle
  refine LinearEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply Ideal.Quotient.eq.mpr
    apply (hker (a - b)).mpr
    have : L a = L b := hxy
    rw [map_sub, this, sub_self]
  · intro f
    let p : Polynomial k := ∑ i : Fin r, Polynomial.C (f i) * Polynomial.X ^ i.1
    refine ⟨Ideal.Quotient.mk I p, ?_⟩
    funext j
    change p.coeff j.1 = f j
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
      simp [this]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot

theorem OMA.solution : type_of% @OMA.S_mo_372305.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k _ r₁ r₂ w₁ w₂
    unfold eulerClass
    have hprod : ∏ i : Fin (r₁ + r₂), ((Fin.append w₁ w₂ i : ℤ) : k) =
        (∏ i : Fin r₁, (w₁ i : k)) * (∏ j : Fin r₂, (w₂ j : k)) := by
      rw [Fin.prod_univ_add]
      congr 1
      · apply Finset.prod_congr rfl; intro i _; simp [Fin.append_left]
      · apply Finset.prod_congr rfl; intro j _; simp [Fin.append_right]
    rw [hprod, map_mul, pow_add]; ring
  · intro k _ _ r w
    constructor
    · intro hinj i hi
      have he0 : eulerClass k w = 0 := by
        unfold eulerClass
        have hp0 : ∏ j : Fin r, (w j : k) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) hi
        simp [hp0]
      have h10 : gysinMap k w 1 = gysinMap k w 0 := by
        simp [gysinMap, he0]
      exact one_ne_zero (hinj h10)
    · intro hall p q hpq
      have hprod_ne : ∏ i : Fin r, (w i : k) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => hall i
      have he_ne : eulerClass k w ≠ 0 := by
        unfold eulerClass
        exact mul_ne_zero (Polynomial.C_ne_zero.mpr hprod_ne) (pow_ne_zero r Polynomial.X_ne_zero)
      change eulerClass k w * p = eulerClass k w * q at hpq
      exact mul_left_cancel₀ he_ne hpq
  · intro k _ r w hall
    have hprod_ne : ∏ i : Fin r, (w i : k) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => hall i
    have hunit : IsUnit (Polynomial.C (∏ i : Fin r, (w i : k))) :=
      (isUnit_iff_ne_zero.mpr hprod_ne).map Polynomial.C
    have hrange : LinearMap.range (gysinMap k w) = Ideal.span {Polynomial.X ^ r} := by
      apply le_antisymm
      · rintro _ ⟨p, rfl⟩
        change Polynomial.C (∏ i : Fin r, (w i : k)) * Polynomial.X ^ r * p ∈ _
        rw [show Polynomial.C (∏ i : Fin r, (w i : k)) * Polynomial.X ^ r * p =
            (Polynomial.C (∏ i : Fin r, (w i : k)) * p) * Polynomial.X ^ r by ring]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · refine Ideal.span_le.mpr ?_
        rintro _ rfl
        refine ⟨Polynomial.C (∏ i : Fin r, (w i : k))⁻¹, ?_⟩
        change Polynomial.C (∏ i : Fin r, (w i : k)) * Polynomial.X ^ r *
            Polynomial.C (∏ i : Fin r, (w i : k))⁻¹ = Polynomial.X ^ r
        rw [show Polynomial.C (∏ i : Fin r, (w i : k)) * Polynomial.X ^ r *
            Polynomial.C (∏ i : Fin r, (w i : k))⁻¹ =
            Polynomial.C ((∏ i : Fin r, (w i : k)) * (∏ i : Fin r, (w i : k))⁻¹) * Polynomial.X ^ r by
              rw [map_mul]; ring,
            mul_inv_cancel₀ hprod_ne, map_one, one_mul]
    have hdeg : (eulerClass k w).natDegree = r := by
      unfold eulerClass
      rw [Polynomial.natDegree_C_mul hprod_ne, Polynomial.natDegree_X_pow]
    let e := quotXpowEquiv k r
    refine ⟨hrange, hdeg, by rw [hdeg], ⟨e⟩, e.finrank_eq.trans (Module.finrank_fin_fun k)⟩
  · intro k _
    let e1 := quotXpowEquiv k 1
    have hfr : Module.finrank k (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ 1}) = 1 :=
      e1.finrank_eq.trans (Module.finrank_fin_fun k)
    let ev0 : Polynomial k →ₐ[k] k := Polynomial.aeval 0
    have hker : Ideal.span {(Polynomial.X : Polynomial k)} = RingHom.ker ev0.toRingHom := by
      ext p
      rw [Ideal.mem_span_singleton, RingHom.mem_ker]
      change Polynomial.X ∣ p ↔ Polynomial.eval 0 p = 0
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    have hsurj : Function.Surjective ev0 := fun c => ⟨Polynomial.C c, by simp [ev0]⟩
    let φAlg : (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k)}) →ₐ[k] k :=
      Ideal.Quotient.liftₐ _ ev0 (fun p hp => by rw [hker] at hp; exact hp)
    have hbij : Function.Bijective φAlg := by
      refine ⟨?_, fun c => ⟨Ideal.Quotient.mk _ (Polynomial.C c),
        by change ev0 (Polynomial.C c) = c; simp [ev0]⟩⟩
      intro x y hxy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      apply Ideal.Quotient.eq.mpr
      rw [hker, RingHom.mem_ker, map_sub]
      exact sub_eq_zero.mpr hxy
    exact ⟨hfr, ⟨AlgEquiv.ofBijective φAlg hbij⟩⟩
  · intro k _ r w ⟨i, hi⟩
    have he0 : eulerClass k w = 0 := by
      unfold eulerClass
      have hp0 : ∏ j : Fin r, (w j : k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hi
      simp [hp0]
    have hg0 : gysinMap k w = 0 := by
      ext p; simp [gysinMap, he0]
    refine ⟨he0, hg0, by rw [hg0, LinearMap.ker_zero], by rw [hg0, LinearMap.range_zero]⟩
