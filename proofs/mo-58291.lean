import OMAStatements.S_mo_58291
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_58291 MvPolynomial

variable {σ k : Type} [Field k]

lemma eqn_mk (q : Place σ k) : Associates.mk (eqn q) = q.1 := Quot.out_eq q.1

lemma eqn_irr (q : Place σ k) : Irreducible (eqn q) := by
  have h := q.2
  rw [← eqn_mk q] at h
  exact Associates.irreducible_mk.1 h

lemma eqn_prime (q : Place σ k) : Prime (eqn q) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.1 (eqn_irr q)

lemma mult_mul (q : Place σ k) {a b : Poly σ k} (ha : a ≠ 0) (hb : b ≠ 0) :
    multiplicity (eqn q) (a * b) = multiplicity (eqn q) a + multiplicity (eqn q) b :=
  multiplicity_mul (eqn_prime q) (.of_prime_left (eqn_prime q) (mul_ne_zero ha hb))

lemma num_ne {f : Fun σ k} (hf : f ≠ 0) : IsFractionRing.num (Poly σ k) f ≠ 0 := by
  intro h
  apply hf
  have := IsFractionRing.mk'_num_den' (Poly σ k) f
  rw [h] at this
  simpa using this.symm

lemma den_ne (f : Fun σ k) : (IsFractionRing.den (Poly σ k) f : Poly σ k) ≠ 0 :=
  nonZeroDivisors.coe_ne_zero _

lemma am_ne {a : Poly σ k} (ha : a ≠ 0) : algebraMap (Poly σ k) (Fun σ k) a ≠ 0 := by
  simpa using ha

lemma cross {f : Fun σ k} {a b : Poly σ k} (hb : b ≠ 0)
    (h : f = algebraMap _ _ a / algebraMap _ _ b) :
    IsFractionRing.num (Poly σ k) f * b = a * IsFractionRing.den (Poly σ k) f := by
  have h1 := IsFractionRing.mk'_num_den' (Poly σ k) f
  rw [h, div_eq_div_iff (am_ne (by exact den_ne _)) (am_ne hb), ← map_mul, ← map_mul] at h1
  rw [h]
  exact IsFractionRing.injective (Poly σ k) (Fun σ k) h1

lemma ord_div (q : Place σ k) {a b : Poly σ k} (ha : a ≠ 0) (hb : b ≠ 0) :
    ord q (algebraMap _ (Fun σ k) a / algebraMap _ _ b) =
      (multiplicity (eqn q) a : ℤ) - multiplicity (eqn q) b := by
  have hf := div_ne_zero (am_ne ha) (am_ne hb)
  have h := congrArg (multiplicity (eqn q)) (cross hb rfl : _ = a * _)
  rw [mult_mul q (num_ne hf) hb, mult_mul q ha (den_ne _)] at h
  unfold ord
  omega

lemma ordInf_div {a b : Poly σ k} (ha : a ≠ 0) (hb : b ≠ 0) :
    ordInf (algebraMap _ (Fun σ k) a / algebraMap _ _ b) =
      (b.totalDegree : ℤ) - a.totalDegree := by
  have hf := div_ne_zero (am_ne ha) (am_ne hb)
  have h := congrArg totalDegree (cross hb rfl : _ = a * _)
  rw [totalDegree_mul_of_isDomain (num_ne hf) hb, totalDegree_mul_of_isDomain ha (den_ne _)] at h
  unfold ordInf
  omega

lemma exists_div {f : Fun σ k} (hf : f ≠ 0) : ∃ a b : Poly σ k, a ≠ 0 ∧ b ≠ 0 ∧
    f = algebraMap _ _ a / algebraMap _ _ b :=
  ⟨_, _, num_ne hf, den_ne f, (IsFractionRing.mk'_num_den' (Poly σ k) f).symm⟩

lemma ord_mul (q : Place σ k) {f g : Fun σ k} (hf : f ≠ 0) (hg : g ≠ 0) :
    ord q (f * g) = ord q f + ord q g := by
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_div hf
  obtain ⟨c, d, hc, hd, rfl⟩ := exists_div hg
  rw [div_mul_div_comm, ← map_mul, ← map_mul, ord_div q (mul_ne_zero ha hc) (mul_ne_zero hb hd),
    ord_div q ha hb, ord_div q hc hd, mult_mul q ha hc, mult_mul q hb hd]
  push_cast; ring

lemma ordInf_mul {f g : Fun σ k} (hf : f ≠ 0) (hg : g ≠ 0) :
    ordInf (f * g) = ordInf f + ordInf g := by
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_div hf
  obtain ⟨c, d, hc, hd, rfl⟩ := exists_div hg
  rw [div_mul_div_comm, ← map_mul, ← map_mul, ordInf_div (mul_ne_zero ha hc) (mul_ne_zero hb hd),
    ordInf_div ha hb, ordInf_div hc hd, totalDegree_mul_of_isDomain ha hc,
    totalDegree_mul_of_isDomain hb hd]
  push_cast; ring

lemma ord_poly (q : Place σ k) {a : Poly σ k} (ha : a ≠ 0) :
    ord q (algebraMap _ (Fun σ k) a) = multiplicity (eqn q) a := by
  have := ord_div q ha one_ne_zero
  rw [multiplicity_of_one_right (eqn_prime q).not_isUnit] at this
  simpa using this

lemma ordInf_poly {a : Poly σ k} (ha : a ≠ 0) :
    ordInf (algebraMap _ (Fun σ k) a) = -(a.totalDegree : ℤ) := by
  have := ordInf_div ha one_ne_zero
  simpa using this

/-- f has finite part D. -/
def Rep (D : Place σ k →₀ ℤ) (f : Fun σ k) : Prop :=
  f ≠ 0 ∧ (∀ q, D q = ord q f) ∧ (D.sum fun q c => c * ((eqn q).totalDegree : ℤ)) = - ordInf f

lemma Rep.mul {D E : Place σ k →₀ ℤ} {f g : Fun σ k} (h : Rep D f) (h' : Rep E g) :
    Rep (D + E) (f * g) := by
  refine ⟨mul_ne_zero h.1 h'.1, fun q => ?_, ?_⟩
  · rw [ord_mul q h.1 h'.1, Finsupp.add_apply, h.2.1, h'.2.1]
  · rw [Finsupp.sum_add_index' (by simp) (by intros; ring), h.2.2, h'.2.2, ordInf_mul h.1 h'.1]
    ring

lemma rep_unit {u : Poly σ k} (hu : IsUnit u) : Rep 0 (algebraMap _ (Fun σ k) u) := by
  refine ⟨am_ne hu.ne_zero, fun q => ?_, ?_⟩
  · rw [ord_poly q hu.ne_zero, multiplicity_of_isUnit_right (eqn_prime q).not_isUnit hu]
    simp
  · obtain ⟨v, hv⟩ := hu.exists_right_inv
    have h := congrArg totalDegree hv
    rw [totalDegree_mul_of_isDomain hu.ne_zero (right_ne_zero_of_mul_eq_one hv),
      totalDegree_one] at h
    rw [ordInf_poly hu.ne_zero]
    simp only [Finsupp.sum_zero_index]
    omega

lemma Rep.inv {D : Place σ k →₀ ℤ} {f : Fun σ k} (h : Rep D f) : Rep (-D) f⁻¹ := by
  have h1 := rep_unit (σ := σ) (k := k) isUnit_one
  rw [map_one, ← mul_inv_cancel₀ h.1] at h1
  have hi := inv_ne_zero h.1
  refine ⟨hi, fun q => ?_, ?_⟩
  · have := h1.2.1 q
    rw [ord_mul q h.1 hi, ← h.2.1] at this
    simp only [Finsupp.neg_apply, Finsupp.zero_apply] at *
    omega
  · have := h1.2.2
    rw [ordInf_mul h.1 hi] at this
    have h2 := h.2.2
    rw [Finsupp.sum_neg_index (by simp)]
    simp only [Finsupp.sum_zero_index, neg_mul, Finsupp.sum_neg] at *
    omega

lemma rep_prime {p : Poly σ k} (hp : Prime p) :
    Rep (Finsupp.single ⟨Associates.mk p, Associates.irreducible_mk.2 hp.irreducible⟩ 1)
      (algebraMap _ (Fun σ k) p) := by
  classical
  have key : ∀ q : Place σ k, eqn q ∣ p → Associated (eqn q) p := fun q h =>
    ((eqn_irr q).dvd_irreducible_iff_associated hp.irreducible).1 h
  refine ⟨am_ne hp.ne_zero, fun q => ?_, ?_⟩
  · rw [ord_poly q hp.ne_zero, Finsupp.single_apply]
    split_ifs with h
    · subst h
      have : Associated (eqn (⟨Associates.mk p, Associates.irreducible_mk.2 hp.irreducible⟩ : Place σ k)) p :=
        Associates.mk_eq_mk_iff_associated.1 (eqn_mk _)
      rw [← multiplicity_eq_of_associated_right this, multiplicity_self]
      rfl
    · rw [multiplicity_eq_zero.2]
      · rfl
      · intro hd
        apply h
        apply Subtype.ext
        rw [← eqn_mk q]
        exact (Associates.mk_eq_mk_iff_associated.2 (key q hd)).symm
  · have : Associated (eqn (⟨Associates.mk p, Associates.irreducible_mk.2 hp.irreducible⟩ : Place σ k)) p :=
      Associates.mk_eq_mk_iff_associated.1 (eqn_mk _)
    rw [Finsupp.sum_single_index (by simp), ordInf_poly hp.ne_zero]
    obtain ⟨u, hu⟩ := this
    have h2 := (rep_unit u.isUnit).2.2
    rw [ordInf_poly u.ne_zero] at h2
    have h := congrArg totalDegree hu
    rw [totalDegree_mul_of_isDomain (eqn_prime _).ne_zero u.ne_zero] at h
    simp only [Finsupp.sum_zero_index] at h2
    omega

lemma rep_poly (a : Poly σ k) : a ≠ 0 → ∃ D, Rep D (algebraMap _ (Fun σ k) a) := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp
  | h₂ u hu => exact fun _ => ⟨0, rep_unit hu⟩
  | h₃ a p ha hp ih =>
    intro _
    obtain ⟨D, hD⟩ := ih ha
    rw [map_mul]
    exact ⟨_, (rep_prime hp).mul hD⟩

lemma rep_exists {f : Fun σ k} (hf : f ≠ 0) : ∃ D, Rep D f := by
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_div hf
  obtain ⟨D, hD⟩ := rep_poly a ha
  obtain ⟨E, hE⟩ := rep_poly b hb
  exact ⟨_, div_eq_mul_inv (algebraMap _ (Fun σ k) a) _ ▸ hD.mul hE.inv⟩

lemma rep_surj (D : Place σ k →₀ ℤ) : ∃ f, Rep D f := by
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨_, rep_unit isUnit_one⟩
  | add D E h h' =>
    obtain ⟨f, hf⟩ := h
    obtain ⟨g, hg⟩ := h'
    exact ⟨_, hf.mul hg⟩
  | single q c =>
    have h1 : Rep (Finsupp.single q 1) (algebraMap _ (Fun σ k) (eqn q)) := by
      convert rep_prime (eqn_prime q) using 2
      exact Subtype.ext (eqn_mk q).symm
    induction c using Int.induction_on with
    | zero => exact ⟨_, by rw [Finsupp.single_zero]; exact rep_unit isUnit_one⟩
    | succ n ih =>
      obtain ⟨f, hf⟩ := ih
      exact ⟨_, by rw [Finsupp.single_add]; exact hf.mul h1⟩
    | pred n ih =>
      obtain ⟨f, hf⟩ := ih
      exact ⟨_, by rw [Finsupp.single_sub, sub_eq_add_neg]; exact hf.mul h1.inv⟩

lemma poly_of_ord {f : Fun σ k} (hf : f ≠ 0) (h : ∀ q, 0 ≤ ord q f) :
    ∃ a : Poly σ k, algebraMap _ _ a = f := by
  have hu : IsUnit (IsFractionRing.den (Poly σ k) f : Poly σ k) := by
    by_contra hu
    obtain ⟨p, hp, hd⟩ := WfDvdMonoid.exists_irreducible_factor hu (den_ne f)
    let q : Place σ k := ⟨Associates.mk p, Associates.irreducible_mk.2 hp⟩
    have ha : Associated (eqn q) p := Associates.mk_eq_mk_iff_associated.1 (eqn_mk q)
    have hd' : eqn q ∣ (IsFractionRing.den (Poly σ k) f : Poly σ k) := ha.dvd.trans hd
    have hn : ¬ eqn q ∣ IsFractionRing.num (Poly σ k) f := fun hn =>
      (eqn_prime q).not_isUnit (IsFractionRing.num_den_reduced (Poly σ k) f hn hd')
    have h1 := h q
    unfold ord at h1
    rw [multiplicity_eq_zero.2 hn] at h1
    have := multiplicity_ne_zero.2 hd'
    omega
  exact IsFractionRing.isInteger_of_isUnit_den hu

/-- Polynomials of degree at most d. -/
noncomputable def P (σ k : Type) [Field k] (d : ℤ) : Submodule k (Poly σ k) :=
  if 0 ≤ d then restrictTotalDegree σ k d.toNat else ⊥

lemma mem_P {d : ℤ} {a : Poly σ k} : a ∈ P σ k d ↔ a = 0 ∨ (a.totalDegree : ℤ) ≤ d := by
  unfold P
  split_ifs with h
  · rw [mem_restrictTotalDegree]
    constructor
    · intro h; right; omega
    · rintro (rfl | h)
      · simp
      · omega
  · rw [Submodule.mem_bot]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · omega

lemma finite_P (n : ℕ) (d : ℤ) : Module.Finite k (P (Fin n) k d) := by
  by_cases h : 0 ≤ d
  · have e : P (Fin n) k d = restrictTotalDegree (Fin n) k d.toNat := if_pos h
    rw [e]; infer_instance
  · have e : P (Fin n) k d = ⊥ := if_neg h
    rw [e]; infer_instance

lemma L_eq (D : Div σ k) : ∃ φ : Poly σ k →ₗ[k] Fun σ k, Function.Injective φ ∧
    L D = ((P σ k (deg D)).map φ : Submodule k (Fun σ k)) := by
  obtain ⟨h, hh⟩ := rep_surj D.1
  refine ⟨(LinearMap.mulRight k h⁻¹).comp (Algebra.linearMap (Poly σ k) (Fun σ k) |>.restrictScalars k),
    ?_, ?_⟩
  · intro a b hab
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply] at hab
    exact IsFractionRing.injective (Poly σ k) (Fun σ k)
      (mul_right_cancel₀ (inv_ne_zero hh.1) hab)
  · have hdeg : deg D = - ordInf h + D.2 := by rw [← hh.2.2]; rfl
    ext f
    simp only [Submodule.map_coe, Set.mem_image, SetLike.mem_coe, mem_P, LinearMap.comp_apply,
      LinearMap.mulRight_apply, LinearMap.restrictScalars_apply, Algebra.linearMap_apply]
    constructor
    · intro hf
      by_cases h0 : f = 0
      · exact ⟨0, Or.inl rfl, by simp [h0]⟩
      · obtain ⟨h1, h2⟩ := hf.resolve_left h0
        have hne := mul_ne_zero h0 hh.1
        obtain ⟨a, ha⟩ := poly_of_ord hne (fun q => by
          rw [ord_mul q h0 hh.1, ← hh.2.1]; exact h1 q)
        refine ⟨a, Or.inr ?_, by rw [ha, mul_inv_cancel_right₀ hh.1]⟩
        have ha0 : a ≠ 0 := by rintro rfl; exact hne (by simpa using ha.symm)
        have h3 := ordInf_poly ha0
        rw [ha, ordInf_mul h0 hh.1] at h3
        omega
    · rintro ⟨a, ha, rfl⟩
      by_cases h0 : a = 0
      · left; simp [h0]
      right
      have ha := ha.resolve_left h0
      have hi := hh.inv
      refine ⟨fun q => ?_, ?_⟩
      · rw [ord_mul q (am_ne h0) hi.1, ← hi.2.1, ord_poly q h0, Finsupp.neg_apply]
        omega
      · have h4 := (rep_unit (σ := σ) (k := k) isUnit_one).2.2
        rw [map_one, ← mul_inv_cancel₀ hh.1, ordInf_mul hh.1 hi.1] at h4
        simp only [Finsupp.sum_zero_index] at h4
        rw [ordInf_mul (am_ne h0) hi.1, ordInf_poly h0]
        omega

lemma span_L (D : Div σ k) : ∃ φ : Poly σ k →ₗ[k] Fun σ k, Function.Injective φ ∧
    L D = ((P σ k (deg D)).map φ : Submodule k (Fun σ k)) ∧
    Submodule.span k (L D) = (P σ k (deg D)).map φ := by
  obtain ⟨φ, h1, h2⟩ := L_eq D
  exact ⟨φ, h1, h2, by rw [h2, Submodule.span_eq]⟩

lemma l_eq (D : Div σ k) : l D = Module.finrank k (P σ k (deg D)) := by
  obtain ⟨φ, h1, h2, h3⟩ := span_L D
  unfold l
  rw [h3]
  exact (Submodule.equivMapOfInjective φ h1 _).finrank_eq.symm

lemma finrank_neg {d : ℤ} (hd : d < 0) : Module.finrank k (P σ k d) = 0 := by
  rw [P, if_neg (by omega), finrank_bot]

lemma finrank_zero : Module.finrank k (P σ k 0) = 1 := by
  have : P σ k 0 = Submodule.span k {1} := by
    ext a
    rw [mem_P, Submodule.mem_span_singleton]
    constructor
    · rintro (rfl | h)
      · exact ⟨0, by simp⟩
      · have h : a.totalDegree = 0 := by omega
        exact ⟨a.coeff 0, by rw [smul_eq_C_mul, mul_one]; exact (totalDegree_eq_zero_iff_eq_C.1 h).symm⟩
    · rintro ⟨c, rfl⟩
      right
      rw [smul_eq_C_mul, mul_one, totalDegree_C]
      simp
  rw [this, finrank_span_singleton one_ne_zero]

lemma finrank_nat (n m : ℕ) :
    Module.finrank k (restrictTotalDegree (Fin n) k m) = (n + m).choose n := by
  classical
  have e : {s : Fin n →₀ ℕ | (s.sum fun _ e => e) ≤ m} =
      ↑((Finset.range (m + 1)).biUnion fun i => (Finset.univ : Finset (Fin n)).finsuppAntidiag i) := by
    ext s
    simp [Finset.mem_finsuppAntidiag, Finsupp.sum_fintype, Nat.lt_succ_iff]
  rw [restrictTotalDegree, Module.finrank_eq_nat_card_basis (basisRestrictSupport k _), e,
    Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_biUnion]
  · simp only [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ, Fintype.card_fin]
    rw [Nat.sum_range_multichoose, add_comm]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro s hs hs'
    rw [Finset.mem_finsuppAntidiag] at hs hs'
    exact hij (hs.1.symm.trans hs'.1)

lemma finrank_nonneg (n : ℕ) {d : ℤ} (hd : 0 ≤ d) :
    Module.finrank k (P (Fin n) k d) = (n + d.toNat).choose n := by
  rw [P, if_pos hd, finrank_nat]

lemma deg_W_sub (n : ℕ) (D : Div (Fin n) k) : deg (W n k - D) = -((n : ℤ) + 1) - deg D := by
  classical
  have : (W n k - D).1 = - D.1 := by simp [W]
  have h2 : (W n k - D).2 = -((n : ℤ) + 1) - D.2 := by simp [W]
  unfold deg
  rw [this, h2, Finsupp.sum_neg_index (by simp)]
  simp only [neg_mul, Finsupp.sum_neg]
  ring

lemma rr (n : ℕ) (d : ℤ) : (Module.finrank k (P (Fin n) k d) : ℤ) +
    (-1) ^ n * Module.finrank k (P (Fin n) k (-((n : ℤ) + 1) - d)) = Ring.choose (d + n) n := by
  rcases le_or_gt 0 d with hd | hd
  · rw [finrank_nonneg n hd, finrank_neg (by omega)]
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hd
    rw [← Nat.cast_add, Ring.choose_natCast, add_comm]
    simp [add_comm]
  · rw [finrank_neg hd]
    rcases le_or_gt 0 (-((n : ℤ) + 1) - d) with he | he
    · rw [finrank_nonneg n he]
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le he
      rw [hm, show d + n = -((m : ℤ) + 1) by omega, Ring.choose_neg,
        show (m : ℤ) + 1 + n - 1 = ((n + m : ℕ) : ℤ) by push_cast; ring, Ring.choose_natCast]
      simp [Int.negOnePow_def, Units.smul_def]
    · rw [finrank_neg he]
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ d + n by omega)
      rw [hm, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
      simp

end OMA_Helpers

open OMA.S_mo_58291 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_58291.main := by
  intro k _
  refine ⟨fun σ f hf => ?_, fun σ D => ⟨?_, fun h => ?_, fun h => ?_⟩, fun n D => ⟨?_, fun h => ?_, ?_⟩,
    fun σ D hσ hD hfin => ?_⟩
  · obtain ⟨E, h1, h2, h3⟩ := rep_exists hf
    refine ⟨(E, ordInf f), h2, rfl, ?_⟩
    unfold deg
    simp only
    rw [h3]; ring
  · obtain ⟨φ, h1, h2, h3⟩ := span_L D
    rw [h3, h2]
  · obtain ⟨φ, h1, h2, h3⟩ := span_L D
    rw [h2, P, if_neg (by omega)]
    simp
  · rw [l_eq, h, finrank_zero]
  · obtain ⟨φ, h1, h2, h3⟩ := span_L D
    rw [h3]
    have := finite_P (k := k) n (deg D)
    infer_instance
  · rw [l_eq, finrank_nonneg n h]
  · rw [l_eq, l_eq, deg_W_sub, rr]
  · obtain ⟨φ, h1, h2, h3⟩ := span_L D
    rw [h3] at hfin
    have : Module.Finite k (P σ k (deg D)) :=
      Module.Finite.equiv (Submodule.equivMapOfInjective φ h1 _).symm
    let v : σ → P σ k (deg D) := fun i => ⟨MvPolynomial.X i, mem_P.2 (Or.inr (by
      rw [MvPolynomial.totalDegree_X]; push_cast; omega))⟩
    have hv : LinearIndependent k v :=
      LinearIndependent.of_comp (P σ k (deg D)).subtype (MvPolynomial.linearIndependent_X σ k)
    have := hv.finite
    exact not_finite σ
