import OMAStatements.S_mo_301660

/-!
Source: https://mathoverflow.net/questions/301660
Credit: @Cameron-Lyons (Codex)

First project a closed incidence set onto one affine coordinate. Chevalley
gives a constructible image. Its generic membership decides membership
for all but finitely many scalars, with the Nullstellensatz providing
actual witnesses. Apply this both to the shift comparison and to the
orbit of a single member. A cofinite set of successful shifts puts a
whole tail of the natural numbers into that orbit.
-/

namespace OMA.S_mo_301660
open MvPolynomial Filter
noncomputable section
variable {K : Type} [Field K]

section projection
open PrimeSpectrum Topology
variable {ι : Type} [Finite ι]

def rationalPt (t : K) : PrimeSpectrum (Polynomial K) :=
  ⟨RingHom.ker (Polynomial.evalRingHom t), RingHom.ker_isPrime _⟩

lemma on_basic (p : Polynomial K) :
    ∀ᶠ t in cofinite, rationalPt t ∈ basicOpen p ↔ ⊥ ∈ basicOpen p := by
  by_cases h : p = 0
  · simp [h]
  filter_upwards [(Polynomial.finite_setOfPred_isRoot h).eventually_cofinite_notMem] with t ht
  simp_all [rationalPt]

/-- On the affine line, constructible membership agrees generically with the generic point. -/
lemma on_set {S : Set (PrimeSpectrum (Polynomial K))} (hs : IsConstructible S) :
    ∀ᶠ t in cofinite, rationalPt t ∈ S ↔ ⊥ ∈ S := by
  induction S, hs using IsConstructible.induction_of_isTopologicalBasis
      _ (isTopologicalBasis_basic_opens (R := Polynomial K)) with
  | isCompact_basis i => exact isCompact_basicOpen _
  | sdiff p s hs =>
    filter_upwards [on_basic p, (eventually_all_finite hs).2 fun q _ => on_basic q] with t ht hq
    simp only [Set.mem_sdiff, Set.mem_iUnion, SetLike.mem_coe, ht, exists₂_congr hq]
  | union s hs u hu is iu => filter_upwards [is, iu] with t a b using a.or b

def axis (K : Type) [Field K] (i : ι) : Polynomial K →+* MvPolynomial ι K :=
  (Polynomial.aeval (X i)).toRingHom

lemma eval_axis (v : ι → K) (i : ι) :
    (eval v).comp (axis K i) = Polynomial.evalRingHom (v i) := by
  ext <;> simp [axis]

/-- The elimination ideal detects the generic behavior of a coordinate projection. -/
lemma projection [IsAlgClosed K] (I : Ideal (MvPolynomial ι K)) (i : ι) :
    ∀ᶠ t in cofinite, (∃ v : ι → K, v i = t ∧ ∀ p ∈ I, eval v p = 0) ↔
        I.comap (axis K i) = ⊥ := by
  have hf : (axis K i).FinitePresentation := by
    refine RingHom.FinitePresentation.of_finiteType.1 (.of_comp_finiteType (f := Polynomial.C) ?_)
    rw [show (axis K i).comp Polynomial.C = algebraMap K _ by ext; simp [axis],
      RingHom.finiteType_algebraMap]
    infer_instance
  filter_upwards [on_set (isConstructible_comap_image hf ((isRetrocompact_zeroLocus_compl_of_fg
    (IsNoetherian.noetherian I)).isConstructible (isClosed_zeroLocus _).isOpen_compl).of_compl)]
    with t ht
  refine Iff.trans ⟨?_, ?_⟩ (ht.trans ⟨?_, ?_⟩)
  · rintro ⟨v, rfl, hv⟩
    exact ⟨⟨_, RingHom.ker_isPrime (eval v)⟩, hv,
      PrimeSpectrum.ext (congrArg RingHom.ker (eval_axis v i))⟩
  · rintro ⟨q, hq, he⟩
    obtain ⟨M, hM, hm⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
    obtain ⟨v, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hM
    have hp : Polynomial.X - Polynomial.C t ∈ (rationalPt t).asIdeal := by simp [rationalPt]
    rw [← he] at hp
    refine ⟨v, ?_, fun p hp => hm (hq hp) v rfl⟩
    simpa [axis, sub_eq_zero] using hm (Ideal.mem_comap.1 hp) v rfl
  · rintro ⟨q, hq, he⟩
    exact bot_unique ((Ideal.comap_mono (show I ≤ q.asIdeal from hq)).trans
      (congrArg asIdeal he).le)
  · intro he
    obtain ⟨P, hP, hp, hc⟩ := Ideal.exists_ideal_comap_le_prime ⊥ I he.le
    exact ⟨⟨P, hp⟩, hP, PrimeSpectrum.ext (bot_unique hc)⟩
end projection

lemma change_one (p : Form K) : change (1 : Mat K) p = p := by
  simp [change, Matrix.one_apply, ite_mul]

lemma change_mul (M N : Mat K) (p : Form K) :
    change N (change M p) = change (M*N) p := by
  unfold change
  rw [bind₁_bind₁]
  congr 2
  funext i
  simp only [map_sum, map_mul, bind₁_C_right, bind₁_X_right, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

lemma change_C (M : Mat K) (a : K) : change M (C a) = C a := bind₁_C_right _ _

lemma same_self (p : Form K) : Same p p :=
  ⟨1,1,by simp,one_ne_zero,by simp [change_one]⟩

lemma same_symm {p q : Form K} (h : Same p q) : Same q p := by
  obtain ⟨M,a,hM,ha,rfl⟩ := h
  have hu := isUnit_iff_ne_zero.mpr hM
  refine ⟨M⁻¹,a⁻¹,(Matrix.isUnit_nonsing_inv_det M hu).ne_zero,inv_ne_zero ha,?_⟩
  rw [map_mul, change_C, change_mul, Matrix.mul_nonsing_inv _ hu, change_one,
    ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]

lemma same_trans {p q r : Form K} (h : Same p q) (h' : Same q r) : Same p r := by
  obtain ⟨M,a,hM,ha,rfl⟩ := h
  obtain ⟨N,b,hN,hb,rfl⟩ := h'
  refine ⟨M*N,b*a,by simp [hM, hN],mul_ne_zero hb ha,?_⟩
  rw [map_mul, map_mul, change_C, change_mul, mul_assoc]

def pointMatrix (v : Index → K) : Mat K := fun i j => v (.inl (i,j))

lemma specialize_change (v : Index → K) (P : Form (Rng K)) :
    MvPolynomial.map (eval v) (change (genericMatrix K) P) =
      change (pointMatrix v) (MvPolynomial.map (eval v) P) := by
  simp [change, map_bind₁,pointMatrix,genericMatrix]

lemma specialize_form (v : Index → K) (P : Form K) :
    MvPolynomial.map (eval v) (liftForm P) = P := by
  ext m; simp [liftForm, coeff_map]

lemma specialize_family (v : Index → K) (p q : Form K) :
    MvPolynomial.map (eval v) (family p q) = member p q (v (.inr 0)) := by
  simp [member,family,specialize_form]

lemma specialize_det (v : Index → K) :
    eval v (invert K) = v (.inr 2) * (v (.inr 1) * (pointMatrix v).det) - 1 := by
  have h : (eval v).mapMatrix (genericMatrix K) = pointMatrix v := by
    ext i j
    simp [pointMatrix, genericMatrix,RingHom.mapMatrix_apply]
  rw [invert,map_sub,map_mul,map_mul,map_one,RingHom.map_det,h,eval_X,eval_X]

lemma eval_coeffs (v : Index → K) (P : Form (Rng K)) :
    ((fun m => coeff m P) '' (P.support : Set (V →₀ ℕ))) ⊆
      (RingHom.ker (eval v) : Set (Rng K)) ↔ MvPolynomial.map (eval v) P = 0 := by
  constructor
  · intro h
    ext m
    rw [coeff_map,coeff_zero]
    by_cases hm : m ∈ P.support
    · exact h ⟨m,hm,rfl⟩
    rw [notMem_support_iff.mp hm,map_zero]
  · rintro h _ ⟨m,_,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,← coeff_map,h,coeff_zero]

lemma incidence_point (v : Index → K) (p q r s : Form K) :
    (∀ f ∈ incidence p q r s, eval v f = 0) ↔
      v (.inr 2) * (v (.inr 1) * (pointMatrix v).det) = 1 ∧
      C (v (.inr 1)) * change (pointMatrix v) (member p q (v (.inr 0))) =
        member r s (v (.inr 0)) := by
  change incidence p q r s ≤ RingHom.ker (eval v) ↔ _
  rw [incidence, Ideal.span_le, Set.insert_subset_iff,SetLike.mem_coe, RingHom.mem_ker,
    specialize_det,sub_eq_zero,eval_coeffs,difference,map_sub,map_mul,map_C,
    eval_X,specialize_change,specialize_family,specialize_family,sub_eq_zero]

/-- Recover an actual invertible matrix and scalar from the coefficient system. -/
lemma comparison (p q r s : Form K) (t : K) :
    (∃ v : Index → K, v (.inr 0) = t ∧ ∀ f ∈ incidence p q r s, eval v f = 0) ↔
      Same (member p q t) (member r s t) := by
  constructor
  · rintro ⟨v,rfl,h⟩
    obtain ⟨he,hv⟩ := (incidence_point v p q r s).1 h
    have hn := right_ne_zero_of_mul_eq_one he
    exact ⟨_,_,right_ne_zero_of_mul hn,left_ne_zero_of_mul hn,hv⟩
  · rintro ⟨M,a,hM,ha,he⟩
    exact ⟨Sum.elim (fun ij => M ij.1 ij.2) ![t,a,(a * M.det)⁻¹],rfl,
      (incidence_point _ p q r s).2 ⟨inv_mul_cancel₀ (mul_ne_zero ha hM),he⟩⟩

lemma comparison_generic [IsAlgClosed K] (p q r s : Form K) :
    ∀ᶠ t : K in cofinite, Same (member p q t) (member r s t) ↔
      (incidence p q r s).comap (axis K (.inr 0)) = ⊥ :=
  (projection (incidence p q r s) (.inr 0)).mono fun t ht => (comparison p q r s t).symm.trans ht

lemma shift_eq (p q : Form K) (t : K) : member p q (t+1) = member (p+q) q t := by
  rw [member, member, map_add, map_one]; ring

lemma has_shift [IsAlgClosed K] (p q : Form K) :
    ∀ᶠ t : K in cofinite, Same (member p q t) (member p q (t+1)) ↔ eliminant p q = ⊥ :=
  (comparison_generic p q (p+q) q).mono fun t ht => by rwa [shift_eq]

lemma many_to_general [IsAlgClosed K] (p q : Form K) (t : K)
    (h : ∃ᶠ u in cofinite, Same (member p q t) (member p q u)) : ConstantClass p q := by
  have hh := comparison_generic (member p q t) 0 p q
  simp only [show ∀ u, member (member p q t) 0 u = member p q t by simp [member]] at hh
  obtain ⟨u,hu,he⟩ := (h.and_eventually hh).exists
  exact ⟨t,hh.mono fun w hw => hw.2 (he.1 hu)⟩

/-- The natural number tail is infinite in characteristic zero. -/
lemma constant_iff [IsAlgClosed K] [CharZero K] (p q : Form K) :
    ConstantClass p q ↔ eliminant p q = ⊥ := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨u,hu,hv,he⟩ := (ht.and (((add_left_injective 1).tendsto_cofinite.eventually ht).and
      (has_shift p q))).exists
    exact he.1 (same_trans (same_symm hu) hv)
  · intro h
    have hc := (Nat.cast_injective (R := K)).tendsto_cofinite.mono_left atTop_le_cofinite
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hc.eventually ((has_shift p q).mono fun u hu => hu.2 h))
    refine many_to_general p q N (hc.frequently (Eventually.frequently ?_))
    filter_upwards [eventually_ge_atTop N] with n hn
    induction n,hn using Nat.le_induction with
    | base => exact same_self _
    | succ m hm ih =>
      rw [Nat.cast_succ]
      exact same_trans ih (hN m hm)

lemma obstruction (p q : Form K) {u : Polynomial K} (hu : u ∈ eliminant p q)
    {t : K} (ht : Same (member p q t) (member p q (t+1))) : u.eval t = 0 := by
  obtain ⟨v,rfl,h⟩ := (comparison p q (p+q) q t).2 (shift_eq p q t ▸ ht)
  rw [← Polynomial.coe_evalRingHom, ← eval_axis v]
  exact h _ (Ideal.mem_comap.1 hu)

lemma classes_finite [IsAlgClosed K] [CharZero K] (p q : Form K)
    (h : eliminant p q ≠ ⊥) (t : K) :
    {u : K | Same (member p q t) (member p q u)}.Finite :=
  Set.not_infinite.1 fun hi =>
    h ((constant_iff p q).1 (many_to_general p q t (frequently_cofinite_iff_infinite.2 hi)))

end
end OMA.S_mo_301660

open OMA.S_mo_301660 in
theorem OMA.solution : type_of% @OMA.S_mo_301660.main := by
  exact fun p q => ⟨constant_iff p q, fun _ hu _ => obstruction p q hu, classes_finite p q⟩
