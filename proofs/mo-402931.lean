import OMAStatements.S_mo_402931
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_402931
open scoped PowerSeries.WithPiTopology

lemma huber_top {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (I : Ideal A) (hfg : I.FG) (hI : IsAdic I) : IsHuberPair A ⊤ := by
  have hI' := isAdic_iff.1 hI
  refine ⟨⟨inferInstance, ⊤, isOpen_univ, I.map (Subring.topEquiv (R := A)).symm.toRingHom,
    hfg.map _, ?_⟩, isOpen_univ, fun _ _ => trivial, ?_⟩
  · have key : ∀ n, ((I.map (Subring.topEquiv (R := A)).symm.toRingHom ^ n : Ideal _) :
        Set (⊤ : Subring A)) = Subtype.val ⁻¹' ((I ^ n : Ideal A) : Set A) := by
      intro n
      rw [← Ideal.map_pow]
      ext y
      constructor
      · intro hy
        have := Ideal.mem_map_of_mem (Subring.topEquiv (R := A)).toRingHom hy
        rw [Ideal.map_map] at this
        have e : (Subring.topEquiv (R := A)).toRingHom.comp
          (Subring.topEquiv (R := A)).symm.toRingHom = RingHom.id A := by ext; rfl
        rw [e, Ideal.map_id] at this
        exact this
      · intro hy
        exact Ideal.mem_map_of_mem (Subring.topEquiv (R := A)).symm.toRingHom hy
    refine isAdic_iff.2 ⟨fun n => ?_, fun s hs => ?_⟩
    · rw [key]
      exact (hI'.1 n).preimage continuous_subtype_val
    · rw [nhds_subtype_eq_comap] at hs
      obtain ⟨t, ht, hts⟩ := hs
      obtain ⟨n, hn⟩ := hI'.2 t ht
      refine ⟨n, ?_⟩
      rw [key]
      exact fun y hy => hts (hn hy)
  · intro a _ U hU
    obtain ⟨n, hn⟩ := hI'.2 U hU
    exact ⟨_, (hI'.1 n).mem_nhds (I ^ n).zero_mem, fun v hv s _ => hn ((I ^ n).mul_mem_right s hv)⟩

lemma complete_of {A : Type} [CommRing A] [u : UniformSpace A] [IsUniformAddGroup A]
    [T2Space A] [CompleteSpace A] : IsCompleteRing A := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [IsUniformAddGroup.rightUniformSpace_eq]
  infer_instance

section K
variable {K : Type} [NormedField K] [IsUltrametricDist K]

lemma adicK (O : Subring K) (hO : ∀ x, x ∈ O ↔ ‖x‖ ≤ 1) (π : O) (h0 : 0 < ‖(π : K)‖)
    (h1 : ‖(π : K)‖ < 1) : IsAdic (Ideal.span {π}) := by
  have key : ∀ n, ((Ideal.span {π} ^ n : Ideal O) : Set O) =
      Subtype.val ⁻¹' (Metric.closedBall (0 : K) (‖(π : K)‖ ^ n)) := by
    intro n
    ext y
    rw [Ideal.span_singleton_pow, SetLike.mem_coe, Ideal.mem_span_singleton]
    simp only [Set.mem_preimage, mem_closedBall_zero_iff]
    constructor
    · rintro ⟨c, rfl⟩
      have := (hO c).1 c.2
      simp only [Subring.coe_mul, Subring.coe_pow, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) this
    · intro h
      have hne : (π : K) ≠ 0 := norm_pos_iff.1 h0
      refine ⟨⟨(y : K) / (π : K) ^ n, (hO _).2 ?_⟩, ?_⟩
      · rw [norm_div, norm_pow]
        exact div_le_one_of_le₀ h (by positivity)
      · ext
        simp only [Subring.coe_mul, Subring.coe_pow]
        field_simp
  refine isAdic_iff.2 ⟨fun n => ?_, fun s hs => ?_⟩
  · rw [key]
    exact (IsUltrametricDist.isOpen_closedBall _ (by positivity)).preimage continuous_subtype_val
  · rw [nhds_subtype_eq_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 ht
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε h1
    refine ⟨n, ?_⟩
    rw [key]
    intro y hy
    apply hts
    apply hb
    simp only [Set.mem_preimage, mem_closedBall_zero_iff] at hy
    simpa using hy.trans_lt hn

lemma intK (O : Subring K) (hO : ∀ x, x ∈ O ↔ ‖x‖ ≤ 1) (a : K) (ha : IsIntegral O a) :
    a ∈ O := by
  have hv : (NormedField.valuation (K := K)).Integers O :=
    { hom_inj := Subtype.val_injective
      map_le_one := fun x => (hO x).1 x.2
      exists_of_le_one := fun {r} hr => ⟨⟨r, (hO r).2 hr⟩, rfl⟩ }
  have h := Valuation.Integers.mem_of_integral hv ha
  rw [Valuation.mem_integer_iff, NormedField.valuation_apply] at h
  exact (hO a).2 h

lemma bddK (a : K) (ha : ‖a‖ ≤ 1) : IsBoundedSet (Set.range fun n : ℕ => a ^ n) := by
  intro U hU
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨_, Metric.ball_mem_nhds 0 hε, ?_⟩
  rintro v hv _ ⟨n, rfl⟩
  apply hb
  rw [mem_ball_zero_iff] at hv ⊢
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha)).trans_lt hv

lemma huberK (O : Subring K) (hO : ∀ x, x ∈ O ↔ ‖x‖ ≤ 1) (π : K) (h0 : 0 < ‖π‖)
    (h1 : ‖π‖ < 1) : IsHuberPair K O := by
  have hop : IsOpen (O : Set K) := by
    have : (O : Set K) = Metric.closedBall 0 1 := by ext x; simp [hO]
    rw [this]
    exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  have hpi : π ∈ O := (hO _).2 h1.le
  have hfg : (Ideal.span {(⟨π, hpi⟩ : O)}).FG := Submodule.fg_span_singleton _
  have had := adicK O hO ⟨π, hpi⟩ h0 h1
  have hr : IsHuberRing K := ⟨inferInstance, O, hop, _, hfg, had⟩
  exact ⟨hr, hop, intK O hO, fun a ha => bddK a ((hO a).1 ha)⟩

lemma evalK (p : ℕ) [Fact p.Prime] [CompleteSpace K] [NormedAlgebra ℚ_[p] K]
    (O : Subring K) (hO : ∀ x, x ∈ O ↔ ‖x‖ ≤ 1) (π : K) (h0 : 0 < ‖π‖)
    (h1 : ‖π‖ < 1) : ∃ g : PowerSeries ℤ_[p] →+* K, Continuous g ∧ (∀ f, g f ∈ O) ∧
      (∀ a : ℤ_[p], g (PowerSeries.C a) = algebraMap ℚ_[p] K a) ∧ g PowerSeries.X = π := by
  let x : O := ⟨π, (hO _).2 h1.le⟩
  have had := adicK O hO x h0 h1
  haveI : IsLinearTopology O O :=
    IsLinearTopology.mk_of_hasBasis O (had.hasBasis_nhds_zero)
  have hcl : IsClosed (O : Set K) := by
    have : (O : Set K) = Metric.closedBall 0 1 := by ext x; simp [hO]
    rw [this]
    exact Metric.isClosed_closedBall
  haveI : CompleteSpace O := hcl.completeSpace_coe
  let φ : ℤ_[p] →+* O := ((algebraMap ℚ_[p] K).comp (PadicInt.subring p).subtype).codRestrict O
    (fun a => (hO _).2 (by
      show ‖algebraMap ℚ_[p] K a‖ ≤ 1
      rw [norm_algebraMap']; exact a.2))
  have hφ : Continuous φ :=
    ((continuous_algebraMap ℚ_[p] K).comp continuous_subtype_val).subtype_mk _
  have hx : PowerSeries.HasEval x := by
    show Filter.Tendsto _ _ _
    rw [tendsto_subtype_rng]
    simpa using tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1
  refine ⟨O.subtype.comp (PowerSeries.eval₂Hom hφ hx), ?_, fun f => Subtype.prop _, ?_, ?_⟩
  · refine continuous_subtype_val.comp ?_
    rw [PowerSeries.coe_eval₂Hom]
    exact PowerSeries.continuous_eval₂ hφ hx
  · intro a
    simp only [RingHom.comp_apply, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]
    rfl
  · simp only [RingHom.comp_apply, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]
    rfl
end K

section Z
variable (p : ℕ) [Fact p.Prime]

lemma adicZ : IsAdic (Ideal.span {(p : ℤ_[p])}) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have key : ∀ n : ℕ, ((Ideal.span {(p : ℤ_[p])} ^ n : Ideal ℤ_[p]) : Set ℤ_[p]) =
      Metric.closedBall 0 ((p : ℝ) ^ (-n : ℤ)) := by
    intro n
    ext y
    rw [Ideal.span_singleton_pow, SetLike.mem_coe, ← PadicInt.norm_le_pow_iff_mem_span_pow,
      mem_closedBall_zero_iff]
  refine isAdic_iff.2 ⟨fun n => ?_, fun s hs => ?_⟩
  · rw [key]
    exact IsUltrametricDist.isOpen_closedBall _ (by positivity)
  · obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hs
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp)
    refine ⟨n, ?_⟩
    rw [key]
    refine (Metric.closedBall_subset_ball ?_).trans hb
    simpa using hn

lemma adicPS : IsAdic (Ideal.span {PowerSeries.C (p : ℤ_[p])} ⊔
    Ideal.span {(PowerSeries.X : PowerSeries ℤ_[p])}) := by
  have hZ := isAdic_iff.1 (adicZ p)
  refine isAdic_iff.2 ⟨fun n => ?_, fun s hs => ?_⟩
  · refine AddSubgroup.isOpen_of_mem_nhds (Submodule.toAddSubgroup _) (g := 0) ?_
    have hU : (⋂ k ∈ Finset.range n, (PowerSeries.coeff (R := ℤ_[p]) k) ⁻¹'
        ((Ideal.span {(p : ℤ_[p])} ^ n : Ideal ℤ_[p]) : Set ℤ_[p])) ∈
        nhds (0 : PowerSeries ℤ_[p]) := by
      rw [Filter.biInter_finset_mem]
      intro k _
      refine ((hZ.1 n).preimage (PowerSeries.WithPiTopology.continuous_coeff _ k)).mem_nhds ?_
      simp
    refine Filter.mem_of_superset hU ?_
    intro f hf
    simp only [Set.mem_iInter, Finset.mem_range, Set.mem_preimage, SetLike.mem_coe,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hf
    show f ∈ (_ ^ n : Ideal _)
    have h2 : ∃ g, f - (PowerSeries.trunc n f : PowerSeries ℤ_[p]) = PowerSeries.X ^ n * g := by
      refine PowerSeries.X_pow_dvd_iff.2 fun m hm => ?_
      simp [PowerSeries.coeff_trunc, hm]
    have h3 : PowerSeries.C (p : ℤ_[p]) ^ n ∣ (PowerSeries.trunc n f : PowerSeries ℤ_[p]) := by
      have h4 : Polynomial.C ((p : ℤ_[p]) ^ n) ∣ PowerSeries.trunc n f := by
        rw [Polynomial.C_dvd_iff_dvd_coeff]
        intro m
        rw [PowerSeries.coeff_trunc]
        split_ifs with h
        · exact hf m h
        · exact dvd_zero _
      have h5 := map_dvd (Polynomial.coeToPowerSeries.ringHom (R := ℤ_[p])) h4
      rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_C, map_pow] at h5
      exact h5
    obtain ⟨g, hg⟩ := h2
    obtain ⟨c, hc⟩ := h3
    rw [sub_eq_iff_eq_add.1 hg, hc]
    refine add_mem (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ?_ n))
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ?_ n))
    · exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    · exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  · have h1 : ∃ n, ∀ f : PowerSeries ℤ_[p],
        (∀ k < n, PowerSeries.coeff k f ∈ Ideal.span {(p : ℤ_[p])} ^ n) → f ∈ s := by
      by_contra! hcon
      choose f hf hfs using hcon
      have : Filter.Tendsto f Filter.atTop (nhds 0) := by
        rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
        intro d
        rw [map_zero]
        intro t ht
        obtain ⟨m, hm⟩ := hZ.2 t ht
        rw [Filter.mem_map]
        filter_upwards [Filter.eventually_ge_atTop (max m (d + 1))] with n hn
        exact hm (Ideal.pow_le_pow_right (le_trans (le_max_left _ _) hn)
          (hf n d (lt_of_lt_of_le (Nat.lt_succ_self d) (le_trans (le_max_right _ _) hn))))
      obtain ⟨n, hn⟩ := (this.eventually hs).exists
      exact hfs n hn
    obtain ⟨n, hn⟩ := h1
    refine ⟨n + n, fun f hf => hn f fun k hk => ?_⟩
    have := Ideal.sup_pow_add_le_pow_sup_pow hf
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow, Submodule.mem_sup] at this
    obtain ⟨a, ha, b, hb, rfl⟩ := this
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ha
    have hb' := PowerSeries.X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1 hb) k hk
    rw [map_add, hb', add_zero, ← map_pow, PowerSeries.coeff_C_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n)

lemma exK (N : ℕ) : ∃ (K : Type) (_ : NormedField K) (_ : IsUltrametricDist K)
    (_ : CompleteSpace K) (_ : NormedAlgebra ℚ_[p] K) (x : K),
      x ^ (N + 1) = algebraMap ℚ_[p] K p := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ_[p] (PadicAlgCl p) p)
    (Nat.succ_pos N)
  refine ⟨PadicComplex p, inferInstance, inferInstance, inferInstance, inferInstance,
    algebraMap (PadicAlgCl p) (PadicComplex p) z, ?_⟩
  rw [← map_pow, hz]
  rfl
end Z
end OMA_Helpers

open OMA_Helpers OMA.S_mo_402931 in
open scoped PowerSeries.WithPiTopology in
theorem OMA.solution : type_of% @OMA.S_mo_402931.main := by
  intro p _
  have hp0 : 0 < ‖(p : ℚ_[p])‖ := norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hp1 : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  refine ⟨⟨huber_top _ (Submodule.fg_span_singleton _) (adicZ p), complete_of⟩,
    ⟨huberK _ (fun x => Iff.rfl) _ hp0 hp1, complete_of⟩,
    ⟨huber_top _ (Submodule.FG.sup (Submodule.fg_span_singleton _)
      (Submodule.fg_span_singleton _)) (adicPS p), ?_⟩,
    ⟨continuous_subtype_val, fun a _ => a.2⟩, ⟨?_, fun _ _ => trivial⟩, ?_⟩
  · exact complete_of (u := PowerSeries.WithPiTopology.instUniformSpace ℤ_[p])
  · exact PowerSeries.WithPiTopology.continuous_C
  rintro ⟨P, _, _, Pp, i, j, hP, hi, hj, hij, huniv⟩
  haveI : IsTopologicalRing P := hP.1.1
  have ht : Filter.Tendsto (fun n : ℕ => i (p : ℚ_[p])⁻¹ * j (PowerSeries.X ^ n))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (PowerSeries.X ^ n : PowerSeries ℤ_[p]))
      Filter.atTop (nhds 0) := PowerSeries.HasEval.X
    have h2 := ((hj.1.tendsto 0).comp h1).const_mul (i (p : ℚ_[p])⁻¹)
    rw [map_zero, mul_zero] at h2
    exact h2
  obtain ⟨N, hN⟩ := (ht.eventually (hP.2.1.mem_nhds Pp.zero_mem)).exists
  obtain ⟨K, _, _, _, _, x, hx⟩ := exK p N
  let O : Subring K := (NormedField.valuation (K := K)).integer
  have hO : ∀ x, x ∈ O ↔ ‖x‖ ≤ 1 := fun x => by
    rw [Valuation.mem_integer_iff, NormedField.valuation_apply]; rfl
  have hxn : ‖x‖ ^ (N + 1) = ‖(p : ℚ_[p])‖ := by
    rw [← norm_pow, hx, norm_algebraMap']
  have hx0 : 0 < ‖x‖ := by
    rcases (norm_nonneg x).eq_or_lt with h | h
    · rw [← h, zero_pow (Nat.succ_ne_zero N)] at hxn
      exact absurd hxn hp0.ne
    · exact h
  have hx1 : ‖x‖ < 1 := by
    by_contra h
    have := one_le_pow₀ (n := N + 1) (not_lt.1 h)
    rw [hxn] at this
    linarith
  obtain ⟨g, hgc, hgO, hgC, hgX⟩ := evalK p O hO x hx0 hx1
  obtain ⟨h, hh, h1, h2⟩ := huniv K _ _ O (algebraMap ℚ_[p] K) g (huberK O hO x hx0 hx1)
    complete_of ⟨continuous_algebraMap _ _, fun a ha => (hO _).2 (by
      rw [norm_algebraMap']; exact ha)⟩ ⟨hgc, fun a _ => hgO a⟩
    (by ext a; exact (hgC a).symm)
  have h3 := (hO _).1 (hh.2 _ hN)
  have e1 : h (i (p : ℚ_[p])⁻¹) = algebraMap ℚ_[p] K (p : ℚ_[p])⁻¹ := by rw [← h1]; rfl
  have e2 : h (j (PowerSeries.X ^ N)) = x ^ N := by
    rw [← hgX, ← map_pow, ← h2]; rfl
  rw [map_mul, e1, e2, norm_mul, norm_algebraMap', norm_inv, ← hxn, norm_pow, pow_succ,
    inv_mul_le_iff₀ (by positivity)] at h3
  have : 0 < ‖x‖ ^ N := by positivity
  nlinarith
