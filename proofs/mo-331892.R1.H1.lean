import OMAReductions.R_mo_331892_R1

-- Credit: @longvvy

-- Credit: @bigdegenenergy
open Set MeasureTheory

namespace MaassPeriodAux
open OMA.S_mo_331892

private abbrev P (n : ℕ) := MvPolynomial (Fin n) ℚ

private def Basic {n : ℕ} (s : Set (Fin n → ℝ)) : Prop :=
  ∃ ps : Finset (P n), s = {x | ∀ p ∈ ps, 0 < polyValue p x}

private lemma basic_semi {n : ℕ} {s : Set (Fin n → ℝ)} (hs : Basic s) :
    IsRationalSemialgebraic s := by
  obtain ⟨ps, rfl⟩ := hs
  refine ⟨1, fun _ => ∅, fun _ => ps, ?_⟩
  ext x
  simp

private lemma union_semi {n : ℕ} {s t : Set (Fin n → ℝ)}
    (hs : Basic s) (ht : Basic t) : IsRationalSemialgebraic (s ∪ t) := by
  obtain ⟨ps, rfl⟩ := hs
  obtain ⟨qs, rfl⟩ := ht
  refine ⟨2, fun _ => ∅, ![ps, qs], ?_⟩
  ext x
  simp [Fin.exists_fin_two]

private lemma basic_inter {n : ℕ} {s t : Set (Fin n → ℝ)} (hs : Basic s) (ht : Basic t) :
    Basic (s ∩ t) := by
  classical
  obtain ⟨ps, rfl⟩ := hs
  obtain ⟨qs, rfl⟩ := ht
  refine ⟨ps ∪ qs, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_setOf_eq, Finset.mem_union]
  constructor
  · rintro ⟨h₁, h₂⟩ p (hp | hp)
    · exact h₁ p hp
    · exact h₂ p hp
  · intro h
    exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩

private lemma basic_pull {m n : ℕ} (k : Fin m → Fin n) {s : Set (Fin m → ℝ)}
    (hs : Basic s) : Basic ((fun x : Fin n → ℝ => x ∘ k) ⁻¹' s) := by
  classical
  obtain ⟨ps, rfl⟩ := hs
  refine ⟨ps.image (MvPolynomial.rename k), ?_⟩
  ext x
  simp [polyValue, MvPolynomial.eval₂_rename]

private def pairEquiv (m n : ℕ) : (Fin (m + n) → ℝ) ≃ᵐ (Fin m → ℝ) × (Fin n → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin n => ℝ) finSumFinEquiv.symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ))

private def joinSet {m n : ℕ} (s : Set (Fin m → ℝ)) (t : Set (Fin n → ℝ)) :
    Set (Fin (m+n) → ℝ) := pairEquiv m n ⁻¹' (s ×ˢ t)

private lemma basic_join {m n : ℕ} {s : Set (Fin m → ℝ)} {t : Set (Fin n → ℝ)}
    (hs : Basic s) (ht : Basic t) : Basic (joinSet s t) := by
  let k₁ : Fin m → Fin (m + n) := finSumFinEquiv ∘ Sum.inl
  let k₂ : Fin n → Fin (m + n) := finSumFinEquiv ∘ Sum.inr
  have h₁ (x : Fin (m + n) → ℝ) : (pairEquiv m n x).1 = x ∘ k₁ := by
    funext i
    change MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin n => ℝ) finSumFinEquiv.symm x
      (Sum.inl i) = x (finSumFinEquiv (Sum.inl i))
    simpa only [Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply
        (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)).symm
        (β := fun _ => ℝ) x (finSumFinEquiv (Sum.inl i)))
  have h₂ (x : Fin (m + n) → ℝ) : (pairEquiv m n x).2 = x ∘ k₂ := by
    funext i
    change MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin n => ℝ) finSumFinEquiv.symm x
      (Sum.inr i) = x (finSumFinEquiv (Sum.inr i))
    simpa only [Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply
        (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)).symm
        (β := fun _ => ℝ) x (finSumFinEquiv (Sum.inr i)))
  have hj : joinSet s t = ((fun x : Fin (m+n) → ℝ => x ∘ k₁) ⁻¹' s) ∩
    ((fun x : Fin (m+n) → ℝ => x ∘ k₂) ⁻¹' t) := by
    ext x
    simp only [joinSet, mem_preimage, mem_prod, mem_inter_iff, h₁, h₂]
  rw [hj]
  exact basic_inter (basic_pull _ hs) (basic_pull _ ht)

private lemma measurable_join {m n : ℕ} {s : Set (Fin m → ℝ)} {t : Set (Fin n → ℝ)}
    (hs : MeasurableSet s) (ht : MeasurableSet t) : MeasurableSet (joinSet s t) :=
  (hs.prod ht).preimage (pairEquiv m n).measurable

private lemma volume_join {m n : ℕ} {s : Set (Fin m → ℝ)} {t : Set (Fin n → ℝ)}
    (hs : MeasurableSet s) (ht : MeasurableSet t) : volume (joinSet s t) = volume s * volume t := by
  have hp : MeasurePreserving (pairEquiv m n) volume volume :=
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ)).comp
      (volume_measurePreserving_piCongrLeft (fun _ : Fin m ⊕ Fin n => ℝ) finSumFinEquiv.symm)
  rw [joinSet, hp.measure_preimage_equiv]
  exact Measure.prod_prod s t

private lemma real_period_of_volume {n : ℕ} {s : Set (Fin n → ℝ)} {v : ℝ}
    (hs : IsRationalSemialgebraic s) (hv : volume s = ENNReal.ofReal v) (hv₀ : 0 ≤ v) :
    IsRealPeriod v := by
  refine ⟨n, s, 1, 1, hs, ?_, ?_, ?_⟩
  · simp [polyValue]
  · simpa [polyValue] using
      (integrableOn_const (by rw [hv]; exact ENNReal.ofReal_ne_top) :
        IntegrableOn (fun _ : Fin n → ℝ => (1 : ℝ)) s)
  · simp [polyValue, integral_const, Measure.real, hv, ENNReal.toReal_ofReal hv₀]

-- The area under a nonnegative graph, with both endpoints omitted.
private def strip (l h : ℝ) (f : ℝ → ℝ) : Set (Fin 2 → ℝ) :=
  (@MeasurableEquiv.finTwoArrow ℝ _) ⁻¹' regionBetween (fun _ => 0) f (Ioo l h)

private lemma strip_mem {l h : ℝ} {f : ℝ → ℝ} {x : Fin 2 → ℝ} :
    x ∈ strip l h f ↔ l < x 0 ∧ x 0 < h ∧ 0 < x 1 ∧ x 1 < f (x 0) := by
  change ((l < x 0 ∧ x 0 < h) ∧ (0 < x 1 ∧ x 1 < f (x 0))) ↔ _
  rw [and_assoc]

private lemma strip_meas {l h : ℝ} {f : ℝ → ℝ} (hf : Measurable f) :
    MeasurableSet (strip l h f) :=
  (measurableSet_regionBetween measurable_const hf measurableSet_Ioo).preimage
    (@MeasurableEquiv.finTwoArrow ℝ _).measurable

private lemma strip_vol {l h : ℝ} {f : ℝ → ℝ} (hlh : l ≤ h)
    (hc : ContinuousOn f (Icc l h)) (hn : ∀ x ∈ Ioo l h, 0 ≤ f x) :
    volume (strip l h f) = ENNReal.ofReal (∫ x in l..h, f x) := by
  rw [strip, (volume_preserving_finTwoArrow ℝ).measure_preimage_equiv]
  change (volume : Measure ℝ).prod volume _ = _
  rw [volume_regionBetween_eq_integral (integrableOn_const (by simp [Real.volume_Ioo]))
    (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo hn]
  simp only [Pi.sub_apply, sub_zero, intervalIntegral.integral_of_le hlh,
    restrict_Ioo_eq_restrict_Ioc]

private lemma quadratic_sign {u x : ℝ} {a b : ℤ} (hu : 1 < u) (hx : 1 < x)
    (hb : b = 1 ∨ b = -1) (he : u ^ 2 - (a : ℝ) * u + (b : ℝ) = 0) :
    (0 < - (x ^ 2 - (a : ℝ) * x + (b : ℝ))) ↔ x < u := by
  have hu₀ : 0 < u := by linarith
  have hb₁ : (b : ℝ) ≤ 1 := by rcases hb with rfl | rfl <;> norm_num
  have hb₂ : (b : ℝ) / u < 1 := (div_lt_iff₀ hu₀).2 (by linarith)
  have ha : (a : ℝ) = u + (b : ℝ) / u := by
    rw [add_comm u, ← sub_eq_iff_eq_add, eq_div_iff hu₀.ne']
    nlinarith only [he]
  have heq : -(x ^ 2 - (a : ℝ) * x + (b : ℝ)) = (u - x) * (x - (b : ℝ) / u) := by
    rw [ha]
    field_simp
    <;> ring
  rw [heq, mul_pos_iff_of_pos_right (by linarith : 0 < x - (b : ℝ) / u), sub_pos]

open MvPolynomial in
private lemma log_basic {u : ℝ} {a b : ℤ} (hu : 1 < u)
    (hb : b = 1 ∨ b = -1) (he : u ^ 2 - (a : ℝ) * u + (b : ℝ) = 0) (c : ℚ) :
    Basic (strip 1 u (fun x => (c : ℝ) * x⁻¹)) := by
  classical
  let X₀ : P 2 := X 0
  let X₁ : P 2 := X 1
  refine ⟨{X₀ - 1, -(X₀ ^ 2 - C (a : ℚ) * X₀ + C (b : ℚ)), X₁, C c - X₀ * X₁}, ?_⟩
  ext x
  simp only [strip_mem, mem_ofPred_eq, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
    polyValue, X₀, X₁, eval₂_sub, eval₂_neg, eval₂_add, eval₂_mul, eval₂_pow,
    eval₂_one, eval₂_X, eval₂_C, eq_ratCast, Rat.cast_intCast, sub_pos]
  constructor <;> rintro ⟨h₀, h₁, h₂, h₃⟩
  · exact ⟨h₀, (quadratic_sign hu h₀ hb he).2 h₁, h₂,
      by rw [← div_eq_mul_inv] at h₃; simpa [mul_comm] using (lt_div_iff₀ (by linarith : 0 < x 0)).1 h₃⟩
  · exact ⟨h₀, (quadratic_sign hu h₀ hb he).1 h₁, h₂,
      by rw [← div_eq_mul_inv]; apply (lt_div_iff₀ (by linarith : 0 < x 0)).2; simpa [mul_comm] using h₃⟩

private lemma log_vol {u : ℝ} (hu : 1 < u) {c : ℚ} (hc : 0 ≤ (c : ℝ)) :
    volume (strip 1 u (fun x => (c : ℝ) * x⁻¹)) = ENNReal.ofReal ((c : ℝ) * Real.log u) := by
  have hc' : ContinuousOn (fun x : ℝ => (c : ℝ) * x⁻¹) (Icc 1 u) :=
    continuousOn_const.mul (continuousOn_id.inv₀ (by
      intro x hx; exact ne_of_gt (zero_lt_one.trans_le hx.1)))
  rw [strip_vol hu.le hc' (by
    intro x hx; exact mul_nonneg hc (inv_nonneg.mpr (zero_lt_one.trans hx.1).le))]
  rw [intervalIntegral.integral_const_mul, integral_inv, div_one]
  rw [uIcc_of_le hu.le]
  exact fun hx => (by norm_num : ¬ (1 : ℝ) ≤ 0) hx.1

open MvPolynomial in
private lemma pi_basic (c : ℚ) : Basic (strip 0 1 (fun x => (4 * (c : ℝ)) * (1 + x ^ 2)⁻¹)) := by
  classical
  let X₀ : P 2 := X 0
  let X₁ : P 2 := X 1
  refine ⟨{X₀, 1 - X₀, X₁, C (4 * c) - (1 + X₀ ^ 2) * X₁}, ?_⟩
  ext x
  simp [strip_mem, polyValue, X₀, X₁, eval₂_sub, eval₂_mul, eval₂_add, eval₂_pow, sub_pos]
  simp [← div_eq_mul_inv, lt_div_iff₀ (by positivity : 0 < 1 + (x 0) ^ 2), mul_comm (x 1)]

private lemma pi_cont (c : ℚ) : Continuous (fun x : ℝ => (4 * (c : ℝ)) * (1 + x ^ 2)⁻¹) :=
  continuous_const.mul ((continuous_const.add (continuous_id.pow 2)).inv₀ (by
    intro x; exact ne_of_gt (by positivity : 0 < 1 + x ^ 2)))

private lemma pi_vol {c : ℚ} (hc : 0 ≤ (c : ℝ)) :
    volume (strip 0 1 (fun x => (4 * (c : ℝ)) * (1 + x ^ 2)⁻¹)) = ENNReal.ofReal ((c : ℝ) * Real.pi) := by
  rw [strip_vol zero_le_one (pi_cont c).continuousOn (by intro x hx; positivity),
    intervalIntegral.integral_const_mul, integral_inv_one_add_sq, Real.arctan_one, Real.arctan_zero]
  congr 1
  ring

open MvPolynomial in
private lemma tag_basic (a b : ℚ) : Basic (strip (a : ℝ) (b : ℝ) (fun _ => 1)) := by
  classical
  let X₀ : P 2 := X 0
  let X₁ : P 2 := X 1
  refine ⟨{X₀ - C a, C b - X₀, X₁, 1 - X₁}, ?_⟩
  ext x
  simp [strip_mem, polyValue, X₀, X₁, eval₂_sub, sub_pos]

private lemma tag_vol {a b : ℝ} (h : a ≤ b) :
    volume (strip a b (fun _ => 1)) = ENNReal.ofReal (b - a) := by
  rw [strip_vol h continuousOn_const (by intros; norm_num), intervalIntegral.integral_const]
  simp

private lemma zero_period : IsRealPeriod 0 := by
  apply real_period_of_volume (s := strip (0 : ℝ) 0 (fun _ => 1))
  · exact basic_semi (by simpa using tag_basic 0 0)
  · rw [tag_vol le_rfl, sub_self]
  · exact le_rfl

private lemma family_period (r : ℚ) (u : ℝ) (a b : ℤ) (hu : 1 < u)
    (hb : b = 1 ∨ b = -1) (he : u ^ 2 - (a : ℝ) * u + (b : ℝ) = 0) :
    InPeriodField (((1 / 4 + ((r : ℝ) * Real.pi / Real.log u) ^ 2 : ℝ) : ℂ)) := by
  let L := Real.log u
  have hL : 0 < L := Real.log_pos hu
  let A (c : ℚ) := strip 1 u (fun x => (c : ℝ) * x⁻¹)
  let B (c : ℚ) := strip 0 1 (fun x => (4 * (c : ℝ)) * (1 + x ^ 2)⁻¹)
  have Ab (c : ℚ) : Basic (A c) := log_basic hu hb he c
  have Bb (c : ℚ) : Basic (B c) := pi_basic c
  have Am (c : ℚ) : MeasurableSet (A c) := strip_meas (measurable_const.mul measurable_id.inv)
  have Bm (c : ℚ) : MeasurableSet (B c) := strip_meas (pi_cont c).measurable
  have Av (c : ℚ) (hc : 0 ≤ (c : ℝ)) : volume (A c) = ENNReal.ofReal ((c : ℝ) * L) := log_vol hu hc
  have Bv (c : ℚ) (hc : 0 ≤ (c : ℝ)) : volume (B c) = ENNReal.ofReal ((c : ℝ) * Real.pi) := pi_vol hc
  let T₀ := strip 0 1 (fun _ => 1)
  let T₁ := strip 1 2 (fun _ => 1)
  have T₀b : Basic T₀ := by simpa [T₀] using tag_basic 0 1
  have T₁b : Basic T₁ := by norm_num [T₁] at *; exact_mod_cast tag_basic 1 2
  have T₀v : volume T₀ = 1 := by norm_num [T₀, tag_vol (by norm_num : (0 : ℝ) ≤ 1)]
  have T₁v : volume T₁ = 1 := by norm_num [T₁, tag_vol (by norm_num : (1 : ℝ) ≤ 2)]
  have T₀m : MeasurableSet T₀ := strip_meas measurable_const
  have T₁m : MeasurableSet T₁ := strip_meas measurable_const
  let D := joinSet (A 1) (A 1)
  let U := joinSet T₀ (joinSet (A (1 / 4)) (A 1))
  let V := joinSet T₁ (joinSet (B (r ^ 2)) (B 1))
  have hUV : Disjoint U V := by
    refine Set.disjoint_left.2 (fun x hx hy => ?_)
    have h₀ : (pairEquiv 2 4 x).1 ∈ T₀ := hx.1
    have h₁ : (pairEquiv 2 4 x).1 ∈ T₁ := hy.1
    exact (not_lt_of_ge (strip_mem.1 h₁).1.le) (strip_mem.1 h₀).2.1
  have hD : IsRealPeriod (L ^ 2) := by
    refine real_period_of_volume (basic_semi (basic_join (Ab 1) (Ab 1))) ?_ (sq_nonneg _)
    rw [volume_join (Am 1) (Am 1), Av 1 (by norm_num)]
    norm_num [pow_two, ENNReal.ofReal_mul hL.le]
  let p : ℝ := L ^ 2 / 4 + ((r : ℝ) * Real.pi) ^ 2
  have hp : IsRealPeriod p := by
    refine real_period_of_volume (union_semi (basic_join T₀b (basic_join (Ab (1 / 4)) (Ab 1)))
      (basic_join T₁b (basic_join (Bb (r ^ 2)) (Bb 1)))) ?_ (by dsimp [p]; positivity)
    change volume (U ∪ V) = _
    rw [measure_union hUV (measurable_join T₁m (measurable_join (Bm _) (Bm _))),
      volume_join T₀m (measurable_join (Am _) (Am _)),
      volume_join T₁m (measurable_join (Bm _) (Bm _)), T₀v, T₁v, one_mul, one_mul,
      volume_join (Am _) (Am _), volume_join (Bm _) (Bm _),
      Av _ (by norm_num), Av _ (by norm_num), Bv _ (by exact_mod_cast sq_nonneg r), Bv _ (by norm_num)]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by
      have : 0 ≤ ((r ^ 2 : ℚ) : ℝ) := by exact_mod_cast sq_nonneg r
      positivity), ← ENNReal.ofReal_add (by positivity) (by
      have : 0 ≤ ((r ^ 2 : ℚ) : ℝ) := by exact_mod_cast sq_nonneg r
      positivity)]
    congr 1
    push_cast
    dsimp [p]
    ring
  refine ⟨(p : ℂ), ((L ^ 2 : ℝ) : ℂ), ⟨hp, zero_period⟩, ⟨hD, zero_period⟩,
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hL.ne'), ?_⟩
  rw [← Complex.ofReal_div]
  congr 1
  dsimp [p, L] at *
  field_simp [hL.ne']
  <;> ring

end MaassPeriodAux

theorem OMA.solution : OMA.R_mo_331892_R1.H1 := by
  intro r u a b hu _ hb he
  exact MaassPeriodAux.family_period r u a b hu hb he

