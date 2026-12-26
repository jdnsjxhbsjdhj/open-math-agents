import OMAStatements.S_mo_180194
import Mathlib

open OMA.S_mo_180194 Set

section
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma iso_symm {γ γ' : ι → ℝ → E} (h : Isotopic γ γ') : Isotopic γ' γ := by
  obtain ⟨H, V, h1, h2, h3, h4, h5⟩ := h
  have hm : MapsTo (fun p : ℝ × ℝ => (1 - p.1, p.2)) (Icc 0 1 ×ˢ Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1) := by
    rintro ⟨t, s⟩ ⟨⟨a, b⟩, c⟩
    exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, c⟩
  have hc : ContinuousOn (fun p : ℝ × ℝ => (1 - p.1, p.2)) (Icc 0 1 ×ˢ Icc 0 1) := by fun_prop
  have ht : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun t => H (1 - t), fun t => V (1 - t), fun i => (h1 i).comp hc hm,
    fun i => (h2 i).comp hc hm, fun t h => h3 _ (ht t h), fun t h => h4 _ (ht t h), ?_⟩
  intro i s hs
  simpa using (h5 i s hs).symm

lemma glue_cont {f g : ℝ × ℝ → E} (hf : ContinuousOn f (Icc 0 1 ×ˢ Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1 ×ˢ Icc 0 1)) (hfg : ∀ s ∈ Icc (0 : ℝ) 1, f (1, s) = g (0, s)) :
    ContinuousOn (fun p : ℝ × ℝ => if p.1 ≤ 1 / 2 then f (2 * p.1, p.2) else g (2 * p.1 - 1, p.2))
      (Icc 0 1 ×ˢ Icc 0 1) := by
  have hU : (Icc 0 1 ×ˢ Icc 0 1 : Set (ℝ × ℝ)) =
      (Icc 0 (1 / 2) ×ˢ Icc 0 1) ∪ (Icc (1 / 2) 1 ×ˢ Icc 0 1) := by
    rw [← union_prod, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  rw [hU]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_Icc)
    (isClosed_Icc.prod isClosed_Icc)
  · have : ContinuousOn (fun p : ℝ × ℝ => f (2 * p.1, p.2)) (Icc 0 (1 / 2) ×ˢ Icc 0 1) := by
      refine hf.comp (by fun_prop) ?_
      rintro ⟨t, s⟩ ⟨⟨a, b⟩, c⟩
      simp only at a b
      exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, c⟩
    refine this.congr ?_
    rintro ⟨t, s⟩ ⟨⟨a, b⟩, c⟩
    simp only at a b
    simp only [if_pos b]
  · have : ContinuousOn (fun p : ℝ × ℝ => g (2 * p.1 - 1, p.2)) (Icc (1 / 2) 1 ×ˢ Icc 0 1) := by
      refine hg.comp (by fun_prop) ?_
      rintro ⟨t, s⟩ ⟨⟨a, b⟩, c⟩
      simp only at a b
      exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, c⟩
    refine this.congr ?_
    rintro ⟨t, s⟩ ⟨⟨a, b⟩, c⟩
    simp only at a b
    by_cases h : t ≤ 1 / 2
    · have : t = 1 / 2 := le_antisymm h a
      subst this
      have := hfg s c
      simp only [le_refl, if_true]
      norm_num
      exact this
    · simp only [if_neg h]

lemma iso_trans {γ γ' γ'' : ι → ℝ → E} (h : Isotopic γ γ') (h' : Isotopic γ' γ'') :
    Isotopic γ γ'' := by
  obtain ⟨H, V, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨H', V', h1', h2', h3', h4', h5'⟩ := h'
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have zero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hHH : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, H 1 i s = H' 0 i s :=
    fun i s hs => (h5 i s hs).2.trans (h5' i s hs).1.symm
  have hVV : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, V 1 i s = V' 0 i s := by
    intro i s hs
    have a := (h3 1 one i s hs).1
    have b : HasDerivWithinAt (H 1 i) (V' 0 i s) (Icc 0 1) s :=
      (h3' 0 zero i s hs).1.congr (fun u hu => hHH i u hu) (hHH i s hs)
    exact (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _ a b
  have ta : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ 1 / 2 → 2 * t ∈ Icc (0 : ℝ) 1 :=
    fun t ht h => ⟨by linarith [ht.1], by linarith⟩
  have tb : ∀ t ∈ Icc (0 : ℝ) 1, ¬ t ≤ 1 / 2 → 2 * t - 1 ∈ Icc (0 : ℝ) 1 :=
    fun t ht h => ⟨by linarith [not_le.mp h], by linarith [ht.2]⟩
  refine ⟨fun t => if t ≤ 1 / 2 then H (2 * t) else H' (2 * t - 1),
    fun t => if t ≤ 1 / 2 then V (2 * t) else V' (2 * t - 1), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine (glue_cont (h1 i) (h1' i) (fun s hs => hHH i s hs)).congr ?_
    rintro ⟨t, s⟩ _
    simp only
    split_ifs <;> rfl
  · intro i
    refine (glue_cont (h2 i) (h2' i) (fun s hs => hVV i s hs)).congr ?_
    rintro ⟨t, s⟩ _
    simp only
    split_ifs <;> rfl
  · intro t ht i s hs
    by_cases h : t ≤ 1 / 2
    · simp only [if_pos h]; exact h3 _ (ta t ht h) i s hs
    · simp only [if_neg h]; exact h3' _ (tb t ht h) i s hs
  · intro t ht
    by_cases h : t ≤ 1 / 2
    · simp only [if_pos h]; exact h4 _ (ta t ht h)
    · simp only [if_neg h]; exact h4' _ (tb t ht h)
  · intro i s hs
    refine ⟨?_, ?_⟩
    · have : (0 : ℝ) ≤ 1 / 2 := by norm_num
      simp only [if_pos this, mul_zero]; exact (h5 i s hs).1
    · have : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
      simp only [if_neg this]
      norm_num
      exact (h5' i s hs).2

/-- Straight cords issued from p with directions v and length parameter r. -/
def straight (p v : ι → E) (r : ℝ) : ι → ℝ → E := fun i s => p i + (r * s) • v i

lemma straight_inj {p v : ι → E} {r : ℝ} (hr : 0 < r) (hv : ∀ i, v i ≠ 0)
    (hsep : ∀ i j, i ≠ j → r * (‖v i‖ + ‖v j‖) < ‖p i - p j‖) (i j : ι) (s : ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1)
    (h : p i + (r * s) • v i = p j + (r * u) • v j) : i = j ∧ s = u := by
  have hij : i = j := by
    by_contra hne
    have h1 : p i - p j = (r * u) • v j - (r * s) • v i := by
      rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
    have h2 : ‖p i - p j‖ ≤ r * (‖v i‖ + ‖v j‖) := by
      rw [h1]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hr.le hu.1),
        Real.norm_of_nonneg (mul_nonneg hr.le hs.1)]
      have a1 : r * u * ‖v j‖ ≤ r * ‖v j‖ :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr.le hu.2) (norm_nonneg _)
      have a2 : r * s * ‖v i‖ ≤ r * ‖v i‖ :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr.le hs.2) (norm_nonneg _)
      linarith
    exact absurd h2 (not_le.mpr (hsep i j hne))
  subst hij
  refine ⟨rfl, ?_⟩
  have h1 := smul_left_injective ℝ (hv i) (add_left_cancel h)
  exact mul_left_cancel₀ hr.ne' h1

/-- Moving straight cords along continuous data. -/
lemma straight_move (p v : ℝ → ι → E) (r : ℝ → ℝ) (hp : ∀ i, Continuous fun t => p t i)
    (hvc : ∀ i, Continuous fun t => v t i) (hrc : Continuous r)
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, 0 < r t) (hv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, v t i ≠ 0)
    (hsep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → r t * (‖v t i‖ + ‖v t j‖) < ‖p t i - p t j‖) :
    Isotopic (straight (p 0) (v 0) (r 0)) (straight (p 1) (v 1) (r 1)) := by
  refine ⟨fun t => straight (p t) (v t) (r t), fun t i _ => r t • v t i, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Continuous.continuousOn ?_
    exact ((hp i).comp continuous_fst).add
      (((hrc.comp continuous_fst).mul continuous_snd).smul ((hvc i).comp continuous_fst))
  · intro i
    refine Continuous.continuousOn ?_
    exact (hrc.comp continuous_fst).smul ((hvc i).comp continuous_fst)
  · intro t ht i s _
    refine ⟨HasDerivAt.hasDerivWithinAt ?_, smul_ne_zero (hr t ht).ne' (hv t ht i)⟩
    have := (((hasDerivAt_id s).const_mul (r t)).smul_const (v t i)).const_add (p t i)
    simp only [id, mul_one] at this
    exact this
  · intro t ht i j s hs u hu h
    exact straight_inj (hr t ht) (hv t ht) (hsep t ht) i j s hs u hu h
  · intro i s _
    exact ⟨rfl, rfl⟩

lemma straight_shrink {p v : ι → E} {r δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r) (hv : ∀ i, v i ≠ 0)
    (hsep : ∀ i j, i ≠ j → r * (‖v i‖ + ‖v j‖) < ‖p i - p j‖) :
    Isotopic (straight p v r) (straight p v δ) := by
  have h := straight_move (fun _ => p) (fun _ => v) (fun t => r + t * (δ - r))
    (fun i => continuous_const) (fun i => continuous_const) (by fun_prop)
    (fun t ht => by
      have := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hδr)
      show 0 < r + t * (δ - r)
      linarith) (fun _ _ => hv)
    (fun t ht i j hij => by
      have h1 : r + t * (δ - r) ≤ r := by
        have := mul_nonneg ht.1 (sub_nonneg.mpr hδr)
        linarith
      have h2 : 0 ≤ ‖v i‖ + ‖v j‖ := by positivity
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 h2) (hsep i j hij))
  simpa using h

/-- Two straight configurations whose linear interpolation stays nondegenerate are isotopic. -/
lemma straight_line [Finite ι] {p q v w : ι → E} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hsep : ∀ i j, i ≠ j → r * (‖v i‖ + ‖v j‖) < ‖p i - p j‖)
    (hsep' : ∀ i j, i ≠ j → r' * (‖w i‖ + ‖w j‖) < ‖q i - q j‖)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → (1 - t) • (p i - p j) + t • (q i - q j) ≠ 0)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, (1 - t) • v i + t • w i ≠ 0) :
    Isotopic (straight p v r) (straight q w r') := by
  classical
  have := Fintype.ofFinite ι
  have zero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  -- uniform bounds
  have hlow : ∃ m > 0, ∀ i j, i ≠ j → ∀ t ∈ Icc (0 : ℝ) 1,
      m ≤ ‖(1 - t) • (p i - p j) + t • (q i - q j)‖ := by
    have h1 : ∀ x : ι × ι, ∃ m > 0, x.1 ≠ x.2 → ∀ t ∈ Icc (0 : ℝ) 1,
        m ≤ ‖(1 - t) • (p x.1 - p x.2) + t • (q x.1 - q x.2)‖ := by
      intro x
      by_cases hx : x.1 = x.2
      · exact ⟨1, one_pos, fun h => absurd hx h⟩
      · obtain ⟨t0, ht0, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn ⟨0, zero⟩
          (f := fun t => ‖(1 - t) • (p x.1 - p x.2) + t • (q x.1 - q x.2)‖)
          (Continuous.continuousOn (by fun_prop))
        exact ⟨_, norm_pos_iff.mpr (hp t0 ht0 _ _ hx), fun _ t ht => hmin ht⟩
    choose m hm hm' using h1
    rcases isEmpty_or_nonempty (ι × ι) with hE | hE
    · exact ⟨1, one_pos, fun i j => (hE.false (i, j)).elim⟩
    · obtain ⟨x0, hx0⟩ := Finite.exists_min m
      exact ⟨m x0, hm x0, fun i j hij t ht => (hx0 (i, j)).trans (hm' (i, j) hij t ht)⟩
  obtain ⟨m, hm0, hm⟩ := hlow
  set K : ℝ := ∑ i, (‖v i‖ + ‖w i‖) + 1 with hK
  have hK0 : 0 < K := by positivity
  have hKv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ‖(1 - t) • v i + t • w i‖ ≤ K := by
    intro t ht i
    have h1 : ‖v i‖ + ‖w i‖ ≤ ∑ i, (‖v i‖ + ‖w i‖) :=
      Finset.single_le_sum (f := fun i => ‖v i‖ + ‖w i‖) (fun i _ => by positivity)
        (Finset.mem_univ i)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1,
      Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    nlinarith [norm_nonneg (v i), norm_nonneg (w i), ht.1, ht.2,
      mul_nonneg ht.1 (norm_nonneg (v i)), mul_nonneg (sub_nonneg.mpr ht.2) (norm_nonneg (w i))]
  set δ := min (min r r') (m / (4 * K)) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hr hr') (by positivity)
  have hδK : δ * (2 * K) < m := by
    have : δ ≤ m / (4 * K) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have hv0 : ∀ i, v i ≠ 0 := fun i => by simpa using hv 0 zero i
  have hw0 : ∀ i, w i ≠ 0 := fun i => by simpa using hv 1 one i
  have s1 := straight_shrink hδ0 ((min_le_left _ _).trans (min_le_left _ _)) hv0 hsep
  have s2 := straight_shrink hδ0 ((min_le_left _ _).trans (min_le_right _ _)) hw0 hsep'
  have s3 := straight_move (fun t i => (1 - t) • p i + t • q i) (fun t i => (1 - t) • v i + t • w i)
    (fun _ => δ) (fun i => by fun_prop) (fun i => by fun_prop) continuous_const
    (fun _ _ => hδ0) hv (fun t ht i j hij => by
      have e : (1 - t) • p i + t • q i - ((1 - t) • p j + t • q j) =
          (1 - t) • (p i - p j) + t • (q i - q j) := by module
      rw [e]
      refine lt_of_lt_of_le ?_ (hm i j hij t ht)
      refine lt_of_le_of_lt ?_ hδK
      exact mul_le_mul_of_nonneg_left (by linarith [hKv t ht i, hKv t ht j]) hδ0.le)
  have e0 : straight (fun i => (1 - (0 : ℝ)) • p i + (0 : ℝ) • q i)
      (fun i => (1 - (0 : ℝ)) • v i + (0 : ℝ) • w i) δ = straight p v δ := by simp
  have e1 : straight (fun i => (1 - (1 : ℝ)) • p i + (1 : ℝ) • q i)
      (fun i => (1 - (1 : ℝ)) • v i + (1 : ℝ) • w i) δ = straight q w δ := by simp
  rw [e0, e1] at s3
  exact iso_trans (iso_trans s1 s3) (iso_symm s2)

/-- Generic points avoid finitely many lines. -/
lemma exists_generic {κ X : Type} [Finite κ] [AddCommGroup X] [Module ℝ X]
    (hE : 1 < Module.rank ℝ E) (φ : κ → X →ₗ[ℝ] E) (hφ : ∀ k, Function.Surjective (φ k))
    (a : κ → E) : ∃ x : X, ∀ k, φ k x ∉ Submodule.span ℝ {a k} := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ
    (p := fun k => (Submodule.span ℝ {a k}).comap (φ k)) (by
      rw [Set.eq_univ_iff_forall]
      intro x
      obtain ⟨k, hk⟩ := hcon x
      exact Set.mem_iUnion.mpr ⟨k, hk⟩)
  have : Submodule.span ℝ {a k} = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    obtain ⟨x, rfl⟩ := hφ k y
    have : x ∈ (Submodule.span ℝ {a k}).comap (φ k) := by rw [hk]; trivial
    exact this
  have h1 : Module.rank ℝ (Submodule.span ℝ {a k}) ≤ 1 := by
    simpa using rank_span_le (R := ℝ) ({a k} : Set E)
  rw [this, rank_top] at h1
  exact absurd hE (not_lt.mpr h1)

lemma interp_ne_zero {a b : E} (ha : a ≠ 0) (hb : b ∉ Submodule.span ℝ {a}) (t : ℝ) :
    (1 - t) • a + t • b ≠ 0 := by
  intro h
  by_cases ht : t = 0
  · subst ht; simp at h; exact ha h
  · apply hb
    rw [Submodule.mem_span_singleton]
    refine ⟨-(t⁻¹ * (1 - t)), ?_⟩
    have h1 : t • b = -((1 - t) • a) := eq_neg_of_add_eq_zero_right h
    calc (-(t⁻¹ * (1 - t))) • a = t⁻¹ • (-((1 - t) • a)) := by module
      _ = b := by rw [← h1, smul_smul, inv_mul_cancel₀ ht, one_smul]

/-- Difference of two coordinates. -/
def pdiff (i j : ι) : (ι → E) →ₗ[ℝ] E where
  toFun x := x i - x j
  map_add' x y := by simp only [Pi.add_apply]; abel
  map_smul' c x := by simp only [Pi.smul_apply, RingHom.id_apply, smul_sub]

/-- Any two straight configurations are isotopic when the dimension is at least two. -/
lemma straight_any [Finite ι] (hE : 1 < Module.rank ℝ E) {p q v w : ι → E} {r r' : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0)
    (hsep : ∀ i j, i ≠ j → r * (‖v i‖ + ‖v j‖) < ‖p i - p j‖)
    (hsep' : ∀ i j, i ≠ j → r' * (‖w i‖ + ‖w j‖) < ‖q i - q j‖) :
    Isotopic (straight p v r) (straight q w r') := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨c, hc⟩ := exists_generic (κ := {x : ι × ι // x.1 ≠ x.2} × Bool) (X := ι → E) hE
    (fun k => pdiff k.1.1.1 k.1.1.2)
    (by
      rintro ⟨⟨⟨i, j⟩, hij⟩, b⟩ y
      refine ⟨Pi.single i y, ?_⟩
      have : j ≠ i := fun h => hij h.symm
      show (Pi.single i y : ι → E) i - (Pi.single i y : ι → E) j = y
      simp [this])
    (fun k => if k.2 then p k.1.1.1 - p k.1.1.2 else q k.1.1.1 - q k.1.1.2)
  obtain ⟨z, hz⟩ := exists_generic (κ := ι × Bool) (X := ι → E) hE
    (fun k => LinearMap.proj k.1) (fun k y => ⟨fun _ => y, rfl⟩)
    (fun k => if k.2 then v k.1 else w k.1)
  have hpq : ∀ {a : ι → E} {ρ : ℝ} {b : ι → E}, 0 < ρ →
      (∀ i j, i ≠ j → ρ * (‖b i‖ + ‖b j‖) < ‖a i - a j‖) → ∀ i j, i ≠ j → a i - a j ≠ 0 := by
    intro a ρ b hρ h i j hij h0
    have := h i j hij
    rw [h0, norm_zero] at this
    have : 0 ≤ ρ * (‖b i‖ + ‖b j‖) := by positivity
    linarith
  have hcp : ∀ i j, i ≠ j → c i - c j ∉ Submodule.span ℝ {p i - p j} := by
    exact fun i j hij => hc (⟨(i, j), hij⟩, true)
  have hcq : ∀ i j, i ≠ j → c i - c j ∉ Submodule.span ℝ {q i - q j} := by
    exact fun i j hij => hc (⟨(i, j), hij⟩, false)
  have hzv : ∀ i, z i ∉ Submodule.span ℝ {v i} := by intro i; simpa using hz (i, true)
  have hzw : ∀ i, z i ∉ Submodule.span ℝ {w i} := by intro i; simpa using hz (i, false)
  have hc0 : ∀ i j, i ≠ j → c i - c j ≠ 0 := fun i j hij h =>
    hcp i j hij (by rw [h]; exact Submodule.zero_mem _)
  -- a scale for the intermediate configuration
  obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ > 0, ∀ i j, i ≠ j → ρ * (‖z i‖ + ‖z j‖) < ‖c i - c j‖ := by
    have h1 : ∀ x : ι × ι, ∃ ρ > 0, x.1 ≠ x.2 → ρ * (‖z x.1‖ + ‖z x.2‖) < ‖c x.1 - c x.2‖ := by
      intro x
      by_cases hx : x.1 = x.2
      · exact ⟨1, one_pos, fun h => absurd hx h⟩
      · have h2 := norm_pos_iff.mpr (hc0 _ _ hx)
        refine ⟨‖c x.1 - c x.2‖ / (‖z x.1‖ + ‖z x.2‖ + 1), by positivity, fun _ => ?_⟩
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
    choose ρ h3 h4 using h1
    rcases isEmpty_or_nonempty (ι × ι) with hE | hE
    · exact ⟨1, one_pos, fun i j => (hE.false (i, j)).elim⟩
    · obtain ⟨x0, hx0⟩ := Finite.exists_min ρ
      exact ⟨ρ x0, h3 x0, fun i j hij => lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (hx0 (i, j)) (by positivity)) (h4 (i, j) hij)⟩
  have s1 := straight_line hr hρ0 hsep hρ
    (fun t _ i j hij => interp_ne_zero (hpq hr hsep i j hij) (hcp i j hij) t)
    (fun t _ i => interp_ne_zero (hv i) (hzv i) t)
  have s2 := straight_line hr' hρ0 hsep' hρ
    (fun t _ i j hij => interp_ne_zero (hpq hr' hsep' i j hij) (hcq i j hij) t)
    (fun t _ i => interp_ne_zero (hw i) (hzw i) t)
  exact iso_trans s1 (iso_symm s2)

/-- Pulling the knot out through its own tail. -/
lemma straighten [Finite ι] {γ : ι → ℝ → E} (h : IsCords γ) :
    ∃ r > 0, (∀ i j, i ≠ j → r * (‖deriv (γ i) 0‖ + ‖deriv (γ j) 0‖) < ‖γ i 0 - γ j 0‖) ∧
      Isotopic γ (straight (fun i => γ i 0) (fun i => deriv (γ i) 0) r) := by
  classical
  have := Fintype.ofFinite ι
  have zero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hdiff : ∀ i, Differentiable ℝ (γ i) := fun i => (h.smooth i).differentiable one_ne_zero
  have hdc : ∀ i, Continuous (deriv (γ i)) := fun i => (h.smooth i).continuous_deriv le_rfl
  set D : ι → ℝ → E := fun i => dslope (γ i) 0 with hD
  have hDc : ∀ i, Continuous (D i) := by
    intro i
    rw [← continuousOn_univ]
    exact (continuousOn_dslope Filter.univ_mem).mpr
      ⟨(hdiff i).continuous.continuousOn, hdiff i 0⟩
  have hDs : ∀ i x, x • D i x = γ i x - γ i 0 := by
    intro i x
    have := sub_smul_dslope (γ i) 0 x
    rwa [sub_zero] at this
  have hD0 : ∀ i, D i 0 = deriv (γ i) 0 := fun i => dslope_same _ _
  obtain ⟨M, hM0, hM⟩ : ∃ M > 0, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ‖D i s‖ ≤ M := by
    have h1 : ∀ i, ∃ C, ∀ s ∈ Icc (0 : ℝ) 1, ‖D i s‖ ≤ C := fun i =>
      isCompact_Icc.exists_bound_of_continuousOn (hDc i).continuousOn
    choose C hC using h1
    refine ⟨∑ i, |C i| + 1, by positivity, fun i s hs => ?_⟩
    have := Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    linarith [hC i s hs, le_abs_self (C i)]
  have hne : ∀ i j, i ≠ j → γ i 0 - γ j 0 ≠ 0 := fun i j hij h0 =>
    hij (h.embedded i j 0 zero 0 zero (sub_eq_zero.mp h0)).1
  obtain ⟨d, hd0, hd⟩ : ∃ d > 0, ∀ i j, i ≠ j → d ≤ ‖γ i 0 - γ j 0‖ := by
    have h1 : ∀ x : ι × ι, ∃ d > 0, x.1 ≠ x.2 → d ≤ ‖γ x.1 0 - γ x.2 0‖ := by
      intro x
      by_cases hx : x.1 = x.2
      · exact ⟨1, one_pos, fun h => absurd hx h⟩
      · exact ⟨_, norm_pos_iff.mpr (hne _ _ hx), fun _ => le_rfl⟩
    choose ρ h3 h4 using h1
    rcases isEmpty_or_nonempty (ι × ι) with hE | hE
    · exact ⟨1, one_pos, fun i j => (hE.false (i, j)).elim⟩
    · obtain ⟨x0, hx0⟩ := Finite.exists_min ρ
      exact ⟨ρ x0, h3 x0, fun i j hij => (hx0 (i, j)).trans (h4 (i, j) hij)⟩
  set r := min 1 (d / (4 * M)) with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrM : r * (2 * M) < d := by
    have : r ≤ d / (4 * M) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  refine ⟨r, hr0, ?_, ?_⟩
  · intro i j hij
    refine lt_of_le_of_lt ?_ (hrM.trans_le (hd i j hij))
    have a1 := hM i 0 zero
    have a2 := hM j 0 zero
    rw [hD0] at a1 a2
    exact mul_le_mul_of_nonneg_left (by linarith) hr0.le
  refine iso_symm ⟨fun t i s => γ i 0 + (max r t * s) • D i (t * s),
    fun t i s => max r t • deriv (γ i) (t * s), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Continuous.continuousOn ?_
    have := hDc i
    fun_prop
  · intro i
    refine Continuous.continuousOn ?_
    have := hdc i
    fun_prop
  · intro t ht i s hs
    have hmax : 0 < max r t := lt_max_of_lt_left hr0
    have hts : t * s ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ht.1 hs.1, mul_le_one₀ ht.2 hs.1 hs.2⟩
    refine ⟨HasDerivAt.hasDerivWithinAt ?_, smul_ne_zero hmax.ne' (h.regular i _ hts)⟩
    rcases eq_or_ne t 0 with rfl | ht0
    · simp only [zero_mul, hD0]
      have := (((hasDerivAt_id s).const_mul (max r 0)).smul_const (deriv (γ i) 0)).const_add (γ i 0)
      simpa using this
    · have e : (fun s => γ i 0 + (max r t * s) • D i (t * s)) =
          fun s => γ i 0 + (max r t * t⁻¹) • (γ i (t * s) - γ i 0) := by
        funext x
        rw [← hDs, smul_smul]
        congr 2
        field_simp
      show HasDerivAt (fun s => γ i 0 + (max r t * s) • D i (t * s)) _ s
      rw [e]
      have h1 : HasDerivAt (fun s => γ i (t * s)) (t • deriv (γ i) (t * s)) s := by
        have h2 : HasDerivAt (fun s : ℝ => t * s) t s := by
          simpa using (hasDerivAt_id s).const_mul t
        exact (hdiff i (t * s)).hasDerivAt.scomp s h2
      have h3 := ((h1.sub_const (γ i 0)).const_smul (max r t * t⁻¹)).const_add (γ i 0)
      have e2 : max r t • deriv (γ i) (t * s) =
          (max r t * t⁻¹) • t • deriv (γ i) (t * s) := by
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ ht0, mul_one]
      show HasDerivAt _ (max r t • deriv (γ i) (t * s)) s
      rw [e2]
      exact h3
  · intro t ht i j s hs u hu heq
    simp only at heq
    have hmax : 0 < max r t := lt_max_of_lt_left hr0
    have hts : ∀ s ∈ Icc (0 : ℝ) 1, t * s ∈ Icc (0 : ℝ) 1 :=
      fun s hs => ⟨mul_nonneg ht.1 hs.1, mul_le_one₀ ht.2 hs.1 hs.2⟩
    rcases le_or_gt r t with hrt | hrt
    · have ht0 : 0 < t := hr0.trans_le hrt
      rw [max_eq_right hrt, hDs, hDs, add_sub_cancel, add_sub_cancel] at heq
      obtain ⟨h1, h2⟩ := h.embedded i j _ (hts s hs) _ (hts u hu) heq
      exact ⟨h1, mul_left_cancel₀ ht0.ne' h2⟩
    · rw [max_eq_left hrt.le] at heq
      have hij : i = j := by
        by_contra hne'
        have h1 : γ i 0 - γ j 0 = (r * u) • D j (t * u) - (r * s) • D i (t * s) := by
          rw [sub_eq_sub_iff_add_eq_add, heq, add_comm]
        have h2 : ‖γ i 0 - γ j 0‖ ≤ r * (2 * M) := by
          rw [h1]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hr0.le hu.1),
            Real.norm_of_nonneg (mul_nonneg hr0.le hs.1)]
          have a1 : r * u * ‖D j (t * u)‖ ≤ r * M :=
            mul_le_mul (mul_le_of_le_one_right hr0.le hu.2) (hM j _ (hts u hu))
              (norm_nonneg _) hr0.le
          have a2 : r * s * ‖D i (t * s)‖ ≤ r * M :=
            mul_le_mul (mul_le_of_le_one_right hr0.le hs.2) (hM i _ (hts s hs))
              (norm_nonneg _) hr0.le
          linarith
        linarith [hd i j hne']
      subst hij
      refine ⟨rfl, ?_⟩
      have h1 := add_left_cancel heq
      rcases eq_or_ne t 0 with rfl | ht0
      · simp only [zero_mul, hD0] at h1
        have h2 := smul_left_injective ℝ (h.regular i 0 zero) h1
        exact mul_left_cancel₀ hr0.ne' h2
      · have e : ∀ x, (r * x) • D i (t * x) = (r * t⁻¹) • (γ i (t * x) - γ i 0) := by
          intro x
          rw [← hDs, smul_smul]
          congr 1
          field_simp
        rw [e, e] at h1
        have h2 := smul_right_injective E (mul_ne_zero hr0.ne' (inv_ne_zero ht0)) h1
        have h3 := (h.embedded i i _ (hts s hs) _ (hts u hu) (sub_left_injective h2)).2
        exact mul_left_cancel₀ ht0 h3
  · intro i s hs
    constructor
    · simp [straight, hD0, max_eq_left hr0.le]
    · simp only [max_eq_right hr1, one_mul, hDs, add_sub_cancel]

lemma straight_isCords {p v : ι → E} {r : ℝ} (hr : 0 < r) (hv : ∀ i, v i ≠ 0)
    (hsep : ∀ i j, i ≠ j → r * (‖v i‖ + ‖v j‖) < ‖p i - p j‖) : IsCords (straight p v r) := by
  refine ⟨fun i => ?_, fun i s _ => ?_, fun i j s hs u hu h =>
    straight_inj hr hv hsep i j s hs u hu h⟩
  · unfold straight; fun_prop
  · have := (((hasDerivAt_id s).const_mul r).smul_const (v i)).const_add (p i)
    have h2 : HasDerivAt (straight p v r i) (r • v i) s := by
      simp only [id, mul_one] at this
      exact this
    rw [h2.deriv]
    exact smul_ne_zero hr.ne' (hv i)

end

theorem OMA.solution : type_of% @OMA.S_mo_180194.main := by
  have zero : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  refine ⟨?_, ?_⟩
  · intro E ι _ _ _ hE γ γ' h h'
    obtain ⟨r, hr, hs, hi⟩ := straighten h
    obtain ⟨r', hr', hs', hi'⟩ := straighten h'
    exact iso_trans (iso_trans hi (straight_any hE hr hr' (fun i => h.regular i 0 zero)
      (fun i => h'.regular i 0 zero) hs hs')) (iso_symm hi')
  · intro E ι _ _ _ γ h
    obtain ⟨r, hr, hs, hi⟩ := straighten h
    exact ⟨r, hr, straight_isCords hr (fun i => h.regular i 0 zero) hs, hi⟩
