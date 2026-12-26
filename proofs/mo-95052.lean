import OMAStatements.S_mo_95052
-- Earlier partial proof by: gemini-4-neon-xhigh

namespace OMA.P_mo_95052

open OMA.S_mo_95052 MeasureTheory ProbabilityTheory

open scoped ENNReal BigOperators Classical

noncomputable section
alias Ya := mul_le_mul_of_nonneg_left
alias Yb := measurable_const
alias Yc := Filter.Eventually.of_forall
alias Yd := mul_le_mul_of_nonneg_right
alias Ye := Finset.sum_le_sum
alias Yf := Real.rpow_pos_of_pos
alias Yg := List.mem_cons_of_mem
alias Yh := mul_nonpos_of_nonneg_of_nonpos
alias Yi := integral_const_mul
alias Yj := Finset.sum_nonneg
alias Yk := measurableSet_lt
alias Yl := List.cons_append
def ZaH (θ : ℝ) : ℝ :=
  (|Real.cos θ| + |Real.sin θ|) / 2
lemma Zek (θ : ℝ) : 0 <= ZaH θ := by
  unfold ZaH
  positivity
lemma ZcE :
    lineWindow = {z : ℝ × ℝ | z.1 ∈ Set.Ico 0 Real.pi /\ |z.2| < ZaH z.1} := rfl
lemma ZaI : MeasurableSet lineWindow := by
  rw [ZcE]
  have h1 : MeasurableSet {z : ℝ × ℝ | z.1 ∈ Set.Ico 0 Real.pi} :=
    measurableSet_Ico.preimage measurable_fst
  have h2 : MeasurableSet {z : ℝ × ℝ | |z.2| < ZaH z.1} := by
    have hm1 : Measurable (fun z : ℝ × ℝ => |z.2|) := continuous_abs.measurable.comp measurable_snd
    have hm2 : Measurable (fun z : ℝ × ℝ => ZaH z.1) := by
      unfold ZaH
      exact (((Real.continuous_cos.abs.add Real.continuous_sin.abs).div_const 2).measurable).comp
        measurable_fst
    exact Yk hm1 hm2
  exact h1.inter h2
lemma Zdd : ∫ θ in (0 : ℝ)..Real.pi, |Real.cos θ| ∂volume = 2 := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := (0 : ℝ)) (b := Real.pi / 2) (c := Real.pi)
    (Real.continuous_cos.abs.intervalIntegrable _ _)
    (Real.continuous_cos.abs.intervalIntegrable _ _)
  rw [<- hsplit]
  have h1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| ∂volume = 1 := by
    have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| ∂volume =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ∂volume := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [Set.uIcc_of_le (by positivity)] at hθ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
    rw [hcongr, integral_cos]
    simp
  have h2 : ∫ θ in (Real.pi / 2)..Real.pi, |Real.cos θ| ∂volume = 1 := by
    have hcongr : ∫ θ in (Real.pi / 2)..Real.pi, |Real.cos θ| ∂volume =
        ∫ θ in (Real.pi / 2)..Real.pi, (-Real.cos θ) ∂volume := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2, Real.pi_pos]))
    rw [hcongr, intervalIntegral.integral_neg, integral_cos]
    simp
  linarith
lemma Zdc : ∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ| ∂volume = 2 := by
  have hcongr : ∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ| ∂volume =
      ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ∂volume := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [Set.uIcc_of_le (le_of_lt Real.pi_pos)] at hθ
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  rw [hcongr, integral_sin]
  simp
  norm_num
lemma ZaG : volume lineWindow = 4 := by
  have hprod : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  rw [hprod, Measure.prod_apply ZaI]
  have hsec : ∀ θ : ℝ, volume (Prod.mk θ ⁻¹' lineWindow) =
      (Set.Ico 0 Real.pi).indicator (fun x => ENNReal.ofReal (2 * ZaH x)) θ := by
    intro θ
    by_cases hθ : θ ∈ Set.Ico 0 Real.pi
    . rw [Set.indicator_of_mem hθ]
      have hset : Prod.mk θ ⁻¹' lineWindow = Set.Ioo (-ZaH θ) (ZaH θ) := by
        ext t
        simp only [Set.mem_preimage, ZcE, Set.mem_Ioo, abs_lt]
        exact ⟨fun h => h.2, fun h => ⟨hθ, h⟩⟩
      rw [hset, Real.volume_Ioo]
      congr 1
      ring
    . rw [Set.indicator_of_notMem hθ]
      have hset : Prod.mk θ ⁻¹' lineWindow = ∅ := by
        ext t
        simp only [Set.mem_preimage, ZcE, Set.mem_empty_iff_false, iff_false]
        intro h1
        exact hθ h1.1
      rw [hset, measure_empty]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Ico]
  have hint : IntegrableOn (fun θ => 2 * ZaH θ) (Set.Ico 0 Real.pi) volume := by
    have hcont : Continuous (fun θ => 2 * ZaH θ) := by
      unfold ZaH
      exact continuous_const.mul ((Real.continuous_cos.abs.add Real.continuous_sin.abs).div_const 2)
    exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ico_subset_Icc_self
  rw [<- ofReal_integral_eq_lintegral_ofReal hint]
  . have hcalc : ∫ θ in Set.Ico 0 Real.pi, 2 * ZaH θ ∂volume = 4 := by
      rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
        <- intervalIntegral.integral_of_le (le_of_lt Real.pi_pos)]
      have hsimp : (fun θ => 2 * ZaH θ) = fun θ => |Real.cos θ| + |Real.sin θ| := by
        ext θ
        unfold ZaH
        ring
      rw [hsimp, intervalIntegral.integral_add
        (Real.continuous_cos.abs.intervalIntegrable _ _)
        (Real.continuous_sin.abs.intervalIntegrable _ _),
        Zdd, Zdc]
      norm_num
    rw [hcalc]
    norm_num
  . filter_upwards with θ
    exact mul_nonneg (by norm_num) (Zek θ)
lemma Zce : volume lineWindow ≠ 0 := by
  rw [ZaG]
  norm_num
lemma Zci : volume lineWindow ≠ ⊤ := by
  rw [ZaG]
  norm_num
lemma Zay : IsProbabilityMeasure lines := by
  unfold lines
  exact cond_isProbabilityMeasure_of_finite Zce Zci
lemma Zak : IsProbabilityMeasure marks := by
  unfold marks
  have : IsProbabilityMeasure lines := Zay
  infer_instance
lemma ZbQ (v : Point) :
    lines {p : ℝ × ℝ | normalCoord v p.1 = p.2} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | normalCoord v p.1 = p.2} := by
    have hm1 : Measurable (fun p : ℝ × ℝ => normalCoord v p.1) := by
      unfold normalCoord
      exact ((continuous_const.mul Real.continuous_cos).add
        (continuous_const.mul Real.continuous_sin)).measurable.comp measurable_fst
    exact measurableSet_eq_fun hm1 measurable_snd
  unfold lines
  rw [cond_apply ZaI]
  have hvol : volume (lineWindow ∩ {p : ℝ × ℝ | normalCoord v p.1 = p.2}) = 0 := by
    refine measure_mono_null Set.inter_subset_right ?_
    have hprod : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
    rw [hprod, Measure.prod_apply hmeas]
    have hsec : ∀ θ : ℝ, volume (Prod.mk θ ⁻¹' {p : ℝ × ℝ | normalCoord v p.1 = p.2}) = 0 := by
      intro θ
      have hs : Prod.mk θ ⁻¹' {p : ℝ × ℝ | normalCoord v p.1 = p.2} = {normalCoord v θ} := by
        ext t
        simp [eq_comm]
      rw [hs, Real.volume_singleton]
    simp_rw [hsec]
    simp
  rw [hvol, mul_zero]
lemma Zc8 (v : Point) :
    marks {z : Draw | normalCoord v z.1.1 = z.1.2} = 0 := by
  unfold marks
  have hpre : {z : Draw | normalCoord v z.1.1 = z.1.2} =
      {p : ℝ × ℝ | normalCoord v p.1 = p.2} ×ˢ Set.univ := by
    ext ⟨p, b⟩
    simp
  rw [hpre, Measure.prod_prod, ZbQ, zero_mul]
lemma ZbL (f : Bool -> ℝ) :
    ∫ b, f b ∂(PMF.uniformOfFintype Bool).toMeasure = (f true + f false) / 2 := by
  rw [PMF.integral_eq_sum]
  simp [PMF.uniformOfFintype_apply]
  ring
def Zal (m : ℕ) (i : Fin m) : Fin m :=
  ⟨(i.1 + 1) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos i).ne')⟩

abbrev ZcH := Σ m : ℕ, Fin m -> (Point × Bool)
def ZbE (n : ℕ) : Measure (Fin n -> Draw) :=
  Measure.pi (fun _ : Fin n => marks)

instance instIsProbPiMarks (n : ℕ) : IsProbabilityMeasure (ZbE n) := by
  unfold ZbE
  have : IsProbabilityMeasure marks := Zak
  infer_instance
def ZaQ (n : ℕ) (ω : Stream) : Fin n -> Draw :=
  fun i => ω i.1
lemma Za3 (n : ℕ) : Measurable (ZaQ n) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply i.1)
lemma ZbK (n : ℕ) (ν : Measure Draw) [IsProbabilityMeasure ν] (hν : ν = marks) :
    (process ν).map (ZaQ n) = ZbE n := by
  subst hν
  unfold process ZbE
  have : IsProbabilityMeasure marks := Zak
  have hfin : (Measure.infinitePi (fun _ : ℕ => marks)).map (Finset.range n).restrict =
      Measure.pi (fun _ : Finset.range n => marks) :=
    Measure.infinitePi_map_restrict (μ := fun _ : ℕ => marks) (I := Finset.range n)
  let e : (Finset.range n) ≃ Fin n :=
    { toFun := fun x => ⟨x.1, Finset.mem_range.mp x.2⟩
      invFun := fun i => ⟨i.1, Finset.mem_range.mpr i.2⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun i => Fin.ext rfl }
  let g : (∀ _ : Finset.range n, Draw) -> (Fin n -> Draw) :=
    ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n => Draw) e)
  have hg_meas : Measurable g := (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Draw) e).measurable
  have hcomp : ZaQ n = g ∘ (Finset.range n).restrict := by
    funext ω i
    simp [ZaQ, g, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, e]
  rw [hcomp, <- Measure.map_map hg_meas (Finset.measurable_restrict _), hfin]
  exact (measurePreserving_piCongrLeft (fun _ : Fin n => marks) e).map_eq
def ZcJ (n : ℕ) : (Fin (n + 1) -> Draw) ≃ᵐ (Fin n -> Draw) × Draw :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Draw) (Fin.last n)).trans
    (MeasurableEquiv.prodComm)
lemma Zfp (n : ℕ) (xs : Fin (n + 1) -> Draw) :
    (ZcJ n xs).1 = Fin.init xs := by
  funext i
  simp [ZcJ, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm, Fin.init, Fin.succAbove]
lemma Zfe (n : ℕ) (xs : Fin (n + 1) -> Draw) :
    (ZcJ n xs).2 = xs (Fin.last n) := rfl
lemma Zb0 (n : ℕ) :
    MeasurePreserving (ZcJ n) (ZbE (n + 1)) ((ZbE n).prod marks) := by
  unfold ZcJ ZbE
  have : IsProbabilityMeasure marks := Zak
  have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => marks) (Fin.last n)
  have h2 := Measure.measurePreserving_swap (μ := marks) (ν := Measure.pi (fun _ : Fin n => marks))
  exact h2.comp h1
def Zcb : (n : ℕ) -> (Fin n -> Draw) -> List Cell
  | 0, _ => [square]
  | n + 1, xs => (Zcb n (Fin.init xs)).flatMap (fun P => split P (xs (Fin.last n)))
lemma Zcl (ω : Stream) : ∀ n : ℕ, cells ω n = Zcb n (ZaQ n ω)
  | 0 => rfl
  | n + 1 => by
    simp only [cells, Zcb]
    have hinit : Fin.init (ZaQ (n + 1) ω) = ZaQ n ω := by
      funext i
      rfl
    have hlast : ZaQ (n + 1) ω (Fin.last n) = ω n := rfl
    rw [hinit, hlast, Zcl ω n]
def Zac (u v : Point) : ℝ := u.1 * v.2 - u.2 * v.1
def Zaf (p q : Point) : Point := (p.1 - q.1, p.2 - q.2)
def Zau (p q : Point) : Point := (p.1 + q.1, p.2 + q.2)
def Zai (t : ℝ) (p : Point) : Point := (t * p.1, t * p.2)
def Zao (p q : Point) : ℝ := Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)
def Zab (P : ZcH) (i : Fin P.1) : Point := (P.2 i).1
def Zbz (P : ZcH) (i : Fin P.1) : Bool := (P.2 i).2
def Zad (P : ZcH) (i : Fin P.1) : Fin P.1 := Zal P.1 i
def ZbZ {m : ℕ} (i j k : Fin m) : Prop :=
  (i.1 < j.1 /\ j.1 < k.1) \/ (j.1 < k.1 /\ k.1 < i.1) \/ (k.1 < i.1 /\ i.1 < j.1)
lemma ZbZ.rotate {m : ℕ} {i j k : Fin m} (h : ZbZ i j k) : ZbZ j k i := by
  unfold ZbZ at h ⊢
  omega
lemma Zee (u v : Point) : Zac v u = - Zac u v := by
  unfold Zac; ring
lemma ZbI (a b c d : Point) (α β γ : ℝ) :
    let d1 := Zac (Zaf c a) (Zaf d a)
    let d2 := Zac (Zaf b a) (Zaf c a)
    let d3 := Zac (Zaf c b) (Zaf d b)
    let d4 := Zac (Zaf d b) (Zaf a b)
    d3 * (α * a.1 + β * a.2 + γ) + d4 * (α * c.1 + β * c.2 + γ) =
      d1 * (α * b.1 + β * b.2 + γ) + d2 * (α * d.1 + β * d.2 + γ) := by
  dsimp only [Zac, Zaf]
  ring
lemma Zbw (a b c d x : Point) :
    let p1 := Zai (1 / 2) (Zau c d)
    let p2 := Zai (1 / 2) (Zau a b)
    4 * Zac (Zaf p2 p1) (Zaf x p1) =
      Zac (Zaf a c) (Zaf x c) + Zac (Zaf b c) (Zaf x c) +
      Zac (Zaf a d) (Zaf x d) + Zac (Zaf b d) (Zaf x d) := by
  dsimp only [Zac, Zaf, Zau, Zai]
  ring
def ZaZ (x : Point) : Prop := |x.1| <= 1 / 2 /\ |x.2| <= 1 / 2
def Zae (P : ZcH) : Prop :=
  3 <= P.1 /\
  (∀ i : Fin P.1, ZaZ (Zab P i)) /\
  (∀ i j k : Fin P.1, ZbZ i j k ->
    0 < Zac (Zaf (Zab P j) (Zab P i)) (Zaf (Zab P k) (Zab P i)))
def ZaD : ZcH :=
  ⟨4, ![((-1/2, -1/2), true), ((1/2, -1/2), false), ((1/2, 1/2), true), ((-1/2, 1/2), false)]⟩
lemma ZcI : Zae ZaD := by
  refine ⟨by decide, ?_, ?_⟩
  . intro i
    fin_cases i <;> simp [ZaD, Zab, ZaZ] <;> norm_num
  . intro i j k h
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [ZbZ, ZaD, Zab, Zac, Zaf] at h ⊢ <;> norm_num
def Zbd (P : ZcH) : Set Point :=
  {x | ∀ i : Fin P.1,
    0 <= Zac (Zaf (Zab P (Zad P i)) (Zab P i)) (Zaf x (Zab P i))}
def ZdE (P : ZcH) (i : Fin P.1) : Set Point :=
  {x | ∃ t ∈ Set.Icc (0 : ℝ) 1,
    x = Zau (Zai (1 - t) (Zab P i)) (Zai t (Zab P (Zad P i)))}
def ZaY (P : ZcH) : Set Point :=
  ⋃ (i : Fin P.1) (_ : Zbz P i = true), ZdE P i
def Zbq (P : ZcH) (C : Cell) : Prop :=
  region C = Zbd P /\ black C = ZaY P
def ZbX (P : ZcH) : ℕ :=
  (Finset.univ.filter fun i : Fin P.1 => Zbz P i ≠ Zbz P (Zad P i)).card
def ZaT (P : ZcH) (z : Draw) : Prop :=
  ∀ i : Fin P.1, normalCoord (Zab P i) z.1.1 ≠ z.1.2
def ZbN (P : ZcH) (z : Draw) : Prop :=
  (∃ i : Fin P.1, normalCoord (Zab P i) z.1.1 < z.1.2) /\
  (∃ i : Fin P.1, z.1.2 < normalCoord (Zab P i) z.1.1)
lemma ZdN : Zbq ZaD square := by
  constructor
  . ext ⟨x, y⟩
    simp only [region, Zbd, Set.mem_ofPred_eq]
    constructor
    . intro h i
      fin_cases i
      . have := h ⟨3, by decide⟩; simp [square, side, ZaD, Zab, Zad, Zal, Zac, Zaf] at this ⊢; linarith
      . have := h ⟨0, by decide⟩; simp [square, side, ZaD, Zab, Zad, Zal, Zac, Zaf] at this ⊢; linarith
      . have := h ⟨2, by decide⟩; simp [square, side, ZaD, Zab, Zad, Zal, Zac, Zaf] at this ⊢; linarith
      . have := h ⟨1, by decide⟩; simp [square, side, ZaD, Zab, Zad, Zal, Zac, Zaf] at this ⊢; linarith
    . intro h i
      fin_cases i
      . have := h ⟨1, by decide⟩; simp [square, side, ZaD, Zab, Zad, Zal, Zac, Zaf] at this ⊢; linarith
      . have := h ⟨3, by decide⟩; simp [square, side, ZaD, Zab, Zad, Zal, Zac, Zaf] at this ⊢; linarith
      . have := h ⟨2, by decide⟩; simp [square, side, ZaD, Zab, Zad, Zal, Zac, Zaf] at this ⊢; linarith
      . have := h ⟨0, by decide⟩; simp [square, side, ZaD, Zab, Zad, Zal, Zac, Zaf] at this ⊢; linarith
  . ext ⟨x, y⟩
    simp only [black, ZaY, ZdE, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    . rintro ⟨hreg, i, hcol, hside⟩
      have hx1 : x <= 1 / 2 := by have := hreg ⟨0, by decide⟩; simp [square, side] at this; linarith
      have hx2 : -1 / 2 <= x := by have := hreg ⟨1, by decide⟩; simp [square, side] at this; linarith
      fin_cases i
      . simp [square] at hcol
      . simp [square] at hcol
      . simp [square, side] at hside
        refine ⟨⟨2, by decide⟩, by simp [ZaD, Zbz], 1 / 2 - x, ⟨by linarith, by linarith⟩, ?_⟩
        ext <;> simp [ZaD, Zab, Zad, Zal, Zau, Zai] <;> linarith
      . simp [square, side] at hside
        refine ⟨⟨0, by decide⟩, by simp [ZaD, Zbz], x + 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
        ext <;> simp [ZaD, Zab, Zad, Zal, Zau, Zai] <;> linarith
    . rintro ⟨i, hcol, t, ⟨ht0, ht1⟩, hxy⟩
      fin_cases i
      . simp [ZaD, Zab, Zad, Zal, Zau, Zai] at hxy
        rcases hxy with ⟨rfl, rfl⟩
        refine ⟨fun j => ?_, ⟨3, by decide⟩, by simp [square], by simp [square, side]; ring⟩
        fin_cases j <;> simp [square, side] <;> linarith
      . simp [ZaD, Zbz] at hcol
      . simp [ZaD, Zab, Zad, Zal, Zau, Zai] at hxy
        rcases hxy with ⟨rfl, rfl⟩
        refine ⟨fun j => ?_, ⟨2, by decide⟩, by simp [square], by simp [square, side]; ring⟩
        fin_cases j <;> simp [square, side] <;> linarith
      . simp [ZaD, Zbz] at hcol
lemma Zb4 (P : ZcH) : marks {z | ¬ ZaT P z} = 0 := by
  have heq : {z : Draw | ¬ ZaT P z} =
      ⋃ i : Fin P.1, {z : Draw | normalCoord (Zab P i) z.1.1 = z.1.2} := by
    ext z; simp [ZaT]
  rw [heq]
  exact measure_iUnion_null fun i => Zc8 (Zab P i)
lemma ZaA {P : ZcH} (hP : Zae P) (j : Fin P.1) :
    Zab P j ∈ Zbd P := by
  intro i
  by_cases h1 : j = i
  . subst h1; exact le_of_eq (by unfold Zac Zaf; ring)
  . by_cases h2 : j = Zad P i
    . subst h2; exact le_of_eq (by unfold Zac Zaf; ring)
    . have hm : 3 <= P.1 := hP.1
      have hcyc : ZbZ i (Zad P i) j := by
        have h1' : j.1 ≠ i.1 := fun h => h1 (Fin.ext h)
        have h2' : j.1 ≠ (i.1 + 1) % P.1 := fun h => h2 (Fin.ext h)
        have hval : (Zad P i).1 = (i.1 + 1) % P.1 := rfl
        unfold ZbZ
        rw [hval]
        by_cases hlast : i.1 + 1 < P.1
        . rw [Nat.mod_eq_of_lt hlast] at h2' ⊢
          omega
        . have heq : i.1 + 1 = P.1 := by omega
          rw [heq, Nat.mod_self] at h2' ⊢
          omega
      exact le_of_lt (hP.2.2 i (Zad P i) j hcyc)
lemma Zbi {P : ZcH} (hP : Zae P) (i : Fin P.1) :
    ZdE P i ⊆ Zbd P := by
  rintro x ⟨t, ⟨ht0, ht1⟩, rfl⟩ k
  have h1 := ZaA hP i k
  have h2 := ZaA hP (Zad P i) k
  have hlin : Zac (Zaf (Zab P (Zad P k)) (Zab P k))
        (Zaf (Zau (Zai (1 - t) (Zab P i)) (Zai t (Zab P (Zad P i))))
          (Zab P k)) =
      (1 - t) * Zac (Zaf (Zab P (Zad P k)) (Zab P k))
        (Zaf (Zab P i) (Zab P k)) +
      t * Zac (Zaf (Zab P (Zad P k)) (Zab P k))
        (Zaf (Zab P (Zad P i)) (Zab P k)) := by
    unfold Zac Zaf Zau Zai; ring
  rw [hlin]
  nlinarith
lemma Zbx {P : ZcH} (hP : Zae P) {x : Point} (hx : x ∈ Zbd P) :
    ∃ (k : Fin P.1) (wA wB wC : ℝ),
      0 <= wA /\ 0 <= wB /\ 0 <= wC /\ wA + wB + wC = 1 /\
      x = Zau (Zai wA (Zab P ⟨0, by have := hP.1; omega⟩))
            (Zau (Zai wB (Zab P k)) (Zai wC (Zab P (Zad P k)))) := by
  have hm : 3 <= P.1 := hP.1
  let v0 : Fin P.1 := ⟨0, by omega⟩
  let f (k : ℕ) : ℝ :=
    if hk : k < P.1 then
      Zac (Zaf (Zab P ⟨k, hk⟩) (Zab P v0)) (Zaf x (Zab P v0))
    else 0
  have hf1 : 0 <= f 1 := by
    have h := hx v0
    have hnext : Zad P v0 = ⟨1, by omega⟩ := by
      ext; simp [Zad, Zal, v0, Nat.mod_eq_of_lt (show 1 < P.1 by omega)]
    rw [hnext] at h
    simpa [f, show 1 < P.1 by omega] using h
  have hflast : f (P.1 - 1) <= 0 := by
    let ilast : Fin P.1 := ⟨P.1 - 1, by omega⟩
    have h := hx ilast
    have hnext : Zad P ilast = v0 := by
      ext
      simp only [Zad, Zal, ilast, v0]
      rw [show P.1 - 1 + 1 = P.1 by omega, Nat.mod_self]
    rw [hnext] at h
    have heq : f (P.1 - 1) =
        - Zac (Zaf (Zab P v0) (Zab P ilast)) (Zaf x (Zab P ilast)) := by
      simp only [f, show P.1 - 1 < P.1 by omega, dite_true]
      unfold Zac Zaf; ring
    linarith
  have hex : ∃ k : ℕ, 1 <= k /\ k + 1 < P.1 /\ 0 <= f k /\ f (k + 1) <= 0 := by
    by_contra hnone
    have hnone' : ∀ k : ℕ, 1 <= k -> k + 1 < P.1 -> 0 <= f k -> 0 < f (k + 1) := by
      intro k hk1 hk2 hfk
      by_contra hle
      exact hnone ⟨k, hk1, hk2, hfk, not_lt.mp hle⟩
    have hge : ∀ k : ℕ, 1 <= k -> k <= P.1 - 1 -> 0 <= f k := by
      intro k hk1 hk2
      induction k with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        . subst hm0; exact hf1
        . exact le_of_lt (hnone' m (by omega) (by omega) (ih (by omega) (by omega)))
    have hprev := hge (P.1 - 2) (by omega) (by omega)
    have hpos := hnone' (P.1 - 2) (by omega) (by omega) hprev
    rw [show P.1 - 2 + 1 = P.1 - 1 by omega] at hpos
    linarith
  obtain ⟨k, hk1, hk2, hfk, hfk1⟩ := hex
  let fk : Fin P.1 := ⟨k, by omega⟩
  have hnext_fk : Zad P fk = ⟨k + 1, hk2⟩ := by
    ext; simp [Zad, Zal, fk, Nat.mod_eq_of_lt hk2]
  have hcyc : ZbZ v0 fk (Zad P fk) := by
    rw [hnext_fk]
    unfold ZbZ
    left
    dsimp only [v0, fk]
    omega
  have hDpos : 0 < Zac (Zaf (Zab P fk) (Zab P v0))
      (Zaf (Zab P (Zad P fk)) (Zab P v0)) := hP.2.2 v0 fk (Zad P fk) hcyc
  set D := Zac (Zaf (Zab P fk) (Zab P v0))
      (Zaf (Zab P (Zad P fk)) (Zab P v0))
  have hfk_eq : f k = Zac (Zaf (Zab P fk) (Zab P v0)) (Zaf x (Zab P v0)) := by
    simp [f, fk, show k < P.1 by omega]
  have hfk1_eq : f (k + 1) =
      Zac (Zaf (Zab P (Zad P fk)) (Zab P v0)) (Zaf x (Zab P v0)) := by
    simp only [f, hk2, dite_true]
    rw [hnext_fk]
  let wA := Zac (Zaf (Zab P (Zad P fk)) (Zab P fk))
      (Zaf x (Zab P fk)) / D
  let wB := (- f (k + 1)) / D
  let wC := f k / D
  refine ⟨fk, wA, wB, wC, div_nonneg (hx fk) (le_of_lt hDpos),
    div_nonneg (by linarith) (le_of_lt hDpos), div_nonneg hfk (le_of_lt hDpos), ?_, ?_⟩
  . have hsum : Zac (Zaf (Zab P (Zad P fk)) (Zab P fk)) (Zaf x (Zab P fk)) +
        (- f (k + 1)) + f k = D := by
      rw [hfk_eq, hfk1_eq]
      unfold D Zac Zaf
      ring
    dsimp only [wA, wB, wC]
    rw [<- add_div, <- add_div, hsum, div_self (ne_of_gt hDpos)]
  . ext
    . dsimp only [Zau, Zai, wA, wB, wC]
      have hnum : Zac (Zaf (Zab P (Zad P fk)) (Zab P fk))
            (Zaf x (Zab P fk)) * (Zab P v0).1 +
          (- f (k + 1)) * (Zab P fk).1 +
          f k * (Zab P (Zad P fk)).1 = D * x.1 := by
        rw [hfk_eq, hfk1_eq]; unfold D Zac Zaf; ring
      field_simp [ne_of_gt hDpos]
      linarith [hnum]
    . dsimp only [Zau, Zai, wA, wB, wC]
      have hnum : Zac (Zaf (Zab P (Zad P fk)) (Zab P fk))
            (Zaf x (Zab P fk)) * (Zab P v0).2 +
          (- f (k + 1)) * (Zab P fk).2 +
          f k * (Zab P (Zad P fk)).2 = D * x.2 := by
        rw [hfk_eq, hfk1_eq]; unfold D Zac Zaf; ring
      field_simp [ne_of_gt hDpos]
      linarith [hnum]
lemma Zar {P : ZcH} (hP : Zae P) {x : Point} (hx : x ∈ Zbd P)
    {α β c : ℝ} (h : ∀ i : Fin P.1, α * (Zab P i).1 + β * (Zab P i).2 <= c) :
    α * x.1 + β * x.2 <= c := by
  obtain ⟨k, wA, wB, wC, hwA, hwB, hwC, hsum, rfl⟩ := Zbx hP hx
  have h1 := h ⟨0, by have := hP.1; omega⟩
  have h2 := h k
  have h3 := h (Zad P k)
  have hcomb : α * (Zau (Zai wA (Zab P ⟨0, by have := hP.1; omega⟩))
        (Zau (Zai wB (Zab P k)) (Zai wC (Zab P (Zad P k))))).1 +
      β * (Zau (Zai wA (Zab P ⟨0, by have := hP.1; omega⟩))
        (Zau (Zai wB (Zab P k)) (Zai wC (Zab P (Zad P k))))).2 =
      wA * (α * (Zab P ⟨0, by have := hP.1; omega⟩).1 + β * (Zab P ⟨0, by have := hP.1; omega⟩).2) +
      wB * (α * (Zab P k).1 + β * (Zab P k).2) +
      wC * (α * (Zab P (Zad P k)).1 + β * (Zab P (Zad P k)).2) := by
    unfold Zau Zai; ring
  rw [hcomb]
  have m1 := Ya h1 hwA
  have m2 := Ya h2 hwB
  have m3 := Ya h3 hwC
  have hwc : wA * c + wB * c + wC * c = c := by
    rw [<- add_mul, <- add_mul, hsum, one_mul]
  linarith
lemma Zev {P : ZcH} {C : Cell} (hP : Zae P) (hM : Zbq P C) (z : Draw) :
    ZbN P z ↔ hit C z := by
  unfold ZbN hit
  rw [hM.1]
  constructor
  . rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact ⟨⟨Zab P i, ZaA hP i, hi⟩,
           ⟨Zab P j, ZaA hP j, hj⟩⟩
  . rintro ⟨⟨x, hx, hxl⟩, ⟨y, hy, hyu⟩⟩
    constructor
    . by_contra hno
      have hno' : ∀ i : Fin P.1, z.1.2 <= normalCoord (Zab P i) z.1.1 :=
        fun i => not_lt.mp fun h => hno ⟨i, h⟩
      have hle := Zar hP hx (α := -Real.cos z.1.1) (β := -Real.sin z.1.1)
        (c := -z.1.2) (fun i => by have := hno' i; unfold normalCoord at this; linarith)
      unfold normalCoord at hxl; linarith
    . by_contra hno
      have hno' : ∀ i : Fin P.1, normalCoord (Zab P i) z.1.1 <= z.1.2 :=
        fun i => not_lt.mp fun h => hno ⟨i, h⟩
      have hle := Zar hP hy (α := Real.cos z.1.1) (β := Real.sin z.1.1)
        (c := z.1.2) (fun i => by have := hno' i; unfold normalCoord at this; linarith)
      unfold normalCoord at hyu; linarith
lemma ZcC {m : ℕ} (_hm : 3 <= m) (col : Fin m -> Bool)
    (ht : 4 <= (Finset.univ.filter fun i : Fin m => col i ≠ col (Zal m i)).card) :
    ∃ i1 j1 i2 j2 : Fin m,
      i1.1 < j1.1 /\ j1.1 < i2.1 /\ i2.1 < j2.1 /\
      ((col i1 = true /\ col j1 = false /\ col i2 = true /\ col j2 = false) \/
       (col i1 = false /\ col j1 = true /\ col i2 = false /\ col j2 = true)) := by
  let S := Finset.univ.filter fun i : Fin m => col i ≠ col (Zal m i)
  have hcard : 4 <= S.card := ht
  let e : Fin S.card ↪o Fin m := S.orderEmbOfFin rfl
  let a0 : Fin m := e ⟨0, by omega⟩
  let a1 : Fin m := e ⟨1, by omega⟩
  let a2 : Fin m := e ⟨2, by omega⟩
  let a3 : Fin m := e ⟨3, by omega⟩
  have h01 : a0 < a1 := e.strictMono (show (⟨0, by omega⟩ : Fin S.card) < ⟨1, by omega⟩ from by simp [Fin.lt_def])
  have h12 : a1 < a2 := e.strictMono (show (⟨1, by omega⟩ : Fin S.card) < ⟨2, by omega⟩ from by simp [Fin.lt_def])
  have h23 : a2 < a3 := e.strictMono (show (⟨2, by omega⟩ : Fin S.card) < ⟨3, by omega⟩ from by simp [Fin.lt_def])
  have ha0 : a0 ∈ S := S.orderEmbOfFin_mem rfl _
  have ha1 : a1 ∈ S := S.orderEmbOfFin_mem rfl _
  have ha2 : a2 ∈ S := S.orderEmbOfFin_mem rfl _
  have hconst : ∀ (u v : Fin m), u.1 < v.1 ->
      (∀ w : Fin m, u.1 < w.1 -> w.1 < v.1 -> w ∉ S) ->
      col (Zal m u) = col v := by
    intro u v huv hnone
    have hrec : ∀ k : ℕ, u.1 + 1 <= k -> (hk : k <= v.1) ->
        col (Zal m u) = col ⟨k, by omega⟩ := by
      intro k hk1 hk2
      induction k with
      | zero => omega
      | succ t ih =>
        by_cases hbase : t = u.1
        . subst hbase
          congr 1; ext; simp [Zal, Nat.mod_eq_of_lt (show u.1 + 1 < m by omega)]
        . have hprev := ih (by omega) (by omega)
          have ht_not : (⟨t, by omega⟩ : Fin m) ∉ S :=
            hnone ⟨t, by omega⟩ (by simp; omega) (by simp; omega)
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ht_not
          have hnext : Zal m ⟨t, by omega⟩ = ⟨t + 1, by omega⟩ := by
            ext; simp [Zal, Nat.mod_eq_of_lt (show t + 1 < m by omega)]
          rw [hprev, ht_not, hnext]
    exact hrec v.1 (by omega) (le_refl _)
  have hno_between : ∀ (r : Fin 3) (w : Fin m),
      (e ⟨r.1, by omega⟩).1 < w.1 -> w.1 < (e ⟨r.1 + 1, by omega⟩).1 -> w ∉ S := by
    intro r w h1 h2 hw
    obtain ⟨idx, hidx⟩ : ∃ idx : Fin S.card, e idx = w := by
      have hmem : w ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hw
      exact hmem
    have hgt : (⟨r.1, by omega⟩ : Fin S.card) < idx :=
      e.lt_iff_lt.mp (by rw [hidx]; exact h1)
    have hlt : idx < (⟨r.1 + 1, by omega⟩ : Fin S.card) :=
      e.lt_iff_lt.mp (by rw [hidx]; exact h2)
    have : r.1 < idx.1 /\ idx.1 < r.1 + 1 := ⟨hgt, hlt⟩
    omega
  have hc01 : col (Zal m a0) = col a1 := hconst a0 a1 h01 (hno_between 0)
  have hc12 : col (Zal m a1) = col a2 := hconst a1 a2 h12 (hno_between 1)
  have hc23 : col (Zal m a2) = col a3 := hconst a2 a3 h23 (hno_between 2)
  have hne0 : col a0 ≠ col (Zal m a0) := (Finset.mem_filter.mp ha0).2
  have hne1 : col a1 ≠ col (Zal m a1) := (Finset.mem_filter.mp ha1).2
  have hne2 : col a2 ≠ col (Zal m a2) := (Finset.mem_filter.mp ha2).2
  refine ⟨a0, a1, a2, a3, h01, h12, h23, ?_⟩
  cases h0 : col a0 <;> cases h1 : col a1 <;> cases h2 : col a2 <;> cases h3 : col a3 <;>
    simp_all
lemma ZbJ {P : ZcH} {C : Cell}
    (hP : Zae P) (hM : Zbq P C) (ht : 4 <= ZbX P) :
    alive C := by
  unfold alive
  rw [hM.2]
  obtain ⟨i1, j1, i2, j2, h12, h23, h34, hcols⟩ :=
    ZcC hP.1 (Zbz P) ht
  have hsep : ∃ (w1 w2 b1 b2 : Fin P.1),
      Zbz P w1 = false /\ Zbz P w2 = false /\
      Zbz P b1 = true /\ Zbz P b2 = true /\
      w1.1 < w2.1 /\
      (w1.1 < b1.1 /\ b1.1 < w2.1) /\ (b2.1 < w1.1 \/ w2.1 < b2.1) := by
    rcases hcols with ⟨hb1, hw1, hb2, hw2⟩ | ⟨hw1, hb1, hw2, hb2⟩
    . exact ⟨j1, j2, i2, i1, hw1, hw2, hb2, hb1, by omega, ⟨by omega, by omega⟩, Or.inl (by omega)⟩
    . exact ⟨i1, i2, j1, j2, hw1, hw2, hb1, hb2, by omega, ⟨by omega, by omega⟩, Or.inr (by omega)⟩
  obtain ⟨w1, w2, b1, b2, hw1c, hw2c, hb1c, hb2c, hw12, hb1_in, hb2_out⟩ := hsep
  let p1 := Zai (1 / 2) (Zau (Zab P w1) (Zab P (Zad P w1)))
  let p2 := Zai (1 / 2) (Zau (Zab P w2) (Zab P (Zad P w2)))
  let g (x : Point) : ℝ := Zac (Zaf p2 p1) (Zaf x p1)
  have hg_cont : Continuous g := by
    unfold g Zac Zaf
    fun_prop
  have hcross_sign : ∀ (a b k : Fin P.1), a ≠ b ->
      (k = a \/ k = b -> Zac (Zaf (Zab P b) (Zab P a)) (Zaf (Zab P k) (Zab P a)) = 0) /\
      (ZbZ a b k -> 0 < Zac (Zaf (Zab P b) (Zab P a)) (Zaf (Zab P k) (Zab P a))) /\
      (ZbZ a k b -> Zac (Zaf (Zab P b) (Zab P a)) (Zaf (Zab P k) (Zab P a)) < 0) := by
    intro a b k _
    refine ⟨fun h => by rcases h with rfl | rfl <;> (unfold Zac Zaf; ring),
            fun h => hP.2.2 a b k h,
            fun h => by rw [Zee]; linarith [hP.2.2 a k b h]⟩
  have hw1_next : (Zad P w1).1 = w1.1 + 1 := by
    simp [Zad, Zal, Nat.mod_eq_of_lt (show w1.1 + 1 < P.1 by omega)]
  have hg_neg : ∀ k : Fin P.1, w1.1 < k.1 -> k.1 <= w2.1 -> g (Zab P k) < 0 := by
    intro k hk1 hk2
    have hexp := Zbw (Zab P w2) (Zab P (Zad P w2))
      (Zab P w1) (Zab P (Zad P w1)) (Zab P k)
    change 4 * g (Zab P k) = _ at hexp
    have hnw2_ne : Zad P w2 ≠ w1 := by
      intro heq
      have h1 : (Zad P w2).1 = w1.1 := congrArg Fin.val heq
      simp only [Zad, Zal] at h1
      by_cases hlt : w2.1 + 1 < P.1
      . rw [Nat.mod_eq_of_lt hlt] at h1; omega
      . have hmod : (w2.1 + 1) % P.1 = 0 := by
          rw [show w2.1 + 1 = P.1 by omega, Nat.mod_self]
        rw [hmod] at h1
        have : w1.1 = 0 := h1.symm
        rcases hb2_out with h | h <;> omega
    have hnw2_lt_or_gt : w2.1 < (Zad P w2).1 \/ (Zad P w2).1 < w1.1 := by
      simp only [Zad, Zal]
      by_cases hlt : w2.1 + 1 < P.1
      . left; rw [Nat.mod_eq_of_lt hlt]; omega
      . right
        have hmod : (w2.1 + 1) % P.1 = 0 := by
          rw [show w2.1 + 1 = P.1 by omega, Nat.mod_self]
        rw [hmod]
        have : w1.1 ≠ 0 := by intro h0; rcases hb2_out with h | h <;> omega
        omega
    have t1 : Zac (Zaf (Zab P w2) (Zab P w1))
        (Zaf (Zab P k) (Zab P w1)) <= 0 := by
      by_cases hkw2 : k = w2
      . subst hkw2; exact le_of_eq (by unfold Zac Zaf; ring)
      . exact le_of_lt ((hcross_sign w1 w2 k (by intro h; rw [h] at hw12; omega)).2.2
          (Or.inl ⟨hk1, lt_of_le_of_ne hk2 (fun h => hkw2 (Fin.ext h))⟩))
    have t2 : Zac (Zaf (Zab P (Zad P w2)) (Zab P w1))
        (Zaf (Zab P k) (Zab P w1)) < 0 := by
      refine (hcross_sign w1 (Zad P w2) k hnw2_ne.symm).2.2 ?_
      rcases hnw2_lt_or_gt with h | h
      . exact Or.inl ⟨hk1, by omega⟩
      . exact Or.inr (Or.inr ⟨h, hk1⟩)
    have t3 : Zac (Zaf (Zab P w2) (Zab P (Zad P w1)))
        (Zaf (Zab P k) (Zab P (Zad P w1))) <= 0 := by
      by_cases hkn1 : k = Zad P w1
      . subst hkn1; exact le_of_eq (by unfold Zac Zaf; ring)
      . by_cases hkw2 : k = w2
        . subst hkw2; exact le_of_eq (by unfold Zac Zaf; ring)
        . have hkgt : (Zad P w1).1 < k.1 := by
            have : k.1 ≠ (Zad P w1).1 := fun h => hkn1 (Fin.ext h)
            omega
          exact le_of_lt ((hcross_sign (Zad P w1) w2 k (by intro h; have := congrArg Fin.val h; omega)).2.2
            (Or.inl ⟨hkgt, lt_of_le_of_ne hk2 (fun h => hkw2 (Fin.ext h))⟩))
    have t4 : Zac (Zaf (Zab P (Zad P w2)) (Zab P (Zad P w1)))
        (Zaf (Zab P k) (Zab P (Zad P w1))) <= 0 := by
      by_cases hkn1 : k = Zad P w1
      . subst hkn1; exact le_of_eq (by unfold Zac Zaf; ring)
      . have hkgt : (Zad P w1).1 < k.1 := by
          have : k.1 ≠ (Zad P w1).1 := fun h => hkn1 (Fin.ext h)
          omega
        refine le_of_lt ((hcross_sign (Zad P w1) (Zad P w2) k
          (by intro h; have := congrArg Fin.val h; rcases hnw2_lt_or_gt with h' | h' <;> omega)).2.2 ?_)
        rcases hnw2_lt_or_gt with h | h
        . exact Or.inl ⟨hkgt, by omega⟩
        . exact Or.inr (Or.inr ⟨by omega, hkgt⟩)
    linarith
  have hg_pos : ∀ k : Fin P.1, k.1 <= w1.1 \/ w2.1 < k.1 -> 0 < g (Zab P k) := by
    intro k hk
    have hklt : k.1 < P.1 := k.isLt
    have hexp := Zbw (Zab P w2) (Zab P (Zad P w2))
      (Zab P w1) (Zab P (Zad P w1)) (Zab P k)
    change 4 * g (Zab P k) = _ at hexp
    have hnw2_lt_or_gt : w2.1 < (Zad P w2).1 \/ (Zad P w2).1 < w1.1 := by
      simp only [Zad, Zal]
      by_cases hlt : w2.1 + 1 < P.1
      . left; rw [Nat.mod_eq_of_lt hlt]; omega
      . right
        have hmod : (w2.1 + 1) % P.1 = 0 := by
          rw [show w2.1 + 1 = P.1 by omega, Nat.mod_self]
        rw [hmod]
        have : w1.1 ≠ 0 := by intro h0; rcases hb2_out with h | h <;> omega
        omega
    have t1 : 0 <= Zac (Zaf (Zab P w2) (Zab P w1))
        (Zaf (Zab P k) (Zab P w1)) := by
      by_cases hkw1 : k = w1
      . subst hkw1; exact le_of_eq (by unfold Zac Zaf; ring)
      . refine le_of_lt ((hcross_sign w1 w2 k (by intro h; rw [h] at hw12; omega)).2.1 ?_)
        have : k.1 ≠ w1.1 := fun h => hkw1 (Fin.ext h)
        rcases hk with h | h
        . exact Or.inr (Or.inr ⟨by omega, hw12⟩)
        . exact Or.inl ⟨hw12, h⟩
    have t2 : 0 <= Zac (Zaf (Zab P (Zad P w2)) (Zab P w1))
        (Zaf (Zab P k) (Zab P w1)) := by
      by_cases hkw1 : k = w1
      . subst hkw1; exact le_of_eq (by unfold Zac Zaf; ring)
      . by_cases hkn2 : k = Zad P w2
        . subst hkn2; exact le_of_eq (by unfold Zac Zaf; ring)
        . refine le_of_lt ((hcross_sign w1 (Zad P w2) k
            (by intro h; have := congrArg Fin.val h; rcases hnw2_lt_or_gt with h' | h' <;> omega)).2.1 ?_)
          have h1 : k.1 ≠ w1.1 := fun h => hkw1 (Fin.ext h)
          have h2 : k.1 ≠ (Zad P w2).1 := fun h => hkn2 (Fin.ext h)
          have hnw2_eq : (Zad P w2).1 = (w2.1 + 1) % P.1 := rfl
          rcases hnw2_lt_or_gt with hlt | hlt
          . have heq2 : (Zad P w2).1 = w2.1 + 1 := by
              rw [hnw2_eq, Nat.mod_eq_of_lt (by omega)]
            rcases hk with h | h
            . exact Or.inr (Or.inr ⟨by omega, by omega⟩)
            . exact Or.inl ⟨by omega, by omega⟩
          . have heq2 : (Zad P w2).1 = 0 := by
              have : w2.1 + 1 = P.1 := by
                by_contra hne
                have hmod := Nat.mod_eq_of_lt (show w2.1 + 1 < P.1 by omega)
                rw [hnw2_eq, hmod] at hlt; omega
              rw [hnw2_eq, this, Nat.mod_self]
            have hw2_last : w2.1 + 1 = P.1 := by
              by_contra hne
              have hmod := Nat.mod_eq_of_lt (show w2.1 + 1 < P.1 by omega)
              rw [hnw2_eq, hmod] at hlt; omega
            rcases hk with h | h
            . exact Or.inr (Or.inl ⟨by omega, by omega⟩)
            . omega
    have t3 : 0 < Zac (Zaf (Zab P w2) (Zab P (Zad P w1)))
        (Zaf (Zab P k) (Zab P (Zad P w1))) := by
      refine (hcross_sign (Zad P w1) w2 k (by intro h; have := congrArg Fin.val h; omega)).2.1 ?_
      rcases hk with h | h
      . exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      . exact Or.inl ⟨by omega, h⟩
    have t4 : 0 <= Zac (Zaf (Zab P (Zad P w2)) (Zab P (Zad P w1)))
        (Zaf (Zab P k) (Zab P (Zad P w1))) := by
      by_cases hkn2 : k = Zad P w2
      . subst hkn2; exact le_of_eq (by unfold Zac Zaf; ring)
      . refine le_of_lt ((hcross_sign (Zad P w1) (Zad P w2) k
          (by intro h; have := congrArg Fin.val h; rcases hnw2_lt_or_gt with h' | h' <;> omega)).2.1 ?_)
        have h2 : k.1 ≠ (Zad P w2).1 := fun h => hkn2 (Fin.ext h)
        have hnw2_eq : (Zad P w2).1 = (w2.1 + 1) % P.1 := rfl
        rcases hnw2_lt_or_gt with hlt | hlt
        . have heq2 : (Zad P w2).1 = w2.1 + 1 := by
            rw [hnw2_eq, Nat.mod_eq_of_lt (by omega)]
          rcases hk with h | h
          . exact Or.inr (Or.inr ⟨by omega, by omega⟩)
          . exact Or.inl ⟨by omega, by omega⟩
        . have heq2 : (Zad P w2).1 = 0 := by
            have : w2.1 + 1 = P.1 := by
              by_contra hne
              have hmod := Nat.mod_eq_of_lt (show w2.1 + 1 < P.1 by omega)
              rw [hnw2_eq, hmod] at hlt; omega
            rw [hnw2_eq, this, Nat.mod_self]
          have hw2_last : w2.1 + 1 = P.1 := by
            by_contra hne
            have hmod := Nat.mod_eq_of_lt (show w2.1 + 1 < P.1 by omega)
            rw [hnw2_eq, hmod] at hlt; omega
          rcases hk with h | h
          . exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          . omega
    linarith
  intro hconn
  let U : Set Point := {x | g x < 0}
  let V : Set Point := {x | 0 < g x}
  have hUopen : IsOpen U := isOpen_lt hg_cont continuous_const
  have hVopen : IsOpen V := isOpen_lt continuous_const hg_cont
  have hsub : ZaY P ⊆ U ∪ V := by
    rintro x hx
    simp only [ZaY, Set.mem_iUnion] at hx
    obtain ⟨k, hkc, t, ⟨ht0, ht1⟩, rfl⟩ := hx
    have hkw1 : k ≠ w1 := fun h => by rw [h] at hkc; rw [hw1c] at hkc; cases hkc
    have hkw2 : k ≠ w2 := fun h => by rw [h] at hkc; rw [hw2c] at hkc; cases hkc
    have h1 : k.1 ≠ w1.1 := fun h => hkw1 (Fin.ext h)
    have h2 : k.1 ≠ w2.1 := fun h => hkw2 (Fin.ext h)
    have hlin : g (Zau (Zai (1 - t) (Zab P k)) (Zai t (Zab P (Zad P k)))) =
        (1 - t) * g (Zab P k) + t * g (Zab P (Zad P k)) := by
      unfold g Zac Zaf Zau Zai; ring
    by_cases hmid : w1.1 < k.1 /\ k.1 < w2.1
    . left
      change g _ < 0
      rw [hlin]
      have hnk : (Zad P k).1 = k.1 + 1 := by
        simp [Zad, Zal, Nat.mod_eq_of_lt (show k.1 + 1 < P.1 by omega)]
      have hgk := hg_neg k hmid.1 (le_of_lt hmid.2)
      have hgnk := hg_neg (Zad P k) (by omega) (by omega)
      by_cases ht0' : t = 0
      . subst ht0'; linarith
      . have : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
        nlinarith
    . right
      change 0 < g _
      rw [hlin]
      have hkout : k.1 <= w1.1 \/ w2.1 < k.1 := by omega
      have hnkout : (Zad P k).1 <= w1.1 \/ w2.1 < (Zad P k).1 := by
        simp only [Zad, Zal]
        by_cases hlt : k.1 + 1 < P.1
        . rw [Nat.mod_eq_of_lt hlt]; omega
        . rw [show k.1 + 1 = P.1 by omega, Nat.mod_self]; left; omega
      have hgk := hg_pos k hkout
      have hgnk := hg_pos (Zad P k) hnkout
      by_cases ht0' : t = 0
      . subst ht0'; linarith
      . have : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
        nlinarith
  have hneU : (ZaY P ∩ U).Nonempty := by
    refine ⟨Zab P b1, ?_, hg_neg b1 hb1_in.1 (le_of_lt hb1_in.2)⟩
    simp only [ZaY, Set.mem_iUnion]
    exact ⟨b1, hb1c, 0, ⟨le_refl 0, by norm_num⟩, by ext <;> simp [Zau, Zai]⟩
  have hneV : (ZaY P ∩ V).Nonempty := by
    refine ⟨Zab P b2, ?_, hg_pos b2 (by rcases hb2_out with h | h <;> [left; right] <;> omega)⟩
    simp only [ZaY, Set.mem_iUnion]
    exact ⟨b2, hb2c, 0, ⟨le_refl 0, by norm_num⟩, by ext <;> simp [Zau, Zai]⟩
  obtain ⟨x, _, hxU, hxV⟩ := hconn U V hUopen hVopen hsub hneU hneV
  exact lt_asymm (show g x < 0 from hxU) (show 0 < g x from hxV)
def Zaa (half : Bool) (z : Draw) (p : Point) : ℝ :=
  (if half then -1 else 1) * (normalCoord p z.1.1 - z.1.2)
def Zan (u w : Point) (fu fw : ℝ) : Point :=
  let t := fu / (fu - fw)
  Zau (Zai (1 - t) u) (Zai t w)
lemma ZbO {β : Type*} [MeasurableSpace β] {f : ZcH -> β}
    (hf : ∀ m : ℕ, Measurable (fun x : Fin m -> Point × Bool => f ⟨m, x⟩)) :
    Measurable f := by
  intro s hs
  rw [show MeasurableSet (f ⁻¹' s) ↔ ∀ m : ℕ, MeasurableSet ((fun x : Fin m -> Point × Bool => f ⟨m, x⟩) ⁻¹' s)
      from MeasurableSpace.measurableSet_iInf]
  intro m
  exact hf m hs
lemma Zdq : Measurable (fun P : ZcH => P.1) :=
  ZbO fun _ => Yb
def Zbt (m : ℕ) (P : ZcH) : Fin m -> Point × Bool :=
  if h : P.1 = m then h ▸ P.2 else fun _ => ((0, 0), false)
lemma Zc9 (m : ℕ) : Measurable (Zbt m) := by
  refine ZbO fun k => ?_
  by_cases h : k = m
  . subst h
    have hid : (fun x : Fin k -> Point × Bool => Zbt k ⟨k, x⟩) = id := by
      funext x; simp [Zbt]
    rw [hid]
    exact measurable_id
  . have hconst : (fun x : Fin k -> Point × Bool => Zbt m ⟨k, x⟩) =
        fun _ => fun _ => ((0, 0), false) := by
      funext x; simp [Zbt, h]
    rw [hconst]
    exact Yb
lemma Zbk {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {g : ZcH × α -> β}
    (hg : ∀ m : ℕ, Measurable (fun fz : (Fin m -> Point × Bool) × α => g (⟨m, fz.1⟩, fz.2))) :
    Measurable g := by
  intro s hs
  have hdecomp : g ⁻¹' s =
      ⋃ m : ℕ, ({pz : ZcH × α | pz.1.1 = m} ∩
        (fun pz : ZcH × α => (Zbt m pz.1, pz.2)) ⁻¹'
          ((fun fz : (Fin m -> Point × Bool) × α => g (⟨m, fz.1⟩, fz.2)) ⁻¹' s)) := by
    ext ⟨⟨k, f⟩, a⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    . intro h
      refine ⟨k, rfl, ?_⟩
      simpa [Zbt] using h
    . rintro ⟨m, rfl, h⟩
      simpa [Zbt] using h
  rw [hdecomp]
  refine MeasurableSet.iUnion fun m => ?_
  have h1 : MeasurableSet {pz : ZcH × α | pz.1.1 = m} :=
    (Zdq.comp measurable_fst) (MeasurableSet.singleton m)
  have h2 : Measurable (fun pz : ZcH × α => (Zbt m pz.1, pz.2)) :=
    ((Zc9 m).comp measurable_fst).prodMk measurable_snd
  exact h1.inter (h2 (hg m hs))
lemma Zby (m : ℕ) (i : Fin m) :
    Measurable (fun f : Fin m -> Point × Bool => (f i).1) :=
  measurable_fst.comp (measurable_pi_apply i)
lemma Za2 (m : ℕ) (i : Fin m) :
    Measurable (fun fz : (Fin m -> Point × Bool) × Draw =>
      normalCoord (fz.1 i).1 fz.2.1.1) := by
  unfold normalCoord
  have hfst : Measurable (fun fz : (Fin m -> Point × Bool) × Draw => fz.1) := measurable_fst
  have hsnd : Measurable (fun fz : (Fin m -> Point × Bool) × Draw => fz.2) := measurable_snd
  have hx := (measurable_fst.comp (Zby m i)).comp hfst
  have hy := (measurable_snd.comp (Zby m i)).comp hfst
  have hth := measurable_fst.comp (measurable_fst.comp hsnd)
  exact (hx.mul (Real.continuous_cos.measurable.comp hth)).add
    (hy.mul (Real.continuous_sin.measurable.comp hth))
lemma Zck : MeasurableSet {pz : ZcH × Draw | ZaT pz.1 pz.2} := by
  have heq : {pz : ZcH × Draw | ZaT pz.1 pz.2} =
      (fun pz : ZcH × Draw => decide (ZaT pz.1 pz.2)) ⁻¹' {true} := by
    ext pz; simp
  rw [heq]
  refine (Zbk fun m => ?_) (MeasurableSet.singleton true)
  have hmeas : MeasurableSet {fz : (Fin m -> Point × Bool) × Draw | ZaT ⟨m, fz.1⟩ fz.2} := by
    have hset : {fz : (Fin m -> Point × Bool) × Draw | ZaT ⟨m, fz.1⟩ fz.2} =
        ⋂ i : Fin m, {fz | normalCoord (fz.1 i).1 fz.2.1.1 ≠ fz.2.1.2} := by
      ext fz; simp [ZaT, Zab]
    rw [hset]
    refine MeasurableSet.iInter fun i => ?_
    have hr : Measurable (fun fz : (Fin m -> Point × Bool) × Draw => fz.2.1.2) :=
      measurable_snd.comp (measurable_fst.comp measurable_snd)
    exact (measurableSet_eq_fun (Za2 m i) hr).compl
  have hfun : (fun fz : (Fin m -> Point × Bool) × Draw => decide (ZaT ⟨m, fz.1⟩ fz.2)) =
      fun fz => if ZaT ⟨m, fz.1⟩ fz.2 then true else false := by
    funext fz; by_cases h : ZaT ⟨m, fz.1⟩ fz.2 <;> simp [h]
  rw [hfun]
  exact Measurable.ite hmeas Yb Yb
lemma ZcR : MeasurableSet {pz : ZcH × Draw | ZbN pz.1 pz.2} := by
  have heq : {pz : ZcH × Draw | ZbN pz.1 pz.2} =
      (fun pz : ZcH × Draw => decide (ZbN pz.1 pz.2)) ⁻¹' {true} := by
    ext pz; simp
  rw [heq]
  refine (Zbk fun m => ?_) (MeasurableSet.singleton true)
  have hmeas : MeasurableSet {fz : (Fin m -> Point × Bool) × Draw | ZbN ⟨m, fz.1⟩ fz.2} := by
    have hset : {fz : (Fin m -> Point × Bool) × Draw | ZbN ⟨m, fz.1⟩ fz.2} =
        (⋃ i : Fin m, {fz | normalCoord (fz.1 i).1 fz.2.1.1 < fz.2.1.2}) ∩
        (⋃ i : Fin m, {fz | fz.2.1.2 < normalCoord (fz.1 i).1 fz.2.1.1}) := by
      ext fz; simp [ZbN, Zab]
    rw [hset]
    have ht : Measurable (fun fz : (Fin m -> Point × Bool) × Draw => fz.2.1.2) :=
      measurable_snd.comp (measurable_fst.comp measurable_snd)
    exact (MeasurableSet.iUnion fun i => Yk (Za2 m i) ht).inter
      (MeasurableSet.iUnion fun i => Yk ht (Za2 m i))
  have hfun : (fun fz : (Fin m -> Point × Bool) × Draw => decide (ZbN ⟨m, fz.1⟩ fz.2)) =
      fun fz => if ZbN ⟨m, fz.1⟩ fz.2 then true else false := by
    funext fz; by_cases h : ZbN ⟨m, fz.1⟩ fz.2 <;> simp [h]
  rw [hfun]
  exact Measurable.ite hmeas Yb Yb

abbrev Id := Bool × ℕ

abbrev SP := List (Point × Id)
def Zah (l : SP) : ZcH := ⟨l.length, fun i => ((l.get i).1, (l.get i).2.1)⟩
def Zag (l : SP) : List Id := l.map Prod.snd
def Zav (l : SP) : List ((Point × Id) × Point) := l.zip ((l.map Prod.fst).rotate 1)
def tr (w : List Id) : ℕ := ((w.zip (w.rotate 1)).filter (fun p => p.1.1 != p.2.1)).length
def Zbj (w : List Id) : ℤ := 2 * (w.toFinset.card : ℤ) - (tr w : ℤ) - 2
def Zax (w : List Id) : ℕ := (w.map Prod.snd).foldr max 0 + 1
def Zaw (c : Bool) (a b : Id) (k : ℕ) : Id :=
  if a.1 = c then a else if b.1 = c then b else (c, k)
def ZaJ (c : Bool) (a b x : Id) : Id := if a.1 = c /\ b.1 = c /\ x = b then a else x
def Zaq (c : Bool) (a b : Id) (k : ℕ) (w : List Id) : List Id :=
  ((b :: w) ++ [Zaw c a b k]).map (ZaJ c a b)
def Zda (h : Bool) (z : Draw) (κ : Id) (e : (Point × Id) × Point) : SP :=
  let fu := Zaa h z e.1.1
  let fw := Zaa h z e.2
  if fu < 0 then
    if fw < 0 then [e.1] else [e.1, (Zan e.1.1 e.2 fu fw, κ)]
  else
    if fw < 0 then [(Zan e.1.1 e.2 fu fw, e.1.2)] else []
def Zcm (h : Bool) (z : Draw) (l : SP) : Id :=
  (((Zav l).find? (fun p => decide (Zaa h z p.1.1 < 0) && decide (0 < Zaa h z p.2))).map
    (fun p => p.1.2)).getD (true, 0)
def Ze3 (h : Bool) (z : Draw) (l : SP) : Id :=
  (((Zav l).find? (fun p => decide (0 < Zaa h z p.1.1) && decide (Zaa h z p.2 < 0))).map
    (fun p => p.1.2)).getD (true, 0)
def cut (h : Bool) (z : Draw) (l : SP) : SP :=
  let a := Zcm h z l
  let b := Ze3 h z l
  let κ := Zaw z.2 a b (Zax (Zag l))
  ((Zav l).flatMap (Zda h z κ)).map (fun p => (p.1, ZaJ z.2 a b p.2))
def gp (l : SP) (z : Draw) : Prop := ZaT (Zah l) z
def ZaE (l : SP) (z : Draw) : Prop := ZbN (Zah l) z
def ZdQ (w : List Id) : Prop := ∀ p ∈ w.zip (w.rotate 1), p.1.1 = p.2.1 -> p.1 = p.2
def Zht (w : List Id) : Prop := ZdQ w /\ 2 <= Zbj w

structure Good (l : SP) : Prop where
  conv : Zae (Zah l)
  ids : Zht (Zag l)
def ZaW (l : SP) : Prop := 2 <= Zbj (Zag l)
def reg (l : SP) : Set Point := Zbd (Zah l)
def wid (K : Set Point) (θ : ℝ) : ℝ :=
  sSup ((fun x => normalCoord x θ) '' K) - sInf ((fun x => normalCoord x θ) '' K)
def Zam (K : Set Point) : ℝ := ∫ θ in (0 : ℝ)..Real.pi, wid K θ
def Za6 (u w : Point) : Set Point := {x | ∃ t ∈ Set.Icc (0 : ℝ) 1, x = Zau (Zai (1 - t) u) (Zai t w)}
def Zaz (l : SP) (i : Id) : Set Point :=
  {x | ∃ e ∈ Zav l, e.1.2 = i /\ x ∈ Za6 e.1.1 e.2}
def ZbS (K K' : Set Point) : ℝ := sInf {d | ∃ x ∈ K, ∃ y ∈ K', d = Zao x y}
def Vf (l : SP) : ℝ :=
  ∑ i ∈ (Zag l).toFinset, ∑ j ∈ (Zag l).toFinset,
    if i ≠ j /\ i.1 = j.1 then
      Real.sqrt (Zam (reg l) / ZbS (Zaz l i) (Zaz l j)) else 0
def Zaj (f : SP -> ℝ) (l : SP) (z : Draw) : ℝ :=
  ∑ h : Bool, if ZaW (cut h z l) then f (cut h z l) else 0
def Top (f : SP -> ℝ) (l : SP) : ℝ :=
  (4 / Zam (reg l)) * ∫ z in {z | ZaE l z}, Zaj f l z ∂marks
def ZaM : SP :=
  [((-1/2, -1/2), (true, 0)), ((1/2, -1/2), (false, 0)), ((1/2, 1/2), (true, 1)), ((-1/2, 1/2), (false, 1))]
def Zbp (K : Set Point) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Set.Ico 0 Real.pi /\ ∃ x ∈ K, normalCoord x q.1 = q.2}
def Zjq (l : SP) (x u k : Point) (a κ : Id) : Prop :=
  a.1 ≠ κ.1 /\ ∃ (T R : SP) (i : Id), (∀ e ∈ T, e.2 = a) /\ l ~r (x, a) :: T ++ (u, i) :: R ++ [(k, κ)]
def Zjc (l : SP) (x u k : Point) (a κ : Id) : Prop :=
  a.1 ≠ κ.1 /\ ∃ (T R : SP) (i : Id), (∀ e ∈ T, e.2 = a) /\ l ~r (x, κ) :: (k, i) :: R ++ (u, a) :: T
def cfg (ρ : ℝ) (l : SP) : Prop :=
  ∃ (x u k : Point) (a κ : Id),
    (Zjq l x u k a κ /\ ρ * Zam (reg l) ^ 2 <= Zac (Zaf u x) (Zaf k x)) \/
    (Zjc l x u k a κ /\ ρ * Zam (reg l) ^ 2 <= Zac (Zaf k x) (Zaf u x))

instance instMeasurableSpaceSP : MeasurableSpace SP :=
  MeasurableSpace.comap (fun l : SP => (⟨l.length, fun i => l.get i⟩ : Σ m : ℕ, Fin m -> Point × Id)) inferInstance
lemma Zhb {m : ℕ} (x : Fin m -> Point × Id) :
    (⟨(List.ofFn x).length, fun i => (List.ofFn x).get i⟩ : Σ m : ℕ, Fin m -> Point × Id) = ⟨m, x⟩ :=
  List.equivSigmaTuple.right_inv ⟨m, x⟩
lemma ZeY {β : Type*} [MeasurableSpace β] {f : SP -> β}
    (hf : ∀ m, Measurable (fun x : Fin m -> Point × Id => f (List.ofFn x))) : Measurable f := by
  have h1 : Measurable (fun s : Σ m : ℕ, Fin m -> Point × Id => f (List.ofFn s.2)) := by
    intro s hs
    exact MeasurableSpace.measurableSet_iInf.2 fun m => hf m hs
  have h2 : Measurable (fun l : SP =>
      (⟨l.length, fun i => l.get i⟩ : Σ m : ℕ, Fin m -> Point × Id)) := comap_measurable _
  have h3 := h1.comp h2
  have h4 : f = (fun s : Σ m : ℕ, Fin m -> Point × Id => f (List.ofFn s.2)) ∘ (fun l : SP =>
      (⟨l.length, fun i => l.get i⟩ : Σ m : ℕ, Fin m -> Point × Id)) := by
    funext l
    simp only [Function.comp, List.ofFn_get]
  rw [h4]; exact h3
lemma ZjM {γ : Type*} [MeasurableSpace γ] (m : ℕ) :
    Measurable (Sigma.mk (β := fun n => Fin n -> γ) m) := by
  intro t ht
  exact (MeasurableSpace.measurableSet_iInf.1 ht) m
lemma Zha (m : ℕ) : Measurable (fun x : Fin m -> Point × Id => (List.ofFn x : SP)) := by
  refine measurable_comap_iff.2 ?_
  have h : ((fun l : SP => (⟨l.length, fun i => l.get i⟩ : Σ m : ℕ, Fin m -> Point × Id)) ∘
      fun x : Fin m -> Point × Id => (List.ofFn x : SP)) = Sigma.mk (β := fun n => Fin n -> Point × Id) m := by
    funext x; exact Zhb x
  rw [h]; exact ZjM m
lemma Zjw : Measurable (fun l : SP => l.length) := by
  refine ZeY fun m => ?_
  simp only [List.length_ofFn]
  exact Yb
def Zcu (m : ℕ) (l : SP) : Fin m -> Point × Id := fun i => l.getD i ((0, 0), (false, 0))
lemma ZfJ (m : ℕ) : Measurable (Zcu m) := by
  refine measurable_pi_lambda _ fun i => ZeY fun k => ?_
  by_cases h : i.1 < k
  . have : (fun x : Fin k -> Point × Id => Zcu m (List.ofFn x) i) = fun x => x ⟨i.1, h⟩ := by
      funext x; simp [Zcu, List.getD, h]
    rw [this]; exact measurable_pi_apply _
  . have : (fun x : Fin k -> Point × Id => Zcu m (List.ofFn x) i) =
        fun _ => ((0, 0), (false, 0)) := by
      funext x; simp [Zcu, List.getD, h]
    rw [this]; exact Yb
lemma Zfx (l : SP) : List.ofFn (Zcu l.length l) = l := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [Zcu, List.getD, h2]
lemma Zdp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {g : SP × α -> β}
    (hg : ∀ m, Measurable (fun p : (Fin m -> Point × Id) × α => g (List.ofFn p.1, p.2))) :
    Measurable g := by
  have h1 : Measurable (fun q : ℕ × (SP × α) => g (List.ofFn (Zcu q.1 q.2.1), q.2.2)) :=
    measurable_from_prod_countable_right fun m =>
      (hg m).comp (((ZfJ m).comp measurable_fst).prodMk measurable_snd)
  have h2 := h1.comp ((Zjw.comp measurable_fst).prodMk (measurable_id (α := SP × α)))
  have h3 : g = (fun q : ℕ × (SP × α) => g (List.ofFn (Zcu q.1 q.2.1), q.2.2)) ∘
      fun p : SP × α => (p.1.length, p) := by
    funext p
    simp only [Function.comp, Zfx]
  rw [h3]; exact h2
lemma Zgm {X : Type*} [MeasurableSpace X] {f g : X -> SP} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => f a ++ g a) := by
  have h : Measurable (fun p : SP × SP => p.1 ++ p.2) := by
    refine Zdp fun m => ?_
    have h' : Measurable (fun p : SP × (Fin m -> Point × Id) => List.ofFn p.2 ++ p.1) := by
      refine Zdp fun n => ?_
      have : (fun p : (Fin n -> Point × Id) × (Fin m -> Point × Id) => List.ofFn p.2 ++ List.ofFn p.1) =
          fun p => List.ofFn (Fin.append p.2 p.1) := by
        funext p; rw [List.ofFn_fin_append]
      dsimp only
      rw [this]
      refine (Zha (m + n)).comp (measurable_pi_lambda _ fun i => ?_)
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      . simp only [Fin.append_left]
        exact (measurable_pi_apply i).comp measurable_snd
      . simp only [Fin.append_right]
        exact (measurable_pi_apply i).comp measurable_fst
    exact h'.comp measurable_swap
  exact h.comp (hf.prodMk hg)
lemma Zel {X : Type*} [MeasurableSpace X] {f : X -> Point × Id} (hf : Measurable f) :
    Measurable (fun a => ([f a] : SP)) := by
  have : (fun a => ([f a] : SP)) = fun a => List.ofFn (fun _ : Fin 1 => f a) := by
    funext a; simp
  rw [this]
  exact (Zha 1).comp (measurable_pi_lambda _ fun _ => hf)
lemma ZiQ {X : Type*} [MeasurableSpace X] {f g : X -> Point × Id} (hf : Measurable f)
    (hg : Measurable g) : Measurable (fun a => ([f a, g a] : SP)) :=
  Zgm (Zel hf) (Zel hg)
lemma Zi3 {X τ : Type*} [MeasurableSpace X] (L : List τ) (F : τ -> X -> SP)
    (hF : ∀ q, Measurable (F q)) : Measurable (fun a => L.flatMap (fun q => F q a)) := by
  induction L with
  | nil => simp only [List.flatMap_nil]; exact Yb
  | cons q L ih => simp only [List.flatMap_cons]; exact Zgm (hF q) ih
lemma Zh8 {X τ : Type*} [MeasurableSpace X] (L : List τ) (p : τ -> X -> Bool) (v : τ -> X -> Id)
    (hp : ∀ q, Measurable (p q)) (hv : ∀ q, Measurable (v q)) :
    Measurable (fun a => ((L.find? (fun q => p q a)).map (fun q => v q a)).getD (true, 0)) := by
  induction L with
  | nil => simp only [List.find?_nil, Option.map_none, Option.getD_none]; exact Yb
  | cons q L ih =>
    have : (fun a => (((q :: L).find? (fun q => p q a)).map (fun q => v q a)).getD (true, 0)) =
        fun a => if p q a = true then v q a else
          ((L.find? (fun q => p q a)).map (fun q => v q a)).getD (true, 0) := by
      funext a
      by_cases h : p q a = true <;> simp [h]
    rw [this]
    exact Measurable.ite (hp q (MeasurableSet.singleton true)) (hv q) ih
def J_L (m : ℕ) : List (Fin m × Fin m) := (List.finRange m).zip ((List.finRange m).rotate 1)
lemma Zfr {m : ℕ} (x : Fin m -> Point × Id) :
    Zav (List.ofFn x) = (J_L m).map (fun q => (x q.1, (x q.2).1)) := by
  unfold Zav J_L
  rw [List.ofFn_eq_map, List.map_map, <- List.map_rotate, List.zip_map]
  rfl
lemma ZiJ {m : ℕ} (x : Fin m -> Point × Id) :
    Zag (List.ofFn x) = List.ofFn (fun i => (x i).2) := by
  unfold Zag; rw [List.map_ofFn]; rfl
lemma Zik (m : ℕ) : Measurable (fun x : Fin m -> Point × Id => fun i => (x i).2) :=
  measurable_pi_lambda _ fun i => measurable_snd.comp (measurable_pi_apply i)
lemma Zdv {m : ℕ} (x : Fin m -> Point × Id) :
    Zah (List.ofFn x) = ⟨m, fun i => ((x i).1, (x i).2.1)⟩ :=
  congrArg (fun s : Σ m : ℕ, Fin m -> Point × Id =>
    (⟨s.1, fun i => ((s.2 i).1, (s.2 i).2.1)⟩ : ZcH)) (Zhb x)
lemma ZhP : Measurable Zah := by
  refine ZeY fun m => ?_
  simp only [Zdv]
  refine (ZjM m).comp (measurable_pi_lambda _ fun i => ?_)
  have h := measurable_pi_apply (X := fun _ : Fin m => Point × Id) i
  exact (measurable_fst.comp h).prodMk (measurable_fst.comp (measurable_snd.comp h))
theorem ZeA : Measurable (fun l : SP => Zbj (Zag l)) := by
  refine ZeY fun m => ?_
  simp only [ZiJ]
  exact (measurable_of_countable (fun w : Fin m -> Id => Zbj (List.ofFn w))).comp (Zik m)
theorem ZcP : MeasurableSet {p : SP × Draw | ZaE p.1 p.2} :=
  ZcR.preimage ((ZhP.comp measurable_fst).prodMk measurable_snd)
lemma ZhJ (h : Bool) (m : ℕ) (i : Fin m) :
    Measurable (fun p : (Fin m -> Point × Id) × Draw => Zaa h p.2 (p.1 i).1) := by
  unfold Zaa normalCoord
  have hx : Measurable (fun p : (Fin m -> Point × Id) × Draw => (p.1 i).1) :=
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
  have hz : Measurable (fun p : (Fin m -> Point × Id) × Draw => p.2.1) :=
    measurable_fst.comp measurable_snd
  exact measurable_const.mul ((((measurable_fst.comp hx).mul
    (Real.continuous_cos.measurable.comp (measurable_fst.comp hz))).add
    ((measurable_snd.comp hx).mul (Real.continuous_sin.measurable.comp (measurable_fst.comp hz)))).sub
    (measurable_snd.comp hz))
lemma ZjJ {X : Type*} [MeasurableSpace X] {u w : X -> Point} {fu fw : X -> ℝ} (hu : Measurable u)
    (hw : Measurable w) (hfu : Measurable fu) (hfw : Measurable fw) :
    Measurable (fun a => Zan (u a) (w a) (fu a) (fw a)) := by
  unfold Zan Zau Zai
  have ht := hfu.div (hfu.sub hfw)
  exact ((((Yb (a := (1 : ℝ))).sub ht).mul (measurable_fst.comp hu)).add
      (ht.mul (measurable_fst.comp hw))).prodMk
    ((((Yb (a := (1 : ℝ))).sub ht).mul (measurable_snd.comp hu)).add
      (ht.mul (measurable_snd.comp hw)))
lemma ZhM {X : Type*} [MeasurableSpace X] {p : X -> Prop} (hp : MeasurableSet {a | p a}) :
    Measurable (fun a => decide (p a)) := by
  have : (fun a => decide (p a)) = fun a => if p a then true else false := by
    funext a; by_cases h : p a <;> simp [h]
  rw [this]; exact Measurable.ite hp Yb Yb
lemma Zis (h : Bool) (m : ℕ) :
    Measurable (fun p : (Fin m -> Point × Id) × Draw => Zcm h p.2 (List.ofFn p.1)) := by
  have key : (fun p : (Fin m -> Point × Id) × Draw => Zcm h p.2 (List.ofFn p.1)) =
      fun p => (((J_L m).find? (fun q => decide (Zaa h p.2 (p.1 q.1).1 < 0) &&
    decide (0 < Zaa h p.2 (p.1 q.2).1))).map
        (fun q => (p.1 q.1).2)).getD (true, 0) := by
    funext p
    unfold Zcm
    rw [Zfr, List.find?_map, Option.map_map]
    rfl
  rw [key]
  refine Zh8 (J_L m) (fun q (p : (Fin m -> Point × Id) × Draw) => decide (Zaa h p.2 (p.1 q.1).1 < 0) &&
    decide (0 < Zaa h p.2 (p.1 q.2).1))
    (fun q p => (p.1 q.1).2) (fun q => ?_) (fun q => ?_)
  . exact (measurable_of_countable (fun b : Bool × Bool => b.1 && b.2)).comp
      ((ZhM (Yk (ZhJ h m q.1) Yb)).prodMk
        (ZhM (Yk Yb (ZhJ h m q.2))))
  . exact measurable_snd.comp ((measurable_pi_apply q.1).comp measurable_fst)
lemma ZiU (h : Bool) (m : ℕ) :
    Measurable (fun p : (Fin m -> Point × Id) × Draw => Ze3 h p.2 (List.ofFn p.1)) := by
  have key : (fun p : (Fin m -> Point × Id) × Draw => Ze3 h p.2 (List.ofFn p.1)) =
      fun p => (((J_L m).find? (fun q => decide (0 < Zaa h p.2 (p.1 q.1).1) &&
    decide (Zaa h p.2 (p.1 q.2).1 < 0))).map
        (fun q => (p.1 q.1).2)).getD (true, 0) := by
    funext p
    unfold Ze3
    rw [Zfr, List.find?_map, Option.map_map]
    rfl
  rw [key]
  refine Zh8 (J_L m) (fun q (p : (Fin m -> Point × Id) × Draw) => decide (0 < Zaa h p.2 (p.1 q.1).1) &&
    decide (Zaa h p.2 (p.1 q.2).1 < 0))
    (fun q p => (p.1 q.1).2) (fun q => ?_) (fun q => ?_)
  . exact (measurable_of_countable (fun b : Bool × Bool => b.1 && b.2)).comp
      ((ZhM (Yk Yb (ZhJ h m q.1))).prodMk
        (ZhM (Yk (ZhJ h m q.2) Yb)))
  . exact measurable_snd.comp ((measurable_pi_apply q.1).comp measurable_fst)
lemma ZgY {α β : Type*} (p : Prop) [Decidable p] (f : α -> β) (s t : List α) :
    (if p then s else t).map f = if p then s.map f else t.map f := by
  split_ifs <;> rfl
theorem Zdt (h : Bool) : Measurable (fun p : SP × Draw => cut h p.2 p.1) := by
  refine Zdp fun m => ?_
  dsimp only
  have ha := Zis h m
  have hb := ZiU h m
  have hc : Measurable (fun p : (Fin m -> Point × Id) × Draw => p.2.2) :=
    measurable_snd.comp measurable_snd
  have hk : Measurable (fun p : (Fin m -> Point × Id) × Draw => Zax (Zag (List.ofFn p.1))) := by
    simp only [ZiJ]
    exact (measurable_of_countable (fun w : Fin m -> Id => Zax (List.ofFn w))).comp
      ((Zik m).comp measurable_fst)
  have hκ : Measurable (fun p : (Fin m -> Point × Id) × Draw =>
      Zaw p.2.2 (Zcm h p.2 (List.ofFn p.1)) (Ze3 h p.2 (List.ofFn p.1))
        (Zax (Zag (List.ofFn p.1)))) :=
    (measurable_of_countable (fun q : Bool × Id × Id × ℕ => Zaw q.1 q.2.1 q.2.2.1 q.2.2.2)).comp
      (hc.prodMk (ha.prodMk (hb.prodMk hk)))
  have hrel : ∀ {f : (Fin m -> Point × Id) × Draw -> Id}, Measurable f ->
      Measurable (fun p : (Fin m -> Point × Id) × Draw =>
        ZaJ p.2.2 (Zcm h p.2 (List.ofFn p.1)) (Ze3 h p.2 (List.ofFn p.1)) (f p)) := fun hf =>
    (measurable_of_countable (fun q : Bool × Id × Id × Id => ZaJ q.1 q.2.1 q.2.2.1 q.2.2.2)).comp
      (hc.prodMk (ha.prodMk (hb.prodMk hf)))
  unfold cut
  simp only [Zfr, List.flatMap_map, List.map_flatMap]
  refine Zi3 (J_L m) (fun q p => List.map _ _) fun q => ?_
  have hu : Measurable (fun p : (Fin m -> Point × Id) × Draw => (p.1 q.1).1) :=
    measurable_fst.comp ((measurable_pi_apply q.1).comp measurable_fst)
  have hi : Measurable (fun p : (Fin m -> Point × Id) × Draw => (p.1 q.1).2) :=
    measurable_snd.comp ((measurable_pi_apply q.1).comp measurable_fst)
  have hw : Measurable (fun p : (Fin m -> Point × Id) × Draw => (p.1 q.2).1) :=
    measurable_fst.comp ((measurable_pi_apply q.2).comp measurable_fst)
  have hs := ZjJ hu hw (ZhJ h m q.1) (ZhJ h m q.2)
  simp only [Zda, ZgY, List.map_cons, List.map_nil]
  exact Measurable.ite (Yk (ZhJ h m q.1) Yb)
    (Measurable.ite (Yk (ZhJ h m q.2) Yb)
      (Zel (hu.prodMk (hrel hi))) (ZiQ (hu.prodMk (hrel hi)) (hs.prodMk (hrel hκ))))
    (Measurable.ite (Yk (ZhJ h m q.2) Yb)
      (Zel (hs.prodMk (hrel hi))) Yb)
lemma Zho {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [PseudoMetricSpace Y] [ProperSpace Y] [Inhabited Y] {C : Set (X × Y)} (hC : IsClosed C)
    {g : X × Y -> ℝ} (hg : Continuous g) (a : ℝ) :
    MeasurableSet {x | ∃ y, (x, y) ∈ C /\ a < g (x, y)} := by
  have h : {x | ∃ y, (x, y) ∈ C /\ a < g (x, y)} = ⋃ n : ℕ,
      Prod.fst '' {p : X × Metric.closedBall (default : Y) (n : ℝ) |
        (p.1, (p.2 : Y)) ∈ C /\ a + 1 / ((n : ℝ) + 1) <= g (p.1, (p.2 : Y))} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Prod.exists, exists_and_right,
      exists_eq_right]
    constructor
    . rintro ⟨y, hy, hl⟩
      obtain ⟨n1, h1⟩ := exists_nat_ge (dist y default)
      obtain ⟨n2, h2⟩ := exists_nat_one_div_lt (sub_pos.2 hl)
      refine ⟨max n1 n2, ⟨y, ?_⟩, hy, ?_⟩
      . rw [Metric.mem_closedBall]
        exact h1.trans (by exact_mod_cast le_max_left n1 n2)
      . have h3 : 1 / (((max n1 n2 : ℕ) : ℝ) + 1) <= 1 / ((n2 : ℝ) + 1) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have : (n2 : ℝ) <= ((max n1 n2 : ℕ) : ℝ) := by exact_mod_cast le_max_right n1 n2
          linarith
        dsimp only
        linarith
    . rintro ⟨n, y, hy, hl⟩
      refine ⟨y, hy, ?_⟩
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [h]
  refine MeasurableSet.iUnion fun n => IsClosed.measurableSet ?_
  have : CompactSpace (Metric.closedBall (default : Y) (n : ℝ)) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine isClosedMap_fst_of_compactSpace _ ?_
  have hc : Continuous (fun p : X × Metric.closedBall (default : Y) (n : ℝ) => (p.1, (p.2 : Y))) := by
    fun_prop
  exact (hC.preimage hc).inter (isClosed_le continuous_const (hg.comp hc))
lemma Zia {X : Type*} [MeasurableSpace X] (S : X -> Set ℝ)
    (h : ∀ a, MeasurableSet {x | ∃ s ∈ S x, a < s}) : Measurable (fun x => sSup (S x)) := by
  refine measurable_of_Ioi fun a => ?_
  have hne : MeasurableSet {x | (S x).Nonempty} := by
    have : {x | (S x).Nonempty} = ⋃ n : ℕ, {x | ∃ s ∈ S x, -(n : ℝ) < s} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      . rintro ⟨s, hs⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (-s)
        exact ⟨n, s, hs, by linarith⟩
      . rintro ⟨n, s, hs, _⟩
        exact ⟨s, hs⟩
    rw [this]; exact MeasurableSet.iUnion fun n => h _
  have hbd : MeasurableSet {x | BddAbove (S x)} := by
    have : {x | BddAbove (S x)} = ⋃ n : ℕ, {x | ∃ s ∈ S x, (n : ℝ) < s}ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_compl_iff, not_exists, not_and, not_lt]
      constructor
      . rintro ⟨b, hb⟩
        obtain ⟨n, hn⟩ := exists_nat_ge b
        exact ⟨n, fun s hs => (hb hs).trans hn⟩
      . rintro ⟨n, hn⟩
        exact ⟨n, fun s hs => hn s hs⟩
    rw [this]; exact MeasurableSet.iUnion fun n => (h _).compl
  have heq : (fun x => sSup (S x)) ⁻¹' Set.Ioi a =
      (({x | (S x).Nonempty} ∩ {x | BddAbove (S x)}) ∩ {x | ∃ s ∈ S x, a < s}) ∪
      (({x | (S x).Nonempty} ∩ {x | BddAbove (S x)})ᶜ ∩ {_x | a < 0}) := by
    ext x
    by_cases h1 : (S x).Nonempty
    . by_cases h2 : BddAbove (S x)
      . simp [h1, h2, lt_csSup_iff h2 h1]
      . simp [h1, h2]
    . have h3 : S x = ∅ := Set.not_nonempty_iff_eq_empty.1 h1
      simp [h3]
  rw [heq]
  exact ((hne.inter hbd).inter (h a)).union ((hne.inter hbd).compl.inter (MeasurableSet.const _))
lemma Zh2 {X : Type*} [MeasurableSpace X] (S : X -> Set ℝ)
    (h : ∀ a, MeasurableSet {x | ∃ s ∈ S x, s < a}) : Measurable (fun x => sInf (S x)) := by
  simp only [Real.sInf_def]
  refine (Zia (fun x => -S x) fun a => ?_).neg
  have : {x | ∃ s ∈ -S x, a < s} = {x | ∃ s ∈ S x, s < -a} := by
    ext x
    constructor
    . rintro ⟨s, hs, hl⟩
      exact ⟨-s, hs, by linarith⟩
    . rintro ⟨s, hs, hl⟩
      exact ⟨-s, by simpa using hs, by linarith⟩
  rw [this]; exact h _
lemma ZjF {m : ℕ} (x : Fin m -> Point × Id) : reg (List.ofFn x) =
    {y | ∀ i : Fin m, 0 <= Zac (Zaf (x (Zal m i)).1 (x i).1) (Zaf y (x i).1)} := by
  unfold reg; rw [Zdv]; rfl
lemma Zef (m : ℕ) : IsClosed {p : ((Fin m -> Point × Id) × ℝ) × Point |
    p.2 ∈ reg (List.ofFn p.1.1)} := by
  have h : {p : ((Fin m -> Point × Id) × ℝ) × Point | p.2 ∈ reg (List.ofFn p.1.1)} =
      ⋂ i : Fin m, {p : ((Fin m -> Point × Id) × ℝ) × Point | 0 <= Zac
        (Zaf (p.1.1 (Zal m i)).1 (p.1.1 i).1) (Zaf p.2 (p.1.1 i).1)} := by
    ext p; simp [ZjF]
  rw [h]
  refine isClosed_iInter fun i => isClosed_le continuous_const ?_
  unfold Zac Zaf
  fun_prop
lemma ZjE (m : ℕ) : Measurable (fun p : (Fin m -> Point × Id) × ℝ =>
    wid (reg (List.ofFn p.1)) p.2) := by
  have hc : Continuous (fun p : ((Fin m -> Point × Id) × ℝ) × Point => normalCoord p.2 p.1.2) := by
    unfold normalCoord; fun_prop
  unfold wid
  refine (Zia _ fun a => ?_).sub (Zh2 _ fun a => ?_)
  . have := Zho (Zef m) hc a
    simpa only [Set.exists_mem_image, Set.mem_ofPred_eq] using this
  . have := Zho (Zef m) hc.neg (-a)
    simpa only [Set.exists_mem_image, Set.mem_ofPred_eq, Pi.neg_apply, neg_lt_neg_iff] using this
theorem ZcQ : Measurable (fun l : SP => Zam (reg l)) := by
  refine ZeY fun m => ?_
  unfold Zam
  simp only [intervalIntegral.integral_of_le Real.pi_pos.le]
  exact (ZjE m).stronglyMeasurable.integral_prod_right'.measurable
lemma Ziw (m : ℕ) (i j : Id) : Measurable (fun x : Fin m -> Point × Id =>
    ZbS (Zaz (List.ofFn x) i) (Zaz (List.ofFn x) j)) := by
  unfold ZbS
  refine Zh2 _ fun a => ?_
  let f : (Fin m × Fin m) -> (Fin m -> Point × Id) -> ℝ -> Point := fun q x t =>
    Zau (Zai (1 - t) (x q.1).1) (Zai t (x q.2).1)
  have heq : {x : Fin m -> Point × Id | ∃ s ∈ {d | ∃ y ∈ Zaz (List.ofFn x) i,
      ∃ y' ∈ Zaz (List.ofFn x) j, d = Zao y y'}, s < a} =
      ⋃ q : Fin m × Fin m, ⋃ q' : Fin m × Fin m, ({_x | q ∈ J_L m /\ q' ∈ J_L m} ∩
        ({x | (x q.1).2 = i} ∩ {x | (x q'.1).2 = j})) ∩
        {x | ∃ t : ℝ × ℝ, (x, t) ∈ {p : (Fin m -> Point × Id) × (ℝ × ℝ) |
          p.2 ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1} /\
          -a < (fun p : (Fin m -> Point × Id) × (ℝ × ℝ) =>
            -Zao (f q p.1 p.2.1) (f q' p.1 p.2.2)) (x, t)} := by
    ext x
    simp only [Zaz, Za6, Zfr, List.mem_map, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_prod, neg_lt_neg_iff, f]
    constructor
    . rintro ⟨s, ⟨y, ⟨e, ⟨q, hq, rfl⟩, h1, t, ht, rfl⟩, y', ⟨e', ⟨q', hq', rfl⟩, h1', t', ht', rfl⟩, rfl⟩, hs⟩
      exact ⟨q, q', ⟨⟨hq, hq'⟩, h1, h1'⟩, (t, t'), ⟨ht, ht'⟩, hs⟩
    . rintro ⟨q, q', ⟨⟨hq, hq'⟩, h1, h1'⟩, t, ⟨ht, ht'⟩, hs⟩
      exact ⟨_, ⟨_, ⟨_, ⟨q, hq, rfl⟩, h1, t.1, ht, rfl⟩, _, ⟨_, ⟨q', hq', rfl⟩, h1', t.2, ht', rfl⟩, rfl⟩, hs⟩
  rw [heq]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun q' => ?_
  have hid : ∀ (k : Fin m) (i : Id), MeasurableSet {x : Fin m -> Point × Id | (x k).2 = i} := fun k i =>
    (measurable_snd.comp (measurable_pi_apply k)) (MeasurableSet.singleton i)
  refine ((MeasurableSet.const _).inter ((hid _ _).inter (hid _ _))).inter ?_
  refine Zho (g := fun p : (Fin m -> Point × Id) × (ℝ × ℝ) =>
    -Zao (f q p.1 p.2.1) (f q' p.1 p.2.2)) ?_ ?_ _
  . exact (isClosed_Icc.prod isClosed_Icc).preimage continuous_snd
  . simp only [f]
    unfold Zao Zau Zai
    fun_prop
theorem Zd5 : Measurable Vf := by
  refine ZeY fun m => ?_
  have hs : Measurable (fun x : Fin m -> Point × Id => Zam (reg (List.ofFn x))) :=
    ZcQ.comp (Zha m)
  have h1 : Measurable (fun p : (Fin m -> Id) × (Fin m -> Point × Id) =>
      ∑ i ∈ (List.ofFn p.1).toFinset, ∑ j ∈ (List.ofFn p.1).toFinset,
        if i ≠ j /\ i.1 = j.1 then Real.sqrt (Zam (reg (List.ofFn p.2)) /
          ZbS (Zaz (List.ofFn p.2) i) (Zaz (List.ofFn p.2) j)) else 0) := by
    refine measurable_from_prod_countable_right fun w => ?_
    dsimp only
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    by_cases hij : i ≠ j /\ i.1 = j.1
    . simp only [if_pos hij]
      exact Real.continuous_sqrt.measurable.comp (hs.div (Ziw m i j))
    . simp only [if_neg hij]
      exact Yb
  have h2 := h1.comp ((Zik m).prodMk measurable_id)
  have h3 : (fun x : Fin m -> Point × Id => Vf (List.ofFn x)) = (fun p : (Fin m -> Id) × (Fin m -> Point × Id) =>
      ∑ i ∈ (List.ofFn p.1).toFinset, ∑ j ∈ (List.ofFn p.1).toFinset,
        if i ≠ j /\ i.1 = j.1 then Real.sqrt (Zam (reg (List.ofFn p.2)) /
          ZbS (Zaz (List.ofFn p.2) i) (Zaz (List.ofFn p.2) j)) else 0) ∘
      fun x => ((fun i => (x i).2), id x) := by
    funext x
    unfold Vf
    rw [ZiJ]
    rfl
  rw [h3]; exact h2
lemma ZbH (θ : ℝ) : Continuous (fun x : Point => normalCoord x θ) := by
  unfold normalCoord; fun_prop
lemma Zbf {K : Set Point} (hK : IsCompact K) : Continuous (wid K) := by
  have h : Continuous ↿(fun (θ : ℝ) (x : Point) => normalCoord x θ) := by
    show Continuous (fun p : ℝ × Point => normalCoord p.2 p.1)
    unfold normalCoord; fun_prop
  exact (hK.continuous_sSup h).sub (hK.continuous_sInf h)
lemma Zcs {K : Set Point} (hK : IsCompact K) {x : Point} (hx : x ∈ K) (θ : ℝ) :
    sInf ((fun x => normalCoord x θ) '' K) <= normalCoord x θ :=
  csInf_le (hK.image (ZbH θ)).bddBelow ⟨x, hx, rfl⟩
lemma ZcF {K : Set Point} (hK : IsCompact K) {x : Point} (hx : x ∈ K) (θ : ℝ) :
    normalCoord x θ <= sSup ((fun x => normalCoord x θ) '' K) :=
  le_csSup (hK.image (ZbH θ)).bddAbove ⟨x, hx, rfl⟩
lemma ZaX {K : Set Point} (hK : IsCompact K) {p q : Point} (hp : p ∈ K) (hq : q ∈ K) (θ : ℝ) :
    normalCoord p θ - normalCoord q θ <= wid K θ := by
  have h1 := ZcF hK hp θ
  have h2 := Zcs hK hq θ
  unfold wid; linarith
lemma Zcr {K : Set Point} (hK : IsCompact K) {θ r : ℝ} (hr : 0 <= r)
    (h : ∀ p ∈ K, ∀ q ∈ K, normalCoord p θ - normalCoord q θ <= r) : wid K θ <= r := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  . simpa [wid] using hr
  . obtain ⟨p, hp, hp'⟩ := hK.exists_sSup_image_eq hne (ZbH θ).continuousOn
    obtain ⟨q, hq, hq'⟩ := hK.exists_sInf_image_eq hne (ZbH θ).continuousOn
    unfold wid
    rw [hp', hq']
    exact h p hp q hq
lemma ZaC {K : Set Point} (hK : IsCompact K) (θ : ℝ) : 0 <= wid K θ := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  . simp [wid]
  . simpa using ZaX hK hp hp θ
lemma ZeN {A K : Set Point} (hA : IsCompact A) (hK : IsCompact K) (h : A ⊆ K) (θ : ℝ) :
    wid A θ <= wid K θ :=
  Zcr hA (ZaC hK θ) fun _ hp _ hq => ZaX hK (h hp) (h hq) θ
lemma Zbg {K : Set Point} (hK : IsCompact K) : 0 <= Zam K :=
  intervalIntegral.integral_nonneg Real.pi_pos.le fun θ _ => ZaC hK θ
lemma Zdm {A K : Set Point} (hA : IsCompact A) (hK : IsCompact K) (h : A ⊆ K) :
    Zam A <= Zam K :=
  intervalIntegral.integral_mono_on Real.pi_pos.le ((Zbf hA).intervalIntegrable _ _)
    ((Zbf hK).intervalIntegrable _ _) fun θ _ => ZeN hA hK h θ
lemma Zd1 {f g : ℝ -> ℝ} {a b : ℝ} (hab : a <= b) (hg : IntervalIntegrable g volume a b)
    (hg0 : ∀ t ∈ Set.Icc a b, 0 <= g t) (h : ∀ t ∈ Set.Icc a b, f t <= g t) :
    ∫ t in a..b, f t <= ∫ t in a..b, g t := by
  by_cases hf : IntervalIntegrable f volume a b
  . exact intervalIntegral.integral_mono_on hab hf hg h
  . rw [intervalIntegral.integral_undef hf]
    exact intervalIntegral.integral_nonneg hab hg0
lemma Zio {h : ℝ -> ℝ} {a b u v δ : ℝ} (hau : a <= u) (huv : u <= v) (hvb : v <= b)
    (hh : IntervalIntegrable h volume a b) (h0 : ∀ t ∈ Set.Icc a b, 0 <= h t)
    (hδ : ∀ t ∈ Set.Icc u v, δ <= h t) : δ * (v - u) <= ∫ t in a..b, h t := by
  have hab : a <= b := hau.trans (huv.trans hvb)
  have h1 : ∫ t in u..v, h t <= ∫ t in a..b, h t := by
    refine intervalIntegral.integral_mono_interval hau huv hvb ?_ hh
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact h0 t (Set.Ioc_subset_Icc_self ht)
  have hh' : IntervalIntegrable h volume u v := by
    refine hh.mono_set ?_
    rw [Set.uIcc_of_le huv, Set.uIcc_of_le hab]
    exact Set.Icc_subset_Icc hau hvb
  have h2 : ∫ _ in u..v, δ <= ∫ t in u..v, h t :=
    intervalIntegral.integral_mono_on huv intervalIntegrable_const hh' hδ
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  linarith
lemma Zh4 {f g : ℝ -> ℝ} {a b u v δ : ℝ} (hau : a <= u) (huv : u <= v) (hvb : v <= b)
    (hg : Continuous g) (hg0 : ∀ t, 0 <= g t) (h : ∀ t ∈ Set.Icc a b, f t <= g t)
    (hδ : ∀ t ∈ Set.Icc u v, f t <= g t - δ) (hδg : ∀ t ∈ Set.Icc u v, δ <= g t) :
    ∫ t in a..b, f t <= (∫ t in a..b, g t) - δ * (v - u) := by
  have hgi := hg.intervalIntegrable (μ := volume) a b
  by_cases hf : IntervalIntegrable f volume a b
  . have := Zio (h := fun t => g t - f t) (δ := δ) hau huv hvb (hgi.sub hf)
      (fun t ht => by linarith [h t ht]) (fun t ht => by linarith [hδ t ht])
    rw [intervalIntegral.integral_sub hgi hf] at this
    linarith
  . rw [intervalIntegral.integral_undef hf]
    linarith [Zio hau huv hvb hgi (fun t _ => hg0 t) hδg]
lemma ZeP (u : ℝ) : (Real.sqrt u)⁻¹ = u ^ (-(1 / 2) : ℝ) := by
  rcases le_or_gt 0 u with h | h
  . rw [Real.rpow_neg h, Real.sqrt_eq_rpow]
  . rw [Real.sqrt_eq_zero_of_nonpos h.le, Real.rpow_def_of_neg h,
      show (-(1 / 2) : ℝ) * Real.pi = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
    simp
lemma ZjL (a b : ℝ) : IntervalIntegrable (fun u => (Real.sqrt u)⁻¹) volume a b := by
  simp_rw [ZeP]
  exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
lemma ZfG (a b : ℝ) : ∫ u in a..b, (Real.sqrt u)⁻¹ = 2 * (Real.sqrt b - Real.sqrt a) := by
  simp_rw [ZeP]
  rw [integral_rpow (Or.inl (by norm_num)), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num]
  ring
lemma ZfZ (u : ℝ) : (Real.sqrt |u|)⁻¹ = (Real.sqrt u)⁻¹ + (Real.sqrt (-u))⁻¹ := by
  rcases le_total 0 u with h | h
  . rw [abs_of_nonneg h, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.2 h)]; simp
  . rw [abs_of_nonpos h, Real.sqrt_eq_zero_of_nonpos h]; simp
lemma ZeX {x y : ℝ} (h : y <= x) : Real.sqrt x - Real.sqrt y <= Real.sqrt (x - y) := by
  have h1 : Real.sqrt x <= Real.sqrt y + Real.sqrt (x - y) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h2 := Real.sq_sqrt (sub_nonneg.2 h)
    have h3 : y <= Real.sqrt y ^ 2 := by
      rcases le_total 0 y with h | h
      . rw [Real.sq_sqrt h]
      . exact h.trans (sq_nonneg _)
    nlinarith [mul_nonneg (Real.sqrt_nonneg y) (Real.sqrt_nonneg (x - y))]
  linarith
lemma Zej {L : ℝ} (hL : 0 <= L) (n : ℝ) {a b : ℝ} (hab : a <= b) :
    ∫ t in a..b, Real.sqrt (L / |n - t|) <= 2 * (L + (b - a)) := by
  have h1 : ∀ t, Real.sqrt (L / |n - t|) = Real.sqrt L * (Real.sqrt |n - t|)⁻¹ := fun t => by
    rw [Real.sqrt_div hL, div_eq_mul_inv]
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun u => (Real.sqrt |u|)⁻¹) n]
  simp_rw [ZfZ]
  have h2 : IntervalIntegrable (fun u => (Real.sqrt (-u))⁻¹) volume (n - b) (n - a) := by
    have := (ZjL (-(n - b)) (-(n - a))).comp_sub_left 0
    simpa using this
  rw [intervalIntegral.integral_add (ZjL _ _) h2,
    intervalIntegral.integral_comp_neg (fun u => (Real.sqrt u)⁻¹), ZfG, ZfG]
  have h3 := ZeX (show n - b <= n - a by linarith)
  have h4 := ZeX (show -(n - a) <= -(n - b) by linarith)
  rw [show n - a - (n - b) = b - a by ring] at h3
  rw [show -(n - b) - -(n - a) = b - a by ring] at h4
  have h5 := Real.sq_sqrt hL
  have h6 := Real.sq_sqrt (sub_nonneg.2 hab)
  have h7 := Real.sqrt_nonneg L
  calc _ <= Real.sqrt L * (4 * Real.sqrt (b - a)) := by
        refine Ya ?_ h7
        linarith
    _ <= _ := by nlinarith [sq_nonneg (Real.sqrt L - Real.sqrt (b - a))]
theorem ZeL (K : Set Point) (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty) (v : Point) :
    ∫ θ in (0 : ℝ)..Real.pi, ∫ t in (sInf ((fun x => normalCoord x θ) '' K))..(sSup ((fun x => normalCoord x θ) '' K)),
      Real.sqrt (Zam K / |normalCoord v θ - t|) <= 20 * Zam K := by
  have hL := Zbg hK
  have hw := Zbf hK
  have h1 := Zd1 (f := fun θ => ∫ t in (sInf ((fun x => normalCoord x θ) '' K))..(sSup ((fun x => normalCoord x θ) '' K)),
      Real.sqrt (Zam K / |normalCoord v θ - t|)) (g := fun θ => 2 * (Zam K + wid K θ)) Real.pi_pos.le
      ((by fun_prop : Continuous fun θ => 2 * (Zam K + wid K θ)).intervalIntegrable _ _)
      (fun θ _ => by have := ZaC hK θ; positivity)
      (fun θ _ => Zej hL _ (sub_nonneg.1 (ZaC hK θ)))
  refine h1.trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
    (hw.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul]
  change 2 * ((Real.pi - 0) * Zam K + Zam K) <= _
  nlinarith [Real.pi_le_four]
lemma Zhw {K : Set Point} (hK : IsCompact K) {p q : Point} (hp : p ∈ K) (hq : q ∈ K) :
    |p.1 - q.1| <= wid K 0 /\ |p.2 - q.2| <= wid K (Real.pi / 2) := by
  have h1 := ZaX hK hp hq 0
  have h2 := ZaX hK hq hp 0
  have h3 := ZaX hK hp hq (Real.pi / 2)
  have h4 := ZaX hK hq hp (Real.pi / 2)
  simp only [normalCoord, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
    mul_one, mul_zero, add_zero, zero_add] at h1 h2 h3 h4
  exact ⟨abs_le.2 ⟨by linarith, h1⟩, abs_le.2 ⟨by linarith, h3⟩⟩
lemma Ziu {A K : Set Point} (hA : IsCompact A) (hK : IsCompact K) (h : A ⊆ K) (θ θ' : ℝ) :
    wid A θ <= wid A θ' + |θ - θ'| * (wid K 0 + wid K (Real.pi / 2)) := by
  have w0 := ZaC hK 0
  have w1 := ZaC hK (Real.pi / 2)
  refine Zcr hA (by have := ZaC hA θ'; positivity) fun p hp q hq => ?_
  have h1 := ZaX hA hp hq θ'
  obtain ⟨h2, h3⟩ := Zhw hK (h hp) (h hq)
  have hc : |Real.cos θ - Real.cos θ'| <= |θ - θ'| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul θ θ'
  have hs : |Real.sin θ - Real.sin θ'| <= |θ - θ'| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul θ θ'
  have h4 : (p.1 - q.1) * (Real.cos θ - Real.cos θ') <= wid K 0 * |θ - θ'| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul h2 hc (abs_nonneg _) w0)
  have h5 : (p.2 - q.2) * (Real.sin θ - Real.sin θ') <= wid K (Real.pi / 2) * |θ - θ'| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul h3 hs (abs_nonneg _) w1)
  unfold normalCoord at *
  linarith
lemma ZfL {K : Set Point} (hK : IsCompact K) :
    Zam K <= 4 * (wid K 0 + wid K (Real.pi / 2)) := by
  have w0 := ZaC hK 0
  have w1 := ZaC hK (Real.pi / 2)
  have h : ∀ θ ∈ Set.Icc 0 Real.pi, wid K θ <= wid K 0 + wid K (Real.pi / 2) := fun θ _ => by
    refine Zcr hK (by positivity) fun p hp q hq => ?_
    obtain ⟨h2, h3⟩ := Zhw hK hp hq
    have h4 : (p.1 - q.1) * Real.cos θ <= wid K 0 * 1 :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul h2 (Real.abs_cos_le_one θ) (abs_nonneg _) w0)
    have h5 : (p.2 - q.2) * Real.sin θ <= wid K (Real.pi / 2) * 1 :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul h3 (Real.abs_sin_le_one θ) (abs_nonneg _) w1)
    unfold normalCoord
    linarith
  have h1 := intervalIntegral.integral_mono_on Real.pi_pos.le
    ((Zbf hK).intervalIntegrable (μ := volume) _ _) intervalIntegrable_const h
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  change Zam K <= _ at h1
  nlinarith [Real.pi_le_four]
lemma ZeR {A K : Set Point} (hA : IsCompact A) (hK : IsCompact K) (h : A ⊆ K) {θ S : ℝ}
    (hS : wid K 0 + wid K (Real.pi / 2) = S) (h0 : 0 <= θ) (h1 : θ + 1 / 64 <= Real.pi)
    (hw : wid A θ <= wid K θ - 3 * S / 32) : Zam A <= Zam K - S / 1024 := by
  have hS0 : 0 <= S := hS ▸ add_nonneg (ZaC hK _) (ZaC hK _)
  have iA := (Zbf hA).intervalIntegrable (μ := volume) 0 Real.pi
  have iK := (Zbf hK).intervalIntegrable (μ := volume) 0 Real.pi
  have := Zio (h := fun x => wid K x - wid A x) (δ := S / 16) h0 (by linarith) h1 (iK.sub iA)
    (fun x _ => sub_nonneg.2 (ZeN hA hK h x)) (fun x hx => by
      have e1 := Ziu hA hK h x θ
      have e2 := Ziu hK hK subset_rfl θ x
      rw [hS] at e1 e2
      have e3 : |x - θ| <= 1 / 64 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have e4 : |x - θ| * S <= 1 / 64 * S := Yd e3 hS0
      rw [abs_sub_comm θ x] at e2
      linarith)
  rw [intervalIntegral.integral_sub iK iA] at this
  change _ <= Zam K - Zam A at this
  linarith
theorem ZfW : ∃ c : ℝ, 0 < c /\ c < 1 /\ ∀ K : Set Point, IsCompact K -> Convex ℝ K -> (interior K).Nonempty ->
    ∫ θ in (0 : ℝ)..Real.pi, ∫ t in (sInf ((fun x => normalCoord x θ) '' K))..(sSup ((fun x => normalCoord x θ) '' K)),
      Real.sqrt (max (Zam (K ∩ {x | normalCoord x θ <= t})) (Zam (K ∩ {x | t <= normalCoord x θ})) / Zam K)
      <= (1 - c) * Zam K := by
  refine ⟨1 / 4194304, by norm_num, by norm_num, fun K hK _ _ => ?_⟩
  have hL := Zbg hK
  have w0 := ZaC hK 0
  have w1 := ZaC hK (Real.pi / 2)
  have hLS := ZfL hK
  obtain ⟨S, hS⟩ : ∃ S, wid K 0 + wid K (Real.pi / 2) = S := ⟨_, rfl⟩
  have hS0 : 0 <= S := by linarith
  rw [hS] at hLS
  have cA : ∀ θ t, IsCompact (K ∩ {x | normalCoord x θ <= t}) := fun θ t =>
    hK.inter_right (isClosed_le (ZbH θ) continuous_const)
  have cB : ∀ θ t, IsCompact (K ∩ {x | t <= normalCoord x θ}) := fun θ t =>
    hK.inter_right (isClosed_le continuous_const (ZbH θ))
  have hF1 : ∀ θ t, Real.sqrt (max (Zam (K ∩ {x | normalCoord x θ <= t}))
      (Zam (K ∩ {x | t <= normalCoord x θ})) / Zam K) <= 1 := fun θ t =>
    Real.sqrt_le_one.2 (div_le_one_of_le₀ (max_le (Zdm (cA θ t) hK Set.inter_subset_left)
      (Zdm (cB θ t) hK Set.inter_subset_left)) hL)
  obtain ⟨θ₀, h0, h0', hθ₀⟩ : ∃ θ₀, 0 <= θ₀ /\ θ₀ <= Real.pi / 2 /\ S / 2 <= wid K θ₀ := by
    rcases le_total (wid K 0) (wid K (Real.pi / 2)) with h | h
    . exact ⟨Real.pi / 2, by positivity, le_rfl, by linarith⟩
    . exact ⟨0, le_rfl, by positivity, by linarith⟩
  have hpi := Real.pi_gt_three
  have hwin : ∀ θ ∈ Set.Icc θ₀ (θ₀ + 1 / 8), 3 * S / 8 <= wid K θ := fun θ hθ => by
    have e1 := Ziu hK hK subset_rfl θ₀ θ
    rw [hS] at e1
    have e3 : |θ₀ - θ| <= 1 / 8 := abs_le.2 ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have e4 : |θ₀ - θ| * S <= 1 / 8 * S := Yd e3 hS0
    linarith
  have key := Zh4 (f := fun θ => ∫ t in (sInf ((fun x => normalCoord x θ) '' K))..(sSup ((fun x => normalCoord x θ) '' K)),
      Real.sqrt (max (Zam (K ∩ {x | normalCoord x θ <= t})) (Zam (K ∩ {x | t <= normalCoord x θ})) / Zam K))
    (g := wid K) (a := 0) (b := Real.pi) (u := θ₀) (v := θ₀ + 1 / 8) (δ := 3 * S / 131072)
    h0 (by linarith) (by linarith) (Zbf hK) (ZaC hK)
    (fun θ _ => by
      have h := Zd1 (sub_nonneg.1 (ZaC hK θ)) (intervalIntegrable_const (c := (1 : ℝ)))
        (fun _ _ => zero_le_one) (fun t _ => hF1 θ t)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
      exact h)
    (fun θ hθ => by
      have hw := hwin θ hθ
      have hwd : wid K θ = sSup ((fun x => normalCoord x θ) '' K) - sInf ((fun x => normalCoord x θ) '' K) := rfl
      have hin := fun (x : Point) (hx : x ∈ K) => Zcs hK hx θ
      have hsu := fun (x : Point) (hx : x ∈ K) => ZcF hK hx θ
      generalize sSup ((fun x => normalCoord x θ) '' K) = b at *
      generalize sInf ((fun x => normalCoord x θ) '' K) = a at *
      have h := Zh4 (f := fun t => Real.sqrt (max (Zam (K ∩ {x | normalCoord x θ <= t}))
          (Zam (K ∩ {x | t <= normalCoord x θ})) / Zam K)) (g := fun _ => 1) (a := a) (b := b)
        (u := a + wid K θ / 4) (v := b - wid K θ / 4) (δ := 1 / 8192)
        (by linarith) (by linarith) (by linarith) continuous_const (fun _ => zero_le_one)
        (fun t _ => hF1 θ t)
        (fun t ht => by
          have eA := ZeR (cA θ t) hK Set.inter_subset_left hS (θ := θ) (by linarith [hθ.1])
            (by linarith [hθ.2]) (by
              refine Zcr (cA θ t) (by linarith) fun p hp q hq => ?_
              have := hin q hq.1
              have : normalCoord p θ <= t := hp.2
              linarith [ht.2])
          have eB := ZeR (cB θ t) hK Set.inter_subset_left hS (θ := θ) (by linarith [hθ.1])
            (by linarith [hθ.2]) (by
              refine Zcr (cB θ t) (by linarith) fun p hp q hq => ?_
              have := hsu p hp.1
              have : t <= normalCoord q θ := hq.2
              linarith [ht.1])
          refine Real.sqrt_le_iff.2 ⟨by norm_num, div_le_of_le_mul₀ hL (by positivity) (max_le ?_ ?_)⟩
          . linarith
          . linarith)
        (fun _ _ => by norm_num)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
      linarith)
    (fun θ hθ => by linarith [hwin θ hθ])
  refine key.trans ?_
  change Zam K - _ <= _
  linarith
def Za0 (a b c : Point) : ℝ := Zac (Zaf b a) (Zaf c a)
lemma Zc2 (a b c : Point) : Za0 b c a = Za0 a b c := by
  unfold Za0 Zac Zaf; ring
def D_T : List Point -> Prop
  | [] => True
  | a :: L => L.Pairwise (fun b c => 0 < Za0 a b c) /\ D_T L
lemma Zfq (L : List Point) : D_T L ↔ ∀ i j k : ℕ, i < j -> j < k -> k < L.length ->
    0 < Za0 (L.getD i 0) (L.getD j 0) (L.getD k 0) := by
  induction L with
  | nil => simp [D_T]
  | cons a L ih =>
    rw [D_T, List.pairwise_iff_getElem, ih]
    constructor
    . rintro ⟨h1, h2⟩ i j k hij hjk hk
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [List.length_cons] at hk
      cases i with
      | zero =>
        have := h1 j' k' (by omega) (by omega) (by omega)
        rw [List.getD_cons_zero, List.getD_cons_succ, List.getD_cons_succ,
          List.getD_eq_getElem _ _ (show j' < L.length by omega),
          List.getD_eq_getElem _ _ (show k' < L.length by omega)]
        exact this
      | succ i => simpa using h2 i j' k' (by omega) (by omega) (by omega)
    . intro h
      refine ⟨fun i j hi hj hij => ?_, fun i j k hij hjk hk => ?_⟩
      . have := h 0 (i+1) (j+1) (by omega) (by omega) (by simpa using hj)
        rw [List.getD_cons_zero, List.getD_cons_succ, List.getD_cons_succ,
          List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at this
        exact this
      . simpa using h (i+1) (j+1) (k+1) (by omega) (by omega) (by simpa using hk)
lemma ZaL {M L : List Point} (h : M.Sublist L) : D_T L -> D_T M := by
  induction h with
  | slnil => exact id
  | cons a h ih => exact fun hL => ih hL.2
  | cons_cons a h ih => exact fun hL => ⟨hL.1.sublist h, ih hL.2⟩
lemma Zh1 (L : List Point) (a : Point) :
    D_T (L ++ [a]) ↔ D_T L /\ L.Pairwise (fun b c => 0 < Za0 b c a) := by
  induction L with
  | nil => simp [D_T]
  | cons x L ih =>
    simp only [Yl, D_T, ih, List.pairwise_append, List.pairwise_cons]
    simp
    tauto
lemma ZhQ (L : List Point) (a : Point) : D_T (L ++ [a]) ↔ D_T (a :: L) := by
  rw [Zh1, D_T]
  simp only [Zc2]
  tauto
lemma ZgE (n : ℕ) : ∀ L : List Point, D_T L -> D_T (L.rotate n) := by
  induction n with
  | zero => intro L h; simpa using h
  | succ n ih =>
    intro L h
    cases L with
    | nil => simpa using h
    | cons a L => rw [List.rotate_cons_succ]; exact ih _ ((ZhQ L a).2 h)
lemma ZbY {L M : List Point} (h : L ~r M) (hL : D_T L) : D_T M := by
  obtain ⟨n, rfl⟩ := h; exact ZgE n L hL
lemma ZaK (l : SP) : Zae (Zah l) ↔
    3 <= l.length /\ (∀ x ∈ l, ZaZ x.1) /\ D_T (l.map Prod.fst) := by
  have hv : ∀ i : Fin l.length, (l.map Prod.fst).getD i.1 0 = (l.get i).1 := by
    intro i; simp
  unfold Zae
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  . constructor
    . intro h x hx
      obtain ⟨i, rfl⟩ := List.get_of_mem hx
      exact h i
    . intro h i; exact h _ (List.get_mem _ _)
  . rw [Zfq]
    constructor
    . intro h i j k hij hjk hk
      have hk' : k < l.length := by simpa using hk
      have := h ⟨i, show i < l.length by omega⟩ ⟨j, show j < l.length by omega⟩ ⟨k, hk'⟩
        (Or.inl ⟨hij, hjk⟩)
      rw [hv ⟨i, by omega⟩, hv ⟨j, by omega⟩, hv ⟨k, hk'⟩]
      exact this
    . intro h i j k hc
      have key : ∀ i j k : Fin l.length, i.1 < j.1 -> j.1 < k.1 ->
          0 < Za0 (l.get i).1 (l.get j).1 (l.get k).1 := by
        intro i j k hij hjk
        have := h i.1 j.1 k.1 hij hjk (by simp)
        rwa [hv, hv, hv] at this
      change 0 < Za0 (l.get i).1 (l.get j).1 (l.get k).1
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      . exact key i j k h1 h2
      . rw [<- Zc2]; exact key j k i h1 h2
      . rw [<- Zc2, <- Zc2]; exact key k i j h1 h2
lemma Za5 {l l' : SP} (h : l ~r l') (hl : Zae (Zah l)) :
    Zae (Zah l') := by
  rw [ZaK] at hl ⊢
  exact ⟨by rw [<- h.perm.length_eq]; exact hl.1, fun x hx => hl.2.1 x (h.perm.mem_iff.2 hx),
    ZbY (h.map _) hl.2.2⟩
lemma Zbv (l : SP) (e : (Point × Id) × Point) :
    e ∈ Zav l ↔ ∃ i : Fin l.length, e = (l.get i, (l.get (Zal _ i)).1) := by
  unfold Zav
  rw [List.mem_iff_getElem]
  constructor
  . rintro ⟨i, hi, rfl⟩
    have hi' : i < l.length := by simp at hi; exact hi
    refine ⟨⟨i, hi'⟩, ?_⟩
    simp [List.getElem_rotate, Zal]
  . rintro ⟨i, rfl⟩
    refine ⟨i.1, by simp, ?_⟩
    simp [List.getElem_rotate, Zal]
lemma Zfo (l : SP) : reg l = {x | ∀ e ∈ Zav l, 0 <= Za0 e.1.1 e.2 x} := by
  ext x
  constructor
  . intro h e he
    obtain ⟨i, rfl⟩ := (Zbv l e).1 he
    exact h i
  . intro h i
    exact h _ ((Zbv l _).2 ⟨i, rfl⟩)
lemma ZdV (l : SP) :
    ZaY (Zah l) = {x | ∃ e ∈ Zav l, e.1.2.1 = true /\ x ∈ Za6 e.1.1 e.2} := by
  ext x
  simp only [ZaY, Set.mem_iUnion]
  constructor
  . rintro ⟨i, hc, h⟩
    exact ⟨_, (Zbv l _).2 ⟨i, rfl⟩, hc, h⟩
  . rintro ⟨e, he, hc, h⟩
    obtain ⟨i, rfl⟩ := (Zbv l e).1 he
    exact ⟨i, hc, h⟩
lemma Zbu {l l' : SP} (h : l ~r l') : Zav l ~r Zav l' := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨n, ?_⟩
  unfold Zav
  rw [List.map_rotate, List.rotate_rotate, Nat.add_comm, <- List.rotate_rotate]
  exact List.zipWith_rotate_distrib _ _ _ _ (by simp)
lemma Zco {l l' : SP} (h : l ~r l') (e) : e ∈ Zav l ↔ e ∈ Zav l' :=
  (Zbu h).perm.mem_iff
lemma ZbW {l l' : SP} (h : l ~r l') : reg l = reg l' := by
  rw [Zfo, Zfo]; simp only [Zco h]
lemma Zdx {l l' : SP} (h : l ~r l') : ZaY (Zah l) = ZaY (Zah l') := by
  rw [ZdV, ZdV]; simp only [Zco h]
def ZeZ (L : SP) (w : Point) : Point := match L with
  | [] => w
  | y :: _ => y.1
def Zdi : SP -> Point -> List ((Point × Id) × Point)
  | [], _ => []
  | x :: L, w => (x, ZeZ L w) :: Zdi L w
lemma Zhn (L : SP) (hL : L ≠ []) (w : Point) : ZeZ L w = (L.head hL).1 := by
  cases L with
  | nil => exact absurd rfl hL
  | cons y L => rfl
lemma ZfU (A B : SP) (w : Point) : ZeZ (A ++ B) w = ZeZ A (ZeZ B w) := by
  cases A <;> rfl
lemma Zdk (A B : SP) (w : Point) :
    Zdi (A ++ B) w = Zdi A (ZeZ B w) ++ Zdi B w := by
  induction A with
  | nil => rfl
  | cons x A ih => simp [Zdi, ih, ZfU]
lemma Zie (L : SP) (w : Point) : Zdi L w = L.zip ((L.map Prod.fst).tail ++ [w]) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    cases L with
    | nil => rfl
    | cons y L => rw [Zdi, ih]; simp [ZeZ]
lemma Zea (L : SP) (hL : L ≠ []) : Zav L = Zdi L (L.head hL).1 := by
  cases L with
  | nil => exact absurd rfl hL
  | cons x L => rw [Zie]; simp [Zav]
lemma Zbn (A B : SP) (hA : A ≠ []) (hB : B ≠ []) :
    Zav (A ++ B) = Zdi A (B.head hB).1 ++ Zdi B (A.head hA).1 := by
  rw [Zea _ (by simp [hA]), Zdk, Zhn B hB, List.head_append_of_ne_nil hA]
lemma Zbe {α : Type*} (P : α -> Prop) (L : List α) :
    ∃ X Y, L = X ++ Y /\ (∀ x ∈ X, P x) /\ (Y = [] \/ ∃ y Y', Y = y :: Y' /\ ¬ P y) := by
  induction L with
  | nil => exact ⟨[], [], rfl, by simp, Or.inl rfl⟩
  | cons a L ih =>
    by_cases ha : P a
    . obtain ⟨X, Y, rfl, hX, hY⟩ := ih
      exact ⟨a :: X, Y, rfl, by simpa [ha] using hX, hY⟩
    . exact ⟨[], a :: L, rfl, by simp, Or.inr ⟨a, L, rfl, ha⟩⟩
lemma ZaP (h : Bool) (z : Draw) : ∃ α β γ : ℝ, ∀ x : Point,
    Zaa h z x = α * x.1 + β * x.2 + γ := by
  refine ⟨(if h then -1 else 1) * Real.cos z.1.1, (if h then -1 else 1) * Real.sin z.1.1,
    - (if h then -1 else 1) * z.1.2, fun x => ?_⟩
  unfold Zaa normalCoord; ring
lemma Zgf (h : Bool) (z : Draw) (a b c d : Point) :
    Za0 b c d * Zaa h z a + Za0 a b d * Zaa h z c =
      Za0 a c d * Zaa h z b + Za0 a b c * Zaa h z d := by
  obtain ⟨α, β, γ, hf⟩ := ZaP h z
  simp only [hf]; unfold Za0 Zac Zaf; ring
lemma Zb8 (h : Bool) (z : Draw) {a b c d : Point} (hT : D_T [a, b, c, d])
    (ha : Zaa h z a < 0) (hb : 0 < Zaa h z b) (hc : Zaa h z c < 0)
    (hd : 0 < Zaa h z d) : False := by
  simp [D_T] at hT
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hT
  have := Zgf h z a b c d
  nlinarith [mul_pos h4 (neg_pos.2 ha), mul_pos h2 (neg_pos.2 hc), mul_pos h3 hb, mul_pos h1 hd]
lemma Zfn (h : Bool) (z : Draw) (l : SP) (hT : D_T (l.map Prod.fst))
    (h0 : ∀ x ∈ l, Zaa h z x.1 ≠ 0)
    (hn : ∃ x ∈ l, Zaa h z x.1 < 0) (hp : ∃ x ∈ l, 0 < Zaa h z x.1) :
    ∃ A B : SP, A ≠ [] /\ B ≠ [] /\ (A ++ B) ~r l /\
      (∀ x ∈ A, Zaa h z x.1 < 0) /\ (∀ x ∈ B, 0 < Zaa h z x.1) := by
  obtain ⟨u, hu, hup⟩ := hp
  obtain ⟨X, Y, rfl⟩ := List.append_of_mem hu
  obtain ⟨n, hnl, hnn⟩ := hn
  obtain ⟨P, R, hPR, hP, hR⟩ := Zbe (fun x : Point × Id => ¬ Zaa h z x.1 < 0) (Y ++ X)
  rcases hR with rfl | ⟨n', Q, rfl, hn'⟩
  . exfalso
    have : n ∈ Y ++ X := by
      simp only [List.mem_append, List.mem_cons] at hnl ⊢
      rcases hnl with h | rfl | h
      . exact Or.inr h
      . exact absurd hnn (not_lt.2 hup.le)
      . exact Or.inl h
    rw [hPR, List.append_nil] at this
    exact hP n this hnn
  . rw [not_not] at hn'
    obtain ⟨A', B', rfl, hA', hB'⟩ := Zbe (fun x : Point × Id => Zaa h z x.1 < 0) Q
    have hrot : (n' :: A' ++ (B' ++ u :: P)) ~r (X ++ u :: Y) := by
      have e1 : (X ++ u :: Y) ~r (u :: Y ++ X) := List.isRotated_append
      have e2 : u :: Y ++ X = (u :: P) ++ (n' :: (A' ++ B')) := by simp [hPR]
      have e3 : ((u :: P) ++ (n' :: (A' ++ B'))) ~r ((n' :: (A' ++ B')) ++ (u :: P)) :=
        List.isRotated_append
      have e4 : (n' :: A' ++ (B' ++ u :: P)) = (n' :: (A' ++ B')) ++ (u :: P) := by simp
      rw [e4]; rw [e2] at e1
      exact (e1.trans e3).symm
    refine ⟨n' :: A', B' ++ u :: P, by simp, by simp, hrot, ?_, ?_⟩
    . intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      . exact hn'
      . exact hA' x hx
    . have h0' : ∀ x ∈ n' :: A' ++ (B' ++ u :: P), Zaa h z x.1 ≠ 0 :=
        fun x hx => h0 x (hrot.perm.mem_iff.1 hx)
      have hT' := ZbY (hrot.symm.map Prod.fst) hT
      intro x hx
      by_contra hxn
      have hxn' : Zaa h z x.1 < 0 :=
        lt_of_le_of_ne (not_lt.1 hxn) (h0' x (List.mem_append_right _ hx))
      rcases List.mem_append.1 hx with hx | hx
      . rcases hB' with rfl | ⟨b, B'', rfl, hb⟩
        . simp at hx
        . have hb' : 0 < Zaa h z b.1 :=
            lt_of_le_of_ne (not_lt.1 hb) (h0' b (by simp)).symm
          rcases List.mem_cons.1 hx with rfl | hx
          . exact absurd hxn' (not_lt.2 hb'.le)
          . refine Zb8 h z (ZaL (?_ : List.Sublist [n'.1, b.1, x.1, u.1] _) hT')
              hn' hb' hxn' hup
            have : List.Sublist [n', b, x, u] (n' :: A' ++ (b :: B'' ++ u :: P)) := by
              rw [Yl]
              refine List.Sublist.cons_cons _ (List.sublist_append_of_sublist_right ?_)
              rw [Yl]
              refine List.Sublist.cons_cons _ ?_
              exact (List.singleton_sublist.2 hx).append (List.singleton_sublist.2 (by simp) : [u].Sublist (u :: P))
            exact this.map Prod.fst
      . rcases List.mem_cons.1 hx with rfl | hx
        . exact absurd hxn' (not_lt.2 hup.le)
        . exact hP x hx hxn'
lemma Zgq (h : Bool) (z : Draw) (κ : Id) (w : Point) (hw : 0 < Zaa h z w) :
    ∀ (A : SP) (hA : A ≠ []), (∀ x ∈ A, Zaa h z x.1 < 0) ->
      (Zdi A w).flatMap (Zda h z κ) = A ++ [(Zan (A.getLast hA).1 w
        (Zaa h z (A.getLast hA).1) (Zaa h z w), κ)] := by
  intro A
  induction A with
  | nil => intro hA; exact absurd rfl hA
  | cons x A ih =>
    intro hA hneg
    have hx := hneg x (by simp)
    cases A with
    | nil => simp [Zdi, ZeZ, Zda, hx, not_lt.2 hw.le]
    | cons y A =>
      have hy := hneg y (by simp)
      have := ih (by simp) (fun x hx => hneg x (Yg _ hx))
      rw [Zdi, List.flatMap_cons, this]
      simp [ZeZ, Zda, hx, hy]
lemma ZgL (h : Bool) (z : Draw) (κ : Id) (w : Point) (hw : Zaa h z w < 0) :
    ∀ (A : SP) (hA : A ≠ []), (∀ x ∈ A, 0 < Zaa h z x.1) ->
      (Zdi A w).flatMap (Zda h z κ) = [(Zan (A.getLast hA).1 w
        (Zaa h z (A.getLast hA).1) (Zaa h z w), (A.getLast hA).2)] := by
  intro A
  induction A with
  | nil => intro hA; exact absurd rfl hA
  | cons x A ih =>
    intro hA hneg
    have hx := hneg x (by simp)
    cases A with
    | nil => simp [Zdi, ZeZ, Zda, hw, not_lt.2 hx.le]
    | cons y A =>
      have hy := hneg y (by simp)
      have := ih (by simp) (fun x hx => hneg x (Yg _ hx))
      rw [Zdi, List.flatMap_cons, this]
      simp [ZeZ, Zda, not_lt.2 hx.le, not_lt.2 hy.le]
lemma Zdg (f : Point -> ℝ) (w : Point) (hw : 0 < f w) :
    ∀ (A : SP) (hA : A ≠ []), (∀ x ∈ A, f x.1 < 0) ->
      (Zdi A w).filter (fun p => decide (f p.1.1 < 0) && decide (0 < f p.2)) =
        [(A.getLast hA, w)] := by
  intro A
  induction A with
  | nil => intro hA; exact absurd rfl hA
  | cons x A ih =>
    intro hA hneg
    have hx := hneg x (by simp)
    cases A with
    | nil => simp [Zdi, ZeZ, hx, hw]
    | cons y A =>
      have hy := hneg y (by simp)
      have := ih (by simp) (fun x hx => hneg x (Yg _ hx))
      rw [Zdi, List.filter_cons, this]
      simp [ZeZ, not_lt.2 hy.le]
lemma ZdF (f : Point -> ℝ) (w : Point) :
    ∀ (A : SP), (∀ x ∈ A, 0 < f x.1) ->
      (Zdi A w).filter (fun p => decide (f p.1.1 < 0) && decide (0 < f p.2)) = [] := by
  intro A
  induction A with
  | nil => intro _; rfl
  | cons x A ih =>
    intro hneg
    have hx := hneg x (by simp)
    rw [Zdi, List.filter_cons, ih (fun x hx => hneg x (Yg _ hx))]
    simp [not_lt.2 hx.le]
lemma Zh7 {α : Type*} (p : α -> Bool) {L L' : List α} (h : L' ~r L) {a : α}
    (h' : L'.filter p = [a]) : L.find? p = some a := by
  have h1 : (L.filter p).Perm [a] := h' ▸ (h.perm.symm.filter p)
  rw [<- List.head?_filter, List.perm_singleton.1 h1]; rfl
lemma ZiM (h : Bool) (z : Draw) (l A B : SP) (hA : A ≠ []) (hB : B ≠ []) (hr : (A ++ B) ~r l)
    (hAn : ∀ x ∈ A, Zaa h z x.1 < 0) (hBp : ∀ x ∈ B, 0 < Zaa h z x.1) :
    Zcm h z l = (A.getLast hA).2 := by
  unfold Zcm
  rw [Zh7 _ (Zbu hr) (a := (A.getLast hA, (B.head hB).1))]
  . rfl
  . rw [Zbn A B hA hB, List.filter_append,
      Zdg (Zaa h z) _ (hBp _ (List.head_mem hB)) A hA hAn,
      ZdF (Zaa h z) _ B hBp]; rfl
lemma Zjo (h : Bool) (z : Draw) (l A B : SP) (hA : A ≠ []) (hB : B ≠ []) (hr : (A ++ B) ~r l)
    (hAn : ∀ x ∈ A, Zaa h z x.1 < 0) (hBp : ∀ x ∈ B, 0 < Zaa h z x.1) :
    Ze3 h z l = (B.getLast hB).2 := by
  have e : (fun p : (Point × Id) × Point =>
      decide (0 < Zaa h z p.1.1) && decide (Zaa h z p.2 < 0)) =
      (fun p => decide ((fun x => - Zaa h z x) p.1.1 < 0) &&
        decide (0 < (fun x => - Zaa h z x) p.2)) := by
    funext p; simp
  unfold Ze3
  rw [e, Zh7 _ (Zbu hr) (a := (B.getLast hB, (A.head hA).1))]
  . rfl
  . rw [Zbn A B hA hB, List.filter_append,
      Zdg (fun x => - Zaa h z x) _
        (by simpa using hAn _ (List.head_mem hA)) B hB (by simpa using hBp),
      ZdF (fun x => - Zaa h z x) _ A (by simpa using hAn)]; rfl
theorem ZaF (h : Bool) (z : Draw) (l A B : SP) (hA : A ≠ []) (hB : B ≠ [])
    (hr : (A ++ B) ~r l)
    (hAn : ∀ x ∈ A, Zaa h z x.1 < 0) (hBp : ∀ x ∈ B, 0 < Zaa h z x.1) :
    cut h z l ~r
      (((Zan (B.getLast hB).1 (A.head hA).1
            (Zaa h z (B.getLast hB).1) (Zaa h z (A.head hA).1), (B.getLast hB).2) :: A) ++
        [(Zan (A.getLast hA).1 (B.head hB).1
            (Zaa h z (A.getLast hA).1) (Zaa h z (B.head hB).1),
          Zaw z.2 (A.getLast hA).2 (B.getLast hB).2 (Zax (Zag l)))]).map
        (fun p => (p.1, ZaJ z.2 (A.getLast hA).2 (B.getLast hB).2 p.2)) := by
  unfold cut
  simp only [ZiM h z l A B hA hB hr hAn hBp, Zjo h z l A B hA hB hr hAn hBp]
  refine List.IsRotated.map ?_ _
  obtain ⟨n, hn⟩ := Zbu hr.symm
  have key : ∀ (E E' : List ((Point × Id) × Point)) (κ : Id), E ~r E' ->
      E.flatMap (Zda h z κ) ~r E'.flatMap (Zda h z κ) := by
    rintro E E' κ ⟨n, rfl⟩
    rw [List.rotate_eq_drop_append_take_mod, List.flatMap_append]
    conv_lhs => rw [<- List.take_append_drop (n % E.length) E, List.flatMap_append]
    exact List.isRotated_append
  refine (key _ _ _ ⟨n, hn⟩).trans ?_
  rw [Zbn A B hA hB, List.flatMap_append,
    Zgq h z _ _ (hBp _ (List.head_mem hB)) A hA hAn,
    ZgL h z _ _ (hAn _ (List.head_mem hA)) B hB hBp]
  exact List.isRotated_append
lemma Zec (l : SP) (z : Draw) (hg : gp l z) (hh : ZaE l z) (h : Bool) :
    (∀ x ∈ l, Zaa h z x.1 ≠ 0) /\ (∃ x ∈ l, Zaa h z x.1 < 0) /\
      (∃ x ∈ l, 0 < Zaa h z x.1) := by
  have hs : ∀ x : Point, Zaa h z x = (if h then -1 else 1) * (normalCoord x z.1.1 - z.1.2) :=
    fun x => rfl
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hh
  change normalCoord (l.get i).1 _ < _ at hi
  change _ < normalCoord (l.get j).1 _ at hj
  refine ⟨fun x hx => ?_, ?_⟩
  . obtain ⟨k, rfl⟩ := List.get_of_mem hx
    have := hg k
    change normalCoord (l.get k).1 _ ≠ _ at this
    rw [hs]
    refine mul_ne_zero (by cases h <;> norm_num) (sub_ne_zero.2 this)
  . cases h
    . exact ⟨⟨_, List.get_mem l i, by rw [hs]; simp; linarith⟩, ⟨_, List.get_mem l j, by rw [hs]; simp; linarith⟩⟩
    . exact ⟨⟨_, List.get_mem l j, by rw [hs]; simp; linarith⟩, ⟨_, List.get_mem l i, by rw [hs]; simp; linarith⟩⟩
lemma ZaS (h : Bool) (z : Draw) (u w : Point)
    (huw : Zaa h z u < 0 /\ 0 < Zaa h z w \/ 0 < Zaa h z u /\ Zaa h z w < 0) :
    ∃ t : ℝ, 0 < t /\ t < 1 /\ t = Zaa h z u / (Zaa h z u - Zaa h z w) /\
      Zan u w (Zaa h z u) (Zaa h z w) = Zau (Zai (1 - t) u) (Zai t w) /\
      Zaa h z (Zan u w (Zaa h z u) (Zaa h z w)) = 0 := by
  have hne : Zaa h z u - Zaa h z w ≠ 0 := by
    rcases huw with h1 | h1
    . exact (by linarith [h1.1, h1.2] : Zaa h z u - Zaa h z w < 0).ne
    . exact (by linarith [h1.1, h1.2] : 0 < Zaa h z u - Zaa h z w).ne'
  refine ⟨_, ?_, ?_, rfl, rfl, ?_⟩
  . rcases huw with h1 | h1
    . exact div_pos_of_neg_of_neg h1.1 (by linarith [h1.1, h1.2])
    . exact div_pos h1.1 (by linarith [h1.1, h1.2])
  . rcases huw with h1 | h1
    . rw [div_lt_one_of_neg (by linarith [h1.1, h1.2])]; linarith [h1.2]
    . rw [div_lt_one (by linarith [h1.1, h1.2])]; linarith [h1.2]
  . obtain ⟨α, β, γ, hf⟩ := ZaP h z
    have e : ∀ t : ℝ, Zaa h z (Zau (Zai (1 - t) u) (Zai t w)) =
        (1 - t) * Zaa h z u + t * Zaa h z w := by
      intro t; simp only [hf, Zau, Zai]; ring
    unfold Zan
    simp only [e]
    field_simp
    ring
theorem Zcz (l : SP) (hl : Zae (Zah l)) (z : Draw) (hg : gp l z) (hh : ZaE l z)
    (h : Bool) :
    ∃ A B : SP, ∃ hA : A ≠ [], ∃ hB : B ≠ [], ∃ p q : Point, ∃ s t : ℝ, (A ++ B) ~r l /\
      (∀ x ∈ A, Zaa h z x.1 < 0) /\ (∀ x ∈ B, 0 < Zaa h z x.1) /\
      0 < s /\ s < 1 /\ 0 < t /\ t < 1 /\
      p = Zau (Zai (1 - s) (A.getLast hA).1) (Zai s (B.head hB).1) /\
      q = Zau (Zai (1 - t) (B.getLast hB).1) (Zai t (A.head hA).1) /\
      Zaa h z p = 0 /\ Zaa h z q = 0 /\
      cut h z l ~r
        (((q, (B.getLast hB).2) :: A) ++
          [(p, Zaw z.2 (A.getLast hA).2 (B.getLast hB).2 (Zax (Zag l)))]).map
          (fun x => (x.1, ZaJ z.2 (A.getLast hA).2 (B.getLast hB).2 x.2)) := by
  obtain ⟨h0, hn, hp⟩ := Zec l z hg hh h
  obtain ⟨A, B, hA, hB, hr, hAn, hBp⟩ := Zfn h z l ((ZaK l).1 hl).2.2 h0 hn hp
  obtain ⟨s, hs0, hs1, -, hsp, hs⟩ := ZaS h z (A.getLast hA).1 (B.head hB).1
    (Or.inl ⟨hAn _ (List.getLast_mem hA), hBp _ (List.head_mem hB)⟩)
  obtain ⟨t, ht0, ht1, -, htp, ht⟩ := ZaS h z (B.getLast hB).1 (A.head hA).1
    (Or.inr ⟨hBp _ (List.getLast_mem hB), hAn _ (List.head_mem hA)⟩)
  exact ⟨A, B, hA, hB, _, _, s, t, hr, hAn, hBp, hs0, hs1, ht0, ht1, hsp, htp, hs, ht,
    ZaF h z l A B hA hB hr hAn hBp⟩
theorem Ze2 (l : SP) (hl : Zae (Zah l)) (z : Draw) (hg : gp l z) (hh : ZaE l z) :
    ∃ A B : SP, ∃ hA : A ≠ [], ∃ hB : B ≠ [], (A ++ B) ~r l /\
      (∀ x ∈ A, Zaa true z x.1 < 0) /\ (∀ x ∈ B, Zaa false z x.1 < 0) /\
      Zag (cut true z l) ~r Zaq z.2 (A.getLast hA).2 (B.getLast hB).2 (Zax (Zag l)) (Zag A) /\
      Zag (cut false z l) ~r Zaq z.2 (B.getLast hB).2 (A.getLast hA).2 (Zax (Zag l)) (Zag B) := by
  obtain ⟨h0, hn, hp⟩ := Zec l z hg hh true
  obtain ⟨A, B, hA, hB, hr, hAn, hBp⟩ := Zfn true z l ((ZaK l).1 hl).2.2 h0 hn hp
  have e : ∀ x, Zaa false z x = - Zaa true z x := by
    intro x; simp [Zaa]
  have hB' : ∀ x ∈ B, Zaa false z x.1 < 0 := fun x hx => by
    rw [e]; linarith [hBp x hx]
  have hA' : ∀ x ∈ A, 0 < Zaa false z x.1 := fun x hx => by
    rw [e]; linarith [hAn x hx]
  refine ⟨A, B, hA, hB, hr, hAn, hB', ?_, ?_⟩
  . have := (ZaF true z l A B hA hB hr hAn hBp).map Prod.snd
    simpa [Zag, Zaq, Function.comp_def] using this
  . have := (ZaF false z l B A hB hA (List.isRotated_append.trans hr) hB' hA').map Prod.snd
    simpa [Zag, Zaq, Function.comp_def] using this
lemma Zd7 (t : ℝ) (x y b c : Point) :
    Za0 (Zau (Zai (1 - t) x) (Zai t y)) b c = (1 - t) * Za0 x b c + t * Za0 y b c := by
  unfold Za0 Zac Zaf Zau Zai; ring
lemma Zcj (t : ℝ) (x y a b : Point) :
    Za0 a b (Zau (Zai (1 - t) x) (Zai t y)) = (1 - t) * Za0 a b x + t * Za0 a b y := by
  unfold Za0 Zac Zaf Zau Zai; ring
lemma ZjC (v : ℕ -> Point) (n m : ℕ) (hn : 0 < n) (hnm : n < m) (h3 : 3 <= m)
    (hv : ∀ i j k, i < j -> j < k -> k < m -> 0 < Za0 (v i) (v j) (v k))
    (s t : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) (p q : Point)
    (hp : p = Zau (Zai (1 - s) (v (n-1))) (Zai s (v n)))
    (hq : q = Zau (Zai (1 - t) (v (m-1))) (Zai t (v 0))) :
    (∀ i j, i < j -> j < n -> 0 < Za0 q (v i) (v j)) /\
    (∀ i j, i < j -> j < n -> 0 < Za0 (v i) (v j) p) /\ (∀ i, i < n -> 0 < Za0 q (v i) p) := by
  have hw : ∀ i j k, i <= j -> j <= k -> k < m -> 0 <= Za0 (v i) (v j) (v k) := by
    intro i j k hij hjk hk
    rcases hij.eq_or_lt with rfl | hij
    . exact le_of_eq (by unfold Za0 Zac Zaf; ring)
    . rcases hjk.eq_or_lt with rfl | hjk
      . exact le_of_eq (by unfold Za0 Zac Zaf; ring)
      . exact (hv i j k hij hjk hk).le
  have hs1' : 0 < 1 - s := by linarith
  have ht1' : 0 < 1 - t := by linarith
  have rot : ∀ a b c, Za0 c a b = Za0 a b c := fun a b c => by rw [<- Zc2]
  refine ⟨fun i j hij hj => ?_, fun i j hij hj => ?_, fun i hi => ?_⟩
  . rw [hq, Zd7, rot]
    have h1 := hv i j (m-1) hij (by omega) (by omega)
    have h2 := hw 0 i j (by omega) hij.le (by omega)
    have := mul_pos ht1' h1
    have := mul_nonneg ht0.le h2
    linarith
  . rw [hp, Zcj]
    have h1 := hw i j (n-1) hij.le (by omega) (by omega)
    have h2 := hv i j n hij hj hnm
    have := mul_nonneg hs1'.le h1
    have := mul_pos hs0 h2
    linarith
  . rw [hq, Zd7, hp, Zcj, Zcj,
      rot (v i) (v (n-1)) (v (m-1)), rot (v i) (v n) (v (m-1))]
    have h1 := hw i (n-1) (m-1) (by omega) (by omega) (by omega)
    have h2 := hw i n (m-1) (by omega) (by omega) (by omega)
    have h3' := hw 0 i (n-1) (by omega) (by omega) (by omega)
    have h4 := hw 0 i n (by omega) (by omega) (by omega)
    have g1 := mul_nonneg ht1'.le (mul_nonneg hs1'.le h1)
    have g2 := mul_nonneg ht1'.le (mul_nonneg hs0.le h2)
    have g3 := mul_nonneg ht0.le (mul_nonneg hs1'.le h3')
    have g4 := mul_nonneg ht0.le (mul_nonneg hs0.le h4)
    rcases Nat.lt_or_ge n (m-1) with c1 | c1
    . have := mul_pos ht1' (mul_pos hs0 (hv i n (m-1) hi c1 (by omega)))
      nlinarith
    . rcases Nat.eq_zero_or_pos i with c2 | c2
      . have := mul_pos ht1' (mul_pos hs1' (hv i (n-1) (m-1) (by omega) (by omega) (by omega)))
        nlinarith
      . have := mul_pos ht0 (mul_pos hs0 (hv 0 i n c2 hi hnm))
        nlinarith
lemma Zg7 (As Bs : List Point) (hA : As ≠ []) (hB : Bs ≠ []) (h3 : 3 <= (As ++ Bs).length)
    (hT : D_T (As ++ Bs)) (s t : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (p q : Point)
    (hp : p = Zau (Zai (1 - s) (As.getLast hA)) (Zai s (Bs.head hB)))
    (hq : q = Zau (Zai (1 - t) (Bs.getLast hB)) (Zai t (As.head hA))) :
    D_T (q :: As ++ [p]) := by
  have hn : 0 < As.length := List.length_pos_iff.2 hA
  have hm : 0 < Bs.length := List.length_pos_iff.2 hB
  have hl : (As ++ Bs).length = As.length + Bs.length := List.length_append
  have eA : ∀ i, i < As.length -> (As ++ Bs).getD i 0 = As.getD i 0 := fun i hi =>
    List.getD_append _ _ _ _ hi
  have eB : ∀ i, (As ++ Bs).getD (As.length + i) 0 = Bs.getD i 0 := fun i => by
    rw [List.getD_append_right _ _ _ _ (by omega)]; congr 1; omega
  obtain ⟨k1, k2, k3⟩ := ZjC (fun i => (As ++ Bs).getD i 0) As.length (As ++ Bs).length hn (by omega) h3
    ((Zfq _).1 hT) s t hs0 hs1 ht0 ht1 p q
    (by
      rw [eA _ (by omega), show As.length = As.length + 0 from rfl, eB, hp, List.getLast_eq_getElem,
        List.head_eq_getElem, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hm]
      rfl)
    (by
      rw [eA _ hn, show (As ++ Bs).length - 1 = As.length + (Bs.length - 1) by omega, eB, hq,
        List.getLast_eq_getElem,
        List.head_eq_getElem, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hn])
  rw [Zfq]
  have hT' := (Zfq _).1 hT
  have c0 : (q :: As ++ [p]).getD 0 0 = q := rfl
  have c1 : ∀ i, i < As.length -> (q :: As ++ [p]).getD (i+1) 0 = (As ++ Bs).getD i 0 := by
    intro i hi
    rw [eA i hi, Yl, List.getD_cons_succ, List.getD_append _ _ _ _ hi]
  have c2 : (q :: As ++ [p]).getD (As.length+1) 0 = p := by
    rw [Yl, List.getD_cons_succ, List.getD_append_right _ _ _ _ le_rfl]; simp
  intro i j k hij hjk hk
  have hk' : k < As.length + 2 := by simp at hk; omega
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [c1 j (by omega)]
  rcases Nat.lt_or_ge k As.length with hkn | hkn
  . rw [c1 k hkn]
    cases i with
    | zero => rw [c0]; exact k1 j k (by omega) hkn
    | succ i => rw [c1 i (by omega)]; exact hT' i j k (by omega) (by omega) (by omega)
  . obtain rfl : k = As.length := by omega
    rw [c2]
    cases i with
    | zero => rw [c0]; exact k3 j (by omega)
    | succ i => rw [c1 i (by omega)]; exact k2 i j (by omega) (by omega)
lemma ZdK {u w : Point} (hu : ZaZ u) (hw : ZaZ w) {t : ℝ}
    (h0 : 0 <= t) (h1 : t <= 1) : ZaZ (Zau (Zai (1 - t) u) (Zai t w)) := by
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨hw1, hw2⟩ := hw
  rw [abs_le] at hu1 hu2 hw1 hw2
  have h1' : 0 <= 1 - t := by linarith
  unfold ZaZ Zau Zai
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> dsimp only
  . nlinarith [Ya hu1.1 h1', Ya hw1.1 h0]
  . nlinarith [Ya hu1.2 h1', Ya hw1.2 h0]
  . nlinarith [Ya hu2.1 h1', Ya hw2.1 h0]
  . nlinarith [Ya hu2.2 h1', Ya hw2.2 h0]
lemma ZfB {A B : SP} (hA : A ≠ []) (hB : B ≠ []) (hl : Zae (Zah (A ++ B)))
    {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) {p q : Point}
    (hp : p = Zau (Zai (1 - s) (A.getLast hA).1) (Zai s (B.head hB).1))
    (hq : q = Zau (Zai (1 - t) (B.getLast hB).1) (Zai t (A.head hA).1))
    (C : SP) (hC : C.map Prod.fst = q :: A.map Prod.fst ++ [p]) :
    Zae (Zah C) := by
  rw [ZaK] at hl ⊢
  obtain ⟨h3, hsq, hT⟩ := hl
  have hlen : C.length = A.length + 2 := by
    have := congrArg List.length hC; simpa using this
  have hn : 0 < A.length := List.length_pos_iff.2 hA
  refine ⟨by omega, ?_, ?_⟩
  . intro x hx
    have : x.1 ∈ q :: A.map Prod.fst ++ [p] := hC ▸ List.mem_map_of_mem hx
    simp only [Yl, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
      or_false] at this
    rcases this with h | ⟨y, hy, h⟩ | h
    . rw [h, hq]
      exact ZdK (hsq _ (List.mem_append_right _ (List.getLast_mem hB)))
        (hsq _ (List.mem_append_left _ (List.head_mem hA))) ht0.le ht1.le
    . rw [<- h]; exact hsq y (List.mem_append_left _ hy)
    . rw [h, hp]
      exact ZdK (hsq _ (List.mem_append_left _ (List.getLast_mem hA)))
        (hsq _ (List.mem_append_right _ (List.head_mem hB))) hs0.le hs1.le
  . rw [hC]
    refine Zg7 (A.map Prod.fst) (B.map Prod.fst) (by simpa using hA) (by simpa using hB)
      (by simpa using h3) (by simpa using hT) s t hs0 hs1 ht0 ht1 p q ?_ ?_
    . rw [hp]; simp
    . rw [hq]; simp
theorem Zbh (l : SP) (hl : Zae (Zah l)) (z : Draw) (hg : gp l z) (hh : ZaE l z) (h : Bool) :
    Zae (Zah (cut h z l)) := by
  obtain ⟨A, B, hA, hB, p, q, s, t, hr, hAn, hBp, hs0, hs1, ht0, ht1, hp, hq, hfp, hfq, hcut⟩ :=
    Zcz l hl z hg hh h
  refine Za5 hcut.symm (ZfB hA hB (Za5 hr.symm hl) hs0 hs1 ht0 ht1 hp hq _ ?_)
  simp [Function.comp_def]
def ZhZ (l : SP) : List (Point × Bool × Point) := (Zav l).map (fun e => (e.1.1, e.1.2.1, e.2))
lemma Zem (l : SP) : reg l = {x | ∀ e ∈ ZhZ l, 0 <= Za0 e.1 e.2.2 x} := by
  rw [Zfo]; ext x; simp only [ZhZ, Set.mem_ofPred_eq, List.forall_mem_map]
lemma Zch (l : SP) :
    ZaY (Zah l) = {x | ∃ e ∈ ZhZ l, e.2.1 = true /\ x ∈ Za6 e.1 e.2.2} := by
  rw [ZdV]; ext x
  constructor
  . rintro ⟨e, he, h⟩; exact ⟨_, List.mem_map_of_mem he, h⟩
  . rintro ⟨e, he, h⟩
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact ⟨e', he', h⟩
lemma ZhR (φ : Point × Id -> Point × Id) (h1 : ∀ x, (φ x).1 = x.1) (h2 : ∀ x, (φ x).2.1 = x.2.1) :
    ∀ (L : SP) (w : Point), (Zdi (L.map φ) w).map (fun e => (e.1.1, e.1.2.1, e.2)) =
      (Zdi L w).map (fun e => (e.1.1, e.1.2.1, e.2)) := by
  intro L w
  induction L with
  | nil => rfl
  | cons x L ih =>
    have : ZeZ (L.map φ) w = ZeZ L w := by cases L <;> simp [ZeZ, h1]
    simp [Zdi, ih, this, h1, h2]
lemma Zhz (w : Point) : ∀ (L : SP), ∀ e ∈ Zdi L w, e.1 ∈ L /\ (e.2 = w \/ ∃ y ∈ L, e.2 = y.1) := by
  intro L
  induction L with
  | nil => intro e he; simp [Zdi] at he
  | cons x L ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    . refine ⟨by simp, ?_⟩
      cases L with
      | nil => exact Or.inl rfl
      | cons y L => exact Or.inr ⟨y, by simp, rfl⟩
    . obtain ⟨h1, h2⟩ := ih e he
      refine ⟨Yg _ h1, h2.imp id ?_⟩
      rintro ⟨y, hy, h⟩; exact ⟨y, Yg _ hy, h⟩
lemma ZfS (c : Bool) (a b x : Id) : (ZaJ c a b x).1 = x.1 := by
  unfold ZaJ; split_ifs with h
  . rw [h.2.2, h.1, h.2.1]
  . rfl
lemma Zfi (c : Bool) (a b : Id) (k : ℕ) : (Zaw c a b k).1 = c := by
  unfold Zaw; split_ifs with h h'
  . exact h
  . exact h'
  . rfl
lemma ZdI (A B : SP) (hA : A ≠ []) (hB : B ≠ []) (f : Point -> ℝ)
    (hBp : ∀ x ∈ B, 0 < f x.1) :
    ∃ I J : List (Point × Bool × Point),
      (∀ e ∈ J, 0 < f e.1 /\ 0 < f e.2.2) /\
      ZhZ (A ++ B) = I ++ [((A.getLast hA).1, (A.getLast hA).2.1, (B.head hB).1)] ++ J ++
        [((B.getLast hB).1, (B.getLast hB).2.1, (A.head hA).1)] /\
      ∀ (p q : Point) (c : Bool) (k : ℕ),
        ZhZ (((((q, (B.getLast hB).2) :: A) ++
          [(p, Zaw c (A.getLast hA).2 (B.getLast hB).2 k)])).map
          (fun x => (x.1, ZaJ c (A.getLast hA).2 (B.getLast hB).2 x.2))) =
        (q, (B.getLast hB).2.1, (A.head hA).1) :: I ++
          [((A.getLast hA).1, (A.getLast hA).2.1, p), (p, c, q)] := by
  have key : ∀ (L : SP) (hL : L ≠ []) (w : Point),
      Zdi L w = Zdi L.dropLast (L.getLast hL).1 ++ [(L.getLast hL, w)] := by
    intro L hL w
    conv_lhs => rw [<- List.dropLast_append_getLast hL, Zdk]
    rfl
  refine ⟨(Zdi A.dropLast (A.getLast hA).1).map (fun e => (e.1.1, e.1.2.1, e.2)),
    (Zdi B.dropLast (B.getLast hB).1).map (fun e => (e.1.1, e.1.2.1, e.2)), ?_, ?_, ?_⟩
  . intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    obtain ⟨h1, h2⟩ := Zhz _ _ e' he'
    refine ⟨hBp _ (List.mem_of_mem_dropLast h1), ?_⟩
    rcases h2 with h2 | ⟨y, hy, h2⟩
    . dsimp only; rw [h2]; exact hBp _ (List.getLast_mem hB)
    . dsimp only; rw [h2]; exact hBp _ (List.mem_of_mem_dropLast hy)
  . unfold ZhZ
    rw [Zbn A B hA hB, key A hA, key B hB]
    simp
  . intro p q c k
    unfold ZhZ
    rw [Zea _ (by simp), ZhR (fun x => (x.1, ZaJ c (A.getLast hA).2 (B.getLast hB).2 x.2))
        (fun _ => rfl) (fun x => ZfS c (A.getLast hA).2 (B.getLast hB).2 x.2), Zdk,
      Zdi, key A hA, Zhn A hA]
    simp [Zdi, ZeZ, Zfi]
lemma ZbB {C : SP} (hC : Zae (Zah C)) {x : Point} (hx : x ∈ reg C) (g : Point -> ℝ)
    (hg : ∃ α β γ : ℝ, ∀ x : Point, g x = α * x.1 + β * x.2 + γ) (h : ∀ v ∈ C, g v.1 <= 0) : g x <= 0 := by
  obtain ⟨α, β, γ, hg⟩ := hg
  have := Zar hC hx (α := α) (β := β) (c := -γ) (fun i => by
    have := h _ (List.get_mem C i)
    rw [hg] at this
    change α * (C.get i).1.1 + β * (C.get i).1.2 <= _
    linarith)
  rw [hg]; linarith
lemma ZbG {C : SP} (hC : Zae (Zah C)) {v : Point × Id} (hv : v ∈ C) :
    v.1 ∈ reg C := by
  obtain ⟨i, rfl⟩ := List.get_of_mem hv
  exact ZaA hC i
lemma Zf7 (a b : Point) : ∃ α β γ : ℝ, ∀ x : Point, - Za0 a b x = α * x.1 + β * x.2 + γ := by
  refine ⟨b.2 - a.2, -(b.1 - a.1), (b.1 - a.1) * a.2 - (b.2 - a.2) * a.1, fun x => ?_⟩
  unfold Za0 Zac Zaf; ring
lemma Zf9 (h : Bool) (z : Draw) {A B C : SP} (hA : A ≠ []) (hB : B ≠ [])
    (hl : Zae (Zah (A ++ B))) (hC : Zae (Zah C))
    (hAn : ∀ x ∈ A, Zaa h z x.1 < 0)
    {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) {p q : Point}
    (hp : p = Zau (Zai (1 - s) (A.getLast hA).1) (Zai s (B.head hB).1))
    (hq : q = Zau (Zai (1 - t) (B.getLast hB).1) (Zai t (A.head hA).1))
    (hfp : Zaa h z p = 0) (hfq : Zaa h z q = 0)
    (hCv : C.map Prod.fst = q :: A.map Prod.fst ++ [p])
    {I J : List (Point × Bool × Point)}
    (hL : ZhZ (A ++ B) = I ++ [((A.getLast hA).1, (A.getLast hA).2.1, (B.head hB).1)] ++ J ++
        [((B.getLast hB).1, (B.getLast hB).2.1, (A.head hA).1)]) {c : Bool}
    (hCe : ZhZ C = (q, (B.getLast hB).2.1, (A.head hA).1) :: I ++
          [((A.getLast hA).1, (A.getLast hA).2.1, p), (p, c, q)]) :
    reg C = reg (A ++ B) ∩ {x | Zaa h z x <= 0} := by
  have hs1' : 0 < 1 - s := by linarith
  have ht1' : 0 < 1 - t := by linarith
  have hvert : ∀ v ∈ C, v.1 = q \/ v.1 = p \/ ∃ y ∈ A, v.1 = y.1 := by
    intro v hv
    have : v.1 ∈ q :: A.map Prod.fst ++ [p] := hCv ▸ List.mem_map_of_mem hv
    simp only [Yl, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
      or_false] at this
    rcases this with h | ⟨y, hy, h⟩ | h
    . exact Or.inl h
    . exact Or.inr (Or.inr ⟨y, hy, h.symm⟩)
    . exact Or.inr (Or.inl h)
  have hor : 0 < Za0 p q (A.head hA).1 := by
    have hT := ((ZaK C).1 hC).2.2
    rw [hCv] at hT
    have hsub : List.Sublist [q, (A.head hA).1, p] (q :: A.map Prod.fst ++ [p]) := by
      rw [Yl]
      refine List.Sublist.cons_cons _ ?_
      exact (List.singleton_sublist.2 (List.mem_map_of_mem (List.head_mem hA))).append
        (List.Sublist.refl [p])
    have := ZaL hsub hT
    simp [D_T] at this
    rw [<- Zc2]; exact this
  ext X
  constructor
  . intro hX
    refine ⟨?_, ?_⟩
    . rw [Zem]
      intro e he
      have hreg : ∀ v ∈ A ++ B, 0 <= Za0 e.1 e.2.2 v.1 := by
        intro v hv
        have := ZbG hl hv
        rw [Zem] at this
        exact this e he
      have hh := ZbB hC hX (fun x => - Za0 e.1 e.2.2 x) (Zf7 _ _) (fun v hv => by
        have k1 := hreg _ (List.mem_append_left _ (List.getLast_mem hA))
        have k2 := hreg _ (List.mem_append_left _ (List.head_mem hA))
        have k3 := hreg _ (List.mem_append_right _ (List.getLast_mem hB))
        have k4 := hreg _ (List.mem_append_right _ (List.head_mem hB))
        rcases hvert v hv with h | h | ⟨y, hy, h⟩
        . rw [h, hq, Zcj]
          linarith [mul_nonneg ht1'.le k3, mul_nonneg ht0.le k2]
        . rw [h, hp, Zcj]
          linarith [mul_nonneg hs1'.le k1, mul_nonneg hs0.le k4]
        . rw [h]; linarith [hreg y (List.mem_append_left _ hy)])
      linarith
    . refine ZbB hC hX (fun x => Zaa h z x) (ZaP h z) (fun v hv => ?_)
      rcases hvert v hv with h | h | ⟨y, hy, h⟩
      . rw [h, hfq]
      . rw [h, hfp]
      . rw [h]; exact (hAn y hy).le
  . rintro ⟨hX, hfX⟩
    rw [Zem, hL] at hX
    rw [Zem, hCe]
    change ∀ e ∈ _, _ at hX
    change Zaa h z X <= 0 at hfX
    intro e he
    simp only [Yl, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
    rcases he with rfl | he | rfl | rfl
    . have h1 := hX ((B.getLast hB).1, (B.getLast hB).2.1, (A.head hA).1) (by simp)
      dsimp only at h1 ⊢
      rw [hq, Zd7]
      have : Za0 (A.head hA).1 (A.head hA).1 X = 0 := by unfold Za0 Zac Zaf; ring
      rw [this]; linarith [mul_nonneg ht1'.le h1]
    . exact hX e (by simp [he])
    . have h1 := hX ((A.getLast hA).1, (A.getLast hA).2.1, (B.head hB).1) (by simp)
      dsimp only at h1 ⊢
      have : Za0 (A.getLast hA).1 p X = s * Za0 (A.getLast hA).1 (B.head hB).1 X := by
        rw [hp]; unfold Za0 Zac Zaf Zau Zai; ring
      rw [this]; exact mul_nonneg hs0.le h1
    . dsimp only
      have h1 := Zgf h z p q X (A.head hA).1
      rw [hfp, hfq] at h1
      have h2 := hAn _ (List.head_mem hA)
      by_contra hneg
      push Not at hneg
      nlinarith [mul_pos_of_neg_of_neg hneg h2, mul_nonneg hor.le (neg_nonneg.2 hfX)]
theorem ZbM (l : SP) (hl : Zae (Zah l)) (z : Draw) (hg : gp l z) (hh : ZaE l z) (h : Bool) :
    reg (cut h z l) = reg l ∩ {x | Zaa h z x <= 0} := by
  have hconv := Zbh l hl z hg hh h
  obtain ⟨A, B, hA, hB, p, q, s, t, hr, hAn, hBp, hs0, hs1, ht0, ht1, hp, hq, hfp, hfq, hcut⟩ :=
    Zcz l hl z hg hh h
  obtain ⟨I, J, hJ, hL, hCe⟩ := ZdI A B hA hB (Zaa h z) hBp
  rw [ZbW hcut, <- ZbW hr]
  exact Zf9 h z hA hB (Za5 hr.symm hl) (Za5 hcut hconv) hAn hs0 hs1 ht0 ht1
    hp hq hfp hfq (by simp [Function.comp_def]) hL (hCe p q z.2 _)
lemma Zc5 (h : Bool) (z : Draw) (r : ℝ) (u w : Point) :
    Zaa h z (Zau (Zai (1 - r) u) (Zai r w)) =
      (1 - r) * Zaa h z u + r * Zaa h z w := by
  obtain ⟨α, β, γ, hf⟩ := ZaP h z
  simp only [hf, Zau, Zai]; ring
lemma ZgZ (h : Bool) (z : Draw) {C : SP} (hC : Zae (Zah C)) {p q : Point}
    (hv : ∀ v ∈ C, v.1 = q \/ v.1 = p \/ Zaa h z v.1 < 0)
    (hfp : Zaa h z p = 0) (hfq : Zaa h z q = 0) {X : Point} (hX : X ∈ reg C)
    (hfX : Zaa h z X = 0) : X ∈ Za6 p q := by
  obtain ⟨k, wA, wB, wC, hA, hB, hC', hsum, hXe0⟩ := Zbx hC hX
  obtain ⟨i0, i1, i2, hXe⟩ : ∃ i0 i1 i2 : Fin C.length, X = Zau (Zai wA (C.get i0).1)
      (Zau (Zai wB (C.get i1).1) (Zai wC (C.get i2).1)) := ⟨_, _, _, hXe0⟩
  obtain ⟨α, β, γ, hf⟩ := ZaP h z
  have hle : ∀ v ∈ C, Zaa h z v.1 <= 0 := by
    intro v hvC
    rcases hv v hvC with e | e | e
    . rw [e, hfq]
    . rw [e, hfp]
    . exact e.le
  have e0 : Zaa h z X = wA * Zaa h z (C.get i0).1 +
      (wB * Zaa h z (C.get i1).1 + wC * Zaa h z (C.get i2).1) := by
    rw [hXe]; simp only [hf, Zau, Zai]
    linear_combination (-γ) * hsum
  have g1 := Yh hA (hle _ (List.get_mem C i0))
  have g2 := Yh hB (hle _ (List.get_mem C i1))
  have g3 := Yh hC' (hle _ (List.get_mem C i2))
  rw [hfX] at e0
  have key : ∀ (w : ℝ) (i : Fin C.length), 0 <= w -> w * Zaa h z (C.get i).1 = 0 ->
      ∃ a b : ℝ, 0 <= a /\ 0 <= b /\ a + b = w /\ w * (C.get i).1.1 = a * p.1 + b * q.1 /\
        w * (C.get i).1.2 = a * p.2 + b * q.2 := by
    intro w i hw h0
    rcases hv _ (List.get_mem C i) with e | e | e
    . exact ⟨0, w, le_rfl, hw, by ring, by rw [e]; ring, by rw [e]; ring⟩
    . exact ⟨w, 0, hw, le_rfl, by ring, by rw [e]; ring, by rw [e]; ring⟩
    . have : w = 0 := by
        rcases mul_eq_zero.1 h0 with h1 | h1
        . exact h1
        . exact absurd h1 e.ne
      subst this
      exact ⟨0, 0, le_rfl, le_rfl, by ring, by ring, by ring⟩
  obtain ⟨a1, b1, ha1, hb1, hs1, hx1, hy1⟩ := key wA i0 hA (by linarith)
  obtain ⟨a2, b2, ha2, hb2, hs2, hx2, hy2⟩ := key wB i1 hB (by linarith)
  obtain ⟨a3, b3, ha3, hb3, hs3, hx3, hy3⟩ := key wC i2 hC' (by linarith)
  refine ⟨b1 + b2 + b3, ⟨by linarith, by linarith⟩, ?_⟩
  have e4 : 1 - (b1 + b2 + b3) = a1 + a2 + a3 := by linarith
  rw [hXe, e4]
  simp only [Zau, Zai]
  ext
  . dsimp only; linear_combination hx1 + hx2 + hx3
  . dsimp only; linear_combination hy1 + hy2 + hy3
lemma ZgG {u w : Point} {s : ℝ} (hs0 : 0 <= s) (hs1 : s <= 1) {X : Point}
    (hX : X ∈ Za6 u (Zau (Zai (1 - s) u) (Zai s w))) : X ∈ Za6 u w := by
  obtain ⟨r, ⟨hr0, hr1⟩, rfl⟩ := hX
  refine ⟨r * s, ⟨mul_nonneg hr0 hs0, by nlinarith⟩, ?_⟩
  ext <;> simp only [Zau, Zai] <;> ring
lemma Zgw {u w : Point} {t : ℝ} (ht0 : 0 <= t) (ht1 : t <= 1) {X : Point}
    (hX : X ∈ Za6 (Zau (Zai (1 - t) u) (Zai t w)) w) : X ∈ Za6 u w := by
  obtain ⟨r, ⟨hr0, hr1⟩, rfl⟩ := hX
  refine ⟨t + r * (1 - t), ⟨by nlinarith, by nlinarith⟩, ?_⟩
  ext <;> simp only [Zau, Zai] <;> ring
theorem Zf3 (l : SP) (hl : Zae (Zah l)) (z : Draw) (hg : gp l z) (hh : ZaE l z) (h : Bool)
    (C : Cell) (hC : Zbq (Zah l) C) :
    Zbq (Zah (cut h z l)) (add C (wall z (if h then -1 else 1))) := by
  have hside : ∀ x, side (wall z (if h then -1 else 1)) x = Zaa h z x := by
    intro x; unfold side wall Zaa normalCoord; ring
  have hregadd : region (add C (wall z (if h then -1 else 1))) = region C ∩ {x | Zaa h z x <= 0} := by
    ext x
    simp only [region, add, Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero,
      Fin.cons_succ, hside]
    exact and_comm
  have hr1 := ZbM l hl z hg hh h
  have hregC : region C = reg l := hC.1
  refine ⟨by rw [hregadd, hregC]; exact hr1.symm, ?_⟩
  have hblackadd : black (add C (wall z (if h then -1 else 1))) =
      {x | (x ∈ black C /\ Zaa h z x <= 0) \/ (x ∈ reg l /\ z.2 = true /\ Zaa h z x = 0)} := by
    ext x
    unfold black
    rw [hregadd, hregC]
    simp only [add, Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.exists_fin_succ, Fin.cons_zero,
      Fin.cons_succ, hside]
    have : (wall z (if h then -1 else 1)).2.2.2 = z.2 := rfl
    rw [this]
    constructor
    . rintro ⟨⟨h1, h2⟩, h3 | h3⟩
      . exact Or.inr ⟨h1, h3⟩
      . exact Or.inl ⟨⟨h1, h3⟩, h2⟩
    . rintro (⟨⟨h1, h3⟩, h2⟩ | ⟨h1, h3⟩)
      . exact ⟨⟨h1, h2⟩, Or.inr h3⟩
      . exact ⟨⟨h1, h3.2.le⟩, Or.inl h3⟩
  rw [hblackadd, hC.2]
  have hconv := Zbh l hl z hg hh h
  obtain ⟨A, B, hA, hB, p, q, s, t, hr, hAn, hBp, hs0, hs1, ht0, ht1, hp, hq, hfp, hfq, hcut⟩ :=
    Zcz l hl z hg hh h
  obtain ⟨I, J, hJ, hL, hCe⟩ := ZdI A B hA hB (Zaa h z) hBp
  have hconv' := Za5 hcut hconv
  rw [Zdx hcut, <- Zdx hr, <- ZbW hr]
  rw [ZbW hcut, <- ZbW hr] at hr1
  have hCe' := hCe p q z.2 (Zax (Zag l))
  have hAl := hAn _ (List.getLast_mem hA)
  have hAh := hAn _ (List.head_mem hA)
  have hBl := hBp _ (List.getLast_mem hB)
  have hBh := hBp _ (List.head_mem hB)
  have hps : (1 - s) * Zaa h z (A.getLast hA).1 + s * Zaa h z (B.head hB).1 = 0 := by
    rw [<- Zc5, <- hp, hfp]
  have hqs : (1 - t) * Zaa h z (B.getLast hB).1 + t * Zaa h z (A.head hA).1 = 0 := by
    rw [<- Zc5, <- hq, hfq]
  ext X
  constructor
  . rintro (⟨hX, hfX⟩ | ⟨hX, hz, hfX⟩)
    . rw [Zch, hL] at hX
      rw [Zch, hCe']
      obtain ⟨e, he, hc, hXe⟩ := hX
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
      rcases he with ((he | rfl) | he) | rfl
      . exact ⟨e, by simp [he], hc, hXe⟩
      . refine ⟨((A.getLast hA).1, (A.getLast hA).2.1, p), by simp, hc, ?_⟩
        obtain ⟨r, ⟨hr0, hr1'⟩, rfl⟩ := hXe
        dsimp only at hfX ⊢
        rw [Zc5] at hfX
        have hrs : r <= s := by
          by_contra hlt
          push Not at hlt
          nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 (hAl.trans hBh))]
        refine ⟨r / s, ⟨div_nonneg hr0 hs0.le, (div_le_one hs0).2 hrs⟩, ?_⟩
        rw [hp]
        have hs0' := hs0.ne'
        ext <;> simp only [Zau, Zai] <;> field_simp <;> ring
      . exfalso
        obtain ⟨h1, h2⟩ := hJ e he
        obtain ⟨r, ⟨hr0, hr1'⟩, rfl⟩ := hXe
        rw [Zc5] at hfX
        rcases hr0.eq_or_lt with rfl | hr0
        . linarith
        . linarith [mul_pos hr0 h2, mul_nonneg (sub_nonneg.2 hr1') h1.le]
      . refine ⟨(q, (B.getLast hB).2.1, (A.head hA).1), by simp, hc, ?_⟩
        obtain ⟨r, ⟨hr0, hr1'⟩, rfl⟩ := hXe
        dsimp only at hfX ⊢
        rw [Zc5] at hfX
        have hrs : t <= r := by
          by_contra hlt
          push Not at hlt
          nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 (hAh.trans hBl))]
        have ht1' : 0 < 1 - t := by linarith
        refine ⟨(r - t) / (1 - t), ⟨div_nonneg (by linarith) ht1'.le, (div_le_one ht1').2 (by linarith)⟩, ?_⟩
        rw [hq]
        have ht0' := ht1'.ne'
        ext <;> simp only [Zau, Zai] <;> field_simp <;> ring
    . rw [Zch, hCe']
      refine ⟨(p, z.2, q), by simp, hz, ZgZ h z hconv' ?_ hfp hfq (hr1 ▸ ⟨hX, hfX.le⟩) hfX⟩
      intro v hv
      simp only [Yl, List.map_cons, List.map_append, List.mem_cons, List.mem_append,
        List.mem_map, List.map_nil, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | ⟨y, hy, rfl⟩ | rfl
      . exact Or.inl rfl
      . exact Or.inr (Or.inr (hAn y hy))
      . exact Or.inr (Or.inl rfl)
  . intro hX
    have hXr : X ∈ reg (A ++ B) ∩ {x | Zaa h z x <= 0} := by
      rw [<- hr1]
      simp only [ZaY, Set.mem_iUnion] at hX
      obtain ⟨i, _, hi⟩ := hX
      exact Zbi hconv' i hi
    rw [Zch, hCe'] at hX
    obtain ⟨e, he, hc, hXe⟩ := hX
    simp only [Yl, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
    rw [Zch, hL]
    rcases he with rfl | he | rfl | rfl
    . refine Or.inl ⟨⟨((B.getLast hB).1, (B.getLast hB).2.1, (A.head hA).1), by simp, hc, ?_⟩, hXr.2⟩
      dsimp only at hXe ⊢
      rw [hq] at hXe
      exact Zgw ht0.le ht1.le hXe
    . exact Or.inl ⟨⟨e, by simp [he], hc, hXe⟩, hXr.2⟩
    . refine Or.inl ⟨⟨((A.getLast hA).1, (A.getLast hA).2.1, (B.head hB).1), by simp, hc, ?_⟩, hXr.2⟩
      dsimp only at hXe ⊢
      rw [hp] at hXe
      exact ZgG hs0.le hs1.le hXe
    . refine Or.inr ⟨hXr.1, hc, ?_⟩
      obtain ⟨r, _, rfl⟩ := hXe
      dsimp only
      rw [Zc5, hfp, hfq]; ring
def Za1 : Id -> List Id -> ℕ
  | _, [] => 0
  | x, y :: l => (if x.1 = y.1 then 0 else 1) + Za1 y l
def E_R (p q : Id) : Prop := p.1 = q.1 -> p = q
lemma ZcS (l m : List Id) (a x : Id) :
    Za1 x (l ++ a :: m) = Za1 x (l ++ [a]) + Za1 a m := by
  induction l generalizing x with
  | nil => simp [Za1]
  | cons y l ih => simp only [Yl, Za1, ih]; omega
lemma Zhi (f : Id -> Id) (hf : ∀ x, (f x).1 = x.1) (l : List Id) (x : Id) :
    Za1 (f x) (l.map f) = Za1 x l := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => simp only [List.map_cons, Za1, ih, hf]
lemma Zeh (l : List Id) (x y : Id) :
    Za1 x (l ++ [y]) % 2 = if x.1 = y.1 then 0 else 1 := by
  induction l generalizing x with
  | nil => simp only [List.nil_append, Za1]; split_ifs <;> rfl
  | cons z l ih =>
    have h := ih z
    simp only [Yl, Za1]
    rcases x with ⟨x, i⟩; rcases y with ⟨y, j⟩; rcases z with ⟨z, m⟩
    cases x <;> cases y <;> cases z <;> split_ifs at h ⊢ <;> first | omega | simp_all
lemma ZjA (l : List Id) (x y : Id) :
    (((x :: l).zip (l ++ [y])).filter (fun p => p.1.1 != p.2.1)).length = Za1 x (l ++ [y]) := by
  induction l generalizing x with
  | nil =>
    rcases x with ⟨x, i⟩; rcases y with ⟨y, j⟩
    cases x <;> cases y <;> simp [Za1]
  | cons z l ih =>
    have h := ih z
    rw [Yl, List.zip_cons_cons, List.filter_cons]
    simp only [Za1]
    rw [<- h]
    rcases x with ⟨x, i⟩; rcases z with ⟨z, j⟩
    cases x <;> cases z <;> simp <;> omega
lemma Zh0 (l : List Id) (x y : Id) :
    (∀ p ∈ (x :: l).zip (l ++ [y]), p.1.1 = p.2.1 -> p.1 = p.2) ↔
      List.IsChain E_R (x :: (l ++ [y])) := by
  induction l generalizing x with
  | nil => simp [E_R]
  | cons z l ih =>
    rw [Yl, List.zip_cons_cons, List.isChain_cons_cons, <- ih z, List.forall_mem_cons]
    rfl
lemma Zjr (l : List Id) (y : Id) : tr (l ++ [y]) = Za1 y (l ++ [y]) := by
  cases l with
  | nil => simp [tr, Za1]
  | cons x l =>
    have h := ZjA (l ++ [y]) x x
    have h2 : (x :: l ++ [y]).rotate 1 = (l ++ [y]) ++ [x] := by simp
    unfold tr
    rw [h2, Yl, h, List.append_assoc, List.singleton_append, ZcS]
    simp only [Za1]
    omega
lemma ZhT (l : List Id) (y : Id) :
    ZdQ (l ++ [y]) ↔ List.IsChain E_R (y :: (l ++ [y])) := by
  cases l with
  | nil => simp [ZdQ, E_R]
  | cons x l =>
    have h := Zh0 (l ++ [y]) x x
    have h2 : (x :: l ++ [y]).rotate 1 = (l ++ [y]) ++ [x] := by simp
    unfold ZdQ
    rw [h2, Yl, h, List.append_assoc, List.singleton_append,
      <- Yl, List.isChain_split]
    simp only [Yl, List.isChain_cons_cons, List.isChain_singleton, and_true]
    tauto
lemma Zbr (c : Bool) (a b x : Id) : (ZaJ c a b x).1 = x.1 := by
  unfold ZaJ
  split_ifs with h
  . rw [h.2.2, h.1, h.2.1]
  . rfl
lemma Zb2 (c : Bool) (a b : Id) (k : ℕ) : (Zaw c a b k).1 = c := by
  unfold Zaw
  split_ifs with h h' <;> first | assumption | rfl
lemma Zfc (c : Bool) (a b : Id) (k : ℕ) (w : List Id) :
    Zaq c a b k w =
      (b :: w).map (ZaJ c a b) ++ [ZaJ c a b (Zaw c a b k)] := by
  simp [Zaq]
lemma Zc7 (c : Bool) (a b : Id) (k : ℕ) (l : List Id) :
    tr (Zaq c a b k (l ++ [a])) =
      Za1 b (l ++ [a]) + (if a.1 = c then 0 else 1) + (if b.1 = c then 0 else 1) := by
  rw [Zfc, Zjr]
  have h : (b :: (l ++ [a])).map (ZaJ c a b) ++ [ZaJ c a b (Zaw c a b k)] =
      (b :: (l ++ a :: [Zaw c a b k])).map (ZaJ c a b) := by simp
  rw [h, Zhi _ (Zbr c a b)]
  simp only [Za1]
  rw [ZcS]
  simp only [Za1, Zb2, eq_comm (a := c)]
  omega
lemma Zf2 (c : Bool) (a b : Id) (k : ℕ) (l : List Id)
    (h : List.IsChain E_R (b :: (l ++ [a]))) : ZdQ (Zaq c a b k (l ++ [a])) := by
  rw [Zfc, ZhT]
  have h1 : (b :: (l ++ [a])).map (ZaJ c a b) ++ [ZaJ c a b (Zaw c a b k)] =
      (b :: (l ++ a :: [Zaw c a b k])).map (ZaJ c a b) := by simp
  rw [h1, <- List.map_cons]
  have hR : ∀ x y, E_R x y -> E_R (ZaJ c a b x) (ZaJ c a b y) := by
    intro x y hxy hc
    rw [Zbr, Zbr] at hc
    rw [hxy hc]
  have e1 : E_R (ZaJ c a b (Zaw c a b k)) (ZaJ c a b b) := by
    intro hc
    rw [Zbr, Zbr, Zb2] at hc
    have h2 := hc.symm
    by_cases h1 : a.1 = c <;> simp [ZaJ, Zaw, h1, h2]
  have e2 : E_R (ZaJ c a b a) (ZaJ c a b (Zaw c a b k)) := by
    intro hc
    rw [Zbr, Zbr, Zb2] at hc
    have hch : Zaw c a b k = a := by simp [Zaw, hc]
    rw [hch]
  have h2 := List.isChain_map_of_isChain (ZaJ c a b) hR h
  rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
  refine ⟨e1, ?_⟩
  rw [List.map_append, List.map_cons, <- Yl, List.isChain_split]
  refine ⟨by rw [List.map_cons, List.map_append, List.map_singleton] at h2; exact h2, ?_⟩
  rw [List.map_singleton, List.isChain_pair]
  exact e2
lemma Zcd (c : Bool) (a b : Id) (k : ℕ) (w : List Id) (ha : a ∈ w)
    (hw : ∀ x ∈ w, x.2 < k) (hb : b.2 < k) :
    (Zaq c a b k w).toFinset.card + (if a.1 = c /\ b.1 = c /\ a ≠ b then 1 else 0) =
      (insert b w.toFinset).card + (if a.1 ≠ c /\ b.1 ≠ c then 1 else 0) := by
  have h0 : (Zaq c a b k w).toFinset =
      (insert (Zaw c a b k) (insert b w.toFinset)).image (ZaJ c a b) := by
    ext x
    simp only [Zaq, List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.mem_insert,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    . rintro ⟨y, hy, rfl⟩; exact ⟨y, by tauto, rfl⟩
    . rintro ⟨y, hy, rfl⟩; exact ⟨y, by tauto, rfl⟩
  have haw : a ∈ w.toFinset := by simpa using ha
  rw [h0]
  by_cases h1 : a.1 = c <;> by_cases h2 : b.1 = c
  . have hch : Zaw c a b k = a := by simp [Zaw, h1]
    rw [hch, Finset.insert_eq_of_mem (Finset.mem_insert_of_mem haw)]
    by_cases hab : a = b
    . have : (insert b w.toFinset).image (ZaJ c a b) = insert b w.toFinset := by
        conv_rhs => rw [<- Finset.image_id (s := insert b w.toFinset)]
        refine Finset.image_congr ?_
        intro x _
        unfold ZaJ
        split_ifs with h
        . rw [h.2.2, hab]; rfl
        . rfl
      rw [this, if_neg (fun h => h.2.2 hab), if_neg (fun h => h.1 h1)]
    . have : (insert b w.toFinset).image (ZaJ c a b) = (insert b w.toFinset).erase b := by
        ext x
        simp only [Finset.mem_image, Finset.mem_erase, ZaJ, h1, h2, true_and]
        constructor
        . rintro ⟨y, hy, rfl⟩
          split_ifs with h
          . exact ⟨hab, Finset.mem_insert_of_mem haw⟩
          . exact ⟨h, hy⟩
        . rintro ⟨hx, hx'⟩
          exact ⟨x, hx', by simp [hx]⟩
      rw [this]
      have := Finset.card_erase_add_one (Finset.mem_insert_self b w.toFinset)
      rw [if_pos ⟨h1, h2, hab⟩, if_neg (fun h => h.1 h1), this, add_zero]
  all_goals
    have hid : ZaJ c a b = id := by
      funext x; simp [ZaJ, h1, h2]
    rw [hid, Finset.image_id]
  . have hch : Zaw c a b k = a := by simp [Zaw, h1]
    rw [hch, Finset.insert_eq_of_mem (Finset.mem_insert_of_mem haw)]
    simp [h1, h2]
  . have hch : Zaw c a b k = b := by simp [Zaw, h1, h2]
    rw [hch, Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
    simp [h1, h2]
  . have hch : Zaw c a b k = (c, k) := by simp [Zaw, h1, h2]
    have hn : (c, k) ∉ insert b w.toFinset := by
      simp only [Finset.mem_insert, List.mem_toFinset, not_or]
      exact ⟨fun h => by rw [<- h] at hb; exact lt_irrefl _ hb, fun h => lt_irrefl _ (hw _ h)⟩
    rw [hch, Finset.card_insert_of_notMem hn]
    simp [h1, h2]
lemma Zfz (a b : Id) (W V : Finset Id) (ha : a ∈ W) (hb : b ∈ V) :
    (insert b W).card + (insert a V).card =
      (W ∪ V).card + (((W ∩ V).erase a).erase b).card + (if a = b then 1 else 2) := by
  have h1 : insert b W ∪ insert a V = W ∪ V := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert]
    constructor
    . rintro ((rfl | h) | (rfl | h)) <;> tauto
    . tauto
  have h2 : insert b W ∩ insert a V = insert a (insert b (((W ∩ V).erase a).erase b)) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    by_cases hxa : x = a
    . subst hxa; tauto
    . by_cases hxb : x = b
      . subst hxb; tauto
      . tauto
  rw [<- Finset.card_union_add_card_inter, h1, h2, add_assoc]
  congr 1
  by_cases hab : a = b
  . subst hab
    rw [Finset.insert_idem, Finset.card_insert_of_notMem (by simp)]
    simp
  . rw [Finset.card_insert_of_notMem (by simp [hab]), Finset.card_insert_of_notMem (by simp)]
    simp [hab]
theorem ZcX (α β : List Id) (hα : α ≠ []) (hβ : β ≠ []) (k : ℕ) (hk : ∀ x ∈ α ++ β, x.2 < k)
    (hadj : ZdQ (α ++ β)) (hchi : 2 <= Zbj (α ++ β)) :
    (∀ c, ZdQ (Zaq c (α.getLast hα) (β.getLast hβ) k α)) /\
    2 <= ∑ c : Bool, ((if 2 <= Zbj (Zaq c (α.getLast hα) (β.getLast hβ) k α) then 1 else 0) +
        (if 2 <= Zbj (Zaq c (β.getLast hβ) (α.getLast hα) k β) then 1 else 0) : ℕ) /\
    ((∃ x ∈ α, x ∈ β /\ x ≠ α.getLast hα /\ x ≠ β.getLast hβ) ->
      (∃ c, 2 <= Zbj (Zaq c (α.getLast hα) (β.getLast hβ) k α) /\
        2 <= Zbj (Zaq c (β.getLast hβ) (α.getLast hα) k β)) ->
      3 <= ∑ c : Bool, ((if 2 <= Zbj (Zaq c (α.getLast hα) (β.getLast hβ) k α) then 1 else 0) +
        (if 2 <= Zbj (Zaq c (β.getLast hβ) (α.getLast hα) k β) then 1 else 0) : ℕ)) := by
  obtain ⟨α', a, rfl⟩ := (List.eq_nil_or_concat' α).resolve_left hα
  obtain ⟨β', b, rfl⟩ := (List.eq_nil_or_concat' β).resolve_left hβ
  simp only [List.getLast_append_singleton]
  have hka : ∀ x ∈ α' ++ [a], x.2 < k := fun x hx => hk x (List.mem_append_left _ hx)
  have hkb : ∀ x ∈ β' ++ [b], x.2 < k := fun x hx => hk x (List.mem_append_right _ hx)
  have haa : a ∈ α' ++ [a] := by simp
  have hbb : b ∈ β' ++ [b] := by simp
  have hch : List.IsChain E_R (b :: (α' ++ [a])) := by
    rw [<- List.append_assoc, ZhT, List.append_assoc, List.append_assoc, List.singleton_append,
      <- Yl, List.isChain_split] at hadj
    simpa using hadj.1
  have htr : tr ((α' ++ [a]) ++ (β' ++ [b])) = Za1 b (α' ++ [a]) + Za1 a (β' ++ [b]) := by
    rw [<- List.append_assoc, Zjr, List.append_assoc, List.append_assoc, List.singleton_append,
      ZcS]
  have hI := Zfz a b (α' ++ [a]).toFinset (β' ++ [b]).toFinset (by simp) (by simp)
  rw [<- List.toFinset_append] at hI
  have hpa := Zeh α' b a
  have hpb := Zeh β' a b
  have hs : (∃ x ∈ α' ++ [a], x ∈ β' ++ [b] /\ x ≠ a /\ x ≠ b) ->
      1 <= ((((α' ++ [a]).toFinset ∩ (β' ++ [b]).toFinset).erase a).erase b).card := by
    rintro ⟨x, h1, h2, h3, h4⟩
    refine Finset.card_pos.mpr ⟨x, ?_⟩
    simp only [Finset.mem_erase, Finset.mem_inter, List.mem_toFinset]
    exact ⟨h4, h3, h1, h2⟩
  have cA := fun c => Zcd c a b k _ haa hka (hkb b hbb)
  have cB := fun c => Zcd c b a k _ hbb hkb (hka a haa)
  have tA := fun c => Zc7 c a b k α'
  have tB := fun c => Zc7 c b a k β'
  refine ⟨fun c => Zf2 c a b k α' hch, ?_⟩
  unfold Zbj at hchi ⊢
  rw [htr] at hchi
  simp only [tA, tB, Fintype.sum_bool, Bool.exists_bool]
  have cAt := cA true
  have cAf := cA false
  have cBt := cB true
  have cBf := cB false
  clear cA cB tA tB hadj hch htr hk hka hkb haa hbb
  generalize (Zaq true a b k (α' ++ [a])).toFinset.card = At at *
  generalize (Zaq false a b k (α' ++ [a])).toFinset.card = Af at *
  generalize (Zaq true b a k (β' ++ [b])).toFinset.card = Bt at *
  generalize (Zaq false b a k (β' ++ [b])).toFinset.card = Bf at *
  generalize Za1 b (α' ++ [a]) = P at *
  generalize Za1 a (β' ++ [b]) = Q at *
  generalize ((((α' ++ [a]).toFinset ∩ (β' ++ [b]).toFinset).erase a).erase b).card = s at *
  generalize (insert b (α' ++ [a]).toFinset).card = A at *
  generalize (insert a (β' ++ [b]).toFinset).card = B at *
  generalize ((α' ++ [a]) ++ (β' ++ [b])).toFinset.card = K at *
  generalize (∃ x ∈ α' ++ [a], x ∈ β' ++ [b] /\ x ≠ a /\ x ≠ b) = S at *
  by_cases hab : a = b
  . subst hab
    rcases a with ⟨x, i⟩
    cases x <;> simp at cAt cAf cBt cBf hI hpa hpb hchi ⊢ <;>
      refine ⟨by split_ifs <;> omega, fun h1 h2 => ?_⟩ <;> have h3 := hs h1 <;>
      split_ifs <;> omega
  . have hba : b ≠ a := fun h => hab h.symm
    simp only [hab, hba, ne_eq, not_false_eq_true, and_true, if_false] at cAt cAf cBt cBf hI
    clear hab hba
    rcases a with ⟨x, i⟩
    rcases b with ⟨y, j⟩
    cases x <;> cases y <;> simp at cAt cAf cBt cBf hI hpa hpb hchi ⊢ <;>
      refine ⟨by split_ifs <;> omega, fun h1 h2 => ?_⟩ <;> have h3 := hs h1 <;>
      split_ifs <;> omega
theorem Zat (w w' : List Id) (h : w ~r w') : Zbj w = Zbj w' /\ (ZdQ w ↔ ZdQ w') /\ tr w = tr w' := by
  obtain ⟨n, rfl⟩ := h
  have hz : (w.rotate n).zip ((w.rotate n).rotate 1) = (w.zip (w.rotate 1)).rotate n := by
    rw [List.rotate_rotate, Nat.add_comm, <- List.rotate_rotate]
    exact (List.zipWith_rotate_distrib Prod.mk w (w.rotate 1) n (by simp)).symm
  have hp : List.Perm ((w.rotate n).zip ((w.rotate n).rotate 1)) (w.zip (w.rotate 1)) := by
    rw [hz]; exact List.rotate_perm _ _
  have ht : tr w = tr (w.rotate n) := (hp.filter _).length_eq.symm
  refine ⟨?_, ?_, ht⟩
  . unfold Zbj
    rw [ht, List.toFinset_eq_of_perm _ _ (List.rotate_perm w n)]
  . unfold ZdQ
    exact forall_congr' fun p => by rw [hp.mem_iff]
lemma Zhh (l : List Id) (x y : Id) (h : List.IsChain E_R (x :: (l ++ [y]))) :
    ((x :: (l ++ [y])).toFinset.erase y).card <= Za1 x (l ++ [y]) := by
  induction l generalizing x with
  | nil =>
    simp only [List.nil_append, List.isChain_pair, E_R] at h
    simp only [List.nil_append, Za1]
    split_ifs with hc
    . rw [h hc]; simp
    . have hsub : (x :: [y]).toFinset.erase y ⊆ ({x} : Finset Id) := by
        intro z; simp only [Finset.mem_erase, List.mem_toFinset, List.mem_cons,
          List.not_mem_nil, or_false, Finset.mem_singleton]; tauto
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      omega
  | cons z l ih =>
    rw [Yl, List.isChain_cons_cons] at h
    have h2 := ih z h.2
    simp only [Yl, Za1]
    split_ifs with hc
    . rw [h.1 hc, List.toFinset_cons, Finset.insert_eq_of_mem (by simp), zero_add]
      exact h2
    . rw [List.toFinset_cons]
      have hsub : (insert x (z :: (l ++ [y])).toFinset).erase y ⊆
          insert x ((z :: (l ++ [y])).toFinset.erase y) := by
        intro u; simp only [Finset.mem_erase, Finset.mem_insert]; tauto
      have h3 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      omega
lemma Zii (l : List Id) (x y : Id) (h : List.IsChain E_R (x :: (l ++ [y])))
    (h1 : 1 <= Za1 x (l ++ [y])) :
    (((x :: (l ++ [y])).toFinset.erase y).erase x).card + 1 <= Za1 x (l ++ [y]) := by
  induction l generalizing x with
  | nil =>
    have : (((x :: ([] ++ [y])).toFinset.erase y).erase x) = ∅ := by
      ext z; simp; tauto
    rw [this]; simpa using h1
  | cons z l ih =>
    rw [Yl, List.isChain_cons_cons] at h
    simp only [Yl, Za1] at h1 ⊢
    split_ifs at h1 ⊢ with hc
    . have hxz := h.1 hc
      subst hxz
      rw [List.toFinset_cons, Finset.insert_eq_of_mem (by simp), zero_add]
      exact ih x h.2 (by omega)
    . have h2 := Zhh l z y h.2
      have : ((x :: z :: (l ++ [y])).toFinset.erase y).erase x ⊆
          (z :: (l ++ [y])).toFinset.erase y := by
        intro u; simp only [Finset.mem_erase, List.mem_toFinset, List.mem_cons]; tauto
      have := Finset.card_le_card this
      omega
lemma ZiX (w : List Id) (h : Zht w) : 4 <= tr w := by
  obtain ⟨h1, h2⟩ := h
  rcases List.eq_nil_or_concat' w with rfl | ⟨l, y, rfl⟩
  . simp [Zbj, tr] at h2
  . rw [ZhT] at h1
    unfold Zbj at h2
    have hT : (y :: (l ++ [y])).toFinset = (l ++ [y]).toFinset := by
      rw [List.toFinset_cons, Finset.insert_eq_of_mem (by simp)]
    have hy : y ∈ (l ++ [y]).toFinset := by simp
    have c1 := Zhh l y y h1
    have c2 := Zii l y y h1
    rw [hT, Finset.card_erase_of_mem hy] at c1
    rw [hT, Finset.erase_idem, Finset.card_erase_of_mem hy] at c2
    rw [Zjr] at h2 ⊢
    omega
lemma Zfj {n : ℕ} (p : Fin n -> Prop) {hp : DecidablePred p} (q : Fin n -> Bool)
    (h : ∀ i, p i ↔ q i = true) :
    (Finset.univ.filter p).card = ((List.finRange n).filter q).length := by
  rw [<- List.toFinset_card_of_nodup ((List.nodup_finRange n).filter q)]
  congr 1
  ext i
  simp [h]
lemma ZdT (l : SP) : ZbX (Zah l) = tr (Zag l) := by
  have hz : (Zag l).zip ((Zag l).rotate 1) =
      (List.finRange l.length).map (fun i => ((l.get i).2,
        (l.get ⟨(i.1 + 1) % l.length, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩).2)) := by
    apply List.ext_getElem
    . simp [Zag]
    . intro i h1 h2
      simp [Zag, List.getElem_rotate]
  unfold tr
  rw [hz, List.filter_map, List.length_map]
  unfold ZbX
  refine Zfj (n := l.length) _ _ fun i => ?_
  simp [Zbz, Zad, Zal, Zah]
theorem Zgt (l : SP) (hl : Good l) (C : Cell) (hC : Zbq (Zah l) C) : alive C :=
  ZbJ hl.conv hC (by rw [ZdT]; exact ZiX _ hl.ids)
def ZbT (l : SP) (θ : ℝ) : ℝ := sInf ((fun x => normalCoord x θ) '' reg l)
def Zb6 (l : SP) (θ : ℝ) : ℝ := sSup ((fun x => normalCoord x θ) '' reg l)
def K_H (l : SP) : Set (ℝ × ℝ) := {q | q.1 ∈ Set.Ico 0 Real.pi /\ ZbT l q.1 < q.2 /\ q.2 < Zb6 l q.1}
lemma Zc0 (l : SP) (hl : Zae (Zah l)) {x : Point} (hx : x ∈ reg l) {α β c : ℝ}
    (h : ∀ i, α * (Zab (Zah l) i).1 + β * (Zab (Zah l) i).2 <= c) : α * x.1 + β * x.2 <= c :=
  Zar hl hx h
lemma Zeo (l : SP) (hl : Zae (Zah l)) {x : Point} (hx : x ∈ reg l) : ZaZ x := by
  have hv := hl.2.1
  have h1 := Zc0 l hl hx (α := 1) (β := 0) (c := 1 / 2) (fun i => by have := abs_le.mp (hv i).1; linarith)
  have h2 := Zc0 l hl hx (α := -1) (β := 0) (c := 1 / 2) (fun i => by have := abs_le.mp (hv i).1; linarith)
  have h3 := Zc0 l hl hx (α := 0) (β := 1) (c := 1 / 2) (fun i => by have := abs_le.mp (hv i).2; linarith)
  have h4 := Zc0 l hl hx (α := 0) (β := -1) (c := 1 / 2) (fun i => by have := abs_le.mp (hv i).2; linarith)
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
lemma ZfF (l : SP) : IsClosed (reg l) := by
  unfold reg Zbd
  rw [Set.ofPred_forall]
  refine isClosed_iInter (fun i => isClosed_le continuous_const ?_)
  unfold Zac Zaf; fun_prop
lemma Zap (l : SP) (hl : Zae (Zah l)) : IsCompact (reg l) := by
  refine (isCompact_Icc (a := ((-1/2, -1/2) : Point)) (b := (1/2, 1/2))).of_isClosed_subset (ZfF l) ?_
  intro x hx
  have h := Zeo l hl hx
  have h1 := abs_le.mp h.1
  have h2 := abs_le.mp h.2
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
lemma ZcN (l : SP) : Convex ℝ (reg l) := by
  intro x hx y hy a b ha hb hab
  intro i
  have h1 := hx i
  have h2 := hy i
  have e : Zac (Zaf (Zab (Zah l) (Zad (Zah l) i)) (Zab (Zah l) i))
      (Zaf (a • x + b • y) (Zab (Zah l) i)) =
      a * Zac (Zaf (Zab (Zah l) (Zad (Zah l) i)) (Zab (Zah l) i))
        (Zaf x (Zab (Zah l) i)) +
      b * Zac (Zaf (Zab (Zah l) (Zad (Zah l) i)) (Zab (Zah l) i))
        (Zaf y (Zab (Zah l) i)) := by
    have hb' : b = 1 - a := by linarith
    subst hb'
    simp only [Zac, Zaf, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e]; positivity
lemma Ze1 (l : SP) (hl : Zae (Zah l)) (i : Fin (Zah l).1) : Zab (Zah l) i ∈ reg l :=
  ZaA hl i
lemma Zb9 (l : SP) (hl : Zae (Zah l)) : (reg l).Nonempty :=
  ⟨_, Ze1 l hl ⟨0, by have := hl.1; omega⟩⟩
lemma Zbl (l : SP) (hl : Zae (Zah l)) (z : Draw) :
    ZaE l z ↔ ZbT l z.1.1 < z.1.2 /\ z.1.2 < Zb6 l z.1.1 := by
  have hc := Zap l hl
  constructor
  . rintro ⟨⟨i, hi⟩, j, hj⟩
    exact ⟨(Zcs hc (Ze1 l hl i) _).trans_lt hi, hj.trans_le (ZcF hc (Ze1 l hl j) _)⟩
  . rintro ⟨h1, h2⟩
    constructor
    . by_contra hcon
      push Not at hcon
      have : z.1.2 <= ZbT l z.1.1 := by
        refine le_csInf ((Zb9 l hl).image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        have := Zc0 l hl hx (α := -Real.cos z.1.1) (β := -Real.sin z.1.1) (c := -z.1.2)
          (fun i => by have := hcon i; unfold normalCoord at this; linarith)
        simp only [normalCoord]; linarith
      linarith
    . by_contra hcon
      push Not at hcon
      have : Zb6 l z.1.1 <= z.1.2 := by
        refine csSup_le ((Zb9 l hl).image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        have := Zc0 l hl hx (α := Real.cos z.1.1) (β := Real.sin z.1.1) (c := z.1.2)
          (fun i => by have := hcon i; unfold normalCoord at this; linarith)
        simp only [normalCoord]; linarith
      linarith
lemma ZdS {x : Point} (hx : ZaZ x) (θ : ℝ) :
    |normalCoord x θ| <= (|Real.cos θ| + |Real.sin θ|) / 2 := by
  unfold normalCoord
  have h1 := Yd hx.1 (abs_nonneg (Real.cos θ))
  have h2 := Yd hx.2 (abs_nonneg (Real.sin θ))
  rw [<- abs_mul] at h1 h2
  have := abs_add_le (x.1 * Real.cos θ) (x.2 * Real.sin θ)
  linarith
lemma ZdC (l : SP) (hl : Zae (Zah l)) : Continuous (ZbT l) := by
  have h : Continuous ↿(fun (θ : ℝ) (x : Point) => normalCoord x θ) := by
    show Continuous (fun p : ℝ × Point => normalCoord p.2 p.1)
    unfold normalCoord; fun_prop
  exact (Zap l hl).continuous_sInf h
lemma Zdw (l : SP) (hl : Zae (Zah l)) : Continuous (Zb6 l) := by
  have h : Continuous ↿(fun (θ : ℝ) (x : Point) => normalCoord x θ) := by
    show Continuous (fun p : ℝ × Point => normalCoord p.2 p.1)
    unfold normalCoord; fun_prop
  exact (Zap l hl).continuous_sSup h
lemma Ze5 (l : SP) (hl : Zae (Zah l)) (θ : ℝ) : ZbT l θ <= Zb6 l θ := by
  have := ZaC (Zap l hl) θ
  unfold wid at this; unfold ZbT Zb6; linarith
lemma Zfk (l : SP) (hl : Zae (Zah l)) : K_H l ⊆ lineWindow := by
  rintro ⟨θ, t⟩ ⟨h0, h1, h2⟩
  refine ⟨h0, ?_⟩
  have hc := Zap l hl
  obtain ⟨p, hp, hp'⟩ := hc.exists_sInf_image_eq (Zb9 l hl) (ZbH θ).continuousOn
  obtain ⟨q, hq, hq'⟩ := hc.exists_sSup_image_eq (Zb9 l hl) (ZbH θ).continuousOn
  have h3 := abs_le.mp (ZdS (Zeo l hl hp) θ)
  have h4 := abs_le.mp (ZdS (Zeo l hl hq) θ)
  simp only [ZbT, Zb6] at h1 h2
  rw [hp'] at h1; rw [hq'] at h2
  exact abs_lt.mpr ⟨by dsimp only at *; linarith, by dsimp only at *; linarith⟩
lemma ZcY (l : SP) (hl : Zae (Zah l)) : MeasurableSet (K_H l) := by
  have h1 : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Set.Ico 0 Real.pi} := measurable_fst measurableSet_Ico
  have h2 : MeasurableSet {q : ℝ × ℝ | ZbT l q.1 < q.2} :=
    Yk ((ZdC l hl).measurable.comp measurable_fst) measurable_snd
  have h3 : MeasurableSet {q : ℝ × ℝ | q.2 < Zb6 l q.1} :=
    Yk measurable_snd ((Zdw l hl).measurable.comp measurable_fst)
  exact h1.inter (h2.inter h3)
lemma Ze7 (l : SP) (hl : Zae (Zah l)) :
    marks.restrict {z | ZaE l z} =
      ((ENNReal.ofReal (1 / 4)) • volume.restrict (K_H l)).prod (PMF.uniformOfFintype Bool).toMeasure := by
  have hset : {z : Draw | ZaE l z} = {q : ℝ × ℝ | ZbT l q.1 < q.2 /\ q.2 < Zb6 l q.1} ×ˢ (Set.univ : Set Bool) := by
    ext z; simp [Zbl l hl z]
  have hm : MeasurableSet {q : ℝ × ℝ | ZbT l q.1 < q.2 /\ q.2 < Zb6 l q.1} :=
    (Yk ((ZdC l hl).measurable.comp measurable_fst) measurable_snd).inter
      (Yk measurable_snd ((Zdw l hl).measurable.comp measurable_fst))
  have : IsProbabilityMeasure lines := Zay
  rw [hset]
  unfold marks
  rw [<- Measure.prod_restrict, Measure.restrict_univ]
  congr 1
  unfold lines ProbabilityTheory.cond
  rw [Measure.restrict_smul, ZaG, Measure.restrict_restrict hm]
  congr 1
  . rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  . congr 1
    ext q
    constructor
    . rintro ⟨h1, h2⟩; exact ⟨h2.1, h1⟩
    . intro h; exact ⟨h.2, Zfk l hl h⟩
lemma ZhB (l : SP) (hl : Zae (Zah l)) (G : Draw -> ℝ) (hG : IntegrableOn G {z | ZaE l z} marks) :
    ∫ z in {z | ZaE l z}, G z ∂marks = (1 / 8) * ∫ q in K_H l, (G (q, true) + G (q, false)) := by
  unfold IntegrableOn at hG
  rw [Ze7 l hl] at hG ⊢
  rw [integral_prod _ hG, integral_smul_measure]
  simp only [ZbL, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by norm_num), integral_div]
  ring
lemma ZcW (l : SP) (hl : Zae (Zah l)) : volume (K_H l) ≠ ⊤ :=
  ((measure_mono (Zfk l hl)).trans_lt (by rw [ZaG]; exact ENNReal.ofNat_lt_top)).ne
lemma Zgn (l : SP) (hl : Zae (Zah l)) (g : ℝ × ℝ -> ℝ) (hg : IntegrableOn g (K_H l)) :
    ∫ q in K_H l, g q = ∫ θ in (0 : ℝ)..Real.pi, ∫ t in (ZbT l θ)..(Zb6 l θ), g (θ, t) := by
  rw [<- integral_indicator (ZcY l hl), Measure.volume_eq_prod, integral_prod _
    (by rw [<- Measure.volume_eq_prod]; exact (integrable_indicator_iff (ZcY l hl)).mpr hg),
    intervalIntegral.integral_of_le Real.pi_pos.le, <- integral_Ico_eq_integral_Ioc,
    <- integral_indicator measurableSet_Ico]
  refine integral_congr_ae (Yc (fun θ => ?_))
  by_cases hθ : θ ∈ Set.Ico 0 Real.pi
  . simp only [Set.indicator_of_mem hθ]
    rw [intervalIntegral.integral_of_le (Ze5 l hl θ), integral_Ioc_eq_integral_Ioo,
      <- integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Yc (fun t => ?_))
    by_cases ht : t ∈ Set.Ioo (ZbT l θ) (Zb6 l θ)
    . have : (θ, t) ∈ K_H l := ⟨hθ, ht.1, ht.2⟩
      simp only [Set.indicator_of_mem this, Set.indicator_of_mem ht]
    . have : (θ, t) ∉ K_H l := fun h => ht ⟨h.2.1, h.2.2⟩
      simp only [Set.indicator_of_notMem this, Set.indicator_of_notMem ht]
  . simp only [Set.indicator_of_notMem hθ]
    have : ∀ t, (K_H l).indicator g (θ, t) = 0 := fun t => Set.indicator_of_notMem (fun h => hθ h.1) _
    simp [this]
lemma ZhC (l : SP) (hl : Zae (Zah l)) : volume.real (K_H l) = Zam (reg l) := by
  have h := Zgn l hl (fun _ => 1) (integrableOn_const (ZcW l hl))
  simp only [integral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const, measureReal_restrict_apply_univ] at h
  rw [h]; rfl
lemma Zbb (l : SP) (hl : Zae (Zah l)) : MeasurableSet {z | ZaE l z} := by
  have : {z | ZaE l z} = (fun z : Draw => (l, z)) ⁻¹' {p : SP × Draw | ZaE p.1 p.2} := rfl
  rw [this]
  exact measurable_prodMk_left ZcP
lemma Zcy (l : SP) (hl : Zae (Zah l)) : marks.real {z | ZaE l z} = Zam (reg l) / 4 := by
  have : IsProbabilityMeasure marks := Zak
  have h := ZhB l hl (fun _ => 1) (integrableOn_const (measure_ne_top _ _))
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ, ZhC l hl] at h
  linarith
lemma ZhN (a b : ℝ) : ∫ θ in (0 : ℝ)..Real.pi, (a * Real.cos θ + b * Real.sin θ) ^ 2 = (a ^ 2 + b ^ 2) * (Real.pi / 2) := by
  have h1 : ∀ θ : ℝ, (a * Real.cos θ + b * Real.sin θ) ^ 2 =
      a ^ 2 * Real.cos θ ^ 2 + (2 * a * b) * (Real.sin θ * Real.cos θ) + b ^ 2 * Real.sin θ ^ 2 := by intro θ; ring
  simp_rw [h1]
  have c1 : Continuous (fun θ : ℝ => a ^ 2 * Real.cos θ ^ 2) := by fun_prop
  have c2 : Continuous (fun θ : ℝ => (2 * a * b) * (Real.sin θ * Real.cos θ)) := by fun_prop
  have c3 : Continuous (fun θ : ℝ => b ^ 2 * Real.sin θ ^ 2) := by fun_prop
  have c12 : Continuous (fun θ : ℝ => a ^ 2 * Real.cos θ ^ 2 + (2 * a * b) * (Real.sin θ * Real.cos θ)) := c1.add c2
  rw [intervalIntegral.integral_add (c12.intervalIntegrable _ _) (c3.intervalIntegrable _ _),
    intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_sq, integral_sin_sq, integral_sin_mul_cos₁]
  simp; ring
lemma Za9 {K : Set Point} (hK : IsCompact K) {p q : Point} (hp : p ∈ K) (hq : q ∈ K) :
    Zao p q <= Zam K := by
  set a := p.1 - q.1 with ha
  set b := p.2 - q.2 with hb
  set d := Zao p q with hd
  have hd2 : d ^ 2 = a ^ 2 + b ^ 2 := by
    rw [hd]; unfold Zao; rw [Real.sq_sqrt (by positivity)]
  have hd0 : 0 <= d := Real.sqrt_nonneg _
  rcases hd0.eq_or_lt with h0 | hpos
  . rw [<- h0]; exact Zbg hK
  have hle : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, (a * Real.cos θ + b * Real.sin θ) ^ 2 / d <= wid K θ := by
    intro θ _
    have h1 : a * Real.cos θ + b * Real.sin θ <= wid K θ := by
      have := ZaX hK hp hq θ
      unfold normalCoord at this; rw [ha, hb]; linarith
    have h2 : -(a * Real.cos θ + b * Real.sin θ) <= wid K θ := by
      have := ZaX hK hq hp θ
      unfold normalCoord at this; rw [ha, hb]; linarith
    have h3 : (a * Real.cos θ + b * Real.sin θ) ^ 2 <= d ^ 2 := by
      rw [hd2]
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (a * Real.sin θ - b * Real.cos θ)]
    have h4 : |a * Real.cos θ + b * Real.sin θ| <= d := abs_le_of_sq_le_sq h3 hd0
    have h5 : |a * Real.cos θ + b * Real.sin θ| <= wid K θ := abs_le'.mpr ⟨h1, h2⟩
    rw [div_le_iff₀ hpos, <- sq_abs]
    nlinarith [abs_nonneg (a * Real.cos θ + b * Real.sin θ)]
  have c4 : Continuous (fun θ : ℝ => (a * Real.cos θ + b * Real.sin θ) ^ 2 / d) := by fun_prop
  have h6 := intervalIntegral.integral_mono_on (μ := volume) Real.pi_pos.le
    (c4.intervalIntegrable 0 Real.pi) ((Zbf hK).intervalIntegrable 0 Real.pi) hle
  rw [intervalIntegral.integral_div, ZhN, <- hd2] at h6
  have h7 : d ^ 2 * (Real.pi / 2) / d = d * (Real.pi / 2) := by field_simp
  rw [h7] at h6
  have := Real.pi_gt_three
  change d <= ∫ θ in (0 : ℝ)..Real.pi, wid K θ
  nlinarith
lemma Zca {K : Set Point} (hK : IsCompact K) {p q : Point} (hp : p ∈ K) (hq : q ∈ K) (θ : ℝ) :
    normalCoord p θ - normalCoord q θ <= Zam K := by
  refine le_trans ?_ (Za9 hK hp hq)
  unfold Zao normalCoord
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg ((p.1 - q.1) * Real.sin θ - (p.2 - q.2) * Real.cos θ)]
lemma Zas (l : SP) (hl : Zae (Zah l)) : 0 < Zam (reg l) := by
  have h3 := hl.1
  have h := hl.2.2 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (Or.inl ⟨by simp, by simp⟩)
  refine lt_of_lt_of_le ?_ (Za9 (Zap l hl) (Ze1 l hl ⟨0, by omega⟩) (Ze1 l hl ⟨1, by omega⟩))
  unfold Zao
  refine Real.sqrt_pos.mpr ?_
  by_contra hcon
  push Not at hcon
  have h1 : (Zab (Zah l) ⟨0, by omega⟩).1 - (Zab (Zah l) ⟨1, by omega⟩).1 = 0 := by nlinarith [sq_nonneg ((Zab (Zah l) ⟨0, by omega⟩).1 - (Zab (Zah l) ⟨1, by omega⟩).1), sq_nonneg ((Zab (Zah l) ⟨0, by omega⟩).2 - (Zab (Zah l) ⟨1, by omega⟩).2)]
  have h2 : (Zab (Zah l) ⟨0, by omega⟩).2 - (Zab (Zah l) ⟨1, by omega⟩).2 = 0 := by nlinarith [sq_nonneg ((Zab (Zah l) ⟨0, by omega⟩).1 - (Zab (Zah l) ⟨1, by omega⟩).1), sq_nonneg ((Zab (Zah l) ⟨0, by omega⟩).2 - (Zab (Zah l) ⟨1, by omega⟩).2)]
  simp only [Zac, Zaf] at h
  have h1' : (Zab (Zah l) ⟨1, by omega⟩).1 - (Zab (Zah l) ⟨0, by omega⟩).1 = 0 := by linarith
  have h2' : (Zab (Zah l) ⟨1, by omega⟩).2 - (Zab (Zah l) ⟨0, by omega⟩).2 = 0 := by linarith
  rw [h1', h2'] at h
  simp at h
lemma Zg6 (l : SP) (hl : Zae (Zah l)) : Zam (reg l) <= 4 := by
  rw [<- ZhC l hl]
  have h := ENNReal.toReal_mono (by rw [ZaG]; exact ENNReal.ofNat_ne_top) (measure_mono (μ := volume) (Zfk l hl))
  rw [ZaG] at h
  simpa [Measure.real] using h
lemma ZfN (l : SP) (hl : Good l) (q : ℝ × ℝ) (hg : gp l (q, true)) (hh : ZaE l (q, true)) :
    (2 : ℝ) <= Zaj (fun _ => 1) l (q, true) + Zaj (fun _ => 1) l (q, false) := by
  obtain ⟨h0, hn, hp⟩ := Zec l (q, true) hg hh true
  obtain ⟨A, B, hA, hB, hr, hAn, hBp⟩ := Zfn true (q, true) l ((ZaK l).mp hl.conv).2.2 h0 hn hp
  have hsv : ∀ (c : Bool) (x : Point), Zaa true (q, c) x = Zaa true (q, true) x := fun _ _ => rfl
  have hsv' : ∀ (c : Bool) (x : Point), Zaa false (q, c) x = - Zaa true (q, true) x := by
    intro c x; simp [Zaa]
  have hids : Zag A ++ Zag B ~r Zag l := by
    have := hr.map Prod.snd
    simpa [Zag, List.map_append] using this
  have hA' : Zag A ≠ [] := by simpa [Zag] using hA
  have hB' : Zag B ≠ [] := by simpa [Zag] using hB
  have hfr : ∀ x ∈ Zag l, x.2 < Zax (Zag l) := by
    have key : ∀ (w : List Id), ∀ x ∈ w, x.2 <= (w.map Prod.snd).foldr max 0 := by
      intro w
      induction w with
      | nil => simp
      | cons y w ih =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        . simp
        . simpa using Or.inr (ih x hx)
    intro x hx
    exact Nat.lt_succ_of_le (key _ x hx)
  have ha : (A.getLast hA).2 = (Zag A).getLast hA' := by simp [Zag, List.getLast_map]
  have hb : (B.getLast hB).2 = (Zag B).getLast hB' := by simp [Zag, List.getLast_map]
  have hs := (ZcX (Zag A) (Zag B) hA' hB' (Zax (Zag l))
      (fun x hx => hfr x (hids.mem_iff.mp hx))
      ((Zat _ _ hids).2.1.mpr hl.ids.1)
      (by rw [(Zat _ _ hids).1]; exact hl.ids.2)).2.1
  have e1 : ∀ c : Bool, ZaW (cut true (q, c) l) ↔
      2 <= Zbj (Zaq c ((Zag A).getLast hA') ((Zag B).getLast hB') (Zax (Zag l)) (Zag A)) := by
    intro c
    have h := (ZaF true (q, c) l A B hA hB hr hAn hBp).map Prod.snd
    unfold ZaW
    have h' : Zag (cut true (q, c) l) ~r
        Zaq c ((Zag A).getLast hA') ((Zag B).getLast hB') (Zax (Zag l)) (Zag A) := by
      rw [<- ha, <- hb]
      simpa [Zag, Zaq, Function.comp_def] using h
    rw [(Zat _ _ h').1]
  have e2 : ∀ c : Bool, ZaW (cut false (q, c) l) ↔
      2 <= Zbj (Zaq c ((Zag B).getLast hB') ((Zag A).getLast hA') (Zax (Zag l)) (Zag B)) := by
    intro c
    have hr' : B ++ A ~r l := List.isRotated_append.trans hr
    have h := (ZaF false (q, c) l B A hB hA hr'
      (fun x hx => by rw [hsv' c]; have := hBp x hx; linarith)
      (fun x hx => by rw [hsv' c]; have := hAn x hx; linarith)).map Prod.snd
    unfold ZaW
    have h' : Zag (cut false (q, c) l) ~r
        Zaq c ((Zag B).getLast hB') ((Zag A).getLast hA') (Zax (Zag l)) (Zag B) := by
      rw [<- ha, <- hb]
      simpa [Zag, Zaq, Function.comp_def] using h
    rw [(Zat _ _ h').1]
  have hs' := (Nat.cast_le (α := ℝ)).mpr hs
  simp only [Fintype.sum_bool, <- e1, <- e2] at hs'
  unfold Zaj
  simp only [Fintype.sum_bool]
  push_cast at hs'
  linarith
lemma ZaO (l : SP) (hl : Good l) (z : Draw) (hg : gp l z) (hh : ZaE l z) (h : Bool)
    (hk : ZaW (cut h z l)) : Good (cut h z l) := by
  refine ⟨Zbh l hl.conv z hg hh h, ?_, hk⟩
  obtain ⟨A, B, hA, hB, hr, -, -, h1, h2⟩ := Ze2 l hl.conv z hg hh
  have hids : Zag A ++ Zag B ~r Zag l := by
    have := hr.map Prod.snd
    simpa [Zag, List.map_append] using this
  have hA' : Zag A ≠ [] := by simpa [Zag] using hA
  have hB' : Zag B ≠ [] := by simpa [Zag] using hB
  have hfr : ∀ x ∈ Zag l, x.2 < Zax (Zag l) := by
    have key : ∀ (w : List Id), ∀ x ∈ w, x.2 <= (w.map Prod.snd).foldr max 0 := by
      intro w
      induction w with
      | nil => simp
      | cons y w ih =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        . simp
        . simpa using Or.inr (ih x hx)
    intro x hx
    exact Nat.lt_succ_of_le (key _ x hx)
  have ha : (A.getLast hA).2 = (Zag A).getLast hA' := by simp [Zag, List.getLast_map]
  have hb : (B.getLast hB).2 = (Zag B).getLast hB' := by simp [Zag, List.getLast_map]
  cases h
  . have hr' : Zag B ++ Zag A ~r Zag l := List.isRotated_append.trans hids
    have hs := (ZcX (Zag B) (Zag A) hB' hA' (Zax (Zag l))
      (fun x hx => hfr x (hr'.mem_iff.mp hx))
      ((Zat _ _ hr').2.1.mpr hl.ids.1)
      (by rw [(Zat _ _ hr').1]; exact hl.ids.2)).1 z.2
    rw [ha, hb] at h2
    exact (Zat _ _ h2).2.1.mpr hs
  . have hs := (ZcX (Zag A) (Zag B) hA' hB' (Zax (Zag l))
      (fun x hx => hfr x (hids.mem_iff.mp hx))
      ((Zat _ _ hids).2.1.mpr hl.ids.1)
      (by rw [(Zat _ _ hids).1]; exact hl.ids.2)).1 z.2
    rw [ha, hb] at h1
    exact (Zat _ _ h1).2.1.mpr hs
lemma Zd6 (l : SP) : ∀ᵐ z ∂(marks.restrict {z | ZaE l z}), gp l z :=
  ae_restrict_of_ae (ae_iff.mpr (Zb4 (Zah l)))
lemma ZiD (l : SP) (hl : Zae (Zah l)) (z : Draw) (hg : gp l z) (hh : ZaE l z) :
    z.1.2 - ZbT l z.1.1 <= Zam (reg (cut false z l)) /\ Zb6 l z.1.1 - z.1.2 <= Zam (reg (cut true z l)) := by
  have hc := Zap l hl
  obtain ⟨h1, h2⟩ := (Zbl l hl z).mp hh
  obtain ⟨p, hp, hp'⟩ := hc.exists_sInf_image_eq (Zb9 l hl) (ZbH z.1.1).continuousOn
  obtain ⟨q, hq, hq'⟩ := hc.exists_sSup_image_eq (Zb9 l hl) (ZbH z.1.1).continuousOn
  have ep : normalCoord p z.1.1 = ZbT l z.1.1 := hp'.symm
  have eq' : normalCoord q z.1.1 = Zb6 l z.1.1 := hq'.symm
  set s := (z.1.2 - ZbT l z.1.1) / (Zb6 l z.1.1 - ZbT l z.1.1) with hs
  have hd : 0 < Zb6 l z.1.1 - ZbT l z.1.1 := by linarith
  have hs0 : 0 <= s := div_nonneg (by linarith) hd.le
  have hs1 : s <= 1 := by rw [hs, div_le_one hd]; linarith
  set m : Point := (1 - s) • p + s • q with hm
  have hmr : m ∈ reg l := ZcN l hp hq (by linarith) hs0 (by ring)
  have em : normalCoord m z.1.1 = z.1.2 := by
    have : normalCoord m z.1.1 = (1 - s) * normalCoord p z.1.1 + s * normalCoord q z.1.1 := by
      simp only [hm, normalCoord, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [this, ep, eq']
    have : s * (Zb6 l z.1.1 - ZbT l z.1.1) = z.1.2 - ZbT l z.1.1 := div_mul_cancel₀ _ hd.ne'
    linarith
  constructor
  . have hc' := Zap _ (Zbh l hl z hg hh false)
    have hmem : ∀ x ∈ reg l, normalCoord x z.1.1 <= z.1.2 -> x ∈ reg (cut false z l) := by
      intro x hx hx'
      rw [ZbM l hl z hg hh false]
      exact ⟨hx, by simp only [Zaa, Set.mem_ofPred_eq, Bool.false_eq_true, if_false]; linarith⟩
    have := Zca hc' (hmem m hmr em.le) (hmem p hp (by linarith)) z.1.1
    linarith
  . have hc' := Zap _ (Zbh l hl z hg hh true)
    have hmem : ∀ x ∈ reg l, z.1.2 <= normalCoord x z.1.1 -> x ∈ reg (cut true z l) := by
      intro x hx hx'
      rw [ZbM l hl z hg hh true]
      exact ⟨hx, by simp only [Zaa, Set.mem_ofPred_eq, if_true]; linarith⟩
    have := Zca hc' (hmem q hq (by linarith)) (hmem m hmr em.ge) z.1.1
    linarith
lemma ZaN (l : SP) (hl : Zae (Zah l)) (z : Draw) (hg : gp l z) (hh : ZaE l z) (h : Bool) :
    Zam (reg (cut h z l)) <= Zam (reg l) := by
  refine Zdm (Zap _ (Zbh l hl z hg hh h)) (Zap l hl) ?_
  rw [ZbM l hl z hg hh h]; exact Set.inter_subset_left
lemma Ze6 (h : Bool) (l : SP) : Measurable (fun z : Draw => cut h z l) := by
  have h1 : Measurable (fun z : Draw => ((l, z) : SP × Draw)) := measurable_const.prodMk measurable_id
  have h2 := (Zdt h).comp h1
  have h3 : ((fun p : SP × Draw => cut h p.2 p.1) ∘ fun z : Draw => ((l, z) : SP × Draw)) = fun z : Draw => cut h z l := by
    funext z; simp only [Function.comp]
  rwa [h3] at h2
lemma Zex : MeasurableSet {l : SP | ZaW l} := measurableSet_le Yb ZeA
lemma Zfa {f : SP -> ℝ} (hf : Measurable f) : Measurable (fun l : SP => if ZaW l then f l else 0) :=
  Measurable.ite Zex hf Yb
lemma ZcU {f : SP -> ℝ} (hf : Measurable f) : Measurable (fun p : SP × Draw => Zaj f p.1 p.2) := by
  have h1 := (Zfa hf).comp (Zdt true)
  have h2 := (Zfa hf).comp (Zdt false)
  have h3 : (fun p : SP × Draw => Zaj f p.1 p.2) =
      (fun p : SP × Draw => ((fun l : SP => if ZaW l then f l else 0) ∘ (fun p : SP × Draw => cut true p.2 p.1)) p +
        ((fun l : SP => if ZaW l then f l else 0) ∘ (fun p : SP × Draw => cut false p.2 p.1)) p) := by
    funext p
    simp only [Zaj, Fintype.sum_bool, Function.comp]
  rw [h3]
  exact h1.add h2
lemma Zbo {f : SP -> ℝ} (hf : Measurable f) (l : SP) : Measurable (fun z : Draw => Zaj f l z) := by
  have h1 : Measurable (fun z : Draw => ((l, z) : SP × Draw)) := measurable_const.prodMk measurable_id
  have h2 := (ZcU hf).comp h1
  have h3 : ((fun p : SP × Draw => Zaj f p.1 p.2) ∘ fun z : Draw => ((l, z) : SP × Draw)) =
      fun z : Draw => Zaj f l z := by
    funext z; simp only [Function.comp]
  rwa [h3] at h2
lemma Zgx {f : SP -> ℝ} (hf : Measurable f) : Measurable (Top f) := by
  have hpm : IsProbabilityMeasure marks := Zak
  unfold Top
  refine (measurable_const.div ZcQ).mul ?_
  have h1 : ∀ l : SP, ∫ z in {z | ZaE l z}, Zaj f l z ∂marks =
      ∫ z, ({p : SP × Draw | ZaE p.1 p.2}.indicator (fun p => Zaj f p.1 p.2)) (l, z) ∂marks := by
    intro l
    have hm : MeasurableSet {z | ZaE l z} := measurable_prodMk_left ZcP
    rw [<- integral_indicator hm]; rfl
  simp_rw [h1]
  exact (((ZcU hf).indicator ZcP).stronglyMeasurable.integral_prod_right').measurable
lemma ZeU {f : SP -> ℝ} {A : ℝ} (hA : 0 <= A) (hfb : ∀ l, Good l -> |f l| <= A) (l : SP) (hl : Good l) :
    ∀ᵐ z ∂(marks.restrict {z | ZaE l z}), |Zaj f l z| <= 2 * A := by
  filter_upwards [Zd6 l, ae_restrict_mem (Zbb l hl.conv)] with z hg hh
  unfold Zaj
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ h : Bool, |if ZaW (cut h z l) then f (cut h z l) else 0| <= A := by
    intro h
    split_ifs with hk
    . exact hfb _ (ZaO l hl z hg hh h hk)
    . simpa using hA
  simp only [Fintype.sum_bool]
  linarith [this true, this false]
lemma ZaU {f : SP -> ℝ} (hf : Measurable f) {A : ℝ} (hA : 0 <= A) (hfb : ∀ l, Good l -> |f l| <= A)
    (l : SP) (hl : Good l) : IntegrableOn (fun z => Zaj f l z) {z | ZaE l z} marks := by
  have hpm : IsProbabilityMeasure marks := Zak
  refine Integrable.of_bound (Zbo hf l).aestronglyMeasurable (2 * A) ?_
  simpa only [Real.norm_eq_abs] using ZeU hA hfb l hl
lemma ZgC {f g : SP -> ℝ} (hf : Measurable f) (hg : Measurable g) {A : ℝ} (hA : 0 <= A)
    (hfb : ∀ l, Good l -> |f l| <= A) (hgb : ∀ l, Good l -> |g l| <= A) (hfg : ∀ l, Good l -> f l <= g l)
    (l : SP) (hl : Good l) : Top f l <= Top g l := by
  unfold Top
  refine Ya ?_ (div_nonneg (by norm_num) (Zas l hl.conv).le)
  refine integral_mono_ae (ZaU hf hA hfb l hl) (ZaU hg hA hgb l hl) ?_
  filter_upwards [Zd6 l, ae_restrict_mem (Zbb l hl.conv)] with z hgp hh
  unfold Zaj
  refine Ye (fun h _ => ?_)
  split_ifs with hk
  . exact hfg _ (ZaO l hl z hgp hh h hk)
  . exact le_rfl
lemma Zds (l : SP) (hl : Good l) :
    Zam (reg l) / 4 <= ∫ z in {z | ZaE l z}, Zaj (fun _ => 1) l z ∂marks := by
  have hint := ZaU (f := fun _ => 1) Yb (A := 1) zero_le_one (by simp) l hl
  rw [ZhB l hl.conv _ hint]
  have hgpae : ∀ᵐ q ∂(volume.restrict (K_H l)), gp l (q, true) := by
    rw [ae_restrict_iff' (ZcY l hl.conv)]
    have hn : ∀ i : Fin (Zah l).1, volume {q : ℝ × ℝ | normalCoord (Zab (Zah l) i) q.1 = q.2} = 0 := by
      intro i
      have hm : MeasurableSet {q : ℝ × ℝ | normalCoord (Zab (Zah l) i) q.1 = q.2} := by
        apply measurableSet_eq_fun
        . unfold normalCoord; fun_prop
        . fun_prop
      rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
      refine Yc (fun θ => ?_)
      refine measure_mono_null (t := {normalCoord (Zab (Zah l) i) θ}) ?_ (measure_singleton _)
      intro t ht
      exact (Set.mem_singleton_iff.mpr (Eq.symm ht))
    have : ∀ᵐ q : ℝ × ℝ, ∀ i : Fin (Zah l).1, normalCoord (Zab (Zah l) i) q.1 ≠ q.2 :=
      ae_all_iff.mpr (fun i => ae_iff.mpr (by simpa using hn i))
    filter_upwards [this] with q hq _ i using hq i
  have h2 : ∫ q in K_H l, (2 : ℝ) <= ∫ q in K_H l, (Zaj (fun _ => 1) l (q, true) + Zaj (fun _ => 1) l (q, false)) := by
    refine integral_mono_ae (integrableOn_const (ZcW l hl.conv)) ?_ ?_
    . have hmm : ∀ c : Bool, Measurable (fun q : ℝ × ℝ => Zaj (fun _ => 1) l (q, c)) := fun c =>
        (Zbo Yb l).comp (measurable_id.prodMk Yb)
      have : IsFiniteMeasure (volume.restrict (K_H l)) := ⟨by rw [Measure.restrict_apply_univ]; exact (ZcW l hl.conv).lt_top⟩
      refine Integrable.of_bound ((hmm true).add (hmm false)).aestronglyMeasurable 4 (Yc (fun q => ?_))
      have hb : ∀ c : Bool, 0 <= Zaj (fun _ => 1) l (q, c) /\ Zaj (fun _ => 1) l (q, c) <= 2 := by
        intro c; unfold Zaj; simp only [Fintype.sum_bool]; split_ifs <;> norm_num
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (hb true).1 (hb false).1)]
      linarith [(hb true).2, (hb false).2]
    . filter_upwards [hgpae, ae_restrict_mem (ZcY l hl.conv)] with q hg hq
      exact ZfN l hl q hg ((Zbl l hl.conv (q, true)).mpr hq.2)
  simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, ZhC l hl.conv] at h2
  linarith
lemma Zcq : ∀ j : ℕ, Measurable (Top^[j] (fun _ => 1)) /\
    (∀ l, Good l -> 1 <= (Top^[j] (fun _ => 1)) l /\ (Top^[j] (fun _ => 1)) l <= 2 ^ j) /\
    (∀ l, Good l -> (Top^[j] (fun _ => 1)) l <= (Top^[j + 1] (fun _ => 1)) l) := by
  have hstep : ∀ l, Good l -> (1 : ℝ) <= Top (fun _ => 1) l := by
    intro l hl
    have h := Zds l hl
    have hs := Zas l hl.conv
    unfold Top
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]; linarith
  have hub : ∀ (f : SP -> ℝ) (A : ℝ), Measurable f -> 0 <= A -> (∀ l, Good l -> |f l| <= A) -> ∀ l, Good l -> Top f l <= 2 * A := by
    intro f A hf hA hb l hl
    have hpm : IsProbabilityMeasure marks := Zak
    have hs := Zas l hl.conv
    have h1 : ∫ z in {z | ZaE l z}, Zaj f l z ∂marks <= ∫ z in {z | ZaE l z}, 2 * A ∂marks := by
      refine integral_mono_ae (ZaU hf hA hb l hl) (integrableOn_const (measure_ne_top _ _)) ?_
      filter_upwards [ZeU hA hb l hl] with z hz using (le_abs_self _).trans hz
    simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, Zcy l hl.conv] at h1
    unfold Top
    rw [div_mul_eq_mul_div, div_le_iff₀ hs]; linarith
  intro j
  induction j with
  | zero =>
    refine ⟨Yb, fun l _ => by simp, fun l hl => ?_⟩
    simpa using hstep l hl
  | succ j ih =>
    obtain ⟨hm, hb, hinc⟩ := ih
    have hm' : Measurable (Top^[j + 1] (fun _ => 1)) := by
      rw [Function.iterate_succ_apply']; exact Zgx hm
    have habs : ∀ l, Good l -> |(Top^[j] (fun _ => 1)) l| <= 2 ^ j := fun l hl =>
      abs_le.mpr ⟨by linarith [(hb l hl).1, pow_pos (two_pos : (0:ℝ) < 2) j], (hb l hl).2⟩
    have hb' : ∀ l, Good l -> 1 <= (Top^[j + 1] (fun _ => 1)) l /\ (Top^[j + 1] (fun _ => 1)) l <= 2 ^ (j + 1) := by
      intro l hl
      refine ⟨(hb l hl).1.trans (hinc l hl), ?_⟩
      rw [Function.iterate_succ_apply', pow_succ']
      exact hub _ _ hm (by positivity) habs l hl
    refine ⟨hm', hb', fun l hl => ?_⟩
    have e1 : Top^[j + 1] (fun _ => 1) = Top (Top^[j] (fun _ => 1)) := Function.iterate_succ_apply' Top j _
    have e2 : Top^[j + 1 + 1] (fun _ => 1) = Top (Top^[j + 1] (fun _ => 1)) := Function.iterate_succ_apply' Top (j + 1) _
    have hmono : Top (Top^[j] (fun _ => 1)) l <= Top (Top^[j + 1] (fun _ => 1)) l := by
      refine ZgC hm hm' (A := 2 ^ (j + 1)) (by positivity) ?_ ?_ ?_ l hl
      . intro l hl; exact (habs l hl).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))
      . intro l hl
        exact abs_le.mpr ⟨by linarith [(hb' l hl).1, pow_pos (two_pos : (0:ℝ) < 2) (j+1)], (hb' l hl).2⟩
      . intro l hl; exact hinc l hl
    rw [e2]; rw [<- e1] at hmono; exact hmono
lemma Zji (ε : ℝ) (hε : 0 < ε) : ∃ β0 : ℝ, 0 < β0 /\ β0 <= 1 /\ ∀ β, 0 < β -> β <= β0 -> ∀ l, Good l ->
    ∫ z in {z | ZaE l z}, (∑ h : Bool, (1 - (Zam (reg (cut h z l)) / Zam (reg l)) ^ β)) ∂marks <= ε * Zam (reg l) := by
  have hpm : IsProbabilityMeasure marks := Zak
  set δ : ℝ := min (1 / 2) (ε / (4 * Real.pi)) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε (by have := Real.pi_pos; linarith))
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ2 : 4 * Real.pi * δ <= ε := by
    have h1 : δ <= ε / (4 * Real.pi) := min_le_right _ _
    have h2 : 0 < 4 * Real.pi := by have := Real.pi_pos; linarith
    calc 4 * Real.pi * δ <= 4 * Real.pi * (ε / (4 * Real.pi)) := Ya h1 h2.le
      _ = ε := by field_simp
  have hlog : 0 < -Real.log δ := by have := Real.log_neg hδ0 hδ1; linarith
  refine ⟨min 1 (ε / (-Real.log δ)), lt_min one_pos (div_pos hε hlog), min_le_left _ _, ?_⟩
  intro β hβ hβ0 l hl
  have hs := Zas l hl.conv
  have hδβ : 1 - δ ^ β <= ε := by
    have h1 : 1 + Real.log δ * β <= δ ^ β := by
      rw [Real.rpow_def_of_pos hδ0]; linarith [Real.add_one_le_exp (Real.log δ * β)]
    have h2 : β * (-Real.log δ) <= ε := by
      calc β * (-Real.log δ) <= (ε / (-Real.log δ)) * (-Real.log δ) :=
            Yd (hβ0.trans (min_le_right _ _)) hlog.le
        _ = ε := div_mul_cancel₀ _ hlog.ne'
    linarith
  set g : Draw -> ℝ := fun z => 2 * ε + ((if z.1.2 - ZbT l z.1.1 < δ * Zam (reg l) then 1 else 0) +
    (if Zb6 l z.1.1 - z.1.2 < δ * Zam (reg l) then 1 else 0)) with hg
  have hloC := ZdC l hl.conv
  have hhiC := Zdw l hl.conv
  have hgm : Measurable g := by
    refine measurable_const.add (Measurable.add ?_ ?_)
    . exact Measurable.ite (Yk (by fun_prop) Yb) Yb Yb
    . exact Measurable.ite (Yk (by fun_prop) Yb) Yb Yb
  have hgb : ∀ z, 0 <= g z /\ g z <= 2 * ε + 2 := by
    intro z; simp only [hg]; constructor <;> split_ifs <;> linarith
  have hgi : IntegrableOn g {z | ZaE l z} marks :=
    Integrable.of_bound hgm.aestronglyMeasurable (2 * ε + 2) (Yc (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hgb z).1]; exact (hgb z).2))
  have hone : ∀ (x y : ℝ), 0 <= x -> x <= 1 -> y <= x * Zam (reg l) ->
      1 - x ^ β <= ε + (if y < δ * Zam (reg l) then 1 else 0) := by
    intro x y hx0 hx1 hy
    split_ifs with h
    . have := Real.rpow_nonneg hx0 β; linarith
    . push Not at h
      have h1 : δ <= x := le_of_mul_le_mul_right (h.trans hy) hs
      have := Real.rpow_le_rpow hδ0.le h1 hβ.le
      linarith
  have hle : ∀ᵐ z ∂(marks.restrict {z | ZaE l z}),
      (∑ h : Bool, (1 - (Zam (reg (cut h z l)) / Zam (reg l)) ^ β)) <= g z /\
      0 <= (∑ h : Bool, (1 - (Zam (reg (cut h z l)) / Zam (reg l)) ^ β)) := by
    filter_upwards [Zd6 l, ae_restrict_mem (Zbb l hl.conv)] with z hgp hh
    have hd := ZiD l hl.conv z hgp hh
    have hx : ∀ h : Bool, 0 <= Zam (reg (cut h z l)) / Zam (reg l) /\ Zam (reg (cut h z l)) / Zam (reg l) <= 1 := by
      intro h
      exact ⟨div_nonneg (Zbg (Zap _ (Zbh l hl.conv z hgp hh h))) hs.le,
        (div_le_one hs).mpr (ZaN l hl.conv z hgp hh h)⟩
    have h1 := hone _ (z.1.2 - ZbT l z.1.1) (hx false).1 (hx false).2 (by rw [div_mul_cancel₀ _ hs.ne']; exact hd.1)
    have h2 := hone _ (Zb6 l z.1.1 - z.1.2) (hx true).1 (hx true).2 (by rw [div_mul_cancel₀ _ hs.ne']; exact hd.2)
    have h3 := Real.rpow_le_one (hx true).1 (hx true).2 hβ.le
    have h4 := Real.rpow_le_one (hx false).1 (hx false).2 hβ.le
    simp only [Fintype.sum_bool, hg]
    constructor <;> linarith
  have hstep1 : ∫ z in {z | ZaE l z}, (∑ h : Bool, (1 - (Zam (reg (cut h z l)) / Zam (reg l)) ^ β)) ∂marks <=
      ∫ z in {z | ZaE l z}, g z ∂marks := by
    refine integral_mono_of_nonneg ?_ hgi ?_
    . filter_upwards [hle] with z hz using hz.2
    . filter_upwards [hle] with z hz using hz.1
  refine hstep1.trans ?_
  rw [ZhB l hl.conv g hgi]
  have hgq : ∀ q : ℝ × ℝ, g (q, true) + g (q, false) = 2 * g (q, true) := by intro q; simp only [hg]; ring
  simp_rw [hgq]
  rw [Yi]
  have hgi2 : IntegrableOn (fun q : ℝ × ℝ => g (q, true)) (K_H l) := by
    have : IsFiniteMeasure (volume.restrict (K_H l)) := ⟨by rw [Measure.restrict_apply_univ]; exact (ZcW l hl.conv).lt_top⟩
    exact Integrable.of_bound (hgm.comp (measurable_id.prodMk Yb)).aestronglyMeasurable (2 * ε + 2)
      (Yc (fun q => by rw [Real.norm_eq_abs, abs_of_nonneg (hgb _).1]; exact (hgb _).2))
  rw [Zgn l hl.conv _ hgi2]
  have hinner : ∀ θ : ℝ, ∫ t in (ZbT l θ)..(Zb6 l θ), g ((θ, t), true) <=
      2 * ε * wid (reg l) θ + 2 * (δ * Zam (reg l)) := by
    intro θ
    have hw : wid (reg l) θ = Zb6 l θ - ZbT l θ := rfl
    have hlh := Ze5 l hl.conv θ
    have hi1 : IntervalIntegrable (fun t : ℝ => if t - ZbT l θ < δ * Zam (reg l) then (1 : ℝ) else 0) volume (ZbT l θ) (Zb6 l θ) := by
      refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun (Measurable.ite (Yk (by fun_prop) Yb) Yb Yb).aestronglyMeasurable ?_
      refine Yc (fun t => ?_)
      dsimp only; split_ifs <;> simp
    have hi2 : IntervalIntegrable (fun t : ℝ => if Zb6 l θ - t < δ * Zam (reg l) then (1 : ℝ) else 0) volume (ZbT l θ) (Zb6 l θ) := by
      refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun (Measurable.ite (Yk (by fun_prop) Yb) Yb Yb).aestronglyMeasurable ?_
      refine Yc (fun t => ?_)
      dsimp only; split_ifs <;> simp
    have hpos : 0 <= δ * Zam (reg l) := by positivity
    have hb1 : ∫ t in (ZbT l θ)..(Zb6 l θ), (if t - ZbT l θ < δ * Zam (reg l) then (1 : ℝ) else 0) <= δ * Zam (reg l) := by
      rw [intervalIntegral.integral_of_le hlh]
      have : ∫ t in Set.Ioc (ZbT l θ) (Zb6 l θ), (if t - ZbT l θ < δ * Zam (reg l) then (1 : ℝ) else 0) =
          ∫ t in Set.Ioc (ZbT l θ) (Zb6 l θ), Set.indicator {t : ℝ | t - ZbT l θ < δ * Zam (reg l)} (fun _ => (1:ℝ)) t := by
        refine integral_congr_ae (Yc (fun t => ?_))
        simp [Set.indicator_apply]
      rw [this, integral_indicator (Yk (by fun_prop) Yb), Measure.restrict_restrict
        (Yk (by fun_prop) Yb)]
      simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]
      refine ENNReal.toReal_le_of_le_ofReal hpos ?_
      refine (measure_mono (t := Set.Ioo (ZbT l θ) (ZbT l θ + δ * Zam (reg l))) ?_).trans (by rw [Real.volume_Ioo]; simp)
      rintro t ⟨h1, h2⟩
      simp only [Set.mem_ofPred_eq] at h1
      exact ⟨h2.1, by linarith⟩
    have hb2 : ∫ t in (ZbT l θ)..(Zb6 l θ), (if Zb6 l θ - t < δ * Zam (reg l) then (1 : ℝ) else 0) <= δ * Zam (reg l) := by
      rw [intervalIntegral.integral_of_le hlh]
      have : ∫ t in Set.Ioc (ZbT l θ) (Zb6 l θ), (if Zb6 l θ - t < δ * Zam (reg l) then (1 : ℝ) else 0) =
          ∫ t in Set.Ioc (ZbT l θ) (Zb6 l θ), Set.indicator {t : ℝ | Zb6 l θ - t < δ * Zam (reg l)} (fun _ => (1:ℝ)) t := by
        refine integral_congr_ae (Yc (fun t => ?_))
        simp [Set.indicator_apply]
      rw [this, integral_indicator (Yk (by fun_prop) Yb), Measure.restrict_restrict
        (Yk (by fun_prop) Yb)]
      simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]
      refine ENNReal.toReal_le_of_le_ofReal hpos ?_
      refine (measure_mono (t := Set.Ioc (Zb6 l θ - δ * Zam (reg l)) (Zb6 l θ)) ?_).trans (by rw [Real.volume_Ioc]; simp)
      rintro t ⟨h1, h2⟩
      simp only [Set.mem_ofPred_eq] at h1
      exact ⟨by linarith, h2.2⟩
    simp only [hg]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hi1.add hi2), intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const, smul_eq_mul, hw]
    linarith
  have hwc := Zbf (Zap l hl.conv)
  have hcR : Continuous (fun θ => 2 * ε * wid (reg l) θ + 2 * (δ * Zam (reg l))) := by fun_prop
  have houter : ∫ θ in (0 : ℝ)..Real.pi, ∫ t in (ZbT l θ)..(Zb6 l θ), g ((θ, t), true) <=
      ∫ θ in (0 : ℝ)..Real.pi, (2 * ε * wid (reg l) θ + 2 * (δ * Zam (reg l))) := by
    refine Zd1 Real.pi_pos.le (hcR.intervalIntegrable _ _) ?_ (fun θ _ => hinner θ)
    intro θ _
    have := ZaC (Zap l hl.conv) θ
    positivity
  have c5 : Continuous (fun θ => 2 * ε * wid (reg l) θ) := by fun_prop
  rw [intervalIntegral.integral_add (c5.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at houter
  have hsz : ∫ θ in (0 : ℝ)..Real.pi, wid (reg l) θ = Zam (reg l) := rfl
  rw [hsz] at houter
  have h9 : (Real.pi - 0) * (2 * (δ * Zam (reg l))) <= (ε / 2) * Zam (reg l) := by
    have : (Real.pi - 0) * (2 * (δ * Zam (reg l))) = (4 * Real.pi * δ) / 2 * Zam (reg l) := by ring
    rw [this]; exact Yd (by linarith) hs.le
  nlinarith
def Zdn : List Id -> Id -> ℕ
  | [], _ => 0
  | a :: l, z => (if a.1 ≠ (l.headD z).1 then 1 else 0) + Zdn l z
def Zfu : List (ℝ × Id) -> ℝ -> List ((ℝ × Id) × ℝ)
  | [], _ => []
  | a :: l, z => (a, (l.map Prod.fst).headD z) :: Zfu l z
def G_E {α : Type} (l : List (α × Id)) : List ((α × Id) × α) := l.zip ((l.map Prod.fst).rotate 1)
def ZiT (L : List ((ℝ × Id) × ℝ)) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, a.1.2.1 = b.1.2.1 -> ∀ t, t ∈ Set.uIcc a.1.1 a.2 -> t ∈ Set.uIcc b.1.1 b.2 -> a.1.2 = b.1.2
lemma Zg3 (l : List Id) : ∀ a z : Id,
    (((a :: l).zip (l ++ [z])).filter (fun p => p.1.1 != p.2.1)).length = Zdn (a :: l) z := by
  induction l with
  | nil => intro a z; by_cases h : a.1 = z.1 <;> simp [Zdn, h]
  | cons b l ih =>
    intro a z
    have h2 := ih b z
    rw [Yl, List.zip_cons_cons, List.filter_cons]
    by_cases h : a.1 = b.1
    . simp only [h, bne_self_eq_false, Bool.false_eq_true, if_false]
      rw [h2]; simp [Zdn, h]
    . have h3 : (a.1 != b.1) = true := by simpa using h
      simp only [h3, if_true, List.length_cons]
      rw [h2]; simp [Zdn, h]; omega
lemma ZjG (a : Id) (l : List Id) : tr (a :: l) = Zdn (a :: l) a := by
  rw [<- Zg3]
  simp [tr]
lemma ZhV (l : List (ℝ × Id)) : ∀ (a : ℝ × Id) (z : ℝ),
    (a :: l).zip (l.map Prod.fst ++ [z]) = Zfu (a :: l) z := by
  induction l with
  | nil => intro a z; simp [Zfu]
  | cons b l ih =>
    intro a z
    rw [List.map_cons, Yl, List.zip_cons_cons, ih b z]
    simp [Zfu]
lemma Zgi (a : ℝ × Id) (l : List (ℝ × Id)) : G_E (a :: l) = Zfu (a :: l) a.1 := by
  rw [<- ZhV]
  simp [G_E]
lemma ZiZ (l : List (ℝ × Id)) (hl : l ≠ []) : ∃ r ∈ l, (∀ z : Id,
    Zdn (l.map Prod.snd) z = Zdn (l.map Prod.snd) r.2 + (if r.2.1 ≠ z.1 then 1 else 0)) /\
    ∀ s : ℝ, (r, s) ∈ Zfu l s := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    cases l with
    | nil => exact ⟨a, by simp, by intro z; simp [Zdn], by intro s; simp [Zfu]⟩
    | cons b l =>
      obtain ⟨r, hr, h1, h2⟩ := ih (by simp)
      refine ⟨r, Yg _ hr, ?_, ?_⟩
      . intro z
        have := h1 z
        rw [List.map_cons, Zdn, this]
        rw [Zdn]
        simp only [List.map_cons, List.headD_cons]
        omega
      . intro s
        rw [Zfu]
        exact Yg _ (h2 s)
lemma ZgD (e f r r0 : Id) (R : List Id) (hrR : r ∈ R) (hr0 : r0 ∈ R)
    (C : Id -> ℕ) (hC : ∀ z, C z = C r0 + (if r0.1 ≠ z.1 then 1 else 0))
    (h1 : e.1 = f.1 -> e = f) (h2 : f.1 = r.1 -> f = r) (h3 : r0.1 = e.1 -> r0 = e) :
    (2 * ((insert e (insert f R.toFinset)).card : ℤ) -
      (((if e.1 ≠ f.1 then 1 else 0) + ((if f.1 ≠ r.1 then 1 else 0) + C e) : ℕ) : ℤ) <=
      2 * ((insert e R.toFinset).card : ℤ) - (((if e.1 ≠ r.1 then 1 else 0) + C e : ℕ) : ℤ)) /\
    (2 * ((insert e (insert f R.toFinset)).card : ℤ) -
      (((if e.1 ≠ f.1 then 1 else 0) + ((if f.1 ≠ r.1 then 1 else 0) + C e) : ℕ) : ℤ) <=
      2 * ((insert f R.toFinset).card : ℤ) - (((if f.1 ≠ r.1 then 1 else 0) + C f : ℕ) : ℤ)) := by
  have hr' : r ∈ R.toFinset := by simpa using hrR
  have hr0' : r0 ∈ R.toFinset := by simpa using hr0
  constructor
  . rw [Finset.insert_comm]
    by_cases hf : f ∈ insert e R.toFinset
    . rw [Finset.insert_eq_of_mem hf]
      have : (if e.1 ≠ r.1 then 1 else 0) <= (if e.1 ≠ f.1 then 1 else 0) + (if f.1 ≠ r.1 then 1 else 0) := by
        generalize e.1 = x; generalize f.1 = y; generalize r.1 = z
        revert x y z; decide
      omega
    . rw [Finset.card_insert_of_notMem hf]
      have a1 : e.1 ≠ f.1 := fun h => hf (by rw [h1 h]; exact Finset.mem_insert_self _ _)
      have a2 : f.1 ≠ r.1 := fun h => hf (by rw [h2 h]; exact Finset.mem_insert_of_mem hr')
      have a3 : e.1 = r.1 := by
        revert a1 a2; generalize e.1 = x; generalize f.1 = y; generalize r.1 = z
        revert x y z; decide
      rw [if_pos a1, if_pos a2, if_neg (not_not.mpr a3)]
      push_cast; omega
  . rw [hC e, hC f]
    by_cases hf : e ∈ insert f R.toFinset
    . rw [Finset.insert_eq_of_mem hf]
      have : (if r0.1 ≠ f.1 then 1 else 0) <= (if e.1 ≠ f.1 then 1 else 0) + (if r0.1 ≠ e.1 then 1 else 0) := by
        generalize e.1 = x; generalize f.1 = y; generalize r0.1 = z
        revert x y z; decide
      omega
    . rw [Finset.card_insert_of_notMem hf]
      have a1 : e.1 ≠ f.1 := fun h => hf (by rw [h1 h]; exact Finset.mem_insert_self _ _)
      have a2 : r0.1 ≠ e.1 := fun h => hf (by rw [<- h3 h]; exact Finset.mem_insert_of_mem hr0')
      have a3 : r0.1 = f.1 := by
        revert a1 a2; generalize e.1 = x; generalize f.1 = y; generalize r0.1 = z
        revert x y z; decide
      rw [if_pos a1, if_pos a2, if_neg (not_not.mpr a3)]
      push_cast; omega
lemma Zhv (l l' : List (ℝ × Id)) (h : l ~r l') (x) (hx : x ∈ G_E l') : x ∈ G_E l := by
  obtain ⟨k, rfl⟩ := h
  have : G_E (l.rotate k) = (G_E l).rotate k := by
    unfold G_E
    rw [List.map_rotate, List.rotate_rotate, Nat.add_comm, <- List.rotate_rotate]
    exact (List.zipWith_rotate_distrib Prod.mk l ((l.map Prod.fst).rotate 1) k (by simp)).symm
  rw [this] at hx
  exact List.mem_rotate.mp hx
lemma ZhH (l : List (ℝ × Id)) (h2 : 2 <= l.length) :
    ∃ (p v : ℝ) (e f : Id) (rest : List (ℝ × Id)), l ~r ((p, e) :: (v, f) :: rest) /\ ∀ x ∈ l, x.1 <= v := by
  have hne : l.toFinset.Nonempty := by
    cases l with
    | nil => simp at h2
    | cons a l => exact ⟨a, by simp⟩
  obtain ⟨m, hm, hmax⟩ := l.toFinset.exists_max_image (fun x => x.1) hne
  have hm' : m ∈ l := by simpa using hm
  obtain ⟨s, t, hst⟩ := List.append_of_mem hm'
  have hmx : ∀ x ∈ l, x.1 <= m.1 := fun x hx => hmax x (by simpa using hx)
  rcases List.eq_nil_or_concat s with rfl | ⟨s', p, rfl⟩
  . rcases List.eq_nil_or_concat t with rfl | ⟨t', p, rfl⟩
    . rw [hst] at h2; simp at h2
    . refine ⟨p.1, m.1, p.2, m.2, t', ?_, hmx⟩
      rw [hst]
      have := List.isRotated_append (l := m :: t') (l' := [p])
      simpa using this
  . refine ⟨p.1, m.1, p.2, m.2, t ++ s', ?_, hmx⟩
    rw [hst]
    have := List.isRotated_append (l := s') (l' := p :: m :: t)
    simpa using this
lemma ZgK (w w' : List Id) (h : w ~r w') : Zbj w = Zbj w' := by
  have h1 : w.toFinset = w'.toFinset := List.toFinset_eq_of_perm _ _ h.perm
  have h2 : tr w = tr w' := by
    obtain ⟨k, rfl⟩ := h
    unfold tr
    have : (w.rotate k).zip ((w.rotate k).rotate 1) = (w.zip (w.rotate 1)).rotate k := by
      rw [List.rotate_rotate, Nat.add_comm, <- List.rotate_rotate]
      exact (List.zipWith_rotate_distrib Prod.mk w (w.rotate 1) k (by simp)).symm
    rw [this]
    exact ((List.rotate_perm _ k).filter _).length_eq.symm
  unfold Zbj
  rw [h1, h2]
lemma Zin (n : ℕ) : ∀ l : List (ℝ × Id), l.length = n + 1 -> ZiT (G_E l) -> Zbj (l.map Prod.snd) <= 0 := by
  induction n with
  | zero =>
    intro l hl _
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
    simp [Zbj, tr]
  | succ n ih =>
    intro l hl hov
    obtain ⟨p, v, e, f, rest, hrot, hmax⟩ := ZhH l (by omega)
    have hlen : rest.length = n := by
      have := hrot.perm.length_eq
      simp at this; omega
    have hv : ∀ x ∈ (p, e) :: (v, f) :: rest, x.1 <= v := fun x hx => hmax x (hrot.perm.mem_iff.mpr hx)
    have hov' : ZiT (G_E ((p, e) :: (v, f) :: rest)) := fun a ha b hb =>
      hov a (Zhv _ _ hrot a ha) b (Zhv _ _ hrot b hb)
    rw [ZgK _ _ (hrot.map Prod.snd)]
    rw [Zgi] at hov'
    have h1 : e.1 = f.1 -> e = f := fun h =>
      hov' ((p, e), v) (by simp [Zfu]) ((v, f), (rest.map Prod.fst).headD p) (by simp [Zfu]) h v
        Set.right_mem_uIcc Set.left_mem_uIcc
    cases rest with
    | nil =>
      by_cases hc : e.1 = f.1
      . rw [h1 hc]; simp [Zbj, tr]
      . have hc' : ¬ f.1 = e.1 := fun h => hc h.symm
        have hef : e ≠ f := fun h => hc (by rw [h])
        have h5 : tr [e, f] = 2 := by rw [ZjG]; simp [Zdn, hc, hc']
        have h6 : ([e, f].toFinset).card <= 2 := List.toFinset_card_le _
        simp only [List.map_cons, List.map_nil, Zbj]
        rw [h5]; push_cast; omega
    | cons r rest =>
      obtain ⟨r0, hr0, hC, hlast⟩ := ZiZ (r :: rest) (by simp)
      have hpe : Zfu ((p, e) :: (v, f) :: r :: rest) p =
        ((p, e), v) :: ((v, f), r.1) :: Zfu (r :: rest) p := by simp [Zfu]
      simp only [hpe] at hov'
      have h2 : f.1 = r.2.1 -> f = r.2 := fun h =>
        hov' ((v, f), r.1) (by simp) (r, (rest.map Prod.fst).headD p) (by simp [Zfu]) h r.1
          Set.right_mem_uIcc Set.left_mem_uIcc
      have h3 : r0.2.1 = e.1 -> r0.2 = e := fun h =>
        hov' (r0, p) (Yg _ (Yg _ (hlast p))) ((p, e), v) (by simp) h p
          Set.right_mem_uIcc Set.left_mem_uIcc
      have hstep := ZgD e f r.2 r0.2 ((r :: rest).map Prod.snd) (by simp)
        (List.mem_map_of_mem hr0) (Zdn ((r :: rest).map Prod.snd)) hC h1 h2 h3
      have hold : Zbj (((p, e) :: (v, f) :: r :: rest).map Prod.snd) =
          2 * ((insert e (insert f ((r :: rest).map Prod.snd).toFinset)).card : ℤ) -
          (((if e.1 ≠ f.1 then 1 else 0) + ((if f.1 ≠ r.2.1 then 1 else 0) +
            Zdn ((r :: rest).map Prod.snd) e) : ℕ) : ℤ) - 2 := by
        rw [Zbj, List.map_cons, ZjG, List.map_cons, List.toFinset_cons, List.toFinset_cons]
        rfl
      have hnew : ∀ x : Id, Zbj (((p, x) :: r :: rest).map Prod.snd) =
          2 * ((insert x ((r :: rest).map Prod.snd).toFinset).card : ℤ) -
          (((if x.1 ≠ r.2.1 then 1 else 0) + Zdn ((r :: rest).map Prod.snd) x : ℕ) : ℤ) - 2 := by
        intro x
        rw [Zbj, List.map_cons, ZjG, List.toFinset_cons]
        rfl
      have hrv : r.1 <= v := hv r (by simp)
      have hpv : p <= v := hv (p, e) (by simp)
      have hpe2 : ∀ x, G_E ((p, x) :: r :: rest) = ((p, x), r.1) :: Zfu (r :: rest) p := by
        intro x; rw [Zgi]; simp [Zfu]
      rw [hold]
      rcases le_total p r.1 with hpr | hpr
      . have hg : ZiT (G_E ((p, e) :: r :: rest)) := by
          have key : ∀ a ∈ G_E ((p, e) :: r :: rest), ∃ a' ∈ ((p, e), v) :: ((v, f), r.1) :: Zfu (r :: rest) p,
              a'.1.2 = a.1.2 /\ ∀ t, t ∈ Set.uIcc a.1.1 a.2 -> t ∈ Set.uIcc a'.1.1 a'.2 := by
            intro a ha
            rw [hpe2] at ha
            rcases List.mem_cons.mp ha with rfl | ha
            . refine ⟨((p, e), v), by simp, rfl, ?_⟩
              intro t ht
              simp only [Set.uIcc_of_le hpr, Set.uIcc_of_le hpv, Set.mem_Icc] at ht ⊢
              exact ⟨ht.1, ht.2.trans hrv⟩
            . exact ⟨a, Yg _ (Yg _ ha), rfl, fun t ht => ht⟩
          intro a ha b hb hab t hta htb
          obtain ⟨a', ha', ea, sa⟩ := key a ha
          obtain ⟨b', hb', eb, sb⟩ := key b hb
          rw [<- ea, <- eb]
          exact hov' a' ha' b' hb' (by rw [ea, eb]; exact hab) t (sa t hta) (sb t htb)
        have := ih _ (by simp at hlen ⊢; omega) hg
        rw [hnew] at this
        have := hstep.1
        omega
      . have hg : ZiT (G_E ((p, f) :: r :: rest)) := by
          have key : ∀ a ∈ G_E ((p, f) :: r :: rest), ∃ a' ∈ ((p, e), v) :: ((v, f), r.1) :: Zfu (r :: rest) p,
              a'.1.2 = a.1.2 /\ ∀ t, t ∈ Set.uIcc a.1.1 a.2 -> t ∈ Set.uIcc a'.1.1 a'.2 := by
            intro a ha
            rw [hpe2] at ha
            rcases List.mem_cons.mp ha with rfl | ha
            . refine ⟨((v, f), r.1), by simp, rfl, ?_⟩
              intro t ht
              simp only [Set.uIcc_of_ge hpr, Set.uIcc_of_ge hrv, Set.mem_Icc] at ht ⊢
              exact ⟨ht.1, ht.2.trans hpv⟩
            . exact ⟨a, Yg _ (Yg _ ha), rfl, fun t ht => ht⟩
          intro a ha b hb hab t hta htb
          obtain ⟨a', ha', ea, sa⟩ := key a ha
          obtain ⟨b', hb', eb, sb⟩ := key b hb
          rw [<- ea, <- eb]
          exact hov' a' ha' b' hb' (by rw [ea, eb]; exact hab) t (sa t hta) (sb t htb)
        have := ih _ (by simp at hlen ⊢; omega) hg
        rw [hnew] at this
        have := hstep.2
        omega
lemma ZdR (l : SP) (e : (Point × Id) × Point) (he : e ∈ Zav l) :
    ∃ i : Fin (Zah l).1, e.1 = l.get i /\ e.1.1 = Zab (Zah l) i /\
      e.2 = Zab (Zah l) (Zad (Zah l) i) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
  have hk' : k < l.length := by
    have := hk; simp [Zav] at this; omega
  refine ⟨⟨k, hk'⟩, ?_, ?_, ?_⟩
  . simp [Zav]; rfl
  . simp [Zav, Zab, Zah]
  . simp [Zav, Zab, Zah, Zad, Zal, List.getElem_rotate]
lemma ZeQ (l : SP) (hl : Good l) (e : (Point × Id) × Point) (he : e ∈ Zav l) :
    Za6 e.1.1 e.2 ⊆ reg l := by
  obtain ⟨i, -, h1, h2⟩ := ZdR l e he
  rw [h1, h2]
  exact Zbi hl.conv i
lemma Zi6 (l : SP) (hl : Good l) (i : Fin (Zah l).1)
    (h : (l.get i).2.1 = (l.get (Zad (Zah l) i)).2.1) :
    (l.get i).2 = (l.get (Zad (Zah l) i)).2 := by
  have hi : i.1 < l.length := i.2
  have key := hl.ids.1 ((l.get i).2, (l.get (Zad (Zah l) i)).2) (by
    rw [List.mem_iff_getElem]
    refine ⟨i.1, by simpa [Zag] using hi, ?_⟩
    simp [Zag, List.getElem_rotate, Zad, Zal, Zah]
    rfl) h
  exact key
lemma ZjD (P : ZcH) (hP : Zae P) (i j : Fin P.1) (h1 : j ≠ i) (h2 : j ≠ Zad P i)
    (h3 : i ≠ Zad P j) (x : Point) (hi : x ∈ ZdE P i) (hj : x ∈ ZdE P j) : False := by
  have hm := hP.1
  have a1 : j.1 ≠ i.1 := fun h => h1 (Fin.ext h)
  have a2 : j.1 ≠ (i.1 + 1) % P.1 := fun h => h2 (Fin.ext h)
  have a3 : i.1 ≠ (j.1 + 1) % P.1 := fun h => h3 (Fin.ext h)
  have hi1 := i.2
  have hj1 := j.2
  have mi : (i.1 + 1) % P.1 = if i.1 + 1 = P.1 then 0 else i.1 + 1 := by
    split_ifs with h
    . rw [h, Nat.mod_self]
    . exact Nat.mod_eq_of_lt (by omega)
  have mj : (j.1 + 1) % P.1 = if j.1 + 1 = P.1 then 0 else j.1 + 1 := by
    split_ifs with h
    . rw [h, Nat.mod_self]
    . exact Nat.mod_eq_of_lt (by omega)
  have c1 : ZbZ i (Zad P i) j := by
    show (i.1 < (i.1 + 1) % P.1 /\ (i.1 + 1) % P.1 < j.1) \/ ((i.1 + 1) % P.1 < j.1 /\ j.1 < i.1) \/
      (j.1 < i.1 /\ i.1 < (i.1 + 1) % P.1)
    rw [mi] at a2 ⊢; split_ifs at a2 ⊢ <;> omega
  have c2 : ZbZ i (Zad P i) (Zad P j) := by
    show (i.1 < (i.1 + 1) % P.1 /\ (i.1 + 1) % P.1 < (j.1 + 1) % P.1) \/
      ((i.1 + 1) % P.1 < (j.1 + 1) % P.1 /\ (j.1 + 1) % P.1 < i.1) \/
      ((j.1 + 1) % P.1 < i.1 /\ i.1 < (i.1 + 1) % P.1)
    rw [mi] at a2 ⊢; rw [mj] at a3 ⊢; split_ifs at a2 a3 ⊢ <;> omega
  have d1 := hP.2.2 _ _ _ c1
  have d2 := hP.2.2 _ _ _ c2
  obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := hi
  obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := hj
  set A := Zab P i
  set B := Zab P (Zad P i)
  set U := Zab P j
  set W := Zab P (Zad P j)
  have e1 : Zac (Zaf B A) (Zaf x A) = 0 := by
    rw [hs]; unfold Zac Zaf Zau Zai; ring
  have e2 : Zac (Zaf B A) (Zaf x A) =
      (1 - t) * Zac (Zaf B A) (Zaf U A) + t * Zac (Zaf B A) (Zaf W A) := by
    rw [ht]; unfold Zac Zaf Zau Zai; ring
  rcases eq_or_lt_of_le ht0 with h | h
  . rw [<- h] at e2; linarith
  . nlinarith [mul_pos h d2, mul_nonneg (sub_nonneg.mpr ht1) d1.le]
lemma Zi5 (l : SP) (hl : Good l) (i j : Id) (hij : i ≠ j) (hc : i.1 = j.1) (x : Point)
    (hx : x ∈ Zaz l i) (hy : x ∈ Zaz l j) : False := by
  obtain ⟨e, he, hei, hxe⟩ := hx
  obtain ⟨e', he', hei', hxe'⟩ := hy
  obtain ⟨a, a0, a1, a2⟩ := ZdR l e he
  obtain ⟨b, b0, b1, b2⟩ := ZdR l e' he'
  rw [a1, a2] at hxe
  rw [b1, b2] at hxe'
  rw [a0] at hei
  rw [b0] at hei'
  by_cases h1 : b = a
  . subst h1; exact hij (hei.symm.trans hei')
  by_cases h2 : b = Zad (Zah l) a
  . apply hij
    rw [<- hei, <- hei', h2]
    exact Zi6 l hl a (by rw [<- h2, hei, hei', hc])
  by_cases h3 : a = Zad (Zah l) b
  . apply hij
    rw [<- hei, <- hei', h3]
    exact (Zi6 l hl b (by rw [<- h3, hei, hei', hc])).symm
  exact ZjD (Zah l) hl.conv a b h1 h2 h3 x hxe hxe'
lemma Zew : Continuous (fun q : Point × Point => Zao q.1 q.2) := by
  unfold Zao; fun_prop
lemma ZdD (l : SP) (i : Id) : IsCompact (Zaz l i) := by
  have h : Zaz l i = ⋃ e ∈ {e | e ∈ Zav l /\ e.1.2 = i}, Za6 e.1.1 e.2 := by
    ext x
    constructor
    . rintro ⟨e, he, h1, h2⟩
      exact Set.mem_biUnion (show e ∈ {e | e ∈ Zav l /\ e.1.2 = i} from ⟨he, h1⟩) h2
    . intro hx
      obtain ⟨e, he, h2⟩ := Set.mem_iUnion₂.mp hx
      exact ⟨e, he.1, he.2, h2⟩
  rw [h]
  refine Set.Finite.isCompact_biUnion ((Zav l).finite_toSet.subset fun e he => he.1) fun e _ => ?_
  have h2 : Za6 e.1.1 e.2 =
      (fun t : ℝ => Zau (Zai (1 - t) e.1.1) (Zai t e.2)) '' Set.Icc 0 1 := by
    ext x
    constructor
    . rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
    . rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
  rw [h2]
  exact isCompact_Icc.image (by unfold Zau Zai; fun_prop)
lemma Zg2 (l : SP) (hl : Good l) (i j : Id) (hij : i ≠ j) (hc : i.1 = j.1) (x y : Point)
    (hx : x ∈ Zaz l i) (hy : y ∈ Zaz l j) :
    0 < ZbS (Zaz l i) (Zaz l j) /\ ZbS (Zaz l i) (Zaz l j) <= Zao x y := by
  constructor
  . obtain ⟨q, hq, hmin⟩ := ((ZdD l i).prod (ZdD l j)).exists_isMinOn
      ⟨(x, y), hx, hy⟩ Zew.continuousOn
    have hpos : 0 < Zao q.1 q.2 := by
      rcases (Real.sqrt_nonneg ((q.1.1 - q.2.1) ^ 2 + (q.1.2 - q.2.2) ^ 2)).eq_or_lt with h | h
      . exfalso
        have h0 := (Real.sqrt_eq_zero (by positivity)).mp h.symm
        have h1 : q.1.1 - q.2.1 = 0 := by nlinarith [sq_nonneg (q.1.1 - q.2.1), sq_nonneg (q.1.2 - q.2.2)]
        have h2 : q.1.2 - q.2.2 = 0 := by nlinarith [sq_nonneg (q.1.1 - q.2.1), sq_nonneg (q.1.2 - q.2.2)]
        have h3 : q.1 = q.2 := Prod.ext (by linarith) (by linarith)
        exact Zi5 l hl i j hij hc q.1 hq.1 (by rw [h3]; exact hq.2)
      . exact h
    refine lt_of_lt_of_le hpos (le_csInf ⟨_, x, hx, y, hy, rfl⟩ ?_)
    rintro d ⟨a, ha, b, hb, rfl⟩
    exact hmin (show (a, b) ∈ Zaz l i ×ˢ Zaz l j from ⟨ha, hb⟩)
  . refine csInf_le ⟨0, ?_⟩ ⟨x, hx, y, hy, rfl⟩
    rintro d ⟨a, ha, b, hb, rfl⟩
    exact Real.sqrt_nonneg _
lemma ZjV (l : SP) (i j : Id) (hi : i ∈ Zag l) (hj : j ∈ Zag l) (hij : i ≠ j) (hc : i.1 = j.1) :
    Real.sqrt (Zam (reg l) / ZbS (Zaz l i) (Zaz l j)) <= Vf l := by
  have h0 : ∀ i j : Id, 0 <= (if i ≠ j /\ i.1 = j.1 then
      Real.sqrt (Zam (reg l) / ZbS (Zaz l i) (Zaz l j)) else 0) := by
    intro i j; split_ifs
    . exact Real.sqrt_nonneg _
    . exact le_rfl
  have h1 := Finset.single_le_sum (f := fun j => (if i ≠ j /\ i.1 = j.1 then
      Real.sqrt (Zam (reg l) / ZbS (Zaz l i) (Zaz l j)) else 0)) (s := (Zag l).toFinset)
      (fun j _ => h0 i j) (List.mem_toFinset.mpr hj)
  have h2 := Finset.single_le_sum (f := fun i => ∑ j ∈ (Zag l).toFinset, (if i ≠ j /\ i.1 = j.1 then
      Real.sqrt (Zam (reg l) / ZbS (Zaz l i) (Zaz l j)) else 0)) (s := (Zag l).toFinset)
      (fun i _ => Yj fun j _ => h0 i j) (List.mem_toFinset.mpr hi)
  rw [if_pos ⟨hij, hc⟩] at h1
  exact h1.trans h2
lemma Zed (a b : ℝ) (u w : Point) (t : ℝ)
    (ht : t ∈ Set.uIcc (a * u.1 + b * u.2) (a * w.1 + b * w.2)) :
    ∃ x ∈ Za6 u w, a * x.1 + b * x.2 = t := by
  rw [<- segment_eq_uIcc] at ht
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := ht
  refine ⟨_, ⟨q, ⟨hq, by linarith⟩, rfl⟩, ?_⟩
  have : p = 1 - q := by linarith
  subst this
  simp only [Zau, Zai, smul_eq_mul]; ring
lemma Zhk (l : SP) (hl : Good l) (M : ℝ) (hM : Vf l <= M) (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (w : ℝ)
    (hw : ∀ x ∈ reg l, ∀ y ∈ reg l, |(-b * x.1 + a * x.2) - (-b * y.1 + a * y.2)| <= w) :
    Zam (reg l) <= M ^ 2 * w := by
  by_contra hcon
  push Not at hcon
  have hlen : 3 <= l.length := hl.conv.1
  let φ : Point × Id -> ℝ × Id := fun x => (a * x.1.1 + b * x.1.2, x.2)
  have hE : G_E (l.map φ) = (Zav l).map (fun e => (φ e.1, a * e.2.1 + b * e.2.2)) := by
    unfold G_E Zav
    rw [List.map_map]
    have : (Prod.fst ∘ φ) = (fun p : Point => a * p.1 + b * p.2) ∘ Prod.fst := rfl
    rw [this, <- List.map_map, <- List.map_rotate, List.zip_map]
    rfl
  have hov : ZiT (G_E (l.map φ)) := by
    intro A hA B hB hc t htA htB
    rw [hE] at hA hB
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hA
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hB
    by_contra hne
    obtain ⟨x, hx, hxt⟩ := Zed a b e.1.1 e.2 t htA
    obtain ⟨y, hy, hyt⟩ := Zed a b e'.1.1 e'.2 t htB
    have hne' : e.1.2 ≠ e'.1.2 := hne
    have hc' : e.1.2.1 = e'.1.2.1 := hc
    obtain ⟨s1, s2⟩ := Zg2 l hl e.1.2 e'.1.2 hne' hc' x y ⟨e, he, rfl, hx⟩ ⟨e', he', rfl, hy⟩
    have hd : Zao x y <= w := by
      have h1 := hw x (ZeQ l hl e he hx) y (ZeQ l hl e' he' hy)
      refine le_trans (le_of_eq ?_) h1
      rw [<- Real.sqrt_sq_eq_abs]
      unfold Zao
      congr 1
      have h2 : a * x.1 + b * x.2 - (a * y.1 + b * y.2) = 0 := by linarith
      have h3 : (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 = (a ^ 2 + b ^ 2) * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
        rw [hab, one_mul]
      have h4 : (a ^ 2 + b ^ 2) * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) =
        (a * x.1 + b * x.2 - (a * y.1 + b * y.2)) ^ 2 + (-b * x.1 + a * x.2 - (-b * y.1 + a * y.2)) ^ 2 := by ring
      rw [h3, h4, h2]; ring
    have hmem : ∀ e ∈ Zav l, e.1.2 ∈ Zag l := by
      intro e he
      exact List.mem_map.mpr ⟨e.1, (List.of_mem_zip (show (e.1, e.2) ∈ _ from he)).1, rfl⟩
    have h5 := (ZjV l e.1.2 e'.1.2 (hmem e he) (hmem e' he') hne' hc').trans hM
    have h6 := (Real.sqrt_le_iff.mp h5).2
    rw [div_le_iff₀ s1] at h6
    nlinarith [Ya (s2.trans hd) (sq_nonneg M)]
  have h7 := Zin (l.length - 1) (l.map φ) (by simp; omega) hov
  have h8 : (l.map φ).map Prod.snd = Zag l := by
    rw [List.map_map]; rfl
  rw [h8] at h7
  have := hl.ids.2
  omega
lemma ZiW (K : Set Point) (hK : IsCompact K) (p q s : Point)
    (h : ∀ x y : ℝ, 0 <= x -> x <= 1 / 2 -> 0 <= y -> y <= 1 / 2 ->
      Zau p (Zau (Zai x (Zaf q p)) (Zai y (Zaf s p))) ∈ K) :
    |Zac (Zaf q p) (Zaf s p)| / 4 <= volume.real K := by
  let A : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    !![(Zaf q p).1, (Zaf s p).1; (Zaf q p).2, (Zaf s p).2]
  have hdet : LinearMap.det A = Zac (Zaf q p) (Zaf s p) := by
    rw [LinearMap.det_toLin, Matrix.det_fin_two_of]; unfold Zac; ring
  let B : Set (ℝ × ℝ) := Set.Icc 0 (1 / 2) ×ˢ Set.Icc 0 (1 / 2)
  have hsub : (fun z => p + z) '' (A '' B) ⊆ K := by
    rintro _ ⟨_, ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩, rfl⟩
    have h1 := h x y hx.1 hx.2 hy.1 hy.2
    convert h1 using 1
    ext <;> simp [A, Matrix.toLin_finTwoProd_apply, Zau, Zai] <;> ring
  have hvol : volume ((fun z => p + z) '' (A '' B)) = ENNReal.ofReal |Zac (Zaf q p) (Zaf s p)| * volume B := by
    rw [Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, hdet]
  have hB : volume.real B = 1 / 4 := by
    show (volume (Set.Icc (0:ℝ) (1 / 2) ×ˢ Set.Icc (0:ℝ) (1 / 2))).toReal = _
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have h2 : volume.real _ <= volume.real K := measureReal_mono hsub hK.measure_lt_top.ne
  have h3 : volume.real ((fun z => p + z) '' (A '' B)) = |Zac (Zaf q p) (Zaf s p)| * volume.real B := by
    unfold Measure.real
    rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [h3, hB] at h2
  linarith
lemma ZgV (l : SP) (hl : Good l) (x : Point) (hx : x ∈ reg l) :
    x ∈ Set.Icc ((-1/2, -1/2) : Point) (1/2, 1/2) := by
  have hs := hl.conv.2.1
  have h1 := Zar hl.conv hx (α := 1) (β := 0) (c := 1/2)
    (fun i => by have := abs_le.mp (hs i).1; linarith)
  have h2 := Zar hl.conv hx (α := -1) (β := 0) (c := 1/2)
    (fun i => by have := abs_le.mp (hs i).1; linarith)
  have h3 := Zar hl.conv hx (α := 0) (β := 1) (c := 1/2)
    (fun i => by have := abs_le.mp (hs i).2; linarith)
  have h4 := Zar hl.conv hx (α := 0) (β := -1) (c := 1/2)
    (fun i => by have := abs_le.mp (hs i).2; linarith)
  exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, ⟨by simp only; linarith, by simp only; linarith⟩⟩
lemma Zft (l : SP) (hl : Good l) : IsCompact (reg l) := by
  refine isCompact_Icc.of_isClosed_subset ?_ (fun x hx => ZgV l hl x hx)
  have : reg l = ⋂ i : Fin (Zah l).1, {x | 0 <= Zac (Zaf (Zab (Zah l) (Zad (Zah l) i))
      (Zab (Zah l) i)) (Zaf x (Zab (Zah l) i))} := by
    ext x
    constructor
    . intro h; exact Set.mem_iInter.mpr fun i => h i
    . intro h i; exact Set.mem_iInter.mp h i
  rw [this]
  exact isClosed_iInter fun i => isClosed_le continuous_const (by unfold Zac Zaf; fun_prop)
lemma Zjh (K : Set Point) (hK : IsCompact K) (hne : K.Nonempty) (D : ℝ)
    (hD : ∀ x ∈ K, ∀ y ∈ K, Zao x y <= D) (θ : ℝ) : 0 <= wid K θ /\ wid K θ <= D := by
  have hc : Continuous (fun x : Point => normalCoord x θ) := by unfold normalCoord; fun_prop
  have hi := hK.image hc
  have hin := hne.image (fun x : Point => normalCoord x θ)
  constructor
  . exact sub_nonneg.mpr (csInf_le_csSup hin hi.bddBelow hi.bddAbove)
  . unfold wid
    rw [sub_le_iff_le_add]
    refine csSup_le hin ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [<- sub_le_iff_le_add']
    refine le_csInf hin ?_
    rintro _ ⟨y, hy, rfl⟩
    have h1 := hD x hx y hy
    have h2 : normalCoord x θ - normalCoord y θ <= Zao x y := by
      apply Real.le_sqrt_of_sq_le
      unfold normalCoord
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg ((x.1 - y.1) * Real.sin θ - (x.2 - y.2) * Real.cos θ)]
    dsimp only
    linarith
theorem fat (M : ℝ) : ∃ c : ℝ, 0 < c /\ ∀ l, Good l -> Vf l <= M -> c * Zam (reg l) ^ 2 <= volume.real (reg l) := by
  set N := max M 1 with hN
  have hN1 : 1 <= N := le_max_right _ _
  have hpi := Real.pi_pos
  refine ⟨1 / (8 * Real.pi * N ^ 2), by positivity, ?_⟩
  intro l hl hV
  have hK := Zft l hl
  have hne : (reg l).Nonempty := ⟨_, ZaA hl.conv ⟨0, by have := hl.conv.1; omega⟩⟩
  obtain ⟨⟨p, q⟩, ⟨hp, hq⟩, hmax⟩ := (hK.prod hK).exists_isMaxOn (hne.prod hne) Zew.continuousOn
  have hD : ∀ x ∈ reg l, ∀ y ∈ reg l, Zao x y <= Zao p q := fun x hx y hy =>
    hmax (show (x, y) ∈ reg l ×ˢ reg l from ⟨hx, hy⟩)
  dsimp only at hp hq
  set D := Zao p q with hDdef
  have hs0 : 0 <= Zam (reg l) := intervalIntegral.integral_nonneg hpi.le fun θ _ => (Zjh _ hK hne D hD θ).1
  have hs1 : Zam (reg l) <= Real.pi * D := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi) (f := wid (reg l)) (C := D)
      (fun θ _ => by
        obtain ⟨h1, h2⟩ := Zjh _ hK hne D hD θ
        rw [Real.norm_eq_abs, abs_of_nonneg h1]; exact h2)
    rw [sub_zero, abs_of_pos hpi] at this
    calc Zam (reg l) <= ‖∫ θ in (0:ℝ)..Real.pi, wid (reg l) θ‖ := Real.le_norm_self _
      _ <= D * Real.pi := this
      _ = _ := mul_comm _ _
  rcases hs0.eq_or_lt with hz | hz
  . rw [<- hz]; simp
  have hDpos : 0 < D := by
    by_contra hc
    nlinarith [mul_nonneg hpi.le (sub_nonneg.mpr (not_lt.mp hc))]
  have hDsq : D ^ 2 = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := Real.sq_sqrt (by positivity)
  set a := (q.1 - p.1) / D with ha
  set b := (q.2 - p.2) / D with hb
  have ha' : q.1 - p.1 = a * D := by rw [ha]; field_simp
  have hb' : q.2 - p.2 = b * D := by rw [hb]; field_simp
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have : (a ^ 2 + b ^ 2) * D ^ 2 = 1 * D ^ 2 := by
      have e1 : (p.1 - q.1) ^ 2 = (a * D) ^ 2 := by rw [<- ha']; ring
      have e2 : (p.2 - q.2) ^ 2 = (b * D) ^ 2 := by rw [<- hb']; ring
      rw [e1, e2] at hDsq
      linarith
    exact mul_right_cancel₀ (by positivity) this
  obtain ⟨s, hs, hsmax⟩ := hK.exists_isMaxOn hne
    (show Continuous (fun x : Point => |(-b * x.1 + a * x.2) - (-b * p.1 + a * p.2)|) by fun_prop).continuousOn
  set h := |(-b * s.1 + a * s.2) - (-b * p.1 + a * p.2)| with hh
  have hmx : ∀ x ∈ reg l, |(-b * x.1 + a * x.2) - (-b * p.1 + a * p.2)| <= h := fun x hx => hsmax hx
  have hw := Zhk l hl N (hV.trans (le_max_left _ _)) a b hab (2 * h) (by
    intro x hx y hy
    have h1 := abs_le.mp (hmx x hx)
    have h2 := abs_le.mp (hmx y hy)
    exact abs_le.mpr ⟨by linarith, by linarith⟩)
  have hcross : |Zac (Zaf q p) (Zaf s p)| = D * h := by
    have : Zac (Zaf q p) (Zaf s p) = D * ((-b * s.1 + a * s.2) - (-b * p.1 + a * p.2)) := by
      unfold Zac Zaf; dsimp only; rw [ha', hb']; ring
    rw [this, abs_mul, abs_of_pos hDpos]
  have harea := ZiW (reg l) hK p q s (by
    intro x y hx hx1 hy hy1 i
    have e1 := hp i
    have e2 := hq i
    have e3 := hs i
    have : ∀ U V : Point, Zac V (Zaf (Zau p (Zau (Zai x (Zaf q p)) (Zai y (Zaf s p)))) U) =
        (1 - x - y) * Zac V (Zaf p U) + x * Zac V (Zaf q U) + y * Zac V (Zaf s U) := by
      intro U V; unfold Zac Zaf Zau Zai; ring
    rw [this]
    have h0 : 0 <= 1 - x - y := by linarith
    positivity)
  rw [hcross] at harea
  have hh0 : 0 <= h := abs_nonneg _
  have hfin : Zam (reg l) ^ 2 <= (8 * Real.pi * N ^ 2) * (D * h / 4) := by
    calc Zam (reg l) ^ 2 = Zam (reg l) * Zam (reg l) := sq _
      _ <= (Real.pi * D) * (N ^ 2 * (2 * h)) := mul_le_mul hs1 hw hs0 (by positivity)
      _ = _ := by ring
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  exact hfin.trans (Ya harea (by positivity))
def Zde : SP -> Point -> List ((Point × Id) × Point)
  | [], _ => []
  | x :: xs, p => (x, (xs.map Prod.fst).headD p) :: Zde xs p
lemma ZhI (xs : SP) (p : Point) : ∀ x, (x :: xs).zip (xs.map Prod.fst ++ [p]) = Zde (x :: xs) p := by
  induction xs with
  | nil => intro x; simp [Zde]
  | cons y ys ih =>
    intro x
    have h := ih y
    simp only [List.map_cons, Yl, List.zip_cons_cons, h]
    simp [Zde]
lemma Zeb (x : Point × Id) (xs : SP) : Zav (x :: xs) = Zde (x :: xs) x.1 := by
  rw [<- ZhI]
  simp [Zav, List.rotate_cons_succ]
lemma ZeB (A B : SP) (p : Point) :
    Zde (A ++ B) p = Zde A ((B.map Prod.fst).headD p) ++ Zde B p := by
  induction A with
  | nil => simp [Zde]
  | cons a A ih =>
    cases A with
    | nil => simp [Zde]
    | cons b A' =>
      simp only [Yl] at ih ⊢
      rw [Zde, ih, Zde.eq_2 ((B.map Prod.fst).headD p) a (b :: A')]
      simp
lemma Zdy (r p : Point) (e : (Point × Id) × Point) : ∀ A : SP, e ∈ Zde A p ->
    (e ∈ Zde A r /\ e.1 ∈ A /\ ∃ y ∈ A, y.1 = e.2) \/ (∃ h : A ≠ [], e = (A.getLast h, p)) := by
  intro A
  induction A with
  | nil => intro h; simp [Zde] at h
  | cons a A ih =>
    intro h
    rw [Zde, List.mem_cons] at h
    cases A with
    | nil =>
      right
      rcases h with h | h
      . exact ⟨by simp, by simpa using h⟩
      . simp [Zde] at h
    | cons b A' =>
      rcases h with h | h
      . left
        subst h
        refine ⟨by simp [Zde], by simp, b, by simp, by simp⟩
      . rcases ih h with ⟨h1, h2, y, hy, h3⟩ | ⟨h1, h2⟩
        . left
          refine ⟨by rw [Zde]; exact Yg _ h1, Yg _ h2, y,
            Yg _ hy, h3⟩
        . right
          exact ⟨by simp, by rw [h2]; simp⟩
lemma ZdA (p : Point) : ∀ (A : SP) (h : A ≠ []), (A.getLast h, p) ∈ Zde A p := by
  intro A
  induction A with
  | nil => intro h; exact absurd rfl h
  | cons a A ih =>
    intro h
    cases A with
    | nil => simp [Zde]
    | cons b A' =>
      rw [Zde]
      refine Yg _ ?_
      have := ih (by simp)
      simpa using this
lemma Zgz (h : Bool) (z : Draw) (κ : Id) (p : Point) (hp : ¬ Zaa h z p < 0) :
    ∀ (A : SP) (hA : A ≠ []), (∀ x ∈ A, Zaa h z x.1 < 0) ->
    (Zde A p).flatMap (Zda h z κ) = A ++ [(Zan (A.getLast hA).1 p
      (Zaa h z (A.getLast hA).1) (Zaa h z p), κ)] := by
  intro A
  induction A with
  | nil => intro h; exact absurd rfl h
  | cons a A ih =>
    intro hA hn
    have ha := hn a (by simp)
    cases A with
    | nil => simp [Zde, Zda, ha, hp]
    | cons b A' =>
      have hb := hn b (by simp)
      have := ih (by simp) (fun x hx => hn x (Yg _ hx))
      rw [Zde, List.flatMap_cons, this]
      simp [Zda, ha, hb]
lemma Zgu (h : Bool) (z : Draw) (κ : Id) (p : Point) (hp : Zaa h z p < 0) :
    ∀ (B : SP) (hB : B ≠ []), (∀ x ∈ B, 0 < Zaa h z x.1) ->
    (Zde B p).flatMap (Zda h z κ) = [(Zan (B.getLast hB).1 p
      (Zaa h z (B.getLast hB).1) (Zaa h z p), (B.getLast hB).2)] := by
  intro B
  induction B with
  | nil => intro h; exact absurd rfl h
  | cons a A ih =>
    intro hA hn
    have ha := not_lt.mpr (hn a (by simp)).le
    cases A with
    | nil => simp [Zde, Zda, ha, hp]
    | cons b A' =>
      have hb := not_lt.mpr (hn b (by simp)).le
      have := ih (by simp) (fun x hx => hn x (Yg _ hx))
      rw [Zde, List.flatMap_cons, this]
      simp [Zda, ha, hb]
lemma ZeJ {l l' : SP} (h : l ~r l') : Zav l ~r Zav l' := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨n, ?_⟩
  unfold Zav
  have hz : ∀ (a : SP) (b : List Point), a.zip b = List.zipWith Prod.mk a b := fun _ _ => rfl
  rw [hz, hz, List.zipWith_rotate_distrib _ _ _ _ (by simp), List.map_rotate,
    List.rotate_rotate, List.rotate_rotate, Nat.add_comm]
lemma Zfg {α β : Type*} {l l' : List α} (f : α -> List β) (h : l ~r l') :
    l.flatMap f ~r l'.flatMap f := by
  obtain ⟨n, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod, List.flatMap_append]
  conv_lhs => rw [<- List.take_append_drop (n % l.length) l, List.flatMap_append]
  exact List.isRotated_append
lemma Zf1 (l : SP) (g : Id -> Id) : Zav (l.map (fun p => (p.1, g p.2))) =
    (Zav l).map (fun e => ((e.1.1, g e.1.2), e.2)) := by
  unfold Zav
  rw [List.map_map]
  have : (Prod.fst ∘ fun p : Point × Id => (p.1, g p.2)) = Prod.fst := rfl
  rw [this, List.zip_map_left]
  rfl
lemma ZcD (h : Bool) (z : Draw) (u w : Point) (t : ℝ) :
    Zaa h z (Zau (Zai (1 - t) u) (Zai t w)) =
      (1 - t) * Zaa h z u + t * Zaa h z w := by
  unfold Zaa normalCoord Zau Zai
  ring
lemma ZgU {fu fw : ℝ} (h : (fu < 0 /\ 0 < fw) \/ (0 < fu /\ fw < 0)) :
    0 <= fu / (fu - fw) /\ fu / (fu - fw) <= 1 /\ (1 - fu / (fu - fw)) * fu + fu / (fu - fw) * fw = 0 := by
  have hne : fu - fw ≠ 0 := by rcases h with h | h <;> intro h0 <;> linarith [h.1, h.2]
  refine ⟨?_, ?_, by field_simp; ring⟩
  . rcases h with h | h
    . exact div_nonneg_of_nonpos h.1.le (by linarith [h.1, h.2])
    . exact div_nonneg h.1.le (by linarith [h.1, h.2])
  . rcases h with h | h
    . rw [div_le_one_of_neg (by linarith [h.1, h.2])]; linarith [h.2]
    . rw [div_le_one (by linarith [h.1, h.2])]; linarith [h.2]
lemma Zhd (l : SP) (hl : Zae (Zah l)) (z : Draw) (hg : gp l z) (hh : ZaE l z) (h : Bool) :
    ∃ A B : SP, A ≠ [] /\ B ≠ [] /\ (A ++ B) ~r l /\
      (∀ x ∈ A, Zaa h z x.1 < 0) /\ (∀ x ∈ B, 0 < Zaa h z x.1) := by
  obtain ⟨A, B, hA, hB, hr, h1, h2, -⟩ := Ze2 l hl z hg hh
  have hneg : ∀ p, Zaa false z p = - Zaa true z p := by
    intro p; simp [Zaa]
  cases h
  . refine ⟨B, A, hB, hA, List.isRotated_append.trans hr, h2, fun x hx => ?_⟩
    rw [hneg]; linarith [h1 x hx]
  . refine ⟨A, B, hA, hB, hr, h1, fun x hx => ?_⟩
    have := h2 x hx
    rw [hneg] at this; linarith
lemma Zff (c : Bool) (a b : Id) (k : ℕ) : ZaJ c a b (Zaw c a b k) = Zaw c a b k := by
  unfold ZaJ Zaw
  split_ifs <;> simp_all
lemma ZiC (l : SP) (z : Draw) (h : Bool) (A B : SP) (hA : A ≠ []) (hB : B ≠ []) (hr : (A ++ B) ~r l)
    (hn : ∀ x ∈ A, Zaa h z x.1 < 0) (hp : ∀ x ∈ B, 0 < Zaa h z x.1) :
    (Zag (cut h z l) ~r Zaq z.2 (A.getLast hA).2 (B.getLast hB).2 (Zax (Zag l)) (Zag A)) /\
    (∀ e ∈ Zav l, Zaa h z e.1.1 < 0 -> 0 < Zaa h z e.2 -> e.1.2 = Zcm h z l) /\
    (∀ e ∈ Zav l, 0 < Zaa h z e.1.1 -> Zaa h z e.2 < 0 -> e.1.2 = Ze3 h z l) /\
    ∀ e' ∈ Zav (cut h z l),
      (e'.1.2 = Zaw z.2 (Zcm h z l) (Ze3 h z l) (Zax (Zag l)) /\
        ∀ x ∈ Za6 e'.1.1 e'.2, Zaa h z x = 0) \/
      ∃ e ∈ Zav l, ZaJ z.2 (Zcm h z l) (Ze3 h z l) e.1.2 = e'.1.2 /\
        Za6 e'.1.1 e'.2 ⊆ Za6 e.1.1 e.2 /\
        ((Zaa h z e.1.1 < 0 /\ Zaa h z e.2 < 0) \/ e.1.2 = Zcm h z l \/ e.1.2 = Ze3 h z l) := by
  obtain ⟨a0, A', rfl⟩ := List.exists_cons_of_ne_nil hA
  obtain ⟨b0, B', rfl⟩ := List.exists_cons_of_ne_nil hB
  have ha0 := hn a0 (by simp)
  have hb0 := hp b0 (by simp)
  have hE : Zav ((a0 :: A') ++ (b0 :: B')) = Zde (a0 :: A') b0.1 ++ Zde (b0 :: B') a0.1 := by
    rw [Yl, Zeb, <- Yl, ZeB]
    simp
  have hEl := (ZeJ hr)
  have hmem : ∀ e, e ∈ Zav l ↔ e ∈ Zde (a0 :: A') b0.1 \/ e ∈ Zde (b0 :: B') a0.1 := by
    intro e
    rw [<- hEl.mem_iff, hE, List.mem_append]
  have hAl := hn _ (List.getLast_mem hA)
  have hBl := hp _ (List.getLast_mem hB)
  have hu1 : ∀ e ∈ Zav l, Zaa h z e.1.1 < 0 -> 0 < Zaa h z e.2 -> e.1.2 = ((a0 :: A').getLast hA).2 := by
    intro e he h1 h1'
    rcases (hmem _).1 he with h2 | h2
    . rcases Zdy b0.1 _ e _ h2 with ⟨-, -, y, hy, h3⟩ | ⟨_, h3⟩
      . have := hn y hy; rw [h3] at this; linarith
      . simp [h3]
    . rcases Zdy a0.1 _ e _ h2 with ⟨-, h3, -⟩ | ⟨_, h3⟩
      . linarith [hp _ h3]
      . rw [h3] at h1; linarith [h1]
  have hu2 : ∀ e ∈ Zav l, 0 < Zaa h z e.1.1 -> Zaa h z e.2 < 0 -> e.1.2 = ((b0 :: B').getLast hB).2 := by
    intro e he h1 h1'
    rcases (hmem _).1 he with h2 | h2
    . rcases Zdy b0.1 _ e _ h2 with ⟨-, h3, -⟩ | ⟨_, h3⟩
      . linarith [hn _ h3]
      . rw [h3] at h1; linarith
    . rcases Zdy a0.1 _ e _ h2 with ⟨-, -, y, hy, h3⟩ | ⟨_, h3⟩
      . have := hp y hy; rw [h3] at this; linarith
      . simp [h3]
  have hout : Zcm h z l = ((a0 :: A').getLast hA).2 := by
    unfold Zcm
    cases hf : (Zav l).find? (fun p => decide (Zaa h z p.1.1 < 0) && decide (0 < Zaa h z p.2)) with
    | none =>
      exfalso
      rw [List.find?_eq_none] at hf
      refine hf _ ((hmem _).2 (Or.inl (ZdA b0.1 _ hA))) ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hAl, hb0⟩
    | some e =>
      have h1 := List.find?_some hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      exact hu1 e (List.mem_of_find?_eq_some hf) h1.1 h1.2
  have hin : Ze3 h z l = ((b0 :: B').getLast hB).2 := by
    unfold Ze3
    cases hf : (Zav l).find? (fun p => decide (0 < Zaa h z p.1.1) && decide (Zaa h z p.2 < 0)) with
    | none =>
      exfalso
      rw [List.find?_eq_none] at hf
      refine hf _ ((hmem _).2 (Or.inr (ZdA a0.1 _ hB))) ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hBl, ha0⟩
    | some e =>
      have h1 := List.find?_some hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      exact hu2 e (List.mem_of_find?_eq_some hf) h1.1 h1.2
  set a := Zcm h z l
  set b := Ze3 h z l
  set κ := Zaw z.2 a b (Zax (Zag l)) with hκ
  set P := Zan ((a0 :: A').getLast hA).1 b0.1 (Zaa h z ((a0 :: A').getLast hA).1) (Zaa h z b0.1) with hP
  set Q := Zan ((b0 :: B').getLast hB).1 a0.1 (Zaa h z ((b0 :: B').getLast hB).1) (Zaa h z a0.1) with hQ
  have hcut : cut h z l ~r (((a0 :: A') ++ [(P, κ), (Q, b)]).map (fun p => (p.1, ZaJ z.2 a b p.2))) := by
    unfold cut
    refine List.IsRotated.map ?_ _
    refine (Zfg _ hEl.symm).trans ?_
    rw [hE, List.flatMap_append, Zgz h z _ b0.1 (not_lt.mpr hb0.le) _ hA hn,
      Zgu h z _ a0.1 ha0 _ hB hp]
    rw [hin]
    simp [hP, hQ, List.append_assoc]
    rfl
  refine ⟨?_, fun e he h1 h2 => (hu1 e he h1 h2).trans hout.symm,
    fun e he h1 h2 => (hu2 e he h1 h2).trans hin.symm, ?_⟩
  . have h1 : Zag (cut h z l) ~r Zag (((a0 :: A') ++ [(P, κ), (Q, b)]).map (fun p => (p.1, ZaJ z.2 a b p.2))) :=
      hcut.map _
    refine h1.trans ?_
    rw [<- hout, <- hin]
    have h2 : Zag (((a0 :: A') ++ [(P, κ), (Q, b)]).map (fun p => (p.1, ZaJ z.2 a b p.2))) =
        ((Zag (a0 :: A') ++ [κ]) ++ [b]).map (ZaJ z.2 a b) := by
      simp [Zag, Function.comp_def]
    rw [h2]
    unfold Zaq
    refine List.IsRotated.map ?_ _
    exact List.isRotated_append
  intro e' he'
  rw [(ZeJ hcut).mem_iff, Zf1, List.mem_map] at he'
  obtain ⟨e, he, rfl⟩ := he'
  rw [Yl, Zeb, <- Yl, ZeB, List.mem_append] at he
  have hI1 := ZgU (Or.inl ⟨hAl, hb0⟩)
  have hI2 := ZgU (Or.inr ⟨hBl, ha0⟩)
  have hP0 : Zaa h z P = 0 := by
    rw [hP]; unfold Zan; rw [ZcD]; exact hI1.2.2
  have hQ0 : Zaa h z Q = 0 := by
    rw [hQ]; unfold Zan; rw [ZcD]; exact hI2.2.2
  rcases he with he | he
  . rcases Zdy b0.1 _ e _ he with ⟨h1, h2, y, hy, h3⟩ | ⟨_, h3⟩
    . right
      exact ⟨e, (hmem e).2 (Or.inl h1), rfl, subset_rfl, Or.inl ⟨hn _ h2, h3 ▸ hn _ hy⟩⟩
    . right
      refine ⟨_, (hmem _).2 (Or.inl (ZdA b0.1 _ hA)), by rw [h3], ?_, Or.inr (Or.inl hout.symm)⟩
      rw [h3]
      rintro x ⟨s, ⟨hs0, hs1⟩, rfl⟩
      simp only [List.map_cons, List.headD_cons]
      set τ := Zaa h z ((a0 :: A').getLast hA).1 / (Zaa h z ((a0 :: A').getLast hA).1 - Zaa h z b0.1) with hτ
      refine ⟨s * τ, ⟨mul_nonneg hs0 hI1.1, mul_le_one₀ hs1 hI1.1 hI1.2.1⟩, ?_⟩
      rw [hP]
      unfold Zan
      simp only [<- hτ]
      ext <;> simp [Zau, Zai] <;> ring
  . simp only [Zde, List.map_cons, List.map_nil, List.headD_cons, List.headD_nil, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with he | he
    . left
      rw [he]
      refine ⟨Zff _ _ _ _, ?_⟩
      rintro x ⟨s, -, rfl⟩
      rw [ZcD, hP0, hQ0]; ring
    . right
      refine ⟨_, (hmem _).2 (Or.inr (ZdA a0.1 _ hB)), by rw [he, hin], ?_, Or.inr (Or.inr hin.symm)⟩
      rw [he]
      rintro x ⟨s, ⟨hs0, hs1⟩, rfl⟩
      set τ := Zaa h z ((b0 :: B').getLast hB).1 / (Zaa h z ((b0 :: B').getLast hB).1 - Zaa h z a0.1) with hτ
      refine ⟨(1 - s) * τ + s, ⟨by nlinarith [hI2.1, hI2.2.1], by nlinarith [hI2.1, hI2.2.1]⟩, ?_⟩
      rw [hQ]
      unfold Zan
      simp only [<- hτ]
      ext <;> simp [Zau, Zai] <;> ring
lemma ZjT (l : SP) (hl : Zae (Zah l)) (z : Draw) (hg : gp l z) (hh : ZaE l z) (h : Bool) :
    (∀ e ∈ Zav l, Zaa h z e.1.1 < 0 -> 0 < Zaa h z e.2 -> e.1.2 = Zcm h z l) /\
    (∀ e ∈ Zav l, 0 < Zaa h z e.1.1 -> Zaa h z e.2 < 0 -> e.1.2 = Ze3 h z l) /\
    ∀ e' ∈ Zav (cut h z l),
      (e'.1.2 = Zaw z.2 (Zcm h z l) (Ze3 h z l) (Zax (Zag l)) /\
        ∀ x ∈ Za6 e'.1.1 e'.2, Zaa h z x = 0) \/
      ∃ e ∈ Zav l, ZaJ z.2 (Zcm h z l) (Ze3 h z l) e.1.2 = e'.1.2 /\
        Za6 e'.1.1 e'.2 ⊆ Za6 e.1.1 e.2 /\
        ((Zaa h z e.1.1 < 0 /\ Zaa h z e.2 < 0) \/ e.1.2 = Zcm h z l \/ e.1.2 = Ze3 h z l) := by
  obtain ⟨A, B, hA, hB, hr, hn, hp⟩ := Zhd l hl z hg hh h
  exact (ZiC l z h A B hA hB hr hn hp).2
lemma Zhg {α : Type*} (w : List α) : w.zip (w.rotate 1) =
    List.ofFn (fun i : Fin w.length => (w.get i, w.get (Zal w.length i))) := by
  apply List.ext_getElem
  . simp
  . intro i h1 h2
    simp [List.getElem_rotate, Zal]
def ZaV (l : SP) (i : Fin l.length) : Fin l.length := Zal l.length i
lemma Za7 (l : SP) (e : (Point × Id) × Point) :
    e ∈ Zav l ↔ ∃ i : Fin l.length, e = (l.get i, (l.get (ZaV l i)).1) := by
  have : Zav l = List.ofFn (fun i : Fin l.length => (l.get i, (l.get (ZaV l i)).1)) := by
    unfold Zav
    apply List.ext_getElem
    . simp
    . intro i h1 h2
      simp [List.getElem_rotate, Zal, ZaV]
  rw [this, List.mem_ofFn]
  constructor
  . rintro ⟨i, hi⟩; exact ⟨i, hi.symm⟩
  . rintro ⟨i, hi⟩; exact ⟨i, hi.symm⟩
lemma ZfA (l : SP) : (Zag l).zip ((Zag l).rotate 1) =
    List.ofFn (fun i : Fin l.length => ((l.get i).2, (l.get (ZaV l i)).2)) := by
  unfold Zag
  rw [<- List.map_rotate, List.zip_map, Zhg, List.map_ofFn]
  rfl
lemma ZiG (l : SP) (h : ZdQ (Zag l)) (i : Fin l.length)
    (hc : (l.get i).2.1 = (l.get (ZaV l i)).2.1) : (l.get i).2 = (l.get (ZaV l i)).2 := by
  refine h ((l.get i).2, (l.get (ZaV l i)).2) ?_ hc
  rw [ZfA, List.mem_ofFn]
  exact ⟨i, rfl⟩
lemma Zfv {α : Type*} (p : α -> Bool) (L : List α) :
    (L.filter p).length = (L.map fun x => if p x = true then 1 else 0).sum := by
  induction L with
  | nil => simp
  | cons a L ih => by_cases h : p a <;> simp [h, ih]; omega
lemma ZjX (l : SP) : tr (Zag l) =
    ∑ i : Fin l.length, if (l.get i).2.1 ≠ (l.get (ZaV l i)).2.1 then 1 else 0 := by
  unfold tr
  rw [Zfv, ZfA, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
lemma Zcx (l : SP) (i : Fin l.length) :
    ((ZaV l i).1 = i.1 + 1 /\ i.1 + 1 < l.length) \/ ((ZaV l i).1 = 0 /\ i.1 + 1 = l.length) := by
  have hi := i.2
  unfold ZaV Zal
  by_cases h : i.1 + 1 < l.length
  . left; exact ⟨Nat.mod_eq_of_lt h, h⟩
  . right
    have h' : i.1 + 1 = l.length := by omega
    exact ⟨by simp [h'], h'⟩
lemma Zh6 (l : SP) (i : Fin l.length) : ∃ p, ZaV l p = i := by
  have hi := i.2
  by_cases h : i.1 = 0
  . refine ⟨⟨l.length - 1, by omega⟩, Fin.ext ?_⟩
    rcases Zcx l ⟨l.length - 1, by omega⟩ with h1 | h1 <;> simp at h1 <;> omega
  . refine ⟨⟨i.1 - 1, by omega⟩, Fin.ext ?_⟩
    rcases Zcx l ⟨i.1 - 1, by omega⟩ with h1 | h1 <;> simp at h1 <;> omega
lemma ZfD (l : SP) (hl : Zae (Zah l)) (i j k : Fin l.length) (h : ZbZ i j k) :
    0 < Zac (Zaf (l.get j).1 (l.get i).1) (Zaf (l.get k).1 (l.get i).1) := hl.2.2 i j k h
lemma Zje (l : SP) (hl : Zae (Zah l)) (h : Bool) (z : Draw) (k q : Fin l.length)
    (h0 : Zaa h z (l.get k).1 <= Zaa h z (l.get (ZaV l k)).1)
    (h2 : Zaa h z (l.get (ZaV l (ZaV l k))).1 <= Zaa h z (l.get (ZaV l k)).1)
    (h1 : Zaa h z (l.get (ZaV l k)).1 < 0) : Zaa h z (l.get q).1 <= 0 := by
  by_contra hq
  push Not at hq
  have hm : 3 <= l.length := hl.1
  have hk0 : q ≠ k := by rintro rfl; linarith
  have hk1 : q ≠ ZaV l k := by rintro rfl; linarith
  have hk2 : q ≠ ZaV l (ZaV l k) := by rintro rfl; linarith
  have e0 : q.1 ≠ k.1 := fun h => hk0 (Fin.ext h)
  have e1 : q.1 ≠ (ZaV l k).1 := fun h => hk1 (Fin.ext h)
  have e2 : q.1 ≠ (ZaV l (ZaV l k)).1 := fun h => hk2 (Fin.ext h)
  have v1 := Zcx l k
  have v2 := Zcx l (ZaV l k)
  have b0 := k.2
  have b1 := q.2
  have d1 := ZfD l hl k (ZaV l (ZaV l k)) q (by unfold ZbZ; omega)
  have d2 := ZfD l hl k (ZaV l k) (ZaV l (ZaV l k)) (by unfold ZbZ; omega)
  have d3 := ZfD l hl (ZaV l k) (ZaV l (ZaV l k)) q (by unfold ZbZ; omega)
  have d4 := ZfD l hl (ZaV l k) q k (by unfold ZbZ; omega)
  have hs : ∀ p, Zaa h z p = ((if h then -1 else 1) * Real.cos z.1.1) * p.1 +
      ((if h then -1 else 1) * Real.sin z.1.1) * p.2 + (-(if h then -1 else 1) * z.1.2) := by
    intro p; unfold Zaa normalCoord; ring
  have c1 := ZbI (l.get k).1 (l.get (ZaV l k)).1 (l.get (ZaV l (ZaV l k))).1 (l.get q).1
    ((if h then -1 else 1) * Real.cos z.1.1) ((if h then -1 else 1) * Real.sin z.1.1) (-(if h then -1 else 1) * z.1.2)
  have c2 := ZbI (l.get k).1 (l.get (ZaV l k)).1 (l.get (ZaV l (ZaV l k))).1 (l.get q).1 0 0 1
  dsimp only at c1 c2
  rw [<- hs, <- hs, <- hs, <- hs] at c1
  simp only [zero_mul, zero_add, mul_one] at c2
  nlinarith [mul_nonneg d3.le (sub_nonneg.2 h0), mul_nonneg d4.le (sub_nonneg.2 h2), mul_pos d2 hq, mul_pos d2 (neg_pos.2 h1)]
lemma ZjH (l : SP) (hl : Good l) (h : Bool) (z : Draw) (q : Fin l.length) (hq : 0 < Zaa h z (l.get q).1)
    (j : Id) (hj : ∀ i, (l.get i).2 = j -> (Zaa h z (l.get i).1 < 0 ↔ Zaa h z (l.get (ZaV l i)).1 < 0))
    (i : Fin l.length) (hi : (l.get i).2 = j) (hn : Zaa h z (l.get i).1 < 0) :
    ∃ k, (l.get k).2.1 ≠ (l.get (ZaV l k)).2.1 /\ ((l.get k).2 = j \/ (l.get (ZaV l k)).2 = j) /\
      Zaa h z (l.get i).1 <= Zaa h z (l.get (ZaV l k)).1 /\
      Zaa h z (l.get (ZaV l i)).1 <= Zaa h z (l.get (ZaV l k)).1 /\
      Zaa h z (l.get (ZaV l k)).1 < 0 := by
  let S := Finset.univ.filter fun k : Fin l.length =>
    ((l.get k).2 = j \/ (l.get (ZaV l k)).2 = j) /\ Zaa h z (l.get (ZaV l k)).1 < 0
  have hS : ∀ k, k ∈ S ↔ ((l.get k).2 = j \/ (l.get (ZaV l k)).2 = j) /\ Zaa h z (l.get (ZaV l k)).1 < 0 := by
    intro k; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  have hiS : i ∈ S := (hS i).2 ⟨Or.inl hi, (hj i hi).1 hn⟩
  obtain ⟨k, hkS, hmax⟩ := S.exists_max_image (fun k => Zaa h z (l.get (ZaV l k)).1) ⟨i, hiS⟩
  have hk := (hS k).1 hkS
  obtain ⟨p, hp⟩ := Zh6 l i
  have hpS : p ∈ S := (hS p).2 (by rw [hp]; exact ⟨Or.inr hi, hn⟩)
  have h1 := hmax p hpS
  simp only [hp] at h1
  refine ⟨k, fun hc => ?_, hk.1, h1, hmax i hiS, hk.2⟩
  have hid := ZiG l hl.ids.1 k hc
  have hk1 : (l.get k).2 = j := by rcases hk.1 with h | h; exacts [h, hid.trans h]
  have hk2 : (l.get (ZaV l k)).2 = j := hid ▸ hk1
  obtain ⟨r, hr⟩ := Zh6 l k
  have hrS : r ∈ S := (hS r).2 (by rw [hr]; exact ⟨Or.inr hk1, (hj k hk1).2 hk.2⟩)
  have h2 := hmax r hrS
  simp only [hr] at h2
  have h3 := hmax (ZaV l k) ((hS _).2 ⟨Or.inl hk2, (hj _ hk2).1 hk.2⟩)
  linarith [Zje l hl.conv h z k q h2 h3 hk.2]
lemma Zcw (x y : Point) : 0 <= Zao x y := Real.sqrt_nonneg _
lemma Zga : Continuous (fun p : Point × Point => Zao p.1 p.2) := by
  unfold Zao; fun_prop
lemma ZfR (x y : Point) : Zao x y = Zao y x := by
  unfold Zao; congr 1; ring
lemma ZeV {x y : Point} (h : x ≠ y) : 0 < Zao x y := by
  refine Real.sqrt_pos.2 ?_
  by_contra hle
  apply h
  have h1 := sq_nonneg (x.1 - y.1)
  have h2 := sq_nonneg (x.2 - y.2)
  have h3 : (x.1 - y.1) ^ 2 = 0 := by linarith
  have h4 : (x.2 - y.2) ^ 2 = 0 := by linarith
  exact Prod.ext (by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 h3]) (by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 h4])
lemma Ze9 {K K' : Set Point} {x y : Point} (hx : x ∈ K) (hy : y ∈ K') : ZbS K K' <= Zao x y :=
  csInf_le ⟨0, by rintro d ⟨x, -, y, -, rfl⟩; exact Zcw _ _⟩ ⟨x, hx, y, hy, rfl⟩
lemma ZeM (K K' : Set Point) : 0 <= ZbS K K' :=
  Real.sInf_nonneg (by rintro d ⟨x, -, y, -, rfl⟩; exact Zcw _ _)
lemma Zfl (u w : Point) : IsCompact (Za6 u w) := by
  have : Za6 u w = (fun t : ℝ => Zau (Zai (1 - t) u) (Zai t w)) '' Set.Icc 0 1 := by
    ext x; constructor
    . rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
    . rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
  rw [this]
  refine isCompact_Icc.image ?_
  unfold Zau Zai; fun_prop
lemma Zdu (l : SP) (i : Id) : IsCompact (Zaz l i) := by
  have : Zaz l i = ⋃ k ∈ {k : Fin l.length | (l.get k).2 = i}, Za6 (l.get k).1 (l.get (ZaV l k)).1 := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    . rintro ⟨e, he, h1, h2⟩
      obtain ⟨k, rfl⟩ := (Za7 l e).1 he
      exact ⟨k, h1, h2⟩
    . rintro ⟨k, h1, h2⟩
      exact ⟨_, (Za7 l _).2 ⟨k, rfl⟩, h1, h2⟩
  rw [this]
  exact (Set.toFinite _).isCompact_biUnion fun k _ => Zfl _ _
lemma Zi4 (l : SP) (hl : Good l) {i j : Id} (hij : i ≠ j) (hc : i.1 = j.1) {x : Point}
    (hx : x ∈ Zaz l i) (hy : x ∈ Zaz l j) : False := by
  obtain ⟨e, he, h1, t, ⟨ht0, ht1⟩, hxt⟩ := hx
  obtain ⟨e', he', h1', s, ⟨hs0, hs1⟩, hxs⟩ := hy
  obtain ⟨p, rfl⟩ := (Za7 l e).1 he
  obtain ⟨q, rfl⟩ := (Za7 l e').1 he'
  simp only at h1 h1' hxt hxs
  have hpq : p ≠ q := by rintro rfl; exact hij (h1.symm.trans h1')
  have hpq1 : ZaV l p ≠ q := by
    rintro rfl
    exact hij (h1.symm.trans ((ZiG l hl.ids.1 p (by rw [h1, h1', hc])).trans h1'))
  have hpq2 : ZaV l q ≠ p := by
    rintro rfl
    exact hij (h1.symm.trans ((ZiG l hl.ids.1 q (by rw [h1, h1', hc])).symm.trans h1'))
  have e0 : p.1 ≠ q.1 := fun h => hpq (Fin.ext h)
  have e1 : (ZaV l p).1 ≠ q.1 := fun h => hpq1 (Fin.ext h)
  have e2 : (ZaV l q).1 ≠ p.1 := fun h => hpq2 (Fin.ext h)
  have v1 := Zcx l p
  have v2 := Zcx l q
  have b0 := p.2
  have b1 := q.2
  have hm : 3 <= l.length := hl.conv.1
  have c1 := ZfD l hl.conv p (ZaV l p) q (by unfold ZbZ; omega)
  have c2 := ZfD l hl.conv p (ZaV l p) (ZaV l q) (by unfold ZbZ; omega)
  have z1 : Zac (Zaf (l.get (ZaV l p)).1 (l.get p).1) (Zaf x (l.get p).1) = 0 := by
    rw [hxt]; unfold Zac Zaf Zau Zai; ring
  have z2 : Zac (Zaf (l.get (ZaV l p)).1 (l.get p).1) (Zaf x (l.get p).1) =
      (1 - s) * Zac (Zaf (l.get (ZaV l p)).1 (l.get p).1) (Zaf (l.get q).1 (l.get p).1) +
      s * Zac (Zaf (l.get (ZaV l p)).1 (l.get p).1) (Zaf (l.get (ZaV l q)).1 (l.get p).1) := by
    rw [hxs]; unfold Zac Zaf Zau Zai; ring
  rw [z1] at z2
  rcases hs0.eq_or_lt with h | h
  . subst h; linarith
  . nlinarith [mul_pos h c2, mul_nonneg (sub_nonneg.2 hs1) c1.le]
lemma Zdf (l : SP) {i : Id} (hi : i ∈ (Zag l).toFinset) : (Zaz l i).Nonempty := by
  rw [List.mem_toFinset, Zag, List.mem_map] at hi
  obtain ⟨x, hx, rfl⟩ := hi
  obtain ⟨k, rfl⟩ := List.get_of_mem hx
  exact ⟨(l.get k).1, _, (Za7 l _).2 ⟨k, rfl⟩, rfl, 0, ⟨le_rfl, zero_le_one⟩, by
    ext <;> simp [Zau, Zai]⟩
lemma ZeI (l : SP) (hl : Good l) {i j : Id} (hij : i ≠ j) (hc : i.1 = j.1)
    (hi : i ∈ (Zag l).toFinset) (hj : j ∈ (Zag l).toFinset) : 0 < ZbS (Zaz l i) (Zaz l j) := by
  obtain ⟨p, hp, hmin⟩ := ((Zdu l i).prod (Zdu l j)).exists_isMinOn
    ((Zdf l hi).prod (Zdf l hj)) Zga.continuousOn
  have h0 : 0 < Zao p.1 p.2 := ZeV fun h => Zi4 l hl hij hc hp.1 (h ▸ hp.2)
  refine h0.trans_le (le_csInf ?_ ?_)
  . exact ⟨_, p.1, hp.1, p.2, hp.2, rfl⟩
  . rintro d ⟨x, hx, y, hy, rfl⟩
    exact hmin (Set.mk_mem_prod hx hy)
lemma Zfs {K K' : Set Point} {M R : ℝ} (hR : 0 <= R)
    (h : ∀ x ∈ K, ∀ y ∈ K', 0 < Zao x y /\ Real.sqrt (M / Zao x y) <= R) :
    Real.sqrt (M / ZbS K K') <= R := by
  rcases (ZeM K K').eq_or_lt with h0 | h0
  . rw [<- h0]; simpa using hR
  have hne : {d | ∃ x ∈ K, ∃ y ∈ K', d = Zao x y}.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    unfold ZbS at h0
    rw [hne, Real.sInf_empty] at h0
    exact lt_irrefl _ h0
  rw [Real.sqrt_le_left hR, div_le_iff₀ h0]
  have key : ∀ x ∈ K, ∀ y ∈ K', M <= R ^ 2 * Zao x y := by
    intro x hx y hy
    obtain ⟨h1, h2⟩ := h x hx y hy
    rwa [Real.sqrt_le_left hR, div_le_iff₀ h1] at h2
  rcases (sq_nonneg R).eq_or_lt with hr | hr
  . obtain ⟨d, x, hx, y, hy, rfl⟩ := hne
    have := key x hx y hy
    rw [<- hr] at this ⊢; linarith
  . have : M / R ^ 2 <= ZbS K K' := by
      refine le_csInf hne ?_
      rintro d ⟨x, hx, y, hy, rfl⟩
      rw [div_le_iff₀ hr]; linarith [key x hx y hy]
    rw [div_le_iff₀ hr] at this; linarith
lemma ZhF (h : Bool) (z : Draw) (x y : Point) : |Zaa h z x - Zaa h z y| <= Zao x y := by
  unfold Zao
  refine Real.abs_le_sqrt ?_
  have hs : (Zaa h z x - Zaa h z y) ^ 2 =
      ((x.1 - y.1) * Real.cos z.1.1 + (x.2 - y.2) * Real.sin z.1.1) ^ 2 := by
    unfold Zaa normalCoord; cases h <;> simp <;> ring
  rw [hs]
  nlinarith [sq_nonneg ((x.1 - y.1) * Real.sin z.1.1 - (x.2 - y.2) * Real.cos z.1.1), Real.sin_sq_add_cos_sq z.1.1]
def F_c (l : SP) (q : ℝ × ℝ) (k : Fin l.length) : ℝ :=
  if (l.get k).2.1 ≠ (l.get (ZaV l k)).2.1 then
    Real.sqrt (Zam (reg l) / |normalCoord (l.get (ZaV l k)).1 q.1 - q.2|) else 0
def Zb7 (l : SP) (q : ℝ × ℝ) : ℝ := ∑ k : Fin l.length, F_c l q k
lemma Zc1 (l : SP) (q : ℝ × ℝ) (k : Fin l.length) : 0 <= F_c l q k := by
  unfold F_c; split_ifs; exacts [Real.sqrt_nonneg _, le_rfl]
lemma ZcM (l : SP) (q : ℝ × ℝ) : 0 <= Zb7 l q := Yj fun k _ => Zc1 l q k
def F_w (l : SP) (i j : Id) : ℝ :=
  if i ≠ j /\ i.1 = j.1 then Real.sqrt (Zam (reg l) / ZbS (Zaz l i) (Zaz l j)) else 0
lemma Zbc (l : SP) (i j : Id) : 0 <= F_w l i j := by
  unfold F_w; split_ifs; exacts [Real.sqrt_nonneg _, le_rfl]
lemma ZjB (l : SP) : Vf l = ∑ i ∈ (Zag l).toFinset, ∑ j ∈ (Zag l).toFinset, F_w l i j := rfl
lemma ZcB (l : SP) : 0 <= Vf l :=
  Yj fun i _ => Yj fun j _ => Zbc l i j
lemma ZeG (I I' : Finset Id) (R : Id -> Id) (g : Id -> ℝ) (hg : ∀ x, 0 <= g x) :
    ∑ i ∈ I', ∑ x ∈ I with R x = i, g x <= ∑ x ∈ I, g x :=
  Finset.sum_fiberwise_le_sum_of_sum_fiber_nonneg fun _ _ => Yj fun x _ => hg x
def Zge (l : SP) (q : ℝ × ℝ) (j : Id) : ℝ :=
  ∑ k : Fin l.length, if (l.get k).2 = j \/ (l.get (ZaV l k)).2 = j then F_c l q k else 0
lemma Zct (l : SP) (q : ℝ × ℝ) (j : Id) : 0 <= Zge l q j :=
  Yj fun k _ => by split_ifs; exacts [Zc1 l q k, le_rfl]
lemma Zgk (l : SP) (q : ℝ × ℝ) (J : Finset Id) : ∑ j ∈ J, Zge l q j <= 2 * Zb7 l q := by
  unfold Zge Zb7
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Ye fun k _ => ?_
  have h0 := Zc1 l q k
  have h1 : ∀ i : Id, ∑ j ∈ J, (if i = j then F_c l q k else 0) <= F_c l q k := by
    intro i
    rw [Finset.sum_ite_eq]
    split_ifs; exacts [le_rfl, h0]
  calc ∑ j ∈ J, (if (l.get k).2 = j \/ (l.get (ZaV l k)).2 = j then F_c l q k else 0)
      <= ∑ j ∈ J, ((if (l.get k).2 = j then F_c l q k else 0) + (if (l.get (ZaV l k)).2 = j then F_c l q k else 0)) := by
        refine Ye fun j _ => ?_
        by_cases ha : (l.get k).2 = j <;> by_cases hb : (l.get (ZaV l k)).2 = j <;> simp only [ha, hb, or_true, or_false, if_true, if_false] <;> linarith
    _ <= 2 * F_c l q k := by rw [Finset.sum_add_distrib]; linarith [h1 (l.get k).2, h1 (l.get (ZaV l k)).2]
lemma Zdl (c : Bool) (a b x : Id) : (ZaJ c a b x).1 = x.1 := by
  unfold ZaJ
  split_ifs with h
  . rw [h.2.2, h.1, h.2.1]
  . rfl
lemma Zer (c : Bool) (a b : Id) (k : ℕ) : (Zaw c a b k).1 = c := by
  unfold Zaw; split_ifs with h1 h2; exacts [h1, h2, rfl]
lemma Zgs (c : Bool) (a b x : Id) (k : ℕ) (hc : x.1 = c) (h : ZaJ c a b x ≠ Zaw c a b k) :
    ZaJ c a b x = x /\ x ≠ a /\ x ≠ b := by
  unfold ZaJ Zaw at *
  refine ⟨?_, ?_, ?_⟩
  . split_ifs with h1
    . exfalso; apply h; simp [h1]
    . rfl
  . rintro rfl; apply h; simp [hc]
  . rintro rfl; apply h; simp only [hc, and_true, if_true]
lemma Zei (l : SP) (hl : Good l) (z : Draw) (hg : gp l z) (hh : ZaE l z) (h : Bool)
    (hL : 0 < Zam (reg l)) (hL0 : 0 <= Zam (reg (cut h z l))) (hLL : Zam (reg (cut h z l)) <= Zam (reg l)) :
    Vf (cut h z l) <= Real.sqrt (Zam (reg (cut h z l)) / Zam (reg l)) * Vf l + 4 * Zb7 l z.1 := by
  obtain ⟨hca, hcb, hnf⟩ := ZjT l hl.conv z hg hh h
  set a := Zcm h z l
  set b := Ze3 h z l
  set κ := Zaw z.2 a b (Zax (Zag l)) with hκ
  set l' := cut h z l with hl'
  set R := ZaJ z.2 a b with hR
  set ρ := Real.sqrt (Zam (reg l') / Zam (reg l)) with hρ
  have hρ0 : 0 <= ρ := Real.sqrt_nonneg _
  have hgp : ∀ k : Fin l.length, Zaa h z (l.get k).1 ≠ 0 := by
    intro k hk
    have := hg k
    apply this
    unfold Zaa at hk
    have h2 : normalCoord (l.get k).1 z.1.1 - z.1.2 = 0 := by
      rcases mul_eq_zero.1 hk with h0 | h0
      . cases h <;> norm_num at h0
      . exact h0
    show normalCoord (l.get k).1 z.1.1 = z.1.2
    linarith
  obtain ⟨q, hq⟩ : ∃ q : Fin l.length, 0 < Zaa h z (l.get q).1 := by
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hh
    cases h
    . exact ⟨j, by have : z.1.2 < normalCoord (l.get j).1 z.1.1 := hj; simp only [Zaa]; simp; linarith⟩
    . exact ⟨i, by have : normalCoord (l.get i).1 z.1.1 < z.1.2 := hi; simp only [Zaa]; simp; linarith⟩
  have hcls : ∀ i x, x ∈ Zaz l' i -> (i = κ /\ Zaa h z x = 0) \/
      ∃ i0 ∈ (Zag l).toFinset, R i0 = i /\ x ∈ Zaz l i0 := by
    rintro i x ⟨e', he', rfl, hx⟩
    rcases hnf e' he' with ⟨h1, h2⟩ | ⟨e, he, h1, h2, -⟩
    . exact Or.inl ⟨h1, h2 x hx⟩
    . refine Or.inr ⟨e.1.2, ?_, h1, e, he, rfl, h2 hx⟩
      obtain ⟨k, rfl⟩ := (Za7 l e).1 he
      rw [List.mem_toFinset, Zag, List.mem_map]
      exact ⟨_, List.get_mem l k, rfl⟩
  have harc : ∀ j y, y ∈ Zaz l' j -> j ≠ κ -> j.1 = z.2 ->
      ∃ k : Fin l.length, (l.get k).2.1 ≠ (l.get (ZaV l k)).2.1 /\ ((l.get k).2 = j \/ (l.get (ZaV l k)).2 = j) /\
        Zaa h z y <= Zaa h z (l.get (ZaV l k)).1 /\ Zaa h z (l.get (ZaV l k)).1 < 0 := by
    rintro j y ⟨e', he', rfl, hy⟩ hjκ hjc
    rcases hnf e' he' with ⟨h1, -⟩ | ⟨e, he, h1, h2, h3⟩
    . exact absurd h1 hjκ
    obtain ⟨i, rfl⟩ := (Za7 l e).1 he
    simp only at h1 h2 h3
    have hcol : (l.get i).2.1 = z.2 := by rw [<- hjc, <- h1, Zdl]
    obtain ⟨r1, r2, r3⟩ := Zgs z.2 a b (l.get i).2 (Zax (Zag l)) hcol (by
      show R (l.get i).2 ≠ κ
      rw [h1]; exact hjκ)
    have hid : (l.get i).2 = e'.1.2 := r1.symm.trans h1
    have hj : ∀ m : Fin l.length, (l.get m).2 = e'.1.2 ->
        (Zaa h z (l.get m).1 < 0 ↔ Zaa h z (l.get (ZaV l m)).1 < 0) := by
      intro m hm
      have hma : (l.get m).2 ≠ a := by rw [hm, <- hid]; exact r2
      have hmb : (l.get m).2 ≠ b := by rw [hm, <- hid]; exact r3
      have hme := (Za7 l _).2 ⟨m, rfl⟩
      constructor
      . intro h4
        by_contra h5
        exact hma (hca _ hme h4 (lt_of_le_of_ne (not_lt.1 h5) (hgp _).symm))
      . intro h4
        by_contra h5
        exact hmb (hcb _ hme (lt_of_le_of_ne (not_lt.1 h5) (hgp _).symm) h4)
    have hneg : Zaa h z (l.get i).1 < 0 := by
      rcases h3 with h3 | h3 | h3
      . exact h3.1
      . exact absurd h3 r2
      . exact absurd h3 r3
    obtain ⟨k, k1, k2, k3, k4, k5⟩ := ZjH l hl h z q hq e'.1.2 hj i hid hneg
    refine ⟨k, k1, k2, ?_, k5⟩
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := h2 hy
    rw [ZcD]
    nlinarith [Ya k3 (sub_nonneg.2 ht1), Ya k4 ht0]
  have hchord : ∀ j x y, Zaa h z x = 0 -> y ∈ Zaz l' j -> j ≠ κ -> j.1 = z.2 ->
      0 < Zao x y /\ Real.sqrt (Zam (reg l') / Zao x y) <= Zge l z.1 j := by
    intro j x y hx hy hj hjc
    obtain ⟨k, k1, k2, k3, k4⟩ := harc j y hy hj hjc
    have habs : |normalCoord (l.get (ZaV l k)).1 z.1.1 - z.1.2| = - Zaa h z (l.get (ZaV l k)).1 := by
      rw [<- abs_of_neg k4]; unfold Zaa; cases h <;> simp [abs_sub_comm]
    have hlip := ZhF h z x y
    rw [hx, zero_sub, abs_neg, abs_of_neg (k3.trans_lt k4)] at hlip
    have hpos : 0 < - Zaa h z (l.get (ZaV l k)).1 := by linarith
    refine ⟨by linarith, ?_⟩
    calc Real.sqrt (Zam (reg l') / Zao x y)
        <= Real.sqrt (Zam (reg l) / |normalCoord (l.get (ZaV l k)).1 z.1.1 - z.1.2|) := by
          rw [habs]
          exact Real.sqrt_le_sqrt (div_le_div₀ hL.le hLL hpos (by linarith))
      _ = (if (l.get k).2 = j \/ (l.get (ZaV l k)).2 = j then F_c l z.1 k else 0) := by
          rw [if_pos k2, F_c, if_pos k1]
      _ <= Zge l z.1 j := by
          unfold Zge
          exact Finset.single_le_sum (f := fun k => if (l.get k).2 = j \/ (l.get (ZaV l k)).2 = j then F_c l z.1 k else 0)
            (fun k _ => by split_ifs; exacts [Zc1 l z.1 k, le_rfl]) (Finset.mem_univ k)
  set I := (Zag l).toFinset
  set I' := (Zag l').toFinset
  have claim : ∀ i ∈ I', ∀ j ∈ I', F_w l' i j <=
      ρ * (∑ x ∈ I with R x = i, ∑ y ∈ I with R y = j, F_w l x y) +
        ((if i = κ then Zge l z.1 j else 0) + (if j = κ then Zge l z.1 i else 0)) := by
    intro i _ j _
    have hS : 0 <= ∑ x ∈ I with R x = i, ∑ y ∈ I with R y = j, F_w l x y :=
      Yj fun x _ => Yj fun y _ => Zbc l x y
    have hc1 : 0 <= (if i = κ then Zge l z.1 j else 0) := by split_ifs; exacts [Zct _ _ _, le_rfl]
    have hc2 : 0 <= (if j = κ then Zge l z.1 i else 0) := by split_ifs; exacts [Zct _ _ _, le_rfl]
    have hS' := mul_nonneg hρ0 hS
    by_cases hij : i ≠ j /\ i.1 = j.1
    swap
    . rw [F_w, if_neg hij]; linarith
    rw [F_w, if_pos hij]
    refine Zfs (by linarith) fun x hx y hy => ?_
    rcases hcls i x hx with ⟨hi, hx0⟩ | ⟨i0, hi0, hRi, hx0⟩
    . have hj : j ≠ κ := fun h => hij.1 (hi.trans h.symm)
      have hjc : j.1 = z.2 := by rw [<- hij.2, hi, hκ, Zer]
      obtain ⟨h1, h2⟩ := hchord j x y hx0 hy hj hjc
      refine ⟨h1, h2.trans ?_⟩
      rw [if_pos hi]; linarith
    . rcases hcls j y hy with ⟨hj, hy0⟩ | ⟨j0, hj0, hRj, hy0⟩
      . have hi : i ≠ κ := fun h => hij.1 (h.trans hj.symm)
        have hic : i.1 = z.2 := by rw [hij.2, hj, hκ, Zer]
        obtain ⟨h1, h2⟩ := hchord i y x hy0 hx hi hic
        rw [ZfR] at h1 h2
        refine ⟨h1, h2.trans ?_⟩
        rw [if_pos hj]; linarith
      . have hne : i0 ≠ j0 := by rintro rfl; exact hij.1 (hRi.symm.trans hRj)
        have hc : i0.1 = j0.1 := by
          have := hij.2
          rw [<- hRi, <- hRj, hR, Zdl, Zdl] at this
          exact this
        have hs := ZeI l hl hne hc hi0 hj0
        have hd := Ze9 hx0 hy0
        refine ⟨hs.trans_le hd, ?_⟩
        have h1 : F_w l i0 j0 <= ∑ x ∈ I with R x = i, ∑ y ∈ I with R y = j, F_w l x y := by
          refine le_trans ?_ (Finset.single_le_sum (f := fun x => ∑ y ∈ I with R y = j, F_w l x y)
            (fun x _ => Yj fun y _ => Zbc l x y) (Finset.mem_filter.2 ⟨hi0, hRi⟩))
          exact Finset.single_le_sum (f := fun y => F_w l i0 y)
            (fun y _ => Zbc l i0 y) (Finset.mem_filter.2 ⟨hj0, hRj⟩)
        have h2 : Real.sqrt (Zam (reg l') / Zao x y) <= ρ * F_w l i0 j0 := by
          rw [F_w, if_pos ⟨hne, hc⟩, hρ, <- Real.sqrt_mul (div_nonneg hL0 hL.le)]
          refine Real.sqrt_le_sqrt ?_
          rw [div_mul_div_cancel₀ hL.ne']
          exact div_le_div_of_nonneg_left hL0 hs hd
        have h3 := Ya h1 hρ0
        linarith
  have hsum : Vf l' <= ∑ i ∈ I', ∑ j ∈ I', (ρ * (∑ x ∈ I with R x = i, ∑ y ∈ I with R y = j, F_w l x y) +
        ((if i = κ then Zge l z.1 j else 0) + (if j = κ then Zge l z.1 i else 0))) := by
    rw [ZjB]
    exact Ye fun i hi => Ye fun j hj => claim i hi j hj
  refine hsum.trans ?_
  simp only [Finset.sum_add_distrib]
  have p1 : ∑ i ∈ I', ∑ j ∈ I', ρ * (∑ x ∈ I with R x = i, ∑ y ∈ I with R y = j, F_w l x y) <= ρ * Vf l := by
    simp only [<- Finset.mul_sum]
    refine Ya ?_ hρ0
    rw [ZjB]
    refine le_trans (Ye fun i _ => ?_) (ZeG I I' R (fun x => ∑ y ∈ I, F_w l x y)
      fun x => Yj fun y _ => Zbc l x y)
    rw [Finset.sum_comm]
    exact Ye fun x _ => ZeG I I' R (fun y => F_w l x y) fun y => Zbc l x y
  have p2 : ∑ i ∈ I', ∑ j ∈ I', (if i = κ then Zge l z.1 j else 0) <= 2 * Zb7 l z.1 := by
    refine le_trans ?_ (Zgk l z.1 I')
    rw [Finset.sum_comm]
    refine Ye fun j _ => ?_
    rw [Finset.sum_ite_eq']
    split_ifs; exacts [le_rfl, Zct _ _ _]
  have p3 : ∑ i ∈ I', ∑ j ∈ I', (if j = κ then Zge l z.1 i else 0) <= 2 * Zb7 l z.1 := by
    refine le_trans ?_ (Zgk l z.1 I')
    refine Ye fun j _ => ?_
    rw [Finset.sum_ite_eq']
    split_ifs; exacts [le_rfl, Zct _ _ _]
  linarith
lemma Zep (θ : ℝ) : Continuous (fun x : Point => normalCoord x θ) := by
  unfold normalCoord; fun_prop
lemma Zd3 {K : Set Point} (hK : IsCompact K) : Continuous (wid K) := by
  have h : Continuous ↿(fun (θ : ℝ) (x : Point) => normalCoord x θ) := by
    show Continuous (fun p : ℝ × Point => normalCoord p.2 p.1)
    unfold normalCoord; fun_prop
  exact (hK.continuous_sSup h).sub (hK.continuous_sInf h)
lemma Zgh {K : Set Point} (hK : IsCompact K) {x : Point} (hx : x ∈ K) (θ : ℝ) :
    sInf ((fun x => normalCoord x θ) '' K) <= normalCoord x θ :=
  csInf_le (hK.image (Zep θ)).bddBelow ⟨x, hx, rfl⟩
lemma Zgj {K : Set Point} (hK : IsCompact K) {x : Point} (hx : x ∈ K) (θ : ℝ) :
    normalCoord x θ <= sSup ((fun x => normalCoord x θ) '' K) :=
  le_csSup (hK.image (Zep θ)).bddAbove ⟨x, hx, rfl⟩
lemma Zcc {K : Set Point} (hK : IsCompact K) {p q : Point} (hp : p ∈ K) (hq : q ∈ K) (θ : ℝ) :
    normalCoord p θ - normalCoord q θ <= wid K θ := by
  have h1 := Zgj hK hp θ
  have h2 := Zgh hK hq θ
  unfold wid; linarith
lemma ZhG {K : Set Point} (hK : IsCompact K) {θ r : ℝ} (hr : 0 <= r)
    (h : ∀ p ∈ K, ∀ q ∈ K, normalCoord p θ - normalCoord q θ <= r) : wid K θ <= r := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  . simpa [wid] using hr
  . obtain ⟨p, hp, hp'⟩ := hK.exists_sSup_image_eq hne (Zep θ).continuousOn
    obtain ⟨q, hq, hq'⟩ := hK.exists_sInf_image_eq hne (Zep θ).continuousOn
    unfold wid
    rw [hp', hq']
    exact h p hp q hq
lemma ZcO {K : Set Point} (hK : IsCompact K) (θ : ℝ) : 0 <= wid K θ := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  . simp [wid]
  . simpa using Zcc hK hp hp θ
lemma ZgA {A K : Set Point} (hA : IsCompact A) (hK : IsCompact K) (h : A ⊆ K) (θ : ℝ) :
    wid A θ <= wid K θ :=
  ZhG hA (ZcO hK θ) fun _ hp _ hq => Zcc hK (h hp) (h hq) θ
lemma Zdz {K : Set Point} (hK : IsCompact K) : 0 <= Zam K :=
  intervalIntegral.integral_nonneg Real.pi_pos.le fun θ _ => ZcO hK θ
lemma ZcA {A K : Set Point} (hA : IsCompact A) (hK : IsCompact K) (h : A ⊆ K) :
    Zam A <= Zam K :=
  intervalIntegral.integral_mono_on Real.pi_pos.le ((Zd3 hA).intervalIntegrable _ _)
    ((Zd3 hK).intervalIntegrable _ _) fun θ _ => ZgA hA hK h θ
lemma Zgr (u : ℝ) : (Real.sqrt u)⁻¹ = u ^ (-(1 / 2) : ℝ) := by
  rcases le_or_gt 0 u with h | h
  . rw [Real.rpow_neg h, Real.sqrt_eq_rpow]
  . rw [Real.sqrt_eq_zero_of_nonpos h.le, Real.rpow_def_of_neg h,
      show (-(1 / 2) : ℝ) * Real.pi = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
    simp
lemma ZjP (a b : ℝ) : IntervalIntegrable (fun u => (Real.sqrt u)⁻¹) volume a b := by
  simp_rw [Zgr]
  exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
lemma ZfV (u : ℝ) : (Real.sqrt |u|)⁻¹ = (Real.sqrt u)⁻¹ + (Real.sqrt (-u))⁻¹ := by
  rcases le_total 0 u with h | h
  . rw [abs_of_nonneg h, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.2 h)]; simp
  . rw [abs_of_nonpos h, Real.sqrt_eq_zero_of_nonpos h]; simp
lemma Zid (l : SP) (hl : Zae (Zah l)) {x : Point} (hx : x ∈ reg l) : |x.1| <= 1 / 2 /\ |x.2| <= 1 / 2 := by
  have h := hl.2.1
  have h1 := Zar hl hx (α := 1) (β := 0) (c := 1 / 2) fun i => by
    linarith [(abs_le.1 (h i).1).2]
  have h2 := Zar hl hx (α := -1) (β := 0) (c := 1 / 2) fun i => by
    linarith [(abs_le.1 (h i).1).1]
  have h3 := Zar hl hx (α := 0) (β := 1) (c := 1 / 2) fun i => by
    linarith [(abs_le.1 (h i).2).2]
  have h4 := Zar hl hx (α := 0) (β := -1) (c := 1 / 2) fun i => by
    linarith [(abs_le.1 (h i).2).1]
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
lemma ZaR (l : SP) (hl : Zae (Zah l)) : IsCompact (reg l) := by
  have hcl : IsClosed (reg l) := by
    have : reg l = ⋂ i : Fin (Zah l).1, {x | 0 <= Zac (Zaf (Zab (Zah l) (Zad (Zah l) i)) (Zab (Zah l) i))
        (Zaf x (Zab (Zah l) i))} := by
      ext x; simp [reg, Zbd]
    rw [this]
    refine isClosed_iInter fun i => isClosed_le continuous_const ?_
    unfold Zac Zaf; fun_prop
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := ((-1 / 2, -1 / 2) : Point)) (b := (1 / 2, 1 / 2))) hcl ?_
  intro x hx
  obtain ⟨h1, h2⟩ := Zid l hl hx
  rw [abs_le] at h1 h2
  exact ⟨⟨by linarith [h1.1], by linarith [h2.1]⟩, ⟨h1.2, h2.2⟩⟩
lemma Zd8 (l : SP) : Convex ℝ (reg l) := by
  intro x hx y hy a b ha hb hab i
  have e : Zac (Zaf (Zab (Zah l) (Zad (Zah l) i)) (Zab (Zah l) i))
        (Zaf (a • x + b • y) (Zab (Zah l) i)) =
      a * Zac (Zaf (Zab (Zah l) (Zad (Zah l) i)) (Zab (Zah l) i)) (Zaf x (Zab (Zah l) i)) +
      b * Zac (Zaf (Zab (Zah l) (Zad (Zah l) i)) (Zab (Zah l) i)) (Zaf y (Zab (Zah l) i)) := by
    obtain rfl : b = 1 - a := by linarith
    simp only [Zac, Zaf, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  show 0 <= _
  rw [e]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
lemma ZbF (l : SP) (hl : Zae (Zah l)) (i : Fin l.length) : (l.get i).1 ∈ reg l :=
  ZaA hl i
lemma Zcg (l : SP) (hl : Zae (Zah l)) : (interior (reg l)).Nonempty := by
  have hm : 3 <= l.length := hl.1
  let v0 : Fin l.length := ⟨0, by omega⟩
  let v1 : Fin l.length := ⟨1, by omega⟩
  let v2 : Fin l.length := ⟨2, by omega⟩
  let g : Fin l.length -> Point -> ℝ := fun i x => Zac (Zaf (l.get (ZaV l i)).1 (l.get i).1) (Zaf x (l.get i).1)
  let U : Set Point := {x | ∀ i, 0 < g i x}
  have hU : IsOpen U := by
    have : U = ⋂ i, {x | 0 < g i x} := by ext x; simp [U]
    rw [this]
    refine isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ?_
    simp only [g]; unfold Zac Zaf; fun_prop
  have hsub : U ⊆ reg l := fun x hx i => (hx i).le
  refine ⟨Zai (1 / 3) (Zau (l.get v0).1 (Zau (l.get v1).1 (l.get v2).1)), interior_maximal hsub hU ?_⟩
  intro i
  have e : g i (Zai (1 / 3) (Zau (l.get v0).1 (Zau (l.get v1).1 (l.get v2).1))) =
      1 / 3 * (g i (l.get v0).1 + g i (l.get v1).1 + g i (l.get v2).1) := by
    simp only [g]; unfold Zac Zaf Zau Zai; ring
  rw [e]
  have hge : ∀ j, 0 <= g i (l.get j).1 := fun j => ZbF l hl j i
  have hgt : ∀ j : Fin l.length, j.1 ≠ i.1 -> j.1 ≠ (ZaV l i).1 -> 0 < g i (l.get j).1 := by
    intro j h1 h2
    have v1 := Zcx l i
    have b0 := i.2
    have b1 := j.2
    exact ZfD l hl i (ZaV l i) j (by unfold ZbZ; omega)
  have h0 := hge v0
  have h1 := hge v1
  have h2 := hge v2
  by_cases a0 : v0.1 ≠ i.1 /\ v0.1 ≠ (ZaV l i).1
  . linarith [hgt v0 a0.1 a0.2]
  by_cases a1 : v1.1 ≠ i.1 /\ v1.1 ≠ (ZaV l i).1
  . linarith [hgt v1 a1.1 a1.2]
  have a2 : v2.1 ≠ i.1 /\ v2.1 ≠ (ZaV l i).1 := by
    simp only [v0, v1, v2] at *
    omega
  linarith [hgt v2 a2.1 a2.2]
lemma Zdh {K : Set Point} (hK : IsCompact K) {x y : Point} (hx : x ∈ K) (hy : y ∈ K) :
    Zao x y <= Zam K := by
  rcases (Zcw x y).eq_or_lt with h0 | h0
  . rw [<- h0]; exact Zdz hK
  set D := Zao x y with hD
  have hD2 : D ^ 2 = (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 := by
    rw [hD]; unfold Zao; exact Real.sq_sqrt (by positivity)
  have hint : ∫ θ in (0 : ℝ)..Real.pi, ((x.1 - y.1) * Real.cos θ + (x.2 - y.2) * Real.sin θ) ^ 2 / D = D * (Real.pi / 2) := by
    rw [intervalIntegral.integral_div]
    have e : (fun θ => ((x.1 - y.1) * Real.cos θ + (x.2 - y.2) * Real.sin θ) ^ 2) = fun θ =>
        ((x.1 - y.1) ^ 2 * Real.cos θ ^ 2 + (2 * (x.1 - y.1) * (x.2 - y.2)) * (Real.sin θ * Real.cos θ)) + (x.2 - y.2) ^ 2 * Real.sin θ ^ 2 := by
      funext θ; ring
    rw [e, intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq, integral_sin_mul_cos₁]
    . simp only [Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero]
      rw [div_eq_iff h0.ne']
      have : D * (Real.pi / 2) * D = D ^ 2 * (Real.pi / 2) := by ring
      rw [this, hD2]; ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hle : ∫ θ in (0 : ℝ)..Real.pi, ((x.1 - y.1) * Real.cos θ + (x.2 - y.2) * Real.sin θ) ^ 2 / D <= Zam K := by
    refine intervalIntegral.integral_mono_on Real.pi_pos.le (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((Zd3 hK).intervalIntegrable _ _) fun θ _ => ?_
    set u := (x.1 - y.1) * Real.cos θ + (x.2 - y.2) * Real.sin θ with hu
    have h1 : u <= wid K θ := by have := Zcc hK hx hy θ; unfold normalCoord at this; rw [hu]; linarith
    have h2 : -u <= wid K θ := by have := Zcc hK hy hx θ; unfold normalCoord at this; rw [hu]; linarith
    have h3 : |u| <= D := by
      refine abs_le_of_sq_le_sq ?_ h0.le
      rw [hD2, hu]
      nlinarith [sq_nonneg ((x.1 - y.1) * Real.sin θ - (x.2 - y.2) * Real.cos θ), Real.sin_sq_add_cos_sq θ]
    rw [div_le_iff₀ h0, <- sq_abs]
    have h4 : |u| <= wid K θ := abs_le.2 ⟨by linarith, h1⟩
    nlinarith [abs_nonneg u]
  rw [hint] at hle
  nlinarith [Real.pi_gt_three]
lemma ZbA (l : SP) (hl : Zae (Zah l)) : 0 < Zam (reg l) := by
  have hm : 3 <= l.length := hl.1
  have h := ZfD l hl ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by unfold ZbZ; simp)
  refine (ZeV ?_).trans_le (Zdh (ZaR l hl) (ZbF l hl ⟨0, by omega⟩) (ZbF l hl ⟨1, by omega⟩))
  intro he
  rw [he] at h
  unfold Zac Zaf at h
  simp at h
lemma ZgX (h : Bool) (z : Draw) : Continuous (Zaa h z) := by
  unfold Zaa normalCoord; fun_prop
lemma Zbm {K : Set Point} (hK : IsCompact K) (h : Bool) (z : Draw) :
    IsCompact (K ∩ {x | Zaa h z x <= 0}) :=
  hK.inter_right (isClosed_le (ZgX h z) continuous_const)
lemma Zdr (l : SP) (hl : Good l) (z : Draw) (hg : gp l z) (hh : ZaE l z) (h : Bool) :
    Vf (cut h z l) <= Real.sqrt (Zam (reg (cut h z l)) / Zam (reg l)) * Vf l + 4 * Zb7 l z.1 := by
  have hK := ZaR l hl.conv
  have hr := ZbM l hl.conv z hg hh h
  refine Zei l hl z hg hh h (ZbA l hl.conv) ?_ ?_
  . rw [hr]; exact Zdz (Zbm hK h z)
  . rw [hr]; exact ZcA (Zbm hK h z) hK Set.inter_subset_left
def F_H (l : SP) : Set (ℝ × ℝ) :=
  {q | (∃ i : Fin l.length, normalCoord (l.get i).1 q.1 < q.2) /\ (∃ i : Fin l.length, q.2 < normalCoord (l.get i).1 q.1)}
lemma ZdJ (v : Point) : Measurable (fun q : ℝ × ℝ => normalCoord v q.1) := by
  unfold normalCoord
  exact (by fun_prop : Continuous (fun q : ℝ × ℝ => v.1 * Real.cos q.1 + v.2 * Real.sin q.1)).measurable
lemma ZdB (l : SP) : MeasurableSet (F_H l) := by
  have : F_H l = (⋃ i : Fin l.length, {q | normalCoord (l.get i).1 q.1 < q.2}) ∩
      (⋃ i : Fin l.length, {q | q.2 < normalCoord (l.get i).1 q.1}) := by
    ext q; simp [F_H]
  rw [this]
  exact (MeasurableSet.iUnion fun i => Yk (ZdJ _) measurable_snd).inter
    (MeasurableSet.iUnion fun i => Yk measurable_snd (ZdJ _))
lemma Zg8 (l : SP) (z : Draw) : ZaE l z ↔ z.1 ∈ F_H l := Iff.rfl
lemma Ze8 (l : SP) : {z : Draw | ZaE l z} = F_H l ×ˢ Set.univ := by
  ext z; simp [Zg8]
lemma Zhe : lines = (4 : ℝ≥0∞)⁻¹ • volume.restrict lineWindow := by
  unfold lines
  rw [ProbabilityTheory.cond, ZaG]
lemma Zd9 : IsProbabilityMeasure marks := Zak
lemma Zf5 {v : Point} (h : |v.1| <= 1 / 2 /\ |v.2| <= 1 / 2) (θ : ℝ) : |normalCoord v θ| <= ZaH θ := by
  unfold normalCoord ZaH
  calc |v.1 * Real.cos θ + v.2 * Real.sin θ| <= |v.1 * Real.cos θ| + |v.2 * Real.sin θ| := abs_add_le _ _
    _ = |v.1| * |Real.cos θ| + |v.2| * |Real.sin θ| := by rw [abs_mul, abs_mul]
    _ <= 1 / 2 * |Real.cos θ| + 1 / 2 * |Real.sin θ| :=
        add_le_add (Yd h.1 (abs_nonneg _)) (Yd h.2 (abs_nonneg _))
    _ = (|Real.cos θ| + |Real.sin θ|) / 2 := by ring
lemma Zhq (θ : ℝ) : ZaH θ <= 1 := by
  unfold ZaH; linarith [Real.abs_cos_le_one θ, Real.abs_sin_le_one θ]
lemma Zix : IntegrableOn (fun u : ℝ => (Real.sqrt |u|)⁻¹) (Set.Icc (-2) 2) volume := by
  have h : IntervalIntegrable (fun u : ℝ => (Real.sqrt |u|)⁻¹) volume (-2) 2 := by
    simp_rw [ZfV]
    refine (ZjP (-2) 2).add ?_
    have := (ZjP (-2) 2).comp_sub_left 0
    simp only [zero_sub, zero_add, sub_neg_eq_add] at this
    exact this.symm
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 h
lemma ZgH (v : Point) (h : |v.1| <= 1 / 2 /\ |v.2| <= 1 / 2) :
    IntegrableOn (fun q : ℝ × ℝ => (Real.sqrt |normalCoord v q.1 - q.2|)⁻¹) lineWindow volume := by
  have hm : Measurable (fun q : ℝ × ℝ => (Real.sqrt |normalCoord v q.1 - q.2|)⁻¹) :=
    (Real.continuous_sqrt.measurable.comp (continuous_abs.measurable.comp ((ZdJ v).sub measurable_snd))).inv
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  let φ : ℝ -> ℝ≥0∞ := (Set.Icc (-2 : ℝ) 2).indicator fun u => ‖(Real.sqrt |u|)⁻¹‖ₑ
  have hφm : Measurable φ := by
    refine Measurable.indicator ?_ measurableSet_Icc
    exact ((Real.continuous_sqrt.measurable.comp continuous_abs.measurable).inv).enorm
  have hφ : ∫⁻ u, φ u < ⊤ := by
    rw [lintegral_indicator measurableSet_Icc]
    exact Zix.2
  unfold HasFiniteIntegral
  calc ∫⁻ q in lineWindow, ‖(Real.sqrt |normalCoord v q.1 - q.2|)⁻¹‖ₑ
      <= ∫⁻ q : ℝ × ℝ, (Set.Ico 0 Real.pi).indicator (fun _ => 1) q.1 * φ (normalCoord v q.1 - q.2) := by
        rw [<- lintegral_indicator ZaI]
        refine lintegral_mono fun q => ?_
        by_cases hq : q ∈ lineWindow
        . have h1 : q.1 ∈ Set.Ico 0 Real.pi := hq.1
          have h2 : |q.2| < ZaH q.1 := hq.2
          have h3 := Zf5 h q.1
          have h4 := Zhq q.1
          have h5 : normalCoord v q.1 - q.2 ∈ Set.Icc (-2 : ℝ) 2 := by
            rw [abs_lt] at h2; rw [abs_le] at h3
            exact ⟨by linarith [h2.2, h3.1], by linarith [h2.1, h3.2]⟩
          rw [Set.indicator_of_mem hq, Set.indicator_of_mem h1, one_mul]
          simp only [φ]
          rw [Set.indicator_of_mem h5]
        . rw [Set.indicator_of_notMem hq]; exact bot_le
    _ = ∫⁻ θ, ∫⁻ t, (Set.Ico 0 Real.pi).indicator (fun _ => 1) θ * φ (normalCoord v θ - t) := by
        rw [Measure.volume_eq_prod, lintegral_prod]
        refine (Measurable.mul ?_ (hφm.comp ((ZdJ v).sub measurable_snd))).aemeasurable
        exact (measurable_const.indicator measurableSet_Ico).comp measurable_fst
    _ = ∫⁻ θ, (Set.Ico 0 Real.pi).indicator (fun _ => 1) θ * ∫⁻ u, φ u := by
        refine lintegral_congr fun θ => ?_
        have h1 : Measurable (fun t : ℝ => φ (normalCoord v θ - t)) := hφm.comp (measurable_const.sub measurable_id)
        rw [lintegral_const_mul _ h1, lintegral_sub_left_eq_self φ]
    _ < ⊤ := by
        rw [lintegral_mul_const _ (measurable_const.indicator measurableSet_Ico), lintegral_indicator measurableSet_Ico]
        refine ENNReal.mul_lt_top ?_ hφ
        simp
lemma Zd2 (l : SP) (hl : Zae (Zah l)) (i : Fin l.length) :
    |(l.get i).1.1| <= 1 / 2 /\ |(l.get i).1.2| <= 1 / 2 := hl.2.1 i
lemma ZfT (l : SP) (hl : Zae (Zah l)) (k : Fin l.length) : Integrable (fun q => F_c l q k) lines := by
  have hL := (ZbA l hl).le
  rw [Zhe]
  refine Integrable.smul_measure ?_ (by simp)
  unfold F_c
  split_ifs with h
  . have := (ZgH _ (Zd2 l hl (ZaV l k))).const_mul (Real.sqrt (Zam (reg l)))
    refine this.congr (Yc fun q => ?_)
    simp only [Real.sqrt_div hL]
    rw [div_eq_mul_inv]
  . exact integrable_zero _ _ _
lemma ZfM (l : SP) (hl : Zae (Zah l)) : Integrable (Zb7 l) lines := by
  unfold Zb7
  exact integrable_finsetSum _ fun k _ => ZfT l hl k
lemma Ze4 (l : SP) (hl : Zae (Zah l)) : Integrable (fun z : Draw => Zb7 l z.1) marks := by
  unfold marks
  exact (ZfM l hl).comp_fst _
lemma ZgQ (l : SP) : ∀ᵐ z ∂marks, gp l z := Zb4 (Zah l)
lemma ZgI {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {f : α -> β -> γ}
    (hf : Measurable (fun p : α × β => f p.1 p.2)) (a : α) : Measurable (f a) :=
  hf.comp measurable_prodMk_left
lemma ZdP (l : SP) (h : Bool) : Measurable (fun z : Draw => cut h z l) :=
  ZgI (f := fun (l : SP) (z : Draw) => cut h z l) (Zdt h) l
lemma Zc3 (l : SP) : MeasurableSet {z : Draw | ZaE l z} := by
  rw [Ze8]; exact (ZdB l).prod MeasurableSet.univ
lemma Zeq (l : SP) (h : Bool) : MeasurableSet {z : Draw | ZaW (cut h z l)} :=
  (ZeA.comp (ZdP l h)) (measurableSet_Ici (a := (2 : ℤ)))
lemma ZgT (l : SP) (hl : Good l) (z : Draw) (hg : gp l z) (hh : ZaE l z) (h : Bool) :
    Real.sqrt (Zam (reg (cut h z l)) / Zam (reg l)) <= 1 := by
  have hK := ZaR l hl.conv
  have hr := ZbM l hl.conv z hg hh h
  have hs := ZbA l hl.conv
  rw [Real.sqrt_le_left zero_le_one, one_pow, div_le_one hs, hr]
  exact ZcA (Zbm hK h z) hK Set.inter_subset_left
theorem ZiL (l : SP) (hl : Good l) (h : Bool) :
    Integrable (fun z => if ZaE l z /\ ZaW (cut h z l) then Vf (cut h z l) else 0) marks := by
  have hp := Zd9
  have hdom : Integrable (fun z : Draw => Vf l + 4 * Zb7 l z.1) marks :=
    (integrable_const _).add ((Ze4 l hl.conv).const_mul 4)
  refine hdom.mono' (Measurable.ite ((Zc3 l).inter (Zeq l h)) (Zd5.comp (ZdP l h))
    Yb).aestronglyMeasurable ?_
  filter_upwards [ZgQ l] with z hg
  have h0 := ZcB l
  have h1 := ZcM l z.1
  split_ifs with hz
  . rw [Real.norm_of_nonneg (ZcB _)]
    have h2 := Zdr l hl z hg hz.1 h
    have h3 := Yd (ZgT l hl z hg hz.1 h) h0
    linarith
  . simp; linarith
lemma ZiB (l : SP) (hl : Zae (Zah l)) (θ t : ℝ) : (θ, t) ∈ F_H l ↔
    t ∈ Set.Ioo (sInf ((fun x => normalCoord x θ) '' reg l)) (sSup ((fun x => normalCoord x θ) '' reg l)) := by
  have hK := ZaR l hl
  have hne : ((fun x => normalCoord x θ) '' reg l).Nonempty := (Zcg l hl).mono interior_subset |>.image _
  constructor
  . rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact ⟨(Zgh hK (ZbF l hl i) θ).trans_lt hi, hj.trans_le (Zgj hK (ZbF l hl j) θ)⟩
  . rintro ⟨h1, h2⟩
    constructor
    . by_contra hno
      push Not at hno
      refine absurd h1 (not_lt.2 (le_csInf hne ?_))
      rintro _ ⟨x, hx, rfl⟩
      have := Zar hl hx (α := -Real.cos θ) (β := -Real.sin θ) (c := -t) fun i => by
        have := hno i; unfold normalCoord at this
        show -Real.cos θ * (l.get i).1.1 + -Real.sin θ * (l.get i).1.2 <= -t
        simp only at this; linarith
      simp only [normalCoord]; linarith
    . by_contra hno
      push Not at hno
      refine absurd h2 (not_lt.2 (csSup_le hne ?_))
      rintro _ ⟨x, hx, rfl⟩
      have := Zar hl hx (α := Real.cos θ) (β := Real.sin θ) (c := t) fun i => by
        have := hno i; unfold normalCoord at this
        show Real.cos θ * (l.get i).1.1 + Real.sin θ * (l.get i).1.2 <= t
        simp only at this; linarith
      simp only [normalCoord]; linarith
lemma ZdZ (l : SP) (hl : Zae (Zah l)) (φ : ℝ × ℝ -> ℝ) (hφ : IntegrableOn φ (F_H l) lines) :
    ∫ q in F_H l, φ q ∂lines = (1 / 4) * ∫ θ in (0 : ℝ)..Real.pi,
      ∫ t in (sInf ((fun x => normalCoord x θ) '' reg l))..(sSup ((fun x => normalCoord x θ) '' reg l)), φ (θ, t) := by
  have hK := ZaR l hl
  have hD : MeasurableSet (F_H l ∩ lineWindow) := (ZdB l).inter ZaI
  have hres : lines.restrict (F_H l) = (4 : ℝ≥0∞)⁻¹ • volume.restrict (F_H l ∩ lineWindow) := by
    rw [Zhe, Measure.restrict_smul, Measure.restrict_restrict (ZdB l)]
  have hφ' : IntegrableOn φ (F_H l ∩ lineWindow) volume := by
    unfold IntegrableOn at hφ ⊢
    rw [hres] at hφ
    exact (integrable_smul_measure (by simp) (by simp)).1 hφ
  rw [hres, integral_smul_measure, <- integral_indicator hD]
  have hind := (integrable_indicator_iff hD).2 hφ'
  rw [Measure.volume_eq_prod] at hind ⊢
  rw [integral_prod _ hind]
  have hin : ∀ θ, ∫ t, (F_H l ∩ lineWindow).indicator φ (θ, t) = (Set.Ico 0 Real.pi).indicator (fun θ =>
      ∫ t in (sInf ((fun x => normalCoord x θ) '' reg l))..(sSup ((fun x => normalCoord x θ) '' reg l)), φ (θ, t)) θ := by
    intro θ
    by_cases hθ : θ ∈ Set.Ico 0 Real.pi
    . rw [Set.indicator_of_mem hθ]
      have hle : sInf ((fun x => normalCoord x θ) '' reg l) <= sSup ((fun x => normalCoord x θ) '' reg l) := by
        have := ZcO hK θ; unfold wid at this; linarith
      rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo, <- integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Yc fun t => ?_)
      have hiff : (θ, t) ∈ F_H l ∩ lineWindow ↔ t ∈ Set.Ioo (sInf ((fun x => normalCoord x θ) '' reg l)) (sSup ((fun x => normalCoord x θ) '' reg l)) := by
        rw [<- ZiB l hl]
        refine ⟨fun h => h.1, fun h => ⟨h, hθ, ?_⟩⟩
        obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
        have h1 := (abs_le.1 (Zf5 (Zd2 l hl i) θ)).1
        have h2 := (abs_le.1 (Zf5 (Zd2 l hl j) θ)).2
        exact abs_lt.2 ⟨h1.trans_lt hi, hj.trans_le h2⟩
      by_cases ht : (θ, t) ∈ F_H l ∩ lineWindow
      . simp only [Set.indicator_of_mem ht, Set.indicator_of_mem (hiff.1 ht)]
      . simp only [Set.indicator_of_notMem ht, Set.indicator_of_notMem (fun h => ht (hiff.2 h))]
    . rw [Set.indicator_of_notMem hθ]
      have : ∀ t, (F_H l ∩ lineWindow).indicator φ (θ, t) = 0 := fun t =>
        Set.indicator_of_notMem (fun h => hθ h.2.1) _
      simp [this]
  simp_rw [hin]
  rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc, <- intervalIntegral.integral_of_le Real.pi_pos.le]
  simp
lemma Zh3 (l : SP) (Φ : Draw -> ℝ) (hΦ : IntegrableOn Φ {z | ZaE l z} marks) :
    (∫ z in {z | ZaE l z}, Φ z ∂marks = ∫ q in F_H l, (Φ (q, true) + Φ (q, false)) / 2 ∂lines) /\
    IntegrableOn (fun q => (Φ (q, true) + Φ (q, false)) / 2) (F_H l) lines := by
  have hp : IsProbabilityMeasure lines := Zay
  have hres : marks.restrict {z | ZaE l z} = (lines.restrict (F_H l)).prod (PMF.uniformOfFintype Bool).toMeasure := by
    rw [Ze8, marks, <- Measure.prod_restrict, Measure.restrict_univ]
  unfold IntegrableOn at hΦ ⊢
  rw [hres] at hΦ ⊢
  have h2 := hΦ.integral_prod_left
  rw [integral_prod _ hΦ]
  simp_rw [ZbL] at h2 ⊢
  exact ⟨trivial, h2⟩
lemma ZiY (l : SP) (hl : Zae (Zah l)) : ∫ _q in F_H l, (1 : ℝ) ∂lines = Zam (reg l) / 4 := by
  have hp : IsProbabilityMeasure lines := Zay
  rw [ZdZ l hl (fun _ => 1) (integrable_const _)]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  unfold Zam wid
  ring
lemma ZeF (l : SP) (hl : Zae (Zah l)) :
    ∫ q in F_H l, Zb7 l q ∂lines <= 5 * Zam (reg l) * (tr (Zag l) : ℝ) := by
  have hK := ZaR l hl
  unfold Zb7
  rw [integral_finsetSum _ fun k _ => (ZfT l hl k).integrableOn, ZjX]
  push_cast
  rw [Finset.mul_sum]
  refine Ye fun k _ => ?_
  have hi := (ZfT l hl k).integrableOn (s := F_H l)
  by_cases h : (l.get k).2.1 ≠ (l.get (ZaV l k)).2.1
  . rw [ZdZ l hl _ hi, if_pos h]
    unfold F_c
    simp only [if_pos h]
    linarith [ZeL (reg l) hK (Zd8 l) (Zcg l hl) (l.get (ZaV l k)).1]
  . rw [if_neg h]
    unfold F_c
    simp only [if_neg h]
    simp
lemma ZeS (l : SP) {i : Id} (hi : i ∈ (Zag l).toFinset) : ∃ k : Fin l.length, (l.get k).1 ∈ Zaz l i := by
  rw [List.mem_toFinset, Zag, List.mem_map] at hi
  obtain ⟨x, hx, rfl⟩ := hi
  obtain ⟨k, rfl⟩ := List.get_of_mem hx
  exact ⟨k, _, (Za7 l _).2 ⟨k, rfl⟩, rfl, 0, ⟨le_rfl, zero_le_one⟩, by
    ext <;> simp [Zau, Zai]⟩
lemma Zjd (l : SP) (hl : Good l) {i j : Id} (hi : i ∈ (Zag l).toFinset) (hj : j ∈ (Zag l).toFinset)
    (hij : i ≠ j) (hc : i.1 = j.1) : 1 <= F_w l i j := by
  have hK := ZaR l hl.conv
  rw [F_w, if_pos ⟨hij, hc⟩]
  have h0 := ZeI l hl hij hc hi hj
  obtain ⟨k, hk⟩ := ZeS l hi
  obtain ⟨m, hm⟩ := ZeS l hj
  have h1 := (Ze9 hk hm).trans (Zdh hK (ZbF l hl.conv k) (ZbF l hl.conv m))
  rw [Real.one_le_sqrt, one_le_div h0]
  exact h1
lemma Zhr (l : SP) (hl : Good l) : (tr (Zag l) : ℝ) ^ 2 <= 16 * Vf l := by
  have hchi := hl.ids.2
  unfold Zbj at hchi
  set I := (Zag l).toFinset with hI
  obtain ⟨c, hc⟩ : ∃ c : Bool, I.card <= 2 * (I.filter fun i => i.1 = c).card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := I) (fun i : Id => i.1 = true)
    have h2 : (I.filter fun i : Id => ¬ i.1 = true) = I.filter fun i => i.1 = false := by
      ext i; simp
    rw [h2] at h1
    by_cases h : (I.filter fun i : Id => i.1 = true).card <= (I.filter fun i : Id => i.1 = false).card
    . exact ⟨false, by omega⟩
    . exact ⟨true, by omega⟩
  set J := I.filter fun i => i.1 = c with hJ
  have hsub : J ⊆ I := Finset.filter_subset _ _
  have h1 : ∑ i ∈ J, ∑ j ∈ J, (1 - if i = j then (1 : ℝ) else 0) <= Vf l := by
    rw [ZjB]
    refine le_trans (Ye fun i hi => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun i _ _ => Yj fun j _ => Zbc l i j)
    refine le_trans (Ye fun j hj => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun j _ _ => Zbc l i j)
    by_cases hij : i = j
    . rw [if_pos hij]; simpa using Zbc l i j
    . rw [if_neg hij, sub_zero]
      exact Zjd l hl (hsub hi) (hsub hj) hij
        ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  have h2 : ∑ i ∈ J, ∑ j ∈ J, (1 - if i = j then (1 : ℝ) else 0) = (J.card : ℝ) * ((J.card : ℝ) - 1) := by
    have : ∀ i ∈ J, ∑ j ∈ J, (1 - if i = j then (1 : ℝ) else 0) = (J.card : ℝ) - 1 := by
      intro i hi
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos hi]; simp
    rw [Finset.sum_congr rfl this]; simp; ring
  rw [h2] at h1
  have h3 : (tr (Zag l) : ℝ) + 4 <= 4 * (J.card : ℝ) := by
    have : (tr (Zag l) : ℤ) + 4 <= 4 * (J.card : ℤ) := by omega
    exact_mod_cast this
  have h4 : (0 : ℝ) <= (tr (Zag l) : ℝ) := Nat.cast_nonneg _
  nlinarith
lemma ZiF (w : List Id) : ∀ x ∈ w, x.2 < Zax w := by
  unfold Zax
  induction w with
  | nil => simp
  | cons a w ih =>
    intro x hx
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    . omega
    . have := ih x hx; omega
lemma Zjf (l : SP) (hl : Good l) (q : ℝ × ℝ) (hg : gp l (q, true)) (hh : q ∈ F_H l) :
    2 <= ∑ c : Bool, ((if ZaW (cut true (q, c) l) then 1 else 0) + (if ZaW (cut false (q, c) l) then 1 else 0) : ℕ) := by
  obtain ⟨A, B, hA, hB, hr, hn, hp⟩ := Zhd l hl.conv (q, true) hg hh true
  have hids : Zag A ++ Zag B ~r Zag l := by
    have : Zag (A ++ B) ~r Zag l := hr.map _
    simpa [Zag] using this
  have hcr := Zat _ _ hids
  have hα : Zag A ≠ [] := by simpa [Zag] using hA
  have hβ : Zag B ≠ [] := by simpa [Zag] using hB
  have hs := (ZcX (Zag A) (Zag B) hα hβ (Zax (Zag l))
    (fun x hx => ZiF _ x (hids.mem_iff.1 hx)) (hcr.2.1.2 hl.ids.1) (hcr.1 ▸ hl.ids.2)).2.1
  refine hs.trans (le_of_eq (Finset.sum_congr rfl fun c _ => ?_))
  have eA : (Zag A).getLast hα = (A.getLast hA).2 := by simp [Zag]
  have eB : (Zag B).getLast hβ = (B.getLast hB).2 := by simp [Zag]
  have hneg : ∀ p, Zaa false (q, c) p = - Zaa true (q, c) p := by
    intro p; simp [Zaa]
  have h1 := (ZiC l (q, c) true A B hA hB hr hn hp).1
  have h2 := (ZiC l (q, c) false B A hB hA (List.isRotated_append.trans hr)
    (fun x hx => by rw [hneg]; have : 0 < Zaa true (q, c) x.1 := hp x hx; linarith)
    (fun x hx => by rw [hneg]; have : Zaa true (q, c) x.1 < 0 := hn x hx; linarith)).1
  have k1 : ZaW (cut true (q, c) l) ↔
      2 <= Zbj (Zaq c (A.getLast hA).2 (B.getLast hB).2 (Zax (Zag l)) (Zag A)) := by
    unfold ZaW; rw [(Zat _ _ h1).1]
  have k2 : ZaW (cut false (q, c) l) ↔
      2 <= Zbj (Zaq c (B.getLast hB).2 (A.getLast hA).2 (Zax (Zag l)) (Zag B)) := by
    unfold ZaW; rw [(Zat _ _ h2).1]
  rw [eA, eB]
  congr 1
  . by_cases a : ZaW (cut true (q, c) l)
    . rw [if_pos a, if_pos (k1.1 a)]
    . rw [if_neg a, if_neg (fun h => a (k1.2 h))]
  . by_cases a : ZaW (cut false (q, c) l)
    . rw [if_pos a, if_pos (k2.1 a)]
    . rw [if_neg a, if_neg (fun h => a (k2.2 h))]
lemma Zcn (f : SP -> ℝ) (l : SP) (z : Draw) : Zaj f l z =
    (if ZaW (cut true z l) then f (cut true z l) else 0) + (if ZaW (cut false z l) then f (cut false z l) else 0) := by
  unfold Zaj; rw [Fintype.sum_bool]
lemma ZdH (l : SP) (hl : Good l) (h : Bool) :
    IntegrableOn (fun z => if ZaW (cut h z l) then Vf (cut h z l) - Vf l else 0) {z | ZaE l z} marks := by
  have hp := Zd9
  have h1 := ZiL l hl h
  have h2 : Integrable ({z : Draw | ZaE l z /\ ZaW (cut h z l)}.indicator fun _ => Vf l) marks :=
    (integrable_const _).indicator ((Zc3 l).inter (Zeq l h))
  refine (h1.sub h2).integrableOn.congr_fun (fun z hz => ?_) (Zc3 l)
  have hz' : ZaE l z := hz
  by_cases hk : ZaW (cut h z l)
  . have hm : z ∈ {z : Draw | ZaE l z /\ ZaW (cut h z l)} := ⟨hz', hk⟩
    simp only [Pi.sub_apply, Set.indicator_of_mem hm, if_pos hk, if_pos (And.intro hz' hk)]
  . have hm : z ∉ {z : Draw | ZaE l z /\ ZaW (cut h z l)} := fun h => hk h.2
    simp only [Pi.sub_apply, Set.indicator_of_notMem hm, if_neg hk, if_neg (fun h : ZaE l z /\ ZaW (cut h z l) => hk h.2), sub_zero]
lemma ZfP (l : SP) (hl : Good l) :
    IntegrableOn (Zaj (fun l' => Vf l' - Vf l) l) {z | ZaE l z} marks :=
  ((ZdH l hl true).add (ZdH l hl false)).congr
    (Yc fun z => (Zcn (fun l' => Vf l' - Vf l) l z).symm)
lemma ZhX (l : SP) (hl : Good l) :
    IntegrableOn (Zaj (fun l' => max (Vf l' - Vf l) 0) l) {z | ZaE l z} marks := by
  refine ((ZdH l hl true).pos_part.add (ZdH l hl false).pos_part).congr
    (Yc fun z => ?_)
  rw [Zcn]
  simp only [Pi.add_apply]
  split_ifs <;> simp
lemma Zg4 (l : SP) (hl : Good l) : (tr (Zag l) : ℝ) <= 4 * Real.sqrt (1 + Vf l) := by
  have h1 : ((tr (Zag l) : ℝ) / 4) ^ 2 <= 1 + Vf l := by
    have := Zhr l hl
    rw [div_pow]; linarith
  linarith [(le_abs_self _).trans (Real.abs_le_sqrt h1)]
theorem ZjW : ∃ C : ℝ, 0 < C /\ ∀ l, Good l ->
    ∫ z in {z | ZaE l z}, Zaj (fun l' => max (Vf l' - Vf l) 0) l z ∂marks <=
      Zam (reg l) * (C * Real.sqrt (1 + Vf l)) := by
  refine ⟨160, by norm_num, fun l hl => ?_⟩
  have hL := ZbA l hl.conv
  have hc8 : IntegrableOn (fun z : Draw => 8 * Zb7 l z.1) {z | ZaE l z} marks :=
    ((Ze4 l hl.conv).const_mul 8).integrableOn
  have h1 : ∫ z in {z | ZaE l z}, Zaj (fun l' => max (Vf l' - Vf l) 0) l z ∂marks <=
      ∫ z in {z | ZaE l z}, 8 * Zb7 l z.1 ∂marks := by
    refine integral_mono_ae (ZhX l hl) hc8 ?_
    filter_upwards [ae_restrict_of_ae (ZgQ l), ae_restrict_mem (Zc3 l)] with z hg hz
    have h0 := ZcB l
    have hc := ZcM l z.1
    have key : ∀ h : Bool, (if ZaW (cut h z l) then max (Vf (cut h z l) - Vf l) 0 else 0) <= 4 * Zb7 l z.1 := by
      intro h
      split_ifs
      . have h2 := Zdr l hl z hg hz h
        have h3 := Yd (ZgT l hl z hg hz h) h0
        exact max_le (by linarith) (by linarith)
      . linarith
    rw [Zcn]
    linarith [key true, key false]
  have h2 := (Zh3 l _ hc8).1
  have h3 : ∀ q : ℝ × ℝ, (8 * Zb7 l q + 8 * Zb7 l q) / 2 = 8 * Zb7 l q := fun q => by ring
  simp only [h3] at h2
  rw [h2, Yi] at h1
  have h4 := ZeF l hl.conv
  have h5 := Ya (Zg4 l hl) hL.le
  nlinarith
def ZdO (K : Set Point) (q : ℝ × ℝ) : ℝ :=
  Real.sqrt (max (Zam (K ∩ {x | normalCoord x q.1 <= q.2})) (Zam (K ∩ {x | q.2 <= normalCoord x q.1})) / Zam K)
lemma Zf6 (l : SP) (hl : Good l) (z : Draw) (hg : gp l z) (hh : ZaE l z) :
    reg (cut false z l) = reg l ∩ {x | normalCoord x z.1.1 <= z.1.2} := by
  rw [ZbM l hl.conv z hg hh false]
  congr 1; ext x; simp [Zaa]
lemma Zgy (l : SP) (hl : Good l) (z : Draw) (hg : gp l z) (hh : ZaE l z) :
    reg (cut true z l) = reg l ∩ {x | z.1.2 <= normalCoord x z.1.1} := by
  rw [ZbM l hl.conv z hg hh true]
  congr 1; ext x; simp [Zaa]
lemma ZeO (l : SP) : ∀ᵐ q ∂lines, gp l (q, true) :=
  ae_all_iff.2 fun i => measure_eq_zero_iff_ae_notMem.1 (ZbQ (Zab (Zah l) i))
lemma Zgo (l : SP) (hl : Good l) (z : Draw) (hg : gp l z) (hh : ZaE l z) : ZdO (reg l) z.1 =
    Real.sqrt (max (Zam (reg (cut false z l))) (Zam (reg (cut true z l))) / Zam (reg l)) := by
  rw [ZdO, Zf6 l hl z hg hh, Zgy l hl z hg hh]
lemma ZhK (l : SP) (hl : Good l) (z : Draw) (hg : gp l z) (hh : ZaE l z) (h : Bool) :
    Real.sqrt (Zam (reg (cut h z l)) / Zam (reg l)) <= ZdO (reg l) z.1 := by
  rw [Zgo l hl z hg hh]
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (ZbA l hl.conv).le)
  cases h
  . exact le_max_left _ _
  . exact le_max_right _ _
lemma Zeg (l : SP) (hl : Good l) (q : ℝ × ℝ) : ZdO (reg l) q <= 1 := by
  have hK := ZaR l hl.conv
  have h1 := Zbm hK false (q, true)
  have h2 := Zbm hK true (q, true)
  have e1 : {x | Zaa false (q, true) x <= 0} = {x | normalCoord x q.1 <= q.2} := by ext x; simp [Zaa]
  have e2 : {x | Zaa true (q, true) x <= 0} = {x | q.2 <= normalCoord x q.1} := by ext x; simp [Zaa]
  rw [e1] at h1
  rw [e2] at h2
  rw [ZdO, Real.sqrt_le_left zero_le_one, one_pow, div_le_one (ZbA l hl.conv)]
  exact max_le (ZcA h1 hK Set.inter_subset_left) (ZcA h2 hK Set.inter_subset_left)
lemma Zhy (l : SP) (hl : Good l) : IntegrableOn (ZdO (reg l)) (F_H l) lines := by
  have hp : IsProbabilityMeasure lines := Zay
  have hs : ∀ h : Bool, Measurable (fun q : ℝ × ℝ => Zam (reg (cut h (q, true) l))) := fun h =>
    (ZcQ.comp (ZdP l h)).comp (measurable_id.prodMk Yb)
  have hm : Measurable (fun q : ℝ × ℝ =>
      Real.sqrt (max (Zam (reg (cut false (q, true) l))) (Zam (reg (cut true (q, true) l))) / Zam (reg l))) :=
    Real.continuous_sqrt.measurable.comp (((hs false).max (hs true)).div_const _)
  have hae : AEStronglyMeasurable (ZdO (reg l)) (lines.restrict (F_H l)) := by
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_of_ae (ZeO l), ae_restrict_mem (ZdB l)] with q hg hq
    exact (Zgo l hl (q, true) hg hq).symm
  refine (integrable_const (1 : ℝ)).mono' hae (Yc fun q => ?_)
  rw [Real.norm_of_nonneg (show 0 <= ZdO (reg l) q from Real.sqrt_nonneg _)]
  exact Zeg l hl q
theorem ZiE : ∃ c C : ℝ, 0 < c /\ 0 < C /\ ∀ l, Good l ->
    ∫ z in {z | ZaE l z}, Zaj (fun l' => Vf l' - Vf l) l z ∂marks <= Zam (reg l) * (C - c * Vf l) := by
  obtain ⟨c, hc0, hc1, hcon⟩ := ZfW
  refine ⟨c / 8, 51200 / c, by positivity, by positivity, fun l hl => ?_⟩
  have hp : IsProbabilityMeasure lines := Zay
  have hL := ZbA l hl.conv
  have hK := ZaR l hl.conv
  have hV := ZcB l
  obtain ⟨e1, e2⟩ := Zh3 l _ (ZfP l hl)
  rw [e1]
  have hρ := Zhy l hl
  have hc8 : IntegrableOn (fun q => 8 * Zb7 l q) (F_H l) lines := ((ZfM l hl.conv).const_mul 8).integrableOn
  have hone : IntegrableOn (fun _ => (1 : ℝ)) (F_H l) lines := integrable_const _
  have hr1 : IntegrableOn (fun q => Vf l * (ZdO (reg l) q - 1)) (F_H l) lines := (hρ.sub hone).const_mul _
  have h1 : ∫ q in F_H l, (Zaj (fun l' => Vf l' - Vf l) l (q, true) + Zaj (fun l' => Vf l' - Vf l) l (q, false)) / 2 ∂lines <=
      ∫ q in F_H l, (Vf l * (ZdO (reg l) q - 1) + 8 * Zb7 l q) ∂lines := by
    refine integral_mono_ae e2 (hr1.add hc8) ?_
    filter_upwards [ae_restrict_of_ae (ZeO l), ae_restrict_mem (ZdB l)] with q hg hq
    have hc := ZcM l q
    have hr := Zeg l hl q
    have key : ∀ (h c : Bool), (if ZaW (cut h (q, c) l) then Vf (cut h (q, c) l) - Vf l else 0) <=
        ((if ZaW (cut h (q, c) l) then 1 else 0 : ℕ) : ℝ) * (Vf l * (ZdO (reg l) q - 1)) + 4 * Zb7 l q := by
      intro h c
      split_ifs
      . have h2 := Zdr l hl (q, c) hg hq h
        have h3 := Yd (ZhK l hl (q, c) hg hq h) hV
        push_cast
        simp only at h2 h3
        nlinarith
      . push_cast; linarith
    have hN := Zjf l hl q hg hq
    rw [Fintype.sum_bool] at hN
    have hN' : (2 : ℝ) <= (((if ZaW (cut true (q, true) l) then 1 else 0 : ℕ) : ℝ) + ((if ZaW (cut false (q, true) l) then 1 else 0 : ℕ) : ℝ)) +
        (((if ZaW (cut true (q, false) l) then 1 else 0 : ℕ) : ℝ) + ((if ZaW (cut false (q, false) l) then 1 else 0 : ℕ) : ℝ)) := by
      exact_mod_cast hN
    have hneg : Vf l * (ZdO (reg l) q - 1) <= 0 := Yh hV (by linarith)
    have hmul := mul_le_mul_of_nonpos_right hN' hneg
    rw [Zcn, Zcn]
    linarith [key true true, key false true, key true false, key false false]
  refine h1.trans ?_
  rw [integral_add hr1 hc8, Yi, Yi, integral_sub hρ hone, ZiY l hl.conv]
  have h2 : ∫ q in F_H l, ZdO (reg l) q ∂lines <= (1 / 4) * ((1 - c) * Zam (reg l)) := by
    rw [ZdZ l hl.conv _ hρ]
    exact Ya (hcon (reg l) hK (Zd8 l) (Zcg l hl.conv)) (by norm_num)
  have h3 := ZeF l hl.conv
  have h4 := Zhr l hl
  set T : ℝ := (tr (Zag l) : ℝ)
  have h5 : 40 * T <= c / 8 * Vf l + 51200 / c := by
    have h6 : 0 <= c / 128 * (T - 2560 / c) ^ 2 := by positivity
    have h7 : c / 128 * (T - 2560 / c) ^ 2 = c / 128 * T ^ 2 - 40 * T + 51200 / c := by field_simp; ring
    nlinarith
  have h8 := Ya h2 hV
  have h9 := Ya h5 hL.le
  nlinarith
lemma ZhA (φ : ℝ) : ∃ θ0 ∈ Set.Ico 0 Real.pi, ∃ σ : ℝ, (σ = 1 \/ σ = -1) /\
    ∀ y : Point, normalCoord y θ0 = σ * normalCoord y φ := by
  have hpi := Real.pi_pos
  refine ⟨φ - ⌊φ / Real.pi⌋ * Real.pi, ⟨?_, ?_⟩, (-1) ^ ⌊φ / Real.pi⌋, ?_, ?_⟩
  . have := Int.floor_le (φ / Real.pi)
    rw [le_div_iff₀ hpi] at this; linarith
  . have := Int.lt_floor_add_one (φ / Real.pi)
    rw [div_lt_iff₀ hpi] at this; linarith
  . rcases Int.even_or_odd ⌊φ / Real.pi⌋ with h | h
    . left; exact h.neg_one_zpow
    . right; exact h.neg_one_zpow
  . intro y
    unfold normalCoord
    rw [Real.cos_sub_int_mul_pi, Real.sin_sub_int_mul_pi]; ring
lemma ZjK (y y0 : Point) (θ θ0 : ℝ) :
    |(normalCoord y θ - normalCoord y0 θ) - (normalCoord y θ0 - normalCoord y0 θ0)| <= Zao y y0 * |θ - θ0| := by
  have hd : 0 <= (y.1 - y0.1) ^ 2 + (y.2 - y0.2) ^ 2 := by positivity
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
  rw [mul_pow, sq_abs]
  unfold Zao normalCoord
  rw [Real.sq_sqrt hd]
  have h1 := Real.one_sub_sq_div_two_le_cos (x := θ - θ0)
  rw [Real.cos_sub] at h1
  have h2 := Real.sin_sq_add_cos_sq θ
  have h3 := Real.sin_sq_add_cos_sq θ0
  set a := y.1 - y0.1
  set b := y.2 - y0.2
  have h4 : (Real.cos θ - Real.cos θ0) ^ 2 + (Real.sin θ - Real.sin θ0) ^ 2 <= (θ - θ0) ^ 2 := by nlinarith
  have h5 : (y.1 * Real.cos θ + y.2 * Real.sin θ - (y0.1 * Real.cos θ + y0.2 * Real.sin θ) -
      (y.1 * Real.cos θ0 + y.2 * Real.sin θ0 - (y0.1 * Real.cos θ0 + y0.2 * Real.sin θ0))) =
      a * (Real.cos θ - Real.cos θ0) + b * (Real.sin θ - Real.sin θ0) := by simp only [a, b]; ring
  rw [h5]
  refine le_trans ?_ (Ya h4 hd)
  nlinarith [sq_nonneg (a * (Real.sin θ - Real.sin θ0) - b * (Real.cos θ - Real.cos θ0))]
theorem Zhp : ∃ c : ℝ, 0 < c /\ ∀ (F : Set Point) (y0 : Point) (s m φ τ : ℝ), 0 < m -> m <= s ->
    (∀ y ∈ F, Zao y y0 <= s) -> (∀ y ∈ F, 2 * m <= |normalCoord y φ - τ|) ->
    ∃ S : Set (ℝ × ℝ), MeasurableSet S /\ (∀ q ∈ S, q.1 ∈ Set.Ico 0 Real.pi) /\ c * m ^ 2 / s <= volume.real S /\
      ∃ b : Bool, ∀ q ∈ S, ∀ y ∈ F,
        0 < (if b then (1 : ℝ) else -1) * (normalCoord y φ - τ) * (normalCoord y q.1 - q.2) := by
  refine ⟨1 / 16, by norm_num, ?_⟩
  intro F y0 s m φ τ hm hms hF hsep
  have hs : 0 < s := hm.trans_le hms
  have hpi := Real.pi_gt_three
  obtain ⟨θ0, hθ0, σ, hσ, hred⟩ := ZhA φ
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  set η : ℝ := m / (8 * s) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η <= 1 / 8 := by rw [hη, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hsη : s * η = m / 8 := by rw [hη]; field_simp
  obtain ⟨a, ha0, ha1, ha⟩ : ∃ a : ℝ, 0 <= a /\ a + η <= Real.pi /\ ∀ θ ∈ Set.Ico a (a + η), |θ - θ0| <= η := by
    by_cases h : θ0 + η <= Real.pi
    . exact ⟨θ0, hθ0.1, h, fun θ hθ => abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩⟩
    . push Not at h
      exact ⟨θ0 - η, by linarith, by linarith [hθ0.2], fun θ hθ => abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩⟩
  set t0 : ℝ -> ℝ := fun θ => normalCoord y0 θ + σ * (τ - normalCoord y0 φ) with ht0
  have hc0 : Continuous t0 := by rw [ht0]; unfold normalCoord; fun_prop
  have hc1 : Continuous (fun θ => t0 θ - m / 4) := by fun_prop
  have hc2 : Continuous (fun θ => t0 θ + m / 4) := by fun_prop
  refine ⟨regionBetween (fun θ => t0 θ - m / 4) (fun θ => t0 θ + m / 4) (Set.Ico a (a + η)),
    measurableSet_regionBetween hc1.measurable hc2.measurable measurableSet_Ico, ?_, ?_, decide (σ = 1), ?_⟩
  . intro q hq
    exact ⟨ha0.trans hq.1.1, hq.1.2.trans_le ha1⟩
  . have hv : volume (regionBetween (fun θ => t0 θ - m / 4) (fun θ => t0 θ + m / 4) (Set.Ico a (a + η))) =
        ENNReal.ofReal (η * (m / 2)) := by
      rw [Measure.volume_eq_prod, volume_regionBetween_eq_lintegral hc1.measurable.aemeasurable hc2.measurable.aemeasurable measurableSet_Ico]
      have : ∀ θ, ENNReal.ofReal (((fun θ => t0 θ + m / 4) - fun θ => t0 θ - m / 4) θ) = ENNReal.ofReal (m / 2) := by
        intro θ; congr 1; simp only [Pi.sub_apply]; ring
      simp_rw [this]
      rw [setLIntegral_const, Real.volume_Ico, <- ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [measureReal_def, hv, ENNReal.toReal_ofReal (by positivity), hη]
    refine le_of_eq ?_
    field_simp; norm_num
  . intro q hq y hy
    have h1 := (ZjK y y0 q.1 θ0).trans (mul_le_mul (hF y hy) (ha q.1 hq.1) (abs_nonneg _) hs.le)
    rw [hsη, hred y, hred y0] at h1
    have h2 := hq.2
    simp only [ht0, Set.mem_Ioo] at h2
    have h3 := hsep y hy
    have h4 := abs_le.mp h1
    have hX : 0 < σ * (normalCoord y φ - τ) * (normalCoord y q.1 - q.2) := by
      set X := σ * (normalCoord y φ - τ) with hXdef
      have habs : |X| = |normalCoord y φ - τ| := by
        rw [hXdef, abs_mul]; rcases hσ with h | h <;> rw [h] <;> simp
      rw [<- habs] at h3
      rcases abs_cases X with ⟨h5, h6⟩ | ⟨h5, h6⟩
      . exact mul_pos (by linarith) (by linarith [h4.1, h2.2])
      . exact mul_pos_of_neg_of_neg (by linarith) (by linarith [h4.2, h2.1])
    rcases hσ with h | h
    . simpa [h] using hX
    . have : ¬ ((-1 : ℝ) = 1) := by norm_num
      simpa [h, this] using hX
theorem ZhD : ∃ c : ℝ, 0 < c /\ ∀ (F : Set Point) (y0 : Point) (s m α β γ : ℝ), 0 < m -> m <= 1 -> 0 < s ->
    (∀ y ∈ F, Zao y y0 <= s) -> 0 < α ^ 2 + β ^ 2 -> Real.sqrt (α ^ 2 + β ^ 2) * s <= 1 ->
    (∀ y ∈ F, 2 * m <= |α * y.1 + β * y.2 - γ|) ->
    ∃ S : Set (ℝ × ℝ), MeasurableSet S /\ (∀ q ∈ S, q.1 ∈ Set.Ico 0 Real.pi) /\ c * m ^ 2 * s <= volume.real S /\
      ∃ b : Bool, ∀ q ∈ S, ∀ y ∈ F,
        0 < (if b then (1 : ℝ) else -1) * (α * y.1 + β * y.2 - γ) * (normalCoord y q.1 - q.2) := by
  obtain ⟨c, hc, h⟩ := Zhp
  refine ⟨c, hc, ?_⟩
  intro F y0 s m α β γ hm hm1 hs hF hαβ hr1 hsep
  set r := Real.sqrt (α ^ 2 + β ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hαβ
  have hrn : ‖(⟨α, β⟩ : ℂ)‖ = r := by
    rw [Complex.norm_def, Complex.normSq_mk, hr]; congr 1; ring
  set φ := Complex.arg ⟨α, β⟩ with hφ
  have hcos : r * Real.cos φ = α := by rw [<- hrn, hφ]; exact Complex.norm_mul_cos_arg _
  have hsin : r * Real.sin φ = β := by rw [<- hrn, hφ]; exact Complex.norm_mul_sin_arg _
  have hval : ∀ y : Point, α * y.1 + β * y.2 - γ = r * (normalCoord y φ - γ / r) := by
    intro y
    unfold normalCoord
    rw [mul_sub, mul_div_cancel₀ _ hr0.ne', <- hcos, <- hsin]; ring
  obtain ⟨S, hS, hSI, hSv, b, hb⟩ := h F y0 s (m * s) φ (γ / r) (by positivity) (by nlinarith) hF (by
    intro y hy
    have h1 := hsep y hy
    rw [hval y, abs_mul, abs_of_pos hr0] at h1
    have h2 := abs_nonneg (normalCoord y φ - γ / r)
    by_contra h3
    push Not at h3
    have h4 := mul_lt_mul_of_pos_left h3 hr0
    nlinarith)
  refine ⟨S, hS, hSI, ?_, b, ?_⟩
  . refine le_trans (le_of_eq ?_) hSv
    field_simp
  . intro q hq y hy
    have h1 := mul_pos hr0 (hb q hq y hy)
    rw [hval y]
    calc (0 : ℝ) < _ := h1
      _ = _ := by ring
theorem Zfh (l : SP) (hl : Zae (Zah l)) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (hsub : S ⊆ K_H l)
    (c : Bool) : marks.real (S ×ˢ {c}) = volume.real S / 8 := by
  have : IsProbabilityMeasure lines := Zay
  have hb : (PMF.uniformOfFintype Bool).toMeasure {c} = 2⁻¹ := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c)]; simp
  have hlin : lines S = 4⁻¹ * volume S := by
    unfold lines
    rw [ProbabilityTheory.cond_apply ZaI, ZaG,
      Set.inter_eq_self_of_subset_right (hsub.trans (Zfk l hl))]
  rw [measureReal_def, measureReal_def]
  unfold marks
  rw [Measure.prod_prod, hb, hlin, ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring
theorem Zhc (g : SP -> ℝ) (hg : Measurable g) (A : ℝ) (hA : ∀ l, Good l -> 1 <= g l /\ g l <= A) (l : SP) (hl : Good l)
    (p : ℝ) (hp : 0 <= p) (S : Set Draw) (hS : MeasurableSet S)
    (hsub : ∀ z ∈ S, ZaE l z /\ (gp l z -> ∃ h, ZaW (cut h z l) /\ 1 + p <= g (cut h z l))) :
    1 + p * (4 * marks.real S / Zam (reg l)) <= Top g l := by
  have hpm : IsProbabilityMeasure marks := Zak
  have hs := Zas l hl.conv
  have hA0 : 0 <= A := by have := hA l hl; linarith
  have hgint := ZaU hg hA0 (fun l hl => abs_le.mpr ⟨by linarith [(hA l hl).1], (hA l hl).2⟩) l hl
  have h1int := ZaU (f := fun _ => 1) Yb (A := 1) zero_le_one (by simp) l hl
  have hSint : IntegrableOn (S.indicator (fun _ => p)) {z | ZaE l z} marks :=
    ((integrable_const p).indicator hS).integrableOn
  have hle : ∫ z in {z | ZaE l z}, (Zaj (fun _ => 1) l z + S.indicator (fun _ => p) z) ∂marks <=
      ∫ z in {z | ZaE l z}, Zaj g l z ∂marks := by
    refine integral_mono_ae (h1int.add hSint) hgint ?_
    filter_upwards [Zd6 l, ae_restrict_mem (Zbb l hl.conv)] with z hgp hh
    have hterm : ∀ h : Bool, (if ZaW (cut h z l) then (1 : ℝ) else 0) <= (if ZaW (cut h z l) then g (cut h z l) else 0) := by
      intro h
      split_ifs with hk
      . exact (hA _ (ZaO l hl z hgp hh h hk)).1
      . exact le_rfl
    unfold Zaj
    simp only [Fintype.sum_bool]
    by_cases hz : z ∈ S
    . rw [Set.indicator_of_mem hz]
      obtain ⟨h, hk, hgk⟩ := (hsub z hz).2 hgp
      cases h
      . have := hterm true
        rw [if_pos hk, if_pos hk]; linarith
      . have := hterm false
        rw [if_pos hk, if_pos hk]; linarith
    . rw [Set.indicator_of_notMem hz]
      linarith [hterm true, hterm false]
  have hSsub : {z | ZaE l z} ∩ S = S := Set.inter_eq_self_of_subset_right (fun z hz => (hsub z hz).1)
  rw [integral_add h1int hSint, setIntegral_indicator hS, hSsub, setIntegral_const, smul_eq_mul] at hle
  have hcount := Zds l hl
  unfold Top
  have h3 : 1 + p * (4 * marks.real S / Zam (reg l)) =
      4 / Zam (reg l) * (Zam (reg l) / 4 + marks.real S * p) := by field_simp
  rw [h3]
  exact Ya (by linarith) (div_nonneg (by norm_num) hs.le)
def ZaB (x u k : Point) (α β : ℝ) : Point :=
  (x.1 + α * (u.1 - x.1) + β * (k.1 - x.1), x.2 + α * (u.2 - x.2) + β * (k.2 - x.2))
lemma Za8 (h : Bool) (z : Draw) (x u k : Point) (α β : ℝ) :
    Zaa h z (ZaB x u k α β) =
      Zaa h z x + α * (Zaa h z u - Zaa h z x) + β * (Zaa h z k - Zaa h z x) := by
  obtain ⟨A, B, C, hf⟩ := ZaP h z
  simp only [hf, ZaB]; ring
set_option maxHeartbeats 1000000 in
lemma Zen : ∃ c : ℝ, 0 < c /\ ∀ (ρ s : ℝ) (x u k : Point) (A B C : ℝ) (F : Set (ℝ × ℝ)), 0 < ρ -> ρ <= 1 -> 0 < s ->
    Zao u x <= s -> Zao k x <= s -> ρ * s ^ 2 <= Zac (Zaf k x) (Zaf u x) ->
    A ≠ 0 -> |A| <= 32 -> |B| <= 32 -> (∀ p ∈ F, |p.1| <= 1 /\ |p.2| <= 1 /\ 1 / 24 <= |A * p.1 + B * p.2 + C|) ->
    ∃ S : Set (ℝ × ℝ), MeasurableSet S /\ (∀ q ∈ S, q.1 ∈ Set.Ico 0 Real.pi) /\ c * ρ ^ 2 * s <= volume.real S /\
      ∃ h : Bool, ∀ q ∈ S, ∀ c' : Bool, ∀ p ∈ F,
        0 < (A * p.1 + B * p.2 + C) * Zaa h (q, c') (ZaB x u k p.1 p.2) := by
  obtain ⟨c, hc, H⟩ := ZhD
  refine ⟨c * (1 / 6144) ^ 2 * 2, by positivity, ?_⟩
  intro ρ s x u k A B C F hρ hρ1 hs hu hk hD hA0 hA hB hF
  obtain ⟨p1, hp1⟩ : ∃ p1, p1 = u.1 - x.1 := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ p2, p2 = u.2 - x.2 := ⟨_, rfl⟩
  obtain ⟨r1, hr1⟩ : ∃ r1, r1 = k.1 - x.1 := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ r2, r2 = k.2 - x.2 := ⟨_, rfl⟩
  have hu2 : p1 ^ 2 + p2 ^ 2 <= s ^ 2 := by
    rw [hp1, hp2]; exact (Real.sqrt_le_iff.1 (show Real.sqrt _ <= s from hu)).2
  have hk2 : r1 ^ 2 + r2 ^ 2 <= s ^ 2 := by
    rw [hr1, hr2]; exact (Real.sqrt_le_iff.1 (show Real.sqrt _ <= s from hk)).2
  obtain ⟨D, hDd⟩ : ∃ D, D = r1 * p2 - r2 * p1 := ⟨_, rfl⟩
  have hD' : ρ * s ^ 2 <= D := by
    rw [hDd, hp1, hp2, hr1, hr2]; simpa [Zac, Zaf] using hD
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD'
  obtain ⟨X, hX⟩ : ∃ X, X = -A * r2 + B * p2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = A * r1 - B * p1 := ⟨_, rfl⟩
  have hA2 : A ^ 2 <= 1024 := by have := sq_le_sq' (abs_le.1 hA).1 (abs_le.1 hA).2; linarith
  have hB2 : B ^ 2 <= 1024 := by have := sq_le_sq' (abs_le.1 hB).1 (abs_le.1 hB).2; linarith
  have hXY : X ^ 2 + Y ^ 2 <= 4096 * s ^ 2 := by
    have e1 : X ^ 2 + Y ^ 2 <= 2 * (A ^ 2 * (r1 ^ 2 + r2 ^ 2)) + 2 * (B ^ 2 * (p1 ^ 2 + p2 ^ 2)) := by
      rw [hX, hY]; nlinarith [sq_nonneg (A * r2 + B * p2), sq_nonneg (A * r1 + B * p1)]
    have e2 : A ^ 2 * (r1 ^ 2 + r2 ^ 2) <= 1024 * s ^ 2 := mul_le_mul hA2 hk2 (by positivity) (by norm_num)
    have e3 : B ^ 2 * (p1 ^ 2 + p2 ^ 2) <= 1024 * s ^ 2 := mul_le_mul hB2 hu2 (by positivity) (by norm_num)
    linarith
  have hXYD : p1 * X + p2 * Y = A * D := by rw [hX, hY, hDd]; ring
  obtain ⟨e, he⟩ : ∃ e, e = ρ / D := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  have he1 : e * s ^ 2 <= 1 := by rw [he, div_mul_eq_mul_div, div_le_one hD0]; exact hD'
  have heD : e * D = ρ := by rw [he]; field_simp
  have hval : ∀ p q : ℝ, (e / 128 * X) * (ZaB x u k p q).1 + (e / 128 * Y) * (ZaB x u k p q).2 -
      ((e / 128 * X) * x.1 + (e / 128 * Y) * x.2 - ρ / 128 * C) = ρ / 128 * (A * p + B * q + C) := by
    intro p q
    simp only [ZaB, <- hp1, <- hp2, <- hr1, <- hr2]
    have : ρ / 128 * (A * p + B * q + C) = e / 128 * (D * (A * p + B * q)) + ρ / 128 * C := by rw [<- heD]; ring
    rw [this, hX, hY, hDd]; ring
  obtain ⟨S, hSm, hSI, hSv, b, hb⟩ := H ((fun p : ℝ × ℝ => ZaB x u k p.1 p.2) '' F) x (2 * s) (ρ / 6144)
    (e / 128 * X) (e / 128 * Y) ((e / 128 * X) * x.1 + (e / 128 * Y) * x.2 - ρ / 128 * C)
    (by positivity) (by linarith) (by positivity)
    (by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨h1, h2, -⟩ := hF p hp
      have h1' : p.1 ^ 2 <= 1 := by have := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2; linarith
      have h2' : p.2 ^ 2 <= 1 := by have := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2; linarith
      unfold Zao
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      simp only [ZaB, <- hp1, <- hp2, <- hr1, <- hr2]
      have e2 : p.1 ^ 2 * (p1 ^ 2 + p2 ^ 2) <= 1 * s ^ 2 := mul_le_mul h1' hu2 (by positivity) (by norm_num)
      have e3 : p.2 ^ 2 * (r1 ^ 2 + r2 ^ 2) <= 1 * s ^ 2 := mul_le_mul h2' hk2 (by positivity) (by norm_num)
      have e4 : (x.1 + p.1 * p1 + p.2 * r1 - x.1) ^ 2 + (x.2 + p.1 * p2 + p.2 * r2 - x.2) ^ 2 =
          2 * (p.1 ^ 2 * (p1 ^ 2 + p2 ^ 2)) + 2 * (p.2 ^ 2 * (r1 ^ 2 + r2 ^ 2)) -
            (p.1 * p1 - p.2 * r1) ^ 2 - (p.1 * p2 - p.2 * r2) ^ 2 := by ring
      have e5 := sq_nonneg (p.1 * p1 - p.2 * r1)
      have e6 := sq_nonneg (p.1 * p2 - p.2 * r2)
      have e7 : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
      rw [e4, e7]; linarith)
    (by
      by_contra hcon
      have h1 : (e / 128 * X) ^ 2 = 0 := by nlinarith [sq_nonneg (e / 128 * X), sq_nonneg (e / 128 * Y)]
      have h2 : (e / 128 * Y) ^ 2 = 0 := by nlinarith [sq_nonneg (e / 128 * X), sq_nonneg (e / 128 * Y)]
      have h1' : X = 0 := by
        have := pow_eq_zero_iff (two_ne_zero) |>.1 h1
        rcases mul_eq_zero.1 this with h | h
        . exact absurd h (by positivity)
        . exact h
      have h2' : Y = 0 := by
        have := pow_eq_zero_iff (two_ne_zero) |>.1 h2
        rcases mul_eq_zero.1 this with h | h
        . exact absurd h (by positivity)
        . exact h
      rw [h1', h2'] at hXYD
      have : A * D ≠ 0 := mul_ne_zero hA0 hD0.ne'
      apply this; rw [<- hXYD]; ring)
    (by
      have h1 : Real.sqrt ((e / 128 * X) ^ 2 + (e / 128 * Y) ^ 2) <= 1 / (2 * s) := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [div_pow, le_div_iff₀ (by positivity)]
        have h3 : e ^ 2 * (X ^ 2 + Y ^ 2) * s ^ 2 <= e ^ 2 * (4096 * s ^ 2) * s ^ 2 := by gcongr
        have h4 : (e * s ^ 2) ^ 2 <= 1 := pow_le_one₀ (by positivity) he1
        nlinarith
      calc _ <= 1 / (2 * s) * (2 * s) := by gcongr
        _ = 1 := by field_simp)
    (by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨-, -, h3⟩ := hF p hp
      rw [hval, abs_mul, abs_of_pos (by positivity : 0 < ρ / 128)]
      have := Ya h3 (by positivity : 0 <= ρ / 128)
      linarith)
  refine ⟨S, hSm, hSI, ?_, !b, ?_⟩
  . refine le_trans (le_of_eq ?_) hSv; ring
  . intro q hq c' p hp
    have h1 := hb q hq _ ⟨p, hp, rfl⟩
    simp only [hval] at h1
    have h2 : 0 < ρ / 128 * ((A * p.1 + B * p.2 + C) * Zaa (!b) (q, c') (ZaB x u k p.1 p.2)) := by
      refine lt_of_lt_of_eq h1 ?_
      cases b <;> simp [Zaa] <;> ring
    exact (mul_pos_iff_of_pos_left (by positivity : 0 < ρ / 128)).1 h2
lemma Zhl (a : Id) (V : List Id) : tr (a :: a :: V) = tr (a :: V) := by
  simp [tr]
lemma Zfb (a : Id) (V : List Id) : Zbj (a :: a :: V) = Zbj (a :: V) := by
  unfold Zbj; rw [Zhl]; simp
lemma Zc4 (a : Id) (V : List Id) : ∀ M : List Id, (∀ m ∈ M, m = a) -> Zbj (a :: M ++ V) = Zbj (a :: V) := by
  intro M
  induction M with
  | nil => intro _; rfl
  | cons m M ih =>
    intro hM
    obtain rfl := hM m (by simp)
    have := Zfb m (M ++ V)
    rw [<- ih (fun y hy => hM y (by simp [hy]))]
    simpa using this
lemma Zgv (a φ : Id) (V : List Id) (hc : a.1 ≠ φ.1) (hf : φ ∉ a :: V) :
    Zbj (a :: φ :: a :: V) = Zbj (a :: V) := by
  have h1 : tr (a :: φ :: a :: V) = tr (a :: V) + 2 := by
    simp [tr, hc, hc.symm]
  have h2 : (a :: φ :: a :: V).toFinset = insert φ (a :: V).toFinset := by
    ext y; simp
  have h3 : φ ∉ (a :: V).toFinset := by simpa using hf
  unfold Zbj
  rw [h1, h2, Finset.card_insert_of_notMem h3]; push_cast; ring
lemma ZfK (w : List Id) : tr w = (((w.map Prod.fst).zip ((w.map Prod.fst).rotate 1)).filter (fun p => p.1 != p.2)).length := by
  unfold tr
  rw [<- List.map_rotate, List.zip_map, List.filter_map, List.length_map]
  rfl
lemma ZgM (a ν : Id) (V : List Id) (hc : ν.1 = a.1) (hf : ν ∉ V) (ha : a ∈ V) :
    Zbj (ν :: V) = Zbj (a :: V) + 2 := by
  have h1 : tr (ν :: V) = tr (a :: V) := by rw [ZfK, ZfK]; simp [hc]
  have h2 : (a :: V).toFinset = V.toFinset := by ext y; simp; rintro rfl; exact ha
  have h3 : ν ∉ V.toFinset := by simpa using hf
  unfold Zbj
  rw [h1, h2, List.toFinset_cons, Finset.card_insert_of_notMem h3]; push_cast; ring
lemma Zgg (w : List Id) : ∀ x ∈ w, x.2 < Zax w := by
  have key : ∀ (w : List Id), ∀ x ∈ w, x.2 <= (w.map Prod.snd).foldr max 0 := by
    intro w
    induction w with
    | nil => simp
    | cons y w ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      . simp
      . simpa using Or.inr (ih x hx)
  intro x hx
  exact Nat.lt_succ_of_le (key _ x hx)
lemma Zez {α : Type*} {L L' M : List α} (h : L' ~r M) (e : L = L') : L ~r M := e ▸ h
lemma Zey (h : Bool) (z : Draw) (x u k : Point) (αp βp αq α β : ℝ) (hβp : 0 < βp) (hβ : β <= 0)
    (hux : Zaa h z x ≠ Zaa h z u)
    (hP : Zaa h z (ZaB x u k αp βp) = 0) (hQ : Zaa h z (ZaB x u k αq 0) = 0)
    (hE : Zaa h z (ZaB x u k α β) = 0) :
    ∃ μ : ℝ, 1 <= μ /\ α = αp + μ * (αq - αp) /\ β = βp * (1 - μ) := by
  rw [Za8] at hP hQ hE
  have hμ : βp * (1 - (1 - β / βp)) = β := by field_simp; ring
  refine ⟨1 - β / βp, ?_, ?_, hμ.symm⟩
  . have : β / βp <= 0 := div_nonpos_of_nonpos_of_nonneg hβ hβp.le
    linarith
  . have h1 : Zaa h z u - Zaa h z x ≠ 0 := sub_ne_zero.2 (Ne.symm hux)
    obtain ⟨μ, hm⟩ : ∃ μ, μ = 1 - β / βp := ⟨_, rfl⟩
    rw [<- hm] at hμ ⊢
    rw [<- hμ] at hE
    have h2 : (α - (αp + μ * (αq - αp))) * (Zaa h z u - Zaa h z x) = 0 := by
      linear_combination hE - (1 - μ) * hP - μ * hQ
    rcases mul_eq_zero.1 h2 with h3 | h3
    . linarith
    . exact absurd h3 h1
lemma ZdM (h : Bool) (z : Draw) (x u k : Point) (αp βp αq μ : ℝ) (hμ : 1 <= μ)
    (hP : Zaa h z (ZaB x u k αp βp) < 0) (hQ : 0 < Zaa h z (ZaB x u k αq 0)) :
    0 < Zaa h z (ZaB x u k (αp + μ * (αq - αp)) (βp * (1 - μ))) := by
  have e : Zaa h z (ZaB x u k (αp + μ * (αq - αp)) (βp * (1 - μ))) =
      (1 - μ) * Zaa h z (ZaB x u k αp βp) + μ * Zaa h z (ZaB x u k αq 0) := by
    simp only [Za8]; ring
  rw [e]
  have h1 : 0 <= (1 - μ) * Zaa h z (ZaB x u k αp βp) := mul_nonneg_of_nonpos_of_nonpos (by linarith) hP.le
  have h2 : 0 < μ * Zaa h z (ZaB x u k αq 0) := mul_pos (by linarith) hQ
  linarith
lemma Zgc (x u k E : Point) (hD : 0 < Zac (Zaf k x) (Zaf u x)) (hE : Za0 u x E <= 0) :
    ∃ α β : ℝ, E = ZaB x u k α β /\ β <= 0 := by
  have h1 : Za0 u x E = Zac (Zaf E x) (Zaf u x) := by
    simp only [Za0, Zac, Zaf]; ring
  refine ⟨Zac (Zaf k x) (Zaf E x) / Zac (Zaf k x) (Zaf u x),
    Zac (Zaf E x) (Zaf u x) / Zac (Zaf k x) (Zaf u x), ?_,
    div_nonpos_of_nonpos_of_nonneg (h1 ▸ hE) hD.le⟩
  have hD' := hD.ne'
  simp only [Zac, Zaf] at hD'
  refine Prod.ext ?_ ?_
  . simp only [ZaB, Zac, Zaf]; field_simp; ring
  . simp only [ZaB, Zac, Zaf]; field_simp; ring
lemma Zd0 (a b v w : Point) (t : ℝ) :
    Za0 a b (Zau (Zai (1 - t) v) (Zai t w)) = (1 - t) * Za0 a b v + t * Za0 a b w := by
  simp only [Za0, Zac, Zaf, Zau, Zai]; ring
lemma Zim {α : Type*} {f v g e : α} {R T : List α} (hv : v ∈ R) :
    [f, v, g, e].Sublist (f :: R ++ g :: T ++ [e]) := by
  have h1 : [v].Sublist R := List.singleton_sublist.2 hv
  have h2 : [g].Sublist (g :: T) := (List.nil_sublist T).cons_cons g
  exact ((h1.append h2).cons_cons f).append (List.Sublist.refl [e])
lemma Zih {α : Type*} {f y w g e : α} {R X Y : List α} (hw : w ∈ Y) :
    [f, y, w, e].Sublist (f :: R ++ g :: (X ++ y :: Y) ++ [e]) := by
  have h1 : [y, w].Sublist (y :: Y) := (List.singleton_sublist.2 hw).cons_cons y
  have h2 : [y, w].Sublist (R ++ g :: (X ++ y :: Y)) :=
    ((h1.trans (List.sublist_append_right X _)).cons g).trans (List.sublist_append_right R _)
  exact (h2.cons_cons f).append (List.Sublist.refl [e])
lemma ZgS (h : Bool) (z : Draw) (l R T : SP) (f0 e1 : Point × Id) (u : Point) (a : Id)
    (hT : ∀ e ∈ T, e.2 = a) (hl : Zae (Zah l))
    (hr : f0 :: R ++ (u, a) :: T ++ [e1] ~r l)
    (h0 : ∀ x ∈ l, Zaa h z x.1 ≠ 0)
    (hf : Zaa h z f0.1 < 0) (hu : Zaa h z u < 0) (he : 0 < Zaa h z e1.1) :
    ∃ (T1 : SP) (p v w : Point) (t : ℝ), (∀ e ∈ T1, e ∈ T) /\
      (v = u \/ ∃ e ∈ T, v = e.1) /\ (w = e1.1 \/ ∃ e ∈ T, w = e.1) /\ 0 < t /\ t < 1 /\
      p = Zau (Zai (1 - t) v) (Zai t w) /\ Zaa h z p = 0 /\
      cut h z l ~r (((Zan e1.1 f0.1 (Zaa h z e1.1) (Zaa h z f0.1), e1.2) ::
          (f0 :: R ++ (u, a) :: T1)) ++ [(p, Zaw z.2 a e1.2 (Zax (Zag l)))]).map
        (fun q => (q.1, ZaJ z.2 a e1.2 q.2)) := by
  have hDT : D_T ((f0 :: R ++ (u, a) :: T ++ [e1]).map Prod.fst) :=
    ZbY (hr.symm.map _) ((ZaK l).1 hl).2.2
  have h0' : ∀ x ∈ f0 :: R ++ (u, a) :: T ++ [e1], Zaa h z x.1 ≠ 0 := fun x hx => h0 x (hr.mem_iff.1 hx)
  have hR : ∀ v ∈ R, Zaa h z v.1 < 0 := by
    intro v hv
    rcases lt_or_gt_of_ne (h0' v (by simp [hv])) with h1 | h1
    . exact h1
    . exact (Zb8 h z (ZaL ((Zim (g := (u, a)) (T := T) (f := f0) (e := e1) hv).map Prod.fst) hDT)
        hf h1 hu he).elim
  obtain ⟨X, Y, hXY, hX, hY⟩ := Zbe (fun e : Point × Id => Zaa h z e.1 < 0) T
  have hYp : ∀ y ∈ Y, 0 < Zaa h z y.1 := by
    rcases hY with rfl | ⟨y, Y', rfl, hy⟩
    . simp
    . have hy' : 0 < Zaa h z y.1 :=
        lt_of_le_of_ne (not_lt.1 hy) (Ne.symm (h0' y (by simp [hXY])))
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      . exact hy'
      . rcases lt_or_gt_of_ne (h0' w (by simp [hXY, hw])) with h1 | h1
        . subst hXY
          exact (Zb8 h z (ZaL ((Zih (g := (u, a)) (R := R) (X := X) (f := f0) (e := e1) (y := y) hw).map
            Prod.fst) hDT) hf hy' h1 he).elim
        . exact h1
  have hA : f0 :: R ++ (u, a) :: X ≠ [] := by simp
  have hB : Y ++ [e1] ≠ [] := by simp
  have hr' : (f0 :: R ++ (u, a) :: X) ++ (Y ++ [e1]) ~r l := by
    have e : (f0 :: R ++ (u, a) :: X) ++ (Y ++ [e1]) = f0 :: R ++ (u, a) :: T ++ [e1] := by simp [hXY]
    rw [e]; exact hr
  have hAn : ∀ x ∈ f0 :: R ++ (u, a) :: X, Zaa h z x.1 < 0 := by
    intro x hx
    simp only [Yl, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | rfl | hx
    . exact hf
    . exact hR x hx
    . exact hu
    . exact hX x hx
  have hBp : ∀ x ∈ Y ++ [e1], 0 < Zaa h z x.1 := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    . exact hYp x hx
    . rw [List.mem_singleton.1 hx]; exact he
  have key := ZaF h z l _ _ hA hB hr' hAn hBp
  have hBl : (Y ++ [e1]).getLast hB = e1 := by simp
  have hAh : (f0 :: R ++ (u, a) :: X).head hA = f0 := rfl
  have hlm : (f0 :: R ++ (u, a) :: X).getLast hA ∈ (u, a) :: X := by
    rw [List.getLast_append_of_ne_nil (by simp) (by simp)]; exact List.getLast_mem _
  have hla : ((f0 :: R ++ (u, a) :: X).getLast hA).2 = a := by
    rcases List.mem_cons.1 hlm with h1 | h1
    . rw [h1]
    . exact hT _ (by rw [hXY]; exact List.mem_append_left _ h1)
  have hs1 := hAn _ (List.getLast_mem hA)
  have hs2 := hBp _ (List.head_mem hB)
  obtain ⟨t, ht0, ht1, -, htp, htz⟩ := ZaS h z ((f0 :: R ++ (u, a) :: X).getLast hA).1
    ((Y ++ [e1]).head hB).1 (Or.inl ⟨hs1, hs2⟩)
  rw [hBl, hAh, hla] at key
  refine ⟨X, _, _, _, t, fun e he => by rw [hXY]; exact List.mem_append_left _ he, ?_, ?_, ht0, ht1, htp, htz, key⟩
  . rcases List.mem_cons.1 hlm with h1 | h1
    . exact Or.inl (by rw [h1])
    . exact Or.inr ⟨_, by rw [hXY]; exact List.mem_append_left _ h1, rfl⟩
  . rcases List.mem_append.1 (List.head_mem hB) with h1 | h1
    . exact Or.inr ⟨_, by rw [hXY]; exact List.mem_append_right _ h1, rfl⟩
    . exact Or.inl (by rw [List.mem_singleton.1 h1])
lemma Zcf (l : SP) (hl : Zae (Zah l)) {e : Point × Id} (he : e ∈ l) : e.1 ∈ reg l := by
  obtain ⟨i, rfl⟩ := List.get_of_mem he
  exact Ze1 l hl i
lemma Zgp (l : SP) (hl : Zae (Zah l)) (h : Bool) (q : ℝ × ℝ) (hq : q.1 ∈ Set.Ico 0 Real.pi)
    (e e' : Point × Id) (he : e ∈ l) (he' : e' ∈ l)
    (h1 : Zaa h (q, true) e.1 < 0) (h2 : 0 < Zaa h (q, true) e'.1) : q ∈ K_H l := by
  have hc := Zap l hl
  have a1 := Zcs hc (Zcf l hl he) q.1
  have a2 := ZcF hc (Zcf l hl he) q.1
  have a3 := Zcs hc (Zcf l hl he') q.1
  have a4 := ZcF hc (Zcf l hl he') q.1
  refine ⟨hq, ?_, ?_⟩
  . unfold ZbT
    cases h <;> simp [Zaa] at h1 h2 <;> linarith
  . unfold Zb6
    cases h <;> simp [Zaa] at h1 h2 <;> linarith
lemma ZhW (l A B : SP) (h : Bool) (q : ℝ × ℝ) (hA : A ≠ []) (hB : B ≠ []) (hr : (A ++ B) ~r l)
    (hAn : ∀ x ∈ A, Zaa h (q, true) x.1 < 0) (hBp : ∀ x ∈ B, 0 < Zaa h (q, true) x.1)
    (hs : 3 <= ∑ c : Bool, ((if 2 <= Zbj (Zaq c (A.getLast hA).2 (B.getLast hB).2 (Zax (Zag l)) (Zag A)) then 1 else 0) +
        (if 2 <= Zbj (Zaq c (B.getLast hB).2 (A.getLast hA).2 (Zax (Zag l)) (Zag B)) then 1 else 0) : ℕ)) :
    (3 : ℝ) <= Zaj (fun _ => 1) l (q, true) + Zaj (fun _ => 1) l (q, false) := by
  have hsv : ∀ (c : Bool) (x : Point), Zaa h (q, c) x = Zaa h (q, true) x := fun _ _ => rfl
  have hsv' : ∀ (c : Bool) (x : Point), Zaa (!h) (q, c) x = - Zaa h (q, true) x := by
    intro c x; cases h <;> simp [Zaa]
  have e1 : ∀ c : Bool, ZaW (cut h (q, c) l) ↔
      2 <= Zbj (Zaq c (A.getLast hA).2 (B.getLast hB).2 (Zax (Zag l)) (Zag A)) := by
    intro c
    have h1 := (ZaF h (q, c) l A B hA hB hr hAn hBp).map Prod.snd
    have h' : Zag (cut h (q, c) l) ~r
        Zaq c (A.getLast hA).2 (B.getLast hB).2 (Zax (Zag l)) (Zag A) := by
      simpa [Zag, Zaq, Function.comp_def] using h1
    unfold ZaW
    rw [(Zat _ _ h').1]
  have e2 : ∀ c : Bool, ZaW (cut (!h) (q, c) l) ↔
      2 <= Zbj (Zaq c (B.getLast hB).2 (A.getLast hA).2 (Zax (Zag l)) (Zag B)) := by
    intro c
    have hr' : B ++ A ~r l := List.isRotated_append.trans hr
    have h1 := (ZaF (!h) (q, c) l B A hB hA hr'
      (fun x hx => by rw [hsv' c]; have := hBp x hx; linarith)
      (fun x hx => by rw [hsv' c]; have := hAn x hx; linarith)).map Prod.snd
    have h' : Zag (cut (!h) (q, c) l) ~r
        Zaq c (B.getLast hB).2 (A.getLast hA).2 (Zax (Zag l)) (Zag B) := by
      simpa [Zag, Zaq, Function.comp_def] using h1
    unfold ZaW
    rw [(Zat _ _ h').1]
  have hs' := (Nat.cast_le (α := ℝ)).mpr hs
  simp only [Fintype.sum_bool, <- e1, <- e2] at hs'
  unfold Zaj
  simp only [Fintype.sum_bool]
  push_cast at hs'
  cases h <;> simp only [Bool.not_true, Bool.not_false] at hs' <;> linarith
def Zgd (ρ s : ℝ) (x u k : Point) : Prop :=
  0 < ρ /\ ρ <= 1 /\ 0 < s /\ Zao u x <= s /\ Zao k x <= s /\ ρ * s ^ 2 <= Zac (Zaf k x) (Zaf u x)
def ZjQ (x u k : Point) (s : ℝ) (a κ : Id) (l : SP) : Prop :=
  a.1 ≠ κ.1 /\ Zam (reg l) <= s /\ ∃ (T R : SP) (i : Id) (σ t μ : ℝ), 1 / 4 < σ /\ σ < 3 / 4 /\ 1 / 4 < t /\ t < 3 / 4 /\ 1 <= μ /\
    (∀ e ∈ T, e.2 = a /\ Za0 u x e.1 <= 0) /\
    ((ZaB x u k 0 t, κ) :: (k, i) :: R ++ (u, a) :: T ++ [(ZaB x u k (0 + μ * (σ - 0)) (t * (1 - μ)), a)]) ~r l
def ZjN (x u k : Point) (s : ℝ) (a κ : Id) (l : SP) : Prop :=
  a.1 ≠ κ.1 /\ Zam (reg l) <= s /\ ∃ (T R : SP) (i φ : Id) (σ t ν τ μ : ℝ), 1 / 4 < σ /\ σ < 3 / 4 /\ 1 / 4 < t /\ t < 3 / 4 /\
    1 / 4 < ν /\ ν < 3 / 4 /\ 1 / 4 < τ /\ τ < 3 / 4 /\ 1 <= μ /\ φ.1 = κ.1 /\ φ ≠ κ /\
    ((ZaB x u k (σ * ν) (t * (1 - ν)), a) :: (ZaB x u k 0 t, κ) :: (k, i) :: R ++ (u, a) :: T ++
      [(ZaB x u k (σ * ν + μ * ((σ + τ * (1 - σ)) - σ * ν)) (t * (1 - ν) * (1 - μ)), φ)]) ~r l
lemma ZcZ (a : Id) (W M : List Id) (hM : ∀ m ∈ M, m = a) : Zbj (W ++ a :: M) = Zbj (a :: W) := by
  rw [(Zat _ _ (List.isRotated_append (l := W) (l' := a :: M))).1]
  exact Zc4 a W M hM
lemma ZfY (a φ : Id) (W M : List Id) (hM : ∀ m ∈ M, m = a) (hc : a.1 ≠ φ.1) (hf : φ ∉ a :: W) :
    Zbj (a :: W ++ a :: M ++ [φ]) = Zbj (a :: W) := by
  have h1 : a :: W ++ a :: M ++ [φ] ~r a :: M ++ (φ :: a :: W) := by
    have := List.isRotated_append (l := a :: W) (l' := a :: M ++ [φ])
    simpa using this
  rw [(Zat _ _ h1).1, Zc4 a _ M hM, Zgv a φ W hc hf]
lemma Zfy (c : Bool) (a b y : Id) (h : ¬ (a.1 = c /\ b.1 = c)) : ZaJ c a b y = y := by
  unfold ZaJ; rw [if_neg]; rintro ⟨h1, h2, -⟩; exact h ⟨h1, h2⟩
lemma ZcK (c : Bool) (a b : Id) (L : SP) (h : ¬ (a.1 = c /\ b.1 = c)) :
    L.map (fun q => (q.1, ZaJ c a b q.2)) = L := by
  have : (fun q : Point × Id => (q.1, ZaJ c a b q.2)) = id := by
    funext q; rw [Zfy c a b _ h]; rfl
  rw [this, List.map_id]
lemma ZhE (x u k : Point) (α β : ℝ) :
    Za0 u x (ZaB x u k α β) = β * Zac (Zaf k x) (Zaf u x) := by
  simp only [Za0, Zac, Zaf, ZaB]; ring
lemma ZiP (x u k : Point) (X K : ℝ) : Zan x k X K = ZaB x u k 0 (X / (X - K)) := by
  refine Prod.ext ?_ ?_
  . simp only [Zan, Zau, Zai, ZaB]; ring
  . simp only [Zan, Zau, Zai, ZaB]; ring
lemma ZiK (x u k : Point) (σ t μ P Y : ℝ) (hμ : 1 <= μ) (hPY : 0 < P - Y) :
    Zan (ZaB x u k (0 + μ * (σ - 0)) (t * (1 - μ))) (ZaB x u k 0 t) ((1 - μ) * Y + μ * P) Y =
      ZaB x u k (σ * (-Y / (P - Y))) (t * (1 - -Y / (P - Y))) := by
  obtain ⟨ν, hν⟩ : ∃ ν, ν = -Y / (P - Y) := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = ν / μ := ⟨_, rfl⟩
  have hμ0 : μ ≠ 0 := by linarith
  have h1 : η * μ = ν := by rw [hη]; field_simp
  have h2 : ν * (P - Y) = -Y := by rw [hν]; field_simp
  have h3 : ((1 - μ) * Y + μ * P) / ((1 - μ) * Y + μ * P - Y) = 1 - η := by
    have h4 : (1 - μ) * Y + μ * P - Y ≠ 0 := by
      have : (1 - μ) * Y + μ * P - Y = μ * (P - Y) := by ring
      rw [this]; exact mul_ne_zero hμ0 hPY.ne'
    rw [div_eq_iff h4]
    linear_combination (P - Y) * h1 + h2
  rw [<- hν]
  refine Prod.ext ?_ ?_
  . simp only [Zan, h3, Zau, Zai, ZaB]
    linear_combination (σ * (u.1 - x.1) - t * (k.1 - x.1)) * h1
  . simp only [Zan, h3, Zau, Zai, ZaB]
    linear_combination (σ * (u.2 - x.2) - t * (k.2 - x.2)) * h1
set_option maxHeartbeats 2000000 in
lemma ZhU : ∃ c : ℝ, 0 < c /\ ∀ (ρ s : ℝ) (x u k : Point) (a κ : Id) (l : SP), Zgd ρ s x u k -> Good l ->
    Zam (reg l) <= s -> Zjc l x u k a κ -> ∃ S : Set Draw, MeasurableSet S /\ c * ρ ^ 2 * s <= marks.real S /\
      ∀ z ∈ S, ZaE l z /\ (gp l z -> ∃ h, ZaW (cut h z l) /\ ZjQ x u k s a κ (cut h z l)) := by
  obtain ⟨c, hc, H⟩ := Zen
  refine ⟨c / 8, by positivity, ?_⟩
  intro ρ s x u k a κ l henv hl hsz hcfg
  obtain ⟨hρ, hρ1, hs, hu, hk, hD⟩ := henv
  obtain ⟨hak, T, R, i, hT, hr0⟩ := hcfg
  have hD0 : 0 < Zac (Zaf k x) (Zaf u x) := lt_of_lt_of_le (by positivity) hD
  have hr : (k, i) :: R ++ (u, a) :: T ++ [(x, κ)] ~r l := by
    refine List.IsRotated.trans ?_ hr0.symm
    exact List.isRotated_append (l := (k, i) :: R ++ (u, a) :: T) (l' := [(x, κ)])
  obtain ⟨S, hSm, hSI, hSv, h, hS⟩ := H ρ s x u k (-1) (-1) (1 / 2)
    {(0, 0), (1, 0), (0, 1), (1 / 4, 0), (3 / 4, 0), (0, 1 / 4), (0, 3 / 4)} hρ hρ1 hs hu hk hD
    (by norm_num) (abs_le.2 ⟨by norm_num, by norm_num⟩) (abs_le.2 ⟨by norm_num, by norm_num⟩) (by
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨abs_le.2 ⟨by norm_num, by norm_num⟩, abs_le.2 ⟨by norm_num, by norm_num⟩, le_abs.2 (by norm_num)⟩)
  have sg : ∀ q ∈ S, ∀ c' : Bool, 0 < Zaa h (q, c') x /\ Zaa h (q, c') u < 0 /\ Zaa h (q, c') k < 0 /\
      0 < 3 * Zaa h (q, c') x + Zaa h (q, c') u /\ Zaa h (q, c') x + 3 * Zaa h (q, c') u < 0 /\
      0 < 3 * Zaa h (q, c') x + Zaa h (q, c') k /\ Zaa h (q, c') x + 3 * Zaa h (q, c') k < 0 := by
    intro q hq c'
    have a1 := hS q hq c' (0, 0) (by simp)
    have a2 := hS q hq c' (1, 0) (by simp)
    have a3 := hS q hq c' (0, 1) (by simp)
    have a4 := hS q hq c' (1 / 4, 0) (by simp)
    have a5 := hS q hq c' (3 / 4, 0) (by simp)
    have a6 := hS q hq c' (0, 1 / 4) (by simp)
    have a7 := hS q hq c' (0, 3 / 4) (by simp)
    simp only [Za8] at a1 a2 a3 a4 a5 a6 a7
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hsub : S ⊆ K_H l := by
    intro q hq
    obtain ⟨b1, -, b3, -⟩ := sg q hq true
    exact Zgp l hl.conv h q (hSI q hq) (k, i) (x, κ) (hr.mem_iff.1 (by simp)) (hr.mem_iff.1 (by simp)) b3 b1
  refine ⟨S ×ˢ {a.1}, hSm.prod (measurableSet_singleton _), ?_, ?_⟩
  . rw [Zfh l hl.conv S hSm hsub]; linarith
  rintro ⟨q, c'⟩ ⟨hq, hc'⟩
  obtain rfl : c' = a.1 := hc'
  have hh : ZaE l (q, a.1) := (Zbl l hl.conv _).2 (hsub hq).2
  refine ⟨hh, fun hg => ⟨h, ?_⟩⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := sg q hq a.1
  obtain ⟨T1, p, v, w, t0, hT1, hv, hw, ht0, ht1, hp, hpz, hcut⟩ := ZgS h (q, a.1) l R T (k, i) (x, κ) u a hT
    hl.conv hr (Zec l _ hg hh h).1 b3 b2 b1
  have hrl : ¬ (a.1 = a.1 /\ κ.1 = a.1) := fun h1 => hak h1.2.symm
  have hch : Zaw a.1 a κ (Zax (Zag l)) = a := by simp [Zaw]
  simp only [hch, ZcK _ _ _ _ hrl, ZiP x u k] at hcut
  obtain ⟨X, hX⟩ : ∃ X, X = Zaa h (q, a.1) x := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = Zaa h (q, a.1) u := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = Zaa h (q, a.1) k := ⟨_, rfl⟩
  rw [<- hX, <- hK] at hcut
  rw [<- hX] at b1 b4 b5 b6 b7
  rw [<- hU] at b2 b4 b5
  rw [<- hK] at b3 b6 b7
  have hXK : 0 < X - K := by linarith
  have hXU : 0 < X - U := by linarith
  have hor : ∀ e ∈ T, Za0 u x e.1 <= 0 := by
    intro e he
    have h1 : [(x, κ), (u, a), e].Sublist ((x, κ) :: (k, i) :: R ++ (u, a) :: T) :=
      (((List.singleton_sublist.2 he).cons_cons (u, a)).trans (List.sublist_append_right ((k, i) :: R) _)).cons_cons (x, κ)
    have h2 := ZaL (h1.map Prod.fst) (ZbY (hr0.map _) ((ZaK l).1 hl.conv).2.2)
    have h3 : 0 < Za0 x u e.1 := by simpa [D_T] using h2
    have h4 : Za0 u x e.1 = - Za0 x u e.1 := by simp only [Za0, Zac, Zaf]; ring
    linarith
  have hou : Za0 u x u = 0 := by simp only [Za0, Zac, Zaf]; ring
  have hox : Za0 u x x = 0 := by simp only [Za0, Zac, Zaf]; ring
  have hv' : Za0 u x v <= 0 := by
    rcases hv with rfl | ⟨e, he, rfl⟩
    . exact hou.le
    . exact hor e he
  have hw' : Za0 u x w <= 0 := by
    rcases hw with rfl | ⟨e, he, rfl⟩
    . exact hox.le
    . exact hor e he
  have hp' : Za0 u x p <= 0 := by
    rw [hp, Zd0]
    have := Yh (sub_nonneg.2 ht1.le) hv'
    have := Yh ht0.le hw'
    linarith
  obtain ⟨α, β, hpe, hβ⟩ := Zgc x u k p hD0 hp'
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = X / (X - U) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = X / (X - K) := ⟨_, rfl⟩
  have hσe : σ * (X - U) = X := by rw [hσ]; field_simp
  have hte : t * (X - K) = X := by rw [ht]; field_simp
  have c1 : 1 / 4 < σ := by rw [hσ, lt_div_iff₀ hXU]; linarith
  have c2 : σ < 3 / 4 := by rw [hσ, div_lt_iff₀ hXU]; linarith
  have c3 : 1 / 4 < t := by rw [ht, lt_div_iff₀ hXK]; linarith
  have c4 : t < 3 / 4 := by rw [ht, div_lt_iff₀ hXK]; linarith
  rw [hpe] at hpz
  obtain ⟨μ, hμ, hα, hβ'⟩ := Zey h (q, a.1) x u k 0 t σ α β (by linarith) hβ
    (by rw [<- hX, <- hU]; intro h1; linarith)
    (by rw [Za8, <- hX, <- hU, <- hK]; linarith) (by rw [Za8, <- hX, <- hU, <- hK]; linarith) hpz
  rw [hpe, hα, hβ', <- ht] at hcut
  have hT1a : ∀ e ∈ T1, e.2 = a /\ Za0 u x e.1 <= 0 := fun e he => ⟨hT e (hT1 e he), hor e (hT1 e he)⟩
  refine ⟨?_, hak, (ZaN l hl.conv _ hg hh h).trans hsz, T1, R, i, σ, t, μ, c1, c2, c3, c4, hμ, hT1a, ?_⟩
  . have e1 := (Zat _ _ (hcut.map Prod.snd)).1
    have e2 := (Zat _ _ (hr0.map Prod.snd)).1
    have e3 := ZcZ a (κ :: i :: Zag R) (Zag T1 ++ [a]) (by
      intro m hm
      rcases List.mem_append.1 hm with hm | hm
      . obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm; exact (hT1a e he).1
      . exact List.mem_singleton.1 hm)
    have e4 := ZcZ a (κ :: i :: Zag R) (Zag T) (by
      intro m hm; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm; exact hT e he)
    have e5 : (2 : ℤ) <= Zbj (Zag l) := hl.ids.2
    unfold ZaW
    simp only [Zag, List.map_append, List.map_cons, List.map_nil, Yl, List.append_assoc] at e1 e2 e3 e4 e5 ⊢
    rw [e1, e3, <- e4, <- e2]; exact e5
  . refine Zez hcut.symm ?_
    simp
set_option maxHeartbeats 2000000 in
lemma ZhO : ∃ c : ℝ, 0 < c /\ ∀ (ρ s : ℝ) (x u k : Point) (a κ : Id) (l : SP), Zgd ρ s x u k -> Good l ->
    ZjQ x u k s a κ l -> ∃ S : Set Draw, MeasurableSet S /\ c * ρ ^ 2 * s <= marks.real S /\
      ∀ z ∈ S, ZaE l z /\ (gp l z -> ∃ h, ZaW (cut h z l) /\ ZjN x u k s a κ (cut h z l)) := by
  obtain ⟨c, hc, H⟩ := Zen
  refine ⟨c / 8, by positivity, ?_⟩
  intro ρ s x u k a κ l henv hl hB
  obtain ⟨hρ, hρ1, hs, hu, hk, hD⟩ := henv
  obtain ⟨hak, hsz, T, R, i, σ, t, μ, s1, s2, t1, t2, hμ, hT, hr⟩ := hB
  have hD0 : 0 < Zac (Zaf k x) (Zaf u x) := lt_of_lt_of_le (by positivity) hD
  obtain ⟨r, hrd⟩ : ∃ r, r = 1 / (1 - σ) := ⟨_, rfl⟩
  obtain ⟨w', hwd⟩ : ∃ w', w' = 1 / t := ⟨_, rfl⟩
  have hr1 : r * (1 - σ) = 1 := by rw [hrd]; field_simp [show (1 - σ) ≠ 0 by linarith]
  have hw1 : w' * t = 1 := by rw [hwd]; field_simp
  have r0 : 0 < r := by rw [hrd]; exact div_pos one_pos (by linarith)
  have r4 : r <= 4 := by rw [hrd, div_le_iff₀ (by linarith)]; linarith
  have w0 : 0 < w' := by rw [hwd]; exact div_pos one_pos (by linarith)
  have w4 : w' <= 4 := by rw [hwd, div_le_iff₀ (by linarith)]; linarith
  have rw4 : r * w' <= 16 := by nlinarith
  have v1 : ∀ τ : ℝ, -2 * r * (σ + τ * (1 - σ)) + -2 * (r * w') * 0 + (1 + 2 * σ * r) = 1 - 2 * τ := by
    intro τ; linear_combination (-2 * τ) * hr1
  have v2 : ∀ τ : ℝ, -2 * r * ((1 - τ) * σ) + -2 * (r * w') * (τ * t) + (1 + 2 * σ * r) = 1 - 2 * τ := by
    intro τ; linear_combination (-2 * τ) * hr1 + (-2 * τ * r) * hw1
  obtain ⟨S, hSm, hSI, hSv, h, hS⟩ := H ρ s x u k (-2 * r) (-2 * (r * w')) (1 + 2 * σ * r)
    {p | ∃ τ : ℝ, (τ = 0 \/ τ = 1 / 4 \/ τ = 3 / 4 \/ τ = 1) /\ (p = (σ + τ * (1 - σ), 0) \/ p = ((1 - τ) * σ, τ * t))}
    hρ hρ1 hs hu hk hD
    (by nlinarith) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by nlinarith⟩) (by
      rintro p ⟨τ, hτ, hp⟩
      have ht01 : 0 <= τ /\ τ <= 1 /\ 1 / 24 <= |1 - 2 * τ| := by
        rcases hτ with rfl | rfl | rfl | rfl <;>
          exact ⟨by norm_num, by norm_num, le_abs.2 (by norm_num)⟩
      obtain ⟨h1, h2, h3⟩ := ht01
      rcases hp with rfl | rfl
      . refine ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, abs_le.2 ⟨by norm_num, by norm_num⟩, ?_⟩
        simp only [v1]; exact h3
      . refine ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, abs_le.2 ⟨by nlinarith, by nlinarith⟩, ?_⟩
        simp only [v2]; exact h3)
  have sg : ∀ q ∈ S, ∀ c' : Bool, ∀ P Y : ℝ, P = Zaa h (q, c') (ZaB x u k σ 0) ->
      Y = Zaa h (q, c') (ZaB x u k 0 t) -> 0 < P /\ Zaa h (q, c') u < 0 /\ Y < 0 /\
      0 < 3 * P + Zaa h (q, c') u /\ P + 3 * Zaa h (q, c') u < 0 /\
      0 < 3 * P + Y /\ P + 3 * Y < 0 := by
    intro q hq c' P Y hP hY
    have w1 : ∀ τ : ℝ, Zaa h (q, c') (ZaB x u k (σ + τ * (1 - σ)) 0) = (1 - τ) * P + τ * Zaa h (q, c') u := by
      intro τ; rw [hP]; simp only [Za8]; ring
    have w2 : ∀ τ : ℝ, Zaa h (q, c') (ZaB x u k ((1 - τ) * σ) (τ * t)) = (1 - τ) * P + τ * Y := by
      intro τ; rw [hP, hY]; simp only [Za8]; ring
    have a1 := hS q hq c' _ ⟨0, by simp, Or.inl rfl⟩
    have a2 := hS q hq c' _ ⟨1, by simp, Or.inl rfl⟩
    have a3 := hS q hq c' _ ⟨1, by simp, Or.inr rfl⟩
    have a4 := hS q hq c' _ ⟨1 / 4, by simp, Or.inl rfl⟩
    have a5 := hS q hq c' _ ⟨3 / 4, by simp, Or.inl rfl⟩
    have a6 := hS q hq c' _ ⟨1 / 4, by simp, Or.inr rfl⟩
    have a7 := hS q hq c' _ ⟨3 / 4, by simp, Or.inr rfl⟩
    simp only [v1, v2, w1, w2] at a1 a2 a3 a4 a5 a6 a7
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have sx : ∀ q ∈ S, ∀ c' : Bool, 0 < Zaa h (q, c') (ZaB x u k (0 + μ * (σ - 0)) (t * (1 - μ))) := by
    intro q hq c'
    obtain ⟨b1, -, b3, -⟩ := sg q hq c' _ _ rfl rfl
    exact ZdM h (q, c') x u k 0 t σ μ hμ b3 b1
  have hsub : S ⊆ K_H l := by
    intro q hq
    obtain ⟨-, b2, -⟩ := sg q hq true _ _ rfl rfl
    exact Zgp l hl.conv h q (hSI q hq) (u, a) _ (hr.mem_iff.1 (by simp))
      (hr.mem_iff.1 (List.mem_append_right _ (List.mem_singleton.2 rfl))) b2 (sx q hq true)
  refine ⟨S ×ˢ {κ.1}, hSm.prod (measurableSet_singleton _), ?_, ?_⟩
  . rw [Zfh l hl.conv S hSm hsub]; linarith
  rintro ⟨q, c'⟩ ⟨hq, hc'⟩
  obtain rfl : c' = κ.1 := hc'
  have hh : ZaE l (q, κ.1) := (Zbl l hl.conv _).2 (hsub hq).2
  refine ⟨hh, fun hg => ⟨h, ?_⟩⟩
  obtain ⟨P, hP⟩ : ∃ P, P = Zaa h (q, κ.1) (ZaB x u k σ 0) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Zaa h (q, κ.1) (ZaB x u k 0 t) := ⟨_, rfl⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := sg q hq κ.1 P Y hP hY
  obtain ⟨T1, p, v, w, t0, hT1, hv, hw, ht0, ht1, hp, hpz, hcut⟩ := ZgS h (q, κ.1) l ((k, i) :: R) T
    (ZaB x u k 0 t, κ) (ZaB x u k (0 + μ * (σ - 0)) (t * (1 - μ)), a) u a (fun e he => (hT e he).1)
    hl.conv hr (Zec l _ hg hh h).1 (by rw [<- hY]; exact b3) b2 (sx q hq κ.1)
  have hrl : ¬ (a.1 = κ.1 /\ a.1 = κ.1) := fun h1 => hak h1.1
  have hch : Zaw κ.1 a a (Zax (Zag l)) = (κ.1, Zax (Zag l)) := by simp [Zaw, hak]
  have hsx' : Zaa h (q, κ.1) (ZaB x u k (0 + μ * (σ - 0)) (t * (1 - μ))) = (1 - μ) * Y + μ * P := by
    rw [hP, hY]; simp only [Za8]; ring
  have hPY : 0 < P - Y := by linarith
  simp only [hch, ZcK _ _ _ _ hrl, hsx', <- hY, ZiK x u k σ t μ P Y hμ hPY] at hcut
  obtain ⟨U, hU⟩ : ∃ U, U = Zaa h (q, κ.1) u := ⟨_, rfl⟩
  rw [<- hU] at b2 b4 b5
  have hPU : 0 < P - U := by linarith
  have hv' : Za0 u x v <= 0 := by
    rcases hv with rfl | ⟨e, he, rfl⟩
    . have : Za0 v x v = 0 := by simp only [Za0, Zac, Zaf]; ring
      exact this.le
    . exact (hT e he).2
  have hw' : Za0 u x w <= 0 := by
    rcases hw with rfl | ⟨e, he, rfl⟩
    . change Za0 u x (ZaB x u k _ _) <= 0
      rw [ZhE]
      exact mul_nonpos_of_nonpos_of_nonneg (Yh (by linarith) (by linarith)) hD0.le
    . exact (hT e he).2
  have hp' : Za0 u x p <= 0 := by
    rw [hp, Zd0]
    have := Yh (sub_nonneg.2 ht1.le) hv'
    have := Yh ht0.le hw'
    linarith
  obtain ⟨α, β, hpe, hβ⟩ := Zgc x u k p hD0 hp'
  obtain ⟨ν, hν⟩ : ∃ ν, ν = -Y / (P - Y) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = P / (P - U) := ⟨_, rfl⟩
  have hνe : ν * (P - Y) = -Y := by rw [hν]; field_simp
  have hτe : τ * (P - U) = P := by rw [hτ]; field_simp
  have c1 : 1 / 4 < ν := by rw [hν, lt_div_iff₀ hPY]; linarith
  have c2 : ν < 3 / 4 := by rw [hν, div_lt_iff₀ hPY]; linarith
  have c3 : 1 / 4 < τ := by rw [hτ, lt_div_iff₀ hPU]; linarith
  have c4 : τ < 3 / 4 := by rw [hτ, div_lt_iff₀ hPU]; linarith
  rw [hpe] at hpz
  obtain ⟨μ', hμ', hα, hβ'⟩ := Zey h (q, κ.1) x u k (σ * ν) (t * (1 - ν)) (σ + τ * (1 - σ)) α β
    (mul_pos (by linarith) (by linarith)) hβ
    (by
      intro h1
      have : P = U := by rw [hP, Za8, h1, hU]; ring
      linarith)
    (by
      have : Zaa h (q, κ.1) (ZaB x u k (σ * ν) (t * (1 - ν))) = ν * P + (1 - ν) * Y := by
        rw [hP, hY]; simp only [Za8]; ring
      rw [this]; linarith)
    (by
      have : Zaa h (q, κ.1) (ZaB x u k (σ + τ * (1 - σ)) 0) = (1 - τ) * P + τ * U := by
        rw [hP, hU]; simp only [Za8]; ring
      rw [this]; linarith) hpz
  rw [hpe, hα, hβ', <- hν] at hcut
  have hfr := Zgg (Zag l)
  have hids : ∀ y, y ∈ κ :: i :: Zag R ++ a :: (Zag T ++ [a]) -> y ∈ Zag l := by
    intro y hy
    refine (hr.map Prod.snd).mem_iff.1 ?_
    simpa [Zag] using hy
  have hφ : ((κ.1, Zax (Zag l)) : Id) ∉ a :: κ :: i :: Zag R := by
    intro h1
    have h2 : ((κ.1, Zax (Zag l)) : Id) ∈ Zag l := by
      apply hids
      simp only [List.mem_cons, List.mem_append, Yl] at h1 ⊢
      tauto
    exact lt_irrefl _ (hfr _ h2)
  refine ⟨?_, hak, (ZaN l hl.conv _ hg hh h).trans hsz, T1, R, i, (κ.1, Zax (Zag l)), σ, t, ν, τ, μ',
    s1, s2, t1, t2, c1, c2, c3, c4, hμ', rfl, ?_, ?_⟩
  . have e1 := (Zat _ _ (hcut.map Prod.snd)).1
    have e2 := (Zat _ _ (hr.map Prod.snd)).1
    have e3 := ZfY a (κ.1, Zax (Zag l)) (κ :: i :: Zag R) (Zag T1) (by
      intro m hm; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm; exact (hT e (hT1 e he)).1) hak hφ
    have e4 := ZcZ a (κ :: i :: Zag R) (Zag T ++ [a]) (by
      intro m hm
      rcases List.mem_append.1 hm with hm | hm
      . obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm; exact (hT e he).1
      . exact List.mem_singleton.1 hm)
    have e5 : (2 : ℤ) <= Zbj (Zag l) := hl.ids.2
    unfold ZaW
    simp only [Zag, List.map_append, List.map_cons, List.map_nil, Yl, List.append_assoc] at e1 e2 e3 e4 e5 ⊢
    rw [e1, e3, <- e4, e2]; exact e5
  . intro h1
    exact hφ (by rw [h1]; simp)
  . refine Zez hcut.symm ?_
    simp
lemma Ziy (a κ φ i : Id) (I M : List Id) (n : ℕ) (hac : a.1 ≠ κ.1) (hφ : φ.1 = κ.1) (hφκ : φ ≠ κ)
    (hn : ∀ y ∈ [a, κ] ++ (i :: I ++ a :: M ++ [φ]), y.2 < n)
    (hadj : ZdQ ([a, κ] ++ (i :: I ++ a :: M ++ [φ]))) (hchi : 2 <= Zbj ([a, κ] ++ (i :: I ++ a :: M ++ [φ]))) :
    3 <= ∑ c : Bool, ((if 2 <= Zbj (Zaq c κ φ n [a, κ]) then 1 else 0) +
        (if 2 <= Zbj (Zaq c φ κ n (i :: I ++ a :: M ++ [φ])) then 1 else 0) : ℕ) := by
  have hβ : i :: I ++ a :: M ++ [φ] ≠ [] := by simp
  have hbl : (i :: I ++ a :: M ++ [φ]).getLast hβ = φ := by simp
  have haφ : a ≠ φ := fun h1 => hac (by rw [h1, hφ])
  have haκ : a ≠ κ := fun h1 => hac (by rw [h1])
  have hna : a.2 < n := hn a (by simp)
  have hnκ : κ.2 < n := hn κ (by simp)
  have hnφ : φ.2 < n := hn φ (by simp)
  have ha' : a ≠ (a.1, n) := fun h1 => by rw [h1] at hna; exact lt_irrefl _ hna
  have hκ' : κ ≠ (a.1, n) := fun h1 => by rw [h1] at hnκ; exact lt_irrefl _ hnκ
  have hφ' : φ ≠ (a.1, n) := fun h1 => by rw [h1] at hnφ; exact lt_irrefl _ hnφ
  have hκa : ¬ κ.1 = a.1 := fun h1 => hac h1.symm
  have hφa : ¬ φ.1 = a.1 := fun h1 => hac (by rw [<- h1, hφ])
  have k1 : Zaq a.1 κ φ n [a, κ] = [φ, a, κ, (a.1, n)] := by
    simp [Zaq, Zaw, ZaJ, hκa, hφa]
  have k2 : Zaq a.1 φ κ n (i :: I ++ a :: M ++ [φ]) = κ :: (i :: I ++ a :: M ++ [φ]) ++ [(a.1, n)] := by
    have : ∀ L : List Id, L.map (ZaJ a.1 φ κ) = L := by
      intro L
      have : ZaJ a.1 φ κ = id := by funext y; exact Zfy _ _ _ _ (fun h1 => hφa h1.1)
      rw [this, List.map_id]
    simp only [Zaq, this, Zaw, hκa, hφa, if_false]
  have m1 : (2 : ℤ) <= Zbj (Zaq a.1 κ φ n [a, κ]) := by
    rw [k1]
    have t1 : tr [φ, a, κ, (a.1, n)] = 4 := by
      simp [tr, hac, hκa, hφa, Ne.symm hφa]
    have t2 : ([φ, a, κ, (a.1, n)] : List Id).toFinset.card = 4 := by
      rw [List.toFinset_card_of_nodup]
      . rfl
      . simp [haφ.symm, hφκ, hφ', haκ, ha', hκ']
    unfold Zbj; rw [t1, t2]; norm_num
  have m2 : (2 : ℤ) <= Zbj (Zaq a.1 φ κ n (i :: I ++ a :: M ++ [φ])) := by
    rw [k2, (Zat _ _ (List.isRotated_append (l := κ :: (i :: I ++ a :: M ++ [φ])) (l' := [(a.1, n)]))).1]
    have h1 := ZgM a (a.1, n) (κ :: (i :: I ++ a :: M ++ [φ])) rfl (by
      intro h1
      exact lt_irrefl n (hn _ (Yg a h1))) (by simp)
    have h2 : (2 : ℤ) <= Zbj (a :: (κ :: (i :: I ++ a :: M ++ [φ]))) := hchi
    simp only [List.singleton_append] at *
    rw [h1]; linarith
  have key := (ZcX [a, κ] (i :: I ++ a :: M ++ [φ]) (by simp) hβ n hn hadj hchi).2.2
  rw [hbl] at key
  exact key ⟨a, by simp, by simp, haκ, haφ⟩ ⟨a.1, m1, m2⟩
lemma Zja (l : SP) (hl : Good l) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (hsub : S ⊆ K_H l)
    (h3 : ∀ q ∈ S, gp l (q, true) -> (3 : ℝ) <= Zaj (fun _ => 1) l (q, true) + Zaj (fun _ => 1) l (q, false)) :
    1 + volume.real S / (2 * Zam (reg l)) <= Top (fun _ => 1) l := by
  have hs := Zas l hl.conv
  have hint := ZaU (f := fun _ => 1) Yb (A := 1) zero_le_one (by simp) l hl
  unfold Top
  rw [ZhB l hl.conv _ hint]
  have hgpae : ∀ᵐ q ∂(volume.restrict (K_H l)), gp l (q, true) := by
    rw [ae_restrict_iff' (ZcY l hl.conv)]
    have hn : ∀ i : Fin (Zah l).1, volume {q : ℝ × ℝ | normalCoord (Zab (Zah l) i) q.1 = q.2} = 0 := by
      intro i
      have hm : MeasurableSet {q : ℝ × ℝ | normalCoord (Zab (Zah l) i) q.1 = q.2} := by
        apply measurableSet_eq_fun
        . unfold normalCoord; fun_prop
        . fun_prop
      rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
      refine Yc (fun θ => ?_)
      refine measure_mono_null (t := {normalCoord (Zab (Zah l) i) θ}) ?_ (measure_singleton _)
      intro t ht
      exact (Set.mem_singleton_iff.mpr (Eq.symm ht))
    have : ∀ᵐ q : ℝ × ℝ, ∀ i : Fin (Zah l).1, normalCoord (Zab (Zah l) i) q.1 ≠ q.2 :=
      ae_all_iff.mpr (fun i => ae_iff.mpr (by simpa using hn i))
    filter_upwards [this] with q hq _ i using hq i
  have hfin : IsFiniteMeasure (volume.restrict (K_H l)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (ZcW l hl.conv).lt_top⟩
  have h2 : ∫ q in K_H l, ((2 : ℝ) + S.indicator (fun _ => (1 : ℝ)) q) <=
      ∫ q in K_H l, (Zaj (fun _ => 1) l (q, true) + Zaj (fun _ => 1) l (q, false)) := by
    refine integral_mono_ae ((integrable_const _).add ((integrable_const _).indicator hS)) ?_ ?_
    . have hmm : ∀ c : Bool, Measurable (fun q : ℝ × ℝ => Zaj (fun _ => 1) l (q, c)) := fun c =>
        (Zbo Yb l).comp (measurable_id.prodMk Yb)
      refine Integrable.of_bound ((hmm true).add (hmm false)).aestronglyMeasurable 4 (Yc (fun q => ?_))
      have hb : ∀ c : Bool, 0 <= Zaj (fun _ => 1) l (q, c) /\ Zaj (fun _ => 1) l (q, c) <= 2 := by
        intro c; unfold Zaj; simp only [Fintype.sum_bool]; split_ifs <;> norm_num
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (hb true).1 (hb false).1)]
      linarith [(hb true).2, (hb false).2]
    . filter_upwards [hgpae, ae_restrict_mem (ZcY l hl.conv)] with q hg hq
      by_cases hqS : q ∈ S
      . rw [Set.indicator_of_mem hqS]
        have := h3 q hqS hg
        linarith
      . rw [Set.indicator_of_notMem hqS]
        have := ZfN l hl q hg ((Zbl l hl.conv (q, true)).mpr hq.2)
        linarith
  have h4 : ∫ q in K_H l, ((2 : ℝ) + S.indicator (fun _ => (1 : ℝ)) q) = 2 * Zam (reg l) + volume.real S := by
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hS), integral_indicator_const _ hS]
    simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, ZhC l hl.conv, mul_one]
    rw [measureReal_restrict_apply hS, Set.inter_eq_left.2 hsub]; ring
  rw [h4] at h2
  have h5 : 1 + volume.real S / (2 * Zam (reg l)) = 4 / Zam (reg l) * (1 / 8 * (2 * Zam (reg l) + volume.real S)) := by
    field_simp; ring
  rw [h5]
  have : 0 <= 4 / Zam (reg l) := by positivity
  gcongr
lemma Zij {α : Type*} {w y k v e : α} {L : List α} (hv : v ∈ L) :
    [y, k, v, e].Sublist (w :: y :: k :: L ++ [e]) :=
  ((((List.singleton_sublist.2 hv).cons_cons k).cons_cons y).cons w).append (List.Sublist.refl [e])
set_option maxHeartbeats 2000000 in
lemma ZhL : ∃ c : ℝ, 0 < c /\ ∀ (ρ s : ℝ) (x u k : Point) (a κ : Id) (l : SP), Zgd ρ s x u k -> Good l ->
    ZjN x u k s a κ l -> 1 + c * ρ ^ 2 <= Top (fun _ => 1) l := by
  obtain ⟨c, hc, H⟩ := Zen
  refine ⟨c / 2, by positivity, ?_⟩
  intro ρ s x u k a κ l henv hl hC
  obtain ⟨hρ, hρ1, hs, hu, hk, hD⟩ := henv
  obtain ⟨hak, hsz, T, R, i, φ, σ, t, ν, τ, μ, s1, s2, t1, t2, n1, n2, m1, m2, hμ, hφ, hφκ, hr⟩ := hC
  obtain ⟨r, hrd⟩ : ∃ r, r = 1 / σ := ⟨_, rfl⟩
  obtain ⟨w', hwd⟩ : ∃ w', w' = 1 / t := ⟨_, rfl⟩
  have hr1 : r * σ = 1 := by rw [hrd]; field_simp
  have hw1 : w' * t = 1 := by rw [hwd]; field_simp
  have r0 : 4 / 3 < r := by rw [hrd, lt_div_iff₀ (by linarith)]; linarith
  have r4 : r < 4 := by rw [hrd, div_lt_iff₀ (by linarith)]; linarith
  have w0 : 4 / 3 < w' := by rw [hwd, lt_div_iff₀ (by linarith)]; linarith
  have w4 : w' < 4 := by rw [hwd, div_lt_iff₀ (by linarith)]; linarith
  have v1 : r * (σ * ν) + w' * (t * (1 - ν)) + -(25 / 24) = -(1 / 24) := by
    linear_combination ν * hr1 + (1 - ν) * hw1
  have v2 : r * 0 + w' * t + -(25 / 24) = -(1 / 24) := by linarith
  have v3 : 1 / 24 <= r * (σ + τ * (1 - σ)) + w' * 0 + -(25 / 24) := by
    have : r * (σ + τ * (1 - σ)) = 1 + τ * (r - 1) := by linear_combination (1 - τ) * hr1
    rw [this]; nlinarith
  have v4 : 1 / 24 <= r * 0 + w' * 1 + -(25 / 24) := by linarith
  obtain ⟨S, hSm, hSI, hSv, h, hS⟩ := H ρ s x u k r w' (-(25 / 24))
    {(σ * ν, t * (1 - ν)), (0, t), (σ + τ * (1 - σ), 0), (0, 1)} hρ hρ1 hs hu hk hD
    (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (by
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl
      . exact ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, abs_le.2 ⟨by nlinarith, by nlinarith⟩,
          le_abs.2 (Or.inr (by simp only [v1]; norm_num))⟩
      . exact ⟨abs_le.2 ⟨by norm_num, by norm_num⟩, abs_le.2 ⟨by linarith, by linarith⟩,
          le_abs.2 (Or.inr (by simp only [v2]; norm_num))⟩
      . exact ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, abs_le.2 ⟨by norm_num, by norm_num⟩, le_abs.2 (Or.inl v3)⟩
      . exact ⟨abs_le.2 ⟨by norm_num, by norm_num⟩, abs_le.2 ⟨by norm_num, by norm_num⟩, le_abs.2 (Or.inl v4)⟩)
  have sg : ∀ q ∈ S, Zaa h (q, true) (ZaB x u k (σ * ν) (t * (1 - ν))) < 0 /\
      Zaa h (q, true) (ZaB x u k 0 t) < 0 /\ 0 < Zaa h (q, true) (ZaB x u k (σ + τ * (1 - σ)) 0) /\
      0 < Zaa h (q, true) k := by
    intro q hq
    have a1 := hS q hq true (σ * ν, t * (1 - ν)) (by simp)
    have a2 := hS q hq true (0, t) (by simp)
    have a3 := hS q hq true (σ + τ * (1 - σ), 0) (by simp)
    have a4 := hS q hq true (0, 1) (by simp)
    simp only [v1] at a1
    simp only [v2] at a2
    dsimp only at a3
    have e4 : Zaa h (q, true) (ZaB x u k 0 1) = Zaa h (q, true) k := by rw [Za8]; ring
    simp only [e4] at a4
    exact ⟨by linarith, by linarith, (pos_iff_pos_of_mul_pos a3).1 (by linarith),
      (pos_iff_pos_of_mul_pos a4).1 (by linarith)⟩
  have hsub : S ⊆ K_H l := by
    intro q hq
    obtain ⟨-, b2, -, b4⟩ := sg q hq
    exact Zgp l hl.conv h q (hSI q hq) (ZaB x u k 0 t, κ) (k, i) (hr.mem_iff.1 (by simp)) (hr.mem_iff.1 (by simp)) b2 b4
  have hsp := Zas l hl.conv
  have hcount := Zja l hl S hSm hsub (by
    intro q hq hg
    obtain ⟨b1, b2, b3, b4⟩ := sg q hq
    have hh : ZaE l (q, true) := (Zbl l hl.conv _).2 (hsub hq).2
    have h0 := (Zec l _ hg hh h).1
    have b5 := ZdM h (q, true) x u k (σ * ν) (t * (1 - ν)) (σ + τ * (1 - σ)) μ hμ b1 b3
    have hDT := ZbY (hr.symm.map Prod.fst) ((ZaK l).1 hl.conv).2.2
    have hmid : ∀ v ∈ R ++ (u, a) :: T, 0 < Zaa h (q, true) v.1 := by
      intro v hv
      rcases lt_or_gt_of_ne (h0 v (hr.mem_iff.1 (by
        simp only [Yl, List.append_assoc, List.mem_cons, List.mem_append] at hv ⊢; tauto))) with h1 | h1
      . refine (Zb8 h (q, true) (ZaL ((Zij (y := (ZaB x u k 0 t, κ)) (k := (k, i))
          (w := (ZaB x u k (σ * ν) (t * (1 - ν)), a))
          (e := (ZaB x u k (σ * ν + μ * ((σ + τ * (1 - σ)) - σ * ν)) (t * (1 - ν) * (1 - μ)), φ)) hv).map Prod.fst) ?_)
          b2 b4 h1 b5).elim
        simpa using hDT
      . exact h1
    have hA : [(ZaB x u k (σ * ν) (t * (1 - ν)), a), (ZaB x u k 0 t, κ)] ≠ [] := by simp
    have hB : (k, i) :: R ++ (u, a) :: T ++
      [(ZaB x u k (σ * ν + μ * ((σ + τ * (1 - σ)) - σ * ν)) (t * (1 - ν) * (1 - μ)), φ)] ≠ [] := by simp
    have hbl : ((k, i) :: R ++ (u, a) :: T ++
      [(ZaB x u k (σ * ν + μ * ((σ + τ * (1 - σ)) - σ * ν)) (t * (1 - ν) * (1 - μ)), φ)]).getLast hB =
      (ZaB x u k (σ * ν + μ * ((σ + τ * (1 - σ)) - σ * ν)) (t * (1 - ν) * (1 - μ)), φ) := by simp
    refine ZhW l _ _ h q hA hB hr ?_ ?_ ?_
    . intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      . exact b1
      . exact b2
    . intro y hy
      rcases List.mem_append.1 hy with hy | hy
      . rcases List.mem_cons.1 hy with rfl | hy
        . exact b4
        . exact hmid y hy
      . rw [List.mem_singleton.1 hy]; exact b5
    . rw [hbl]
      have hids : [a, κ] ++ (i :: Zag R ++ a :: Zag T ++ [φ]) ~r Zag l := by
        have := hr.map Prod.snd
        simpa [Zag] using this
      have key := Ziy a κ φ i (Zag R) (Zag T) (Zax (Zag l)) hak hφ hφκ
        (fun y hy => Zgg _ y (hids.mem_iff.1 hy)) ((Zat _ _ hids).2.1.2 hl.ids.1)
        (by rw [(Zat _ _ hids).1]; exact hl.ids.2)
      have eA : Zag [(ZaB x u k (σ * ν) (t * (1 - ν)), a), (ZaB x u k 0 t, κ)] = [a, κ] := rfl
      have eB : Zag ((k, i) :: R ++ (u, a) :: T ++
          [(ZaB x u k (σ * ν + μ * ((σ + τ * (1 - σ)) - σ * ν)) (t * (1 - ν) * (1 - μ)), φ)]) =
          i :: Zag R ++ a :: Zag T ++ [φ] := by simp [Zag]
      rw [eA, eB]
      exact key)
  refine le_trans ?_ hcount
  have h6 : c / 2 * ρ ^ 2 <= volume.real S / (2 * Zam (reg l)) := by
    rw [le_div_iff₀ (by positivity)]
    have : c * ρ ^ 2 * Zam (reg l) <= c * ρ ^ 2 * s := by gcongr
    linarith
  linarith
lemma ZeW (j : ℕ) (p c s : ℝ) (hp : 0 <= p) (hc : 0 <= c) (l : SP) (hl : Good l) (hsz : Zam (reg l) <= s)
    (S : Set Draw) (hS : MeasurableSet S) (hSv : c * s <= marks.real S)
    (h : ∀ z ∈ S, ZaE l z /\ (gp l z -> ∃ h, ZaW (cut h z l) /\ 1 + p <= (Top^[j] (fun _ => 1)) (cut h z l))) :
    1 + p * (4 * c) <= (Top^[j + 1] (fun _ => 1)) l := by
  have hs := Zas l hl.conv
  have hit := Zcq j
  have hstep := Zhc (Top^[j] (fun _ => 1)) hit.1 (2 ^ j) hit.2.1 l hl p hp S hS h
  rw [Function.iterate_succ_apply' Top j]
  refine le_trans ?_ hstep
  have h5 : 4 * c <= 4 * marks.real S / Zam (reg l) := by
    rw [le_div_iff₀ hs]
    have : c * Zam (reg l) <= c * s := by gcongr
    linarith
  have := Ya h5 hp
  linarith
theorem Zi7 (ρ : ℝ) (hρ : 0 < ρ) : ∃ p : ℝ, 0 < p /\ ∀ (l : SP) (x u k : Point) (a κ : Id), Good l -> Zjc l x u k a κ ->
    ρ * Zam (reg l) ^ 2 <= Zac (Zaf k x) (Zaf u x) -> 1 + p <= (Top^[3] (fun _ => 1)) l := by
  obtain ⟨c2, hc2, h2⟩ := ZhU
  obtain ⟨c3, hc3, h3⟩ := ZhO
  obtain ⟨c4, hc4, h4⟩ := ZhL
  have hm : 0 < min ρ 1 := lt_min hρ one_pos
  refine ⟨c4 * min ρ 1 ^ 2 * (4 * (c3 * min ρ 1 ^ 2)) * (4 * (c2 * min ρ 1 ^ 2)), by positivity, ?_⟩
  intro l x u k a κ hl hcfg hD
  have hs := Zas l hl.conv
  have hc := Zap l hl.conv
  have hcfg' := hcfg
  obtain ⟨-, T, R, i, -, hr⟩ := hcfg'
  have hx : x ∈ reg l := Zcf l hl.conv (e := (x, κ)) (hr.mem_iff.2 (by simp))
  have hu : u ∈ reg l := Zcf l hl.conv (e := (u, a)) (hr.mem_iff.2 (by simp))
  have hk : k ∈ reg l := Zcf l hl.conv (e := (k, i)) (hr.mem_iff.2 (by simp))
  have henv : Zgd (min ρ 1) (Zam (reg l)) x u k := by
    refine ⟨hm, min_le_right _ _, hs, Za9 hc hu hx, Za9 hc hk hx, le_trans ?_ hD⟩
    have := min_le_left ρ 1
    gcongr
  obtain ⟨S, hSm, hSv, hS⟩ := h2 (min ρ 1) (Zam (reg l)) x u k a κ l henv hl le_rfl hcfg
  refine ZeW 2 _ _ (Zam (reg l)) (by positivity) (by positivity) l hl le_rfl S hSm hSv ?_
  intro z hz
  refine ⟨(hS z hz).1, fun hg => ?_⟩
  obtain ⟨h, hkp, hB⟩ := (hS z hz).2 hg
  refine ⟨h, hkp, ?_⟩
  have hl' := ZaO l hl z hg (hS z hz).1 h hkp
  obtain ⟨S', hSm', hSv', hS'⟩ := h3 (min ρ 1) (Zam (reg l)) x u k a κ _ henv hl' hB
  refine ZeW 1 _ _ (Zam (reg l)) (by positivity) (by positivity) _ hl' hB.2.1 S' hSm' hSv' ?_
  intro z' hz'
  refine ⟨(hS' z' hz').1, fun hg' => ?_⟩
  obtain ⟨h', hkp', hC⟩ := (hS' z' hz').2 hg'
  refine ⟨h', hkp', ?_⟩
  have hl'' := ZaO _ hl' z' hg' (hS' z' hz').1 h' hkp'
  exact h4 (min ρ 1) (Zam (reg l)) x u k a κ _ henv hl'' hC
lemma Ziq {α : Type*} {L L' : List α} (h : L = L') : L ~r L' := h ▸ List.IsRotated.refl _
lemma Zjg (l : SP) (hl : Good l) (i : Id) (hi : i ∈ Zag l) : ∃ x ∈ Zaz l i, x ∈ reg l := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hi
  obtain ⟨n, hn⟩ := List.mem_iff_get.mp he
  have hx : e.1 ∈ Zaz l e.2 :=
    ⟨(l.get n, (l.get (Zal _ n)).1), (Zbv l _).mpr ⟨n, rfl⟩, by rw [hn], 0, by simp,
      by rw [hn]; ext <;> simp [Zau, Zai]⟩
  exact ⟨e.1, hx, ZbG hl.conv he⟩
lemma Zh5 (l : SP) (hl : Good l) (M : ℝ) (hM : Vf l <= M) (hM1 : 1 <= M) (c : Bool) :
    (((Zag l).toFinset.filter (fun i => i.1 = c)).card : ℝ) <= M + 1 := by
  rcases Finset.eq_empty_or_nonempty ((Zag l).toFinset.filter (fun i => i.1 = c)) with he | ⟨i, hi⟩
  . rw [he]; simp; linarith
  have hi' := Finset.mem_filter.mp hi
  have hiS : i ∈ Zag l := List.mem_toFinset.mp hi'.1
  have hg0 : ∀ i j : Id, 0 <= (if i ≠ j /\ i.1 = j.1 then
      Real.sqrt (Zam (reg l) / ZbS (Zaz l i) (Zaz l j)) else 0) := by
    intro i j; split_ifs <;> positivity
  have h1 : (∑ j ∈ (Zag l).toFinset, if i ≠ j /\ i.1 = j.1 then
      Real.sqrt (Zam (reg l) / ZbS (Zaz l i) (Zaz l j)) else 0) <= Vf l := by
    unfold Vf
    exact Finset.single_le_sum (f := fun i => ∑ j ∈ (Zag l).toFinset, if i ≠ j /\ i.1 = j.1 then
      Real.sqrt (Zam (reg l) / ZbS (Zaz l i) (Zaz l j)) else 0)
      (fun i _ => Yj (fun j _ => hg0 i j)) hi'.1
  have h2 : (∑ j ∈ ((Zag l).toFinset.filter (fun i => i.1 = c)).erase i, if i ≠ j /\ i.1 = j.1 then
      Real.sqrt (Zam (reg l) / ZbS (Zaz l i) (Zaz l j)) else 0) <=
      (∑ j ∈ (Zag l).toFinset, if i ≠ j /\ i.1 = j.1 then
      Real.sqrt (Zam (reg l) / ZbS (Zaz l i) (Zaz l j)) else 0) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _)) (fun j _ _ => hg0 i j)
  have h3 : (((Zag l).toFinset.filter (fun i => i.1 = c)).erase i).card • (1 : ℝ) <=
      (∑ j ∈ ((Zag l).toFinset.filter (fun i => i.1 = c)).erase i, if i ≠ j /\ i.1 = j.1 then
      Real.sqrt (Zam (reg l) / ZbS (Zaz l i) (Zaz l j)) else 0) := by
    refine Finset.card_nsmul_le_sum _ _ _ (fun j hj => ?_)
    obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
    obtain ⟨hjS, hjc⟩ := Finset.mem_filter.mp hj
    have hc : i.1 = j.1 := by rw [hi'.2, hjc]
    rw [if_pos ⟨Ne.symm hji, hc⟩]
    obtain ⟨x, hx, hxr⟩ := Zjg l hl i hiS
    obtain ⟨y, hy, hyr⟩ := Zjg l hl j (List.mem_toFinset.mp hjS)
    obtain ⟨hp, hle⟩ := Zg2 l hl i j (Ne.symm hji) hc x y hx hy
    rw [Real.one_le_sqrt, one_le_div hp]
    exact hle.trans (Za9 (Zap l hl.conv) hxr hyr)
  rw [Finset.card_erase_of_mem hi, nsmul_eq_mul, mul_one] at h3
  have h4 : 1 <= ((Zag l).toFinset.filter (fun i => i.1 = c)).card := Finset.card_pos.mpr ⟨i, hi⟩
  rw [Nat.cast_sub h4] at h3
  push_cast at h3
  linarith
lemma ZjU (l : SP) (hl : Good l) (M : ℝ) (hM : Vf l <= M) (hM1 : 1 <= M) : (tr (Zag l) : ℝ) <= 4 * M := by
  have h1 := Zh5 l hl M hM hM1 true
  have h2 := Zh5 l hl M hM hM1 false
  have h3 : (Zag l).toFinset.card <= ((Zag l).toFinset.filter (fun i => i.1 = true)).card +
      ((Zag l).toFinset.filter (fun i => i.1 = false)).card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro x hx
    rcases hb : x.1 <;> simp only [Finset.mem_union, Finset.mem_filter] <;> tauto
  have h4 := hl.ids.2
  unfold Zbj at h4
  have h5 : (tr (Zag l) : ℤ) + 4 <= 2 * ((Zag l).toFinset.card : ℤ) := by linarith
  have h6 : (tr (Zag l) : ℝ) + 4 <= 2 * ((Zag l).toFinset.card : ℝ) := by exact_mod_cast h5
  have h7 : ((Zag l).toFinset.card : ℝ) <= ((Zag l).toFinset.filter (fun i => i.1 = true)).card +
      ((Zag l).toFinset.filter (fun i => i.1 = false)).card := by exact_mod_cast h3
  linarith
lemma ZiR (x y z : Point) : Zao x z <= Zao x y + Zao y z := by
  have key : ∀ a b : Point, Zao a b = dist (⟨a.1, a.2⟩ : ℂ) ⟨b.1, b.2⟩ := by
    intro a b
    rw [Complex.dist_eq_re_im]; rfl
  rw [key, key, key]
  exact dist_triangle _ _ _
lemma ZgJ (L K : List Id) : ∀ a : Id, Za1 a L <= Za1 a (L ++ K) := by
  induction L with
  | nil => intro a; simp [Za1]
  | cons b L ih => intro a; simp only [Yl, Za1]; have := ih b; omega
lemma ZiS (δ : ℝ) (w : Point) : ∀ (L : SP) (u0 : Point) (a : Id) (T0 : SP), (∀ e ∈ T0, e.2 = a) ->
    List.IsChain E_R (a :: L.map Prod.snd) ->
    (∀ (X : SP) (u : Point) (b : Id) (T Y : SP), (u0, a) :: (T0 ++ L) = X ++ ((u, b) :: (T ++ Y)) ->
      (∀ e ∈ T, e.2 = b) -> Zao u (ZeZ Y w) <= δ) ->
    Zao u0 w <= δ * (1 + (Za1 a (L.map Prod.snd) : ℝ)) := by
  intro L
  induction L with
  | nil =>
    intro u0 a T0 hT _ H
    have := H [] u0 a T0 [] (by simp) hT
    simpa [Za1, ZeZ] using this
  | cons e L ih =>
    obtain ⟨v, b⟩ := e
    intro u0 a T0 hT hch H
    simp only [List.map_cons] at hch
    have hch' := List.isChain_cons_cons.mp hch
    by_cases hb : b = a
    . subst hb
      have := ih u0 b (T0 ++ [(v, b)]) (by
        intro e he
        rcases List.mem_append.mp he with he | he
        . exact hT e he
        . simp at he; rw [he]) hch'.2 (by
        intro X u b' T Y h1 h2
        exact H X u b' T Y (by rw [<- h1]; simp) h2)
      simpa [Za1] using this
    . have h1 := H [] u0 a T0 ((v, b) :: L) (by simp) hT
      have h2 := ih v b [] (by simp) hch'.2 (by
        intro X u b' T Y h1 h2
        exact H (((u0, a) :: T0) ++ X) u b' T Y (by
          rw [List.append_assoc, <- h1]; simp) h2)
      have hc : a.1 ≠ b.1 := fun h => hb (hch'.1 h).symm
      have h3 := ZiR u0 v w
      simp only [ZeZ] at h1
      simp only [List.map_cons, Za1, if_neg hc]
      push_cast
      nlinarith
lemma Zjx (l : SP) (hl : Good l) (v0 : Point) : ∃ v ∈ l, Zam (reg l) / 32 <= Zao v0 v.1 := by
  by_contra hcon
  push Not at hcon
  have hs := Zas l hl.conv
  set D := Zam (reg l) / 32 with hD
  have hK := Zap l hl.conv
  have hD0 : 0 <= D := by rw [hD]; linarith
  have hc : ∀ v ∈ l, |v.1.1 - v0.1| <= D /\ |v.1.2 - v0.2| <= D := by
    intro v hv
    have h := (hcon v hv).le
    unfold Zao at h
    have h' := (Real.sqrt_le_left hD0).mp h
    constructor <;> apply abs_le_of_sq_le_sq _ hD0 <;> nlinarith [sq_nonneg (v0.1 - v.1.1), sq_nonneg (v0.2 - v.1.2)]
  have hx : ∀ x ∈ reg l, |x.1 - v0.1| <= D /\ |x.2 - v0.2| <= D := by
    intro x hx
    have a1 := ZbB hl.conv hx (fun y => y.1 - v0.1 - D) ⟨1, 0, - v0.1 - D, fun y => by beta_reduce; ring⟩
      (fun v hv => by have := (abs_le.mp (hc v hv).1).2; show v.1.1 - v0.1 - D <= 0; linarith)
    have a2 := ZbB hl.conv hx (fun y => v0.1 - y.1 - D) ⟨-1, 0, v0.1 - D, fun y => by beta_reduce; ring⟩
      (fun v hv => by have := (abs_le.mp (hc v hv).1).1; show v0.1 - v.1.1 - D <= 0; linarith)
    have a3 := ZbB hl.conv hx (fun y => y.2 - v0.2 - D) ⟨0, 1, - v0.2 - D, fun y => by beta_reduce; ring⟩
      (fun v hv => by have := (abs_le.mp (hc v hv).2).2; show v.1.2 - v0.2 - D <= 0; linarith)
    have a4 := ZbB hl.conv hx (fun y => v0.2 - y.2 - D) ⟨0, -1, v0.2 - D, fun y => by beta_reduce; ring⟩
      (fun v hv => by have := (abs_le.mp (hc v hv).2).1; show v0.2 - v.1.2 - D <= 0; linarith)
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  have w1 : wid (reg l) 0 <= 2 * D := Zcr hK (by linarith) (fun p hp q hq => by
    have h1 := abs_le.mp (hx p hp).1
    have h2 := abs_le.mp (hx q hq).1
    simp [normalCoord]; linarith)
  have w2 : wid (reg l) (Real.pi / 2) <= 2 * D := Zcr hK (by linarith) (fun p hp q hq => by
    have h1 := abs_le.mp (hx p hp).2
    have h2 := abs_le.mp (hx q hq).2
    simp [normalCoord]; linarith)
  have := ZfL hK
  linarith
lemma Zjk (l : SP) (hl : Good l) (M : ℝ) (hM : Vf l <= M) (hM1 : 1 <= M) :
    ∃ (u : Point) (a : Id) (T : SP) (w : Point) (i : Id) (R : SP), (∀ e ∈ T, e.2 = a) /\
      l ~r ((u, a) :: T) ++ (w, i) :: R /\ Zam (reg l) / (64 * (1 + 4 * M)) <= Zao u w := by
  have hs := Zas l hl.conv
  have hM0 : 0 < M := by linarith
  have h3 : 3 <= l.length := ((ZaK l).mp hl.conv).1
  obtain ⟨⟨v0, a0⟩, l', hl'⟩ : ∃ e l', l = e :: l' := by
    cases l with
    | nil => simp at h3
    | cons e l' => exact ⟨e, l', rfl⟩
  obtain ⟨v, hv, hd⟩ := Zjx l hl v0
  have hv' : v ∈ l' := by
    rw [hl'] at hv
    rcases List.mem_cons.mp hv with h | h
    . exfalso
      rw [h] at hd
      simp [Zao] at hd
      linarith
    . exact h
  obtain ⟨X, Y, hXY⟩ := List.append_of_mem hv'
  have htr := ZjU l hl M hM hM1
  have hrot : Zag l ~r (l'.map Prod.snd) ++ [a0] := by
    rw [hl']
    have : Zag ((v0, a0) :: l') = [a0] ++ l'.map Prod.snd := by simp [Zag]
    rw [this]
    exact List.isRotated_append
  have htr2 : tr (Zag l) = Za1 a0 (l'.map Prod.snd ++ [a0]) := by
    rw [(Zat _ _ hrot).2.2, Zjr]
  have hadj := (ZhT _ _).mp ((Zat _ _ hrot).2.1.mp hl.ids.1)
  have hle : Za1 a0 (X.map Prod.snd) <= tr (Zag l) := by
    rw [htr2, hXY]
    simp only [List.map_append, List.append_assoc]
    exact ZgJ _ _ _
  have hchain : List.IsChain E_R (a0 :: X.map Prod.snd) := by
    rw [hXY] at hadj
    have : a0 :: (List.map Prod.snd (X ++ v :: Y) ++ [a0]) =
        (a0 :: X.map Prod.snd) ++ (List.map Prod.snd (v :: Y) ++ [a0]) := by simp
    rw [this] at hadj
    exact hadj.left_of_append
  by_contra hcon
  push Not at hcon
  have hp := ZiS (Zam (reg l) / (64 * (1 + 4 * M))) v.1 X v0 a0 [] (by simp) hchain (by
    intro X1 u b T Y1 h1 h2
    have hl2 : l = X1 ++ (((u, b) :: T) ++ (Y1 ++ v :: Y)) := by
      rw [hl', hXY]
      simp only [List.nil_append] at h1
      rw [<- Yl, h1]; simp
    cases Y1 with
    | nil =>
      refine (hcon u b T v.1 v.2 (Y ++ X1) h2 ?_).le
      rw [hl2]
      exact List.isRotated_append.trans (Ziq (by simp))
    | cons y Y2 =>
      refine (hcon u b T y.1 y.2 (Y2 ++ v :: Y ++ X1) h2 ?_).le
      rw [hl2]
      exact List.isRotated_append.trans (Ziq (by simp)))
  have hle' : (Za1 a0 (X.map Prod.snd) : ℝ) <= 4 * M := le_trans (by exact_mod_cast hle) htr
  have h5 : Zam (reg l) / (64 * (1 + 4 * M)) * (1 + (Za1 a0 (X.map Prod.snd) : ℝ)) <= Zam (reg l) / 64 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hle')]
  linarith
lemma Zip (h : Bool) (z : Draw) (L0 : SP) (u : Point) (a : Id) (T : SP) (w : Point) (i : Id) (R : SP)
    (hL0 : L0 = ((u, a) :: T) ++ (w, i) :: R) (hD : D_T (L0.map Prod.fst))
    (h0 : ∀ x ∈ L0, Zaa h z x.1 ≠ 0) (hu : Zaa h z u < 0) (hw : 0 < Zaa h z w) :
    ∃ X' T2 P' N : SP, T = X' ++ T2 /\ R = P' ++ N /\ (∀ x ∈ X', Zaa h z x.1 < 0) /\
      (∀ x ∈ N, Zaa h z x.1 < 0) /\ (∀ x ∈ T2, 0 < Zaa h z x.1) /\ (∀ x ∈ P', 0 < Zaa h z x.1) := by
  subst hL0
  have hpos : ∀ x ∈ (((u, a) :: T) ++ (w, i) :: R), ¬ Zaa h z x.1 < 0 -> 0 < Zaa h z x.1 :=
    fun x hx hn => lt_of_le_of_ne (not_lt.mp hn) (Ne.symm (h0 x hx))
  obtain ⟨X', T2, hT, hX', hT2⟩ := Zbe (fun x : Point × Id => Zaa h z x.1 < 0) T
  obtain ⟨P', N, hR, hP', hN⟩ := Zbe (fun x : Point × Id => 0 < Zaa h z x.1) R
  refine ⟨X', T2, P', N, hT, hR, hX', ?_, ?_, hP'⟩
  . intro x hx
    rcases hN with rfl | ⟨n, N', rfl, hn⟩
    . simp at hx
    have hn' : Zaa h z n.1 < 0 := by
      rcases lt_or_gt_of_ne (h0 n (by rw [hR]; simp)) with h | h
      . exact h
      . exact absurd h hn
    rcases List.mem_cons.mp hx with rfl | hx
    . exact hn'
    by_contra hc
    have hc' := hpos x (by rw [hR]; simp [hx]) hc
    have hs : List.Sublist [u, w, n.1, x.1] ((((u, a) :: T) ++ (w, i) :: R).map Prod.fst) := by
      rw [hR]
      have h1 : List.Sublist [x.1] (N'.map Prod.fst) := List.singleton_sublist.mpr (List.mem_map_of_mem hx)
      have h2 : List.Sublist ([] ++ [n.1, x.1]) (P'.map Prod.fst ++ (n.1 :: N'.map Prod.fst)) :=
        (List.nil_sublist _).append (h1.cons_cons n.1)
      have h3 : List.Sublist ([] ++ [w, n.1, x.1]) (T.map Prod.fst ++ (w :: (P'.map Prod.fst ++ (n.1 :: N'.map Prod.fst)))) :=
        (List.nil_sublist _).append (h2.cons_cons w)
      simpa using h3.cons_cons u
    exact Zb8 h z (ZaL hs hD) hu hw hn' hc'
  . intro x hx
    rcases hT2 with rfl | ⟨y, T', rfl, hy⟩
    . simp at hx
    have hy' := hpos y (by rw [hT]; simp) hy
    rcases List.mem_cons.mp hx with rfl | hx
    . exact hy'
    by_contra hc
    have hc' : Zaa h z x.1 < 0 := by
      rcases lt_or_gt_of_ne (h0 x (by rw [hT]; simp [hx])) with h | h
      . exact h
      . exact absurd h hc
    have hs : List.Sublist [u, y.1, x.1, w] ((((u, a) :: T) ++ (w, i) :: R).map Prod.fst) := by
      rw [hT]
      have h1 : List.Sublist ([x.1] ++ [w]) (T'.map Prod.fst ++ (w :: R.map Prod.fst)) :=
        (List.singleton_sublist.mpr (List.mem_map_of_mem hx)).append ((List.nil_sublist _).cons_cons w)
      have h2 : List.Sublist ([] ++ [y.1, x.1, w]) (X'.map Prod.fst ++ (y.1 :: (T'.map Prod.fst ++ (w :: R.map Prod.fst)))) :=
        (List.nil_sublist _).append (h1.cons_cons y.1)
      simpa using h2.cons_cons u
    exact Zb8 h z (ZaL hs hD) hu hy' hc' hw
lemma Zi9 (c : Bool) (a b : Id) (k : ℕ) (w : List Id) (hw : w ≠ []) (ha : w.getLast hw = a)
    (hk : ∀ x ∈ w, x.2 < k) (hb : b.2 < k) (hab : a.1 ≠ c \/ b.1 ≠ c) :
    Zbj (Zaq (!c) a b k w) <= Zbj (Zaq c a b k w) := by
  obtain ⟨w', hw'⟩ : ∃ w', w = w' ++ [a] := ⟨w.dropLast, by rw [<- ha]; exact (List.dropLast_append_getLast hw).symm⟩
  have haw : a ∈ w := by rw [<- ha]; exact List.getLast_mem hw
  have t1 := Zc7 c a b k w'
  have t2 := Zc7 (!c) a b k w'
  rw [<- hw'] at t1 t2
  have c1 := Zcd c a b k w haw hk hb
  have c2 := Zcd (!c) a b k w haw hk hb
  unfold Zbj
  rcases ea : a.1 <;> rcases eb : b.1 <;> rcases ec : c <;> simp [ea, eb, ec] at t1 t2 c1 c2 hab ⊢ <;>
    (try split_ifs at c1 c2) <;> omega
lemma ZiI (w : List Id) : ∀ x ∈ w, x.2 < Zax w := by
  have key : ∀ (w : List Id), ∀ x ∈ w, x.2 <= (w.map Prod.snd).foldr max 0 := by
    intro w
    induction w with
    | nil => simp
    | cons y w ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      . simp
      . simpa using Or.inr (ih x hx)
  intro x hx
  exact Nat.lt_succ_of_le (key _ x hx)
lemma Zet (h : Bool) (q : ℝ × ℝ) (c : Bool) (l A B : SP) (hA : A ≠ []) (hB : B ≠ []) (hr : (A ++ B) ~r l)
    (hAn : ∀ x ∈ A, Zaa h (q, c) x.1 < 0) (hBp : ∀ x ∈ B, 0 < Zaa h (q, c) x.1)
    (hab : (A.getLast hA).2.1 ≠ c \/ (B.getLast hB).2.1 ≠ c) (hk : ZaW (cut h (q, !c) l)) : ZaW (cut h (q, c) l) := by
  have hA' : Zag A ≠ [] := by simpa [Zag] using hA
  have ha : (Zag A).getLast hA' = (A.getLast hA).2 := by simp [Zag, List.getLast_map]
  have e1 : ∀ c' : Bool, Zag (cut h (q, c') l) ~r
      Zaq c' (A.getLast hA).2 (B.getLast hB).2 (Zax (Zag l)) (Zag A) := by
    intro c'
    have h := (ZaF h (q, c') l A B hA hB hr hAn hBp).map Prod.snd
    simpa [Zag, Zaq, Function.comp_def] using h
  have hmem : ∀ x ∈ A ++ B, x.2.2 < Zax (Zag l) := fun x hx =>
    ZiI _ _ (List.mem_map_of_mem (hr.mem_iff.mp hx))
  unfold ZaW at hk ⊢
  rw [(Zat _ _ (e1 _)).1] at hk ⊢
  refine hk.trans (Zi9 c _ _ _ _ hA' ha (fun x hx => ?_) ?_ hab)
  . obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact hmem e (List.mem_append_left _ he)
  . exact hmem _ (List.mem_append_right _ (List.getLast_mem hB))
lemma Zi8 (l : SP) (hl : Good l) (q : ℝ × ℝ) (c : Bool) (hg : gp l (q, c)) (hh : ZaE l (q, c)) (h : Bool)
    (A B : SP) (hA : A ≠ []) (hB : B ≠ []) (hr : (A ++ B) ~r l)
    (hAn : ∀ x ∈ A, Zaa h (q, c) x.1 < 0) (hBp : ∀ x ∈ B, 0 < Zaa h (q, c) x.1)
    (hab : (A.getLast hA).2.1 ≠ c \/ (B.getLast hB).2.1 ≠ c) : ∃ h', ZaW (cut h' (q, c) l) := by
  by_contra hcon
  push Not at hcon
  have hflip : ∀ x, Zaa (!h) (q, c) x = - Zaa h (q, c) x := by
    intro x; cases h <;> simp [Zaa]
  have k1 : ¬ ZaW (cut h (q, !c) l) := fun hk => hcon h (Zet h q c l A B hA hB hr hAn hBp hab hk)
  have k2 : ¬ ZaW (cut (!h) (q, !c) l) := fun hk => hcon (!h) (Zet (!h) q c l B A hB hA
    (List.isRotated_append.trans hr) (fun x hx => by rw [hflip]; linarith [hBp x hx])
    (fun x hx => by rw [hflip]; linarith [hAn x hx]) hab.symm hk)
  have hcount := ZfN l hl q hg hh
  have z0 : ∀ c' h', ¬ ZaW (cut h' (q, c') l) := by
    intro c' h'
    by_cases e : c' = c
    . rw [e]; exact hcon h'
    . have e2 : c' = !c := by cases c' <;> cases c <;> simp_all
      rw [e2]
      by_cases e3 : h' = h
      . rw [e3]; exact k1
      . have e4 : h' = !h := by cases h' <;> cases h <;> simp_all
        rw [e4]; exact k2
  unfold Zaj at hcount
  simp only [Fintype.sum_bool, if_neg (z0 _ _)] at hcount
  norm_num at hcount
lemma Zhs (c : Bool) (a b : Id) (h : a.1 ≠ c \/ b.1 ≠ c) (L : SP) :
    L.map (fun p => (p.1, ZaJ c a b p.2)) = L := by
  have : (fun p : Point × Id => (p.1, ZaJ c a b p.2)) = id := by
    funext p
    have : ¬ (a.1 = c /\ b.1 = c /\ p.2 = b) := by tauto
    simp [ZaJ, this]
  rw [this, List.map_id]
lemma ZgN (l : SP) (hl : Good l) (h : Bool) (z : Draw) (hg : gp l z) (hh : ZaE l z)
    (u : Point) (a : Id) (T : SP) (w : Point) (i : Id) (R : SP) (hT : ∀ e ∈ T, e.2 = a)
    (hr : l ~r ((u, a) :: T) ++ (w, i) :: R) (hac : a.1 ≠ z.2)
    (hu : Zaa h z u < 0) (hw : 0 < Zaa h z w) :
    (∃ h', ZaW (cut h' z l)) /\
    (∃ (p k : Point) (κ : Id), Zjc (cut h z l) p u k a κ /\ Zaa h z p = 0 /\ Zaa h z k = 0 /\
      0 < Zac (Zaf k p) (Zaf u p) /\ ∀ v ∈ cut h z l, v.1 = p \/ v.1 = k \/ Zaa h z v.1 < 0) /\
    (∃ (p k : Point) (κ : Id), Zjq (cut (!h) z l) p w k a κ /\ Zaa (!h) z p = 0 /\ Zaa (!h) z k = 0 /\
      0 < Zac (Zaf w p) (Zaf k p) /\ ∀ v ∈ cut (!h) z l, v.1 = p \/ v.1 = k \/ Zaa (!h) z v.1 < 0) := by
  have hflip : ∀ x, Zaa (!h) z x = - Zaa h z x := by
    intro x; cases h <;> simp [Zaa]
  have hD : D_T ((((u, a) :: T) ++ (w, i) :: R).map Prod.fst) :=
    ((ZaK _).mp (Za5 hr hl.conv)).2.2
  have h0 := (Zec l z hg hh h).1
  obtain ⟨X', T2, P', N, hTe, hRe, hX', hN, hT2, hP'⟩ := Zip h z _ u a T w i R rfl hD
    (fun x hx => h0 x (hr.mem_iff.mpr hx)) hu hw
  have hA : N ++ (u, a) :: X' ≠ [] := by simp
  have hB : T2 ++ (w, i) :: P' ≠ [] := by simp
  have hrot : ((N ++ (u, a) :: X') ++ (T2 ++ (w, i) :: P')) ~r l := by
    refine List.IsRotated.trans ?_ hr.symm
    rw [hTe, hRe]
    have := List.isRotated_append (l := N) (l' := (u, a) :: X' ++ (T2 ++ (w, i) :: P'))
    simpa using this
  have hAn : ∀ x ∈ N ++ (u, a) :: X', Zaa h z x.1 < 0 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    . exact hN x hx
    . rcases List.mem_cons.mp hx with rfl | hx
      . exact hu
      . exact hX' x hx
  have hBp : ∀ x ∈ T2 ++ (w, i) :: P', 0 < Zaa h z x.1 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    . exact hT2 x hx
    . rcases List.mem_cons.mp hx with rfl | hx
      . exact hw
      . exact hP' x hx
  have hla : ((N ++ (u, a) :: X').getLast hA).2 = a := by
    rw [List.getLast_append_of_ne_nil _ (by simp)]
    have hm := List.getLast_mem (l := (u, a) :: X') (by simp)
    rcases List.mem_cons.mp hm with h | h
    . rw [h]
    . exact hT _ (by rw [hTe]; exact List.mem_append_left _ h)
  have hab : ((N ++ (u, a) :: X').getLast hA).2.1 ≠ z.2 \/ ((T2 ++ (w, i) :: P').getLast hB).2.1 ≠ z.2 :=
    Or.inl (by rw [hla]; exact hac)
  have hrot' : ((T2 ++ (w, i) :: P') ++ (N ++ (u, a) :: X')) ~r l := List.isRotated_append.trans hrot
  have hAn' : ∀ x ∈ T2 ++ (w, i) :: P', Zaa (!h) z x.1 < 0 := fun x hx => by
    rw [hflip]; linarith [hBp x hx]
  have hBp' : ∀ x ∈ N ++ (u, a) :: X', 0 < Zaa (!h) z x.1 := fun x hx => by
    rw [hflip]; linarith [hAn x hx]
  refine ⟨Zi8 l hl z.1 z.2 hg hh h _ _ hA hB hrot hAn hBp hab, ?_, ?_⟩
  . have hc := ZaF h z l _ _ hA hB hrot hAn hBp
    rw [Zhs _ _ _ hab] at hc
    have hq := ZaS h z ((T2 ++ (w, i) :: P').getLast hB).1 ((N ++ (u, a) :: X').head hA).1
      (Or.inr ⟨hBp _ (List.getLast_mem hB), hAn _ (List.head_mem hA)⟩)
    have hp := ZaS h z ((N ++ (u, a) :: X').getLast hA).1 ((T2 ++ (w, i) :: P').head hB).1
      (Or.inl ⟨hAn _ (List.getLast_mem hA), hBp _ (List.head_mem hB)⟩)
    obtain ⟨_, _, _, _, _, hq0⟩ := hq
    obtain ⟨_, _, _, _, _, hp0⟩ := hp
    revert hc hq0 hp0
    generalize Zan ((T2 ++ (w, i) :: P').getLast hB).1 ((N ++ (u, a) :: X').head hA).1
      (Zaa h z ((T2 ++ (w, i) :: P').getLast hB).1) (Zaa h z ((N ++ (u, a) :: X').head hA).1) = q
    generalize Zan ((N ++ (u, a) :: X').getLast hA).1 ((T2 ++ (w, i) :: P').head hB).1
      (Zaa h z ((N ++ (u, a) :: X').getLast hA).1) (Zaa h z ((T2 ++ (w, i) :: P').head hB).1) = p
    generalize hκ : Zaw z.2 ((N ++ (u, a) :: X').getLast hA).2 ((T2 ++ (w, i) :: P').getLast hB).2
      (Zax (Zag l)) = κ
    generalize ((T2 ++ (w, i) :: P').getLast hB).2 = b
    intro hc hq0 hp0
    have hκ1 : κ.1 = z.2 := by rw [<- hκ]; exact Zb2 _ _ _ _
    have hc2 : cut h z l ~r (p, κ) :: (q, b) :: N ++ (u, a) :: X' := by
      refine hc.trans ?_
      exact List.isRotated_append.trans (Ziq (by simp))
    refine ⟨p, q, κ, ⟨by rw [hκ1]; exact hac, X', N, b, fun e he => hT e (by rw [hTe]; exact List.mem_append_left _ he), hc2⟩, hp0, hq0, ?_, ?_⟩
    . have hconv := (ZaK _).mp (Za5 hc2 (Zbh l hl.conv z hg hh h))
      have hs : List.Sublist [p, q, u] (((p, κ) :: (q, b) :: N ++ (u, a) :: X').map Prod.fst) := by
        have h1 : List.Sublist ([] ++ [u]) (N.map Prod.fst ++ (u :: X'.map Prod.fst)) :=
          (List.nil_sublist _).append ((List.nil_sublist _).cons_cons u)
        simpa using (h1.cons_cons q).cons_cons p
      have := ZaL hs hconv.2.2
      simpa [D_T, Za0] using this
    . intro v hv
      have := hc2.mem_iff.mp hv
      simp only [Yl, List.mem_cons] at this
      rcases this with rfl | rfl | hv
      . left; rfl
      . right; left; rfl
      . right; right; exact hAn v hv
  . have hc := ZaF (!h) z l _ _ hB hA hrot' hAn' hBp'
    rw [Zhs _ _ _ hab.symm] at hc
    have hq := ZaS (!h) z ((N ++ (u, a) :: X').getLast hA).1 ((T2 ++ (w, i) :: P').head hB).1
      (Or.inr ⟨hBp' _ (List.getLast_mem hA), hAn' _ (List.head_mem hB)⟩)
    have hp := ZaS (!h) z ((T2 ++ (w, i) :: P').getLast hB).1 ((N ++ (u, a) :: X').head hA).1
      (Or.inl ⟨hAn' _ (List.getLast_mem hB), hBp' _ (List.head_mem hA)⟩)
    obtain ⟨_, _, _, _, _, hq0⟩ := hq
    obtain ⟨_, _, _, _, _, hp0⟩ := hp
    rw [hla] at hc
    revert hc hq0 hp0
    generalize Zan ((T2 ++ (w, i) :: P').getLast hB).1 ((N ++ (u, a) :: X').head hA).1
      (Zaa (!h) z ((T2 ++ (w, i) :: P').getLast hB).1) (Zaa (!h) z ((N ++ (u, a) :: X').head hA).1) = p
    generalize Zan ((N ++ (u, a) :: X').getLast hA).1 ((T2 ++ (w, i) :: P').head hB).1
      (Zaa (!h) z ((N ++ (u, a) :: X').getLast hA).1) (Zaa (!h) z ((T2 ++ (w, i) :: P').head hB).1) = q
    generalize hκ : Zaw z.2 ((T2 ++ (w, i) :: P').getLast hB).2 a (Zax (Zag l)) = κ
    intro hc hq0 hp0
    have hκ1 : κ.1 = z.2 := by rw [<- hκ]; exact Zb2 _ _ _ _
    have hc2 : cut (!h) z l ~r (q, a) :: T2 ++ (w, i) :: P' ++ [(p, κ)] := by simpa using hc
    refine ⟨q, p, κ, ⟨by rw [hκ1]; exact hac, T2, P', i, fun e he => hT e (by rw [hTe]; exact List.mem_append_right _ he), hc2⟩, hq0, hp0, ?_, ?_⟩
    . have hconv := (ZaK _).mp (Za5 hc2 (Zbh l hl.conv z hg hh (!h)))
      have hs : List.Sublist [q, w, p] (((q, a) :: T2 ++ (w, i) :: P' ++ [(p, κ)]).map Prod.fst) := by
        have h1 : List.Sublist ([] ++ [p]) (P'.map Prod.fst ++ [p]) :=
          (List.nil_sublist _).append (List.Sublist.refl _)
        have h2 : List.Sublist ([] ++ [w, p]) (T2.map Prod.fst ++ (w :: (P'.map Prod.fst ++ [p]))) :=
          (List.nil_sublist _).append (h1.cons_cons w)
        simpa using h2.cons_cons q
      have := ZaL hs hconv.2.2
      simpa [D_T, Za0] using this
    . intro v hv
      have := hc2.mem_iff.mp hv
      simp only [Yl, List.mem_cons, List.mem_append, List.mem_singleton, List.append_assoc, List.not_mem_nil, or_false] at this
      rcases this with rfl | hv | rfl | hv | rfl
      . left; rfl
      . right; right; exact hAn' v (by simp [hv])
      . right; right; exact hAn' _ (by simp)
      . right; right; exact hAn' v (by simp [hv])
      . right; left; rfl
lemma Zir (a b : ℝ) : ∃ φ : ℝ, a = Real.sqrt (a ^ 2 + b ^ 2) * Real.cos φ /\ b = Real.sqrt (a ^ 2 + b ^ 2) * Real.sin φ := by
  refine ⟨Complex.arg ⟨a, b⟩, ?_, ?_⟩
  . have h := Complex.norm_mul_cos_arg ⟨a, b⟩
    rw [Complex.norm_eq_sqrt_sq_add_sq] at h
    exact h.symm
  . have h := Complex.norm_mul_sin_arg ⟨a, b⟩
    rw [Complex.norm_eq_sqrt_sq_add_sq] at h
    exact h.symm
lemma Zg5 (A d θ : ℝ) (hd : 0 < d) (h1 : A + d / 4 * Real.cos θ < 0) (h2 : A - d / 4 * Real.cos θ < 0)
    (h3 : A + d / 4 * Real.sin θ < 0) (h4 : A - d / 4 * Real.sin θ < 0) : A <= -(d / 8) := by
  by_contra hcon
  push Not at hcon
  have hcs := Real.sin_sq_add_cos_sq θ
  have a1 : |Real.cos θ| < 1 / 2 := by
    rw [abs_lt]; constructor <;> nlinarith
  have a2 : |Real.sin θ| < 1 / 2 := by
    rw [abs_lt]; constructor <;> nlinarith
  have b1 := abs_lt.mp a1
  have b2 := abs_lt.mp a2
  nlinarith [mul_pos (sub_pos.mpr b1.1) (sub_pos.mpr b1.2), mul_pos (sub_pos.mpr b2.1) (sub_pos.mpr b2.2)]
set_option maxHeartbeats 1000000 in
lemma ZiH : ∃ c : ℝ, 0 < c /\ ∀ (u w : Point) (d : ℝ), 0 < d -> Zao u w = d ->
    ∃ S : Set (ℝ × ℝ), MeasurableSet S /\ (∀ q ∈ S, q.1 ∈ Set.Ico 0 Real.pi) /\ c * d <= volume.real S /\
      ∀ q ∈ S, (normalCoord u q.1 - q.2 <= -(d / 8) /\ d / 8 <= normalCoord w q.1 - q.2) \/
        (normalCoord w q.1 - q.2 <= -(d / 8) /\ d / 8 <= normalCoord u q.1 - q.2) := by
  obtain ⟨c, hc, H⟩ := Zhp
  refine ⟨c / 128, by positivity, ?_⟩
  intro u w d hd hduw
  have hd2 : (w.1 - u.1) ^ 2 + (w.2 - u.2) ^ 2 = d ^ 2 := by
    rw [<- hduw]; unfold Zao
    rw [Real.sq_sqrt (by positivity)]; ring
  obtain ⟨φ, hφ1, hφ2⟩ := Zir (w.1 - u.1) (w.2 - u.2)
  rw [hd2, Real.sqrt_sq hd.le] at hφ1 hφ2
  have hcs := Real.sin_sq_add_cos_sq φ
  have hwu : normalCoord w φ - normalCoord u φ = d := by
    unfold normalCoord
    have : w.1 * Real.cos φ + w.2 * Real.sin φ - (u.1 * Real.cos φ + u.2 * Real.sin φ) =
      (w.1 - u.1) * Real.cos φ + (w.2 - u.2) * Real.sin φ := by ring
    rw [this, hφ1, hφ2]
    linear_combination d * hcs
  set τ := (normalCoord u φ + normalCoord w φ) / 2 with hτ
  have hu0 : normalCoord u φ - τ = -(d / 2) := by rw [hτ]; linarith
  have hw0 : normalCoord w φ - τ = d / 2 := by rw [hτ]; linarith
  obtain ⟨F, hF⟩ : ∃ F : Set Point, ∀ y, y ∈ F ↔ ∃ v : Point, (v = u \/ v = w) /\ ∃ ε : ℝ, (ε = d / 4 \/ ε = -(d / 4)) /\
    (y = (v.1 + ε, v.2) \/ y = (v.1, v.2 + ε)) := ⟨{y | ∃ v : Point, (v = u \/ v = w) /\
      ∃ ε : ℝ, (ε = d / 4 \/ ε = -(d / 4)) /\ (y = (v.1 + ε, v.2) \/ y = (v.1, v.2 + ε))}, fun y => Iff.rfl⟩
  have hc1 := Real.abs_cos_le_one φ
  have hs1 := Real.abs_sin_le_one φ
  rw [abs_le] at hc1 hs1
  have w1 : |w.1 - u.1| <= d := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (w.2 - u.2)]) hd.le
  have w2 : |w.2 - u.2| <= d := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (w.1 - u.1)]) hd.le
  rw [abs_le] at w1 w2
  have nc1 : ∀ (v : Point) (ε θ : ℝ), normalCoord (v.1 + ε, v.2) θ = normalCoord v θ + ε * Real.cos θ := by
    intro v ε θ; unfold normalCoord; ring
  have nc2 : ∀ (v : Point) (ε θ : ℝ), normalCoord (v.1, v.2 + ε) θ = normalCoord v θ + ε * Real.sin θ := by
    intro v ε θ; unfold normalCoord; ring
  have hεc : ∀ ε : ℝ, (ε = d / 4 \/ ε = -(d / 4)) -> ∀ x : ℝ, -1 <= x /\ x <= 1 -> -(d / 4) <= ε * x /\ ε * x <= d / 4 := by
    intro ε hε x hx
    have h1 := mul_nonneg hd.le (sub_nonneg.mpr hx.1)
    have h2 := mul_nonneg hd.le (sub_nonneg.mpr hx.2)
    rcases hε with rfl | rfl <;> constructor <;> linarith
  have hFn : ∀ y ∈ F, (|normalCoord y φ - τ - -(d / 2)| <= d / 4) \/ (|normalCoord y φ - τ - d / 2| <= d / 4) := by
    intro y hyF
    obtain ⟨v, hv, ε, hε, hy⟩ := (hF y).mp hyF
    have e1 := hεc ε hε _ hc1
    have e2 := hεc ε hε _ hs1
    have hn : ∃ t : ℝ, normalCoord y φ = normalCoord v φ + t /\ -(d / 4) <= t /\ t <= d / 4 := by
      rcases hy with hy | hy
      . exact ⟨_, by rw [hy, nc1], e1⟩
      . exact ⟨_, by rw [hy, nc2], e2⟩
    obtain ⟨t, ht, ht1, ht2⟩ := hn
    rcases hv with hv | hv
    . left; rw [ht, hv, abs_le]; constructor <;> linarith
    . right; rw [ht, hv, abs_le]; constructor <;> linarith
  obtain ⟨S, hSm, hS1, hSv, b, hb⟩ := H F u (2 * d) (d / 8) φ τ (by positivity) (by linarith) (by
    intro y hyF
    obtain ⟨v, hv, ε, hε, hy⟩ := (hF y).mp hyF
    have hε2 : ε ^ 2 <= d ^ 2 := by rcases hε with rfl | rfl <;> nlinarith
    have d1 : Zao y v <= d := by
      unfold Zao
      rw [Real.sqrt_le_left hd.le]
      rcases hy with rfl | rfl
      . have : (v.1 + ε - v.1) ^ 2 + (v.2 - v.2) ^ 2 = ε ^ 2 := by ring
        exact this.trans_le hε2
      . have : (v.1 - v.1) ^ 2 + (v.2 + ε - v.2) ^ 2 = ε ^ 2 := by ring
        exact this.trans_le hε2
    have d2 : Zao v u <= d := by
      unfold Zao
      rw [Real.sqrt_le_left hd.le]
      rcases hv with hv | hv
      . rw [hv]; have : (u.1 - u.1) ^ 2 + (u.2 - u.2) ^ 2 = 0 := by ring
        rw [this]; positivity
      . rw [hv]; exact hd2.le
    exact (ZiR y v u).trans (by linarith)) (by
    intro y hyF
    rcases hFn y hyF with h | h
    . have := abs_le.mp h
      rw [abs_of_neg (by linarith)]; linarith
    . have := abs_le.mp h
      rw [abs_of_pos (by linarith)]; linarith)
  refine ⟨S, hSm, hS1, le_trans (le_of_eq ?_) hSv, ?_⟩
  . rw [eq_div_iff (by positivity)]; ring
  intro q hq
  have key : ∀ σ : ℝ, (σ = 1 \/ σ = -1) -> (∀ y ∈ F, 0 < σ * (normalCoord y φ - τ) * (normalCoord y q.1 - q.2)) ->
      σ * (normalCoord u q.1 - q.2) <= -(d / 8) /\ d / 8 <= σ * (normalCoord w q.1 - q.2) := by
    intro σ hσ h
    have hsgu : ∀ y ∈ F, normalCoord y φ - τ < 0 -> σ * (normalCoord y q.1 - q.2) < 0 := by
      intro y hy hn
      have := h y hy
      by_contra hc'
      push Not at hc'
      nlinarith [mul_nonneg hc' (neg_nonneg.mpr hn.le)]
    have hsgw : ∀ y ∈ F, 0 < normalCoord y φ - τ -> 0 < σ * (normalCoord y q.1 - q.2) := by
      intro y hy hn
      have := h y hy
      by_contra hc'
      push Not at hc'
      nlinarith [mul_nonneg (neg_nonneg.mpr hc') hn.le]
    have mem : ∀ v : Point, (v = u \/ v = w) -> ∀ ε : ℝ, (ε = d / 4 \/ ε = -(d / 4)) ->
        ((v.1 + ε, v.2) : Point) ∈ F /\ ((v.1, v.2 + ε) : Point) ∈ F := fun v hv ε hε =>
      ⟨(hF _).mpr ⟨v, hv, ε, hε, Or.inl rfl⟩, (hF _).mpr ⟨v, hv, ε, hε, Or.inr rfl⟩⟩
    constructor
    . have h1 := hsgu _ (mem u (Or.inl rfl) _ (Or.inl rfl)).1 (by rw [nc1]; linarith [(hεc _ (Or.inl rfl) _ hc1).1, (hεc _ (Or.inl rfl) _ hc1).2, (hεc _ (Or.inr rfl) _ hc1).1, (hεc _ (Or.inr rfl) _ hc1).2])
      have h2 := hsgu _ (mem u (Or.inl rfl) _ (Or.inr rfl)).1 (by rw [nc1]; linarith [(hεc _ (Or.inl rfl) _ hc1).1, (hεc _ (Or.inl rfl) _ hc1).2, (hεc _ (Or.inr rfl) _ hc1).1, (hεc _ (Or.inr rfl) _ hc1).2])
      have h3 := hsgu _ (mem u (Or.inl rfl) _ (Or.inl rfl)).2 (by rw [nc2]; linarith [(hεc _ (Or.inl rfl) _ hs1).1, (hεc _ (Or.inl rfl) _ hs1).2, (hεc _ (Or.inr rfl) _ hs1).1, (hεc _ (Or.inr rfl) _ hs1).2])
      have h4 := hsgu _ (mem u (Or.inl rfl) _ (Or.inr rfl)).2 (by rw [nc2]; linarith [(hεc _ (Or.inl rfl) _ hs1).1, (hεc _ (Or.inl rfl) _ hs1).2, (hεc _ (Or.inr rfl) _ hs1).1, (hεc _ (Or.inr rfl) _ hs1).2])
      rw [nc1] at h1 h2
      rw [nc2] at h3 h4
      rcases hσ with rfl | rfl
      . exact Zg5 _ d q.1 hd (by linarith) (by linarith) (by linarith) (by linarith)
      . exact Zg5 _ d q.1 hd (by linarith) (by linarith) (by linarith) (by linarith)
    . have h1 := hsgw _ (mem w (Or.inr rfl) _ (Or.inl rfl)).1 (by rw [nc1]; linarith [(hεc _ (Or.inl rfl) _ hc1).1, (hεc _ (Or.inl rfl) _ hc1).2, (hεc _ (Or.inr rfl) _ hc1).1, (hεc _ (Or.inr rfl) _ hc1).2])
      have h2 := hsgw _ (mem w (Or.inr rfl) _ (Or.inr rfl)).1 (by rw [nc1]; linarith [(hεc _ (Or.inl rfl) _ hc1).1, (hεc _ (Or.inl rfl) _ hc1).2, (hεc _ (Or.inr rfl) _ hc1).1, (hεc _ (Or.inr rfl) _ hc1).2])
      have h3 := hsgw _ (mem w (Or.inr rfl) _ (Or.inl rfl)).2 (by rw [nc2]; linarith [(hεc _ (Or.inl rfl) _ hs1).1, (hεc _ (Or.inl rfl) _ hs1).2, (hεc _ (Or.inr rfl) _ hs1).1, (hεc _ (Or.inr rfl) _ hs1).2])
      have h4 := hsgw _ (mem w (Or.inr rfl) _ (Or.inr rfl)).2 (by rw [nc2]; linarith [(hεc _ (Or.inl rfl) _ hs1).1, (hεc _ (Or.inl rfl) _ hs1).2, (hεc _ (Or.inr rfl) _ hs1).1, (hεc _ (Or.inr rfl) _ hs1).2])
      rw [nc1] at h1 h2
      rw [nc2] at h3 h4
      have := Zg5 (-(σ * (normalCoord w q.1 - q.2))) d q.1 hd (by rcases hσ with rfl | rfl <;> linarith)
        (by rcases hσ with rfl | rfl <;> linarith) (by rcases hσ with rfl | rfl <;> linarith)
        (by rcases hσ with rfl | rfl <;> linarith)
      linarith
  cases b with
  | true =>
    have := key 1 (Or.inl rfl) (fun y hy => by simpa using hb q hq y hy)
    left; constructor <;> linarith [this.1, this.2]
  | false =>
    have := key (-1) (Or.inr rfl) (fun y hy => by simpa using hb q hq y hy)
    right; constructor <;> linarith [this.1, this.2]
lemma Zjm (l : SP) (hl : Good l) (M : ℝ) (hM : Vf l <= M) (hM1 : 1 <= M) (θ t r : ℝ) (u w p q : Point)
    (hr : 0 < r) (hu : u ∈ reg l) (hw : w ∈ reg l) (hsu : normalCoord u θ - t <= -r) (hsw : r <= normalCoord w θ - t)
    (hch : ∀ X ∈ reg l, normalCoord X θ = t -> X ∈ Za6 p q) :
    r / (2 * M ^ 2) <= |(-Real.sin θ * q.1 + Real.cos θ * q.2) - (-Real.sin θ * p.1 + Real.cos θ * p.2)| := by
  set Λ := |(-Real.sin θ * q.1 + Real.cos θ * q.2) - (-Real.sin θ * p.1 + Real.cos θ * p.2)| with hΛ
  have hs := Zas l hl.conv
  have hM0 : 0 < M := by linarith
  have hK := Zap l hl.conv
  have hcs := Real.sin_sq_add_cos_sq θ
  have hE : ∀ X ∈ Za6 p q, ∀ Y ∈ Za6 p q,
      |(-Real.sin θ * X.1 + Real.cos θ * X.2) - (-Real.sin θ * Y.1 + Real.cos θ * Y.2)| <= Λ := by
    rintro X ⟨a, ha, rfl⟩ Y ⟨b, hb, rfl⟩
    have e : (-Real.sin θ * (Zau (Zai (1 - a) p) (Zai a q)).1 + Real.cos θ * (Zau (Zai (1 - a) p) (Zai a q)).2) -
        (-Real.sin θ * (Zau (Zai (1 - b) p) (Zai b q)).1 + Real.cos θ * (Zau (Zai (1 - b) p) (Zai b q)).2) =
        (a - b) * ((-Real.sin θ * q.1 + Real.cos θ * q.2) - (-Real.sin θ * p.1 + Real.cos θ * p.2)) := by
      simp only [Zau, Zai]; ring
    rw [e, abs_mul]
    have : |a - b| <= 1 := by rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    calc |a - b| * Λ <= 1 * Λ := Yd this (abs_nonneg _)
      _ = Λ := one_mul _
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ * (normalCoord w θ - normalCoord u θ) =
      (-Real.sin θ * w.1 + Real.cos θ * w.2) - (-Real.sin θ * u.1 + Real.cos θ * u.2) :=
    ⟨_, div_mul_cancel₀ _ (by linarith)⟩
  let G : Point -> ℝ := fun y => (-Real.sin θ * y.1 + Real.cos θ * y.2) - σ * (normalCoord y θ - t)
  have hGuw : G w = G u := by simp only [G]; linarith
  have hGcomb : ∀ (a : ℝ) (x y : Point), G (Zau (Zai (1 - a) x) (Zai a y)) = (1 - a) * G x + a * G y := by
    intro a x y; simp only [G, normalCoord, Zau, Zai]; ring
  have hHcomb : ∀ (a : ℝ) (x y : Point), normalCoord (Zau (Zai (1 - a) x) (Zai a y)) θ - t =
      (1 - a) * (normalCoord x θ - t) + a * (normalCoord y θ - t) := by
    intro a x y; simp only [normalCoord, Zau, Zai]; ring
  have hGE : ∀ X, normalCoord X θ = t -> G X = -Real.sin θ * X.1 + Real.cos θ * X.2 := by
    intro X hX; simp only [G, hX]; ring
  have hconv : ∀ (a : ℝ) (x y : Point), 0 <= a -> a <= 1 -> x ∈ reg l -> y ∈ reg l ->
      Zau (Zai (1 - a) x) (Zai a y) ∈ reg l := by
    intro a x y h0 h1 hx hy
    have := (ZcN l) hx hy (by linarith : 0 <= 1 - a) h0 (by ring)
    have e : Zau (Zai (1 - a) x) (Zai a y) = (1 - a) • x + a • y := by
      ext <;> simp [Zau, Zai]
    rw [e]; exact this
  have hcross : ∀ x ∈ reg l, ∀ y ∈ reg l, normalCoord x θ - t <= 0 -> r <= normalCoord y θ - t ->
      ∃ a : ℝ, 0 <= a /\ a <= 1 /\ normalCoord (Zau (Zai (1 - a) x) (Zai a y)) θ = t /\
        (1 - a) * Zam (reg l) ≥ r /\ Zau (Zai (1 - a) x) (Zai a y) ∈ reg l := by
    intro x hx y hy h1 h2
    have h3 := Zca hK hy hx θ
    have hpos : 0 < normalCoord y θ - normalCoord x θ := by linarith
    have ha : (-(normalCoord x θ - t) / (normalCoord y θ - normalCoord x θ)) * (normalCoord y θ - normalCoord x θ) =
      -(normalCoord x θ - t) := div_mul_cancel₀ _ hpos.ne'
    set a := -(normalCoord x θ - t) / (normalCoord y θ - normalCoord x θ) with hadef
    have a0 : 0 <= a := div_nonneg (by linarith) hpos.le
    have a1 : a <= 1 := (div_le_one hpos).mpr (by linarith)
    refine ⟨a, a0, a1, ?_, ?_, hconv a x y a0 a1 hx hy⟩
    . have := hHcomb a x y
      linarith
    . have : (1 - a) * (normalCoord y θ - normalCoord x θ) = normalCoord y θ - t := by linarith
      nlinarith [Ya h3 (sub_nonneg.mpr a1)]
  have hcross' : ∀ x ∈ reg l, ∀ y ∈ reg l, 0 <= normalCoord x θ - t -> normalCoord y θ - t <= -r ->
      ∃ a : ℝ, 0 <= a /\ a <= 1 /\ normalCoord (Zau (Zai (1 - a) x) (Zai a y)) θ = t /\
        (1 - a) * Zam (reg l) ≥ r /\ Zau (Zai (1 - a) x) (Zai a y) ∈ reg l := by
    intro x hx y hy h1 h2
    have h3 := Zca hK hx hy θ
    have hpos : 0 < normalCoord x θ - normalCoord y θ := by linarith
    have ha : ((normalCoord x θ - t) / (normalCoord x θ - normalCoord y θ)) * (normalCoord x θ - normalCoord y θ) =
      (normalCoord x θ - t) := div_mul_cancel₀ _ hpos.ne'
    set a := (normalCoord x θ - t) / (normalCoord x θ - normalCoord y θ) with hadef
    have a0 : 0 <= a := div_nonneg (by linarith) hpos.le
    have a1 : a <= 1 := (div_le_one hpos).mpr (by linarith)
    refine ⟨a, a0, a1, ?_, ?_, hconv a x y a0 a1 hx hy⟩
    . have := hHcomb a x y
      linarith
    . have : (1 - a) * (normalCoord x θ - normalCoord y θ) = -(normalCoord y θ - t) := by linarith
      nlinarith [Ya h3 (sub_nonneg.mpr a1)]
  obtain ⟨a0, h00, h01, h02, _, h04⟩ := hcross u hu w hw (by linarith) hsw
  have hY := hch _ h04 h02
  have hYG : G (Zau (Zai (1 - a0) u) (Zai a0 w)) = G u := by
    rw [hGcomb, hGuw]; ring
  have hdev : ∀ x ∈ reg l, |G x - G u| * r <= Λ * Zam (reg l) := by
    intro x hx
    have main : ∀ y, G y = G u -> (∃ a : ℝ, 0 <= a /\ a <= 1 /\ normalCoord (Zau (Zai (1 - a) x) (Zai a y)) θ = t /\
        (1 - a) * Zam (reg l) ≥ r /\ Zau (Zai (1 - a) x) (Zai a y) ∈ reg l) ->
        |G x - G u| * r <= Λ * Zam (reg l) := by
      rintro y hy ⟨a, b0, b1, b2, b3, b4⟩
      have h1 := hE _ (hch _ b4 b2) _ hY
      rw [<- hGE _ b2, <- hGE _ h02, hYG, hGcomb, hy] at h1
      have e : (1 - a) * G x + a * G u - G u = (1 - a) * (G x - G u) := by ring
      rw [e, abs_mul, abs_of_nonneg (by linarith : 0 <= 1 - a)] at h1
      have h5 := abs_nonneg (G x - G u)
      nlinarith [Ya b3 h5, Yd h1 hs.le]
    rcases le_total (normalCoord x θ - t) 0 with h | h
    . exact main w hGuw (hcross x hx w hw h hsw)
    . exact main u rfl (hcross' x hx u hu h hsu)
  have hg : ∀ y, G y = (-Real.sin θ - σ * Real.cos θ) * y.1 + (Real.cos θ - σ * Real.sin θ) * y.2 + σ * t := by
    intro y; simp only [G, normalCoord]; ring
  have hN : (Real.cos θ - σ * Real.sin θ) ^ 2 + (Real.sin θ + σ * Real.cos θ) ^ 2 = 1 + σ ^ 2 := by
    linear_combination (1 + σ ^ 2) * hcs
  set n := Real.sqrt (1 + σ ^ 2) with hn
  have hn1 : 1 <= n := by rw [hn, Real.one_le_sqrt]; nlinarith [sq_nonneg σ]
  have hn2 : n ^ 2 = 1 + σ ^ 2 := Real.sq_sqrt (by positivity)
  have hwid := Zhk l hl M hM ((Real.cos θ - σ * Real.sin θ) / n) ((Real.sin θ + σ * Real.cos θ) / n) (by
    rw [div_pow, div_pow, <- add_div, hN, hn2]; exact div_self (by positivity)) (2 * (Λ * Zam (reg l) / r)) (by
    intro x hx y hy
    have e : (-((Real.sin θ + σ * Real.cos θ) / n) * x.1 + (Real.cos θ - σ * Real.sin θ) / n * x.2) -
        (-((Real.sin θ + σ * Real.cos θ) / n) * y.1 + (Real.cos θ - σ * Real.sin θ) / n * y.2) =
        (G x - G y) / n := by
      rw [hg, hg]; ring
    rw [e, abs_div, abs_of_pos (by linarith : 0 < n)]
    have h1 := (le_div_iff₀ hr).mpr (hdev x hx)
    have h2 := (le_div_iff₀ hr).mpr (hdev y hy)
    have h3 : |G x - G y| <= 2 * (Λ * Zam (reg l) / r) := by
      have : G x - G y = (G x - G u) - (G y - G u) := by ring
      rw [this]
      have p1 := abs_le.mp h1
      have p2 := abs_le.mp h2
      rw [abs_le]
      constructor <;> linarith [p1.1, p1.2, p2.1, p2.2]
    exact (div_le_self (abs_nonneg _) hn1).trans h3)
  rw [div_le_iff₀ (by positivity)]
  have e2 : M ^ 2 * (2 * (Λ * Zam (reg l) / r)) = (Λ * (2 * M ^ 2) / r) * Zam (reg l) := by ring
  rw [e2] at hwid
  have h7 : 1 <= Λ * (2 * M ^ 2) / r := by
    by_contra h
    push Not at h
    linarith [mul_lt_mul_of_pos_right h hs]
  rwa [one_le_div hr] at h7
lemma ZgP (l : SP) (hl : Good l) (M : ℝ) (hM : Vf l <= M) (hM1 : 1 <= M) (z : Draw) (hg : gp l z) (hh : ZaE l z)
    (h : Bool) (r : ℝ) (u w p k v : Point) (hr : 0 < r) (hu : u ∈ reg l) (hw : w ∈ reg l)
    (hsep : (normalCoord u z.1.1 - z.1.2 <= -r /\ r <= normalCoord w z.1.1 - z.1.2) \/
      (normalCoord w z.1.1 - z.1.2 <= -r /\ r <= normalCoord u z.1.1 - z.1.2))
    (hp0 : Zaa h z p = 0) (hk0 : Zaa h z k = 0)
    (hv : ∀ v ∈ cut h z l, v.1 = p \/ v.1 = k \/ Zaa h z v.1 < 0)
    (hvr : r <= |normalCoord v z.1.1 - z.1.2|) :
    r ^ 2 / (2 * M ^ 2) <= |Zac (Zaf k p) (Zaf v p)| := by
  have hz : ∀ x, Zaa h z x = 0 ↔ normalCoord x z.1.1 = z.1.2 := by
    intro x
    unfold Zaa
    cases h <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> intro h <;> linarith
  have hch : ∀ X ∈ reg l, normalCoord X z.1.1 = z.1.2 -> X ∈ Za6 p k := by
    intro X hX hXt
    refine ZgZ h z (Zbh l hl.conv z hg hh h) (fun v hv' => ?_) hp0 hk0 ?_ ((hz X).mpr hXt)
    . rcases hv v hv' with h | h | h
      . right; left; exact h
      . left; exact h
      . right; right; exact h
    . rw [ZbM l hl.conv z hg hh h]
      exact ⟨hX, ((hz X).mpr hXt).le⟩
  have hΛ : r / (2 * M ^ 2) <= |(-Real.sin z.1.1 * k.1 + Real.cos z.1.1 * k.2) -
      (-Real.sin z.1.1 * p.1 + Real.cos z.1.1 * p.2)| := by
    rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
    . exact Zjm l hl M hM hM1 z.1.1 z.1.2 r u w p k hr hu hw h1 h2 hch
    . exact Zjm l hl M hM hM1 z.1.1 z.1.2 r w u p k hr hw hu h1 h2 hch
  have hp1 := (hz p).mp hp0
  have hk1 := (hz k).mp hk0
  unfold normalCoord at hp1 hk1
  have hcs := Real.sin_sq_add_cos_sq z.1.1
  have e : Zac (Zaf k p) (Zaf v p) = -(((-Real.sin z.1.1 * k.1 + Real.cos z.1.1 * k.2) -
      (-Real.sin z.1.1 * p.1 + Real.cos z.1.1 * p.2)) * (normalCoord v z.1.1 - z.1.2)) := by
    have hA : normalCoord v z.1.1 - z.1.2 = (v.1 - p.1) * Real.cos z.1.1 + (v.2 - p.2) * Real.sin z.1.1 := by
      unfold normalCoord; linarith
    have hK : (k.1 - p.1) * Real.cos z.1.1 + (k.2 - p.2) * Real.sin z.1.1 = 0 := by linarith
    rw [hA]
    simp only [Zac, Zaf]
    linear_combination (Real.cos z.1.1 * (v.2 - p.2) - Real.sin z.1.1 * (v.1 - p.1)) * hK -
      ((k.1 - p.1) * (v.2 - p.2) - (k.2 - p.2) * (v.1 - p.1)) * hcs
  rw [e, abs_neg, abs_mul]
  have e2 : r ^ 2 / (2 * M ^ 2) = r / (2 * M ^ 2) * r := by ring
  rw [e2]
  exact mul_le_mul hΛ hvr hr.le (abs_nonneg _)
theorem Zg1 (M : ℝ) : ∃ ρ q : ℝ, 0 < ρ /\ 0 < q /\ ∀ l, Good l -> Vf l <= M ->
    ∃ S : Set Draw, MeasurableSet S /\ q * Zam (reg l) <= marks.real S /\
      ∀ z ∈ S, ZaE l z /\ (gp l z -> ∃ h, ZaW (cut h z l) /\ cfg ρ (cut h z l)) := by
  obtain ⟨c, hc, HL⟩ := ZiH
  obtain ⟨M1, hMM, hM1⟩ : ∃ M1 : ℝ, M <= M1 /\ 1 <= M1 := ⟨max M 1, le_max_left _ _, le_max_right _ _⟩
  have hM0 : 0 < M1 := by linarith
  obtain ⟨δ, hδ, hδ0⟩ : ∃ δ : ℝ, δ = 1 / (64 * (1 + 4 * M1)) /\ 0 < δ := ⟨_, rfl, by positivity⟩
  refine ⟨δ ^ 2 / (128 * M1 ^ 2), c * δ / 8, by positivity, by positivity, ?_⟩
  intro l hl hV
  have hV1 := hV.trans hMM
  obtain ⟨u, a, T, w, i, R, hT, hr, hd⟩ := Zjk l hl M1 hV1 hM1
  have hs := Zas l hl.conv
  have hd' : δ * Zam (reg l) <= Zao u w := by
    rw [hδ]; refine le_trans (le_of_eq ?_) hd; ring
  have hd0 : 0 < Zao u w := lt_of_lt_of_le (by positivity) hd'
  obtain ⟨S, hSm, hS1, hSv, hS⟩ := HL u w _ hd0 rfl
  have hu : u ∈ reg l := ZbG (v := (u, a)) hl.conv (hr.mem_iff.mpr (by simp))
  have hw : w ∈ reg l := ZbG (v := (w, i)) hl.conv (hr.mem_iff.mpr (by simp))
  have hK := Zap l hl.conv
  have hH : ∀ q ∈ S, ZbT l q.1 < q.2 /\ q.2 < Zb6 l q.1 := by
    intro q hq
    have a1 := Zcs hK hu q.1
    have a2 := Zcs hK hw q.1
    have a3 := ZcF hK hu q.1
    have a4 := ZcF hK hw q.1
    unfold ZbT Zb6
    rcases hS q hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  refine ⟨S ×ˢ {(!a.1)}, hSm.prod (measurableSet_singleton _), ?_, ?_⟩
  . rw [Zfh l hl.conv S hSm (fun q hq => by
      show q.1 ∈ Set.Ico 0 Real.pi /\ ZbT l q.1 < q.2 /\ q.2 < Zb6 l q.1
      exact ⟨hS1 q hq, hH q hq⟩)]
    have : c * (δ * Zam (reg l)) <= c * Zao u w := Ya hd' hc.le
    linarith
  rintro ⟨q, c'⟩ ⟨hq, hc'⟩
  have hc'' : c' = !a.1 := hc'
  subst hc''
  have hh : ZaE l (q, !a.1) := (Zbl l hl.conv _).mpr (hH q hq)
  refine ⟨hh, fun hg => ?_⟩
  have hsep := hS q hq
  have hr0 : 0 < Zao u w / 8 := by positivity
  obtain ⟨h, hu', hw'⟩ : ∃ h, Zaa h (q, !a.1) u < 0 /\ 0 < Zaa h (q, !a.1) w := by
    rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
    . exact ⟨false, by simp only [Zaa]; simp; linarith, by simp only [Zaa]; simp; linarith⟩
    . exact ⟨true, by simp only [Zaa]; simp; linarith, by simp only [Zaa]; simp; linarith⟩
  have hur : Zao u w / 8 <= |normalCoord u q.1 - q.2| := by
    rw [le_abs]; rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
    . right; linarith
    . left; linarith
  have hwr : Zao u w / 8 <= |normalCoord w q.1 - q.2| := by
    rw [le_abs]; rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
    . left; linarith
    . right; linarith
  have hbound : ∀ h' : Bool, δ ^ 2 / (128 * M1 ^ 2) * Zam (reg (cut h' (q, !a.1) l)) ^ 2 <=
      (Zao u w / 8) ^ 2 / (2 * M1 ^ 2) := by
    intro h'
    have b1 := ZaN l hl.conv _ hg hh h'
    have b0 := (Zas _ (Zbh l hl.conv _ hg hh h')).le
    have b2 : δ * Zam (reg (cut h' (q, !a.1) l)) <= Zao u w := (Ya b1 hδ0.le).trans hd'
    have b3 : (δ * Zam (reg (cut h' (q, !a.1) l))) ^ 2 <= Zao u w ^ 2 :=
      pow_le_pow_left₀ (by positivity) b2 2
    have e1 : δ ^ 2 / (128 * M1 ^ 2) * Zam (reg (cut h' (q, !a.1) l)) ^ 2 =
      (δ * Zam (reg (cut h' (q, !a.1) l))) ^ 2 / (128 * M1 ^ 2) := by ring
    have e2 : (Zao u w / 8) ^ 2 / (2 * M1 ^ 2) = Zao u w ^ 2 / (128 * M1 ^ 2) := by
      ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right b3 (by positivity)
  obtain ⟨⟨h', hk⟩, ⟨p, k, κ, hcf, hp0, hk0, hx, hv⟩, ⟨p', k', κ', hcf', hp0', hk0', hx', hv'⟩⟩ :=
    ZgN l hl h (q, !a.1) hg hh u a T w i R hT hr (by simp) hu' hw'
  refine ⟨h', hk, ?_⟩
  by_cases e : h' = h
  . subst e
    exact ⟨p, u, k, a, κ, Or.inr ⟨hcf, (hbound h').trans
      (ZgP l hl M1 hV1 hM1 _ hg hh h' _ u w p k u hr0 hu hw hsep hp0 hk0 hv hur |>.trans (le_of_eq (abs_of_pos hx)))⟩⟩
  . have e' : h' = !h := by cases h' <;> cases h <;> simp_all
    subst e'
    have hsw : |Zac (Zaf k' p') (Zaf w p')| = Zac (Zaf w p') (Zaf k' p') := by
      rw [Zee, abs_neg, abs_of_pos hx']
    exact ⟨p', w, k', a, κ', Or.inl ⟨hcf', (hbound (!h)).trans
      ((ZgP l hl M1 hV1 hM1 _ hg hh (!h) _ u w p' k' w hr0 hu hw hsep hp0' hk0' hv' hwr).trans (le_of_eq hsw))⟩⟩
lemma Zib (x u k E : Point) (hD : 0 < Zac (Zaf u x) (Zaf k x)) (hE : Za0 x u E <= 0) :
    ∃ α β : ℝ, E = ZaB x u k α β /\ β <= 0 := by
  have h1 : Za0 x u E = Zac (Zaf u x) (Zaf E x) := by
    simp only [Za0]
  obtain ⟨g, hg⟩ : ∃ g, g = (Zac (Zaf u x) (Zaf k x))⁻¹ := ⟨_, rfl⟩
  have hg0 : 0 <= g := by rw [hg]; exact (inv_pos.2 hD).le
  have hg1 : Zac (Zaf u x) (Zaf k x) * g = 1 := by rw [hg]; exact mul_inv_cancel₀ hD.ne'
  refine ⟨Zac (Zaf E x) (Zaf k x) * g, Zac (Zaf u x) (Zaf E x) * g, ?_,
    mul_nonpos_of_nonpos_of_nonneg (h1 ▸ hE) hg0⟩
  simp only [Zac, Zaf] at hg1
  refine Prod.ext ?_ ?_
  . simp only [ZaB, Zac, Zaf]; linear_combination (-(E.1 - x.1)) * hg1
  . simp only [ZaB, Zac, Zaf]; linear_combination (-(E.2 - x.2)) * hg1
lemma Zjy (x u k : Point) (X K : ℝ) (h : 0 < X - K) : Zan k x K X = ZaB x u k 0 (X / (X - K)) := by
  have e : K / (K - X) = 1 - X / (X - K) := by
    have h1 : X - K ≠ 0 := h.ne'
    have h2 : K - X ≠ 0 := by intro h3; apply h1; linarith
    rw [div_eq_iff h2]
    field_simp; ring
  refine Prod.ext ?_ ?_
  . simp only [Zan, e, Zau, Zai, ZaB]; ring
  . simp only [Zan, e, Zau, Zai, ZaB]; ring
lemma Zif (x u k : Point) (σ t μ : ℝ) :
    Zac (Zaf (ZaB x u k (0 + μ * (σ - 0)) (t * (1 - μ))) (ZaB x u k 0 t)) (Zaf k (ZaB x u k 0 t)) =
      μ * σ * (1 - t) * Zac (Zaf u x) (Zaf k x) := by
  simp only [Zac, Zaf, ZaB]; ring
lemma Zjl {α : Type*} {g v e f : α} {T R : List α} (hv : v ∈ R) :
    [g, v, e, f].Sublist (T ++ (g :: R ++ [e]) ++ [f]) := by
  have h1 : [g, v].Sublist (g :: R) := (List.singleton_sublist.2 hv).cons_cons g
  exact ((h1.append (List.Sublist.refl [e])).trans (List.sublist_append_right T _)).append (List.Sublist.refl [f])
lemma Zi2 {α : Type*} {g y w e f : α} {X Y R : List α} (hw : w ∈ Y) :
    [y, w, g, f].Sublist ((X ++ y :: Y) ++ (g :: R ++ [e]) ++ [f]) := by
  have h1 : [y, w].Sublist (X ++ y :: Y) :=
    ((List.singleton_sublist.2 hw).cons_cons y).trans (List.sublist_append_right X _)
  have h2 : [g].Sublist (g :: R ++ [e]) := (List.nil_sublist (R ++ [e])).cons_cons g
  exact (h1.append h2).append (List.Sublist.refl [f])
lemma Zi0 (h : Bool) (z : Draw) (l T R : SP) (x u k : Point) (a κ i : Id)
    (hT : ∀ e ∈ T, e.2 = a) (hl : Zae (Zah l))
    (hr : T ++ ((u, i) :: R ++ [(k, κ)]) ++ [(x, a)] ~r l)
    (h0 : ∀ y ∈ l, Zaa h z y.1 ≠ 0)
    (hx : 0 < Zaa h z x) (hu : Zaa h z u < 0) (hk : Zaa h z k < 0) :
    ∃ (Y : SP) (p v w : Point) (t : ℝ), (∀ e ∈ Y, e ∈ T) /\
      (v = x \/ ∃ e ∈ T, v = e.1) /\ (w = u \/ ∃ e ∈ T, w = e.1) /\ 0 < t /\ t < 1 /\
      p = Zau (Zai (1 - t) v) (Zai t w) /\ Zaa h z p = 0 /\
      cut h z l ~r (((p, a) :: (Y ++ ((u, i) :: R ++ [(k, κ)]))) ++
          [(Zan k x (Zaa h z k) (Zaa h z x), Zaw z.2 κ a (Zax (Zag l)))]).map
        (fun q => (q.1, ZaJ z.2 κ a q.2)) := by
  have hDT : D_T ((T ++ ((u, i) :: R ++ [(k, κ)]) ++ [(x, a)]).map Prod.fst) :=
    ZbY (hr.symm.map _) ((ZaK l).1 hl).2.2
  have h0' : ∀ y ∈ T ++ ((u, i) :: R ++ [(k, κ)]) ++ [(x, a)], Zaa h z y.1 ≠ 0 :=
    fun y hy => h0 y (hr.mem_iff.1 hy)
  have hR : ∀ v ∈ R, Zaa h z v.1 < 0 := by
    intro v hv
    rcases lt_or_gt_of_ne (h0' v (by simp [hv])) with h1 | h1
    . exact h1
    . exact (Zb8 h z (ZaL ((Zjl (g := (u, i)) (T := T) (e := (k, κ)) (f := (x, a)) hv).map Prod.fst) hDT)
        hu h1 hk hx).elim
  obtain ⟨X, Y, hXY, hX, hY⟩ := Zbe (fun e : Point × Id => 0 < Zaa h z e.1) T
  have hYn : ∀ y ∈ Y, Zaa h z y.1 < 0 := by
    rcases hY with rfl | ⟨y, Y', rfl, hy⟩
    . simp
    . have hy' : Zaa h z y.1 < 0 := lt_of_le_of_ne (not_lt.1 hy) (h0' y (by simp [hXY]))
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      . exact hy'
      . rcases lt_or_gt_of_ne (h0' w (by simp [hXY, hw])) with h1 | h1
        . exact h1
        . subst hXY
          exact (Zb8 h z (ZaL ((Zi2 (g := (u, i)) (R := R) (X := X) (e := (k, κ)) (f := (x, a)) (y := y) hw).map
            Prod.fst) hDT) hy' h1 hu hx).elim
  have hA : Y ++ ((u, i) :: R ++ [(k, κ)]) ≠ [] := by simp
  have hB : (x, a) :: X ≠ [] := by simp
  have hr' : (Y ++ ((u, i) :: R ++ [(k, κ)])) ++ ((x, a) :: X) ~r l := by
    refine List.IsRotated.trans ?_ hr
    have e1 : (Y ++ ((u, i) :: R ++ [(k, κ)])) ++ ((x, a) :: X) = (Y ++ ((u, i) :: R ++ [(k, κ)]) ++ [(x, a)]) ++ X := by simp
    have e2 : T ++ ((u, i) :: R ++ [(k, κ)]) ++ [(x, a)] = X ++ (Y ++ ((u, i) :: R ++ [(k, κ)]) ++ [(x, a)]) := by simp [hXY]
    rw [e1, e2]; exact List.isRotated_append
  have hAn : ∀ y ∈ Y ++ ((u, i) :: R ++ [(k, κ)]), Zaa h z y.1 < 0 := by
    intro y hy
    simp only [Yl, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hy
    rcases hy with hy | rfl | hy | rfl
    . exact hYn y hy
    . exact hu
    . exact hR y hy
    . exact hk
  have hBp : ∀ y ∈ (x, a) :: X, 0 < Zaa h z y.1 := by
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    . exact hx
    . exact hX y hy
  have key := ZaF h z l _ _ hA hB hr' hAn hBp
  have hAl : (Y ++ ((u, i) :: R ++ [(k, κ)])).getLast hA = (k, κ) := by simp
  have hBh : ((x, a) :: X).head hB = (x, a) := rfl
  have hlm := List.getLast_mem hB
  have hBa : (((x, a) :: X).getLast hB).2 = a := by
    rcases List.mem_cons.1 hlm with h1 | h1
    . rw [h1]
    . exact hT _ (by rw [hXY]; exact List.mem_append_left _ h1)
  have hw : ((Y ++ ((u, i) :: R ++ [(k, κ)])).head hA).1 = u \/
      ∃ e ∈ T, ((Y ++ ((u, i) :: R ++ [(k, κ)])).head hA).1 = e.1 := by
    cases Y with
    | nil => exact Or.inl rfl
    | cons y Y' => exact Or.inr ⟨y, by rw [hXY]; simp, rfl⟩
  obtain ⟨t, ht0, ht1, -, htp, htz⟩ := ZaS h z (((x, a) :: X).getLast hB).1
    ((Y ++ ((u, i) :: R ++ [(k, κ)])).head hA).1 (Or.inr ⟨hBp _ hlm, hAn _ (List.head_mem hA)⟩)
  rw [hAl, hBh, hBa] at key
  refine ⟨Y, _, _, _, t, fun e he => by rw [hXY]; exact List.mem_append_right _ he, ?_, hw, ht0, ht1, htp, htz, key⟩
  rcases List.mem_cons.1 hlm with h1 | h1
  . exact Or.inl (by rw [h1])
  . exact Or.inr ⟨_, by rw [hXY]; exact List.mem_append_left _ h1, rfl⟩
set_option maxHeartbeats 2000000 in
theorem Zf8 (ρ : ℝ) (hρ : 0 < ρ) : ∃ q : ℝ, 0 < q /\ ∀ (l : SP) (x u k : Point) (a κ : Id), Good l -> Zjq l x u k a κ ->
    ρ * Zam (reg l) ^ 2 <= Zac (Zaf u x) (Zaf k x) ->
    ∃ S : Set Draw, MeasurableSet S /\ q * Zam (reg l) <= marks.real S /\
      ∀ z ∈ S, ZaE l z /\ (gp l z -> ∃ h, ZaW (cut h z l) /\ ∃ (y x' : Point) (c : Id),
        Zjc (cut h z l) y k x' κ c /\ ρ / 16 * Zam (reg l) ^ 2 <= Zac (Zaf x' y) (Zaf k y)) := by
  obtain ⟨c, hc, H⟩ := Zen
  have hm : 0 < min ρ 1 := lt_min hρ one_pos
  refine ⟨c / 8 * min ρ 1 ^ 2, by positivity, ?_⟩
  intro l x u k a κ hl hcfg hD
  obtain ⟨hak, T, R, i, hT, hr0⟩ := hcfg
  have hs := Zas l hl.conv
  have hcp := Zap l hl.conv
  have hxr : x ∈ reg l := Zcf l hl.conv (e := (x, a)) (hr0.mem_iff.2 (by simp))
  have hur : u ∈ reg l := Zcf l hl.conv (e := (u, i)) (hr0.mem_iff.2 (by simp))
  have hkr : k ∈ reg l := Zcf l hl.conv (e := (k, κ)) (hr0.mem_iff.2 (by simp))
  have hD0 : 0 < Zac (Zaf u x) (Zaf k x) := lt_of_lt_of_le (by positivity) hD
  have hD1 : min ρ 1 * Zam (reg l) ^ 2 <= Zac (Zaf u x) (Zaf k x) := by
    refine le_trans ?_ hD
    have := min_le_left ρ 1
    gcongr
  have hr : T ++ ((u, i) :: R ++ [(k, κ)]) ++ [(x, a)] ~r l := by
    refine List.IsRotated.trans ?_ hr0.symm
    have := List.isRotated_append (l := T ++ ((u, i) :: R ++ [(k, κ)])) (l' := [(x, a)])
    simpa using this
  obtain ⟨S, hSm, hSI, hSv, h, hS⟩ := H (min ρ 1) (Zam (reg l)) x k u (-1) (-1) (1 / 2)
    {(0, 0), (1, 0), (0, 1), (1 / 4, 0), (3 / 4, 0), (0, 1 / 4), (0, 3 / 4)} hm (min_le_right _ _) hs
    (Za9 hcp hkr hxr) (Za9 hcp hur hxr) hD1
    (by norm_num) (abs_le.2 ⟨by norm_num, by norm_num⟩) (abs_le.2 ⟨by norm_num, by norm_num⟩) (by
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨abs_le.2 ⟨by norm_num, by norm_num⟩, abs_le.2 ⟨by norm_num, by norm_num⟩, le_abs.2 (by norm_num)⟩)
  have sg : ∀ q ∈ S, ∀ c' : Bool, 0 < Zaa h (q, c') x /\ Zaa h (q, c') u < 0 /\ Zaa h (q, c') k < 0 /\
      0 < 3 * Zaa h (q, c') x + Zaa h (q, c') u /\ Zaa h (q, c') x + 3 * Zaa h (q, c') u < 0 /\
      0 < 3 * Zaa h (q, c') x + Zaa h (q, c') k /\ Zaa h (q, c') x + 3 * Zaa h (q, c') k < 0 := by
    intro q hq c'
    have a1 := hS q hq c' (0, 0) (by simp)
    have a2 := hS q hq c' (1, 0) (by simp)
    have a3 := hS q hq c' (0, 1) (by simp)
    have a4 := hS q hq c' (1 / 4, 0) (by simp)
    have a5 := hS q hq c' (3 / 4, 0) (by simp)
    have a6 := hS q hq c' (0, 1 / 4) (by simp)
    have a7 := hS q hq c' (0, 3 / 4) (by simp)
    simp only [Za8] at a1 a2 a3 a4 a5 a6 a7
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hsub : S ⊆ K_H l := by
    intro q hq
    obtain ⟨b1, b2, -⟩ := sg q hq true
    exact Zgp l hl.conv h q (hSI q hq) (u, i) (x, a) (hr.mem_iff.1 (by simp)) (hr.mem_iff.1 (by simp)) b2 b1
  refine ⟨S ×ˢ {a.1}, hSm.prod (measurableSet_singleton _), ?_, ?_⟩
  . rw [Zfh l hl.conv S hSm hsub]; linarith
  rintro ⟨q, c'⟩ ⟨hq, hc'⟩
  obtain rfl : c' = a.1 := hc'
  have hh : ZaE l (q, a.1) := (Zbl l hl.conv _).2 (hsub hq).2
  refine ⟨hh, fun hg => ⟨h, ?_⟩⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := sg q hq a.1
  obtain ⟨Y, p, v, w, t0, hY, hv, hw, ht0, ht1, hp, hpz, hcut⟩ := Zi0 h (q, a.1) l T R x u k a κ i hT
    hl.conv hr (Zec l _ hg hh h).1 b1 b2 b3
  obtain ⟨X, hX⟩ : ∃ X, X = Zaa h (q, a.1) x := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = Zaa h (q, a.1) u := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = Zaa h (q, a.1) k := ⟨_, rfl⟩
  rw [<- hX] at b1 b4 b5 b6 b7
  rw [<- hU] at b2 b4 b5
  rw [<- hK] at b3 b6 b7
  have hXK : 0 < X - K := by linarith
  have hXU : 0 < X - U := by linarith
  have hrl : ¬ (κ.1 = a.1 /\ a.1 = a.1) := fun h1 => hak h1.1.symm
  have hch : Zaw a.1 κ a (Zax (Zag l)) = a := by simp [Zaw, Ne.symm hak]
  simp only [hch, ZcK _ _ _ _ hrl, <- hX, <- hK, Zjy x u k X K hXK] at hcut
  have hor : ∀ e ∈ T, Za0 x u e.1 <= 0 := by
    intro e he
    have h1 : [(x, a), e, (u, i)].Sublist ((x, a) :: T ++ (u, i) :: R ++ [(k, κ)]) :=
      (((List.singleton_sublist.2 he).cons_cons (x, a)).append
        ((List.nil_sublist R).cons_cons (u, i))).trans (List.sublist_append_left _ _)
    have h2 := ZaL (h1.map Prod.fst) (ZbY (hr0.map _) ((ZaK l).1 hl.conv).2.2)
    have h3 : 0 < Za0 x e.1 u := by simpa [D_T] using h2
    have h4 : Za0 x u e.1 = - Za0 x e.1 u := by simp only [Za0, Zac, Zaf]; ring
    linarith
  have hox : Za0 x u x = 0 := by simp only [Za0, Zac, Zaf]; ring
  have hou : Za0 x u u = 0 := by simp only [Za0, Zac, Zaf]; ring
  have hv' : Za0 x u v <= 0 := by
    rcases hv with rfl | ⟨e, he, rfl⟩
    . exact hox.le
    . exact hor e he
  have hw' : Za0 x u w <= 0 := by
    rcases hw with rfl | ⟨e, he, rfl⟩
    . exact hou.le
    . exact hor e he
  have hp' : Za0 x u p <= 0 := by
    rw [hp, Zd0]
    have := Yh (sub_nonneg.2 ht1.le) hv'
    have := Yh ht0.le hw'
    linarith
  obtain ⟨α, β, hpe, hβ⟩ := Zib x u k p hD0 hp'
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = X / (X - U) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = X / (X - K) := ⟨_, rfl⟩
  have hσe : σ * (X - U) = X := by rw [hσ]; field_simp
  have hte : t * (X - K) = X := by rw [ht]; field_simp
  have c1 : 1 / 4 < σ := by rw [hσ, lt_div_iff₀ hXU]; linarith
  have c3 : 1 / 4 < t := by rw [ht, lt_div_iff₀ hXK]; linarith
  have c4 : t < 3 / 4 := by rw [ht, div_lt_iff₀ hXK]; linarith
  rw [hpe] at hpz
  obtain ⟨μ, hμ, hα, hβ'⟩ := Zey h (q, a.1) x u k 0 t σ α β (by linarith) hβ
    (by rw [<- hX, <- hU]; intro h1; linarith)
    (by rw [Za8, <- hX, <- hU, <- hK]; linarith) (by rw [Za8, <- hX, <- hU, <- hK]; linarith) hpz
  rw [hpe, hα, hβ', <- ht] at hcut
  refine ⟨?_, ZaB x u k 0 t, ZaB x u k (0 + μ * (σ - 0)) (t * (1 - μ)), a, ⟨Ne.symm hak, [],
    Y ++ (u, i) :: R, a, by simp, ?_⟩, ?_⟩
  . have e1 := (Zat _ _ (hcut.map Prod.snd)).1
    have e2 := (Zat _ _ (hr0.map Prod.snd)).1
    have e3 := ZcZ a (a :: (Zag Y ++ (i :: Zag R ++ [κ]))) [] (by simp)
    have e4 := Zc4 a (i :: Zag R ++ [κ]) (a :: a :: Zag Y) (by
      intro m hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | rfl | hm
      . rfl
      . rfl
      . obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm; exact hT e (hY e he))
    have e4' := Zfb a (a :: Zag Y ++ (i :: Zag R ++ [κ]))
    have e5 := Zc4 a (i :: Zag R ++ [κ]) (Zag T) (by
      intro m hm; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm; exact hT e he)
    have e6 : (2 : ℤ) <= Zbj (Zag l) := hl.ids.2
    unfold ZaW
    simp only [Zag, List.map_append, List.map_cons, List.map_nil, Yl, List.append_assoc,
      List.nil_append] at e1 e2 e3 e4 e4' e5 e6 ⊢
    rw [e1, e3, <- e4', e4, <- e5, <- e2]; exact e6
  . refine hcut.trans ?_
    have := List.isRotated_append (l := (ZaB x u k (0 + μ * (σ - 0)) (t * (1 - μ)), a) :: (Y ++ ((u, i) :: R ++ [(k, κ)])))
      (l' := [(ZaB x u k 0 t, a)])
    refine this.trans (Zez (List.IsRotated.refl _) ?_)
    simp
  . rw [Zif]
    have g1 : 1 / 4 <= μ * σ := by nlinarith
    have g2 : 1 / 4 * (1 / 4) <= μ * σ * (1 - t) := mul_le_mul g1 (by linarith) (by norm_num) (by linarith)
    have g3 : 1 / 4 * (1 / 4) * Zac (Zaf u x) (Zaf k x) <= μ * σ * (1 - t) * Zac (Zaf u x) (Zaf k x) :=
      Yd g2 hD0.le
    linarith
lemma Zic (ρ : ℝ) (hρ : 0 < ρ) : ∃ p : ℝ, 0 < p /\ ∀ (l : SP) (x u k : Point) (a κ : Id), Good l -> Zjq l x u k a κ ->
    ρ * Zam (reg l) ^ 2 <= Zac (Zaf u x) (Zaf k x) -> 1 + p <= (Top^[4] (fun _ => 1)) l := by
  obtain ⟨q, hq, h1⟩ := Zf8 ρ hρ
  obtain ⟨p, hp, h2⟩ := Zi7 (ρ / 16) (by positivity)
  refine ⟨p * (4 * q), by positivity, ?_⟩
  intro l x u k a κ hl hc hr
  obtain ⟨S, hSm, hSq, hS⟩ := h1 l x u k a κ hl hc hr
  have hs := Zas l hl.conv
  have hit := Zcq 3
  have hstep := Zhc (Top^[3] (fun _ => 1)) hit.1 (2 ^ 3) hit.2.1 l hl p hp.le S hSm (by
    intro z hz
    refine ⟨(hS z hz).1, fun hg => ?_⟩
    obtain ⟨h, hk, y, x', c, hcf, hcr⟩ := (hS z hz).2 hg
    have hG := ZaO l hl z hg (hS z hz).1 h hk
    refine ⟨h, hk, h2 _ y k x' κ c hG hcf (le_trans ?_ hcr)⟩
    have h5 := ZaN l hl.conv z hg (hS z hz).1 h
    have h6 := Zas _ hG.conv
    gcongr)
  rw [Function.iterate_succ_apply' Top 3]
  refine le_trans ?_ hstep
  have h5 : 4 * q <= 4 * marks.real S / Zam (reg l) := by
    rw [le_div_iff₀ hs]; linarith
  linarith [Ya h5 hp.le]
theorem ZjR (M : ℝ) : ∃ k : ℕ, ∃ p : ℝ, 0 < p /\ ∀ l, Good l -> Vf l <= M -> 1 + p <= (Top^[k] (fun _ => 1)) l := by
  obtain ⟨ρ, q, hρ, hq, hfirst⟩ := Zg1 M
  obtain ⟨p1, hp1, h1⟩ := Zic ρ hρ
  obtain ⟨p2, hp2, h2⟩ := Zi7 ρ hρ
  refine ⟨5, min p1 p2 * (4 * q), by positivity, ?_⟩
  intro l hl hV
  obtain ⟨S, hSm, hSq, hS⟩ := hfirst l hl hV
  have hs := Zas l hl.conv
  have hit := Zcq 4
  have hm : 0 < min p1 p2 := lt_min hp1 hp2
  have hstep := Zhc (Top^[4] (fun _ => 1)) hit.1 (2 ^ 4) hit.2.1 l hl (min p1 p2) hm.le S hSm (by
    intro z hz
    refine ⟨(hS z hz).1, fun hg => ?_⟩
    obtain ⟨h, hk, x, u, k, a, κ, hc⟩ := (hS z hz).2 hg
    have hG := ZaO l hl z hg (hS z hz).1 h hk
    refine ⟨h, hk, ?_⟩
    rcases hc with ⟨hc, hr⟩ | ⟨hc, hr⟩
    . linarith [h1 _ x u k a κ hG hc hr, min_le_left p1 p2]
    . linarith [h2 _ x u k a κ hG hc hr, min_le_right p1 p2, (Zcq 3).2.2 _ hG])
  rw [Function.iterate_succ_apply' Top 4]
  refine le_trans ?_ hstep
  have h5 : 4 * q <= 4 * marks.real S / Zam (reg l) := by
    rw [le_div_iff₀ hs]; linarith
  linarith [Ya h5 hm.le]
lemma Zjs (x y : Point) (θ : ℝ) : |normalCoord x θ - normalCoord y θ| <= Zao x y := by
  unfold normalCoord Zao
  apply Real.abs_le_sqrt
  have h := Real.sin_sq_add_cos_sq θ
  have key : ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) -
      (x.1 * Real.cos θ + x.2 * Real.sin θ - (y.1 * Real.cos θ + y.2 * Real.sin θ)) ^ 2 =
      ((x.1 - y.1) * Real.sin θ - (x.2 - y.2) * Real.cos θ) ^ 2 := by
    linear_combination (-((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2)) * h
  nlinarith [sq_nonneg ((x.1 - y.1) * Real.sin θ - (x.2 - y.2) * Real.cos θ)]
lemma Zil (a b r : ℝ) (hρ : 0 < Real.sqrt (a ^ 2 + b ^ 2)) :
    volume {θ : ℝ | θ ∈ Set.Ico 0 Real.pi /\ |a * Real.cos θ + b * Real.sin θ| <= r} <=
      ENNReal.ofReal (4 * Real.pi * r / Real.sqrt (a ^ 2 + b ^ 2)) := by
  obtain ⟨φ, hφ1, hφ2, hφa, hφb⟩ : ∃ φ : ℝ, -Real.pi < φ /\ φ <= Real.pi /\
      a = Real.sqrt (a ^ 2 + b ^ 2) * Real.cos φ /\ b = Real.sqrt (a ^ 2 + b ^ 2) * Real.sin φ := by
    refine ⟨Complex.arg ⟨a, b⟩, Complex.neg_pi_lt_arg _, Complex.arg_le_pi _, ?_, ?_⟩
    . have h := Complex.norm_mul_cos_arg ⟨a, b⟩
      rw [Complex.norm_eq_sqrt_sq_add_sq] at h
      exact h.symm
    . have h := Complex.norm_mul_sin_arg ⟨a, b⟩
      rw [Complex.norm_eq_sqrt_sq_add_sq] at h
      exact h.symm
  generalize Real.sqrt (a ^ 2 + b ^ 2) = ρ at *
  have hpi := Real.pi_pos
  have hsub : {θ : ℝ | θ ∈ Set.Ico 0 Real.pi /\ |a * Real.cos θ + b * Real.sin θ| <= r} ⊆
      ⋃ k ∈ Finset.Icc (-1 : ℤ) 2,
        Metric.closedBall (φ - Real.pi / 2 + k * Real.pi) (Real.pi / 2 * (r / ρ)) := by
    rintro θ ⟨⟨h0, h1⟩, h2⟩
    obtain ⟨k, hk⟩ : ∃ k : ℤ, |(θ - φ + Real.pi / 2) / Real.pi - k| <= 1 / 2 :=
      ⟨round ((θ - φ + Real.pi / 2) / Real.pi), abs_sub_round _⟩
    have hk' : |θ - φ + Real.pi / 2 - k * Real.pi| <= Real.pi / 2 := by
      have e : θ - φ + Real.pi / 2 - k * Real.pi =
          ((θ - φ + Real.pi / 2) / Real.pi - k) * Real.pi := by
        field_simp
      rw [e, abs_mul, abs_of_pos hpi]
      nlinarith
    have hsin : a * Real.cos θ + b * Real.sin θ = ρ * Real.sin (θ - φ + Real.pi / 2) := by
      rw [Real.sin_add_pi_div_two, Real.cos_sub]
      rw [hφa, hφb]
      ring
    have hs2 : |Real.sin (θ - φ + Real.pi / 2 - k * Real.pi)| =
        |Real.sin (θ - φ + Real.pi / 2)| := by
      rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow]
      simp
    have h3 := Real.mul_abs_le_abs_sin hk'
    rw [hsin, abs_mul, abs_of_pos hρ] at h2
    rw [hs2] at h3
    have h4 : |Real.sin (θ - φ + Real.pi / 2)| <= r / ρ := by
      rw [le_div_iff₀ hρ]; linarith
    have h5 : |θ - φ + Real.pi / 2 - k * Real.pi| <= Real.pi / 2 * (r / ρ) := by
      have h6 := h3.trans h4
      have h7 := Ya h6 (by positivity : 0 <= Real.pi / 2)
      have e : Real.pi / 2 * (2 / Real.pi * |θ - φ + Real.pi / 2 - k * Real.pi|) =
          |θ - φ + Real.pi / 2 - k * Real.pi| := by
        field_simp
      rwa [e] at h7
    rw [abs_le] at hk'
    have hk1 : (-2 : ℝ) < k := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have hk2 : (k : ℝ) < 3 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have hk1' : -2 < k := by exact_mod_cast hk1
    have hk2' : k < 3 := by exact_mod_cast hk2
    simp only [Set.mem_iUnion]
    refine ⟨k, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq]
    have e : θ - (φ - Real.pi / 2 + k * Real.pi) = θ - φ + Real.pi / 2 - k * Real.pi := by ring
    rwa [e]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp only [Real.volume_closedBall, Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
  rw [show ((2 + 1 - (-1) : ℤ).toNat) = 4 by rfl]
  rw [<- ENNReal.ofReal_natCast, <- ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  push_cast
  ring
lemma ZiN (K K' : Set Point) (r r' : ℝ) (hr' : 0 < r') (hrr : r' <= r) (c c' : Point)
    (hc : c ∈ K) (hc' : c' ∈ K') (hK : ∀ x ∈ K, ∀ y ∈ K, Zao x y <= r)
    (hK' : ∀ x ∈ K', ∀ y ∈ K', Zao x y <= r') :
    volume.real (Zbp K ∩ Zbp K') <= 4 * Real.pi * r' /\
      volume.real (Zbp K ∩ Zbp K') * Zao c c' <= 32 * Real.pi * r * r' := by
  have hpi := Real.pi_pos
  set A : Set ℝ := {θ : ℝ | θ ∈ Set.Ico 0 Real.pi /\
    |(c.1 - c'.1) * Real.cos θ + (c.2 - c'.2) * Real.sin θ| <= 2 * r} with hA
  have hAm : MeasurableSet A := by
    apply measurableSet_Ico.inter
    have hm : Measurable (fun θ : ℝ =>
        |(c.1 - c'.1) * Real.cos θ + (c.2 - c'.2) * Real.sin θ|) := by fun_prop
    exact measurableSet_le hm Yb
  have hsub : Zbp K ∩ Zbp K' ⊆ regionBetween (fun θ => normalCoord c' θ - 2 * r')
      (fun θ => normalCoord c' θ + 2 * r') A := by
    rintro ⟨θ, t⟩ ⟨⟨hθ, x, hx, hxt⟩, ⟨_, y, hy, hyt⟩⟩
    simp only at hθ hxt hyt
    have h1 := abs_le.1 ((Zjs x c θ).trans (hK x hx c hc))
    have h2 := abs_le.1 ((Zjs y c' θ).trans (hK' y hy c' hc'))
    refine ⟨⟨hθ, ?_⟩, ?_, ?_⟩
    . have e : (c.1 - c'.1) * Real.cos θ + (c.2 - c'.2) * Real.sin θ =
          normalCoord c θ - normalCoord c' θ := by
        unfold normalCoord; ring
      show |(c.1 - c'.1) * Real.cos θ + (c.2 - c'.2) * Real.sin θ| <= 2 * r
      rw [e, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    . show normalCoord c' θ - 2 * r' < t
      linarith [h2.1]
    . show t < normalCoord c' θ + 2 * r'
      linarith [h2.2]
  have hncm : Measurable (fun θ => normalCoord c' θ) := by
    unfold normalCoord; fun_prop
  have hvol : volume (Zbp K ∩ Zbp K') <= ENNReal.ofReal (4 * r') * volume A := by
    refine (measure_mono hsub).trans ?_
    rw [Measure.volume_eq_prod, volume_regionBetween_eq_lintegral
      (hncm.sub_const _).aemeasurable (hncm.add_const _).aemeasurable hAm]
    have e : ∀ θ, ENNReal.ofReal (((fun θ => normalCoord c' θ + 2 * r') -
        (fun θ => normalCoord c' θ - 2 * r')) θ) = ENNReal.ofReal (4 * r') := by
      intro θ
      congr 1
      simp only [Pi.sub_apply]
      ring
    simp only [e, lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact le_rfl
  constructor
  . apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    refine hvol.trans ?_
    have hAv : volume A <= ENNReal.ofReal Real.pi := by
      refine (measure_mono (fun θ hθ => hθ.1 : A ⊆ Set.Ico 0 Real.pi)).trans ?_
      rw [Real.volume_Ico, sub_zero]
    calc ENNReal.ofReal (4 * r') * volume A <= ENNReal.ofReal (4 * r') * ENNReal.ofReal Real.pi := by
          gcongr
      _ = ENNReal.ofReal (4 * Real.pi * r') := by
          rw [<- ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  . rcases (Real.sqrt_nonneg ((c.1 - c'.1) ^ 2 + (c.2 - c'.2) ^ 2)).eq_or_lt with h0 | hpos
    . have : Zao c c' = 0 := h0.symm
      rw [this, mul_zero]
      have : 0 < r := hr'.trans_le hrr
      positivity
    . have hr : 0 < r := hr'.trans_le hrr
      have hAv := Zil (c.1 - c'.1) (c.2 - c'.2) (2 * r) hpos
      have hρ : 0 < Zao c c' := hpos
      change volume A <= ENNReal.ofReal (4 * Real.pi * (2 * r) / Zao c c') at hAv
      rw [<- le_div_iff₀ hρ]
      apply ENNReal.toReal_le_of_le_ofReal (by positivity)
      refine hvol.trans ?_
      calc ENNReal.ofReal (4 * r') * volume A <=
            ENNReal.ofReal (4 * r') * ENNReal.ofReal (4 * Real.pi * (2 * r) / Zao c c') := by
            gcongr
        _ = ENNReal.ofReal (32 * Real.pi * r * r' / Zao c c') := by
            rw [<- ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
lemma Zjv {ι : Type} (T : Finset ι) (r : ι -> ℝ) (β M : ℝ) (hβ : 0 < β) (hM : 0 <= M)
    (hr : ∀ i ∈ T, 0 < r i)
    (h : ∀ s : ℝ, 0 < s -> ∑ i ∈ T with r i <= s, (r i) ^ 2 <= M * s ^ 2) :
    ∀ s : ℝ, 0 < s -> ∑ i ∈ T with r i <= s, (r i) ^ β <= 4 / (1 - (2 : ℝ) ^ (-β)) * M * s ^ β := by
  have ht1 : (2 : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have ht0 : 0 < (2 : ℝ) ^ (-β) := by positivity
  obtain ⟨δ, hδ, hδr⟩ : ∃ δ : ℝ, 0 < δ /\ ∀ i ∈ T, δ <= r i := by
    rcases T.eq_empty_or_nonempty with rfl | hne
    . exact ⟨1, one_pos, by simp⟩
    . obtain ⟨i, hi, hmin⟩ := T.exists_min_image r hne
      exact ⟨r i, hr i hi, hmin⟩
  have key : ∀ n : ℕ, ∀ s : ℝ, 0 < s -> s < 2 ^ n * δ ->
      ∑ i ∈ T with r i <= s, (r i) ^ β <= 4 / (1 - (2 : ℝ) ^ (-β)) * M * s ^ β := by
    intro n
    induction n with
    | zero =>
      intro s hs hsδ
      have : T.filter (fun i => r i <= s) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i hi hri
        have := hδr i hi
        simp only [pow_zero, one_mul] at hsδ
        linarith
      rw [this, Finset.sum_empty]
      have : 0 < 1 - (2 : ℝ) ^ (-β) := by linarith
      positivity
    | succ n ih =>
      intro s hs hsδ
      have h1 := ih (s / 2) (by positivity) (by rw [pow_succ] at hsδ; linarith)
      have h2 := h s hs
      have h3 : ∑ i ∈ T with r i <= s, (r i) ^ β <=
          ∑ i ∈ T with r i <= s, ((if r i <= s / 2 then (r i) ^ β else 0) +
            s ^ β * (4 / s ^ 2) * (r i) ^ 2) := by
        apply Ye
        intro i hi
        rw [Finset.mem_filter] at hi
        have hri := hr i hi.1
        split_ifs with hc
        . have : 0 <= s ^ β * (4 / s ^ 2) * (r i) ^ 2 := by positivity
          linarith
        . push Not at hc
          have e1 : (r i) ^ β <= s ^ β := Real.rpow_le_rpow hri.le hi.2 hβ.le
          have e2 : 1 <= 4 / s ^ 2 * (r i) ^ 2 := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
            nlinarith
          have e3 : 0 <= s ^ β := by positivity
          calc (r i) ^ β <= s ^ β * 1 := by linarith
            _ <= s ^ β * (4 / s ^ 2 * (r i) ^ 2) := by gcongr
            _ = 0 + s ^ β * (4 / s ^ 2) * (r i) ^ 2 := by ring
      rw [Finset.sum_add_distrib, <- Finset.mul_sum] at h3
      have h4 : ∑ i ∈ T with r i <= s, (if r i <= s / 2 then (r i) ^ β else 0) <=
          ∑ i ∈ T with r i <= s / 2, (r i) ^ β := by
        rw [Finset.sum_filter (fun i => r i <= s / 2)]
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro i hi _
        have := hr i hi
        split_ifs
        . positivity
        . exact le_rfl
      have h5 : s ^ β * (4 / s ^ 2) * ∑ i ∈ T with r i <= s, (r i) ^ 2 <= 4 * M * s ^ β := by
        calc s ^ β * (4 / s ^ 2) * ∑ i ∈ T with r i <= s, (r i) ^ 2 <=
              s ^ β * (4 / s ^ 2) * (M * s ^ 2) := by gcongr
          _ = 4 * M * s ^ β := by field_simp
      have h6 : (s / 2) ^ β = s ^ β * (2 : ℝ) ^ (-β) := by
        rw [Real.div_rpow hs.le (by norm_num), Real.rpow_neg (by norm_num)]
        rfl
      rw [h6] at h1
      have h7 : 4 / (1 - (2 : ℝ) ^ (-β)) * M * (s ^ β * (2 : ℝ) ^ (-β)) + 4 * M * s ^ β =
          4 / (1 - (2 : ℝ) ^ (-β)) * M * s ^ β := by
        have : 1 - (2 : ℝ) ^ (-β) ≠ 0 := by linarith
        field_simp
        ring
      linarith
  intro s hs
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (s / δ) (by norm_num : (1 : ℝ) < 2)
  exact key n s hs (by rwa [div_lt_iff₀ hδ] at hn)
lemma ZiV {ι : Type} (T : Finset ι) (K : ι -> Set Point) (r : ι -> ℝ) (R : ℝ) (hR : 1 <= R)
    (hcomp : ∀ i, IsCompact (K i)) (hdiam : ∀ i, ∀ x ∈ K i, ∀ y ∈ K i, Zao x y <= r i)
    (hvol : ∀ i, (r i) ^ 2 / R <= volume.real (K i))
    (hdisj : ∀ i j, i ≠ j -> volume (K i ∩ K j) = 0) (cc : ι -> Point) (hcc : ∀ i, cc i ∈ K i)
    (c : Point) (D s : ℝ) (hD : 0 <= D) (hs : 0 < s) (hrs : ∀ i ∈ T, r i <= s)
    (hnear : ∀ i ∈ T, Zao (cc i) c <= D * r i) :
    ∑ i ∈ T, (r i) ^ 2 <= 4 * R * (D + 1) ^ 2 * s ^ 2 := by
  have hR0 : 0 < R := by linarith
  set L := (D + 1) * s with hL
  have hL0 : 0 < L := by positivity
  set B : Set Point := Set.Icc (c.1 - L) (c.1 + L) ×ˢ Set.Icc (c.2 - L) (c.2 + L) with hB
  have hsub : (⋃ i ∈ T, K i) ⊆ B := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨i, hi, hx⟩ := hx
    have h1 := hdiam i x hx (cc i) (hcc i)
    have h2 := hnear i hi
    have h3 := hrs i hi
    have hle : ∀ θ, |normalCoord x θ - normalCoord c θ| <= L := by
      intro θ
      have e : normalCoord x θ - normalCoord c θ =
        (normalCoord x θ - normalCoord (cc i) θ) + (normalCoord (cc i) θ - normalCoord c θ) := by ring
      rw [e]
      have h4 : D * r i <= D * s := by gcongr
      have h5 := abs_add_le (normalCoord x θ - normalCoord (cc i) θ)
        (normalCoord (cc i) θ - normalCoord c θ)
      have h6 := Zjs x (cc i) θ
      have h7 := Zjs (cc i) c θ
      have h8 : L = D * s + s := by rw [hL]; ring
      linarith
    have h0 := abs_le.1 (hle 0)
    have h1 := abs_le.1 (hle (Real.pi / 2))
    simp only [normalCoord, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two,
      Real.sin_pi_div_two, mul_one, mul_zero, add_zero, zero_add] at h0 h1
    exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩
  have hBv : volume B = ENNReal.ofReal ((2 * L) ^ 2) := by
    rw [hB, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      <- ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  have hsum : ∑ i ∈ T, volume (K i) <= ENNReal.ofReal ((2 * L) ^ 2) := by
    rw [<- measure_biUnion_finset₀ (fun i _ j _ hij => hdisj i j hij)
      (fun i _ => (hcomp i).measurableSet.nullMeasurableSet), <- hBv]
    exact measure_mono hsub
  have hsum' : ∑ i ∈ T, volume.real (K i) <= (2 * L) ^ 2 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum
    rw [ENNReal.toReal_sum (fun i _ => (hcomp i).measure_lt_top.ne),
      ENNReal.toReal_ofReal (by positivity)] at h1
    exact h1
  have h1 : ∑ i ∈ T, (r i) ^ 2 / R <= (2 * L) ^ 2 :=
    (Ye (fun i _ => hvol i)).trans hsum'
  rw [<- Finset.sum_div, div_le_iff₀ hR0] at h1
  calc ∑ i ∈ T, (r i) ^ 2 <= (2 * L) ^ 2 * R := h1
    _ = 4 * R * (D + 1) ^ 2 * s ^ 2 := by rw [hL]; ring
lemma ZjI {ι : Type} [Fintype ι] (K : ι -> Set Point) (r : ι -> ℝ) (R β : ℝ) (hR : 1 <= R)
    (hβ : 0 < β) (hβ1 : β <= 1) (hr : ∀ i, 0 < r i /\ r i <= 4)
    (hcomp : ∀ i, IsCompact (K i)) (hdiam : ∀ i, ∀ x ∈ K i, ∀ y ∈ K i, Zao x y <= r i)
    (hvol : ∀ i, (r i) ^ 2 / R <= volume.real (K i))
    (hdisj : ∀ i j, i ≠ j -> volume (K i ∩ K j) = 0) (cc : ι -> Point) (hcc : ∀ i, cc i ∈ K i)
    (j : ι) :
    ∑ i with r j <= r i, (r i) ^ β * volume.real (Zbp (K i) ∩ Zbp (K j)) <=
      (256 * Real.pi * (4 / (1 - (2 : ℝ) ^ (-β))) * R + 32 * Real.pi) *
        (1 + ∑ i, (r i) ^ β) ^ (4 / 5 : ℝ) * r j := by
  have hpi := Real.pi_pos
  have ht1 : (2 : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set q := 4 / (1 - (2 : ℝ) ^ (-β)) with hq
  have hq0 : 0 < q := div_pos (by norm_num) (by linarith)
  set S := ∑ i, (r i) ^ β with hS
  have hrb : ∀ i, 0 < (r i) ^ β := fun i => Yf (hr i).1 β
  have hS0 : 0 <= S := Yj (fun i _ => (hrb i).le)
  set D := (1 + S) ^ (1 / 3 : ℝ) with hD
  have hD1 : 1 <= D := Real.one_le_rpow (by linarith) (by norm_num)
  have hD0 : 0 < D := by linarith
  have hD3 : D ^ 3 = 1 + S := by
    rw [hD, <- Real.rpow_natCast, <- Real.rpow_mul (by linarith)]
    norm_num
  have hD2 : D ^ 2 <= (1 + S) ^ (4 / 5 : ℝ) := by
    rw [hD, <- Real.rpow_natCast, <- Real.rpow_mul (by linarith)]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    norm_num
  have hrj := (hr j).1
  have hnear : ∑ i with Zao (cc i) (cc j) <= D * r i, (r i) ^ β <= 64 * q * R * D ^ 2 := by
    have h1 := Zjv (Finset.univ.filter (fun i => Zao (cc i) (cc j) <= D * r i)) r β
      (4 * R * (D + 1) ^ 2) hβ (by positivity) (fun i _ => (hr i).1)
      (fun s hs => ZiV _ K r R hR hcomp hdiam hvol hdisj cc hcc (cc j) D s hD0.le hs
        (fun i hi => (Finset.mem_filter.1 hi).2)
        (fun i hi => (Finset.mem_filter.1 (Finset.mem_filter.1 hi).1).2)) 4 (by norm_num)
    rw [Finset.filter_true_of_mem (fun i _ => (hr i).2)] at h1
    have h4 : (4 : ℝ) ^ β <= 4 := by
      calc (4 : ℝ) ^ β <= 4 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ1
        _ = 4 := Real.rpow_one 4
    have h5 : (D + 1) ^ 2 <= 4 * D ^ 2 := by nlinarith
    calc _ <= _ := h1
      _ <= q * (4 * R * (4 * D ^ 2)) * 4 := by gcongr
      _ = 64 * q * R * D ^ 2 := by ring
  have hterm : ∀ i ∈ Finset.univ.filter (fun i => r j <= r i),
      (r i) ^ β * volume.real (Zbp (K i) ∩ Zbp (K j)) <=
        (4 * Real.pi * r j) * (if Zao (cc i) (cc j) <= D * r i then (r i) ^ β else 0) +
          (32 * Real.pi * r j / D) * (r i) ^ β := by
    intro i hi
    have hij := (Finset.mem_filter.1 hi).2
    obtain ⟨h1, h2⟩ := ZiN (K i) (K j) (r i) (r j) hrj hij (cc i) (cc j) (hcc i) (hcc j)
      (hdiam i) (hdiam j)
    have hri := (hr i).1
    have hb := hrb i
    split_ifs with hc
    . have : 0 <= (32 * Real.pi * r j / D) * (r i) ^ β := by positivity
      nlinarith
    . push Not at hc
      have h3 : volume.real (Zbp (K i) ∩ Zbp (K j)) <= 32 * Real.pi * r j / D := by
        rw [le_div_iff₀ hD0]
        have h4 : volume.real (Zbp (K i) ∩ Zbp (K j)) * (D * r i) <= 32 * Real.pi * r i * r j :=
          (Ya hc.le measureReal_nonneg).trans h2
        have h5 : (volume.real (Zbp (K i) ∩ Zbp (K j)) * D) * r i <=
            (32 * Real.pi * r j) * r i := by linarith
        exact le_of_mul_le_mul_right h5 hri
      nlinarith
  refine (Ye hterm).trans ?_
  rw [Finset.sum_add_distrib, <- Finset.mul_sum, <- Finset.mul_sum]
  have h1 : ∑ i with r j <= r i, (if Zao (cc i) (cc j) <= D * r i then (r i) ^ β else 0) <=
      64 * q * R * D ^ 2 := by
    refine le_trans ?_ hnear
    rw [Finset.sum_filter (fun i => Zao (cc i) (cc j) <= D * r i)]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro i _ _
    split_ifs
    . exact (hrb i).le
    . exact le_rfl
  have h2 : ∑ i with r j <= r i, (r i) ^ β <= D ^ 3 := by
    rw [hD3]
    have : ∑ i with r j <= r i, (r i) ^ β <= S :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => (hrb i).le)
    linarith
  calc _ <= (4 * Real.pi * r j) * (64 * q * R * D ^ 2) + (32 * Real.pi * r j / D) * D ^ 3 := by
        gcongr
    _ = (256 * Real.pi * q * R + 32 * Real.pi) * D ^ 2 * r j := by
        field_simp
        ring
    _ <= _ := by gcongr
theorem Zit (R β : ℝ) (hR : 1 <= R) (hβ : 0 < β) (hβ1 : β <= 1) :
    ∃ C : ℝ, 0 < C /\ ∀ (ι : Type) [Fintype ι] (K : ι -> Set Point) (r : ι -> ℝ),
      (∀ i, 0 < r i /\ r i <= 4) -> (∀ i, IsCompact (K i)) -> (∀ i, ∀ x ∈ K i, ∀ y ∈ K i, Zao x y <= r i) ->
      (∀ i, (r i) ^ 2 / R <= volume.real (K i)) -> (∀ i j, i ≠ j -> volume (K i ∩ K j) = 0) ->
      ∑ i, ∑ j, (r i) ^ β * (r j) ^ β * volume.real (Zbp (K i) ∩ Zbp (K j)) <=
        C * (1 + ∑ i, (r i) ^ β) ^ (4 / 5 : ℝ) * ∑ j, (r j) ^ (1 + β) := by
  have hpi := Real.pi_pos
  have ht1 : (2 : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq0 : 0 < 4 / (1 - (2 : ℝ) ^ (-β)) := div_pos (by norm_num) (by linarith)
  have hR0 : 0 < R := by linarith
  refine ⟨2 * (256 * Real.pi * (4 / (1 - (2 : ℝ) ^ (-β))) * R + 32 * Real.pi), by positivity, ?_⟩
  intro ι _ K r hr hcomp hdiam hvol hdisj
  have hne : ∀ i, ∃ c, c ∈ K i := by
    intro i
    by_contra hcon
    have he : K i = ∅ := Set.eq_empty_iff_forall_notMem.2 (fun x hx => hcon ⟨x, hx⟩)
    have h1 := hvol i
    rw [he, measureReal_empty] at h1
    have h2 : 0 < (r i) ^ 2 / R := div_pos (pow_pos (hr i).1 2) hR0
    linarith
  choose cc hcc using hne
  have hrow := ZjI K r R β hR hβ hβ1 hr hcomp hdiam hvol hdisj cc hcc
  set E := (256 * Real.pi * (4 / (1 - (2 : ℝ) ^ (-β))) * R + 32 * Real.pi) with hE
  set P := (1 + ∑ i, (r i) ^ β) ^ (4 / 5 : ℝ) with hP
  have hrb : ∀ i, 0 < (r i) ^ β := fun i => Yf (hr i).1 β
  set w : ι -> ι -> ℝ := fun i j =>
    (r i) ^ β * (r j) ^ β * volume.real (Zbp (K i) ∩ Zbp (K j)) with hw
  have hw0 : ∀ i j, 0 <= w i j := fun i j =>
    mul_nonneg (mul_nonneg (hrb i).le (hrb j).le) measureReal_nonneg
  have hws : ∀ i j, w i j = w j i := by
    intro i j
    simp only [hw]
    rw [Set.inter_comm]
    ring
  have hhalf : ∑ j, ∑ i, (if r j <= r i then w i j else 0) <= E * P * ∑ j, (r j) ^ (1 + β) := by
    rw [Finset.mul_sum]
    apply Ye
    intro j _
    rw [<- Finset.sum_filter]
    have e1 : ∑ i with r j <= r i, w i j =
        (r j) ^ β * ∑ i with r j <= r i, (r i) ^ β * volume.real (Zbp (K i) ∩ Zbp (K j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [hw]
      ring
    have e2 : (r j) ^ (1 + β) = r j * (r j) ^ β := by
      rw [Real.rpow_add (hr j).1, Real.rpow_one]
    rw [e1, e2]
    calc _ <= (r j) ^ β * (E * P * r j) := Ya (hrow j) (hrb j).le
      _ = _ := by ring
  have hsplit : ∑ i, ∑ j, w i j <= ∑ i, ∑ j, ((if r j <= r i then w i j else 0) +
      (if r i <= r j then w j i else 0)) := by
    apply Ye
    intro i _
    apply Ye
    intro j _
    have h1 := hw0 i j
    have h2 := hws i j
    rcases le_total (r i) (r j) with h | h
    . rw [if_pos h, <- h2]
      split_ifs <;> linarith
    . rw [if_pos h, <- h2]
      split_ifs <;> linarith
  have hswap : ∑ i, ∑ j, (if r j <= r i then w i j else 0) =
      ∑ j, ∑ i, (if r j <= r i then w i j else 0) := Finset.sum_comm
  simp only [Finset.sum_add_distrib] at hsplit
  rw [hswap] at hsplit
  calc _ <= _ := hsplit
    _ <= E * P * ∑ j, (r j) ^ (1 + β) + E * P * ∑ j, (r j) ^ (1 + β) := add_le_add hhalf hhalf
    _ = _ := by ring
lemma ZiO (u : ℝ) (hu : 1 / 2 <= u) :
    u ^ (-(1 / 10) : ℝ) <= 1 - (u - 1) / 10 + (u - 1) ^ 2 / 5 := by
  have hu0 : 0 < u := by linarith
  have h1 : u ^ (-(1 / 10) : ℝ) = (1 + (u⁻¹ - 1)) ^ (1 / 10 : ℝ) := by
    rw [Real.rpow_neg hu0.le, <- Real.inv_rpow hu0.le]
    congr 1
    ring
  have h2 : (1 + (u⁻¹ - 1)) ^ (1 / 10 : ℝ) <= 1 + (1 / 10 : ℝ) * (u⁻¹ - 1) := by
    apply rpow_one_add_le_one_add_mul_self
    . have : 0 < u⁻¹ := inv_pos.mpr hu0
      linarith
    . norm_num
    . norm_num
  have h3 : u⁻¹ <= 2 := by
    rw [inv_le_comm₀ hu0 (by norm_num)]
    linarith
  have h4 : u⁻¹ - 1 = (1 - u) + (u - 1) ^ 2 * u⁻¹ := by
    field_simp
    ring
  rw [h1]
  refine h2.trans ?_
  rw [h4]
  nlinarith [Ya h3 (sq_nonneg (u - 1))]
lemma Zhj (S0 s y : ℝ) (hS0 : 1 <= S0) (hs : S0 <= s) :
    (max y S0) ^ (-(1 / 10) : ℝ) <=
      s ^ (-(1 / 10) : ℝ) - (1 / 10) * s ^ (-(11 / 10) : ℝ) * (y - s)
        + 8 * (s ^ 2)⁻¹ * (y - s) ^ 2 := by
  have hs1 : 1 <= s := hS0.trans hs
  have hs0 : 0 < s := by linarith
  have ha0 : 0 < s ^ (-(1 / 10) : ℝ) := Yf hs0 _
  have ha1 : s ^ (-(1 / 10) : ℝ) <= 1 := Real.rpow_le_one_of_one_le_of_nonpos hs1 (by norm_num)
  have hb : s ^ (-(11 / 10) : ℝ) = s ^ (-(1 / 10) : ℝ) * s⁻¹ := by
    rw [<- Real.rpow_neg_one s, <- Real.rpow_add hs0]
    norm_num
  rw [hb]
  set a := s ^ (-(1 / 10) : ℝ) with ha
  by_cases h : s / 2 <= y
  . have hy0 : 0 < y := by linarith
    have h1 : (max y S0) ^ (-(1 / 10) : ℝ) <= y ^ (-(1 / 10) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hy0 (le_max_left _ _) (by norm_num)
    have h2 : y ^ (-(1 / 10) : ℝ) = a * (y / s) ^ (-(1 / 10) : ℝ) := by
      rw [ha, <- Real.mul_rpow hs0.le (by positivity)]
      congr 1
      field_simp
    have h3 := ZiO (y / s) (by rw [le_div_iff₀ hs0]; linarith)
    have h4 : y / s - 1 = (y - s) * s⁻¹ := by field_simp
    rw [h4] at h3
    have h5 := Ya h3 ha0.le
    have h6 : (s ^ 2)⁻¹ * (y - s) ^ 2 = ((y - s) * s⁻¹) ^ 2 := by
      rw [mul_pow, inv_pow]; ring
    rw [mul_assoc 8, h6]
    refine (h1.trans_eq h2).trans (h5.trans ?_)
    have h7 : a * ((y - s) * s⁻¹) ^ 2 <= 1 * ((y - s) * s⁻¹) ^ 2 :=
      Yd ha1 (sq_nonneg _)
    nlinarith [sq_nonneg ((y - s) * s⁻¹)]
  . push Not at h
    have h1 : (max y S0) ^ (-(1 / 10) : ℝ) <= 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hS0.trans (le_max_right _ _)) (by norm_num)
    have h2 : 0 <= (1 / 10) * (a * s⁻¹) * (s - y) := by
      have : 0 <= s - y := by linarith
      positivity
    have h3 : 1 <= 8 * (s ^ 2)⁻¹ * (y - s) ^ 2 := by
      have h4 : 8 * (s ^ 2)⁻¹ * (y - s) ^ 2 = (8 * (y - s) ^ 2) / s ^ 2 := by
        field_simp
      rw [h4, le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith

section A_abs

variable {D : Type*} [MeasurableSpace D]
def Zb1 (D : Type*) [MeasurableSpace D] (n : ℕ) : (Fin (n + 1) -> D) ≃ᵐ (Fin n -> D) × D :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => D) (Fin.last n)).trans
    (MeasurableEquiv.prodComm)
def Zba (n : ℕ) (v : Fin n -> D) (z : D) : Fin (n + 1) -> D := (Zb1 D n).symm (v, z)
lemma Zeu (n : ℕ) (xs : Fin (n + 1) -> D) : (Zb1 D n xs).1 = Fin.init xs := by
  funext i
  simp [Zb1, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm, Fin.init, Fin.succAbove]
lemma ZfX (n : ℕ) (xs : Fin (n + 1) -> D) : (Zb1 D n xs).2 = xs (Fin.last n) := rfl
lemma Zb3 (n : ℕ) (v : Fin n -> D) (z : D) : Fin.init (Zba n v z) = v := by
  rw [<- Zeu, Zba, MeasurableEquiv.apply_symm_apply]
lemma Zdj (n : ℕ) (v : Fin n -> D) (z : D) : Zba n v z (Fin.last n) = z := by
  have h := ZfX n (Zba n v z)
  rw [Zba, MeasurableEquiv.apply_symm_apply] at h
  exact h.symm
lemma Za4 (n : ℕ) :
    Measurable (fun p : (Fin n -> D) × D => Zba n p.1 p.2) :=
  (Zb1 D n).symm.measurable
lemma ZbD (n : ℕ) : Measurable (fun xs : Fin (n + 1) -> D => Fin.init xs) := by
  have : (fun xs : Fin (n + 1) -> D => Fin.init xs) = fun xs => (Zb1 D n xs).1 := by
    funext xs; rw [Zeu]
  rw [this]
  exact measurable_fst.comp (Zb1 D n).measurable
lemma ZjO (ν : Measure D) [IsProbabilityMeasure ν] (n : ℕ) :
    MeasurePreserving (Zb1 D n) (Measure.pi fun _ : Fin (n + 1) => ν)
      ((Measure.pi fun _ : Fin n => ν).prod ν) := by
  have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) (Fin.last n)
  have h2 := Measure.measurePreserving_swap (μ := ν) (ν := Measure.pi (fun _ : Fin n => ν))
  exact h2.comp h1
lemma Zg9 (ν : Measure D) [IsProbabilityMeasure ν] (n : ℕ)
    (F : (Fin (n + 1) -> D) -> ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ xs, F xs ∂(Measure.pi fun _ : Fin (n + 1) => ν) =
      ∫⁻ v, ∫⁻ z, F (Zba n v z) ∂ν ∂(Measure.pi fun _ : Fin n => ν) := by
  have hm := hF.comp (Za4 (D := D) n)
  have h1 := (ZjO ν n).lintegral_comp hm
  have h2 : ∀ xs, ((F ∘ fun p : (Fin n -> D) × D => Zba n p.1 p.2) (Zb1 D n xs)) = F xs := by
    intro xs
    simp only [Function.comp, Zba, Prod.mk.eta, MeasurableEquiv.symm_apply_apply]
  simp only [h2] at h1
  rw [h1, lintegral_prod _ hm.aemeasurable]
  rfl
lemma Zh9 (ν : Measure D) [IsProbabilityMeasure ν] (n : ℕ)
    (M : Set (Fin (n + 1) -> D)) (hM : MeasurableSet M) :
    (Measure.pi fun _ : Fin (n + 1) => ν) M =
      ∫⁻ v, ν {z | Zba n v z ∈ M} ∂(Measure.pi fun _ : Fin n => ν) := by
  rw [<- lintegral_indicator_one hM, Zg9 ν n _ (measurable_one.indicator hM)]
  refine lintegral_congr fun v => ?_
  have hm : MeasurableSet {z | Zba n v z ∈ M} :=
    ((Za4 n).comp measurable_prodMk_left) hM
  rw [<- lintegral_indicator_one hm]
  rfl
lemma ZdU (ν : Measure D) [IsProbabilityMeasure ν] (n : ℕ)
    (M : Set (Fin (n + 1) -> D)) (hM : MeasurableSet M) :
    Measurable fun v : Fin n -> D => ν {z | Zba n v z ∈ M} :=
  measurable_measure_prodMk_left (ν := ν) ((Za4 (D := D) n) hM)
lemma Zjn (ν : Measure D) [IsProbabilityMeasure ν]
    {X : Type*} (step : X -> D -> X) (Valid : X -> Prop) (x0 : X) (hx0 : Valid x0)
    (run : (n : ℕ) -> (Fin n -> D) -> X) (run0 : ∀ v, run 0 v = x0)
    (runs : ∀ n v, run (n + 1) v = step (run n (Fin.init v)) (v (Fin.last n)))
    (hval : ∀ x, Valid x -> ∀ᵐ z ∂ν, Valid (step x z)) :
    ∀ (n : ℕ) (M : Set (Fin n -> D)), MeasurableSet M -> (∀ v, Valid (run n v) -> v ∈ M) ->
      ∀ᵐ v ∂(Measure.pi fun _ : Fin n => ν), v ∈ M := by
  intro n
  induction n with
  | zero =>
    intro M _ h
    exact Yc fun v => h v (by rw [run0]; exact hx0)
  | succ n ih =>
    intro M hM h
    have h1 : ∀ᵐ v ∂(Measure.pi fun _ : Fin n => ν), v ∈ {v | ν {z | Zba n v z ∈ Mᶜ} = 0} := by
      apply ih
      . exact ZdU ν n _ hM.compl (measurableSet_singleton 0)
      . intro v hv
        have h2 := hval _ hv
        have h3 : ∀ᵐ z ∂ν, Zba n v z ∈ M := by
          filter_upwards [h2] with z hz
          apply h
          rw [runs, Zb3, Zdj]
          exact hz
        exact h3
    have h4 : (Measure.pi fun _ : Fin (n + 1) => ν) Mᶜ = 0 := by
      rw [Zh9 ν n _ hM.compl, lintegral_eq_zero_iff (ZdU ν n _ hM.compl)]
      exact h1
    exact h4
lemma Zhu (ν : Measure D) [IsProbabilityMeasure ν] (f : D -> ℝ) (hf : Measurable f)
    (hf0 : ∀ z, 0 <= f z) (B s S0 : ℝ) (hB : ∀ z, f z <= B) (hS0 : 1 <= S0)
    (hd : S0 <= s -> ∫ z, (f z - s) ^ 2 ∂ν <=
      (1 / 80) * s ^ (9 / 10 : ℝ) * ∫ z, (f z - s) ∂ν) :
    ∫⁻ z, ENNReal.ofReal ((max (f z) S0) ^ (-(1 / 10) : ℝ)) ∂ν <=
      ENNReal.ofReal ((max s S0) ^ (-(1 / 10) : ℝ)) := by
  have hS00 : 0 < S0 := by linarith
  by_cases hs : S0 <= s
  . have hs0 : 0 < s := by linarith
    have hi1 : Integrable (fun z => f z - s) ν := by
      refine Integrable.of_bound (hf.sub_const s).aestronglyMeasurable (|B| + s) ?_
      refine Yc fun z => ?_
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hf0 z, hB z, le_abs_self B, abs_nonneg B]
    have hi2 : Integrable (fun z => (f z - s) ^ 2) ν := by
      refine Integrable.of_bound ((hf.sub_const s).pow_const 2).aestronglyMeasurable
        ((|B| + s) ^ 2) ?_
      refine Yc fun z => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      apply sq_le_sq'
      <;> linarith [hf0 z, hB z, le_abs_self B, abs_nonneg B]
    have hr : Integrable (fun z => s ^ (-(1 / 10) : ℝ)
        - (1 / 10) * s ^ (-(11 / 10) : ℝ) * (f z - s) + 8 * (s ^ 2)⁻¹ * (f z - s) ^ 2) ν :=
      ((integrable_const _).sub (hi1.const_mul _)).add (hi2.const_mul _)
    have hp : ∀ z, 0 <= (max (f z) S0) ^ (-(1 / 10) : ℝ) := fun z =>
      Real.rpow_nonneg (hS00.le.trans (le_max_right _ _)) _
    calc ∫⁻ z, ENNReal.ofReal ((max (f z) S0) ^ (-(1 / 10) : ℝ)) ∂ν
        <= ∫⁻ z, ENNReal.ofReal (s ^ (-(1 / 10) : ℝ)
          - (1 / 10) * s ^ (-(11 / 10) : ℝ) * (f z - s) + 8 * (s ^ 2)⁻¹ * (f z - s) ^ 2) ∂ν :=
          lintegral_mono fun z => ENNReal.ofReal_le_ofReal (Zhj S0 s (f z) hS0 hs)
      _ = ENNReal.ofReal (∫ z, (s ^ (-(1 / 10) : ℝ)
          - (1 / 10) * s ^ (-(11 / 10) : ℝ) * (f z - s) + 8 * (s ^ 2)⁻¹ * (f z - s) ^ 2) ∂ν) := by
          rw [ofReal_integral_eq_lintegral_ofReal hr]
          exact Yc fun z =>
            (hp z).trans (Zhj S0 s (f z) hS0 hs)
      _ <= ENNReal.ofReal ((max s S0) ^ (-(1 / 10) : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [max_eq_left hs]
          have e1 := integral_add (((integrable_const (s ^ (-(1 / 10) : ℝ))).sub
            (hi1.const_mul ((1 / 10) * s ^ (-(11 / 10) : ℝ))))) (hi2.const_mul (8 * (s ^ 2)⁻¹))
          have e2 := integral_sub (integrable_const (μ := ν) (s ^ (-(1 / 10) : ℝ)))
            (hi1.const_mul ((1 / 10) * s ^ (-(11 / 10) : ℝ)))
          simp only [Pi.sub_apply] at e1
          rw [e1, e2, Yi, Yi]
          simp only [integral_const, probReal_univ, one_smul]
          have h1 := Ya (hd hs) (by positivity : 0 <= 8 * (s ^ 2)⁻¹)
          have h2 : (s ^ 2)⁻¹ * s ^ (9 / 10 : ℝ) = s ^ (-(11 / 10) : ℝ) := by
            rw [<- Real.rpow_natCast, <- Real.rpow_neg hs0.le, <- Real.rpow_add hs0]
            norm_num
          have h3 : 8 * (s ^ 2)⁻¹ * (1 / 80 * s ^ (9 / 10 : ℝ) * ∫ z, (f z - s) ∂ν) =
              1 / 10 * s ^ (-(11 / 10) : ℝ) * ∫ z, (f z - s) ∂ν := by
            rw [<- h2]; ring
          rw [h3] at h1
          linarith
  . push Not at hs
    rw [max_eq_right hs.le]
    calc ∫⁻ z, ENNReal.ofReal ((max (f z) S0) ^ (-(1 / 10) : ℝ)) ∂ν
        <= ∫⁻ _, ENNReal.ofReal (S0 ^ (-(1 / 10) : ℝ)) ∂ν :=
          lintegral_mono fun z => ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow_of_nonpos hS00 (le_max_right _ _) (by norm_num))
      _ = _ := by simp

end A_abs
theorem Zi1 {D : Type*} [MeasurableSpace D] (ν : Measure D) [IsProbabilityMeasure ν]
    {X : Type*} (step : X -> D -> X) (S : X -> ℝ) (Valid : X -> Prop) (x0 : X) (hx0 : Valid x0)
    (hS : ∀ x, 0 <= S x) (run : (n : ℕ) -> (Fin n -> D) -> X) (run0 : ∀ v, run 0 v = x0)
    (runs : ∀ n v, run (n + 1) v = step (run n (Fin.init v)) (v (Fin.last n)))
    (hval : ∀ x, Valid x -> ∀ᵐ z ∂ν, Valid (step x z))
    (hmeas : ∀ n, Measurable (fun v => S (run n v)))
    (hstep : ∀ x, Valid x -> Measurable (fun z => S (step x z)))
    (C0 : ℝ) (hbd : ∀ x z, Valid x -> S (step x z) <= C0 * S x) (S0 : ℝ) (hS0 : 1 <= S0)
    (hdrift : ∀ x, Valid x -> S0 <= S x ->
      ∫ z, (S (step x z) - S x) ^ 2 ∂ν <= (1 / 80) * (S x) ^ (9 / 10 : ℝ) * ∫ z, (S (step x z) - S x) ∂ν)
    (n0 : ℕ) (hstart : 0 < (Measure.pi fun _ : Fin n0 => ν) {v | 2 * S0 <= S (run n0 v)}) :
    ∃ p : ℝ≥0∞, 0 < p /\ ∀ n, p <= (Measure.pi fun _ : Fin n => ν) {v | 0 < S (run n v)} := by
  have hS00 : 0 < S0 := by linarith
  set Ψ : (n : ℕ) -> (Fin n -> D) -> ℝ≥0∞ := fun n v =>
    ENNReal.ofReal ((max (S (run n v)) S0) ^ (-(1 / 10) : ℝ)) with hΨ
  have hΨm : ∀ n, Measurable (Ψ n) := fun n =>
    (((hmeas n).max Yb).pow_const _).ennreal_ofReal
  have hrs : ∀ n v z, run (n + 1) (Zba n v z) = step (run n v) z := by
    intro n v z
    rw [runs, Zb3, Zdj]
  have hfull := Zjn ν step Valid x0 hx0 run run0 runs hval
  have hsm : ∀ n, ∀ᵐ v ∂(Measure.pi fun _ : Fin n => ν),
      ∫⁻ z, Ψ (n + 1) (Zba n v z) ∂ν <= Ψ n v := by
    intro n
    refine hfull n {v | ∫⁻ z, Ψ (n + 1) (Zba n v z) ∂ν <= Ψ n v} ?_ ?_
    . refine measurableSet_le ?_ (hΨm n)
      exact ((hΨm (n + 1)).comp (Za4 n)).lintegral_prod_right'
    . intro v hv
      simp only [Set.mem_ofPred_eq, hΨ, hrs]
      exact Zhu ν (fun z => S (step (run n v) z)) (hstep _ hv) (fun z => hS _)
        (C0 * S (run n v)) (S (run n v)) S0 (fun z => hbd _ z hv) hS0 (hdrift _ hv)
  have hanti : Antitone fun n => (Measure.pi fun _ : Fin n => ν) {v | 0 < S (run n v)} := by
    refine antitone_nat_of_succ_le fun n => ?_
    have hms : ∀ n, MeasurableSet {v | 0 < S (run n v)} := fun n =>
      Yk Yb (hmeas n)
    rw [Zh9 ν n _ (hms (n + 1)), <- lintegral_indicator_one (hms n)]
    refine lintegral_mono_ae ?_
    refine hfull n {v | ν {z | Zba n v z ∈ {v | 0 < S (run (n + 1) v)}} <=
      Set.indicator {v | 0 < S (run n v)} 1 v} ?_ ?_
    . exact measurableSet_le (ZdU ν n _ (hms (n + 1))) (measurable_one.indicator (hms n))
    . intro v hv
      simp only [Set.mem_ofPred_eq, hrs]
      by_cases h : 0 < S (run n v)
      . rw [Set.indicator_of_mem (by exact h)]
        exact prob_le_one
      . have h0 : S (run n v) = 0 := le_antisymm (not_lt.mp h) (hS _)
        have h1 : {z | 0 < S (step (run n v) z)} = ∅ := by
          ext z
          have := hbd _ z hv
          rw [h0, mul_zero] at this
          simp [this]
        rw [h1]
        simp
  set A : Set (Fin n0 -> D) := {v | 2 * S0 <= S (run n0 v)} with hA
  have hAm : MeasurableSet A := measurableSet_le Yb (hmeas n0)
  set a := (Measure.pi fun _ : Fin n0 => ν) A with ha
  have ha1 : a <= 1 := prob_le_one
  set c0 : ℝ≥0∞ := ENNReal.ofReal (S0 ^ (-(1 / 10) : ℝ)) with hc0
  set t : ℝ := 2 ^ (-(1 / 10) : ℝ) with ht
  have ht0 : 0 < t := Yf two_pos _
  have ht1 : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hc00 : c0 ≠ 0 := by
    rw [hc0]
    exact (ENNReal.ofReal_pos.mpr (Yf hS00 _)).ne'
  have hc0t : c0 ≠ ⊤ := ENNReal.ofReal_ne_top
  have hw : ∀ k, ∃ w : (Fin (n0 + k) -> D) -> ℝ≥0∞, Measurable w /\ (∀ v, w v <= 1) /\
      ∫⁻ v, w v ∂(Measure.pi fun _ : Fin (n0 + k) => ν) = a /\
      ∫⁻ v, w v * Ψ (n0 + k) v ∂(Measure.pi fun _ : Fin (n0 + k) => ν) <=
        ENNReal.ofReal t * c0 * a := by
    intro k
    induction k with
    | zero =>
      refine ⟨A.indicator 1, measurable_one.indicator hAm, ?_, lintegral_indicator_one hAm, ?_⟩
      . intro v
        exact Set.indicator_le_self' (fun _ _ => zero_le_one) v
      . rw [ha, <- lintegral_indicator_one hAm, <- lintegral_const_mul _ (measurable_one.indicator hAm)]
        refine lintegral_mono fun v => ?_
        by_cases hv : v ∈ A
        . simp only [Set.indicator_of_mem hv, Pi.one_apply, one_mul, mul_one]
          rw [hc0, <- ENNReal.ofReal_mul ht0.le, ht, <- Real.mul_rpow two_pos.le hS00.le]
          apply ENNReal.ofReal_le_ofReal
          exact Real.rpow_le_rpow_of_nonpos (by positivity) (le_trans hv (le_max_left _ _))
            (by norm_num)
        . simp [Set.indicator_of_notMem hv]
    | succ k ih =>
      obtain ⟨w, hwm, hw1, hwa, hwΨ⟩ := ih
      refine ⟨fun xs => w (Fin.init xs), hwm.comp (ZbD _), fun v => hw1 _, ?_, ?_⟩
      . rw [<- hwa]
        refine (Zg9 ν (n0 + k) _ (hwm.comp (ZbD _))).trans ?_
        refine lintegral_congr fun v => ?_
        simp only [Function.comp, Zb3, lintegral_const, measure_univ, mul_one]
      . refine le_trans (le_of_eq (Zg9 ν (n0 + k) _
          ((hwm.comp (ZbD _)).mul (hΨm (n0 + k + 1))))) (le_trans ?_ hwΨ)
        refine lintegral_mono_ae ?_
        filter_upwards [hsm (n0 + k)] with v hv
        show ∫⁻ z, w (Fin.init (Zba (n0 + k) v z)) * Ψ (n0 + k + 1) (Zba (n0 + k) v z) ∂ν <=
          w v * Ψ (n0 + k) v
        simp only [Zb3]
        rw [lintegral_const_mul]
        . gcongr
        . exact (hΨm (n0 + k + 1)).comp ((Za4 _).comp measurable_prodMk_left)
  have hp1 : a * ENNReal.ofReal (1 - t) <= a := by
    calc a * ENNReal.ofReal (1 - t) <= a * 1 := by
          gcongr
          rw [<- ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = a := mul_one a
  refine ⟨a * ENNReal.ofReal (1 - t), ?_, fun n => ?_⟩
  . exact ENNReal.mul_pos hstart.ne' (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  by_cases hn : n0 <= n
  . obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨w, hwm, hw1, hwa, hwΨ⟩ := hw k
    have hE : MeasurableSet {v | 0 < S (run (n0 + k) v)} :=
      Yk Yb (hmeas _)
    set P := (Measure.pi fun _ : Fin (n0 + k) => ν) {v | 0 < S (run (n0 + k) v)} with hP
    have h1 : c0 * a <= ENNReal.ofReal t * c0 * a + c0 * P := by
      calc c0 * a = ∫⁻ v, c0 * w v ∂(Measure.pi fun _ : Fin (n0 + k) => ν) := by
            rw [lintegral_const_mul _ hwm, hwa]
        _ <= ∫⁻ v, (w v * Ψ (n0 + k) v + c0 * Set.indicator {v | 0 < S (run (n0 + k) v)} 1 v)
              ∂(Measure.pi fun _ : Fin (n0 + k) => ν) := by
            refine lintegral_mono fun v => ?_
            by_cases h : 0 < S (run (n0 + k) v)
            . rw [Set.indicator_of_mem (by exact h)]
              refine le_trans ?_ le_add_self
              simp only [Pi.one_apply]
              gcongr
              exact hw1 v
            . have h0 : S (run (n0 + k) v) = 0 := le_antisymm (not_lt.mp h) (hS _)
              have h2 : Ψ (n0 + k) v = c0 := by
                simp only [hΨ, h0, max_eq_right hS00.le, hc0]
              rw [h2, mul_comm]
              exact le_self_add
        _ = ∫⁻ v, w v * Ψ (n0 + k) v ∂(Measure.pi fun _ : Fin (n0 + k) => ν) + c0 * P := by
            have e1 := lintegral_add_left (μ := Measure.pi fun _ : Fin (n0 + k) => ν)
              (hwm.mul (hΨm (n0 + k)))
              (fun v => c0 * Set.indicator {v | 0 < S (run (n0 + k) v)} 1 v)
            simp only [Pi.mul_apply] at e1
            rw [e1, lintegral_const_mul _ (measurable_one.indicator hE), lintegral_indicator_one hE]
        _ <= _ := by gcongr
    have h2 : c0 * a <= c0 * (ENNReal.ofReal t * a + P) := by
      refine h1.trans (le_of_eq ?_)
      ring
    have h3 : a <= ENNReal.ofReal t * a + P := (ENNReal.mul_le_mul_iff_right hc00 hc0t).mp h2
    have h4 : ENNReal.ofReal t * a + a * ENNReal.ofReal (1 - t) = a := by
      rw [mul_comm a, <- add_mul, <- ENNReal.ofReal_add ht0.le (by linarith)]
      simp
    have h5 : ENNReal.ofReal t * a ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top ha1)
    refine (ENNReal.add_le_add_iff_left h5).mp ?_
    rw [h4]
    exact h3
  . push Not at hn
    refine hp1.trans (le_trans ?_ (hanti hn.le))
    refine measure_mono fun v hv => ?_
    have : 2 * S0 <= S (run n0 v) := hv
    show 0 < S (run n0 v)
    linarith
lemma Zjz {D : Type*} [MeasurableSpace D] (ν : Measure D) [IsProbabilityMeasure ν] (n : ℕ)
    (f : (Fin (n + 1) -> D) -> ℝ) (hf : Integrable f (Measure.pi fun _ : Fin (n + 1) => ν)) :
    Integrable (fun v => ∫ z, f (Zba n v z) ∂ν) (Measure.pi fun _ : Fin n => ν) /\
    ∫ xs, f xs ∂(Measure.pi fun _ : Fin (n + 1) => ν) =
      ∫ v, ∫ z, f (Zba n v z) ∂ν ∂(Measure.pi fun _ : Fin n => ν) := by
  have hmp := (ZjO ν n).symm
  have hi : Integrable (fun p : (Fin n -> D) × D => f (Zba n p.1 p.2))
      ((Measure.pi fun _ : Fin n => ν).prod ν) :=
    (hmp.integrable_comp_emb (Zb1 D n).symm.measurableEmbedding).mpr hf
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [<- hmp.integral_comp (Zb1 D n).symm.measurableEmbedding f]
  exact integral_prod _ hi
lemma Zjp {D : Type*} [MeasurableSpace D] (ν : Measure D) [IsProbabilityMeasure ν]
    {X : Type*} (step : X -> D -> X) (U : X -> ℝ) (Valid : X -> Prop) (x0 : X)
    (hU : ∀ x, 0 <= U x) (run : (n : ℕ) -> (Fin n -> D) -> X) (run0 : ∀ v, run 0 v = x0)
    (runs : ∀ n v, run (n + 1) v = step (run n (Fin.init v)) (v (Fin.last n)))
    (hv : ∀ n v, Valid (run n v)) (hm : ∀ n, Measurable (fun v => U (run n v)))
    (C0 : ℝ) (hbd : ∀ x z, Valid x -> U (step x z) <= C0 * U x) (n : ℕ) :
    Integrable (fun v => U (run n v)) (Measure.pi fun _ : Fin n => ν) /\
    Integrable (fun v => ∫ z, U (step (run n v) z) ∂ν) (Measure.pi fun _ : Fin n => ν) /\
    ∫ xs, U (run (n + 1) xs) ∂(Measure.pi fun _ : Fin (n + 1) => ν) =
      ∫ v, ∫ z, U (step (run n v) z) ∂ν ∂(Measure.pi fun _ : Fin n => ν) := by
  have hb : ∀ n v, U (run n v) <= (max C0 0) ^ n * U x0 := by
    intro n
    induction n with
    | zero => intro v; rw [run0]; simp
    | succ n ih =>
      intro v
      rw [runs]
      calc U (step (run n (Fin.init v)) (v (Fin.last n))) <= C0 * U (run n (Fin.init v)) :=
            hbd _ _ (hv _ _)
        _ <= max C0 0 * U (run n (Fin.init v)) :=
            Yd (le_max_left _ _) (hU _)
        _ <= max C0 0 * ((max C0 0) ^ n * U x0) :=
            Ya (ih _) (le_max_right _ _)
        _ = _ := by ring
  have hi : ∀ n, Integrable (fun v => U (run n v)) (Measure.pi fun _ : Fin n => ν) := by
    intro n
    refine Integrable.of_bound (hm n).aestronglyMeasurable ((max C0 0) ^ n * U x0) ?_
    refine Yc fun v => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hU _)]
    exact hb n v
  have h := Zjz ν n _ (hi (n + 1))
  simp only [runs, Zb3, Zdj] at h
  refine ⟨hi n, h.1, ?_⟩
  simp only [runs]
  exact h.2
theorem ZgR {D : Type*} [MeasurableSpace D] (ν : Measure D) [IsProbabilityMeasure ν]
    {X : Type*} (step : X -> D -> X) (S T : X -> ℝ) (Valid : X -> Prop) (x0 : X) (hx0 : Valid x0)
    (hS : ∀ x, 0 <= S x) (hT : ∀ x, 0 <= T x) (run : (n : ℕ) -> (Fin n -> D) -> X) (run0 : ∀ v, run 0 v = x0)
    (runs : ∀ n v, run (n + 1) v = step (run n (Fin.init v)) (v (Fin.last n)))
    (hval : ∀ x z, Valid x -> Valid (step x z))
    (hmS : ∀ n, Measurable (fun v => S (run n v))) (hmT : ∀ n, Measurable (fun v => T (run n v)))
    (hstepS : ∀ x, Valid x -> Measurable (fun z => S (step x z)))
    (hstepT : ∀ x, Valid x -> Measurable (fun z => T (step x z)))
    (C0 : ℝ) (hbdS : ∀ x z, Valid x -> S (step x z) <= C0 * S x) (hbdT : ∀ x z, Valid x -> T (step x z) <= C0 * T x)
    (hdS : ∀ x, Valid x -> 0 <= ∫ z, (S (step x z) - S x) ∂ν)
    (hdT : ∀ x, Valid x -> T x <= ∫ z, T (step x z) ∂ν)
    (h0 : 0 < T x0)
    (hcmp : ∀ δ : ℝ, 0 < δ -> ∃ Cδ : ℝ, 0 <= Cδ /\ ∀ x, Valid x -> T x <= δ * S x + Cδ * ∫ z, (S (step x z) - S x) ∂ν)
    (B : ℝ) : ∃ n0 : ℕ, 0 < (Measure.pi fun _ : Fin n0 => ν) {v | B <= S (run n0 v)} := by
  have hv : ∀ n v, Valid (run n v) := by
    intro n
    induction n with
    | zero => intro v; rw [run0]; exact hx0
    | succ n ih => intro v; rw [runs]; exact hval _ _ (ih _)
  have gS := Zjp ν step S Valid x0 hS run run0 runs hv hmS C0 hbdS
  have gT := Zjp ν step T Valid x0 hT run run0 runs hv hmT C0 hbdT
  by_contra hcon
  push Not at hcon
  have hlt : ∀ n, ∀ᵐ v ∂(Measure.pi fun _ : Fin n => ν), S (run n v) < B := by
    intro n
    have h1 : (Measure.pi fun _ : Fin n => ν) {v | B <= S (run n v)} = 0 :=
      nonpos_iff_eq_zero.mp (hcon n)
    have h2 : ∀ᵐ v ∂(Measure.pi fun _ : Fin n => ν), ¬ B <= S (run n v) := measure_eq_zero_iff_ae_notMem.mp h1
    filter_upwards [h2] with v h using not_le.mp h
  have hB : 0 < B := by
    obtain ⟨v, h⟩ := (hlt 0).exists
    exact (hS _).trans_lt h
  set s : ℕ -> ℝ := fun n => ∫ v, S (run n v) ∂(Measure.pi fun _ : Fin n => ν) with hs
  set t : ℕ -> ℝ := fun n => ∫ v, T (run n v) ∂(Measure.pi fun _ : Fin n => ν) with ht
  have hsB : ∀ n, s n <= B := by
    intro n
    have h := integral_mono_ae (gS n).1 (integrable_const B) ((hlt n).mono fun v h => h.le)
    simpa using h
  have hs0 : 0 <= s 0 := integral_nonneg fun v => hS _
  have htn : ∀ n, T x0 <= t n := by
    intro n
    induction n with
    | zero => simp [ht, run0]
    | succ n ih =>
      refine ih.trans ?_
      simp only [ht]
      rw [(gT n).2.2]
      exact integral_mono (gT n).1 (gT n).2.1 fun v => hdT _ (hv n v)
  have hin : ∀ n v, ∫ z, (S (step (run n v) z) - S (run n v)) ∂ν =
      ∫ z, S (step (run n v) z) ∂ν - S (run n v) := by
    intro n v
    have hi : Integrable (fun z => S (step (run n v) z)) ν := by
      refine Integrable.of_bound (hstepS _ (hv n v)).aestronglyMeasurable (C0 * S (run n v)) ?_
      refine Yc fun z => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hS _)]
      exact hbdS _ _ (hv n v)
    rw [integral_sub hi (integrable_const _)]
    simp
  obtain ⟨C, _, hC⟩ := hcmp (T x0 / (2 * B)) (by positivity)
  have hstp : ∀ n, T x0 / 2 <= C * (s (n + 1) - s n) := by
    intro n
    have hd := (gS n).2.1.sub (gS n).1
    have h1 : t n <= ∫ v, (T x0 / (2 * B) * S (run n v)
        + C * (∫ z, S (step (run n v) z) ∂ν - S (run n v))) ∂(Measure.pi fun _ : Fin n => ν) := by
      refine integral_mono (gT n).1 (((gS n).1.const_mul _).add (hd.const_mul C)) fun v => ?_
      have := hC _ (hv n v)
      rw [hin] at this
      exact this
    have h2 : ∫ v, (T x0 / (2 * B) * S (run n v)
        + C * (∫ z, S (step (run n v) z) ∂ν - S (run n v))) ∂(Measure.pi fun _ : Fin n => ν) =
        T x0 / (2 * B) * s n + C * (s (n + 1) - s n) := by
      have e1 := integral_add ((gS n).1.const_mul (T x0 / (2 * B))) (hd.const_mul C)
      have e2 := integral_sub (gS n).2.1 (gS n).1
      simp only [Pi.sub_apply] at e1
      rw [e1, Yi, Yi, e2, <- (gS n).2.2]
    have h3 : T x0 / (2 * B) * s n <= T x0 / 2 := by
      calc T x0 / (2 * B) * s n <= T x0 / (2 * B) * B :=
            Ya (hsB n) (by positivity)
        _ = T x0 / 2 := by field_simp
    have h4 := htn n
    rw [h2] at h1
    linarith
  have hsum : ∀ n : ℕ, n * (T x0 / 2) <= C * (s n - s 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hstp n
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (C * B / (T x0 / 2))
  rw [div_lt_iff₀ (by positivity)] at hn
  have h1 := hsum n
  have h2 : C * (s n - s 0) <= C * B := Ya (by linarith [hsB n]) ‹0 <= C›
  linarith
def ZbC (M : ℝ) (z : Draw) (l : SP) : List SP :=
  if ZaE l z /\ gp l z then [cut true z l, cut false z l].filter (fun l' => decide (ZaW l' /\ Vf l' < M)) else [l]
def Zbs (M : ℝ) (X : List SP) (z : Draw) : List SP := X.flatMap (ZbC M z)
def Zdb (M : ℝ) : (n : ℕ) -> (Fin n -> Draw) -> List SP
  | 0, _ => [ZaM]
  | n + 1, v => Zbs M (Zdb M n (Fin.init v)) (v (Fin.last n))
def ZbP (M : ℝ) (X : List SP) : Prop :=
  (∀ l ∈ X, Good l /\ Vf l < M) /\ X.Pairwise (fun l l' => volume (reg l ∩ reg l') = 0)
def ZdY (X : List SP) (Cs : List Cell) : Prop := ∀ l ∈ X, ∃ C ∈ Cs, Zbq (Zah l) C
lemma ZdX {M : ℝ} {z : Draw} {l l' : SP} (hh : ZaE l z /\ gp l z) :
    l' ∈ ZbC M z l ↔ ∃ h : Bool, l' = cut h z l /\ ZaW l' /\ Vf l' < M := by
  unfold ZbC
  rw [if_pos hh]
  simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
  constructor
  . rintro ⟨h | h, hk⟩
    . exact ⟨true, h, hk⟩
    . exact ⟨false, h, hk⟩
  . rintro ⟨h, he, hk⟩
    cases h
    . exact ⟨Or.inr he, hk⟩
    . exact ⟨Or.inl he, hk⟩
lemma ZeT {M : ℝ} {z : Draw} {l l' : SP} (hl : Good l)
    (h' : l' ∈ ZbC M z l) : reg l' ⊆ reg l := by
  by_cases hh : ZaE l z /\ gp l z
  . obtain ⟨h, rfl, -⟩ := (ZdX hh).mp h'
    rw [ZbM l hl.conv z hh.2 hh.1 h]
    exact Set.inter_subset_left
  . unfold ZbC at h'
    rw [if_neg hh] at h'
    simp only [List.mem_singleton] at h'
    rw [h']
lemma Zf4 (z : Draw) : volume {x : Point | normalCoord x z.1.1 = z.1.2} = 0 := by
  have hm : MeasurableSet {x : Point | normalCoord x z.1.1 = z.1.2} := by
    apply measurableSet_eq_fun
    . unfold normalCoord; fun_prop
    . fun_prop
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
  by_cases hs : Real.sin z.1.1 = 0
  . have hc : Real.cos z.1.1 ≠ 0 := by
      intro hc
      have := Real.sin_sq_add_cos_sq z.1.1
      rw [hs, hc] at this; norm_num at this
    have hne : ∀ᵐ x : ℝ, x ≠ z.1.2 / Real.cos z.1.1 := by
      simp [ae_iff, measure_singleton]
    filter_upwards [hne] with x hx
    have : (Prod.mk x ⁻¹' {x : Point | normalCoord x z.1.1 = z.1.2}) = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, normalCoord, hs, mul_zero, add_zero, Set.mem_empty_iff_false,
        iff_false]
      intro h
      exact hx ((eq_div_iff hc).mpr h)
    rw [this]; simp
  . filter_upwards with x
    have : (Prod.mk x ⁻¹' {x : Point | normalCoord x z.1.1 = z.1.2}) ⊆
        {(z.1.2 - x * Real.cos z.1.1) / Real.sin z.1.1} := by
      intro y hy
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, normalCoord] at hy
      simp only [Set.mem_singleton_iff]
      rw [eq_div_iff hs]; linarith
    exact measure_mono_null this (measure_singleton _)
lemma ZeK {M : ℝ} {X : List SP} {Cs : List Cell} (hX : ZbP M X) (hm : ZdY X Cs) (z : Draw)
    (hg : ∀ l ∈ X, gp l z) : ZdY (Zbs M X z) (Cs.flatMap (fun P => split P z)) := by
  intro l' hl'
  obtain ⟨l, hl, hk⟩ := List.mem_flatMap.mp hl'
  obtain ⟨C, hC, hmC⟩ := hm l hl
  have hG := (hX.1 l hl).1
  have hiff : ZaE l z ↔ hit C z := Zev hG.conv hmC z
  by_cases hh : ZaE l z
  . obtain ⟨h, rfl, hkeep, -⟩ := (ZdX ⟨hh, hg l hl⟩).mp hk
    have hmm := Zf3 l hG.conv z (hg l hl) hh h C hmC
    have hal := Zgt _ (ZaO l hG z (hg l hl) hh h hkeep) _ hmm
    refine ⟨_, List.mem_flatMap.mpr ⟨C, hC, ?_⟩, hmm⟩
    unfold split
    rw [if_pos (hiff.mp hh), List.mem_filter]
    refine ⟨?_, by simpa using hal⟩
    cases h <;> simp
  . refine ⟨C, List.mem_flatMap.mpr ⟨C, hC, ?_⟩, ?_⟩
    . unfold split
      rw [if_neg (fun h => hh (hiff.mpr h))]
      simp
    . unfold ZbC at hk
      rw [if_neg (fun h => hh h.1)] at hk
      simp only [List.mem_singleton] at hk
      rw [hk]; exact hmC
lemma ZcT {M : ℝ} {X : List SP} (hX : ZbP M X) (z : Draw) :
    ZbP M (Zbs M X z) := by
  refine ⟨?_, ?_⟩
  . intro l' hl'
    obtain ⟨l, hl, hk⟩ := List.mem_flatMap.mp hl'
    by_cases hh : ZaE l z /\ gp l z
    . obtain ⟨h, rfl, hkeep, hV⟩ := (ZdX hh).mp hk
      exact ⟨ZaO l (hX.1 l hl).1 z hh.2 hh.1 h hkeep, hV⟩
    . unfold ZbC at hk
      rw [if_neg hh] at hk
      simp only [List.mem_singleton] at hk
      rw [hk]; exact hX.1 l hl
  . unfold Zbs
    rw [List.pairwise_flatMap]
    refine ⟨?_, ?_⟩
    . intro l hl
      by_cases hh : ZaE l z /\ gp l z
      . unfold ZbC
        rw [if_pos hh]
        apply List.Pairwise.filter
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
          IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
        rw [ZbM l (hX.1 l hl).1.conv z hh.2 hh.1 true, ZbM l (hX.1 l hl).1.conv z hh.2 hh.1 false]
        refine measure_mono_null ?_ (Zf4 z)
        rintro x ⟨⟨-, h1⟩, -, h2⟩
        simp only [Zaa, Set.mem_ofPred_eq, if_true, Bool.false_eq_true, if_false] at h1 h2 ⊢
        linarith
      . unfold ZbC
        rw [if_neg hh]
        simp
    . refine hX.2.imp_of_mem ?_
      intro l l' hl hl' h0 a ha b hb
      exact measure_mono_null (Set.inter_subset_inter (ZeT (hX.1 l hl).1 ha)
        (ZeT (hX.1 l' hl').1 hb)) h0
lemma ZcL : Zah ZaM = ZaD := by
  unfold Zah ZaM ZaD
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext i
  fin_cases i <;> rfl
lemma ZbR : Good ZaM := by
  refine ⟨by rw [ZcL]; exact ZcI, ?_, ?_⟩
  . unfold ZdQ Zag ZaM; decide
  . unfold Zag ZaM; decide
lemma Zfm : Measurable Zah := by
  have h1 : Measurable (fun l : SP => (⟨l.length, fun i => l.get i⟩ : Σ m : ℕ, Fin m -> Point × Id)) :=
    comap_measurable _
  have h2 : Measurable (fun q : (Σ m : ℕ, Fin m -> Point × Id) => (⟨q.1, fun i => ((q.2 i).1, (q.2 i).2.1)⟩ : ZcH)) := by
    intro s hs
    have hs' : ∀ m : ℕ, MeasurableSet ((fun x : Fin m -> Point × Bool => (⟨m, x⟩ : ZcH)) ⁻¹' s) :=
      MeasurableSpace.measurableSet_iInf.mp hs
    refine MeasurableSpace.measurableSet_iInf.mpr (fun m => ?_)
    have hg : Measurable (fun x : Fin m -> Point × Id => (fun i => ((x i).1, (x i).2.1) : Fin m -> Point × Bool)) := by
      fun_prop
    exact hg (hs' m)
  exact h2.comp h1
lemma ZeC : MeasurableSet {p : SP × Draw | gp p.1 p.2} :=
  ((Zfm.comp measurable_fst).prodMk measurable_snd) Zck
def slM (M : ℝ) : (n : ℕ) -> (Fin n -> Bool) -> (Fin n -> Draw) -> SP × Bool
  | 0, _, _ => (ZaM, true)
  | n + 1, s, v =>
    let p := slM M n (Fin.init s) (Fin.init v)
    if ZaE p.1 (v (Fin.last n)) /\ gp p.1 (v (Fin.last n)) then
      (cut (s (Fin.last n)) (v (Fin.last n)) p.1,
        p.2 && decide (ZaW (cut (s (Fin.last n)) (v (Fin.last n)) p.1) /\
          Vf (cut (s (Fin.last n)) (v (Fin.last n)) p.1) < M))
    else (p.1, p.2 && s (Fin.last n))
lemma ZfQ : MeasurableSet {l : SP | ZaW l} := by
  unfold ZaW
  exact measurableSet_le Yb ZeA
lemma ZeD (M : ℝ) : ∀ (n : ℕ) (s : Fin n -> Bool), Measurable (slM M n s) := by
  intro n
  induction n with
  | zero => intro s; exact Yb
  | succ n ih =>
    intro s
    have hinit : Measurable (fun v : Fin (n + 1) -> Draw => (Fin.init v : Fin n -> Draw)) :=
      measurable_pi_lambda _ (fun i => measurable_pi_apply i.castSucc)
    have hp : Measurable (fun v : Fin (n + 1) -> Draw => slM M n (Fin.init s) (Fin.init v)) :=
      (ih (Fin.init s)).comp hinit
    have hz : Measurable (fun v : Fin (n + 1) -> Draw => v (Fin.last n)) := measurable_pi_apply _
    have hpz : Measurable (fun v : Fin (n + 1) -> Draw => ((slM M n (Fin.init s) (Fin.init v)).1, v (Fin.last n))) :=
      hp.fst.prodMk hz
    have hc := (Zdt (s (Fin.last n))).comp hpz
    have hb : Measurable (fun l : SP => decide (ZaW l /\ Vf l < M)) := by
      apply measurable_to_bool
      have : (fun l : SP => decide (ZaW l /\ Vf l < M)) ⁻¹' {true} = {l | ZaW l} ∩ {l | Vf l < M} := by
        ext l; simp
      rw [this]
      exact ZfQ.inter (Yk Zd5 Yb)
    have hand : Measurable (fun q : Bool × Bool => q.1 && q.2) := measurable_of_countable _
    change Measurable (fun v : Fin (n + 1) -> Draw => if ZaE (slM M n (Fin.init s) (Fin.init v)).1 (v (Fin.last n)) /\
      gp (slM M n (Fin.init s) (Fin.init v)).1 (v (Fin.last n)) then _ else _)
    refine Measurable.ite (hpz (ZcP.inter ZeC)) ?_ ?_
    . exact hc.prodMk (hand.comp (hp.snd.prodMk (hb.comp hc)))
    . exact hp.fst.prodMk (hand.comp (hp.snd.prodMk Yb))
lemma ZgB (M : ℝ) (f : SP -> ℝ) (p : SP × Bool) (z : Draw) :
    ∑ b : Bool, (if (if ZaE p.1 z /\ gp p.1 z then (cut b z p.1, p.2 && decide (ZaW (cut b z p.1) /\ Vf (cut b z p.1) < M))
        else (p.1, p.2 && b)).2 = true then
        f (if ZaE p.1 z /\ gp p.1 z then (cut b z p.1, p.2 && decide (ZaW (cut b z p.1) /\ Vf (cut b z p.1) < M))
        else (p.1, p.2 && b)).1 else 0) = if p.2 = true then ((ZbC M z p.1).map f).sum else 0 := by
  obtain ⟨l, q⟩ := p
  cases q
  . by_cases hh : ZaE l z /\ gp l z <;> simp [hh]
  . by_cases hh : ZaE l z /\ gp l z
    . unfold ZbC
      by_cases h1 : ZaW (cut true z l) /\ Vf (cut true z l) < M <;>
        by_cases h2 : ZaW (cut false z l) /\ Vf (cut false z l) < M <;> simp [hh, h1, h2]
    . simp [ZbC, hh]
lemma Zc6 (f : SP -> ℝ) (g : SP -> List SP) (X : List SP) :
    ((X.flatMap g).map f).sum = (X.map (fun l => ((g l).map f).sum)).sum := by
  induction X with
  | nil => simp
  | cons a X ih => simp [List.flatMap_cons, ih]
lemma ZfH (M : ℝ) (f : SP -> ℝ) : ∀ (n : ℕ) (v : Fin n -> Draw),
    ((Zdb M n v).map f).sum = ∑ s : Fin n -> Bool, if (slM M n s v).2 = true then f (slM M n s v).1 else 0 := by
  intro n
  induction n generalizing f with
  | zero => intro v; simp [Zdb, slM]
  | succ n ih =>
    intro v
    have h1 : ((Zdb M (n + 1) v).map f).sum =
        ((Zdb M n (Fin.init v)).map (fun l => ((ZbC M (v (Fin.last n)) l).map f).sum)).sum := by
      simp only [Zdb, Zbs]
      exact Zc6 f _ _
    rw [h1, ih (fun l => ((ZbC M (v (Fin.last n)) l).map f).sum)]
    have h2 : ∑ s : Fin (n + 1) -> Bool, (if (slM M (n + 1) s v).2 = true then f (slM M (n + 1) s v).1 else 0) =
        ∑ p : (Fin n -> Bool) × Bool, (if (slM M (n + 1) (Fin.snoc p.1 p.2) v).2 = true then
          f (slM M (n + 1) (Fin.snoc p.1 p.2) v).1 else 0) := by
      refine Fintype.sum_equiv ⟨fun s => (Fin.init s, s (Fin.last n)), fun p => Fin.snoc p.1 p.2,
        fun s => by simp, fun p => by simp⟩ _ _ (fun s => by simp)
    rw [h2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [<- ZgB M f]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simp only [slM, Fin.init_snoc, Fin.snoc_last]
lemma Zhf (M : ℝ) (n : ℕ) (v : Fin n -> Draw) (l : SP) (hl : l ∈ Zdb M n v) :
    ∃ s, (slM M n s v).2 = true /\ (slM M n s v).1 = l := by
  by_contra hcon
  push Not at hcon
  have h := ZfH M (fun l' => if l' = l then 1 else 0) n v
  have h0 : ∑ s : Fin n -> Bool, (if (slM M n s v).2 = true then (if (slM M n s v).1 = l then (1 : ℝ) else 0) else 0) = 0 := by
    refine Finset.sum_eq_zero (fun s _ => ?_)
    by_cases hs : (slM M n s v).2 = true
    . rw [if_pos hs, if_neg (hcon s hs)]
    . rw [if_neg hs]
  rw [h0] at h
  have hpos : (0 : ℝ) < ((Zdb M n v).map (fun l' => if l' = l then (1 : ℝ) else 0)).sum := by
    have hle := List.single_le_sum (l := (Zdb M n v).map (fun l' => if l' = l then (1 : ℝ) else 0))
      (by intro x hx; obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; split_ifs <;> norm_num) 1
      (List.mem_map.mpr ⟨l, hl, by simp⟩)
    linarith
  linarith
lemma ZbV (M : ℝ) (f : SP -> ℝ) (hf : Measurable f) (n : ℕ) :
    Measurable (fun v : Fin n -> Draw => ((Zdb M n v).map f).sum) := by
  simp only [ZfH]
  refine Finset.measurable_sum _ (fun s _ => ?_)
  refine Measurable.ite ?_ (hf.comp (ZeD M n s).fst) Yb
  exact (ZeD M n s).snd (measurableSet_singleton true)
lemma ZjS (M : ℝ) (hM : Vf ZaM < M) : ∀ n : ℕ, ∀ᵐ v ∂(ZbE n),
    ZbP M (Zdb M n v) /\ ZdY (Zdb M n v) (Zcb n v) := by
  have : IsProbabilityMeasure marks := Zak
  intro n
  induction n with
  | zero =>
    refine Yc (fun v => ⟨⟨?_, ?_⟩, ?_⟩)
    . intro l hl
      simp only [Zdb, List.mem_singleton] at hl
      rw [hl]; exact ⟨ZbR, hM⟩
    . simp [Zdb]
    . intro l hl
      simp only [Zdb, List.mem_singleton] at hl
      refine ⟨square, by simp [Zcb], ?_⟩
      rw [hl, ZcL]; exact ZdN
  | succ n ih =>
    have hbadm : MeasurableSet {p : (Fin n -> Draw) × Draw |
        ∃ s : Fin n -> Bool, ¬ gp (slM M n s p.1).1 p.2} := by
      have : {p : (Fin n -> Draw) × Draw | ∃ s : Fin n -> Bool, ¬ gp (slM M n s p.1).1 p.2} =
          ⋃ s : Fin n -> Bool, {p | ¬ gp (slM M n s p.1).1 p.2} := by ext; simp
      rw [this]
      refine MeasurableSet.iUnion (fun s => ?_)
      exact ((((ZeD M n s).comp measurable_fst).fst.prodMk measurable_snd) ZeC).compl
    have hbad : ((ZbE n).prod marks) {p : (Fin n -> Draw) × Draw |
        ∃ s : Fin n -> Bool, ¬ gp (slM M n s p.1).1 p.2} = 0 := by
      rw [Measure.measure_prod_null hbadm]
      refine Yc (fun v => ?_)
      have hsub : Prod.mk v ⁻¹' {p : (Fin n -> Draw) × Draw | ∃ s : Fin n -> Bool, ¬ gp (slM M n s p.1).1 p.2} ⊆
          ⋃ s : Fin n -> Bool, {z | ¬ gp (slM M n s v).1 z} := by
        rintro z ⟨s, hs⟩
        exact Set.mem_iUnion.mpr ⟨s, hs⟩
      refine measure_mono_null hsub ?_
      exact measure_iUnion_null (fun s => Zb4 _)
    have h1 : ∀ᵐ p ∂((ZbE n).prod marks), (ZbP M (Zdb M n p.1) /\ ZdY (Zdb M n p.1) (Zcb n p.1)) /\
        ∀ s : Fin n -> Bool, gp (slM M n s p.1).1 p.2 := by
      have ha : ∀ᵐ p ∂((ZbE n).prod marks), ZbP M (Zdb M n p.1) /\ ZdY (Zdb M n p.1) (Zcb n p.1) :=
        Measure.quasiMeasurePreserving_fst.ae ih
      have hb : ∀ᵐ p ∂((ZbE n).prod marks), ∀ s : Fin n -> Bool, gp (slM M n s p.1).1 p.2 := by
        rw [ae_iff]
        refine measure_mono_null ?_ hbad
        intro p hp
        simpa using hp
      filter_upwards [ha, hb] with p h1 h2 using ⟨h1, h2⟩
    have h2 := (Zb0 n).quasiMeasurePreserving.ae h1
    filter_upwards [h2] with v hv
    rw [Zfe] at hv
    rw [Zfp] at hv
    obtain ⟨⟨hV, hm⟩, hg⟩ := hv
    have hg' : ∀ l ∈ Zdb M n (Fin.init v), gp l (v (Fin.last n)) := by
      intro l hl
      obtain ⟨s, -, rfl⟩ := Zhf M n _ l hl
      exact hg s
    exact ⟨ZcT hV _, ZeK hV hm _ hg'⟩
lemma Zjb (M : ℝ) (hM : Vf ZaM < M) (F : SP -> ℝ) (hF : Measurable F)
    (p : ℝ≥0∞) (hp : 0 < p) (hpn : ∀ n, p <= ZbE n {v | 0 < ((Zdb M n v).map F).sum})
    (ν : Measure Draw) [IsProbabilityMeasure ν] (hν : ν = marks) :
    0 < process ν (⋂ n : ℕ, live n) := by
  have hpr : IsProbabilityMeasure (process ν) := by unfold process; infer_instance
  set A : ℕ -> Set Stream := fun n => ZaQ n ⁻¹' {v | 0 < ((Zdb M n v).map F).sum} with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    Za3 n (Yk Yb (ZbV M F hF n))
  have hAp : ∀ n, p <= process ν (A n) := by
    intro n
    have := hpn n
    rw [<- ZbK n ν hν, Measure.map_apply (Za3 n)
      (Yk Yb (ZbV M F hF n))] at this
    exact this
  set N : ℕ -> Set Stream := fun n => {ω | Zdb M n (ZaQ n ω) ≠ []} with hN
  have hAN : ∀ n, A n ⊆ N n := by
    intro n ω hω hcon
    simp only [hA, Set.mem_preimage, Set.mem_ofPred_eq, hcon, List.map_nil, List.sum_nil, lt_irrefl] at hω
  have hNanti : Antitone N := by
    refine antitone_nat_of_succ_le (fun n ω hω hcon => hω ?_)
    have hinit : Fin.init (ZaQ (n + 1) ω) = ZaQ n ω := by funext i; rfl
    simp only [Zdb, hinit, hcon, Zbs, List.flatMap_nil]
  have hNp : ∀ n, p <= process ν (N n) := fun n => (hAp n).trans (measure_mono (hAN n))
  have hNm : ∀ n, MeasurableSet (N n) := by
    intro n
    have : N n = ZaQ n ⁻¹' {v | 0 < ((Zdb M n v).map (fun _ => (1 : ℝ))).sum} := by
      ext ω
      simp only [hN, Set.mem_ofPred_eq, Set.mem_preimage, List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one,
        Nat.cast_pos, List.length_pos_iff]
    rw [this]
    exact Za3 n (Yk Yb (ZbV M _ Yb n))
  have hinter : p <= process ν (⋂ n, N n) := by
    rw [hNanti.measure_iInter (fun n => (hNm n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
    exact le_iInf hNp
  have hall : ∀ᵐ ω ∂(process ν), ∀ n, ZdY (Zdb M n (ZaQ n ω)) (Zcb n (ZaQ n ω)) := by
    rw [ae_all_iff]
    intro n
    have h := ZjS M hM n
    rw [<- ZbK n ν hν] at h
    exact (ae_of_ae_map (Za3 n).aemeasurable h).mono (fun ω hω => hω.2)
  refine lt_of_lt_of_le hp (hinter.trans (measure_mono_ae ?_))
  filter_upwards [hall] with ω hω hmem
  refine Set.mem_iInter.mpr (fun n => ?_)
  have hne : Zdb M n (ZaQ n ω) ≠ [] := Set.mem_iInter.mp hmem n
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨C, hC, -⟩ := hω n l hl
  change cells ω n ≠ []
  rw [Zcl]
  exact List.ne_nil_of_mem hC
lemma Zg0 (l : SP) (hl : Zae (Zah l)) (θ t : ℝ) (h0 : θ ∈ Set.Ico 0 Real.pi)
    (h1 : ZbT l θ < t) (h2 : t < Zb6 l θ) : (θ, t) ∈ Zbp (reg l) := by
  have hc := Zap l hl
  have hcont : Continuous (fun x : Point => normalCoord x θ) := by unfold normalCoord; fun_prop
  obtain ⟨p, hp, hp'⟩ := hc.exists_sInf_image_eq (Zb9 l hl) hcont.continuousOn
  obtain ⟨q, hq, hq'⟩ := hc.exists_sSup_image_eq (Zb9 l hl) hcont.continuousOn
  unfold ZbT at h1
  unfold Zb6 at h2
  rw [hp'] at h1
  rw [hq'] at h2
  obtain ⟨x, hx, hxt⟩ := (ZcN l).isPreconnected.intermediate_value hp hq
    hcont.continuousOn ⟨h1.le, h2.le⟩
  exact ⟨h0, x, hx, hxt⟩
lemma Zju (l : SP) (hl : Zae (Zah l)) (B : Set (ℝ × ℝ)) :
    volume (Zbp (reg l) ∩ B) ≠ ⊤ := by
  have hsub : Zbp (reg l) ∩ B ⊆ Set.Ico 0 Real.pi ×ˢ Set.Icc (-1 : ℝ) 1 := by
    rintro ⟨θ, t⟩ ⟨⟨h0, x, hx, hxt⟩, -⟩
    have h := ZdS (Zeo l hl hx) θ
    have hc := Real.abs_cos_le_one θ
    have hs := Real.abs_sin_le_one θ
    have h' := abs_le.1 (h.trans (by linarith : (|Real.cos θ| + |Real.sin θ|) / 2 <= 1))
    simp only at hxt h0
    rw [hxt] at h'
    exact ⟨h0, h'⟩
  refine ((measure_mono hsub).trans_lt ?_).ne
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
lemma Zjt (l l' : SP) (hl : Zae (Zah l)) (hl' : Zae (Zah l')) :
    marks.real ({z | ZaE l z} ∩ {z | ZaE l' z}) <=
      volume.real (Zbp (reg l) ∩ Zbp (reg l')) := by
  refine ENNReal.toReal_mono (Zju l hl _) ?_
  have hset : {z : Draw | ZaE l' z} =
      {q : ℝ × ℝ | ZbT l' q.1 < q.2 /\ q.2 < Zb6 l' q.1} ×ˢ (Set.univ : Set Bool) := by
    ext z; simp [Zbl l' hl' z]
  have hm : MeasurableSet {q : ℝ × ℝ | ZbT l' q.1 < q.2 /\ q.2 < Zb6 l' q.1} :=
    (Yk ((ZdC l' hl').measurable.comp measurable_fst) measurable_snd).inter
      (Yk measurable_snd ((Zdw l' hl').measurable.comp measurable_fst))
  rw [Set.inter_comm, <- Measure.restrict_apply (Zbb l' hl'), Ze7 l hl, hset,
    Measure.prod_prod, measure_univ, mul_one, Measure.smul_apply, Measure.restrict_apply hm,
    smul_eq_mul]
  calc ENNReal.ofReal (1 / 4) * volume ({q : ℝ × ℝ | ZbT l' q.1 < q.2 /\ q.2 < Zb6 l' q.1} ∩ K_H l) <=
        1 * volume ({q : ℝ × ℝ | ZbT l' q.1 < q.2 /\ q.2 < Zb6 l' q.1} ∩ K_H l) := by
        gcongr
        exact ENNReal.ofReal_le_one.2 (by norm_num)
    _ <= volume (Zbp (reg l) ∩ Zbp (reg l')) := by
        rw [one_mul]
        apply measure_mono
        rintro ⟨θ, t⟩ ⟨⟨h1, h2⟩, h0, h3, h4⟩
        exact ⟨Zg0 l hl θ t h0 h3 h4, Zg0 l' hl' θ t h0 h1 h2⟩
theorem ZhY (M β : ℝ) (hβ : 0 < β) (hβ1 : β <= 1) :
    ∃ C : ℝ, 0 < C /\ ∀ X : List SP, ZbP M X ->
      (X.map (fun l => (X.map (fun l' => (Zam (reg l)) ^ β * (Zam (reg l')) ^ β *
        marks.real ({z | ZaE l z} ∩ {z | ZaE l' z}))).sum)).sum <=
      C * (1 + (X.map (fun l => (Zam (reg l)) ^ β)).sum) ^ (4 / 5 : ℝ) *
        (X.map (fun l => (Zam (reg l)) ^ (1 + β))).sum := by
  obtain ⟨cf, hcf, hfat⟩ := fat M
  obtain ⟨C, hC, hpack⟩ := Zit (max 1 (1 / cf)) β (le_max_left _ _) hβ hβ1
  refine ⟨C, hC, ?_⟩
  intro X hX
  have hG : ∀ i : Fin X.length, Good X[i.1] := fun i => (hX.1 _ (List.getElem_mem i.2)).1
  have hV : ∀ i : Fin X.length, Vf X[i.1] <= M := fun i => (hX.1 _ (List.getElem_mem i.2)).2.le
  have hp := List.pairwise_iff_getElem.1 hX.2
  have h := hpack (Fin X.length) (fun i => reg X[i.1]) (fun i => Zam (reg X[i.1]))
    (fun i => ⟨Zas _ (hG i).conv, Zg6 _ (hG i).conv⟩)
    (fun i => Zap _ (hG i).conv)
    (fun i x hx y hy => Za9 (Zap _ (hG i).conv) hx hy)
    (fun i => by
      refine le_trans ?_ (hfat _ (hG i) (hV i))
      have hR : 0 < max 1 (1 / cf) := lt_of_lt_of_le one_pos (le_max_left _ _)
      rw [div_le_iff₀ hR]
      have h1 : 1 <= cf * max 1 (1 / cf) := by
        calc 1 = cf * (1 / cf) := by field_simp
          _ <= _ := Ya (le_max_right _ _) hcf.le
      nlinarith [sq_nonneg (Zam (reg X[i.1]))])
    (fun i j hij => by
      rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : i.1 ≠ j.1) with h | h
      . exact hp i.1 j.1 i.2 j.2 h
      . rw [Set.inter_comm]
        exact hp j.1 i.1 j.2 i.2 h)
  simp only [<- Fin.sum_univ_fun_getElem]
  refine le_trans ?_ h
  apply Ye
  intro i _
  apply Ye
  intro j _
  have h1 := Real.rpow_nonneg (Zas _ (hG i).conv).le β
  have h2 := Real.rpow_nonneg (Zas _ (hG j).conv).le β
  exact Ya (Zjt _ _ (hG i).conv (hG j).conv) (mul_nonneg h1 h2)
def Bf (k : ℕ) (l : SP) : ℝ := ∑ j ∈ Finset.range k, (Top^[j] (fun _ => 1)) l
def Psi (M C1 : ℝ) (k : ℕ) (l : SP) : ℝ := M + C1 * Bf k l - Vf l
def Ff (M C1 : ℝ) (k : ℕ) (β : ℝ) (l : SP) : ℝ := max 0 ((Zam (reg l)) ^ β * Psi M C1 k l)
lemma Zfw (k : ℕ) : Measurable (Bf k) := by
  have h : Bf k = ∑ j ∈ Finset.range k, (Top^[j] (fun _ => 1)) := by
    funext l; simp only [Bf, Finset.sum_apply]
  rw [h]
  have h2 : (∑ j ∈ Finset.range k, (Top^[j] (fun _ => 1))) = fun l => ∑ j ∈ Finset.range k, (Top^[j] (fun _ => 1)) l := by
    funext l; simp only [Finset.sum_apply]
  rw [h2]
  exact Finset.measurable_sum _ (fun j _ => (Zcq j).1)
lemma Zf0 (k : ℕ) (hk : 1 <= k) (l : SP) (hl : Good l) : 1 <= Bf k l /\ Bf k l <= 2 ^ k := by
  constructor
  . have h : (Top^[0] (fun _ => 1)) l <= Bf k l :=
      Finset.single_le_sum (f := fun j => (Top^[j] (fun _ => 1)) l)
        (fun j _ => le_trans zero_le_one ((Zcq j).2.1 l hl).1) (Finset.mem_range.mpr hk)
    simpa using h
  . have h : Bf k l <= ∑ j ∈ Finset.range k, (2 : ℝ) ^ j := Ye (fun j _ => ((Zcq j).2.1 l hl).2)
    have h2 : ∑ j ∈ Finset.range k, (2 : ℝ) ^ j = 2 ^ k - 1 := by
      rw [geom_sum_eq (by norm_num)]; norm_num
    linarith
lemma ZcV (M C1 : ℝ) (k : ℕ) (β : ℝ) : Measurable (Ff M C1 k β) := by
  refine measurable_const.max ((ZcQ.pow_const β).mul ?_)
  exact (measurable_const.add (measurable_const.mul (Zfw k))).sub Zd5
lemma ZbU (l : SP) : 0 <= Vf l := by
  unfold Vf
  refine Yj (fun i _ => Yj (fun j _ => ?_))
  split_ifs
  . exact Real.sqrt_nonneg _
  . exact le_rfl
lemma ZcG (l : SP) (hl : Good l) :
    IntegrableOn (fun z => Zaj Vf l z) {z | ZaE l z} marks := by
  have h1 := (ZiL l hl true).integrableOn (s := {z | ZaE l z})
  have h2 := (ZiL l hl false).integrableOn (s := {z | ZaE l z})
  refine (h1.add h2).congr ?_
  filter_upwards [ae_restrict_mem (Zbb l hl.conv)] with z hz
  have hz' : ZaE l z := hz
  simp only [Zaj, Fintype.sum_bool, Pi.add_apply, hz', true_and]
lemma ZiA (k : ℕ) (l : SP) (hl : Good l) :
    ∫ z in {z | ZaE l z}, Zaj (Bf k) l z ∂marks =
      Zam (reg l) / 4 * (Bf k l + (Top^[k] (fun _ => 1)) l - 1) := by
  have hs := Zas l hl.conv
  have hT : ∀ j, ∫ z in {z | ZaE l z}, Zaj (Top^[j] (fun _ => 1)) l z ∂marks =
      Zam (reg l) / 4 * (Top^[j + 1] (fun _ => 1)) l := by
    intro j
    rw [Function.iterate_succ_apply' Top j]
    unfold Top; field_simp
  have hsum : ∀ z, Zaj (Bf k) l z = ∑ j ∈ Finset.range k, Zaj (Top^[j] (fun _ => 1)) l z := by
    intro z
    unfold Zaj Bf
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    split_ifs
    . rfl
    . simp
  simp_rw [hsum]
  rw [integral_finsetSum]
  . simp_rw [hT]
    rw [<- Finset.mul_sum]
    congr 1
    have h1 := Finset.sum_range_succ (fun j => (Top^[j] (fun _ => 1)) l) k
    have h2 := Finset.sum_range_succ' (fun j => (Top^[j] (fun _ => 1)) l) k
    have h3 : (Top^[0] (fun _ => 1)) l = 1 := by simp
    unfold Bf
    rw [h3] at h2
    linarith
  . intro j _
    refine ZaU (Zcq j).1 (A := 2 ^ j) (by positivity) ?_ l hl
    intro l' hl'
    have := (Zcq j).2.1 l' hl'
    exact abs_le.mpr ⟨by linarith [this.1, pow_pos (two_pos : (0:ℝ) < 2) j], this.2⟩
lemma ZdW (M C1 : ℝ) (k : ℕ) (β : ℝ) (l : SP) (z : Draw) (hh : ZaE l z) (hg : gp l z) :
    ((ZbC M z l).map (Ff M C1 k β)).sum =
      ∑ h : Bool, if ZaW (cut h z l) /\ Vf (cut h z l) < M then Ff M C1 k β (cut h z l) else 0 := by
  unfold ZbC
  rw [if_pos ⟨hh, hg⟩]
  by_cases h1 : ZaW (cut true z l) /\ Vf (cut true z l) < M <;>
    by_cases h2 : ZaW (cut false z l) /\ Vf (cut false z l) < M <;> simp [h1, h2]
lemma Zcv (M C1 : ℝ) (k : ℕ) (β : ℝ) (l : SP) (z : Draw) (hh : ¬ (ZaE l z /\ gp l z)) :
    ((ZbC M z l).map (Ff M C1 k β)).sum = Ff M C1 k β l := by
  unfold ZbC
  rw [if_neg hh]; simp
lemma Ziz (M C1 : ℝ) (k : ℕ) (β : ℝ) (hk : 1 <= k) (hC1 : 0 < C1) (hM : 0 < M) (hβ : 0 < β)
    (l : SP) (hl : Good l) (hV : Vf l < M) (z : Draw) (hh : ZaE l z) (hg : gp l z) :
    (Zam (reg l)) ^ β * ((M - Vf l) * (Zaj (fun _ => 1) l z - 1) + C1 * (Zaj (Bf k) l z - Bf k l)
        - (Zaj Vf l z - Vf l * Zaj (fun _ => 1) l z)
        - (C1 * 2 ^ k) * Zaj (fun l' => if M <= Vf l' then 1 else 0) l z
        - (M + C1 * 2 ^ k) * ∑ h : Bool, (1 - (Zam (reg (cut h z l)) / Zam (reg l)) ^ β)) <=
      ((ZbC M z l).map (Ff M C1 k β)).sum - Ff M C1 k β l := by
  have hs := Zas l hl.conv
  have hsb : 0 < (Zam (reg l)) ^ β := Yf hs β
  have hBl := Zf0 k hk l hl
  have hFl : Ff M C1 k β l = (Zam (reg l)) ^ β * Psi M C1 k l := by
    unfold Ff
    refine max_eq_right (mul_nonneg hsb.le ?_)
    unfold Psi; nlinarith
  rw [ZdW M C1 k β l z hh hg, hFl]
  have hD : 0 < C1 * 2 ^ k := by positivity
  have hone : ∀ h : Bool, (Zam (reg l)) ^ β * ((if ZaW (cut h z l) then Psi M C1 k (cut h z l) else 0)
      - (C1 * 2 ^ k) * (if ZaW (cut h z l) then (if M <= Vf (cut h z l) then 1 else 0) else 0)
      - (M + C1 * 2 ^ k) * (1 - (Zam (reg (cut h z l)) / Zam (reg l)) ^ β)) <=
      if ZaW (cut h z l) /\ Vf (cut h z l) < M then Ff M C1 k β (cut h z l) else 0 := by
    intro h
    have hx0 : 0 <= Zam (reg (cut h z l)) := Zbg (Zap _ (Zbh l hl.conv z hg hh h))
    have hx1 : (Zam (reg (cut h z l)) / Zam (reg l)) ^ β <= 1 :=
      Real.rpow_le_one (div_nonneg hx0 hs.le) ((div_le_one hs).mpr (ZaN l hl.conv z hg hh h)) hβ.le
    have hx2 : 0 <= (Zam (reg (cut h z l)) / Zam (reg l)) ^ β := Real.rpow_nonneg (div_nonneg hx0 hs.le) β
    have hmd : 0 <= (M + C1 * 2 ^ k) * (1 - (Zam (reg (cut h z l)) / Zam (reg l)) ^ β) :=
      mul_nonneg (by linarith) (by linarith)
    by_cases hk1 : ZaW (cut h z l)
    . have hG := ZaO l hl z hg hh h hk1
      have hB := Zf0 k hk _ hG
      have hV0 := ZbU (cut h z l)
      by_cases hk2 : Vf (cut h z l) < M
      . rw [if_pos (show ZaW (cut h z l) /\ Vf (cut h z l) < M from ⟨hk1, hk2⟩)]
        simp only [if_pos hk1, if_neg (not_le.mpr hk2)]
        have hP0 : 0 <= Psi M C1 k (cut h z l) := by unfold Psi; nlinarith
        have hP1 : Psi M C1 k (cut h z l) <= M + C1 * 2 ^ k := by
          unfold Psi; nlinarith [Ya hB.2 hC1.le]
        have hsp : (Zam (reg (cut h z l))) ^ β = (Zam (reg l)) ^ β * (Zam (reg (cut h z l)) / Zam (reg l)) ^ β := by
          rw [Real.div_rpow hx0 hs.le]; field_simp
        have hF : Ff M C1 k β (cut h z l) = (Zam (reg l)) ^ β * ((Zam (reg (cut h z l)) / Zam (reg l)) ^ β * Psi M C1 k (cut h z l)) := by
          unfold Ff
          rw [max_eq_right (mul_nonneg (Real.rpow_nonneg hx0 β) hP0), hsp]; ring
        rw [hF]
        refine Ya ?_ hsb.le
        nlinarith [mul_nonneg (sub_nonneg.mpr hP1) (sub_nonneg.mpr hx1)]
      . rw [if_neg (show ¬ (ZaW (cut h z l) /\ Vf (cut h z l) < M) from fun h' => hk2 h'.2)]
        simp only [if_pos hk1, if_pos (not_lt.mp hk2)]
        refine Yh hsb.le ?_
        have hP1 : Psi M C1 k (cut h z l) <= C1 * 2 ^ k := by
          unfold Psi; nlinarith [Ya hB.2 hC1.le]
        linarith
    . rw [if_neg (show ¬ (ZaW (cut h z l) /\ Vf (cut h z l) < M) from fun h' => hk1 h'.1)]
      simp only [if_neg hk1]
      refine Yh hsb.le ?_
      linarith
  have h1 := hone true
  have h2 := hone false
  have hsplit : ∀ h : Bool, (if ZaW (cut h z l) then Psi M C1 k (cut h z l) else 0) =
      M * (if ZaW (cut h z l) then (1:ℝ) else 0) + C1 * (if ZaW (cut h z l) then Bf k (cut h z l) else 0)
        - (if ZaW (cut h z l) then Vf (cut h z l) else 0) := by
    intro h; unfold Psi; split_ifs <;> ring
  rw [hsplit true] at h1
  rw [hsplit false] at h2
  simp only [Zaj, Fintype.sum_bool]
  unfold Psi
  nlinarith [h1, h2]
lemma ZfO (k : ℕ) (l : SP) (hl : Good l) : IntegrableOn (fun z => Zaj (Bf k) l z) {z | ZaE l z} marks := by
  refine ZaU (Zfw k) (A := ∑ j ∈ Finset.range k, (2 : ℝ) ^ j) (Yj fun _ _ => by positivity) ?_ l hl
  intro l' hl'
  have h0 : 0 <= Bf k l' := Yj (fun j _ => le_trans zero_le_one ((Zcq j).2.1 l' hl').1)
  rw [abs_of_nonneg h0]
  exact Ye (fun j _ => ((Zcq j).2.1 l' hl').2)
lemma Zd4 {f : SP -> ℝ} (l : SP) (z : Draw) (hf : ∀ h, ZaW (cut h z l) -> 0 <= f (cut h z l)) :
    0 <= Zaj f l z := by
  unfold Zaj
  refine Yj (fun h _ => ?_)
  split_ifs with hk
  . exact hf h hk
  . exact le_rfl
lemma Zb5 {f g : SP -> ℝ} (l : SP) (z : Draw) (hf : ∀ h, ZaW (cut h z l) -> f (cut h z l) <= g (cut h z l)) :
    Zaj f l z <= Zaj g l z := by
  unfold Zaj
  refine Ye (fun h _ => ?_)
  split_ifs with hk
  . exact hf h hk
  . exact le_rfl
lemma ZfI (l : SP) (z : Draw) : Zaj (fun _ => 1) l z <= 2 := by
  unfold Zaj
  rw [Fintype.sum_bool]
  split_ifs <;> norm_num
lemma ZgO (M : ℝ) : Measurable (fun l' : SP => if M <= Vf l' then (1:ℝ) else 0) :=
  Measurable.ite (measurableSet_le Yb Zd5) Yb Yb
lemma ZeE (M : ℝ) (l : SP) (hl : Good l) :
    IntegrableOn (fun z => Zaj (fun l' => if M <= Vf l' then (1:ℝ) else 0) l z) {z | ZaE l z} marks := by
  refine ZaU (ZgO M) (A := 1) zero_le_one ?_ l hl
  intro l' _
  split_ifs <;> norm_num
lemma ZgW (l : SP) (hl : Good l) :
    IntegrableOn (fun z => Zaj (fun l' => max (Vf l' - Vf l) 0) l z) {z | ZaE l z} marks := by
  have h1 := ZcG l hl
  refine h1.mono' ((Zbo ((Zd5.sub_const _).max Yb) l).aestronglyMeasurable) ?_
  refine Yc (fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Zd4 l z (fun h _ => le_max_right _ _))]
  refine Zb5 l z (fun h _ => max_le ?_ (ZbU _))
  linarith [ZbU l]
lemma Zjj (C' : ℝ) (hC' : 0 < C') (hup : ∀ l, Good l ->
      ∫ z in {z | ZaE l z}, Zaj (fun l' => max (Vf l' - Vf l) 0) l z ∂marks <= Zam (reg l) * (C' * Real.sqrt (1 + Vf l)))
    (M : ℝ) (hM : 2 <= M) (l : SP) (hl : Good l) :
    ∫ z in {z | ZaE l z}, Zaj (fun l' => if M <= Vf l' then (1:ℝ) else 0) l z ∂marks <= Zam (reg l) / 2 /\
    (Vf l <= M / 2 -> ∫ z in {z | ZaE l z}, Zaj (fun l' => if M <= Vf l' then (1:ℝ) else 0) l z ∂marks <=
      Zam (reg l) * (2 * C' / Real.sqrt M)) := by
  haveI : IsProbabilityMeasure marks := Zak
  have hs := Zas l hl.conv
  have hM0 : 0 < M := by linarith
  constructor
  . have h1 : ∫ z in {z | ZaE l z}, Zaj (fun l' => if M <= Vf l' then (1:ℝ) else 0) l z ∂marks <=
        ∫ z in {z | ZaE l z}, (2 : ℝ) ∂marks := by
      refine integral_mono (ZeE M l hl) (integrable_const _) (fun z => ?_)
      refine le_trans (Zb5 (g := fun _ => 1) l z (fun h _ => ?_)) (ZfI l z)
      split_ifs <;> norm_num
    rw [setIntegral_const, Zcy l hl.conv, smul_eq_mul] at h1
    linarith
  . intro hV
    have h1 : ∫ z in {z | ZaE l z}, Zaj (fun l' => if M <= Vf l' then (1:ℝ) else 0) l z ∂marks <=
        ∫ z in {z | ZaE l z}, (2 / M) * Zaj (fun l' => max (Vf l' - Vf l) 0) l z ∂marks := by
      refine integral_mono (ZeE M l hl) ((ZgW l hl).const_mul _) (fun z => ?_)
      have h2 : (2 / M) * Zaj (fun l' => max (Vf l' - Vf l) 0) l z = Zaj (fun l' => (2 / M) * max (Vf l' - Vf l) 0) l z := by
        unfold Zaj
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun h _ => ?_)
        split_ifs <;> simp
      show Zaj _ l z <= (2 / M) * Zaj _ l z
      rw [h2]
      refine Zb5 l z (fun h _ => ?_)
      split_ifs with h3
      . have h4 : M / 2 <= max (Vf (cut h z l) - Vf l) 0 := le_trans (by linarith) (le_max_left _ _)
        calc (1:ℝ) = (2 / M) * (M / 2) := by field_simp
          _ <= _ := Ya h4 (by positivity)
      . exact mul_nonneg (by positivity) (le_max_right _ _)
    rw [Yi] at h1
    have h5 := hup l hl
    have hsq : Real.sqrt (1 + Vf l) <= Real.sqrt M := Real.sqrt_le_sqrt (by linarith)
    have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM0
    have h6 : (2 / M) * (Zam (reg l) * (C' * Real.sqrt M)) = Zam (reg l) * (2 * C' / Real.sqrt M) := by
      have : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM0.le
      field_simp
      nlinarith
    calc _ <= _ := h1
      _ <= (2 / M) * (Zam (reg l) * (C' * Real.sqrt M)) := by
          refine Ya (h5.trans ?_) (by positivity)
          exact Ya (Ya hsq hC'.le) hs.le
      _ = _ := h6
lemma ZgF (β : ℝ) (hβ : 0 < β) (l : SP) (hl : Good l) :
    IntegrableOn (fun z => ∑ h : Bool, (1 - (Zam (reg (cut h z l)) / Zam (reg l)) ^ β)) {z | ZaE l z} marks := by
  haveI : IsProbabilityMeasure marks := Zak
  have hs := Zas l hl.conv
  have hfin : IsFiniteMeasure (marks.restrict {z | ZaE l z}) := inferInstance
  refine Integrable.of_bound (C := 2) ?_ ?_
  . refine (Finset.measurable_sum _ (fun h _ => measurable_const.sub ?_)).aestronglyMeasurable
    exact ((ZcQ.comp (Ze6 h l)).div_const _).pow_const β
  . filter_upwards [Zd6 l, ae_restrict_mem (Zbb l hl.conv)] with z hg hh
    have hone : ∀ h : Bool, 0 <= (Zam (reg (cut h z l)) / Zam (reg l)) ^ β /\ (Zam (reg (cut h z l)) / Zam (reg l)) ^ β <= 1 := by
      intro h
      have hx0 : 0 <= Zam (reg (cut h z l)) := Zbg (Zap _ (Zbh l hl.conv z hg hh h))
      exact ⟨Real.rpow_nonneg (div_nonneg hx0 hs.le) β, Real.rpow_le_one (div_nonneg hx0 hs.le)
        ((div_le_one hs).mpr (ZaN l hl.conv z hg hh h)) hβ.le⟩
    rw [Real.norm_eq_abs, Fintype.sum_bool, abs_le]
    constructor <;> linarith [(hone true).1, (hone true).2, (hone false).1, (hone false).2]
def Gf (M C1 : ℝ) (k : ℕ) (β : ℝ) (l : SP) (z : Draw) : ℝ := ((ZbC M z l).map (Ff M C1 k β)).sum - Ff M C1 k β l
lemma Zdo (M C1 : ℝ) (k : ℕ) (β : ℝ) (hk : 1 <= k) (hC1 : 0 < C1) (hM : 0 < M) (l : SP) (hl : Good l) :
    0 <= Ff M C1 k β l /\ Ff M C1 k β l <= (M + C1 * 2 ^ k) * (Zam (reg l)) ^ β /\
      (Vf l < M -> C1 * (Zam (reg l)) ^ β <= Ff M C1 k β l) := by
  have hs := Zas l hl.conv
  have hsb : 0 < (Zam (reg l)) ^ β := Yf hs β
  have hB := Zf0 k hk l hl
  have hV0 := ZbU l
  have hP1 : Psi M C1 k l <= M + C1 * 2 ^ k := by
    unfold Psi; nlinarith [Ya hB.2 hC1.le]
  refine ⟨le_max_left _ _, max_le (by positivity) ?_, fun hV => ?_⟩
  . rw [mul_comm]; exact Yd hP1 hsb.le
  . refine le_trans ?_ (le_max_right _ _)
    rw [mul_comm]
    refine Ya ?_ hsb.le
    unfold Psi; nlinarith [Ya hB.1 hC1.le]
lemma ZfE (M C1 : ℝ) (k : ℕ) (β : ℝ) (hk : 1 <= k) (hC1 : 0 < C1) (hM : 0 < M) (hβ : 0 < β) (l : SP) (hl : Good l)
    (z : Draw) (hh : ZaE l z) (hg : gp l z) :
    0 <= ((ZbC M z l).map (Ff M C1 k β)).sum /\
    ((ZbC M z l).map (Ff M C1 k β)).sum <= 2 * (M + C1 * 2 ^ k) * (Zam (reg l)) ^ β := by
  have hs := Zas l hl.conv
  have hsb : 0 < (Zam (reg l)) ^ β := Yf hs β
  rw [ZdW M C1 k β l z hh hg]
  have hD : 0 < C1 * 2 ^ k := by positivity
  have h1 : ∀ h : Bool, 0 <= (if ZaW (cut h z l) /\ Vf (cut h z l) < M then Ff M C1 k β (cut h z l) else 0) /\
      (if ZaW (cut h z l) /\ Vf (cut h z l) < M then Ff M C1 k β (cut h z l) else 0) <= (M + C1 * 2 ^ k) * (Zam (reg l)) ^ β := by
    intro h
    split_ifs with hk1
    . have hG := ZaO l hl z hg hh h hk1.1
      have hb := Zdo M C1 k β hk hC1 hM _ hG
      refine ⟨hb.1, hb.2.1.trans (Ya ?_ (by linarith))⟩
      exact Real.rpow_le_rpow (Zas _ hG.conv).le (ZaN l hl.conv z hg hh h) hβ.le
    . exact ⟨le_rfl, by positivity⟩
  rw [Fintype.sum_bool]
  constructor <;> linarith [(h1 true).1, (h1 true).2, (h1 false).1, (h1 false).2]
lemma Zhx (M C1 : ℝ) (k : ℕ) (β : ℝ) (hk : 1 <= k) (hC1 : 0 < C1) (hM : 0 < M) (hβ : 0 < β) (l : SP) (hl : Good l) (z : Draw) :
    |Gf M C1 k β l z| <= if ZaE l z then 2 * (M + C1 * 2 ^ k) * (Zam (reg l)) ^ β else 0 := by
  have hs := Zas l hl.conv
  have hsb : 0 < (Zam (reg l)) ^ β := Yf hs β
  have hD : 0 < C1 * 2 ^ k := by positivity
  have hP : 0 < (M + C1 * 2 ^ k) * (Zam (reg l)) ^ β := by positivity
  have hF := Zdo M C1 k β hk hC1 hM l hl
  unfold Gf
  by_cases hhg : ZaE l z /\ gp l z
  . have hb := ZfE M C1 k β hk hC1 hM hβ l hl z hhg.1 hhg.2
    rw [if_pos hhg.1, abs_le]
    constructor <;> linarith [hb.1, hb.2, hF.1, hF.2.1]
  . rw [Zcv M C1 k β l z hhg, sub_self, abs_zero]
    split_ifs
    . linarith
    . exact le_rfl
lemma Zes (M C1 : ℝ) (k : ℕ) (β : ℝ) (l : SP) :
    Measurable (fun z => ((ZbC M z l).map (Ff M C1 k β)).sum) := by
  have hF := ZcV M C1 k β
  have hpair : Measurable (fun z : Draw => (l, z)) := measurable_const.prodMk measurable_id
  have h1 : (fun z => ((ZbC M z l).map (Ff M C1 k β)).sum) = fun z => if ZaE l z /\ gp l z then
      ∑ h : Bool, (if ZaW (cut h z l) /\ Vf (cut h z l) < M then Ff M C1 k β (cut h z l) else 0) else Ff M C1 k β l := by
    funext z
    split_ifs with hh
    . exact ZdW M C1 k β l z hh.1 hh.2
    . exact Zcv M C1 k β l z hh
  rw [h1]
  refine Measurable.ite ((hpair ZcP).inter (hpair ZeC)) ?_ Yb
  refine Finset.measurable_sum _ (fun h _ => ?_)
  have hc := Ze6 h l
  exact Measurable.ite (hc (Zex.inter (Yk Zd5 Yb))) (hF.comp hc) Yb
lemma Zhm (M C1 : ℝ) (k : ℕ) (β : ℝ) (hk : 1 <= k) (hC1 : 0 < C1) (hM : 0 < M) (hβ : 0 < β) (l : SP) (hl : Good l) :
    Integrable (Gf M C1 k β l) marks := by
  haveI : IsProbabilityMeasure marks := Zak
  have hs := Zas l hl.conv
  have hsb : 0 < (Zam (reg l)) ^ β := Yf hs β
  refine Integrable.of_bound (C := 2 * (M + C1 * 2 ^ k) * (Zam (reg l)) ^ β) ((Zes M C1 k β l).sub_const _).aestronglyMeasurable
    (Yc (fun z => ?_))
  refine (Zhx M C1 k β hk hC1 hM hβ l hl z).trans ?_
  split_ifs
  . exact le_rfl
  . positivity
lemma Ziv (M C1 : ℝ) (k : ℕ) (β : ℝ) (l : SP) :
    ∫ z, Gf M C1 k β l z ∂marks = ∫ z in {z | ZaE l z}, Gf M C1 k β l z ∂marks := by
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => ?_)
  unfold Gf
  rw [Zcv M C1 k β l z (fun h => hz h.1), sub_self]
set_option maxHeartbeats 1600000 in
theorem Zig : ∃ M C1 : ℝ, ∃ k : ℕ, ∃ β0 : ℝ, Vf ZaM < M /\ 0 < C1 /\ 1 <= k /\ 0 < M /\ 0 < β0 /\ β0 <= 1 /\
    ∀ β, 0 < β -> β <= β0 -> ∀ l, Good l -> Vf l < M ->
      (Zam (reg l)) ^ (1 + β) <= ∫ z, Gf M C1 k β l z ∂marks := by
  haveI : IsProbabilityMeasure marks := Zak
  obtain ⟨c, C, hc, hC, hdr⟩ := ZiE
  obtain ⟨C', hC', hup⟩ := ZjW
  set M1 : ℝ := (C + 3) / c with hM1
  obtain ⟨k0, p, hp, hgain0⟩ := ZjR M1
  obtain ⟨k, hk, hgain⟩ : ∃ k : ℕ, 1 <= k /\ ∀ l, Good l -> Vf l <= M1 -> 1 + p <= (Top^[k] (fun _ => 1)) l := by
    refine ⟨k0 + 1, by omega, fun l hl hV => (hgain0 l hl hV).trans ((Zcq k0).2.2 l hl)⟩
  set C1 : ℝ := 4 * (C + 3) / p with hC1
  have hC1p : 0 < C1 := by positivity
  set D : ℝ := C1 * 2 ^ k with hD
  have hDp : 0 < D := by positivity
  set M : ℝ := 2 + Vf ZaM + (2 * C' * D) ^ 2 + 2 * ((C + D / 2 + 2) / c) with hM
  have hV0 := ZbU ZaM
  have hM2 : 2 <= M := by
      have : 0 < 2 * ((C + D / 2 + 2) / c) := by positivity
      nlinarith [sq_nonneg (2 * C' * D)]
  have hMsq : Vf ZaM < M := by
      have : 0 < 2 * ((C + D / 2 + 2) / c) := by positivity
      nlinarith [sq_nonneg (2 * C' * D)]
  have hMD : D * (2 * C' / Real.sqrt M) <= 1 := by
    have h1 : 2 * C' * D <= Real.sqrt M := by
      refine Real.le_sqrt_of_sq_le ?_
      have : 0 < 2 * ((C + D / 2 + 2) / c) := by positivity
      linarith
    have h2 : 0 < Real.sqrt M := Real.sqrt_pos.mpr (by linarith)
    rw [<- mul_div_assoc, div_le_one h2]; linarith
  have hMc : C + D / 2 + 2 <= c * (M / 2) := by
    have h1 : (C + D / 2 + 2) / c <= M / 2 := by nlinarith [sq_nonneg (2 * C' * D)]
    rwa [div_le_iff₀ hc, mul_comm] at h1
  have hMp : 0 < M := by linarith
  obtain ⟨β0, hβ0, hβ01, hloss⟩ := Zji (1 / (M + D)) (by positivity)
  refine ⟨M, C1, k, β0, hMsq, hC1p, hk, hMp, hβ0, hβ01, fun β hβ hββ l hl hV => ?_⟩
  have hs := Zas l hl.conv
  have hsb : 0 < (Zam (reg l)) ^ β := Yf hs β
  rw [Ziv, Real.rpow_add hs, Real.rpow_one, mul_comm]
  have i1 : IntegrableOn (fun z => Zaj (fun _ => (1:ℝ)) l z) {z | ZaE l z} marks :=
    ZaU Yb (A := 1) zero_le_one (fun _ _ => by simp) l hl
  have i2 := ZfO k l hl
  have i3 := ZcG l hl
  have i4 := ZeE M l hl
  have i5 := ZgF β hβ l hl
  have ic : ∀ a : ℝ, IntegrableOn (fun _ : Draw => a) {z | ZaE l z} marks := fun a => integrable_const a
  have e1 : ∫ z in {z | ZaE l z}, (1 : ℝ) ∂marks = Zam (reg l) / 4 := by
    rw [setIntegral_const, Zcy l hl.conv]; simp
  have e2 := Zds l hl
  have e3 := ZiA k l hl
  have e4 := hdr l hl
  have e4' : ∫ z in {z | ZaE l z}, Zaj (fun l' => Vf l' - Vf l) l z ∂marks =
      (∫ z in {z | ZaE l z}, Zaj Vf l z ∂marks) - Vf l * ∫ z in {z | ZaE l z}, Zaj (fun _ => (1:ℝ)) l z ∂marks := by
    rw [<- Yi, <- integral_sub i3 (i1.const_mul _)]
    refine integral_congr_ae (Yc (fun z => ?_))
    simp only [Zaj, Fintype.sum_bool]
    split_ifs <;> ring
  have e5 := Zjj C' hC' hup M hM2 l hl
  have e6 := hloss β hβ hββ l hl
  set I1 := ∫ z in {z | ZaE l z}, Zaj (fun _ => (1:ℝ)) l z ∂marks
  set I2 := ∫ z in {z | ZaE l z}, Zaj (Bf k) l z ∂marks
  set I3 := ∫ z in {z | ZaE l z}, Zaj Vf l z ∂marks
  set I4 := ∫ z in {z | ZaE l z}, Zaj (fun l' => if M <= Vf l' then (1:ℝ) else 0) l z ∂marks
  set I5 := ∫ z in {z | ZaE l z}, (∑ h : Bool, (1 - (Zam (reg (cut h z l)) / Zam (reg l)) ^ β)) ∂marks
  set T := (Top^[k] (fun _ => 1)) l with hT
  have hTb := (Zcq k).2.1 l hl
  have key : (Zam (reg l)) ^ β * ((M - Vf l) * (I1 - Zam (reg l) / 4) + C1 * (I2 - Bf k l * (Zam (reg l) / 4))
      - (I3 - Vf l * I1) - D * I4 - (M + D) * I5) <= ∫ z in {z | ZaE l z}, Gf M C1 k β l z ∂marks := by
    have iR : IntegrableOn (fun z => (Zam (reg l)) ^ β * ((M - Vf l) * (Zaj (fun _ => 1) l z - 1) + C1 * (Zaj (Bf k) l z - Bf k l)
        - (Zaj Vf l z - Vf l * Zaj (fun _ => 1) l z)
        - (C1 * 2 ^ k) * Zaj (fun l' => if M <= Vf l' then 1 else 0) l z
        - (M + C1 * 2 ^ k) * ∑ h : Bool, (1 - (Zam (reg (cut h z l)) / Zam (reg l)) ^ β))) {z | ZaE l z} marks :=
      ((((((i1.sub (ic 1)).const_mul _).add ((i2.sub (ic _)).const_mul _)).sub (i3.sub (i1.const_mul _))).sub
        (i4.const_mul _)).sub (i5.const_mul _)).const_mul _
    have hle := integral_mono_ae iR (Zhm M C1 k β hk hC1p hMp hβ l hl).integrableOn ?_
    . refine le_trans (le_of_eq ?_) hle
      rw [Yi, integral_sub, integral_sub, integral_sub, integral_add, Yi, Yi,
        Yi, Yi, integral_sub i1 (ic 1), integral_sub i2 (ic _), integral_sub i3 (i1.const_mul _),
        Yi, e1, setIntegral_const, Zcy l hl.conv, smul_eq_mul]
      . ring
      . exact (i1.sub (ic 1)).const_mul _
      . exact (i2.sub (ic _)).const_mul _
      . exact ((i1.sub (ic 1)).const_mul _).add ((i2.sub (ic _)).const_mul _)
      . exact i3.sub (i1.const_mul _)
      . exact (((i1.sub (ic 1)).const_mul _).add ((i2.sub (ic _)).const_mul _)).sub (i3.sub (i1.const_mul _))
      . exact i4.const_mul _
      . exact ((((i1.sub (ic 1)).const_mul _).add ((i2.sub (ic _)).const_mul _)).sub (i3.sub (i1.const_mul _))).sub (i4.const_mul _)
      . exact i5.const_mul _
    . filter_upwards [Zd6 l, ae_restrict_mem (Zbb l hl.conv)] with z hg hh
      exact Ziz M C1 k β hk hC1p hMp hβ l hl hV z hh hg
  refine le_trans ?_ key
  refine Ya ?_ hsb.le
  rw [e4'] at e4
  have h5 : (M + D) * I5 <= Zam (reg l) := by
    calc _ <= (M + D) * (1 / (M + D) * Zam (reg l)) := Ya e6 (by positivity)
      _ = _ := by field_simp
  have h1 : 0 <= (M - Vf l) * (I1 - Zam (reg l) / 4) := mul_nonneg (by linarith) (by linarith)
  have h2 : C1 * (I2 - Bf k l * (Zam (reg l) / 4)) = C1 * (T - 1) * (Zam (reg l) / 4) := by rw [e3]; ring
  have h2' : 0 <= C1 * (T - 1) * (Zam (reg l) / 4) := by
    refine mul_nonneg (mul_nonneg hC1p.le ?_) (by positivity)
    linarith [hTb.1]
  by_cases hVM : Vf l <= M / 2
  . have h4 : D * I4 <= Zam (reg l) := by
      calc _ <= D * (Zam (reg l) * (2 * C' / Real.sqrt M)) := Ya (e5.2 hVM) hDp.le
        _ = Zam (reg l) * (D * (2 * C' / Real.sqrt M)) := by ring
        _ <= Zam (reg l) * 1 := Ya hMD hs.le
        _ = _ := mul_one _
    by_cases hV1 : Vf l <= M1
    . have hg := hgain l hl hV1
      have h6 : (C + 3) * Zam (reg l) <= C1 * (T - 1) * (Zam (reg l) / 4) := by
        have h7 : 4 * (C + 3) <= C1 * (T - 1) := by
          calc 4 * (C + 3) = C1 * p := by rw [hC1]; field_simp
            _ <= _ := Ya (by linarith) hC1p.le
        have h9 := Yd h7 (by positivity : 0 <= Zam (reg l) / 4)
        linarith
      have h8 : 0 <= Zam (reg l) * (c * Vf l) := mul_nonneg hs.le (mul_nonneg hc.le (ZbU l))
      linarith
    . have h6 : C + 3 <= c * Vf l := by
        have := (not_le.mp hV1).le
        rw [hM1, div_le_iff₀ hc] at this; linarith
      have h7 : Zam (reg l) * (C + 3) <= Zam (reg l) * (c * Vf l) := Ya h6 hs.le
      linarith
  . have h4 : D * I4 <= D * (Zam (reg l) / 2) := Ya e5.1 hDp.le
    have h6 : C + D / 2 + 2 <= c * Vf l := hMc.trans (Ya (not_le.mp hVM).le hc.le)
    have h7 : Zam (reg l) * (C + D / 2 + 2) <= Zam (reg l) * (c * Vf l) := Ya h6 hs.le
    linarith
lemma ZdL {α : Type*} [MeasurableSpace α] (μ : Measure α) (g : SP -> α -> ℝ) : ∀ X : List SP, (∀ l ∈ X, Integrable (g l) μ) ->
    Integrable (fun z => (X.map (fun l => g l z)).sum) μ /\
      ∫ z, (X.map (fun l => g l z)).sum ∂μ = (X.map (fun l => ∫ z, g l z ∂μ)).sum
  | [], _ => by simp
  | a :: X, h => by
    have ih := ZdL μ g X (fun l hl => h l (Yg _ hl))
    have ha := h a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    exact ⟨ha.add ih.1, by rw [integral_add ha ih.1, ih.2]⟩
lemma Ze0 (g : SP -> Draw -> ℝ) : ∀ X : List SP, (∀ l ∈ X, Measurable (g l)) ->
    Measurable (fun z => (X.map (fun l => g l z)).sum)
  | [], _ => by simp
  | a :: X, h => by
    simp only [List.map_cons, List.sum_cons]
    exact (h a List.mem_cons_self).add (Ze0 g X (fun l hl => h l (Yg _ hl)))
lemma ZfC (g : SP -> ℝ) : ∀ X : List SP, |(X.map g).sum| <= (X.map (fun l => |g l|)).sum
  | [] => by simp
  | a :: X => by
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (ZfC g X))
lemma ZdG (f g : SP -> ℝ) (X : List SP) (h : ∀ l ∈ X, f l <= g l) : (X.map f).sum <= (X.map g).sum :=
  List.sum_le_sum h
lemma Zcp (c : ℝ) (f : SP -> ℝ) (X : List SP) : (X.map (fun l => c * f l)).sum = c * (X.map f).sum :=
  List.sum_map_mul_left X f c
lemma Zfd (M : ℝ) (f : SP -> ℝ) (X : List SP) (z : Draw) :
    ((Zbs M X z).map f).sum - (X.map f).sum = (X.map (fun l => ((ZbC M z l).map f).sum - f l)).sum := by
  unfold Zbs
  rw [Zc6]
  induction X with
  | nil => simp
  | cons a X ih => simp only [List.map_cons, List.sum_cons]; linarith
lemma ZeH {M C1 : ℝ} {k : ℕ} {β : ℝ} (hk : 1 <= k) (hC1 : 0 < C1) (hM : 0 < M) (hβ : 0 < β)
    (hd : ∀ l, Good l -> Vf l < M -> (Zam (reg l)) ^ (1 + β) <= ∫ z, Gf M C1 k β l z ∂marks)
    (X : List SP) (hX : ZbP M X) :
    (X.map (fun l => (Zam (reg l)) ^ (1 + β))).sum <=
      ∫ z, (((Zbs M X z).map (Ff M C1 k β)).sum - (X.map (Ff M C1 k β)).sum) ∂marks := by
  haveI : IsProbabilityMeasure marks := Zak
  have h := ZdL marks (fun l z => Gf M C1 k β l z) X (fun l hl => Zhm M C1 k β hk hC1 hM hβ l (hX.1 l hl).1)
  have h2 : ∀ z, ((Zbs M X z).map (Ff M C1 k β)).sum - (X.map (Ff M C1 k β)).sum = (X.map (fun l => Gf M C1 k β l z)).sum :=
    fun z => Zfd M _ X z
  simp_rw [h2]
  rw [h.2]
  exact ZdG _ _ X (fun l hl => hd l (hX.1 l hl).1 (hX.1 l hl).2)
lemma ZhS {M C1 : ℝ} {k : ℕ} {β : ℝ} (hk : 1 <= k) (hC1 : 0 < C1) (hM : 0 < M) (hβ : 0 < β)
    (X : List SP) (hX : ZbP M X) :
    ∫ z, (((Zbs M X z).map (Ff M C1 k β)).sum - (X.map (Ff M C1 k β)).sum) ^ 2 ∂marks <=
      (2 * (M + C1 * 2 ^ k)) ^ 2 * (X.map (fun l => (X.map (fun l' => (Zam (reg l)) ^ β * (Zam (reg l')) ^ β *
        marks.real ({z | ZaE l z} ∩ {z | ZaE l' z}))).sum)).sum := by
  haveI : IsProbabilityMeasure marks := Zak
  set K := 2 * (M + C1 * 2 ^ k) with hK
  have hKp : 0 < K := by positivity
  let b : SP -> Draw -> ℝ := fun l z => if ZaE l z then (Zam (reg l)) ^ β else 0
  have hsb : ∀ l ∈ X, 0 < (Zam (reg l)) ^ β := fun l hl => Yf (Zas l (hX.1 l hl).1.conv) β
  have hhm : ∀ l ∈ X, MeasurableSet {z | ZaE l z} := fun l hl => Zbb l (hX.1 l hl).1.conv
  have hbb : ∀ l l' z, b l z * b l' z = Set.indicator ({z | ZaE l z} ∩ {z | ZaE l' z}) (fun _ => (Zam (reg l)) ^ β * (Zam (reg l')) ^ β) z := by
    intro l l' z
    simp only [b, Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq]
    by_cases h1 : ZaE l z <;> by_cases h2 : ZaE l' z <;> simp [h1, h2]
  have hii : ∀ l ∈ X, ∀ l' ∈ X, Integrable (fun z => b l z * b l' z) marks /\
      ∫ z, b l z * b l' z ∂marks = (Zam (reg l)) ^ β * (Zam (reg l')) ^ β * marks.real ({z | ZaE l z} ∩ {z | ZaE l' z}) := by
    intro l hl l' hl'
    have hm := (hhm l hl).inter (hhm l' hl')
    simp_rw [hbb]
    refine ⟨(integrable_const _).indicator hm, ?_⟩
    rw [integral_indicator_const _ hm, smul_eq_mul, mul_comm]
  have hin : ∀ l ∈ X, Integrable (fun z => (X.map (fun l' => b l z * b l' z)).sum) marks /\
      ∫ z, (X.map (fun l' => b l z * b l' z)).sum ∂marks =
        (X.map (fun l' => (Zam (reg l)) ^ β * (Zam (reg l')) ^ β * marks.real ({z | ZaE l z} ∩ {z | ZaE l' z}))).sum := by
    intro l hl
    have h := ZdL marks (fun l' z => b l z * b l' z) X (fun l' hl' => (hii l hl l' hl').1)
    refine ⟨h.1, h.2.trans ?_⟩
    congr 1
    exact List.map_congr_left (fun l' hl' => (hii l hl l' hl').2)
  have hout := ZdL marks (fun l z => (X.map (fun l' => b l z * b l' z)).sum) X (fun l hl => (hin l hl).1)
  have hval : ∫ z, (X.map (fun l => (X.map (fun l' => b l z * b l' z)).sum)).sum ∂marks =
      (X.map (fun l => (X.map (fun l' => (Zam (reg l)) ^ β * (Zam (reg l')) ^ β *
        marks.real ({z | ZaE l z} ∩ {z | ZaE l' z}))).sum)).sum := by
    rw [hout.2]
    congr 1
    exact List.map_congr_left (fun l hl => (hin l hl).2)
  rw [<- hval, <- Yi]
  refine integral_mono_of_nonneg (Yc (fun z => sq_nonneg _)) (hout.1.const_mul _)
    (Yc (fun z => ?_))
  dsimp only
  have h2 : ((Zbs M X z).map (Ff M C1 k β)).sum - (X.map (Ff M C1 k β)).sum = (X.map (fun l => Gf M C1 k β l z)).sum :=
    Zfd M _ X z
  have h3 : (X.map (fun l => (X.map (fun l' => b l z * b l' z)).sum)).sum = (X.map (fun l => b l z)).sum ^ 2 := by
    have h4 : ∀ l, (X.map (fun l' => b l z * b l' z)).sum = b l z * (X.map (fun l' => b l' z)).sum :=
      fun l => Zcp (b l z) (fun l' => b l' z) X
    simp_rw [h4]
    rw [List.sum_map_mul_right, sq]
  rw [h2, h3, <- mul_pow, <- sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  refine (ZfC _ X).trans ?_
  rw [<- Zcp]
  refine ZdG _ _ X (fun l hl => ?_)
  refine (Zhx M C1 k β hk hC1 hM hβ l (hX.1 l hl).1 z).trans (le_of_eq ?_)
  simp only [b]
  split_ifs <;> simp [hK]
lemma Zgb (β' β : ℝ) (hβ' : 0 < β') (h1 : β' < β) (h2 : β <= 1) (η : ℝ) (hη : 0 < η) :
    ∃ Cη : ℝ, 0 <= Cη /\ ∀ r, 0 < r -> r ^ β <= η * r ^ β' + Cη * r ^ (1 + β') := by
  have hd : 0 < β - β' := by linarith
  set ρ := η ^ (1 / (β - β')) with hρ
  have hρp : 0 < ρ := Yf hη _
  have hρe : ρ ^ (β - β') = η := by
    rw [hρ, <- Real.rpow_mul hη.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  refine ⟨ρ ^ (β - 1 - β'), (Yf hρp _).le, fun r hr => ?_⟩
  have hp1 : 0 < r ^ β' := Yf hr _
  have hp2 : 0 < r ^ (1 + β') := Yf hr _
  by_cases hrρ : r <= ρ
  . have h3 : r ^ β = r ^ (β - β') * r ^ β' := by rw [<- Real.rpow_add hr]; ring_nf
    have h4 : r ^ (β - β') <= η := by rw [<- hρe]; exact Real.rpow_le_rpow hr.le hrρ hd.le
    have h5 : 0 <= ρ ^ (β - 1 - β') * r ^ (1 + β') := by positivity
    rw [h3]
    linarith [Yd h4 hp1.le]
  . have h3 : r ^ β = r ^ (β - 1 - β') * r ^ (1 + β') := by rw [<- Real.rpow_add hr]; ring_nf
    have h4 : r ^ (β - 1 - β') <= ρ ^ (β - 1 - β') :=
      Real.rpow_le_rpow_of_nonpos hρp (not_le.mp hrρ).le (by linarith)
    have h5 : 0 <= η * r ^ β' := by positivity
    rw [h3]
    linarith [Yd h4 hp2.le]
lemma Zgl {M C1 : ℝ} {k : ℕ} {β : ℝ} (hk : 1 <= k) (hC1 : 0 < C1) (hM : 0 < M) (hβ : 0 < β)
    (X : List SP) (z : Draw) (hX : ZbP M X) :
    ((Zbs M X z).map (Ff M C1 k β)).sum <= (1 + 2 * (M + C1 * 2 ^ k) / C1) * (X.map (Ff M C1 k β)).sum := by
  unfold Zbs
  rw [Zc6, <- Zcp]
  refine ZdG _ _ X (fun l hl => ?_)
  have hG := (hX.1 l hl).1
  have hb := Zdo M C1 k β hk hC1 hM l hG
  have hD : 0 < C1 * 2 ^ k := by positivity
  have hq : 0 < 2 * (M + C1 * 2 ^ k) / C1 := by positivity
  by_cases hh : ZaE l z /\ gp l z
  . have h1 := (ZfE M C1 k β hk hC1 hM hβ l hG z hh.1 hh.2).2
    have h2 := Ya (hb.2.2 (hX.1 l hl).2) hq.le
    have h3 : 2 * (M + C1 * 2 ^ k) / C1 * (C1 * (Zam (reg l)) ^ β) = 2 * (M + C1 * 2 ^ k) * (Zam (reg l)) ^ β := by
      field_simp
    nlinarith [hb.1]
  . rw [Zcv M C1 k β l z hh]
    nlinarith [mul_nonneg hq.le hb.1]
set_option maxHeartbeats 1600000 in
theorem M_main (ν : Measure Draw) [IsProbabilityMeasure ν] (hν : ν = marks) : 0 < process ν (⋂ n : ℕ, live n) := by
  haveI : IsProbabilityMeasure marks := Zak
  obtain ⟨M, C1, k, β0, hMsq, hC1, hk, hM, hβ0, hβ01, hd⟩ := Zig
  set β : ℝ := β0 / 2 with hβd
  have hβ : 0 < β := by positivity
  have hββ : β < β0 := by linarith
  have hβ1 : β <= 1 := by linarith
  have hdβ := hd β hβ hββ.le
  have hdβ0 := hd β0 hβ0 le_rfl
  obtain ⟨Cp, hCp, hpack⟩ := ZhY M β hβ hβ1
  set Kh : ℝ := M + C1 * 2 ^ k with hKh
  have hKhp : 0 < Kh := by positivity
  set K4 : ℝ := (2 * Kh) ^ 2 * Cp * (1 + 1 / C1) ^ (4 / 5 : ℝ) with hK4
  have hK4p : 0 < K4 := by positivity
  set S0 : ℝ := max 1 ((80 * K4) ^ 10) with hS0
  set S : List SP -> ℝ := fun X => (X.map (Ff M C1 k β)).sum with hS
  set T : List SP -> ℝ := fun X => (X.map (Ff M C1 k β0)).sum with hT
  have hx0 : ZbP M [ZaM] := by
    refine ⟨fun l hl => ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton] at hl; subst hl
    exact ⟨ZbR, hMsq⟩
  have hSn : ∀ X, 0 <= S X := fun X => List.sum_nonneg (fun a ha => by
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp ha; exact le_max_left _ _)
  have hTn : ∀ X, 0 <= T X := fun X => List.sum_nonneg (fun a ha => by
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp ha; exact le_max_left _ _)
  have hrun0 : ∀ v, Zdb M 0 v = [ZaM] := fun _ => rfl
  have hruns : ∀ n v, Zdb M (n + 1) v = Zbs M (Zdb M n (Fin.init v)) (v (Fin.last n)) := fun _ _ => rfl
  have hstep : ∀ (β' : ℝ) (X : List SP), Measurable (fun z => ((Zbs M X z).map (Ff M C1 k β')).sum) := by
    intro β' X
    have h1 : (fun z => ((Zbs M X z).map (Ff M C1 k β')).sum) =
        fun z => (X.map (fun l => ((ZbC M z l).map (Ff M C1 k β')).sum)).sum := by
      funext z; unfold Zbs; rw [Zc6]
    rw [h1]
    exact Ze0 (fun l z => ((ZbC M z l).map (Ff M C1 k β')).sum) X (fun l _ => Zes M C1 k β' l)
  have hdS : ∀ X, ZbP M X -> (X.map (fun l => (Zam (reg l)) ^ (1 + β))).sum <= ∫ z, (S (Zbs M X z) - S X) ∂marks :=
    fun X hX => ZeH hk hC1 hM hβ hdβ X hX
  have hnn : ∀ (e : ℝ) (X : List SP), ZbP M X -> 0 <= (X.map (fun l => (Zam (reg l)) ^ e)).sum := fun e X hX =>
    List.sum_nonneg (fun a ha => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
      exact (Yf (Zas l (hX.1 l hl).1.conv) _).le)
  have hstart : ∃ n0 : ℕ, 0 < (Measure.pi fun _ : Fin n0 => marks) {v | 2 * S0 <= S (Zdb M n0 v)} := by
    refine ZgR marks (Zbs M) S T (ZbP M) [ZaM] hx0 hSn hTn (Zdb M) hrun0 hruns
      (fun X z hX => ZcT hX z) (fun n => ZbV M _ (ZcV M C1 k β) n)
      (fun n => ZbV M _ (ZcV M C1 k β0) n) (fun X _ => hstep β X) (fun X _ => hstep β0 X)
      (1 + 2 * (M + C1 * 2 ^ k) / C1) (fun X z hX => Zgl hk hC1 hM hβ X z hX) (fun X z hX => Zgl hk hC1 hM hβ0 X z hX)
      (fun X hX => (hnn _ X hX).trans (hdS X hX)) ?_ ?_ ?_ (2 * S0)
    . intro X hX
      have h1 := (hnn _ X hX).trans (ZeH hk hC1 hM hβ0 hdβ0 X hX)
      have hi : Integrable (fun z => T (Zbs M X z)) marks := by
        refine Integrable.of_bound (C := (1 + 2 * (M + C1 * 2 ^ k) / C1) * T X) (hstep β0 X).aestronglyMeasurable
          (Yc (fun z => ?_))
        rw [Real.norm_eq_abs, abs_of_nonneg (hTn _)]
        exact Zgl hk hC1 hM hβ0 X z hX
      have h2 : ∫ z, (T (Zbs M X z) - T X) ∂marks = ∫ z, T (Zbs M X z) ∂marks - T X := by
        rw [integral_sub hi (integrable_const _)]; simp
      have h3 : 0 <= ∫ z, (T (Zbs M X z) - T X) ∂marks := h1
      linarith
    . have hb := (Zdo M C1 k β0 hk hC1 hM ZaM ZbR).2.2 hMsq
      have hs := Yf (Zas ZaM ZbR.conv) β0
      have : T [ZaM] = Ff M C1 k β0 ZaM := by simp [hT]
      rw [this]
      exact lt_of_lt_of_le (by positivity) hb
    . intro δ hδ
      obtain ⟨Cη, hCη, hη⟩ := Zgb β β0 hβ hββ hβ01 (δ * C1 / Kh) (by positivity)
      refine ⟨Kh * Cη, by positivity, fun X hX => ?_⟩
      have h1 : T X <= δ * S X + Kh * Cη * (X.map (fun l => (Zam (reg l)) ^ (1 + β))).sum := by
        simp only [hT, hS]
        rw [<- Zcp, <- Zcp, <- List.sum_map_add]
        refine ZdG _ _ X (fun l hl => ?_)
        have hG := (hX.1 l hl).1
        have hs := Zas l hG.conv
        have h2 := (Zdo M C1 k β0 hk hC1 hM l hG).2.1
        have h3 := (Zdo M C1 k β hk hC1 hM l hG).2.2 (hX.1 l hl).2
        have h4 := Ya (hη _ hs) hKhp.le
        have h5 : Kh * (δ * C1 / Kh * (Zam (reg l)) ^ β + Cη * (Zam (reg l)) ^ (1 + β)) =
            δ * (C1 * (Zam (reg l)) ^ β) + Kh * Cη * (Zam (reg l)) ^ (1 + β) := by field_simp
        have h6 := Ya h3 hδ.le
        linarith
      exact h1.trans (add_le_add le_rfl (Ya (hdS X hX) (by positivity)))
  obtain ⟨n0, hn0⟩ := hstart
  have hdrift : ∀ X, ZbP M X -> S0 <= S X -> ∫ z, (S (Zbs M X z) - S X) ^ 2 ∂marks <=
      (1 / 80) * (S X) ^ (9 / 10 : ℝ) * ∫ z, (S (Zbs M X z) - S X) ∂marks := by
    intro X hX hSX
    have hS1 : 1 <= S X := (le_max_left _ _).trans hSX
    have hSp : 0 < S X := by linarith
    have hd1 := hdS X hX
    have hA := hnn (1 + β) X hX
    have hP : (X.map (fun l => (Zam (reg l)) ^ β)).sum <= S X / C1 := by
      rw [le_div_iff₀ hC1, mul_comm, <- Zcp]
      exact ZdG _ _ X (fun l hl => (Zdo M C1 k β hk hC1 hM l (hX.1 l hl).1).2.2 (hX.1 l hl).2)
    have hP0 := hnn β X hX
    have h1 := (ZhS hk hC1 hM hβ X hX).trans (Ya (hpack X hX) (sq_nonneg _))
    refine le_trans h1 ?_
    have h2 : (1 + (X.map (fun l => (Zam (reg l)) ^ β)).sum) ^ (4 / 5 : ℝ) <= (1 + 1 / C1) ^ (4 / 5 : ℝ) * (S X) ^ (4 / 5 : ℝ) := by
      rw [<- Real.mul_rpow (by positivity) hSp.le]
      refine Real.rpow_le_rpow (by linarith) ?_ (by norm_num)
      have : S X / C1 = 1 / C1 * S X := by ring
      nlinarith
    have h3 : 80 * K4 <= (S X) ^ (1 / 10 : ℝ) := by
      have h4 : (80 * K4) ^ 10 <= S X := (le_max_right _ _).trans hSX
      have h5 : ((80 * K4) ^ 10) ^ (1 / 10 : ℝ) = 80 * K4 := by
        rw [<- Real.rpow_natCast, <- Real.rpow_mul (by positivity)]; norm_num
      rw [<- h5]
      exact Real.rpow_le_rpow (by positivity) h4 (by norm_num)
    have h6 : (S X) ^ (9 / 10 : ℝ) = (S X) ^ (1 / 10 : ℝ) * (S X) ^ (4 / 5 : ℝ) := by
      rw [<- Real.rpow_add hSp]; norm_num
    have hS4 : 0 < (S X) ^ (4 / 5 : ℝ) := Yf hSp _
    calc (2 * (M + C1 * 2 ^ k)) ^ 2 * (Cp * (1 + (X.map (fun l => (Zam (reg l)) ^ β)).sum) ^ (4 / 5 : ℝ) *
          (X.map (fun l => (Zam (reg l)) ^ (1 + β))).sum)
        <= (2 * Kh) ^ 2 * (Cp * ((1 + 1 / C1) ^ (4 / 5 : ℝ) * (S X) ^ (4 / 5 : ℝ)) * ∫ z, (S (Zbs M X z) - S X) ∂marks) := by
          gcongr
      _ = K4 * (S X) ^ (4 / 5 : ℝ) * ∫ z, (S (Zbs M X z) - S X) ∂marks := by rw [hK4]; ring
      _ <= (1 / 80) * (S X) ^ (9 / 10 : ℝ) * ∫ z, (S (Zbs M X z) - S X) ∂marks := by
          refine Yd ?_ (hA.trans hd1)
          rw [h6]
          nlinarith [Yd h3 hS4.le]
  obtain ⟨p, hp, hpn⟩ := Zi1 marks (Zbs M) S (ZbP M) [ZaM] hx0 hSn (Zdb M) hrun0 hruns
    (fun X hX => Yc (fun z => ZcT hX z)) (fun n => ZbV M _ (ZcV M C1 k β) n)
    (fun X _ => hstep β X) (1 + 2 * (M + C1 * 2 ^ k) / C1) (fun X z hX => Zgl hk hC1 hM hβ X z hX) S0 (le_max_left _ _)
    hdrift n0 hn0
  exact Zjb M hMsq (Ff M C1 k β) (ZcV M C1 k β) p hp hpn ν hν

end

end OMA.P_mo_95052

open OMA.S_mo_95052
theorem OMA.solution : type_of% @OMA.S_mo_95052.main := by
  intro ν _ hν
  exact OMA.P_mo_95052.M_main ν hν
