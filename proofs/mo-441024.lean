import OMAStatements.S_mo_441024

open OMA.S_mo_441024 Filter
open scoped Topology

namespace OMA.P_mo_441024

lemma sq_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun i _ => _root_.sq_nonneg (x i)

lemma sq_pos {d : ℕ} {x : Fin d → ℝ} (h : x ≠ 0) : 0 < sqNorm x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! hn
    exact h (funext hn)
  exact (Finset.sum_pos_iff_of_nonneg (fun j _ => _root_.sq_nonneg (x j))).2
    ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

lemma sq_scale {d : ℕ} (a : ℝ) (x : Fin d → ℝ) :
    sqNorm (a • x) = a ^ 2 * sqNorm x := by
  simp only [sqNorm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

lemma flow_val {k m : ℕ} (c t : ℝ) (p : (Fin k → ℝ) × (Fin m → ℝ)) :
    morseFunc c (morseFlow t p) =
      c - Real.exp (4 * t) * sqNorm p.1 + Real.exp (-4 * t) * sqNorm p.2 := by
  simp only [morseFunc, morseFlow, sq_scale, ← Real.exp_nat_mul]
  congr 2 <;> push_cast <;> ring

lemma flow_zero {k m : ℕ} (p : (Fin k → ℝ) × (Fin m → ℝ)) : morseFlow 0 p = p := by
  simp [morseFlow]

lemma flow_strict {k m : ℕ} (c : ℝ) (p : (Fin k → ℝ) × (Fin m → ℝ))
    (hp : p ≠ (0, 0)) : StrictAnti (fun t => morseFunc c (morseFlow t p)) := by
  intro s t h
  dsimp only
  rw [flow_val, flow_val]
  have h₁ : Real.exp (4 * s) < Real.exp (4 * t) := Real.exp_lt_exp.mpr (by linarith)
  have h₂ : Real.exp (-4 * t) < Real.exp (-4 * s) := Real.exp_lt_exp.mpr (by linarith)
  by_cases hx : p.1 = 0
  · have hy : p.2 ≠ 0 := fun hy => hp (Prod.ext hx hy)
    have H := mul_lt_mul_of_pos_right h₂ (sq_pos hy)
    have H' := mul_le_mul_of_nonneg_right h₁.le (sq_nonneg p.1)
    linarith only [H, H']
  · have H := mul_lt_mul_of_pos_right h₁ (sq_pos hx)
    have H' := mul_le_mul_of_nonneg_right h₂.le (sq_nonneg p.2)
    linarith only [H, H']

lemma cancel_limit {d : ℕ} {l : Filter ℝ} [NeBot l] {u : ℝ → ℝ}
    (hd : Tendsto (fun t => Real.exp (u t)) l (nhds 0)) (x : Fin d → ℝ)
    (hx : Tendsto (fun t => Real.exp (-u t) • x) l (nhds 0)) : x = 0 := by
  have h := hd.smul hx
  have he : (fun t => Real.exp (u t) • (Real.exp (-u t) • x)) = fun _ => x := by
    funext t
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  rw [he, zero_smul] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

lemma euler {C : Type} [Fintype C] [DecidableEq C] (K : GradedComplex C) (f : C → ℝ)
    [DecidablePred (IsCritical K f)] (hm : IsDiscreteMorse K f)
    (hex : ∀ α β γ, ¬ (IsVStep K f α β ∧ IsVStep K f γ α)) :
    (∑ α ∈ Finset.univ.filter (IsCritical K f), (-1 : ℤ) ^ K.dim α) =
      ∑ α : C, (-1 : ℤ) ^ K.dim α := by
  classical
  let U (a : C) := ∃ b, IsVStep K f a b
  let D (b : C) := ∃ a, IsVStep K f a b
  let w (a : C) : ℤ := (-1) ^ K.dim a
  let up := Finset.univ.filter U
  let down := Finset.univ.filter D
  have hu : ∀ a ∈ up, U a := fun _ h => (Finset.mem_filter.mp h).2
  let mate (a : C) (ha : a ∈ up) := (hu a ha).choose
  have hmate (a : C) (ha : a ∈ up) : IsVStep K f a (mate a ha) := (hu a ha).choose_spec
  have hsum : (∑ a ∈ up, w a) = ∑ b ∈ down, -w b := by
    refine Finset.sum_bij mate (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hmate a ha⟩) ?_ ?_ ?_
    · intro a ha b hb h
      have h₁ := hmate a ha
      have h₂ := hmate b hb
      rw [h] at h₁
      exact hm.2 _ _ _ h₁.1 h₁.2 h₂.1 h₂.2
    · intro b hb
      obtain ⟨a, hab⟩ := (Finset.mem_filter.mp hb).2
      have ha : a ∈ up := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hab⟩
      exact ⟨a, ha, hm.1 _ _ _ (hmate a ha).1 (hmate a ha).2 hab.1 hab.2⟩
    · intro a ha
      simp [w, K.face_dim _ _ (hmate a ha).1, pow_succ]
  let rest := Finset.univ.filter (fun a => ¬ U a)
  have hd : rest.filter D = down := by
    ext a
    simp only [rest, down, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨fun ⟨b, hb⟩ => by
      obtain ⟨g, hg⟩ := h
      exact hex a b g ⟨hb, hg⟩, h⟩⟩
  have hc : rest.filter (fun a => ¬ D a) = Finset.univ.filter (IsCritical K f) := by
    ext a
    simp [rest, U, D, IsCritical, IsVStep, not_le]
  have h₁ := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset C) U w
  have h₂ := Finset.sum_filter_add_sum_filter_not rest D w
  change (∑ x ∈ up, w x) + (∑ x ∈ rest, w x) = _ at h₁
  rw [hd, hc] at h₂
  rw [Finset.sum_neg_distrib] at hsum
  change (∑ a ∈ Finset.univ.filter (IsCritical K f), w a) = ∑ a : C, w a
  linarith only [h₁, h₂, hsum]

end OMA.P_mo_441024

open OMA.P_mo_441024

theorem OMA.solution : type_of% @OMA.S_mo_441024.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k m c
    refine ⟨flow_zero, ?_, ?_⟩
    · intro s t p
      have h (a : ℝ) : a * (s + t) = a * s + a * t := mul_add a s t
      simp only [morseFlow, h, Real.exp_add, mul_smul]
    · intro t p ht hp
      simpa [flow_zero] using flow_strict c p hp ht
  · intro k m p
    have hb : Tendsto (fun t : ℝ => Real.exp (2 * t)) atBot (nhds 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos (by norm_num : (0 : ℝ) < 2)).2 tendsto_id)
    have ht : Tendsto (fun t : ℝ => Real.exp (-2 * t)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by norm_num : (-2 : ℝ) < 0)).2 tendsto_id)
    constructor
    · constructor
      · intro h
        apply cancel_limit hb p.2
        simpa only [Function.comp_def, morseFlow, neg_mul] using (continuous_snd.tendsto _).comp h
      · intro h
        simpa [morseFlow, h] using
          (show Tendsto (fun t => Real.exp (2 * t) • p.1) atBot (nhds 0) by
            simpa using hb.smul (tendsto_const_nhds (x := p.1))).prodMk_nhds
              (tendsto_const_nhds (x := (0 : Fin m → ℝ)))
    · constructor
      · intro h
        apply cancel_limit ht p.1
        simpa only [Function.comp_def, morseFlow, neg_mul, neg_neg] using (continuous_fst.tendsto _).comp h
      · intro h
        simpa [morseFlow, h] using (tendsto_const_nhds (x := (0 : Fin k → ℝ))).prodMk_nhds
          (show Tendsto (fun t => Real.exp (-2 * t) • p.2) atTop (nhds 0) by
            simpa using ht.smul (tendsto_const_nhds (x := p.2)))
  · intro k m c ε a p hε ha hx
    let T := (a + sqNorm p.2) / ε
    have hy := sq_nonneg p.2
    have hT : 0 < T := div_pos (by linarith) hε
    have hcont : Continuous (fun t => morseFunc c (morseFlow t p)) := by
      simp only [flow_val]
      fun_prop
    have hstart : c - a < morseFunc c (morseFlow 0 p) := by
      rw [flow_zero]
      unfold morseFunc
      linarith
    have hend : morseFunc c (morseFlow T p) ≤ c - a := by
      rw [flow_val, hx]
      have h₁ : T ≤ Real.exp (4 * T) := by linarith [Real.add_one_le_exp (4 * T)]
      have h₂ := (div_le_iff₀ hε).mp (show (a + sqNorm p.2) / ε ≤ Real.exp (4 * T) from h₁)
      have h₃ : Real.exp (-4 * T) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp_of_le (by linarith)
      have h₄ := mul_le_mul_of_nonneg_right h₃ hy
      linarith only [h₂, h₄]
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hT.le hcont.continuousOn
      (show c - a ∈ Set.Icc _ _ from ⟨hend, hstart.le⟩)
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 (fun h => hstart.ne (h ▸ he).symm)
    have hp : p ≠ (0, 0) := by
      intro h
      simp [h, sqNorm] at hx
      linarith
    exact ⟨t, ⟨ht0, he⟩, fun s hs => (flow_strict c p hp).injective (hs.2.trans he.symm)⟩
  · intro k m t p
    refine ⟨(morseFlowDeriv k m t).hasFDerivAt, ?_⟩
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    positivity
  · intro C _ _ K f _ hm
    have hex (α β γ : C) : ¬ (IsVStep K f α β ∧ IsVStep K f γ α) := by
      rintro ⟨hab, hga⟩
      obtain ⟨a', hne, hga', ha'b⟩ := K.diamond γ α β hga.1 hab.1
      by_cases h : f a' ≤ f γ
      · exact hne (hm.1 _ _ _ hga' h hga.1 hga.2)
      · exact hne (hm.2 _ _ _ ha'b (by linarith [hab.2, hga.2]) hab.1 hab.2)
    have hpath (α γ : C) : Relation.TransGen (IsVPathStep K f) α γ → f γ < f α := by
      have hstep : ∀ x y, IsVPathStep K f x y → f y < f x := by
        rintro x y ⟨b, hb, hy, hn⟩
        have h : f y < f b := lt_of_not_ge (fun hy' => hn (hm.2 _ _ _ hy hy' hb.1 hb.2))
        exact h.trans_le hb.2
      intro h
      induction h with
      | single h => exact hstep _ _ h
      | tail _ h ih => exact (hstep _ _ h).trans ih
    exact ⟨hex, hpath, fun α h => (lt_irrefl _) (hpath α α h), euler K f hm hex⟩
