import OMAStatements.S_mo_504531

open OMA.S_mo_504531

namespace OMA.Proof_mo_504531

theorem normSq_smul (t : ℝ) (e : ℂ) : Complex.normSq ((t : ℂ) * e) = t ^ 2 * Complex.normSq e := by
  rw [Complex.normSq_mul, Complex.normSq_ofReal]; ring

theorem second (a : ℝ) : deriv (deriv (fun t : ℝ => Real.sqrt (1 - t ^ 2 * a))) 0 = -a := by
  set D : ℝ → ℝ := fun t => (-(2 * t * a)) / (2 * Real.sqrt (1 - t ^ 2 * a)) with hD
  have hpos : ∀ᶠ t in nhds (0 : ℝ), 0 < 1 - t ^ 2 * a := by
    have hc : Continuous (fun t : ℝ => 1 - t ^ 2 * a) := by fun_prop
    have := hc.continuousAt (x := 0)
    exact this.eventually (lt_mem_nhds (by norm_num))
  have hev : deriv (fun t : ℝ => Real.sqrt (1 - t ^ 2 * a)) =ᶠ[nhds 0] D := by
    filter_upwards [hpos] with t ht
    have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2 * a) (-(2 * t * a)) t :=
      (((hasDerivAt_pow 2 t).mul_const a).const_sub 1).congr_deriv (by norm_num)
    exact (h1.sqrt ht.ne').deriv
  rw [hev.deriv_eq]
  have hn : HasDerivAt (fun t : ℝ => -(2 * t * a)) (-(2 * a)) 0 := by
    have X := (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const a).neg
    first
      | simpa using X
      | exact X.congr_deriv (by simp)
      | (convert X using 1 <;> simp)
  have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2 * a) (-(2 * 0 * a)) 0 :=
    (((hasDerivAt_pow 2 (0 : ℝ)).mul_const a).const_sub 1).congr_deriv (by norm_num)
  have hs : HasDerivAt (fun t : ℝ => 2 * Real.sqrt (1 - t ^ 2 * a)) (2 * ((-(2 * 0 * a)) / (2 * Real.sqrt (1 - 0 ^ 2 * a)))) 0 :=
    (h1.sqrt (by norm_num)).const_mul 2
  have hq := hn.div hs (by norm_num)
  rw [hD]
  refine hq.deriv.trans ?_
  norm_num
  ring

theorem crit (p : S2) : (∀ v : ℂ × ℝ, p.1.1.re * v.1.re + p.1.1.im * v.1.im + p.1.2 * v.2 = 0 → v.2 = 0)
      ↔ p.1.1 = 0 := by
  have hp := p.2
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < Complex.normSq p.1.1 := Complex.normSq_pos.2 hne
    have := h ((-(p.1.2 : ℂ)) * p.1.1, Complex.normSq p.1.1) (by
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.normSq_apply]
      ring)
    exact hpos.ne' this
  · intro h0 v hv
    rw [h0] at hp hv
    simp only [map_zero, zero_add, Complex.zero_re, Complex.zero_im, zero_mul] at hp hv
    have hne : p.1.2 ≠ 0 := by intro h; rw [h] at hp; norm_num at hp
    exact (mul_eq_zero.1 hv).resolve_left hne

theorem poles (p : S2) (h0 : p.1.1 = 0) : p.1.2 = 1 ∨ p.1.2 = -1 := by
  have hp := p.2
  rw [h0] at hp
  simp only [map_zero, zero_add] at hp
  have : (p.1.2 - 1) * (p.1.2 + 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

theorem bounds (p : S2) : p.1.2 ∈ Set.Icc (-1 : ℝ) 1 := by
  have hp := p.2
  have hn := Complex.normSq_nonneg p.1.1
  constructor <;> nlinarith

def F : Quot orbRel → Set.Icc (-1 : ℝ) 1 :=
  Quot.lift (fun p : S2 => (⟨p.1.2, bounds p⟩ : Set.Icc (-1 : ℝ) 1))
    (fun p q h => by
      obtain ⟨c, _, _, h2⟩ := h
      exact Subtype.ext h2.symm)

theorem F_cont : Continuous F :=
  continuous_quot_lift _ (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)

theorem F_inj : Function.Injective F := by
  intro x y hxy
  induction x using Quot.ind with
  | mk p =>
  induction y using Quot.ind with
  | mk q =>
  have h2 : p.1.2 = q.1.2 := congrArg Subtype.val hxy
  apply Quot.sound
  have hp := p.2
  have hq := q.2
  have hn : Complex.normSq q.1.1 = Complex.normSq p.1.1 := by rw [h2] at hp; linarith
  by_cases h0 : p.1.1 = 0
  · refine ⟨1, by simp, ?_, h2.symm⟩
    rw [h0] at hn ⊢
    simp only [map_zero] at hn
    rw [Complex.normSq_eq_zero.1 hn]; simp
  · refine ⟨q.1.1 / p.1.1, ?_, ?_, h2.symm⟩
    · rw [Complex.normSq_div, hn, div_self (Complex.normSq_pos.2 h0).ne']
    · rw [div_mul_cancel₀ _ h0]

theorem F_surj : Function.Surjective F := by
  rintro ⟨t, ht1, ht2⟩
  have h0 : 0 ≤ 1 - t ^ 2 := by nlinarith
  refine ⟨Quot.mk _ ⟨((Real.sqrt (1 - t ^ 2) : ℂ), t), ?_⟩, rfl⟩
  simp only [Complex.normSq_ofReal]
  rw [Real.mul_self_sqrt h0]; ring

instance : CompactSpace S2 := by
  apply isCompact_iff_compactSpace.mp
  apply IsCompact.of_isClosed_subset ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
  · exact isClosed_eq (by fun_prop) continuous_const
  · intro p hp0
    have hp : Complex.normSq p.1 + p.2 ^ 2 = 1 := hp0
    have hn := Complex.normSq_nonneg p.1
    refine ⟨?_, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have : ‖p.1‖ ^ 2 ≤ 1 := by rw [← Complex.normSq_eq_norm_sq]; nlinarith
      nlinarith [norm_nonneg p.1]
    · nlinarith
    · nlinarith

instance : CompactSpace (Quot orbRel) := by
  constructor
  have : (Set.univ : Set (Quot orbRel)) = Quot.mk orbRel '' Set.univ := by
    ext x; simp only [Set.mem_univ, Set.image_univ, Set.mem_range, true_iff]
    exact Quot.exists_rep x
  rw [this]
  exact isCompact_univ.image (continuous_quot_mk)

end OMA.Proof_mo_504531

open OMA.Proof_mo_504531 in
theorem OMA.solution : type_of% @OMA.S_mo_504531.main := by
  refine ⟨fun p q ⟨_, _, _, h2⟩ => h2, crit, poles, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [Real.sq_sqrt (by linarith)]; ring
  · intro e
    simp only [normSq_smul]
    exact second _
  · intro e
    simp only [normSq_smul]
    have : deriv (fun t : ℝ => -Real.sqrt (1 - t ^ 2 * Complex.normSq e)) =
        fun t => -deriv (fun t : ℝ => Real.sqrt (1 - t ^ 2 * Complex.normSq e)) t :=
      funext fun t => deriv.neg
    rw [this]
    have h2 := deriv.neg (f := deriv (fun t : ℝ => Real.sqrt (1 - t ^ 2 * Complex.normSq e))) (x := 0)
    refine h2.trans ?_
    rw [second]; ring
  · exact ⟨F_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨F_inj, F_surj⟩), fun p => rfl⟩
  · have e : Quot orbRel ≃ₜ Set.Icc (-1 : ℝ) 1 :=
      F_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨F_inj, F_surj⟩)
    have : ContractibleSpace (Set.Icc (-1 : ℝ) 1) :=
      (convex_Icc (-1 : ℝ) 1).contractibleSpace ⟨0, by norm_num, by norm_num⟩
    exact e.contractibleSpace
