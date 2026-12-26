import OMAReductions.R_mo_485683_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_485683_R1_H3_R1

open OMA.S_mo_485683
open Filter
open scoped ENNReal InnerProductSpace Topology

private theorem localFamily {A : Type} [Semiring A] [Algebra ℂ A] [Star A]
    (b : ℝ → A →⋆ₐ[ℂ] A) (e : A ≃⋆ₐ[ℂ] A)
    (he : ∀ T, b 1 T = e T)
    (hb : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 3 → ∀ T, b (s + t) T = b s (b t T)) :
    ∃ a : ℝ → A ≃⋆ₐ[ℂ] A,
      (∀ t : ℝ, |t| < 1 / 2 → ∀ T, e (a t T) = b (1 + t) T) ∧
      (∀ t : ℝ, |t| < 1 / 2 → ∀ T, a t T = b (1 + t) (e.symm T)) ∧
      (∀ T, a 0 T = T) ∧
      ∀ s t : ℝ, |s| < 1 / 2 → |t| < 1 / 2 → |s + t| < 1 / 2 →
        ∀ T, a (s + t) T = a s (a t T) := by
  classical
  let k (t : ℝ) : A →⋆ₐ[ℂ] A := (b (1 + t)).comp e.symm.toStarAlgHom
  have hComm (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 2) (T : A) :
      e (b r T) = b r (e T) := by
    calc
      e (b r T) = b 1 (b r T) := (he _).symm
      _ = b (1 + r) T := (hb 1 r (by norm_num) hr (by linarith) T).symm
      _ = b (r + 1) T := by rw [add_comm 1 r]
      _ = b r (b 1 T) := hb r 1 hr (by norm_num) (by linarith) T
      _ = b r (e T) := by rw [he]
  have hkShift (t : ℝ) (ht : |t| < 1 / 2) (T : A) : e (k t T) = b (1 + t) T := by
    obtain ⟨htL, htR⟩ := abs_lt.mp ht
    change e (b (1 + t) (e.symm T)) = _
    rw [hComm (1 + t) (by linarith) (by linarith), e.apply_symm_apply]
  have hkZero (T : A) : k 0 T = T := by
    change b (1 + 0) (e.symm T) = T
    rw [add_zero, he, e.apply_symm_apply]
  have hkAdd (s t : ℝ) (hs : |s| < 1 / 2) (ht : |t| < 1 / 2)
      (hst : |s + t| < 1 / 2) (T : A) : k (s + t) T = k s (k t T) := by
    obtain ⟨hsL, hsR⟩ := abs_lt.mp hs
    obtain ⟨htL, htR⟩ := abs_lt.mp ht
    obtain ⟨hstL, hstR⟩ := abs_lt.mp hst
    apply e.injective
    change e (k (s + t) T) = e (k s (k t T))
    rw [hkShift _ hst, hkShift _ hs]
    have hsplit : b ((1 + s) + (1 + t)) (e.symm T) = b (1 + (s + t)) T := by
      rw [show (1 + s) + (1 + t) = (1 + (s + t)) + 1 by ring,
        hb (1 + (s + t)) 1 (by linarith) (by norm_num) (by linarith),
        he, e.apply_symm_apply]
    rw [← hsplit, hb (1 + s) (1 + t) (by linarith) (by linarith) (by linarith)]
    rfl
  have hBij (t : ℝ) (ht : |t| < 1 / 2) : Function.Bijective (k t) := by
    have hn : |-t| < 1 / 2 := by simpa only [abs_neg] using ht
    have hl : Function.LeftInverse (k (-t)) (k t) := by
      intro T
      rw [← hkAdd (-t) t hn ht (by simp), neg_add_cancel, hkZero]
    have hr : Function.RightInverse (k (-t)) (k t) := by
      intro T
      rw [← hkAdd t (-t) ht hn (by simp), add_neg_cancel, hkZero]
    exact ⟨hl.injective, hr.surjective⟩
  let a (t : ℝ) : A ≃⋆ₐ[ℂ] A :=
    if ht : |t| < 1 / 2 then StarAlgEquiv.ofBijective (k t) (hBij t ht) else StarAlgEquiv.refl ℂ A
  have ha (t : ℝ) (ht : |t| < 1 / 2) (T : A) : a t T = k t T := by
    simp only [a, dif_pos ht, StarAlgEquiv.ofBijective_apply]
  have hZero : |(0 : ℝ)| < 1 / 2 := by norm_num
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · intro t ht T
    rw [ha _ ht, hkShift _ ht]
  · exact ha
  · intro T
    rw [ha _ hZero, hkZero]
  · intro s t hs ht hst T
    rw [ha _ hst, ha _ hs, ha _ ht, hkAdd _ _ hs ht hst]


private theorem exp_mul (s t : ℝ) :
    ENNReal.ofReal (Real.exp s) * ENNReal.ofReal (Real.exp t) =
      ENNReal.ofReal (Real.exp (s + t)) := by
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]

private theorem exp_ne_zero (t : ℝ) : ENNReal.ofReal (Real.exp t) ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (Real.exp_pos t)).ne'

/-- Choose a rational spatial lift of the trace module. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Infinite G]
    (M : VonNeumannAlgebra (H G Unit)) (N : VonNeumannAlgebra (H G ℕ)),
    (∀ g : G, g ≠ 1 → (Set.range fun h : G => h * g * h⁻¹).Infinite) →
    (M : Set (Op G Unit)) = bicommutant (translations G Unit) →
    (N : Set (Op G ℕ)) = bicommutant (translations G ℕ ∪ matrixUnits G) →
    ¬ HasCartan M →
    (∀ r > (0 : ℝ), ∃ a : N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra,
      ScalesTrace a r) →
    ∃ (E : Type) (nE : NormedAddCommGroup E),
      letI := nE
      ∃ (iE : InnerProductSpace ℂ E) (cE : CompleteSpace E),
        letI := iE
        letI := cE
        ∃ (K : VonNeumannAlgebra E) (ρ : N.toStarSubalgebra ≃⋆ₐ[ℂ] K.toStarSubalgebra)
          (j : H G ℕ →ₗᵢ[ℂ] E) (u : ℚ → E ≃ₗᵢ[ℂ] E)
          (d : ℚ → N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra),
          (∀ (T : N.toStarSubalgebra) ξ, j ((T : Op G ℕ) ξ) = (ρ T : E →L[ℂ] E) (j ξ)) ∧
          (∀ v, u 0 v = v) ∧ (∀ p q v, u (p + q) v = u p (u q v)) ∧
          (∀ v, ContinuousAt (fun q => u q v) 0) ∧
          (∀ q T, (u q).conjStarAlgEquiv (ρ T : E →L[ℂ] E) = (ρ (d q T) : E →L[ℂ] E)) ∧
          ∀ q : ℚ, ScalesTrace (d q) (Real.exp q)

/-- A rational upper bound on the sum extends by taking limits of its finite subsums. -/
def H2 : Prop :=
  ∀ (f : ℝ → ℕ → ℂ) (c : ℝ≥0∞),
    (∀ n, ContinuousOn (fun t => f t n) (Set.Ioo 0 2)) →
    (∀ q : ℚ, (q : ℝ) ∈ Set.Ioo 0 2 →
      (∑' n, ENNReal.ofReal (f q n).re) ≤ ENNReal.ofReal (Real.exp q) * c) →
    ∀ t : ℝ, t ∈ Set.Ioo 0 2 →
      (∑' n, ENNReal.ofReal (f t n).re) ≤ ENNReal.ofReal (Real.exp t) * c

/-- Star algebra endomorphisms preserve operator positivity. -/
def H3 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (N : VonNeumannAlgebra E)
    (a : N.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)
    (T : N.toStarSubalgebra), (T : E →L[ℂ] E).IsPositive →
    (a T : E →L[ℂ] E).IsPositive

/-- Extend conjugation by the rational unitary representation to all real times. -/
def H4 : Prop :=
  ∀ (G : Type) [Group G] (N : VonNeumannAlgebra (H G ℕ))
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (K : VonNeumannAlgebra E) (ρ : N.toStarSubalgebra ≃⋆ₐ[ℂ] K.toStarSubalgebra)
    (j : H G ℕ →ₗᵢ[ℂ] E) (u : ℚ → E ≃ₗᵢ[ℂ] E)
    (d : ℚ → N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra),
    (∀ (T : N.toStarSubalgebra) ξ, j ((T : Op G ℕ) ξ) = (ρ T : E →L[ℂ] E) (j ξ)) →
    (∀ v, u 0 v = v) → (∀ p q v, u (p + q) v = u p (u q v)) →
    (∀ v, ContinuousAt (fun q => u q v) 0) →
    (∀ q T, (u q).conjStarAlgEquiv (ρ T : E →L[ℂ] E) = (ρ (d q T) : E →L[ℂ] E)) →
    ∃ b : ℝ → N.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra,
      (∀ q : ℚ, ∀ T, b q T = d q T) ∧
      (∀ s t T, b (s + t) T = b s (b t T)) ∧
      ∀ (T : N.toStarSubalgebra) (v w : G × ℕ),
        ContinuousAt (fun t => ⟪basisVector v, (b t T : Op G ℕ) (basisVector w)⟫_ℂ) 1

section

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_485683_R1.H3 := by
  intro h1 h2 h3 h4 G _ _ M N hICC hM hN hNoCartan hFull
  obtain ⟨E, nE, iE, cE, K, ρ, j, u, d, hj, hu0, huAdd, huCont, hd, hdScale⟩ :=
    h1 G M N hICC hM hN hNoCartan hFull
  letI := nE
  letI := iE
  letI := cE
  obtain ⟨b, hbRat, hbAdd, hContOne⟩ := h4 G N E K ρ j u d hj hu0 huAdd huCont hd
  let e := d 1
  have he (T : N.toStarSubalgebra) : b 1 T = e T := by
    simpa only [Rat.cast_one] using hbRat 1 T
  have hadd (s t : ℝ) (_ : 0 ≤ s) (_ : 0 ≤ t) (_ : s + t ≤ 3)
      (T : N.toStarSubalgebra) : b (s + t) T = b s (b t T) := hbAdd s t T
  have hScaleE : ScalesTrace e (Real.exp 1) := by
    simpa only [Rat.cast_one] using hdScale 1
  have hRat (q : ℚ) (_ : (q : ℝ) ∈ Set.Ioo 0 2) (T : N.toStarSubalgebra)
      (hT : (T : Op G ℕ).IsPositive) :
      stabilizedTrace (b q T : Op G ℕ) ≤ ENNReal.ofReal (Real.exp q) * stabilizedTrace (T : Op G ℕ) := by
    rw [hbRat, hdScale q T hT]
  obtain ⟨a, haShift, haApply, haZero, haAdd⟩ := localFamily b e he hadd
  have hCont (T : N.toStarSubalgebra) (v w : G × ℕ) (x : ℝ) (hx : x ∈ Set.Ioo 0 2) :
      ContinuousAt (fun t => ⟪basisVector v, (b t T : Op G ℕ) (basisVector w)⟫_ℂ) x := by
    change 0 < x ∧ x < 2 at hx
    have hCenter : ContinuousAt (fun t : ℝ => 1 + (t - x)) x :=
      continuous_const.continuousAt.add (continuous_id.continuousAt.sub continuous_const.continuousAt)
    have hAt : Tendsto (fun t : ℝ => 1 + (t - x)) (𝓝 x) (𝓝 1) := by
      simpa only [sub_self, add_zero] using hCenter.tendsto
    have hNear : ∀ᶠ t in 𝓝 x, t ∈ Set.Ioo 0 2 :=
      isOpen_Ioo.mem_nhds hx
    have hPos : ∀ᶠ t in 𝓝 x, 0 < 1 + (t - x) :=
      hAt.eventually (Ioi_mem_nhds (by norm_num))
    have hEq : ∀ᶠ t in 𝓝 x, b (1 + (t - x)) (b x (e.symm T)) = b t T := by
      filter_upwards [hNear, hPos] with t ht hp
      change 0 < t ∧ t < 2 at ht
      rw [← hadd (1 + (t - x)) x hp.le hx.1.le (by linarith),
        show 1 + (t - x) + x = t + 1 by ring,
        hadd t 1 ht.1.le (by norm_num) (by linarith), he, e.apply_symm_apply]
    refine ((hContOne (b x (e.symm T)) v w).comp_of_eq hCenter (by simp)).congr ?_
    exact hEq.mono fun t ht => by simp only [Function.comp_apply, ht]
  have hUpper (t : ℝ) (ht : t ∈ Set.Ioo 0 2) (T : N.toStarSubalgebra)
      (hT : (T : Op G ℕ).IsPositive) :
      stabilizedTrace (b t T : Op G ℕ) ≤ ENNReal.ofReal (Real.exp t) * stabilizedTrace (T : Op G ℕ) := by
    exact h2 (fun x n => ⟪basisVector ((1 : G), n),
      (b x T : Op G ℕ) (basisVector ((1 : G), n))⟫_ℂ) (stabilizedTrace (T : Op G ℕ))
      (fun n x hx => (hCont T ((1 : G), n) ((1 : G), n) x hx).continuousWithinAt)
      (fun q hq => hRat q hq T hT) t ht
  have hExact (u : ℝ) (hu : u ∈ Set.Ioo 0 2) (T : N.toStarSubalgebra)
      (hT : (T : Op G ℕ).IsPositive) :
      stabilizedTrace (b u T : Op G ℕ) = ENNReal.ofReal (Real.exp u) * stabilizedTrace (T : Op G ℕ) := by
    refine le_antisymm (hUpper u hu T hT) ?_
    apply (ENNReal.mul_le_mul_iff_right (exp_ne_zero (2 - u)) ENNReal.ofReal_ne_top).mp
    rw [← mul_assoc, exp_mul, sub_add_cancel]
    change 0 < u ∧ u < 2 at hu
    have hTwo : stabilizedTrace (b 2 T : Op G ℕ) =
        ENNReal.ofReal (Real.exp 2) * stabilizedTrace (T : Op G ℕ) := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num]
      have hPos : (e T : Op G ℕ).IsPositive := h3 (H G ℕ) N e.toStarAlgHom T hT
      rw [hadd 1 1 (by norm_num) (by norm_num) (by norm_num), he, he,
        hScaleE (e T) hPos, hScaleE T hT, ← mul_assoc, exp_mul]
    calc
      _ = stabilizedTrace (b 2 T : Op G ℕ) := hTwo.symm
      _ = stabilizedTrace (b (2 - u) (b u T) : Op G ℕ) := by
        conv_lhs => rw [show (2 : ℝ) = (2 - u) + u by ring]
        rw [hadd (2 - u) u (by linarith) hu.1.le (by linarith)]
      _ ≤ _ := hUpper (2 - u) ⟨by linarith, by linarith⟩ (b u T) (h3 (H G ℕ) N (b u) T hT)
  refine ⟨1 / 2, by norm_num, a, haZero, haAdd, ?_, ?_⟩
  · intro t ht T hT
    have hPos : (a t T : Op G ℕ).IsPositive := h3 (H G ℕ) N (a t).toStarAlgHom T hT
    obtain ⟨htL, htR⟩ := abs_lt.mp ht
    apply (ENNReal.mul_right_inj (exp_ne_zero 1) ENNReal.ofReal_ne_top).mp
    rw [← hScaleE (a t T) hPos, haShift t ht,
      hExact (1 + t) ⟨by linarith, by linarith⟩ T hT, ← mul_assoc, exp_mul]
  · intro T v w
    have hOne : Tendsto (fun t : ℝ => 1 + t) (𝓝 0) (𝓝 1) := by
      have hc : ContinuousAt (fun t : ℝ => 1 + t) 0 :=
        continuous_const.continuousAt.add continuous_id.continuousAt
      simpa only [add_zero] using hc.tendsto
    have hLim := (hContOne (e.symm T) v w).tendsto.comp hOne
    rw [he, e.apply_symm_apply] at hLim
    apply hLim.congr'
    have hNear : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1 / 2 :=
      continuous_abs.continuousAt.tendsto.eventually (Iio_mem_nhds (by norm_num))
    filter_upwards [hNear] with t ht
    change ⟪basisVector v, (b (1 + t) (e.symm T) : Op G ℕ) (basisVector w)⟫_ℂ =
      ⟪basisVector v, (a t T : Op G ℕ) (basisVector w)⟫_ℂ
    rw [haApply t ht]

end

end OMA.R_mo_485683_R1_H3_R1
