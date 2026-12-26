import OMAStatements.S_mo_132245
import Mathlib

namespace OMA_Helpers

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma chain {F K : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup K]
    [NormedSpace ℝ K] (g : F → K) (hg : Differentiable ℝ g) (x : ℝ → F) (x' : F) (t : ℝ)
    (hx : HasDerivAt x x' t) : HasDerivAt (fun τ => g (x τ)) (fderiv ℝ g (x t) x') t :=
  HasFDerivAt.comp_hasDerivAt (f := x) t (hg (x t)).hasFDerivAt hx

lemma app (A : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E)) (hA : Differentiable ℝ A) (l : ℝ → ℝ × ℝ)
    (l' : ℝ × ℝ) (t : ℝ) (hl : HasDerivAt l l' t) (w : ℝ × ℝ) :
    HasDerivAt (fun τ => A (l τ) w) (fderiv ℝ A (l t) l' w) t := by
  have h := (chain A hA l l' t hl).clm_apply (hasDerivAt_const t w)
  simpa using h

lemma tri (G : E → E →L[ℝ] E →L[ℝ] ℝ) (hGd : Differentiable ℝ G)
    (x y z : ℝ → E) (x' y' z' : E) (t : ℝ) (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t)
    (hz : HasDerivAt z z' t) : HasDerivAt (fun τ => G (x τ) (y τ) (z τ))
        (fderiv ℝ G (x t) x' (y t) (z t) + G (x t) y' (z t) + G (x t) (y t) z') t := by
  have h1 := chain G hGd x x' t hx
  have h := (h1.clm_apply hy).clm_apply hz
  simpa using h

lemma lt (s t : ℝ) : HasDerivAt (fun τ : ℝ => (s, τ)) ((0 : ℝ), (1 : ℝ)) t :=
  (hasDerivAt_const t s).prodMk (hasDerivAt_id t)

lemma ls (s t : ℝ) : HasDerivAt (fun σ : ℝ => (σ, t)) ((1 : ℝ), (0 : ℝ)) s :=
  (hasDerivAt_id s).prodMk (hasDerivAt_const s t)

lemma fields (c : ℝ → ℝ → E) (hc : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => c p.1 p.2)) :
    ∃ S T A B : ℝ → ℝ → E,
      (∀ s t, HasDerivAt (fun τ => c s τ) (T s t) t) ∧
      (∀ s t, HasDerivAt (fun σ => c σ t) (S s t) s) ∧
      (∀ s t, HasDerivAt (fun τ => T s τ) (A s t) t) ∧
      (∀ s t, HasDerivAt (fun τ => S s τ) (B s t) t) ∧
      (∀ s t, HasDerivAt (fun σ => T σ t) (B s t) s) := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ × ℝ → E, C = fun p => c p.1 p.2 := ⟨_, rfl⟩
  rw [← hC] at hc
  have hCc : ∀ s t, c s t = C (s, t) := fun s t => by rw [hC]
  have hCd : Differentiable ℝ C := hc.differentiable (by simp)
  have hDC : Differentiable ℝ (fderiv ℝ C) :=
    (hc.fderiv_right (m := 1) (by norm_cast)).differentiable (by simp)
  have hC2 : ContDiff ℝ 2 C := by exact_mod_cast contDiff_infty.1 hc 2
  refine ⟨fun s t => fderiv ℝ C (s, t) (1, 0), fun s t => fderiv ℝ C (s, t) (0, 1),
    fun s t => fderiv ℝ (fderiv ℝ C) (s, t) (0, 1) (0, 1),
    fun s t => fderiv ℝ (fderiv ℝ C) (s, t) (0, 1) (1, 0), ?_, ?_, ?_, ?_, ?_⟩
  · intro s t
    simp only [hCc]
    exact chain C hCd _ _ t (lt s t)
  · intro s t
    simp only [hCc]
    exact chain C hCd _ _ s (ls s t)
  · exact fun s t => app _ hDC _ _ t (lt s t) _
  · exact fun s t => app _ hDC _ _ t (lt s t) _
  · intro s t
    have hs : fderiv ℝ (fderiv ℝ C) (s, t) (0, 1) (1, 0)
        = fderiv ℝ (fderiv ℝ C) (s, t) (1, 0) (0, 1) :=
      (hC2.contDiffAt (x := (s, t))).isSymmSndFDerivAt (by simp) (0, 1) (1, 0)
    simp only [hs]
    exact app _ hDC _ _ s (ls s t) _

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_132245.main := by
  intro E _ _ G c hG hsymm hc hper hgeo
  have hGd : Differentiable ℝ G := hG.differentiable (by simp)
  obtain ⟨S, T, A, B, hct, hcs, hTt, hSt, hTs⟩ := fields c hc
  have hd : ∀ s, deriv (c s) = T s := fun s => funext fun t => (hct s t).deriv
  have geo : ∀ s t h, 2 * (fderiv ℝ G (c s t) (T s t) (T s t) h
      + G (c s t) (A s t) h) = fderiv ℝ G (c s t) h (T s t) (T s t) := by
    intro s t h
    have h1 := hgeo s t h
    rw [hd] at h1
    have h2 := (tri G hGd _ _ _ _ _ _ t (hct s t) (hTt s t) (hasDerivAt_const t h)).const_mul 2
    have h3 := h2.unique h1
    simpa using h3
  obtain ⟨e, he⟩ : ∃ e : ℝ → ℝ → ℝ, ∀ s t, e s t = G (c s t) (T s t) (T s t) :=
    ⟨_, fun _ _ => rfl⟩
  have het : ∀ s t t', e s t = e s t' := by
    intro s
    have h0 : ∀ t, HasDerivAt (e s) 0 t := by
      intro t
      have h := tri G hGd _ _ _ _ _ _ t (hct s t) (hTt s t) (hTt s t)
      rw [show e s = fun τ => G (c s τ) (T s τ) (T s τ) from funext (he s)]
      convert h using 1
      have := geo s t (T s t)
      rw [hsymm (c s t) (T s t) (A s t)]
      linarith
    exact is_const_of_deriv_eq_zero (fun t => (h0 t).differentiableAt) (fun t => (h0 t).deriv)
  have hTp : ∀ s, T s 1 = T s 0 := by
    intro s
    have h1 := (hct s (0 + 1)).comp_add_const 0 1
    simp only [hper] at h1
    simpa using h1.unique (hct s 0)
  have hSp : ∀ s, S s 1 = S s 0 := by
    intro s
    have h1 := hcs s (0 + 1)
    simp only [hper] at h1
    simpa using h1.unique (hcs s 0)
  have hes : ∀ s, HasDerivAt (fun σ => e σ 0) 0 s := by
    intro s
    have hF := fun t =>
      (tri G hGd _ _ _ _ _ _ t (hct s t) (hTt s t) (hSt s t)).const_mul 2
    obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_zero (zero_lt_one' ℝ)
      (fun t _ => (hF t).continuousAt.continuousWithinAt)
      (by
        have := hper s 0
        rw [zero_add] at this
        simp only [this, hTp, hSp]) (fun t _ => hF t)
    have h := tri G hGd _ _ _ _ _ _ s (hcs s t) (hTs s t) (hTs s t)
    rw [show (fun σ => e σ 0) = fun σ => G (c σ t) (T σ t) (T σ t) from
      funext fun σ => (het σ 0 t).trans (he σ t)]
    convert h using 1
    have := geo s t (S s t)
    rw [hsymm (c s t) (B s t) (T s t)]
    linarith
  intro s₁ t₁ s₂ t₂
  simp only [OMA.S_mo_132245.vel, hd]
  rw [← he, ← he, het s₁ t₁ 0, het s₂ t₂ 0]
  exact is_const_of_deriv_eq_zero (f := fun σ => e σ 0)
    (fun t => (hes t).differentiableAt) (fun t => (hes t).deriv) s₁ s₂
