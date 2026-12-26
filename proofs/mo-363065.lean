import OMAStatements.S_mo_363065
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_363065

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma upd (a b c z : E) : Function.update ![a, b, c] 0 z = ![z, b, c] := by
  funext i; fin_cases i <;> rfl

lemma sw (f : E [⋀^Fin 3]→L[ℝ] ℂ) (a b c : E) : f ![a, b, c] = -f ![b, a, c] := by
  have h := f.toAlternatingMap.map_swap ![b, a, c] (i := 0) (j := 1) (by decide)
  have e : (![b, a, c] ∘ Equiv.swap (0 : Fin 3) 1) = ![a, b, c] := by
    funext i; fin_cases i <;> rfl
  rw [e] at h
  exact h

lemma ad (f : E [⋀^Fin 3]→L[ℝ] ℂ) (a a' b c : E) :
    f ![a + a', b, c] = f ![a, b, c] + f ![a', b, c] := by
  have h := f.toAlternatingMap.map_update_add ![a, b, c] 0 a a'
  rw [upd, upd, upd] at h
  exact h

lemma ng (f : E [⋀^Fin 3]→L[ℝ] ℂ) (a b c : E) :
    f ![-a, b, c] = -f ![a, b, c] := by
  have h := f.toAlternatingMap.map_update_neg ![a, b, c] 0 a
  rw [upd, upd] at h
  exact h

lemma N_eq (J : E → E →L[ℝ] E) (x : E) (hJ : DifferentiableAt ℝ J x) (a b : E) :
    N J x a b = J x (-(fderiv ℝ J x b a)) + J x (fderiv ℝ J x a b) + -(fderiv ℝ J x (J x a) b)
      + fderiv ℝ J x (J x b) a := by
  have h (c w : E) : fderiv ℝ (fun y => J y c) x w = fderiv ℝ J x w c := by
    rw [fderiv_clm_apply hJ (differentiableAt_const c)]; simp
  simp only [N, VectorField.lieBracket, h]
  simp
  abel

lemma dJ (J : E → E →L[ℝ] E) (x : E) (hJ : DifferentiableAt ℝ J x)
    (h : ∀ᶠ y in nhds x, ∀ a, J y (J y a) = -a) (w a : E) :
    fderiv ℝ J x w (J x a) = -J x (fderiv ℝ J x w a) := by
  have h1 : (fun y => J y (J y a)) =ᶠ[nhds x] fun _ => -a := h.mono fun y hy => hy a
  have h2 := h1.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_clm_apply hJ (hJ.clm_apply (differentiableAt_const a)),
    fderiv_clm_apply hJ (differentiableAt_const a)] at h2
  have h3 := congrArg (fun L => L w) h2
  simp at h3
  exact eq_neg_of_add_eq_zero_right h3

lemma d1 (J : E → E →L[ℝ] E) (Ω : E → E [⋀^Fin 3]→L[ℝ] ℂ) (x : E)
    (hJ : DifferentiableAt ℝ J x) (hO : DifferentiableAt ℝ Ω x)
    (h : ∀ᶠ y in nhds x, ∀ a b c, Ω y ![J y a, b, c] = Complex.I * Ω y ![a, b, c])
    (w a b c : E) :
    fderiv ℝ Ω x w ![J x a, b, c] =
      Complex.I * fderiv ℝ Ω x w ![a, b, c] - Ω x ![fderiv ℝ J x w a, b, c] := by
  have h1 : (fun y => Ω y ![J y a, b, c]) =ᶠ[nhds x] fun y => Complex.I * Ω y ![a, b, c] :=
    h.mono fun y hy => hy a b c
  have h2 := h1.fderiv_eq (𝕜 := ℝ)
  have hg : ∀ i, HasFDerivAt ((![fun y => J y a, fun _ => b, fun _ => c] : Fin 3 → E → E) i)
      ((![(fderiv ℝ J x).flip a, 0, 0] : Fin 3 → E →L[ℝ] E) i) x := by
    intro i
    fin_cases i
    · have := hJ.hasFDerivAt.clm_apply (hasFDerivAt_const a x)
      simpa using this
    · exact hasFDerivAt_const b x
    · exact hasFDerivAt_const c x
  have h4 := hO.hasFDerivAt.continuousAlternatingMap_apply hg
  have e (y : E) : (fun i => (![fun y => J y a, fun _ => b, fun _ => c] : Fin 3 → E → E) i y)
      = ![J y a, b, c] := by
    funext i; fin_cases i <;> rfl
  simp only [e] at h4
  have h5 := (hO.hasFDerivAt.continuousAlternatingMap_apply_const ![a, b, c]).const_mul Complex.I
  rw [h4.fderiv, h5.fderiv] at h2
  have h3 := congrArg (fun L => L w) h2
  have z1 : Ω x ![J x a, 0, c] = 0 := (Ω x).map_coord_zero 1 rfl
  have z2 : Ω x ![J x a, b, 0] = 0 := (Ω x).map_coord_zero 2 rfl
  simp [Fin.sum_univ_three, z1, z2] at h3
  rw [upd] at h3
  linear_combination h3

lemma ext4 (Ω : E → E [⋀^Fin 3]→L[ℝ] ℂ) (x : E) (a b u v : E) :
    extDeriv Ω x ![a, b, u, v] = fderiv ℝ Ω x a ![b, u, v] - fderiv ℝ Ω x b ![a, u, v]
      + fderiv ℝ Ω x u ![a, b, v] - fderiv ℝ Ω x v ![a, b, u] := by
  have e0 : (0 : Fin 4).removeNth ![a, b, u, v] = ![b, u, v] := by
    funext i; fin_cases i <;> rfl
  have e1 : (1 : Fin 4).removeNth ![a, b, u, v] = ![a, u, v] := by
    funext i; fin_cases i <;> rfl
  have e2 : (2 : Fin 4).removeNth ![a, b, u, v] = ![a, b, v] := by
    funext i; fin_cases i <;> rfl
  have e3 : (3 : Fin 4).removeNth ![a, b, u, v] = ![a, b, u] := by
    funext i; fin_cases i <;> rfl
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_four,
    e0, e1, e2, e3]
  simp [pow_succ]
  ring

lemma part1 (J : E → E →L[ℝ] E) (Ω : E → E [⋀^Fin 3]→L[ℝ] ℂ) (x : E)
    (hJ : DifferentiableAt ℝ J x) (hO : DifferentiableAt ℝ Ω x)
    (h : ∀ᶠ y in nhds x, ∀ a b c, Ω y ![J y a, b, c] = Complex.I * Ω y ![a, b, c])
    (a b u v : E) : dbar Ω J x a b u v = -Ω x ![N J x a b, u, v] := by
  have D1 := d1 J Ω x hJ hO h
  have h0 := h.self_of_nhds
  have D2 (w a b c : E) : fderiv ℝ Ω x w ![a, J x b, c] =
      Complex.I * fderiv ℝ Ω x w ![a, b, c] - Ω x ![a, fderiv ℝ J x w b, c] := by
    rw [sw _ a, D1, sw _ a b, sw _ a (fderiv ℝ J x w b)]; ring
  have h2 (a b c : E) : Ω x ![a, J x b, c] = Complex.I * Ω x ![a, b, c] := by
    rw [sw, h0, sw _ a b]; ring
  rw [N_eq J x hJ]
  simp only [dbar, ext4 Ω x, ad, ng, h0, D1, D2, h2]
  ring_nf
  simp only [Complex.I_sq]
  ring

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_363065.main := by
  intro E _ _ U J Ω hU hJ hO hJJ hOJ
  have p1 : ∀ x ∈ U, ∀ a b u v, OMA.S_mo_363065.dbar Ω J x a b u v
      = -Ω x ![OMA.S_mo_363065.N J x a b, u, v] := fun x hx =>
    part1 J Ω x (hJ.differentiableAt (hU.mem_nhds hx)) (hO.differentiableAt (hU.mem_nhds hx))
      (Filter.eventually_of_mem (hU.mem_nhds hx) hOJ)
  have p2 : ∀ x ∈ U, (∀ a, (∀ u v, Ω x ![a, u, v] = 0) → a = 0) →
      ((∀ a b, OMA.S_mo_363065.N J x a b = 0) ↔
        ∀ a b u v, OMA.S_mo_363065.dbar Ω J x a b u v = 0) := by
    intro x hx hn
    constructor
    · intro h a b u v
      rw [p1 x hx, h, (Ω x).map_coord_zero 0 rfl, neg_zero]
    · intro h a b
      refine hn _ fun u v => ?_
      have := h a b u v
      rwa [p1 x hx, neg_eq_zero] at this
  refine ⟨p1, p2, ?_, ?_⟩
  · intro hn hd x hx
    refine (p2 x hx (hn x hx)).2 fun a b u v => ?_
    simp [OMA.S_mo_363065.dbar, hd x hx]
  · intro x hx a b
    have hJx := hJ.differentiableAt (hU.mem_nhds hx)
    have hd := dJ J x hJx (Filter.eventually_of_mem (hU.mem_nhds hx) hJJ)
    constructor
    · rw [N_eq J x hJx, N_eq J x hJx]
      simp only [map_neg]
      abel
    · rw [N_eq J x hJx, N_eq J x hJx]
      simp only [map_neg, map_add, hd, hJJ x hx, ContinuousLinearMap.neg_apply, neg_neg]
      abel
