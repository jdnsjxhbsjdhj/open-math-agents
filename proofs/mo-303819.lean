import OMAStatements.S_mo_303819
import Mathlib

open Topology Manifold OMA.S_mo_303819

namespace Aux303819

lemma tau_ne : tau ≠ 0 := by
  unfold tau
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

lemma int_of_exp {z : ℂ} (h : Complex.exp (tau * z) = 1) : ∃ n : ℤ, z = n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨n, mul_left_cancel₀ tau_ne ?_⟩
  rw [hn]; unfold tau; ring

lemma int_section {V : Type} [TopologicalSpace V] (W S : Set V) (hW : IsOpen W) (hS : Dense Sᶜ)
    (φ : V → ℂ) (hφ : ContinuousOn φ W) (h : ∀ x ∈ W, x ∉ S → Complex.exp (tau * φ x) = 1) :
    ∃ m : V → ℤ, ContinuousOn m W ∧ ∀ x ∈ W, φ x = m x := by
  have h1 : Set.EqOn (fun x => Complex.exp (tau * φ x)) (fun _ => 1) W := by
    refine Set.EqOn.of_subset_closure (s := W ∩ Sᶜ) (fun x hx => h x hx.1 hx.2) ?_ continuousOn_const
      Set.inter_subset_left (hS.open_subset_closure_inter hW)
    exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hφ)
  have h2 : ∀ x ∈ W, φ x = (round (φ x).re : ℤ) := by
    intro x hx
    obtain ⟨n, hn⟩ := int_of_exp (h1 hx)
    rw [hn]; simp
  refine ⟨fun x => round (φ x).re, ?_, h2⟩
  rw [Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff]
  refine (Complex.continuous_re.comp_continuousOn hφ).congr fun x hx => ?_
  have := congrArg Complex.re (h2 x hx)
  simpa using this.symm

lemma exp_cobound {V ι : Type} [TopologicalSpace V] {Reg : (V → ℂ) → Set V → Prop} {U : ι → Set V} {S : Set V}
    {f : ι → V → ℂ} {h : ι → ι → V → ℂ} (H : Equations Reg U S f h) (a b c : ι) (x : V)
    (hx : x ∈ U a ∩ U b ∩ U c) (hS : x ∉ S) : Complex.exp (tau * cobound h a b c x) = 1 := by
  obtain ⟨⟨ha, hb⟩, hc⟩ := hx
  have h1 := H.trans a b x ⟨ha, hb⟩
  have h2 := H.trans b c x ⟨hb, hc⟩
  have h3 := H.trans a c x ⟨ha, hc⟩
  have h0 : f c x ≠ 0 := fun h => hS ((H.zero c x hc).1 h)
  rw [h2, h3, ← mul_assoc] at h1
  have h4 := mul_right_cancel₀ h0 h1
  unfold cobound
  rw [mul_sub, mul_add, Complex.exp_sub, Complex.exp_add, h4, div_self]
  exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

section diff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {V : Type} [TopologicalSpace V] [ChartedSpace E V]

lemma hol_at {f : V → ℂ} {U : Set V} (hf : Hol E f U) (hU : IsOpen U) {x : V} (hx : x ∈ U) :
    HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f x (d (E := E) f x) :=
  ((hf x hx).mdifferentiableAt (hU.mem_nhds hx)).hasMFDerivAt

lemma has_exp {h : V → ℂ} {x : V} {h' : TangentSpace 𝓘(ℂ, E) x →L[ℂ] ℂ}
    (hh : HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) h x h') :
    HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (fun y => Complex.exp (tau * h y)) x
      ((Complex.exp (tau * h x) * tau) • h') := by
  have g : HasDerivAt (fun z : ℂ => Complex.exp (tau * z)) (Complex.exp (tau * h x) * tau) (h x) := by
    simpa using ((hasDerivAt_id (h x)).const_mul tau).cexp
  have := HasMFDerivAt.comp x g.hasFDerivAt.hasMFDerivAt hh
  refine this.congr_mfderiv ?_
  ext v
  change h' v * (Complex.exp (tau * h x) * tau) = (Complex.exp (tau * h x) * tau) * h' v
  ring

lemma has_sum {κ : Type} (s : Finset κ) (c : κ → ℂ) (h : κ → V → ℂ) (x : V)
    (h' : κ → E →L[ℂ] ℂ) (hh : ∀ k, HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (h k) x (h' k)) :
    HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (fun y => ∑ k ∈ s, c k * h k y) x (∑ k ∈ s, c k • h' k : E →L[ℂ] ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, show (fun y : V => ∑ k ∈ (∅ : Finset κ), c k * h k y) = fun _ => 0 from
      funext fun y => Finset.sum_empty]
    exact hasMFDerivAt_const (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, ℂ)) (0 : ℂ) x
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, show (fun y : V => ∑ k ∈ insert a s, c k * h k y) =
      (c a • h a) + fun y => ∑ k ∈ s, c k * h k y from funext fun y => Finset.sum_insert ha]
    exact ((hh a).const_smul (c a)).add ih

lemma dlog_eq {U W : Set V} (hU : IsOpen U) (hW : IsOpen W) {f g h : V → ℂ} (hf : Hol E f U) (hg : Hol E g W)
    (hh : Hol E h (U ∩ W)) (e : ∀ x ∈ U ∩ W, f x = Complex.exp (tau * h x) * g x) {x : V} (hx : x ∈ U ∩ W)
    (hg0 : g x ≠ 0) :
    (tau * f x)⁻¹ • d (E := E) f x - (tau * g x)⁻¹ • d (E := E) g x = d (E := E) h x := by
  have h1 := (has_exp (hol_at hh (hU.inter hW) hx)).mul (hol_at hg hW hx.2)
  have h2 : f =ᶠ[𝓝 x] fun y => Complex.exp (tau * h y) * g y :=
    Filter.eventually_of_mem ((hU.inter hW).mem_nhds hx) e
  have h3 := (h1.congr_of_eventuallyEq h2).mfderiv
  have h4 : d (E := E) f x = Complex.exp (tau * h x) • d (E := E) g x +
      g x • ((Complex.exp (tau * h x) * tau) • d (E := E) h x) := h3
  have he := Complex.exp_ne_zero (tau * h x)
  have ht := tau_ne
  rw [h4, e x hx]
  ext v
  change (tau * (Complex.exp (tau * h x) * g x))⁻¹ * (Complex.exp (tau * h x) * d (E := E) g x v +
      g x * ((Complex.exp (tau * h x) * tau) * d (E := E) h x v)) - (tau * g x)⁻¹ * d (E := E) g x v =
    d (E := E) h x v
  field_simp
  ring

lemma form_eq {ι κ : Type} [Fintype κ] (U : ι → Set V) (S : κ → Set V)
    (f : κ → ι → V → ℂ) (h : κ → ι → ι → V → ℂ) (hU : ∀ a, IsOpen (U a))
    (H : ∀ k, Equations (Hol E) U (S k) (f k) (h k)) (c : κ → ℂ) (a b : ι) (x : V) (hx : x ∈ U a ∩ U b)
    (hS : ∀ k, x ∉ S k) :
    logForm (E := E) c (fun k => f k a) x - logForm (E := E) c (fun k => f k b) x =
      ∑ k, c k • d (E := E) (h k a b) x := by
  unfold logForm
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← dlog_eq (hU a) (hU b) ((H k).reg a) ((H k).reg b) ((H k).reg_log a b) ((H k).trans a b) hx
    (fun h0 => hS k (((H k).zero b x hx.2).1 h0)), smul_sub, smul_smul, smul_smul]

lemma d_sum {ι κ : Type} [Fintype κ] (U : ι → Set V) (S : κ → Set V)
    (f : κ → ι → V → ℂ) (h : κ → ι → ι → V → ℂ) (hU : ∀ a, IsOpen (U a))
    (H : ∀ k, Equations (Hol E) U (S k) (f k) (h k)) (c : κ → ℂ) (a b : ι) (x : V) (hx : x ∈ U a ∩ U b) :
    HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (fun y => ∑ k, c k * h k a b y) x (∑ k, c k • d (E := E) (h k a b) x) :=
  has_sum Finset.univ c (fun k => h k a b) x _
    fun k => hol_at ((H k).reg_log a b) ((hU a).inter (hU b)) hx

end diff

end Aux303819

open Aux303819 in
theorem OMA.solution : type_of% @OMA.S_mo_303819.main := by
  classical
  intro E _ _ V _ _ _ ι κ _ U S f h hU hcov hS H
  have hcont : ∀ k a b, ContinuousOn (h k a b) (U a ∩ U b) := fun k a b => ((H k).reg_log a b).continuousOn
  have hcob : ∀ k a b c, ContinuousOn (cobound (h k) a b c) (U a ∩ U b ∩ U c) := by
    intro k a b c
    unfold cobound
    exact (((hcont k a b).mono fun x hx => hx.1).add ((hcont k b c).mono fun x hx => ⟨hx.1.2, hx.2⟩)).sub
      ((hcont k a c).mono fun x hx => ⟨hx.1.1, hx.2⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro c a b x hx hxS
    rw [form_eq U S f h hU H c a b x hx hxS]
    exact (d_sum U S f h hU H c a b x hx).mfderiv.symm
  · have ex : ∀ k a b c, ∃ m : V → ℤ, ContinuousOn m (U a ∩ U b ∩ U c) ∧
        ∀ x ∈ U a ∩ U b ∩ U c, cobound (h k) a b c x = m x := fun k a b c =>
      int_section _ (S k) (((hU a).inter (hU b)).inter (hU c)) (hS k) _ (hcob k a b c)
        fun x hx hxS => exp_cobound (H k) a b c x hx hxS
    choose n hn1 hn2 using ex
    refine ⟨n, hn1, hn2, ?_, ?_, ?_⟩
    · rintro k a b c e x ⟨⟨⟨ha, hb⟩, hc⟩, he⟩
      have h1 := hn2 k b c e x ⟨⟨hb, hc⟩, he⟩
      have h2 := hn2 k a c e x ⟨⟨ha, hc⟩, he⟩
      have h3 := hn2 k a b e x ⟨⟨ha, hb⟩, he⟩
      have h4 := hn2 k a b c x ⟨⟨ha, hb⟩, hc⟩
      have : ((n k b c e x - n k a c e x + n k a b e x - n k a b c x : ℤ) : ℂ) = 0 := by
        push_cast
        rw [← h1, ← h2, ← h3, ← h4]
        unfold cobound; ring
      exact_mod_cast this
    · intro c a b e x hx
      simp only [← hn2 _ a b e x hx]
      unfold cobound
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    · intro k f' h' u H' hu hfu
      have ex2 : ∀ a b, ∃ m : V → ℤ, ContinuousOn m (U a ∩ U b) ∧
          ∀ x ∈ U a ∩ U b, h' a b x - h k a b x - u a x + u b x = m x := by
        intro a b
        refine int_section _ (S k) ((hU a).inter (hU b)) (hS k)
          (fun x => h' a b x - h k a b x - u a x + u b x) ?_ ?_
        · exact ((((H'.reg_log a b).sub (hcont k a b)).sub ((hu a).mono fun x hx => hx.1)).add
            ((hu b).mono fun x hx => hx.2))
        · intro x hx hxS
          have h0 : f k b x ≠ 0 := fun h => hxS (((H k).zero b x hx.2).1 h)
          have e1 := H'.trans a b x hx
          rw [hfu a x hx.1, hfu b x hx.2, (H k).trans a b x hx, ← mul_assoc, ← mul_assoc] at e1
          have e2 := mul_right_cancel₀ h0 e1
          rw [← Complex.exp_add, ← Complex.exp_add] at e2
          rw [show tau * (h' a b x - h k a b x - u a x + u b x) =
            (tau * h' a b x + tau * u b x) - (tau * u a x + tau * h k a b x) by ring, Complex.exp_sub, ← e2,
            div_self (Complex.exp_ne_zero _)]
      choose m hm1 hm2 using ex2
      refine ⟨m, hm1, ?_⟩
      rintro a b c x ⟨⟨ha, hb⟩, hc⟩
      rw [← hn2 k a b c x ⟨⟨ha, hb⟩, hc⟩]
      unfold cobound
      push_cast
      rw [← hm2 a b x ⟨ha, hb⟩, ← hm2 b c x ⟨hb, hc⟩, ← hm2 a c x ⟨ha, hc⟩]
      ring
  · intro c e w he hw hSc hglue
    have hSu : IsClosed (⋃ k, S k) := isClosed_iUnion_of_finite hSc
    have key : ∀ a b x, x ∈ U a ∩ U b → (∀ k, x ∉ S k) →
        logForm (E := E) c (fun k => f k a) x - d (E := E) (w a) x =
        logForm (E := E) c (fun k => f k b) x - d (E := E) (w b) x := by
      intro a b x hx hxS
      have hxS' : x ∉ ⋃ k, S k := by simpa using hxS
      have h1 := form_eq U S f h hU H c a b x hx hxS
      have h2 := d_sum U S f h hU H c a b x hx
      have h3 := (hol_at (hw a) ((hU a).sdiff hSu) ⟨hx.1, hxS'⟩).sub
        (hol_at (hw b) ((hU b).sdiff hSu) ⟨hx.2, hxS'⟩)
      have h4 : (fun y => ∑ k, c k * h k a b y) =ᶠ[𝓝 x] fun y => (w a - w b) y + e a b x := by
        filter_upwards [he a b x hx, ((hU a).inter (hU b)).mem_nhds hx, hSu.isOpen_compl.mem_nhds hxS']
          with y h5 h6 h7
        have h8 := hglue a b y h6 (by simpa using h7)
        rw [Pi.sub_apply, ← h8, ← h5]; ring
      have h5 := h3.add (hasMFDerivAt_const (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, ℂ)) (e a b x) x)
      have h6 := h2.mfderiv.symm.trans (h5.congr_of_eventuallyEq h4).mfderiv
      have h7 : (∑ k, c k • d (E := E) (h k a b) x) = d (E := E) (w a) x - d (E := E) (w b) x := by
        exact h6.trans (add_zero _)
      rw [h7] at h1
      rw [sub_eq_sub_iff_add_eq_add] at h1 ⊢
      rw [h1, add_comm]
    have hx : ∀ x, ∃ a, x ∈ U a := fun x => by simpa using (hcov ▸ Set.mem_univ x : x ∈ ⋃ a, U a)
    choose r hr using hx
    exact ⟨fun x => logForm (E := E) c (fun k => f k (r x)) x - d (E := E) (w (r x)) x,
      fun a x ha hxS => key (r x) a x ⟨hr x, ha⟩ hxS⟩
