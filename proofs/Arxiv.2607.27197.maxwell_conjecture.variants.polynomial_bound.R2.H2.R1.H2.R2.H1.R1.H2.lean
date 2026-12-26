import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of R1.H2: affine similarity normalization, L1 charge normalization,
Morse property preservation, and finite equilibrium sample extraction.
-/

namespace OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H2

open Arxiv.«2607.27197» Filter InnerProductSpace
open scoped Topology Gradient RealInnerProductSpace BigOperators

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Dual := E →L[ℝ] ℝ

noncomputable def coulomb (v : E) : E := (‖v‖ ^ 3)⁻¹ • v

noncomputable def force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) : E :=
  ∑ j, (q j / ‖x - a j‖ ^ 3) • (x - a j)

lemma force_eq_sum_coulomb {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    force q a x = ∑ j, q j • coulomb (x - a j) := by
  simp [force, coulomb, div_eq_mul_inv, smul_smul]

lemma grad_zero {V : E → ℝ} {x : E} :
    ∇ V x = 0 ↔ fderiv ℝ V x = 0 := by
  rw [← toDual_gradient]
  exact (toDual ℝ _).map_eq_zero_iff.symm

lemma hessian_iff (V : E → ℝ) (x : E) :
    HasNondegenerateHessianAt V x ↔ (fderiv ℝ (fderiv ℝ V) x).IsInvertible := by
  let L := fderiv ℝ (fderiv ℝ V) x
  change (∀ v : E, v ≠ 0 → ∃ w, iteratedFDeriv ℝ 2 V x ![v, w] ≠ 0) ↔ L.IsInvertible
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∀ v : E, v ≠ 0 → ∃ w, L v w ≠ 0) ↔ L.IsInvertible
  constructor
  · intro h
    have hk : L.ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      by_contra hn
      obtain ⟨w, hw⟩ := h v hn
      change L v = 0 at hv
      exact hw (by rw [hv]; rfl)
    have hdim : Module.finrank ℝ E = Module.finrank ℝ Dual :=
      (toDual ℝ E).toLinearEquiv.finrank_eq
    have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
        (LinearMap.ker_eq_bot.mp hk))
    exact ⟨ContinuousLinearEquiv.ofBijective L hk hr, rfl⟩
  · rintro ⟨A, hA⟩ v hv
    by_contra! h
    apply hv
    apply A.injective
    rw [map_zero]
    change (A : E →L[ℝ] Dual) v = 0
    rw [hA]
    ext w
    exact h w

lemma dist_derivative (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => dist y a) ((dist x a)⁻¹ • innerSL ℝ (x - a)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hs : HasFDerivAt (fun y : E => ‖y - a‖ ^ 2) (2 • innerSL ℝ (x - a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y
    simp [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  · simp only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
    norm_num

noncomputable def dCharge (q : ℝ) (a x : E) : E →L[ℝ] ℝ :=
  (-q / dist x a ^ 3) • innerSL ℝ (x - a)

lemma charge_derivative (q : ℝ) (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => q / dist y a) (dCharge q a x) x := by
  have hn : dist x a ≠ 0 := dist_ne_zero.mpr h
  have hd := dist_derivative a x h
  convert! ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul q using 1
  dsimp [dCharge]
  rw [smul_smul, smul_smul]
  congr 1
  field_simp

lemma potential_derivative {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E)
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = ∑ j, dCharge (q j) (a j) x :=
  (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => charge_derivative (q j) (a j) x (hx j))).fderiv

lemma coulomb_smooth {v : E} (h : v ≠ 0) : ContDiffAt ℝ 1 coulomb v := by
  have hn : ContDiffAt ℝ 1 (fun z : E => ‖z‖) v := contDiffAt_id.norm ℝ h
  exact ((hn.pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr h))).smul contDiffAt_id

lemma force_smooth {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) : ContDiffAt ℝ 1 (force q a) x := by
  have heq : force q a = fun y => ∑ j, q j • coulomb (y - a j) :=
    funext (force_eq_sum_coulomb q a)
  rw [heq]
  apply ContDiffAt.sum
  intro j _
  have hs : ContDiffAt ℝ 1 (fun y : E => y - a j) x := contDiffAt_id.sub contDiffAt_const
  have hk := (coulomb_smooth (sub_ne_zero.mpr (hx j))).comp x hs
  exact (contDiffAt_const (c := q j)).smul hk

lemma deriv_force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = (innerSL ℝ) (-force q a x) := by
  rw [potential_derivative _ _ _ hx, force_eq_sum_coulomb, map_neg, map_sum,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [dCharge, coulomb, map_smul, smul_smul, dist_eq_norm, div_eq_mul_inv]

lemma mem_eq {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    x ∈ equilibria q a ↔ (∀ j, x ≠ a j) ∧ force q a x = 0 := by
  change (x ∉ Set.range a ∧ _) ↔ _
  have haway : x ∉ Set.range a ↔ ∀ j, x ≠ a j := by simp [eq_comm]
  rw [haway]
  apply and_congr_right
  intro hx
  rw [grad_zero, deriv_force q a hx]
  change (toDual ℝ E) (-force q a x) = 0 ↔ _
  simp

lemma hessian_iff_inj {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    HasNondegenerateHessianAt (potential q a) x ↔ Function.Injective (fderiv ℝ (force q a) x) := by
  have hh : fderiv ℝ (potential q a) =ᶠ[𝓝 x] fun y => innerSL ℝ (-force q a y) := by
    filter_upwards [eventually_all.mpr (fun j => isOpen_compl_singleton.mem_nhds (hx j))] with y hy
    exact deriv_force q a hy
  have hd := (innerSL ℝ (E := E)).hasFDerivAt.comp x
    ((force_smooth q a hx).differentiableAt one_ne_zero).hasFDerivAt.neg
  rw [hessian_iff, hh.fderiv_eq]
  change (fderiv ℝ (innerSL ℝ (E := E) ∘ (-force q a)) x).IsInvertible ↔ _
  rw [hd.fderiv]
  let L := fderiv ℝ (force q a) x
  constructor
  · rintro ⟨A, hA⟩ v w h
    apply A.injective
    change (A : E →L[ℝ] (E →L[ℝ] ℝ)) v = (A : E →L[ℝ] (E →L[ℝ] ℝ)) w
    rw [hA]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, h]
  · intro h
    have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) rfl).mp h
    let B := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h)
      (LinearMap.range_eq_top.mpr hsur)
    refine ⟨(B.trans (ContinuousLinearEquiv.neg ℝ)).trans (toDual ℝ E).toContinuousLinearEquiv, ?_⟩
    rfl

lemma exists_site_ne {n : ℕ} (hn : 0 < n) (a : Fin n → E)
    (hspan : affineSpan ℝ (Set.range a) = ⊤) :
    ∃ j : Fin n, a j ≠ a ⟨0, hn⟩ := by
  by_contra! hall
  have hsub : Set.range a ⊆ {a ⟨0, hn⟩} := by
    rintro _ ⟨j, rfl⟩
    exact hall j
  have hle : affineSpan ℝ (Set.range a) ≤ affineSpan ℝ ({a ⟨0, hn⟩} : Set E) :=
    affineSpan_mono ℝ hsub
  rw [hspan] at hle
  have htop : affineSpan ℝ ({a ⟨0, hn⟩} : Set E) = ⊤ := top_unique hle
  have hdir : (affineSpan ℝ ({a ⟨0, hn⟩} : Set E)).direction = ⊤ := by
    rw [htop, AffineSubspace.direction_top]
  rw [direction_affineSpan, vectorSpan_singleton] at hdir
  have hdim := congrArg (fun S : Submodule ℝ E => Module.finrank ℝ S) hdir
  rw [finrank_bot, finrank_top, finrank_euclideanSpace_fin] at hdim
  omega

theorem main_proof :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1.H2 := by
  classical
  intro n hn p b hb hp hmorse hspan k hk
  obtain ⟨s, hs_sub, hs_card⟩ := Set.exists_subset_encard_eq hk
  have hs_fin : s.Finite := Set.finite_of_encard_eq_coe hs_card
  let S₀ : Finset E := hs_fin.toFinset
  have hS₀_card : S₀.card = k := by
    exact_mod_cast hs_fin.encard_eq_coe_toFinset_card.symm.trans hs_card
  have hS₀_mem : ∀ x ∈ S₀, x ∈ equilibria p b :=
    fun x hx => hs_sub (hs_fin.mem_toFinset.mp hx)
  let v : E := b ⟨0, hn⟩
  obtain ⟨j₁, hj₁⟩ := exists_site_ne hn b hspan
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hj₀max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun j => ‖b j - v‖) huniv
  let R : ℝ := ‖b j₀ - v‖
  have hRpos : 0 < R := lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hj₁))
    (hj₀max j₁ (Finset.mem_univ _))
  let L₁ : ℝ := ∑ j, |p j|
  have hL₁pos : 0 < L₁ := by
    have h0 : 0 < |p ⟨0, hn⟩| := abs_pos.mpr (hp ⟨0, hn⟩)
    exact lt_of_lt_of_le h0 (Finset.single_le_sum (fun j _ => abs_nonneg (p j))
      (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
  let φ : E → E := fun x => R⁻¹ • (x - v)
  let ψ : E → E := fun z => v + R • z
  have hφψ : ∀ z : E, φ (ψ z) = z := fun z => by
    simp only [φ, ψ, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hRpos.ne', one_smul]
  have hφinj : Function.Injective φ := fun x y h => by
    have h1 := smul_right_injective E (inv_ne_zero hRpos.ne') h
    exact sub_left_injective h1
  let b' : Fin n → E := fun j => φ (b j)
  let p' : Fin n → ℝ := fun j => L₁⁻¹ * p j
  have hb'_inj : Function.Injective b' := hφinj.comp hb
  have hb'_span : affineSpan ℝ (Set.range b') = ⊤ := by
    have hvec : vectorSpan ℝ (Set.range b) ≤ vectorSpan ℝ (Set.range b') := by
      rw [vectorSpan_def]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨_, ⟨j, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
      have hmem : b' j -ᵥ b' i ∈ vectorSpan ℝ (Set.range b') :=
        vsub_mem_vectorSpan ℝ ⟨j, rfl⟩ ⟨i, rfl⟩
      have heq : b j -ᵥ b i = R • (b' j -ᵥ b' i) := by
        simp only [vsub_eq_sub, b', φ, ← smul_sub, smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul]
        abel
      change b j -ᵥ b i ∈ vectorSpan ℝ (Set.range b')
      rw [heq]
      exact Submodule.smul_mem _ R hmem
    have hdir_b : vectorSpan ℝ (Set.range b) = ⊤ := by
      rw [← direction_affineSpan, hspan, AffineSubspace.direction_top]
    have hdir_b' : (affineSpan ℝ (Set.range b')).direction = ⊤ := by
      rw [direction_affineSpan]
      exact top_unique (hdir_b ▸ hvec)
    ext y
    simp only [AffineSubspace.mem_top, iff_true]
    have h0 : b' ⟨0, hn⟩ ∈ affineSpan ℝ (Set.range b') :=
      subset_affineSpan ℝ _ ⟨⟨0, hn⟩, rfl⟩
    have hy : y -ᵥ b' ⟨0, hn⟩ ∈ (affineSpan ℝ (Set.range b')).direction := by
      rw [hdir_b']; trivial
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hy h0
  have hb'0 : b' ⟨0, hn⟩ = 0 := by simp [b', φ, v]
  have hb'le : ∀ j, ‖b' j‖ ≤ 1 := fun j => by
    simp only [b', φ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRpos)]
    calc R⁻¹ * ‖b j - v‖ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left (hj₀max j (Finset.mem_univ _))
          (inv_nonneg.mpr hRpos.le)
      _ = 1 := inv_mul_cancel₀ hRpos.ne'
  have hb'eq : ∃ j, ‖b' j‖ = 1 := ⟨j₀, by
    simp only [b', φ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRpos)]
    exact inv_mul_cancel₀ hRpos.ne'⟩
  have hp'nz : ∀ j, p' j ≠ 0 := fun j => mul_ne_zero (inv_ne_zero hL₁pos.ne') (hp j)
  have hp'l1 : (∑ j, |p' j|) = 1 := by
    simp only [p', abs_mul, abs_of_pos (inv_pos.mpr hL₁pos), ← Finset.mul_sum]
    exact inv_mul_cancel₀ hL₁pos.ne'
  have hforce_φ : ∀ y : E, force p' b' (φ y) = (L₁⁻¹ * R ^ 2) • force p b y := fun y => by
    simp only [force, p', Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hsub : φ y - b' j = R⁻¹ • (y - b j) := by
      simp only [φ, b', ← smul_sub]
      congr 1
      abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRpos), smul_smul, smul_smul]
    congr 1
    by_cases hny : ‖y - b j‖ = 0
    · simp [hny]
    · field_simp [hRpos.ne', hL₁pos.ne', hny]
  have hfderiv_φ : ∀ {x : E}, (∀ j, x ≠ b j) →
      fderiv ℝ (force p' b') (φ x) = (L₁⁻¹ * R ^ 3) • fderiv ℝ (force p b) x := fun {x} hx => by
    have hbx : ∀ j, φ x ≠ b' j := fun j h => hx j (hφinj h)
    have hφd : HasFDerivAt φ (R⁻¹ • ContinuousLinearMap.id ℝ E) x :=
      ((hasFDerivAt_id x).sub_const v).const_smul R⁻¹
    have hcomp := (((force_smooth p' b' hbx).differentiableAt one_ne_zero).hasFDerivAt).comp x hφd
    have hrhs : HasFDerivAt (fun y => (L₁⁻¹ * R ^ 2) • force p b y)
        ((L₁⁻¹ * R ^ 2) • fderiv ℝ (force p b) x) x :=
      ((force_smooth p b hx).differentiableAt one_ne_zero).hasFDerivAt.const_smul (L₁⁻¹ * R ^ 2)
    have heq : (force p' b' ∘ φ) = fun y => (L₁⁻¹ * R ^ 2) • force p b y := funext hforce_φ
    rw [heq] at hcomp
    have huniq := hcomp.unique hrhs
    ext u : 1
    have hu := congrArg (fun L : E →L[ℝ] E => L (R • u)) huniq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, smul_smul, inv_mul_cancel₀ hRpos.ne', one_smul] at hu
    rw [ContinuousLinearMap.smul_apply, hu, map_smul, smul_smul]
    congr 1
    ring
  have hmorse' : ∀ z ∈ equilibria p' b', HasNondegenerateHessianAt (potential p' b') z := by
    intro z hz
    obtain ⟨hz_away, hfz⟩ := (mem_eq p' b' z).mp hz
    let x := ψ z
    have hφx : φ x = z := hφψ z
    have hx_away : ∀ j, x ≠ b j := fun j h => hz_away j (by rw [← hφx, h])
    have hscale_ne : L₁⁻¹ * R ^ 2 ≠ 0 :=
      mul_ne_zero (inv_ne_zero hL₁pos.ne') (pow_ne_zero 2 hRpos.ne')
    have hfx : force p b x = 0 := by
      have h1 : (L₁⁻¹ * R ^ 2) • force p b x = 0 := by
        rw [← hforce_φ x, hφx, hfz]
      exact (smul_eq_zero.mp h1).resolve_left hscale_ne
    have hx_eq : x ∈ equilibria p b := (mem_eq p b x).mpr ⟨hx_away, hfx⟩
    have hx_inj : Function.Injective (fderiv ℝ (force p b) x) :=
      (hessian_iff_inj p b hx_away).mp (hmorse x hx_eq)
    rw [hessian_iff_inj p' b' hz_away, ← hφx, hfderiv_φ hx_away]
    have hc_ne : L₁⁻¹ * R ^ 3 ≠ 0 :=
      mul_ne_zero (inv_ne_zero hL₁pos.ne') (pow_ne_zero 3 hRpos.ne')
    intro u w huw
    apply hx_inj
    exact smul_right_injective E hc_ne huw
  let S : Finset E := S₀.image φ
  have hS_mem : ∀ z ∈ S, z ∈ equilibria p' b' := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hx_away, hfx⟩ := (mem_eq p b x).mp (hS₀_mem x hx)
    refine (mem_eq p' b' (φ x)).mpr ⟨fun j h => hx_away j (hφinj h), ?_⟩
    rw [hforce_φ, hfx, smul_zero]
  have hS_card : S.card = k := by
    rw [Finset.card_image_of_injective S₀ hφinj, hS₀_card]
  exact ⟨p', b', S, hb'_inj, hb'_span, hb'0, hb'le, hb'eq, hp'nz, hp'l1, hmorse', hS_mem, hS_card⟩

end OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H2

theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1.H2 :=
  OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H2.main_proof
