import OMAReductions.R_mo_373510_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of Elliptic Deformation of Compact Hyperkahler Surfaces (mo-373510.R1.H2.R1.H2)

This file reduces OMA.R_mo_373510_R1_H2_R1.H2 (every compact hyperkahler surface deforms to an
elliptic compact hyperkahler surface) to three classical complex-geometric theorems:

1. H1 (Existence of a holomorphic pencil on a K3 deformation): Every compact hyperkahler surface
   is deformation equivalent (via finite chains of smooth proper 1-parameter submersions) to a
   compact hyperkahler surface with a nonconstant holomorphic map to a compact simply
   connected complex curve whose regular fibers are connected.
2. H2 (Finiteness of critical values): For any nonconstant holomorphic map from a compact
   connected complex surface to a compact connected complex curve, the set of critical values
   is finite.
3. H3 (Uniformization of compact curves with a nowhere-vanishing holomorphic 1-form): Every
   compact connected complex 1-manifold with a nowhere-vanishing global holomorphic 1-form
   is homeomorphic to Circle x Circle.

Inside main, we prove in Lean without extra assumptions:
- Removing a finite set from a connected complex 1-manifold leaves a dense connected complement.
- Every nonconstant holomorphic map from a compact connected complex surface to a compact
  connected complex curve with finitely many critical values is surjective (via local 1D
  submersion slices and the holomorphic inverse function theorem).
- Every regular fiber of a holomorphic map from a compact complex surface to a complex curve
  inherits a ClosedComplexManifold 1 structure via adapted holomorphic straightening charts.
- Adjunction on compact hyperkahler surfaces: contracting the nowhere-vanishing global
  holomorphic 2-form sigma along adapted holomorphic charts produces a nowhere-vanishing global
  holomorphic 1-form on every regular fiber.
-/

namespace OMA.R_mo_373510_R1_H2_R1_H2_R1

open OMA.S_mo_373510
open scoped ContDiff Manifold Topology

/-- H1 (Existence of a holomorphic pencil on a K3 deformation): Every compact hyperkahler
surface is deformation equivalent to a compact hyperkahler surface with a nonconstant
holomorphic map to a compact simply connected complex curve whose regular fibers are
connected. -/
def H1 : Prop :=
  let C2 := ComplexCoordinates 2
  let C1 := ComplexCoordinates 1
  let I2 := 𝓘(ℝ, C2)
  let IE := 𝓘(ℝ, ℝ × C2)
  let IsFib (M : ClosedComplexManifold.{0} 2) (E : Type 0) [TopologicalSpace E]
      [ChartedSpace (ℝ × C2) E] (π : E → ℝ) (t : ℝ) (ι : M.carrier → E) : Prop :=
    Function.Injective ι ∧ Set.range ι = π ⁻¹' {t} ∧ ContMDiff I2 IE ∞ ι ∧
    ∀ x : M.carrier, ∃ φ ∈ IsManifold.maximalAtlas IE ∞ E,
      ∃ ψ ∈ IsManifold.maximalAtlas I2 ∞ M.carrier,
        ι x ∈ φ.source ∧ x ∈ ψ.source ∧ (∀ q ∈ φ.source, (φ q).1 = π q) ∧
        (∀ x' ∈ ψ.source, ι x' ∈ φ.source ∧ (φ (ι x')).2 = ψ x')
  let Step (A B : ClosedComplexManifold.{0} 2) : Prop :=
    ∃ (E : Type 0) (_ : TopologicalSpace E) (_ : T2Space E) (_ : SecondCountableTopology E)
      (_ : ChartedSpace (ℝ × C2) E) (_ : IsManifold IE ∞ E)
      (π : E → ℝ) (ι₀ : A.carrier → E) (ι₁ : B.carrier → E),
      IsProperMap π ∧
      (∀ p : E, ∃ φ ∈ IsManifold.maximalAtlas IE ∞ E,
        p ∈ φ.source ∧ ∀ q ∈ φ.source, (φ q).1 = π q) ∧
      IsFib A E π 0 ι₀ ∧ IsFib B E π 1 ι₁
  ∀ (X : ClosedComplexManifold.{0} 2),
    IsHyperkahler X →
      ∃ (X' : ClosedComplexManifold.{0} 2) (C : ClosedComplexManifold.{0} 1)
        (f : X'.carrier → C.carrier),
        IsHyperkahler X' ∧
        SimplyConnectedSpace C.carrier ∧
        ContMDiff 𝓘(ℂ, C2) 𝓘(ℂ, C1) ω f ∧
        (∃ x₁ x₂ : X'.carrier, f x₁ ≠ f x₂) ∧
        (∀ t : C.carrier,
          (∀ x : X'.carrier, f x = t →
            Function.Surjective (mfderiv 𝓘(ℂ, C2) 𝓘(ℂ, C1) f x)) →
          IsPreconnected (f ⁻¹' {t})) ∧
        Relation.EqvGen Step X X'

/-- H2 (Finiteness of critical values): For any nonconstant holomorphic map from a compact
connected complex surface to a compact connected complex curve, the set of critical values
is finite. -/
def H2 : Prop :=
  let C2 := ComplexCoordinates 2
  let C1 := ComplexCoordinates 1
  ∀ (X : ClosedComplexManifold.{0} 2) (C : ClosedComplexManifold.{0} 1)
    (f : X.carrier → C.carrier),
    ConnectedSpace X.carrier → ConnectedSpace C.carrier →
    ContMDiff 𝓘(ℂ, C2) 𝓘(ℂ, C1) ω f →
    (∃ x₁ x₂ : X.carrier, f x₁ ≠ f x₂) →
    {t : C.carrier | ∃ x : X.carrier, f x = t ∧
      ¬ Function.Surjective (mfderiv 𝓘(ℂ, C2) 𝓘(ℂ, C1) f x)}.Finite

/-- H3 (Uniformization of elliptic curves): Every compact connected complex 1-manifold
with a nowhere-vanishing global holomorphic 1-form is homeomorphic to Circle x Circle. -/
def H3 : Prop :=
  let C1 := ComplexCoordinates 1
  ∀ (F : ClosedComplexManifold.{0} 1),
    ConnectedSpace F.carrier →
    (∃ α : ComplexChart F → C1 → C1 →L[ℂ] ℂ,
      (∀ e, AnalyticOnNhd ℂ (α e) e.val.target) ∧
      (∀ e z, z ∈ e.val.target → α e z ≠ 0) ∧
      (∀ (e e' : ComplexChart F) (z : C1),
        z ∈ e.val.target → e.val.symm z ∈ e'.val.source →
        let transition := fun w : C1 => e'.val (e.val.symm w)
        (α e' (transition z)).comp (fderiv ℂ transition z) = α e z)) →
    Nonempty (F.carrier ≃ₜ (Circle × Circle))

section Helpers

open scoped Classical
noncomputable section

private abbrev C2 := ComplexCoordinates 2
private abbrev C1 := ComplexCoordinates 1

private def e0 : C2 := ![1, 0]
private def e1 : C2 := ![0, 1]
private def u1 : C1 := fun _ => 1
private def proj1 : C1 →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) (0 : Fin 1)
private def proj2 (i : Fin 2) : C2 →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i

private lemma vec2_decomp (a : C2) : a = a 0 • e0 + a 1 • e1 := by
  ext i
  fin_cases i <;> simp [e0, e1]

private lemma alt2_map_add_left (σ : C2 [⋀^Fin 2]→L[ℂ] ℂ) (x y z : C2) :
    σ ![x + y, z] = σ ![x, z] + σ ![y, z] := by
  have h := σ.toContinuousMultilinearMap.map_update_add ![x, z] 0 x y
  have h0 : Function.update ![x, z] 0 (x + y) = ![x + y, z] := by
    ext k; fin_cases k <;> simp
  have h1 : Function.update ![x, z] 0 x = ![x, z] := by
    ext k; fin_cases k <;> simp
  have h2 : Function.update ![x, z] 0 y = ![y, z] := by
    ext k; fin_cases k <;> simp
  rw [h0, h1, h2] at h
  exact h

private lemma alt2_map_smul_left (σ : C2 [⋀^Fin 2]→L[ℂ] ℂ) (c : ℂ) (x z : C2) :
    σ ![c • x, z] = c * σ ![x, z] := by
  have h := σ.toContinuousMultilinearMap.map_update_smul ![x, z] 0 c x
  have h0 : Function.update ![x, z] 0 (c • x) = ![c • x, z] := by
    ext k; fin_cases k <;> simp
  have h1 : Function.update ![x, z] 0 x = ![x, z] := by
    ext k; fin_cases k <;> simp
  rw [h0, h1] at h
  simpa using h

private lemma alt2_map_add_right (σ : C2 [⋀^Fin 2]→L[ℂ] ℂ) (x y z : C2) :
    σ ![x, y + z] = σ ![x, y] + σ ![x, z] := by
  have h := σ.toContinuousMultilinearMap.map_update_add ![x, y] 1 y z
  have h0 : Function.update ![x, y] 1 (y + z) = ![x, y + z] := by
    ext k; fin_cases k <;> simp
  have h1 : Function.update ![x, y] 1 y = ![x, y] := by
    ext k; fin_cases k <;> simp
  have h2 : Function.update ![x, y] 1 z = ![x, z] := by
    ext k; fin_cases k <;> simp
  rw [h0, h1, h2] at h
  exact h

private lemma alt2_map_smul_right (σ : C2 [⋀^Fin 2]→L[ℂ] ℂ) (c : ℂ) (x y : C2) :
    σ ![x, c • y] = c * σ ![x, y] := by
  have h := σ.toContinuousMultilinearMap.map_update_smul ![x, y] 1 c y
  have h0 : Function.update ![x, y] 1 (c • y) = ![x, c • y] := by
    ext k; fin_cases k <;> simp
  have h1 : Function.update ![x, y] 1 y = ![x, y] := by
    ext k; fin_cases k <;> simp
  rw [h0, h1] at h
  simpa using h

private lemma alt2_self (σ : C2 [⋀^Fin 2]→L[ℂ] ℂ) (x : C2) : σ ![x, x] = 0 :=
  σ.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)

private lemma alt2_swap (σ : C2 [⋀^Fin 2]→L[ℂ] ℂ) (x y : C2) : σ ![y, x] = -σ ![x, y] := by
  have h := σ.map_swap ![x, y] (i := 0) (j := 1) (by decide)
  have hsw : ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] := by
    ext k; fin_cases k <;> simp
  rw [hsw] at h
  exact h

private lemma alt2_expand (σ : C2 [⋀^Fin 2]→L[ℂ] ℂ) (a b : C2) :
    σ ![a, b] = (a 0 * b 1 - a 1 * b 0) * σ ![e0, e1] := by
  conv_lhs => rw [vec2_decomp a, vec2_decomp b]
  rw [alt2_map_add_left, alt2_map_smul_left, alt2_map_smul_left,
      alt2_map_add_right, alt2_map_add_right,
      alt2_map_smul_right, alt2_map_smul_right, alt2_map_smul_right, alt2_map_smul_right,
      alt2_self, alt2_self, alt2_swap σ e0 e1]
  ring

private lemma alt2_nondeg_e0_e1 (σ : C2 [⋀^Fin 2]→L[ℂ] ℂ)
    (hnd : ∀ v : C2, (∀ w : C2, σ ![v, w] = 0) → v = 0) :
    σ ![e0, e1] ≠ 0 := by
  intro hzero
  have he0 : e0 = 0 := hnd e0 fun w => by rw [alt2_expand, hzero, mul_zero]
  have h1 : (1 : ℂ) = 0 := by simpa [e0] using congr_fun he0 0
  exact one_ne_zero h1

private lemma det2_comp (A B : C2 →L[ℂ] C2) :
    ((A.comp B) e0 0 * (A.comp B) e1 1 - (A.comp B) e0 1 * (A.comp B) e1 0) =
    (A e0 0 * A e1 1 - A e0 1 * A e1 0) * (B e0 0 * B e1 1 - B e0 1 * B e1 0) := by
  have hA : ∀ v : C2, A v = v 0 • A e0 + v 1 • A e1 := fun v => by
    conv_lhs => rw [vec2_decomp v]
    rw [map_add, map_smul, map_smul]
  have h0 := hA (B e0)
  have h1 := hA (B e1)
  have h00 : (A.comp B) e0 0 = B e0 0 * A e0 0 + B e0 1 * A e1 0 := by
    simpa [ContinuousLinearMap.comp_apply] using congr_fun h0 0
  have h01 : (A.comp B) e0 1 = B e0 0 * A e0 1 + B e0 1 * A e1 1 := by
    simpa [ContinuousLinearMap.comp_apply] using congr_fun h0 1
  have h10 : (A.comp B) e1 0 = B e1 0 * A e0 0 + B e1 1 * A e1 0 := by
    simpa [ContinuousLinearMap.comp_apply] using congr_fun h1 0
  have h11 : (A.comp B) e1 1 = B e1 0 * A e0 1 + B e1 1 * A e1 1 := by
    simpa [ContinuousLinearMap.comp_apply] using congr_fun h1 1
  rw [h00, h01, h10, h11]
  ring

private lemma det2_ne_zero_of_comp_eq_id {A B : C2 →L[ℂ] C2}
    (h : A.comp B = ContinuousLinearMap.id ℂ C2) :
    B e0 0 * B e1 1 - B e0 1 * B e1 0 ≠ 0 := by
  intro h0
  have hdet := det2_comp A B
  rw [h, h0, mul_zero] at hdet
  have hid : (ContinuousLinearMap.id ℂ C2) e0 0 * (ContinuousLinearMap.id ℂ C2) e1 1 -
      (ContinuousLinearMap.id ℂ C2) e0 1 * (ContinuousLinearMap.id ℂ C2) e1 0 = 1 := by
    simp [e0, e1]
  rw [hid] at hdet
  exact one_ne_zero hdet

/-! Part 2: Punctured connected complex 1-manifold is dense and connected -/

private lemma one_lt_rank_real_C1 : 1 < Module.rank ℝ C1 := by
  have hfin : Module.finrank ℝ C1 = 2 :=
    (LinearEquiv.funUnique (Fin 1) ℝ ℂ).finrank_eq.trans Complex.finrank_real_complex
  rw [← Module.finrank_eq_rank, hfin]
  norm_num

private lemma ball_infinite_C1 (z : C1) {r : ℝ} (hr : 0 < r) :
    (Metric.ball z r).Infinite := by
  let g : ℕ → C1 := fun n => z + (((r / ((n : ℝ) + 2)) : ℝ) : ℂ) • u1
  have hg_inj : Function.Injective g := by
    intro m n hmn
    have h0 := congr_fun hmn 0
    simp only [g, Pi.add_apply, Pi.smul_apply, u1, smul_eq_mul, mul_one, add_right_inj] at h0
    have hreal : r / ((m : ℝ) + 2) = r / ((n : ℝ) + 2) := Complex.ofReal_injective h0
    have hm : (m : ℝ) + 2 ≠ 0 := by positivity
    have hn : (n : ℝ) + 2 ≠ 0 := by positivity
    have hne : r ≠ 0 := hr.ne'
    have h1 : (m : ℝ) + 2 = (n : ℝ) + 2 := by
      have := (div_eq_div_iff hm hn).mp hreal
      nlinarith
    exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))
  have hg_mem : Set.range g ⊆ Metric.ball z r := by
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hnorm : ‖(((r / ((n : ℝ) + 2)) : ℝ) : ℂ) • u1‖ = r / ((n : ℝ) + 2) := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hu1 : ‖u1‖ = 1 := by
        rw [Pi.norm_def]
        simp [u1]
      rw [hu1, mul_one]
    rw [hnorm]
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact div_lt_self hr h2
  exact (Set.infinite_range_of_injective hg_inj).mono hg_mem

private lemma dense_compl_finite_C1 (C : ClosedComplexManifold.{0} 1)
    {S : Set C.carrier} (hS : S.Finite) : Dense Sᶜ := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  rcases hUne with ⟨y, hyU⟩
  let e := chartAt C1 y
  have hopen : IsOpen (e.target ∩ e.symm ⁻¹' U) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hU
  have hmem : e y ∈ e.target ∩ e.symm ⁻¹' U := by
    refine ⟨e.map_source (mem_chart_source _ y), ?_⟩
    simpa [Set.mem_preimage, e.left_inv (mem_chart_source _ y)] using hyU
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (e y) hmem
  have hinf : (e.symm '' Metric.ball (e y) r).Infinite := by
    refine (ball_infinite_C1 (e y) hr).image ?_
    intro a ha b hb hab
    have ha' : a ∈ e.target := (hball ha).1
    have hb' : b ∈ e.target := (hball hb).1
    have := congr_arg e hab
    rwa [e.right_inv ha', e.right_inv hb'] at this
  have hsub : e.symm '' Metric.ball (e y) r ⊆ U := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hball hw).2
  have hnot : ¬ (e.symm '' Metric.ball (e y) r ⊆ S) := fun h => hinf (hS.subset h)
  obtain ⟨p, hp1, hp2⟩ := Set.not_subset.mp hnot
  exact ⟨p, hsub hp1, hp2⟩

private lemma isConnected_punctured_ball_C1 (z : C1) {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball z r \ {z}) := by
  have hsph : IsPathConnected (Metric.sphere z (r / 2)) :=
    isPathConnected_sphere one_lt_rank_real_C1 z (by linarith)
  have hsph_sub : Metric.sphere z (r / 2) ⊆ Metric.ball z r \ {z} := by
    intro w hw
    rw [Metric.mem_sphere] at hw
    refine ⟨by rw [Metric.mem_ball]; linarith, ?_⟩
    intro heq
    subst heq
    rw [dist_self] at hw
    linarith
  obtain ⟨x₀, hx₀_sph, hx₀_join⟩ := hsph
  refine IsPathConnected.isConnected ⟨x₀, hsph_sub hx₀_sph, ?_⟩
  intro y hy
  have hy_lt : dist y z < r := hy.1
  have hy_ne : y ≠ z := hy.2
  have hd_pos : 0 < dist y z := dist_pos.mpr hy_ne
  let c : ℝ := (r / 2) / dist y z
  have hc_pos : 0 < c := div_pos (by linarith) hd_pos
  let y' : C1 := z + c • (y - z)
  have hy'_sph : y' ∈ Metric.sphere z (r / 2) := by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hc_pos.le, ← dist_eq_norm]
    dsimp [c]
    exact div_mul_cancel₀ (r / 2) hd_pos.ne'
  have hjoin1 : JoinedIn (Metric.ball z r \ {z}) x₀ y' :=
    (hx₀_join hy'_sph).mono hsph_sub
  have hjoin2 : JoinedIn (Metric.ball z r \ {z}) y' y := by
    refine ⟨{
      toFun := fun t => z + (((1 - (t : ℝ)) * c + (t : ℝ)) • (y - z))
      continuous_toFun := by fun_prop
      source' := by simp [y']
      target' := by simp }, ?_⟩
    intro t
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    let lam : ℝ := (1 - (t : ℝ)) * c + (t : ℝ)
    have hlam_pos : 0 < lam := by
      by_cases ht : (t : ℝ) = 0
      · simp [lam, ht, hc_pos]
      · have : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
        have : 0 ≤ (1 - (t : ℝ)) * c := mul_nonneg (by linarith) hc_pos.le
        linarith
    have hdist : dist (z + lam • (y - z)) z = lam * dist y z := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hlam_pos.le,
          ← dist_eq_norm]
    refine ⟨?_, ?_⟩
    · change z + lam • (y - z) ∈ Metric.ball z r
      rw [Metric.mem_ball, hdist]
      have hmul : lam * dist y z = (1 - (t : ℝ)) * (r / 2) + (t : ℝ) * dist y z := by
        dsimp [lam, c]
        rw [add_mul, mul_assoc, div_mul_cancel₀ (r / 2) hd_pos.ne']
      rw [hmul]
      nlinarith
    · intro heq
      have heq' : z + lam • (y - z) = z := heq
      have h0 : dist (z + lam • (y - z)) z = 0 := by rw [heq', dist_self]
      rw [hdist] at h0
      exact (mul_pos hlam_pos hd_pos).ne' h0
  exact hjoin1.trans hjoin2

private lemma isConnected_compl_finite_C1 (C : ClosedComplexManifold.{0} 1)
    [ConnectedSpace C.carrier] {S : Set C.carrier} (hS : S.Finite) :
    IsConnected Sᶜ := by
  have hdense : Dense Sᶜ := dense_compl_finite_C1 C hS
  have hne : Sᶜ.Nonempty := hdense.nonempty
  refine ⟨hne, ?_⟩
  intro U V hU hV hcov hSU hSV
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  have hUV : U ∩ V = ∅ := by
    by_contra hneUV
    have hne' : (U ∩ V).Nonempty := Set.nonempty_iff_ne_empty.mpr hneUV
    obtain ⟨p, hp1, hp2⟩ := hdense.inter_open_nonempty (U ∩ V) (hU.inter hV) hne'
    exact Set.notMem_empty p (hdisj ▸ ⟨hp2, hp1⟩)
  let U' : Set C.carrier := U ∪ {p | p ∈ S ∧ ∃ W : Set C.carrier, IsOpen W ∧ p ∈ W ∧ W \ {p} ⊆ U}
  let V' : Set C.carrier := V ∪ {p | p ∈ S ∧ ∃ W : Set C.carrier, IsOpen W ∧ p ∈ W ∧ W \ {p} ⊆ V}
  have hU'_open : IsOpen U' := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    rcases hp with hpU | ⟨hpS, W, hW, hpW, hWU⟩
    · exact Filter.mem_of_superset (hU.mem_nhds hpU) Set.subset_union_left
    · refine Filter.mem_of_superset (hW.mem_nhds hpW) ?_
      intro q hqW
      by_cases hqp : q = p
      · subst hqp; exact Or.inr ⟨hpS, W, hW, hpW, hWU⟩
      · exact Or.inl (hWU ⟨hqW, hqp⟩)
  have hV'_open : IsOpen V' := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    rcases hp with hpV | ⟨hpS, W, hW, hpW, hWV⟩
    · exact Filter.mem_of_superset (hV.mem_nhds hpV) Set.subset_union_left
    · refine Filter.mem_of_superset (hW.mem_nhds hpW) ?_
      intro q hqW
      by_cases hqp : q = p
      · subst hqp; exact Or.inr ⟨hpS, W, hW, hpW, hWV⟩
      · exact Or.inl (hWV ⟨hqW, hqp⟩)
  have hcov' : Set.univ ⊆ U' ∪ V' := by
    intro p _
    by_cases hpS : p ∈ S
    · have hScl : IsClosed (S \ {p}) := (hS.sdiff).isClosed
      let e := chartAt C1 p
      have hO : IsOpen (e.source ∩ (S \ {p})ᶜ) := e.open_source.inter hScl.isOpen_compl
      have hpO : p ∈ e.source ∩ (S \ {p})ᶜ := ⟨mem_chart_source _ p, by simp⟩
      have hO' : IsOpen (e.target ∩ e.symm ⁻¹' (e.source ∩ (S \ {p})ᶜ)) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target hO
      have hmem : e p ∈ e.target ∩ e.symm ⁻¹' (e.source ∩ (S \ {p})ᶜ) := by
        refine ⟨e.map_source (mem_chart_source _ p), ?_⟩
        simpa [Set.mem_preimage, e.left_inv (mem_chart_source _ p)] using hpO
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO' (e p) hmem
      let W : Set C.carrier := e.symm '' Metric.ball (e p) r
      have hW_open : IsOpen W := by
        have heq : W = e.source ∩ e ⁻¹' Metric.ball (e p) r := by
          ext q
          constructor
          · rintro ⟨w, hw, rfl⟩
            have hwt : w ∈ e.target := (hball hw).1
            exact ⟨e.map_target hwt, by simpa [e.right_inv hwt] using hw⟩
          · rintro ⟨hq, hqb⟩
            exact ⟨e q, hqb, e.left_inv hq⟩
        rw [heq]
        exact e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
      have hpW : p ∈ W := ⟨e p, Metric.mem_ball_self hr, e.left_inv (mem_chart_source _ p)⟩
      have hW_punct : W \ {p} = e.symm '' (Metric.ball (e p) r \ {e p}) := by
        ext q
        constructor
        · rintro ⟨⟨w, hw, rfl⟩, hqp⟩
          refine ⟨w, ⟨hw, ?_⟩, rfl⟩
          intro hwe
          rw [Set.mem_singleton_iff] at hwe
          apply hqp
          rw [hwe, e.left_inv (mem_chart_source _ p)]
          rfl
        · rintro ⟨w, ⟨hw, hwe⟩, rfl⟩
          refine ⟨⟨w, hw, rfl⟩, ?_⟩
          intro hqp
          rw [Set.mem_singleton_iff] at hqp
          apply hwe
          have := congr_arg e hqp
          rwa [e.right_inv (hball hw).1] at this
      have hW_conn : IsConnected (W \ {p}) := by
        rw [hW_punct]
        refine (isConnected_punctured_ball_C1 (e p) hr).image e.symm ?_
        exact e.continuousOn_symm.mono fun w hw => (hball hw.1).1
      have hW_sub : W \ {p} ⊆ U ∪ V := by
        intro q hq
        apply hcov
        rcases hq with ⟨⟨w, hw, rfl⟩, hqp⟩
        have hnot : e.symm w ∉ S \ {p} := (hball hw).2.2
        intro hqS
        exact hnot ⟨hqS, hqp⟩
      by_cases hWU : ((W \ {p}) ∩ U).Nonempty
      · by_cases hWV : ((W \ {p}) ∩ V).Nonempty
        · obtain ⟨q, _, hqUV⟩ := hW_conn.isPreconnected U V hU hV hW_sub hWU hWV
          exact False.elim (Set.notMem_empty q (hUV ▸ hqUV))
        · rw [Set.not_nonempty_iff_eq_empty] at hWV
          refine Or.inl (Or.inr ⟨hpS, W, hW_open, hpW, ?_⟩)
          intro q hq
          rcases hW_sub hq with hqU | hqV
          · exact hqU
          · exact False.elim (Set.notMem_empty q (hWV ▸ ⟨hq, hqV⟩))
      · rw [Set.not_nonempty_iff_eq_empty] at hWU
        refine Or.inr (Or.inr ⟨hpS, W, hW_open, hpW, ?_⟩)
        intro q hq
        rcases hW_sub hq with hqU | hqV
        · exact False.elim (Set.notMem_empty q (hWU ▸ ⟨hq, hqU⟩))
        · exact hqV
    · rcases hcov hpS with hpU | hpV
      · exact Or.inl (Or.inl hpU)
      · exact Or.inr (Or.inl hpV)
  have hU'_ne : (Set.univ ∩ U').Nonempty := by
    rcases hSU with ⟨p, _, hpU⟩
    exact ⟨p, trivial, Or.inl hpU⟩
  have hV'_ne : (Set.univ ∩ V').Nonempty := by
    rcases hSV with ⟨p, _, hpV⟩
    exact ⟨p, trivial, Or.inl hpV⟩
  obtain ⟨p, _, hpU', hpV'⟩ := isPreconnected_univ U' V' hU'_open hV'_open hcov' hU'_ne hV'_ne
  have hnotUV : ∀ q, ¬ (q ∈ U ∧ q ∈ V) := fun q h => Set.notMem_empty q (hUV ▸ h)
  rcases hpU' with hpU | ⟨hpS, W₁, hW₁, hpW₁, hW₁U⟩
  · rcases hpV' with hpV | ⟨_, W₂, hW₂, hpW₂, hW₂V⟩
    · exact hnotUV p ⟨hpU, hpV⟩
    · obtain ⟨q, hq, hqS⟩ := hdense.inter_open_nonempty (U ∩ W₂) (hU.inter hW₂) ⟨p, hpU, hpW₂⟩
      have hqp : q ≠ p := fun h => hqS (h ▸ ‹p ∈ S›)
      exact hnotUV q ⟨hq.1, hW₂V ⟨hq.2, hqp⟩⟩
  · rcases hpV' with hpV | ⟨_, W₂, hW₂, hpW₂, hW₂V⟩
    · obtain ⟨q, hq, hqS⟩ := hdense.inter_open_nonempty (W₁ ∩ V) (hW₁.inter hV) ⟨p, hpW₁, hpV⟩
      have hqp : q ≠ p := fun h => hqS (h ▸ hpS)
      exact hnotUV q ⟨hW₁U ⟨hq.1, hqp⟩, hq.2⟩
    · obtain ⟨q, hq, hqS⟩ := hdense.inter_open_nonempty (W₁ ∩ W₂) (hW₁.inter hW₂) ⟨p, hpW₁, hpW₂⟩
      have hqp : q ≠ p := fun h => hqS (h ▸ hpS)
      exact hnotUV q ⟨hW₁U ⟨hq.1, hqp⟩, hW₂V ⟨hq.2, hqp⟩⟩

/-! Part 3: Surjectivity of nonconstant holomorphic maps with finite critical values -/

private lemma writtenInChart_contDiffAt
    {X : ClosedComplexManifold.{0} 2} {C : ClosedComplexManifold.{0} 1}
    {f : X.carrier → C.carrier} (hf : ContMDiff 𝓘(ℂ, C2) 𝓘(ℂ, C1) ω f) (x : X.carrier) :
    ContDiffAt ℂ ω (chartAt C1 (f x) ∘ f ∘ (chartAt C2 x).symm) (chartAt C2 x x) := by
  have h := (contMDiffAt_iff.mp (hf x)).2
  simpa [contDiffWithinAt_univ, extChartAt] using h

private lemma mfderiv_eq_fderiv_chart
    {X : ClosedComplexManifold.{0} 2} {C : ClosedComplexManifold.{0} 1}
    {f : X.carrier → C.carrier} (hf : ContMDiff 𝓘(ℂ, C2) 𝓘(ℂ, C1) ω f) (x : X.carrier) :
    mfderiv 𝓘(ℂ, C2) 𝓘(ℂ, C1) f x =
      fderiv ℂ (chartAt C1 (f x) ∘ f ∘ (chartAt C2 x).symm) (chartAt C2 x x) := by
  have hmd : MDifferentiableAt 𝓘(ℂ, C2) 𝓘(ℂ, C1) f x := (hf x).mdifferentiableAt (by simp)
  rw [hmd.mfderiv]
  simp [writtenInExtChartAt, extChartAt, fderivWithin_univ]
  rfl

private lemma image_mem_nhds_of_surjective_mfderiv
    {X : ClosedComplexManifold.{0} 2} {C : ClosedComplexManifold.{0} 1}
    {f : X.carrier → C.carrier} (hf : ContMDiff 𝓘(ℂ, C2) 𝓘(ℂ, C1) ω f)
    {x : X.carrier} (hsurj : Function.Surjective (mfderiv 𝓘(ℂ, C2) 𝓘(ℂ, C1) f x)) :
    Set.range f ∈ 𝓝 (f x) := by
  let eX := chartAt C2 x
  let eC := chartAt C1 (f x)
  let g : C2 → C1 := eC ∘ f ∘ eX.symm
  let z₀ : C2 := eX x
  have hg_cd : ContDiffAt ℂ ω g z₀ := writtenInChart_contDiffAt hf x
  have hL_surj : Function.Surjective (fderiv ℂ g z₀) := by
    rwa [← mfderiv_eq_fderiv_chart hf x]
  obtain ⟨v, hv⟩ := hL_surj u1
  let slice : C1 → C2 := fun u => z₀ + u 0 • v
  let h : C1 → C1 := g ∘ slice
  have hslice_cd : ContDiffAt ℂ ω slice 0 := by
    have h1 : ContDiffAt ℂ ω (fun u : C1 => u 0) 0 := proj1.contDiff.contDiffAt
    exact contDiffAt_const.add (h1.smul contDiffAt_const)
  have hslice0 : slice 0 = z₀ := by simp [slice]
  have hh_cd : ContDiffAt ℂ ω h 0 := by
    have : ContDiffAt ℂ ω g (slice 0) := by rwa [hslice0]
    exact this.comp 0 hslice_cd
  have hslice_deriv : HasFDerivAt slice (proj1.smulRight v) 0 := by
    have hproj : HasFDerivAt (fun u : C1 => u 0) proj1 0 := proj1.hasFDerivAt
    simpa [slice] using (hasFDerivAt_const z₀ (0 : C1)).add (hproj.smul_const v)
  have hg_deriv : HasFDerivAt g (fderiv ℂ g z₀) (slice 0) := by
    rw [hslice0]
    exact (hg_cd.differentiableAt (by simp)).hasFDerivAt
  have hh_deriv : HasFDerivAt h ((ContinuousLinearEquiv.refl ℂ C1 : C1 ≃L[ℂ] C1) : C1 →L[ℂ] C1) 0 := by
    have heq : ((ContinuousLinearEquiv.refl ℂ C1 : C1 ≃L[ℂ] C1) : C1 →L[ℂ] C1) =
        (fderiv ℂ g z₀).comp (proj1.smulRight v) := by
      ext u i
      fin_cases i
      simp [proj1, hv, u1]
    rw [heq]
    exact hg_deriv.comp 0 hslice_deriv
  let φ := hh_cd.toOpenPartialHomeomorph h hh_deriv (by simp)
  have h0_src : (0 : C1) ∈ φ.source := hh_cd.mem_toOpenPartialHomeomorph_source hh_deriv (by simp)
  have h0_tgt : h 0 ∈ φ.target := hh_cd.image_mem_toOpenPartialHomeomorph_target hh_deriv (by simp)
  have hh0 : h 0 = eC (f x) := by
    simp [h, g, slice, z₀, eX.left_inv (mem_chart_source _ x)]
  have hU_open : IsOpen (φ.source ∩ slice ⁻¹' (eX.target ∩ eX.symm ⁻¹' (f ⁻¹' eC.source))) := by
    have h1 : IsOpen (eX.target ∩ eX.symm ⁻¹' (f ⁻¹' eC.source)) :=
      eX.continuousOn_symm.isOpen_inter_preimage eX.open_target (eC.open_source.preimage hf.continuous)
    exact φ.open_source.inter (h1.preimage (by fun_prop))
  have h0_U : (0 : C1) ∈ φ.source ∩ slice ⁻¹' (eX.target ∩ eX.symm ⁻¹' (f ⁻¹' eC.source)) := by
    refine ⟨h0_src, ?_, ?_⟩
    · simpa [slice, z₀] using eX.map_source (mem_chart_source _ x)
    · simp [slice, z₀, eX.left_inv (mem_chart_source _ x)]
      exact mem_chart_source C1 (f x)
  let V : Set C1 := φ.target ∩ φ.symm ⁻¹' (φ.source ∩ slice ⁻¹' (eX.target ∩ eX.symm ⁻¹' (f ⁻¹' eC.source))) ∩ eC.target
  have hV_open : IsOpen V :=
    (φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hU_open).inter eC.open_target
  have hV_mem : eC (f x) ∈ V := by
    refine ⟨⟨by rwa [← hh0], ?_⟩, eC.map_source (mem_chart_source _ (f x))⟩
    have hinv : φ.symm (eC (f x)) = 0 := by
      rw [← hh0]
      exact φ.left_inv h0_src
    simpa [Set.mem_preimage, hinv] using h0_U
  have hW_open : IsOpen (eC.source ∩ eC ⁻¹' V) :=
    eC.continuousOn.isOpen_inter_preimage eC.open_source hV_open
  have hW_mem : f x ∈ eC.source ∩ eC ⁻¹' V := ⟨mem_chart_source _ (f x), hV_mem⟩
  refine Filter.mem_of_superset (hW_open.mem_nhds hW_mem) ?_
  rintro y ⟨hy_src, hyV⟩
  let u := φ.symm (eC y)
  have hu_mem := hyV.1.2
  have hsu : slice u ∈ eX.target := hu_mem.2.1
  have hfsu : f (eX.symm (slice u)) ∈ eC.source := hu_mem.2.2
  refine ⟨eX.symm (slice u), ?_⟩
  have h1 : eC (f (eX.symm (slice u))) = eC y := by
    change h u = eC y
    exact φ.right_inv hyV.1.1
  have := congr_arg eC.symm h1
  rwa [eC.left_inv hfsu, eC.left_inv hy_src] at this

private lemma surjective_of_finite_crit
    {X : ClosedComplexManifold.{0} 2} {C : ClosedComplexManifold.{0} 1}
    [ConnectedSpace X.carrier] [ConnectedSpace C.carrier]
    {f : X.carrier → C.carrier} (hf : ContMDiff 𝓘(ℂ, C2) 𝓘(ℂ, C1) ω f)
    (hnc : ∃ x₁ x₂ : X.carrier, f x₁ ≠ f x₂)
    (hS : {t : C.carrier | ∃ x : X.carrier, f x = t ∧
      ¬ Function.Surjective (mfderiv 𝓘(ℂ, C2) 𝓘(ℂ, C1) f x)}.Finite) :
    Function.Surjective f := by
  let S : Set C.carrier := {t : C.carrier | ∃ x : X.carrier, f x = t ∧
    ¬ Function.Surjective (mfderiv 𝓘(ℂ, C2) 𝓘(ℂ, C1) f x)}
  have hR_closed : IsClosed (Set.range f) :=
    (isCompact_range hf.continuous).isClosed
  have hR_conn : IsConnected (Set.range f) := by
    simpa [Set.image_univ] using isConnected_univ.image f hf.continuous.continuousOn
  have hR_not_sub : ¬ (Set.range f ⊆ S) := by
    intro hsub
    rcases hnc with ⟨x₁, x₂, hne⟩
    have hU : IsOpen ({f x₁}ᶜ : Set C.carrier) := isClosed_singleton.isOpen_compl
    have hV : IsOpen ((S \ {f x₁})ᶜ : Set C.carrier) := (hS.sdiff).isClosed.isOpen_compl
    have hcov : Set.range f ⊆ {f x₁}ᶜ ∪ (S \ {f x₁})ᶜ := by
      intro y _
      by_cases hy : y = f x₁
      · exact Or.inr (by simp [hy])
      · exact Or.inl hy
    have h1 : (Set.range f ∩ {f x₁}ᶜ).Nonempty := ⟨f x₂, ⟨x₂, rfl⟩, hne.symm⟩
    have h2 : (Set.range f ∩ (S \ {f x₁})ᶜ).Nonempty := ⟨f x₁, ⟨x₁, rfl⟩, by simp⟩
    obtain ⟨y, hyR, hy1, hy2⟩ := hR_conn.isPreconnected _ _ hU hV hcov h1 h2
    exact hy2 ⟨hsub hyR, hy1⟩
  obtain ⟨t₀, ht₀R, ht₀S⟩ := Set.not_subset.mp hR_not_sub
  have hSc_conn : IsConnected Sᶜ := isConnected_compl_finite_C1 C hS
  have hR_sub : Sᶜ ⊆ Set.range f := by
    by_contra hnot
    obtain ⟨t₁, ht₁Sc, ht₁R⟩ := Set.not_subset.mp hnot
    let U : Set C.carrier := interior (Set.range f)
    let V : Set C.carrier := (Set.range f)ᶜ
    have hcov : Sᶜ ⊆ U ∪ V := by
      intro t htSc
      by_cases htR : t ∈ Set.range f
      · rcases htR with ⟨x, rfl⟩
        have hsurj : Function.Surjective (mfderiv 𝓘(ℂ, C2) 𝓘(ℂ, C1) f x) := by
          by_contra hns
          exact htSc ⟨x, rfl, hns⟩
        exact Or.inl (mem_interior_iff_mem_nhds.mpr (image_mem_nhds_of_surjective_mfderiv hf hsurj))
      · exact Or.inr htR
    have h1 : (Sᶜ ∩ U).Nonempty := by
      rcases ht₀R with ⟨x, rfl⟩
      have hsurj : Function.Surjective (mfderiv 𝓘(ℂ, C2) 𝓘(ℂ, C1) f x) := by
        by_contra hns
        exact ht₀S ⟨x, rfl, hns⟩
      exact ⟨f x, ht₀S, mem_interior_iff_mem_nhds.mpr (image_mem_nhds_of_surjective_mfderiv hf hsurj)⟩
    have h2 : (Sᶜ ∩ V).Nonempty := ⟨t₁, ht₁Sc, ht₁R⟩
    obtain ⟨t, _, htU, htV⟩ := hSc_conn.isPreconnected U V isOpen_interior hR_closed.isOpen_compl hcov h1 h2
    exact htV (interior_subset htU)
  have hdense : Dense Sᶜ := dense_compl_finite_C1 C hS
  have hcl : Set.univ ⊆ Set.range f := by
    rw [← hdense.closure_eq, ← hR_closed.closure_eq]
    exact closure_mono hR_sub
  intro t
  exact hcl trivial

/-! Part 4: Adapted holomorphic charts on regular fibers -/

private structure AdaptedChart
    (X : ClosedComplexManifold.{0} 2) (C : ClosedComplexManifold.{0} 1)
    (f : X.carrier → C.carrier) (t : C.carrier) where
  baseX : ComplexChart X
  straight : OpenPartialHomeomorph C2 C2
  center : C2
  rad : ℝ
  rad_pos : 0 < rad
  target_eq : straight.target = Metric.ball center rad
  center_fst : center 0 = (chartAt C1 t t) 0
  source_sub : straight.source ⊆ baseX.val.target
  maps_to_baseC : ∀ z ∈ straight.source, f (baseX.val.symm z) ∈ (chartAt C1 t).source
  fst_eq : ∀ z ∈ straight.source, (straight z) 0 = (chartAt C1 t (f (baseX.val.symm z))) 0
  analytic_to : AnalyticOnNhd ℂ straight straight.source
  analytic_inv : AnalyticOnNhd ℂ straight.symm straight.target

private def AdaptedChart.chartX
    {X : ClosedComplexManifold.{0} 2} {C : ClosedComplexManifold.{0} 1}
    {f : X.carrier → C.carrier} {t : C.carrier} (a : AdaptedChart X C f t) :
    OpenPartialHomeomorph X.carrier C2 :=
  a.baseX.val.trans a.straight

private lemma AdaptedChart.chartX_target
    {X : ClosedComplexManifold.{0} 2} {C : ClosedComplexManifold.{0} 1}
    {f : X.carrier → C.carrier} {t : C.carrier} (a : AdaptedChart X C f t) :
    a.chartX.target = Metric.ball a.center a.rad := by
  ext w
  simp only [AdaptedChart.chartX, OpenPartialHomeomorph.trans_target, Set.mem_inter_iff,
    Set.mem_preimage]
  constructor
  · intro h
    rw [← a.target_eq]
    exact h.1
  · intro hw
    have hwt : w ∈ a.straight.target := by rwa [a.target_eq]
    exact ⟨hwt, a.source_sub (a.straight.map_target hwt)⟩

private lemma AdaptedChart.chartX_fst
    {X : ClosedComplexManifold.{0} 2} {C : ClosedComplexManifold.{0} 1}
    {f : X.carrier → C.carrier} {t : C.carrier} (a : AdaptedChart X C f t)
    {p : X.carrier} (hp : p ∈ a.chartX.source) :
    f p ∈ (chartAt C1 t).source ∧ (a.chartX p) 0 = (chartAt C1 t (f p)) 0 := by
  have hp1 : p ∈ a.baseX.val.source := hp.1
  have hp2 : a.baseX.val p ∈ a.straight.source := hp.2
  have hleft : a.baseX.val.symm (a.baseX.val p) = p := a.baseX.val.left_inv hp1
  constructor
  · simpa [hleft] using a.maps_to_baseC (a.baseX.val p) hp2
  · simpa [AdaptedChart.chartX, hleft] using a.fst_eq (a.baseX.val p) hp2

private lemma AdaptedChart.chartX_symm_mem_fiber
    {X : ClosedComplexManifold.{0} 2} {C : ClosedComplexManifold.{0} 1}
    {f : X.carrier → C.carrier} {t : C.carrier} (a : AdaptedChart X C f t)
    {u : C1} (hu : u ∈ Metric.ball (fun _ : Fin 1 => a.center 1) a.rad) :
    ![a.center 0, u 0] ∈ a.chartX.target ∧
    a.chartX.symm ![a.center 0, u 0] ∈ f ⁻¹' {t} := by
  have hw_ball : ![a.center 0, u 0] ∈ Metric.ball a.center a.rad := by
    rw [Metric.mem_ball, dist_pi_lt_iff a.rad_pos]
    intro i
    fin_cases i
    · simpa using a.rad_pos
    · rw [Metric.mem_ball, dist_pi_lt_iff a.rad_pos] at hu
      simpa using hu 0
  have hw_tgt : ![a.center 0, u 0] ∈ a.chartX.target := by rwa [a.chartX_target]
  refine ⟨hw_tgt, ?_⟩
  have hsrc : a.chartX.symm ![a.center 0, u 0] ∈ a.chartX.source := a.chartX.map_target hw_tgt
  obtain ⟨hf_src, hfst⟩ := a.chartX_fst hsrc
  rw [a.chartX.right_inv hw_tgt] at hfst
  have hceq : chartAt C1 t (f (a.chartX.symm ![a.center 0, u 0])) = chartAt C1 t t := by
    ext i
    fin_cases i
    simpa [a.center_fst] using hfst.symm
  have hfeq := congr_arg (chartAt C1 t).symm hceq
  rw [(chartAt C1 t).left_inv hf_src, (chartAt C1 t).left_inv (mem_chart_source _ t)] at hfeq
  exact hfeq

private def AdaptedChart.fiberChart
    {X : ClosedComplexManifold.{0} 2} {C : ClosedComplexManifold.{0} 1}
    {f : X.carrier → C.carrier} {t : C.carrier} (a : AdaptedChart X C f t) :
    OpenPartialHomeomorph (f ⁻¹' {t}) C1 where
  toFun p := fun _ => (a.chartX p.1) 1
  invFun u :=
    if hu : u ∈ Metric.ball (fun _ : Fin 1 => a.center 1) a.rad then
      ⟨a.chartX.symm ![a.center 0, u 0], (a.chartX_symm_mem_fiber hu).2⟩
    else
      ⟨a.chartX.symm a.center, by
        have h0 : (fun _ : Fin 1 => a.center 1) ∈ Metric.ball (fun _ : Fin 1 => a.center 1) a.rad :=
          Metric.mem_ball_self a.rad_pos
        have hvec : ![a.center 0, a.center 1] = a.center := by
          ext i; fin_cases i <;> rfl
        simpa [hvec] using (a.chartX_symm_mem_fiber h0).2⟩
  source := Subtype.val ⁻¹' a.chartX.source
  target := Metric.ball (fun _ : Fin 1 => a.center 1) a.rad
  map_source' := by
    intro p hp
    have hpt : a.chartX p.1 ∈ Metric.ball a.center a.rad := by
      rw [← a.chartX_target]
      exact a.chartX.map_source hp
    rw [Metric.mem_ball, dist_pi_lt_iff a.rad_pos] at hpt ⊢
    intro i
    fin_cases i
    exact hpt 1
  map_target' := by
    intro u hu
    simp only [Set.mem_preimage, dif_pos hu]
    exact a.chartX.map_target (a.chartX_symm_mem_fiber hu).1
  left_inv' := by
    intro p hp
    have hpt : a.chartX p.1 ∈ Metric.ball a.center a.rad := by
      rw [← a.chartX_target]
      exact a.chartX.map_source hp
    have hu : (fun _ : Fin 1 => (a.chartX p.1) 1) ∈ Metric.ball (fun _ : Fin 1 => a.center 1) a.rad := by
      rw [Metric.mem_ball, dist_pi_lt_iff a.rad_pos] at hpt ⊢
      intro i; fin_cases i; exact hpt 1
    ext1
    simp only [dif_pos hu]
    have hfst : (a.chartX p.1) 0 = a.center 0 := by
      have := (a.chartX_fst hp).2
      rw [p.2] at this
      rw [this, a.center_fst]
    have hvec : ![a.center 0, (a.chartX p.1) 1] = a.chartX p.1 := by
      ext i; fin_cases i
      · exact hfst.symm
      · rfl
    rw [hvec]
    exact a.chartX.left_inv hp
  right_inv' := by
    intro u hu
    simp only [dif_pos hu]
    ext i
    fin_cases i
    have h1 := a.chartX.right_inv (a.chartX_symm_mem_fiber hu).1
    simpa using congr_fun h1 1
  open_source := a.chartX.open_source.preimage continuous_subtype_val
  open_target := Metric.isOpen_ball
  continuousOn_toFun := by
    have h1 : ContinuousOn (fun p : f ⁻¹' {t} => a.chartX p.1) (Subtype.val ⁻¹' a.chartX.source) :=
      a.chartX.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hp => hp)
    exact continuousOn_pi.mpr fun _ => (continuous_apply (1 : Fin 2)).comp_continuousOn h1
  continuousOn_invFun := by
    have hcont : ContinuousOn (fun u : C1 => a.chartX.symm ![a.center 0, u 0])
        (Metric.ball (fun _ : Fin 1 => a.center 1) a.rad) := by
      refine a.chartX.continuousOn_symm.comp ?_ (fun u hu => (a.chartX_symm_mem_fiber hu).1)
      refine (continuous_pi fun i => ?_).continuousOn
      fin_cases i
      · exact continuous_const
      · exact continuous_apply (0 : Fin 1)
    refine continuousOn_iff_continuous_domRestrict.mpr <| by
      have h1 : Continuous (fun u : Metric.ball (fun _ : Fin 1 => a.center 1) a.rad =>
          (⟨a.chartX.symm ![a.center 0, u.1 0], (a.chartX_symm_mem_fiber u.2).2⟩ : f ⁻¹' {t})) :=
        Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hcont)
          fun u => (a.chartX_symm_mem_fiber u.2).2
      refine h1.congr fun u => ?_
      dsimp only [Set.domRestrict]
      rw [dif_pos u.2]

private lemma AdaptedChart.fiberChart_symm_val
    {X : ClosedComplexManifold.{0} 2} {C : ClosedComplexManifold.{0} 1}
    {f : X.carrier → C.carrier} {t : C.carrier} (a : AdaptedChart X C f t)
    {u : C1} (hu : u ∈ a.fiberChart.target) :
    (a.fiberChart.symm u).1 = a.chartX.symm ![a.center 0, u 0] := by
  have hu' : u ∈ Metric.ball (fun _ : Fin 1 => a.center 1) a.rad := hu
  change (if h : u ∈ Metric.ball (fun _ : Fin 1 => a.center 1) a.rad then
    (⟨a.chartX.symm ![a.center 0, u 0], (a.chartX_symm_mem_fiber h).2⟩ : f ⁻¹' {t}) else _).1 = _
  rw [dif_pos hu']

private lemma exists_adaptedChart
    {X : ClosedComplexManifold.{0} 2} {C : ClosedComplexManifold.{0} 1}
    {f : X.carrier → C.carrier} (hf : ContMDiff 𝓘(ℂ, C2) 𝓘(ℂ, C1) ω f)
    {t : C.carrier} {x : X.carrier} (hfx : f x = t)
    (hsurj : Function.Surjective (mfderiv 𝓘(ℂ, C2) 𝓘(ℂ, C1) f x)) :
    ∃ a : AdaptedChart X C f t, x ∈ a.chartX.source := by
  let eX := chartAt C2 x
  let c₀ := chartAt C1 t
  let z₀ : C2 := eX x
  let g : C2 → C1 := c₀ ∘ f ∘ eX.symm
  have hg_cd : ContDiffAt ℂ ω g z₀ := by
    have := writtenInChart_contDiffAt hf x
    rwa [hfx] at this
  have hL_surj : Function.Surjective (fderiv ℂ g z₀) := by
    have := mfderiv_eq_fderiv_chart hf x
    rw [hfx] at this
    rwa [← this]
  let L : C2 →L[ℂ] C1 := fderiv ℂ g z₀
  let a0 : ℂ := L e0 0
  let a1 : ℂ := L e1 0
  have hnz : a0 ≠ 0 ∨ a1 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    obtain ⟨v, hv⟩ := hL_surj u1
    have hLv : L v = v 0 • L e0 + v 1 • L e1 := by
      conv_lhs => rw [vec2_decomp v]
      rw [map_add, map_smul, map_smul]
    have h0 : L v 0 = 0 := by
      rw [hLv]
      simp [a0, a1, hboth.1, hboth.2]
    have h1 : L v 0 = 1 := by simpa [u1] using congr_fun hv 0
    exact one_ne_zero (h1.symm.trans h0)
  have hL_eval : ∀ v : C2, L v 0 = a0 * v 0 + a1 * v 1 := fun v => by
    conv_lhs => rw [vec2_decomp v]
    rw [map_add, map_smul, map_smul]
    simp [a0, a1]
    ring
  have h_build : ∃ (μ : C2 →L[ℂ] ℂ) (A : C2 ≃L[ℂ] C2),
      ∀ v : C2, A v = ![L v 0, μ v] := by
    rcases hnz with ha0 | ha1
    · refine ⟨proj2 1, ?_, ?_⟩
      · refine LinearEquiv.toContinuousLinearEquiv
          { toFun := fun v => ![L v 0, v 1]
            invFun := fun w => ![(w 0 - a1 * w 1) / a0, w 1]
            map_add' := fun u v => by ext i; fin_cases i <;> simp
            map_smul' := fun c v => by ext i; fin_cases i <;> simp
            left_inv := fun v => by
              ext i; fin_cases i
              · simp [hL_eval, ha0]
              · simp
            right_inv := fun w => by
              ext i; fin_cases i
              · simp [hL_eval, mul_div_cancel₀ _ ha0]
              · simp }
      · intro v; rfl
    · refine ⟨proj2 0, ?_, ?_⟩
      · refine LinearEquiv.toContinuousLinearEquiv
          { toFun := fun v => ![L v 0, v 0]
            invFun := fun w => ![w 1, (w 0 - a0 * w 1) / a1]
            map_add' := fun u v => by ext i; fin_cases i <;> simp
            map_smul' := fun c v => by ext i; fin_cases i <;> simp
            left_inv := fun v => by
              ext i; fin_cases i
              · simp
              · simp [hL_eval, ha1]
            right_inv := fun w => by
              ext i; fin_cases i
              · simp [hL_eval, mul_div_cancel₀ _ ha1]
              · simp }
      · intro v; rfl
  obtain ⟨μ, A, hA⟩ := h_build
  let Φ : C2 → C2 := fun z => ![g z 0, μ z]
  have hΦ_cd : ContDiffAt ℂ ω Φ z₀ := by
    rw [contDiffAt_pi]
    intro i
    fin_cases i
    · exact (proj1.contDiff.contDiffAt).comp z₀ hg_cd
    · exact μ.contDiff.contDiffAt
  have hΦ_deriv : HasFDerivAt Φ (A : C2 →L[ℂ] C2) z₀ := by
    have hg0 : HasFDerivAt (fun z => g z 0) (proj1.comp L) z₀ :=
      proj1.hasFDerivAt.comp z₀ (hg_cd.differentiableAt (by simp)).hasFDerivAt
    have hA_pi : (A : C2 →L[ℂ] C2) = ContinuousLinearMap.pi fun i => (proj2 i).comp (A : C2 →L[ℂ] C2) := by
      ext v i; simp [proj2]
    rw [hA_pi]
    refine hasFDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · have hf0 : (fun z => Φ z 0) = fun z => g z 0 := funext fun _ => rfl
      have hd0 : (proj2 0).comp (A : C2 →L[ℂ] C2) = proj1.comp L := by
        ext v; simp [hA, proj2, proj1]
      change HasFDerivAt (fun z => Φ z 0) ((proj2 0).comp (A : C2 →L[ℂ] C2)) z₀
      rw [hf0, hd0]
      exact hg0
    · have hf1 : (fun z => Φ z 1) = μ := funext fun _ => rfl
      have hd1 : (proj2 1).comp (A : C2 →L[ℂ] C2) = μ := by
        ext v; simp [hA, proj2]
      change HasFDerivAt (fun z => Φ z 1) ((proj2 1).comp (A : C2 →L[ℂ] C2)) z₀
      rw [hf1, hd1]
      exact μ.hasFDerivAt
  let ψ₀ := hΦ_cd.toOpenPartialHomeomorph Φ hΦ_deriv (by simp)
  have hz₀_src : z₀ ∈ ψ₀.source := hΦ_cd.mem_toOpenPartialHomeomorph_source hΦ_deriv (by simp)
  have hz₀_tgt : Φ z₀ ∈ ψ₀.target := hΦ_cd.image_mem_toOpenPartialHomeomorph_target hΦ_deriv (by simp)
  have hψ₀_inv_cd : ContDiffAt ℂ ω ψ₀.symm (Φ z₀) := hΦ_cd.to_localInverse hΦ_deriv (by simp)
  have hΦ_an_ev : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ Φ z := hΦ_cd.analyticAt.eventually_analyticAt
  have hinv_an_ev : ∀ᶠ w in 𝓝 (Φ z₀), AnalyticAt ℂ ψ₀.symm w := hψ₀_inv_cd.analyticAt.eventually_analyticAt
  obtain ⟨U₁, hU₁_sub, hU₁_open, hz₀_U₁⟩ := mem_nhds_iff.mp hΦ_an_ev
  obtain ⟨V₁, hV₁_sub, hV₁_open, hΦz₀_V₁⟩ := mem_nhds_iff.mp hinv_an_ev
  let U : Set C2 := ψ₀.source ∩ eX.target ∩ (eX.symm ⁻¹' (f ⁻¹' c₀.source)) ∩ U₁
  have hU_open : IsOpen U := by
    have h1 : IsOpen (eX.target ∩ eX.symm ⁻¹' (f ⁻¹' c₀.source)) :=
      eX.continuousOn_symm.isOpen_inter_preimage eX.open_target (c₀.open_source.preimage hf.continuous)
    have hEq : U = (ψ₀.source ∩ U₁) ∩ (eX.target ∩ eX.symm ⁻¹' (f ⁻¹' c₀.source)) := by
      ext z; simp only [U, Set.mem_inter_iff]; tauto
    rw [hEq]
    exact (ψ₀.open_source.inter hU₁_open).inter h1
  have hz₀_U : z₀ ∈ U := by
    refine ⟨⟨⟨hz₀_src, eX.map_source (mem_chart_source _ x)⟩, ?_⟩, hz₀_U₁⟩
    simp [z₀, eX.left_inv (mem_chart_source _ x), hfx]
    exact mem_chart_source C1 t
  let V : Set C2 := ψ₀.target ∩ V₁ ∩ ψ₀.symm ⁻¹' U
  have hV_open : IsOpen V := by
    have hEq : V = V₁ ∩ (ψ₀.target ∩ ψ₀.symm ⁻¹' U) := by
      ext w; simp only [V, Set.mem_inter_iff]; tauto
    rw [hEq]
    exact hV₁_open.inter (ψ₀.continuousOn_symm.isOpen_inter_preimage ψ₀.open_target hU_open)
  have hΦz₀_V : Φ z₀ ∈ V := by
    refine ⟨⟨hz₀_tgt, hΦz₀_V₁⟩, ?_⟩
    have hinv : ψ₀.symm (Φ z₀) = z₀ := ψ₀.left_inv hz₀_src
    simpa [Set.mem_preimage, hinv] using hz₀_U
  obtain ⟨r, hr, hballV⟩ := Metric.isOpen_iff.mp hV_open (Φ z₀) hΦz₀_V
  let B : Set C2 := Metric.ball (Φ z₀) r
  let straight : OpenPartialHomeomorph C2 C2 := ψ₀.restr (ψ₀.source ∩ ψ₀ ⁻¹' B)
  have hsrc_open : IsOpen (ψ₀.source ∩ ψ₀ ⁻¹' B) :=
    ψ₀.continuousOn.isOpen_inter_preimage ψ₀.open_source Metric.isOpen_ball
  have hstraight_src : straight.source = ψ₀.source ∩ ψ₀ ⁻¹' B := by
    rw [OpenPartialHomeomorph.restr_source, hsrc_open.interior_eq, ← Set.inter_assoc, Set.inter_self]
  have hstraight_tgt : straight.target = B := by
    ext w
    simp only [straight, OpenPartialHomeomorph.restr_target, hsrc_open.interior_eq,
      Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · intro h
      have := h.2.2
      rwa [ψ₀.right_inv h.1] at this
    · intro hw
      have hwt : w ∈ ψ₀.target := (hballV hw).1.1
      refine ⟨hwt, ψ₀.map_target hwt, ?_⟩
      rwa [ψ₀.right_inv hwt]
  have hstraight_subU : straight.source ⊆ U := by
    intro z hz
    rw [hstraight_src] at hz
    have h1 : ψ₀ z ∈ B := hz.2
    have h2 : ψ₀.symm (ψ₀ z) ∈ U := (hballV h1).2
    rwa [ψ₀.left_inv hz.1] at h2
  let a : AdaptedChart X C f t :=
    { baseX := ⟨eX, chart_mem_atlas C2 x⟩
      straight := straight
      center := Φ z₀
      rad := r
      rad_pos := hr
      target_eq := hstraight_tgt
      center_fst := by
        simp [Φ, g, z₀, eX.left_inv (mem_chart_source _ x), hfx]
        rfl
      source_sub := fun z hz => (hstraight_subU hz).1.1.2
      maps_to_baseC := fun z hz => (hstraight_subU hz).1.2
      fst_eq := fun z _ => rfl
      analytic_to := fun z hz => hU₁_sub (hstraight_subU hz).2
      analytic_inv := fun w hw => by
        rw [hstraight_tgt] at hw
        exact hV₁_sub (hballV hw).1.2 }
  refine ⟨a, mem_chart_source _ x, ?_⟩
  change z₀ ∈ straight.source
  rw [hstraight_src]
  exact ⟨hz₀_src, Metric.mem_ball_self hr⟩

/-! Part 5: Complex manifold structure and nowhere-vanishing 1-form on a regular fiber -/

private lemma adapted_transition_analyticAt
    {X : ClosedComplexManifold.{0} 2} {C : ClosedComplexManifold.{0} 1}
    {f : X.carrier → C.carrier} {t : C.carrier}
    (a b : AdaptedChart X C f t) {w : C2}
    (hwa : w ∈ a.chartX.target) (hwb : a.chartX.symm w ∈ b.chartX.source) :
    AnalyticAt ℂ (fun z => b.chartX (a.chartX.symm z)) w := by
  have hwt : w ∈ a.straight.target := hwa.1
  have h1 : AnalyticAt ℂ a.straight.symm w := a.analytic_inv w hwt
  have hmem_trans : a.straight.symm w ∈ (a.baseX.val.symm ≫ₕ b.baseX.val).source := by
    refine ⟨a.source_sub (a.straight.map_target hwt), hwb.1⟩
  have hcomp :=
    (HasGroupoid.compatible (G := contDiffGroupoid ω 𝓘(ℂ, C2)) a.baseX.2 b.baseX.2).1
  have hcd : ContDiffOn ℂ ω (a.baseX.val.symm ≫ₕ b.baseX.val)
      (a.baseX.val.symm ≫ₕ b.baseX.val).source := by
    simpa [contDiffGroupoid, contDiffPregroupoid] using hcomp
  let transBase : C2 → C2 := fun z => b.baseX.val (a.baseX.val.symm z)
  have h2 : AnalyticAt ℂ transBase (a.straight.symm w) :=
    (hcd.contDiffAt ((a.baseX.val.symm ≫ₕ b.baseX.val).open_source.mem_nhds hmem_trans)).analyticAt
  have h3 : AnalyticAt ℂ b.straight (transBase (a.straight.symm w)) :=
    b.analytic_to _ hwb.2
  have h23 : AnalyticAt ℂ (b.straight ∘ transBase) (a.straight.symm w) :=
    h3.comp h2
  exact h23.comp h1

private lemma adapted_transition_fst_eventuallyEq
    {X : ClosedComplexManifold.{0} 2} {C : ClosedComplexManifold.{0} 1}
    {f : X.carrier → C.carrier} {t : C.carrier}
    (a b : AdaptedChart X C f t) {w : C2}
    (hwa : w ∈ a.chartX.target) (hwb : a.chartX.symm w ∈ b.chartX.source) :
    ∀ᶠ z in 𝓝 w, (b.chartX (a.chartX.symm z)) 0 = z 0 := by
  have hopen : IsOpen (a.chartX.target ∩ a.chartX.symm ⁻¹' b.chartX.source) :=
    a.chartX.continuousOn_symm.isOpen_inter_preimage a.chartX.open_target b.chartX.open_source
  filter_upwards [hopen.mem_nhds ⟨hwa, hwb⟩] with z hz
  have h1 := (b.chartX_fst hz.2).2
  have h2 := (a.chartX_fst (a.chartX.map_target hz.1)).2
  rw [h1, ← h2, a.chartX.right_inv hz.1]

private lemma fiber_transition_contDiffOn
    {X : ClosedComplexManifold.{0} 2} {C : ClosedComplexManifold.{0} 1}
    {f : X.carrier → C.carrier} {t : C.carrier}
    (a b : AdaptedChart X C f t) :
    ContDiffOn ℂ ω (a.fiberChart.symm ≫ₕ b.fiberChart)
      (a.fiberChart.symm ≫ₕ b.fiberChart).source := by
  intro u hu
  have hua : u ∈ a.fiberChart.target := hu.1
  have hub : a.fiberChart.symm u ∈ b.fiberChart.source := hu.2
  have hw_mem := a.chartX_symm_mem_fiber hua
  have hwb : a.chartX.symm ![a.center 0, u 0] ∈ b.chartX.source := by
    have h1 : (a.fiberChart.symm u).1 ∈ b.chartX.source := hub
    rwa [a.fiberChart_symm_val hua] at h1
  let T : C2 → C2 := fun z => b.chartX (a.chartX.symm z)
  let incl : C1 → C2 := fun v => ![a.center 0, v 0]
  have hT_an : AnalyticAt ℂ T (incl u) :=
    adapted_transition_analyticAt a b hw_mem.1 hwb
  have hincl_an : AnalyticAt ℂ incl u := by
    rw [analyticAt_pi_iff]
    intro i; fin_cases i
    · exact analyticAt_const
    · exact proj1.analyticAt u
  let proj : C2 → C1 := fun z _ => z 1
  have hproj_an : AnalyticAt ℂ proj ((T ∘ incl) u) := by
    rw [analyticAt_pi_iff]
    intro _; exact (proj2 1).analyticAt _
  have hcomp_an : AnalyticAt ℂ (proj ∘ T ∘ incl) u :=
    hproj_an.comp (hT_an.comp hincl_an)
  have hev : (fun v => b.fiberChart (a.fiberChart.symm v)) =ᶠ[𝓝 u] (proj ∘ T ∘ incl) := by
    filter_upwards [a.fiberChart.open_target.mem_nhds hua] with v hv
    ext i
    change (b.chartX (a.fiberChart.symm v).1) 1 = (b.chartX (a.chartX.symm ![a.center 0, v 0])) 1
    rw [a.fiberChart_symm_val hv]
  exact ((hcomp_an.congr hev.symm).contDiffAt).contDiffWithinAt

private lemma fderiv_straight_symm_invertible
    {X : ClosedComplexManifold.{0} 2} {C : ClosedComplexManifold.{0} 1}
    {f : X.carrier → C.carrier} {t : C.carrier}
    (a : AdaptedChart X C f t) {w : C2} (hw : w ∈ a.straight.target) :
    (fderiv ℂ a.straight (a.straight.symm w)).comp (fderiv ℂ a.straight.symm w) =
      ContinuousLinearMap.id ℂ C2 := by
  have h1 : HasFDerivAt a.straight.symm (fderiv ℂ a.straight.symm w) w :=
    (a.analytic_inv w hw).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt a.straight (fderiv ℂ a.straight (a.straight.symm w)) (a.straight.symm w) :=
    (a.analytic_to _ (a.straight.map_target hw)).differentiableAt.hasFDerivAt
  have hcomp := h2.comp w h1
  have hev : (a.straight ∘ a.straight.symm) =ᶠ[𝓝 w] id := by
    filter_upwards [a.straight.open_target.mem_nhds hw] with z hz
    exact a.straight.right_inv hz
  have hid : HasFDerivAt (a.straight ∘ a.straight.symm) (ContinuousLinearMap.id ℂ C2) w :=
    (hasFDerivAt_id w).congr_of_eventuallyEq hev
  exact hcomp.unique hid

private lemma adapted_sigma_compat
    {X : ClosedComplexManifold.{0} 2} {C : ClosedComplexManifold.{0} 1}
    {f : X.carrier → C.carrier} {t : C.carrier}
    (sigma : HolomorphicTwoForm X)
    (a b : AdaptedChart X C f t) {w : C2}
    (hwa : w ∈ a.chartX.target) (hwb : a.chartX.symm w ∈ b.chartX.source) :
    let σa := fun z => (sigma.form a.baseX (a.straight.symm z)).compContinuousLinearMap
      (fderiv ℂ a.straight.symm z)
    let σb := fun z => (sigma.form b.baseX (b.straight.symm z)).compContinuousLinearMap
      (fderiv ℂ b.straight.symm z)
    let T := fun z => b.chartX (a.chartX.symm z)
    (σb (T w)).compContinuousLinearMap (fderiv ℂ T w) = σa w := by
  intro σa σb T
  have hwt : w ∈ a.straight.target := hwa.1
  have hza : a.straight.symm w ∈ a.baseX.val.target := a.source_sub (a.straight.map_target hwt)
  have hzb : a.baseX.val.symm (a.straight.symm w) ∈ b.baseX.val.source := hwb.1
  have hcompat := sigma.compatible a.baseX b.baseX (a.straight.symm w) hza hzb
  let transBase : C2 → C2 := fun z => b.baseX.val (a.baseX.val.symm z)
  have hcomp_base :=
    (HasGroupoid.compatible (G := contDiffGroupoid ω 𝓘(ℂ, C2)) a.baseX.2 b.baseX.2).1
  have hcd_base : ContDiffOn ℂ ω (a.baseX.val.symm ≫ₕ b.baseX.val)
      (a.baseX.val.symm ≫ₕ b.baseX.val).source := by
    simpa [contDiffGroupoid, contDiffPregroupoid] using hcomp_base
  have htrans_diff : DifferentiableAt ℂ transBase (a.straight.symm w) :=
    (hcd_base.contDiffAt ((a.baseX.val.symm ≫ₕ b.baseX.val).open_source.mem_nhds
      ⟨hza, hzb⟩)).differentiableAt (by simp)
  have ha_diff : DifferentiableAt ℂ a.straight.symm w :=
    (a.analytic_inv w hwt).differentiableAt
  have hTb_mem : transBase (a.straight.symm w) ∈ b.straight.source := hwb.2
  have hb_diff : DifferentiableAt ℂ b.straight (transBase (a.straight.symm w)) :=
    (b.analytic_to _ hTb_mem).differentiableAt
  have hTw_tgt : T w ∈ b.straight.target := b.straight.map_source hTb_mem
  have hb_inv_diff : DifferentiableAt ℂ b.straight.symm (T w) :=
    (b.analytic_inv _ hTw_tgt).differentiableAt
  have hT_eq : T = fun z => b.straight (transBase (a.straight.symm z)) := rfl
  have hT_fderiv : fderiv ℂ T w =
      (fderiv ℂ b.straight (transBase (a.straight.symm w))).comp
        ((fderiv ℂ transBase (a.straight.symm w)).comp (fderiv ℂ a.straight.symm w)) := by
    have h1 := (htrans_diff.hasFDerivAt.comp w ha_diff.hasFDerivAt)
    have h2 := hb_diff.hasFDerivAt.comp w h1
    exact h2.fderiv
  have hinv_comp : (fderiv ℂ b.straight.symm (T w)).comp
      (fderiv ℂ b.straight (transBase (a.straight.symm w))) = ContinuousLinearMap.id ℂ C2 := by
    have h1 := hb_inv_diff.hasFDerivAt.comp (transBase (a.straight.symm w)) hb_diff.hasFDerivAt
    have hev : (b.straight.symm ∘ b.straight) =ᶠ[𝓝 (transBase (a.straight.symm w))] id := by
      filter_upwards [b.straight.open_source.mem_nhds hTb_mem] with z hz
      exact b.straight.left_inv hz
    exact h1.unique ((hasFDerivAt_id _).congr_of_eventuallyEq hev)
  have hbst : b.straight.symm (T w) = transBase (a.straight.symm w) :=
    b.straight.left_inv hTb_mem
  have hchain : (fderiv ℂ b.straight.symm (T w)).comp (fderiv ℂ T w) =
      (fderiv ℂ transBase (a.straight.symm w)).comp (fderiv ℂ a.straight.symm w) := by
    rw [hT_fderiv, ← ContinuousLinearMap.comp_assoc, hinv_comp, ContinuousLinearMap.id_comp]
  ext m
  simp only [σa, σb, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have h1 : (fun i => (fderiv ℂ b.straight.symm (T w)) ((fderiv ℂ T w) (m i))) =
      (fun i => (fderiv ℂ transBase (a.straight.symm w)) ((fderiv ℂ a.straight.symm w) (m i))) := by
    funext i
    exact congr_arg (fun L : C2 →L[ℂ] C2 => L (m i)) hchain
  rw [hbst]
  change sigma.form b.baseX (transBase (a.straight.symm w))
      (fun i => (fderiv ℂ b.straight.symm (T w)) ((fderiv ℂ T w) (m i))) = _
  rw [h1]
  have h2 := congr_arg (fun (η : C2 [⋀^Fin 2]→L[ℂ] ℂ) => η (fderiv ℂ a.straight.symm w ∘ m)) hcompat
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h2
  exact h2

private noncomputable def adaptedFormCoeff
    {X : ClosedComplexManifold.{0} 2} {C : ClosedComplexManifold.{0} 1}
    {f : X.carrier → C.carrier} {t : C.carrier}
    (sigma : HolomorphicTwoForm X) (a : AdaptedChart X C f t) (u : C1) : ℂ :=
  let w : C2 := ![a.center 0, u 0]
  (sigma.form a.baseX (a.straight.symm w)).compContinuousLinearMap
    (fderiv ℂ a.straight.symm w) ![e0, e1]

private lemma adaptedFormCoeff_analyticOnNhd
    {X : ClosedComplexManifold.{0} 2} {C : ClosedComplexManifold.{0} 1}
    {f : X.carrier → C.carrier} {t : C.carrier}
    (sigma : HolomorphicTwoForm X) (a : AdaptedChart X C f t) :
    AnalyticOnNhd ℂ (adaptedFormCoeff sigma a) a.fiberChart.target := by
  intro u hu
  let incl : C1 → C2 := fun v => ![a.center 0, v 0]
  have hincl_an : AnalyticAt ℂ incl u := by
    rw [analyticAt_pi_iff]
    intro i; fin_cases i
    · exact analyticAt_const
    · exact proj1.analyticAt u
  have hw_tgt : incl u ∈ a.straight.target := (a.chartX_symm_mem_fiber hu).1.1
  have hinv_an : AnalyticAt ℂ a.straight.symm (incl u) := a.analytic_inv _ hw_tgt
  have hderiv_an : AnalyticAt ℂ (fderiv ℂ a.straight.symm) (incl u) :=
    (a.analytic_inv.fderiv_of_isOpen a.straight.open_target) _ hw_tgt
  have hsig_an : AnalyticAt ℂ (sigma.form a.baseX) (a.straight.symm (incl u)) :=
    sigma.holomorphic a.baseX _ (a.source_sub (a.straight.map_target hw_tgt))
  have hsig_eval_an : AnalyticAt ℂ
      (fun v => sigma.form a.baseX (a.straight.symm (incl v)) ![e0, e1]) u := by
    let ev : (C2 [⋀^Fin 2]→L[ℂ] ℂ) →L[ℂ] ℂ :=
      { toFun := fun η => η ![e0, e1]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := (ContinuousMultilinearMap.apply ℂ (fun _ : Fin 2 => C2) ℂ ![e0, e1]).continuous.comp
          ContinuousAlternatingMap.continuous_toContinuousMultilinearMap }
    have hcomp1 : AnalyticAt ℂ (a.straight.symm ∘ incl) u := hinv_an.comp hincl_an
    have hsig_an' : AnalyticAt ℂ (sigma.form a.baseX) ((a.straight.symm ∘ incl) u) := hsig_an
    have hcomp2 : AnalyticAt ℂ (sigma.form a.baseX ∘ (a.straight.symm ∘ incl)) u :=
      hsig_an'.comp hcomp1
    exact (ev.analyticAt _).comp hcomp2
  have hd_an : ∀ (v0 : C2) (i : Fin 2),
      AnalyticAt ℂ (fun v => (fderiv ℂ a.straight.symm (incl v) v0) i) u := fun v0 i => by
    let ev : (C2 →L[ℂ] C2) →L[ℂ] ℂ :=
      (proj2 i).comp (ContinuousLinearMap.apply ℂ C2 v0)
    exact (ev.analyticAt _).comp (hderiv_an.comp hincl_an)
  have hdet_an : AnalyticAt ℂ (fun v =>
      (fderiv ℂ a.straight.symm (incl v) e0 0 * fderiv ℂ a.straight.symm (incl v) e1 1 -
       fderiv ℂ a.straight.symm (incl v) e0 1 * fderiv ℂ a.straight.symm (incl v) e1 0)) u :=
    ((hd_an e0 0).mul (hd_an e1 1)).sub ((hd_an e0 1).mul (hd_an e1 0))
  have heq : adaptedFormCoeff sigma a = fun v =>
      (fderiv ℂ a.straight.symm (incl v) e0 0 * fderiv ℂ a.straight.symm (incl v) e1 1 -
       fderiv ℂ a.straight.symm (incl v) e0 1 * fderiv ℂ a.straight.symm (incl v) e1 0) *
      sigma.form a.baseX (a.straight.symm (incl v)) ![e0, e1] := by
    ext v
    simp only [adaptedFormCoeff, ContinuousAlternatingMap.compContinuousLinearMap_apply, incl]
    have hfn : (fderiv ℂ a.straight.symm ![a.center 0, v 0] ∘ ![e0, e1]) =
        ![fderiv ℂ a.straight.symm ![a.center 0, v 0] e0,
          fderiv ℂ a.straight.symm ![a.center 0, v 0] e1] := by
      ext i; fin_cases i <;> rfl
    rw [hfn]
    exact alt2_expand _ _ _
  rw [heq]
  exact hdet_an.mul hsig_eval_an

private lemma adaptedFormCoeff_ne_zero
    {X : ClosedComplexManifold.{0} 2} {C : ClosedComplexManifold.{0} 1}
    {f : X.carrier → C.carrier} {t : C.carrier}
    (sigma : HolomorphicTwoForm X) (hnd : sigma.IsNondegenerate)
    (a : AdaptedChart X C f t) {u : C1} (hu : u ∈ a.fiberChart.target) :
    adaptedFormCoeff sigma a u ≠ 0 := by
  let w : C2 := ![a.center 0, u 0]
  have hwt : w ∈ a.straight.target := (a.chartX_symm_mem_fiber hu).1.1
  have hza : a.straight.symm w ∈ a.baseX.val.target := a.source_sub (a.straight.map_target hwt)
  have hsig_ne : sigma.form a.baseX (a.straight.symm w) ![e0, e1] ≠ 0 :=
    alt2_nondeg_e0_e1 _ (hnd a.baseX (a.straight.symm w) hza)
  have hdet_ne : fderiv ℂ a.straight.symm w e0 0 * fderiv ℂ a.straight.symm w e1 1 -
      fderiv ℂ a.straight.symm w e0 1 * fderiv ℂ a.straight.symm w e1 0 ≠ 0 :=
    det2_ne_zero_of_comp_eq_id (fderiv_straight_symm_invertible a hwt)
  have hexp : adaptedFormCoeff sigma a u =
      (fderiv ℂ a.straight.symm w e0 0 * fderiv ℂ a.straight.symm w e1 1 -
       fderiv ℂ a.straight.symm w e0 1 * fderiv ℂ a.straight.symm w e1 0) *
      sigma.form a.baseX (a.straight.symm w) ![e0, e1] := by
    simp only [adaptedFormCoeff, ContinuousAlternatingMap.compContinuousLinearMap_apply, w]
    have hfn : (fderiv ℂ a.straight.symm ![a.center 0, u 0] ∘ ![e0, e1]) =
        ![fderiv ℂ a.straight.symm ![a.center 0, u 0] e0,
          fderiv ℂ a.straight.symm ![a.center 0, u 0] e1] := by
      ext i; fin_cases i <;> rfl
    rw [hfn]
    exact alt2_expand _ _ _
  rw [hexp]
  exact mul_ne_zero hdet_ne hsig_ne

private lemma adaptedFormCoeff_compat
    {X : ClosedComplexManifold.{0} 2} {C : ClosedComplexManifold.{0} 1}
    {f : X.carrier → C.carrier} {t : C.carrier}
    (sigma : HolomorphicTwoForm X)
    (a b : AdaptedChart X C f t) {u : C1}
    (hua : u ∈ a.fiberChart.target) (hub : a.fiberChart.symm u ∈ b.fiberChart.source) :
    let transition := fun v : C1 => b.fiberChart (a.fiberChart.symm v)
    ((adaptedFormCoeff sigma b (transition u) • proj1).comp (fderiv ℂ transition u)) =
    adaptedFormCoeff sigma a u • proj1 := by
  intro transition
  let w : C2 := ![a.center 0, u 0]
  have hw_mem := a.chartX_symm_mem_fiber hua
  have hwb : a.chartX.symm w ∈ b.chartX.source := by
    have h1 : (a.fiberChart.symm u).1 ∈ b.chartX.source := hub
    rwa [a.fiberChart_symm_val hua] at h1
  let T : C2 → C2 := fun z => b.chartX (a.chartX.symm z)
  have hT_an : AnalyticAt ℂ T w := adapted_transition_analyticAt a b hw_mem.1 hwb
  have hT_diff : DifferentiableAt ℂ T w := hT_an.differentiableAt
  let J : C2 →L[ℂ] C2 := fderiv ℂ T w
  have hT_fst : ∀ᶠ z in 𝓝 w, T z 0 = z 0 :=
    adapted_transition_fst_eventuallyEq a b hw_mem.1 hwb
  have hJ_fst : ∀ v : C2, J v 0 = v 0 := by
    have h1 : HasFDerivAt (fun z : C2 => T z 0) ((proj2 0).comp J) w :=
      (proj2 0).hasFDerivAt.comp w hT_diff.hasFDerivAt
    have h2 : HasFDerivAt (fun z : C2 => z 0) (proj2 0) w :=
      (proj2 0).hasFDerivAt
    have heq := h1.unique (h2.congr_of_eventuallyEq hT_fst)
    intro v
    exact congr_arg (fun L : C2 →L[ℂ] ℂ => L v) heq
  have hJe0 : J e0 0 = 1 := by simpa [e0] using hJ_fst e0
  have hJe1 : J e1 0 = 0 := by simpa [e1] using hJ_fst e1
  let incl : C1 → C2 := fun v => ![a.center 0, v 0]
  have hincl_deriv : HasFDerivAt incl (proj1.smulRight e1) u := by
    have h1 : incl = fun v => ![a.center 0, 0] + v 0 • e1 := by
      ext v i; fin_cases i <;> simp [incl, e1]
    rw [h1]
    have hproj : HasFDerivAt (fun v : C1 => v 0) proj1 u := proj1.hasFDerivAt
    have hsum := (hasFDerivAt_const (![a.center 0, 0] : C2) u).add (hproj.smul_const e1)
    rw [zero_add] at hsum
    exact hsum
  let proj : C2 →L[ℂ] C1 := (proj2 1).smulRight u1
  have htrans_ev : transition =ᶠ[𝓝 u] (proj ∘ T ∘ incl) := by
    filter_upwards [a.fiberChart.open_target.mem_nhds hua] with v hv
    ext i; fin_cases i
    change (b.chartX (a.fiberChart.symm v).1) 1 = (b.chartX (a.chartX.symm ![a.center 0, v 0])) 1 * 1
    rw [a.fiberChart_symm_val hv, mul_one]
  have hT_deriv_incl : HasFDerivAt T J (incl u) := hT_diff.hasFDerivAt
  have htrans_deriv : HasFDerivAt transition (proj.comp (J.comp (proj1.smulRight e1))) u :=
    (proj.hasFDerivAt.comp u (hT_deriv_incl.comp u hincl_deriv)).congr_of_eventuallyEq htrans_ev
  have hJe1_1 : J e1 1 = (fderiv ℂ transition u u1) 0 := by
    rw [htrans_deriv.fderiv]
    simp [proj, proj2, proj1, u1]
  have hTw_eq : T w = ![b.center 0, (transition u) 0] := by
    ext i
    fin_cases i
    · have h1 := (b.chartX_fst hwb).2
      have h2 := (a.chartX_fst (a.chartX.map_target hw_mem.1)).2
      rw [a.chartX.right_inv hw_mem.1] at h2
      change (b.chartX (a.chartX.symm w)) 0 = b.center 0
      rw [h1, ← h2, a.center_fst, b.center_fst]; rfl
    · change (b.chartX (a.chartX.symm w)) 1 = (b.chartX (a.fiberChart.symm u).1) 1
      rw [a.fiberChart_symm_val hua]
  have hcompat := adapted_sigma_compat sigma a b hw_mem.1 hwb
  have heval := congr_arg (fun (η : C2 [⋀^Fin 2]→L[ℂ] ℂ) => η ![e0, e1]) hcompat
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at heval
  have hfn : (fderiv ℂ T w ∘ ![e0, e1]) = ![J e0, J e1] := by
    ext i; fin_cases i <;> rfl
  rw [hfn, alt2_expand] at heval
  rw [hJe0, hJe1, one_mul, mul_zero, sub_zero, hJe1_1] at heval
  have hTw_eq' : (fun z => b.chartX (a.chartX.symm z)) ![a.center 0, u 0] = ![b.center 0, transition u 0] := hTw_eq
  rw [hTw_eq'] at heval
  have hcoeff : adaptedFormCoeff sigma a u =
      (fderiv ℂ transition u u1) 0 * adaptedFormCoeff sigma b (transition u) := by
    simpa [adaptedFormCoeff, w] using heval.symm
  ext v
  have hv : v = v 0 • u1 := by ext i; fin_cases i; simp [u1]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    proj1, ContinuousLinearMap.proj_apply, map_smul, smul_eq_mul, u1, mul_one]
  rw [hcoeff]
  ring

private lemma regular_fiber_torus
    {X : ClosedComplexManifold.{0} 2} {C : ClosedComplexManifold.{0} 1}
    (hX : IsHyperkahler X)
    {f : X.carrier → C.carrier} (hf : ContMDiff 𝓘(ℂ, C2) 𝓘(ℂ, C1) ω f)
    (hsurj_f : Function.Surjective f)
    {t : C.carrier}
    (hreg : ∀ x : X.carrier, f x = t → Function.Surjective (mfderiv 𝓘(ℂ, C2) 𝓘(ℂ, C1) f x))
    (hpreconn : IsPreconnected (f ⁻¹' {t}))
    (h3 : H3) :
    Nonempty ((f ⁻¹' {t}) ≃ₜ (Circle × Circle)) := by
  obtain ⟨_, _, sigma, _, hnd, _⟩ := hX
  have hadapt : ∀ x : f ⁻¹' {t}, ∃ a : AdaptedChart X C f t, x.1 ∈ a.chartX.source :=
    fun x => exists_adaptedChart hf x.2 (hreg x.1 x.2)
  choose chartOf hchartOf using hadapt
  let _ : CompactSpace (f ⁻¹' {t}) :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage hf.continuous).isCompact
  let _ : ChartedSpace C1 (f ⁻¹' {t}) :=
    { atlas := Set.range (fun x : f ⁻¹' {t} => (chartOf x).fiberChart)
      chartAt := fun x => (chartOf x).fiberChart
      mem_chart_source := fun x => hchartOf x
      chart_mem_atlas := fun x => ⟨x, rfl⟩ }
  let _ : IsManifold 𝓘(ℂ, C1) ω (f ⁻¹' {t}) := by
    refine isManifold_of_contDiffOn 𝓘(ℂ, C1) ω (f ⁻¹' {t}) ?_
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    simpa using fiber_transition_contDiffOn (chartOf x) (chartOf y)
  let F : ClosedComplexManifold.{0} 1 :=
    { carrier := f ⁻¹' {t}
      topology := inferInstance
      charted := inferInstance
      analytic := inferInstance
      compact := inferInstance
      hausdorff := inferInstance
      secondCountable := inferInstance }
  obtain ⟨x₀, hx₀⟩ := hsurj_f t
  have hconn : ConnectedSpace F.carrier :=
    Subtype.connectedSpace ⟨⟨x₀, hx₀⟩, hpreconn⟩
  refine h3 F hconn ?_
  let idxOf : ComplexChart F → f ⁻¹' {t} := fun e => Classical.choose e.2
  have hidxOf : ∀ e : ComplexChart F, (chartOf (idxOf e)).fiberChart = e.1 :=
    fun e => Classical.choose_spec e.2
  let α : ComplexChart F → C1 → C1 →L[ℂ] ℂ := fun e u =>
    adaptedFormCoeff sigma (chartOf (idxOf e)) u • proj1
  refine ⟨α, ?_, ?_, ?_⟩
  · intro e
    have htar : e.1.target = (chartOf (idxOf e)).fiberChart.target := by rw [hidxOf e]
    rw [htar]
    exact (adaptedFormCoeff_analyticOnNhd sigma (chartOf (idxOf e))).smul analyticOnNhd_const
  · intro e u hu
    have hu' : u ∈ (chartOf (idxOf e)).fiberChart.target := by rwa [hidxOf e]
    intro hzero
    have hval := congr_arg (fun L : C1 →L[ℂ] ℂ => L u1) hzero
    simp only [α, FunLike.coe_smul, Pi.smul_apply, proj1, ContinuousLinearMap.proj_apply,
      u1, smul_eq_mul, mul_one] at hval
    exact adaptedFormCoeff_ne_zero sigma hnd (chartOf (idxOf e)) hu' hval
  · intro e e' u hu hue'
    have hu' : u ∈ (chartOf (idxOf e)).fiberChart.target := by rwa [hidxOf e]
    have hue'' : (chartOf (idxOf e)).fiberChart.symm u ∈ (chartOf (idxOf e')).fiberChart.source := by
      rwa [hidxOf e, hidxOf e']
    have hcompat := adaptedFormCoeff_compat sigma (chartOf (idxOf e)) (chartOf (idxOf e')) hu' hue''
    simpa only [α, hidxOf e, hidxOf e'] using hcompat

end

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_mo_373510_R1_H2_R1.H2 := by
  intro h1 h2 h3 X hX
  obtain ⟨X', C, f, hX', hC_sc, hf_hol, hnc, hfib_conn, hdef⟩ := h1 X hX
  have : SimplyConnectedSpace X'.carrier := hX'.1
  have : SimplyConnectedSpace C.carrier := hC_sc
  have : ConnectedSpace X'.carrier := inferInstance
  have : ConnectedSpace C.carrier := inferInstance
  let S : Set C.carrier := {t : C.carrier | ∃ x : X'.carrier, f x = t ∧
    ¬ Function.Surjective (mfderiv 𝓘(ℂ, C2) 𝓘(ℂ, C1) f x)}
  have hS_fin : S.Finite := h2 X' C f inferInstance inferInstance hf_hol hnc
  have hsurj : Function.Surjective f := surjective_of_finite_crit hf_hol hnc hS_fin
  refine ⟨X', hX', ⟨C, f, hC_sc, hf_hol, hsurj, S, hS_fin, ?_⟩, hdef⟩
  intro t ht
  have hreg : ∀ x : X'.carrier, f x = t →
      Function.Surjective (mfderiv 𝓘(ℂ, C2) 𝓘(ℂ, C1) f x) := by
    intro x hx
    by_contra hns
    exact ht ⟨x, hx, hns⟩
  refine ⟨hreg, regular_fiber_torus hX' hf_hol hsurj hreg (hfib_conn t hreg) h3⟩

end OMA.R_mo_373510_R1_H2_R1_H2_R1
