import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1

open scoped InnerProductSpace BigOperators
open ContinuousLinearMap

section Model

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private abbrev TracialModel (P : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) : Prop :=
  ‖Ω‖ = 1 ∧
  (∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) ∧
  Dense {ξ : E | ∃ x ∈ P, ξ = x Ω} ∧
  Set.centralizer (Set.centralizer (P : Set (E →L[ℂ] E))) = P ∧
  (∀ x ∈ P, (∀ y ∈ P, y * x = x * y) → ∃ c : ℂ, x = c • (1 : E →L[ℂ] E)) ∧
  (¬ ∃ p ∈ P, IsStarProjection p ∧ p ≠ 0 ∧
    ∀ q ∈ P, IsStarProjection q → q * p = q → q = 0 ∨ q = p) ∧
  (∀ v ∈ P, star v * v = 1 → v * star v = 1)

private abbrev MatrixCorner (P U : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (m : ℕ) (e : E →L[ℂ] E) : Prop :=
  U ≤ P ∧ 1 ≤ m ∧
  ∃ α : Matrix (Fin m) (Fin m) ℂ ≃⋆ₐ[ℂ] U,
    ∃ i : Fin m, e = (α (Matrix.single i i 1) : E →L[ℂ] E) ∧
      e ∈ U ∧ IsStarProjection e ∧ (⟪e Ω, Ω⟫_ℂ).re = 1 / (m : ℝ)

end Model

/-- Prepare a tracial matrix model before the averaging step. -/
def H1 : Prop :=
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] [Nontrivial K] (M : StarSubalgebra ℂ (K →L[ℂ] K)),
    Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M →
    (∀ Z ∈ M, Z ∈ Set.centralizer (M : Set (K →L[ℂ] K)) → ∃ c : ℂ, Z = c • (1 : K →L[ℂ] K)) →
    (¬ ∃ p ∈ M, IsStarProjection p ∧ p ≠ 0 ∧
      ∀ q ∈ M, IsStarProjection q → q * p = q → q = 0 ∨ q = p) →
    (∀ v ∈ M, star v * v = 1 → v * star v = 1) →
    ∀ (T : K →L[ℂ] K) (δ : ℝ), 0 ≤ δ → (∀ Y ∈ M, ‖T * Y - Y * T‖ ≤ δ * ‖Y‖) →
    ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) (K →L[ℂ] K))
      (B Q : PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K)),
      (∀ i j, X i j ∈ M) → (∀ w i, B w i = T (w i)) → (∀ w i, Q w i = ∑ j, X i j (w j)) →
    ∀ (w z : PiLp 2 (fun _ : Fin n => K)) (ε : ℝ), 0 < ε →
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (_ : TopologicalSpace.SeparableSpace E) (P U : StarSubalgebra ℂ (E →L[ℂ] E))
      (Ω ξ η : E) (m : ℕ) (G e s : E →L[ℂ] E),
      TracialModel E P Ω ∧ MatrixCorner E P U Ω m e ∧
      (∀ x ∈ U, G * x = x * G) ∧
      (∀ x ∈ P, e * x = x → x * e = x → ‖G * x - x * G‖ ≤ δ * ‖x‖) ∧
      (∀ x ∈ P, x ∈ Set.centralizer (U : Set (E →L[ℂ] E)) →
        ‖G * x - x * G‖ ≤ δ * ‖x‖) ∧
      s ∈ P ∧ star s = s ∧ s * s = 1 ∧ ⟪s Ω, Ω⟫_ℂ = 0 ∧
      ‖ξ‖ ≤ ‖Q‖ * ‖w‖ ∧ ‖η‖ ≤ ‖z‖ ∧
      ‖⟪(B * Q - Q * B) w, z⟫_ℂ‖ ≤ ‖⟪(G * s - s * G) ξ, η⟫_ℂ‖ + ε

/-- Extend the given matrix algebra by increasing matrix algebras in its relative commutant. -/
def H2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] (P U : StarSubalgebra ℂ (E →L[ℂ] E))
    (Ω : E) (m : ℕ) (e : E →L[ℂ] E),
    TracialModel E P Ω → MatrixCorner E P U Ω m e →
    ∃ (R : StarSubalgebra ℂ (E →L[ℂ] E))
      (F C : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)),
      R ≤ P ∧ Monotone F ∧
      (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) ∧
      Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = R ∧
      (∀ x ∈ P, (∀ y ∈ R, y * x = x * y) → ∃ c : ℂ, x = c • (1 : E →L[ℂ] E)) ∧
      Monotone C ∧ (∀ j, FiniteDimensional ℂ (C j)) ∧
      (∀ j, C j ≤ P) ∧
      (∀ j, (C j : Set (E →L[ℂ] E)) ⊆ Set.centralizer (U : Set (E →L[ℂ] E))) ∧
      (∀ S : E →L[ℂ] E,
        S ∈ Set.centralizer (U : Set (E →L[ℂ] E)) →
        (∀ j, S ∈ Set.centralizer (C j : Set (E →L[ℂ] E))) →
        S ∈ Set.centralizer (R : Set (E →L[ℂ] E))) ∧
      (∀ f ∈ R, IsStarProjection f → (⟪f Ω, Ω⟫_ℂ).re ≤ 1 / (m : ℝ) →
        ∃ v ∈ R, star v * v = 1 ∧ v * star v = 1 ∧
          e * (star v * f * v) = star v * f * v ∧
          (star v * f * v) * e = star v * f * v)

/-- Average over finite-dimensional subalgebras that commute with the given algebra. -/
def H3 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : StarSubalgebra ℂ (E →L[ℂ] E)) (C : ℕ → StarSubalgebra ℂ (E →L[ℂ] E))
    (G : E →L[ℂ] E) (δ : ℝ), 0 ≤ δ →
    Monotone C → (∀ j, FiniteDimensional ℂ (C j)) →
    (∀ j, (C j : Set (E →L[ℂ] E)) ⊆ Set.centralizer (U : Set (E →L[ℂ] E))) →
    G ∈ Set.centralizer (U : Set (E →L[ℂ] E)) →
    (∀ j, ∀ x ∈ C j, ‖G * x - x * G‖ ≤ δ * ‖x‖) →
    ∃ S : E →L[ℂ] E, S ∈ Set.centralizer (U : Set (E →L[ℂ] E)) ∧
      (∀ j, S ∈ Set.centralizer (C j : Set (E →L[ℂ] E))) ∧ ‖G - S‖ ≤ δ

section Estimates

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma norm_comm_le (a x : E →L[ℂ] E) :
    ‖a * x - x * a‖ ≤ 2 * ‖a‖ * ‖x‖ := by
  calc
    _ ≤ ‖a * x‖ + ‖x * a‖ := norm_sub_le _ _
    _ ≤ ‖a‖ * ‖x‖ + ‖x‖ * ‖a‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

private lemma norm_comm_change (a b x : E →L[ℂ] E) :
    ‖a * x - x * a‖ ≤ ‖b * x - x * b‖ + 2 * ‖a - b‖ * ‖x‖ := by
  have h : a * x - x * a = (b * x - x * b) + ((a - b) * x - x * (a - b)) := by
    noncomm_ring
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_comm_le (a - b) x))

private lemma corner_transport (S v x : E →L[ℂ] E)
    (hv : v ∈ unitary (E →L[ℂ] E)) (hc : S * v = v * S)
    (hcs : S * star v = star v * S) :
    ‖S * (star v * x * v) - (star v * x * v) * S‖ = ‖S * x - x * S‖ := by
  have heq : S * (star v * x * v) - (star v * x * v) * S =
      star v * (S * x - x * S) * v := by
    have hleft : S * (star v * x * v) = star v * (S * x) * v := by
      calc
        _ = (S * star v) * x * v := by simp only [mul_assoc]
        _ = _ := by rw [hcs, mul_assoc (star v) S x]
    have hright : (star v * x * v) * S = star v * (x * S) * v := by
      calc
        _ = (star v * x) * (v * S) := mul_assoc _ _ _
        _ = _ := by rw [← hc]; simp only [mul_assoc]
    rw [hleft, hright, mul_sub, sub_mul]
  rw [heq, CStarRing.norm_mul_mem_unitary _ hv,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hv)]

private lemma inner_comm_change (a b s : E →L[ℂ] E) (ξ η : E) (δ : ℝ)
    (hab : ‖a - b‖ ≤ δ) (hs : ‖s‖ ≤ 1) :
    ‖⟪(a * s - s * a) ξ, η⟫_ℂ‖ ≤
      ‖⟪(b * s - s * b) ξ, η⟫_ℂ‖ + 2 * δ * ‖ξ‖ * ‖η‖ := by
  have hδ : 0 ≤ δ := (norm_nonneg (a - b)).trans hab
  have hnorm : ‖(a - b) * s - s * (a - b)‖ ≤ 2 * δ := by
    calc
      _ ≤ 2 * ‖a - b‖ * ‖s‖ := norm_comm_le _ _
      _ ≤ 2 * δ * 1 := by gcongr
      _ = _ := mul_one _
  have heq : a * s - s * a = (b * s - s * b) + ((a - b) * s - s * (a - b)) := by
    noncomm_ring
  rw [heq, add_apply, inner_add_left]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ‖((a - b) * s - s * (a - b)) ξ‖ * ‖η‖ := norm_inner_le_norm _ _
    _ ≤ (‖(a - b) * s - s * (a - b)‖ * ‖ξ‖) * ‖η‖ := by
      exact mul_le_mul_of_nonneg_right (((a - b) * s - s * (a - b)).le_opNorm ξ) (norm_nonneg η)
    _ ≤ _ := by gcongr

end Estimates

theorem main : H1 → H2 → H3 → OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro h1 h2 h3
  intro K _ _ _ _ _ M hM hfac hdif hfin T δ hδ hT n X B Q hX hB hQ w z ε hε
  obtain ⟨E, i1, i2, i3, i4, P, U, Ω, ξ, η, m, G, e, s, hmodel, he,
    hGU, hGe, hGrel, hsP, hss, hs2, hs0, hξ, hη, htest⟩ :=
    h1 K M hM hfac hdif hfin T δ hδ hT n X B Q hX hB hQ w z ε hε
  obtain ⟨R, F, C, hRP, hFmono, hFsize, hFgen, hRirr,
    hCmono, hCfd, hCP, hCU, hgen, hcompare⟩ := h2 E P U Ω m e hmodel he
  obtain ⟨S, hSU, hSC, hGS⟩ := h3 E U C G δ hδ hCmono hCfd hCU
    (fun x hx => (hGU x hx).symm) (fun j x hx => hGrel x (hCP j hx) (hCU j hx))
  have hSR := hgen S hSU hSC
  have hSG : ‖S - G‖ ≤ δ := by simpa only [norm_sub_rev] using hGS
  have hcorner : ∀ f ∈ R, IsStarProjection f → (⟪f Ω, Ω⟫_ℂ).re ≤ 1 / (m : ℝ) →
      ∀ x ∈ P, f * x = x → x * f = x → ‖S * x - x * S‖ ≤ 3 * δ * ‖x‖ := by
    intro f hf hfp htr x hx hfx hxf
    obtain ⟨v, hv, hv1, hv2, hel, her⟩ := hcompare f hf hfp htr
    have hvU : v ∈ unitary (E →L[ℂ] E) := Unitary.mem_iff.mpr ⟨hv1, hv2⟩
    have hsvU : star v ∈ unitary (E →L[ℂ] E) := Unitary.star_mem hvU
    let y := star v * x * v
    have hvP : v ∈ P := hRP hv
    have hyP : y ∈ P := P.mul_mem (P.mul_mem (P.star_mem' hvP) hx) hvP
    have hfac' : (star v * f * v) * y = y := by
      calc
        _ = star v * f * (v * star v) * x * v := by simp only [y, mul_assoc]
        _ = _ := by rw [hv2, mul_one, mul_assoc (star v) f x, hfx]
    have hfac'' : y * (star v * f * v) = y := by
      calc
        _ = star v * x * (v * star v) * f * v := by simp only [y, mul_assoc]
        _ = _ := by rw [hv2, mul_one, mul_assoc (star v) x f, hxf]
    have hey : e * y = y := calc
      _ = e * ((star v * f * v) * y) := congrArg (e * ·) hfac'.symm
      _ = _ := by rw [← mul_assoc, hel, hfac']
    have hye : y * e = y := calc
      _ = (y * (star v * f * v)) * e := congrArg (· * e) hfac''.symm
      _ = _ := by rw [mul_assoc, her, hfac'']
    have hyn : ‖y‖ = ‖x‖ := by
      dsimp only [y]
      rw [CStarRing.norm_mul_mem_unitary _ hvU, CStarRing.norm_mem_unitary_mul _ hsvU]
    have hcomm : ‖S * y - y * S‖ = ‖S * x - x * S‖ :=
      corner_transport S v x hvU (hSR v hv).symm (hSR (star v) (star_mem hv)).symm
    rw [← hcomm, ← hyn]
    calc
      _ ≤ ‖G * y - y * G‖ + 2 * ‖S - G‖ * ‖y‖ := norm_comm_change _ _ _
      _ ≤ δ * ‖y‖ + 2 * δ * ‖y‖ := by gcongr; exact hGe y hyP hey hye
      _ = _ := by ring
  obtain ⟨hΩ, htrace, hcyc, hP, _, _, _⟩ := hmodel
  have hsU : s ∈ unitary (E →L[ℂ] E) := by
    rw [Unitary.mem_iff, hss]
    exact ⟨hs2, hs2⟩
  have hsn : ‖s‖ ≤ 1 := calc
    _ = ‖s * (1 : E →L[ℂ] E)‖ := by rw [mul_one]
    _ = ‖(1 : E →L[ℂ] E)‖ := CStarRing.norm_mem_unitary_mul _ hsU
    _ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
  refine ⟨E, i1, i2, i3, i4, P, R, F, Ω, ξ, η, m, S, s,
    hΩ, htrace, hcyc, hP, hRP, hFmono, hFsize, hFgen, hRirr,
    fun x hx => (hSR x hx).symm, he.2.1, hcorner,
    hsP, hss, hs2, hs0, hξ, hη, ?_⟩
  calc
    _ ≤ ‖⟪(G * s - s * G) ξ, η⟫_ℂ‖ + ε := htest
    _ ≤ (‖⟪(S * s - s * S) ξ, η⟫_ℂ‖ + 2 * δ * ‖ξ‖ * ‖η‖) + ε :=
      add_le_add (inner_comm_change G S s ξ η δ hGS hsn) le_rfl
    _ ≤ _ := by gcongr

end OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1
