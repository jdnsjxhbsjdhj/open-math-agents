import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1_H2_R3
import Mathlib

-- Proof of Erdos101.erdos_101.R9.H2.R1.H2.R3.H1
-- Credit: @joffewilliam

/-!
# Proof of Projective Hyperplane Avoidance and SL(3, R) Affine Chart Dehomogenization

Original proof of `OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R3.H1`:

1. **Moment-curve hyperplane avoidance**: For every nonzero vector `v ∈ V ⊆ ℝ³ \ {0}`, the
   quadratic function `t ↦ v 0 + t * v 1 + t ^ 2 * v 2` vanishes on at most two real values of `t`.
   Taking the finite union of these root sets across `v ∈ V`, we choose `t ∈ ℝ` outside that union
   so that `d(v) := v 0 + t * v 1 + t ^ 2 * v 2 ≠ 0` for every `v ∈ V`.
2. **Explicit `SL(3, ℝ)` upper-triangular chart**: Define
   - `φ(v) := ![(v 1 + 2 * t * v 2) / d(v), v 2 / d(v)]`, and
   - `ψ(w) := ![-t * w 0 + w 1, t ^ 2 * w 0 - 2 * t * w 1 + w 2, w 0]`.
   Using the exact inverse matrix `M⁻¹ = ![![1, -t, t^2], ![0, 1, -2*t], ![0, 0, 1]]`, we prove:
   - exact recovery `v / d(v) = ![1 - t * φ(v) 0 + t^2 * φ(v) 1, φ(v) 0 - 2 * t * φ(v) 1, φ(v) 1]`,
     which immediately implies injectivity of `φ` on pairwise linearly independent `V`;
   - linear invertibility and hence injectivity of `ψ` on all of `Fin 3 → ℝ`;
   - exact algebraic incidence identity `ψ(w) 0 * φ(v) 0 + ψ(w) 1 * φ(v) 1 + ψ(w) 2 = (w · v) / d(v)`;
   - nontriviality `(ψ w) 0 ≠ 0 ∨ (ψ w) 1 ≠ 0` for every `w ∈ W'` (since `w` vanishes on a point of `V`
     whereas `d` never vanishes on `V`);
   - five-freeness of `V.image φ` for every nontrivial affine line `L` via pullback `w = ψ⁻¹(L) ≠ 0`.
-/

namespace OMA.Proof_Erdos101_R9_H2_R1_H2_R3_H1

open Finset
open scoped Classical

noncomputable def quadRoots (v : Fin 3 → ℝ) : Finset ℝ :=
  if v 2 = 0 then
    if v 1 = 0 then ∅ else {-v 0 / v 1}
  else
    let s := Real.sqrt (v 1 ^ 2 - 4 * v 2 * v 0)
    {(-v 1 + s) / (2 * v 2), (-v 1 - s) / (2 * v 2)}

lemma mem_quadRoots_of_eval_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) {t : ℝ}
    (heval : v 0 + t * v 1 + t ^ 2 * v 2 = 0) :
    t ∈ quadRoots v := by
  unfold quadRoots
  by_cases h2 : v 2 = 0
  · rw [if_pos h2]
    by_cases h1 : v 1 = 0
    · exfalso
      have h0 : v 0 = 0 := by rw [h1, h2] at heval; linarith
      apply hv
      funext i
      fin_cases i <;> assumption
    · rw [if_neg h1, Finset.mem_singleton]
      rw [h2] at heval
      have : t * v 1 = -v 0 := by linarith
      field_simp [h1]
      linarith
  · rw [if_neg h2, Finset.mem_insert, Finset.mem_singleton]
    have hdisc : (2 * v 2 * t + v 1) ^ 2 = v 1 ^ 2 - 4 * v 2 * v 0 := by
      linear_combination 4 * v 2 * heval
    have hnn : 0 ≤ v 1 ^ 2 - 4 * v 2 * v 0 := by
      rw [← hdisc]
      exact sq_nonneg _
    set s := Real.sqrt (v 1 ^ 2 - 4 * v 2 * v 0)
    have hsq : (2 * v 2 * t + v 1) ^ 2 = s ^ 2 := by
      rw [hdisc, Real.sq_sqrt hnn]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · left
      field_simp [h2]
      linarith
    · right
      field_simp [h2]
      linarith

lemma exists_avoiding_moment_param (V : Finset (Fin 3 → ℝ)) (hVne0 : ∀ v ∈ V, v ≠ 0) :
    ∃ t : ℝ, ∀ v ∈ V, v 0 + t * v 1 + t ^ 2 * v 2 ≠ 0 := by
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (V.biUnion quadRoots)
  refine ⟨t, fun v hv h0 => ht (Finset.mem_biUnion.mpr ⟨v, hv, mem_quadRoots_of_eval_zero (hVne0 v hv) h0⟩)⟩

lemma chart_incidence_identity (t : ℝ) (w v : Fin 3 → ℝ)
    (hd : v 0 + t * v 1 + t ^ 2 * v 2 ≠ 0) :
    let d := v 0 + t * v 1 + t ^ 2 * v 2
    let φv : Fin 2 → ℝ := ![(v 1 + 2 * t * v 2) / d, v 2 / d]
    let ψw : Fin 3 → ℝ := ![-t * w 0 + w 1, t ^ 2 * w 0 - 2 * t * w 1 + w 2, w 0]
    ψw 0 * φv 0 + ψw 1 * φv 1 + ψw 2 = (w 0 * v 0 + w 1 * v 1 + w 2 * v 2) / d := by
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hd]
  ring

end OMA.Proof_Erdos101_R9_H2_R1_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R3.H1 := by
  intro V hVne0 hVindep h5 Vp hVpSub _ W' hW' _
  obtain ⟨t, ht⟩ := OMA.Proof_Erdos101_R9_H2_R1_H2_R3_H1.exists_avoiding_moment_param V hVne0
  let d (v : Fin 3 → ℝ) := v 0 + t * v 1 + t ^ 2 * v 2
  let φ (v : Fin 3 → ℝ) := ![(v 1 + 2 * t * v 2) / d v, v 2 / d v]
  let ψ (w : Fin 3 → ℝ) := ![-t * w 0 + w 1, t ^ 2 * w 0 - 2 * t * w 1 + w 2, w 0]
  have hid (w : Fin 3 → ℝ) (v) (hv : v ∈ V) :
      ψ w 0 * φ v 0 + ψ w 1 * φ v 1 + ψ w 2 =
        (w 0 * v 0 + w 1 * v 1 + w 2 * v 2) / d v :=
    OMA.Proof_Erdos101_R9_H2_R1_H2_R3_H1.chart_incidence_identity t w v (ht v hv)
  have hinc (w : Fin 3 → ℝ) (v) (hv : v ∈ V) :
      ψ w 0 * φ v 0 + ψ w 1 * φ v 1 + ψ w 2 = 0 ↔
        w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 := by
    rw [hid w v hv, div_eq_zero_iff]
    simp [d, ht v hv]
  have hφinj : Set.InjOn φ (V : Set (Fin 3 → ℝ)) := by
    intro u hu v hv heq
    by_contra hne
    apply hVindep u hu v hv hne (d u / d v)
    have hdu : d u ≠ 0 := ht u hu
    have hdv : d v ≠ 0 := ht v hv
    have h (w : Fin 3 → ℝ) :
        (w 0 * u 0 + w 1 * u 1 + w 2 * u 2) / d u =
        (w 0 * v 0 + w 1 * v 1 + w 2 * v 2) / d v := by
      rw [← hid w u hu, ← hid w v hv, heq]
    funext i
    have hi := h (Pi.single i 1)
    simp only [Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [Pi.single_apply] at hi ⊢ <;>
      field_simp [hdu, hdv] at hi ⊢ <;> linarith
  have hψinj : Function.Injective ψ := by
    intro u v heq
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    have e0 : u 0 = v 0 := congrFun heq 2
    simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one, e0] at h0 h1
    have e1 : u 1 = v 1 := add_left_cancel h0
    rw [e1] at h1
    have e2 : u 2 = v 2 := add_left_cancel h1
    funext i
    fin_cases i <;> assumption
  have hzero : ψ 0 = 0 := by
    funext i
    fin_cases i <;> simp [ψ]
  refine ⟨φ, ψ, hφinj, hψinj.injOn, ?_, ?_, fun w _ => hinc w⟩
  · intro L hL
    let w : Fin 3 → ℝ := ![L 2, L 0 + t * L 2, L 1 + 2 * t * L 0 + t ^ 2 * L 2]
    have hψw : ψ w = L := by
      funext i
      fin_cases i <;> simp [ψ, w] <;> ring
    have hwne : w ≠ 0 := by
      intro hw
      rw [← hψw, hw, hzero] at hL
      simp at hL
    rw [← hψw]
    refine le_trans ?_ (h5 w hwne)
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := φ))
    intro p hp
    obtain ⟨hp, hline⟩ := Finset.mem_filter.mp hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
      ⟨hv, (hinc w v hv).mp hline⟩, rfl⟩
  · intro w hw
    by_contra hboth
    push Not at hboth
    obtain ⟨h0, h1⟩ := hboth
    obtain ⟨v, hv, hwv⟩ := (hW' w hw).2.2 0
    have h2 := (hinc w v (hVpSub 0 hv)).mpr hwv
    simp only [h0, h1, zero_mul, zero_add] at h2
    apply (hW' w hw).1
    apply hψinj
    rw [hzero]
    funext i
    fin_cases i <;> assumption
