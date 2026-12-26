import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3

open Finset Real
open scoped Classical

private abbrev Mat (s b : ℕ) := Matrix (Fin (s + 1) × Fin b) (Fin (s + 1) × Fin b) ℝ

private def IsU (s b : ℕ) (A : Mat s b) : Prop :=
  (∀ i j p q, j < i → A (i, p) (j, q) = 0) ∧
  (∀ i p q, A (i, p) (i, q) = if p = q then 1 else 0)

private def CMat (s b : ℕ) (t : Fin b → Fin b → ℝ) : Mat s b :=
  fun u v => (if u = v then (1 : ℝ) else 0) +
    (if u.1.val = 0 ∧ v.1.val = s then t u.2 v.2 else 0)

private theorem cMat_isU {s b : ℕ} (hs : 1 ≤ s) (t : Fin b → Fin b → ℝ) :
    IsU s b (CMat s b t) := by
  refine ⟨?_, ?_⟩
  · intro i j p q hji
    have hne : (i, p) ≠ (j, q) := fun h => ne_of_gt hji (congrArg Prod.fst h)
    have hnot : ¬(i.val = 0 ∧ j.val = s) := by have : j.val < i.val := hji; omega
    dsimp only [CMat]
    rw [if_neg hne, if_neg hnot, add_zero]
  · intro i p q
    have hnot : ¬(i.val = 0 ∧ i.val = s) := by omega
    dsimp only [CMat]
    rw [if_neg hnot, add_zero]
    simp

private theorem cMat_mul_eq_add {s b : ℕ} (hs : 1 ≤ s) (t : Fin b → Fin b → ℝ)
    {X : Mat s b} (hX : IsU s b X) :
    CMat s b t * X = fun u v => X u v + (if u.1.val = 0 ∧ v.1.val = s then t u.2 v.2 else 0) := by
  ext ⟨i, p⟩ ⟨j, q⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have h1 : ∀ k : Fin (s + 1), ∀ r : Fin b,
      CMat s b t (i, p) (k, r) * X (k, r) (j, q) =
      (if (i, p) = (k, r) then X (k, r) (j, q) else 0) +
      (if i.val = 0 ∧ k.val = s then t p r * X (k, r) (j, q) else 0) := by
    intro k r
    dsimp only [CMat]
    split_ifs <;> ring
  simp_rw [h1, Finset.sum_add_distrib]
  have hfirst : ∑ k : Fin (s + 1), ∑ r : Fin b, (if (i, p) = (k, r) then X (k, r) (j, q) else 0) =
      X (i, p) (j, q) := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single p]
      · simp
      · intro r _ hrp; simp [Ne.symm hrp]
      · simp
    · intro k _ hki
      apply Finset.sum_eq_zero
      intro r _
      have : (i, p) ≠ (k, r) := fun h => hki (congrArg Prod.fst h).symm
      simp [this]
    · simp
  let is_fin : Fin (s + 1) := ⟨s, by omega⟩
  have hsecond : ∑ k : Fin (s + 1), ∑ r : Fin b,
      (if i.val = 0 ∧ k.val = s then t p r * X (k, r) (j, q) else 0) =
      if i.val = 0 ∧ j.val = s then t p q else 0 := by
    rw [Finset.sum_eq_single is_fin]
    · by_cases hi : i.val = 0
      · by_cases hj : j.val = s
        · have hjeq : j = is_fin := Fin.ext hj
          subst hjeq
          simp only [hi, is_fin, and_self, ↓reduceIte]
          calc ∑ r : Fin b, t p r * X (⟨s, by omega⟩, r) (⟨s, by omega⟩, q)
              = ∑ r : Fin b, t p r * (if r = q then (1 : ℝ) else 0) := by
                  refine Finset.sum_congr rfl fun r _ => by rw [hX.2]
            _ = ∑ r : Fin b, if r = q then t p r else 0 := by
                  refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
            _ = t p q := by simp
        · simp only [hi, hj, and_false, ↓reduceIte, is_fin, and_self]
          apply Finset.sum_eq_zero
          intro r _
          have hlt : j < ⟨s, by omega⟩ := by change j.val < s; omega
          rw [hX.1 _ j r q hlt, mul_zero]
      · simp [hi]
    · intro k _ hks
      apply Finset.sum_eq_zero
      intro r _
      have : k.val ≠ s := fun h => hks (Fin.ext h)
      simp [this]
    · simp
  rw [hfirst, hsecond]

private theorem mul_cMat_eq_add {s b : ℕ} (hs : 1 ≤ s) (t : Fin b → Fin b → ℝ)
    {X : Mat s b} (hX : IsU s b X) :
    X * CMat s b t = fun u v => X u v + (if u.1.val = 0 ∧ v.1.val = s then t u.2 v.2 else 0) := by
  ext ⟨i, p⟩ ⟨j, q⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have h1 : ∀ k : Fin (s + 1), ∀ r : Fin b,
      X (i, p) (k, r) * CMat s b t (k, r) (j, q) =
      (if (k, r) = (j, q) then X (i, p) (k, r) else 0) +
      (if k.val = 0 ∧ j.val = s then X (i, p) (k, r) * t r q else 0) := by
    intro k r
    dsimp only [CMat]
    split_ifs <;> ring
  simp_rw [h1, Finset.sum_add_distrib]
  have hfirst : ∑ k : Fin (s + 1), ∑ r : Fin b, (if (k, r) = (j, q) then X (i, p) (k, r) else 0) =
      X (i, p) (j, q) := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro r _ hrq; simp [hrq]
      · simp
    · intro k _ hkj
      apply Finset.sum_eq_zero
      intro r _
      have : (k, r) ≠ (j, q) := fun h => hkj (congrArg Prod.fst h)
      simp [this]
    · simp
  let i0_fin : Fin (s + 1) := ⟨0, by omega⟩
  have hsecond : ∑ k : Fin (s + 1), ∑ r : Fin b,
      (if k.val = 0 ∧ j.val = s then X (i, p) (k, r) * t r q else 0) =
      if i.val = 0 ∧ j.val = s then t p q else 0 := by
    rw [Finset.sum_eq_single i0_fin]
    · by_cases hj : j.val = s
      · by_cases hi : i.val = 0
        · have hieq : i = i0_fin := Fin.ext hi
          subst hieq
          simp only [hj, i0_fin, and_self, ↓reduceIte]
          calc ∑ r : Fin b, X (⟨0, by omega⟩, p) (⟨0, by omega⟩, r) * t r q
              = ∑ r : Fin b, (if p = r then (1 : ℝ) else 0) * t r q := by
                  refine Finset.sum_congr rfl fun r _ => by rw [hX.2]
            _ = ∑ r : Fin b, if r = p then t r q else 0 := by
                  refine Finset.sum_congr rfl fun r _ => by
                    by_cases h : r = p
                    · subst h; simp
                    · have h' : p ≠ r := Ne.symm h; simp [h, h']
            _ = t p q := by simp
        · simp only [hi, hj, false_and, ↓reduceIte, i0_fin, and_self]
          apply Finset.sum_eq_zero
          intro r _
          have hlt : ⟨0, by omega⟩ < i := by change 0 < i.val; omega
          rw [hX.1 i _ p r hlt, zero_mul]
      · simp [hj]
    · intro k _ hk0
      apply Finset.sum_eq_zero
      intro r _
      have : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
      simp [this]
    · simp
  rw [hfirst, hsecond]

private theorem cMat_comm {s b : ℕ} (hs : 1 ≤ s) (t : Fin b → Fin b → ℝ)
    {X : Mat s b} (hX : IsU s b X) :
    CMat s b t * X = X * CMat s b t := by
  rw [cMat_mul_eq_add hs t hX, mul_cMat_eq_add hs t hX]

private theorem cMat_mul_cMat {s b : ℕ} (hs : 1 ≤ s) (t1 t2 : Fin b → Fin b → ℝ) :
    CMat s b t1 * CMat s b t2 = CMat s b (fun p q => t1 p q + t2 p q) := by
  rw [cMat_mul_eq_add hs t1 (cMat_isU hs t2)]
  ext ⟨i, p⟩ ⟨j, q⟩
  dsimp only [CMat]
  split_ifs <;> ring

private theorem cMat_sub_one_le {s b : ℕ} (t : Fin b → Fin b → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (ht : ∀ p q, |t p q| ≤ d) :
    ∀ u v, |(CMat s b t - 1) u v| ≤ d := by
  intro u v
  rw [Matrix.sub_apply]
  dsimp only [CMat]
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.one_apply_eq, ↓reduceIte, add_sub_cancel_left]
    split_ifs
    · exact ht u.2 u.2
    · simpa using hd
  · simp only [Matrix.one_apply_ne huv, if_neg huv, zero_add, sub_zero]
    split_ifs
    · simpa using ht u.2 v.2
    · simpa using hd

-- Recursive torus integral over [0, 1]^m
private noncomputable def torusInt : ∀ m : ℕ, ((Fin m → ℝ) → ℂ) → ℂ
  | 0, f => f Fin.elim0
  | m + 1, f => ∫ t in (0 : ℝ)..1, torusInt m (fun v => f (Fin.cons t v))

private theorem torusInt_continuous {m : ℕ} {α : Type*} [TopologicalSpace α]
    {f : α → (Fin m → ℝ) → ℂ} (hf : Continuous (fun p : α × (Fin m → ℝ) => f p.1 p.2)) :
    Continuous (fun a => torusInt m (f a)) := by
  induction m generalizing α with
  | zero =>
    dsimp [torusInt]
    exact hf.comp (continuous_id.prodMk continuous_const)
  | succ m ih =>
    dsimp [torusInt]
    have hg : Continuous (fun p : (α × ℝ) × (Fin m → ℝ) => f p.1.1 (Fin.cons p.1.2 p.2)) := by
      refine hf.comp (Continuous.prodMk (continuous_fst.comp continuous_fst) ?_)
      exact continuous_pi fun i => by
        refine Fin.cases ?_ ?_ i
        · exact continuous_snd.comp continuous_fst
        · intro j; exact (continuous_apply j).comp continuous_snd
    have hinner : Continuous (fun p : α × ℝ => torusInt m (fun v => f p.1 (Fin.cons p.2 v))) :=
      ih hg
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hinner 0 1

private theorem torusInt_add {m : ℕ} {f g : (Fin m → ℝ) → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    torusInt m (fun v => f v + g v) = torusInt m f + torusInt m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [torusInt]
    have hf_cons : Continuous (fun p : ℝ × (Fin m → ℝ) => f (Fin.cons p.1 p.2)) :=
      hf.comp (continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i)
    have hg_cons : Continuous (fun p : ℝ × (Fin m → ℝ) => g (Fin.cons p.1 p.2)) :=
      hg.comp (continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i)
    have hpt : ∀ t : ℝ, torusInt m (fun v => f (Fin.cons t v) + g (Fin.cons t v)) =
        torusInt m (fun v => f (Fin.cons t v)) + torusInt m (fun v => g (Fin.cons t v)) := by
      intro t
      exact ih (hf_cons.comp (continuous_const.prodMk continuous_id))
        (hg_cons.comp (continuous_const.prodMk continuous_id))
    simp_rw [hpt]
    exact intervalIntegral.integral_add
      ((torusInt_continuous hf_cons).intervalIntegrable 0 1)
      ((torusInt_continuous hg_cons).intervalIntegrable 0 1)

private theorem torusInt_const_mul {m : ℕ} (c : ℂ) {f : (Fin m → ℝ) → ℂ} :
    torusInt m (fun v => c * f v) = c * torusInt m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [torusInt]
    simp_rw [ih]
    exact intervalIntegral.integral_const_mul c _

private theorem torusInt_sum {m : ℕ} {ι : Type*} (s : Finset ι) {f : ι → (Fin m → ℝ) → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    torusInt m (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, torusInt m (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    clear hf f
    induction m with
    | zero => rfl
    | succ m ih =>
      dsimp [torusInt]
      simp [ih]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hfa : Continuous (f a) := hf a (mem_insert_self a s)
    have hfs : Continuous (fun v => ∑ i ∈ s, f i v) :=
      continuous_finset_sum s fun i hi => hf i (mem_insert_of_mem hi)
    have hrew : (fun v => ∑ i ∈ insert a s, f i v) = fun v => f a v + ∑ i ∈ s, f i v := by
      ext v; exact Finset.sum_insert ha
    rw [hrew, torusInt_add hfa hfs, ih (fun i hi => hf i (mem_insert_of_mem hi))]

private theorem torusInt_norm_le {m : ℕ} {f : (Fin m → ℝ) → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ v, ‖f v‖ ≤ B) :
    ‖torusInt m f‖ ≤ B := by
  induction m with
  | zero => exact hf Fin.elim0
  | succ m ih =>
    dsimp [torusInt]
    have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖torusInt m (fun v => f (Fin.cons t v))‖ ≤ B :=
      fun t _ => ih (fun v => hf (Fin.cons t v))
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    simpa [abs_of_nonneg zero_le_one] using h

private theorem torusInt_prod {m : ℕ} (k : Fin m → ℝ → ℂ) :
    torusInt m (fun v => ∏ i : Fin m, k i (v i)) =
      ∏ i : Fin m, ∫ t in (0 : ℝ)..1, k i t := by
  induction m with
  | zero => simp [torusInt]
  | succ m ih =>
    dsimp [torusInt]
    have hsplit : ∀ t : ℝ,
        torusInt m (fun v => ∏ i : Fin (m + 1), k i (Fin.cons (α := fun _ => ℝ) t v i)) =
        k 0 t * ∏ j : Fin m, ∫ u in (0 : ℝ)..1, k j.succ u := by
      intro t
      have hprod : (fun v : Fin m → ℝ => ∏ i : Fin (m + 1), k i (Fin.cons (α := fun _ => ℝ) t v i)) =
          fun v => k 0 t * ∏ j : Fin m, k j.succ (v j) := by
        ext v; rw [Fin.prod_univ_succ]; rfl
      rw [hprod, torusInt_const_mul, ih (fun j => k j.succ)]
    simp_rw [hsplit]
    rw [intervalIntegral.integral_mul_const, Fin.prod_univ_succ]

private theorem torusInt_shift {m : ℕ} {f : (Fin m → ℝ) → ℂ} (hf : Continuous f)
    (hper : ∀ (i : Fin m) (v : Fin m → ℝ), f (Function.update v i (v i + 1)) = f v) :
    ∀ u : Fin m → ℝ, torusInt m (fun v => f (v + u)) = torusInt m f := by
  induction m with
  | zero =>
    intro u
    dsimp [torusInt]
    congr 1; ext i; exact Fin.elim0 i
  | succ m ih =>
    intro u
    dsimp [torusInt]
    have hstep1 : ∀ t : ℝ,
        torusInt m (fun v => f (Fin.cons t v + u)) =
        torusInt m (fun v => f (Fin.cons (t + u 0) v)) := by
      intro t
      let f_t : (Fin m → ℝ) → ℂ := fun v => f (Fin.cons (t + u 0) v)
      have hft_cont : Continuous f_t :=
        hf.comp (continuous_pi fun i => Fin.cases continuous_const (fun j => continuous_apply j) i)
      have hft_per : ∀ (j : Fin m) (v : Fin m → ℝ), f_t (Function.update v j (v j + 1)) = f_t v := by
        intro j v
        dsimp [f_t]
        have hupd : Fin.cons (α := fun _ => ℝ) (t + u 0) (Function.update v j (v j + 1)) =
            Function.update (Fin.cons (α := fun _ => ℝ) (t + u 0) v) j.succ
              ((Fin.cons (α := fun _ => ℝ) (t + u 0) v) j.succ + 1) := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
          · intro k
            by_cases hkj : k = j
            · subst hkj; simp
            · simp [hkj, Fin.succ_inj]
        rw [hupd, hper j.succ]
      have hcons_add : (fun v : Fin m → ℝ => f (Fin.cons t v + u)) =
          fun v => f_t (v + fun j => u j.succ) := by
        ext v
        dsimp [f_t]
        congr 1; ext i
        refine Fin.cases ?_ ?_ i <;> simp
      rw [hcons_add]
      exact ih hft_cont hft_per (fun j => u j.succ)
    simp_rw [hstep1]
    let G : ℝ → ℂ := fun t => torusInt m (fun v => f (Fin.cons t v))
    have hG_per : Function.Periodic G 1 := by
      intro t
      dsimp [G]
      congr 1; ext v
      have hupd : Fin.cons (α := fun _ => ℝ) (t + 1) v =
          Function.update (Fin.cons (α := fun _ => ℝ) t v) 0
            ((Fin.cons (α := fun _ => ℝ) t v) 0 + 1) := by
        ext i; refine Fin.cases (by simp) (fun k => by simp [Fin.succ_ne_zero]) i
      rw [hupd, hper 0]
    have hG_int : IntervalIntegrable G MeasureTheory.volume 0 1 := by
      have hf_cons : Continuous (fun p : ℝ × (Fin m → ℝ) => f (Fin.cons p.1 p.2)) :=
        hf.comp (continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i)
      exact (torusInt_continuous hf_cons).intervalIntegrable 0 1
    have hshift := hG_per.intervalIntegral_add_eq (u 0) 0
    have hcomp : ∫ t in (0 : ℝ)..1, G (t + u 0) = ∫ t in (0 + u 0)..(1 + u 0), G t :=
      intervalIntegral.integral_comp_add_right G (u 0)
    rw [show (fun t => torusInt m (fun v => f (Fin.cons (t + u 0) v))) = fun t => G (t + u 0) from rfl]
    rw [hcomp]
    simpa [add_comm] using hshift

-- 1D Fejer kernel
private noncomputable def fejer1C (R : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Ioo (-(R : ℤ)) (R : ℤ),
    ((1 - |(k : ℝ)| / (R : ℝ) : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I)

private theorem fejer1C_eq_norm_sq {R : ℕ} (hR : 1 ≤ R) (t : ℝ) :
    fejer1C R t =
      (((1 / (R : ℝ)) *
        ‖∑ j ∈ range R, Complex.exp (((2 * Real.pi * (j : ℝ) * t : ℝ) : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
  let z : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
  let S : ℂ := ∑ j ∈ range R, Complex.exp (((2 * Real.pi * (j : ℝ) * t : ℝ) : ℂ) * Complex.I)
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hnorm : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * starRingEnd ℂ S := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hprod : S * starRingEnd ℂ S =
      ∑ p ∈ range R ×ˢ range R,
        Complex.exp (((2 * Real.pi * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
    dsimp [S]
    rw [map_sum, Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl fun j1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j2 _ => ?_
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hfiber :
      ∑ p ∈ range R ×ˢ range R,
        Complex.exp (((2 * Real.pi * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I) =
      ∑ k ∈ Ioo (-(R : ℤ)) (R : ℤ),
        (((R : ℝ) - |(k : ℝ)| : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
      (t := Ioo (-(R : ℤ)) (R : ℤ))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [mem_Ioo] at hk
      have hconst :
          ∑ p ∈ (range R ×ˢ range R).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k),
            Complex.exp (((2 * Real.pi * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I) =
          (((range R ×ˢ range R).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k)).card : ℂ) *
            Complex.exp (((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
        rw [Finset.sum_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2])]
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      congr 1
      have hcard : ((range R ×ˢ range R).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k)).card =
          R - k.natAbs := by
        by_cases hk0 : 0 ≤ k
        · let d : ℕ := k.toNat
          have hkd : k = (d : ℤ) := (Int.toNat_of_nonneg hk0).symm
          have hka : k.natAbs = d := by omega
          rw [hka]
          have heq : (range R ×ˢ range R).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k) =
              (range (R - d)).image (fun j => (j + d, j)) := by
            ext ⟨a, b⟩
            simp only [mem_filter, mem_product, mem_range, mem_image]
            constructor
            · rintro ⟨⟨ha, hb⟩, hab⟩
              exact ⟨b, by omega, Prod.ext (by omega) rfl⟩
            · rintro ⟨j, hj, hjeq⟩
              obtain ⟨h1, h2⟩ := Prod.mk.inj hjeq
              refine ⟨⟨by omega, by omega⟩, by omega⟩
          rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
        · let d : ℕ := (-k).toNat
          have hkd : -k = (d : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
          have hka : k.natAbs = d := by omega
          rw [hka]
          have heq : (range R ×ˢ range R).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k) =
              (range (R - d)).image (fun j => (j, j + d)) := by
            ext ⟨a, b⟩
            simp only [mem_filter, mem_product, mem_range, mem_image]
            constructor
            · rintro ⟨⟨ha, hb⟩, hab⟩
              exact ⟨a, by omega, Prod.ext rfl (by omega)⟩
            · rintro ⟨j, hj, hjeq⟩
              obtain ⟨h1, h2⟩ := Prod.mk.inj hjeq
              refine ⟨⟨by omega, by omega⟩, by omega⟩
          rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range]
      rw [hcard]
      have hle : k.natAbs ≤ R := by omega
      have hcast : ((R - k.natAbs : ℕ) : ℝ) = (R : ℝ) - |(k : ℝ)| := by
        rw [Nat.cast_sub hle]
        have : (k.natAbs : ℝ) = |(k : ℝ)| := by
          rcases le_or_gt 0 k with hk0 | hk0
          · rw [abs_of_nonneg (by exact_mod_cast hk0)]
            have hna : ((k.natAbs : ℕ) : ℤ) = k := by omega
            rw [← Int.cast_natCast, hna]
          · rw [abs_of_neg (by exact_mod_cast hk0)]
            have hna : ((k.natAbs : ℕ) : ℤ) = -k := by omega
            rw [← Int.cast_natCast, hna, Int.cast_neg]
        rw [this]
      exact_mod_cast hcast
    · intro p hp
      rw [mem_product, mem_range, mem_range] at hp
      rw [mem_Ioo]
      omega
  rw [Complex.ofReal_mul, hnorm, hprod, hfiber, Finset.mul_sum]
  dsimp [fejer1C]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc]
  congr 1
  push_cast
  field_simp [show (R : ℂ) ≠ 0 by exact_mod_cast hRpos.ne']

private noncomputable def fejer1 (R : ℕ) (t : ℝ) : ℝ :=
  (1 / (R : ℝ)) *
    ‖∑ j ∈ range R, Complex.exp (((2 * Real.pi * (j : ℝ) * t : ℝ) : ℂ) * Complex.I)‖ ^ 2

private theorem fejer1_nonneg (R : ℕ) (t : ℝ) : 0 ≤ fejer1 R t := by
  dsimp [fejer1]; positivity

private theorem fejer1_eq_re {R : ℕ} (hR : 1 ≤ R) (t : ℝ) :
    (fejer1 R t : ℂ) = fejer1C R t :=
  (fejer1C_eq_norm_sq hR t).symm

private theorem fejer1_continuous (R : ℕ) : Continuous (fejer1 R) := by
  unfold fejer1
  refine continuous_const.mul (Continuous.pow ?_ 2)
  refine Continuous.norm (continuous_finset_sum _ fun j _ => ?_)
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_const.mul continuous_id)).mul continuous_const)

private theorem integral_exp_int (k : ℤ) :
    ∫ t in (0 : ℝ)..1, Complex.exp (((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [if_neg hk]
    let c : ℂ := ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      dsimp [c]
      apply mul_ne_zero _ Complex.I_ne_zero
      have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      exact_mod_cast mul_ne_zero hpi hk'
    have hrew : (fun t : ℝ => Complex.exp (((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I)) =
        fun t : ℝ => Complex.exp (c * (t : ℂ)) := by
      ext t; congr 1; dsimp [c]; push_cast; ring
    rw [hrew]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) (Complex.exp (c * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have h2 := h1.cexp.div_const c
      simpa [mul_div_cancel_right₀ _ hc] using h2
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ))) MeasureTheory.volume 0 1 :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have he1 : Complex.exp c = 1 := by
      rw [Complex.exp_eq_one_iff]
      refine ⟨k, ?_⟩
      dsimp [c]; push_cast; ring
    simp [he1]

private theorem fejer1_integral_one {R : ℕ} (hR : 1 ≤ R) :
    ∫ t in (0 : ℝ)..1, fejer1 R t = 1 := by
  have hC : ∫ t in (0 : ℝ)..1, (fejer1 R t : ℂ) = 1 := by
    simp_rw [fejer1_eq_re hR]
    dsimp [fejer1C]
    rw [intervalIntegral.integral_finset_sum]
    · rw [Finset.sum_eq_single (0 : ℤ)]
      · simp [integral_exp_int]
      · intro k _ hk
        rw [intervalIntegral.integral_const_mul, integral_exp_int, if_neg hk, mul_zero]
      · intro h0
        exfalso
        apply h0
        rw [mem_Ioo]
        omega
    · intro k _
      exact (continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const))).intervalIntegrable 0 1
  have hcast : ((∫ t in (0 : ℝ)..1, fejer1 R t : ℝ) : ℂ) = ∫ t in (0 : ℝ)..1, (fejer1 R t : ℂ) :=
    (intervalIntegral.integral_ofReal).symm
  have := congrArg Complex.re (hcast.trans hC)
  simpa using this

private theorem fejer1_tail_pointwise {R : ℕ} (hR : 1 ≤ R) {δ t : ℝ} (hδ : 0 < δ)
    (ht1 : δ ≤ t) (ht2 : t ≤ 1 - δ) :
    fejer1 R t ≤ 1 / (4 * (R : ℝ) * δ ^ 2) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  let z : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
  have hpow : ∀ j : ℕ,
      Complex.exp (((2 * Real.pi * (j : ℝ) * t : ℝ) : ℂ) * Complex.I) = z ^ j := by
    intro j
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hsin_ge : 2 * δ ≤ Real.sin (Real.pi * t) := by
    by_cases hhalf : t ≤ 1 / 2
    · have h0 : 0 ≤ Real.pi * t := by nlinarith [Real.pi_pos]
      have h1 : Real.pi * t ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
      have h2 := Real.mul_le_sin h0 h1
      have hrew : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp [Real.pi_ne_zero]
      linarith
    · have h0 : 0 ≤ Real.pi * (1 - t) := by nlinarith [Real.pi_pos]
      have h1 : Real.pi * (1 - t) ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
      have h2 := Real.mul_le_sin h0 h1
      have hrew : 2 / Real.pi * (Real.pi * (1 - t)) = 2 * (1 - t) := by field_simp [Real.pi_ne_zero]
      have hsin_eq : Real.sin (Real.pi * t) = Real.sin (Real.pi * (1 - t)) := by
        have : Real.pi * (1 - t) = Real.pi - Real.pi * t := by ring
        rw [this, Real.sin_pi_sub]
      rw [hsin_eq]
      linarith
  have hnorm_z_sub : 4 * δ ≤ ‖z - 1‖ := by
    have hsq : ‖z - 1‖ ^ 2 = (2 * Real.sin (Real.pi * t)) ^ 2 := by
      have h1 : ‖z - 1‖ ^ 2 = (z - 1).re ^ 2 + (z - 1).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [h1]
      dsimp [z]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      have h2 : 2 * Real.pi * t = 2 * (Real.pi * t) := by ring
      rw [h2, Real.cos_two_mul, Real.sin_two_mul]
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * t)
      nlinarith
    have hnonneg : 0 ≤ 2 * Real.sin (Real.pi * t) := by linarith
    have heq : ‖z - 1‖ = 2 * Real.sin (Real.pi * t) := by nlinarith [norm_nonneg (z - 1)]
    linarith
  have hzne : z ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hnorm_z_sub
    linarith
  have hgeom : ∑ j ∈ range R, z ^ j = (z ^ R - 1) / (z - 1) := geom_sum_eq hzne R
  have hsum_norm : ‖∑ j ∈ range R, z ^ j‖ ≤ 2 / (4 * δ) := by
    rw [hgeom, norm_div]
    have htop : ‖z ^ R - 1‖ ≤ 2 := by
      calc ‖z ^ R - 1‖ ≤ ‖z ^ R‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖z‖ ^ R + 1 := by rw [norm_pow, norm_one]
        _ = 1 ^ R + 1 := by dsimp [z]; rw [Complex.norm_exp_ofReal_mul_I]
        _ = 2 := by norm_num
    have h1 : ‖z ^ R - 1‖ / ‖z - 1‖ ≤ 2 / ‖z - 1‖ :=
      div_le_div_of_nonneg_right htop (norm_nonneg _)
    have h2 : 2 / ‖z - 1‖ ≤ 2 / (4 * δ) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hnorm_z_sub
    exact h1.trans h2
  dsimp [fejer1]
  simp_rw [hpow]
  calc (1 / (R : ℝ)) * ‖∑ j ∈ range R, z ^ j‖ ^ 2
      ≤ (1 / (R : ℝ)) * (2 / (4 * δ)) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ (norm_nonneg _) hsum_norm 2
    _ = 1 / (4 * (R : ℝ) * δ ^ 2) := by field_simp [hRpos.ne', hδ.ne']; ring

private theorem fejer_tail_integral {R : ℕ} (hR : 1 ≤ R) {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    ∫ t in δ..(1 - δ), fejer1 R t ≤ 1 / (4 * (R : ℝ) * δ ^ 2) := by
  have hle : δ ≤ 1 - δ := by linarith
  have h1 : ∫ t in δ..(1 - δ), fejer1 R t ≤ ∫ _t in δ..(1 - δ), (1 / (4 * (R : ℝ) * δ ^ 2)) := by
    apply intervalIntegral.integral_mono_on hle
      ((fejer1_continuous R).intervalIntegrable _ _)
      intervalIntegrable_const
    intro t ht
    exact fejer1_tail_pointwise hR hδ ht.1 ht.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have hlen : (1 - δ) - δ ≤ 1 := by linarith
  calc ∫ t in δ..(1 - δ), fejer1 R t
      ≤ (1 - δ - δ) * (1 / (4 * (R : ℝ) * δ ^ 2)) := h1
    _ ≤ 1 * (1 / (4 * (R : ℝ) * δ ^ 2)) :=
        mul_le_mul_of_nonneg_right hlen (by positivity)
    _ = 1 / (4 * (R : ℝ) * δ ^ 2) := one_mul _

private noncomputable def torusIntR : ∀ m : ℕ, ((Fin m → ℝ) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | m + 1, f => ∫ t in (0 : ℝ)..1, torusIntR m (fun v => f (Fin.cons t v))

private theorem torusInt_ofReal {m : ℕ} (f : (Fin m → ℝ) → ℝ) :
    torusInt m (fun v => (f v : ℂ)) = (torusIntR m f : ℂ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [torusInt, torusIntR]
    simp_rw [ih]
    exact intervalIntegral.integral_ofReal

private theorem torusIntR_continuous {m : ℕ} {α : Type*} [TopologicalSpace α]
    {f : α → (Fin m → ℝ) → ℝ} (hf : Continuous (fun p : α × (Fin m → ℝ) => f p.1 p.2)) :
    Continuous (fun a => torusIntR m (f a)) := by
  induction m generalizing α with
  | zero =>
    dsimp [torusIntR]
    exact hf.comp (continuous_id.prodMk continuous_const)
  | succ m ih =>
    dsimp [torusIntR]
    have hg : Continuous (fun p : (α × ℝ) × (Fin m → ℝ) => f p.1.1 (Fin.cons p.1.2 p.2)) := by
      refine hf.comp (Continuous.prodMk (continuous_fst.comp continuous_fst) ?_)
      exact continuous_pi fun i => Fin.cases (continuous_snd.comp continuous_fst)
        (fun j => (continuous_apply j).comp continuous_snd) i
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (ih hg) 0 1

private theorem torusIntR_mono {m : ℕ} {f g : (Fin m → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ v, f v ≤ g v) :
    torusIntR m f ≤ torusIntR m g := by
  induction m with
  | zero => exact hfg Fin.elim0
  | succ m ih =>
    dsimp [torusIntR]
    have hf_cons : Continuous (fun p : ℝ × (Fin m → ℝ) => f (Fin.cons p.1 p.2)) :=
      hf.comp (continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i)
    have hg_cons : Continuous (fun p : ℝ × (Fin m → ℝ) => g (Fin.cons p.1 p.2)) :=
      hg.comp (continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i)
    exact intervalIntegral.integral_mono_on zero_le_one
      ((torusIntR_continuous hf_cons).intervalIntegrable 0 1)
      ((torusIntR_continuous hg_cons).intervalIntegrable 0 1)
      (fun t _ => ih (hf_cons.comp (continuous_const.prodMk continuous_id))
        (hg_cons.comp (continuous_const.prodMk continuous_id)) (fun v => hfg (Fin.cons t v)))

private theorem torusIntR_add {m : ℕ} {f g : (Fin m → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    torusIntR m (fun v => f v + g v) = torusIntR m f + torusIntR m g := by
  have h := torusInt_add (f := fun v => (f v : ℂ)) (g := fun v => (g v : ℂ))
    (Complex.continuous_ofReal.comp hf) (Complex.continuous_ofReal.comp hg)
  have h1 : (fun v => ((f v + g v : ℝ) : ℂ)) = fun v => (f v : ℂ) + (g v : ℂ) := by
    ext v; push_cast; rfl
  rw [← h1, torusInt_ofReal, torusInt_ofReal, torusInt_ofReal] at h
  exact_mod_cast h

private theorem torusIntR_const_mul {m : ℕ} (c : ℝ) (f : (Fin m → ℝ) → ℝ) :
    torusIntR m (fun v => c * f v) = c * torusIntR m f := by
  have h := torusInt_const_mul (c : ℂ) (f := fun v => (f v : ℂ))
  have h1 : (fun v => ((c * f v : ℝ) : ℂ)) = fun v => (c : ℂ) * (f v : ℂ) := by
    ext v; push_cast; rfl
  rw [← h1, torusInt_ofReal, torusInt_ofReal] at h
  exact_mod_cast h

private theorem torusIntR_prod {m : ℕ} (k : Fin m → ℝ → ℝ) :
    torusIntR m (fun v => ∏ i : Fin m, k i (v i)) =
      ∏ i : Fin m, ∫ t in (0 : ℝ)..1, k i t := by
  have h := torusInt_prod (fun i t => (k i t : ℂ))
  have h1 : (fun v : Fin m → ℝ => ((∏ i : Fin m, k i (v i) : ℝ) : ℂ)) =
      fun v : Fin m → ℝ => ∏ i : Fin m, (k i (v i) : ℂ) := by
    ext v; push_cast; rfl
  rw [← h1, torusInt_ofReal] at h
  have h2 : ∏ i : Fin m, ∫ t in (0 : ℝ)..1, (k i t : ℂ) =
      ((∏ i : Fin m, ∫ t in (0 : ℝ)..1, k i t : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl fun i _ => intervalIntegral.integral_ofReal
  rw [h2] at h
  exact_mod_cast h

-- Pointwise bump bound for multidimensional Fejer error:
-- On [0, 1]^m, if g(0) = 0, |g(v)| <= 2, and |g(v)| <= M * max_i dist(v_i, Z),
-- then |torusIntR m (fun v => g v * prod_i fejer1 R (v i))| <= M * delta + 2 * m / (4 * R * delta^2)
private theorem fejer_approx_error {m R : ℕ} (hR : 1 ≤ R) {M δ : ℝ} (hM : 0 ≤ M)
    (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    {g : (Fin m → ℝ) → ℝ} (hg_cont : Continuous g)
    (hg_bd : ∀ v, |g v| ≤ 2)
    (hg_lip : ∀ v, (∀ i : Fin m, v i ∈ Set.Icc (0 : ℝ) 1 → v i ≤ δ ∨ 1 - δ ≤ v i) →
      (∀ i : Fin m, v i ∈ Set.Icc (0 : ℝ) 1) → |g v| ≤ M * δ) :
    |torusIntR m (fun v => g v * ∏ i : Fin m, fejer1 R (v i))| ≤
      M * δ + 2 * (m : ℝ) / (4 * (R : ℝ) * δ ^ 2) := by
  -- Use induction on m! Actually, even cleaner: bound |torusIntR m (...)| <= torusIntR m (|g v| * prod fejer1)
  -- and note for all v in [0,1]^m: |g v| <= M * δ + 2 * ∑_i 1_{δ <= v i <= 1 - δ}!
  -- To keep everything continuous, bound directly by splitting each 1D integral into [0,δ] ∪ [δ,1-δ] ∪ [1-δ,1]!
  -- Let us prove directly by induction on m that:
  -- For any continuous h : (Fin m -> R) -> R with |h v| <= B and |h v| <= A when all v_i in [0,δ] ∪ [1-δ,1],
  -- |torusIntR m (fun v => h v * prod_i fejer1 R (v i))| <= A + B * m / (4 * R * δ^2)!
  have hmain : ∀ (k : ℕ) (h : (Fin k → ℝ) → ℝ) (A B : ℝ),
      0 ≤ A → 0 ≤ B → Continuous h →
      (∀ v, (∀ i, v i ∈ Set.Icc (0 : ℝ) 1) → |h v| ≤ B) →
      (∀ v, (∀ i, v i ∈ Set.Icc (0 : ℝ) 1) →
        (∀ i, v i ≤ δ ∨ 1 - δ ≤ v i) → |h v| ≤ A) →
      |torusIntR k (fun v => h v * ∏ i : Fin k, fejer1 R (v i))| ≤
        A + B * (k : ℝ) / (4 * (R : ℝ) * δ ^ 2) := by
    intro k
    induction k with
    | zero =>
      intro h A B _ hB _ _ hsmall
      dsimp [torusIntR]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Nat.cast_zero, mul_zero,
        zero_div, add_zero]
      exact hsmall Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    | succ k ih =>
      intro h A B hA hB hh_cont hbig hsmall
      dsimp [torusIntR]
      have hsplit : ∀ t : ℝ,
          torusIntR k (fun v => h (Fin.cons t v) * ∏ i : Fin (k + 1), fejer1 R (Fin.cons (α := fun _ => ℝ) t v i)) =
          fejer1 R t * torusIntR k (fun v => h (Fin.cons t v) * ∏ j : Fin k, fejer1 R (v j)) := by
        intro t
        have heq : (fun v : Fin k → ℝ => h (Fin.cons t v) * ∏ i : Fin (k + 1), fejer1 R (Fin.cons (α := fun _ => ℝ) t v i)) =
            fun v => fejer1 R t * (h (Fin.cons t v) * ∏ j : Fin k, fejer1 R (v j)) := by
          ext v; rw [Fin.prod_univ_succ]; simp; ring
        rw [heq, torusIntR_const_mul]
      simp_rw [hsplit]
      let inner (t : ℝ) : ℝ := torusIntR k (fun v => h (Fin.cons t v) * ∏ j : Fin k, fejer1 R (v j))
      have hh_cons : Continuous (fun p : ℝ × (Fin k → ℝ) => h (Fin.cons p.1 p.2) * ∏ j : Fin k, fejer1 R (p.2 j)) := by
        refine (hh_cont.comp (continuous_pi fun i => Fin.cases continuous_fst
          (fun j => (continuous_apply j).comp continuous_snd) i)).mul ?_
        exact continuous_finset_prod _ fun j _ =>
          (fejer1_continuous R).comp ((continuous_apply j).comp continuous_snd)
      have hinner_cont : Continuous inner := torusIntR_continuous hh_cons
      have hinner_big : ∀ t ∈ Set.Icc (0 : ℝ) 1, |inner t| ≤ B := by
        intro t ht
        have h1 := ih (fun v => h (Fin.cons t v)) B B hB hB
          (hh_cont.comp (continuous_pi fun i => Fin.cases continuous_const (fun j => continuous_apply j) i))
          (fun v hv => hbig (Fin.cons t v) (fun i => Fin.cases ht hv i))
          (fun v hv _ => hbig (Fin.cons t v) (fun i => Fin.cases ht hv i))
        -- Wait: ih has B + B * k / (4 R δ^2), we want exact <= B!
        -- Prove |torusIntR k (fun v => f v * prod fejer1)| <= B directly:
        have hle_B : ∀ (m : ℕ) (f : (Fin m → ℝ) → ℝ), Continuous f →
            (∀ v, (∀ i, v i ∈ Set.Icc (0 : ℝ) 1) → |f v| ≤ B) →
            |torusIntR m (fun v => f v * ∏ i : Fin m, fejer1 R (v i))| ≤ B := by
          intro m
          induction m with
          | zero =>
            intro f _ hfB
            dsimp [torusIntR]; simp; exact hfB Fin.elim0 (fun i => Fin.elim0 i)
          | succ m ihm =>
            intro f hf_c hfB
            dsimp [torusIntR]
            have hsp : ∀ u : ℝ,
                torusIntR m (fun v => f (Fin.cons u v) * ∏ i : Fin (m + 1), fejer1 R (Fin.cons (α := fun _ => ℝ) u v i)) =
                fejer1 R u * torusIntR m (fun v => f (Fin.cons u v) * ∏ j : Fin m, fejer1 R (v j)) := by
              intro u
              have heq : (fun v : Fin m → ℝ => f (Fin.cons u v) * ∏ i : Fin (m + 1), fejer1 R (Fin.cons (α := fun _ => ℝ) u v i)) =
                  fun v => fejer1 R u * (f (Fin.cons u v) * ∏ j : Fin m, fejer1 R (v j)) := by
                ext v; rw [Fin.prod_univ_succ]; simp; ring
              rw [heq, torusIntR_const_mul]
            simp_rw [hsp]
            have hf_cons : Continuous (fun p : ℝ × (Fin m → ℝ) =>
                f (Fin.cons p.1 p.2) * ∏ j : Fin m, fejer1 R (p.2 j)) :=
              (hf_c.comp (continuous_pi fun i => Fin.cases continuous_fst
                (fun j => (continuous_apply j).comp continuous_snd) i)).mul
                (continuous_finset_prod _ fun j _ =>
                  (fejer1_continuous R).comp ((continuous_apply j).comp continuous_snd))
            have h1 := intervalIntegral.abs_integral_le_integral_abs
              (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1) zero_le_one
              (f := fun u => fejer1 R u * torusIntR m (fun v => f (Fin.cons u v) * ∏ j : Fin m, fejer1 R (v j)))
            have h2 : ∫ u in (0 : ℝ)..1, |fejer1 R u * torusIntR m (fun v => f (Fin.cons u v) * ∏ j : Fin m, fejer1 R (v j))| ≤
                ∫ u in (0 : ℝ)..1, (fejer1 R u * B) := by
              apply intervalIntegral.integral_mono_on zero_le_one
                (((fejer1_continuous R).mul (torusIntR_continuous hf_cons)).abs.intervalIntegrable 0 1)
                (((fejer1_continuous R).mul continuous_const).intervalIntegrable 0 1)
              intro u hu
              simp only [Pi.mul_apply]
              rw [abs_mul, abs_of_nonneg (fejer1_nonneg R u)]
              apply mul_le_mul_of_nonneg_left _ (fejer1_nonneg R u)
              exact ihm (fun v => f (Fin.cons u v))
                (hf_c.comp (continuous_pi fun i => Fin.cases continuous_const (fun j => continuous_apply j) i))
                (fun v hv => hfB (Fin.cons u v) (fun i => Fin.cases hu hv i))
            rw [intervalIntegral.integral_mul_const, fejer1_integral_one hR, one_mul] at h2
            exact h1.trans h2
        exact hle_B k (fun v => h (Fin.cons t v))
          (hh_cont.comp (continuous_pi fun i => Fin.cases continuous_const (fun j => continuous_apply j) i))
          (fun v hv => hbig (Fin.cons t v) (fun i => Fin.cases ht hv i))
      have hinner_small : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t ≤ δ ∨ 1 - δ ≤ t) →
          |inner t| ≤ A + B * (k : ℝ) / (4 * (R : ℝ) * δ ^ 2) := by
        intro t ht ht_edge
        exact ih (fun v => h (Fin.cons t v)) A B hA hB
          (hh_cont.comp (continuous_pi fun i => Fin.cases continuous_const (fun j => continuous_apply j) i))
          (fun v hv => hbig (Fin.cons t v) (fun i => Fin.cases ht hv i))
          (fun v hv hv_edge => hsmall (Fin.cons t v) (fun i => Fin.cases ht hv i)
            (fun i => Fin.cases ht_edge hv_edge i))
      let M_sm : ℝ := A + B * (k : ℝ) / (4 * (R : ℝ) * δ ^ 2)
      have hM_sm_nonneg : 0 ≤ M_sm := by dsimp [M_sm]; positivity
      have habs_int : |∫ t in (0 : ℝ)..1, fejer1 R t * inner t| ≤
          ∫ t in (0 : ℝ)..1, |fejer1 R t * inner t| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
      have hf_int : ∀ a b : ℝ, IntervalIntegrable (fun t => |fejer1 R t * inner t|) MeasureTheory.volume a b :=
        fun a b => ((fejer1_continuous R).mul hinner_cont).abs.intervalIntegrable a b
      have hsplit_int : ∫ t in (0 : ℝ)..1, |fejer1 R t * inner t| =
          (∫ t in (0 : ℝ)..δ, |fejer1 R t * inner t|) +
          (∫ t in δ..(1 - δ), |fejer1 R t * inner t|) +
          (∫ t in (1 - δ)..1, |fejer1 R t * inner t|) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hf_int 0 (1 - δ)) (hf_int (1 - δ) 1),
            ← intervalIntegral.integral_add_adjacent_intervals (hf_int 0 δ) (hf_int δ (1 - δ))]
      have hseg1 : ∫ t in (0 : ℝ)..δ, |fejer1 R t * inner t| ≤
          ∫ t in (0 : ℝ)..δ, fejer1 R t * M_sm := by
        apply intervalIntegral.integral_mono_on hδ.le (hf_int 0 δ)
          (((fejer1_continuous R).mul continuous_const).intervalIntegrable 0 δ)
        intro t ht
        rw [abs_mul, abs_of_nonneg (fejer1_nonneg R t)]
        exact mul_le_mul_of_nonneg_left
          (hinner_small t ⟨ht.1, ht.2.trans (by linarith)⟩ (Or.inl ht.2)) (fejer1_nonneg R t)
      have hseg2 : ∫ t in δ..(1 - δ), |fejer1 R t * inner t| ≤
          ∫ t in δ..(1 - δ), fejer1 R t * B := by
        apply intervalIntegral.integral_mono_on (by linarith) (hf_int δ (1 - δ))
          (((fejer1_continuous R).mul continuous_const).intervalIntegrable δ (1 - δ))
        intro t ht
        rw [abs_mul, abs_of_nonneg (fejer1_nonneg R t)]
        exact mul_le_mul_of_nonneg_left
          (hinner_big t ⟨hδ.le.trans ht.1, ht.2.trans (by linarith)⟩) (fejer1_nonneg R t)
      have hseg3 : ∫ t in (1 - δ)..1, |fejer1 R t * inner t| ≤
          ∫ t in (1 - δ)..1, fejer1 R t * M_sm := by
        apply intervalIntegral.integral_mono_on (by linarith) (hf_int (1 - δ) 1)
          (((fejer1_continuous R).mul continuous_const).intervalIntegrable (1 - δ) 1)
        intro t ht
        rw [abs_mul, abs_of_nonneg (fejer1_nonneg R t)]
        exact mul_le_mul_of_nonneg_left
          (hinner_small t ⟨by linarith [ht.1], ht.2⟩ (Or.inr ht.1)) (fejer1_nonneg R t)
      have hfejer_sum :
          (∫ t in (0 : ℝ)..δ, fejer1 R t) + (∫ t in (1 - δ)..1, fejer1 R t) ≤ 1 := by
        have hpos_mid : 0 ≤ ∫ t in δ..(1 - δ), fejer1 R t :=
          intervalIntegral.integral_nonneg (by linarith) (fun t _ => fejer1_nonneg R t)
        have htot : (∫ t in (0 : ℝ)..δ, fejer1 R t) + (∫ t in δ..(1 - δ), fejer1 R t) +
            (∫ t in (1 - δ)..1, fejer1 R t) = ∫ t in (0 : ℝ)..1, fejer1 R t := by
          rw [intervalIntegral.integral_add_adjacent_intervals
            ((fejer1_continuous R).intervalIntegrable 0 δ)
            ((fejer1_continuous R).intervalIntegrable δ (1 - δ)),
            intervalIntegral.integral_add_adjacent_intervals
            ((fejer1_continuous R).intervalIntegrable 0 (1 - δ))
            ((fejer1_continuous R).intervalIntegrable (1 - δ) 1)]
        rw [fejer1_integral_one hR] at htot
        linarith
      have htail := fejer_tail_integral hR hδ hδhalf
      rw [intervalIntegral.integral_mul_const] at hseg1 hseg2 hseg3
      have hcomb : ∫ t in (0 : ℝ)..1, |fejer1 R t * inner t| ≤
          ((∫ t in (0 : ℝ)..δ, fejer1 R t) + (∫ t in (1 - δ)..1, fejer1 R t)) * M_sm +
          (∫ t in δ..(1 - δ), fejer1 R t) * B := by
        linarith [hsplit_int, hseg1, hseg2, hseg3]
      have hpart1 : ((∫ t in (0 : ℝ)..δ, fejer1 R t) + (∫ t in (1 - δ)..1, fejer1 R t)) * M_sm ≤ M_sm := by
        calc _ ≤ 1 * M_sm := mul_le_mul_of_nonneg_right hfejer_sum hM_sm_nonneg
          _ = M_sm := one_mul _
      have hpart2 : (∫ t in δ..(1 - δ), fejer1 R t) * B ≤ B / (4 * (R : ℝ) * δ ^ 2) := by
        calc _ ≤ (1 / (4 * (R : ℝ) * δ ^ 2)) * B := mul_le_mul_of_nonneg_right htail hB
          _ = B / (4 * (R : ℝ) * δ ^ 2) := by ring
      have hfinal : M_sm + B / (4 * (R : ℝ) * δ ^ 2) =
          A + B * ((k + 1 : ℕ) : ℝ) / (4 * (R : ℝ) * δ ^ 2) := by
        dsimp [M_sm]; push_cast; ring
      linarith [habs_int, hcomb, hpart1, hpart2, hfinal]
  exact hmain m g (M * δ) 2 (mul_nonneg hM hδ.le) (by norm_num) hg_cont
    (fun v _ => hg_bd v) (fun v hv hv_edge => hg_lip v (fun i _ => hv_edge i) hv)

private def unflat (b : ℕ) (v : Fin (b * b) → ℝ) : Fin b → Fin b → ℝ :=
  fun p q => v (finProdFinEquiv (p, q))

private def flat (b : ℕ) (t : Fin b → Fin b → ℝ) : Fin (b * b) → ℝ :=
  fun i => t (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

private def unflatZ (b : ℕ) (ξ : Fin (b * b) → ℤ) : Fin b → Fin b → ℤ :=
  fun p q => ξ (finProdFinEquiv (p, q))

private theorem unflat_flat (b : ℕ) (t : Fin b → Fin b → ℝ) : unflat b (flat b t) = t := by
  ext p q
  simp [unflat, flat]

private theorem unflat_add (b : ℕ) (v w : Fin (b * b) → ℝ) :
    unflat b (v + w) = fun p q => unflat b v p q + unflat b w p q := by
  ext p q; rfl

private theorem sum_flat_eq (b : ℕ) (ξ : Fin (b * b) → ℤ) (t : Fin b → Fin b → ℝ) :
    ∑ i : Fin (b * b), (ξ i : ℝ) * flat b t i =
      ∑ p : Fin b, ∑ q : Fin b, (unflatZ b ξ p q : ℝ) * t p q := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv finProdFinEquiv
    (fun pq : Fin b × Fin b => (unflatZ b ξ pq.1 pq.2 : ℝ) * t pq.1 pq.2)
    (fun i : Fin (b * b) => (ξ i : ℝ) * flat b t i) ?_).symm
  intro ⟨p, q⟩
  simp [unflatZ, flat]

private theorem continuous_cMat_eval {s b : ℕ} (hs : 1 ≤ s) {M : ℝ} {F : Mat s b → ℝ}
    (hFlip : ∀ X E', IsU s b X → IsU s b E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) →
      |F (E' * X) - F X| ≤ M * d)
    {X : Mat s b} (hX : IsU s b X) :
    Continuous (fun v : Fin (b * b) → ℝ => F (CMat s b (unflat b v) * X)) := by
  rw [Metric.continuous_iff]
  intro v ε hε
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine ⟨ε / M', div_pos hε hM'_pos, fun w hdist => ?_⟩
  rw [Real.dist_eq]
  let diff : Fin b → Fin b → ℝ := fun p q => unflat b w p q - unflat b v p q
  have hmul : CMat s b (unflat b w) * X = CMat s b diff * (CMat s b (unflat b v) * X) := by
    rw [← Matrix.mul_assoc, cMat_mul_cMat hs]
    congr 2
    ext p q; dsimp [diff]; ring
  rw [hmul]
  have hdiff_le : ∀ p q, |diff p q| ≤ dist w v := by
    intro p q
    dsimp [diff, unflat]
    rw [← Real.dist_eq]
    exact dist_le_pi_dist w v (finProdFinEquiv (p, q))
  have hEbd := cMat_sub_one_le (s := s) diff dist_nonneg hdiff_le
  have hlip := hFlip (CMat s b (unflat b v) * X) (CMat s b diff)
    (by
      rw [cMat_mul_eq_add hs (unflat b v) hX]
      refine ⟨?_, ?_⟩
      · intro i j p q hji
        have hnot : ¬(i.val = 0 ∧ j.val = s) := by have : j.val < i.val := hji; omega
        dsimp only
        rw [if_neg hnot, add_zero]
        exact hX.1 i j p q hji
      · intro i p q
        have hnot : ¬(i.val = 0 ∧ i.val = s) := by omega
        dsimp only
        rw [if_neg hnot, add_zero]
        exact hX.2 i p q)
    (cMat_isU hs diff) (dist w v) dist_nonneg hEbd
  have h1 : M * dist w v ≤ M' * dist w v := mul_le_mul_of_nonneg_right (le_max_left M 1) dist_nonneg
  have h2 : M' * dist w v < ε := by
    have := (lt_div_iff₀' hM'_pos).mp hdist
    linarith
  linarith

private theorem cMat_isU_mul {s b : ℕ} (hs : 1 ≤ s) (t : Fin b → Fin b → ℝ)
    {X : Mat s b} (hX : IsU s b X) : IsU s b (CMat s b t * X) := by
  rw [cMat_mul_eq_add hs t hX]
  refine ⟨?_, ?_⟩
  · intro i j p q hji
    have hnot : ¬(i.val = 0 ∧ j.val = s) := by have : j.val < i.val := hji; omega
    dsimp only
    rw [if_neg hnot, add_zero]
    exact hX.1 i j p q hji
  · intro i p q
    have hnot : ¬(i.val = 0 ∧ i.val = s) := by omega
    dsimp only
    rw [if_neg hnot, add_zero]
    exact hX.2 i p q

private noncomputable def vCoeff {s b : ℕ} (F : Mat s b → ℝ) (ξ : Fin (b * b) → ℤ) (X : Mat s b) : ℂ :=
  torusInt (b * b) (fun v =>
    (F (CMat s b (unflat b v) * X) : ℂ) *
      Complex.exp (((-(2 * Real.pi * ∑ i : Fin (b * b), (ξ i : ℝ) * v i) : ℝ) : ℂ) * Complex.I))

private theorem vCoeff_norm_le_one {s b : ℕ} (hs : 1 ≤ s) {F : Mat s b → ℝ}
    (hFbd : ∀ X, IsU s b X → |F X| ≤ 1) (ξ : Fin (b * b) → ℤ) {X : Mat s b} (hX : IsU s b X) :
    ‖vCoeff F ξ X‖ ≤ 1 := by
  apply torusInt_norm_le zero_le_one
  intro v
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hFbd _ (cMat_isU_mul hs (unflat b v) hX)

private theorem vCoeff_mul_gamma {s b : ℕ} (hs : 1 ≤ s) {F : Mat s b → ℝ}
    (hFgam : ∀ X γ, IsU s b X → IsU s b γ → (∀ u v, ∃ z : ℤ, γ u v = z) → F (X * γ) = F X)
    (ξ : Fin (b * b) → ℤ) {X γ : Mat s b} (hX : IsU s b X) (hγ : IsU s b γ)
    (hγz : ∀ u v, ∃ z : ℤ, γ u v = z) :
    vCoeff F ξ (X * γ) = vCoeff F ξ X := by
  dsimp [vCoeff]
  congr 1; ext v
  rw [← Matrix.mul_assoc, hFgam (CMat s b (unflat b v) * X) γ (cMat_isU_mul hs _ hX) hγ hγz]

private theorem vCoeff_lip {s b : ℕ} (hs : 1 ≤ s) {M : ℝ} {F : Mat s b → ℝ}
    (hFlip : ∀ X E', IsU s b X → IsU s b E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) →
      |F (E' * X) - F X| ≤ M * d)
    (ξ : Fin (b * b) → ℤ) {X E' : Mat s b} (hX : IsU s b X) (hE' : IsU s b E')
    {d : ℝ} (hd : 0 ≤ d) (hEbd : ∀ u v, |(E' - 1) u v| ≤ d) :
    ‖vCoeff F ξ (E' * X) - vCoeff F ξ X‖ ≤ M * d := by
  have hEX : IsU s b (E' * X) := by
    refine ⟨?_, ?_⟩
    · intro i j p q hji
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      apply Finset.sum_eq_zero; intro k _
      apply Finset.sum_eq_zero; intro r _
      by_cases hki : k < i
      · rw [hE'.1 i k p r hki, zero_mul]
      · rw [hX.1 k j r q (lt_of_lt_of_le hji (not_lt.mp hki)), mul_zero]
    · intro i p q
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · calc ∑ r : Fin b, E' (i, p) (i, r) * X (i, r) (i, q)
            = ∑ r : Fin b, (if p = r then (1 : ℝ) else 0) * (if r = q then (1 : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun r _ => by rw [hE'.2, hX.2]
          _ = ∑ r : Fin b, if r = p then (if r = q then (1 : ℝ) else 0) else 0 := by
                refine Finset.sum_congr rfl fun r _ => by
                  by_cases h : r = p
                  · subst h; simp
                  · have h' : p ≠ r := Ne.symm h; simp [h, h']
          _ = if p = q then 1 else 0 := by simp
      · intro k _ hki
        apply Finset.sum_eq_zero; intro r _
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [hE'.1 i k p r hlt, zero_mul]
        · rw [hX.1 k i r q hgt, mul_zero]
      · simp
  let efn : (Fin (b * b) → ℝ) → ℂ := fun v =>
    Complex.exp (((-(2 * Real.pi * ∑ i : Fin (b * b), (ξ i : ℝ) * v i) : ℝ) : ℂ) * Complex.I)
  have hefn_cont : Continuous efn :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_neg.comp (continuous_const.mul (continuous_finset_sum _ fun i _ =>
        continuous_const.mul (continuous_apply i))))).mul continuous_const)
  have hf1 : Continuous (fun v => (F (CMat s b (unflat b v) * (E' * X)) : ℂ) * efn v) :=
    (Complex.continuous_ofReal.comp (continuous_cMat_eval hs hFlip hEX)).mul hefn_cont
  have hf2 : Continuous (fun v => -(F (CMat s b (unflat b v) * X) : ℂ) * efn v) :=
    (continuous_neg.comp (Complex.continuous_ofReal.comp (continuous_cMat_eval hs hFlip hX))).mul hefn_cont
  have hsub : vCoeff F ξ (E' * X) - vCoeff F ξ X =
      torusInt (b * b) (fun v =>
        ((F (CMat s b (unflat b v) * (E' * X)) - F (CMat s b (unflat b v) * X) : ℝ) : ℂ) * efn v) := by
    dsimp [vCoeff]
    have hneg : -torusInt (b * b) (fun v => (F (CMat s b (unflat b v) * X) : ℂ) * efn v) =
        torusInt (b * b) (fun v => -(F (CMat s b (unflat b v) * X) : ℂ) * efn v) := by
      have := torusInt_const_mul (-1 : ℂ) (f := fun v => (F (CMat s b (unflat b v) * X) : ℂ) * efn v)
      simpa [neg_mul] using this.symm
    rw [sub_eq_add_neg, hneg, ← torusInt_add hf1 hf2]
    congr 1; ext v; push_cast; ring
  rw [hsub]
  have hM0 : 0 ≤ M * d := by
    have h := hFlip X 1 hX (by
      refine ⟨fun i j p q hji => ?_, fun i p q => by simp [Matrix.one_apply]⟩
      have hne : (i, p) ≠ (j, q) := fun h => ne_of_gt hji (congrArg Prod.fst h)
      simp [Matrix.one_apply, hne]) d hd (fun u v => by simp [hd])
    exact (abs_nonneg _).trans h
  apply torusInt_norm_le hM0
  intro v
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have he1 : ‖efn v‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [he1, mul_one]
  have hcomm : CMat s b (unflat b v) * (E' * X) = E' * (CMat s b (unflat b v) * X) := by
    rw [← Matrix.mul_assoc, cMat_comm hs (unflat b v) hE', Matrix.mul_assoc]
  rw [hcomm]
  exact hFlip (CMat s b (unflat b v) * X) E' (cMat_isU_mul hs _ hX) hE' d hd hEbd

private theorem vCoeff_central {s b : ℕ} (hs : 1 ≤ s) {M : ℝ} {F : Mat s b → ℝ}
    (hFgam : ∀ X γ, IsU s b X → IsU s b γ → (∀ u v, ∃ z : ℤ, γ u v = z) → F (X * γ) = F X)
    (hFlip : ∀ X E', IsU s b X → IsU s b E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) →
      |F (E' * X) - F X| ≤ M * d)
    (ξ : Fin (b * b) → ℤ) {X : Mat s b} (hX : IsU s b X) (t : Fin b → Fin b → ℝ) :
    vCoeff F ξ (CMat s b t * X) =
      Complex.exp (((2 * Real.pi * ∑ p : Fin b, ∑ q : Fin b, (unflatZ b ξ p q : ℝ) * t p q : ℝ) : ℂ) *
        Complex.I) * vCoeff F ξ X := by
  let g : (Fin (b * b) → ℝ) → ℂ := fun v =>
    (F (CMat s b (unflat b v) * X) : ℂ) *
      Complex.exp (((-(2 * Real.pi * ∑ i : Fin (b * b), (ξ i : ℝ) * v i) : ℝ) : ℂ) * Complex.I)
  have hg_cont : Continuous g :=
    (Complex.continuous_ofReal.comp (continuous_cMat_eval hs hFlip hX)).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_neg.comp (continuous_const.mul (continuous_finset_sum _ fun i _ =>
          continuous_const.mul (continuous_apply i))))).mul continuous_const))
  have hg_per : ∀ (i : Fin (b * b)) (v : Fin (b * b) → ℝ),
      g (Function.update v i (v i + 1)) = g v := by
    intro i v
    dsimp [g]
    let e_i : Fin (b * b) → ℝ := fun j => if j = i then 1 else 0
    have hupd_eq : Function.update v i (v i + 1) = v + e_i := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [e_i]
      · simp [e_i, hji]
    rw [hupd_eq]
    have hF_eq : F (CMat s b (unflat b (v + e_i)) * X) = F (CMat s b (unflat b v) * X) := by
      rw [unflat_add, ← cMat_mul_cMat hs, Matrix.mul_assoc,
        cMat_comm hs (unflat b e_i) hX, ← Matrix.mul_assoc]
      apply hFgam (CMat s b (unflat b v) * X) (CMat s b (unflat b e_i))
        (cMat_isU_mul hs _ hX) (cMat_isU hs _)
      intro u w
      dsimp [CMat, unflat, e_i]
      split_ifs
      · exact ⟨2, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨0, by norm_num⟩
    have hexp_eq :
        Complex.exp (((-(2 * Real.pi * ∑ j : Fin (b * b), (ξ j : ℝ) * (v + e_i) j) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-(2 * Real.pi * ∑ j : Fin (b * b), (ξ j : ℝ) * v j) : ℝ) : ℂ) * Complex.I) := by
      have hsum : ∑ j : Fin (b * b), (ξ j : ℝ) * (v + e_i) j =
          (∑ j : Fin (b * b), (ξ j : ℝ) * v j) + (ξ i : ℝ) := by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp [e_i]
        · intro j _ hji; simp [e_i, hji]
        · simp
      rw [hsum]
      have hsplit :
          (((-(2 * Real.pi * ((∑ j : Fin (b * b), (ξ j : ℝ) * v j) + (ξ i : ℝ))) : ℝ) : ℂ) * Complex.I) =
          (((-(2 * Real.pi * ∑ j : Fin (b * b), (ξ j : ℝ) * v j) : ℝ) : ℂ) * Complex.I) +
          (((-ξ i : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
        push_cast; ring
      rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hF_eq, hexp_eq]
  let c : ℂ := Complex.exp (((2 * Real.pi * ∑ i : Fin (b * b), (ξ i : ℝ) * flat b t i : ℝ) : ℂ) * Complex.I)
  have hc_eq : c =
      Complex.exp (((2 * Real.pi * ∑ p : Fin b, ∑ q : Fin b, (unflatZ b ξ p q : ℝ) * t p q : ℝ) : ℂ) *
        Complex.I) := by
    dsimp [c]; rw [sum_flat_eq]
  rw [← hc_eq]
  have hrew : vCoeff F ξ (CMat s b t * X) = torusInt (b * b) (fun v => c * g (v + flat b t)) := by
    dsimp [vCoeff, g, c]
    congr 1; ext v
    have hm : CMat s b (unflat b v) * (CMat s b t * X) =
        CMat s b (unflat b (v + flat b t)) * X := by
      rw [← Matrix.mul_assoc, cMat_mul_cMat hs, unflat_add, unflat_flat]
    rw [hm, mul_left_comm (Complex.exp _), ← Complex.exp_add]
    congr 2
    have hsum : ∑ i : Fin (b * b), (ξ i : ℝ) * (v i + flat b t i) =
        (∑ i : Fin (b * b), (ξ i : ℝ) * v i) + (∑ i : Fin (b * b), (ξ i : ℝ) * flat b t i) := by
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hsum]; push_cast; ring
  rw [hrew, torusInt_const_mul, torusInt_shift hg_cont hg_per (flat b t)]
  rfl

private abbrev FreqIdx (b R : ℕ) := Fin (b * b) → Fin (2 * R - 1)

private def freqVal (R : ℕ) (j : Fin (2 * R - 1)) : ℤ := (j.val : ℤ) - ((R : ℤ) - 1)

private noncomputable def freqWeight {b R : ℕ} (ξ : FreqIdx b R) : ℝ :=
  ∏ i : Fin (b * b), (1 - |(freqVal R (ξ i) : ℝ)| / (R : ℝ))

private theorem freqWeight_bounds {b R : ℕ} (hR : 1 ≤ R) (ξ : FreqIdx b R) :
    0 ≤ freqWeight ξ ∧ freqWeight ξ ≤ 1 := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hterm : ∀ i : Fin (b * b),
      0 ≤ 1 - |(freqVal R (ξ i) : ℝ)| / (R : ℝ) ∧ 1 - |(freqVal R (ξ i) : ℝ)| / (R : ℝ) ≤ 1 := by
    intro i
    have hlt := (ξ i).isLt
    have habs : |(freqVal R (ξ i) : ℝ)| ≤ (R : ℝ) := by
      dsimp [freqVal]
      rw [abs_le]
      have h1 : ((ξ i).val : ℝ) ≤ 2 * (R : ℝ) - 1 := by
        have hnat : ((ξ i).val : ℝ) ≤ ((2 * R - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show (ξ i).val ≤ 2 * R - 1 by omega)
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * R)] at hnat
        push_cast at hnat
        exact hnat
      have h0 : (0 : ℝ) ≤ ((ξ i).val : ℝ) := by positivity
      push_cast
      constructor <;> linarith
    have hdiv1 : |(freqVal R (ξ i) : ℝ)| / (R : ℝ) ≤ 1 := (div_le_one hRpos).mpr habs
    have hdiv0 : 0 ≤ |(freqVal R (ξ i) : ℝ)| / (R : ℝ) := by positivity
    constructor <;> linarith
  dsimp [freqWeight]
  exact ⟨Finset.prod_nonneg fun i _ => (hterm i).1,
    Finset.prod_le_one (fun i _ => (hterm i).1) (fun i _ => (hterm i).2)⟩

private theorem fejer1C_eq_freq_sum {R : ℕ} (hR : 1 ≤ R) (t : ℝ) :
    (fejer1 R t : ℂ) =
      ∑ j : Fin (2 * R - 1),
        ((1 - |(freqVal R j : ℝ)| / (R : ℝ) : ℝ) : ℂ) *
          Complex.exp (((-(2 * Real.pi * (freqVal R j : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
  have heven : fejer1 R t = fejer1 R (-t) := by
    have hC := fejer1_eq_re hR t
    have hCm := fejer1_eq_re hR (-t)
    have hsum : fejer1C R (-t) = fejer1C R t := by
      dsimp [fejer1C]
      refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_Ioo] at hk ⊢; omega
      · intro k1 _ k2 _ h; omega
      · intro k hk; refine ⟨-k, ?_, by omega⟩; rw [mem_Ioo] at hk ⊢; omega
      · intro k _; simp [abs_neg]
    have hEq : (fejer1 R t : ℂ) = (fejer1 R (-t) : ℂ) := by rw [hC, hCm, hsum]
    exact_mod_cast hEq
  rw [heven, fejer1_eq_re hR (-t)]
  dsimp [fejer1C]
  refine (Finset.sum_bij (fun j : Fin (2 * R - 1) => fun _ => freqVal R j) ?_ ?_ ?_ ?_).symm
  · intro j _; rw [mem_Ioo]; dsimp [freqVal]; have := j.isLt; omega
  · intro j1 _ j2 _ heq; dsimp [freqVal] at heq; ext; omega
  · intro k hk
    rw [mem_Ioo] at hk
    refine ⟨⟨(k + ((R : ℤ) - 1)).toNat, by omega⟩, mem_univ _, ?_⟩
    dsimp [freqVal]; omega
  · intro j _
    congr 2; push_cast; ring

private theorem fejer_prod_expansion {b R : ℕ} (hR : 1 ≤ R) (v : Fin (b * b) → ℝ) :
    ((∏ i : Fin (b * b), fejer1 R (v i) : ℝ) : ℂ) =
      ∑ ξ : FreqIdx b R, ((freqWeight ξ : ℝ) : ℂ) *
        Complex.exp (((-(2 * Real.pi * ∑ i : Fin (b * b), (freqVal R (ξ i) : ℝ) * v i) : ℝ) : ℂ) * Complex.I) := by
  push_cast
  simp_rw [fejer1C_eq_freq_sum hR]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  congr 1
  · dsimp [freqWeight]; push_cast; rfl
  · congr 1
    rw [← Finset.sum_mul]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by push_cast; ring

private theorem fejer_approx_F {s b R : ℕ} (hs : 1 ≤ s) (hR : 1 ≤ R) {M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) {F : Mat s b → ℝ}
    (hFbd : ∀ X, IsU s b X → |F X| ≤ 1)
    (hFgam : ∀ X γ, IsU s b X → IsU s b γ → (∀ u v, ∃ z : ℤ, γ u v = z) → F (X * γ) = F X)
    (hFlip : ∀ X E', IsU s b X → IsU s b E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) →
      |F (E' * X) - F X| ≤ M * d)
    {X : Mat s b} (hX : IsU s b X) :
    ‖(F X : ℂ) - ∑ ξ : FreqIdx b R, ((freqWeight ξ : ℝ) : ℂ) * vCoeff F (fun i => freqVal R (ξ i)) X‖ ≤
      M * δ + 2 * ((b * b : ℕ) : ℝ) / (4 * (R : ℝ) * δ ^ 2) := by
  have hsum_eq :
      ∑ ξ : FreqIdx b R, ((freqWeight ξ : ℝ) : ℂ) * vCoeff F (fun i => freqVal R (ξ i)) X =
      torusInt (b * b) (fun v =>
        (F (CMat s b (unflat b v) * X) : ℂ) * ((∏ i : Fin (b * b), fejer1 R (v i) : ℝ) : ℂ)) := by
    have h1 : ∀ ξ : FreqIdx b R,
        ((freqWeight ξ : ℝ) : ℂ) * vCoeff F (fun i => freqVal R (ξ i)) X =
        torusInt (b * b) (fun v =>
          ((freqWeight ξ : ℝ) : ℂ) *
            ((F (CMat s b (unflat b v) * X) : ℂ) *
              Complex.exp (((-(2 * Real.pi * ∑ i : Fin (b * b), (freqVal R (ξ i) : ℝ) * v i) : ℝ) : ℂ) *
                Complex.I))) :=
      fun ξ => (torusInt_const_mul _).symm
    simp_rw [h1]
    rw [← torusInt_sum]
    · congr 1; ext v
      rw [fejer_prod_expansion hR v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => by ring
    · intro ξ _
      exact continuous_const.mul ((Complex.continuous_ofReal.comp
        (continuous_cMat_eval hs hFlip hX)).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_neg.comp (continuous_const.mul (continuous_finset_sum _ fun i _ =>
            continuous_const.mul (continuous_apply i))))).mul continuous_const)))
  have hFX_eq : (F X : ℂ) =
      torusInt (b * b) (fun v => (F X : ℂ) * ((∏ i : Fin (b * b), fejer1 R (v i) : ℝ) : ℂ)) := by
    rw [torusInt_const_mul, torusInt_ofReal, torusIntR_prod]
    simp [fejer1_integral_one hR]
  have hdiff_eq :
      (F X : ℂ) - ∑ ξ : FreqIdx b R, ((freqWeight ξ : ℝ) : ℂ) * vCoeff F (fun i => freqVal R (ξ i)) X =
      ((torusIntR (b * b) (fun v => (F X - F (CMat s b (unflat b v) * X)) *
        ∏ i : Fin (b * b), fejer1 R (v i)) : ℝ) : ℂ) := by
    rw [hsum_eq, ← torusInt_ofReal]
    conv_lhs => rw [hFX_eq]
    have hneg : -torusInt (b * b) (fun v =>
        (F (CMat s b (unflat b v) * X) : ℂ) * ((∏ i : Fin (b * b), fejer1 R (v i) : ℝ) : ℂ)) =
        torusInt (b * b) (fun v =>
          -(F (CMat s b (unflat b v) * X) : ℂ) * ((∏ i : Fin (b * b), fejer1 R (v i) : ℝ) : ℂ)) := by
      have := torusInt_const_mul (-1 : ℂ) (f := fun v =>
        (F (CMat s b (unflat b v) * X) : ℂ) * ((∏ i : Fin (b * b), fejer1 R (v i) : ℝ) : ℂ))
      simpa [neg_mul] using this.symm
    have hprod_cont : Continuous (fun v : Fin (b * b) → ℝ =>
        ((∏ i : Fin (b * b), fejer1 R (v i) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_finset_prod _ fun i _ =>
        (fejer1_continuous R).comp (continuous_apply i))
    have hadd := torusInt_add
      (f := fun v : Fin (b * b) → ℝ => (F X : ℂ) * ((∏ i : Fin (b * b), fejer1 R (v i) : ℝ) : ℂ))
      (g := fun v : Fin (b * b) → ℝ => -(F (CMat s b (unflat b v) * X) : ℂ) * ((∏ i : Fin (b * b), fejer1 R (v i) : ℝ) : ℂ))
      (continuous_const.mul hprod_cont)
      ((continuous_neg.comp (Complex.continuous_ofReal.comp (continuous_cMat_eval hs hFlip hX))).mul hprod_cont)
    rw [sub_eq_add_neg, hneg, ← hadd]
    congr 1; ext v; push_cast; ring
  rw [hdiff_eq, Complex.norm_real, Real.norm_eq_abs]
  apply fejer_approx_error hR hM hδ hδhalf
  · exact continuous_const.sub (continuous_cMat_eval hs hFlip hX)
  · intro v
    have h1 := hFbd X hX
    have h2 := hFbd _ (cMat_isU_mul hs (unflat b v) hX)
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  · intro v hv_edge hv_icc
    let shift : Fin (b * b) → ℝ := fun i => if v i ≤ δ then v i else v i - 1
    let intShift : Fin (b * b) → ℝ := fun i => if v i ≤ δ then 0 else 1
    have hv_eq : v = shift + intShift := by
      ext i; dsimp [shift, intShift]; split_ifs <;> ring
    have hF_shift : F (CMat s b (unflat b v) * X) = F (CMat s b (unflat b shift) * X) := by
      rw [hv_eq, unflat_add, ← cMat_mul_cMat hs, Matrix.mul_assoc,
        cMat_comm hs (unflat b intShift) hX, ← Matrix.mul_assoc]
      apply hFgam (CMat s b (unflat b shift) * X) (CMat s b (unflat b intShift))
        (cMat_isU_mul hs _ hX) (cMat_isU hs _)
      intro u w
      dsimp [CMat, unflat, intShift]
      split_ifs
      · exact ⟨1, by norm_num⟩
      · exact ⟨2, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
    rw [hF_shift, abs_sub_comm]
    apply hFlip X (CMat s b (unflat b shift)) hX (cMat_isU hs _) δ hδ.le
    apply cMat_sub_one_le _ hδ.le
    intro p q
    let i := finProdFinEquiv (p, q)
    have hicc := hv_icc i
    have hedge := hv_edge i hicc
    dsimp [unflat, shift]
    split_ifs with hle
    · rw [abs_le]; constructor <;> linarith [hicc.1]
    · have hge : 1 - δ ≤ v i := hedge.resolve_left hle
      push_cast
      rw [abs_le]; constructor <;> linarith [hicc.2]

end OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3

theorem OMA.solution :
    OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
  open Finset Real OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3 in
  intro s hs
  refine ⟨100, by norm_num, 3, ?_⟩
  intro N b M η δ h H _ F hN hb hM hηpos hηle1 hδpos hδle1 hhbd _ hHsub hHcard _ _ _
    hFbd hFgam hFlip hcorr K E
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hlogM : 0 ≤ log M := log_nonneg hM
  have hlogη : 0 ≤ log (1 / η) := log_nonneg ((one_le_div hηpos).mpr hηle1)
  have hlogδ : 0 ≤ log (1 / δ) := log_nonneg ((one_le_div hδpos).mpr hδle1)
  have hK_ge1 : 1 ≤ K := by dsimp [K]; linarith
  have hb_le_K : (b : ℝ) ≤ K := by dsimp [K]; linarith
  have hlogM_le_K : log M ≤ K := by dsimp [K]; linarith
  have hlogη_le_K : log (1 / η) ≤ K := by dsimp [K]; linarith
  have hlogδ_le_K : log (1 / δ) ≤ K := by dsimp [K]; linarith
  let δ0 : ℝ := η / (8 * M)
  have hδ0_pos : 0 < δ0 := by dsimp [δ0]; positivity
  have hδ0_half : δ0 ≤ 1 / 2 := by
    dsimp [δ0]; rw [div_le_iff₀ (by positivity)]; linarith
  let R : ℕ := ⌈2 * ((b * b : ℕ) : ℝ) / (η * δ0 ^ 2)⌉₊ + 1
  have hR_ge1 : 1 ≤ R := by dsimp [R]; omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have herr_le : M * δ0 + 2 * ((b * b : ℕ) : ℝ) / (4 * (R : ℝ) * δ0 ^ 2) ≤ η / 2 := by
    have h1 : M * δ0 = η / 8 := by dsimp [δ0]; field_simp [show (M : ℝ) ≠ 0 by linarith]
    have hR_ge : 2 * ((b * b : ℕ) : ℝ) / (η * δ0 ^ 2) ≤ (R : ℝ) := by
      have hc : 2 * ((b * b : ℕ) : ℝ) / (η * δ0 ^ 2) ≤
          (⌈2 * ((b * b : ℕ) : ℝ) / (η * δ0 ^ 2)⌉₊ : ℝ) := Nat.le_ceil _
      dsimp [R]; push_cast at hc ⊢; linarith
    have h2 : 2 * ((b * b : ℕ) : ℝ) / (4 * (R : ℝ) * δ0 ^ 2) ≤ η / 4 := by
      have hmul : 2 * ((b * b : ℕ) : ℝ) ≤ (R : ℝ) * (η * δ0 ^ 2) :=
        (div_le_iff₀ (by positivity)).mp hR_ge
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have h2R_le : ((2 * R - 1 : ℕ) : ℝ) ≤ exp (25 * K) := by
    have hceil_lt : (⌈2 * ((b * b : ℕ) : ℝ) / (η * δ0 ^ 2)⌉₊ : ℝ) <
        2 * ((b * b : ℕ) : ℝ) / (η * δ0 ^ 2) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hterm : 2 * ((b * b : ℕ) : ℝ) / (η * δ0 ^ 2) =
        128 * (b : ℝ) ^ 2 * M ^ 2 * (1 / η) ^ 3 := by
      dsimp [δ0]; push_cast; field_simp [hηpos.ne']; ring
    have hprod_ge1 : (1 : ℝ) ≤ (b : ℝ) ^ 2 * M ^ 2 * (1 / η) ^ 3 := by
      have h1 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := one_le_pow₀ hb_ge1
      have h2 : (1 : ℝ) ≤ M ^ 2 := one_le_pow₀ hM
      have h3 : (1 : ℝ) ≤ (1 / η) ^ 3 := one_le_pow₀ ((one_le_div hηpos).mpr hηle1)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    have hbd : ((2 * R - 1 : ℕ) : ℝ) ≤ 260 * (b : ℝ) ^ 2 * M ^ 2 * (1 / η) ^ 3 := by
      have hsub : ((2 * R - 1 : ℕ) : ℝ) = 2 * (R : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * R)]; push_cast; ring
      rw [hsub]
      dsimp [R] at *
      push_cast at hceil_lt hterm hprod_ge1 ⊢
      linarith [hceil_lt, hterm, hprod_ge1]
    have h260 : (260 : ℝ) ≤ exp 9 := by
      have he : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
      have h9 : (2 : ℝ) ^ 9 ≤ (exp 1) ^ 9 := pow_le_pow_left₀ (by norm_num) he 9
      rw [← exp_nat_mul] at h9; norm_num at h9; linarith
    have hb2 : (b : ℝ) ^ 2 ≤ exp (2 * K) := by
      have hb_e : (b : ℝ) ≤ exp K := hb_le_K.trans (by linarith [add_one_le_exp K])
      calc (b : ℝ) ^ 2 ≤ (exp K) ^ 2 := pow_le_pow_left₀ (by positivity) hb_e 2
        _ = exp (2 * K) := by rw [← exp_nat_mul]; ring_nf
    have hM2 : M ^ 2 ≤ exp (2 * K) := by
      have hM_e : M ≤ exp K := by rw [← exp_log (by linarith : 0 < M)]; exact exp_le_exp.mpr hlogM_le_K
      calc M ^ 2 ≤ (exp K) ^ 2 := pow_le_pow_left₀ (by positivity) hM_e 2
        _ = exp (2 * K) := by rw [← exp_nat_mul]; ring_nf
    have hη3 : (1 / η) ^ 3 ≤ exp (3 * K) := by
      have hη_e : 1 / η ≤ exp K := by
        rw [← exp_log (div_pos zero_lt_one hηpos)]; exact exp_le_exp.mpr hlogη_le_K
      calc (1 / η) ^ 3 ≤ (exp K) ^ 3 := pow_le_pow_left₀ (by positivity) hη_e 3
        _ = exp (3 * K) := by rw [← exp_nat_mul]; ring_nf
    calc ((2 * R - 1 : ℕ) : ℝ)
        ≤ 260 * (b : ℝ) ^ 2 * M ^ 2 * (1 / η) ^ 3 := hbd
      _ ≤ exp 9 * exp (2 * K) * exp (2 * K) * exp (3 * K) := by
          have m1 := mul_le_mul h260 hb2 (by positivity) (exp_pos _).le
          have m2 := mul_le_mul m1 hM2 (by positivity) (by positivity)
          exact mul_le_mul m2 hη3 (by positivity) (by positivity)
      _ = exp (9 + 2 * K + 2 * K + 3 * K) := by simp only [← exp_add]
      _ ≤ exp (25 * K) := by apply exp_le_exp.mpr; linarith
  let cardF : ℝ := (Fintype.card (FreqIdx b R) : ℝ)
  have hcardF_pos : 0 < cardF := by
    have : 0 < Fintype.card (FreqIdx b R) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact Nat.pow_pos (by omega)
    dsimp [cardF]
    exact_mod_cast this
  have hcardF_le : cardF ≤ exp (25 * K ^ 3) := by
    have hcard_eq : cardF = ((2 * R - 1 : ℕ) : ℝ) ^ (b * b) := by
      dsimp [cardF]; rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
    rw [hcard_eq]
    calc ((2 * R - 1 : ℕ) : ℝ) ^ (b * b)
        ≤ (exp (25 * K)) ^ (b * b) := pow_le_pow_left₀ (by positivity) h2R_le _
      _ = exp (((b * b : ℕ) : ℝ) * (25 * K)) := by rw [← exp_nat_mul]
      _ ≤ exp (25 * K ^ 3) := by
          apply exp_le_exp.mpr
          have hbk : ((b * b : ℕ) : ℝ) ≤ K ^ 2 := by
            have : (b : ℝ) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by positivity) hb_le_K 2
            push_cast; nlinarith
          nlinarith
  have hpick : ∀ a ∈ H, ∃ ξ : FreqIdx b R, ∃ g : ℕ → Mat s b,
      ((∀ n, IsU s b (g n)) ∧
       (∀ i j : Fin (s + 1), i < j → ∀ p q : Fin b,
         ∃ P : Polynomial ℝ, P.natDegree ≤ j.val - i.val ∧
           ∀ n : ℕ, g n (i, p) (j, q) = P.eval (n : ℝ))) ∧
      (η / (2 * cardF)) * (N : ℝ) ≤
        ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * vCoeff F (fun i => freqVal R (ξ i)) (g x)‖ := by
    intro a ha
    obtain ⟨g, ⟨hg, hpoly⟩, hFcorr⟩ := hcorr a ha
    let S_orig : ℂ := ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * (F (g x) : ℂ)
    let S_approx : ℂ := ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) *
      (∑ ξ : FreqIdx b R, ((freqWeight ξ : ℝ) : ℂ) * vCoeff F (fun i => freqVal R (ξ i)) (g x))
    have hS_orig_norm : η * (N : ℝ) ≤ ‖S_orig‖ := by
      have hcast : S_orig = ((∑ x ∈ Icc 1 N, h x * h (x + a) * F (g x) : ℝ) : ℂ) := by
        dsimp [S_orig]; push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      exact hFcorr
    have hdiff_norm : ‖S_orig - S_approx‖ ≤ (η / 2) * (N : ℝ) := by
      dsimp [S_orig, S_approx]
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ x ∈ Icc 1 N, (((h x * h (x + a) : ℝ) : ℂ) * (F (g x) : ℂ) -
              ((h x * h (x + a) : ℝ) : ℂ) *
                (∑ ξ : FreqIdx b R, ((freqWeight ξ : ℝ) : ℂ) *
                  vCoeff F (fun i => freqVal R (ξ i)) (g x)))‖
          ≤ ∑ x ∈ Icc 1 N, ‖((h x * h (x + a) : ℝ) : ℂ) * (F (g x) : ℂ) -
              ((h x * h (x + a) : ℝ) : ℂ) *
                (∑ ξ : FreqIdx b R, ((freqWeight ξ : ℝ) : ℂ) *
                  vCoeff F (fun i => freqVal R (ξ i)) (g x))‖ := norm_sum_le _ _
        _ ≤ ∑ _x ∈ Icc 1 N, η / 2 := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
            have hhh : |h x| * |h (x + a)| ≤ 1 := by
              calc |h x| * |h (x + a)| ≤ 1 * 1 :=
                    mul_le_mul (hhbd x) (hhbd (x + a)) (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            have herr := (fejer_approx_F hs hR_ge1 (by linarith) hδ0_pos hδ0_half
              hFbd hFgam hFlip (hg x)).trans herr_le
            calc |h x| * |h (x + a)| * _ ≤ 1 * (η / 2) :=
                  mul_le_mul hhh herr (norm_nonneg _) zero_le_one
              _ = η / 2 := one_mul _
        _ = (η / 2) * (N : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have : N + 1 - 1 = N := by omega
            rw [this]; ring
    have hS_approx_ge : (η / 2) * (N : ℝ) ≤ ‖S_approx‖ := by
      have htri := norm_sub_norm_le S_orig S_approx
      linarith
    have hswap : S_approx = ∑ ξ : FreqIdx b R, ((freqWeight ξ : ℝ) : ℂ) *
        (∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) *
          vCoeff F (fun i => freqVal R (ξ i)) (g x)) := by
      dsimp [S_approx]
      trans ∑ x ∈ Icc 1 N, ∑ ξ : FreqIdx b R,
          ((freqWeight ξ : ℝ) : ℂ) *
            (((h x * h (x + a) : ℝ) : ℂ) * vCoeff F (fun i => freqVal R (ξ i)) (g x))
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ξ _ => by rw [Finset.mul_sum]
    have hsum_ξ : (η / 2) * (N : ℝ) ≤
        ∑ ξ : FreqIdx b R,
          ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) *
            vCoeff F (fun i => freqVal R (ξ i)) (g x)‖ := by
      calc (η / 2) * (N : ℝ) ≤ ‖S_approx‖ := hS_approx_ge
        _ ≤ ∑ ξ : FreqIdx b R, ‖((freqWeight ξ : ℝ) : ℂ) *
              (∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) *
                vCoeff F (fun i => freqVal R (ξ i)) (g x))‖ := by
            rw [hswap]; exact norm_sum_le _ _
        _ ≤ ∑ ξ : FreqIdx b R,
              ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) *
                vCoeff F (fun i => freqVal R (ξ i)) (g x)‖ := by
            refine Finset.sum_le_sum fun ξ _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hw := freqWeight_bounds hR_ge1 ξ
            rw [abs_of_nonneg hw.1]
            calc freqWeight ξ * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hw.2 (norm_nonneg _)
              _ = _ := one_mul _
    have hex_ξ : ∃ ξ : FreqIdx b R,
        (η / (2 * cardF)) * (N : ℝ) ≤
          ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) *
            vCoeff F (fun i => freqVal R (ξ i)) (g x)‖ := by
      by_contra hall
      push Not at hall
      have hne : (Finset.univ : Finset (FreqIdx b R)).Nonempty := by
        rw [Finset.univ_nonempty_iff]
        exact ⟨fun _ => ⟨0, by omega⟩⟩
      have hlt : ∑ ξ : FreqIdx b R,
            ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) *
              vCoeff F (fun i => freqVal R (ξ i)) (g x)‖ <
          ∑ _ξ : FreqIdx b R, ((η / (2 * cardF)) * (N : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty hne (fun ξ _ => hall ξ)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
      have heq : cardF * ((η / (2 * cardF)) * (N : ℝ)) = (η / 2) * (N : ℝ) := by
        field_simp [hcardF_pos.ne']
      linarith
    obtain ⟨ξ, hξ⟩ := hex_ξ
    exact ⟨ξ, g, ⟨hg, hpoly⟩, hξ⟩
  choose ξOf gOf hgOf hcorrOf using hpick
  let fiber (ξ : FreqIdx b R) : Finset ℕ :=
    H.filter (fun a => ∃ ha : a ∈ H, ξOf a ha = ξ)
  have hsum_fib : ∑ ξ : FreqIdx b R, ((fiber ξ).card : ℝ) = (H.card : ℝ) := by
    have hnat : ∑ ξ : FreqIdx b R, (fiber ξ).card = H.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext a
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fiber, Finset.mem_filter]
        constructor
        · rintro ⟨_, ha, _, _⟩; exact ha
        · intro ha; exact ⟨ξOf a ha, ha, ha, rfl⟩
      · intro ξ1 _ ξ2 _ hne
        change Disjoint (fiber ξ1) (fiber ξ2)
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        obtain ⟨_, h1⟩ := (Finset.mem_filter.mp ha1).2
        obtain ⟨_, h2⟩ := (Finset.mem_filter.mp ha2).2
        exact hne (h1.symm.trans h2)
    exact_mod_cast hnat
  have hex_fib : ∃ ξ0 : FreqIdx b R, (δ / cardF) * (N : ℝ) ≤ ((fiber ξ0).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hne : (Finset.univ : Finset (FreqIdx b R)).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      exact ⟨fun _ => ⟨0, by omega⟩⟩
    have hlt : ∑ ξ : FreqIdx b R, ((fiber ξ).card : ℝ) <
        ∑ _ξ : FreqIdx b R, ((δ / cardF) * (N : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hne (fun ξ _ => hall ξ)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_fib] at hlt
    have heq : cardF * ((δ / cardF) * (N : ℝ)) = δ * (N : ℝ) := by
      field_simp [hcardF_pos.ne']
    linarith
  obtain ⟨ξ0, hξ0⟩ := hex_fib
  have hK3_ge1 : 1 ≤ K ^ 3 := one_le_pow₀ hK_ge1
  have hK_le_K3 : K ≤ K ^ 3 := by
    calc K = K ^ 1 := (pow_one K).symm
      _ ≤ K ^ 3 := pow_le_pow_right₀ hK_ge1 (by omega)
  have hM_le_expE : M ≤ exp E := by
    rw [← exp_log (by linarith : 0 < M)]
    apply exp_le_exp.mpr
    dsimp [E]; linarith
  have hξ_bd : ∀ p q, |(unflatZ b (fun i => freqVal R (ξ0 i)) p q : ℝ)| ≤ exp E := by
    intro p q
    let j := ξ0 (finProdFinEquiv (p, q))
    have hlt := j.isLt
    have habs : |(freqVal R j : ℝ)| ≤ ((2 * R - 1 : ℕ) : ℝ) := by
      dsimp [freqVal]
      have h1 : (j.val : ℝ) ≤ ((2 * R - 1 : ℕ) : ℝ) := by exact_mod_cast (show j.val ≤ 2 * R - 1 by omega)
      have h2 : (R : ℝ) - 1 ≤ ((2 * R - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * R)]; push_cast; linarith
      have h3 : (0 : ℝ) ≤ (j.val : ℝ) := by positivity
      have h4 : (0 : ℝ) ≤ (R : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ (R : ℝ) by exact_mod_cast hR_ge1]
      push_cast
      rw [abs_le]; constructor <;> linarith
    calc |(unflatZ b (fun i => freqVal R (ξ0 i)) p q : ℝ)|
        = |(freqVal R j : ℝ)| := rfl
      _ ≤ ((2 * R - 1 : ℕ) : ℝ) := habs
      _ ≤ exp (25 * K) := h2R_le
      _ ≤ exp E := by apply exp_le_exp.mpr; dsimp [E]; linarith
  have hη'_le : exp (-E) ≤ η / (2 * cardF) := by
    have h2e : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    have hη_inv : 1 / η ≤ exp K := by
      rw [← exp_log (div_pos zero_lt_one hηpos)]; exact exp_le_exp.mpr hlogη_le_K
    have hinv_le : (2 * cardF) / η ≤ exp E := by
      have hrw : (2 * cardF) / η = 2 * cardF * (1 / η) := by field_simp [hηpos.ne']
      rw [hrw]
      calc 2 * cardF * (1 / η)
          ≤ exp 1 * exp (25 * K ^ 3) * exp K := by
            have m1 := mul_le_mul h2e hcardF_le hcardF_pos.le (exp_pos _).le
            exact mul_le_mul m1 hη_inv (by positivity) (by positivity)
        _ = exp (1 + 25 * K ^ 3 + K) := by rw [← exp_add, ← exp_add]
        _ ≤ exp E := by apply exp_le_exp.mpr; dsimp [E]; linarith
    rw [exp_neg]
    have h1 : (exp E)⁻¹ ≤ ((2 * cardF) / η)⁻¹ := inv_anti₀ (by positivity) hinv_le
    rwa [inv_div] at h1
  have hδ'_le : exp (-E) ≤ δ / cardF := by
    have hδ_inv : 1 / δ ≤ exp K := by
      rw [← exp_log (div_pos zero_lt_one hδpos)]; exact exp_le_exp.mpr hlogδ_le_K
    have hinv_le : cardF / δ ≤ exp E := by
      rw [div_eq_mul_one_div]
      calc cardF * (1 / δ)
          ≤ exp (25 * K ^ 3) * exp K := mul_le_mul hcardF_le hδ_inv (by positivity) (exp_pos _).le
        _ = exp (25 * K ^ 3 + K) := by rw [← exp_add]
        _ ≤ exp E := by apply exp_le_exp.mpr; dsimp [E]; linarith
    rw [exp_neg]
    have h1 : (exp E)⁻¹ ≤ (cardF / δ)⁻¹ := inv_anti₀ (by positivity) hinv_le
    rwa [inv_div] at h1
  refine ⟨vCoeff F (fun i => freqVal R (ξ0 i)), unflatZ b (fun i => freqVal R (ξ0 i)), fiber ξ0,
    ?_, ?_, ?_, hξ_bd, ?_, Finset.filter_subset _ _, ?_, ?_⟩
  · intro X hX
    exact vCoeff_norm_le_one hs hFbd _ hX
  · intro X γ hX hγ hγz
    exact vCoeff_mul_gamma hs hFgam _ hX hγ hγz
  · intro X E' hX hE' d hd hEbd
    exact (vCoeff_lip hs hFlip _ hX hE' hd hEbd).trans (mul_le_mul_of_nonneg_right hM_le_expE hd)
  · intro X hX t
    exact vCoeff_central hs hFgam hFlip _ hX t
  · exact (mul_le_mul_of_nonneg_right hδ'_le hNpos.le).trans hξ0
  · intro a ha
    obtain ⟨haH', hξ_eq⟩ := (Finset.mem_filter.mp ha).2
    refine ⟨gOf a haH', hgOf a haH', ?_⟩
    have hcorr_a := hcorrOf a haH'
    rw [hξ_eq] at hcorr_a
    exact (mul_le_mul_of_nonneg_right hη'_le hNpos.le).trans hcorr_a
