import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set Topology
open scoped BigOperators

namespace OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Geometric realization of a finite simple graph. -/
private abbrev GraphReal (m : ℕ) (G : SimpleGraph (Fin m)) : Type :=
  {x : Fin m → ℝ // (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧
    ∃ u v : Fin m, (u = v ∨ G.Adj u v) ∧ ∀ w, x w ≠ 0 → w = u ∨ w = v}

/-- Affine realization of a finite simple graph determined by vertex positions. -/
private noncomputable abbrev affineGraphMap {m : ℕ} {G : SimpleGraph (Fin m)}
    (p : Fin m → E2) (x : GraphReal m G) : E2 :=
  ∑ v : Fin m, x.1 v • p v

/-- Piecewise-linear curve on `[0, 1]` through `k + 2` waypoints with uniform breakpoints. -/
private noncomputable def polyline {k : ℕ} (q : Fin (k + 2) → E2)
    (t : Set.Icc (0 : ℝ) 1) : E2 :=
  let s : ℝ := t.1 * ((k + 1 : ℕ) : ℝ)
  let j : ℕ := min k ⌊s⌋₊
  let r : ℝ := s - (j : ℝ)
  (1 - r) • q ⟨j, by omega⟩ + r • q ⟨j + 1, by omega⟩

/-- Relative polygonal taming of a single topological arc in the complement of a
straight-line simple graph in the plane. -/
def H1 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)) (p : Fin m → E2) (u v : Fin m)
    (α : Set.Icc (0 : ℝ) 1 → E2),
    Function.Injective (affineGraphMap (G := G) p) →
    u ≠ v →
    ¬ G.Adj u v →
    Topology.IsEmbedding α →
    α ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p u →
    α ⟨1, right_mem_Icc.mpr zero_le_one⟩ = p v →
    (∀ t : Set.Icc (0 : ℝ) 1, 0 < t.1 → t.1 < 1 →
      α t ∉ Set.range (affineGraphMap (G := G) p)) →
    ∃ (H : E2 ≃ₜ E2) (k : ℕ) (q : Fin (k + 2) → E2),
      q 0 = p u ∧
      q (Fin.last (k + 1)) = p v ∧
      Function.Injective (polyline q) ∧
      (∀ y ∈ Set.range (affineGraphMap (G := G) p), H y = y) ∧
      H '' Set.range α = Set.range (polyline q)

/-- Straightening a single simple polygonal arc in the complement of a
straight-line simple graph in the plane by a global plane homeomorphism. -/
def H2 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)) (p : Fin m → E2) (u v : Fin m)
    (k : ℕ) (q : Fin (k + 2) → E2),
    Function.Injective (affineGraphMap (G := G) p) →
    u ≠ v →
    ¬ G.Adj u v →
    q 0 = p u →
    q (Fin.last (k + 1)) = p v →
    Function.Injective (polyline q) →
    (∀ t : Set.Icc (0 : ℝ) 1, 0 < t.1 → t.1 < 1 →
      polyline q t ∉ Set.range (affineGraphMap (G := G) p)) →
    ∃ (H : E2 ≃ₜ E2) (p' : Fin m → E2),
      (∀ x : GraphReal m G, H (affineGraphMap p x) = affineGraphMap p' x) ∧
      H '' Set.range (polyline q) = segment ℝ (p' u) (p' v)

section

private lemma e2_ext {a b : E2} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private noncomputable def mkE2 (x y : ℝ) : E2 :=
  WithLp.toLp 2 ![x, y]

private lemma mkE2_zero (x y : ℝ) : mkE2 x y 0 = x := rfl
private lemma mkE2_one (x y : ℝ) : mkE2 x y 1 = y := rfl

private lemma continuous_mkE2 {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun a => mkE2 (f a) (g a)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact hf
  · exact hg

private lemma continuous_e2_coord (i : Fin 2) : Continuous (fun v : E2 => v i) :=
  PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) i

private lemma polyline_zero {k : ℕ} (q : Fin (k + 2) → E2) :
    polyline q ⟨0, left_mem_Icc.mpr zero_le_one⟩ = q 0 := by
  unfold polyline
  simp

private lemma polyline_one {k : ℕ} (q : Fin (k + 2) → E2) :
    polyline q ⟨1, right_mem_Icc.mpr zero_le_one⟩ = q (Fin.last (k + 1)) := by
  unfold polyline
  have hfl : ⌊(k : ℝ) + 1⌋₊ = k + 1 := by
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact Nat.floor_natCast (k + 1)
  have hmin : min k (k + 1) = k := Nat.min_eq_left (Nat.le_succ k)
  simp only [one_mul, Nat.cast_add, Nat.cast_one, hfl, hmin]
  have hr : ((k : ℝ) + 1) - (k : ℝ) = 1 := by ring
  rw [hr]
  simp [Fin.last]

private noncomputable def vertexPt {m : ℕ} {G : SimpleGraph (Fin m)} (v : Fin m) :
    GraphReal m G :=
  ⟨fun w => if w = v then 1 else 0,
    fun w => by dsimp only; split_ifs <;> norm_num,
    by simp,
    ⟨v, v, Or.inl rfl, fun w hw => by
      dsimp only at hw
      by_contra hne
      push Not at hne
      exact hw (if_neg hne.1)⟩⟩

private lemma affineGraphMap_vertexPt {m : ℕ} {G : SimpleGraph (Fin m)}
    (p : Fin m → E2) (v : Fin m) :
    affineGraphMap (G := G) p (vertexPt v) = p v := by
  change (∑ w : Fin m, (if w = v then (1 : ℝ) else 0) • p w) = p v
  rw [Finset.sum_eq_single v]
  · simp
  · intro w _ hw; simp [hw]
  · intro h; exact absurd (Finset.mem_univ v) h

private noncomputable def edgePt {m : ℕ} {G : SimpleGraph (Fin m)} {u v : Fin m}
    (huv : G.Adj u v) (t : Set.Icc (0 : ℝ) 1) : GraphReal m G :=
  ⟨fun w => if w = u then 1 - t.1 else if w = v then t.1 else 0,
    fun w => by
      dsimp only
      have h0 : 0 ≤ t.1 := t.2.1
      have h1 : t.1 ≤ 1 := t.2.2
      split_ifs <;> linarith,
    by
      have hne : u ≠ v := huv.ne
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      rw [if_pos rfl]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩)]
      rw [if_neg hne.symm, if_pos rfl]
      have hzero : ∑ w ∈ (Finset.univ.erase u).erase v,
          (if w = u then 1 - t.1 else if w = v then t.1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun w hw => ?_
        have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
        have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        rw [if_neg hwu, if_neg hwv]
      rw [hzero]
      ring,
    ⟨u, v, Or.inr huv, fun w hw => by
      dsimp only at hw
      by_contra hne
      push Not at hne
      rw [if_neg hne.1, if_neg hne.2] at hw
      exact hw rfl⟩⟩

private lemma edgePt_zero {m : ℕ} {G : SimpleGraph (Fin m)} {u v : Fin m}
    (huv : G.Adj u v) :
    edgePt huv ⟨0, left_mem_Icc.mpr zero_le_one⟩ = vertexPt u := by
  apply Subtype.ext
  funext w
  change (if w = u then (1 : ℝ) - 0 else if w = v then 0 else 0) = if w = u then 1 else 0
  split_ifs <;> norm_num

private lemma edgePt_one {m : ℕ} {G : SimpleGraph (Fin m)} {u v : Fin m}
    (huv : G.Adj u v) :
    edgePt huv ⟨1, right_mem_Icc.mpr zero_le_one⟩ = vertexPt v := by
  apply Subtype.ext
  funext w
  have hne : u ≠ v := huv.ne
  change (if w = u then (1 : ℝ) - 1 else if w = v then 1 else 0) = if w = v then 1 else 0
  by_cases hwu : w = u
  · subst hwu
    rw [if_pos rfl, if_neg hne]
    norm_num
  · rw [if_neg hwu]

private lemma affineGraphMap_edgePt {m : ℕ} {G : SimpleGraph (Fin m)} {u v : Fin m}
    (p : Fin m → E2) (huv : G.Adj u v) (t : Set.Icc (0 : ℝ) 1) :
    affineGraphMap (G := G) p (edgePt huv t) = (1 - t.1) • p u + t.1 • p v := by
  have hne : u ≠ v := huv.ne
  change (∑ w : Fin m, (if w = u then 1 - t.1 else if w = v then t.1 else 0) • p w) =
    (1 - t.1) • p u + t.1 • p v
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  rw [if_pos rfl]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩)]
  rw [if_neg hne.symm, if_pos rfl]
  have hzero : ∑ w ∈ (Finset.univ.erase u).erase v,
      (if w = u then 1 - t.1 else if w = v then t.1 else 0) • p w = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
    rw [if_neg hwu, if_neg hwv, zero_smul]
  rw [hzero, add_zero]

private lemma isEmbedding_edgePt {m : ℕ} {G : SimpleGraph (Fin m)} {u v : Fin m}
    (huv : G.Adj u v) : Topology.IsEmbedding (edgePt huv) := by
  have hval : Continuous (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) := continuous_subtype_val
  have hcont : Continuous (edgePt huv) := by
    refine Continuous.subtype_mk (continuous_pi fun w => ?_) _
    change Continuous (fun t : Set.Icc (0 : ℝ) 1 => if w = u then 1 - t.1 else if w = v then t.1 else 0)
    by_cases hwu : w = u
    · simp only [if_pos hwu]
      exact continuous_const.sub hval
    · by_cases hwv : w = v
      · simp only [if_neg hwu, if_pos hwv]
        exact hval
      · simp only [if_neg hwu, if_neg hwv]
        exact continuous_const
  have hinj : Function.Injective (edgePt huv) := by
    intro s t hst
    have h1 := congrArg (fun x : GraphReal m G => x.1 v) hst
    change (if v = u then 1 - s.1 else if v = v then s.1 else 0) =
      (if v = u then 1 - t.1 else if v = v then t.1 else 0) at h1
    rw [if_neg huv.ne.symm, if_pos rfl, if_neg huv.ne.symm, if_pos rfl] at h1
    exact Subtype.ext h1
  exact (hcont.isClosedEmbedding hinj).isEmbedding

/-! ### Explicit Affine Alignment and Diamond Reparameterization Homeomorphism -/

/-- Invertible affine map sending `a ↦ (0, 0)` and `b ↦ (1, 0)`. -/
private noncomputable def alignHomeo {a b : E2} (hab : a ≠ b) : E2 ≃ₜ E2 :=
  let d0 : ℝ := b 0 - a 0
  let d1 : ℝ := b 1 - a 1
  let r2 : ℝ := d0 ^ 2 + d1 ^ 2
  have hr2 : r2 ≠ 0 := by
    intro h
    have h0 : d0 = 0 := by nlinarith [sq_nonneg d0, sq_nonneg d1]
    have h1 : d1 = 0 := by nlinarith [sq_nonneg d0, sq_nonneg d1]
    apply hab
    apply e2_ext
    · linarith
    · linarith
  { toFun := fun w =>
      mkE2 (((w 0 - a 0) * d0 + (w 1 - a 1) * d1) / r2)
           ((-(w 0 - a 0) * d1 + (w 1 - a 1) * d0) / r2)
    invFun := fun z =>
      mkE2 (a 0 + z 0 * d0 - z 1 * d1)
           (a 1 + z 0 * d1 + z 1 * d0)
    left_inv := fun w => by
      apply e2_ext
      · change a 0 + (((w 0 - a 0) * d0 + (w 1 - a 1) * d1) / r2) * d0 -
          ((-(w 0 - a 0) * d1 + (w 1 - a 1) * d0) / r2) * d1 = w 0
        field_simp [hr2]
        dsimp only [r2]
        ring
      · change a 1 + (((w 0 - a 0) * d0 + (w 1 - a 1) * d1) / r2) * d1 +
          ((-(w 0 - a 0) * d1 + (w 1 - a 1) * d0) / r2) * d0 = w 1
        field_simp [hr2]
        dsimp only [r2]
        ring
    right_inv := fun z => by
      apply e2_ext
      · change (((a 0 + z 0 * d0 - z 1 * d1 - a 0) * d0 +
          (a 1 + z 0 * d1 + z 1 * d0 - a 1) * d1) / r2) = z 0
        field_simp [hr2]
        dsimp only [r2]
        ring
      · change ((-(a 0 + z 0 * d0 - z 1 * d1 - a 0) * d1 +
          (a 1 + z 0 * d1 + z 1 * d0 - a 1) * d0) / r2) = z 1
        field_simp [hr2]
        dsimp only [r2]
        ring
    continuous_toFun := by
      refine continuous_mkE2 ?_ ?_
      · exact (((((continuous_e2_coord 0).sub continuous_const).mul continuous_const).add
          (((continuous_e2_coord 1).sub continuous_const).mul continuous_const)).div_const r2)
      · exact (((((continuous_e2_coord 0).sub continuous_const).neg.mul continuous_const).add
          (((continuous_e2_coord 1).sub continuous_const).mul continuous_const)).div_const r2)
    continuous_invFun := by
      refine continuous_mkE2 ?_ ?_
      · exact ((continuous_const.add ((continuous_e2_coord 0).mul continuous_const)).sub
          ((continuous_e2_coord 1).mul continuous_const))
      · exact ((continuous_const.add ((continuous_e2_coord 0).mul continuous_const)).add
          ((continuous_e2_coord 1).mul continuous_const)) }

private lemma alignHomeo_fst {a b : E2} (hab : a ≠ b) :
    alignHomeo hab a = mkE2 0 0 := by
  apply e2_ext <;> simp [alignHomeo, mkE2]

private lemma alignHomeo_snd {a b : E2} (hab : a ≠ b) :
    alignHomeo hab b = mkE2 1 0 := by
  have hr2 : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 ≠ 0 := by
    intro h
    have h0 : b 0 - a 0 = 0 := by nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)]
    have h1 : b 1 - a 1 = 0 := by nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)]
    exact hab (e2_ext (by linarith) (by linarith))
  apply e2_ext
  · change ((b 0 - a 0) * (b 0 - a 0) + (b 1 - a 1) * (b 1 - a 1)) /
      ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) = 1
    field_simp [hr2]
  · change (-(b 0 - a 0) * (b 1 - a 1) + (b 1 - a 1) * (b 0 - a 0)) /
      ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) = 0
    ring

private lemma alignHomeo_affine_sum {a b : E2} (hab : a ≠ b) {ι : Type*}
    (s : Finset ι) (w : ι → ℝ) (q : ι → E2) (hw : ∑ i ∈ s, w i = 1) :
    alignHomeo hab (∑ i ∈ s, w i • q i) = ∑ i ∈ s, w i • alignHomeo hab (q i) := by
  have hsum_coord : ∀ c : Fin 2, (∑ i ∈ s, w i • q i) c = ∑ i ∈ s, w i * q i c := by
    intro c
    simp [Finset.sum_apply, smul_eq_mul]
  have hsum_rhs : ∀ c : Fin 2,
      (∑ i ∈ s, w i • alignHomeo hab (q i)) c = ∑ i ∈ s, w i * alignHomeo hab (q i) c := by
    intro c
    simp [Finset.sum_apply, smul_eq_mul]
  let d0 : ℝ := b 0 - a 0
  let d1 : ℝ := b 1 - a 1
  let r2 : ℝ := d0 ^ 2 + d1 ^ 2
  apply e2_ext
  · rw [hsum_rhs 0]
    change (((∑ i ∈ s, w i • q i) 0 - a 0) * d0 + ((∑ i ∈ s, w i • q i) 1 - a 1) * d1) / r2 =
      ∑ i ∈ s, w i * (((q i 0 - a 0) * d0 + (q i 1 - a 1) * d1) / r2)
    rw [hsum_coord 0, hsum_coord 1]
    have h1 : (∑ i ∈ s, w i * q i 0) - a 0 = ∑ i ∈ s, w i * (q i 0 - a 0) := by
      calc (∑ i ∈ s, w i * q i 0) - a 0
          = (∑ i ∈ s, w i * q i 0) - (∑ i ∈ s, w i) * a 0 := by rw [hw, one_mul]
        _ = (∑ i ∈ s, w i * q i 0) - ∑ i ∈ s, w i * a 0 := by rw [Finset.sum_mul]
        _ = ∑ i ∈ s, (w i * q i 0 - w i * a 0) := by rw [Finset.sum_sub_distrib]
        _ = ∑ i ∈ s, w i * (q i 0 - a 0) := by refine Finset.sum_congr rfl fun i _ => by ring
    have h2 : (∑ i ∈ s, w i * q i 1) - a 1 = ∑ i ∈ s, w i * (q i 1 - a 1) := by
      calc (∑ i ∈ s, w i * q i 1) - a 1
          = (∑ i ∈ s, w i * q i 1) - (∑ i ∈ s, w i) * a 1 := by rw [hw, one_mul]
        _ = (∑ i ∈ s, w i * q i 1) - ∑ i ∈ s, w i * a 1 := by rw [Finset.sum_mul]
        _ = ∑ i ∈ s, (w i * q i 1 - w i * a 1) := by rw [Finset.sum_sub_distrib]
        _ = ∑ i ∈ s, w i * (q i 1 - a 1) := by refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  · rw [hsum_rhs 1]
    change (-((∑ i ∈ s, w i • q i) 0 - a 0) * d1 + ((∑ i ∈ s, w i • q i) 1 - a 1) * d0) / r2 =
      ∑ i ∈ s, w i * ((-(q i 0 - a 0) * d1 + (q i 1 - a 1) * d0) / r2)
    rw [hsum_coord 0, hsum_coord 1]
    have h1 : (∑ i ∈ s, w i * q i 0) - a 0 = ∑ i ∈ s, w i * (q i 0 - a 0) := by
      calc (∑ i ∈ s, w i * q i 0) - a 0
          = (∑ i ∈ s, w i * q i 0) - (∑ i ∈ s, w i) * a 0 := by rw [hw, one_mul]
        _ = (∑ i ∈ s, w i * q i 0) - ∑ i ∈ s, w i * a 0 := by rw [Finset.sum_mul]
        _ = ∑ i ∈ s, (w i * q i 0 - w i * a 0) := by rw [Finset.sum_sub_distrib]
        _ = ∑ i ∈ s, w i * (q i 0 - a 0) := by refine Finset.sum_congr rfl fun i _ => by ring
    have h2 : (∑ i ∈ s, w i * q i 1) - a 1 = ∑ i ∈ s, w i * (q i 1 - a 1) := by
      calc (∑ i ∈ s, w i * q i 1) - a 1
          = (∑ i ∈ s, w i * q i 1) - (∑ i ∈ s, w i) * a 1 := by rw [hw, one_mul]
        _ = (∑ i ∈ s, w i * q i 1) - ∑ i ∈ s, w i * a 1 := by rw [Finset.sum_mul]
        _ = ∑ i ∈ s, (w i * q i 1 - w i * a 1) := by rw [Finset.sum_sub_distrib]
        _ = ∑ i ∈ s, w i * (q i 1 - a 1) := by refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2, ← Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring

private lemma alignHomeo_seg {a b : E2} (hab : a ≠ b) (t : ℝ) :
    alignHomeo hab ((1 - t) • a + t • b) = mkE2 t 0 := by
  have hsum : (∑ i : Fin 2, (![1 - t, t] i) • (![a, b] i)) = (1 - t) • a + t • b := by
    simp [Fin.sum_univ_two]
  have hw : ∑ i : Fin 2, (![1 - t, t] i) = 1 := by
    simp [Fin.sum_univ_two]
  rw [← hsum, alignHomeo_affine_sum hab _ _ _ hw]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    alignHomeo_fst, alignHomeo_snd]
  apply e2_ext
  · change (1 - t) * 0 + t * 1 = t; ring
  · change (1 - t) * 0 + t * 0 = 0; ring

/-- Horizontal-slice diamond reparameterization map on `ℝ²`. -/
private noncomputable def diamondFun (δ : ℝ) (_hδ : 0 < δ)
    (ψ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1) (z : E2) : E2 :=
  let s : ℝ := |z 1| / δ
  if h : s < 1 / 2 ∧ s ≤ z 0 ∧ z 0 ≤ 1 - s then
    have hpos : 0 < 1 - 2 * s := by linarith [h.1]
    have hu0 : 0 ≤ (z 0 - s) / (1 - 2 * s) := div_nonneg (by linarith [h.2.1]) hpos.le
    have hu1 : (z 0 - s) / (1 - 2 * s) ≤ 1 := (div_le_one hpos).mpr (by linarith [h.2.2])
    mkE2 (s + (1 - 2 * s) * (ψ ⟨(z 0 - s) / (1 - 2 * s), hu0, hu1⟩).1) (z 1)
  else
    z

private lemma diamondFun_snd (δ : ℝ) (hδ : 0 < δ)
    (ψ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1) (z : E2) :
    diamondFun δ hδ ψ z 1 = z 1 := by
  unfold diamondFun
  dsimp only
  split_ifs
  · rfl
  · rfl

private lemma diamondFun_inv (δ : ℝ) (hδ : 0 < δ)
    (ψ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1) (z : E2) :
    diamondFun δ hδ ψ.symm (diamondFun δ hδ ψ z) = z := by
  unfold diamondFun
  dsimp only
  split_ifs with h1 h2
  · set s : ℝ := |z 1| / δ
    have hpos : 0 < 1 - 2 * s := by linarith [h1.1]
    have hne : 1 - 2 * s ≠ 0 := hpos.ne'
    set u0 : Set.Icc (0 : ℝ) 1 := ⟨(z 0 - s) / (1 - 2 * s),
      div_nonneg (by linarith [h1.2.1]) hpos.le,
      (div_le_one hpos).mpr (by linarith [h1.2.2])⟩
    set v : ℝ := (ψ u0).1
    apply e2_ext
    · change s + (1 - 2 * s) * (ψ.symm ⟨(s + (1 - 2 * s) * v - s) / (1 - 2 * s), _⟩).1 = z 0
      have harg : (s + (1 - 2 * s) * v - s) / (1 - 2 * s) = v := by
        rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hne]
      have hmem : (s + (1 - 2 * s) * v - s) / (1 - 2 * s) ∈ Set.Icc (0 : ℝ) 1 := by
        rw [harg]; exact (ψ u0).2
      have hsub : (⟨(s + (1 - 2 * s) * v - s) / (1 - 2 * s), hmem⟩ : Set.Icc (0 : ℝ) 1) = ψ u0 :=
        Subtype.ext harg
      rw [hsub, ψ.symm_apply_apply]
      change s + (1 - 2 * s) * ((z 0 - s) / (1 - 2 * s)) = z 0
      rw [mul_div_cancel₀ _ hne]
      ring
    · rfl
  · exfalso
    apply h2
    have hpos : 0 < 1 - 2 * (|z 1| / δ) := by linarith [h1.1]
    set u := ψ ⟨(z 0 - |z 1| / δ) / (1 - 2 * (|z 1| / δ)),
      div_nonneg (by linarith [h1.2.1]) hpos.le,
      (div_le_one hpos).mpr (by linarith [h1.2.2])⟩
    have hu0 : 0 ≤ u.1 := u.2.1
    have hu1 : u.1 ≤ 1 := u.2.2
    refine ⟨h1.1, ?_, ?_⟩
    · change |z 1| / δ ≤ |z 1| / δ + (1 - 2 * (|z 1| / δ)) * u.1
      nlinarith
    · change |z 1| / δ + (1 - 2 * (|z 1| / δ)) * u.1 ≤ 1 - |z 1| / δ
      nlinarith
  · rfl

private lemma continuous_diamondFun (δ : ℝ) (hδ : 0 < δ)
    (ψ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1)
    (hψ0 : ψ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨0, left_mem_Icc.mpr zero_le_one⟩)
    (hψ1 : ψ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ⟨1, right_mem_Icc.mpr zero_le_one⟩) :
    Continuous (diamondFun δ hδ ψ) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  let s₀ : ℝ := |z₀ 1| / δ
  -- First prove coordinate-wise continuity via `continuousAt_pi` / `mkE2`
  have hcoord1 : ContinuousAt (fun z : E2 => diamondFun δ hδ ψ z 1) z₀ := by
    have heq : (fun z : E2 => diamondFun δ hδ ψ z 1) = (fun z : E2 => z 1) := by
      funext z; exact diamondFun_snd δ hδ ψ z
    rw [heq]
    exact (continuous_e2_coord 1).continuousAt
  -- Helper: clamp `u` to `[0, 1]` via `projIcc`
  let clamp : ℝ → Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one
  have hclamp_cont : Continuous clamp := continuous_projIcc
  have hclamp_eq : ∀ {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1),
      clamp x = ⟨x, h0, h1⟩ := fun h0 h1 => Set.projIcc_of_mem zero_le_one ⟨h0, h1⟩
  have hcoord0 : ContinuousAt (fun z : E2 => diamondFun δ hδ ψ z 0) z₀ := by
    by_cases hs : s₀ < 1 / 2
    · -- On the open neighborhood `{z | |z 1| / δ < 1 / 2}`, `diamondFun z 0` agrees with
      -- the continuous function `g z = s + (1 - 2*s) * (ψ (clamp ((z 0 - s)/(1 - 2*s)))).1`
      -- on the closed strip `{s ≤ z 0 ≤ 1 - s}` and with `z 0` outside, matching on the boundary.
      let g : E2 → ℝ := fun z =>
        let s := |z 1| / δ
        let u := clamp ((z 0 - s) / (1 - 2 * s))
        if z 0 < s then z 0 else if 1 - s < z 0 then z 0 else s + (1 - 2 * s) * (ψ u).1
      have hagree : ∀ᶠ z in 𝓝 z₀, diamondFun δ hδ ψ z 0 = g z := by
        have hopen : IsOpen {z : E2 | |z 1| / δ < 1 / 2} :=
          isOpen_lt ((continuous_abs.comp (continuous_e2_coord 1)).div_const δ) continuous_const
        filter_upwards [hopen.mem_nhds hs] with z hz
        unfold diamondFun
        dsimp only [g]
        by_cases hlt : z 0 < |z 1| / δ
        · rw [dif_neg (by intro h; linarith [h.2.1]), if_pos hlt]
        · push Not at hlt
          by_cases hgt : 1 - |z 1| / δ < z 0
          · rw [dif_neg (by intro h; linarith [h.2.2]), if_neg (not_lt.mpr hlt), if_pos hgt]
          · push Not at hgt
            rw [dif_pos ⟨hz, hlt, hgt⟩, if_neg (not_lt.mpr hlt), if_neg (not_lt.mpr hgt)]
            have hpos : 0 < 1 - 2 * (|z 1| / δ) := by linarith
            have hu0 : 0 ≤ (z 0 - |z 1| / δ) / (1 - 2 * (|z 1| / δ)) :=
              div_nonneg (by linarith) hpos.le
            have hu1 : (z 0 - |z 1| / δ) / (1 - 2 * (|z 1| / δ)) ≤ 1 :=
              (div_le_one hpos).mpr (by linarith)
            rw [hclamp_eq hu0 hu1]
            rfl
      rw [continuousAt_congr hagree]
      -- Now rewrite `g z` as `z 0 + (1 - 2*s) * ((ψ (clamp ((z 0 - s)/(1 - 2*s)))).1 - (clamp ((z 0 - s)/(1 - 2*s))).1)`
      -- which is manifestly continuous whenever `1 - 2*s ≠ 0`!
      let g' : E2 → ℝ := fun z =>
        let s := |z 1| / δ
        let u := clamp ((z 0 - s) / (1 - 2 * s))
        z 0 + (1 - 2 * s) * ((ψ u).1 - u.1)
      have hg_eq : ∀ᶠ z in 𝓝 z₀, g z = g' z := by
        have hopen : IsOpen {z : E2 | |z 1| / δ < 1 / 2} :=
          isOpen_lt ((continuous_abs.comp (continuous_e2_coord 1)).div_const δ) continuous_const
        filter_upwards [hopen.mem_nhds hs] with z hz
        have hpos : 0 < 1 - 2 * (|z 1| / δ) := by linarith
        have hne : 1 - 2 * (|z 1| / δ) ≠ 0 := hpos.ne'
        dsimp only [g, g']
        by_cases hlt : z 0 < |z 1| / δ
        · rw [if_pos hlt]
          have hneg : (z 0 - |z 1| / δ) / (1 - 2 * (|z 1| / δ)) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
          have hcl : clamp ((z 0 - |z 1| / δ) / (1 - 2 * (|z 1| / δ))) =
              ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Set.projIcc_of_le_left zero_le_one hneg
          rw [hcl, hψ0]
          ring
        · push Not at hlt
          by_cases hgt : 1 - |z 1| / δ < z 0
          · rw [if_neg (not_lt.mpr hlt), if_pos hgt]
            have hge1 : 1 ≤ (z 0 - |z 1| / δ) / (1 - 2 * (|z 1| / δ)) :=
              (one_le_div hpos).mpr (by linarith)
            have hcl : clamp ((z 0 - |z 1| / δ) / (1 - 2 * (|z 1| / δ))) =
                ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Set.projIcc_of_right_le zero_le_one hge1
            rw [hcl, hψ1]
            ring
          · push Not at hgt
            rw [if_neg (not_lt.mpr hlt), if_neg (not_lt.mpr hgt)]
            set s : ℝ := |z 1| / δ
            have hu0 : 0 ≤ (z 0 - s) / (1 - 2 * s) :=
              div_nonneg (by linarith) hpos.le
            have hu1 : (z 0 - s) / (1 - 2 * s) ≤ 1 :=
              (div_le_one hpos).mpr (by linarith)
            rw [hclamp_eq hu0 hu1]
            set v : ℝ := (ψ ⟨(z 0 - s) / (1 - 2 * s), hu0, hu1⟩).1
            change s + (1 - 2 * s) * v = z 0 + (1 - 2 * s) * (v - (z 0 - s) / (1 - 2 * s))
            rw [mul_sub, mul_div_cancel₀ _ hne]
            ring
      rw [continuousAt_congr hg_eq]
      have hne0 : 1 - 2 * (|z₀ 1| / δ) ≠ 0 := by linarith
      have hs_cont : ContinuousAt (fun z : E2 => |z 1| / δ) z₀ :=
        ((continuous_abs.comp (continuous_e2_coord 1)).div_const δ).continuousAt
      have hden_cont : ContinuousAt (fun z : E2 => 1 - 2 * (|z 1| / δ)) z₀ :=
        continuousAt_const.sub (continuousAt_const.mul hs_cont)
      have hnum_cont : ContinuousAt (fun z : E2 => z 0 - |z 1| / δ) z₀ :=
        (continuous_e2_coord 0).continuousAt.sub hs_cont
      have hq_cont : ContinuousAt (fun z : E2 => (z 0 - |z 1| / δ) / (1 - 2 * (|z 1| / δ))) z₀ :=
        hnum_cont.div hden_cont hne0
      have hu_cont : ContinuousAt (fun z : E2 => clamp ((z 0 - |z 1| / δ) / (1 - 2 * (|z 1| / δ)))) z₀ :=
        hclamp_cont.continuousAt.comp hq_cont
      have hψu_cont : ContinuousAt
          (fun z : E2 => (ψ (clamp ((z 0 - |z 1| / δ) / (1 - 2 * (|z 1| / δ))))).1) z₀ :=
        (continuous_subtype_val.comp ψ.continuous).continuousAt.comp hu_cont
      have hu1_cont : ContinuousAt
          (fun z : E2 => (clamp ((z 0 - |z 1| / δ) / (1 - 2 * (|z 1| / δ)))).1) z₀ :=
        continuous_subtype_val.continuousAt.comp hu_cont
      exact (continuous_e2_coord 0).continuousAt.add (hden_cont.mul (hψu_cont.sub hu1_cont))
    · -- Case `s₀ ≥ 1 / 2`: `diamondFun z₀ 0 = z₀ 0`, and for every `z`,
      -- `|diamondFun z 0 - z 0| ≤ max 0 (1 - 2 * (|z 1| / δ)) → 0` as `z → z₀`!
      push Not at hs
      have hval0 : diamondFun δ hδ ψ z₀ 0 = z₀ 0 := by
        unfold diamondFun
        rw [dif_neg (by intro h; linarith [h.1])]
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hcont_s : ContinuousAt (fun z : E2 => |z 1| / δ) z₀ :=
        ((continuous_abs.comp (continuous_e2_coord 1)).div_const δ).continuousAt
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.continuousAt_iff.mp hcont_s (ε / 4) (by linarith)
      obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.mp (continuous_e2_coord 0).continuousAt
        (ε / 2) (by linarith)
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun z hz => ?_⟩
      rw [hval0, Real.dist_eq]
      have hz₁ : dist (|z 1| / δ) s₀ < ε / 4 := hball₁ (lt_of_lt_of_le hz (min_le_left _ _))
      have hz₂ : |z 0 - z₀ 0| < ε / 2 := by
        simpa [Real.dist_eq] using hball₂ (lt_of_lt_of_le hz (min_le_right _ _))
      have hdiff : |diamondFun δ hδ ψ z 0 - z 0| ≤ ε / 2 := by
        unfold diamondFun
        dsimp only
        split_ifs with h
        · have hpos : 0 < 1 - 2 * (|z 1| / δ) := by linarith [h.1]
          set u := ψ ⟨(z 0 - |z 1| / δ) / (1 - 2 * (|z 1| / δ)),
            div_nonneg (by linarith [h.2.1]) hpos.le,
            (div_le_one hpos).mpr (by linarith [h.2.2])⟩
          have hu0 : 0 ≤ u.1 := u.2.1
          have hu1 : u.1 ≤ 1 := u.2.2
          have hlo : |z 1| / δ ≤ |z 1| / δ + (1 - 2 * (|z 1| / δ)) * u.1 := by nlinarith
          have hhi : |z 1| / δ + (1 - 2 * (|z 1| / δ)) * u.1 ≤ 1 - |z 1| / δ := by nlinarith
          have hs_close : 1 - 2 * (|z 1| / δ) < ε / 2 := by
            rw [Real.dist_eq] at hz₁
            have := (abs_lt.mp hz₁).1
            linarith
          change |(|z 1| / δ + (1 - 2 * (|z 1| / δ)) * u.1) - z 0| ≤ ε / 2
          rw [abs_le]
          constructor <;> linarith [h.2.1, h.2.2]
        · rw [sub_self, abs_zero]; linarith
      calc |diamondFun δ hδ ψ z 0 - z₀ 0|
          = |(diamondFun δ hδ ψ z 0 - z 0) + (z 0 - z₀ 0)| := by ring_nf
        _ ≤ |diamondFun δ hδ ψ z 0 - z 0| + |z 0 - z₀ 0| := abs_add_le _ _
        _ < ε / 2 + ε / 2 := by linarith
        _ = ε := by ring
  have hcomp : (fun z : E2 => mkE2 (diamondFun δ hδ ψ z 0) (diamondFun δ hδ ψ z 1)) =
      diamondFun δ hδ ψ := by
    funext z
    apply e2_ext <;> rfl
  rw [← hcomp]
  have hpi : ContinuousAt (fun z : E2 => ![diamondFun δ hδ ψ z 0, diamondFun δ hδ ψ z 1]) z₀ := by
    rw [continuousAt_pi]
    intro i
    fin_cases i
    · exact hcoord0
    · exact hcoord1
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).continuousAt).comp hpi

private noncomputable def diamondHomeo (δ : ℝ) (hδ : 0 < δ)
    (ψ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1)
    (hψ0 : ψ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨0, left_mem_Icc.mpr zero_le_one⟩)
    (hψ1 : ψ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ⟨1, right_mem_Icc.mpr zero_le_one⟩) :
    E2 ≃ₜ E2 where
  toFun := diamondFun δ hδ ψ
  invFun := diamondFun δ hδ ψ.symm
  left_inv := diamondFun_inv δ hδ ψ
  right_inv := fun z => by
    simpa using diamondFun_inv δ hδ ψ.symm z
  continuous_toFun := continuous_diamondFun δ hδ ψ hψ0 hψ1
  continuous_invFun := continuous_diamondFun δ hδ ψ.symm
    (by apply ψ.injective; rw [ψ.apply_symm_apply, hψ0])
    (by apply ψ.injective; rw [ψ.apply_symm_apply, hψ1])

private lemma diamondHomeo_on_axis (δ : ℝ) (hδ : 0 < δ)
    (ψ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1)
    (hψ0 : ψ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨0, left_mem_Icc.mpr zero_le_one⟩)
    (hψ1 : ψ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ⟨1, right_mem_Icc.mpr zero_le_one⟩)
    (t : Set.Icc (0 : ℝ) 1) :
    diamondHomeo δ hδ ψ hψ0 hψ1 (mkE2 t.1 0) = mkE2 (ψ t).1 0 := by
  change diamondFun δ hδ ψ (mkE2 t.1 0) = mkE2 (ψ t).1 0
  unfold diamondFun
  have hs : |mkE2 t.1 0 1| / δ = 0 := by simp [mkE2]
  have hcond : |mkE2 t.1 0 1| / δ < 1 / 2 ∧
      |mkE2 t.1 0 1| / δ ≤ mkE2 t.1 0 0 ∧ mkE2 t.1 0 0 ≤ 1 - |mkE2 t.1 0 1| / δ := by
    rw [hs, mkE2_zero]
    exact ⟨by norm_num, t.2.1, by linarith [t.2.2]⟩
  rw [dif_pos hcond]
  apply e2_ext
  · have hpos : 0 < 1 - 2 * (|mkE2 t.1 0 1| / δ) := by linarith [hcond.1]
    have hu0 : 0 ≤ (mkE2 t.1 0 0 - |mkE2 t.1 0 1| / δ) / (1 - 2 * (|mkE2 t.1 0 1| / δ)) :=
      div_nonneg (by linarith [hcond.2.1]) hpos.le
    have hu1 : (mkE2 t.1 0 0 - |mkE2 t.1 0 1| / δ) / (1 - 2 * (|mkE2 t.1 0 1| / δ)) ≤ 1 :=
      (div_le_one hpos).mpr (by linarith [hcond.2.2])
    change |mkE2 t.1 0 1| / δ + (1 - 2 * (|mkE2 t.1 0 1| / δ)) *
      (ψ ⟨(mkE2 t.1 0 0 - |mkE2 t.1 0 1| / δ) / (1 - 2 * (|mkE2 t.1 0 1| / δ)), hu0, hu1⟩).1 =
      (ψ t).1
    have harg : (⟨(mkE2 t.1 0 0 - |mkE2 t.1 0 1| / δ) / (1 - 2 * (|mkE2 t.1 0 1| / δ)),
        hu0, hu1⟩ : Set.Icc (0 : ℝ) 1) = t := by
      apply Subtype.ext
      change (mkE2 t.1 0 0 - |mkE2 t.1 0 1| / δ) / (1 - 2 * (|mkE2 t.1 0 1| / δ)) = t.1
      rw [hs, mkE2_zero]
      ring
    rw [harg, hs]
    ring
  · rfl

private lemma diamondHomeo_fix_outside (δ : ℝ) (hδ : 0 < δ)
    (ψ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1)
    (hψ0 : ψ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨0, left_mem_Icc.mpr zero_le_one⟩)
    (hψ1 : ψ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ⟨1, right_mem_Icc.mpr zero_le_one⟩)
    {z : E2}
    (hz : z 0 ≤ 0 ∨ 1 ≤ z 0 ∨ δ * min (z 0) (1 - z 0) ≤ |z 1|) :
    diamondHomeo δ hδ ψ hψ0 hψ1 z = z := by
  change diamondFun δ hδ ψ z = z
  unfold diamondFun
  dsimp only
  split_ifs with h
  · -- Only boundary cases `z 0 = s` or `z 0 = 1 - s` can enter here; both evaluate to `z`
    have hpos : 0 < 1 - 2 * (|z 1| / δ) := by linarith [h.1]
    have hs0 : 0 ≤ |z 1| / δ := div_nonneg (abs_nonneg _) hδ.le
    have hbdry : z 0 = |z 1| / δ ∨ z 0 = 1 - |z 1| / δ := by
      rcases hz with hz0 | hz1 | hzd
      · left; linarith [h.2.1]
      · right; linarith [h.2.2]
      · have hle : min (z 0) (1 - z 0) ≤ |z 1| / δ := (le_div_iff₀ hδ).mpr (by linarith)
        rcases le_total (z 0) (1 - z 0) with hm | hm
        · rw [min_eq_left hm] at hle
          left; linarith [h.2.1]
        · rw [min_eq_right hm] at hle
          right; linarith [h.2.2]
    apply e2_ext
    · have hu0 : 0 ≤ (z 0 - |z 1| / δ) / (1 - 2 * (|z 1| / δ)) :=
        div_nonneg (by linarith [h.2.1]) hpos.le
      have hu1 : (z 0 - |z 1| / δ) / (1 - 2 * (|z 1| / δ)) ≤ 1 :=
        (div_le_one hpos).mpr (by linarith [h.2.2])
      rcases hbdry with heq | heq
      · have harg : (⟨(z 0 - |z 1| / δ) / (1 - 2 * (|z 1| / δ)), hu0, hu1⟩ : Set.Icc (0 : ℝ) 1) =
            ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
          apply Subtype.ext
          change (z 0 - |z 1| / δ) / (1 - 2 * (|z 1| / δ)) = 0
          rw [heq]; simp
        change |z 1| / δ + (1 - 2 * (|z 1| / δ)) *
          (ψ ⟨(z 0 - |z 1| / δ) / (1 - 2 * (|z 1| / δ)), hu0, hu1⟩).1 = z 0
        rw [harg, hψ0]
        change |z 1| / δ + (1 - 2 * (|z 1| / δ)) * 0 = z 0
        linarith
      · have harg : (⟨(z 0 - |z 1| / δ) / (1 - 2 * (|z 1| / δ)), hu0, hu1⟩ : Set.Icc (0 : ℝ) 1) =
            ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
          apply Subtype.ext
          change (z 0 - |z 1| / δ) / (1 - 2 * (|z 1| / δ)) = 1
          rw [heq]
          rw [show 1 - |z 1| / δ - |z 1| / δ = 1 - 2 * (|z 1| / δ) by ring, div_self hpos.ne']
        change |z 1| / δ + (1 - 2 * (|z 1| / δ)) *
          (ψ ⟨(z 0 - |z 1| / δ) / (1 - 2 * (|z 1| / δ)), hu0, hu1⟩).1 = z 0
        rw [harg, hψ1]
        change |z 1| / δ + (1 - 2 * (|z 1| / δ)) * 1 = z 0
        linarith
    · rfl
  · rfl

/-! ### Positive Diamond Clearance Around One Straight Edge -/

private lemma exists_diamond_clearance {m : ℕ} {G : SimpleGraph (Fin m)}
    (q : Fin m → E2) {u v : Fin m}
    (hqu : q u = mkE2 0 0) (hqv : q v = mkE2 1 0)
    (hinj : Function.Injective (affineGraphMap (G := G) q))
    (_huv_not : ¬ G.Adj u v)
    (hdisj : ∀ (t : ℝ), 0 < t → t < 1 → mkE2 t 0 ∉ Set.range (affineGraphMap (G := G) q)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x : GraphReal m G,
        let z := affineGraphMap (G := G) q x
        z 0 ≤ 0 ∨ 1 ≤ z 0 ∨ δ * min (z 0) (1 - z 0) ≤ |z 1| := by
  classical
  -- Helper: clearance for a single pair `(a, b)` where `a = b ∨ G.Adj a b`
  have hpair : ∀ (a b : Fin m), (a = b ∨ G.Adj a b) →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ t : Set.Icc (0 : ℝ) 1,
          let z := (1 - t.1) • q a + t.1 • q b
          z 0 ≤ 0 ∨ 1 ≤ z 0 ∨ δ * min (z 0) (1 - z 0) ≤ |z 1| := by
    intro a b hab
    -- First handle the case `a = b` (isolated vertex `q a`)
    by_cases heq : a = b
    · subst heq
      by_cases hband : 0 < q a 0 ∧ q a 0 < 1
      · have hne0 : q a 1 ≠ 0 := by
          intro hz1
          apply hdisj (q a 0) hband.1 hband.2
          refine ⟨vertexPt a, ?_⟩
          rw [affineGraphMap_vertexPt]
          apply e2_ext
          · rfl
          · exact hz1
        refine ⟨|q a 1|, abs_pos.mpr hne0, fun t => ?_⟩
        have hz : (1 - t.1) • q a + t.1 • q a = q a := by
          rw [← add_smul]; norm_num
        dsimp only
        rw [hz]
        right; right
        have hmin : min (q a 0) (1 - q a 0) ≤ 1 := le_trans (min_le_left _ _) hband.2.le
        nlinarith [abs_nonneg (q a 1)]
      · refine ⟨1, zero_lt_one, fun t => ?_⟩
        have hz : (1 - t.1) • q a + t.1 • q a = q a := by
          rw [← add_smul]; norm_num
        dsimp only
        rw [hz]
        by_cases h0 : q a 0 ≤ 0
        · exact Or.inl h0
        · exact Or.inr (Or.inl (by push Not at h0 hband; exact hband h0))
    · -- Now `a ≠ b`, so `G.Adj a b`
      have hadj : G.Adj a b := hab.resolve_left heq
      -- Case 1: `a = u` (then `b ≠ v` since `¬ G.Adj u v`)
      by_cases hau : a = u
      · subst a
        by_cases hbx : q b 0 ≤ 0
        · refine ⟨1, zero_lt_one, fun t => Or.inl ?_⟩
          change (1 - t.1) * q u 0 + t.1 * q b 0 ≤ 0
          rw [hqu, mkE2_zero]
          nlinarith [t.2.1]
        · push Not at hbx
          have hby : q b 1 ≠ 0 := by
            intro hby0
            let s : ℝ := min (1 / 2) (1 / (2 * q b 0))
            have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
            have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
            have hsb_pos : 0 < s * q b 0 := mul_pos hs0 hbx
            have hsb_lt1 : s * q b 0 < 1 := by
              have hle : s ≤ 1 / (2 * q b 0) := min_le_right _ _
              have hmul : s * q b 0 ≤ (1 / (2 * q b 0)) * q b 0 :=
                mul_le_mul_of_nonneg_right hle hbx.le
              have hhalf : (1 / (2 * q b 0)) * q b 0 = 1 / 2 := by field_simp [hbx.ne']
              linarith
            apply hdisj (s * q b 0) hsb_pos hsb_lt1
            refine ⟨edgePt hadj ⟨s, hs0.le, hs1.le⟩, ?_⟩
            rw [affineGraphMap_edgePt]
            apply e2_ext
            · change (1 - s) * q u 0 + s * q b 0 = s * q b 0
              rw [hqu, mkE2_zero]; ring
            · change (1 - s) * q u 1 + s * q b 1 = 0
              rw [hqu, mkE2_one, hby0]; ring
          refine ⟨|q b 1| / q b 0, div_pos (abs_pos.mpr hby) hbx, fun t => ?_⟩
          by_cases ht0 : t.1 = 0
          · left
            change (1 - t.1) * q u 0 + t.1 * q b 0 ≤ 0
            rw [hqu, mkE2_zero, ht0]; norm_num
          · right; right
            have htz0 : ((1 - t.1) • q u + t.1 • q b) 0 = t.1 * q b 0 := by
              change (1 - t.1) * q u 0 + t.1 * q b 0 = t.1 * q b 0
              rw [hqu, mkE2_zero]; ring
            have htz1 : ((1 - t.1) • q u + t.1 • q b) 1 = t.1 * q b 1 := by
              change (1 - t.1) * q u 1 + t.1 * q b 1 = t.1 * q b 1
              rw [hqu, mkE2_one]; ring
            dsimp only
            rw [htz0, htz1, abs_mul, abs_of_nonneg t.2.1]
            have hmin : min (t.1 * q b 0) (1 - t.1 * q b 0) ≤ t.1 * q b 0 := min_le_left _ _
            have hmul := mul_le_mul_of_nonneg_left hmin (div_nonneg (abs_nonneg (q b 1)) hbx.le)
            have hsimp : |q b 1| / q b 0 * (t.1 * q b 0) = t.1 * |q b 1| := by
              field_simp [hbx.ne']
            linarith
      -- Case 2: `b = u` (symmetric to Case 1 via `t ↦ 1 - t`)
      by_cases hbu : b = u
      · subst b
        by_cases hax : q a 0 ≤ 0
        · refine ⟨1, zero_lt_one, fun t => Or.inl ?_⟩
          change (1 - t.1) * q a 0 + t.1 * q u 0 ≤ 0
          rw [hqu, mkE2_zero]
          nlinarith [t.2.2]
        · push Not at hax
          have hay : q a 1 ≠ 0 := by
            intro hay0
            let s : ℝ := min (1 / 2) (1 / (2 * q a 0))
            have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
            have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
            have hsa_pos : 0 < s * q a 0 := mul_pos hs0 hax
            have hsa_lt1 : s * q a 0 < 1 := by
              have hle : s ≤ 1 / (2 * q a 0) := min_le_right _ _
              have hmul : s * q a 0 ≤ (1 / (2 * q a 0)) * q a 0 :=
                mul_le_mul_of_nonneg_right hle hax.le
              have hhalf : (1 / (2 * q a 0)) * q a 0 = 1 / 2 := by field_simp [hax.ne']
              linarith
            apply hdisj (s * q a 0) hsa_pos hsa_lt1
            refine ⟨edgePt hadj.symm ⟨s, hs0.le, hs1.le⟩, ?_⟩
            rw [affineGraphMap_edgePt]
            apply e2_ext
            · change (1 - s) * q u 0 + s * q a 0 = s * q a 0
              rw [hqu, mkE2_zero]; ring
            · change (1 - s) * q u 1 + s * q a 1 = 0
              rw [hqu, mkE2_one, hay0]; ring
          refine ⟨|q a 1| / q a 0, div_pos (abs_pos.mpr hay) hax, fun t => ?_⟩
          have htz0 : ((1 - t.1) • q a + t.1 • q u) 0 = (1 - t.1) * q a 0 := by
            change (1 - t.1) * q a 0 + t.1 * q u 0 = (1 - t.1) * q a 0
            rw [hqu, mkE2_zero]; ring
          have htz1 : ((1 - t.1) • q a + t.1 • q u) 1 = (1 - t.1) * q a 1 := by
            change (1 - t.1) * q a 1 + t.1 * q u 1 = (1 - t.1) * q a 1
            rw [hqu, mkE2_one]; ring
          right; right
          dsimp only
          rw [htz0, htz1, abs_mul, abs_of_nonneg (a := 1 - t.1) (by linarith [t.2.2])]
          have hmin : min ((1 - t.1) * q a 0) (1 - (1 - t.1) * q a 0) ≤ (1 - t.1) * q a 0 :=
            min_le_left _ _
          have hmul := mul_le_mul_of_nonneg_left hmin (div_nonneg (abs_nonneg (q a 1)) hax.le)
          have hsimp : |q a 1| / q a 0 * ((1 - t.1) * q a 0) = (1 - t.1) * |q a 1| := by
            field_simp [hax.ne']
          linarith
      -- Case 3: `a = v`
      by_cases hav : a = v
      · subst a
        by_cases hbx : 1 ≤ q b 0
        · refine ⟨1, zero_lt_one, fun t => Or.inr (Or.inl ?_)⟩
          change 1 ≤ (1 - t.1) * q v 0 + t.1 * q b 0
          rw [hqv, mkE2_zero]
          nlinarith [t.2.1]
        · push Not at hbx
          have hpos1 : 0 < 1 - q b 0 := by linarith
          have hby : q b 1 ≠ 0 := by
            intro hby0
            let s : ℝ := min (1 / 2) (1 / (2 * (1 - q b 0)))
            have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
            have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
            have hsb_lt1 : s * (1 - q b 0) < 1 := by
              have hle : s ≤ 1 / (2 * (1 - q b 0)) := min_le_right _ _
              have hmul : s * (1 - q b 0) ≤ (1 / (2 * (1 - q b 0))) * (1 - q b 0) :=
                mul_le_mul_of_nonneg_right hle hpos1.le
              have hhalf : (1 / (2 * (1 - q b 0))) * (1 - q b 0) = 1 / 2 := by
                field_simp [hpos1.ne']
              linarith
            have hsb_pos : 0 < s * (1 - q b 0) := mul_pos hs0 hpos1
            apply hdisj (1 - s * (1 - q b 0)) (by linarith) (by linarith)
            refine ⟨edgePt hadj ⟨s, hs0.le, hs1.le⟩, ?_⟩
            rw [affineGraphMap_edgePt]
            apply e2_ext
            · change (1 - s) * q v 0 + s * q b 0 = 1 - s * (1 - q b 0)
              rw [hqv, mkE2_zero]; ring
            · change (1 - s) * q v 1 + s * q b 1 = 0
              rw [hqv, mkE2_one, hby0]; ring
          refine ⟨|q b 1| / (1 - q b 0), div_pos (abs_pos.mpr hby) hpos1, fun t => ?_⟩
          have htz0 : ((1 - t.1) • q v + t.1 • q b) 0 = 1 - t.1 * (1 - q b 0) := by
            change (1 - t.1) * q v 0 + t.1 * q b 0 = 1 - t.1 * (1 - q b 0)
            rw [hqv, mkE2_zero]; ring
          have htz1 : ((1 - t.1) • q v + t.1 • q b) 1 = t.1 * q b 1 := by
            change (1 - t.1) * q v 1 + t.1 * q b 1 = t.1 * q b 1
            rw [hqv, mkE2_one]; ring
          right; right
          dsimp only
          rw [htz0, htz1, abs_mul, abs_of_nonneg t.2.1]
          have hmin : min (1 - t.1 * (1 - q b 0)) (1 - (1 - t.1 * (1 - q b 0))) ≤
              t.1 * (1 - q b 0) := by
            have := min_le_right (1 - t.1 * (1 - q b 0)) (1 - (1 - t.1 * (1 - q b 0)))
            linarith
          have hmul := mul_le_mul_of_nonneg_left hmin (div_nonneg (abs_nonneg (q b 1)) hpos1.le)
          have hsimp : |q b 1| / (1 - q b 0) * (t.1 * (1 - q b 0)) = t.1 * |q b 1| := by
            field_simp [hpos1.ne']
          linarith
      -- Case 4: `b = v`
      by_cases hbv : b = v
      · subst b
        by_cases hax : 1 ≤ q a 0
        · refine ⟨1, zero_lt_one, fun t => Or.inr (Or.inl ?_)⟩
          change 1 ≤ (1 - t.1) * q a 0 + t.1 * q v 0
          rw [hqv, mkE2_zero]
          nlinarith [t.2.2]
        · push Not at hax
          have hpos1 : 0 < 1 - q a 0 := by linarith
          have hay : q a 1 ≠ 0 := by
            intro hay0
            let s : ℝ := min (1 / 2) (1 / (2 * (1 - q a 0)))
            have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
            have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
            have hsa_lt1 : s * (1 - q a 0) < 1 := by
              have hle : s ≤ 1 / (2 * (1 - q a 0)) := min_le_right _ _
              have hmul : s * (1 - q a 0) ≤ (1 / (2 * (1 - q a 0))) * (1 - q a 0) :=
                mul_le_mul_of_nonneg_right hle hpos1.le
              have hhalf : (1 / (2 * (1 - q a 0))) * (1 - q a 0) = 1 / 2 := by
                field_simp [hpos1.ne']
              linarith
            have hsa_pos : 0 < s * (1 - q a 0) := mul_pos hs0 hpos1
            apply hdisj (1 - s * (1 - q a 0)) (by linarith) (by linarith)
            refine ⟨edgePt hadj.symm ⟨s, hs0.le, hs1.le⟩, ?_⟩
            rw [affineGraphMap_edgePt]
            apply e2_ext
            · change (1 - s) * q v 0 + s * q a 0 = 1 - s * (1 - q a 0)
              rw [hqv, mkE2_zero]; ring
            · change (1 - s) * q v 1 + s * q a 1 = 0
              rw [hqv, mkE2_one, hay0]; ring
          refine ⟨|q a 1| / (1 - q a 0), div_pos (abs_pos.mpr hay) hpos1, fun t => ?_⟩
          have htz0 : ((1 - t.1) • q a + t.1 • q v) 0 = 1 - (1 - t.1) * (1 - q a 0) := by
            change (1 - t.1) * q a 0 + t.1 * q v 0 = 1 - (1 - t.1) * (1 - q a 0)
            rw [hqv, mkE2_zero]; ring
          have htz1 : ((1 - t.1) • q a + t.1 • q v) 1 = (1 - t.1) * q a 1 := by
            change (1 - t.1) * q a 1 + t.1 * q v 1 = (1 - t.1) * q a 1
            rw [hqv, mkE2_one]; ring
          right; right
          dsimp only
          rw [htz0, htz1, abs_mul, abs_of_nonneg (a := 1 - t.1) (by linarith [t.2.2])]
          have hmin : min (1 - (1 - t.1) * (1 - q a 0)) (1 - (1 - (1 - t.1) * (1 - q a 0))) ≤
              (1 - t.1) * (1 - q a 0) := by
            have := min_le_right (1 - (1 - t.1) * (1 - q a 0))
              (1 - (1 - (1 - t.1) * (1 - q a 0)))
            linarith
          have hmul := mul_le_mul_of_nonneg_left hmin (div_nonneg (abs_nonneg (q a 1)) hpos1.le)
          have hsimp : |q a 1| / (1 - q a 0) * ((1 - t.1) * (1 - q a 0)) = (1 - t.1) * |q a 1| := by
            field_simp [hpos1.ne']
          linarith
      -- Case 5: `{a, b}` is completely disjoint from `{u, v}`
      -- Then the compact set `S = Icc 0 1 × Icc 0 1` has strictly positive minimum distance
      -- between `(1 - t) • q a + t • q b` and `mkE2 s 0`.
      let D : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ :=
        fun p => dist ((1 - p.1.1) • q a + p.1.1 • q b) (mkE2 p.2.1 0)
      have hD_cont : Continuous D := by
        refine Continuous.dist ?_ ?_
        · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            continuous_const).add ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
        · exact continuous_mkE2 (continuous_subtype_val.comp continuous_snd) continuous_const
      have hne_I : (Set.univ : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)).Nonempty :=
        ⟨(⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩), trivial⟩
      obtain ⟨p₀, _, hp₀_min⟩ := isCompact_univ.exists_isMinOn hne_I hD_cont.continuousOn
      have hD_pos : 0 < D p₀ := by
        apply lt_of_le_of_ne dist_nonneg
        intro hzero
        have heq_pt : (1 - p₀.1.1) • q a + p₀.1.1 • q b = mkE2 p₀.2.1 0 :=
          dist_eq_zero.mp hzero.symm
        by_cases hs0 : p₀.2.1 = 0
        · rw [hs0, ← hqu] at heq_pt
          have hinj_eq : edgePt hadj p₀.1 = vertexPt u := by
            apply hinj
            rw [affineGraphMap_edgePt, affineGraphMap_vertexPt, heq_pt]
          have hcu := congrArg (fun x : GraphReal m G => x.1 u) hinj_eq
          change (if u = a then 1 - p₀.1.1 else if u = b then p₀.1.1 else 0) =
            (if u = u then (1 : ℝ) else 0) at hcu
          rw [if_neg (Ne.symm hau), if_neg (Ne.symm hbu), if_pos rfl] at hcu
          norm_num at hcu
        · by_cases hs1 : p₀.2.1 = 1
          · rw [hs1, ← hqv] at heq_pt
            have hinj_eq : edgePt hadj p₀.1 = vertexPt v := by
              apply hinj
              rw [affineGraphMap_edgePt, affineGraphMap_vertexPt, heq_pt]
            have hcv := congrArg (fun x : GraphReal m G => x.1 v) hinj_eq
            change (if v = a then 1 - p₀.1.1 else if v = b then p₀.1.1 else 0) =
              (if v = v then (1 : ℝ) else 0) at hcv
            rw [if_neg (Ne.symm hav), if_neg (Ne.symm hbv), if_pos rfl] at hcv
            norm_num at hcv
          · apply hdisj p₀.2.1 (lt_of_le_of_ne p₀.2.2.1 (Ne.symm hs0))
              (lt_of_le_of_ne p₀.2.2.2 hs1)
            exact ⟨edgePt hadj p₀.1, by rw [affineGraphMap_edgePt, heq_pt]⟩
      refine ⟨D p₀, hD_pos, fun t => ?_⟩
      set z := (1 - t.1) • q a + t.1 • q b
      by_cases hz0 : z 0 ≤ 0
      · exact Or.inl hz0
      · by_cases hz1 : 1 ≤ z 0
        · exact Or.inr (Or.inl hz1)
        · right; right
          push Not at hz0 hz1
          have hdist_ge : D p₀ ≤ D (t, ⟨z 0, hz0.le, hz1.le⟩) := hp₀_min trivial
          have hdist_eq : D (t, ⟨z 0, hz0.le, hz1.le⟩) = |z 1| := by
            change dist z (mkE2 (z 0) 0) = |z 1|
            rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
            simp [mkE2, Real.sqrt_sq_eq_abs]
          rw [hdist_eq] at hdist_ge
          have hmin : min (z 0) (1 - z 0) ≤ 1 := le_trans (min_le_left _ _) hz1.le
          nlinarith
  -- Combine the finitely many positive clearances over all `(a, b) : Fin m × Fin m`
  let deltaOf : Fin m × Fin m → ℝ := fun p =>
    if h : p.1 = p.2 ∨ G.Adj p.1 p.2 then (hpair p.1 p.2 h).choose else 1
  have hdelta_pos : ∀ p : Fin m × Fin m, 0 < deltaOf p := by
    intro p
    dsimp only [deltaOf]
    split_ifs with h
    · exact (hpair p.1 p.2 h).choose_spec.1
    · exact zero_lt_one
  let S : Finset ℝ := insert 1 (Finset.univ.image deltaOf)
  have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
  let δ := S.min' hS_ne
  have hδ_pos : 0 < δ := by
    have hmem : δ ∈ S := Finset.min'_mem S hS_ne
    rcases Finset.mem_insert.mp hmem with h1 | himg
    · rw [h1]; exact zero_lt_one
    · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp himg
      rw [← hp]
      exact hdelta_pos p
  refine ⟨δ, hδ_pos, fun x => ?_⟩
  obtain ⟨a, b, hab, hsupp⟩ := x.2.2.2
  have hδ_le : δ ≤ deltaOf (a, b) :=
    Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hspec := (hpair a b hab).choose_spec.2
  have hdeq : deltaOf (a, b) = (hpair a b hab).choose := dif_pos hab
  rw [hdeq] at hδ_le
  -- Express `affineGraphMap q x` as `(1 - t) • q a + t • q b`
  by_cases heq : a = b
  · subst heq
    have hx_a : x.1 a = 1 := by
      have h1 := x.2.2.1
      rw [Finset.sum_eq_single a] at h1
      · exact h1
      · intro w _ hwa
        by_contra hne
        rcases hsupp w hne with rfl | rfl <;> exact hwa rfl
      · intro h; exact absurd (Finset.mem_univ a) h
    have haff : affineGraphMap (G := G) q x = (1 - (0 : ℝ)) • q a + (0 : ℝ) • q a := by
      simp only [affineGraphMap, sub_zero, one_smul, zero_smul, add_zero]
      rw [Finset.sum_eq_single a]
      · rw [hx_a, one_smul]
      · intro w _ hwa
        have hw0 : x.1 w = 0 := by
          by_contra hne
          rcases hsupp w hne with rfl | rfl <;> exact hwa rfl
        rw [hw0, zero_smul]
      · intro h; exact absurd (Finset.mem_univ a) h
    dsimp only
    rw [haff]
    set z := (1 - (0 : ℝ)) • q a + (0 : ℝ) • q a
    by_cases hz0 : z 0 ≤ 0
    · exact Or.inl hz0
    · by_cases hz1 : 1 ≤ z 0
      · exact Or.inr (Or.inl hz1)
      · right; right
        push Not at hz0 hz1
        have hmin_nn : 0 ≤ min (z 0) (1 - z 0) := le_min hz0.le (by linarith)
        rcases hspec ⟨0, left_mem_Icc.mpr zero_le_one⟩ with h1 | h2 | h3
        · exact absurd h1 (not_le.mpr hz0)
        · exact absurd h2 (not_le.mpr hz1)
        · exact le_trans (mul_le_mul_of_nonneg_right hδ_le hmin_nn) h3
  · have hsum_ab : x.1 a + x.1 b = 1 := by
      have h1 := x.2.2.1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ b⟩)] at h1
      have hzero : ∑ w ∈ (Finset.univ.erase a).erase b, x.1 w = 0 := by
        refine Finset.sum_eq_zero fun w hw => ?_
        have hwb : w ≠ b := (Finset.mem_erase.mp hw).1
        have hwa : w ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        by_contra hne
        rcases hsupp w hne with rfl | rfl
        · exact hwa rfl
        · exact hwb rfl
      rw [hzero, add_zero] at h1
      exact h1
    have htb : x.1 b ∈ Set.Icc (0 : ℝ) 1 := ⟨x.2.1 b, by linarith [x.2.1 a]⟩
    have haff : affineGraphMap (G := G) q x = (1 - x.1 b) • q a + x.1 b • q b := by
      change (∑ w : Fin m, x.1 w • q w) = (1 - x.1 b) • q a + x.1 b • q b
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ b⟩)]
      have hzero : ∑ w ∈ (Finset.univ.erase a).erase b, x.1 w • q w = 0 := by
        refine Finset.sum_eq_zero fun w hw => ?_
        have hwb : w ≠ b := (Finset.mem_erase.mp hw).1
        have hwa : w ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        have hw0 : x.1 w = 0 := by
          by_contra hne
          rcases hsupp w hne with rfl | rfl
          · exact hwa rfl
          · exact hwb rfl
        rw [hw0, zero_smul]
      rw [hzero, add_zero, show x.1 a = 1 - x.1 b by linarith]
    dsimp only
    rw [haff]
    set z := (1 - x.1 b) • q a + x.1 b • q b
    by_cases hz0 : z 0 ≤ 0
    · exact Or.inl hz0
    · by_cases hz1 : 1 ≤ z 0
      · exact Or.inr (Or.inl hz1)
      · right; right
        push Not at hz0 hz1
        have hmin_nn : 0 ≤ min (z 0) (1 - z 0) := le_min hz0.le (by linarith)
        rcases hspec ⟨x.1 b, htb⟩ with h1 | h2 | h3
        · exact absurd h1 (not_le.mpr hz0)
        · exact absurd h2 (not_le.mpr hz1)
        · exact le_trans (mul_le_mul_of_nonneg_right hδ_le hmin_nn) h3

/-- Reparameterize one straight edge of a straight-line graph while fixing the rest of the
graph pointwise. -/
private theorem reparam_straight_edge {m : ℕ} {G : SimpleGraph (Fin m)}
    (p : Fin m → E2) {u v : Fin m} (huv_not : ¬ G.Adj u v) (hpuv : p u ≠ p v)
    (hinj : Function.Injective (affineGraphMap (G := G) p))
    (hdisj : ∀ (t : ℝ), 0 < t → t < 1 →
      (1 - t) • p u + t • p v ∉ Set.range (affineGraphMap (G := G) p))
    (φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1)
    (hφ0 : φ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨0, left_mem_Icc.mpr zero_le_one⟩)
    (hφ1 : φ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ⟨1, right_mem_Icc.mpr zero_le_one⟩) :
    ∃ H : E2 ≃ₜ E2,
      (∀ x : GraphReal m G, H (affineGraphMap (G := G) p x) = affineGraphMap (G := G) p x) ∧
      (∀ t : Set.Icc (0 : ℝ) 1,
        H ((1 - (φ t).1) • p u + (φ t).1 • p v) = (1 - t.1) • p u + t.1 • p v) := by
  let A : E2 ≃ₜ E2 := alignHomeo hpuv
  let q : Fin m → E2 := fun w => A (p w)
  have hAff : ∀ x : GraphReal m G, A (affineGraphMap (G := G) p x) = affineGraphMap (G := G) q x := by
    intro x
    exact alignHomeo_affine_sum hpuv Finset.univ x.1 p x.2.2.1
  have hq_inj : Function.Injective (affineGraphMap (G := G) q) := by
    intro x y hxy
    apply hinj
    apply A.injective
    rw [hAff x, hAff y, hxy]
  have hq_disj : ∀ (t : ℝ), 0 < t → t < 1 →
      mkE2 t 0 ∉ Set.range (affineGraphMap (G := G) q) := by
    rintro t ht0 ht1 ⟨x, hx⟩
    apply hdisj t ht0 ht1
    refine ⟨x, A.injective ?_⟩
    rw [hAff x, hx, alignHomeo_seg hpuv t]
  obtain ⟨δ, hδ, hclear⟩ := exists_diamond_clearance q (alignHomeo_fst hpuv) (alignHomeo_snd hpuv)
    hq_inj huv_not hq_disj
  have hψ0 : φ.symm ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
    apply φ.injective; rw [φ.apply_symm_apply, hφ0]
  have hψ1 : φ.symm ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
    apply φ.injective; rw [φ.apply_symm_apply, hφ1]
  let D : E2 ≃ₜ E2 := diamondHomeo δ hδ φ.symm hψ0 hψ1
  refine ⟨(A.trans D).trans A.symm, ?_, ?_⟩
  · intro x
    change A.symm (D (A (affineGraphMap (G := G) p x))) = affineGraphMap (G := G) p x
    rw [hAff x, diamondHomeo_fix_outside δ hδ φ.symm hψ0 hψ1 (hclear x), ← hAff x,
      A.symm_apply_apply]
  · intro t
    change A.symm (D (A ((1 - (φ t).1) • p u + (φ t).1 • p v))) = (1 - t.1) • p u + t.1 • p v
    rw [alignHomeo_seg hpuv (φ t).1]
    rw [diamondHomeo_on_axis δ hδ φ.symm hψ0 hψ1 (φ t), φ.symm_apply_apply]
    rw [← alignHomeo_seg hpuv t.1, A.symm_apply_apply]

/-! ### Main Induction on Edge Count -/

private theorem graph_tame_of_card (h1 : H1) (h2 : H2) :
    ∀ (N : ℕ) (m : ℕ) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      G.edgeFinset.card = N →
      ∀ (γ : GraphReal m G → E2),
        Topology.IsEmbedding γ →
        ∃ (H : E2 ≃ₜ E2) (p : Fin m → E2),
          ∀ x : GraphReal m G, H (γ x) = affineGraphMap (G := G) p x := by
  intro N
  induction N with
  | zero =>
    intro m G _ hcard γ _
    have hno_adj : ∀ u v : Fin m, ¬ G.Adj u v := by
      intro u v huv
      have hmem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
      have hne : G.edgeFinset.Nonempty := ⟨s(u, v), hmem⟩
      have hpos : 0 < G.edgeFinset.card := Finset.card_pos.mpr hne
      omega
    refine ⟨Homeomorph.refl E2, fun v => γ (vertexPt v), fun x => ?_⟩
    obtain ⟨u, v, huv, hsupp⟩ := x.2.2.2
    have heq : u = v := huv.resolve_right (hno_adj u v)
    subst heq
    have hx_eq : x = vertexPt u := by
      apply Subtype.ext
      funext w
      change x.1 w = if w = u then 1 else 0
      by_cases hwu : w = u
      · subst hwu
        rw [if_pos rfl]
        have h1' := x.2.2.1
        rw [Finset.sum_eq_single w] at h1'
        · exact h1'
        · intro z _ hzw
          by_contra hne
          rcases hsupp z hne with rfl | rfl <;> exact hzw rfl
        · intro h; exact absurd (Finset.mem_univ w) h
      · rw [if_neg hwu]
        by_contra hne
        rcases hsupp w hne with rfl | rfl <;> exact hwu rfl
    rw [hx_eq, affineGraphMap_vertexPt]
    rfl
  | succ N' ih =>
    classical
    intro m G _ hcard γ hγ
    have hne : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      have huv_ne : u ≠ v := huv.ne
      let G₀ : SimpleGraph (Fin m) := G.deleteEdges {s(u, v)}
      have hG₀_adj : ∀ a b : Fin m, G₀.Adj a b ↔ G.Adj a b ∧ s(a, b) ≠ s(u, v) := by
        intro a b
        simp [G₀, SimpleGraph.deleteEdges_adj]
      have hG₀_not : ¬ G₀.Adj u v := by
        rw [hG₀_adj]; intro h; exact h.2 rfl
      have hG₀_card : G₀.edgeFinset.card = N' := by
        have heq : G₀.edgeFinset = G.edgeFinset.erase s(u, v) := by
          ext x
          simp only [SimpleGraph.mem_edgeFinset, Finset.mem_erase]
          induction x using Sym2.ind with
          | _ a b =>
            change G₀.Adj a b ↔ s(a, b) ≠ s(u, v) ∧ G.Adj a b
            rw [hG₀_adj]
            exact and_comm
        rw [heq, Finset.card_erase_of_mem he, hcard]
        omega
      -- Inclusion `ι : GraphReal m G₀ → GraphReal m G`
      let ι : GraphReal m G₀ → GraphReal m G := fun x =>
        ⟨x.1, x.2.1, x.2.2.1, by
          obtain ⟨a, b, hab, hsupp⟩ := x.2.2.2
          refine ⟨a, b, ?_, hsupp⟩
          rcases hab with rfl | h0
          · exact Or.inl rfl
          · exact Or.inr ((hG₀_adj a b).mp h0).1⟩
      have hι_emb : Topology.IsEmbedding ι := by
        refine Topology.IsEmbedding.mk ?_
          (fun x y h => Subtype.ext (congrArg (fun z : GraphReal m G => z.1) h))
        rw [Topology.isInducing_iff]
        change TopologicalSpace.induced (Subtype.val : GraphReal m G₀ → Fin m → ℝ) inferInstance =
          TopologicalSpace.induced ι
            (TopologicalSpace.induced (Subtype.val : GraphReal m G → Fin m → ℝ) inferInstance)
        rw [induced_compose]
        rfl
      obtain ⟨H₀, p₀, hH₀_raw⟩ := ih m G₀ hG₀_card (γ ∘ ι) (hγ.comp hι_emb)
      have hH₀ : ∀ x : GraphReal m G₀, H₀ (γ (ι x)) = affineGraphMap (G := G₀) p₀ x := hH₀_raw
      have hp₀_inj : Function.Injective (affineGraphMap (G := G₀) p₀) := by
        intro x y hxy
        have h' : H₀ (γ (ι x)) = H₀ (γ (ι y)) := by rw [hH₀ x, hH₀ y, hxy]
        exact hι_emb.injective (hγ.injective (H₀.injective h'))
      -- Single edge arc `α : Icc 0 1 → E2`
      let α : Set.Icc (0 : ℝ) 1 → E2 := fun t => H₀ (γ (edgePt huv t))
      have hα_emb : Topology.IsEmbedding α :=
        H₀.isEmbedding.comp (hγ.comp (isEmbedding_edgePt huv))
      have hα0 : α ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p₀ u := by
        dsimp only [α]
        have heq : edgePt huv ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ι (vertexPt u) := by
          apply Subtype.ext
          exact congrArg Subtype.val (edgePt_zero huv)
        rw [heq, hH₀ (vertexPt u), affineGraphMap_vertexPt]
      have hα1 : α ⟨1, right_mem_Icc.mpr zero_le_one⟩ = p₀ v := by
        dsimp only [α]
        have heq : edgePt huv ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ι (vertexPt v) := by
          apply Subtype.ext
          exact congrArg Subtype.val (edgePt_one huv)
        rw [heq, hH₀ (vertexPt v), affineGraphMap_vertexPt]
      have hα_disj : ∀ t : Set.Icc (0 : ℝ) 1, 0 < t.1 → t.1 < 1 →
          α t ∉ Set.range (affineGraphMap (G := G₀) p₀) := by
        rintro t ht0 ht1 ⟨x, hx⟩
        have h' : H₀ (γ (ι x)) = H₀ (γ (edgePt huv t)) := by rw [hH₀ x, hx]
        have hxeq : ι x = edgePt huv t := hγ.injective (H₀.injective h')
        have hxu : x.1 u ≠ 0 := by
          have := congrArg (fun z : GraphReal m G => z.1 u) hxeq
          change x.1 u = if u = u then 1 - t.1 else if u = v then t.1 else 0 at this
          rw [if_pos rfl] at this
          linarith
        have hxv : x.1 v ≠ 0 := by
          have := congrArg (fun z : GraphReal m G => z.1 v) hxeq
          change x.1 v = if v = u then 1 - t.1 else if v = v then t.1 else 0 at this
          rw [if_neg huv_ne.symm, if_pos rfl] at this
          linarith
        obtain ⟨a, b, hab, hsupp⟩ := x.2.2.2
        have hua := hsupp u hxu
        have hva := hsupp v hxv
        rcases hab with rfl | hadj0
        · rcases hua with rfl | rfl <;> rcases hva with rfl | rfl <;> exact huv_ne rfl
        · rcases hua with rfl | rfl <;> rcases hva with rfl | rfl
          · exact huv_ne rfl
          · exact hG₀_not hadj0
          · exact hG₀_not hadj0.symm
          · exact huv_ne rfl
      -- Step 1: Apply H1 to tame `α` to a polygonal arc `q` fixing `G₀`
      obtain ⟨H₁, k, q, hq0, hq1, hq_inj, hH₁_fix, hH₁_img⟩ :=
        h1 m G₀ p₀ u v α hp₀_inj huv_ne hG₀_not hα_emb hα0 hα1 hα_disj
      have hq_disj : ∀ t : Set.Icc (0 : ℝ) 1, 0 < t.1 → t.1 < 1 →
          polyline q t ∉ Set.range (affineGraphMap (G := G₀) p₀) := by
        intro t ht0 ht1 hmem
        have hmem_img : polyline q t ∈ H₁ '' Set.range α := hH₁_img.symm ▸ mem_range_self t
        obtain ⟨y, ⟨s, rfl⟩, hys⟩ := hmem_img
        have hfix : H₁ (polyline q t) = polyline q t := hH₁_fix _ hmem
        have hαs_eq : α s = polyline q t := H₁.injective (hys.trans hfix.symm)
        have hs_mem : α s ∈ Set.range (affineGraphMap (G := G₀) p₀) := hαs_eq ▸ hmem
        by_cases hs0 : s.1 = 0
        · have hs_eq : s = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext hs0
          rw [hs_eq, hα0, ← hq0, ← polyline_zero q] at hαs_eq
          have ht_eq := hq_inj hαs_eq.symm
          have := congrArg Subtype.val ht_eq
          linarith
        · by_cases hs1 : s.1 = 1
          · have hs_eq : s = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext hs1
            rw [hs_eq, hα1, ← hq1, ← polyline_one q] at hαs_eq
            have ht_eq := hq_inj hαs_eq.symm
            have := congrArg Subtype.val ht_eq
            linarith
          · exact hα_disj s (lt_of_le_of_ne s.2.1 (Ne.symm hs0))
              (lt_of_le_of_ne s.2.2 hs1) hs_mem
      -- Step 2: Apply H2 to straighten `polyline q` into `segment ℝ (p u) (p v)`
      obtain ⟨H₂, p, hH₂_G₀, hH₂_seg⟩ :=
        h2 m G₀ p₀ u v k q hp₀_inj huv_ne hG₀_not hq0 hq1 hq_inj hq_disj
      let H₁₂ : E2 ≃ₜ E2 := (H₀.trans H₁).trans H₂
      have hH₁₂_G₀ : ∀ x : GraphReal m G₀, H₁₂ (γ (ι x)) = affineGraphMap (G := G₀) p x := by
        intro x
        change H₂ (H₁ (H₀ (γ (ι x)))) = affineGraphMap (G := G₀) p x
        have h0 : H₀ (γ (ι x)) = affineGraphMap (G := G₀) p₀ x := hH₀ x
        rw [h0, hH₁_fix _ (mem_range_self x), hH₂_G₀ x]
      have hp_inj : Function.Injective (affineGraphMap (G := G₀) p) := by
        intro x y hxy
        have h' : H₁₂ (γ (ι x)) = H₁₂ (γ (ι y)) := by rw [hH₁₂_G₀ x, hH₁₂_G₀ y, hxy]
        exact hι_emb.injective (hγ.injective (H₁₂.injective h'))
      have hpuv : p u ≠ p v := by
        intro h
        have h' : (vertexPt (G := G₀) u) = vertexPt (G := G₀) v :=
          hp_inj (by rw [affineGraphMap_vertexPt, affineGraphMap_vertexPt, h])
        have hcu := congrArg (fun z : GraphReal m G₀ => z.1 u) h'
        change (if u = u then (1 : ℝ) else 0) = (if u = v then 1 else 0) at hcu
        rw [if_pos rfl, if_neg huv_ne] at hcu
        norm_num at hcu
      -- Check range and endpoints of `β := H₁₂ ∘ γ ∘ edgePt huv`
      let β : Set.Icc (0 : ℝ) 1 → E2 := fun t => H₁₂ (γ (edgePt huv t))
      have hβ_range : Set.range β = segment ℝ (p u) (p v) := by
        have h1' : Set.range β = H₂ '' (H₁ '' Set.range α) := by
          ext z
          simp only [β, α, H₁₂, Homeomorph.trans_apply, mem_range, mem_image]
          constructor
          · rintro ⟨t, rfl⟩
            exact ⟨H₁ (H₀ (γ (edgePt huv t))), ⟨H₀ (γ (edgePt huv t)), ⟨t, rfl⟩, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩
            exact ⟨t, rfl⟩
        rw [h1', hH₁_img, hH₂_seg]
      have hβ0 : β ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p u := by
        dsimp only [β]
        have heq : edgePt huv ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ι (vertexPt u) := by
          apply Subtype.ext; exact congrArg Subtype.val (edgePt_zero huv)
        rw [heq, hH₁₂_G₀ (vertexPt u), affineGraphMap_vertexPt]
      have hβ1 : β ⟨1, right_mem_Icc.mpr zero_le_one⟩ = p v := by
        dsimp only [β]
        have heq : edgePt huv ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ι (vertexPt v) := by
          apply Subtype.ext; exact congrArg Subtype.val (edgePt_one huv)
        rw [heq, hH₁₂_G₀ (vertexPt v), affineGraphMap_vertexPt]
      have hβ_emb : Topology.IsEmbedding β :=
        H₁₂.isEmbedding.comp (hγ.comp (isEmbedding_edgePt huv))
      -- Open segment `(p u, p v)` is disjoint from `range (affineGraphMap p)` on `G₀`
      have hseg_disj : ∀ (t : ℝ), 0 < t → t < 1 →
          (1 - t) • p u + t • p v ∉ Set.range (affineGraphMap (G := G₀) p) := by
        rintro t ht0 ht1 ⟨x, hx⟩
        have hmem_seg : (1 - t) • p u + t • p v ∈ segment ℝ (p u) (p v) :=
          ⟨1 - t, t, by linarith, ht0.le, by ring, rfl⟩
        rw [← hβ_range] at hmem_seg
        obtain ⟨s, hs⟩ := hmem_seg
        have hxeq : edgePt huv s = ι x :=
          hγ.injective (H₁₂.injective (hs.trans (hx.symm.trans (hH₁₂_G₀ x).symm)))
        by_cases hs0 : s.1 = 0
        · have hse : s = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext hs0
          rw [hse, hβ0] at hs
          have : t • (p v - p u) = 0 := by
            rw [smul_sub]
            have h1' : (1 - t) • p u + t • p v = p u := hs.symm
            rw [sub_smul, one_smul] at h1'
            calc t • p v - t • p u = (p u - t • p u + t • p v) - p u := by abel
              _ = p u - p u := by rw [h1']
              _ = 0 := sub_self _
          rcases smul_eq_zero.mp this with htzero | hpzero
          · linarith
          · exact hpuv (sub_eq_zero.mp hpzero).symm
        · by_cases hs1 : s.1 = 1
          · have hse : s = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext hs1
            rw [hse, hβ1] at hs
            have : (1 - t) • (p u - p v) = 0 := by
              rw [smul_sub]
              have h1' : (1 - t) • p u + t • p v = p v := hs.symm
              calc (1 - t) • p u - (1 - t) • p v
                  = ((1 - t) • p u + t • p v) - p v := by
                    rw [sub_smul, one_smul, sub_smul, one_smul]; abel
                _ = p v - p v := by rw [h1']
                _ = 0 := sub_self _
            rcases smul_eq_zero.mp this with htzero | hpzero
            · linarith
            · exact hpuv (sub_eq_zero.mp hpzero)
          · have hxu : x.1 u ≠ 0 := by
              have := congrArg (fun z : GraphReal m G => z.1 u) hxeq.symm
              change x.1 u = if u = u then 1 - s.1 else if u = v then s.1 else 0 at this
              rw [if_pos rfl] at this
              have hs_lt1 : s.1 < 1 := lt_of_le_of_ne s.2.2 hs1
              linarith
            have hxv : x.1 v ≠ 0 := by
              have := congrArg (fun z : GraphReal m G => z.1 v) hxeq.symm
              change x.1 v = if v = u then 1 - s.1 else if v = v then s.1 else 0 at this
              rw [if_neg huv_ne.symm, if_pos rfl] at this
              have hs_pos : 0 < s.1 := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
              linarith
            obtain ⟨a, b, hab, hsupp⟩ := x.2.2.2
            have hua := hsupp u hxu
            have hva := hsupp v hxv
            rcases hab with rfl | hadj0
            · rcases hua with rfl | rfl <;> rcases hva with rfl | rfl <;> exact huv_ne rfl
            · rcases hua with rfl | rfl <;> rcases hva with rfl | rfl
              · exact huv_ne rfl
              · exact hG₀_not hadj0
              · exact hG₀_not hadj0.symm
              · exact huv_ne rfl
      -- Build the interval reparameterization `φ : Icc 0 1 ≃ₜ Icc 0 1`
      let segMap : Set.Icc (0 : ℝ) 1 → segment ℝ (p u) (p v) :=
        fun t => ⟨(1 - t.1) • p u + t.1 • p v,
          ⟨1 - t.1, t.1, by linarith [t.2.2], t.2.1, by ring, rfl⟩⟩
      have hsegMap_cont : Continuous segMap :=
        Continuous.subtype_mk
          (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
            (continuous_subtype_val.smul continuous_const)) _
      have hsegMap_bij : Function.Bijective segMap := by
        refine ⟨fun s t hst => ?_, fun ⟨z, a, b, ha, hb, hab, hz⟩ => ?_⟩
        · have h1' : (1 - s.1) • p u + s.1 • p v = (1 - t.1) • p u + t.1 • p v :=
            congrArg Subtype.val hst
          have h2' : (s.1 - t.1) • (p v - p u) = 0 := by
            rw [sub_smul, smul_sub, smul_sub]
            have h3' : s.1 • p v - s.1 • p u = t.1 • p v - t.1 • p u := by
              rw [sub_smul, one_smul, sub_smul, one_smul] at h1'
              calc s.1 • p v - s.1 • p u = (p u - s.1 • p u + s.1 • p v) - p u := by abel
                _ = (p u - t.1 • p u + t.1 • p v) - p u := by rw [h1']
                _ = t.1 • p v - t.1 • p u := by abel
            calc (s.1 • p v - s.1 • p u) - (t.1 • p v - t.1 • p u)
                = (t.1 • p v - t.1 • p u) - (t.1 • p v - t.1 • p u) := by rw [h3']
              _ = 0 := sub_self _
          rcases smul_eq_zero.mp h2' with hst0 | hp0
          · exact Subtype.ext (by linarith)
          · exact absurd (sub_eq_zero.mp hp0).symm hpuv
        · refine ⟨⟨b, hb, by linarith⟩, Subtype.ext ?_⟩
          change (1 - b) • p u + b • p v = z
          rw [show 1 - b = a by linarith, hz]
      let e_seg : Set.Icc (0 : ℝ) 1 ≃ₜ segment ℝ (p u) (p v) :=
        hsegMap_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective segMap hsegMap_bij)
      let β_cod : Set.Icc (0 : ℝ) 1 → segment ℝ (p u) (p v) :=
        fun t => ⟨β t, hβ_range ▸ mem_range_self t⟩
      have hβ_cod_cont : Continuous β_cod := hβ_emb.continuous.subtype_mk _
      have hβ_cod_bij : Function.Bijective β_cod := by
        refine ⟨fun s t h => hβ_emb.injective (congrArg Subtype.val h), fun ⟨z, hz⟩ => ?_⟩
        rw [← hβ_range] at hz
        obtain ⟨t, rfl⟩ := hz
        exact ⟨t, rfl⟩
      let e_β : Set.Icc (0 : ℝ) 1 ≃ₜ segment ℝ (p u) (p v) :=
        hβ_cod_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective β_cod hβ_cod_bij)
      let φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1 := e_β.trans e_seg.symm
      have hφ_eq : ∀ t : Set.Icc (0 : ℝ) 1,
          (1 - (φ t).1) • p u + (φ t).1 • p v = β t := by
        intro t
        have h1' : e_seg (φ t) = e_β t := e_seg.apply_symm_apply (e_β t)
        exact congrArg Subtype.val h1'
      have hφ0 : φ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
        apply e_seg.injective
        apply Subtype.ext
        change (1 - (φ ⟨0, _⟩).1) • p u + (φ ⟨0, _⟩).1 • p v = (1 - (0 : ℝ)) • p u + (0 : ℝ) • p v
        rw [hφ_eq, hβ0]
        simp
      have hφ1 : φ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
        apply e_seg.injective
        apply Subtype.ext
        change (1 - (φ ⟨1, _⟩).1) • p u + (φ ⟨1, _⟩).1 • p v = (1 - (1 : ℝ)) • p u + (1 : ℝ) • p v
        rw [hφ_eq, hβ1]
        simp
      -- Step 3: Apply diamond reparameterization to make the edge linear pointwise
      obtain ⟨H₃, hH₃_G₀, hH₃_edge⟩ :=
        reparam_straight_edge p hG₀_not hpuv hp_inj hseg_disj φ hφ0 hφ1
      refine ⟨H₁₂.trans H₃, p, fun x => ?_⟩
      obtain ⟨a, b, hab, hsupp⟩ := x.2.2.2
      by_cases hedge : s(a, b) = s(u, v)
      · have hsupp_uv : ∀ w, x.1 w ≠ 0 → w = u ∨ w = v := by
          intro w hw
          have hmem : w ∈ ({a, b} : Finset (Fin m)) := by
            rcases hsupp w hw with rfl | rfl <;> simp
          have hset : ({a, b} : Finset (Fin m)) = {u, v} := by
            have := Sym2.eq_iff.mp hedge
            rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact Finset.pair_comm a b
          rw [hset] at hmem
          simpa using hmem
        have hsum_uv : x.1 u + x.1 v = 1 := by
          have h1' := x.2.2.1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at h1'
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_univ v⟩)] at h1'
          have hzero : ∑ w ∈ (Finset.univ.erase u).erase v, x.1 w = 0 := by
            refine Finset.sum_eq_zero fun w hw => ?_
            have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
            have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
            by_contra hne
            rcases hsupp_uv w hne with rfl | rfl
            · exact hwu rfl
            · exact hwv rfl
          rw [hzero, add_zero] at h1'
          exact h1'
        let t : Set.Icc (0 : ℝ) 1 := ⟨x.1 v, x.2.1 v, by linarith [x.2.1 u]⟩
        have hx_edge : x = edgePt huv t := by
          apply Subtype.ext
          funext w
          change x.1 w = if w = u then 1 - x.1 v else if w = v then x.1 v else 0
          by_cases hwu : w = u
          · subst hwu; rw [if_pos rfl]; linarith
          · by_cases hwv : w = v
            · subst hwv; rw [if_neg huv_ne.symm, if_pos rfl]
            · rw [if_neg hwu, if_neg hwv]
              by_contra hne
              rcases hsupp_uv w hne with rfl | rfl
              · exact hwu rfl
              · exact hwv rfl
        rw [hx_edge, affineGraphMap_edgePt]
        change H₃ (β t) = (1 - t.1) • p u + t.1 • p v
        rw [← hφ_eq t]
        exact hH₃_edge t
      · let x₀ : GraphReal m G₀ :=
          ⟨x.1, x.2.1, x.2.2.1, ⟨a, b, by
            rcases hab with rfl | hadj
            · exact Or.inl rfl
            · exact Or.inr ((hG₀_adj a b).mpr ⟨hadj, hedge⟩), hsupp⟩⟩
        have hx_eq : x = ι x₀ := Subtype.ext rfl
        rw [hx_eq]
        change H₃ (H₁₂ (γ (ι x₀))) = affineGraphMap (G := G) p (ι x₀)
        rw [hH₁₂_G₀ x₀, hH₃_G₀ x₀]

end

theorem main : H1 → H2 → OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  intro h1 h2 m G γ hγ
  exact graph_tame_of_card h1 h2 G.edgeFinset.card m G rfl γ hγ

end OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
