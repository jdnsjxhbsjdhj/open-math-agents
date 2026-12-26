import OMAReductions.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

noncomputable section
open Metric Set
open scoped Topology

namespace OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := sphere (0 : E) 1

def vec (x y z : ℝ) : E := WithLp.toLp 2 ![x, y, z]

@[simp] theorem vec_zero (x y z : ℝ) : vec x y z 0 = x := rfl
@[simp] theorem vec_one (x y z : ℝ) : vec x y z 1 = y := rfl
@[simp] theorem vec_two (x y z : ℝ) : vec x y z 2 = z := rfl

theorem vec_eq (x : E) : vec (x 0) (x 1) (x 2) = x := by
  ext i
  fin_cases i <;> rfl

theorem continuous_vec {A : Type*} [TopologicalSpace A] {x y z : A → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    Continuous (fun a => vec (x a) (y a) (z a)) := by
  unfold vec
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

theorem continuous_coord (i : Fin 3) : Continuous (fun z : Sphere => z.val i) :=
  (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

theorem norm_sq (x : Sphere) : x.val 0 ^ 2 + x.val 1 ^ 2 + x.val 2 ^ 2 = 1 := by
  have h : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hs := EuclideanSpace.norm_sq_eq x.val
  rw [h, Fin.sum_univ_three] at hs
  simpa [Real.norm_eq_abs] using hs.symm

def unit (x : E) (hx : x ≠ 0) : Sphere :=
  ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx))⟩

theorem continuous_unit {A : Type*} [TopologicalSpace A] {f : A → E}
    (hf : Continuous f) (hn : ∀ x, f x ≠ 0) :
    Continuous (fun x => unit (f x) (hn x)) :=
  Continuous.subtype_mk ((hf.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hn x)).smul hf) _

def basepoint : Sphere :=
  ⟨PiLp.single 2 (0 : Fin 3) (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp [PiLp.norm_single])⟩

-- The first homotopy collapses the closed opposite hemisphere to a pole.
def squash (e t : ℝ) (x : Sphere) : E :=
  let a := max 0 (e * x.val 1)
  let b := 1 - t + t * a
  vec (b * x.val 0) ((1 - t) * x.val 1 + t * e * (2 * a - 1)) (b * x.val 2)

theorem squash_nonzero (e : ℝ) (he : e ^ 2 = 1) (t : unitInterval) (x : Sphere) :
    squash e t x ≠ 0 := by
  intro hz
  let a := max 0 (e * x.val 1)
  let b := 1 - (t : ℝ) + t * a
  have ha : 0 ≤ a := le_max_left _ _
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have he0 : e ≠ 0 := by intro he0; simp [he0] at he
  have hx0 : b * x.val 0 = 0 := by
    simpa [squash, a, b] using congrArg (fun y : E => y 0) hz
  have hx2 : b * x.val 2 = 0 := by
    simpa [squash, a, b] using congrArg (fun y : E => y 2) hz
  have hx1 : (1 - (t : ℝ)) * x.val 1 + t * e * (2 * a - 1) = 0 := by
    simpa [squash, a] using congrArg (fun y : E => y 1) hz
  by_cases hb : b = 0
  · have hta : 0 ≤ (t : ℝ) * a := mul_nonneg ht0 ha
    have ht : (t : ℝ) = 1 := by dsimp [b] at hb; linarith
    have ha0 : a = 0 := by simp [b, ht] at hb; exact hb
    exact he0 (by simpa [ht, ha0] using hx1)
  · have h0 := (mul_eq_zero.mp hx0).resolve_left hb
    have h2 := (mul_eq_zero.mp hx2).resolve_left hb
    have h1 : x.val 1 ^ 2 = 1 := by simpa [h0, h2] using norm_sq x
    have hsign (z : ℝ) (hz : z ^ 2 = 1) : z = 1 ∨ z = -1 := by
      have : (z - 1) * (z + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hsign e he with rfl | rfl <;>
      rcases hsign _ h1 with hh | hh <;>
      simp [a, hh] at hx1 <;> linarith

theorem continuous_squash (e : ℝ) :
    Continuous (fun p : unitInterval × Sphere => squash e p.1 p.2) := by
  let t : unitInterval × Sphere → ℝ := fun p => p.1
  let v : Fin 3 → unitInterval × Sphere → ℝ := fun i p => p.2.val i
  have ht : Continuous t := continuous_subtype_val.comp continuous_fst
  have hv (i : Fin 3) : Continuous (v i) := (continuous_coord i).comp continuous_snd
  let a : unitInterval × Sphere → ℝ := fun p => max 0 (e * v 1 p)
  have ha : Continuous a := continuous_const.max (continuous_const.mul (hv 1))
  let b : unitInterval × Sphere → ℝ := fun p => 1 - t p + t p * a p
  have hb : Continuous b := (continuous_const.sub ht).add (ht.mul ha)
  exact continuous_vec (hb.mul (hv 0))
    (((continuous_const.sub ht).mul (hv 1)).add
      ((ht.mul continuous_const).mul ((continuous_const.mul ha).sub continuous_const)))
    (hb.mul (hv 2))

-- The second homotopy rotates that pole to the common point.
def turn (e t : ℝ) (x : Sphere) : E :=
  vec ((1 - t) * x.val 0 - e * t * x.val 1)
    (e * t * x.val 0 + (1 - t) * x.val 1) (x.val 2)

theorem turn_nonzero (e : ℝ) (he : e ^ 2 = 1) (t : unitInterval) (x : Sphere) :
    turn e t x ≠ 0 := by
  intro hz
  let a := 1 - (t : ℝ)
  let b := e * (t : ℝ)
  have h0 : a * x.val 0 - b * x.val 1 = 0 := by
    simpa [turn, a, b] using congrArg (fun y : E => y 0) hz
  have h1 : b * x.val 0 + a * x.val 1 = 0 := by
    simpa [turn, a, b] using congrArg (fun y : E => y 1) hz
  have h2 : x.val 2 = 0 := by simpa [turn] using congrArg (fun y : E => y 2) hz
  have hpos : 0 < a ^ 2 + b ^ 2 := by
    have hb : b ^ 2 = (t : ℝ) ^ 2 := by dsimp [b]; rw [mul_pow, he, one_mul]
    rw [hb]
    dsimp [a]
    nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)]
  have k0 : (a ^ 2 + b ^ 2) * x.val 0 = 0 := by linear_combination a * h0 + b * h1
  have k1 : (a ^ 2 + b ^ 2) * x.val 1 = 0 := by linear_combination a * h1 - b * h0
  have hx0 := (mul_eq_zero.mp k0).resolve_left hpos.ne'
  have hx1 := (mul_eq_zero.mp k1).resolve_left hpos.ne'
  simpa [hx0, hx1, h2] using norm_sq x

theorem continuous_turn (e : ℝ) :
    Continuous (fun p : unitInterval × Sphere => turn e p.1 p.2) := by
  let t : unitInterval × Sphere → ℝ := fun p => p.1
  let v : Fin 3 → unitInterval × Sphere → ℝ := fun i p => p.2.val i
  have ht : Continuous t := continuous_subtype_val.comp continuous_fst
  have hv (i : Fin 3) : Continuous (v i) := (continuous_coord i).comp continuous_snd
  exact continuous_vec
    (((continuous_const.sub ht).mul (hv 0)).sub ((continuous_const.mul ht).mul (hv 1)))
    (((continuous_const.mul ht).mul (hv 0)).add ((continuous_const.sub ht).mul (hv 1)))
    (hv 2)

def slice {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (F : C(unitInterval × X, Y)) (t : unitInterval) : C(X, Y) :=
  F.comp ⟨fun x => (t, x), continuous_const.prodMk continuous_id⟩

def squashTrack (e : ℝ) (he : e ^ 2 = 1) : C(unitInterval × Sphere, Sphere) :=
  ⟨fun a => unit (squash e a.1 a.2) (squash_nonzero e he a.1 a.2),
    continuous_unit (continuous_squash e) (fun a => squash_nonzero e he a.1 a.2)⟩

def turnTrack (e : ℝ) (he : e ^ 2 = 1) : C(unitInterval × Sphere, Sphere) :=
  ⟨fun a => unit (turn e a.1 a.2) (turn_nonzero e he a.1 a.2),
    continuous_unit (continuous_turn e) (fun a => turn_nonzero e he a.1 a.2)⟩

def cap (e : ℝ) (he : e ^ 2 = 1) : C(Sphere, Sphere) :=
  (slice (turnTrack e he) 1).comp (slice (squashTrack e he) 1)

theorem squash_zero (e : ℝ) (x : Sphere) : squash e 0 x = x := by
  simpa [squash] using vec_eq x.val

theorem turn_zero (e : ℝ) (x : Sphere) : turn e 0 x = x := by
  simpa [turn] using vec_eq x.val

theorem cap_homotopic (e : ℝ) (he : e ^ 2 = 1) :
    (ContinuousMap.id Sphere).Homotopic (cap e he) := by
  have hs : (ContinuousMap.id Sphere).Homotopic (slice (squashTrack e he) 1) := ⟨{
    toContinuousMap := squashTrack e he
    map_zero_left := fun x => by
      apply Subtype.ext
      change ‖squash e 0 x‖⁻¹ • squash e 0 x = x.val
      rw [squash_zero, mem_sphere_zero_iff_norm.mp x.2, inv_one, one_smul]
    map_one_left := fun _ => rfl }⟩
  have ht : (ContinuousMap.id Sphere).Homotopic (slice (turnTrack e he) 1) := ⟨{
    toContinuousMap := turnTrack e he
    map_zero_left := fun x => by
      apply Subtype.ext
      change ‖turn e 0 x‖⁻¹ • turn e 0 x = x.val
      rw [turn_zero, mem_sphere_zero_iff_norm.mp x.2, inv_one, one_smul]
    map_one_left := fun _ => rfl }⟩
  simpa only [cap, ContinuousMap.id_comp] using ht.comp hs


theorem cap_eq_basepoint (e : ℝ) (he : e ^ 2 = 1) (x : Sphere) (hx : e * x.val 1 ≤ 0) :
    cap e he x = basepoint := by
  have hp : squash e 1 x = (-e) • (PiLp.single 2 (1 : Fin 3) (1 : ℝ) : E) := by
    ext i
    fin_cases i <;> simp [squash, max_eq_left hx]
  have ha : |e| = 1 :=
    (sq_eq_sq₀ (abs_nonneg e) zero_le_one).mp (by simpa [sq_abs] using he)
  have hn : ‖squash e 1 x‖ = 1 := by
    simp [hp, norm_smul, Real.norm_eq_abs, ha, PiLp.norm_single]
  have hy : (slice (squashTrack e he) 1 x).val = (-e) • (PiLp.single 2 (1 : Fin 3) (1 : ℝ) : E) := by
    change ‖squash e 1 x‖⁻¹ • squash e 1 x = _
    rw [hn, inv_one, one_smul, hp]
  have ht : turn e 1 (slice (squashTrack e he) 1 x) = basepoint.val := by
    ext i
    fin_cases i <;> simp [turn, basepoint, hy]
    nlinarith
  apply Subtype.ext
  change ‖turn e 1 (slice (squashTrack e he) 1 x)‖⁻¹ • turn e 1 (slice (squashTrack e he) 1 x) = _
  rw [ht, mem_sphere_zero_iff_norm.mp basepoint.2, inv_one, one_smul]

open CategoryTheory CategoryTheory.Limits TopCat

def pt : TopCat.of PUnit.{1} ⟶ TopCat.of Sphere :=
  TopCat.ofHom (ContinuousMap.const PUnit basepoint)

abbrev Wedge := pushout pt pt

def constPt : TopCat.of Sphere ⟶ TopCat.of Sphere :=
  TopCat.ofHom (ContinuousMap.const Sphere basepoint)

def collapseL : Wedge ⟶ TopCat.of Sphere :=
  pushout.desc (𝟙 _) constPt (by ext x; rfl)

def collapseR : Wedge ⟶ TopCat.of Sphere :=
  pushout.desc constPt (𝟙 _) (by ext x; rfl)

theorem join_base : pushout.inl pt pt basepoint = pushout.inr pt pt basepoint := by
  exact congrArg (fun m : TopCat.of PUnit.{1} ⟶ Wedge => m PUnit.unit) pushout.condition

def posCap : C(Sphere, Sphere) := cap 1 (by norm_num)
def negCap : C(Sphere, Sphere) := cap (-1) (by norm_num)

theorem posCap_at (x : Sphere) (h : x.val 1 ≤ 0) : posCap x = basepoint :=
  cap_eq_basepoint 1 (by norm_num) x (by simpa only [one_mul] using h)

theorem negCap_at (x : Sphere) (h : 0 ≤ x.val 1) : negCap x = basepoint :=
  cap_eq_basepoint (-1) (by norm_num) x (by simpa using neg_nonpos.mpr h)

def pinch : TopCat.of Sphere ⟶ Wedge := TopCat.ofHom ⟨
  fun x => if 0 ≤ x.val 1 then pushout.inl pt pt (posCap x)
    else pushout.inr pt pt (negCap x),
  by
    apply Continuous.if
    · intro x hx
      have h := frontier_le_subset_eq continuous_const (continuous_coord 1) hx
      have h0 : x.val 1 = 0 := h.symm
      rw [posCap_at x h0.le, negCap_at x h0.ge]
      exact join_base
    · exact (pushout.inl pt pt).hom.continuous.comp posCap.continuous
    · exact (pushout.inr pt pt).hom.continuous.comp negCap.continuous ⟩

theorem pinch_apply (x : Sphere) :
    pinch x = if 0 ≤ x.val 1 then pushout.inl pt pt (posCap x)
      else pushout.inr pt pt (negCap x) := rfl

theorem pinch_point : pinch basepoint = pushout.inl pt pt basepoint := by
  have hz : basepoint.val 1 = 0 := by simp [basepoint]
  rw [pinch_apply, if_pos hz.ge, posCap_at _ hz.le]

theorem collapseL_inl (x : Sphere) : collapseL (pushout.inl pt pt x) = x := by
  have h : pushout.inl pt pt ≫ collapseL = 𝟙 (TopCat.of Sphere) := pushout.inl_desc _ _ _
  change (pushout.inl pt pt ≫ collapseL) x = (𝟙 (TopCat.of Sphere)) x
  exact ConcreteCategory.congr_hom h x

theorem collapseL_inr (x : Sphere) : collapseL (pushout.inr pt pt x) = basepoint := by
  have h : pushout.inr pt pt ≫ collapseL = constPt := pushout.inr_desc _ _ _
  change (pushout.inr pt pt ≫ collapseL) x = (constPt) x
  exact ConcreteCategory.congr_hom h x

theorem collapseR_inl (x : Sphere) : collapseR (pushout.inl pt pt x) = basepoint := by
  have h : pushout.inl pt pt ≫ collapseR = constPt := pushout.inl_desc _ _ _
  change (pushout.inl pt pt ≫ collapseR) x = (constPt) x
  exact ConcreteCategory.congr_hom h x

theorem collapseR_inr (x : Sphere) : collapseR (pushout.inr pt pt x) = x := by
  have h : pushout.inr pt pt ≫ collapseR = 𝟙 (TopCat.of Sphere) := pushout.inr_desc _ _ _
  change (pushout.inr pt pt ≫ collapseR) x = (𝟙 (TopCat.of Sphere)) x
  exact ConcreteCategory.congr_hom h x

theorem pinch_left : pinch ≫ collapseL = TopCat.ofHom posCap := by
  apply TopCat.ext
  intro x
  rw [TopCat.comp_app, pinch_apply, TopCat.ofHom_apply]
  by_cases hx : 0 ≤ x.val 1
  · rw [if_pos hx, collapseL_inl]
  · rw [if_neg hx, collapseL_inr, posCap_at x (le_of_not_ge hx)]

theorem pinch_right : pinch ≫ collapseR = TopCat.ofHom negCap := by
  apply TopCat.ext
  intro x
  rw [TopCat.comp_app, pinch_apply, TopCat.ofHom_apply]
  by_cases hx : 0 ≤ x.val 1
  · rw [if_pos hx, collapseR_inl, negCap_at x hx]
  · rw [if_neg hx, collapseR_inr]

theorem geometric_pinch : ∃ p : TopCat.of Sphere ⟶ Wedge,
    p basepoint = pushout.inl pt pt basepoint ∧
    Nonempty (TopCat.Homotopy (p ≫ collapseL) (𝟙 _)) ∧
    Nonempty (TopCat.Homotopy (p ≫ collapseR) (𝟙 _)) := by
  refine ⟨pinch, pinch_point, ?_, ?_⟩
  · rw [pinch_left]
    exact (cap_homotopic 1 (by norm_num)).symm
  · rw [pinch_right]
    exact (cap_homotopic (-1) (by norm_num)).symm

end OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4

theorem OMA.solution : OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 :=
  OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4.geometric_pinch
